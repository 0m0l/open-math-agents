import OMAStatements.S_mo_472496

namespace OMA.Mo472496Proof

open MvPowerSeries

abbrev σ := Fin 3

variable {k : Type*} [Field k]

abbrev R (k : Type*) [Field k] := MvPowerSeries σ k

/-- Total degree of a multi-index on `Fin 3`. -/
def deg (d : σ →₀ ℕ) : ℕ := d 0 + d 1 + d 2

@[simp] lemma deg_zero : deg 0 = 0 := by simp [deg]

lemma deg_add (a b : σ →₀ ℕ) : deg (a + b) = deg a + deg b := by
  simp [deg]; omega

lemma deg_single (i : σ) (n : ℕ) : deg (Finsupp.single i n) = n := by
  fin_cases i <;> simp [deg]

lemma deg_eq_zero_iff {d : σ →₀ ℕ} : deg d = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    fin_cases i <;> simp [deg] at h ⊢ <;> omega
  · rintro rfl; simp

/-- The `n`-th power of the maximal ideal in `k[[x₀, x₁, x₂]]`, defined by vanishing
of all coefficients of total degree `< n`. -/
def M (k : Type*) [Field k] (n : ℕ) : Ideal (R k) where
  carrier := {f | ∀ d : σ →₀ ℕ, deg d < n → coeff d f = 0}
  zero_mem' d _ := by simp
  add_mem' hf hg d hd := by simp [hf d hd, hg d hd]
  smul_mem' a f hf d hd := by
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 : deg p.2 < n := by
      have := deg_add p.1 p.2
      rw [hpd] at this
      omega
    simp [hf p.2 h2]

lemma mem_M_iff {n : ℕ} {f : R k} :
    f ∈ M k n ↔ ∀ d : σ →₀ ℕ, deg d < n → coeff d f = 0 := Iff.rfl

@[simp] lemma M_zero : M k 0 = ⊤ := by
  ext f; simp [M]

lemma M_antitone {a b : ℕ} (h : a ≤ b) : M k b ≤ M k a := fun _ hf d hd => hf d (by omega)

lemma M_mul_mem {a b : ℕ} {f g : R k} (hf : f ∈ M k a) (hg : g ∈ M k b) :
    f * g ∈ M k (a + b) := by
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : deg p.1 + deg p.2 = deg d := by rw [← deg_add, hpd]
  by_cases h1 : deg p.1 < a
  · simp [hf p.1 h1]
  · have h2 : deg p.2 < b := by omega
    simp [hg p.2 h2]

lemma M_one_eq_maximalIdeal : M k 1 = IsLocalRing.maximalIdeal (R k) := by
  ext f
  rw [mem_M_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]
  constructor
  · intro h
    simpa [coeff_zero_eq_constantCoeff] using h 0 (by simp)
  · intro h d hd
    have hd0 : d = 0 := deg_eq_zero_iff.mp (by omega)
    subst hd0
    simpa [coeff_zero_eq_constantCoeff] using h

lemma X_mem_M_one (i : σ) : (X i : R k) ∈ M k 1 := by
  intro d hd
  have hd0 : d = 0 := deg_eq_zero_iff.mp (by omega)
  subst hd0
  rw [coeff_X]
  have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro heq
    have := congr_arg (fun e => e i) heq
    simp at this
  simp [hne]

lemma coeff_eq_of_sub_mem_M {n : ℕ} {f g : R k} (h : f - g ∈ M k n) {d : σ →₀ ℕ}
    (hd : deg d < n) : coeff d f = coeff d g := by
  have := h d hd
  rw [map_sub] at this
  exact sub_eq_zero.mp this

lemma eq_zero_of_forall_mem_M {f : R k} (h : ∀ n : ℕ, f ∈ M k n) : f = 0 := by
  ext d
  simp [h (deg d + 1) d (by omega)]

lemma eq_of_forall_sub_mem_M {f g : R k} (h : ∀ n : ℕ, f - g ∈ M k n) : f = g :=
  sub_eq_zero.mp (eq_zero_of_forall_mem_M h)

lemma coeff_X_mul (i : σ) (q : R k) (d : σ →₀ ℕ) :
    coeff d (X i * q) = if 1 ≤ d i then coeff (d - Finsupp.single i 1) q else 0 := by
  rw [coeff_mul]
  split_ifs with hi
  · rw [Finset.sum_eq_single (Finsupp.single i 1, d - Finsupp.single i 1)]
    · rw [coeff_X, if_pos rfl, one_mul]
    · intro p hp hne
      have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_X]
      split_ifs with hp1
      · exfalso; apply hne
        ext j
        · simp [hp1]
        · have := congr_arg (fun e => e j) hpd
          simp [hp1] at this ⊢
          omega
      · simp
    · intro hmem
      exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
  · apply Finset.sum_eq_zero
    intro p hp
    have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_X]
    split_ifs with hp1
    · exfalso
      have := congr_arg (fun e => e i) hpd
      simp [hp1] at this
      omega
    · simp

/-- Split any power series in `M (n + 1)` as `X 0 * f₀ + X 1 * f₁ + X 2 * f₂` with `fᵢ ∈ M n`. -/
lemma split_mem_M_succ {n : ℕ} {f : R k} (hf : f ∈ M k (n + 1)) :
    ∃ g : σ → R k, (∀ i, g i ∈ M k n) ∧ f = ∑ i : σ, X i * g i := by
  let g0 : R k := fun d => coeff (d + Finsupp.single 0 1) f
  let g1 : R k := fun d => if d 0 = 0 then coeff (d + Finsupp.single 1 1) f else 0
  let g2 : R k := fun d => if d 0 = 0 ∧ d 1 = 0 then coeff (d + Finsupp.single 2 1) f else 0
  refine ⟨![g0, g1, g2], ?_, ?_⟩
  · intro i d hd
    fin_cases i
    · change coeff (d + Finsupp.single 0 1) f = 0
      exact hf _ (by rw [deg_add, deg_single]; omega)
    · change (if d 0 = 0 then coeff (d + Finsupp.single 1 1) f else 0) = 0
      split_ifs with h0
      · exact hf _ (by rw [deg_add, deg_single]; omega)
      · rfl
    · change (if d 0 = 0 ∧ d 1 = 0 then coeff (d + Finsupp.single 2 1) f else 0) = 0
      split_ifs with h01
      · exact hf _ (by rw [deg_add, deg_single]; omega)
      · rfl
  · ext d
    rw [Fin.sum_univ_three]
    change coeff d f = coeff d (X 0 * g0 + X 1 * g1 + X 2 * g2)
    rw [map_add, map_add, coeff_X_mul 0 g0 d, coeff_X_mul 1 g1 d, coeff_X_mul 2 g2 d]
    have hg0 : ∀ e : σ →₀ ℕ, coeff e g0 = coeff (e + Finsupp.single 0 1) f := fun _ => rfl
    have hg1 : ∀ e : σ →₀ ℕ, coeff e g1 = if e 0 = 0 then coeff (e + Finsupp.single 1 1) f else 0 :=
      fun _ => rfl
    have hg2 : ∀ e : σ →₀ ℕ, coeff e g2 =
        if e 0 = 0 ∧ e 1 = 0 then coeff (e + Finsupp.single 2 1) f else 0 := fun _ => rfl
    have hsub_add : ∀ (i : σ), 1 ≤ d i → d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
      intro i hi; ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    by_cases h0 : 1 ≤ d 0
    · rw [if_pos h0, hg0, hsub_add 0 h0]
      have h10 : (d - (Finsupp.single 1 1 : σ →₀ ℕ)) 0 ≠ 0 := by simp; omega
      have h20 : ¬ ((d - (Finsupp.single 2 1 : σ →₀ ℕ)) 0 = 0 ∧ (d - (Finsupp.single 2 1 : σ →₀ ℕ)) 1 = 0) := by
        intro h; have := h.1; simp at this; omega
      rw [hg1, hg2, if_neg h10, if_neg h20]
      simp
    · rw [if_neg h0, zero_add]
      have hd0 : d 0 = 0 := by omega
      by_cases h1 : 1 ≤ d 1
      · rw [if_pos h1, hg1]
        have h10 : (d - (Finsupp.single 1 1 : σ →₀ ℕ)) 0 = 0 := by simp [hd0]
        rw [if_pos h10, hsub_add 1 h1]
        have h21 : ¬ ((d - (Finsupp.single 2 1 : σ →₀ ℕ)) 0 = 0 ∧ (d - (Finsupp.single 2 1 : σ →₀ ℕ)) 1 = 0) := by
          intro h; have := h.2; simp at this; omega
        rw [hg2, if_neg h21]
        simp
      · rw [if_neg h1, zero_add]
        have hd1 : d 1 = 0 := by omega
        by_cases h2 : 1 ≤ d 2
        · rw [if_pos h2, hg2]
          have h201 : (d - (Finsupp.single 2 1 : σ →₀ ℕ)) 0 = 0 ∧ (d - (Finsupp.single 2 1 : σ →₀ ℕ)) 1 = 0 := by
            simp [hd0, hd1]
          rw [if_pos h201, hsub_add 2 h2]
        · rw [if_neg h2]
          have hd2 : d 2 = 0 := by omega
          exact hf d (by simp [deg, hd0, hd1, hd2])

/-- The filtration `M k n` equals `maximalIdeal ^ n`. -/
lemma M_eq_maximalIdeal_pow (n : ℕ) : M k n = IsLocalRing.maximalIdeal (R k) ^ n := by
  apply le_antisymm
  · induction n with
    | zero => simp
    | succ n ih =>
      intro f hf
      obtain ⟨g, hg, rfl⟩ := split_mem_M_succ hf
      rw [pow_succ']
      apply Ideal.sum_mem
      intro i _
      exact Ideal.mul_mem_mul ((M_one_eq_maximalIdeal (k := k)) ▸ X_mem_M_one i) (ih (hg i))
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      refine Ideal.mul_le.mpr ?_
      intro a ha b hb
      have ha' : a ∈ M k 1 := (M_one_eq_maximalIdeal (k := k)).symm ▸ ha
      have hb' : b ∈ M k n := ih hb
      simpa [add_comm] using M_mul_mem ha' hb'

/-- Decomposition of an element of `M (m + c)` using `M c ≤ Ideal.span ({h} ∪ range (pderiv h))`. -/
lemma exists_tjurina_decomp {h : R k} {c : ℕ}
    (hc : M k c ≤ Ideal.span ({h} ∪ Set.range (fun i : σ => pderiv k i h)))
    (m : ℕ) {e : R k} (he : e ∈ M k (m + c)) :
    ∃ (a : R k) (δ : σ → R k), a ∈ M k m ∧ (∀ i, δ i ∈ M k m) ∧
      e = a * h + ∑ i : σ, δ i * pderiv k i h := by
  induction m generalizing e with
  | zero =>
    have he' : e ∈ Ideal.span ({h} ∪ Set.range (fun i : σ => pderiv k i h)) :=
      hc (by simpa using he)
    have hspan : Ideal.span ({h} ∪ Set.range (fun i : σ => pderiv k i h)) =
        Ideal.span {h, pderiv k 0 h, pderiv k 1 h, pderiv k 2 h} := by
      congr 1; ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · left; rfl
        · fin_cases i
          · right; left; rfl
          · right; right; left; rfl
          · right; right; right; rfl
      · rintro (rfl | rfl | rfl | rfl)
        · left; rfl
        · right; exact ⟨0, rfl⟩
        · right; exact ⟨1, rfl⟩
        · right; exact ⟨2, rfl⟩
    rw [hspan] at he'
    rw [Ideal.mem_span_insert] at he'
    obtain ⟨a, r1, hr1, rfl⟩ := he'
    rw [Ideal.mem_span_insert] at hr1
    obtain ⟨d0, r2, hr2, rfl⟩ := hr1
    rw [Ideal.mem_span_insert] at hr2
    obtain ⟨d1, r3, hr3, rfl⟩ := hr2
    rw [Ideal.mem_span_singleton] at hr3
    obtain ⟨d2, rfl⟩ := hr3
    refine ⟨a, ![d0, d1, d2], by simp, fun _ => by simp, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | succ m ih =>
    have he' : e ∈ M k ((m + c) + 1) := by convert he using 2; omega
    obtain ⟨g, hg, rfl⟩ := split_mem_M_succ he'
    have hdec : ∀ i : σ, ∃ (a : R k) (δ : σ → R k), a ∈ M k m ∧ (∀ j, δ j ∈ M k m) ∧
        g i = a * h + ∑ j : σ, δ j * pderiv k j h :=
      fun i => ih (hg i)
    choose a δ ha hδ hgeq using hdec
    refine ⟨∑ i : σ, X i * a i, fun j => ∑ i : σ, X i * δ i j, ?_, ?_, ?_⟩
    · apply Ideal.sum_mem; intro i _
      simpa [add_comm] using M_mul_mem (X_mem_M_one i) (ha i)
    · intro j; apply Ideal.sum_mem; intro i _
      simpa [add_comm] using M_mul_mem (X_mem_M_one i) (hδ i j)
    · calc ∑ i : σ, X i * g i
          = ∑ i : σ, X i * (a i * h + ∑ j : σ, δ i j * pderiv k j h) := by
              congr 1; ext i; rw [hgeq i]
        _ = (∑ i : σ, X i * a i) * h + ∑ i : σ, ∑ j : σ, (X i * δ i j) * pderiv k j h := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = (∑ i : σ, X i * a i) * h + ∑ j : σ, (∑ i : σ, X i * δ i j) * pderiv k j h := by
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_mul]

/-- Limit of a Cauchy sequence with `seq (n + 1) - seq n ∈ M n`. -/
noncomputable def Mlim (seq : ℕ → R k) : R k :=
  fun d => coeff d (seq (deg d + 1))

lemma Mlim_sub_mem_M {seq : ℕ → R k} (hcauchy : ∀ n, seq (n + 1) - seq n ∈ M k n) (n : ℕ) :
    Mlim seq - seq n ∈ M k n := by
  intro d hd
  rw [map_sub]
  change coeff d (seq (deg d + 1)) - coeff d (seq n) = 0
  rw [sub_eq_zero]
  have hle : deg d + 1 ≤ n := by omega
  have hstep : ∀ m, deg d + 1 ≤ m → coeff d (seq m) = coeff d (seq (deg d + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : deg d + 1 ≤ m
      · have hc := coeff_eq_of_sub_mem_M (hcauchy m) (by omega : deg d < m)
        rw [hc, ih h]
      · have heq : m + 1 = deg d + 1 := by omega
        rw [heq]
  exact (hstep n hle).symm

/-- Every `a : σ → R k` with `∀ i, a i ∈ M k 1` satisfies `HasSubst a`. -/
lemma hasSubst_of_mem_M_one {a : σ → R k} (ha : ∀ i, a i ∈ M k 1) : HasSubst a := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  simpa [coeff_zero_eq_constantCoeff] using ha i 0 (by simp)

/-- Product of `a i ^ (e i)` lies in `M (deg e)` when `∀ i, a i ∈ M 1`. -/
lemma prod_pow_mem_M {a : σ → R k} (ha : ∀ i, a i ∈ M k 1) (e : σ →₀ ℕ) :
    (e.prod fun i n => a i ^ n) ∈ M k (deg e) := by
  have hpow : ∀ (i : σ) (n : ℕ), a i ^ n ∈ M k n := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      simpa [add_comm] using M_mul_mem (ha i) ih
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [Fin.prod_univ_three]
  have h01 := M_mul_mem (hpow 0 (e 0)) (hpow 1 (e 1))
  have h012 := M_mul_mem h01 (hpow 2 (e 2))
  simpa [deg, add_assoc] using h012

/-- Substitution preserves `M n` when `∀ i, a i ∈ M 1`. -/
lemma subst_mem_M {a : σ → R k} (ha : ∀ i, a i ∈ M k 1) {n : ℕ} {f : R k} (hf : f ∈ M k n) :
    subst a f ∈ M k n := by
  intro d hd
  rw [coeff_subst (hasSubst_of_mem_M_one ha)]
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro e
  by_cases he : deg e < n
  · simp [hf e he]
  · have hmem : (e.prod fun i m => a i ^ m) ∈ M k n := M_antitone (by omega) (prod_pow_mem_M ha e)
    rw [smul_eq_mul, hmem d hd, mul_zero]

/-- Any `f : R k` splits into its finite truncation below degree `N` and a remainder in `M N`. -/
lemma exists_poly_add_M (f : R k) (N : ℕ) :
    ∃ (p : MvPolynomial σ k) (t : R k), t ∈ M k N ∧ f = (p : R k) + t := by
  let S : Finset (σ →₀ ℕ) :=
    ((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).image
      (fun x => Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2 + Finsupp.single 2 x.2)
  let p : MvPolynomial σ k := ∑ e ∈ S, MvPolynomial.monomial e (coeff e f)
  refine ⟨p, f - (p : R k), ?_, by ring⟩
  intro d hd
  rw [map_sub, sub_eq_zero]
  have hdS : d ∈ S := by
    rw [Finset.mem_image]
    refine ⟨((d 0, d 1), d 2), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      simp [deg] at hd
      omega
    · ext i; fin_cases i <;> simp
  rw [MvPolynomial.coeff_coe]
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ hed; simp [hed]
  · intro h; exact absurd hdS h

/-- Helper: `f(a) - f(b) ∈ M r` for any `f : R k` when `a, b ∈ M 1` and `a - b ∈ M r`. -/
lemma subst_sub_mem_M {a b : σ → R k} (ha : ∀ i, a i ∈ M k 1) (hb : ∀ i, b i ∈ M k 1)
    {r : ℕ} (hab : ∀ i, a i - b i ∈ M k r) (f : R k) :
    subst a f - subst b f ∈ M k r := by
  have hpoly : ∀ p : MvPolynomial σ k, subst a (p : R k) - subst b (p : R k) ∈ M k r := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp [MvPolynomial.coe_C, subst_C]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add (hasSubst_of_mem_M_one ha),
        subst_add (hasSubst_of_mem_M_one hb)]
      have heq : (subst a (p : R k) + subst a (q : R k)) - (subst b (p : R k) + subst b (q : R k)) =
          (subst a (p : R k) - subst b (p : R k)) + (subst a (q : R k) - subst b (q : R k)) := by ring
      rw [heq]; exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X,
        subst_mul (hasSubst_of_mem_M_one ha), subst_mul (hasSubst_of_mem_M_one hb),
        subst_X (hasSubst_of_mem_M_one ha), subst_X (hasSubst_of_mem_M_one hb)]
      have heq : subst a (p : R k) * a i - subst b (p : R k) * b i =
          (subst a (p : R k) - subst b (p : R k)) * a i + subst b (p : R k) * (a i - b i) := by ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hab i))
  obtain ⟨p, t, ht, rfl⟩ := exists_poly_add_M f r
  rw [subst_add (hasSubst_of_mem_M_one ha), subst_add (hasSubst_of_mem_M_one hb)]
  have heq : (subst a (p : R k) + subst a t) - (subst b (p : R k) + subst b t) =
      (subst a (p : R k) - subst b (p : R k)) + subst a t - subst b t := by ring
  rw [heq]
  exact Ideal.sub_mem _ (Ideal.add_mem _ (hpoly p) (subst_mem_M ha ht)) (subst_mem_M hb ht)

/-- Refined version: if `f ∈ M 2` and `a, b ∈ M 1` with `a - b ∈ M r`, then `f(a) - f(b) ∈ M (r + 1)`. -/
lemma subst_sub_mem_M_succ_of_mem_M_two {a b : σ → R k} (ha : ∀ i, a i ∈ M k 1)
    (hb : ∀ i, b i ∈ M k 1) {r : ℕ} (hab : ∀ i, a i - b i ∈ M k r)
    {f : R k} (hf : f ∈ M k 2) :
    subst a f - subst b f ∈ M k (r + 1) := by
  obtain ⟨g, hg, rfl⟩ := split_mem_M_succ hf
  have hsum_a : subst a (∑ i : σ, X i * g i) = ∑ i : σ, a i * subst a (g i) := by
    rw [← coe_substAlgHom (hasSubst_of_mem_M_one ha), map_sum]
    congr 1; ext i
    rw [map_mul, substAlgHom_X, coe_substAlgHom]
  have hsum_b : subst b (∑ i : σ, X i * g i) = ∑ i : σ, b i * subst b (g i) := by
    rw [← coe_substAlgHom (hasSubst_of_mem_M_one hb), map_sum]
    congr 1; ext i
    rw [map_mul, substAlgHom_X, coe_substAlgHom]
  rw [hsum_a, hsum_b, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  have heq : a i * subst a (g i) - b i * subst b (g i) =
      (a i - b i) * subst a (g i) + b i * (subst a (g i) - subst b (g i)) := by ring
  rw [heq]
  apply Ideal.add_mem
  · exact M_mul_mem (hab i) (subst_mem_M ha (hg i))
  · simpa [add_comm] using M_mul_mem (hb i) (subst_sub_mem_M ha hb hab (g i))

/-- First-order Taylor expansion in arbitrary characteristic (no division by factorials!):
for `a ∈ M 1` and `δ ∈ M r` (`r ≥ 1`),
`f(a + δ) - f(a) - ∑ i, δ i * (∂ᵢ f)(a) ∈ M (2 * r)`. -/
lemma subst_taylor {a δ : σ → R k} (ha : ∀ i, a i ∈ M k 1) {r : ℕ} (hr : 1 ≤ r)
    (hδ : ∀ i, δ i ∈ M k r) (f : R k) :
    subst (a + δ) f - subst a f - ∑ i : σ, δ i * subst a (pderiv k i f) ∈ M k (2 * r) := by
  have had : ∀ i, (a + δ) i ∈ M k 1 := fun i =>
    Ideal.add_mem _ (ha i) (M_antitone hr (hδ i))
  have hpoly : ∀ p : MvPolynomial σ k,
      subst (a + δ) (p : R k) - subst a (p : R k) -
        ∑ i : σ, δ i * subst a (pderiv k i (p : R k)) ∈ M k (2 * r) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h0 : subst a (0 : R k) = 0 := by
        rw [← coe_substAlgHom (hasSubst_of_mem_M_one ha), map_zero]
      simp [MvPolynomial.coe_C, subst_C, pderiv_C, h0]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add (hasSubst_of_mem_M_one had),
        subst_add (hasSubst_of_mem_M_one ha), map_add, mul_add, Finset.sum_add_distrib]
      have heq : (subst (a + δ) (p : R k) + subst (a + δ) (q : R k)) -
          (subst a (p : R k) + subst a (q : R k)) -
          ((∑ i : σ, δ i * subst a (pderiv k i (p : R k))) +
            ∑ i : σ, δ i * subst a (pderiv k i (q : R k))) =
          (subst (a + δ) (p : R k) - subst a (p : R k) -
            ∑ i : σ, δ i * subst a (pderiv k i (p : R k))) +
          (subst (a + δ) (q : R k) - subst a (q : R k) -
            ∑ i : σ, δ i * subst a (pderiv k i (q : R k))) := by ring
      rw [heq]; exact Ideal.add_mem _ hp hq
    | mul_X p j hp =>
      set Ep := subst (a + δ) (p : R k) - subst a (p : R k) -
        ∑ i : σ, δ i * subst a (pderiv k i (p : R k))
      have hterm1 : subst (a + δ) (p : R k) * ((a + δ) j) - subst a (p : R k) * a j -
          ∑ i : σ, δ i * subst a (pderiv k i ((p : R k) * X j)) =
          Ep * (a j + δ j) + (∑ i : σ, δ i * subst a (pderiv k i (p : R k))) * δ j := by
        have hpderiv : ∀ i : σ, pderiv k i ((p : R k) * X j) =
            pderiv k i (p : R k) * X j + (p : R k) * (if j = i then 1 else 0) := by
          intro i
          rw [Derivation.leibniz, pderiv_X]
          simp [smul_eq_mul, Pi.single_apply, mul_comm, add_comm]
        have hsum_eq : ∑ i : σ, δ i * subst a (pderiv k i ((p : R k) * X j)) =
            (∑ i : σ, δ i * subst a (pderiv k i (p : R k))) * a j + δ j * subst a (p : R k) := by
          simp_rw [hpderiv, subst_add (hasSubst_of_mem_M_one ha),
            subst_mul (hasSubst_of_mem_M_one ha), subst_X (hasSubst_of_mem_M_one ha),
            mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_mul]; congr 1; ext i; ring
          · rw [Finset.sum_eq_single j]
            · rw [if_pos rfl, ← coe_substAlgHom (hasSubst_of_mem_M_one ha), map_one, mul_one]
            · intro i _ hij
              rw [if_neg (Ne.symm hij), ← coe_substAlgHom (hasSubst_of_mem_M_one ha), map_zero,
                mul_zero, mul_zero]
            · simp
        rw [hsum_eq]
        change subst (a + δ) (p : R k) * (a j + δ j) - subst a (p : R k) * a j -
            ((∑ i : σ, δ i * subst a (pderiv k i (p : R k))) * a j + δ j * subst a (p : R k)) =
            (subst (a + δ) (p : R k) - subst a (p : R k) -
              ∑ i : σ, δ i * subst a (pderiv k i (p : R k))) * (a j + δ j) +
            (∑ i : σ, δ i * subst a (pderiv k i (p : R k))) * δ j
        ring
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X,
        subst_mul (hasSubst_of_mem_M_one had), subst_mul (hasSubst_of_mem_M_one ha),
        subst_X (hasSubst_of_mem_M_one had), subst_X (hasSubst_of_mem_M_one ha)]
      rw [hterm1]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ hp
      · have hsum_mem : (∑ i : σ, δ i * subst a (pderiv k i (p : R k))) ∈ M k r :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hδ i)
        simpa [two_mul] using M_mul_mem hsum_mem (hδ j)
  obtain ⟨p, t, ht, rfl⟩ := exists_poly_add_M f (2 * r)
  have hdt : ∀ i : σ, pderiv k i t ∈ M k (2 * r - 1) := by
    intro i d hd
    rw [coeff_pderiv]
    have ht0 : coeff (d + Finsupp.single i 1) t = 0 :=
      ht _ (by rw [deg_add, deg_single]; omega)
    simp [ht0]
  have hsum_t : ∑ i : σ, δ i * subst a (pderiv k i t) ∈ M k (2 * r) := by
    apply Ideal.sum_mem
    intro i _
    have hmem := M_mul_mem (hδ i) (subst_mem_M ha (hdt i))
    exact M_antitone (by omega) hmem
  have heq : subst (a + δ) ((p : R k) + t) - subst a ((p : R k) + t) -
      ∑ i : σ, δ i * subst a (pderiv k i ((p : R k) + t)) =
      (subst (a + δ) (p : R k) - subst a (p : R k) - ∑ i : σ, δ i * subst a (pderiv k i (p : R k))) +
      subst (a + δ) t - subst a t - ∑ i : σ, δ i * subst a (pderiv k i t) := by
    simp only [subst_add (hasSubst_of_mem_M_one had), subst_add (hasSubst_of_mem_M_one ha),
      map_add, mul_add, Finset.sum_add_distrib]
    ring
  rw [heq]
  exact Ideal.sub_mem _
    (Ideal.sub_mem _ (Ideal.add_mem _ (hpoly p) (subst_mem_M had ht)) (subst_mem_M ha ht)) hsum_t

/-- Existence of a left inverse substitution when `∀ i, y i - X i ∈ M 2`. -/
lemma exists_left_inv_subst {y : σ → R k} (hy : ∀ i, y i - X i ∈ M k 2) :
    ∃ z : σ → R k, (∀ i, z i - X i ∈ M k 2) ∧ ∀ i, subst z (y i) = X i := by
  let step : (σ → R k) → (σ → R k) := fun z i => z i + (X i - subst z (y i))
  let zseq : ℕ → σ → R k := fun m => step^[m] X
  have hinv : ∀ m, (∀ i, zseq m i - X i ∈ M k 2) ∧ (∀ i, X i - subst (zseq m) (y i) ∈ M k (m + 2)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i => by simp [zseq], fun i => ?_⟩
      simpa [zseq, subst_self] using neg_mem (hy i)
    | succ m ih =>
      obtain ⟨hz2, he⟩ := ih
      have hz1 : ∀ i, zseq m i ∈ M k 1 := fun i => by
        have : zseq m i = X i + (zseq m i - X i) := by ring
        rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) (hz2 i))
      have hz'1 : ∀ i, zseq (m + 1) i ∈ M k 1 := fun i => by
        have hstep_eq : zseq (m + 1) i = zseq m i + (X i - subst (zseq m) (y i)) :=
          congr_fun (Function.iterate_succ_apply' step m X) i
        rw [hstep_eq]
        exact Ideal.add_mem _ (hz1 i) (M_antitone (by omega) (he i))
      have hdiff : ∀ i, zseq (m + 1) i - zseq m i ∈ M k (m + 2) := fun i => by
        have hstep_eq : zseq (m + 1) i = zseq m i + (X i - subst (zseq m) (y i)) :=
          congr_fun (Function.iterate_succ_apply' step m X) i
        rw [hstep_eq]; simpa using he i
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h1 : zseq (m + 1) i - X i = (zseq (m + 1) i - zseq m i) + (zseq m i - X i) := by ring
        rw [h1]
        exact Ideal.add_mem _ (M_antitone (by omega) (hdiff i)) (hz2 i)
      · have hsplit : y i = X i + (y i - X i) := by ring
        have hstep_eq : zseq (m + 1) i = zseq m i + (X i - subst (zseq m) (y i)) :=
          congr_fun (Function.iterate_succ_apply' step m X) i
        have heq : X i - subst (zseq (m + 1)) (y i) =
            -(subst (zseq (m + 1)) (y i - X i) - subst (zseq m) (y i - X i)) := by
          have hs1 : subst (zseq (m + 1)) (y i) = zseq (m + 1) i + subst (zseq (m + 1)) (y i - X i) := by
            conv_lhs => rw [hsplit]
            rw [subst_add (hasSubst_of_mem_M_one hz'1), subst_X (hasSubst_of_mem_M_one hz'1)]
          have hs0 : subst (zseq m) (y i) = zseq m i + subst (zseq m) (y i - X i) := by
            conv_lhs => rw [hsplit]
            rw [subst_add (hasSubst_of_mem_M_one hz1), subst_X (hasSubst_of_mem_M_one hz1)]
          rw [hs1, hstep_eq, hs0]; ring
        rw [heq]
        exact neg_mem (subst_sub_mem_M_succ_of_mem_M_two hz'1 hz1 hdiff (hy i))
  let z : σ → R k := fun i => Mlim (fun m => zseq m i)
  have hcauchy : ∀ i m, zseq (m + 1) i - zseq m i ∈ M k m := fun i m => by
    have hstep_eq : zseq (m + 1) i = zseq m i + (X i - subst (zseq m) (y i)) :=
      congr_fun (Function.iterate_succ_apply' step m X) i
    rw [hstep_eq]
    have hmem : X i - subst (zseq m) (y i) ∈ M k (m + 2) := (hinv m).2 i
    simpa using M_antitone (by omega) hmem
  have hz_close : ∀ i m, z i - zseq m i ∈ M k m := fun i m => Mlim_sub_mem_M (hcauchy i) m
  have hz2 : ∀ i, z i - X i ∈ M k 2 := fun i => by
    have : z i - X i = (z i - zseq 2 i) + (zseq 2 i - X i) := by ring
    rw [this]; exact Ideal.add_mem _ (hz_close i 2) ((hinv 2).1 i)
  have hz1 : ∀ i, z i ∈ M k 1 := fun i => by
    have : z i = X i + (z i - X i) := by ring
    rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) (hz2 i))
  refine ⟨z, hz2, fun i => ?_⟩
  apply eq_of_forall_sub_mem_M
  intro m
  have hm1 : ∀ j, zseq m j ∈ M k 1 := fun j => by
    have : zseq m j = X j + (zseq m j - X j) := by ring
    rw [this]; exact Ideal.add_mem _ (X_mem_M_one j) (M_antitone (by omega) ((hinv m).1 j))
  have heq : subst z (y i) - X i =
      (subst z (y i) - subst (zseq m) (y i)) - (X i - subst (zseq m) (y i)) := by ring
  rw [heq]
  exact Ideal.sub_mem _ (subst_sub_mem_M hz1 hm1 (fun j => hz_close j m) (y i))
    (M_antitone (by omega) ((hinv m).2 i))

/-- Any substitution `y` with `∀ i, y i - X i ∈ M 2` induces a `k`-algebra automorphism of `R k`. -/
lemma substAlgHom_bijective_of_sub_mem_M_two {y : σ → R k} (hy : ∀ i, y i - X i ∈ M k 2)
    (hy1 : ∀ i, y i ∈ M k 1) :
    Function.Bijective (substAlgHom (R := k) (S := k) (hasSubst_of_mem_M_one hy1)) := by
  obtain ⟨z, hz2, hzy⟩ := exists_left_inv_subst hy
  have hz1 : ∀ i, z i ∈ M k 1 := fun i => by
    have : z i = X i + (z i - X i) := by ring
    rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) (hz2 i))
  obtain ⟨w, hw2, hwz⟩ := exists_left_inv_subst hz2
  have hw1 : ∀ i, w i ∈ M k 1 := fun i => by
    have : w i = X i + (w i - X i) := by ring
    rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) (hw2 i))
  let fy : R k →ₐ[k] R k := substAlgHom (hasSubst_of_mem_M_one hy1)
  let fz : R k →ₐ[k] R k := substAlgHom (hasSubst_of_mem_M_one hz1)
  let fw : R k →ₐ[k] R k := substAlgHom (hasSubst_of_mem_M_one hw1)
  have hli_zy : Function.LeftInverse fz fy := fun f => by
    simp only [fy, fz, substAlgHom_apply]
    rw [subst_comp_subst_apply (hasSubst_of_mem_M_one hy1) (hasSubst_of_mem_M_one hz1)]
    have heq : (fun i => subst z (y i)) = X := funext hzy
    simp [heq, subst_self]
  have hli_wz : Function.LeftInverse fw fz := fun f => by
    simp only [fz, fw, substAlgHom_apply]
    rw [subst_comp_subst_apply (hasSubst_of_mem_M_one hz1) (hasSubst_of_mem_M_one hw1)]
    have heq : (fun i => subst w (z i)) = X := funext hwz
    simp [heq, subst_self]
  refine ⟨hli_zy.injective, ?_⟩
  intro f
  refine ⟨fz f, ?_⟩
  apply hli_wz.injective
  rw [hli_zy (fz f)]

/-- Main theorem: finite contact determinacy for isolated hypersurface singularities
in `k[[x₀, x₁, x₂]]` over a field `k` of arbitrary characteristic. -/
theorem main_proof (k : Type*) [Field k] (h : R k)
    (hc : ∃ c : ℕ, IsLocalRing.maximalIdeal (R k) ^ c ≤
      Ideal.span ({h} ∪ Set.range (fun i : σ => pderiv k i h))) :
    ∃ n : ℕ, ∀ g : R k,
      h - g ∈ IsLocalRing.maximalIdeal (R k) ^ n →
        Nonempty ((R k ⧸ Ideal.span {h}) ≃ₐ[k] (R k ⧸ Ideal.span {g})) := by
  obtain ⟨c0, hc0⟩ := hc
  let c : ℕ := max c0 1
  have hc1 : 1 ≤ c := le_max_right c0 1
  have hMc : M k c ≤ Ideal.span ({h} ∪ Set.range (fun i : σ => pderiv k i h)) := by
    rw [M_eq_maximalIdeal_pow]
    exact le_trans (Ideal.pow_le_pow_right (le_max_left c0 1)) hc0
  refine ⟨2 * c + 1, fun g hhg => ?_⟩
  have hgh : g - h ∈ M k (2 * c + 1) := by
    rw [M_eq_maximalIdeal_pow]
    simpa [neg_sub] using neg_mem hhg
  -- Newton iteration state
  let P (m : ℕ) (x : σ → R k) (u : R k) : Prop :=
    (∀ i, x i - X i ∈ M k (c + 1)) ∧
    (u - 1 ∈ M k (c + 1)) ∧
    (g - u * subst x h ∈ M k (2 * c + 1 + m))
  have hstep : ∀ (m : ℕ) (x : σ → R k) (u : R k), P m x u →
      ∃ (x' : σ → R k) (u' : R k), P (m + 1) x' u' ∧
        (∀ i, x' i - x i ∈ M k (c + 1 + m)) ∧ (u' - u ∈ M k (c + 1 + m)) := by
    intro m x u ⟨hx, hu, hres⟩
    have hres' : g - u * subst x h ∈ M k ((c + 1 + m) + c) := by convert hres using 2; omega
    obtain ⟨a, δ, ha, hδ, heq_e⟩ := exists_tjurina_decomp hMc (c + 1 + m) hres'
    let r := c + 1 + m
    have hr1 : 1 ≤ r := by omega
    have hx1 : ∀ i, x i ∈ M k 1 := fun i => by
      have : x i = X i + (x i - X i) := by ring
      rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) (hx i))
    refine ⟨x + δ, u + a, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      change (x i + δ i) - X i ∈ M k (c + 1)
      have : (x i + δ i) - X i = (x i - X i) + δ i := by ring
      rw [this]; exact Ideal.add_mem _ (hx i) (M_antitone (by omega) (hδ i))
    · have : (u + a) - 1 = (u - 1) + a := by ring
      rw [this]; exact Ideal.add_mem _ hu (M_antitone (by omega) ha)
    · set Q := subst (x + δ) h - subst x h - ∑ i : σ, δ i * subst x (pderiv k i h)
      have hQ : Q ∈ M k (2 * r) := subst_taylor hx1 hr1 hδ h
      have hh_diff : h - subst x h ∈ M k (c + 1) := by
        simpa [subst_self] using subst_sub_mem_M (fun i => X_mem_M_one i) hx1
          (fun i => by simpa [neg_sub] using neg_mem (hx i)) h
      have hd_diff : ∀ i : σ, pderiv k i h - subst x (pderiv k i h) ∈ M k (c + 1) := fun i => by
        simpa [subst_self] using subst_sub_mem_M (fun j => X_mem_M_one j) hx1
          (fun j => by simpa [neg_sub] using neg_mem (hx j)) (pderiv k i h)
      have hsum_δd : (∑ i : σ, δ i * subst x (pderiv k i h)) ∈ M k r :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hδ i)
      have halg : g - (u + a) * subst (x + δ) h =
          a * (h - subst x h) +
          (∑ i : σ, δ i * (pderiv k i h - subst x (pderiv k i h))) +
          (1 - u) * (∑ i : σ, δ i * subst x (pderiv k i h)) -
          a * (∑ i : σ, δ i * subst x (pderiv k i h)) -
          (u + a) * Q := by
        have hQ_eq : subst (x + δ) h = Q + subst x h + ∑ i : σ, δ i * subst x (pderiv k i h) := by
          simp only [Q]; ring
        rw [hQ_eq]
        have hg_eq : g = u * subst x h + (a * h + ∑ i : σ, δ i * pderiv k i h) := by
          rw [← heq_e]; ring
        rw [hg_eq]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [halg]
      have htarget : 2 * c + 1 + (m + 1) = r + (c + 1) := by omega
      rw [htarget]
      refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_) ?_
      · exact M_mul_mem ha hh_diff
      · exact Ideal.sum_mem _ fun i _ => M_mul_mem (hδ i) (hd_diff i)
      · have h1u : 1 - u ∈ M k (c + 1) := by simpa [neg_sub] using neg_mem hu
        simpa [add_comm] using M_mul_mem h1u hsum_δd
      · exact M_antitone (by omega) (M_mul_mem ha hsum_δd)
      · exact M_antitone (by omega) (Ideal.mul_mem_left _ _ hQ)
    · intro i
      change (x i + δ i) - x i ∈ M k (c + 1 + m)
      simpa using hδ i
    · have : (u + a) - u = a := by ring
      rw [this]; exact ha
  -- Build the sequence recursively using Classical.choose
  have h0 : P 0 X 1 := ⟨fun _ => by simp, by simp, by simpa [subst_self] using hgh⟩
  let next : ∀ m, {p : (σ → R k) × R k // P m p.1 p.2} →
      {p : (σ → R k) × R k // P (m + 1) p.1 p.2} := fun m p =>
    let ex := hstep m p.1.1 p.1.2 p.2
    ⟨(ex.choose, ex.choose_spec.choose), ex.choose_spec.choose_spec.1⟩
  let states : ∀ m, {p : (σ → R k) × R k // P m p.1 p.2} :=
    Nat.rec ⟨(X, 1), h0⟩ next
  let xseq : ℕ → σ → R k := fun m => (states m).1.1
  let useq : ℕ → R k := fun m => (states m).1.2
  have hx_cauchy : ∀ i m, xseq (m + 1) i - xseq m i ∈ M k m := by
    intro i m
    have ex := hstep m (states m).1.1 (states m).1.2 (states m).2
    exact M_antitone (by omega) (ex.choose_spec.choose_spec.2.1 i)
  have hu_cauchy : ∀ m, useq (m + 1) - useq m ∈ M k m := by
    intro m
    have ex := hstep m (states m).1.1 (states m).1.2 (states m).2
    exact M_antitone (by omega) ex.choose_spec.choose_spec.2.2
  let y : σ → R k := fun i => Mlim (fun m => xseq m i)
  let u : R k := Mlim useq
  have hy_close : ∀ i m, y i - xseq m i ∈ M k m := fun i m => Mlim_sub_mem_M (hx_cauchy i) m
  have hu_close : ∀ m, u - useq m ∈ M k m := fun m => Mlim_sub_mem_M hu_cauchy m
  have hy2 : ∀ i, y i - X i ∈ M k 2 := fun i => by
    have : y i - X i = (y i - xseq 2 i) + (xseq 2 i - X i) := by ring
    rw [this]
    exact Ideal.add_mem _ (hy_close i 2) (M_antitone (by omega) ((states 2).2.1 i))
  have hy1 : ∀ i, y i ∈ M k 1 := fun i => by
    have : y i = X i + (y i - X i) := by ring
    rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) (hy2 i))
  have hu_unit : IsUnit u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have h1 : u - 1 ∈ M k 1 := by
      have : u - 1 = (u - useq 1) + (useq 1 - 1) := by ring
      rw [this]
      exact Ideal.add_mem _ (hu_close 1) (M_antitone (by omega) ((states 1).2.2.1))
    have hc := coeff_eq_of_sub_mem_M h1 (by simp : deg 0 < 1)
    simp [coeff_zero_eq_constantCoeff] at hc
    rw [hc]; exact one_ne_zero
  -- Limit identity: g = u * subst y h
  have hgu : g = u * subst y h := by
    apply eq_of_forall_sub_mem_M
    intro m
    have hxm1 : ∀ i, xseq m i ∈ M k 1 := fun i => by
      have : xseq m i = X i + (xseq m i - X i) := by ring
      rw [this]; exact Ideal.add_mem _ (X_mem_M_one i) (M_antitone (by omega) ((states m).2.1 i))
    have heq : g - u * subst y h =
        (g - useq m * subst (xseq m) h) +
        (useq m - u) * subst (xseq m) h +
        u * (subst (xseq m) h - subst y h) := by ring
    rw [heq]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact M_antitone (by omega) (states m).2.2.2
    · exact Ideal.mul_mem_right _ _ (by simpa [neg_sub] using neg_mem (hu_close m))
    · exact Ideal.mul_mem_left _ _
        (subst_sub_mem_M hxm1 hy1 (fun i => by simpa [neg_sub] using neg_mem (hy_close i m)) h)
  -- Construct the k-algebra automorphism φ : R k ≃ₐ[k] R k sending h ↦ subst y h
  let φ_hom : R k →ₐ[k] R k := substAlgHom (hasSubst_of_mem_M_one hy1)
  have hbij := substAlgHom_bijective_of_sub_mem_M_two hy2 hy1
  let φ : R k ≃ₐ[k] R k := AlgEquiv.ofBijective φ_hom hbij
  have hmap : Ideal.map (φ : R k →+* R k) (Ideal.span {h}) = Ideal.span {g} := by
    rw [Ideal.map_span, Set.image_singleton]
    have hφh : φ h = subst y h := by
      change substAlgHom (hasSubst_of_mem_M_one hy1) h = subst y h
      rw [substAlgHom_apply]
    change Ideal.span {φ h} = Ideal.span {g}
    rw [hφh, hgu]
    exact (Ideal.span_singleton_mul_left_unit hu_unit (subst y h)).symm
  exact ⟨Ideal.quotientEquivAlg (Ideal.span {h}) (Ideal.span {g}) φ hmap.symm⟩

end OMA.Mo472496Proof

/-- Exact solution to `OMA.S_mo_472496.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_472496.main :=
  fun k _ h hc => OMA.Mo472496Proof.main_proof k h hc
