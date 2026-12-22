import OMAReductions.R_mo_23163_R1

/-! A homogeneous form at the cubic tower has order at most one third of its degree. -/

-- Credit: @Suaffeng

open Finset
open MvPolynomial

namespace CubicTower

lemma tower_pow (b : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j)
    (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    b n ^ 3 ^ (n - j) = b j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      simp
    · have hle : j ≤ n := by omega
      have hn : 0 < n := by omega
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ', pow_mul, hstep n (Nat.lt_succ_self _) hn]
      exact ih (fun k hk => hstep k (hk.trans (Nat.lt_succ_self _))) j hj hle

def radix {n : ℕ} (e : Fin n → Fin 3) : ℕ :=
  ∑ i : Fin n, (e i).val * 3 ^ i.val

theorem radix_succ {n : ℕ} (e : Fin (n + 1) → Fin 3) :
    radix e = (e 0).val + 3 * radix (fun i : Fin n => e i.succ) := by
  simp only [radix, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ac_rfl

theorem radix_lt {n : ℕ} (e : Fin n → Fin 3) : radix e < 3 ^ n := by
  induction n with
  | zero => simp [radix]
  | succ n ih =>
    rw [radix_succ, pow_succ]
    have ht := ih (fun i : Fin n => e i.succ)
    have h0 := (e 0).isLt
    omega

theorem radix_injective (n : ℕ) : Function.Injective (radix (n := n)) := by
  induction n with
  | zero =>
    intro e f _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro e f heq
    rw [radix_succ, radix_succ] at heq
    have he := (e 0).isLt
    have hf := (f 0).isLt
    have hhead : (e 0).val = (f 0).val := by omega
    have htail :
        radix (fun i : Fin n => e i.succ) = radix (fun i : Fin n => f i.succ) := by omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih htail) j) i
    exact Fin.ext hhead

theorem tower_basis {n : ℕ} (b : ℕ → ℝ)
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j)
    (hdeg : (minpoly ℚ (b n)).natDegree = 3 ^ n) :
    LinearIndependent ℚ (fun e : Fin n → Fin 3 => ∏ i : Fin n, b (n - i.val) ^ (e i).val) := by
  have hp := linearIndependent_pow (K := ℚ) (b n)
  let g : (Fin n → Fin 3) → Fin ((minpoly ℚ (b n)).natDegree) :=
    fun e => ⟨radix e, by rw [hdeg]; exact radix_lt e⟩
  have hg : Function.Injective g := fun _ _ h => radix_injective n (congrArg Fin.val h)
  have hform : (fun e : Fin n → Fin 3 => ∏ i : Fin n, b (n - i.val) ^ (e i).val) =
      (fun i : Fin ((minpoly ℚ (b n)).natDegree) => b n ^ i.val) ∘ g := by
    funext e
    change (∏ i : Fin n, b (n - i.val) ^ (e i).val) = b n ^ radix e
    rw [radix, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    have hpow := tower_pow b n hstep (n - i.val) (by omega) (by omega)
    rw [show n - (n - i.val) = i.val by omega] at hpow
    rw [← hpow, ← pow_mul, Nat.mul_comm]
  rw [hform]
  exact hp.comp g hg

abbrev HomogeneousPolynomial (n : ℕ) := MvPolynomial (Option (Fin n)) ℚ

abbrev NormalIndex (n : ℕ) := ((Option (Fin n)) →₀ ℕ) × (Fin n →₀ ℕ)

def offDegree {n : ℕ} (e : Option (Fin n) →₀ ℕ) : ℕ :=
  ∑ i : Fin n, e (some i)

theorem offDegree_add {n : ℕ} (e f : Option (Fin n) →₀ ℕ) :
    offDegree (e + f) = offDegree e + offDegree f := by
  simp [offDegree, sum_add_distrib]

theorem offDegree_single_some {n : ℕ} (i : Fin n) (k : ℕ) :
    offDegree (Finsupp.single (some i) k) = k := by
  classical
  simp [offDegree, Finsupp.single_apply]

noncomputable def normalAtom {n : ℕ} (q : Fin n → HomogeneousPolynomial n) (a : NormalIndex n) :
    HomogeneousPolynomial n :=
  monomial a.1 1 * ∏ i : Fin n, q i ^ a.2 i

def normalIndices {n : ℕ} (d : ℕ) : Set (NormalIndex n) :=
  {a | (∀ i : Fin n, a.1 (some i) < 3) ∧ a.1.degree + 3 * a.2.degree = d}

noncomputable def normalSpan {n : ℕ} (q : Fin n → HomogeneousPolynomial n) (d : ℕ) :
    Submodule ℚ (HomogeneousPolynomial n) :=
  Submodule.span ℚ (normalAtom q '' normalIndices d)

theorem normalSpan_mul_relation {n d : ℕ} (q : Fin n → HomogeneousPolynomial n)
    {f : HomogeneousPolynomial n} (hf : f ∈ normalSpan q d) (i : Fin n) :
    f * q i ∈ normalSpan q (d + 3) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨r, e⟩, ⟨hr, hd⟩, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨(r, e + Finsupp.single i 1), ⟨hr, ?_⟩, ?_⟩
    · change r.degree + 3 * (e + Finsupp.single i 1).degree = d + 3
      rw [map_add, Finsupp.degree_single]
      change r.degree + 3 * e.degree = d at hd
      omega
    · have hprod : (∏ j : Fin n, q j ^ Finsupp.single i (1 : ℕ) j) = q i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          simp [hji.symm]
        · simp
      simp only [normalAtom, Finsupp.add_apply, pow_add,
        prod_mul_distrib, hprod, mul_assoc]
  | zero =>
    simp
  | add f g _ _ hf hg =>
    rw [add_mul]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hf

theorem normalMonomial {n : ℕ} (q tail : Fin n → HomogeneousPolynomial n)
    (hrel : ∀ i, (X (some i) : HomogeneousPolynomial n) ^ 3 = q i + tail i)
    (htail : ∀ i, ∀ e ∈ (tail i).support, e.degree = 3 ∧ offDegree e < 3)
    (r : Option (Fin n) →₀ ℕ) :
    monomial r (1 : ℚ) ∈ normalSpan q r.degree := by
  classical
  generalize hm : offDegree r = m
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    by_cases hbounded : ∀ i : Fin n, r (some i) < 3
    · apply Submodule.subset_span
      refine ⟨(r, 0), ⟨hbounded, ?_⟩, ?_⟩
      · change r.degree + 3 * (0 : Fin n →₀ ℕ).degree = r.degree
        simp
      · simp [normalAtom]
    · obtain ⟨i, hi⟩ := not_forall.mp hbounded
      let r' := r - Finsupp.single (some i) 3
      have hsum : r' + Finsupp.single (some i) 3 = r :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (le_of_not_gt hi))
      have hmass : offDegree r' + 3 = m := by
        rw [← hm, ← hsum, offDegree_add, offDegree_single_some]
      have hdeg : r'.degree + 3 = r.degree := by
        rw [← hsum, map_add, Finsupp.degree_single]
      have hd' : offDegree r' < m := by omega
      have hq := normalSpan_mul_relation q (ih _ hd' r' rfl) i
      rw [hdeg] at hq
      have ht : monomial r' (1 : ℚ) * tail i ∈ normalSpan q r.degree := by
        rw [← (tail i).support_sum_monomial_coeff, mul_sum]
        apply Submodule.sum_mem
        intro e he
        obtain ⟨hedeg, hemass⟩ := htail i e he
        have hsmall : offDegree (r' + e) < m := by
          rw [offDegree_add]
          omega
        have hnormal := ih _ hsmall (r' + e) rfl
        rw [map_add, hedeg, hdeg] at hnormal
        rw [monomial_mul, one_mul]
        simpa [MvPolynomial.smul_monomial] using
          (normalSpan q r.degree).smul_mem (coeff e (tail i)) hnormal
      rw [← hsum, monomial_add_single, hrel, mul_add]
      simpa only [hsum] using (normalSpan q r.degree).add_mem hq ht

theorem normalPolynomial {n d : ℕ} (q tail : Fin n → HomogeneousPolynomial n)
    (hrel : ∀ i, (X (some i) : HomogeneousPolynomial n) ^ 3 = q i + tail i)
    (htail : ∀ i, ∀ e ∈ (tail i).support, e.degree = 3 ∧ offDegree e < 3)
    (f : HomogeneousPolynomial n) (hf : f.IsHomogeneous d) :
    f ∈ normalSpan q d := by
  classical
  rw [← f.support_sum_monomial_coeff]
  apply Submodule.sum_mem
  intro r hr
  have hr_normal := normalMonomial q tail hrel htail r
  have hrdeg : r.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hr)
  rw [hrdeg] at hr_normal
  simpa [MvPolynomial.smul_monomial] using
    (normalSpan q d).smul_mem (coeff r f) hr_normal

theorem normalFiber_ne_zero {n d : ℕ} (point : Fin n → ℝ)
    (hind : LinearIndependent ℚ (fun e : Fin n → Fin 3 =>
      ∏ i : Fin n, point i ^ (e i).val))
    (fiber : Finset (NormalIndex n)) (e : Fin n →₀ ℕ)
    (hgraded : ∀ a ∈ fiber, a ∈ normalIndices d)
    (hindex : ∀ a ∈ fiber, a.2 = e)
    (c : NormalIndex n → ℚ) (a₀ : NormalIndex n) (ha₀ : a₀ ∈ fiber) (hc₀ : c a₀ ≠ 0) :
    (∑ a ∈ fiber, (c a : ℝ) * ∏ i : Fin n, point i ^ a.1 (some i)) ≠ 0 := by
  classical
  let digits (a : fiber) : Fin n → Fin 3 :=
    fun i => ⟨a.val.1 (some i), (hgraded a.val a.property).1 i⟩
  have hinj : Function.Injective digits := by
    intro a b hab
    have he : a.val.2 = b.val.2 := (hindex _ a.property).trans (hindex _ b.property).symm
    have ha := (hgraded _ a.property).2
    have hb := (hgraded _ b.property).2
    change a.val.1.degree + 3 * a.val.2.degree = d at ha
    change b.val.1.degree + 3 * b.val.2.degree = d at hb
    rw [he] at ha
    have hd : a.val.1.degree = b.val.1.degree := by omega
    have hs (i : Fin n) : a.val.1 (some i) = b.val.1 (some i) :=
      congrArg Fin.val (congrFun hab i)
    simp only [Finsupp.degree_eq_sum, Fintype.sum_option, hs] at hd
    apply Subtype.ext
    apply Prod.ext _ he
    ext i
    cases i with
    | none => omega
    | some i => exact hs i
  intro hzero
  apply hc₀
  have hzero' : (∑ a : fiber, c a.val • ∏ i : Fin n, point i ^ (digits a i).val) = 0 := by
    simp only [digits, Algebra.smul_def, Finset.univ_eq_attach]
    change (∑ a ∈ fiber.attach, (c a.val : ℝ) * ∏ i : Fin n, point i ^ a.val.1 (some i)) = 0
    exact (Finset.sum_attach fiber (fun a =>
      (c a : ℝ) * ∏ i : Fin n, point i ^ a.1 (some i))).trans hzero
  exact Fintype.linearIndependent_iff.mp (hind.comp digits hinj)
    (fun a : fiber => c a.val) hzero' ⟨a₀, ha₀⟩

noncomputable def radialEval {σ : Type} (v : σ → ℝ) :
    MvPolynomial σ ℝ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)

theorem radialEval_monomial {σ : Type} (v : σ → ℝ) (e : σ →₀ ℕ) (c : ℝ) :
    radialEval v (monomial e c) =
      Polynomial.monomial e.degree (c * ∏ i ∈ e.support, v i ^ e i) := by
  change eval₂ Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) (monomial e c) = _
  rw [eval₂_monomial]
  simp_rw [mul_pow, ← map_pow]
  rw [Finsupp.prod, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, ← Finsupp.degree_apply,
    ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

theorem support_of_radialCoeff {σ : Type} (p : MvPolynomial σ ℝ) (v : σ → ℝ) (k : ℕ)
    (hne : (radialEval v p).coeff k ≠ 0) : ∃ e ∈ p.support, e.degree = k := by
  by_contra hnone
  apply hne
  rw [← p.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e he
  rw [radialEval_monomial, Polynomial.coeff_monomial, if_neg]
  exact fun h => hnone ⟨e, he, h⟩

noncomputable def lineEval {σ : Type} (point dir : σ → ℝ) :
    MvPolynomial σ ℚ →+* Polynomial ℝ :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ))
    (fun i => Polynomial.C (point i) + Polynomial.C (dir i) * Polynomial.X)

noncomputable def towerLine {n : ℕ} (point dir : Fin n → ℝ) :
    HomogeneousPolynomial n →+* Polynomial ℝ :=
  lineEval (Option.elim · 1 point) (Option.elim · 0 dir)

theorem towerLine_monomial_const {n : ℕ} (point dir : Fin n → ℝ)
    (r : Option (Fin n) →₀ ℕ) :
    (towerLine point dir (monomial r 1)).coeff 0 = ∏ i : Fin n, point i ^ r (some i) := by
  change Polynomial.constantCoeff (towerLine point dir (monomial r 1)) = _
  simp only [towerLine, lineEval, eval₂Hom_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Fintype.prod_option]
  apply prod_congr rfl
  intro i _
  change Polynomial.constantCoeff (((Polynomial.C (point i) + Polynomial.C (dir i) *
    Polynomial.X) ^ r (some i))) = _
  rw [map_pow, map_add, map_mul]
  simp

theorem normalAtom_lineCoeff {n k : ℕ} (q : Fin n → HomogeneousPolynomial n)
    (point dir : Fin n → ℝ)
    (hq0 : ∀ i, (towerLine point dir (q i)).coeff 0 = 0)
    (a : NormalIndex n) (hk : k ≤ a.2.degree) :
    (towerLine point dir (normalAtom q a)).coeff k =
      if a.2.degree = k then
        (∏ i : Fin n, point i ^ a.1 (some i)) *
          ∏ i : Fin n, (towerLine point dir (q i)).coeff 1 ^ a.2 i
      else 0 := by
  let ψ := towerLine point dir
  let T (i : Fin n) := (ψ (q i)).divX
  have hsplit (i : Fin n) : ψ (q i) = Polynomial.X * T i := by
    simpa [T, ψ, hq0 i] using (Polynomial.X_mul_divX_add (ψ (q i))).symm
  have hexpand :
      ψ (normalAtom q a) = Polynomial.X ^ a.2.degree *
        (ψ (monomial a.1 1) * ∏ i : Fin n, T i ^ a.2 i) := by
    rw [normalAtom, map_mul, map_prod]
    simp_rw [map_pow, hsplit, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    ac_rfl
  change (ψ (normalAtom q a)).coeff k = _
  rw [hexpand, Polynomial.coeff_X_pow_mul']
  by_cases h : a.2.degree = k
  · rw [if_pos h, if_pos (le_of_eq h), Nat.sub_eq_zero_of_le hk]
    change Polynomial.constantCoeff (ψ (monomial a.1 1) * ∏ i : Fin n, T i ^ a.2 i) = _
    rw [map_mul, map_prod]
    simp_rw [map_pow, show Polynomial.constantCoeff (ψ (monomial a.1 1)) =
      ∏ i : Fin n, point i ^ a.1 (some i) from towerLine_monomial_const point dir a.1]
    simp [T, ψ, Polynomial.coeff_divX]
  · rw [if_neg h, if_neg (by omega : ¬ a.2.degree ≤ k)]

theorem normalLine_nonzero {n d : ℕ} (q : Fin n → HomogeneousPolynomial n)
    (point : Fin n → ℝ)
    (hind : LinearIndependent ℚ (fun e : Fin n → Fin 3 =>
      ∏ i : Fin n, point i ^ (e i).val))
    (hq0 : ∀ dir i, (towerLine point dir (q i)).coeff 0 = 0)
    (hq1 : Function.Surjective (fun dir : Fin n → ℝ =>
      fun i : Fin n => (towerLine point dir (q i)).coeff 1))
    (f : HomogeneousPolynomial n) (hf : f ≠ 0) (hnormal : f ∈ normalSpan q d) :
    ∃ (dir : Fin n → ℝ) (k : ℕ), 3 * k ≤ d ∧ (towerLine point dir f).coeff k ≠ 0 := by
  classical
  obtain ⟨c, hc, hsum⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination ℚ).mp hnormal
  have hgraded : ∀ a ∈ c.support, a ∈ normalIndices d := hc
  have hcne : c.support.Nonempty := by
    by_contra hnone
    have hcz : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hnone)
    exact hf (by simpa [hcz] using hsum.symm)
  obtain ⟨a₀, ha₀, hmin⟩ := c.support.exists_min_image (fun a : NormalIndex n => a.2.degree) hcne
  let k := a₀.2.degree
  let coeffAt (a : NormalIndex n) : ℝ := (c a : ℝ) * ∏ i : Fin n, point i ^ a.1 (some i)
  let S : MvPolynomial (Fin n) ℝ :=
    ∑ a ∈ c.support.filter (fun a => a.2.degree = k), monomial a.2 (coeffAt a)
  have hkl : 3 * k ≤ d := by
    have hdegree := (hgraded a₀ ha₀).2
    change a₀.1.degree + 3 * k = d at hdegree
    omega
  have hS : S.IsHomogeneous k := by
    apply IsHomogeneous.sum
    exact fun a ha => isHomogeneous_monomial _ (mem_filter.mp ha).2
  have hSne : S ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (coeff a₀.2) hzero
    simp only [S, coeff_sum, coeff_monomial, coeff_zero] at hcoeff
    rw [← sum_filter] at hcoeff
    have filter_eq :
        (c.support.filter (fun a => a.2.degree = k)).filter (fun a => a.2 = a₀.2) =
          c.support.filter (fun a => a.2 = a₀.2) := by
      ext a
      simp only [mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, by simp only [k, h.2]⟩, h.2⟩
    rw [filter_eq] at hcoeff
    exact normalFiber_ne_zero point hind _ a₀.2
      (fun a ha => hgraded a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)
      c a₀ (mem_filter.mpr ⟨ha₀, rfl⟩) (Finsupp.mem_support_iff.mp ha₀) hcoeff
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, eval y S ≠ 0 := by
    by_contra! h
    exact hSne (hS.eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨dir, hdir⟩ := hq1 y
  have hdir_coeff (i : Fin n) : (towerLine point dir (q i)).coeff 1 = y i := congrFun hdir i
  refine ⟨dir, k, hkl, ?_⟩
  have hcoeff : (towerLine point dir f).coeff k = eval y S := by
    calc
      _ = ∑ a ∈ c.support, if a.2.degree = k then
          coeffAt a * ∏ i : Fin n, y i ^ a.2 i else 0 := by
        rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
          Polynomial.finsetSum_coeff]
        apply sum_congr rfl
        intro a ha
        have hcast : towerLine point dir (C (c a)) = Polynomial.C (c a : ℝ) :=
          by simp [towerLine, lineEval]
        rw [smul_eq_C_mul, map_mul, hcast, Polynomial.coeff_C_mul,
          normalAtom_lineCoeff q point dir (hq0 dir) a (hmin a ha)]
        simp_rw [hdir_coeff]
        split <;> simp [coeffAt, mul_assoc]
      _ = _ := by
        rw [← sum_filter]
        change _ = eval y (∑ a ∈ c.support.filter (fun a => a.2.degree = k), monomial a.2 (coeffAt a))
        rw [map_sum]
        apply sum_congr rfl
        intro a _
        rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  exact fun h => hy (hcoeff.symm.trans h)

theorem offDegree_single_none {n : ℕ} (a : ℕ) :
    offDegree (Finsupp.single (none : Option (Fin n)) a) = 0 := by
  classical
  simp [offDegree]

noncomputable def towerTail {n : ℕ} (p : Polynomial ℚ) (i : Fin n) : HomogeneousPolynomial n :=
  if hi : i.val + 1 < n then
    monomial (Finsupp.single (some (⟨i.val + 1, hi⟩ : Fin n)) 1 + Finsupp.single none 2) 1
  else
    -∑ r : Fin 3, monomial (Finsupp.single (some i) r.val + Finsupp.single none (3 - r.val))
      (p.coeff r.val)

noncomputable def towerRelation {n : ℕ} (p : Polynomial ℚ) (i : Fin n) :
    HomogeneousPolynomial n :=
  X (some i) ^ 3 - towerTail p i

theorem towerTail_support {n : ℕ} (p : Polynomial ℚ) (i : Fin n)
    (r : Option (Fin n) →₀ ℕ) (hr : r ∈ (towerTail p i).support) :
    r.degree = 3 ∧ offDegree r < 3 := by
  classical
  by_cases h : i.val + 1 < n
  · rw [towerTail, dif_pos h] at hr
    have he := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hr)
    rw [he, map_add, Finsupp.degree_single, Finsupp.degree_single, offDegree_add,
      offDegree_single_some, offDegree_single_none]
    decide
  · rw [towerTail, dif_neg h, support_neg] at hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
    have he := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hj)
    rw [he, map_add, Finsupp.degree_single, Finsupp.degree_single, offDegree_add,
      offDegree_single_some, offDegree_single_none]
    have hjlt := j.isLt
    omega

theorem monicCubic_expansion (p : Polynomial ℚ) (hm : p.Monic) (hd : p.natDegree = 3) :
    p = Polynomial.X ^ 3 +
      ∑ r : Fin 3, Polynomial.C (p.coeff r.val) * Polynomial.X ^ r.val := by
  ext k
  simp only [Polynomial.coeff_add, Fin.sum_univ_three,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ 3
  · have h3 : p.coeff 3 = 1 := by rw [← hd]; exact hm
    interval_cases k <;> simp [h3]
  · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hp0, show k ≠ 3 by omega, show k ≠ 2 by omega,
      show k ≠ 1 by omega, show k ≠ 0 by omega]

noncomputable def curve (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C a + Polynomial.C b * Polynomial.X

theorem curve_comp_coeff_zero (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (curve a b)).coeff 0 = p.eval a := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp [curve]

theorem curve_comp_coeff_one (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (curve a b)).coeff 1 = p.derivative.eval a * b := by
  have h1 : (p.comp (curve a b)).derivative.coeff 0 = (p.comp (curve a b)).coeff 1 := by
    rw [Polynomial.coeff_derivative]
    simp
  rw [← h1, Polynomial.derivative_comp]
  have hd : (curve a b).derivative = Polynomial.C b := by simp [curve]
  rw [hd, Polynomial.coeff_C_mul, curve_comp_coeff_zero, mul_comm]

@[simp] theorem towerLine_X_none {n : ℕ} (point dir : Fin n → ℝ) :
    towerLine point dir (X none) = 1 := by
  simp [towerLine, lineEval]

@[simp] theorem towerLine_X_some {n : ℕ} (point dir : Fin n → ℝ) (i : Fin n) :
    towerLine point dir (X (some i)) = curve (point i) (dir i) := by
  simp [towerLine, lineEval, curve]

theorem towerLine_monomial_pair {n : ℕ} (point dir : Fin n → ℝ) (i : Fin n)
    (r z : ℕ) (c : ℚ) :
    towerLine point dir (monomial (Finsupp.single (some i) r + Finsupp.single none z) c) =
      Polynomial.C (c : ℝ) * curve (point i) (dir i) ^ r := by
  rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
    towerLine_X_none, towerLine_X_some, one_pow, mul_one]
  simp [towerLine, lineEval]

theorem towerLine_relation_next {n : ℕ} (p : Polynomial ℚ) (point dir : Fin n → ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    towerLine point dir (towerRelation p i) =
      curve (point i) (dir i) ^ 3 -
        curve (point ⟨i.val + 1, hi⟩) (dir ⟨i.val + 1, hi⟩) := by
  rw [towerRelation, map_sub, map_pow, towerLine_X_some, towerTail, dif_pos hi,
    towerLine_monomial_pair]
  simp

theorem towerLine_relation_last {n : ℕ} (p : Polynomial ℚ) (hm : p.Monic)
    (hd : p.natDegree = 3) (point dir : Fin n → ℝ) (i : Fin n) (hi : ¬ i.val + 1 < n) :
    towerLine point dir (towerRelation p i) =
      (p.map (algebraMap ℚ ℝ)).comp (curve (point i) (dir i)) := by
  rw [towerRelation, map_sub, map_pow, towerLine_X_some, towerTail, dif_neg hi,
    map_neg, map_sum, sub_neg_eq_add]
  simp_rw [towerLine_monomial_pair]
  let ψ := (Polynomial.compRingHom (curve (point i) (dir i))).comp
    (Polynomial.mapRingHom (algebraMap ℚ ℝ))
  have he := congrArg ψ (monicCubic_expansion p hm hd)
  simp only [map_add, map_sum, map_mul, map_pow] at he
  simpa [ψ] using he.symm

noncomputable def towerDiagonal {n : ℕ} (p : Polynomial ℚ) (point : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if i.val + 1 < n then 3 * point i ^ 2 else p.derivative.aeval (point i)

theorem towerLine_relation_coeffs {n : ℕ} (p : Polynomial ℚ) (hm : p.Monic)
    (hd : p.natDegree = 3) (point dir : Fin n → ℝ)
    (hnext : ∀ i : Fin n, ∀ h : i.val + 1 < n, point i ^ 3 = point ⟨i.val + 1, h⟩)
    (hroot : ∀ i : Fin n, ¬ i.val + 1 < n → p.aeval (point i) = 0)
    (i : Fin n) :
    (towerLine point dir (towerRelation p i)).coeff 0 = 0 ∧
      (towerLine point dir (towerRelation p i)).coeff 1 =
        if h : i.val + 1 < n then
          towerDiagonal p point i * dir i - dir ⟨i.val + 1, h⟩
        else towerDiagonal p point i * dir i := by
  by_cases hi : i.val + 1 < n
  · rw [towerLine_relation_next p point dir i hi, dif_pos hi, towerDiagonal, if_pos hi]
    have hcubic : (Polynomial.X ^ 3 : Polynomial ℝ).comp (curve (point i) (dir i)) =
        curve (point i) (dir i) ^ 3 := by
      change Polynomial.compRingHom (curve (point i) (dir i)) (Polynomial.X ^ 3) = _
      rw [map_pow, Polynomial.coe_compRingHom_apply, Polynomial.X_comp]
    have h0 : ((curve (point i) (dir i)) ^ 3).coeff 0 = point i ^ 3 := by
      rw [← hcubic, curve_comp_coeff_zero, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : ((curve (point i) (dir i)) ^ 3).coeff 1 = 3 * point i ^ 2 * dir i := by
      rw [← hcubic, curve_comp_coeff_one, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      norm_num
    constructor
    · rw [Polynomial.coeff_sub, h0, hnext i hi]
      simp [curve]
    · rw [Polynomial.coeff_sub, h1]
      simp [curve]
  · rw [towerLine_relation_last p hm hd point dir i hi, dif_neg hi, towerDiagonal, if_neg hi]
    constructor
    · rw [curve_comp_coeff_zero, ← Polynomial.eval₂_eq_eval_map]
      exact hroot i hi
    · rw [curve_comp_coeff_one, Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map]
      rfl

noncomputable def backward (n : ℕ) (diag target : ℕ → ℝ) : ℕ → ℝ
  | 0 => target (n - 1) / diag (n - 1)
  | k + 1 => (target (n - (k + 2)) + backward n diag target k) / diag (n - (k + 2))

theorem triangular_surjective {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (fun v : Fin n → ℝ => fun i =>
      if h : i.val + 1 < n then d i * v i - v ⟨i.val + 1, h⟩ else d i * v i) := by
  intro y
  let D (j : ℕ) : ℝ := if h : j < n then d ⟨j, h⟩ else 0
  let Y (j : ℕ) : ℝ := if h : j < n then y ⟨j, h⟩ else 0
  let v (i : Fin n) : ℝ := backward n D Y (n - 1 - i.val)
  refine ⟨v, funext fun i => ?_⟩
  change (if h : i.val + 1 < n then d i * v i - v ⟨i.val + 1, h⟩ else d i * v i) = y i
  have hD : D i.val = d i := dif_pos i.isLt
  have hY : Y i.val = y i := dif_pos i.isLt
  by_cases h : i.val + 1 < n
  · have hs : n - 1 - i.val = (n - 1 - (i.val + 1)) + 1 := by omega
    have ht : n - ((n - 1 - (i.val + 1)) + 2) = i.val := by omega
    have hv : v i = (y i + v ⟨i.val + 1, h⟩) / d i := by
      change backward n D Y (n - 1 - i.val) = _
      rw [hs, backward, ht, hD, hY]
    rw [dif_pos h, hv, mul_div_cancel₀ _ (hd i), add_sub_cancel_right]
  · have hs : n - 1 - i.val = 0 := by omega
    have hi : n - 1 = i.val := by omega
    have hv : v i = y i / d i := by
      change backward n D Y (n - 1 - i.val) = _
      rw [hs, backward, hi, hD, hY]
    rw [dif_neg h, hv, mul_div_cancel₀ _ (hd i)]

theorem tower_has_low_line {n d : ℕ} (b : ℕ → ℝ) (hb : b 0 = 1)
    (hdeg : ∀ j < n, (minpoly ℚ (b (j + 1))).natDegree = 3 ^ (j + 1))
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j)
    (f : HomogeneousPolynomial n) (hfne : f ≠ 0) (hf : f.IsHomogeneous d) :
    ∃ (dir : Fin n → ℝ) (k : ℕ), 3 * k ≤ d ∧
      (towerLine (fun i : Fin n => b (n - i.val)) dir f).coeff k ≠ 0 := by
  let point (i : Fin n) := b (n - i.val)
  let p := minpoly ℚ (b 1)
  let q := towerRelation (n := n) p
  let tail := towerTail (n := n) p
  have htop : (minpoly ℚ (b n)).natDegree = 3 ^ n := by
    cases n with
    | zero =>
      rw [hb]
      have h := minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℝ) (1 : ℚ) (algebraMap ℚ ℝ).injective
      rw [show minpoly ℚ (1 : ℝ) = Polynomial.X - Polynomial.C (1 : ℚ) by
        simpa only [map_one] using h, Polynomial.natDegree_X_sub_C, pow_zero]
    | succ n => exact hdeg n (Nat.lt_succ_self _)
  have hind := tower_basis b hstep htop
  have hnorm := normalPolynomial q tail (fun i => by simp [q, tail, towerRelation])
    (towerTail_support p) f hf
  have hline : (∀ dir i, (towerLine point dir (q i)).coeff 0 = 0) ∧
      Function.Surjective (fun dir : Fin n → ℝ =>
        fun i : Fin n => (towerLine point dir (q i)).coeff 1) := by
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ i => Fin.elim0 i, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
    have hd : p.natDegree = 3 := by
      simpa [p] using hdeg 0 (Nat.pos_of_ne_zero hn)
    have hint : IsIntegral ℚ (b 1) := by
      by_contra hs
      have hzero := minpoly.eq_zero hs
      simp [p, hzero] at hd
    have hm : p.Monic := minpoly.monic hint
    have hnext (i : Fin n) (hi : i.val + 1 < n) :
        point i ^ 3 = point ⟨i.val + 1, hi⟩ := by
      have he := hstep (n - i.val - 1) (by omega) (by omega)
      have he1 : n - i.val - 1 + 1 = n - i.val := by omega
      have he2 : n - (i.val + 1) = n - i.val - 1 := by omega
      simpa [point, he1, he2] using he
    have hroot (i : Fin n) (hi : ¬ i.val + 1 < n) : p.aeval (point i) = 0 := by
      have hlast : n - i.val = 1 := by have hi' := i.isLt; omega
      rw [show point i = b 1 from congrArg b hlast]
      exact minpoly.aeval ℚ (b 1)
    have hpsep : p.Separable := (minpoly.irreducible hint).separable
    have hdiag (i : Fin n) : towerDiagonal p point i ≠ 0 := by
      by_cases hi : i.val + 1 < n
      · rw [towerDiagonal, if_pos hi]
        refine mul_ne_zero (by norm_num) (pow_ne_zero _ ?_)
        intro hz
        let r : Fin n → Fin 3 := fun j => if j = i then 1 else 0
        apply LinearIndependent.ne_zero r hind
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [r, point] using hz)
      · rw [towerDiagonal, if_neg hi]
        exact hpsep.aeval_derivative_ne_zero (hroot i hi)
    refine ⟨fun dir i => (towerLine_relation_coeffs p hm hd point dir hnext hroot i).1, ?_⟩
    have heq : (fun dir : Fin n → ℝ => fun i =>
        (towerLine point dir (q i)).coeff 1) =
        (fun dir : Fin n → ℝ => fun i =>
          if h : i.val + 1 < n then towerDiagonal p point i * dir i - dir ⟨i.val + 1, h⟩
          else towerDiagonal p point i * dir i) := by
      funext dir i
      exact (towerLine_relation_coeffs p hm hd point dir hnext hroot i).2
    rw [heq]
    exact triangular_surjective _ hdiag
  exact normalLine_nonzero q point hind hline.1 hline.2 f hfne hnorm

theorem cubicTower_multiplicity (n : ℕ) (b : ℕ → ℝ) (hb : b 0 = 1)
    (hdeg : ∀ j < n, (minpoly ℚ (b (j + 1))).natDegree = 3 ^ (j + 1))
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j)
    (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℤ) (hfne : f ≠ 0) (hf : f.IsHomogeneous d) :
    ∃ e ∈ (eval₂ (Int.castRingHom (MvPolynomial (Fin (n + 1)) ℝ))
      (fun i => X i + C (b (n - i.val))) f).support, 3 * e.degree ≤ d := by
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquivLast
  let Q : MvPolynomial (Fin (n + 1)) ℤ →+* HomogeneousPolynomial n :=
    (rename e).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ))
  have hQ : Function.Injective Q := (rename_injective e e.injective).comp
    (MvPolynomial.map_injective (Int.castRingHom ℚ)
      (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)))
  have hQf : (Q f).IsHomogeneous d := (hf.map _).rename_isHomogeneous
  obtain ⟨dir, k, hk, hline⟩ :=
    tower_has_low_line b hb hdeg hstep (Q f) (by simpa using hQ.ne hfne) hQf
  let T : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Fin (n + 1)) ℝ :=
    eval₂Hom (Int.castRingHom _) (fun i => X i + C (b (n - i.val)))
  let v (i : Fin (n + 1)) : ℝ := Option.elim (e i) 0 dir
  have hTf : (radialEval v).comp T = (towerLine (fun i : Fin n => b (n - i.val)) dir).comp Q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [T, radialEval, towerLine, lineEval, Q]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [T, radialEval, towerLine, lineEval, Q, v, e, hb]
      · simp [T, radialEval, towerLine, lineEval, Q, v, e, add_comm]
  have hn : (radialEval v (T f)).coeff k ≠ 0 := by
    change (((radialEval v).comp T) f).coeff k ≠ 0
    rw [hTf]
    exact hline
  obtain ⟨r, hr, hrd⟩ := support_of_radialCoeff (T f) v k hn
  exact ⟨r, hr, by simpa [hrd] using hk⟩

end CubicTower

theorem OMA.solution : OMA.R_mo_23163_R1.H1 := CubicTower.cubicTower_multiplicity
