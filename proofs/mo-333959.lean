import OMAStatements.S_mo_333959

/-!
# Proof of mo-333959: Polynomial equations parametrized by binary forms

Credit: @FransDevelopment

We prove that for any coprime binary-form parametrization
`f(u,v)^r + g(u,v)^2 = C * h(u,v)^2` (`C ∈ ℤ \ {0}`, `r ≥ 3`, `deg f = 2`,
`deg g = deg h = r`), the homogeneous binary form discriminants satisfy:
1. `∃ q : ℚ, q ≠ 0 ∧ Disc(f) = q^2 * C`;
2. `Disc(g) = (-1)^(r*(r-1)/2 + r - 1) * (r^r / 4^(r-1)) * Disc(f)^(r*(r-1)/2)`;
3. `Disc(h) = (-1)^(r*(r-1)/2) * (r^r / (4*C)^(r-1)) * Disc(f)^(r*(r-1)/2)`.
-/

namespace MO333959Proof

open OMA.S_mo_333959 Polynomial

/-! ### Section 0: Version-stable polynomial Finset helpers -/

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℂ) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne
    have hna : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [her, Finset.prod_insert hna]
    ring

private lemma multiset_bind_singleton {α β : Type*} (s : Multiset α) (f : α → β) :
    s.bind (fun a => ({f a} : Multiset β)) = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp

/-! ### Section 1: Basic properties of `evalForm` and `dehomog` -/

private lemma evalForm_one {d : ℕ} (c : Fin (d + 1) → ℂ) (u : ℂ) :
    evalForm c u 1 = (dehomog c).eval u := by
  unfold evalForm dehomog
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp

private lemma evalForm_zero_right {d : ℕ} (c : Fin (d + 1) → ℂ) (u : ℂ) :
    evalForm c u 0 = c 0 * u ^ d := by
  unfold evalForm
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
    simp [zero_pow hk0]
  · intro h
    exact absurd (Finset.mem_univ 0) h

private lemma evalForm_homog {d : ℕ} (c : Fin (d + 1) → ℂ) (t u v : ℂ) :
    evalForm c (t * u) (t * v) = t ^ d * evalForm c u v := by
  unfold evalForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hk : d - k.1 + k.1 = d := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
  rw [mul_pow, mul_pow]
  calc
    c k * (t ^ (d - k.1) * u ^ (d - k.1)) * (t ^ k.1 * v ^ k.1)
        = (t ^ (d - k.1) * t ^ k.1) * (c k * u ^ (d - k.1) * v ^ k.1) := by ring
    _ = t ^ (d - k.1 + k.1) * (c k * u ^ (d - k.1) * v ^ k.1) := by rw [← pow_add]
    _ = t ^ d * (c k * u ^ (d - k.1) * v ^ k.1) := by rw [hk]

private lemma evalForm_eq_pow_mul_dehomog {d : ℕ} (c : Fin (d + 1) → ℂ) (u v : ℂ) (hv : v ≠ 0) :
    evalForm c u v = v ^ d * (dehomog c).eval (u / v) := by
  have h1 : evalForm c (v * (u / v)) (v * 1) = v ^ d * evalForm c (u / v) 1 :=
    evalForm_homog c v (u / v) 1
  rw [mul_div_cancel₀ u hv, mul_one, evalForm_one] at h1
  exact h1

private lemma dehomog_coeff_eq {d : ℕ} (c : Fin (d + 1) → ℂ) (k : Fin (d + 1)) :
    (dehomog c).coeff (d - k.1) = c k := by
  unfold dehomog
  rw [coeff_finset_sum, Finset.sum_eq_single k]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hjk
    have hne : d - k.1 ≠ d - j.1 := by
      intro heq
      apply hjk
      apply Fin.ext
      have hk := Nat.le_of_lt_succ k.2
      have hj := Nat.le_of_lt_succ j.2
      omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro h
    exact absurd (Finset.mem_univ k) h

private lemma dehomog_coeff_of_gt {d : ℕ} (c : Fin (d + 1) → ℂ) {m : ℕ} (hm : d < m) :
    (dehomog c).coeff m = 0 := by
  unfold dehomog
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero ?_
  intro k _
  have hne : m ≠ d - k.1 := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

private lemma dehomog_natDegree_le {d : ℕ} (c : Fin (d + 1) → ℂ) :
    (dehomog c).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  exact dehomog_coeff_of_gt c hm

/-! ### Section 2: Multiset off-diagonal product and `binaryDisc` of linear products -/

private lemma multiset_offdiag_prod {ι : Type*} [DecidableEq ι] (I : Finset ι) (r : ι → ℂ) :
    let s := I.val.map r
    (s.map (fun x => ((s.erase x).map (fun y => x - y)).prod)).prod =
      ∏ i ∈ I, ∏ j ∈ I.erase i, (r i - r j) := by
  intro s
  by_cases hinj : Set.InjOn r (I : Set ι)
  · have hstep : ∀ i ∈ I,
        ((s.erase (r i)).map (fun y => r i - y)).prod = ∏ j ∈ I.erase i, (r i - r j) := by
      intro i hi
      have herase : s.erase (r i) = (I.erase i).val.map r := by
        have hI : i ::ₘ (I.erase i).val = I.val := Multiset.cons_erase hi
        dsimp only [s]
        rw [← hI, Multiset.map_cons, Multiset.erase_cons_head]
      rw [herase, Multiset.map_map]
      rfl
    dsimp only [s]
    rw [Multiset.map_map]
    change (I.val.map (fun i => (((I.val.map r).erase (r i)).map (fun y => r i - y)).prod)).prod = _
    rw [← Finset.prod_eq_multiset_prod]
    exact Finset.prod_congr rfl hstep
  · have hex : ∃ i ∈ I, ∃ j ∈ I, r i = r j ∧ i ≠ j := by
      by_contra hno
      apply hinj
      intro a ha b hb hrab
      by_contra hne
      exact hno ⟨a, ha, b, hb, hrab, hne⟩
    obtain ⟨i, hi, j, hj, hrij, hne⟩ := hex
    have hrhs : (∏ a ∈ I, ∏ b ∈ I.erase a, (r a - r b)) = 0 := by
      apply Finset.prod_eq_zero hi
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩)
      rw [hrij, sub_self]
    have hlhs : (s.map (fun x => ((s.erase x).map (fun y => x - y)).prod)).prod = 0 := by
      have hcnt : 2 ≤ s.count (r i) := by
        have hle_m : (i ::ₘ j ::ₘ 0 : Multiset ι) ≤ I.val := by
          have hj_er : j ∈ (I.erase i).val := Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩
          have h1 : j ::ₘ 0 ≤ (I.erase i).val := Multiset.singleton_le.mpr hj_er
          have h2 : i ::ₘ j ::ₘ 0 ≤ i ::ₘ (I.erase i).val := Multiset.cons_le_cons i h1
          rw [Finset.erase_val, Multiset.cons_erase hi] at h2
          exact h2
        have hmap : (i ::ₘ j ::ₘ 0 : Multiset ι).map r ≤ s := Multiset.map_le_map hle_m
        have hc1 : Multiset.count (r i) ((i ::ₘ j ::ₘ 0 : Multiset ι).map r) ≤ s.count (r i) :=
          Multiset.count_le_of_le (r i) hmap
        have hpair_map : ((i ::ₘ j ::ₘ 0 : Multiset ι).map r) = r i ::ₘ r i ::ₘ 0 := by
          simp [hrij]
        rw [hpair_map] at hc1
        simp only [Multiset.count_cons_self, Multiset.count_zero] at hc1
        exact hc1
      have hmem1 : r i ∈ s := Multiset.count_pos.mp (by omega)
      have hmem2 : r i ∈ s.erase (r i) := by
        rw [← Multiset.count_pos, Multiset.count_erase_self]
        omega
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      refine ⟨r i, hmem1, ?_⟩
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      exact ⟨r i, hmem2, sub_self (r i)⟩
    rw [hlhs, hrhs]

private lemma linear_poly_natDegree {a b : ℂ} (ha : a ≠ 0) :
    (C a * X + C b).natDegree = 1 := by
  have h1 : (C a * X).natDegree = 1 := natDegree_C_mul_X _ ha
  have h2 : (C b : Polynomial ℂ).natDegree < (C a * X).natDegree := by
    rw [h1, natDegree_C]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma linear_poly_leadingCoeff {a b : ℂ} (ha : a ≠ 0) :
    (C a * X + C b).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, linear_poly_natDegree ha]
  simp [Polynomial.coeff_C]

private lemma linear_poly_ne_zero {a b : ℂ} (ha : a ≠ 0) :
    (C a * X + C b : Polynomial ℂ) ≠ 0 := by
  intro h
  have := linear_poly_leadingCoeff (b := b) ha
  rw [h, Polynomial.leadingCoeff_zero] at this
  exact ha this.symm

private lemma linear_poly_roots {a b : ℂ} (ha : a ≠ 0) :
    (C a * X + C b).roots = {-b / a} := by
  have hfac : C a * X + C b = C a * (X - C (-b / a)) := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ (-b) ha, map_neg, sub_neg_eq_add]
  rw [hfac, Polynomial.roots_C_mul _ ha, Polynomial.roots_X_sub_C]

private lemma prod_linear_poly_props {ι : Type*} (I : Finset ι) (α β : ι → ℂ)
    (hα : ∀ i ∈ I, α i ≠ 0) :
    let P := ∏ i ∈ I, (C (α i) * X + C (β i))
    P ≠ 0 ∧ P.natDegree = I.card ∧ P.leadingCoeff = ∏ i ∈ I, α i ∧
      P.roots = I.val.map (fun i => -β i / α i) := by
  intro P
  have hne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => linear_poly_ne_zero (hα i hi))
  have hdeg : P.natDegree = I.card := by
    rw [Polynomial.natDegree_prod _ _ (fun i hi => linear_poly_ne_zero (hα i hi))]
    rw [Finset.sum_congr rfl (fun i hi => linear_poly_natDegree (hα i hi))]
    simp
  have hlc : P.leadingCoeff = ∏ i ∈ I, α i := by
    rw [Polynomial.leadingCoeff_prod]
    exact Finset.prod_congr rfl (fun i hi => linear_poly_leadingCoeff (hα i hi))
  have hroots : P.roots = I.val.map (fun i => -β i / α i) := by
    rw [Polynomial.roots_prod _ _ hne]
    have hcongr :
        (I.val.map (fun i => (C (α i) * X + C (β i)).roots)) =
          I.val.map (fun i => ({-β i / α i} : Multiset ℂ)) := by
      refine Multiset.map_congr rfl ?_
      intro i hi
      exact linear_poly_roots (hα i hi)
    have hbind : I.val.bind (fun i => (C (α i) * X + C (β i)).roots) =
        I.val.bind (fun i => ({-β i / α i} : Multiset ℂ)) := by
      rw [Multiset.bind, Multiset.bind, hcongr]
    rw [hbind, multiset_bind_singleton]
  exact ⟨hne, hdeg, hlc, hroots⟩

private lemma prod_div_cancel_offdiag {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (α β : ι → ℂ) (hα : ∀ i ∈ I, α i ≠ 0) :
    (∏ i ∈ I, α i) ^ (2 * (I.card - 1)) *
      (∏ i ∈ I, ∏ j ∈ I.erase i, ((-β i / α i) - (-β j / α j))) =
      ∏ i ∈ I, ∏ j ∈ I.erase i, (α i * β j - α j * β i) := by
  have hterm : ∀ i ∈ I, ∀ j ∈ I.erase i,
      α i * α j * ((-β i / α i) - (-β j / α j)) = α i * β j - α j * β i := by
    intro i hi j hj
    have hai := hα i hi
    have haj := hα j (Finset.mem_of_mem_erase hj)
    field_simp [hai, haj]
    ring
  rw [← Finset.prod_congr rfl (fun i hi => Finset.prod_congr rfl (fun j hj => hterm i hi j hj))]
  have hsplit :
      (∏ i ∈ I, ∏ j ∈ I.erase i, (α i * α j * ((-β i / α i) - (-β j / α j)))) =
        (∏ i ∈ I, ∏ j ∈ I.erase i, (α i * α j)) *
          (∏ i ∈ I, ∏ j ∈ I.erase i, ((-β i / α i) - (-β j / α j))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [hsplit]
  congr 1
  have h1 : (∏ i ∈ I, ∏ j ∈ I.erase i, (α i * α j)) =
      (∏ i ∈ I, α i ^ (I.card - 1)) * (∏ i ∈ I, ∏ j ∈ I.erase i, α j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi]
  have h2 : (∏ i ∈ I, ∏ j ∈ I.erase i, α j) = ∏ j ∈ I, α j ^ (I.card - 1) := by
    have hswap : (∏ i ∈ I, ∏ j ∈ I.erase i, α j) =
        ∏ i ∈ I, ∏ j ∈ I, (if j = i then (1 : ℂ) else α j) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [← Finset.mul_prod_erase I (fun j => if j = i then (1 : ℂ) else α j) hi]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hswap, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [← Finset.mul_prod_erase I (fun i => if j = i then (1 : ℂ) else α j) hj]
    simp only [↓reduceIte, one_mul]
    have hc : (∏ i ∈ I.erase j, (if j = i then (1 : ℂ) else α j)) =
        ∏ _i ∈ I.erase j, α j := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : j ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hc, Finset.prod_const, Finset.card_erase_of_mem hj]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_add, two_mul]

private lemma binaryDisc_of_prod_linear {d : ℕ} (hd : 2 ≤ d) (c : Fin (d + 1) → ℂ)
    (α β : Fin d → ℂ)
    (hprod : ∀ u v : ℂ, evalForm c u v = ∏ i : Fin d, (α i * u + β i * v)) :
    binaryDisc d c =
      (-1 : ℂ) ^ (d * (d - 1) / 2) *
        ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i) := by
  have hP : dehomog c = ∏ i : Fin d, (C (α i) * X + C (β i)) := by
    apply Polynomial.funext
    intro u
    rw [← evalForm_one, hprod u 1]
    simp [Polynomial.eval_prod]
  let Z : Finset (Fin d) := Finset.univ.filter (fun i => α i = 0)
  by_cases hZ0 : Z.card = 0
  · have hα : ∀ i : Fin d, α i ≠ 0 := by
      intro i hi
      have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    obtain ⟨hne, hdeg, hlc, hroots⟩ := prod_linear_poly_props Finset.univ α β (fun i _ => hα i)
    rw [← hP] at hne hdeg hlc hroots
    have hdeg_d : (dehomog c).natDegree = d := by simpa using hdeg
    unfold binaryDisc
    have hcond : dehomog c ≠ 0 ∧ ((dehomog c).natDegree = d ∨ (dehomog c).natDegree = d - 1) :=
      ⟨hne, Or.inl hdeg_d⟩
    rw [if_pos hcond, hdeg_d, hlc, hroots]
    dsimp only
    rw [multiset_offdiag_prod Finset.univ (fun i => -β i / α i)]
    have hexp : 2 * d - 2 = 2 * ((Finset.univ : Finset (Fin d)).card - 1) := by
      simp; omega
    have hmul :
        (∏ i : Fin d, α i) ^ (2 * d - 2) * (-1 : ℂ) ^ (d * (d - 1) / 2) *
          (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (-β i / α i - -β j / α j)) =
        (-1 : ℂ) ^ (d * (d - 1) / 2) *
          ((∏ i : Fin d, α i) ^ (2 * ((Finset.univ : Finset (Fin d)).card - 1)) *
            (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (-β i / α i - -β j / α j))) := by
      rw [hexp]; ring
    rw [hmul, prod_div_cancel_offdiag Finset.univ α β (fun i _ => hα i)]
  · by_cases hZ1 : Z.card = 1
    · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hZ1
      have hi₀_mem : i₀ ∈ Z := hi₀_eq ▸ Finset.mem_singleton_self i₀
      have hα0 : α i₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hα_ne : ∀ i ∈ Finset.univ.erase i₀, α i ≠ 0 := by
        intro i hi h0
        have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hi).1 hmem
      have hP_split : dehomog c =
          C (β i₀) * ∏ i ∈ Finset.univ.erase i₀, (C (α i) * X + C (β i)) := by
        rw [hP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hα0]
        simp
      by_cases hβ0 : β i₀ = 0
      · have hP0 : dehomog c = 0 := by rw [hP_split, hβ0, map_zero, zero_mul]
        have hlhs : binaryDisc d c = 0 := by unfold binaryDisc; simp [hP0]
        have hrhs : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i₀)
          have hne_er : (Finset.univ.erase i₀).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he
            have := congr_arg Finset.card he
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
              Finset.card_empty] at this
            omega
          obtain ⟨j, hj⟩ := hne_er
          apply Finset.prod_eq_zero hj
          simp [hα0, hβ0]
        rw [hlhs, hrhs, mul_zero]
      · let I := (Finset.univ : Finset (Fin d)).erase i₀
        obtain ⟨hneQ, hdegQ, hlcQ, hrootsQ⟩ := prod_linear_poly_props I α β hα_ne
        have hIcard : I.card = d - 1 := by
          simp [I, Finset.card_erase_of_mem]
        have hne : dehomog c ≠ 0 := by
          rw [hP_split]
          exact mul_ne_zero (Polynomial.C_ne_zero.mpr hβ0) hneQ
        have hdeg : (dehomog c).natDegree = d - 1 := by
          rw [hP_split, Polynomial.natDegree_C_mul hβ0, hdegQ, hIcard]
        have hlc : (dehomog c).leadingCoeff = β i₀ * ∏ i ∈ I, α i := by
          rw [hP_split, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlcQ]
        have hroots : (dehomog c).roots = I.val.map (fun i => -β i / α i) := by
          rw [hP_split, Polynomial.roots_C_mul _ hβ0, hrootsQ]
        unfold binaryDisc
        have hcond : dehomog c ≠ 0 ∧ ((dehomog c).natDegree = d ∨ (dehomog c).natDegree = d - 1) :=
          ⟨hne, Or.inr hdeg⟩
        rw [if_pos hcond, hdeg, hlc, hroots]
        dsimp only
        rw [multiset_offdiag_prod I (fun i => -β i / α i)]
        have hrhs_split :
            (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i)) =
              ((-1 : ℂ) ^ (d - 1) * (β i₀) ^ (2 * d - 2) * (∏ i ∈ I, α i) ^ 2) *
                (∏ i ∈ I, ∏ j ∈ I.erase i, (α i * β j - α j * β i)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hfirst :
              (∏ j ∈ I, (α i₀ * β j - α j * β i₀)) =
                (-1 : ℂ) ^ (d - 1) * β i₀ ^ (d - 1) * ∏ j ∈ I, α j := by
            have h1 : ∀ j ∈ I, α i₀ * β j - α j * β i₀ = (-1 : ℂ) * β i₀ * α j := by
              intro j _; rw [hα0]; ring
            rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_const, Finset.prod_const, hIcard]
          have hrest :
              (∏ i ∈ I, ∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i)) =
                (β i₀ ^ (d - 1) * ∏ i ∈ I, α i) *
                  (∏ i ∈ I, ∏ j ∈ I.erase i, (α i * β j - α j * β i)) := by
            have hinner : ∀ i ∈ I,
                (∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i)) =
                  (β i₀ * α i) * (∏ j ∈ I.erase i, (α i * β j - α j * β i)) := by
              intro i hi
              have hi₀_in : i₀ ∈ Finset.univ.erase i :=
                Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hi).1, Finset.mem_univ i₀⟩
              rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hi₀_in]
              have hset : (Finset.univ.erase i).erase i₀ = I.erase i := by
                ext x; simp [I, and_comm]
              rw [hset, hα0]
              ring_nf
            rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_const, hIcard]
          change (∏ j ∈ I, (α i₀ * β j - α j * β i₀)) *
              (∏ i ∈ I, ∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i)) = _
          rw [hfirst, hrest]
          have h2d : 2 * d - 2 = (d - 1) + (d - 1) := by omega
          rw [h2d, pow_add, sq]
          ring
        rw [hrhs_split, ← prod_div_cancel_offdiag I α β hα_ne]
        have hexp_tri : d * (d - 1) / 2 = (d - 1) * (d - 2) / 2 + (d - 1) := by
          have h2 : d * (d - 1) = (d - 1) * (d - 2) + 2 * (d - 1) := by
            zify [hd, (show 1 ≤ d by omega)]
            ring
          omega
        have hsign : (-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ (d - 1) =
            (-1 : ℂ) ^ ((d - 1) * (d - 1 - 1) / 2) := by
          have hsub : d - 1 - 1 = d - 2 := by omega
          rw [hsub, hexp_tri, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
        have hpow_α : (∏ i ∈ I, α i) ^ 2 * (∏ i ∈ I, α i) ^ (2 * (I.card - 1)) =
            (∏ i ∈ I, α i) ^ (2 * d - 2) := by
          rw [← pow_add, hIcard]
          congr 1
          omega
        rw [mul_pow]
        calc
          β i₀ ^ (2 * d - 2) * (∏ i ∈ I, α i) ^ (2 * d - 2) *
              (-1 : ℂ) ^ ((d - 1) * (d - 1 - 1) / 2) *
              (∏ i ∈ I, ∏ j ∈ I.erase i, (-β i / α i - -β j / α j))
              = (-1 : ℂ) ^ ((d - 1) * (d - 1 - 1) / 2) * β i₀ ^ (2 * d - 2) *
                  ((∏ i ∈ I, α i) ^ 2 * (∏ i ∈ I, α i) ^ (2 * (I.card - 1))) *
                  (∏ i ∈ I, ∏ j ∈ I.erase i, (-β i / α i - -β j / α j)) := by
                rw [hpow_α]; ring
          _ = (-1 : ℂ) ^ (d * (d - 1) / 2) *
                ((-1 : ℂ) ^ (d - 1) * β i₀ ^ (2 * d - 2) * (∏ i ∈ I, α i) ^ 2 *
                  ((∏ i ∈ I, α i) ^ (2 * (I.card - 1)) *
                    (∏ i ∈ I, ∏ j ∈ I.erase i, (-β i / α i - -β j / α j)))) := by
                rw [← hsign]; ring
    · -- Z.card ≥ 2
      have hZ2 : 2 ≤ Z.card := by omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
      have hα1 : α i₁ = 0 := (Finset.mem_filter.mp hi₁).2
      have hα2 : α i₂ = 0 := (Finset.mem_filter.mp hi₂).2
      have hrhs : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (α i * β j - α j * β i)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i₁)
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne12, Finset.mem_univ i₂⟩)
        simp [hα1, hα2]
      have hlhs : binaryDisc d c = 0 := by
        unfold binaryDisc
        have hcond : ¬ (dehomog c ≠ 0 ∧ ((dehomog c).natDegree = d ∨ (dehomog c).natDegree = d - 1)) := by
          rintro ⟨_, hdeg⟩
          have hle : (dehomog c).natDegree ≤ d - 2 := by
            rw [hP]
            have h1 : (∏ i : Fin d, (C (α i) * X + C (β i))).natDegree ≤
                ∑ i : Fin d, (C (α i) * X + C (β i)).natDegree :=
              Polynomial.natDegree_prod_le Finset.univ _
            have h2 : (∑ i : Fin d, (C (α i) * X + C (β i)).natDegree) ≤ d - Z.card := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => α i = 0)]
              have hzero : (∑ i ∈ Finset.univ.filter (fun i => α i = 0),
                  (C (α i) * X + C (β i)).natDegree) = 0 := by
                refine Finset.sum_eq_zero (fun i hi => ?_)
                have h0 : α i = 0 := (Finset.mem_filter.mp hi).2
                simp [h0]
              rw [hzero, zero_add]
              have hrest : (∑ i ∈ Finset.univ.filter (fun i => ¬ α i = 0),
                  (C (α i) * X + C (β i)).natDegree) ≤
                  (Finset.univ.filter (fun i => ¬ α i = 0)).card := by
                calc
                  _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => ¬ α i = 0), 1 := by
                    refine Finset.sum_le_sum (fun i hi => ?_)
                    have hne : α i ≠ 0 := (Finset.mem_filter.mp hi).2
                    rw [linear_poly_natDegree hne]
                  _ = _ := by simp
              have hcard_compl : (Finset.univ.filter (fun i => ¬ α i = 0)).card = d - Z.card := by
                have hsum := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin d))) (p := fun i => α i = 0)
                simp only [Finset.card_fin] at hsum
                dsimp only [Z]
                omega
              omega
            omega
          omega
        simp [hcond]
      rw [hlhs, hrhs, mul_zero]

/-! ### Section 3: Discriminant of `A * L₁^r + B * L₂^r` -/

private lemma exists_pow_eq (r : ℕ) (hr : 0 < r) (z : ℂ) : ∃ w : ℂ, w ^ r = z := by
  by_cases hz : z = 0
  · exact ⟨0, by rw [hz, zero_pow (Nat.ne_of_gt hr)]⟩
  · refine ⟨Complex.exp (Complex.log z / (r : ℂ)), ?_⟩
    rw [← Complex.exp_nat_mul]
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
    rw [mul_div_cancel₀ _ hr0, Complex.exp_log hz]

private lemma root_of_unity_pow_eq_one (r : ℕ) (hr : 0 < r) (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ k) ^ r = 1 := by
  rw [← pow_mul, mul_comm k r, pow_mul]
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ r = 1 := by
    rw [← Complex.exp_nat_mul]
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
    rw [mul_div_cancel₀ _ hr0, Complex.exp_two_pi_mul_I]
  rw [h1, one_pow]

private lemma root_of_unity_inj (r : ℕ) (hr : 0 < r) :
    Function.Injective (fun k : Fin r => Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ k.1) := by
  intro j k hjk
  dsimp only at hjk
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hjk
  obtain ⟨m, hm⟩ := hjk
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  have h1 : ((j.1 : ℂ) - (k.1 : ℂ)) / (r : ℂ) * (2 * Real.pi * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hm
  have h2 : ((j.1 : ℂ) - (k.1 : ℂ)) / (r : ℂ) = (m : ℂ) := mul_right_cancel₀ hpi h1
  have h3 : (j.1 : ℂ) - (k.1 : ℂ) = (m : ℂ) * (r : ℂ) := by
    rwa [div_eq_iff hr0] at h2
  have h4 : (j.1 : ℤ) - (k.1 : ℤ) = m * (r : ℤ) := by
    exact_mod_cast h3
  have hj := j.2
  have hk := k.2
  have hm0 : m = 0 := by
    by_contra hmne
    rcases lt_or_gt_of_ne hmne with hlt | hgt
    · have : m * (r : ℤ) ≤ -(r : ℤ) := by nlinarith
      omega
    · have : (r : ℤ) ≤ m * (r : ℤ) := by nlinarith
      omega
  rw [hm0, zero_mul, sub_eq_zero] at h4
  exact Fin.ext (by exact_mod_cast h4)

private lemma X_pow_sub_one_eq_prod (r : ℕ) (hr : 0 < r) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
    (X : Polynomial ℂ) ^ r - 1 = ∏ k : Fin r, (X - C (ζ ^ k.1)) := by
  intro ζ
  let P : Polynomial ℂ := X ^ r - 1
  let Q : Polynomial ℂ := ∏ k : Fin r, (X - C (ζ ^ k.1))
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hr)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
  have hP_deg : P.natDegree = r := by
    dsimp only [P]
    rw [← map_one C, Polynomial.natDegree_X_pow_sub_C]
  have hQ_deg : Q.natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
    rw [Finset.sum_congr rfl (fun k _ => Polynomial.natDegree_X_sub_C (ζ ^ k.1))]
    simp
  have hdiv : Q ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C (root_of_unity_inj r hr) hij
    · intro k _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      dsimp only [ζ]
      rw [root_of_unity_pow_eq_one r hr k.1, sub_self]
  obtain ⟨R, hR⟩ := hdiv
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hP_monic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have := congr_arg Polynomial.natDegree hR
    rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at this
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have := congr_arg Polynomial.leadingCoeff hR
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hR1 : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    rw [Polynomial.leadingCoeff, hR_deg] at hR_lc
    rw [hR_lc, map_one]
  change P = Q
  rw [hR, hR1, mul_one]

private lemma sub_pow_eq_prod (r : ℕ) (hr : 0 < r) (X Y : ℂ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
    X ^ r - Y ^ r = ∏ k : Fin r, (X - ζ ^ k.1 * Y) := by
  intro ζ
  by_cases hY : Y = 0
  · subst hY
    simp [zero_pow (Nat.ne_of_gt hr)]
  · have hpoly := congr_arg (Polynomial.eval (X / Y)) (X_pow_sub_one_eq_prod r hr)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hpoly
    have hmul := congr_arg (fun t => Y ^ r * t) hpoly
    have hlhs : Y ^ r * ((X / Y) ^ r - 1) = X ^ r - Y ^ r := by
      rw [mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ X hY]
    have hrhs : Y ^ r * ∏ k : Fin r, (X / Y - ζ ^ k.1) = ∏ k : Fin r, (X - ζ ^ k.1 * Y) := by
      have hYr : Y ^ r = ∏ _k : Fin r, Y := by simp
      rw [hYr, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [mul_sub, mul_div_cancel₀ X hY, mul_comm Y]
    rw [hlhs, hrhs] at hmul
    exact hmul

private lemma root_of_unity_offdiag_prod (r : ℕ) (hr : 1 ≤ r) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
    (∏ j : Fin r, ∏ k ∈ Finset.univ.erase j, (ζ ^ j.1 - ζ ^ k.1)) =
      (-1 : ℂ) ^ (r - 1) * (r : ℂ) ^ r := by
  intro ζ
  have hr0 : 0 < r := by omega
  have hpoly := X_pow_sub_one_eq_prod r hr0
  have hderiv : ∀ j : Fin r,
      (∏ k ∈ Finset.univ.erase j, (ζ ^ j.1 - ζ ^ k.1)) = (r : ℂ) * (ζ ^ j.1) ^ (r - 1) := by
    intro j
    have hd := congr_arg Polynomial.derivative hpoly
    have hdlhs : Polynomial.derivative ((X : Polynomial ℂ) ^ r - 1) = C (r : ℂ) * X ^ (r - 1) := by
      simp [Polynomial.derivative_X_pow]
    have hdrhs : Polynomial.derivative (∏ k : Fin r, (X - C (ζ ^ k.1))) =
        ∑ k : Fin r, ∏ l ∈ Finset.univ.erase k, (X - C (ζ ^ l.1)) := by
      rw [derivative_finset_prod]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Polynomial.derivative_X_sub_C, one_mul]
    rw [hdlhs, hdrhs] at hd
    have hev := congr_arg (Polynomial.eval (ζ ^ j.1)) hd
    rw [eval_finset_sum] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub] at hev
    rw [Finset.sum_eq_single j] at hev
    · exact hev.symm
    · intro k _ hkj
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩)
      exact sub_self _
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [Finset.prod_congr rfl (fun j _ => hderiv j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, Finset.prod_pow]
  have hprod_ζ : (∏ j : Fin r, ζ ^ j.1) = (-1 : ℂ) ^ (r - 1) := by
    have hev0 := congr_arg (Polynomial.eval 0) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C, zero_pow (Nat.ne_of_gt hr0), zero_sub] at hev0
    have h1 : (∏ k : Fin r, (-ζ ^ k.1)) = (-1 : ℂ) ^ r * ∏ k : Fin r, ζ ^ k.1 := by
      have hneg : ∀ k : Fin r, -ζ ^ k.1 = (-1 : ℂ) * ζ ^ k.1 := fun _ => by ring
      rw [Finset.prod_congr rfl (fun k _ => hneg k), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin]
    rw [h1] at hev0
    have hr1 : r = (r - 1) + 1 := by omega
    have hmul := congr_arg (fun t => (-1 : ℂ) ^ r * t) hev0
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hlhs : (-1 : ℂ) ^ r * (-1 : ℂ) = (-1 : ℂ) ^ (r - 1) := by
      conv_lhs => rw [hr1, pow_succ]
      ring
    rw [hlhs, ← mul_assoc, hsq, one_mul] at hmul
    exact hmul.symm
  rw [hprod_ζ, ← pow_mul]
  have hpar : (-1 : ℂ) ^ ((r - 1) * (r - 1)) = (-1 : ℂ) ^ (r - 1) := by
    rcases Nat.even_or_odd (r - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm]
      have h1 : (m + m) * (m + m) = 2 * (2 * m * m) := by ring
      have h2 : m + m = 2 * m := by ring
      rw [h1, h2, pow_mul, pow_mul]
      norm_num
    · rw [hm]
      have h1 : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
      rw [h1, pow_succ, pow_succ, pow_mul, pow_mul]
      norm_num
  rw [hpar, mul_comm]

private lemma binaryDisc_two_powers {r : ℕ} (hr : 2 ≤ r) (c : Fin (r + 1) → ℂ)
    (A B a₁ b₁ a₂ b₂ : ℂ)
    (hform : ∀ u v : ℂ,
      evalForm c u v = A * (a₁ * u + b₁ * v) ^ r + B * (a₂ * u + b₂ * v) ^ r) :
    binaryDisc r c =
      (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r *
        A ^ (r - 1) * B ^ (r - 1) * ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by
  have hr0 : 0 < r := by omega
  obtain ⟨a₀, ha₀⟩ := exists_pow_eq r hr0 A
  obtain ⟨b₀, hb₀⟩ := exists_pow_eq r hr0 (-B)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  let α : Fin r → ℂ := fun k => a₀ * a₁ - b₀ * ζ ^ k.1 * a₂
  let β : Fin r → ℂ := fun k => a₀ * b₁ - b₀ * ζ ^ k.1 * b₂
  have hprod : ∀ u v : ℂ, evalForm c u v = ∏ k : Fin r, (α k * u + β k * v) := by
    intro u v
    rw [hform u v]
    have hsub : A * (a₁ * u + b₁ * v) ^ r + B * (a₂ * u + b₂ * v) ^ r =
        (a₀ * (a₁ * u + b₁ * v)) ^ r - (b₀ * (a₂ * u + b₂ * v)) ^ r := by
      rw [mul_pow, mul_pow, ha₀, hb₀]; ring
    rw [hsub, sub_pow_eq_prod r hr0]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    dsimp only [α, β]
    ring
  rw [binaryDisc_of_prod_linear hr c α β hprod]
  have hdet : ∀ j k : Fin r,
      α j * β k - α k * β j = (a₀ * b₀ * (a₁ * b₂ - a₂ * b₁)) * (ζ ^ j.1 - ζ ^ k.1) := by
    intro j k
    dsimp only [α, β]
    ring
  have hprod_det :
      (∏ j : Fin r, ∏ k ∈ Finset.univ.erase j, (α j * β k - α k * β j)) =
        (a₀ * b₀ * (a₁ * b₂ - a₂ * b₁)) ^ (r * (r - 1)) *
          (∏ j : Fin r, ∏ k ∈ Finset.univ.erase j, (ζ ^ j.1 - ζ ^ k.1)) := by
    rw [Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun k _ => hdet j k))]
    have h1 : ∀ j : Fin r,
        (∏ k ∈ Finset.univ.erase j, ((a₀ * b₀ * (a₁ * b₂ - a₂ * b₁)) * (ζ ^ j.1 - ζ ^ k.1))) =
          (a₀ * b₀ * (a₁ * b₂ - a₂ * b₁)) ^ (r - 1) *
            (∏ k ∈ Finset.univ.erase j, (ζ ^ j.1 - ζ ^ k.1)) := by
      intro j
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_fin]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, ← pow_mul, mul_comm (r - 1) r]
  rw [hprod_det, root_of_unity_offdiag_prod r (by omega)]
  have hpow_const :
      (a₀ * b₀ * (a₁ * b₂ - a₂ * b₁)) ^ (r * (r - 1)) =
        A ^ (r - 1) * (-B) ^ (r - 1) * ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by
    rw [mul_pow, mul_pow, pow_mul, pow_mul, ha₀, hb₀]
    congr 1
    rw [← pow_mul]
    congr 1
    have heven : Even (r * (r - 1)) := Nat.even_mul_pred_self r
    obtain ⟨m, hm⟩ := heven
    omega
  rw [hpow_const]
  have hnegB : (-B) ^ (r - 1) * (-1 : ℂ) ^ (r - 1) = B ^ (r - 1) := by
    rw [← mul_pow]; congr 1; ring
  calc
    (-1 : ℂ) ^ (r * (r - 1) / 2) *
        (A ^ (r - 1) * (-B) ^ (r - 1) * ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) *
          ((-1 : ℂ) ^ (r - 1) * (r : ℂ) ^ r))
        = (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r * A ^ (r - 1) *
            ((-B) ^ (r - 1) * (-1 : ℂ) ^ (r - 1)) *
            ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by ring
    _ = _ := by rw [hnegB]

/-! ### Section 4: Factorization of `f^r = (s*h + g)(s*h - g)` over `ℂ` -/

private lemma exists_nontrivial_root_of_form {d : ℕ} (hd : 1 ≤ d) (c : Fin (d + 1) → ℂ) :
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ evalForm c u v = 0 := by
  by_cases hc0 : c 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rw [evalForm_zero_right, hc0, zero_mul]
  · have hdeg : (dehomog c).natDegree = d := by
      apply le_antisymm (dehomog_natDegree_le c)
      apply Polynomial.le_natDegree_of_ne_zero
      have := dehomog_coeff_eq c 0
      simpa using (this.symm ▸ hc0)
    have hne : dehomog c ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
    have hpos : 0 < (dehomog c).degree := by
      rw [Polynomial.degree_eq_natDegree hne, hdeg]
      exact_mod_cast (by omega : 0 < d)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (dehomog c) (ne_of_gt hpos)
    refine ⟨x, 1, Or.inr one_ne_zero, ?_⟩
    rw [evalForm_one]
    exact hx

private lemma polynomial_eq_leadingCoeff_mul_prod_roots (P : Polynomial ℂ) (hP : P ≠ 0) :
    P = C P.leadingCoeff * (P.roots.map (fun a => X - C a)).prod := by
  let Q : Polynomial ℂ := (P.roots.map (fun a => X - C a)).prod
  have hdiv : Q ∣ P := Polynomial.prod_multiset_X_sub_C_dvd P
  obtain ⟨R, hR⟩ := hdiv
  have hQ_monic : Q.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hQ_deg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_multiset_prod_of_monic (P.roots.map (fun a => X - C a)) (by
      intro f hf
      rw [Multiset.mem_map] at hf
      obtain ⟨a, _, rfl⟩ := hf
      exact Polynomial.monic_X_sub_C a)]
    have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hsum : (P.roots.map (fun a => (X - C a : Polynomial ℂ).natDegree)).sum = P.roots.card := by
      have h1 : P.roots.map (fun a => (X - C a : Polynomial ℂ).natDegree) =
          P.roots.map (fun _ => 1) := by
        refine Multiset.map_congr rfl (fun a _ => Polynomial.natDegree_X_sub_C a)
      rw [h1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    rw [Multiset.map_map]
    change (P.roots.map (fun a => (X - C a : Polynomial ℂ).natDegree)).sum = P.natDegree
    rw [hsum, hcard]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hP hR
  have hR_deg : R.natDegree = 0 := by
    have := congr_arg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at this
    omega
  have hR_lc : R.leadingCoeff = P.leadingCoeff := by
    have := congr_arg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hR_eq : R = C P.leadingCoeff := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    rw [Polynomial.leadingCoeff, hR_deg] at hR_lc
    rw [hR_lc]
  exact hR.trans (by rw [hR_eq, mul_comm])

private lemma polynomial_eq_C_mul_pow_of_roots_replicate (P : Polynomial ℂ) (x : ℂ) (r : ℕ)
    (hP : P ≠ 0) (hroots : P.roots = Multiset.replicate r x) :
    P = C P.leadingCoeff * (X - C x) ^ r := by
  have hfac := polynomial_eq_leadingCoeff_mul_prod_roots P hP
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at hfac
  exact hfac

private lemma factor_parametrization {r : ℕ} (hr : 3 ≤ r) (s : ℂ) (hs : s ≠ 0)
    (f : Fin 3 → ℂ) (g h : Fin (r + 1) → ℂ)
    (hEq : ∀ u v : ℂ, evalForm f u v ^ r + evalForm g u v ^ 2 = s ^ 2 * evalForm h u v ^ 2)
    (hCop : ∀ u v : ℂ, evalForm g u v = 0 → evalForm h u v = 0 → u = 0 ∧ v = 0) :
    ∃ (a₁ b₁ a₂ b₂ α β : ℂ),
      a₁ * b₂ - a₂ * b₁ ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ α * β = 1 ∧
      (∀ u v : ℂ, evalForm f u v = (a₁ * u + b₁ * v) * (a₂ * u + b₂ * v)) ∧
      (∀ u v : ℂ, s * evalForm h u v + evalForm g u v = α * (a₁ * u + b₁ * v) ^ r) ∧
      (∀ u v : ℂ, s * evalForm h u v - evalForm g u v = β * (a₂ * u + b₂ * v) ^ r) := by
  let F := dehomog f
  let G := dehomog g
  let H := dehomog h
  let P₁ := C s * H + G
  let P₂ := C s * H - G
  have hpoly_eq : F ^ r = P₁ * P₂ := by
    apply Polynomial.funext
    intro u
    simp only [F, G, H, P₁, P₂, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C, ← evalForm_one]
    have he := hEq u 1
    linear_combination he
  have hno_common : ∀ x : ℂ, P₁.eval x = 0 → P₂.eval x = 0 → False := by
    intro x h1 h2
    simp only [P₁, P₂, G, H, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, ← evalForm_one] at h1 h2
    have hH0 : evalForm h x 1 = 0 := by
      have hsum : 2 * s * evalForm h x 1 = 0 := by linear_combination h1 + h2
      have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs
      exact (mul_eq_zero.mp hsum).resolve_left h2s
    have hG0 : evalForm g x 1 = 0 := by linear_combination h1 - s * hH0
    exact one_ne_zero (hCop x 1 hG0 hH0).2
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv, hh0⟩ := exists_nontrivial_root_of_form (by omega : 1 ≤ r) h
    have hg0 : evalForm g u v = 0 := by
      by_cases hv : v = 0
      · subst hv
        have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
        have hch : h 0 = 0 := by
          rw [evalForm_zero_right] at hh0
          exact (mul_eq_zero.mp hh0).resolve_right (pow_ne_zero r hu)
        have hcg : g 0 = 0 := by
          have := congr_arg (fun p : Polynomial ℂ => p.coeff r) h0
          simp only [P₁, G, H, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_zero] at this
          have h1 := dehomog_coeff_eq g 0
          have h2 := dehomog_coeff_eq h 0
          simp only [Fin.val_zero, Nat.sub_zero] at h1 h2
          rw [h1, h2, hch, mul_zero, zero_add] at this
          exact this
        rw [evalForm_zero_right, hcg, zero_mul]
      · have hev := congr_arg (Polynomial.eval (u / v)) h0
        simp only [P₁, G, H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_zero] at hev
        rw [evalForm_eq_pow_mul_dehomog h u v hv] at hh0
        have hH0 : (dehomog h).eval (u / v) = 0 :=
          (mul_eq_zero.mp hh0).resolve_left (pow_ne_zero r hv)
        rw [hH0, mul_zero, zero_add] at hev
        rw [evalForm_eq_pow_mul_dehomog g u v hv, hev, mul_zero]
    have := hCop u v hg0 hh0
    rcases huv with hu | hv
    · exact hu this.1
    · exact hv this.2
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv, hh0⟩ := exists_nontrivial_root_of_form (by omega : 1 ≤ r) h
    have hg0 : evalForm g u v = 0 := by
      by_cases hv : v = 0
      · subst hv
        have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
        have hch : h 0 = 0 := by
          rw [evalForm_zero_right] at hh0
          exact (mul_eq_zero.mp hh0).resolve_right (pow_ne_zero r hu)
        have hcg : g 0 = 0 := by
          have := congr_arg (fun p : Polynomial ℂ => p.coeff r) h0
          simp only [P₂, G, H, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_zero] at this
          have h1 := dehomog_coeff_eq g 0
          have h2 := dehomog_coeff_eq h 0
          simp only [Fin.val_zero, Nat.sub_zero] at h1 h2
          rw [h1, h2, hch, mul_zero, zero_sub, neg_eq_zero] at this
          exact this
        rw [evalForm_zero_right, hcg, zero_mul]
      · have hev := congr_arg (Polynomial.eval (u / v)) h0
        simp only [P₂, G, H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_zero] at hev
        rw [evalForm_eq_pow_mul_dehomog h u v hv] at hh0
        have hH0 : (dehomog h).eval (u / v) = 0 :=
          (mul_eq_zero.mp hh0).resolve_left (pow_ne_zero r hv)
        rw [hH0, mul_zero, zero_sub, neg_eq_zero] at hev
        rw [evalForm_eq_pow_mul_dehomog g u v hv, hev, mul_zero]
    have := hCop u v hg0 hh0
    rcases huv with hu | hv
    · exact hu this.1
    · exact hv this.2
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpoly_eq
    exact mul_ne_zero hP₁_ne hP₂_ne hpoly_eq.symm
  have hP₁_le : P₁.natDegree ≤ r := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (dehomog_natDegree_le g))
    exact le_trans (Polynomial.natDegree_C_mul_le s H) (dehomog_natDegree_le h)
  have hP₂_le : P₂.natDegree ≤ r := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (dehomog_natDegree_le g))
    exact le_trans (Polynomial.natDegree_C_mul_le s H) (dehomog_natDegree_le h)
  have hF_le : F.natDegree ≤ 2 := dehomog_natDegree_le f
  have hdeg_sum : r * F.natDegree = P₁.natDegree + P₂.natDegree := by
    have := congr_arg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hP₁_ne hP₂_ne] at this
    exact this
  have hone_r : P₁.natDegree = r ∨ P₂.natDegree = r := by
    have hc_or : P₁.coeff r ≠ 0 ∨ P₂.coeff r ≠ 0 := by
      by_contra hboth
      have h1 : P₁.coeff r = 0 := by by_contra hc; exact hboth (Or.inl hc)
      have h2 : P₂.coeff r = 0 := by by_contra hc; exact hboth (Or.inr hc)
      simp only [P₁, P₂, G, H, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul] at h1 h2
      have hcg := dehomog_coeff_eq g 0
      have hch := dehomog_coeff_eq h 0
      simp only [Fin.val_zero, Nat.sub_zero] at hcg hch
      rw [hcg, hch] at h1 h2
      have hh0 : h 0 = 0 := by
        have hsum : 2 * s * h 0 = 0 := by linear_combination h1 + h2
        exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hs)
      have hg0 : g 0 = 0 := by linear_combination h1 - s * hh0
      have := hCop 1 0 (by rw [evalForm_zero_right, hg0, zero_mul])
        (by rw [evalForm_zero_right, hh0, zero_mul])
      exact one_ne_zero this.1
    rcases hc_or with h1 | h2
    · exact Or.inl (le_antisymm hP₁_le (Polynomial.le_natDegree_of_ne_zero h1))
    · exact Or.inr (le_antisymm hP₂_le (Polynomial.le_natDegree_of_ne_zero h2))
  have hhomog_eq : ∀ {d : ℕ} (c : Fin (d + 1) → ℂ) (A' : ℂ → ℂ → ℂ),
      (∀ t u v, A' (t * u) (t * v) = t ^ d * A' u v) →
      (∀ u, evalForm c u 1 = A' u 1) →
      (∀ u, evalForm c u 0 = A' u 0) →
      ∀ u v, evalForm c u v = A' u v := by
    intro d c A' hAh h1 h0 u v
    by_cases hv : v = 0
    · subst hv; exact h0 u
    · have hc := evalForm_homog c v (u / v) 1
      have ha := hAh v (u / v) 1
      rw [mul_div_cancel₀ u hv, mul_one] at hc ha
      rw [hc, ha, h1]
  have hF_pos : 1 ≤ F.natDegree := by
    by_contra h0
    have hF0 : F.natDegree = 0 := by omega
    rw [hF0, mul_zero] at hdeg_sum
    rcases hone_r with h1 | h2 <;> omega
  rcases (by omega : F.natDegree = 1 ∨ F.natDegree = 2) with hF1 | hF2
  · -- Case F.natDegree = 1
    rw [hF1, mul_one] at hdeg_sum
    have hF_lin : ∃ a₂ b₂ : ℂ, a₂ ≠ 0 ∧ F = C a₂ * X + C b₂ := by
      refine ⟨F.coeff 1, F.coeff 0, ?_, ?_⟩
      · rw [← hF1, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hF_ne
      · ext n
        rcases n with _ | _ | n
        · simp [Polynomial.coeff_X, Polynomial.coeff_C]
        · simp [Polynomial.coeff_C]
        · have hgt : F.natDegree < n + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    obtain ⟨a₂, b₂, ha₂, hF_eq⟩ := hF_lin
    have hf_form : ∀ u v : ℂ, evalForm f u v = v * (a₂ * u + b₂ * v) := by
      refine hhomog_eq f (fun u v => v * (a₂ * u + b₂ * v)) (fun t u v => by ring) ?_ ?_
      · intro u
        rw [evalForm_one]
        change F.eval u = 1 * (a₂ * u + b₂ * 1)
        rw [hF_eq]; simp
      · intro u
        have hf0 : f 0 = 0 := by
          have := dehomog_coeff_eq f 0
          simp only [Fin.val_zero, Nat.sub_zero] at this
          rw [← this]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < 2)
        rw [evalForm_zero_right, hf0, zero_mul, zero_mul]
    have hhom_pow : ∀ (c₀ p q : ℂ) (t u v : ℂ),
        c₀ * (p * (t * u) + q * (t * v)) ^ r = t ^ r * (c₀ * (p * u + q * v) ^ r) := by
      intro c₀ p q t u v
      have hlin : p * (t * u) + q * (t * v) = t * (p * u + q * v) := by ring
      rw [hlin, mul_pow]
      ring
    rcases hone_r with hP₁r | hP₂r
    · -- P₁.natDegree = r, P₂.natDegree = 0
      have hP₂0 : P₂.natDegree = 0 := by omega
      obtain ⟨β, hP₂_eq⟩ := Polynomial.natDegree_eq_zero.mp hP₂0
      have hβ : β ≠ 0 := fun h => hP₂_ne (by rw [← hP₂_eq, h, map_zero])
      have hP₁_eq : P₁ = C β⁻¹ * F ^ r := by
        have h1 : C β * P₁ = F ^ r := by rw [hP₂_eq, mul_comm, hpoly_eq]
        calc
          P₁ = C β⁻¹ * (C β * P₁) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hβ, map_one, one_mul]
          _ = C β⁻¹ * F ^ r := by rw [h1]
      refine ⟨a₂, b₂, 0, 1, β⁻¹, β, by simp [ha₂], inv_ne_zero hβ, hβ, inv_mul_cancel₀ hβ, ?_, ?_, ?_⟩
      · intro u v; rw [hf_form u v]; ring
      · let c₁ : Fin (r + 1) → ℂ := fun k => s * h k + g k
        have hev1 : ∀ u v, evalForm c₁ u v = s * evalForm h u v + evalForm g u v := by
          intro u v
          simp only [evalForm, c₁, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        have hde1 : dehomog c₁ = P₁ := by
          apply Polynomial.funext; intro u
          rw [← evalForm_one, hev1 u 1]
          simp [P₁, G, H, evalForm_one]
        intro u v
        rw [← hev1 u v]
        refine hhomog_eq c₁ (fun u v => β⁻¹ * (a₂ * u + b₂ * v) ^ r) (hhom_pow β⁻¹ a₂ b₂) ?_ ?_ u v
        · intro u; rw [evalForm_one, hde1, hP₁_eq, hF_eq]; simp
        · intro u
          have hc1_0 : c₁ 0 = β⁻¹ * a₂ ^ r := by
            have := dehomog_coeff_eq c₁ 0
            simp only [Fin.val_zero, Nat.sub_zero] at this
            rw [← this, hde1, hP₁_eq, hF_eq]
            have hdeg1 : (C β⁻¹ * (C a₂ * X + C b₂) ^ r).natDegree = r := by
              rw [Polynomial.natDegree_C_mul (inv_ne_zero hβ), Polynomial.natDegree_pow,
                linear_poly_natDegree ha₂, mul_one]
            have hcoeff_eq : (C β⁻¹ * (C a₂ * X + C b₂) ^ r).coeff r =
                (C β⁻¹ * (C a₂ * X + C b₂) ^ r).leadingCoeff := by
              rw [Polynomial.leadingCoeff, hdeg1]
            rw [hcoeff_eq, Polynomial.leadingCoeff_mul,
              Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, linear_poly_leadingCoeff ha₂]
          rw [evalForm_zero_right, hc1_0]; ring
      · let c₂ : Fin (r + 1) → ℂ := fun k => s * h k - g k
        have hev2 : ∀ u v, evalForm c₂ u v = s * evalForm h u v - evalForm g u v := by
          intro u v
          simp only [evalForm, c₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        have hde2 : dehomog c₂ = P₂ := by
          apply Polynomial.funext; intro u
          rw [← evalForm_one, hev2 u 1]
          simp [P₂, G, H, evalForm_one]
        intro u v
        rw [← hev2 u v]
        refine hhomog_eq c₂ (fun u v => β * (0 * u + 1 * v) ^ r) (hhom_pow β 0 1) ?_ ?_ u v
        · intro u; rw [evalForm_one, hde2, ← hP₂_eq]; simp
        · intro u
          have hc2_0 : c₂ 0 = 0 := by
            have := dehomog_coeff_eq c₂ 0
            simp only [Fin.val_zero, Nat.sub_zero] at this
            rw [← this, hde2, ← hP₂_eq, Polynomial.coeff_C]
            simp [show r ≠ 0 by omega]
          rw [evalForm_zero_right, hc2_0]; simp [zero_pow (by omega : r ≠ 0)]
    · -- P₂.natDegree = r, P₁.natDegree = 0
      have hP₁0 : P₁.natDegree = 0 := by omega
      obtain ⟨α, hP₁_eq⟩ := Polynomial.natDegree_eq_zero.mp hP₁0
      have hα : α ≠ 0 := fun h => hP₁_ne (by rw [← hP₁_eq, h, map_zero])
      have hP₂_eq : P₂ = C α⁻¹ * F ^ r := by
        have h1 : C α * P₂ = F ^ r := by rw [hP₁_eq, hpoly_eq]
        calc
          P₂ = C α⁻¹ * (C α * P₂) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hα, map_one, one_mul]
          _ = C α⁻¹ * F ^ r := by rw [h1]
      refine ⟨0, 1, a₂, b₂, α, α⁻¹, by simp [ha₂], hα, inv_ne_zero hα, mul_inv_cancel₀ hα, ?_, ?_, ?_⟩
      · intro u v; rw [hf_form u v]; ring
      · let c₁ : Fin (r + 1) → ℂ := fun k => s * h k + g k
        have hev1 : ∀ u v, evalForm c₁ u v = s * evalForm h u v + evalForm g u v := by
          intro u v
          simp only [evalForm, c₁, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        have hde1 : dehomog c₁ = P₁ := by
          apply Polynomial.funext; intro u
          rw [← evalForm_one, hev1 u 1]
          simp [P₁, G, H, evalForm_one]
        intro u v
        rw [← hev1 u v]
        refine hhomog_eq c₁ (fun u v => α * (0 * u + 1 * v) ^ r) (hhom_pow α 0 1) ?_ ?_ u v
        · intro u; rw [evalForm_one, hde1, ← hP₁_eq]; simp
        · intro u
          have hc1_0 : c₁ 0 = 0 := by
            have := dehomog_coeff_eq c₁ 0
            simp only [Fin.val_zero, Nat.sub_zero] at this
            rw [← this, hde1, ← hP₁_eq, Polynomial.coeff_C]
            simp [show r ≠ 0 by omega]
          rw [evalForm_zero_right, hc1_0]; simp [zero_pow (by omega : r ≠ 0)]
      · let c₂ : Fin (r + 1) → ℂ := fun k => s * h k - g k
        have hev2 : ∀ u v, evalForm c₂ u v = s * evalForm h u v - evalForm g u v := by
          intro u v
          simp only [evalForm, c₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        have hde2 : dehomog c₂ = P₂ := by
          apply Polynomial.funext; intro u
          rw [← evalForm_one, hev2 u 1]
          simp [P₂, G, H, evalForm_one]
        intro u v
        rw [← hev2 u v]
        refine hhomog_eq c₂ (fun u v => α⁻¹ * (a₂ * u + b₂ * v) ^ r) (hhom_pow α⁻¹ a₂ b₂) ?_ ?_ u v
        · intro u; rw [evalForm_one, hde2, hP₂_eq, hF_eq]; simp
        · intro u
          have hc2_0 : c₂ 0 = α⁻¹ * a₂ ^ r := by
            have := dehomog_coeff_eq c₂ 0
            simp only [Fin.val_zero, Nat.sub_zero] at this
            rw [← this, hde2, hP₂_eq, hF_eq]
            have hdeg2 : (C α⁻¹ * (C a₂ * X + C b₂) ^ r).natDegree = r := by
              rw [Polynomial.natDegree_C_mul (inv_ne_zero hα), Polynomial.natDegree_pow,
                linear_poly_natDegree ha₂, mul_one]
            have hcoeff_eq : (C α⁻¹ * (C a₂ * X + C b₂) ^ r).coeff r =
                (C α⁻¹ * (C a₂ * X + C b₂) ^ r).leadingCoeff := by
              rw [Polynomial.leadingCoeff, hdeg2]
            rw [hcoeff_eq, Polynomial.leadingCoeff_mul,
              Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, linear_poly_leadingCoeff ha₂]
          rw [evalForm_zero_right, hc2_0]; ring
  · -- Case F.natDegree = 2
    rw [hF2] at hdeg_sum
    have hP₁r : P₁.natDegree = r := by omega
    have hP₂r : P₂.natDegree = r := by omega
    have hF_roots_card : F.roots.card = 2 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hF2]
    obtain ⟨x₁, x₂, hF_roots⟩ := Multiset.card_eq_two.mp hF_roots_card
    have hF_fac : F = C F.leadingCoeff * ((X - C x₁) * (X - C x₂)) := by
      have hfac := polynomial_eq_leadingCoeff_mul_prod_roots F hF_ne
      rw [hF_roots] at hfac
      simpa [mul_assoc] using hfac
    have ha_ne : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
    have hroots_sum : P₁.roots + P₂.roots = r • ({x₁, x₂} : Multiset ℂ) := by
      have h1 := congr_arg Polynomial.roots hpoly_eq
      rw [Polynomial.roots_pow, Polynomial.roots_mul (mul_ne_zero hP₁_ne hP₂_ne), hF_roots] at h1
      exact h1.symm
    have hP₁_card : P₁.roots.card = r := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hP₁r]
    have hP₂_card : P₂.roots.card = r := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hP₂r]
    have hdisj : ∀ x, x ∈ P₁.roots → x ∈ P₂.roots → False := by
      intro x hx1 hx2
      exact hno_common x ((Polynomial.mem_roots hP₁_ne).mp hx1) ((Polynomial.mem_roots hP₂_ne).mp hx2)
    have hsub_roots : ∀ x, x ∈ P₁.roots ∨ x ∈ P₂.roots → x = x₁ ∨ x = x₂ := by
      intro x hx
      have hmem : x ∈ P₁.roots + P₂.roots := by
        rcases hx with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl h1)
        · exact Multiset.mem_add.mpr (Or.inr h2)
      rw [hroots_sum, Multiset.mem_nsmul] at hmem
      simpa using hmem.2
    obtain ⟨y₁, hy₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P₁.roots.card)
    obtain ⟨y₂, hy₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P₂.roots.card)
    have hy1_mem : y₁ = x₁ ∨ y₁ = x₂ := hsub_roots y₁ (Or.inl hy₁)
    have hy2_mem : y₂ = x₁ ∨ y₂ = x₂ := hsub_roots y₂ (Or.inr hy₂)
    have hy12_ne : y₁ ≠ y₂ := fun heq => hdisj y₁ hy₁ (heq ▸ hy₂)
    have hP₁_all : ∀ x ∈ P₁.roots, x = y₁ := by
      intro x hx
      have hxm := hsub_roots x (Or.inl hx)
      rcases hy1_mem with h1 | h1 <;> rcases hy2_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) hy12_ne
      · rcases hxm with hx1 | hx2
        · exact hx1.trans h1.symm
        · exact absurd (hx2 ▸ h2 ▸ hy₂) (hdisj x hx)
      · rcases hxm with hx1 | hx2
        · exact absurd (hx1 ▸ h2 ▸ hy₂) (hdisj x hx)
        · exact hx2.trans h1.symm
      · exact absurd (h1.trans h2.symm) hy12_ne
    have hP₂_all : ∀ x ∈ P₂.roots, x = y₂ := by
      intro x hx
      have hxm := hsub_roots x (Or.inr hx)
      rcases hy1_mem with h1 | h1 <;> rcases hy2_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) hy12_ne
      · rcases hxm with hx1 | hx2
        · exact absurd (hx1 ▸ h1 ▸ hy₁) (fun hp1 => hdisj x hp1 hx)
        · exact hx2.trans h2.symm
      · rcases hxm with hx1 | hx2
        · exact hx1.trans h2.symm
        · exact absurd (hx2 ▸ h1 ▸ hy₁) (fun hp1 => hdisj x hp1 hx)
      · exact absurd (h1.trans h2.symm) hy12_ne
    have hP₁_rep : P₁.roots = Multiset.replicate r y₁ := by
      rw [Multiset.eq_replicate]
      exact ⟨hP₁_card, hP₁_all⟩
    have hP₂_rep : P₂.roots = Multiset.replicate r y₂ := by
      rw [Multiset.eq_replicate]
      exact ⟨hP₂_card, hP₂_all⟩
    have hF_fac' : F = C F.leadingCoeff * ((X - C y₁) * (X - C y₂)) := by
      rcases hy1_mem with h1 | h1 <;> rcases hy2_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) hy12_ne
      · rw [h1, h2]; exact hF_fac
      · rw [h1, h2, mul_comm (X - C x₂) (X - C x₁)]; exact hF_fac
      · exact absurd (h1.trans h2.symm) hy12_ne
    have hP₁_fac := polynomial_eq_C_mul_pow_of_roots_replicate P₁ y₁ r hP₁_ne hP₁_rep
    have hP₂_fac := polynomial_eq_C_mul_pow_of_roots_replicate P₂ y₂ r hP₂_ne hP₂_rep
    have hlc_prod : P₁.leadingCoeff * P₂.leadingCoeff = F.leadingCoeff ^ r := by
      have := congr_arg Polynomial.leadingCoeff hpoly_eq
      rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    let a := F.leadingCoeff
    let α := P₁.leadingCoeff / a ^ r
    let β := P₂.leadingCoeff
    have hα_ne : α ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne) (pow_ne_zero r ha_ne)
    have hβ_ne : β ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₂_ne
    have hαβ : α * β = 1 := by
      dsimp only [α, β, a]
      rw [div_mul_eq_mul_div, hlc_prod, div_self (pow_ne_zero r ha_ne)]
    have hdet_ne : a * (-y₂) - 1 * (-a * y₁) ≠ 0 := by
      have : a * (-y₂) - 1 * (-a * y₁) = a * (y₁ - y₂) := by ring
      rw [this]
      exact mul_ne_zero ha_ne (sub_ne_zero.mpr hy12_ne)
    have hhom_pow : ∀ (c₀ p q : ℂ) (t u v : ℂ),
        c₀ * (p * (t * u) + q * (t * v)) ^ r = t ^ r * (c₀ * (p * u + q * v) ^ r) := by
      intro c₀ p q t u v
      have hlin : p * (t * u) + q * (t * v) = t * (p * u + q * v) := by ring
      rw [hlin, mul_pow]
      ring
    refine ⟨a, -a * y₁, 1, -y₂, α, β, hdet_ne, hα_ne, hβ_ne, hαβ, ?_, ?_, ?_⟩
    · refine hhomog_eq f (fun u v => (a * u + -a * y₁ * v) * (1 * u + -y₂ * v))
        (fun t u v => by ring) ?_ ?_
      · intro u
        rw [evalForm_one]
        change F.eval u = (a * u + -a * y₁ * 1) * (1 * u + -y₂ * 1)
        rw [hF_fac']; simp [a]; ring
      · intro u
        have hf0 : f 0 = a := by
          have := dehomog_coeff_eq f 0
          simp only [Fin.val_zero, Nat.sub_zero] at this
          rw [← this]
          change F.coeff 2 = a
          rw [← hF2, Polynomial.coeff_natDegree]
        rw [evalForm_zero_right, hf0]; ring
    · let c₁ : Fin (r + 1) → ℂ := fun k => s * h k + g k
      have hev1 : ∀ u v, evalForm c₁ u v = s * evalForm h u v + evalForm g u v := by
        intro u v
        simp only [evalForm, c₁, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hde1 : dehomog c₁ = P₁ := by
        apply Polynomial.funext; intro u
        rw [← evalForm_one, hev1 u 1]
        simp [P₁, G, H, evalForm_one]
      intro u v
      rw [← hev1 u v]
      refine hhomog_eq c₁ (fun u v => α * (a * u + -a * y₁ * v) ^ r)
        (hhom_pow α a (-a * y₁)) ?_ ?_ u v
      · intro u
        rw [evalForm_one, hde1, hP₁_fac]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, mul_one]
        have hfact : (a * u + -a * y₁) ^ r = a ^ r * (u - y₁) ^ r := by
          rw [← mul_pow]; congr 1; ring
        rw [hfact]
        dsimp only [α]
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero r ha_ne)]
      · intro u
        have hc1_0 : c₁ 0 = P₁.leadingCoeff := by
          have := dehomog_coeff_eq c₁ 0
          simp only [Fin.val_zero, Nat.sub_zero] at this
          rw [← this, hde1, ← hP₁r, Polynomial.coeff_natDegree]
        rw [evalForm_zero_right, hc1_0]
        dsimp only [α]
        simp only [mul_zero, add_zero, mul_pow]
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero r ha_ne)]
    · let c₂ : Fin (r + 1) → ℂ := fun k => s * h k - g k
      have hev2 : ∀ u v, evalForm c₂ u v = s * evalForm h u v - evalForm g u v := by
        intro u v
        simp only [evalForm, c₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hde2 : dehomog c₂ = P₂ := by
        apply Polynomial.funext; intro u
        rw [← evalForm_one, hev2 u 1]
        simp [P₂, G, H, evalForm_one]
      intro u v
      rw [← hev2 u v]
      refine hhomog_eq c₂ (fun u v => β * (1 * u + -y₂ * v) ^ r)
        (hhom_pow β 1 (-y₂)) ?_ ?_ u v
      · intro u
        rw [evalForm_one, hde2, hP₂_fac]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, mul_one, one_mul, β]
        rw [sub_eq_add_neg]
      · intro u
        have hc2_0 : c₂ 0 = P₂.leadingCoeff := by
          have := dehomog_coeff_eq c₂ 0
          simp only [Fin.val_zero, Nat.sub_zero] at this
          rw [← this, hde2, ← hP₂r, Polynomial.coeff_natDegree]
        rw [evalForm_zero_right, hc2_0]
        simp [β]

/-! ### Section 5: Rational square class of `Disc(f) / C` -/

private lemma binaryDisc_quadratic (f : Fin 3 → ℂ) (a₁ b₁ a₂ b₂ : ℂ)
    (hf : ∀ u v : ℂ, evalForm f u v = (a₁ * u + b₁ * v) * (a₂ * u + b₂ * v)) :
    binaryDisc 2 f = (a₁ * b₂ - a₂ * b₁) ^ 2 := by
  let α : Fin 2 → ℂ := ![a₁, a₂]
  let β : Fin 2 → ℂ := ![b₁, b₂]
  have hprod : ∀ u v : ℂ, evalForm f u v = ∏ i : Fin 2, (α i * u + β i * v) := by
    intro u v
    rw [hf u v, Fin.prod_univ_two]
    simp [α, β]
  rw [binaryDisc_of_prod_linear (le_refl 2) f α β hprod]
  rw [Fin.prod_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  simp only [α, β, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

private lemma coeff_of_evalForm_eq {d : ℕ} (c : Fin (d + 1) → ℂ) (P : Polynomial ℂ)
    (hP : ∀ u : ℂ, evalForm c u 1 = P.eval u) (k : Fin (d + 1)) :
    c k = P.coeff (d - k.1) := by
  have hde : dehomog c = P := by
    apply Polynomial.funext
    intro u
    rw [← evalForm_one, hP u]
  rw [← dehomog_coeff_eq c k, hde]

private lemma linear_pow_coeff_top {r : ℕ} (a b : ℂ) :
    ((C a * X + C b) ^ r).coeff r = a ^ r := by
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, zero_mul, zero_add]
    rw [← map_pow, Polynomial.coeff_C]
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr, zero_pow hr]
  · have hdeg : ((C a * X + C b) ^ r).natDegree = r := by
      rw [Polynomial.natDegree_pow, linear_poly_natDegree ha, mul_one]
    have hcoeff_eq : ((C a * X + C b) ^ r).coeff r = ((C a * X + C b) ^ r).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    rw [hcoeff_eq, Polynomial.leadingCoeff_pow, linear_poly_leadingCoeff ha]

private lemma linear_pow_coeff_sub_one {r : ℕ} (hr : 1 ≤ r) (a b : ℂ) :
    ((C a * X + C b) ^ r).coeff (r - 1) = (r : ℂ) * a ^ (r - 1) * b := by
  induction r with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp [Polynomial.coeff_X, Polynomial.coeff_C]
    · have hm : 1 ≤ m + 1 := by omega
      rw [pow_succ]
      have hsplit : ((C a * X + C b) ^ (m + 1) * (C a * X + C b)).coeff (m + 1) =
          ((C a * X + C b) ^ (m + 1)).coeff m * a +
          ((C a * X + C b) ^ (m + 1)).coeff (m + 1) * b := by
        rw [mul_add, Polynomial.coeff_add]
        have h1 : ((C a * X + C b) ^ (m + 1) * (C a * X)).coeff (m + 1) =
            ((C a * X + C b) ^ (m + 1)).coeff m * a := by
          rw [← mul_assoc, mul_comm _ (C a), mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_mul_X, mul_comm]
        have h2 : ((C a * X + C b) ^ (m + 1) * C b).coeff (m + 1) =
            ((C a * X + C b) ^ (m + 1)).coeff (m + 1) * b := by
          rw [Polynomial.coeff_mul_C]
        rw [h1, h2]
      simp only [Nat.add_sub_cancel] at *
      rw [hsplit, ih hm, linear_pow_coeff_top]
      push_cast
      ring

private lemma disc_f_rational_square {r : ℕ} (hr : 3 ≤ r) (C : ℤ) (hC : C ≠ 0)
    (s : ℂ) (hs2 : s ^ 2 = (C : ℂ))
    (f : Fin 3 → ℤ) (g h : Fin (r + 1) → ℤ)
    (hCop : ∀ u v : ℂ, evalForm (toComplex g) u v = 0 → evalForm (toComplex h) u v = 0 →
      u = 0 ∧ v = 0)
    (a₁ b₁ a₂ b₂ α β : ℂ) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hf : ∀ u v : ℂ, evalForm (toComplex f) u v = (a₁ * u + b₁ * v) * (a₂ * u + b₂ * v))
    (h1 : ∀ u v : ℂ, s * evalForm (toComplex h) u v + evalForm (toComplex g) u v =
      α * (a₁ * u + b₁ * v) ^ r)
    (h2 : ∀ u v : ℂ, s * evalForm (toComplex h) u v - evalForm (toComplex g) u v =
      β * (a₂ * u + b₂ * v) ^ r) :
    ∃ q : ℚ, q ≠ 0 ∧ (a₁ * b₂ - a₂ * b₁) ^ 2 = (q : ℂ) ^ 2 * (C : ℂ) := by
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs2
    exact (Int.cast_ne_zero.mpr hC) hs2.symm
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c₁ : Fin (r + 1) → ℂ := fun k => s * (h k : ℂ) + (g k : ℂ)
  let c₂ : Fin (r + 1) → ℂ := fun k => s * (h k : ℂ) - (g k : ℂ)
  have hc1_ev : ∀ u : ℂ, evalForm c₁ u 1 = (Polynomial.C α * (Polynomial.C a₁ * X + Polynomial.C b₁) ^ r).eval u := by
    intro u
    have hev : evalForm c₁ u 1 = s * evalForm (toComplex h) u 1 + evalForm (toComplex g) u 1 := by
      simp only [evalForm, c₁, toComplex, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hev, h1 u 1]
    simp
  have hc2_ev : ∀ u : ℂ, evalForm c₂ u 1 = (Polynomial.C β * (Polynomial.C a₂ * X + Polynomial.C b₂) ^ r).eval u := by
    intro u
    have hev : evalForm c₂ u 1 = s * evalForm (toComplex h) u 1 - evalForm (toComplex g) u 1 := by
      simp only [evalForm, c₂, toComplex, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hev, h2 u 1]
    simp
  have hf0 : (f 0 : ℂ) = a₁ * a₂ := by
    have := hf 1 0
    rw [evalForm_zero_right] at this
    simpa [toComplex] using this
  have hf_poly : ∀ u : ℂ, evalForm (toComplex f) u 1 =
      (Polynomial.C (a₁ * a₂) * X ^ 2 + Polynomial.C (a₁ * b₂ + a₂ * b₁) * X + Polynomial.C (b₁ * b₂)).eval u := by
    intro u; rw [hf u 1]; simp; ring
  have hf1 : (f 1 : ℂ) = a₁ * b₂ + a₂ * b₁ := by
    have := coeff_of_evalForm_eq (toComplex f) _ hf_poly 1
    simp only [toComplex, Fin.val_one, show (2 : ℕ) - 1 = 1 from rfl,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    norm_num at this
    exact this
  by_cases ha1 : a₁ = 0
  · have hvan : ∀ k : Fin (r + 1), k.1 < r → s * (h k : ℂ) + (g k : ℂ) = 0 := by
      intro k hk
      have hc := coeff_of_evalForm_eq c₁ _ hc1_ev k
      dsimp only [c₁] at hc
      rw [hc, ha1]
      simp only [map_zero, zero_mul, zero_add, ← map_pow, ← map_mul, Polynomial.coeff_C]
      have hne : r - k.1 ≠ 0 := by omega
      simp [hne]
    have hex_h : ∃ k : Fin (r + 1), k.1 < r ∧ h k ≠ 0 := by
      by_contra hall
      have h0_lt : (0 : Fin (r + 1)).1 < r := by simp; omega
      have hh0 : h 0 = 0 := by
        by_contra hh
        exact hall ⟨0, h0_lt, hh⟩
      have hg0 : (g 0 : ℂ) = 0 := by
        have := hvan 0 h0_lt
        rw [hh0, Int.cast_zero, mul_zero, zero_add] at this
        exact this
      have := hCop 1 0
        (by rw [evalForm_zero_right]; simp [toComplex, hg0])
        (by rw [evalForm_zero_right]; simp [toComplex, hh0])
      exact one_ne_zero this.1
    obtain ⟨k, hk, hhk⟩ := hex_h
    let sQ : ℚ := -(g k : ℚ) / (h k : ℚ)
    have hs_rat : s = (sQ : ℂ) := by
      have hhkC : (h k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hhk
      have heq := hvan k hk
      dsimp only [sQ]
      push_cast
      field_simp [hhkC]
      linear_combination heq
    have hsQ_ne : sQ ≠ 0 := by
      intro h0; rw [h0, Rat.cast_zero] at hs_rat; exact hs_ne hs_rat
    have hdf : (a₁ * b₂ - a₂ * b₁) ^ 2 = (f 1 : ℂ) ^ 2 := by
      rw [hf1, ha1]; ring
    have hf1_ne : f 1 ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_pow two_ne_zero] at hdf
      exact pow_ne_zero 2 hdet hdf
    refine ⟨(f 1 : ℚ) / sQ, div_ne_zero (Int.cast_ne_zero.mpr hf1_ne) hsQ_ne, ?_⟩
    rw [hdf, ← hs2, hs_rat]
    push_cast
    have hsQC : (sQ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hsQ_ne
    field_simp [hsQC]
  · by_cases ha2 : a₂ = 0
    · have hvan : ∀ k : Fin (r + 1), k.1 < r → s * (h k : ℂ) - (g k : ℂ) = 0 := by
        intro k hk
        have hc := coeff_of_evalForm_eq c₂ _ hc2_ev k
        dsimp only [c₂] at hc
        rw [hc, ha2]
        simp only [map_zero, zero_mul, zero_add, ← map_pow, ← map_mul, Polynomial.coeff_C]
        have hne : r - k.1 ≠ 0 := by omega
        simp [hne]
      have hex_h : ∃ k : Fin (r + 1), k.1 < r ∧ h k ≠ 0 := by
        by_contra hall
        have h0_lt : (0 : Fin (r + 1)).1 < r := by simp; omega
        have hh0 : h 0 = 0 := by
          by_contra hh
          exact hall ⟨0, h0_lt, hh⟩
        have hg0 : (g 0 : ℂ) = 0 := by
          have := hvan 0 h0_lt
          rw [hh0, Int.cast_zero, mul_zero, zero_sub, neg_eq_zero] at this
          exact this
        have := hCop 1 0
          (by rw [evalForm_zero_right]; simp [toComplex, hg0])
          (by rw [evalForm_zero_right]; simp [toComplex, hh0])
        exact one_ne_zero this.1
      obtain ⟨k, hk, hhk⟩ := hex_h
      let sQ : ℚ := (g k : ℚ) / (h k : ℚ)
      have hs_rat : s = (sQ : ℂ) := by
        have hhkC : (h k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hhk
        have heq := hvan k hk
        dsimp only [sQ]
        push_cast
        field_simp [hhkC]
        linear_combination heq
      have hsQ_ne : sQ ≠ 0 := by
        intro h0; rw [h0, Rat.cast_zero] at hs_rat; exact hs_ne hs_rat
      have hdf : (a₁ * b₂ - a₂ * b₁) ^ 2 = (f 1 : ℂ) ^ 2 := by
        rw [hf1, ha2]; ring
      have hf1_ne : f 1 ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, zero_pow two_ne_zero] at hdf
        exact pow_ne_zero 2 hdet hdf
      refine ⟨(f 1 : ℚ) / sQ, div_ne_zero (Int.cast_ne_zero.mpr hf1_ne) hsQ_ne, ?_⟩
      rw [hdf, ← hs2, hs_rat]
      push_cast
      have hsQC : (sQ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hsQ_ne
      field_simp [hsQC]
    · have hc1_0 : s * (h 0 : ℂ) + (g 0 : ℂ) = α * a₁ ^ r := by
        have := coeff_of_evalForm_eq c₁ _ hc1_ev 0
        simpa [c₁, Polynomial.coeff_C_mul, linear_pow_coeff_top] using this
      have hc2_0 : s * (h 0 : ℂ) - (g 0 : ℂ) = β * a₂ ^ r := by
        have := coeff_of_evalForm_eq c₂ _ hc2_ev 0
        simpa [c₂, Polynomial.coeff_C_mul, linear_pow_coeff_top] using this
      let k1 : Fin (r + 1) := ⟨1, by omega⟩
      have hc1_1 : s * (h k1 : ℂ) + (g k1 : ℂ) = α * ((r : ℂ) * a₁ ^ (r - 1) * b₁) := by
        have := coeff_of_evalForm_eq c₁ _ hc1_ev k1
        simpa [c₁, k1, Polynomial.coeff_C_mul, linear_pow_coeff_sub_one (by omega : 1 ≤ r)] using this
      have hc2_1 : s * (h k1 : ℂ) - (g k1 : ℂ) = β * ((r : ℂ) * a₂ ^ (r - 1) * b₂) := by
        have := coeff_of_evalForm_eq c₂ _ hc2_ev k1
        simpa [c₂, k1, Polynomial.coeff_C_mul, linear_pow_coeff_sub_one (by omega : 1 ≤ r)] using this
      have hc10_ne : s * (h 0 : ℂ) + (g 0 : ℂ) ≠ 0 := by
        rw [hc1_0]; exact mul_ne_zero hα (pow_ne_zero r ha1)
      have hc20_ne : s * (h 0 : ℂ) - (g 0 : ℂ) ≠ 0 := by
        rw [hc2_0]; exact mul_ne_zero hβ (pow_ne_zero r ha2)
      have hba1 : b₁ / a₁ = (s * (h k1 : ℂ) + (g k1 : ℂ)) / ((r : ℂ) * (s * (h 0 : ℂ) + (g 0 : ℂ))) := by
        rw [hc1_0, hc1_1]
        have hr1 : a₁ ^ r = a₁ ^ (r - 1) * a₁ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hr1]
        have hpa : a₁ ^ (r - 1) ≠ 0 := pow_ne_zero _ ha1
        field_simp [hα, hrC, ha1, hpa]
      have hba2 : b₂ / a₂ = (s * (h k1 : ℂ) - (g k1 : ℂ)) / ((r : ℂ) * (s * (h 0 : ℂ) - (g 0 : ℂ))) := by
        rw [hc2_0, hc2_1]
        have hr2 : a₂ ^ r = a₂ ^ (r - 1) * a₂ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hr2]
        have hpa : a₂ ^ (r - 1) ≠ 0 := pow_ne_zero _ ha2
        field_simp [hβ, hrC, ha2, hpa]
      have hdenom_C : (C : ℂ) * (h 0 : ℂ) ^ 2 - (g 0 : ℂ) ^ 2 ≠ 0 := by
        have : (C : ℂ) * (h 0 : ℂ) ^ 2 - (g 0 : ℂ) ^ 2 =
            (s * (h 0 : ℂ) + (g 0 : ℂ)) * (s * (h 0 : ℂ) - (g 0 : ℂ)) := by
          rw [← hs2]; ring
        rw [this]
        exact mul_ne_zero hc10_ne hc20_ne
      have hdiff : b₂ / a₂ - b₁ / a₁ =
          s * (2 * ((g 0 : ℂ) * (h k1 : ℂ) - (h 0 : ℂ) * (g k1 : ℂ)) /
            ((r : ℂ) * ((C : ℂ) * (h 0 : ℂ) ^ 2 - (g 0 : ℂ) ^ 2))) := by
        rw [hba1, hba2]
        have hden_eq : (C : ℂ) * (h 0 : ℂ) ^ 2 - (g 0 : ℂ) ^ 2 =
            (s * (h 0 : ℂ) + (g 0 : ℂ)) * (s * (h 0 : ℂ) - (g 0 : ℂ)) := by
          rw [← hs2]; ring
        rw [hden_eq]
        field_simp [hrC, hc10_ne, hc20_ne]
        ring
      let q : ℚ := (f 0 : ℚ) * (2 * ((g 0 : ℚ) * (h k1 : ℚ) - (h 0 : ℚ) * (g k1 : ℚ)) /
        ((r : ℚ) * ((C : ℚ) * (h 0 : ℚ) ^ 2 - (g 0 : ℚ) ^ 2)))
      have hdet_eq : a₁ * b₂ - a₂ * b₁ = s * (q : ℂ) := by
        have h1' : a₁ * b₂ - a₂ * b₁ = (a₁ * a₂) * (b₂ / a₂ - b₁ / a₁) := by
          field_simp [ha1, ha2]
        rw [h1', ← hf0, hdiff]
        dsimp only [q]
        push_cast
        ring
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0, Rat.cast_zero, mul_zero] at hdet_eq
        exact hdet hdet_eq
      refine ⟨q, hq_ne, ?_⟩
      rw [hdet_eq, mul_pow, hs2]
      ring

/-! ### Section 6: Final assembly -/

private theorem mo_333959_main :
    ∀ (r : ℕ) (C : ℤ) (f : Fin 3 → ℤ) (g h : Fin (r + 1) → ℤ),
      3 ≤ r →
      C ≠ 0 →
      (∀ u v : ℂ, evalForm (toComplex f) u v ^ r + evalForm (toComplex g) u v ^ 2 =
        (C : ℂ) * evalForm (toComplex h) u v ^ 2) →
      (∀ u v : ℂ, evalForm (toComplex g) u v = 0 → evalForm (toComplex h) u v = 0 →
        u = 0 ∧ v = 0) →
      let Df := binaryDisc 2 (toComplex f)
      let Dg := binaryDisc r (toComplex g)
      let Dh := binaryDisc r (toComplex h)
      (∃ q : ℚ, q ≠ 0 ∧ Df = (q : ℂ) ^ 2 * (C : ℂ)) ∧
      Dg = (-1 : ℂ) ^ (r * (r - 1) / 2 + r - 1) *
        ((r : ℂ) ^ r / (4 : ℂ) ^ (r - 1)) * Df ^ (r * (r - 1) / 2) ∧
      Dh = (-1 : ℂ) ^ (r * (r - 1) / 2) *
        ((r : ℂ) ^ r / (4 * (C : ℂ)) ^ (r - 1)) * Df ^ (r * (r - 1) / 2) := by
  intro r C f g h hr hC hEq hCop
  obtain ⟨s, hs2⟩ := exists_pow_eq 2 (by omega) (C : ℂ)
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs2
    exact (Int.cast_ne_zero.mpr hC) hs2.symm
  have hEq' : ∀ u v : ℂ,
      evalForm (toComplex f) u v ^ r + evalForm (toComplex g) u v ^ 2 =
        s ^ 2 * evalForm (toComplex h) u v ^ 2 := by
    intro u v; rw [hs2]; exact hEq u v
  obtain ⟨a₁, b₁, a₂, b₂, α, β, hdet, hα, hβ, hαβ, hf, h1, h2⟩ :=
    factor_parametrization hr s hs_ne (toComplex f) (toComplex g) (toComplex h) hEq' hCop
  have hDf : binaryDisc 2 (toComplex f) = (a₁ * b₂ - a₂ * b₁) ^ 2 :=
    binaryDisc_quadratic (toComplex f) a₁ b₁ a₂ b₂ hf
  have hRat : ∃ q : ℚ, q ≠ 0 ∧ binaryDisc 2 (toComplex f) = (q : ℂ) ^ 2 * (C : ℂ) := by
    rw [hDf]
    exact disc_f_rational_square hr C hC s hs2 f g h hCop a₁ b₁ a₂ b₂ α β hdet hα hβ hf h1 h2
  have hg_form : ∀ u v : ℂ,
      evalForm (toComplex g) u v =
        (α / 2) * (a₁ * u + b₁ * v) ^ r + (-β / 2) * (a₂ * u + b₂ * v) ^ r := by
    intro u v
    have e1 := h1 u v
    have e2 := h2 u v
    linear_combination (e1 - e2) / 2
  have hh_form : ∀ u v : ℂ,
      evalForm (toComplex h) u v =
        (α / (2 * s)) * (a₁ * u + b₁ * v) ^ r + (β / (2 * s)) * (a₂ * u + b₂ * v) ^ r := by
    intro u v
    have e1 := h1 u v
    have e2 := h2 u v
    have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
    apply mul_left_cancel₀ h2s
    calc
      2 * s * evalForm (toComplex h) u v =
          (s * evalForm (toComplex h) u v + evalForm (toComplex g) u v) +
          (s * evalForm (toComplex h) u v - evalForm (toComplex g) u v) := by ring
      _ = α * (a₁ * u + b₁ * v) ^ r + β * (a₂ * u + b₂ * v) ^ r := by rw [e1, e2]
      _ = 2 * s * ((α / (2 * s)) * (a₁ * u + b₁ * v) ^ r +
            (β / (2 * s)) * (a₂ * u + b₂ * v) ^ r) := by
          field_simp [h2s]
  have hDg : binaryDisc r (toComplex g) =
      (-1 : ℂ) ^ (r * (r - 1) / 2 + r - 1) *
        ((r : ℂ) ^ r / (4 : ℂ) ^ (r - 1)) * (binaryDisc 2 (toComplex f)) ^ (r * (r - 1) / 2) := by
    rw [binaryDisc_two_powers (by omega : 2 ≤ r) (toComplex g) (α / 2) (-β / 2) a₁ b₁ a₂ b₂ hg_form,
      hDf]
    have hprod_ab : (α / 2) ^ (r - 1) * (-β / 2) ^ (r - 1) =
        (-1 : ℂ) ^ (r - 1) / (4 : ℂ) ^ (r - 1) := by
      rw [← mul_pow, ← div_pow]
      congr 1
      have : α / 2 * (-β / 2) = -(α * β) / 4 := by ring
      rw [this, hαβ]
    have hexp : r * (r - 1) / 2 + r - 1 = r * (r - 1) / 2 + (r - 1) := by omega
    rw [hexp, pow_add]
    calc
      (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r * (α / 2) ^ (r - 1) * (-β / 2) ^ (r - 1) *
          ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2)
          = (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r *
              ((α / 2) ^ (r - 1) * (-β / 2) ^ (r - 1)) *
              ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by ring
      _ = (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r *
            ((-1 : ℂ) ^ (r - 1) / (4 : ℂ) ^ (r - 1)) *
            ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by rw [hprod_ab]
      _ = _ := by ring
  have hDh : binaryDisc r (toComplex h) =
      (-1 : ℂ) ^ (r * (r - 1) / 2) *
        ((r : ℂ) ^ r / (4 * (C : ℂ)) ^ (r - 1)) *
        (binaryDisc 2 (toComplex f)) ^ (r * (r - 1) / 2) := by
    rw [binaryDisc_two_powers (by omega : 2 ≤ r) (toComplex h)
      (α / (2 * s)) (β / (2 * s)) a₁ b₁ a₂ b₂ hh_form, hDf]
    have hprod_ab : (α / (2 * s)) ^ (r - 1) * (β / (2 * s)) ^ (r - 1) =
        1 / (4 * (C : ℂ)) ^ (r - 1) := by
      rw [← mul_pow]
      have hbase : α / (2 * s) * (β / (2 * s)) = 1 / (4 * (C : ℂ)) := by
        have : α / (2 * s) * (β / (2 * s)) = (α * β) / (4 * s ^ 2) := by ring
        rw [this, hαβ, hs2]
      rw [hbase, div_pow, one_pow]
    calc
      (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r *
          (α / (2 * s)) ^ (r - 1) * (β / (2 * s)) ^ (r - 1) *
          ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2)
          = (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r *
              ((α / (2 * s)) ^ (r - 1) * (β / (2 * s)) ^ (r - 1)) *
              ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by ring
      _ = (-1 : ℂ) ^ (r * (r - 1) / 2) * (r : ℂ) ^ r *
            (1 / (4 * (C : ℂ)) ^ (r - 1)) *
            ((a₁ * b₂ - a₂ * b₁) ^ 2) ^ (r * (r - 1) / 2) := by rw [hprod_ab]
      _ = _ := by ring
  exact ⟨hRat, hDg, hDh⟩

end MO333959Proof

theorem OMA.solution : type_of% @OMA.S_mo_333959.main :=
  MO333959Proof.mo_333959_main
