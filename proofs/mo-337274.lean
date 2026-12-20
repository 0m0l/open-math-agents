import OMAStatements.S_mo_337274

open Filter MvPowerSeries
open scoped BigOperators

namespace OMA.P_mo_337274

open OMA.S_mo_337274

variable {k : Type} [Field k] {n r : ℕ} {a : Fin (n + 1) → Series k r}

private lemma mul_section {u v : ℕ} {f g : Series k r}
    (hf : f ∈ sections a u) (hg : g ∈ sections a v) :
    f * g ∈ sections a (u + v) := by
  intro i hi
  rw [map_mul, pow_add, ← div_mul_div_comm]
  exact (chart a i).mul_mem (hf i hi) (hg i hi)

private lemma coordinate_section (j : Fin (n + 1)) : a j ∈ sections a 1 := by
  intro i _
  rw [pow_one]
  exact Algebra.subset_adjoin ⟨j, rfl⟩

private lemma one_section : (1 : Series k r) ∈ sections a 0 := by
  intro i _
  simp

private lemma pow_section {d : ℕ} {f : Series k r}
    (hf : f ∈ sections a d) (j : ℕ) : f ^ j ∈ sections a (j * d) := by
  induction j with
  | zero => simpa using (one_section (a := a))
  | succ j ih =>
    simpa only [pow_succ, Nat.succ_mul] using mul_section ih hf

private lemma section_mono (ha : a 0 = 1) {u v : ℕ} (huv : u ≤ v) :
    sections a u ≤ sections a v := by
  intro f hf
  have h1 : (1 : Series k r) ∈ sections a 1 := ha ▸ coordinate_section 0
  have hp := pow_section h1 (v - u)
  simpa only [one_pow, mul_one, Nat.add_sub_of_le huv] using mul_section hf hp

private lemma prod_section {ι : Type} (s : Finset ι) (d : ι → ℕ)
    (f : ι → Series k r) (hf : ∀ i ∈ s, f i ∈ sections a (d i)) :
    ∏ i ∈ s, f i ∈ sections a (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_section (a := a))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_section (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma monomial_section
    (hx : ∀ j : Fin r, ∃ i, a i = X j) (b : Fin r →₀ ℕ) :
    monomial b (1 : k) ∈ sections a b.degree := by
  rw [monomial_one_eq, Finsupp.prod, Finsupp.degree_apply]
  apply prod_section
  intro j _
  obtain ⟨i, hi⟩ := hx j
  have h := pow_section (hi ▸ coordinate_section (a := a) i) (b j)
  simpa using h

private lemma lex_monomial (b : Fin r →₀ ℕ) :
    lexOrder (monomial b (1 : k)) = toLex b := by
  apply le_antisymm
  · apply lexOrder_le_of_coeff_ne_zero
    simp
  · rw [le_lexOrder_iff]
    intro e he
    have hne : e ≠ b := fun h => (lt_irrefl _ (h ▸ he))
    simp [coeff_monomial, hne]

private lemma lex_pow {f : Series k r} {b : Fin r →₀ ℕ}
    (hf : lexOrder f = toLex b) (j : ℕ) :
    lexOrder (f ^ j) = toLex (j • b) := by
  induction j with
  | zero =>
    simpa using (lex_monomial (k := k) (0 : Fin r →₀ ℕ))
  | succ j ih =>
    rw [pow_succ, lexOrder_mul, ih, hf, succ_nsmul, toLex_add, WithTop.coe_add]

private lemma independent_of_distinct_exponents {ι : Type} (f : ι → Series k r)
    (b : ι → Fin r →₀ ℕ) (hb : Function.Injective b)
    (hf : ∀ j, lexOrder (f j) = toLex (b j)) : LinearIndependent k f := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  let t := s.filter fun j => g j ≠ 0
  obtain ⟨p, hp, hmin⟩ := t.exists_min_image (fun j => toLex (b j))
    ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hp' := Finset.mem_filter.mp hp
  have hcoeff := congrArg (coeff (b p)) hs
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem p hp'.1] at hcoeff
  · rw [coeff_smul] at hcoeff
    exact (mul_ne_zero hp'.2 (coeff_ne_zero_of_lexOrder (hf p).symm)) hcoeff
  · intro q hqs hqp
    by_cases hq : g q = 0
    · simp [hq]
    · have hlt : toLex (b p) < toLex (b q) :=
        lt_of_le_of_ne (hmin q (Finset.mem_filter.mpr ⟨hqs, hq⟩))
          (fun he => hqp ((hb (congrArg ofLex he)).symm))
      have hz : coeff (b p) (f q) = 0 :=
        coeff_eq_zero_of_lt_lexOrder (by rw [hf q]; exact WithTop.coe_lt_coe.mpr hlt)
      simp [hz]

private lemma eventual_dimension_bound {δ : ℕ} (hδ : hasDegree a δ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, Module.finrank k (sections a t) ≤ (δ + 1) * t ^ r := by
  have hlim : (δ : ℝ) / (r.factorial : ℝ) < (δ : ℝ) + 1 := by
    have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos r
    have hδ₀ : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
    have hle : (δ : ℝ) / (r.factorial : ℝ) ≤ (δ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      simpa using mul_le_mul_of_nonneg_left hfac hδ₀
    linarith
  have he := hδ.2.eventually_lt_const hlim
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp he
  refine ⟨s + 1, fun t ht => ?_⟩
  have hpos : 0 < t := by omega
  have h := hs t (by omega)
  have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ r)).1 h
  exact_mod_cast h'.le

private noncomputable def exponents {r A B : ℕ} (i : Fin (r + 1))
    (q : Fin A) (u : Fin r → Fin B) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (i.insertNth q.val fun j => (u j).val)

private lemma exponents_at {r A B : ℕ} (i : Fin (r + 1))
    (q : Fin A) (u : Fin r → Fin B) : exponents i q u i = q.val := by
  simp [exponents]

private lemma exponents_other {r A B : ℕ} (i : Fin (r + 1))
    (q : Fin A) (u : Fin r → Fin B) (j : Fin r) :
    exponents i q u (i.succAbove j) = (u j).val := by
  simp [exponents]

private lemma exponents_degree {r A B : ℕ} (i : Fin (r + 1))
    (q : Fin A) (u : Fin r → Fin B) (hAB : A ≤ B) :
    (exponents i q u).degree ≤ (r + 1) * B := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _j : Fin (r + 1), B := by
      apply Finset.sum_le_sum
      intro j _
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨p, rfl⟩
      · rw [exponents_at]
        exact q.isLt.le.trans hAB
      · rw [exponents_other]
        exact (u p).isLt.le
    _ = (r + 1) * B := by simp

private lemma block_injective {r N B : ℕ} (b : Fin (r + 1) →₀ ℕ)
    (i : Fin (r + 1)) :
    Function.Injective (fun v : Fin N × Fin (b i) × (Fin r → Fin B) =>
      v.1.val • b + exponents i v.2.1 v.2.2) := by
  rintro ⟨j, q, u⟩ ⟨j', q', u'⟩ h
  have hp := congrArg (fun e : Fin (r + 1) →₀ ℕ => e i) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, exponents_at] at hp
  -- The exponent in coordinate i separates the blocks of consecutive exponents.
  have hj : j = j' := by
    apply Fin.ext
    by_contra hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · have hstep : (j.val + 1) * b i ≤ j'.val * b i :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hstep
      have hlt : j.val * b i + q.val < j'.val * b i + q'.val :=
        (Nat.add_lt_add_left q.isLt _).trans_le (hstep.trans (Nat.le_add_right _ _))
      exact (ne_of_lt hlt) hp
    · have hstep : (j'.val + 1) * b i ≤ j.val * b i :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hstep
      have hlt : j'.val * b i + q'.val < j.val * b i + q.val :=
        (Nat.add_lt_add_left q'.isLt _).trans_le (hstep.trans (Nat.le_add_right _ _))
      exact (ne_of_lt hlt) hp.symm
  subst j'
  have hq : q = q' := Fin.ext (Nat.add_left_cancel hp)
  subst q'
  congr 2
  funext p
  apply Fin.ext
  have he := congrArg (fun e : Fin (r + 1) →₀ ℕ => e (i.succAbove p)) h
  simpa only [Finsupp.add_apply, Finsupp.smul_apply, exponents_other,
    Nat.add_left_cancel_iff] using he

private lemma exponent_bound {r : ℕ} {a : Fin (n + 1) → Series k (r + 1)}
    {δ d : ℕ} (ha : a 0 = 1) (hx : ∀ j : Fin (r + 1), ∃ i, a i = X j)
    (hδ : hasDegree a δ) {f : Series k (r + 1)} (hf : f ∈ sections a d)
    (b : Fin (r + 1) →₀ ℕ) (hb : lexOrder f = toLex b) (i : Fin (r + 1)) :
    b i ≤ (δ + 1) * (r + 2) ^ (r + 1) * (d + 1) := by
  obtain ⟨t₀, ht₀⟩ := eventual_dimension_bound hδ
  let N := t₀ + b i + 1
  let B := N * (d + 1)
  let t := (r + 2) * B
  have hN : 0 < N := by dsimp [N]; omega
  have hB : 0 < B := by dsimp [B]; positivity
  have hNB : N ≤ B := by dsimp [B]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hAB : b i ≤ B := (by dsimp [N]; omega : b i ≤ N).trans hNB
  have hBt : B ≤ t := by
    dsimp [t]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have ht : t₀ ≤ t := (by dsimp [N]; omega : t₀ ≤ N).trans (hNB.trans hBt)
  -- Each power of f gives a block of distinct leading monomials in a single section space.
  let J := Fin N × Fin (b i) × (Fin r → Fin B)
  let g (v : J) : Series k (r + 1) :=
    f ^ v.1.val * monomial (exponents i v.2.1 v.2.2) 1
  have hg (v : J) : g v ∈ sections a t := by
    apply section_mono ha _ (mul_section (pow_section hf _) (monomial_section hx _))
    have hp : v.1.val * d ≤ B :=
      (Nat.mul_le_mul_right d v.1.isLt.le).trans (Nat.mul_le_mul_left N (by omega))
    have hq := exponents_degree i v.2.1 v.2.2 hAB
    calc
      _ ≤ B + (r + 1) * B := Nat.add_le_add hp hq
      _ = t := by
        change B + (r + 1) * B = (r + 2) * B
        ring
  have hl : LinearIndependent k g := by
    apply independent_of_distinct_exponents g
      (fun v => v.1.val • b + exponents i v.2.1 v.2.2) (block_injective b i)
    intro v
    simp only [g, lexOrder_mul, lex_pow hb, lex_monomial, toLex_add, WithTop.coe_add]
  let g' (v : J) : sections a t := ⟨g v, hg v⟩
  have hl' : LinearIndependent k g' := hl.of_comp (sections a t).subtype
  let : Module.Finite k (sections a t) := hδ.1 t
  have hc := hl'.fintype_card_le_finrank
  have hcount : N * (b i * B ^ r) ≤ (δ + 1) * t ^ (r + 1) := by
    exact (by simpa [J, Fintype.card_fun] using hc :
      N * (b i * B ^ r) ≤ Module.finrank k (sections a t)).trans (ht₀ t ht)
  have hcount' : (b i) * (N * B ^ r) ≤
      ((δ + 1) * (r + 2) ^ (r + 1) * (d + 1)) * (N * B ^ r) := by
    calc
      _ = N * (b i * B ^ r) := by ac_rfl
      _ ≤ (δ + 1) * t ^ (r + 1) := hcount
      _ = _ := by
        rw [show t = (r + 2) * B by rfl, mul_pow, pow_succ B, show B = N * (d + 1) by rfl]
        ring
  exact Nat.le_of_mul_le_mul_right hcount' (by positivity)

end OMA.P_mo_337274

open OMA.S_mo_337274 OMA.P_mo_337274 in
theorem OMA.solution : type_of% @OMA.S_mo_337274.main := by
  intro δ n
  refine ⟨(δ + 1) * (n + 2) ^ (n + 2), ?_⟩
  intro k _ r hr a ha _ hx hδ d m hm f hf hmf
  by_contra hne
  obtain ⟨b, hb⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hne
  have hord := order_le (coeff_ne_zero_of_lexOrder hb.symm)
  have hmdeg : m ≤ b.degree := by exact_mod_cast hmf.trans hord
  cases r with
  | zero =>
    simp [Finsupp.degree_eq_sum] at hmdeg
    omega
  | succ r =>
    have hsum : b.degree ≤
        (r + 1) * ((δ + 1) * (r + 2) ^ (r + 1) * (d + 1)) := by
      rw [Finsupp.degree_eq_sum]
      calc
        _ ≤ ∑ _ : Fin (r + 1), (δ + 1) * (r + 2) ^ (r + 1) * (d + 1) :=
          Finset.sum_le_sum fun i _ => exponent_bound ha hx hδ hf b hb i
        _ = _ := by simp
    have hbase : r + 2 ≤ n + 2 := by omega
    have hpow : (r + 2) ^ (r + 1) ≤ (n + 2) ^ (r + 1) :=
      Nat.pow_le_pow_left hbase _
    have hC : (r + 1) * ((δ + 1) * (r + 2) ^ (r + 1) * (d + 1)) ≤
        (δ + 1) * (n + 2) ^ (n + 2) * (d + 1) := by
      calc
        _ ≤ (n + 2) * ((δ + 1) * (n + 2) ^ (r + 1) * (d + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
        _ = (δ + 1) * (n + 2) ^ (r + 2) * (d + 1) := by
          rw [pow_succ (n + 2) (r + 1)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (not_le_of_gt hm) (hmdeg.trans (hsum.trans hC))
