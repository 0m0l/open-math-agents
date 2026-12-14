import OMAStatements.S_mo_51085

namespace OMA.P_mo_51085

open Filter Topology MeasureTheory Cardinal Polynomial

/-! ## Section 1: The standard real subfield of `ℂ` -/

/-- The standard real subfield `ℝ ⊆ ℂ`. -/
noncomputable def realSubfield : Subfield ℂ :=
  Complex.ofRealHom.fieldRange

lemma realSubfield_carrier : (realSubfield : Set ℂ) = {z : ℂ | z.im = 0} := by
  ext z
  simp only [realSubfield, SetLike.mem_coe, RingHom.mem_fieldRange, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro hz
    refine ⟨z.re, ?_⟩
    exact Complex.ext rfl (by simpa using hz.symm)

lemma realSubfield_equiv : Nonempty (realSubfield ≃+* ℝ) := by
  let f : ℝ →+* realSubfield :=
    { toFun := fun r => ⟨(r : ℂ), ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let e : ℝ ≃+* realSubfield :=
    RingEquiv.ofBijective f
      ⟨fun x y h => Complex.ofReal_injective (congrArg Subtype.val h),
       fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
  exact ⟨e.symm⟩

lemma realSubfield_baire : BaireMeasurableSet (realSubfield : Set ℂ) := by
  rw [realSubfield_carrier]
  have hcl : IsClosed {z : ℂ | z.im = 0} :=
    isClosed_eq Complex.continuous_im continuous_const
  exact hcl.measurableSet.baireMeasurableSet

/-! ## Section 2: A thin compact Cantor set `X ⊆ ℝ` of cardinality `𝔠` -/

/-- The term `k ↦ (1/3)^((k+1)^2)` if `a k` else `0`. -/
noncomputable def phiTerm (a : ℕ → Bool) (k : ℕ) : ℝ :=
  if a k then ((1 : ℝ) / 3) ^ ((k + 1) ^ 2) else 0

/-- The super-lacunary Cantor map `(ℕ → Bool) → ℝ`. -/
noncomputable def phi (a : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, phiTerm a k

/-- Partial sum of `phi` up to `N`. -/
noncomputable def phiPrefix (N : ℕ) (a : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range N, phiTerm a k

/-- The thin Cantor set `X = range phi ⊆ ℝ`. -/
def X : Set ℝ := Set.range phi

/-- The image of `X` inside `ℂ`. -/
def Xℂ : Set ℂ := ((↑) : ℝ → ℂ) '' X

lemma one_third_nonneg : (0 : ℝ) ≤ (1 : ℝ) / 3 := by norm_num
lemma one_third_lt_one : ((1 : ℝ) / 3) < 1 := by norm_num

lemma phiTerm_nonneg (a : ℕ → Bool) (k : ℕ) : 0 ≤ phiTerm a k := by
  unfold phiTerm
  split_ifs
  · positivity
  · exact le_rfl

lemma phiTerm_le_pow (a : ℕ → Bool) (k : ℕ) :
    phiTerm a k ≤ ((1 : ℝ) / 3) ^ ((k + 1) ^ 2) := by
  unfold phiTerm
  split_ifs
  · exact le_rfl
  · positivity

lemma phiTerm_le_geom (a : ℕ → Bool) (k : ℕ) :
    phiTerm a k ≤ ((1 : ℝ) / 3) ^ k := by
  refine (phiTerm_le_pow a k).trans ?_
  apply pow_le_pow_of_le_one one_third_nonneg one_third_lt_one.le
  nlinarith

lemma summable_phiTerm (a : ℕ → Bool) : Summable (phiTerm a) := by
  refine Summable.of_nonneg_of_le (phiTerm_nonneg a) (phiTerm_le_geom a) ?_
  exact summable_geometric_of_lt_one one_third_nonneg one_third_lt_one

lemma phi_nonneg (a : ℕ → Bool) : 0 ≤ phi a :=
  tsum_nonneg (phiTerm_nonneg a)

lemma phi_le_two (a : ℕ → Bool) : phi a ≤ 2 := by
  have h1 : phi a ≤ ∑' k : ℕ, ((1 : ℝ) / 3) ^ k :=
    (summable_phiTerm a).tsum_le_tsum (phiTerm_le_geom a)
      (summable_geometric_of_lt_one one_third_nonneg one_third_lt_one)
  rw [tsum_geometric_of_lt_one one_third_nonneg one_third_lt_one] at h1
  linarith

lemma phi_tail_nonneg (N : ℕ) (a : ℕ → Bool) : 0 ≤ phi a - phiPrefix N a := by
  have h := (summable_phiTerm a).sum_add_tsum_nat_add N
  have hsub : phi a - phiPrefix N a = ∑' m : ℕ, phiTerm a (m + N) := by
    unfold phi phiPrefix
    linarith
  rw [hsub]
  exact tsum_nonneg fun m => phiTerm_nonneg a (m + N)

lemma phi_tail_le (N : ℕ) (a : ℕ → Bool) :
    phi a - phiPrefix N a ≤ (3 / 2 : ℝ) * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by
  have h := (summable_phiTerm a).sum_add_tsum_nat_add N
  have hsub : phi a - phiPrefix N a = ∑' m : ℕ, phiTerm a (m + N) := by
    unfold phi phiPrefix
    linarith
  rw [hsub]
  have hsum_maj : Summable (fun m : ℕ => ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) * ((1 : ℝ) / 3) ^ m) :=
    (summable_geometric_of_lt_one one_third_nonneg one_third_lt_one).mul_left _
  have hle : ∀ m : ℕ, phiTerm a (m + N) ≤ ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) * ((1 : ℝ) / 3) ^ m := by
    intro m
    refine (phiTerm_le_pow a (m + N)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_of_le_one one_third_nonneg one_third_lt_one.le
    have hexp : (m + N + 1) ^ 2 = (N + 1) ^ 2 + 2 * (N + 1) * m + m ^ 2 := by ring
    rw [hexp]
    have h2 : m ≤ 2 * (N + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hts : ∑' m : ℕ, phiTerm a (m + N) ≤
      ∑' m : ℕ, ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) * ((1 : ℝ) / 3) ^ m :=
    ((summable_phiTerm a).comp_injective (add_left_injective N)).tsum_le_tsum hle hsum_maj
  rw [tsum_mul_left, tsum_geometric_of_lt_one one_third_nonneg one_third_lt_one] at hts
  linarith

lemma phi_dist_of_prefix_eq {N : ℕ} {a b : ℕ → Bool} (h : ∀ k < N, a k = b k) :
    |phi a - phi b| ≤ 2 * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by
  have hpref : phiPrefix N a = phiPrefix N b := by
    unfold phiPrefix phiTerm
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h k (Finset.mem_range.mp hk)]
  have ha0 := phi_tail_nonneg N a
  have ha1 := phi_tail_le N a
  have hb0 := phi_tail_nonneg N b
  have hb1 := phi_tail_le N b
  have hpow : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma phi_injective : Function.Injective phi := by
  intro a b hab
  by_contra hne
  have hex : ∃ k, a k ≠ b k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  classical
  let N := Nat.find hex
  have hN : a N ≠ b N := Nat.find_spec hex
  have hlt : ∀ k < N, a k = b k := by
    intro k hk
    by_contra hk'
    exact Nat.find_min hex hk hk'
  have hpref : phiPrefix N a = phiPrefix N b := by
    unfold phiPrefix phiTerm
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hlt k (Finset.mem_range.mp hk)]
  have hstep : ∀ c : ℕ → Bool, phiPrefix (N + 1) c = phiPrefix N c + phiTerm c N := fun c => by
    unfold phiPrefix
    rw [Finset.sum_range_succ]
  have hpow_cmp : (3 / 2 : ℝ) * ((1 : ℝ) / 3) ^ ((N + 2) ^ 2) < ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by
    have hpow : ((1 : ℝ) / 3) ^ ((N + 2) ^ 2) ≤ ((1 : ℝ) / 3) ^ ((N + 1) ^ 2 + 3) := by
      apply pow_le_pow_of_le_one one_third_nonneg one_third_lt_one.le
      have hexp : (N + 2) ^ 2 = (N + 1) ^ 2 + 2 * N + 3 := by ring
      omega
    have hpos : (0 : ℝ) < ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by positivity
    rw [pow_add] at hpow
    have h3 : ((1 : ℝ) / 3) ^ 3 = 1 / 27 := by norm_num
    rw [h3] at hpow
    linarith
  cases haN : a N <;> cases hbN : b N
  · exact hN (haN.trans hbN.symm)
  · have h1 := phi_tail_nonneg (N + 1) b
    have h2 := phi_tail_le (N + 1) a
    rw [hstep b] at h1
    rw [hstep a, hpref] at h2
    have hta : phiTerm a N = 0 := by simp [phiTerm, haN]
    have htb : phiTerm b N = ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by simp [phiTerm, hbN]
    rw [hta] at h2
    rw [htb] at h1
    linarith
  · have h1 := phi_tail_nonneg (N + 1) a
    have h2 := phi_tail_le (N + 1) b
    rw [hstep a, hpref] at h1
    rw [hstep b] at h2
    have hta : phiTerm a N = ((1 : ℝ) / 3) ^ ((N + 1) ^ 2) := by simp [phiTerm, haN]
    have htb : phiTerm b N = 0 := by simp [phiTerm, hbN]
    rw [hta] at h1
    rw [htb] at h2
    linarith
  · exact hN (haN.trans hbN.symm)

lemma continuous_phi : Continuous phi := by
  refine continuous_tsum (fun k => ?_)
    (summable_geometric_of_lt_one one_third_nonneg one_third_lt_one)
    (fun k a => ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool =>
      if b then ((1 : ℝ) / 3) ^ ((k + 1) ^ 2) else 0)).comp (continuous_apply k)
  · rw [Real.norm_eq_abs, abs_of_nonneg (phiTerm_nonneg a k)]
    exact phiTerm_le_geom a k

lemma isCompact_X : IsCompact X :=
  isCompact_range continuous_phi

/-! ## Section 3: The relative algebraic closure `F` of `ℚ(X)` in `ℂ` -/

/-- The intermediate field `ℚ(X)` inside `ℂ`. -/
noncomputable def E : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ Xℂ

/-- The relative algebraic closure `F` of `ℚ(X)` inside `ℂ`. -/
noncomputable def F : IntermediateField E ℂ :=
  algebraicClosure E ℂ

/-- `F` viewed as a `Subfield ℂ`. -/
noncomputable def FSubfield : Subfield ℂ :=
  F.toSubfield

lemma Xℂ_subset_F : Xℂ ⊆ (FSubfield : Set ℂ) := by
  intro z hz
  have hzE : z ∈ E := IntermediateField.subset_adjoin ℚ Xℂ hz
  show z ∈ F
  exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr
    (isAlgebraic_algebraMap (R := E) (A := ℂ) ⟨z, hzE⟩)

lemma mk_FSubfield : #FSubfield = #ℂ := by
  apply le_antisymm
  · exact Cardinal.mk_subtype_le _
  · have h1 : #(ℕ → Bool) = 𝔠 := by
      simp [Cardinal.mk_pi, Cardinal.two_power_aleph0]
    have h2 : #(ℕ → Bool) ≤ #FSubfield := by
      refine Cardinal.mk_le_of_injective (f := fun a : ℕ → Bool =>
        (⟨(phi a : ℂ), Xℂ_subset_F ⟨phi a, ⟨a, rfl⟩, rfl⟩⟩ : FSubfield)) ?_
      intro a b hab
      exact phi_injective (Complex.ofReal_injective (congrArg Subtype.val hab))
    rw [Cardinal.mk_complex, ← h1]
    exact h2

lemma isAlgClosed_FSubfield : IsAlgClosed FSubfield :=
  (algebraicClosure.isAlgClosure E ℂ).isAlgClosed

/-- A ring isomorphism `ℂ ≃+* FSubfield`, obtained from Steinitz's classification theorem. -/
lemma exists_ringEquiv_FSubfield : Nonempty (ℂ ≃+* FSubfield) := by
  have : IsAlgClosed FSubfield := isAlgClosed_FSubfield
  have hC : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have hCF : Nonempty (ℂ ≃ FSubfield) := Cardinal.eq.mp mk_FSubfield.symm
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero hC hCF

/-! ## Section 4: Covering `F` by countably many polynomial root sets -/

/-- Parameter set where coordinates lie in `X` and the leading coefficient is bounded below. -/
def Kset (n d : ℕ) (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ X) ∧
    ((1 : ℝ) / (m + 1)) ≤ |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))|}

/-- Root set of polynomials with `coeffs` evaluated on `Kset`. -/
def Sset (n d : ℕ) (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) : Set ℂ :=
  {z | ∃ x ∈ Kset n d coeffs m,
    ∑ j : Fin (d + 2), ((MvPolynomial.aeval x (coeffs j) : ℝ) : ℂ) * z ^ (j : ℕ) = 0}

/-- Index type for the countable family of root sets `Sset`. -/
abbrev SIdx := Σ (n : ℕ) (d : ℕ), (Fin (d + 2) → MvPolynomial (Fin n) ℚ) × ℕ

lemma countable_finsupp {α β : Type*} [Zero β] [Countable α] [Countable β] :
    Countable (α →₀ β) := by
  classical
  refine Function.Injective.countable
    (f := fun g : α →₀ β => g.support.image fun a => (a, g a)) ?_
  intro g₁ g₂ h
  dsimp only at h
  ext a
  by_cases h₁ : a ∈ g₁.support
  · have hmem : (a, g₁ a) ∈ g₂.support.image fun x => (x, g₂ x) := by
      rw [← h]
      exact Finset.mem_image_of_mem _ h₁
    rcases Finset.mem_image.mp hmem with ⟨a', _, ha'⟩
    have haeq : a' = a := congrArg Prod.fst ha'
    have hveq : g₂ a' = g₁ a := congrArg Prod.snd ha'
    rw [haeq] at hveq
    exact hveq.symm
  · by_cases h₂ : a ∈ g₂.support
    · have hmem : (a, g₂ a) ∈ g₁.support.image fun x => (x, g₁ x) := by
        rw [h]
        exact Finset.mem_image_of_mem _ h₂
      rcases Finset.mem_image.mp hmem with ⟨a', ha', haeq⟩
      have : a' = a := congrArg Prod.fst haeq
      exact absurd (this ▸ ha') h₁
    · rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

lemma countable_SIdx : Countable SIdx := by
  have hmv : ∀ n : ℕ, Countable (MvPolynomial (Fin n) ℚ) := fun n => by
    classical
    have : Countable (Fin n →₀ ℕ) := countable_finsupp (α := Fin n) (β := ℕ)
    refine Function.Injective.countable
      (f := fun p : MvPolynomial (Fin n) ℚ => p.support.image fun s => (s, p.coeff s)) ?_
    intro p₁ p₂ h
    dsimp only at h
    ext s
    by_cases h₁ : s ∈ p₁.support
    · have hmem : (s, p₁.coeff s) ∈ p₂.support.image fun x => (x, p₂.coeff x) := by
        rw [← h]
        exact Finset.mem_image_of_mem _ h₁
      rcases Finset.mem_image.mp hmem with ⟨s', _, hs'⟩
      have hseq : s' = s := congrArg Prod.fst hs'
      have hveq : p₂.coeff s' = p₁.coeff s := congrArg Prod.snd hs'
      rw [hseq] at hveq
      exact hveq.symm
    · by_cases h₂ : s ∈ p₂.support
      · have hmem : (s, p₂.coeff s) ∈ p₁.support.image fun x => (x, p₁.coeff x) := by
          rw [h]
          exact Finset.mem_image_of_mem _ h₂
        rcases Finset.mem_image.mp hmem with ⟨s', hs', hseq⟩
        have : s' = s := congrArg Prod.fst hseq
        exact absurd (this ▸ hs') h₁
      · rw [MvPolynomial.notMem_support_iff.mp h₁, MvPolynomial.notMem_support_iff.mp h₂]
  have : ∀ n : ℕ, Countable (MvPolynomial (Fin n) ℚ) := hmv
  infer_instance

/-- The `ℚ`-subalgebra of `ℂ` generated by `Xℂ`. -/
noncomputable def A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ Xℂ

lemma mem_E_eq_div {w : ℂ} (hw : w ∈ E) :
    ∃ a b : ℂ, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ w = a / b := by
  let Q : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ a b : ℂ, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ z = a / b}
      zero_mem' := ⟨0, 1, A.zero_mem, A.one_mem, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, A.one_mem, A.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          A.add_mem (A.mul_mem ha₁ hb₂) (A.mul_mem ha₂ hb₁),
          A.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
        field_simp
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, A.mul_mem ha₁ ha₂, A.mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, by ring⟩
      inv_mem' := by
        rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, 1, A.zero_mem, A.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, a, hb, ha, ha0, by field_simp⟩
      algebraMap_mem' := fun q =>
        ⟨algebraMap ℚ ℂ q, 1, A.algebraMap_mem q, A.one_mem, one_ne_zero, by simp⟩ }
  have hle : E ≤ Q := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    ⟨x, 1, Algebra.subset_adjoin hx, A.one_mem, one_ne_zero, by simp⟩
  exact hle hw

lemma mem_A_exists_finset {w : ℂ} (hw : w ∈ A) :
    ∃ s : Finset ℝ, (∀ r ∈ s, r ∈ X) ∧
      w ∈ Algebra.adjoin ℚ (((↑) : ℝ → ℂ) '' (s : Set ℝ)) := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩
    refine ⟨{r}, by simpa using hr, Algebra.subset_adjoin ?_⟩
    exact ⟨r, by simp, rfl⟩
  | algebraMap q =>
    exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ q⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨s₁, hs₁, hx₁⟩
    rcases hy with ⟨s₂, hs₂, hy₂⟩
    classical
    refine ⟨s₁ ∪ s₂, fun r hr => ?_, ?_⟩
    · rcases Finset.mem_union.mp hr with h | h
      · exact hs₁ r h
      · exact hs₂ r h
    · refine Subalgebra.add_mem _ ?_ ?_
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hx₁
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hy₂
  | mul x y _ _ hx hy =>
    rcases hx with ⟨s₁, hs₁, hx₁⟩
    rcases hy with ⟨s₂, hs₂, hy₂⟩
    classical
    refine ⟨s₁ ∪ s₂, fun r hr => ?_, ?_⟩
    · rcases Finset.mem_union.mp hr with h | h
      · exact hs₁ r h
      · exact hs₂ r h
    · refine Subalgebra.mul_mem _ ?_ ?_
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hx₁
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hy₂

lemma ofReal_mvPolynomial_aeval {n : ℕ} (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℚ) :
    ((MvPolynomial.aeval x p : ℝ) : ℂ) = MvPolynomial.aeval (fun i => (x i : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma FSubfield_subset_iUnion_Sset :
    (FSubfield : Set ℂ) ⊆ ⋃ idx : SIdx, Sset idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
  intro z hz
  have halg : IsAlgebraic E z := (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp hz
  rcases halg with ⟨P, hP0, hPz⟩
  have heval : ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) * z ^ j = 0 := by
    have h1 : P.eval₂ (algebraMap E ℂ) z = 0 := by
      simpa [Polynomial.aeval_def] using hPz
    rw [Polynomial.eval₂_eq_sum_range] at h1
    exact h1
  have hcoeff : ∀ j : Fin (P.natDegree + 1),
      ∃ a b : ℂ, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ (P.coeff (j : ℕ) : ℂ) = a / b := fun j =>
    mem_E_eq_div (P.coeff (j : ℕ)).2
  choose a b ha hb hb0 hab using hcoeff
  let D : ℂ := ∏ k : Fin (P.natDegree + 1), b k
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hb0 k
  let c : Fin (P.natDegree + 1) → ℂ := fun j => D * (P.coeff (j : ℕ) : ℂ)
  have hc_mem : ∀ j : Fin (P.natDegree + 1), c j ∈ A := by
    intro j
    classical
    have hprod : D = b j * ∏ k ∈ Finset.univ.erase j, b k := by
      dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)]
    have hcj : c j = a j * ∏ k ∈ Finset.univ.erase j, b k := by
      dsimp only [c]
      rw [hab j, hprod]
      have hbj := hb0 j
      field_simp
    rw [hcj]
    exact A.mul_mem (ha j) (A.prod_mem fun k _ => hb k)
  have hc_sum : ∑ j : Fin (P.natDegree + 1), c j * z ^ (j : ℕ) = 0 := by
    have h2 : ∑ j : Fin (P.natDegree + 1), c j * z ^ (j : ℕ) =
        D * ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) * z ^ j := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => D * (P.coeff j : ℂ) * z ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2, heval, mul_zero]
  have hlead_ne : c (Fin.last P.natDegree) ≠ 0 := by
    dsimp only [c]
    refine mul_ne_zero hD_ne ?_
    have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact fun h => hlc (Subtype.ext h)
  have hdeg_pos : 1 ≤ P.natDegree := by
    by_contra hlt
    have hdeg0 : P.natDegree = 0 := by omega
    have hsingle : ∑ j : Fin (P.natDegree + 1), c j * z ^ (j : ℕ) =
        c (Fin.last P.natDegree) * z ^ (Fin.last P.natDegree : ℕ) := by
      refine Finset.sum_eq_single (Fin.last P.natDegree) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro j _ hj
      exfalso
      apply hj
      apply Fin.ext
      have := j.isLt
      simp [hdeg0] at this ⊢
      omega
    rw [hsingle, Fin.val_last] at hc_sum
    have hz0 : z ^ P.natDegree = 1 := by rw [hdeg0, pow_zero]
    rw [hz0, mul_one] at hc_sum
    exact hlead_ne hc_sum
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d + 1 := ⟨P.natDegree - 1, by omega⟩
  let c' : Fin (d + 2) → ℂ := fun j => c ⟨j.1, by omega⟩
  have hc'_mem : ∀ j : Fin (d + 2), c' j ∈ A := fun j => hc_mem ⟨j.1, by omega⟩
  have hc'_sum : ∑ j : Fin (d + 2), c' j * z ^ (j : ℕ) = 0 := by
    rw [← hc_sum]
    refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => rfl)
  have hc'_lead : c' (Fin.last (d + 1)) ≠ 0 := by
    have hfin : (⟨(Fin.last (d + 1)).1, by omega⟩ : Fin (P.natDegree + 1)) =
        Fin.last P.natDegree := Fin.ext (by simp [hd])
    dsimp only [c']
    rw [hfin]
    exact hlead_ne
  choose sf hsf_sub hsf_mem using fun j => mem_A_exists_finset (hc'_mem j)
  classical
  let S : Finset ℝ := Finset.univ.biUnion sf
  have hS_sub : ∀ r ∈ S, r ∈ X := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨j, _, hj⟩
    exact hsf_sub j r hj
  let n : ℕ := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  let x : Fin n → ℝ := fun i => (e i).val
  have hx_mem : ∀ i, x i ∈ X := fun i => hS_sub (e i).val (e i).2
  have hrange : Set.range (fun i : Fin n => (x i : ℂ)) = ((↑) : ℝ → ℂ) '' (S : Set ℝ) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨x i, (e i).2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨e.symm ⟨r, hr⟩, by simp [x]⟩
  have hc'_in_range : ∀ j : Fin (d + 2),
      ∃ p : MvPolynomial (Fin n) ℚ, MvPolynomial.aeval (fun i => (x i : ℂ)) p = c' j := by
    intro j
    have hmemS : c' j ∈ Algebra.adjoin ℚ (Set.range (fun i : Fin n => (x i : ℂ))) := by
      rw [hrange]
      refine Algebra.adjoin_mono (Set.image_mono ?_) (hsf_mem j)
      exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem sf (Finset.mem_univ j))
    rw [Algebra.adjoin_range_eq_range_aeval] at hmemS
    exact hmemS
  choose coeffs hcoeffs using hc'_in_range
  have hlead_real_ne : MvPolynomial.aeval x (coeffs (Fin.last (d + 1))) ≠ 0 := by
    intro h0
    apply hc'_lead
    rw [← hcoeffs (Fin.last (d + 1)), ← ofReal_mvPolynomial_aeval, h0, Complex.ofReal_zero]
  have hpos : 0 < |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))| :=
    abs_pos.mpr hlead_real_ne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  refine Set.mem_iUnion.mpr ⟨⟨n, d, coeffs, m⟩, x, ⟨hx_mem, hm.le⟩, ?_⟩
  convert hc'_sum using 2 with j
  rw [ofReal_mvPolynomial_aeval, hcoeffs j]

/-! ## Section 5: Continuity, Lipschitz bounds, and compactness of `Sset` -/

lemma continuous_mvPolynomial_aeval {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (q : ℝ)))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply i)

lemma mvPolynomial_lipschitz_on_box {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Fin n → ℝ,
      (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
      |MvPolynomial.aeval x p - MvPolynomial.aeval y p| ≤ L * ‖x - y‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨0, le_rfl, fun x y _ _ => ?_⟩
    simp
  | add p q hp hq =>
    rcases hp with ⟨Lp, hLp, hLipP⟩
    rcases hq with ⟨Lq, hLq, hLipQ⟩
    refine ⟨Lp + Lq, by linarith, fun x y hx hy => ?_⟩
    simp only [map_add]
    have h1 := hLipP x y hx hy
    have h2 := hLipQ x y hx hy
    calc |(MvPolynomial.aeval x p + MvPolynomial.aeval x q) -
            (MvPolynomial.aeval y p + MvPolynomial.aeval y q)|
        = |(MvPolynomial.aeval x p - MvPolynomial.aeval y p) +
            (MvPolynomial.aeval x q - MvPolynomial.aeval y q)| := by ring_nf
      _ ≤ |MvPolynomial.aeval x p - MvPolynomial.aeval y p| +
            |MvPolynomial.aeval x q - MvPolynomial.aeval y q| := abs_add_le _ _
      _ ≤ Lp * ‖x - y‖ + Lq * ‖x - y‖ := add_le_add h1 h2
      _ = (Lp + Lq) * ‖x - y‖ := by ring
  | mul_X p i hp =>
    rcases hp with ⟨Lp, hLp, hLipP⟩
    have hcomp : IsCompact (Set.univ.pi (fun _ : Fin n => Set.Icc (-2 : ℝ) 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_mvPolynomial_aeval p).continuousOn
    let M' : ℝ := max M 0
    refine ⟨2 * Lp + M', by positivity, fun x y hx hy => ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    have hx_mem : x ∈ Set.univ.pi (fun _ : Fin n => Set.Icc (-2 : ℝ) 2) := fun j _ =>
      abs_le.mp (hx j)
    have hpx : |MvPolynomial.aeval x p| ≤ M' := by
      have := hM x hx_mem
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left M 0)
    have hxy_i : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
    have h1 := hLipP x y hx hy
    have h2 : |y i| ≤ 2 := hy i
    calc |MvPolynomial.aeval x p * x i - MvPolynomial.aeval y p * y i|
        = |(MvPolynomial.aeval x p - MvPolynomial.aeval y p) * y i +
            MvPolynomial.aeval x p * (x i - y i)| := by ring_nf
      _ ≤ |(MvPolynomial.aeval x p - MvPolynomial.aeval y p) * y i| +
            |MvPolynomial.aeval x p * (x i - y i)| := abs_add_le _ _
      _ = |MvPolynomial.aeval x p - MvPolynomial.aeval y p| * |y i| +
            |MvPolynomial.aeval x p| * |x i - y i| := by rw [abs_mul, abs_mul]
      _ ≤ (Lp * ‖x - y‖) * 2 + M' * ‖x - y‖ := by
          gcongr
      _ = (2 * Lp + M') * ‖x - y‖ := by ring

lemma isCompact_Kset (n d : ℕ) (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) :
    IsCompact (Kset n d coeffs m) := by
  have hpi : IsCompact (Set.univ.pi (fun _ : Fin n => X)) :=
    isCompact_univ_pi fun _ => isCompact_X
  have hcl : IsClosed {x : Fin n → ℝ |
      ((1 : ℝ) / (m + 1)) ≤ |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))|} :=
    isClosed_le continuous_const (continuous_mvPolynomial_aeval _).abs
  have heq : Kset n d coeffs m =
      (Set.univ.pi (fun _ : Fin n => X)) ∩
      {x : Fin n → ℝ | ((1 : ℝ) / (m + 1)) ≤ |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))|} := by
    ext x
    simp [Kset]
  rw [heq]
  exact hpi.inter_right hcl

lemma Sset_bounded (n d : ℕ) (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ Sset n d coeffs m, ‖z‖ ≤ R := by
  have hK := isCompact_Kset n d coeffs m
  have hbdd : ∀ j : Fin (d + 2), ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ Kset n d coeffs m, |MvPolynomial.aeval x (coeffs j)| ≤ B := by
    intro j
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (continuous_mvPolynomial_aeval (coeffs j)).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    have := hB x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose B hB0 hB using hbdd
  let M : ℝ := ∑ j : Fin (d + 2), B j
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hB0 j
  refine ⟨max 1 (((m : ℝ) + 1) * M), le_max_left _ _, fun z hz => ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · exact hz1.trans (le_max_left _ _)
  · push Not at hz1
    rcases hz with ⟨x, hxK, hsum⟩
    have hsplit : ((MvPolynomial.aeval x (coeffs (Fin.last (d + 1))) : ℝ) : ℂ) * z ^ (d + 1) =
        - ∑ j : Fin (d + 1), ((MvPolynomial.aeval x (coeffs j.castSucc) : ℝ) : ℂ) * z ^ (j : ℕ) := by
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_castSucc, Fin.val_last] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    have hnorm_lhs : |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))| * ‖z‖ ^ (d + 1) ≤
        M * ‖z‖ ^ d := by
      have hl : ‖((MvPolynomial.aeval x (coeffs (Fin.last (d + 1))) : ℝ) : ℂ) * z ^ (d + 1)‖ =
          |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))| * ‖z‖ ^ (d + 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      rw [← hl, hsplit, norm_neg]
      calc ‖∑ j : Fin (d + 1), ((MvPolynomial.aeval x (coeffs j.castSucc) : ℝ) : ℂ) * z ^ (j : ℕ)‖
          ≤ ∑ j : Fin (d + 1),
              ‖((MvPolynomial.aeval x (coeffs j.castSucc) : ℝ) : ℂ) * z ^ (j : ℕ)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin (d + 1), |MvPolynomial.aeval x (coeffs j.castSucc)| * ‖z‖ ^ (j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        _ ≤ ∑ j : Fin (d + 1), B j.castSucc * ‖z‖ ^ d := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hjle : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
            have hzp : ‖z‖ ^ (j : ℕ) ≤ ‖z‖ ^ d := pow_le_pow_right₀ hz1.le hjle
            have hBj := hB j.castSucc x hxK
            have hBj0 := hB0 j.castSucc
            gcongr
        _ = (∑ j : Fin (d + 1), B j.castSucc) * ‖z‖ ^ d := (Finset.sum_mul _ _ _).symm
        _ ≤ M * ‖z‖ ^ d := by
            have hsub : ∑ j : Fin (d + 1), B j.castSucc ≤ M := by
              have hM_eq : M = (∑ j : Fin (d + 1), B j.castSucc) + B (Fin.last (d + 1)) :=
                Fin.sum_univ_castSucc B
              linarith [hB0 (Fin.last (d + 1))]
            gcongr
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hzd_pos : (0 : ℝ) < ‖z‖ ^ d := by positivity
    have hlead := hxK.2
    have h1 : ((1 : ℝ) / ((m : ℝ) + 1)) * ‖z‖ ^ (d + 1) ≤ M * ‖z‖ ^ d := by
      have : ((1 : ℝ) / ((m : ℝ) + 1)) * ‖z‖ ^ (d + 1) ≤
          |MvPolynomial.aeval x (coeffs (Fin.last (d + 1)))| * ‖z‖ ^ (d + 1) := by gcongr
      exact this.trans hnorm_lhs
    rw [pow_succ] at h1
    have h2 : ((1 : ℝ) / ((m : ℝ) + 1)) * ‖z‖ ≤ M := by
      nlinarith
    have h3 : ‖z‖ ≤ ((m : ℝ) + 1) * M := by
      have := mul_le_mul_of_nonneg_left h2 hm_pos.le
      have hcancel : ((m : ℝ) + 1) * (((1 : ℝ) / ((m : ℝ) + 1)) * ‖z‖) = ‖z‖ := by
        field_simp
      linarith
    exact h3.trans (le_max_right _ _)

lemma isClosed_Sset (n d : ℕ) (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) :
    IsClosed (Sset n d coeffs m) := by
  obtain ⟨R, _, hR⟩ := Sset_bounded n d coeffs m
  let P : Set (ℂ × (Fin n → ℝ)) :=
    (Metric.closedBall (0 : ℂ) R ×ˢ Kset n d coeffs m) ∩
    {p | ∑ j : Fin (d + 2), ((MvPolynomial.aeval p.2 (coeffs j) : ℝ) : ℂ) * p.1 ^ (j : ℕ) = 0}
  have hP_comp : IsCompact P := by
    refine ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Kset n d coeffs m)).inter_right ?_
    refine isClosed_eq ?_ continuous_const
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous (fun p : ℂ × (Fin n → ℝ) =>
        ((MvPolynomial.aeval p.2 (coeffs j) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_mvPolynomial_aeval (coeffs j)).comp continuous_snd)
    have h2 : Continuous (fun p : ℂ × (Fin n → ℝ) => p.1 ^ (j : ℕ)) :=
      (continuous_fst).pow (j : ℕ)
    exact h1.mul h2
  have himg : Prod.fst '' P = Sset n d coeffs m := by
    ext z
    constructor
    · rintro ⟨⟨z', x⟩, ⟨⟨_, hxK⟩, hsum⟩, rfl⟩
      exact ⟨x, hxK, hsum⟩
    · intro hz
      rcases hz with ⟨x, hxK, hsum⟩
      refine ⟨(z, x), ⟨⟨?_, hxK⟩, hsum⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR z ⟨x, hxK, hsum⟩
  rw [← himg]
  exact (hP_comp.image continuous_fst).isClosed

/-! ## Section 6: Measure zero of `Complex.re '' Sset` and meagerness of `F` -/

lemma multiset_pow_lt_prod {M : Multiset ℝ} {c : ℝ} (hc : 0 ≤ c) (hpos : 0 < M.card)
    (hlt : ∀ r ∈ M, c < r) : c ^ M.card < M.prod := by
  induction M using Multiset.induction_on with
  | empty => simp at hpos
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    have ha : c < a := hlt a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · subst hs; simpa using ha
    · have hs_pos : 0 < s.card := Multiset.card_pos.mpr hs
      have hih := ih hs_pos fun r hr => hlt r (Multiset.mem_cons_of_mem hr)
      exact mul_lt_mul'' ha hih hc (pow_nonneg hc _)

lemma multiset_exists_le_rpow {M : Multiset ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hpos : 0 < M.card) (hprod : M.prod ≤ B) :
    ∃ r ∈ M, r ≤ B ^ ((1 : ℝ) / (M.card : ℝ)) := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hpos
  have hpow : (B ^ ((1 : ℝ) / (M.card : ℝ))) ^ M.card = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    have hmul : ((1 : ℝ) / (M.card : ℝ)) * (M.card : ℝ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hlt_prod : (B ^ ((1 : ℝ) / (M.card : ℝ))) ^ M.card < M.prod :=
    multiset_pow_lt_prod (Real.rpow_nonneg hB _) hpos h
  linarith

/-- Polynomial over `ℂ` formed from `coeffs` evaluated at `y : Fin n → ℝ`. -/
noncomputable def polyAt {n d : ℕ} (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ)
    (y : Fin n → ℝ) : Polynomial ℂ :=
  ∑ j : Fin (d + 2), Polynomial.C ((MvPolynomial.aeval y (coeffs j) : ℝ) : ℂ) *
    Polynomial.X ^ (j : ℕ)

lemma polyAt_eval {n d : ℕ} (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ)
    (y : Fin n → ℝ) (z : ℂ) :
    (polyAt coeffs y).eval z =
      ∑ j : Fin (d + 2), ((MvPolynomial.aeval y (coeffs j) : ℝ) : ℂ) * z ^ (j : ℕ) := by
  unfold polyAt
  simp [Polynomial.eval_finsetSum]

lemma polyAt_coeff {n d : ℕ} (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ)
    (y : Fin n → ℝ) (k : ℕ) :
    (polyAt coeffs y).coeff k =
      if h : k < d + 2 then ((MvPolynomial.aeval y (coeffs ⟨k, h⟩) : ℝ) : ℂ) else 0 := by
  unfold polyAt
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (d + 2))]
    · simp
    · intro j _ hj
      have hne : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ (j : ℕ) := fun h => hk (h ▸ j.isLt)
    simp [hne]

lemma polyAt_natDegree {n d : ℕ} (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ)
    (y : Fin n → ℝ) (hy : MvPolynomial.aeval y (coeffs (Fin.last (d + 1))) ≠ 0) :
    (polyAt coeffs y).natDegree = d + 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [polyAt_coeff]
    have hnot : ¬ k < d + 2 := by omega
    simp [hnot]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [polyAt_coeff]
    have hlt : d + 1 < d + 2 := by omega
    simp only [hlt, ↓reduceDIte]
    have hlast : (⟨d + 1, hlt⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
    rw [hlast]
    exact Complex.ofReal_ne_zero.mpr hy

lemma polyAt_leadingCoeff {n d : ℕ} (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ)
    (y : Fin n → ℝ) (hy : MvPolynomial.aeval y (coeffs (Fin.last (d + 1))) ≠ 0) :
    (polyAt coeffs y).leadingCoeff =
      ((MvPolynomial.aeval y (coeffs (Fin.last (d + 1))) : ℝ) : ℂ) := by
  rw [Polynomial.leadingCoeff, polyAt_natDegree coeffs y hy, polyAt_coeff]
  have hlt : d + 1 < d + 2 := by omega
  simp only [hlt, ↓reduceDIte]
  rfl

lemma root_perturbation {n d : ℕ} (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hLip : ∀ j : Fin (d + 2), ∀ x ∈ Kset n d coeffs m, ∀ y ∈ Kset n d coeffs m,
      |MvPolynomial.aeval x (coeffs j) - MvPolynomial.aeval y (coeffs j)| ≤ L * ‖x - y‖)
    {x y : Fin n → ℝ} (hx : x ∈ Kset n d coeffs m) (hy : y ∈ Kset n d coeffs m)
    {z : ℂ} (hzR : ‖z‖ ≤ R) (hz : (polyAt coeffs x).eval z = 0) :
    ∃ w ∈ (polyAt coeffs y).roots,
      ‖z - w‖ ≤ ((((m : ℝ) + 1) * (d + 2) * L * R ^ (d + 1)) * ‖x - y‖) ^
        ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
  have hy_lead_pos : 0 < |MvPolynomial.aeval y (coeffs (Fin.last (d + 1)))| :=
    lt_of_lt_of_le (by positivity) hy.2
  have hy_lead_ne : MvPolynomial.aeval y (coeffs (Fin.last (d + 1))) ≠ 0 :=
    abs_pos.mp hy_lead_pos
  set Q := polyAt coeffs y with hQ_def
  have hQ_deg : Q.natDegree = d + 1 := polyAt_natDegree coeffs y hy_lead_ne
  have hQ_lc : Q.leadingCoeff = ((MvPolynomial.aeval y (coeffs (Fin.last (d + 1))) : ℝ) : ℂ) :=
    polyAt_leadingCoeff coeffs y hy_lead_ne
  have hQ_lc_ne : Q.leadingCoeff ≠ 0 := by
    rw [hQ_lc]
    exact Complex.ofReal_ne_zero.mpr hy_lead_ne
  let M : Polynomial ℂ := Polynomial.C Q.leadingCoeff⁻¹ * Q
  have hM_monic : M.Monic := by
    dsimp only [M]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hQ_lc_ne]
  have hM_deg : M.natDegree = d + 1 := by
    dsimp only [M]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hQ_lc_ne), hQ_deg]
  have hM_splits : M.Splits := IsAlgClosed.splits M
  have hM_card : M.roots.card = d + 1 := by
    rw [← hM_deg, ← Polynomial.splits_iff_card_roots]
    exact hM_splits
  have hM_prod : (M.roots.map fun w => Polynomial.X - Polynomial.C w).prod = M :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hM_monic (hM_card.trans hM_deg.symm)
  have hM_roots_eq : M.roots = Q.roots := by
    dsimp only [M]
    exact Polynomial.roots_C_mul Q (inv_ne_zero hQ_lc_ne)
  have heval_M : M.eval z = (M.roots.map fun w => z - w).prod := by
    rw [← hM_prod, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    ext w
    simp
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have hnorm_M : ‖M.eval z‖ = (M.roots.map fun w => ‖z - w‖).prod := by
    rw [heval_M, hnorm_prod, Multiset.map_map]
    rfl
  have hnorm_Q : ‖Q.eval z‖ ≤ ((d + 2 : ℝ) * L * R ^ (d + 1)) * ‖x - y‖ := by
    have hdiff : Q.eval z =
        ∑ j : Fin (d + 2),
          ((MvPolynomial.aeval y (coeffs j) - MvPolynomial.aeval x (coeffs j) : ℝ) : ℂ) *
            z ^ (j : ℕ) := by
      have h1 : Q.eval z = Q.eval z - (polyAt coeffs x).eval z := by rw [hz, sub_zero]
      rw [h1, hQ_def, polyAt_eval, polyAt_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hdiff]
    calc ‖∑ j : Fin (d + 2),
            ((MvPolynomial.aeval y (coeffs j) - MvPolynomial.aeval x (coeffs j) : ℝ) : ℂ) *
              z ^ (j : ℕ)‖
        ≤ ∑ j : Fin (d + 2),
            ‖((MvPolynomial.aeval y (coeffs j) - MvPolynomial.aeval x (coeffs j) : ℝ) : ℂ) *
              z ^ (j : ℕ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin (d + 2),
            |MvPolynomial.aeval y (coeffs j) - MvPolynomial.aeval x (coeffs j)| *
              ‖z‖ ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ ∑ j : Fin (d + 2), (L * ‖x - y‖) * R ^ (d + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj1 : |MvPolynomial.aeval y (coeffs j) - MvPolynomial.aeval x (coeffs j)| ≤
              L * ‖x - y‖ := by
            rw [abs_sub_comm]
            exact hLip j x hx y hy
          have hj2 : ‖z‖ ^ (j : ℕ) ≤ R ^ (d + 1) :=
            (pow_le_pow_left₀ (norm_nonneg z) hzR _).trans
              (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp j.isLt))
          exact mul_le_mul hj1 hj2 (pow_nonneg (norm_nonneg z) _) (mul_nonneg hL (norm_nonneg _))
      _ = ((d + 2 : ℝ) * L * R ^ (d + 1)) * ‖x - y‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hM_eval_norm : ‖M.eval z‖ ≤ (((m : ℝ) + 1) * (d + 2) * L * R ^ (d + 1)) * ‖x - y‖ := by
    have hMe : ‖M.eval z‖ = ‖Q.eval z‖ / |MvPolynomial.aeval y (coeffs (Fin.last (d + 1)))| := by
      dsimp only [M]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv, hQ_lc,
        Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div]
    rw [hMe]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : (|MvPolynomial.aeval y (coeffs (Fin.last (d + 1)))|)⁻¹ ≤ (m : ℝ) + 1 := by
      have h2 := hy.2
      rw [one_div] at h2
      exact (inv_le_comm₀ hy_lead_pos hm_pos).mpr h2
    calc ‖Q.eval z‖ / |MvPolynomial.aeval y (coeffs (Fin.last (d + 1)))|
        = ‖Q.eval z‖ * (|MvPolynomial.aeval y (coeffs (Fin.last (d + 1)))|)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (((d + 2 : ℝ) * L * R ^ (d + 1)) * ‖x - y‖) * ((m : ℝ) + 1) := by
          exact mul_le_mul hnorm_Q hinv (inv_nonneg.mpr hy_lead_pos.le)
            (by positivity)
      _ = (((m : ℝ) + 1) * (d + 2) * L * R ^ (d + 1)) * ‖x - y‖ := by ring
  let dists : Multiset ℝ := M.roots.map fun w => ‖z - w‖
  have hdists_card : dists.card = d + 1 := by
    dsimp only [dists]
    rw [Multiset.card_map, hM_card]
  have hdists_prod : dists.prod ≤ (((m : ℝ) + 1) * (d + 2) * L * R ^ (d + 1)) * ‖x - y‖ := by
    rw [← hnorm_M]
    exact hM_eval_norm
  obtain ⟨r, hr_mem, hr_le⟩ := multiset_exists_le_rpow (M := dists)
    (by positivity) (by omega) hdists_prod
  rcases Multiset.mem_map.mp hr_mem with ⟨w, hw_mem, rfl⟩
  rw [hdists_card] at hr_le
  rw [hM_roots_eq] at hw_mem
  exact ⟨w, hw_mem, hr_le⟩

lemma volume_re_Sset_eq_zero (n d : ℕ)
    (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) :
    volume (Complex.re '' Sset n d coeffs m) = 0 := by
  obtain ⟨R, hR1, hR⟩ := Sset_bounded n d coeffs m
  have hLipAll : ∀ j : Fin (d + 2), ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : Fin n → ℝ, (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
        |MvPolynomial.aeval x (coeffs j) - MvPolynomial.aeval y (coeffs j)| ≤ L * ‖x - y‖ :=
    fun j => mvPolynomial_lipschitz_on_box (coeffs j)
  choose Lj hLj0 hLj using hLipAll
  let L : ℝ := ∑ j : Fin (d + 2), Lj j
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => hLj0 j
  have hLip : ∀ j : Fin (d + 2), ∀ x ∈ Kset n d coeffs m, ∀ y ∈ Kset n d coeffs m,
      |MvPolynomial.aeval x (coeffs j) - MvPolynomial.aeval y (coeffs j)| ≤ L * ‖x - y‖ := by
    intro j x hx y hy
    have hx2 : ∀ i, |x i| ≤ 2 := by
      intro i
      rcases hx.1 i with ⟨a, ha⟩
      rw [← ha, abs_of_nonneg (phi_nonneg a)]
      exact phi_le_two a
    have hy2 : ∀ i, |y i| ≤ 2 := by
      intro i
      rcases hy.1 i with ⟨a, ha⟩
      rw [← ha, abs_of_nonneg (phi_nonneg a)]
      exact phi_le_two a
    have hle : Lj j ≤ L :=
      Finset.single_le_sum (fun k _ => hLj0 k) (Finset.mem_univ j)
    exact (hLj j x y hx2 hy2).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  let C : ℝ := ((m : ℝ) + 1) * (d + 2) * L * R ^ (d + 1)
  have hC0 : 0 ≤ C := by positivity
  -- Show volume ≤ ENNReal.ofReal (2^(n*N) * (d+1) * (2 * ρ_N)) for every N
  have hvol_bound : ∀ N : ℕ,
      volume (Complex.re '' Sset n d coeffs m) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * N) * ((d + 1 : ℕ) : ℝ) *
          (2 * (C * (2 * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
    intro N
    classical
    let δ : ℝ := 2 * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2)
    let ρ : ℝ := (C * δ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
    let cell : (Fin n → Fin N → Bool) → Set (Fin n → ℝ) := fun p =>
      {x ∈ Kset n d coeffs m | ∀ i : Fin n, ∃ a : ℕ → Bool, x i = phi a ∧ ∀ k : Fin N, a k = p i k}
    let cover : (Fin n → Fin N → Bool) → Set ℝ := fun p =>
      if h : (cell p).Nonempty then
        ⋃ w ∈ (polyAt coeffs h.some).roots.toFinset, Set.Icc (w.re - ρ) (w.re + ρ)
      else ∅
    have hsub : Complex.re '' Sset n d coeffs m ⊆ ⋃ p : Fin n → Fin N → Bool, cover p := by
      rintro t ⟨z, hzS, rfl⟩
      rcases hzS with ⟨x, hxK, hsum⟩
      choose ax hax using hxK.1
      let p : Fin n → Fin N → Bool := fun i k => ax i k
      have hx_cell : x ∈ cell p := ⟨hxK, fun i => ⟨ax i, (hax i).symm, fun _ => rfl⟩⟩
      have hne : (cell p).Nonempty := ⟨x, hx_cell⟩
      refine Set.mem_iUnion.mpr ⟨p, ?_⟩
      dsimp only [cover]
      rw [dif_pos hne]
      let y := hne.some
      have hy_cell : y ∈ cell p := hne.some_mem
      have hxy : ‖x - y‖ ≤ δ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rcases hx_cell.2 i with ⟨a, hxa, hap⟩
        rcases hy_cell.2 i with ⟨b, hyb, hbp⟩
        rw [Pi.sub_apply, Real.norm_eq_abs, hxa, hyb]
        exact phi_dist_of_prefix_eq fun k hk => (hap ⟨k, hk⟩).trans (hbp ⟨k, hk⟩).symm
      have hz_eval : (polyAt coeffs x).eval z = 0 := by
        rw [polyAt_eval]
        exact hsum
      obtain ⟨w, hw_mem, hzw⟩ := root_perturbation coeffs m hL0 hR1 hLip hxK hy_cell.1
        (hR z ⟨x, hxK, hsum⟩) hz_eval
      have hzw' : ‖z - w‖ ≤ ρ := by
        refine hzw.trans ?_
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hxy hC0) (by positivity)
      have hre : |z.re - w.re| ≤ ρ := by
        have h1 : |z.re - w.re| = |(z - w).re| := by simp
        rw [h1]
        exact (Complex.abs_re_le_norm (z - w)).trans hzw'
      refine Set.mem_iUnion₂.mpr ⟨w, Multiset.mem_toFinset.mpr hw_mem, ?_⟩
      rw [Set.mem_Icc]
      have := abs_le.mp hre
      constructor <;> linarith
    have hcov_vol : ∀ p : Fin n → Fin N → Bool,
        volume (cover p) ≤ ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 * ρ)) := by
      intro p
      dsimp only [cover]
      split_ifs with hne
      · have hy_lead : MvPolynomial.aeval hne.some (coeffs (Fin.last (d + 1))) ≠ 0 :=
          abs_pos.mp (lt_of_lt_of_le (by positivity) hne.some_mem.1.2)
        have hcard : ((polyAt coeffs hne.some).roots.toFinset.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
          have h1 : (polyAt coeffs hne.some).roots.toFinset.card ≤
              (polyAt coeffs hne.some).roots.card := Multiset.toFinset_card_le _
          have h2 : (polyAt coeffs hne.some).roots.card ≤ (polyAt coeffs hne.some).natDegree :=
            Polynomial.card_roots' _
          rw [polyAt_natDegree coeffs hne.some hy_lead] at h2
          exact_mod_cast h1.trans h2
        calc volume (⋃ w ∈ (polyAt coeffs hne.some).roots.toFinset, Set.Icc (w.re - ρ) (w.re + ρ))
            ≤ ∑ w ∈ (polyAt coeffs hne.some).roots.toFinset,
                volume (Set.Icc (w.re - ρ) (w.re + ρ)) := measure_biUnion_finset_le _ _
          _ = ∑ _w ∈ (polyAt coeffs hne.some).roots.toFinset, ENNReal.ofReal (2 * ρ) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Real.volume_Icc]
              ring_nf
          _ = ((polyAt coeffs hne.some).roots.toFinset.card : ENNReal) * ENNReal.ofReal (2 * ρ) := by
              simp
          _ ≤ ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 * ρ)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
      · simp
    calc volume (Complex.re '' Sset n d coeffs m)
        ≤ volume (⋃ p : Fin n → Fin N → Bool, cover p) := measure_mono hsub
      _ ≤ ∑ p : Fin n → Fin N → Bool, volume (cover p) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Fin n → Fin N → Bool, ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 * ρ)) :=
          Finset.sum_le_sum fun p _ => hcov_vol p
      _ = (Fintype.card (Fin n → Fin N → Bool) : ENNReal) *
            ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * (2 * ρ)) := by simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n * N) * ((d + 1 : ℕ) : ℝ) * (2 * ρ)) := by
          have hcard : Fintype.card (Fin n → Fin N → Bool) = 2 ^ (n * N) := by
            simp [pow_mul']
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          ring
  -- Show the RHS converges to 0 as N → ∞
  let q : ℝ := ((1 : ℝ) / 3) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let A₀ : ℝ := ((d + 1 : ℕ) : ℝ) * (2 * (C * 2) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
  have hA₀ : 0 ≤ A₀ := by positivity
  have htend_q : Tendsto (fun N : ℕ => (2 : ℝ) ^ n * q ^ N) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul ((2 : ℝ) ^ n)
    simpa using this
  have hev : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ n * q ^ N ≤ 1 / 2 :=
    htend_q.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have htend_half : Tendsto (fun N : ℕ => A₀ * ((1 : ℝ) / 2) ^ N) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).const_mul A₀
    rwa [mul_zero] at h
  have htend_rhs : Tendsto (fun N : ℕ =>
      (2 : ℝ) ^ (n * N) * ((d + 1 : ℕ) : ℝ) *
        (2 * (C * (2 * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ htend_half
    filter_upwards [hev] with N hN
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow_eq :
        (C * (2 * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
        (C * 2) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * q ^ ((N + 1) ^ 2) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow_eq]
    have hq_le : q ^ ((N + 1) ^ 2) ≤ (q ^ N) ^ N := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    have h2_le : (2 : ℝ) ^ (n * N) * q ^ ((N + 1) ^ 2) ≤ ((1 : ℝ) / 2) ^ N := by
      calc (2 : ℝ) ^ (n * N) * q ^ ((N + 1) ^ 2)
          ≤ ((2 : ℝ) ^ n) ^ N * (q ^ N) ^ N := by
            rw [pow_mul]
            exact mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = ((2 : ℝ) ^ n * q ^ N) ^ N := (mul_pow _ _ _).symm
        _ ≤ ((1 : ℝ) / 2) ^ N := pow_le_pow_left₀ (by positivity) hN N
    calc (2 : ℝ) ^ (n * N) * ((d + 1 : ℕ) : ℝ) *
          (2 * ((C * 2) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * q ^ ((N + 1) ^ 2)))
        = A₀ * ((2 : ℝ) ^ (n * N) * q ^ ((N + 1) ^ 2)) := by dsimp only [A₀]; ring
      _ ≤ A₀ * ((1 : ℝ) / 2) ^ N := mul_le_mul_of_nonneg_left h2_le hA₀
  have htend_enn : Tendsto (fun N : ℕ =>
      ENNReal.ofReal ((2 : ℝ) ^ (n * N) * ((d + 1 : ℕ) : ℝ) *
        (2 * (C * (2 * ((1 : ℝ) / 3) ^ ((N + 1) ^ 2))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))))
      atTop (nhds 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp htend_rhs
    rw [ENNReal.ofReal_zero] at h
    exact h
  exact le_antisymm (ge_of_tendsto htend_enn (Eventually.of_forall hvol_bound)) bot_le

lemma isNowhereDense_Sset (n d : ℕ)
    (coeffs : Fin (d + 2) → MvPolynomial (Fin n) ℚ) (m : ℕ) :
    IsNowhereDense (Sset n d coeffs m) := by
  rw [IsNowhereDense, (isClosed_Sset n d coeffs m).closure_eq]
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
  rcases hz with ⟨r, hr, hball⟩
  have hsub : Set.Ioo (z.re - r) (z.re + r) ⊆ Complex.re '' Sset n d coeffs m := by
    intro t ht
    let w : ℂ := ⟨t, z.im⟩
    refine ⟨w, hball ?_, rfl⟩
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub_w : w - z = ((t - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [w]
    rw [hsub_w, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvol0 := volume_re_Sset_eq_zero n d coeffs m
  have hle : volume (Set.Ioo (z.re - r) (z.re + r)) ≤ 0 :=
    (measure_mono hsub).trans hvol0.le
  rw [Real.volume_Ioo] at hle
  have hpos : (0 : ENNReal) < ENNReal.ofReal (z.re + r - (z.re - r)) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  exact not_lt_of_ge hle hpos

lemma isMeagre_FSubfield : IsMeagre (FSubfield : Set ℂ) := by
  have : Countable SIdx := countable_SIdx
  refine IsMeagre.mono FSubfield_subset_iUnion_Sset ?_
  refine isMeagre_iUnion fun idx => ?_
  exact (isNowhereDense_Sset idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).isMeagre

lemma not_realSubfield_subset_FSubfield : ¬ ((realSubfield : Set ℂ) ⊆ (FSubfield : Set ℂ)) := by
  intro hsub
  have : Countable SIdx := countable_SIdx
  have hvol_F : volume (Complex.re '' (FSubfield : Set ℂ)) = 0 := by
    have h1 : Complex.re '' (FSubfield : Set ℂ) ⊆
        ⋃ idx : SIdx, Complex.re '' Sset idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
      rintro t ⟨z, hz, rfl⟩
      rcases Set.mem_iUnion.mp (FSubfield_subset_iUnion_Sset hz) with ⟨idx, hidx⟩
      exact Set.mem_iUnion.mpr ⟨idx, z, hidx, rfl⟩
    refine measure_mono_null h1 ?_
    exact measure_iUnion_null fun idx => volume_re_Sset_eq_zero idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  have huniv : Set.univ ⊆ Complex.re '' (FSubfield : Set ℂ) := by
    intro r _
    refine ⟨(r : ℂ), hsub ?_, Complex.ofReal_re r⟩
    exact ⟨r, rfl⟩
  have htop : volume (Set.univ : Set ℝ) = 0 := measure_mono_null huniv hvol_F
  simp at htop

end OMA.P_mo_51085

/-! ## Section 7: Final disproof of `OMA.S_mo_51085.main` -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51085.main) := by
  open OMA.P_mo_51085 in
  intro huniq
  obtain ⟨e⟩ := exists_ringEquiv_FSubfield
  let φ : ℝ →+* ℂ := FSubfield.subtype.comp (e.toRingHom.comp Complex.ofRealHom)
  let K : Subfield ℂ := φ.fieldRange
  have hK_equiv : Nonempty (K ≃+* ℝ) := by
    have hinj : Function.Injective φ :=
      Subtype.val_injective.comp (e.injective.comp Complex.ofReal_injective)
    let g : ℝ →+* K :=
      { toFun := fun r => ⟨φ r, ⟨r, rfl⟩⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y => Subtype.ext (map_mul φ x y)
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun x y => Subtype.ext (map_add φ x y) }
    let f : ℝ ≃+* K :=
      RingEquiv.ofBijective g
        ⟨fun x y h => hinj (congrArg (Subtype.val : K → ℂ) h),
         fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
    exact ⟨f.symm⟩
  have hK_sub_F : (K : Set ℂ) ⊆ (FSubfield : Set ℂ) := by
    rintro z ⟨r, rfl⟩
    exact (e (r : ℂ)).2
  have hK_baire : BaireMeasurableSet (K : Set ℂ) :=
    (isMeagre_FSubfield.mono hK_sub_F).baireMeasurableSet
  rcases huniq with ⟨K₀, _, hK₀_uniq⟩
  have h1 : realSubfield = K₀ :=
    hK₀_uniq realSubfield ⟨realSubfield_equiv, realSubfield_baire⟩
  have h2 : K = K₀ :=
    hK₀_uniq K ⟨hK_equiv, hK_baire⟩
  have hEq : realSubfield = K := h1.trans h2.symm
  apply not_realSubfield_subset_FSubfield
  rw [hEq]
  exact hK_sub_F
