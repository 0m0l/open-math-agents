import OMAStatements.S_mo_223404

namespace OMA.P_mo_223404

open OMA.S_mo_223404
open scoped Classical Kronecker
open Matrix


noncomputable section

variable {G P I R : Type} [Group G] [TopologicalSpace P]

@[simp] lemma sumPerm_inl {J : Type} (a : G →* Equiv.Perm I) (b : G →* Equiv.Perm J)
    (g : G) (i : I) : sumPerm a b g (.inl i) = .inl (a g i) := rfl

@[simp] lemma sumPerm_inr {J : Type} (a : G →* Equiv.Perm I) (b : G →* Equiv.Perm J)
    (g : G) (j : J) : sumPerm a b g (.inr j) = .inr (b g j) := rfl

@[simp] lemma prodPerm_apply {J : Type} (a : G →* Equiv.Perm I) (b : G →* Equiv.Perm J)
    (g : G) (i : I × J) : prodPerm a b g i = (a g i.1, b g i.2) := rfl

@[simp] lemma trivial_apply (g : G) (i : I) : (1 : G →* Equiv.Perm I) g i = i := rfl

def regular : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := Equiv.mulLeft_one
  map_mul' := Equiv.mulLeft_mul

@[simp] lemma regular_apply (g h : G) : regular g h = g * h := rfl

/-- Both Gram matrices are the same scalar multiple of the identity. -/
structure Scaled [Fintype I] (act : G →* Equiv.Perm P) (src dst : G →* Equiv.Perm I)
    (s : P → ℝ) (A : P → Matrix I I ℝ) : Prop where
  cont : Continuous A
  equiv : EquivariantMatrix act src dst A
  gram_left : ∀ p, (A p)ᵀ * A p = s p • 1
  gram_right : ∀ p, A p * (A p)ᵀ = s p • 1

lemma transpose_kron (A : Matrix I I ℝ) (W : Matrix R R ℝ) :
    (A ⊗ₖ W)ᵀ = Aᵀ ⊗ₖ Wᵀ := rfl

/-- The signed block matrix combines two weighted local identifications. -/
def stepMatrix (A : Matrix I I ℝ) (W : Matrix R R ℝ) :
    Matrix ((I × R) ⊕ (I × R)) ((I × R) ⊕ (I × R)) ℝ :=
  fromBlocks (A ⊗ₖ 1) (1 ⊗ₖ W) (-(1 ⊗ₖ Wᵀ)) (Aᵀ ⊗ₖ 1)

lemma continuous_kron {A : P → Matrix I I ℝ} {W : P → Matrix R R ℝ}
    (hA : Continuous A) (hW : Continuous W) : Continuous (fun p => A p ⊗ₖ W p) :=
  continuous_matrix fun i j => (hA.matrix_elem i.1 j.1).mul (hW.matrix_elem i.2 j.2)

lemma one_entry {I : Type} (e : Equiv.Perm I) (i j : I) :
    (1 : Matrix I I ℝ) (e i) (e j) = (1 : Matrix I I ℝ) i j := by
  simp [one_apply, e.apply_eq_iff_eq]

lemma scaled_step [Fintype I] [Fintype R] (act : G →* Equiv.Perm P)
    (a b : G →* Equiv.Perm I) (r t : G →* Equiv.Perm R)
    {s v : P → ℝ} {A : P → Matrix I I ℝ} {W : P → Matrix R R ℝ}
    (hA : Scaled act a b s A) (hW : Scaled act r t v W) :
    Scaled act (sumPerm (prodPerm a t) (prodPerm b r))
      (sumPerm (prodPerm b t) (prodPerm a r)) (fun p => s p + v p)
      (fun p => stepMatrix (A p) (W p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (continuous_kron hA.cont continuous_const).matrix_fromBlocks
      (continuous_kron continuous_const hW.cont)
      (continuous_kron continuous_const hW.cont.matrix_transpose).neg
      (continuous_kron hA.cont.matrix_transpose continuous_const)
  · intro g p i j
    rcases i with (⟨i, u⟩ | ⟨i, u⟩) <;> rcases j with (⟨j, w⟩ | ⟨j, w⟩)
    · change A (act g p) (b g i) (a g j) * (1 : Matrix R R ℝ) (t g u) (t g w) =
        A p i j * (1 : Matrix R R ℝ) u w
      rw [hA.equiv g p i j, one_entry]
    · change (1 : Matrix I I ℝ) (b g i) (b g j) * W (act g p) (t g u) (r g w) =
        (1 : Matrix I I ℝ) i j * W p u w
      rw [hW.equiv g p u w, one_entry]
    · change -((1 : Matrix I I ℝ) (a g i) (a g j) * W (act g p) (t g w) (r g u)) =
        -((1 : Matrix I I ℝ) i j * W p w u)
      rw [hW.equiv g p w u, one_entry]
    · change A (act g p) (b g j) (a g i) * (1 : Matrix R R ℝ) (r g u) (r g w) =
        A p j i * (1 : Matrix R R ℝ) u w
      rw [hA.equiv g p j i, one_entry]
  · intro p
    have ha₁ := hA.gram_left p
    have ha₂ := hA.gram_right p
    have hw₁ := hW.gram_left p
    have hw₂ := hW.gram_right p
    simp only [stepMatrix, fromBlocks_transpose, transpose_kron, transpose_one, transpose_neg,
      transpose_transpose, fromBlocks_multiply, neg_mul, mul_neg, neg_neg,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ha₁, ha₂, hw₁, hw₂, smul_kronecker, kronecker_smul, one_kronecker_one,
      neg_add_cancel, add_neg_cancel, ← add_smul, add_comm]
    ext (i | i) (j | j) <;> simp [one_apply]
  · intro p
    have ha₁ := hA.gram_left p
    have ha₂ := hA.gram_right p
    have hw₁ := hW.gram_left p
    have hw₂ := hW.gram_right p
    simp only [stepMatrix, fromBlocks_transpose, transpose_kron, transpose_one, transpose_neg,
      transpose_transpose, fromBlocks_multiply, neg_mul, mul_neg, neg_neg,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ha₁, ha₂, hw₁, hw₂, smul_kronecker, kronecker_smul, one_kronecker_one,
      neg_add_cancel, add_neg_cancel, ← add_smul, add_comm]
    ext (i | i) (j | j) <;> simp [one_apply]

lemma scaled_reindex {J : Type} [Fintype I] [Fintype J]
    {act : G →* Equiv.Perm P} {a b : G →* Equiv.Perm I}
    {a' b' : G →* Equiv.Perm J} {s : P → ℝ} {A : P → Matrix I I ℝ}
    (hA : Scaled act a b s A) (e f : J ≃ I)
    (he : ∀ g j, e (a' g j) = a g (e j))
    (hf : ∀ g j, f (b' g j) = b g (f j)) :
    Scaled act a' b' s (fun p => (A p).submatrix f e) := by
  refine ⟨hA.cont.matrix_submatrix f e, ?_, ?_, ?_⟩
  · intro g p i j
    change A (act g p) (f (b' g i)) (e (a' g j)) = A p (f i) (e j)
    rw [he, hf, hA.equiv]
  · intro p
    rw [transpose_submatrix, submatrix_mul_equiv _ _ _ f, hA.gram_left]
    ext i j
    simp [one_apply, e.apply_eq_iff_eq]
  · intro p
    rw [transpose_submatrix, submatrix_mul_equiv _ _ _ e, hA.gram_right]
    ext i j
    simp [one_apply, f.apply_eq_iff_eq]

section Reorder

variable {F K J : Type}

def copies (ρ : G →* Equiv.Perm F) (a : G →* Equiv.Perm J) :
    G →* Equiv.Perm ((F × K) ⊕ J) :=
  sumPerm (prodPerm ρ 1) a

/-- On the regular block, the group coordinate transports the other coordinate. -/
def shuffle (α : G →* Equiv.Perm ((F × K) ⊕ J)) :
    ((F × (K × G)) ⊕ ((J × G) ⊕ (((F × K) ⊕ J) × G))) ≃
      ((((F × K) ⊕ J) × G) ⊕ (((F × K) ⊕ J) × G)) where
  toFun
    | .inl (i, k, g) => .inl (.inl (i, k), g)
    | .inr (.inl (j, g)) => .inl (.inr j, g)
    | .inr (.inr (i, g)) => .inr (α g i, g)
  invFun
    | .inl (.inl (i, k), g) => .inl (i, k, g)
    | .inl (.inr j, g) => .inr (.inl (j, g))
    | .inr (i, g) => .inr (.inr (α g⁻¹ i, g))
  left_inv := by
    rintro (⟨i, k, g⟩ | (⟨j, g⟩ | ⟨i, g⟩))
    · rfl
    · rfl
    · change Sum.inr (Sum.inr (α g⁻¹ (α g i), g)) = _
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
  right_inv := by
    rintro (⟨(⟨i, k⟩ | j), g⟩ | ⟨i, g⟩)
    · rfl
    · rfl
    · change Sum.inr (α g (α g⁻¹ i), g) = _
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl

lemma shuffle_equiv (ρ : G →* Equiv.Perm F) (a : G →* Equiv.Perm J)
    (α : G →* Equiv.Perm ((F × K) ⊕ J)) (h : G)
    (i : (F × (K × G)) ⊕ ((J × G) ⊕ (((F × K) ⊕ J) × G))) :
    shuffle α (copies ρ (sumPerm (prodPerm a 1) (prodPerm 1 regular)) h i) =
      sumPerm (prodPerm (copies ρ a) 1) (prodPerm α regular) h (shuffle α i) := by
  rcases i with (⟨i, k, g⟩ | (⟨j, g⟩ | ⟨i, g⟩))
  · rfl
  · rfl
  · change Sum.inr (α (h * g) i, h * g) = Sum.inr (α h (α g i), h * g)
    rw [map_mul, Equiv.Perm.mul_apply]

def HasScaled (act : G →* Equiv.Perm P) (ρ : G →* Equiv.Perm F)
    [Fintype F] (s : P → ℝ) : Prop :=
  ∃ (K J : Type) (_ : Fintype K) (_ : Fintype J)
    (a : G →* Equiv.Perm J) (A : P → Matrix ((F × K) ⊕ J) ((F × K) ⊕ J) ℝ),
    Nonempty K ∧ Scaled act (copies ρ a) (copies 1 a) s A

lemma hasScaled_zero (act : G →* Equiv.Perm P) (ρ : G →* Equiv.Perm F) [Fintype F] :
    HasScaled act ρ (fun _ => 0) := by
  refine ⟨Unit, Empty, inferInstance, inferInstance, 1, fun _ => 0, inferInstance,
    continuous_const, ?_, ?_, ?_⟩
  · intro g p i j
    rfl
  · intro p
    simp
  · intro p
    simp

lemma hasScaled_step [Fintype G] [Fintype F] (act : G →* Equiv.Perm P) (ρ : G →* Equiv.Perm F)
    {s v : P → ℝ} {W : P → Matrix G G ℝ}
    (h : HasScaled act ρ s) (hw : Scaled act regular 1 v W) :
    HasScaled act ρ (fun p => s p + v p) := by
  obtain ⟨K, J, fK, fJ, a, A, hK, hA⟩ := h
  letI := fK
  letI := fJ
  let I := (F × K) ⊕ J
  let a' : G →* Equiv.Perm ((J × G) ⊕ (I × G)) :=
    sumPerm (prodPerm a 1) (prodPerm 1 regular)
  refine ⟨K × G, (J × G) ⊕ (I × G), inferInstance, inferInstance, a',
    fun p => (stepMatrix (A p) (W p)).submatrix
      (shuffle (copies ρ a)) (shuffle (copies 1 a)), ?_, ?_⟩
  · exact ⟨(hK.some, 1)⟩
  · apply scaled_reindex (scaled_step act (copies ρ a) (copies 1 a) regular 1 hA hw)
    · exact shuffle_equiv ρ a (copies 1 a)
    · exact shuffle_equiv 1 a (copies ρ a)

end Reorder

section Charts

open Set Filter Topology

variable {B : Type} [TopologicalSpace B] [Fintype G]

def labelMatrix (proj : C(P, B)) (f : C(B, ℝ)) (label : P → G) (p : P) : Matrix G G ℝ :=
  f (proj p) • (1 : Matrix G G ℝ).submatrix (Equiv.mulLeft (label p)) (Equiv.refl G)

lemma label_scaled (c : PrincipalCover G B P) (U : Set B) (f : C(B, ℝ)) (label : P → G)
    (hopen : ∀ g, IsOpen (c.proj ⁻¹' U ∩ label ⁻¹' {g}))
    (hlabel : ∀ p, c.proj p ∈ U → ∀ g, label (c.act g p) = g * label p)
    (hsupp : tsupport f ⊆ U) :
    Scaled c.act regular 1 (fun p => f (c.proj p) ^ 2) (labelMatrix c.proj f label) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply continuous_matrix
    intro i j
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : c.proj p ∈ U
    · have hmem : c.proj ⁻¹' U ∩ label ⁻¹' {label p} ∈ 𝓝 p :=
        (hopen _).mem_nhds ⟨hp, rfl⟩
      apply ((f.continuous.comp c.proj.continuous).continuousAt.mul
        (continuousAt_const (y := (1 : Matrix G G ℝ) (label p * i) j))).congr_of_eventuallyEq
      filter_upwards [hmem] with q hq
      have hl : label q = label p := hq.2
      change f (c.proj q) * (1 : Matrix G G ℝ) (label q * i) j =
        f (c.proj q) * (1 : Matrix G G ℝ) (label p * i) j
      rw [hl]
    · have hmem : c.proj ⁻¹' (tsupport f)ᶜ ∈ 𝓝 p :=
        ((isClosed_tsupport f).isOpen_compl.preimage c.proj.continuous).mem_nhds
          (fun h => hp (hsupp h))
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hmem] with q hq
      have hz : f (c.proj q) = 0 := image_eq_zero_of_notMem_tsupport hq
      simp [labelMatrix, hz]
  · intro g p i j
    by_cases hp : c.proj p ∈ U
    · change f (c.proj (c.act g p)) * (1 : Matrix G G ℝ) (label (c.act g p) * i) (g * j) =
        f (c.proj p) * (1 : Matrix G G ℝ) (label p * i) j
      rw [c.invariant, hlabel p hp, mul_assoc]
      simp [one_apply, mul_right_inj]
    · have hz : f (c.proj p) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hp (hsupp h))
      simp [labelMatrix, c.invariant, hz]
  · intro p
    simp only [labelMatrix, transpose_smul, transpose_submatrix, transpose_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, submatrix_mul_equiv,
      Matrix.one_mul, submatrix_one_equiv, pow_two]
  · intro p
    simp only [labelMatrix, transpose_smul, transpose_submatrix, transpose_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, submatrix_mul_equiv,
      Matrix.one_mul, submatrix_one_equiv, pow_two]

lemma hasScaled_sum {F L : Type} [Fintype F] (act : G →* Equiv.Perm P)
    (ρ : G →* Equiv.Perm F) (f : L → P → ℝ)
    (h : ∀ i, ∃ W, Scaled act regular 1 (f i) W) (t : Finset L) :
    HasScaled act ρ (fun p => ∑ i ∈ t, f i p) := by
  induction t using Finset.induction_on with
  | empty => simpa using hasScaled_zero act ρ
  | @insert i t hi ih =>
    obtain ⟨W, hW⟩ := h i
    simpa [Finset.sum_insert hi, add_comm] using hasScaled_step act ρ ih hW

lemma compactCW (B : Type) [TopologicalSpace B]
    [CWComplex (Set.univ : Set B)] [CWComplex.Finite (Set.univ : Set B)] :
    CompactSpace B := by
  letI : Finite (Σ n, RelCWComplex.cell (Set.univ : Set B) n) :=
    RelCWComplex.finite_cells_of_finite
  let closedCells : (Σ n, RelCWComplex.cell (Set.univ : Set B) n) → Set B :=
    fun i => RelCWComplex.closedCell i.1 i.2
  have hcmp : IsCompact (⋃ i, closedCells i) :=
    isCompact_iUnion fun _ => RelCWComplex.isCompact_closedCell
  refine ⟨?_⟩
  have hcover : Set.univ ⊆ ⋃ i, closedCells i := by
    intro b hb
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set B))] at hb
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨⟨m, j⟩, RelCWComplex.openCell_subset_closedCell m j hj⟩
  rwa [Set.eq_univ_of_univ_subset hcover] at hcmp

lemma scaled_unit [Fintype I] {act : G →* Equiv.Perm P} {a b : G →* Equiv.Perm I}
    {s : P → ℝ} {A : P → Matrix I I ℝ} (hA : Scaled act a b s A)
    (p : P) (hp : s p ≠ 0) : IsUnit (A p) := by
  refine isUnit_iff_exists.mpr ⟨(s p)⁻¹ • (A p)ᵀ, ?_, ?_⟩
  · rw [mul_smul_comm, hA.gram_right, smul_smul, inv_mul_cancel₀ hp, one_smul]
  · rw [smul_mul_assoc, hA.gram_left, smul_smul, inv_mul_cancel₀ hp, one_smul]

lemma unit_with_decEq [Fintype I] [d : DecidableEq I] (A : Matrix I I ℝ)
    (h : letI := Classical.decEq I; IsUnit A) : IsUnit A := by
  let pred (e : DecidableEq I) : Prop := letI := e; IsUnit A
  exact Eq.mp (congrArg pred (Subsingleton.elim (Classical.decEq I) d)) h

lemma cover_hasScaled [T2Space B] [CompactSpace B] {F : Type} [Fintype F]
    (c : PrincipalCover G B P) (ρ : G →* Equiv.Perm F) :
    ∃ s : P → ℝ, (∀ p, 0 < s p) ∧ HasScaled c.act ρ s := by
  choose U hU hmem label hopen hlabel using c.charts
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun b => (hU b).mem_nhds (hmem b)
  let V : t → Set B := fun i => U i.1
  have hcov : (Set.univ : Set B) ⊆ ⋃ i, V i := by
    intro b hb
    change b ∈ (⊤ : Set B) at hb
    rw [← ht] at hb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    obtain ⟨hit, hbi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hbi⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V
    (fun i => hU i.1) hcov
  let s : P → ℝ := fun p => ∑ i : t, f i (c.proj p) ^ 2
  refine ⟨s, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := f.exists_pos (Set.mem_univ (c.proj p))
    exact lt_of_lt_of_le (sq_pos_of_pos hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (f j (c.proj p))) (Finset.mem_univ i))
  · apply hasScaled_sum c.act ρ (fun i : t => fun p => f i (c.proj p) ^ 2) _ Finset.univ
    intro i
    exact ⟨labelMatrix c.proj (f i) (label i.1),
      label_scaled c (V i) (f i) (label i.1) (hopen i.1) (hlabel i.1) (hf i)⟩

end Charts

end

end OMA.P_mo_223404

open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_223404.main := by
  intro B P _ _ _ _ _ n cover
  letI := OMA.P_mo_223404.compactCW B
  obtain ⟨s, hs, K, J, fK, fJ, a, A, hK, hA⟩ :=
    OMA.P_mo_223404.cover_hasScaled cover (MonoidHom.id (Equiv.Perm (Fin n)))
  letI := fK
  letI := fJ
  refine ⟨K, J, fK, fJ, a, A, hK, hA.cont,
    fun p => OMA.P_mo_223404.unit_with_decEq (A p)
      (OMA.P_mo_223404.scaled_unit hA p (ne_of_gt (hs p))), ?_⟩
  have h : OMA.S_mo_223404.prodPerm (1 : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))
      (1 : Equiv.Perm (Fin n) →* Equiv.Perm K) = 1 := by ext g i <;> rfl
  simpa only [OMA.P_mo_223404.copies, h] using hA.equiv
