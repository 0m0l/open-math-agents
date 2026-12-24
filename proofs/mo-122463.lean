import OMAStatements.S_mo_122463

/-!
# Proof of `mo-122463`: Semicontinuity for complexes

We prove `OMA.solution : type_of% @OMA.S_mo_122463.main` completely inside
`namespace OMA.S_mo_122463` with all helper lemmas marked `private`.
-/

namespace OMA.S_mo_122463

open scoped BigOperators Matrix

universe u v

/-- Any `k + 1` linearly independent columns of a matrix `M` over a field `K`
can be selected when `k < M.rank`. -/
private lemma exists_linIndep_cols {K : Type u} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n K) {k : ℕ} (hk : k < M.rank) :
    ∃ g : Fin (k + 1) → n, LinearIndependent K (fun j => M.col (g j)) := by
  classical
  have hspan_eq : Submodule.span K (Set.range M.col) = LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent K (Set.range M.col)
  have hspan_top : Submodule.span K s = LinearMap.range M.mulVecLin := by
    rw [hspan_s, hspan_eq]
  have hs_fin : s.Finite := (Set.finite_range M.col).subset hs_sub
  let t0 : Finset (m → K) := hs_fin.toFinset
  have ht0_coe : (t0 : Set (m → K)) = s := hs_fin.coe_toFinset
  have hcard_eq : t0.card = M.rank := by
    have hli_f : LinearIndependent K (Subtype.val : t0 → (m → K)) :=
      hli_s.comp (fun x : t0 => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩) (by
        intro a b h; exact Subtype.ext (congrArg (fun z : s => z.1) h))
    have h2 : Module.finrank K (Submodule.span K (Set.range (Subtype.val : t0 → (m → K)))) = Fintype.card t0 :=
      finrank_span_eq_card hli_f
    rw [Subtype.range_coe_subtype, show {x : m → K | x ∈ t0} = (t0 : Set (m → K)) from rfl,
      ht0_coe, hspan_top, Fintype.card_coe] at h2
    exact h2.symm
  have hle : k + 1 ≤ t0.card := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
  let e : Fin (k + 1) ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
  have hmem_range : ∀ i : Fin (k + 1), (e i).1 ∈ Set.range M.col := fun i =>
    hs_sub (hs_fin.mem_toFinset.mp (ht_sub (e i).2))
  let g : Fin (k + 1) → n := fun i => (hmem_range i).choose
  refine ⟨g, ?_⟩
  have hg_eq : ∀ i, M.col (g i) = (e i).1 := fun i => (hmem_range i).choose_spec
  have hfun_eq : (fun j => M.col (g j)) = (fun x : s => x.1) ∘
      (fun i => ⟨(e i).1, hs_fin.mem_toFinset.mp (ht_sub (e i).2)⟩) := by
    funext i; exact hg_eq i
  rw [hfun_eq]
  refine hli_s.comp _ ?_
  intro a b h
  exact e.injective (Subtype.ext (congrArg (fun z : s => z.1) h))

/-- If `M` is a matrix over a field `K` with `k < M.rank`, then some `(k + 1) × (k + 1)`
minor of `M` is nonzero. -/
private lemma exists_nonzero_minor_of_rank_gt {K : Type u} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n K) {k : ℕ} (hk : k < M.rank) :
    ∃ (f : Fin (k + 1) → m) (g : Fin (k + 1) → n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨g, hli_cols⟩ := exists_linIndep_cols M hk
  let B : Matrix m (Fin (k + 1)) K := M.submatrix id g
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ j : Fin (k + 1), v j • M.col (g j) = 0 := by
      funext i
      have hi := congrFun hv i
      simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hall := Fintype.linearIndependent_iff.mp hli_cols v hsum
    funext j; exact hall j
  have hB_rank : B.rank = k + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hker : Module.finrank K (LinearMap.ker B.mulVecLin) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hB_inj]; exact finrank_bot K _
    rw [hker, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have hBt_rank : k < Bᵀ.rank := by
    rw [Matrix.rank_transpose, hB_rank]; omega
  obtain ⟨f, hli_rows⟩ := exists_linIndep_cols Bᵀ hBt_rank
  refine ⟨f, g, ?_⟩
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) K := M.submatrix f g
  have hAt_eq : ∀ i, Aᵀ.col i = Bᵀ.col (f i) := by
    intro i; funext j; rfl
  have hAt_li : LinearIndependent K Aᵀ.col := hli_rows
  have hAt_det : Aᵀ.det ≠ 0 := by
    intro hdet
    have hinj : Function.Injective Aᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hsum : ∑ j : Fin (k + 1), v j • Aᵀ.col j = 0 := by
        funext i
        have hi : (∑ j : Fin (k + 1), Aᵀ i j * v j) = 0 := congrFun hv i
        have hi' : (∑ j : Fin (k + 1), v j * Aᵀ i j) = 0 := by
          convert hi using 1
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col] using hi'
      funext j; exact Fintype.linearIndependent_iff.mp hAt_li v hsum j
    obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hu_eq : Aᵀ.mulVecLin u = 0 := hu_zero
    exact hu_ne (hinj (by rw [hu_eq, map_zero]))
  simpa [Matrix.det_transpose] using hAt_det

/-- If `M` has a nonzero `(k + 1) × (k + 1)` minor over a field `K`, then `k < M.rank`. -/
private lemma rank_gt_of_nonzero_minor {K : Type u} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n K) {k : ℕ} (f : Fin (k + 1) → m) (g : Fin (k + 1) → n)
    (hdet : (M.submatrix f g).det ≠ 0) : k < M.rank := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) K := M.submatrix f g
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hA_inj : Function.Injective A.mulVecLin := by
    intro u v huv
    have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have h1 : A⁻¹.mulVec (A.mulVec u) = A⁻¹.mulVec (A.mulVec v) := congrArg A⁻¹.mulVec huv
    simpa [Matrix.mulVec_mulVec, hmul] using h1
  let ι : (Fin (k + 1) → K) →ₗ[K] (n → K) :=
    { toFun := fun v j => ∑ i : Fin (k + 1), if g i = j then v i else 0
      map_add' := fun u v => by
        funext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp }
  let π : (m → K) →ₗ[K] (Fin (k + 1) → K) :=
    { toFun := fun w i => w (f i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : A.mulVecLin = π.comp (M.mulVecLin.comp ι) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change ∑ j : Fin (k + 1), M (f i) (g j) * v j =
      ∑ l : n, M (f i) l * (∑ j : Fin (k + 1), if g j = l then v j else 0)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (g j)]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ (g j)) h
  have hA_rank : A.rank = k + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hA_inj]; exact finrank_bot K _
    rw [hker, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have hle : A.rank ≤ M.rank := by
    change Module.finrank K (LinearMap.range A.mulVecLin) ≤
      Module.finrank K (LinearMap.range M.mulVecLin)
    rw [hcomp]
    have h1 : LinearMap.range (π.comp (M.mulVecLin.comp ι)) ≤
        Submodule.map π (LinearMap.range M.mulVecLin) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨M.mulVecLin (ι v), ⟨ι v, rfl⟩, rfl⟩
    calc Module.finrank K (LinearMap.range (π.comp (M.mulVecLin.comp ι)))
        ≤ Module.finrank K (Submodule.map π (LinearMap.range M.mulVecLin)) :=
          Submodule.finrank_mono h1
      _ ≤ Module.finrank K (LinearMap.range M.mulVecLin) :=
          Submodule.finrank_map_le π _
  omega

/-- Over any field `K`, a matrix `M` has rank `≤ k` iff all `(k + 1) × (k + 1)` minors vanish. -/
private lemma rank_le_iff_minors_zero {K : Type u} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n K) (k : ℕ) :
    M.rank ≤ k ↔ ∀ (f : Fin (k + 1) → m) (g : Fin (k + 1) → n), (M.submatrix f g).det = 0 := by
  constructor
  · intro hle f g
    by_contra hne
    exact absurd (rank_gt_of_nonzero_minor M f g hne) (not_lt_of_ge hle)
  · intro hzero
    by_contra hgt
    push Not at hgt
    obtain ⟨f, g, hne⟩ := exists_nonzero_minor_of_rank_gt M hgt
    exact hne (hzero f g)

/-- Determinantal identification of rank-drop loci on `PrimeSpectrum A`. -/
private lemma rank_le_eq_zeroLocus {A : Type u} [CommRing A] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n A) (k : ℕ) :
    {p : PrimeSpectrum A | (fiberMatrix M p).rank ≤ k} =
      PrimeSpectrum.zeroLocus (minorIdeal M (k + 1) : Set A) := by
  ext p
  simp only [Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  rw [rank_le_iff_minors_zero]
  change (∀ (f : Fin (k + 1) → m) (g : Fin (k + 1) → n),
      ((M.map (algebraMap A p.asIdeal.ResidueField)).submatrix f g).det = 0) ↔
    minorIdeal M (k + 1) ≤ p.asIdeal
  rw [minorIdeal, Ideal.span_le]
  constructor
  · intro hall x hx
    rcases hx with ⟨f, g, rfl⟩
    have hdet : algebraMap A p.asIdeal.ResidueField (M.submatrix f g).det = 0 := by
      have := hall f g
      rw [Matrix.submatrix_map] at this
      rwa [RingHom.map_det]
    rwa [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at hdet
  · intro hsub f g
    have hmem : (M.submatrix f g).det ∈ p.asIdeal := hsub ⟨f, g, rfl⟩
    rw [← Ideal.ker_algebraMap_residueField p.asIdeal, RingHom.mem_ker] at hmem
    rw [Matrix.submatrix_map]
    simpa [RingHom.map_det] using hmem

/-- Reindexing a matrix by equivalences preserves its rank. -/
private lemma rank_reindex_eq {K : Type u} [Field K] {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M : Matrix m₁ n₁ K) (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) :
    (M.reindex em en).rank = M.rank := by
  let lm : (m₁ → K) ≃ₗ[K] (m₂ → K) := LinearEquiv.funCongrLeft K K em.symm
  let ln : (n₂ → K) ≃ₗ[K] (n₁ → K) := LinearEquiv.funCongrLeft K K en
  have hcomp : (M.reindex em en).mulVecLin = lm.toLinearMap.comp (M.mulVecLin.comp ln.toLinearMap) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change ∑ j : n₂, M (em.symm i) (en.symm j) * v j =
      ∑ j : n₁, M (em.symm i) j * v (en j)
    refine Fintype.sum_equiv en.symm _ _ fun j => ?_
    simp
  change Module.finrank K (LinearMap.range (M.reindex em en).mulVecLin) =
    Module.finrank K (LinearMap.range M.mulVecLin)
  rw [hcomp]
  have hrange : LinearMap.range (lm.toLinearMap.comp (M.mulVecLin.comp ln.toLinearMap)) =
      Submodule.map lm.toLinearMap (LinearMap.range M.mulVecLin) := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨M.mulVecLin (ln v), ⟨ln v, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨ln.symm w, by simp⟩
  rw [hrange]
  exact LinearEquiv.finrank_map_eq lm _

/-- Exact fiber cohomology rank formula for a `FiniteFreeComplex` at `p ∈ PrimeSpectrum A`. -/
private lemma fiberCohomDim_add_ranks_eq {A : Type u} [CommRing A]
    (K : FiniteFreeComplex A) (i : ℤ) (p : PrimeSpectrum A) :
    fiberCohomDim K i p +
      (fiberMatrix (K.d (i - 1)) p).rank +
      (fiberMatrix (K.d i) p).rank = K.rank i := by
  let d₁ := fiberDiffPrev K i p
  let d₂ := fiberDiff K i p
  have hdsq : d₂.comp d₁ = 0 := by
    have hmat_entry : ∀ (j j' : ℤ) (h : j + 1 = j') (r : Fin (K.rank (j' + 1))) (c : Fin (K.rank j)),
        ∑ k : Fin (K.rank j'), K.d j' r k * (K.d j).reindex (Equiv.cast (by rw [h])) (Equiv.refl _) k c = 0 := by
      intro j j' h r c
      subst h
      have h0 : (K.d (j + 1) * K.d j) r c = 0 := by rw [K.d_sq j]; rfl
      exact h0
    apply LinearMap.ext
    intro v
    funext r
    change ∑ k : Fin (K.rank i),
        algebraMap A p.asIdeal.ResidueField (K.d i r k) *
          (∑ c : Fin (K.rank (i - 1)),
            algebraMap A p.asIdeal.ResidueField
              ((K.d (i - 1)).reindex (Equiv.cast (by rw [sub_add_cancel])) (Equiv.refl _) k c) * v c) = 0
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_mul]
    have hzero : ∑ k : Fin (K.rank i), K.d i r k *
        (K.d (i - 1)).reindex (Equiv.cast (by rw [sub_add_cancel])) (Equiv.refl _) k c = 0 :=
      hmat_entry (i - 1) i (sub_add_cancel i 1) r c
    have hmap : ∑ k : Fin (K.rank i),
        algebraMap A p.asIdeal.ResidueField (K.d i r k) *
          algebraMap A p.asIdeal.ResidueField
            ((K.d (i - 1)).reindex (Equiv.cast (by rw [sub_add_cancel])) (Equiv.refl _) k c) = 0 := by
      simp_rw [← map_mul]
      rw [← map_sum, hzero, map_zero]
    exact mul_eq_zero_of_left hmap (v c)
  have hle : LinearMap.range d₁ ≤ LinearMap.ker d₂ := by
    rintro _ ⟨v, rfl⟩
    change d₂ (d₁ v) = 0
    exact congrArg (fun f => f v) hdsq
  have hquot : fiberCohomDim K i p +
      Module.finrank p.asIdeal.ResidueField
        ((LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) =
      Module.finrank p.asIdeal.ResidueField (LinearMap.ker d₂) :=
    Submodule.finrank_quotient_add_finrank _
  have hcomap : Module.finrank p.asIdeal.ResidueField
      ((LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) =
      Module.finrank p.asIdeal.ResidueField (LinearMap.range d₁) := by
    have hmap : Submodule.map (LinearMap.ker d₂).subtype
        ((LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) = LinearMap.range d₁ := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    conv_rhs => rw [← hmap]
    exact (Submodule.finrank_map_subtype_eq (LinearMap.ker d₂)
      ((LinearMap.range d₁).comap (LinearMap.ker d₂).subtype)).symm
  have hrk_prev : Module.finrank p.asIdeal.ResidueField (LinearMap.range d₁) =
      (fiberMatrix (K.d (i - 1)) p).rank := by
    change ((fiberMatrix ((K.d (i - 1)).reindex _ _) p)).rank = _
    rw [show fiberMatrix ((K.d (i - 1)).reindex (Equiv.cast (by rw [sub_add_cancel])) (Equiv.refl _)) p =
      (fiberMatrix (K.d (i - 1)) p).reindex (Equiv.cast (by rw [sub_add_cancel])) (Equiv.refl _) by
      ext r c; rfl]
    exact rank_reindex_eq _ _ _
  have hrk_curr : (fiberMatrix (K.d i) p).rank +
      Module.finrank p.asIdeal.ResidueField (LinearMap.ker d₂) = K.rank i := by
    have h := LinearMap.finrank_range_add_finrank_ker d₂
    rw [Module.finrank_fin_fun] at h
    exact h
  omega

/-- Upper semicontinuity of `p ↦ fiberCohomDim K i p` on `PrimeSpectrum A`. -/
private lemma isClosed_fiberCohomDim_ge {A : Type u} [CommRing A]
    (K : FiniteFreeComplex A) (i : ℤ) (n : ℕ) :
    IsClosed {p : PrimeSpectrum A | n ≤ fiberCohomDim K i p} := by
  let S : Set (PrimeSpectrum A) :=
    ⋃ a ∈ Finset.range (K.rank i + 1),
      ⋃ b ∈ Finset.range (K.rank i + 1),
        if n + a + b ≤ K.rank i then
          {p : PrimeSpectrum A | (fiberMatrix (K.d (i - 1)) p).rank ≤ a} ∩
          {p : PrimeSpectrum A | (fiberMatrix (K.d i) p).rank ≤ b}
        else ∅
  have heq : {p : PrimeSpectrum A | n ≤ fiberCohomDim K i p} = S := by
    ext p
    have hrk := fiberCohomDim_add_ranks_eq K i p
    simp only [Set.mem_ofPred_eq, S, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hle
      refine ⟨(fiberMatrix (K.d (i - 1)) p).rank, by omega,
              (fiberMatrix (K.d i) p).rank, by omega, ?_⟩
      simp [show n + (fiberMatrix (K.d (i - 1)) p).rank + (fiberMatrix (K.d i) p).rank ≤ K.rank i by omega]
    · rintro ⟨a, _, b, _, h⟩
      split_ifs at h with hab
      · have ha : (fiberMatrix (K.d (i - 1)) p).rank ≤ a := h.1
        have hb : (fiberMatrix (K.d i) p).rank ≤ b := h.2
        omega
      · exact False.elim h
  rw [heq]
  refine isClosed_biUnion_finset fun a _ => isClosed_biUnion_finset fun b _ => ?_
  split_ifs
  · have h1 : IsClosed {p : PrimeSpectrum A | (fiberMatrix (K.d (i - 1)) p).rank ≤ a} := by
      rw [rank_le_eq_zeroLocus]; exact PrimeSpectrum.isClosed_zeroLocus _
    have h2 : IsClosed {p : PrimeSpectrum A | (fiberMatrix (K.d i) p).rank ≤ b} := by
      rw [rank_le_eq_zeroLocus]; exact PrimeSpectrum.isClosed_zeroLocus _
    exact h1.inter h2
  · exact isClosed_empty

/-- Constancy of the alternating Euler characteristic for bounded finite free complexes. -/
private lemma euler_char_const {A : Type u} [CommRing A]
    (K : FiniteFreeComplex A) (a b : ℤ) (hb : IsBoundedIn K a b) (p : PrimeSpectrum A) :
    ∑ i ∈ Finset.Icc a b, (-1 : ℤ) ^ (i - a).toNat * (fiberCohomDim K i p : ℤ) =
      ∑ i ∈ Finset.Icc a b, (-1 : ℤ) ^ (i - a).toNat * (K.rank i : ℤ) := by
  by_cases hab : a ≤ b
  · have hstep : ∀ i ∈ Finset.Icc a b,
        (-1 : ℤ) ^ (i - a).toNat * (fiberCohomDim K i p : ℤ) =
          (-1 : ℤ) ^ (i - a).toNat * (K.rank i : ℤ) -
            ((-1 : ℤ) ^ (i - a).toNat * ((fiberMatrix (K.d (i - 1)) p).rank : ℤ) +
             (-1 : ℤ) ^ (i - a).toNat * ((fiberMatrix (K.d i) p).rank : ℤ)) := by
      intro i _
      have hrk : (fiberCohomDim K i p : ℤ) =
          (K.rank i : ℤ) - ((fiberMatrix (K.d (i - 1)) p).rank : ℤ) -
            ((fiberMatrix (K.d i) p).rank : ℤ) := by
        have h := fiberCohomDim_add_ranks_eq K i p
        omega
      rw [hrk]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
    suffices htel : ∑ i ∈ Finset.Icc a b,
        ((-1 : ℤ) ^ (i - a).toNat * ((fiberMatrix (K.d (i - 1)) p).rank : ℤ) +
         (-1 : ℤ) ^ (i - a).toNat * ((fiberMatrix (K.d i) p).rank : ℤ)) = 0 by
      rw [htel, sub_zero]
    let f : ℤ → ℤ := fun j => (-1 : ℤ) ^ (j + 1 - a).toNat * ((fiberMatrix (K.d j) p).rank : ℤ)
    have hrewrite : ∀ i ∈ Finset.Icc a b,
        (-1 : ℤ) ^ (i - a).toNat * ((fiberMatrix (K.d (i - 1)) p).rank : ℤ) +
          (-1 : ℤ) ^ (i - a).toNat * ((fiberMatrix (K.d i) p).rank : ℤ) =
        f (i - 1) - f i := by
      intro i hi
      have hia : a ≤ i := (Finset.mem_Icc.mp hi).1
      have h1 : i - 1 + 1 - a = i - a := by omega
      have h2 : (i + 1 - a).toNat = (i - a).toNat + 1 := by omega
      dsimp [f]
      rw [h1, h2, pow_succ]
      ring
    rw [Finset.sum_congr rfl hrewrite]
    let N : ℕ := (b - a).toNat
    have hsum_nat : ∑ i ∈ Finset.Icc a b, (f (i - 1) - f i) =
        ∑ k ∈ Finset.range (N + 1), (f (a + k - 1) - f (a + k)) := by
      refine Finset.sum_bij (fun i _ => (i - a).toNat) ?_ ?_ ?_ ?_
      · intro i hi
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_Icc.mp hi₁).1
        have h2 := (Finset.mem_Icc.mp hi₂).1
        omega
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        exact ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have h1 := (Finset.mem_Icc.mp hi).1
        have heq : a + ((i - a).toNat : ℤ) = i := by omega
        rw [heq]
    rw [hsum_nat]
    have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M, (f (a + k - 1) - f (a + k)) =
        f (a - 1) - f (a + M - 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep' : a + ((M + 1 : ℕ) : ℤ) - 1 = a + (M : ℤ) := by push_cast; ring
        rw [hstep']; ring
    rw [htele (N + 1)]
    have ha_zero : (fiberMatrix (K.d (a - 1)) p).rank = 0 := by
      have h0 : K.rank (a - 1) = 0 := hb (a - 1) (Or.inl (by omega))
      have hle : (fiberMatrix (K.d (a - 1)) p).rank ≤ K.rank (a - 1) := by
        calc (fiberMatrix (K.d (a - 1)) p).rank
            = Module.finrank p.asIdeal.ResidueField (LinearMap.range (fiberDiff K (a - 1) p)) := rfl
          _ ≤ Module.finrank p.asIdeal.ResidueField (Fin (K.rank (a - 1)) → p.asIdeal.ResidueField) :=
              LinearMap.finrank_range_le _
          _ = K.rank (a - 1) := Module.finrank_fin_fun _
      omega
    have hb_eq : a + ((N + 1 : ℕ) : ℤ) - 1 = b := by omega
    have hb_zero : (fiberMatrix (K.d b) p).rank = 0 := by
      have h0 : K.rank (b + 1) = 0 := hb (b + 1) (Or.inr (by omega))
      have hle : (fiberMatrix (K.d b) p).rank ≤ K.rank (b + 1) := by
        calc (fiberMatrix (K.d b) p).rank
            = Module.finrank p.asIdeal.ResidueField (LinearMap.range (fiberDiff K b p)) := rfl
          _ ≤ Module.finrank p.asIdeal.ResidueField (Fin (K.rank (b + 1)) → p.asIdeal.ResidueField) :=
              Submodule.finrank_le _
          _ = K.rank (b + 1) := Module.finrank_fin_fun _
      omega
    have hb_eq' : a + ((N : ℤ) + 1) - 1 = b := by omega
    dsimp [f]
    rw [hb_eq', ha_zero, hb_zero]
    simp
  · rw [Finset.Icc_eq_empty hab]; simp

/-- Zariski local-to-global gluing of upper semicontinuity over an open cover. -/
private lemma isClosed_of_openCover {Y : Type v} [TopologicalSpace Y] {ι : Type v}
    (U : ι → Set Y) (hopen : ∀ α, IsOpen (U α)) (hcov : (⋃ α, U α) = Set.univ)
    (h : Y → ℕ) (hclosed : ∀ α n, IsClosed {y : U α | n ≤ h y.1}) (n : ℕ) :
    IsClosed {y : Y | n ≤ h y} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  have hmem : y ∈ ⋃ α, U α := by rw [hcov]; trivial
  rcases Set.mem_iUnion.mp hmem with ⟨α, hyα⟩
  have hsub_open : IsOpen ({z : U α | n ≤ h z.1}ᶜ) := (hclosed α n).isOpen_compl
  refine ⟨Subtype.val '' ({z : U α | n ≤ h z.1}ᶜ), ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hz
  · exact (hopen α).isOpenMap_subtype_val _ hsub_open
  · exact ⟨⟨y, hyα⟩, hy, rfl⟩

end OMA.S_mo_122463

theorem OMA.solution : type_of% @OMA.S_mo_122463.main :=
  ⟨fun _ _ _ _ _ _ _ _ M k =>
      ⟨OMA.S_mo_122463.rank_le_eq_zeroLocus M k, by
        rw [OMA.S_mo_122463.rank_le_eq_zeroLocus]
        exact PrimeSpectrum.isClosed_zeroLocus _⟩,
   fun _ _ K i p => OMA.S_mo_122463.fiberCohomDim_add_ranks_eq K i p,
   fun _ _ K i n => OMA.S_mo_122463.isClosed_fiberCohomDim_ge K i n,
   fun _ _ K a b hb p => OMA.S_mo_122463.euler_char_const K a b hb p,
   fun _ _ _ U hopen hcov h hclosed n =>
      OMA.S_mo_122463.isClosed_of_openCover U hopen hcov h hclosed n⟩
