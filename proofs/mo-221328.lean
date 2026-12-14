import OMAStatements.S_mo_221328

/- Crux: For every natural number n, every field F of characteristic zero, and every
symplectic matrix w of size 2n over F, if w⁻¹ * d * w is diagonal for every
diagonal symplectic matrix d, then there is a permutation p of Fin n such that
for every i : Fin n, w * E i = E (p i) * w, where E i is the diagonal projection
onto the two coordinates Sum.inl i and Sum.inr i. -/

namespace OMA.S_mo_221328
open Matrix

private abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
private abbrev Mat (n : ℕ) (F : Type*) := Matrix (Idx n) (Idx n) F
private abbrev plane {n : ℕ} : Idx n → Fin n := Sum.elim id id

variable {n : ℕ} {F : Type*} [Field F]

private def proj (i : Fin n) : Mat n F :=
  diagonal (fun j => if plane j = i then 1 else 0)

private def blockMatrix (a b c d : Fin n → F) : Mat n F :=
  fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)

private theorem blockMatrix_mem {a b c d : Fin n → F}
    (h : ∀ i, a i * d i - b i * c i = 1) :
    blockMatrix a b c d ∈ symplecticGroup (Fin n) F := by
  rw [SymplecticGroup.mem_iff, Matrix.J, blockMatrix, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [diagonal_transpose, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, add_zero,
    zero_add, diagonal_mul_diagonal, Matrix.neg_mul, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply, ← h i]
      ring
    · simp [Matrix.one_apply, hij]

private noncomputable def diagSp (a : Fin n → F) (ha : ∀ i, a i ≠ 0) : Sp n F :=
  ⟨blockMatrix a 0 0 (fun i => (a i)⁻¹), blockMatrix_mem (by simp [ha])⟩

private theorem diagSp_val (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    (diagSp a ha).val = diagonal (Sum.elim a (fun i => (a i)⁻¹)) := by
  change blockMatrix a 0 0 (fun i => (a i)⁻¹) = _
  simp only [blockMatrix, Pi.zero_def, diagonal_zero, fromBlocks_diagonal]

private theorem diag_separates [CharZero F] (u v : Idx n) (huv : u ≠ v) :
    ∃ d : Sp n F, d ∈ diagonalTorus ∧ d.val u u ≠ d.val v v := by
  classical
  let a : Fin n → F := fun i => if i = plane u then 2 else 1
  have ha (i : Fin n) : a i ≠ 0 := by dsimp [a]; split <;> norm_num
  refine ⟨diagSp a ha, ?_, ?_⟩
  · intro i j hij
    rw [diagSp_val]
    exact diagonal_apply_ne _ hij
  · rw [diagSp_val, diagonal_apply_eq, diagonal_apply_eq]
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        have hji : j ≠ i := fun e => huv (congrArg Sum.inl e.symm)
        norm_num [a, hji]
      | inr j =>
        by_cases hji : j = i
        · subst j
          simp only [Sum.elim_inl, Sum.elim_inr, a, id, if_pos rfl]
          intro h
          have hh := congrArg (fun x : F => x * 2) h
          norm_num at hh
        · norm_num [a, hji]
    | inr i =>
      cases v with
      | inl j =>
        by_cases hji : j = i
        · subst j
          simp only [Sum.elim_inl, Sum.elim_inr, a, id, if_pos rfl]
          intro h
          have hh := congrArg (fun x : F => x * 2) h
          norm_num at hh
        · norm_num [a, hji, inv_eq_one]
      | inr j =>
        have hji : j ≠ i := fun e => huv (congrArg Sum.inr e.symm)
        norm_num [a, hji, inv_eq_one]

private theorem val_cancel (w : Sp n F) : (w⁻¹).val * w.val = 1 :=
  congrArg Subtype.val (inv_mul_cancel w)

private theorem val_cancel' (w : Sp n F) : w.val * (w⁻¹).val = 1 :=
  congrArg Subtype.val (mul_inv_cancel w)

private theorem col_nonzero (w : Sp n F) (j : Idx n) : ∃ i, w.val i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun m : Mat n F => m j j) (val_cancel w)
  simp [Matrix.mul_apply, h] at he

private theorem row_nonzero (w : Sp n F) (i : Idx n) : ∃ j, w.val i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun m : Mat n F => m i i) (val_cancel' w)
  simp [Matrix.mul_apply, h] at he

private theorem normalizer_monomial [CharZero F] (w : Sp n F)
    (h : ∀ d : Sp n F, d ∈ diagonalTorus → w⁻¹ * d * w ∈ diagonalTorus) :
    ∃ f : Idx n ≃ Idx n, ∀ i j, i ≠ f j → w.val i j = 0 := by
  classical
  choose f hf using col_nonzero w
  have hs (i j : Idx n) (hne : i ≠ f j) : w.val i j = 0 := by
    by_contra hi
    obtain ⟨d, hd, hsep⟩ := diag_separates i (f j) hne (F := F)
    let d' := w⁻¹ * d * w
    have hd' := h d hd
    have asDiag (z : Sp n F) (hz : z ∈ diagonalTorus) :
        z.val = diagonal (fun k => z.val k k) := by
      ext a b
      by_cases hab : a = b
      · subst b
        simp
      · rw [diagonal_apply_ne _ hab]
        exact hz _ _ hab
    have heq : d.val * w.val = w.val * d'.val := by
      change (d * w).val = (w * d').val
      rw [show w * d' = d * w by simp [d', ← mul_assoc]]
    have applyAt (k : Idx n) : d.val k k * w.val k j = w.val k j * d'.val j j := by
      have heq' := congrArg (fun m : Mat n F => m k j) heq
      change (d.val * w.val) k j = (w.val * d'.val) k j at heq'
      conv at heq' =>
        lhs
        rw [asDiag d hd, diagonal_mul]
      conv at heq' =>
        rhs
        rw [asDiag d' hd', mul_diagonal]
      exact heq'
    have ha (k : Idx n) (hk : w.val k j ≠ 0) : d.val k k = d'.val j j :=
      mul_right_cancel₀ hk ((applyAt k).trans (mul_comm _ _))
    exact hsep ((ha i hi).trans (ha (f j) (hf j)).symm)
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j, hj⟩ := row_nonzero w i
    exact ⟨j, by by_contra hji; exact hj (hs i j (Ne.symm hji))⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hs⟩

private theorem form_ne_zero (i : Fin n) : J (Fin n) F (Sum.inl i) (Sum.inr i) ≠ 0 := by
  simp [J]

private theorem form_zero {u v : Idx n} (h : plane u ≠ plane v) :
    J (Fin n) F u v = 0 := by
  cases u <;> cases v <;> simp_all [J, Matrix.one_apply]

private theorem normalizer_planes [CharZero F] (w : Sp n F)
    (h : ∀ d : Sp n F, d ∈ diagonalTorus → w⁻¹ * d * w ∈ diagonalTorus) :
    ∃ p : Fin n ≃ Fin n, ∀ i, w.val * proj (F := F) i = proj (p i) * w.val := by
  classical
  obtain ⟨f, hf⟩ := normalizer_monomial w h
  have hpair (i : Fin n) : plane (f (Sum.inl i)) = plane (f (Sum.inr i)) := by
    by_contra hne
    have he := congrArg (fun m : Mat n F => m (Sum.inl i) (Sum.inr i))
      (SymplecticGroup.mem_iff'.mp w.property)
    change (w.valᵀ * J (Fin n) F * w.val) (Sum.inl i) (Sum.inr i) =
      J (Fin n) F (Sum.inl i) (Sum.inr i) at he
    rw [Matrix.mul_apply, Finset.sum_eq_single (f (Sum.inr i))] at he
    · rw [Matrix.mul_apply, Finset.sum_eq_single (f (Sum.inl i))] at he
      · simp [form_zero (F := F) hne] at he
        exact form_ne_zero (F := F) i he.symm
      · intro j _ hj
        simp [transpose_apply, hf j _ hj]
      · simp
    · intro j _ hj
      simp [hf j _ hj]
    · simp
  let p (i : Fin n) := plane (f (Sum.inl i))
  have hfplane (j : Idx n) : plane (f j) = p (plane j) := by
    cases j with
    | inl i => rfl
    | inr i => exact (hpair i).symm
  have hsurj : Function.Surjective p := by
    intro i
    obtain ⟨j, hj⟩ := f.surjective (Sum.inl i)
    exact ⟨plane j, (hfplane j).symm.trans (congrArg plane hj)⟩
  let e := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have he (i : Fin n) : e i = p i := rfl
  refine ⟨e, ?_⟩
  intro i
  ext u v
  rw [proj, proj, Matrix.mul_diagonal, Matrix.diagonal_mul, he]
  by_cases huv : u = f v
  · subst u
    rw [hfplane]
    by_cases hi : plane v = i
    · simp [hi]
    · simp [hi, show p (plane v) ≠ p i from fun hp => hi (e.injective hp)]
  · simp [hf u v huv]


private theorem block_iff (x : Sp n F) :
    x ∈ standardLongRootGroup ↔ ∀ i, x.val * proj (F := F) i = proj i * x.val := by
  classical
  constructor
  · intro hx i
    ext a b
    rw [proj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : plane a = plane b
    · rw [hab]
      split <;> simp
    · rw [hx a b hab]
      simp
  · intro hx a b hab
    have he := congrArg (fun m : Mat n F => m a b) (hx (plane b))
    change (x.val * proj (F := F) (plane b)) a b = (proj (F := F) (plane b) * x.val) a b at he
    simpa [proj, Matrix.mul_diagonal, Matrix.diagonal_mul, hab] using he

private def axis (i : Fin n) : Idx n → F :=
  Pi.single (Sum.inl i) 1

private theorem borel_iff (x : Sp n F) :
    x ∈ standardBorel ↔
      ∀ i, x.val * proj i = proj i * x.val ∧ ∃ c : F, x.val *ᵥ axis i = c • axis i := by
  classical
  change (x ∈ standardLongRootGroup ∧ ∀ i, x.val (Sum.inr i) (Sum.inl i) = 0) ↔ _
  constructor
  · rintro ⟨hx, hy⟩ i
    refine ⟨(block_iff x).mp hx i, x.val (Sum.inl i) (Sum.inl i), ?_⟩
    funext j
    have hcol : (x.val *ᵥ axis i) j = x.val j (Sum.inl i) := by
      rw [axis, mulVec_single_one, col_apply]
    rw [hcol, Pi.smul_apply, smul_eq_mul]
    rcases j with j | j
    · by_cases hji : j = i
      · subst j
        simp [axis]
      · rw [hx (Sum.inl j) (Sum.inl i) hji]
        simp [axis, hji]
    · by_cases hji : j = i
      · subst j
        simp [axis, hy]
      · rw [hx (Sum.inr j) (Sum.inl i) hji]
        simp [axis]
  · intro h
    refine ⟨(block_iff x).mpr (fun i => (h i).1), ?_⟩
    intro i
    obtain ⟨c, hc⟩ := (h i).2
    have he := congrFun hc (Sum.inr i)
    simpa [axis, mulVec_single_one, col_apply] using he

private noncomputable def changeBasis (z : Idx n → F)
    (hz : ∀ i, z (Sum.inl i) ≠ 0) : Sp n F :=
  ⟨blockMatrix (fun i => z (Sum.inl i)) 0 (fun i => z (Sum.inr i))
      (fun i => (z (Sum.inl i))⁻¹), blockMatrix_mem (by simp [hz])⟩

private theorem changeBasis_mem (z : Idx n → F) (hz : ∀ i, z (Sum.inl i) ≠ 0) :
    changeBasis z hz ∈ standardLongRootGroup := by
  intro i j hij
  change blockMatrix _ _ _ _ i j = 0
  cases i <;> cases j <;> simp_all [blockMatrix, diagonal_apply_ne]

private theorem changeBasis_axis (z : Idx n → F) (hz : ∀ i, z (Sum.inl i) ≠ 0)
    (i : Fin n) : (changeBasis z hz).val *ᵥ axis i = proj i *ᵥ z := by
  rw [axis, mulVec_single_one, proj]
  ext j
  rw [mulVec_diagonal, col_apply]
  cases j with
  | inl j =>
    by_cases h : j = i
    · subst j
      simp [changeBasis, blockMatrix]
    · simp [changeBasis, blockMatrix, diagonal_apply_ne _ h, h]
  | inr j =>
    by_cases h : j = i
    · subst j
      simp [changeBasis, blockMatrix]
    · simp [changeBasis, blockMatrix, diagonal_apply_ne _ h, h]

private def matConj (g : Sp n F) (A : Mat n F) : Mat n F :=
  g.val * A * (g⁻¹).val

private theorem matConj_mul (g : Sp n F) (A B : Mat n F) :
    matConj g (A * B) = matConj g A * matConj g B := by
  simp only [matConj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g⁻¹).val g.val, val_cancel, Matrix.one_mul]

private theorem matConj_injective (g : Sp n F) : Function.Injective (matConj g) := by
  intro A B h
  have cancel (C : Mat n F) : (g⁻¹).val * matConj g C * g.val = C := by
    simp only [matConj, Matrix.mul_assoc]
    rw [val_cancel, Matrix.mul_one, ← Matrix.mul_assoc (g⁻¹).val g.val,
      val_cancel, Matrix.one_mul]
  rw [← cancel A, h, cancel B]

private theorem matConj_sp (g x : Sp n F) : matConj g x.val = (g * x * g⁻¹).val := rfl

private theorem matConj_composition (g k : Sp n F) (A : Mat n F) :
    matConj (g * k) A = matConj g (matConj k A) := by
  simp only [matConj, Submonoid.coe_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

private theorem matConj_of_intertwines (g : Sp n F) {A B : Mat n F}
    (h : g.val * A = B * g.val) : matConj g A = B := by
  rw [matConj, h, Matrix.mul_assoc, val_cancel', Matrix.mul_one]

private theorem matConj_mulVec (g : Sp n F) (A : Mat n F) (v : Idx n → F) :
    matConj g A *ᵥ (g.val *ᵥ v) = g.val *ᵥ (A *ᵥ v) := by
  simp only [mulVec_mulVec, matConj, Matrix.mul_assoc]
  rw [val_cancel, Matrix.mul_one]

private theorem sp_mulVec_injective (g : Sp n F) : Function.Injective g.val.mulVec := by
  intro v w h
  have cancel (u : Idx n → F) : (g⁻¹).val *ᵥ (g.val *ᵥ u) = u := by
    rw [mulVec_mulVec, val_cancel, one_mulVec]
  rw [← cancel v, h, cancel w]

private theorem borel_frame (b x : Sp n F) :
    x ∈ conjugate b standardBorel ↔
      ∀ i, x.val * matConj b (proj i) = matConj b (proj i) * x.val ∧
        ∃ c : F, x.val *ᵥ (b.val *ᵥ axis i) = c • (b.val *ᵥ axis i) := by
  let y := b⁻¹ * x * b
  have hy : matConj b y.val = x.val := by rw [matConj_sp, show b * y * b⁻¹ = x by simp [y, ← mul_assoc]]
  change y ∈ standardBorel ↔ _
  rw [borel_iff]
  have hcomm (i : Fin n) :
      y.val * proj i = proj i * y.val ↔ x.val * matConj b (proj i) = matConj b (proj i) * x.val := by
    rw [← (matConj_injective b).eq_iff, matConj_mul, matConj_mul, hy]
  have hline (i : Fin n) (c : F) :
      y.val *ᵥ axis i = c • axis i ↔ x.val *ᵥ (b.val *ᵥ axis i) = c • (b.val *ᵥ axis i) := by
    rw [← (sp_mulVec_injective b).eq_iff, ← matConj_mulVec, hy, mulVec_smul]
  exact forall_congr' (fun i => and_congr (hcomm i) (exists_congr (hline i)))

section Galois

variable {K : Type*} [Field K]

private abbrev Closure (K : Type*) [Field K] := AlgebraicClosure K

private noncomputable def gal (σ : Closure K ≃ₐ[K] Closure K) :
    Sp n (Closure K) ≃* Sp n (Closure K) where
  toFun := galoisAction σ
  invFun := galoisAction σ.symm
  left_inv x := by
    apply Subtype.ext
    ext i j
    exact σ.symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    ext i j
    exact σ.apply_symm_apply _
  map_mul' x y := by
    apply Subtype.ext
    exact Matrix.map_mul

private theorem gal_val (σ : Closure K ≃ₐ[K] Closure K) (x : Sp n (Closure K)) :
    (gal σ x).val = x.val.map σ := rfl

private theorem gal_diagonal (σ : Closure K ≃ₐ[K] Closure K) (x : Sp n (Closure K))
    (hx : x ∈ diagonalTorus) : gal σ x ∈ diagonalTorus := by
  intro i j hij
  change σ (x.val i j) = 0
  rw [hx i j hij, map_zero]

private theorem gal_normalizer (σ : Closure K ≃ₐ[K] Closure K) (g : Sp n (Closure K))
    (hg : definedOver K (conjugate g diagonalTorus)) :
    ∀ d : Sp n (Closure K), d ∈ diagonalTorus →
      (g⁻¹ * gal σ g)⁻¹ * d * (g⁻¹ * gal σ g) ∈ diagonalTorus := by
  intro d hd
  let x := (gal σ).symm (g * d * g⁻¹)
  have hx : x ∈ conjugate g diagonalTorus := by
    apply (hg σ x).mp
    change g⁻¹ * gal σ x * g ∈ diagonalTorus
    simpa [x, ← mul_assoc] using hd
  have hy := gal_diagonal σ (g⁻¹ * x * g) hx
  convert hy using 1
  simp only [map_mul, map_inv, x, MulEquiv.apply_symm_apply]
  group

private theorem gal_matConj (σ : Closure K ≃ₐ[K] Closure K) (g : Sp n (Closure K))
    (A : Mat n (Closure K)) :
    (matConj g A).map σ = matConj (gal σ g) (A.map σ) := by
  rw [matConj, matConj, Matrix.map_mul, Matrix.map_mul, ← gal_val, ← gal_val, map_inv]

private theorem gal_proj (σ : Closure K ≃ₐ[K] Closure K) (i : Fin n) :
    (proj (F := Closure K) i).map σ = proj i := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases ha : plane a = i <;> simp [proj, ha]
  · simp [proj, diagonal_apply_ne _ hab]

private theorem projected_planes [CharZero K] (σ : Closure K ≃ₐ[K] Closure K)
    (g : Sp n (Closure K)) (hg : definedOver K (conjugate g diagonalTorus)) :
    ∃ p : Fin n ≃ Fin n, ∀ i, (matConj g (proj i)).map σ = matConj g (proj (p i)) := by
  obtain ⟨p, hp⟩ := normalizer_planes _ (gal_normalizer σ g hg)
  refine ⟨p, fun i => ?_⟩
  rw [gal_matConj, gal_proj, show gal σ g = g * (g⁻¹ * gal σ g) by simp,
    matConj_composition, matConj_of_intertwines _ (hp i)]

private theorem exists_rational_vector [Infinite K] (g : Sp n (Closure K)) :
    ∃ v : Idx n → K, ∀ i : Fin n,
      ((g⁻¹).val *ᵥ (algebraMap K (Closure K) ∘ v)) (Sum.inl i) ≠ 0 := by
  classical
  let liftVec : (Idx n → K) →ₗ[K] (Idx n → Closure K) :=
    LinearMap.pi (fun j => (Algebra.linearMap K (Closure K)).comp (LinearMap.proj j))
  let f (i : Fin n) : (Idx n → K) →ₗ[K] Closure K :=
    (LinearMap.proj (Sum.inl i)).comp ((Matrix.mulVecBilin K K (g⁻¹).val).comp liftVec)
  have hf (i : Fin n) (v : Idx n → K) :
      f i v = ((g⁻¹).val *ᵥ (algebraMap K (Closure K) ∘ v)) (Sum.inl i) := rfl
  have hproper (i : Fin n) : LinearMap.ker (f i) ≠ ⊤ := by
    intro h
    obtain ⟨j, hj⟩ := row_nonzero g⁻¹ (Sum.inl i)
    have hmem : Pi.single j (1 : K) ∈ LinearMap.ker (f i) := by rw [h]; trivial
    have hsingle : algebraMap K (Closure K) ∘ Pi.single j (1 : K) =
        Pi.single j (1 : Closure K) := by
      funext q
      by_cases hq : q = j
      · subst q
        simp
      · simp [Pi.single_eq_of_ne hq]
    exact hj (by simpa [hf, hsingle, Matrix.mulVec_single_one, Matrix.col_apply] using
      (LinearMap.mem_ker.mp hmem))
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => LinearMap.ker (f i)) hproper
  exact ⟨v, fun i => by simpa [LinearMap.mem_ker, hf] using hv i⟩

end Galois

private theorem conjugate_composition (g h : Sp n F) (S : Set (Sp n F)) :
    conjugate h (conjugate g S) = conjugate (h * g) S := by
  ext x
  change g⁻¹ * (h⁻¹ * x * h) * g ∈ S ↔ (h * g)⁻¹ * x * (h * g) ∈ S
  simp only [_root_.mul_inv_rev, mul_assoc]

section

variable {K : Type*} [Field K]

private theorem gal_mulVec (σ : Closure K ≃ₐ[K] Closure K)
    (A : Mat n (Closure K)) (v : Idx n → Closure K) :
    σ ∘ (A *ᵥ v) = A.map σ *ᵥ (σ ∘ v) := by
  funext j
  exact RingHom.map_mulVec σ.toRingHom A v j

private theorem gal_smul (σ : Closure K ≃ₐ[K] Closure K)
    (c : Closure K) (v : Idx n → Closure K) :
    σ ∘ (c • v) = σ c • (σ ∘ v) := by
  funext j
  exact map_mul σ c (v j)

private theorem frame_invariant (σ : Closure K ≃ₐ[K] Closure K) (p : Fin n ≃ Fin n)
    (A : Mat n (Closure K)) (P : Fin n → Mat n (Closure K))
    (u : Fin n → Idx n → Closure K) (hP : ∀ i, (P i).map σ = P (p i))
    (hu : ∀ i, σ ∘ u i = u (p i)) :
    (∀ i, A.map σ * P i = P i * A.map σ ∧ ∃ c : Closure K, A.map σ *ᵥ u i = c • u i) ↔
      (∀ i, A * P i = P i * A ∧ ∃ c : Closure K, A *ᵥ u i = c • u i) := by
  have hm : Function.Injective (fun A : Mat n (Closure K) => A.map σ) := by
    intro B C h
    ext i j
    exact σ.injective (congrArg (fun M : Mat n (Closure K) => M i j) h)
  have hv : Function.Injective (fun v : Idx n → Closure K => σ ∘ v) := by
    intro v w h
    funext j
    exact σ.injective (congrFun h j)
  have hcomm (i : Fin n) :
      A * P i = P i * A ↔ A.map σ * P (p i) = P (p i) * A.map σ := by
    rw [← hP i, ← Matrix.map_mul, ← Matrix.map_mul]
    exact hm.eq_iff.symm
  have hline (i : Fin n) (c : Closure K) :
      A *ᵥ u i = c • u i ↔ A.map σ *ᵥ u (p i) = σ c • u (p i) := by
    rw [← hu i, ← gal_mulVec, ← gal_smul]
    exact hv.eq_iff.symm
  constructor
  · intro h i
    obtain ⟨hc, c, hc'⟩ := h (p i)
    refine ⟨(hcomm i).mpr hc, σ.symm c, (hline i _).mpr ?_⟩
    simpa only [AlgEquiv.apply_symm_apply] using hc'
  · intro h j
    obtain ⟨i, rfl⟩ := p.surjective j
    obtain ⟨hc, c, hc'⟩ := h i
    exact ⟨(hcomm i).mp hc, σ c, (hline i _).mp hc'⟩

end

end OMA.S_mo_221328

open OMA.S_mo_221328 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_221328.main := by
  classical
  intro K _ _ n g hg
  obtain ⟨v₀, hv₀⟩ := exists_rational_vector g
  let v : Idx n → Closure K := algebraMap K (Closure K) ∘ v₀
  let z := (g⁻¹).val *ᵥ v
  let k := changeBasis z hv₀
  let b := g * k
  let P (i : Fin n) := matConj g (proj i)
  let u (i : Fin n) := P i *ᵥ v
  have hk : k ∈ standardLongRootGroup := changeBasis_mem z hv₀
  refine ⟨g * k * g⁻¹, ?_, ?_⟩
  · change g⁻¹ * (g * k * g⁻¹) * g ∈ standardLongRootGroup
    simpa [mul_assoc] using hk
  rw [conjugate_composition, show g * k * g⁻¹ * g = b by simp [b, mul_assoc]]
  have hP (i : Fin n) : matConj b (proj i) = P i := by
    change matConj (g * k) (proj i) = matConj g (proj i)
    rw [matConj_composition, matConj_of_intertwines _ ((block_iff k).mp hk i)]
  have hu (i : Fin n) : b.val *ᵥ axis i = u i := by
    change (g.val * k.val) *ᵥ axis i = matConj g (proj i) *ᵥ v
    rw [← mulVec_mulVec, changeBasis_axis]
    simp only [← mulVec_mulVec, matConj, Matrix.mul_assoc, z]
  intro σ x
  change gal σ x ∈ conjugate b standardBorel ↔ x ∈ conjugate b standardBorel
  simp only [borel_frame, hP, hu, gal_val]
  obtain ⟨p, hp⟩ := projected_planes σ g hg
  have hv : σ ∘ v = v := by
    funext j
    exact σ.commutes (v₀ j)
  have hs (i : Fin n) : σ ∘ u i = u (p i) := by
    change σ ∘ (P i *ᵥ v) = P (p i) *ᵥ v
    rw [gal_mulVec, hp i, hv]
  exact frame_invariant σ p x.val P u hp hs
