import OMAStatements.S_mo_377532

open scoped BigOperators Matrix

namespace MO377532

open OMA.S_mo_377532

private abbrev GLn (k : ℕ) := Matrix.GeneralLinearGroup (Fin k) ℂ
private abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ

private noncomputable def evalMat {n m : ℕ} (X : Mat n m) : MatPoly n m →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun p => X p.1 p.2

private lemma evalMat_injective {n m : ℕ} {P Q : MatPoly n m}
    (h : ∀ X : Mat n m, evalMat X P = evalMat X Q) : P = Q := by
  apply MvPolynomial.funext
  intro x
  have hX := h (Matrix.of fun i j => x (i, j))
  simpa [evalMat, MvPolynomial.aeval_def] using hX

private lemma evalMat_actTrans {n m : ℕ} (g : GLn n) (h : GLn m)
    (X : Mat n m) (P : MatPoly n m) :
    evalMat X (actTrans n m g h P) =
      evalMat ((g : Mat n n)ᵀ * X * (h : Mat m m)) P := by
  have hhom : (evalMat X).comp (actTrans n m g h) =
      evalMat ((g : Mat n n)ᵀ * X * (h : Mat m m)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp only [AlgHom.comp_apply, actTrans, MvPolynomial.aeval_X, evalMat, map_sum,
      map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  exact AlgHom.congr_fun hhom P

private lemma evalMat_actConj {n m : ℕ} (g : GLn n) (h : GLn m)
    (X : Mat n m) (P : MatPoly n m) :
    evalMat X (actConj n m g h P) =
      evalMat (((g⁻¹ : GLn n) : Mat n n) * X * (h : Mat m m)) P := by
  have hhom : (evalMat X).comp (actConj n m g h) =
      evalMat (((g⁻¹ : GLn n) : Mat n n) * X * (h : Mat m m)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp only [AlgHom.comp_apply, actConj, MvPolynomial.aeval_X, evalMat, map_sum,
      map_smul, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  exact AlgHom.congr_fun hhom P

private lemma actTrans_one {n m : ℕ} (P : MatPoly n m) :
    actTrans n m 1 1 P = P := by
  apply evalMat_injective
  intro X
  rw [evalMat_actTrans]
  simp

private lemma actTrans_mul {n m : ℕ} (g₁ g₂ : GLn n) (h₁ h₂ : GLn m) (P : MatPoly n m) :
    actTrans n m (g₁ * g₂) (h₁ * h₂) P = actTrans n m g₁ h₁ (actTrans n m g₂ h₂ P) := by
  apply evalMat_injective
  intro X
  rw [evalMat_actTrans, evalMat_actTrans, evalMat_actTrans]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma sum_fin_castLE {k n : ℕ} (hk : k ≤ n) (f : Fin n → ℂ)
    (hf : ∀ a : Fin n, k ≤ a.1 → f a = 0) :
    (∑ a : Fin n, f a) = ∑ a : Fin k, f (Fin.castLE hk a) := by
  have hsub : Finset.univ.image (Fin.castLE hk) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro a _ b _ h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  · intro a _ ha
    apply hf a
    by_contra hlt
    push Not at hlt
    exact ha (Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma upperTriangular_mul {k : ℕ} {A B : Mat k k}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) :
    IsUpperTriangular (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hli : l < i
  · rw [hA i l hli, zero_mul]
  · have hjl : j < l := lt_of_lt_of_le hji (not_lt.mp hli)
    rw [hB l j hjl, mul_zero]

private lemma upperUnitriangular_mul {k : ℕ} {A B : Mat k k}
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    IsUpperUnitriangular (A * B) := by
  refine ⟨upperTriangular_mul hA.1 hB.1, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hA.2 i, hB.2 i, mul_one]
  · intro l _ hli
    rcases lt_or_gt_of_ne hli with hlt | hgt
    · rw [hA.1 i l hlt, zero_mul]
    · rw [hB.1 l i hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma det_of_isUpperTriangular {k : ℕ} {A : Mat k k}
    (hA : IsUpperTriangular A) : A.det = ∏ i : Fin k, A i i := by
  have hbt : A.BlockTriangular id := fun i j hij => hA i j hij
  rw [Matrix.det_of_isUpperTriangular hbt]

private noncomputable def mkGLOfUpperUnitriangular {k : ℕ} (A : Mat k k)
    (hA : IsUpperUnitriangular A) : GLn k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero A (by
    rw [det_of_isUpperTriangular hA.1]
    simp [hA.2])

private lemma upperTriangular_inv {k : ℕ} (g : GLn k)
    (hg : IsUpperTriangular (g : Mat k k)) :
    IsUpperTriangular ((g⁻¹ : GLn k) : Mat k k) := by
  have hmul : ((g : Mat k k) * ((g⁻¹ : GLn k) : Mat k k)) = 1 := by
    exact_mod_cast g.mul_inv
  have hdiag_ne : ∀ i : Fin k, (g : Mat k k) i i ≠ 0 := by
    intro i hi
    have hdet : (g : Mat k k).det = 0 := by
      rw [det_of_isUpperTriangular hg]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hu : IsUnit (g : Mat k k).det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    rw [hdet] at hu
    exact not_isUnit_zero hu
  have hmain : ∀ d : ℕ, ∀ i : Fin k, k - 1 - i.1 = d → ∀ j : Fin k, j < i →
      ((g⁻¹ : GLn k) : Mat k k) i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi j hji
      have h_entry := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji)] at h_entry
      have hsum : (∑ l : Fin k, (g : Mat k k) i l * ((g⁻¹ : GLn k) : Mat k k) l j) =
          (g : Mat k k) i i * ((g⁻¹ : GLn k) : Mat k k) i j := by
        refine Finset.sum_eq_single i (fun l _ hli => ?_) (fun h => absurd (Finset.mem_univ i) h)
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [hg i l hlt, zero_mul]
        · have hd' : k - 1 - l.1 < d := by omega
          have hjl : j < l := lt_trans hji hgt
          rw [ih (k - 1 - l.1) hd' l rfl j hjl, mul_zero]
      rw [hsum] at h_entry
      exact (mul_eq_zero.mp h_entry).resolve_left (hdiag_ne i)
  intro i j hji
  exact hmain (k - 1 - i.1) i rfl j hji

private lemma upperUnitriangular_inv {k : ℕ} (g : GLn k)
    (hg : IsUpperUnitriangular (g : Mat k k)) :
    IsUpperUnitriangular ((g⁻¹ : GLn k) : Mat k k) := by
  have hinv_ut := upperTriangular_inv g hg.1
  refine ⟨hinv_ut, fun i => ?_⟩
  have hmul : ((g : Mat k k) * ((g⁻¹ : GLn k) : Mat k k)) = 1 := by
    exact_mod_cast g.mul_inv
  have h_entry := congrFun (congrFun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h_entry
  have hsum : (∑ l : Fin k, (g : Mat k k) i l * ((g⁻¹ : GLn k) : Mat k k) l i) =
      (g : Mat k k) i i * ((g⁻¹ : GLn k) : Mat k k) i i := by
    refine Finset.sum_eq_single i (fun l _ hli => ?_) (fun h => absurd (Finset.mem_univ i) h)
    rcases lt_or_gt_of_ne hli with hlt | hgt
    · rw [hg.1 i l hlt, zero_mul]
    · rw [hinv_ut l i hgt, mul_zero]
  rw [hsum, hg.2 i, one_mul] at h_entry
  exact h_entry

private lemma evalMat_leadingMinor {n m : ℕ} (X : Mat n m) (k : Fin (min n m)) :
    evalMat X (leadingMinor n m k) =
      (Matrix.of fun i j : Fin (k.1 + 1) =>
        X (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
          (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)).det := by
  unfold leadingMinor
  change (evalMat X).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [evalMat]

private lemma actTrans_leadingMinor {n m : ℕ} (b₁ : GLn n) (b₂ : GLn m)
    (hb₁ : IsUpperTriangular (b₁ : Mat n n)) (hb₂ : IsUpperTriangular (b₂ : Mat m m))
    (k : Fin (min n m)) :
    actTrans n m b₁ b₂ (leadingMinor n m k) =
      ((∏ i : Fin (k.1 + 1),
          (b₁ : Mat n n) (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
            (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)) *
       (∏ j : Fin (k.1 + 1),
          (b₂ : Mat m m) (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)
            (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j))) •
        leadingMinor n m k := by
  have hk_n : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
  have hk_m : k.1 + 1 ≤ m := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)
  apply evalMat_injective
  intro X
  rw [evalMat_actTrans, map_smul, smul_eq_mul, evalMat_leadingMinor, evalMat_leadingMinor]
  let B1 : Mat (k.1 + 1) (k.1 + 1) := Matrix.of fun i j =>
    (b₁ : Mat n n) (Fin.castLE hk_n i) (Fin.castLE hk_n j)
  let B2 : Mat (k.1 + 1) (k.1 + 1) := Matrix.of fun i j =>
    (b₂ : Mat m m) (Fin.castLE hk_m i) (Fin.castLE hk_m j)
  let X0 : Mat (k.1 + 1) (k.1 + 1) := Matrix.of fun i j =>
    X (Fin.castLE hk_n i) (Fin.castLE hk_m j)
  have hsub : (Matrix.of fun i j : Fin (k.1 + 1) =>
      ((b₁ : Mat n n)ᵀ * X * (b₂ : Mat m m)) (Fin.castLE hk_n i) (Fin.castLE hk_m j)) =
      B1ᵀ * X0 * B2 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hR : (∑ c : Fin m, (∑ a : Fin n, (b₁ : Mat n n) a (Fin.castLE hk_n i) * X a c) *
        (b₂ : Mat m m) c (Fin.castLE hk_m j)) =
        ∑ c : Fin (k.1 + 1),
          (∑ a : Fin n, (b₁ : Mat n n) a (Fin.castLE hk_n i) * X a (Fin.castLE hk_m c)) *
          (b₂ : Mat m m) (Fin.castLE hk_m c) (Fin.castLE hk_m j) := by
      refine sum_fin_castLE hk_m _ fun c hc => ?_
      have hlt : Fin.castLE hk_m j < c := by
        show j.1 < c.1; omega
      rw [hb₂ c (Fin.castLE hk_m j) hlt, mul_zero]
    rw [hR]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine sum_fin_castLE hk_n _ fun a ha => ?_
    have hlt : Fin.castLE hk_n i < a := by
      show i.1 < a.1; omega
    rw [hb₁ a (Fin.castLE hk_n i) hlt, zero_mul]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hB1_ut : IsUpperTriangular B1 := fun i j hji => hb₁ _ _ hji
  have hB2_ut : IsUpperTriangular B2 := fun i j hji => hb₂ _ _ hji
  rw [det_of_isUpperTriangular hB1_ut, det_of_isUpperTriangular hB2_ut]
  simp only [B1, B2, Matrix.of_apply]
  ring

private lemma unipotentInvariant_leadingMinor {n m : ℕ} (k : Fin (min n m)) :
    IsUnipotentInvariant (actTrans n m) (leadingMinor n m k) := by
  intro u₁ u₂ hu₁ hu₂
  rw [actTrans_leadingMinor u₁ u₂ hu₁.1 hu₂.1 k]
  simp [hu₁.2, hu₂.2]

private def diagMat {n m : ℕ} (d : Fin (min n m) → ℂ) : Mat n m :=
  Matrix.of fun i j =>
    if h : i.1 = j.1 ∧ i.1 < min n m then d ⟨i.1, h.2⟩ else 0

private lemma evalMat_diagMat_leadingMinor {n m : ℕ} (d : Fin (min n m) → ℂ)
    (k : Fin (min n m)) :
    evalMat (diagMat d) (leadingMinor n m k) =
      ∏ i : Fin (k.1 + 1), d ⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ := by
  rw [evalMat_leadingMinor]
  have hdiag : (Matrix.of fun i j : Fin (k.1 + 1) =>
      diagMat d (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
        (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)) =
      Matrix.diagonal (fun i : Fin (k.1 + 1) => d ⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hlt : i.1 < min n m := lt_of_lt_of_le i.isLt k.isLt
      have hlt_m : i.1 < m := lt_of_lt_of_le hlt (Nat.min_le_right n m)
      simp [diagMat, hlt_m]
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [diagMat, hij, hne]
  rw [hdiag, Matrix.det_diagonal]

private lemma leadingMinor_ne_zero {n m : ℕ} (k : Fin (min n m)) :
    leadingMinor n m k ≠ 0 := by
  intro h0
  have h1 := congrArg (evalMat (diagMat (fun _ : Fin (min n m) => (1 : ℂ)))) h0
  rw [evalMat_diagMat_leadingMinor, map_zero] at h1
  simp at h1

private lemma algIndep_leadingMinor (n m : ℕ) :
    AlgebraicIndependent ℂ (leadingMinor n m) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  let r := min n m
  let φ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    MvPolynomial.aeval fun k : Fin r =>
      ∏ i : Fin (k.1 + 1), MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ : Fin r)
  have hφQ : φ Q = 0 := by
    apply MvPolynomial.funext
    intro d
    have h1 : MvPolynomial.eval d (φ Q) = evalMat (diagMat d) (MvPolynomial.aeval (leadingMinor n m) Q) := by
      have hcomp : (MvPolynomial.aeval d).comp φ =
          (evalMat (diagMat d)).comp (MvPolynomial.aeval (leadingMinor n m)) := by
        apply MvPolynomial.algHom_ext
        intro k
        simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_prod,
          evalMat_diagMat_leadingMinor]
      have := AlgHom.congr_fun hcomp Q
      simpa [MvPolynomial.aeval_def] using this
    rw [h1, hQ, map_zero, map_zero]
  let expMap : (Fin r →₀ ℕ) → (Fin r →₀ ℕ) := fun a =>
    Finsupp.onFinset Finset.univ
      (fun i : Fin r => ∑ k : Fin r, if i.1 ≤ k.1 then a k else 0)
      (fun _ _ => Finset.mem_univ _)
  have hexp_inj : Function.Injective expMap := by
    intro a b hab
    ext k
    have hk_eq := Finsupp.ext_iff.mp hab k
    simp only [expMap, Finsupp.onFinset_apply] at hk_eq
    by_cases hlast : k.1 + 1 < r
    · let k' : Fin r := ⟨k.1 + 1, hlast⟩
      have hk'_eq := Finsupp.ext_iff.mp hab k'
      simp only [expMap, Finsupp.onFinset_apply] at hk'_eq
      have hsplit : ∀ f : Fin r →₀ ℕ,
          (∑ j : Fin r, if k.1 ≤ j.1 then f j else 0) =
            f k + ∑ j : Fin r, if k'.1 ≤ j.1 then f j else 0 := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin r => if k'.1 ≤ j.1 then f j else 0)
          (Finset.mem_univ k)]
        have hnot : ¬ k'.1 ≤ k.1 := by dsimp [k']; omega
        rw [if_neg hnot, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hiff : k.1 ≤ j.1 ↔ k'.1 ≤ j.1 := by
          have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          dsimp [k']; omega
        simp [hiff]
      rw [hsplit a, hsplit b, hk'_eq] at hk_eq
      omega
    · have hsingle : ∀ f : Fin r →₀ ℕ,
          (∑ j : Fin r, if k.1 ≤ j.1 then f j else 0) = f k := by
        intro f
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          have hlt : ¬ k.1 ≤ j.1 := by
            have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            omega
          rw [if_neg hlt]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsingle a, hsingle b] at hk_eq
      exact hk_eq
  have hφ_mon : ∀ a : Fin r →₀ ℕ,
      φ (MvPolynomial.monomial a (1 : ℂ)) = MvPolynomial.monomial (expMap a) 1 := by
    intro a
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_one, one_mul,
      Finsupp.prod, map_prod]
    simp_rw [map_pow]
    have hprod_eq : (∏ k ∈ a.support, (φ (MvPolynomial.X k)) ^ a k) =
        ∏ k : Fin r, (∏ i : Fin (k.1 + 1), MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ : Fin r)) ^ a k := by
      rw [← Finset.prod_subset (Finset.subset_univ a.support)]
      · refine Finset.prod_congr rfl fun k _ => by simp [φ]
      · intro k _ hk
        have hak : a k = 0 := Finsupp.notMem_support_iff.mp hk
        rw [hak, pow_zero]
    rw [hprod_eq]
    have hterm : ∀ k : Fin r,
        (∏ i : Fin (k.1 + 1), (MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ : Fin r) : MvPolynomial (Fin r) ℂ)) ^ a k =
        ∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ (if i.1 ≤ k.1 then a k else 0) := by
      intro k
      rw [← Finset.prod_pow]
      symm
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image
        (fun i : Fin (k.1 + 1) => (⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ : Fin r))))]
      · rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hik : i.1 ≤ k.1 := Nat.lt_succ_iff.mp i.isLt
          simp [hik]
        · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
      · intro i _ hi
        have hnot : ¬ i.1 ≤ k.1 := by
          intro hle
          exact hi (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [if_neg hnot, pow_zero]
    simp_rw [hterm]
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum]
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
    symm
    rw [← Finset.prod_subset (Finset.subset_univ (expMap a).support)]
    · refine Finset.prod_congr rfl fun i _ => by simp [expMap]
    · intro i _ hi
      have h0 : expMap a i = 0 := Finsupp.notMem_support_iff.mp hi
      simp only [expMap, Finsupp.onFinset_apply] at h0
      rw [h0, pow_zero]
  ext a
  have hcoeff := congrArg (fun p => MvPolynomial.coeff (expMap a) p) hφQ
  rw [MvPolynomial.coeff_zero] at hcoeff
  rw [Q.as_sum, map_sum] at hcoeff
  have hsum_eq : (∑ b ∈ Q.support, φ (MvPolynomial.monomial b (Q.coeff b))) =
      ∑ b ∈ Q.support, Q.coeff b • MvPolynomial.monomial (expMap b) (1 : ℂ) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have : MvPolynomial.monomial b (Q.coeff b) = Q.coeff b • MvPolynomial.monomial b (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, hφ_mon]
  rw [hsum_eq, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial] at hcoeff
  by_cases ha : a ∈ Q.support
  · rw [Finset.sum_eq_single a] at hcoeff
    · simp at hcoeff
      exact hcoeff
    · intro b _ hba
      rw [if_neg (fun h => hba (hexp_inj h)), mul_zero]
    · intro h; exact absurd ha h
  · exact Finsupp.notMem_support_iff.mp ha

/-- Gaussian elimination / LDU factorization: if all leading principal minors of `X` are nonzero,
there exist upper unitriangular `u₁, u₂` such that `u₁ᵀ * X * u₂` is diagonal with entries `d`. -/
private lemma ldu_of_leadingMinors_ne_zero {n m : ℕ} (X : Mat n m)
    (hX : ∀ k : Fin (min n m), evalMat X (leadingMinor n m k) ≠ 0) :
    ∃ (u₁ : GLn n) (u₂ : GLn m) (d : Fin (min n m) → ℂ),
      IsUpperUnitriangular (u₁ : Mat n n) ∧ IsUpperUnitriangular (u₂ : Mat m m) ∧
      (u₁ : Mat n n)ᵀ * X * (u₂ : Mat m m) = diagMat d := by
  let r := min n m
  have hstep : ∀ s : ℕ, s ≤ r →
      ∃ (u₁ : GLn n) (u₂ : GLn m),
        IsUpperUnitriangular (u₁ : Mat n n) ∧ IsUpperUnitriangular (u₂ : Mat m m) ∧
        ∀ (i : Fin n) (j : Fin m), (i.1 < s ∨ j.1 < s) → i.1 ≠ j.1 →
          ((u₁ : Mat n n)ᵀ * X * (u₂ : Mat m m)) i j = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨1, 1, ⟨fun i j hji => Matrix.one_apply_ne (ne_of_gt hji), fun i => Matrix.one_apply_eq i⟩,
        ⟨fun i j hji => Matrix.one_apply_ne (ne_of_gt hji), fun i => Matrix.one_apply_eq i⟩,
        fun _ _ h => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨u₁, u₂, hu₁, hu₂, hzero⟩ := ih (Nat.le_of_succ_le hs)
      let Y : Mat n m := (u₁ : Mat n n)ᵀ * X * (u₂ : Mat m m)
      let ks : Fin r := ⟨s, hs⟩
      have hks_n : s < n := lt_of_lt_of_le hs (Nat.min_le_left n m)
      have hks_m : s < m := lt_of_lt_of_le hs (Nat.min_le_right n m)
      have hminor_Y : evalMat Y (leadingMinor n m ks) = evalMat X (leadingMinor n m ks) := by
        rw [← evalMat_actTrans u₁ u₂ X (leadingMinor n m ks),
          unipotentInvariant_leadingMinor ks u₁ u₂ hu₁ hu₂]
      have hY_diag : (Matrix.of fun i j : Fin (s + 1) =>
          Y (Fin.castLE (Nat.lt_of_lt_of_le ks.isLt (Nat.min_le_left n m)) i)
            (Fin.castLE (Nat.lt_of_lt_of_le ks.isLt (Nat.min_le_right n m)) j)) =
          Matrix.diagonal (fun i : Fin (s + 1) =>
            Y (Fin.castLE (Nat.lt_of_lt_of_le ks.isLt (Nat.min_le_left n m)) i)
              (Fin.castLE (Nat.lt_of_lt_of_le ks.isLt (Nat.min_le_right n m)) i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp only [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij]
          have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          have hlt : i.1 < s ∨ j.1 < s := by omega
          exact hzero _ _ hlt hne
      have hpivot_ne : Y ⟨s, hks_n⟩ ⟨s, hks_m⟩ ≠ 0 := by
        intro hp0
        have hdet0 : evalMat Y (leadingMinor n m ks) = 0 := by
          rw [evalMat_leadingMinor, hY_diag, Matrix.det_diagonal]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)))
            (by simpa [Fin.castLE] using hp0)
        rw [hminor_Y] at hdet0
        exact hX ks hdet0
      let L : Mat n n := Matrix.of fun a b =>
        if a = b then 1
        else if a.1 = s ∧ s < b.1 then -(Y b ⟨s, hks_m⟩ / Y ⟨s, hks_n⟩ ⟨s, hks_m⟩)
        else 0
      let R : Mat m m := Matrix.of fun a b =>
        if a = b then 1
        else if a.1 = s ∧ s < b.1 then -(Y ⟨s, hks_n⟩ b / Y ⟨s, hks_n⟩ ⟨s, hks_m⟩)
        else 0
      have hL_uu : IsUpperUnitriangular L := by
        refine ⟨fun a b hba => ?_, fun a => by simp [L]⟩
        have hne : a ≠ b := ne_of_gt hba
        have hnot : ¬ (a.1 = s ∧ s < b.1) := by
          have : b.1 < a.1 := hba
          omega
        simp [L, hne, hnot]
      have hR_uu : IsUpperUnitriangular R := by
        refine ⟨fun a b hba => ?_, fun a => by simp [R]⟩
        have hne : a ≠ b := ne_of_gt hba
        have hnot : ¬ (a.1 = s ∧ s < b.1) := by
          have : b.1 < a.1 := hba
          omega
        simp [R, hne, hnot]
      let gL : GLn n := mkGLOfUpperUnitriangular L hL_uu
      let gR : GLn m := mkGLOfUpperUnitriangular R hR_uu
      refine ⟨u₁ * gL, u₂ * gR, upperUnitriangular_mul hu₁ hL_uu,
        upperUnitriangular_mul hu₂ hR_uu, fun i j hij hne => ?_⟩
      have hprod : (((u₁ * gL : GLn n) : Mat n n)ᵀ * X * ((u₂ * gR : GLn m) : Mat m m)) =
          Lᵀ * Y * R := by
        change ((u₁ : Mat n n) * L)ᵀ * X * ((u₂ : Mat m m) * R) = Lᵀ * ((u₁ : Mat n n)ᵀ * X * (u₂ : Mat m m)) * R
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hprod]
      have hLY : ∀ a : Fin n, ∀ b : Fin m,
          (Lᵀ * Y) a b = if s < a.1 then Y a b - (Y a ⟨s, hks_m⟩ / Y ⟨s, hks_n⟩ ⟨s, hks_m⟩) * Y ⟨s, hks_n⟩ b
            else Y a b := by
        intro a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        by_cases ha : s < a.1
        · rw [if_pos ha]
          have hne_sa : (⟨s, hks_n⟩ : Fin n) ≠ a := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hpair : (∑ c : Fin n, L c a * Y c b) =
              L a a * Y a b + L ⟨s, hks_n⟩ a * Y ⟨s, hks_n⟩ b := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            congr 1
            rw [Finset.sum_eq_single ⟨s, hks_n⟩]
            · intro c hc hcs
              have hca : c ≠ a := (Finset.mem_erase.mp hc).1
              have hcs' : c.1 ≠ s := fun h => hcs (Fin.ext h)
              simp [L, hca, hcs']
            · intro h
              exact absurd (Finset.mem_erase.mpr ⟨hne_sa, Finset.mem_univ _⟩) h
          rw [hpair]
          simp only [L, Matrix.of_apply, ↓reduceIte, hne_sa, ha, and_self, one_mul, neg_mul]
          ring
        · rw [if_neg ha]
          rw [Finset.sum_eq_single a]
          · simp [L]
          · intro c _ hca
            simp [L, hca, ha]
          · intro h; exact absurd (Finset.mem_univ a) h
      have hLYR : (Lᵀ * Y * R) i j =
          if s < j.1 then (Lᵀ * Y) i j - (Lᵀ * Y) i ⟨s, hks_m⟩ * (Y ⟨s, hks_n⟩ j / Y ⟨s, hks_n⟩ ⟨s, hks_m⟩)
          else (Lᵀ * Y) i j := by
        rw [Matrix.mul_apply]
        by_cases hj : s < j.1
        · rw [if_pos hj]
          have hne_sj : (⟨s, hks_m⟩ : Fin m) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hpair : (∑ c : Fin m, (Lᵀ * Y) i c * R c j) =
              (Lᵀ * Y) i j * R j j + (Lᵀ * Y) i ⟨s, hks_m⟩ * R ⟨s, hks_m⟩ j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            congr 1
            rw [Finset.sum_eq_single ⟨s, hks_m⟩]
            · intro c hc hcs
              have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
              have hcs' : c.1 ≠ s := fun h => hcs (Fin.ext h)
              simp [R, hcj, hcs']
            · intro h
              exact absurd (Finset.mem_erase.mpr ⟨hne_sj, Finset.mem_univ _⟩) h
          rw [hpair]
          simp only [R, Matrix.of_apply, ↓reduceIte, hne_sj, hj, and_self, mul_one, mul_neg]
          ring
        · rw [if_neg hj]
          rw [Finset.sum_eq_single j]
          · simp [R]
          · intro c _ hcj
            simp [R, hcj, hj]
          · intro h; exact absurd (Finset.mem_univ j) h
      have hY_zero : ∀ (a : Fin n) (b : Fin m), (a.1 < s ∨ b.1 < s) → a.1 ≠ b.1 → Y a b = 0 := hzero
      rw [hLYR]
      by_cases hj_gt : s < j.1
      · rw [if_pos hj_gt, hLY, hLY]
        by_cases hi_lt : i.1 < s
        · have hni : ¬ s < i.1 := by omega
          rw [if_neg hni, if_neg hni, hY_zero i j (Or.inl hi_lt) hne,
            hY_zero i ⟨s, hks_m⟩ (Or.inl hi_lt) (by show i.1 ≠ s; omega), zero_mul, sub_zero]
        · have hi_eq : i.1 = s := by omega
          have hni : ¬ s < i.1 := by omega
          have hi_fin : i = ⟨s, hks_n⟩ := Fin.ext hi_eq
          rw [if_neg hni, if_neg hni, hi_fin]
          field_simp [hpivot_ne]
          ring
      · rw [if_neg hj_gt, hLY]
        by_cases hi_gt : s < i.1
        · rw [if_pos hi_gt]
          by_cases hj_lt : j.1 < s
          · rw [hY_zero i j (Or.inr hj_lt) hne, hY_zero ⟨s, hks_n⟩ j (Or.inr hj_lt) (by show s ≠ j.1; omega),
              mul_zero, sub_zero]
          · have hj_eq : j.1 = s := by omega
            have hj_fin : j = ⟨s, hks_m⟩ := Fin.ext hj_eq
            rw [hj_fin]
            field_simp [hpivot_ne]
            ring
        · rw [if_neg hi_gt]
          have hlt : i.1 < s ∨ j.1 < s := by omega
          exact hY_zero i j hlt hne
  obtain ⟨u₁, u₂, hu₁, hu₂, hzero⟩ := hstep r le_rfl
  let Y : Mat n m := (u₁ : Mat n n)ᵀ * X * (u₂ : Mat m m)
  let d : Fin r → ℂ := fun k =>
    Y ⟨k.1, lt_of_lt_of_le k.isLt (Nat.min_le_left n m)⟩
      ⟨k.1, lt_of_lt_of_le k.isLt (Nat.min_le_right n m)⟩
  refine ⟨u₁, u₂, d, hu₁, hu₂, ?_⟩
  ext i j
  by_cases h : i.1 = j.1 ∧ i.1 < r
  · dsimp only [r] at h
    rw [diagMat, Matrix.of_apply, dif_pos h]
    dsimp only [d]
    have hi : (⟨i.1, lt_of_lt_of_le h.2 (Nat.min_le_left n m)⟩ : Fin n) = i := Fin.ext rfl
    have hj : (⟨i.1, lt_of_lt_of_le h.2 (Nat.min_le_right n m)⟩ : Fin m) = j := Fin.ext h.1
    rw [hi, hj]
  · dsimp only [r] at h
    simp only [diagMat, Matrix.of_apply, dif_neg h]
    by_cases hij : i.1 = j.1
    · exfalso; apply h; exact ⟨hij, by omega⟩
    · have hlt : i.1 < r ∨ j.1 < r := by dsimp [r]; omega
      exact hzero i j hlt hij

private lemma evalMat_eq_of_diag_eq {n m : ℕ} {P Q : MatPoly n m}
    (hP : IsUnipotentInvariant (actTrans n m) P)
    (hQ : IsUnipotentInvariant (actTrans n m) Q)
    (hdiag : ∀ d : Fin (min n m) → ℂ, evalMat (diagMat d) P = evalMat (diagMat d) Q) :
    P = Q := by
  have hprod : (P - Q) * ∏ k : Fin (min n m), leadingMinor n m k = 0 := by
    apply evalMat_injective
    intro X
    rw [map_zero, map_mul, map_sub, map_prod]
    by_cases h0 : ∃ k : Fin (min n m), evalMat X (leadingMinor n m k) = 0
    · obtain ⟨k, hk⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
    · push Not at h0
      obtain ⟨u₁, u₂, d, hu₁, hu₂, hY⟩ := ldu_of_leadingMinors_ne_zero X h0
      have hPX : evalMat X P = evalMat (diagMat d) P := by
        rw [← hY, ← evalMat_actTrans u₁ u₂ X P, hP u₁ u₂ hu₁ hu₂]
      have hQX : evalMat X Q = evalMat (diagMat d) Q := by
        rw [← hY, ← evalMat_actTrans u₁ u₂ X Q, hQ u₁ u₂ hu₁ hu₂]
      rw [hPX, hQX, hdiag d, sub_self, zero_mul]
  have hdet_ne : (∏ k : Fin (min n m), leadingMinor n m k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => leadingMinor_ne_zero k
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hdet_ne)

private def blockMat {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (t : Fin (min n m) → ℂ) (z : ℂ) : Mat n m :=
  Matrix.of fun a b =>
    if a.1 = k ∧ b.1 = k then z
    else if a.1 = k ∧ b.1 = k + 1 then -(t ⟨k + 1, hk⟩)
    else if a.1 = k + 1 ∧ b.1 = k then 1
    else if a.1 = k + 1 ∧ b.1 = k + 1 then 0
    else if h : a.1 = b.1 ∧ a.1 < min n m then t ⟨a.1, h.2⟩
    else 0

private lemma block_ldu_equiv {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (t : Fin (min n m) → ℂ) (z : ℂ) (hz : z ≠ 0) :
    ∃ (gL : GLn n) (gR : GLn m),
      IsUpperUnitriangular (gL : Mat n n) ∧ IsUpperUnitriangular (gR : Mat m m) ∧
      (gL : Mat n n)ᵀ * blockMat k hk t z * (gR : Mat m m) =
        diagMat (fun i : Fin (min n m) =>
          if i = ⟨k, Nat.lt_of_succ_lt hk⟩ then z
          else if i = ⟨k + 1, hk⟩ then t ⟨k + 1, hk⟩ / z
          else t i) := by
  let r := min n m
  let k0 : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k1 : Fin r := ⟨k + 1, hk⟩
  let d : Fin r → ℂ := fun i => if i = k0 then z else if i = k1 then t k1 / z else t i
  have hk0_n : k < n := lt_of_lt_of_le (Nat.lt_of_succ_lt hk) (Nat.min_le_left n m)
  have hk1_n : k + 1 < n := lt_of_lt_of_le hk (Nat.min_le_left n m)
  have hk0_m : k < m := lt_of_lt_of_le (Nat.lt_of_succ_lt hk) (Nat.min_le_right n m)
  have hk1_m : k + 1 < m := lt_of_lt_of_le hk (Nat.min_le_right n m)
  let L : Mat n n := Matrix.of fun a b =>
    if a = b then 1
    else if a.1 = k ∧ b.1 = k + 1 then -(z⁻¹)
    else 0
  let R : Mat m m := Matrix.of fun a b =>
    if a = b then 1
    else if a.1 = k ∧ b.1 = k + 1 then t k1 / z
    else 0
  have hL_uu : IsUpperUnitriangular L := by
    refine ⟨fun a b hba => ?_, fun a => by simp [L]⟩
    have hne : a ≠ b := ne_of_gt hba
    have hnot : ¬ (a.1 = k ∧ b.1 = k + 1) := by have : b.1 < a.1 := hba; omega
    simp [L, hne, hnot]
  have hR_uu : IsUpperUnitriangular R := by
    refine ⟨fun a b hba => ?_, fun a => by simp [R]⟩
    have hne : a ≠ b := ne_of_gt hba
    have hnot : ¬ (a.1 = k ∧ b.1 = k + 1) := by have : b.1 < a.1 := hba; omega
    simp [R, hne, hnot]
  refine ⟨mkGLOfUpperUnitriangular L hL_uu, mkGLOfUpperUnitriangular R hR_uu, hL_uu, hR_uu, ?_⟩
  change Lᵀ * blockMat k hk t z * R = diagMat d
  have hM_kk : blockMat k hk t z ⟨k, hk0_n⟩ ⟨k, hk0_m⟩ = z := by simp [blockMat]
  have hM_kk1 : blockMat k hk t z ⟨k, hk0_n⟩ ⟨k + 1, hk1_m⟩ = -(t k1) := by simp [blockMat, k1]
  have hM_k1k : blockMat k hk t z ⟨k + 1, hk1_n⟩ ⟨k, hk0_m⟩ = 1 := by simp [blockMat]
  have hM_k1k1 : blockMat k hk t z ⟨k + 1, hk1_n⟩ ⟨k + 1, hk1_m⟩ = 0 := by simp [blockMat]
  have hM_other : ∀ (i : Fin n) (j : Fin m),
      (i.1 ≠ k ∨ j.1 ≠ k) → (i.1 ≠ k ∨ j.1 ≠ k + 1) →
      (i.1 ≠ k + 1 ∨ j.1 ≠ k) → (i.1 ≠ k + 1 ∨ j.1 ≠ k + 1) →
      blockMat k hk t z i j = if h : i.1 = j.1 ∧ i.1 < r then t ⟨i.1, h.2⟩ else 0 := by
    intro i j h1 h2 h3 h4
    have hn1 : ¬ (i.1 = k ∧ j.1 = k) := by tauto
    have hn2 : ¬ (i.1 = k ∧ j.1 = k + 1) := by tauto
    have hn3 : ¬ (i.1 = k + 1 ∧ j.1 = k) := by tauto
    have hn4 : ¬ (i.1 = k + 1 ∧ j.1 = k + 1) := by tauto
    simp [blockMat, hn1, hn2, hn3, hn4, r]
  have hLM : ∀ i : Fin n, ∀ j : Fin m,
      (Lᵀ * blockMat k hk t z) i j =
        if i.1 = k + 1 then blockMat k hk t z i j - z⁻¹ * blockMat k hk t z ⟨k, hk0_n⟩ j
        else blockMat k hk t z i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hi : i.1 = k + 1
    · rw [if_pos hi]
      have hne_ki : (⟨k, hk0_n⟩ : Fin n) ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hpair : (∑ c : Fin n, L c i * blockMat k hk t z c j) =
          L i i * blockMat k hk t z i j + L ⟨k, hk0_n⟩ i * blockMat k hk t z ⟨k, hk0_n⟩ j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [Finset.sum_eq_single ⟨k, hk0_n⟩]
        · intro c hc hck
          have hci : c ≠ i := (Finset.mem_erase.mp hc).1
          have hck' : c.1 ≠ k := fun h => hck (Fin.ext h)
          simp [L, hci, hck']
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨hne_ki, Finset.mem_univ _⟩) h
      rw [hpair]
      simp only [L, Matrix.of_apply, ↓reduceIte, hne_ki, hi, and_self, one_mul, neg_mul]
      ring
    · rw [if_neg hi]
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro c _ hci
        simp [L, hci, hi]
      · intro h; exact absurd (Finset.mem_univ i) h
  ext a b
  rw [Matrix.mul_apply]
  have hLMR_eq : (∑ c : Fin m, (Lᵀ * blockMat k hk t z) a c * R c b) =
      if b.1 = k + 1 then (Lᵀ * blockMat k hk t z) a b + (Lᵀ * blockMat k hk t z) a ⟨k, hk0_m⟩ * (t k1 / z)
      else (Lᵀ * blockMat k hk t z) a b := by
    by_cases hb : b.1 = k + 1
    · rw [if_pos hb]
      have hne_kb : (⟨k, hk0_m⟩ : Fin m) ≠ b := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hpair : (∑ c : Fin m, (Lᵀ * blockMat k hk t z) a c * R c b) =
          (Lᵀ * blockMat k hk t z) a b * R b b + (Lᵀ * blockMat k hk t z) a ⟨k, hk0_m⟩ * R ⟨k, hk0_m⟩ b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        congr 1
        rw [Finset.sum_eq_single ⟨k, hk0_m⟩]
        · intro c hc hck
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hck' : c.1 ≠ k := fun h => hck (Fin.ext h)
          simp [R, hcb, hck']
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨hne_kb, Finset.mem_univ _⟩) h
      rw [hpair]
      simp only [R, Matrix.of_apply, ↓reduceIte, hne_kb, hb, and_self, mul_one]
    · rw [if_neg hb]
      rw [Finset.sum_eq_single b]
      · simp [R]
      · intro c _ hcb
        simp [R, hcb, hb]
      · intro h; exact absurd (Finset.mem_univ b) h
  rw [hLMR_eq]
  by_cases hb : b.1 = k + 1
  · rw [if_pos hb, hLM, hLM]
    have hb_eq : b = ⟨k + 1, hk1_m⟩ := Fin.ext hb
    by_cases ha : a.1 = k + 1
    · rw [if_pos ha, if_pos ha]
      have ha_eq : a = ⟨k + 1, hk1_n⟩ := Fin.ext ha
      rw [ha_eq, hb_eq, hM_k1k1, hM_kk1, hM_k1k, hM_kk]
      have hcond : (⟨k + 1, hk1_n⟩ : Fin n).1 = (⟨k + 1, hk1_m⟩ : Fin m).1 ∧
          (⟨k + 1, hk1_n⟩ : Fin n).1 < min n m := ⟨rfl, hk⟩
      have hk1_ne_k0 : k1 ≠ k0 := fun h => by
        have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
      rw [diagMat, Matrix.of_apply, dif_pos hcond]
      change (0 - z⁻¹ * -(t k1)) + (1 - z⁻¹ * z) * (t k1 / z) =
        if k1 = k0 then z else if k1 = k1 then t k1 / z else t k1
      rw [if_neg hk1_ne_k0, if_pos rfl]
      field_simp [hz]
      ring
    · rw [if_neg ha, if_neg ha]
      by_cases ha0 : a.1 = k
      · have ha_eq : a = ⟨k, hk0_n⟩ := Fin.ext ha0
        rw [ha_eq, hb_eq, hM_kk1, hM_kk]
        have hnc : ¬ ((⟨k, hk0_n⟩ : Fin n).1 = (⟨k + 1, hk1_m⟩ : Fin m).1 ∧
            (⟨k, hk0_n⟩ : Fin n).1 < min n m) := by dsimp; omega
        simp only [diagMat, Matrix.of_apply, dif_neg hnc]
        field_simp [hz]
        ring
      · rw [hb_eq]
        have h1 : blockMat k hk t z a ⟨k + 1, hk1_m⟩ = 0 := by
          rw [hM_other a ⟨k + 1, hk1_m⟩ (Or.inl ha0) (Or.inl ha0) (Or.inl ha) (Or.inl ha)]
          rw [dif_neg (by dsimp; omega)]
        have h2 : blockMat k hk t z a ⟨k, hk0_m⟩ = 0 := by
          rw [hM_other a ⟨k, hk0_m⟩ (Or.inl ha0) (Or.inl ha0) (Or.inl ha) (Or.inl ha)]
          rw [dif_neg (by dsimp; omega)]
        rw [h1, h2, zero_mul, add_zero]
        symm
        simp only [diagMat, Matrix.of_apply,
          dif_neg (show ¬ (a.1 = (⟨k + 1, hk1_m⟩ : Fin m).1 ∧ a.1 < min n m) by dsimp; omega)]
  · rw [if_neg hb, hLM]
    by_cases ha : a.1 = k + 1
    · rw [if_pos ha]
      have ha_eq : a = ⟨k + 1, hk1_n⟩ := Fin.ext ha
      by_cases hb0 : b.1 = k
      · have hb_eq : b = ⟨k, hk0_m⟩ := Fin.ext hb0
        rw [ha_eq, hb_eq, hM_k1k, hM_kk]
        simp only [diagMat, Matrix.of_apply,
          dif_neg (show ¬ ((⟨k + 1, hk1_n⟩ : Fin n).1 = (⟨k, hk0_m⟩ : Fin m).1 ∧
            (⟨k + 1, hk1_n⟩ : Fin n).1 < min n m) by dsimp; omega)]
        field_simp [hz]
        ring
      · rw [ha_eq]
        have h1 : blockMat k hk t z ⟨k + 1, hk1_n⟩ b = 0 := by
          rw [hM_other ⟨k + 1, hk1_n⟩ b (Or.inr hb0) (Or.inr hb) (Or.inr hb0) (Or.inr hb)]
          rw [dif_neg (by dsimp; omega)]
        have h2 : blockMat k hk t z ⟨k, hk0_n⟩ b = 0 := by
          rw [hM_other ⟨k, hk0_n⟩ b (Or.inr hb0) (Or.inr hb) (Or.inr hb0) (Or.inr hb)]
          rw [dif_neg (by dsimp; omega)]
        rw [h1, h2, mul_zero, sub_zero]
        symm
        simp only [diagMat, Matrix.of_apply,
          dif_neg (show ¬ ((⟨k + 1, hk1_n⟩ : Fin n).1 = b.1 ∧
            (⟨k + 1, hk1_n⟩ : Fin n).1 < min n m) by dsimp; omega)]
    · rw [if_neg ha]
      by_cases ha0 : a.1 = k
      · have ha_eq : a = ⟨k, hk0_n⟩ := Fin.ext ha0
        by_cases hb0 : b.1 = k
        · have hb_eq : b = ⟨k, hk0_m⟩ := Fin.ext hb0
          rw [ha_eq, hb_eq, hM_kk]
          have hcond : (⟨k, hk0_n⟩ : Fin n).1 = (⟨k, hk0_m⟩ : Fin m).1 ∧
              (⟨k, hk0_n⟩ : Fin n).1 < min n m := ⟨rfl, Nat.lt_of_succ_lt hk⟩
          rw [diagMat, Matrix.of_apply, dif_pos hcond]
          change z = if k0 = k0 then z else _
          simp
        · rw [ha_eq]
          have h1 : blockMat k hk t z ⟨k, hk0_n⟩ b = 0 := by
            rw [hM_other ⟨k, hk0_n⟩ b (Or.inr hb0) (Or.inr hb) (Or.inr hb0) (Or.inr hb)]
            rw [dif_neg (by dsimp; omega)]
          rw [h1]
          symm
          simp only [diagMat, Matrix.of_apply,
            dif_neg (show ¬ ((⟨k, hk0_n⟩ : Fin n).1 = b.1 ∧
              (⟨k, hk0_n⟩ : Fin n).1 < min n m) by dsimp; omega)]
      · rw [hM_other a b (Or.inl ha0) (Or.inl ha0) (Or.inl ha) (Or.inl ha)]
        by_cases hab : a.1 = b.1 ∧ a.1 < r
        · have hne0 : (⟨a.1, hab.2⟩ : Fin r) ≠ k0 := fun h => ha0 (congrArg Fin.val h)
          have hne1 : (⟨a.1, hab.2⟩ : Fin r) ≠ k1 := fun h => ha (congrArg Fin.val h)
          rw [dif_pos hab, diagMat, Matrix.of_apply, dif_pos hab]
          simp only [d, hne0, hne1, ↓reduceIte]
        · rw [dif_neg hab, diagMat, Matrix.of_apply, dif_neg hab]

private lemma unipotentInvariant_iff_adjoin_leadingMinor (n m : ℕ) (P : MatPoly n m) :
    IsUnipotentInvariant (actTrans n m) P ↔
      P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) := by
  constructor
  · intro hP
    let r := min n m
    let diagHom : MatPoly n m →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
      MvPolynomial.aeval fun p : Fin n × Fin m =>
        if h : p.1.1 = p.2.1 ∧ p.1.1 < r then MvPolynomial.X ⟨p.1.1, h.2⟩ else 0
    let f : MvPolynomial (Fin r) ℂ := diagHom P
    have hf_eval : ∀ d : Fin r → ℂ, MvPolynomial.eval d f = evalMat (diagMat d) P := by
      intro d
      have hcomp : (MvPolynomial.aeval d).comp diagHom = evalMat (diagMat d) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨i, j⟩
        simp only [AlgHom.comp_apply, diagHom, MvPolynomial.aeval_X, evalMat, diagMat,
          Matrix.of_apply]
        split_ifs with h <;> simp
      simpa [f, MvPolynomial.aeval_def] using AlgHom.congr_fun hcomp P
    -- Every monomial `β ∈ f.support` has `β k ≥ β (k+1)`.
    have hmono : ∀ β ∈ f.support, ∀ (k : ℕ) (hk : k + 1 < r),
        β ⟨k + 1, hk⟩ ≤ β ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro β hβ k hk
      by_contra hlt
      push Not at hlt
      let k0 : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
      let k1 : Fin r := ⟨k + 1, hk⟩
      let diff : (Fin r →₀ ℕ) → ℤ := fun γ => (γ k0 : ℤ) - (γ k1 : ℤ)
      have hne_supp : f.support.Nonempty := ⟨β, hβ⟩
      obtain ⟨γ0, hγ0_mem, hγ0_min⟩ := f.support.exists_min_image diff hne_supp
      have hmin_neg : diff γ0 < 0 := lt_of_le_of_lt (hγ0_min β hβ) (by dsimp [diff, k0, k1]; omega)
      let N : ℕ := f.support.sup (fun γ => γ k1)
      have hN_ge : ∀ γ ∈ f.support, γ k1 ≤ N := fun γ hγ => Finset.le_sup (f := fun γ => γ k1) hγ
      -- For fixed `t : Fin r → ℂ` with `∀ i ≠ k0, t i ≠ 0`, consider the matrix `M(z)`
      -- with `[[z, -t k1], [1, 0]]` in block `(k0, k1)` and `t i` on other diagonal entries.
      have hcoeff_zero : ∀ t : Fin r → ℂ, (∀ i, i ≠ k0 → t i ≠ 0) →
          (∑ γ ∈ f.support.filter (fun γ => diff γ = diff γ0),
            f.coeff γ * ∏ i ∈ Finset.univ.erase k0, t i ^ γ i) = 0 := by
        intro t ht
        let M : ℂ → Mat n m := blockMat k hk t
        -- Polynomial `Q_t(z) = evalMat (M z) P` in `Polynomial ℂ`.
        let Mpoly : MatPoly n m →ₐ[ℂ] Polynomial ℂ :=
          MvPolynomial.aeval fun p : Fin n × Fin m =>
            if p.1.1 = k ∧ p.2.1 = k then Polynomial.X
            else if p.1.1 = k ∧ p.2.1 = k + 1 then Polynomial.C (-(t k1))
            else if p.1.1 = k + 1 ∧ p.2.1 = k then 1
            else if p.1.1 = k + 1 ∧ p.2.1 = k + 1 then 0
            else if h : p.1.1 = p.2.1 ∧ p.1.1 < r then Polynomial.C (t ⟨p.1.1, h.2⟩)
            else 0
        have hMpoly_eval : ∀ z : ℂ, Polynomial.eval z (Mpoly P) = evalMat (M z) P := by
          intro z
          have hcomp : (Polynomial.aeval z).comp Mpoly = evalMat (M z) := by
            apply MvPolynomial.algHom_ext
            rintro ⟨a, b⟩
            simp only [AlgHom.comp_apply, Mpoly, MvPolynomial.aeval_X, evalMat, M, blockMat,
              Matrix.of_apply]
            split_ifs <;> simp [k1]
          simpa [Polynomial.aeval_def] using AlgHom.congr_fun hcomp P
        have hM_eq_f : ∀ z : ℂ, z ≠ 0 →
            evalMat (M z) P = MvPolynomial.eval (fun i =>
              if i = k0 then z else if i = k1 then t k1 / z else t i) f := by
          intro z hz
          obtain ⟨gL, gR, hL_uu, hR_uu, hLMR⟩ := block_ldu_equiv k hk t z hz
          rw [hf_eval, ← hLMR, ← evalMat_actTrans gL gR (M z) P, hP gL gR hL_uu hR_uu]
        -- Compare two univariate polynomials in `z`: `X^N * Mpoly P` vs `RHS`.
        let Rpoly : Polynomial ℂ :=
          ∑ γ ∈ f.support,
            Polynomial.C (f.coeff γ * ∏ i ∈ Finset.univ.erase k0, t i ^ γ i) *
              Polynomial.X ^ (N + γ k0 - γ k1)
        have hpoly_eq : Polynomial.X ^ N * Mpoly P = Rpoly := by
          have hdiff_zero : Polynomial.X ^ N * Mpoly P - Rpoly = 0 := by
            refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
            have hsub : ({z : ℂ | z ≠ 0}) ⊆ {z : ℂ | (Polynomial.X ^ N * Mpoly P - Rpoly).IsRoot z} := by
              intro z hz
              simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hMpoly_eval,
                hM_eq_f z hz]
              rw [sub_eq_zero, f.as_sum, map_sum]
              simp only [Rpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                MvPolynomial.eval_monomial]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ hγ => ?_
              have hle : γ k1 ≤ N := hN_ge γ hγ
              have hprod_γ : γ.prod (fun i e => (if i = k0 then z else if i = k1 then t k1 / z else t i) ^ e) =
                  z ^ γ k0 * (t k1 / z) ^ γ k1 * ∏ i ∈ (Finset.univ.erase k0).erase k1, t i ^ γ i := by
                rw [Finsupp.prod]
                have hfull : (∏ i ∈ γ.support, (if i = k0 then z else if i = k1 then t k1 / z else t i) ^ γ i) =
                    ∏ i : Fin r, (if i = k0 then z else if i = k1 then t k1 / z else t i) ^ γ i := by
                  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
                  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
                rw [hfull, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
                have hk1_mem : k1 ∈ Finset.univ.erase k0 :=
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega, Finset.mem_univ _⟩
                rw [← Finset.mul_prod_erase _ _ hk1_mem]
                have hk1_ne : k1 ≠ k0 := (Finset.mem_erase.mp hk1_mem).1
                simp only [↓reduceIte, hk1_ne]
                rw [← mul_assoc]
                congr 1
                refine Finset.prod_congr rfl fun i hi => ?_
                have hi1 : i ≠ k1 := (Finset.mem_erase.mp hi).1
                have hi0 : i ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [hi0, hi1]
              have hprod_t : (∏ i ∈ Finset.univ.erase k0, t i ^ γ i) =
                  t k1 ^ γ k1 * ∏ i ∈ (Finset.univ.erase k0).erase k1, t i ^ γ i := by
                have hk1_mem : k1 ∈ Finset.univ.erase k0 :=
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega, Finset.mem_univ _⟩
                rw [← Finset.mul_prod_erase _ _ hk1_mem]
              rw [hprod_γ, hprod_t, div_pow]
              have hz_pow : z ^ N * (z ^ γ k0 * (t k1 ^ γ k1 / z ^ γ k1)) =
                  t k1 ^ γ k1 * z ^ (N + γ k0 - γ k1) := by
                have hpow_ne : z ^ γ k1 ≠ 0 := pow_ne_zero _ hz
                field_simp [hpow_ne]
                have hexp : N + γ k0 = (N + γ k0 - γ k1) + γ k1 := (Nat.sub_add_cancel (by omega)).symm
                rw [← pow_add]
                nth_rw 1 [hexp]
                rw [pow_add]
                ring
              calc z ^ N * (f.coeff γ * (z ^ γ k0 * (t k1 ^ γ k1 / z ^ γ k1) *
                      ∏ i ∈ (Finset.univ.erase k0).erase k1, t i ^ γ i))
                  = f.coeff γ * (z ^ N * (z ^ γ k0 * (t k1 ^ γ k1 / z ^ γ k1))) *
                      ∏ i ∈ (Finset.univ.erase k0).erase k1, t i ^ γ i := by ring
                _ = f.coeff γ * (t k1 ^ γ k1 * z ^ (N + γ k0 - γ k1)) *
                      ∏ i ∈ (Finset.univ.erase k0).erase k1, t i ^ γ i := by rw [hz_pow]
                _ = f.coeff γ * (t k1 ^ γ k1 * ∏ i ∈ (Finset.univ.erase k0).erase k1, t i ^ γ i) *
                      z ^ (N + γ k0 - γ k1) := by ring
            have hinf : ({z : ℂ | z ≠ 0}).Infinite := by
              convert Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
              ext z; simp
            exact hinf.mono hsub
          exact sub_eq_zero.mp hdiff_zero
        -- Extract coefficient of `X ^ (N + γ0 k0 - γ0 k1)` (degree `< N` since `γ0 k0 < γ0 k1`)!
        let deg0 : ℕ := N + γ0 k0 - γ0 k1
        have hdeg0_lt : deg0 < N := by
          have hle := hN_ge γ0 hγ0_mem
          dsimp [deg0, diff] at hmin_neg ⊢
          omega
        have hL_coeff : (Polynomial.X ^ N * Mpoly P).coeff deg0 = 0 := by
          rw [Polynomial.coeff_X_pow_mul']
          exact if_neg (not_le.mpr hdeg0_lt)
        have hR_coeff : Rpoly.coeff deg0 =
            ∑ γ ∈ f.support.filter (fun γ => diff γ = diff γ0),
              f.coeff γ * ∏ i ∈ Finset.univ.erase k0, t i ^ γ i := by
          simp only [Rpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun γ hγ => ?_
          have hle := hN_ge γ hγ
          have hle0 := hN_ge γ0 hγ0_mem
          have hiff : deg0 = N + γ k0 - γ k1 ↔ diff γ = diff γ0 := by
            dsimp [deg0, diff]; omega
          by_cases h : diff γ = diff γ0
          · rw [if_pos h, if_pos (hiff.mpr h)]
          · rw [if_neg h, if_neg (fun heq => h (hiff.mp heq))]
        rw [hpoly_eq, hR_coeff] at hL_coeff
        exact hL_coeff
      -- Now the multivariate polynomial `G = ∑_{diff γ = diff γ0} f.coeff γ * ∏_{i ≠ k0} X_i^{γ i}`
      -- vanishes on all `t` with `t i ≠ 0` (`i ≠ k0`), hence `G * ∏_{i ≠ k0} X_i = 0`, hence `G = 0`.
      let G : MvPolynomial (Fin r) ℂ :=
        ∑ γ ∈ f.support.filter (fun γ => diff γ = diff γ0),
          MvPolynomial.monomial (γ.erase k0) (f.coeff γ)
      have hG_eval : ∀ t : Fin r → ℂ, (∀ i, i ≠ k0 → t i ≠ 0) → MvPolynomial.eval t G = 0 := by
        intro t ht
        simp only [G, map_sum, MvPolynomial.eval_monomial]
        have hterm : ∀ γ ∈ f.support.filter (fun γ => diff γ = diff γ0),
            f.coeff γ * (γ.erase k0).prod (fun i e => t i ^ e) =
            f.coeff γ * ∏ i ∈ Finset.univ.erase k0, t i ^ γ i := by
          intro γ _
          congr 1
          rw [Finsupp.prod]
          symm
          rw [← Finset.prod_subset (show (γ.erase k0).support ⊆ Finset.univ.erase k0 from fun i hi => by
            rw [Finsupp.mem_support_iff] at hi
            exact Finset.mem_erase.mpr ⟨fun h => hi (by rw [h, Finsupp.erase_same]), Finset.mem_univ i⟩)]
          · refine Finset.prod_congr rfl fun i hi => by
              rw [Finsupp.mem_support_iff] at hi
              rw [Finsupp.erase_ne (fun h => hi (by rw [h, Finsupp.erase_same]))]
          · intro i hi hni
            have h0 : (γ.erase k0) i = 0 := Finsupp.notMem_support_iff.mp hni
            rw [Finsupp.erase_ne (Finset.mem_erase.mp hi).1] at h0
            rw [h0, pow_zero]
        rw [Finset.sum_congr rfl hterm]
        exact hcoeff_zero t ht
      have hG0 : G = 0 := by
        have hmul0 : G * ∏ i ∈ Finset.univ.erase k0, MvPolynomial.X i = 0 := by
          apply MvPolynomial.funext
          intro t
          rw [map_zero, map_mul, map_prod]
          by_cases h0 : ∃ i ∈ Finset.univ.erase k0, t i = 0
          · obtain ⟨i, hi, hti⟩ := h0
            rw [Finset.prod_eq_zero hi (by simp [hti]), mul_zero]
          · push Not at h0
            rw [hG_eval t (fun i hi => h0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)), zero_mul]
        have hX_ne : (∏ i ∈ Finset.univ.erase k0, MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
        exact (mul_eq_zero.mp hmul0).resolve_right hX_ne
      -- The map `γ ↦ γ.erase k0` is injective on `{γ | diff γ = diff γ0}`!
      have hγ0_coeff : MvPolynomial.coeff (γ0.erase k0) G = f.coeff γ0 := by
        simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single γ0]
        · simp
        · intro γ hγ hne
          rw [if_neg]
          intro herase
          apply hne
          ext i
          by_cases hi : i = k0
          · subst hi
            have hd : diff γ = diff γ0 := (Finset.mem_filter.mp hγ).2
            have hk1_ne : k1 ≠ k0 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
            have hk1_eq := Finsupp.ext_iff.mp herase k1
            rw [Finsupp.erase_ne hk1_ne, Finsupp.erase_ne hk1_ne] at hk1_eq
            dsimp [diff] at hd
            omega
          · have := Finsupp.ext_iff.mp herase i
            rwa [Finsupp.erase_ne hi, Finsupp.erase_ne hi] at this
        · intro h
          exact absurd (Finset.mem_filter.mpr ⟨hγ0_mem, (rfl : diff γ0 = diff γ0)⟩) h
      rw [hG0, MvPolynomial.coeff_zero] at hγ0_coeff
      exact (MvPolynomial.mem_support_iff.mp hγ0_mem) hγ0_coeff.symm
    -- Now reconstruct `P` as a polynomial in `leadingMinor n m`!
    let Q : MatPoly n m :=
      ∑ γ ∈ f.support,
        MvPolynomial.C (f.coeff γ) *
          ∏ k : Fin r, leadingMinor n m k ^
            (γ k - if hk : k.1 + 1 < r then γ ⟨k.1 + 1, hk⟩ else 0)
    have hQ_mem : Q ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) := by
      refine Subalgebra.sum_mem _ fun γ _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
      refine Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ ?_ _
      exact Algebra.subset_adjoin ⟨k, rfl⟩
    have hQ_ui : IsUnipotentInvariant (actTrans n m) Q := by
      intro u₁ u₂ hu₁ hu₂
      simp only [Q, map_sum, map_mul, map_prod, map_pow]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hC : actTrans n m u₁ u₂ (MvPolynomial.C (f.coeff γ)) = MvPolynomial.C (f.coeff γ) := by
        simp [actTrans]
      rw [hC]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [unipotentInvariant_leadingMinor k u₁ u₂ hu₁ hu₂]
    have hPQ : P = Q := by
      refine evalMat_eq_of_diag_eq hP hQ_ui fun d => ?_
      rw [← hf_eval d, f.as_sum, map_sum]
      simp only [Q, map_sum, map_mul, evalMat, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, map_prod, map_pow, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      congr 1
      have hlm : ∀ k : Fin r,
          (MvPolynomial.aeval fun p : Fin n × Fin m => diagMat d p.1 p.2) (leadingMinor n m k) =
          ∏ i : Fin (k.1 + 1), d ⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ :=
        fun k => evalMat_diagMat_leadingMinor d k
      simp_rw [hlm]
      let a : Fin r → ℕ := fun k => γ k - if hk : k.1 + 1 < r then γ ⟨k.1 + 1, hk⟩ else 0
      change γ.prod (fun i e => d i ^ e) =
        ∏ k : Fin r, (∏ i : Fin (k.1 + 1), d ⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩) ^ a k
      have hterm : ∀ k : Fin r,
          (∏ i : Fin (k.1 + 1), d ⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩) ^ a k =
          ∏ i : Fin r, d i ^ (if i.1 ≤ k.1 then a k else 0) := by
        intro k
        rw [← Finset.prod_pow]
        symm
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image
          (fun i : Fin (k.1 + 1) => (⟨i.1, lt_of_lt_of_le i.isLt k.isLt⟩ : Fin r))))]
        · rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hik : i.1 ≤ k.1 := Nat.lt_succ_iff.mp i.isLt
            simp [hik]
          · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
        · intro i _ hi
          have hnot : ¬ i.1 ≤ k.1 := by
            intro hle
            exact hi (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [if_neg hnot, pow_zero]
      simp_rw [hterm]
      rw [Finset.prod_comm]
      simp_rw [Finset.prod_pow_eq_pow_sum]
      have htel : ∀ i : Fin r, (∑ k : Fin r, if i.1 ≤ k.1 then a k else 0) = γ i := by
        intro i
        have hind : ∀ t : ℕ, ∀ j : Fin r, r - 1 - j.1 = t →
            (∑ k : Fin r, if j.1 ≤ k.1 then a k else 0) = γ j := by
          intro t
          induction t with
          | zero =>
            intro j hj
            have hlast : ¬ j.1 + 1 < r := by omega
            rw [Finset.sum_eq_single j]
            · simp [a, hlast]
            · intro k _ hkj
              have : ¬ j.1 ≤ k.1 := by have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h); omega
              rw [if_neg this]
            · intro h; exact absurd (Finset.mem_univ j) h
          | succ t ih =>
            intro j hj
            have hlt : j.1 + 1 < r := by omega
            let j' : Fin r := ⟨j.1 + 1, hlt⟩
            have hsplit : (∑ k : Fin r, if j.1 ≤ k.1 then a k else 0) =
                a j + ∑ k : Fin r, if j'.1 ≤ k.1 then a k else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              simp only [le_refl, ↓reduceIte]
              congr 1
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin r => if j'.1 ≤ k.1 then a k else 0)
                (Finset.mem_univ j)]
              have hnot : ¬ j'.1 ≤ j.1 := by dsimp [j']; omega
              rw [if_neg hnot, zero_add]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hiff : j.1 ≤ k.1 ↔ j'.1 ≤ k.1 := by
                have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
                dsimp [j']; omega
              simp [hiff]
            rw [hsplit, ih j' (by dsimp [j']; omega)]
            have hle : γ j' ≤ γ j := hmono γ hγ j.1 hlt
            dsimp [a]
            rw [dif_pos hlt]
            exact Nat.sub_add_cancel hle
        exact hind (r - 1 - i.1) i rfl
      simp_rw [htel]
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ γ.support) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rwa [hPQ]
  · intro hmem
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨k, rfl⟩
      exact unipotentInvariant_leadingMinor k
    · intro c u₁ u₂ _ _
      simp
    · intro x y _ _ hx hy u₁ u₂ hu₁ hu₂
      rw [map_add, hx u₁ u₂ hu₁ hu₂, hy u₁ u₂ hu₁ hu₂]
    · intro x y _ _ hx hy u₁ u₂ hu₁ hu₂
      rw [map_mul, hx u₁ u₂ hu₁ hu₂, hy u₁ u₂ hu₁ hu₂]

private lemma borel_implies_unipotentInvariant {n m : ℕ} {P : MatPoly n m}
    (hB : IsBorelHighestWeightVector (actTrans n m) P) :
    IsUnipotentInvariant (actTrans n m) P := by
  intro u₁ u₂ hu₁ hu₂
  obtain ⟨hP_ne, hB_eig⟩ := hB
  obtain ⟨c, hc⟩ := hB_eig u₁ u₂ hu₁.1 hu₂.1
  -- Interpolate `u₁(t) = 1 + t • (u₁ - 1)`, `u₂(t) = 1 + t • (u₂ - 1)` for `t : ℂ`.
  have hpath : ∀ t : ℂ,
      IsUpperUnitriangular (1 + t • ((u₁ : Mat n n) - 1)) ∧
      IsUpperUnitriangular (1 + t • ((u₂ : Mat m m) - 1)) := by
    intro t
    constructor
    · refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · simp [Matrix.one_apply_ne (ne_of_gt hji), hu₁.1 i j hji]
      · simp [hu₁.2 i]
    · refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · simp [Matrix.one_apply_ne (ne_of_gt hji), hu₂.1 i j hji]
      · simp [hu₂.2 i]
  -- Pick a point `X₀` where `evalMat X₀ P ≠ 0`.
  have hex_X0 : ∃ X0 : Mat n m, evalMat X0 P ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne (evalMat_injective fun X => by rw [hall X, map_zero])
  obtain ⟨X0, hX0⟩ := hex_X0
  -- Define `q : Polynomial ℂ` representing `t ↦ evalMat ((u₁(t))ᵀ * X0 * u₂(t)) P / evalMat X0 P`.
  let U1p : Mat n n → Matrix (Fin n) (Fin n) (Polynomial ℂ) := fun M =>
    Matrix.of fun i j => Polynomial.C ((1 : Mat n n) i j) + Polynomial.X * Polynomial.C ((M - 1) i j)
  let U2p : Mat m m → Matrix (Fin m) (Fin m) (Polynomial ℂ) := fun M =>
    Matrix.of fun i j => Polynomial.C ((1 : Mat m m) i j) + Polynomial.X * Polynomial.C ((M - 1) i j)
  let X0p : Matrix (Fin n) (Fin m) (Polynomial ℂ) := Matrix.of fun i j => Polynomial.C (X0 i j)
  let Mp : Matrix (Fin n) (Fin m) (Polynomial ℂ) := (U1p u₁)ᵀ * X0p * U2p u₂
  let q : Polynomial ℂ :=
    Polynomial.C (evalMat X0 P)⁻¹ * MvPolynomial.aeval (fun p : Fin n × Fin m => Mp p.1 p.2) P
  have hq_eval : ∀ t : ℂ,
      Polynomial.eval t q =
        (evalMat X0 P)⁻¹ *
          evalMat (((1 + t • ((u₁ : Mat n n) - 1))ᵀ) * X0 * (1 + t • ((u₂ : Mat m m) - 1))) P := by
    intro t
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval (fun p : Fin n × Fin m => Mp p.1 p.2)) =
        evalMat (((1 + t • ((u₁ : Mat n n) - 1))ᵀ) * X0 * (1 + t • ((u₂ : Mat m m) - 1))) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, evalMat, Mp, U1p, U2p, X0p,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        map_sum, map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
    simpa [Polynomial.aeval_def] using AlgHom.congr_fun hcomp P
  have hq_ne0 : ∀ t : ℂ, Polynomial.eval t q ≠ 0 := by
    intro t
    let g1 : GLn n := mkGLOfUpperUnitriangular _ (hpath t).1
    let g2 : GLn m := mkGLOfUpperUnitriangular _ (hpath t).2
    obtain ⟨ct, hct⟩ := hB_eig g1 g2 (hpath t).1.1 (hpath t).2.1
    have hct_ne : ct ≠ 0 := by
      intro hct0
      rw [hct0, zero_smul] at hct
      have hP0 : P = 0 := by
        calc P = actTrans n m 1 1 P := (actTrans_one P).symm
          _ = actTrans n m (g1⁻¹ * g1) (g2⁻¹ * g2) P := by simp
          _ = actTrans n m g1⁻¹ g2⁻¹ (actTrans n m g1 g2 P) := actTrans_mul _ _ _ _ P
          _ = actTrans n m g1⁻¹ g2⁻¹ 0 := by rw [hct]
          _ = 0 := map_zero _
      exact hP_ne hP0
    have hval := congrArg (evalMat X0) hct
    rw [evalMat_actTrans, map_smul, smul_eq_mul] at hval
    have hq_eq_ct : Polynomial.eval t q = ct := by
      rw [hq_eval t]
      change (evalMat X0 P)⁻¹ * evalMat ((g1 : Mat n n)ᵀ * X0 * (g2 : Mat m m)) P = ct
      rw [hval, mul_comm ct, inv_mul_cancel_left₀ hX0]
    rw [hq_eq_ct]
    exact hct_ne
  have hq_deg : q.degree ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q (ne_of_gt hgt)
    exact hq_ne0 t ht
  have hq_eq : Polynomial.eval 1 q = Polynomial.eval 0 q := by
    rw [Polynomial.eq_C_of_degree_le_zero hq_deg]
    simp
  have hq0 : Polynomial.eval 0 q = 1 := by
    rw [hq_eval 0]
    simp [inv_mul_cancel₀ hX0]
  have hq1 : Polynomial.eval 1 q = c := by
    rw [hq_eval 1]
    have hval := congrArg (evalMat X0) hc
    rw [evalMat_actTrans, map_smul, smul_eq_mul] at hval
    have h1u1 : (1 : Mat n n) + (1 : ℂ) • ((u₁ : Mat n n) - 1) = (u₁ : Mat n n) := by simp
    have h1u2 : (1 : Mat m m) + (1 : ℂ) • ((u₂ : Mat m m) - 1) = (u₂ : Mat m m) := by simp
    rw [h1u1, h1u2, hval, mul_comm c, inv_mul_cancel_left₀ hX0]
  have hc1 : c = 1 := by rw [← hq1, hq_eq, hq0]
  rw [hc, hc1, one_smul]

private lemma finset_prod_smul {ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (s : Finset ι) (c : ι → R) (f : ι → A) :
    (∏ i ∈ s, c i • f i) = (∏ i ∈ s, c i) • (∏ i ∈ s, f i) := by
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]

private lemma actTrans_diagGL_monomial {n m : ℕ} (a : Fin (min n m) → ℕ)
    (t : Fin n → ℂˣ) (s : Fin m → ℂˣ) :
    actTrans n m (diagGL t) (diagGL s) (∏ k : Fin (min n m), leadingMinor n m k ^ a k) =
      ((∏ i : Fin n, ((t i ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then (a k : ℤ) else 0) : ℂˣ) : ℂ)) *
       (∏ j : Fin m, ((s j ^ (∑ k : Fin (min n m), if j.1 ≤ k.1 then (a k : ℤ) else 0) : ℂˣ) : ℂ))) •
        (∏ k : Fin (min n m), leadingMinor n m k ^ a k) := by
  have hdiag_ut : ∀ {k : ℕ} (u : Fin k → ℂˣ), IsUpperTriangular (diagGL u : Mat k k) := by
    intro k u i j hji
    simp [diagGL, Matrix.diagonal_apply_ne _ (ne_of_gt hji)]
  rw [map_prod]
  have hterm : ∀ k : Fin (min n m),
      actTrans n m (diagGL t) (diagGL s) (leadingMinor n m k ^ a k) =
      ((∏ i : Fin n, (t i : ℂ) ^ (if i.1 ≤ k.1 then a k else 0)) *
       (∏ j : Fin m, (s j : ℂ) ^ (if j.1 ≤ k.1 then a k else 0))) •
        (leadingMinor n m k ^ a k) := by
    intro k
    rw [map_pow, actTrans_leadingMinor _ _ (hdiag_ut t) (hdiag_ut s) k, smul_pow, mul_pow]
    congr 1
    have hL : (∏ i : Fin (k.1 + 1), (diagGL t : Mat n n)
        (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
        (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)) ^ a k =
        ∏ i : Fin n, (t i : ℂ) ^ (if i.1 ≤ k.1 then a k else 0) := by
      have hk_n : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
      rw [← Finset.prod_pow]
      symm
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk_n)))]
      · rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hik : i.1 ≤ k.1 := Nat.lt_succ_iff.mp i.isLt
          simp [diagGL, hik]
        · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
      · intro i _ hi
        have hnot : ¬ i.1 ≤ k.1 := fun hle =>
          hi (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [if_neg hnot, pow_zero]
    have hR : (∏ j : Fin (k.1 + 1), (diagGL s : Mat m m)
        (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)
        (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)) ^ a k =
        ∏ j : Fin m, (s j : ℂ) ^ (if j.1 ≤ k.1 then a k else 0) := by
      have hk_m : k.1 + 1 ≤ m := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)
      rw [← Finset.prod_pow]
      symm
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk_m)))]
      · rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hjk : j.1 ≤ k.1 := Nat.lt_succ_iff.mp j.isLt
          simp [diagGL, hjk]
        · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j _ hj
        have hnot : ¬ j.1 ≤ k.1 := fun hle =>
          hj (Finset.mem_image.mpr ⟨⟨j.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [if_neg hnot, pow_zero]
    rw [hL, hR]
  simp_rw [hterm]
  rw [finset_prod_smul, Finset.prod_mul_distrib]
  congr 1
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
    have hnat : (∑ k : Fin (min n m), if i.1 ≤ k.1 then (a k : ℤ) else 0) =
        ((∑ k : Fin (min n m), if i.1 ≤ k.1 then a k else 0 : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hnat, zpow_natCast, Units.val_pow_eq_pow_val]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
    have hnat : (∑ k : Fin (min n m), if j.1 ≤ k.1 then (a k : ℤ) else 0) =
        ((∑ k : Fin (min n m), if j.1 ≤ k.1 then a k else 0 : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hnat, zpow_natCast, Units.val_pow_eq_pow_val]

private lemma borel_iff_monomial_leadingMinor (n m : ℕ) (P : MatPoly n m) :
    IsBorelHighestWeightVector (actTrans n m) P ↔
      ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
        P = MvPolynomial.C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k := by
  constructor
  · intro hB
    have hUI : IsUnipotentInvariant (actTrans n m) P := borel_implies_unipotentInvariant hB
    have hmem : P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) :=
      (unipotentInvariant_iff_adjoin_leadingMinor n m P).mp hUI
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    obtain ⟨Q, hQP⟩ := hmem
    change MvPolynomial.aeval (leadingMinor n m) Q = P at hQP
    have hQ_ne : Q ≠ 0 := by
      intro hQ0; rw [hQ0, map_zero] at hQP; exact hB.1 hQP.symm
    obtain ⟨a0, ha0_supp⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    -- Every `a ∈ Q.support` must equal `a0`!
    have hsupp_eq : ∀ a ∈ Q.support, a = a0 := by
      intro a ha
      -- Compare eigenvalues under `diagGL t, diagGL 1` for arbitrary `t : Fin n → ℂˣ`!
      have heig_eq : ∀ t : Fin n → ℂˣ,
          (∏ i : Fin n, (t i : ℂ) ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then a k else 0)) =
          (∏ i : Fin n, (t i : ℂ) ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then a0 k else 0)) := by
        intro t
        have hdiag_ut : ∀ {k : ℕ} (u : Fin k → ℂˣ), IsUpperTriangular (diagGL u : Mat k k) :=
          fun u i j hji => by simp [diagGL, Matrix.diagonal_apply_ne _ (ne_of_gt hji)]
        obtain ⟨ct, hct⟩ := hB.2 (diagGL t) (diagGL (fun _ => 1)) (hdiag_ut t) (hdiag_ut _)
        let wfun : (Fin (min n m) →₀ ℕ) → ℂ := fun b =>
          ∏ i : Fin n, (t i : ℂ) ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then b k else 0)
        let Q1 : MvPolynomial (Fin (min n m)) ℂ :=
          ∑ b ∈ Q.support, MvPolynomial.monomial b (wfun b * Q.coeff b)
        have hQ1_eq : MvPolynomial.aeval (leadingMinor n m) Q1 = actTrans n m (diagGL t) (diagGL (fun _ => 1)) P := by
          rw [← hQP, Q.as_sum, map_sum, map_sum]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hmon : MvPolynomial.aeval (leadingMinor n m) (MvPolynomial.monomial b (Q.coeff b)) =
              Q.coeff b • ∏ k : Fin (min n m), leadingMinor n m k ^ b k := by
            rw [MvPolynomial.aeval_monomial, Finsupp.prod, Algebra.smul_def]
            congr 1
            refine Finset.prod_subset (Finset.subset_univ b.support) fun k _ hk => ?_
            rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
          have hmon1 : MvPolynomial.aeval (leadingMinor n m) (MvPolynomial.monomial b (wfun b * Q.coeff b)) =
              (wfun b * Q.coeff b) • ∏ k : Fin (min n m), leadingMinor n m k ^ b k := by
            rw [MvPolynomial.aeval_monomial, Finsupp.prod, Algebra.smul_def]
            congr 1
            refine Finset.prod_subset (Finset.subset_univ b.support) fun k _ hk => ?_
            rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
          rw [hmon, hmon1, map_smul, actTrans_diagGL_monomial]
          have h1 : (∏ j : Fin m, (((1 : ℂˣ) ^ (∑ k : Fin (min n m), if j.1 ≤ k.1 then (b k : ℤ) else 0) : ℂˣ) : ℂ)) = 1 := by
            simp
          have hw : (∏ i : Fin n, ((t i ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then (b k : ℤ) else 0) : ℂˣ) : ℂ)) = wfun b := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hnat : (∑ k : Fin (min n m), if i.1 ≤ k.1 then (b k : ℤ) else 0) =
                ((∑ k : Fin (min n m), if i.1 ≤ k.1 then b k else 0 : ℕ) : ℤ) := by
              push_cast; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
            rw [hnat, zpow_natCast, Units.val_pow_eq_pow_val]
          rw [h1, mul_one, hw, smul_smul, mul_comm]
        have hQ2_eq : MvPolynomial.aeval (leadingMinor n m) (ct • Q) =
            actTrans n m (diagGL t) (diagGL (fun _ => 1)) P := by
          rw [map_smul, hQP, hct]
        have hQQ : Q1 = ct • Q :=
          (algebraicIndependent_iff_injective_aeval.mp (algIndep_leadingMinor n m)) (hQ1_eq.trans hQ2_eq.symm)
        have ha_eq := congrArg (MvPolynomial.coeff a) hQQ
        have ha0_eq := congrArg (MvPolynomial.coeff a0) hQQ
        have hQ1_coeff : ∀ b ∈ Q.support, MvPolynomial.coeff b Q1 = wfun b * Q.coeff b := by
          intro b hb
          simp only [Q1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; exact if_neg hne
          · intro h; exact absurd hb h
        rw [hQ1_coeff a ha, MvPolynomial.coeff_smul, smul_eq_mul] at ha_eq
        rw [hQ1_coeff a0 ha0_supp, MvPolynomial.coeff_smul, smul_eq_mul] at ha0_eq
        have hca : Q.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
        have hca0 : Q.coeff a0 ≠ 0 := MvPolynomial.mem_support_iff.mp ha0_supp
        have h1 : wfun a = ct := mul_right_cancel₀ hca ha_eq
        have h2 : wfun a0 = ct := mul_right_cancel₀ hca0 ha0_eq
        exact h1.trans h2.symm
      -- Test `t` with `t i = 2` and `t j = 1` (`j ≠ i`) to deduce `∑_{k ≥ i} a k = ∑_{k ≥ i} a0 k`!
      have hsum_eq : ∀ i : Fin (min n m),
          (∑ k : Fin (min n m), if i.1 ≤ k.1 then a k else 0) =
          (∑ k : Fin (min n m), if i.1 ≤ k.1 then a0 k else 0) := by
        intro i
        let i_n : Fin n := ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_left n m)⟩
        let t : Fin n → ℂˣ := fun j => if j = i_n then Units.mk0 (2 : ℂ) (by norm_num) else 1
        have h2 := heig_eq t
        have hprod_t : ∀ b : Fin (min n m) →₀ ℕ,
            (∏ j : Fin n, (t j : ℂ) ^ (∑ k : Fin (min n m), if j.1 ≤ k.1 then b k else 0)) =
            (2 : ℂ) ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then b k else 0) := by
          intro b
          rw [Finset.prod_eq_single i_n]
          · simp [t, i_n]
          · intro j _ hji; simp [t, hji]
          · intro h; exact absurd (Finset.mem_univ i_n) h
        rw [hprod_t a, hprod_t a0] at h2
        have hnat : (2 : ℕ) ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then a k else 0) =
            (2 : ℕ) ^ (∑ k : Fin (min n m), if i.1 ≤ k.1 then a0 k else 0) := by
          exact_mod_cast h2
        exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat
      ext k
      by_cases hk : k.1 + 1 < min n m
      · let k' : Fin (min n m) := ⟨k.1 + 1, hk⟩
        have h1 := hsum_eq k
        have h2 := hsum_eq k'
        have hsplit : ∀ b : Fin (min n m) →₀ ℕ,
            (∑ j : Fin (min n m), if k.1 ≤ j.1 then b j else 0) =
              b k + ∑ j : Fin (min n m), if k'.1 ≤ j.1 then b j else 0 := by
          intro b
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [le_refl, ↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun j : Fin (min n m) => if k'.1 ≤ j.1 then b j else 0)
            (Finset.mem_univ k)]
          have hnot : ¬ k'.1 ≤ k.1 := by dsimp [k']; omega
          rw [if_neg hnot, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          have hiff : k.1 ≤ j.1 ↔ k'.1 ≤ j.1 := by
            have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            dsimp [k']; omega
          simp [hiff]
        rw [hsplit a, hsplit a0, h2] at h1
        omega
      · have h1 := hsum_eq k
        have hsingle : ∀ b : Fin (min n m) →₀ ℕ,
            (∑ j : Fin (min n m), if k.1 ≤ j.1 then b j else 0) = b k := by
          intro b
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have hnot : ¬ k.1 ≤ j.1 := by
              have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
              omega
            rw [if_neg hnot]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hsingle a, hsingle a0] at h1
        exact h1
    refine ⟨Q.coeff a0, MvPolynomial.mem_support_iff.mp ha0_supp, a0, ?_⟩
    have hQ_eq : Q = MvPolynomial.monomial a0 (Q.coeff a0) := by
      conv_lhs => rw [Q.as_sum]
      rw [Finset.sum_eq_single a0]
      · intro b hb hne; exact absurd (hsupp_eq b hb) hne
      · intro h; exact absurd ha0_supp h
    conv_lhs => rw [← hQP, hQ_eq]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    simp only [MvPolynomial.algebraMap_eq]
    congr 1
    exact Finset.prod_subset (Finset.subset_univ a0.support) fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  · rintro ⟨c, hc, a, rfl⟩
    refine ⟨?_, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    · apply mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc)
      exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (leadingMinor_ne_zero k)
    · rw [map_mul, show actTrans n m b₁ b₂ (MvPolynomial.C c) = MvPolynomial.C c by simp [actTrans],
        map_prod]
      have hterm : ∀ k : Fin (min n m),
          actTrans n m b₁ b₂ (leadingMinor n m k ^ a k) =
          (((∏ i : Fin (k.1 + 1),
              (b₁ : Mat n n) (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
                (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)) *
            (∏ j : Fin (k.1 + 1),
              (b₂ : Mat m m) (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)
                (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j))) ^ a k) •
            (leadingMinor n m k ^ a k) := by
        intro k
        rw [map_pow, actTrans_leadingMinor b₁ b₂ hb₁ hb₂ k, smul_pow]
      simp_rw [hterm]
      rw [finset_prod_smul, mul_smul_comm]
      exact ⟨_, rfl⟩

private lemma borel_iff_torus_leadingMinor (n m : ℕ) (P : MatPoly n m) :
    IsBorelHighestWeightVector (actTrans n m) P ↔
      IsTorusWeightVector (actTrans n m) P := by
  constructor
  · intro hB
    obtain ⟨c, hc, a, rfl⟩ := (borel_iff_monomial_leadingMinor n m P).mp hB
    refine ⟨hB.1, borel_implies_unipotentInvariant hB,
      fun i => ∑ k : Fin (min n m), if i.1 ≤ k.1 then (a k : ℤ) else 0,
      fun j => ∑ k : Fin (min n m), if j.1 ≤ k.1 then (a k : ℤ) else 0, fun t s => ?_⟩
    rw [map_mul, show actTrans n m (diagGL t) (diagGL s) (MvPolynomial.C c) = MvPolynomial.C c by simp [actTrans],
      actTrans_diagGL_monomial, mul_smul_comm]
  · rintro ⟨hP_ne, hUI, w₁, w₂, hT⟩
    refine ⟨hP_ne, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    -- Decompose `b₁ = diagGL t * u₁`, `b₂ = diagGL s * u₂` with `u₁, u₂` upper unitriangular!
    have hdiag_ne : ∀ {k : ℕ} (b : GLn k), IsUpperTriangular (b : Mat k k) →
        ∀ i : Fin k, (b : Mat k k) i i ≠ 0 := by
      intro k b hb i hi
      have hdet : (b : Mat k k).det = 0 := by
        rw [det_of_isUpperTriangular hb]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      have hu : IsUnit (b : Mat k k).det := (Matrix.isUnit_iff_isUnit_det _).mp b.isUnit
      rw [hdet] at hu
      exact not_isUnit_zero hu
    let t : Fin n → ℂˣ := fun i => Units.mk0 ((b₁ : Mat n n) i i) (hdiag_ne b₁ hb₁ i)
    let s : Fin m → ℂˣ := fun j => Units.mk0 ((b₂ : Mat m m) j j) (hdiag_ne b₂ hb₂ j)
    let u₁ : GLn n := (diagGL t)⁻¹ * b₁
    let u₂ : GLn m := (diagGL s)⁻¹ * b₂
    have hu₁ : IsUpperUnitriangular (u₁ : Mat n n) := by
      have hinv : ((diagGL t)⁻¹ : GLn n) = diagGL (fun i => (t i)⁻¹) := by
        have h1 : (diagGL t : GLn n) * diagGL (fun i => (t i)⁻¹) = 1 :=
          Units.ext (by simp [diagGL, Matrix.diagonal_mul_diagonal])
        exact inv_eq_of_mul_eq_one_right h1
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · change ((((diagGL t)⁻¹ : GLn n) : Mat n n) * (b₁ : Mat n n)) i j = 0
        rw [hinv]
        simp [diagGL, Matrix.diagonal_mul, hb₁ i j hji]
      · change ((((diagGL t)⁻¹ : GLn n) : Mat n n) * (b₁ : Mat n n)) i i = 1
        rw [hinv]
        simp [diagGL, Matrix.diagonal_mul, t, inv_mul_cancel₀ (hdiag_ne b₁ hb₁ i)]
    have hu₂ : IsUpperUnitriangular (u₂ : Mat m m) := by
      have hinv : ((diagGL s)⁻¹ : GLn m) = diagGL (fun j => (s j)⁻¹) := by
        have h1 : (diagGL s : GLn m) * diagGL (fun j => (s j)⁻¹) = 1 :=
          Units.ext (by simp [diagGL, Matrix.diagonal_mul_diagonal])
        exact inv_eq_of_mul_eq_one_right h1
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · change ((((diagGL s)⁻¹ : GLn m) : Mat m m) * (b₂ : Mat m m)) i j = 0
        rw [hinv]
        simp [diagGL, Matrix.diagonal_mul, hb₂ i j hji]
      · change ((((diagGL s)⁻¹ : GLn m) : Mat m m) * (b₂ : Mat m m)) i i = 1
        rw [hinv]
        simp [diagGL, Matrix.diagonal_mul, s, inv_mul_cancel₀ (hdiag_ne b₂ hb₂ i)]
    have hb₁_eq : b₁ = diagGL t * u₁ := by simp [u₁]
    have hb₂_eq : b₂ = diagGL s * u₂ := by simp [u₂]
    rw [hb₁_eq, hb₂_eq, actTrans_mul, hUI u₁ u₂ hu₁ hu₂, hT t s]
    exact ⟨_, rfl⟩

-- Now transfer everything from `actTrans` / `leadingMinor` to `actConj` / `bottomLeftMinor`
-- via the row-reversal automorphism `revRow : MatPoly n m ≃ₐ[ℂ] MatPoly n m`!

private noncomputable def revRow (n m : ℕ) : MatPoly n m ≃ₐ[ℂ] MatPoly n m :=
  MvPolynomial.renameEquiv ℂ (Equiv.prodCongr (Fin.revPerm (n := n)) (Equiv.refl (Fin m)))

private lemma evalMat_revRow {n m : ℕ} (X : Mat n m) (P : MatPoly n m) :
    evalMat X (revRow n m P) = evalMat (Matrix.of fun i j => X (Fin.rev i) j) P := by
  have hhom : (evalMat X).comp (revRow n m).toAlgHom =
      evalMat (Matrix.of fun i j => X (Fin.rev i) j) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp [evalMat, revRow]
  exact AlgHom.congr_fun hhom P

private noncomputable def conjInv {n : ℕ} (g : GLn n) : GLn n :=
  let J : GLn n :=
    ⟨Matrix.of fun i j => if i = Fin.rev j then 1 else 0,
     Matrix.of fun i j => if i = Fin.rev j then 1 else 0,
     by
       ext i j
       simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
       rw [Finset.sum_eq_single (Fin.rev i)]
       · by_cases hij : i = j
         · subst hij; simp
         · have hne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_injective h)
           simp [hij, hne]
       · intro k _ hki
         have : i ≠ Fin.rev k := fun h => hki (by rw [h, Fin.rev_rev])
         simp [this]
       · intro h; exact absurd (Finset.mem_univ _) h,
     by
       ext i j
       simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
       rw [Finset.sum_eq_single (Fin.rev i)]
       · by_cases hij : i = j
         · subst hij; simp
         · have hne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_injective h)
           simp [hij, hne]
       · intro k _ hki
         have : i ≠ Fin.rev k := fun h => hki (by rw [h, Fin.rev_rev])
         simp [this]
       · intro h; exact absurd (Finset.mem_univ _) h⟩
  let gInvT : GLn n :=
    ⟨((g⁻¹ : GLn n) : Mat n n)ᵀ, (g : Mat n n)ᵀ,
     by
       rw [← Matrix.transpose_mul]
       have h : ((g : Mat n n) * ((g⁻¹ : GLn n) : Mat n n)) = 1 := by exact_mod_cast g.mul_inv
       rw [h, Matrix.transpose_one],
     by
       rw [← Matrix.transpose_mul]
       have h : (((g⁻¹ : GLn n) : Mat n n) * (g : Mat n n)) = 1 := by exact_mod_cast g.inv_mul
       rw [h, Matrix.transpose_one]⟩
  J * gInvT * J

private lemma conjInv_apply {n : ℕ} (g : GLn n) (i j : Fin n) :
    (conjInv g : Mat n n) i j = ((g⁻¹ : GLn n) : Mat n n) (Fin.rev j) (Fin.rev i) := by
  change (((Matrix.of fun a b : Fin n => if a = Fin.rev b then (1 : ℂ) else 0) *
    ((g⁻¹ : GLn n) : Mat n n)ᵀ) *
    (Matrix.of fun a b : Fin n => if a = Fin.rev b then (1 : ℂ) else 0)) i j = _
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · rw [Finset.sum_eq_single (Fin.rev i)]
    · simp
    · intro k _ hki
      have : i ≠ Fin.rev k := fun h => hki (by rw [h, Fin.rev_rev])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hkj
    simp [hkj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma conjInv_involutive {n : ℕ} (g : GLn n) : conjInv (conjInv g) = g := by
  have hmul1 : (Matrix.of fun a b => (g : Mat n n) (Fin.rev b) (Fin.rev a)) * (conjInv g : Mat n n) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, conjInv_apply]
    have hmul : (∑ k : Fin n, (g : Mat n n) (Fin.rev k) (Fin.rev a) *
        ((g⁻¹ : GLn n) : Mat n n) (Fin.rev b) (Fin.rev k)) =
        (((g⁻¹ : GLn n) : Mat n n) * (g : Mat n n)) (Fin.rev b) (Fin.rev a) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp (Fin.revPerm (n := n))]
      refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    rw [hmul]
    have h1 : (((g⁻¹ : GLn n) : Mat n n) * (g : Mat n n)) = 1 := by exact_mod_cast g.inv_mul
    rw [h1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Fin.rev b ≠ Fin.rev a := fun h => hab (Fin.rev_injective h).symm
      simp [hab, hne]
  have hmul2 : (conjInv g : Mat n n) * (Matrix.of fun a b => (g : Mat n n) (Fin.rev b) (Fin.rev a)) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, conjInv_apply]
    have hmul : (∑ k : Fin n, ((g⁻¹ : GLn n) : Mat n n) (Fin.rev k) (Fin.rev a) *
        (g : Mat n n) (Fin.rev b) (Fin.rev k)) =
        ((g : Mat n n) * ((g⁻¹ : GLn n) : Mat n n)) (Fin.rev b) (Fin.rev a) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp (Fin.revPerm (n := n))]
      refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    rw [hmul]
    have h1 : ((g : Mat n n) * ((g⁻¹ : GLn n) : Mat n n)) = 1 := by exact_mod_cast g.mul_inv
    rw [h1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Fin.rev b ≠ Fin.rev a := fun h => hab (Fin.rev_injective h).symm
      simp [hab, hne]
  let u : GLn n := ⟨Matrix.of fun a b => (g : Mat n n) (Fin.rev b) (Fin.rev a),
    (conjInv g : Mat n n), hmul1, hmul2⟩
  have hinv_eq : ((conjInv g)⁻¹ : GLn n) = u :=
    inv_eq_of_mul_eq_one_right (Units.ext hmul2)
  apply Units.ext
  ext i j
  rw [conjInv_apply, hinv_eq]
  simp [u]

private lemma conjInv_upperTriangular {n : ℕ} (g : GLn n)
    (hg : IsUpperTriangular (g : Mat n n)) :
    IsUpperTriangular (conjInv g : Mat n n) := by
  intro i j hji
  rw [conjInv_apply]
  have hrev : Fin.rev i < Fin.rev j := Fin.rev_lt_rev.mpr hji
  exact upperTriangular_inv g hg (Fin.rev j) (Fin.rev i) hrev

private lemma conjInv_upperUnitriangular {n : ℕ} (g : GLn n)
    (hg : IsUpperUnitriangular (g : Mat n n)) :
    IsUpperUnitriangular (conjInv g : Mat n n) := by
  refine ⟨conjInv_upperTriangular g hg.1, fun i => ?_⟩
  rw [conjInv_apply]
  exact (upperUnitriangular_inv g hg).2 (Fin.rev i)

private lemma conjInv_diagGL {n : ℕ} (t : Fin n → ℂˣ) :
    conjInv (diagGL t) = diagGL (fun i => (t (Fin.rev i))⁻¹) := by
  have hinv : ((diagGL t)⁻¹ : GLn n) = diagGL (fun i => (t i)⁻¹) := by
    have h1 : diagGL t * diagGL (fun i => (t i)⁻¹) = 1 :=
      Units.ext (by simp [diagGL, Matrix.diagonal_mul_diagonal])
    exact inv_eq_of_mul_eq_one_right h1
  apply Units.ext
  ext i j
  rw [conjInv_apply, hinv]
  by_cases hij : i = j
  · subst hij; simp [diagGL]
  · have hne : Fin.rev j ≠ Fin.rev i := fun h => hij (Fin.rev_injective h).symm
    simp [diagGL, hij, hne]

private lemma revRow_actConj {n m : ℕ} (g : GLn n) (h : GLn m) (P : MatPoly n m) :
    revRow n m (actConj n m g h P) = actTrans n m (conjInv g) h (revRow n m P) := by
  apply evalMat_injective
  intro X
  rw [evalMat_revRow, evalMat_actConj, evalMat_actTrans, evalMat_revRow]
  have hmat : (((g⁻¹ : GLn n) : Mat n n) * (Matrix.of fun i j => X (Fin.rev i) j) * (h : Mat m m)) =
      Matrix.of fun i j => ((conjInv g : Mat n n)ᵀ * X * (h : Mat m m)) (Fin.rev i) j := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, conjInv_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    refine Finset.sum_congr rfl fun a _ => by simp
  rw [hmat]

private lemma revRow_bottomLeftMinor (n m : ℕ) (k : Fin (min n m)) :
    revRow n m (bottomLeftMinor n m k) =
      ((Equiv.Perm.sign (Fin.revPerm (n := k.1 + 1)) : ℤ) : ℂ) • leadingMinor n m k := by
  apply evalMat_injective
  intro X
  rw [evalMat_revRow, map_smul, smul_eq_mul, evalMat_leadingMinor]
  unfold bottomLeftMinor
  change (evalMat (Matrix.of fun a b => X (Fin.rev a) b)).toRingHom _ = _
  rw [RingHom.map_det]
  have hmat : ((evalMat (Matrix.of fun a b => X (Fin.rev a) b)).toRingHom.mapMatrix
      (Matrix.of fun i j : Fin (k.1 + 1) =>
        MvPolynomial.X (⟨n - (k.1 + 1) + i.1, by
          have hk : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
          omega⟩, Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j))) =
      Matrix.submatrix (Matrix.of fun i j : Fin (k.1 + 1) =>
        X (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
          (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j))
        (Fin.revPerm (n := k.1 + 1)) id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, evalMat, MvPolynomial.aeval_X, Matrix.of_apply,
      Matrix.submatrix_apply, id_eq]
    congr 1
    apply Fin.ext
    have hk : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
    simp only [Fin.val_rev, Fin.val_castLE, Fin.revPerm_apply]
    omega
  rw [hmat, Matrix.det_permute]

private lemma actConj_all (n m : ℕ) :
    (∀ P : MatPoly n m,
      (IsBorelHighestWeightVector (actConj n m) P ↔
        IsTorusWeightVector (actConj n m) P) ∧
      (IsBorelHighestWeightVector (actConj n m) P ↔
        ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
          P = MvPolynomial.C c * ∏ k : Fin (min n m), bottomLeftMinor n m k ^ a k) ∧
      (IsUnipotentInvariant (actConj n m) P ↔
        P ∈ Algebra.adjoin ℂ (Set.range (bottomLeftMinor n m)))) ∧
    AlgebraicIndependent ℂ (bottomLeftMinor n m) := by
  let e := revRow n m
  let ε : Fin (min n m) → ℂ := fun k => ((Equiv.Perm.sign (Fin.revPerm (n := k.1 + 1)) : ℤ) : ℂ)
  have hε_ne : ∀ k, ε k ≠ 0 := fun k => by
    have h := Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k.1 + 1)))
    rcases h with h | h <;> simp [ε, h]
  have he_bl : ∀ k, e (bottomLeftMinor n m k) = ε k • leadingMinor n m k :=
    fun k => revRow_bottomLeftMinor n m k
  have hUI_iff : ∀ P, IsUnipotentInvariant (actConj n m) P ↔
      IsUnipotentInvariant (actTrans n m) (e P) := by
    intro P
    constructor
    · intro h u₁ u₂ hu₁ hu₂
      have h1 := h (conjInv u₁) u₂ (conjInv_upperUnitriangular u₁ hu₁) hu₂
      have h2 := congrArg e h1
      rw [revRow_actConj, conjInv_involutive] at h2
      exact h2
    · intro h u₁ u₂ hu₁ hu₂
      apply e.injective
      rw [revRow_actConj]
      exact h (conjInv u₁) u₂ (conjInv_upperUnitriangular u₁ hu₁) hu₂
  have hB_iff : ∀ P, IsBorelHighestWeightVector (actConj n m) P ↔
      IsBorelHighestWeightVector (actTrans n m) (e P) := by
    intro P
    constructor
    · rintro ⟨hP, h⟩
      refine ⟨fun h0 => hP (e.injective (by rw [h0, map_zero])), fun b₁ b₂ hb₁ hb₂ => ?_⟩
      obtain ⟨c, hc⟩ := h (conjInv b₁) b₂ (conjInv_upperTriangular b₁ hb₁) hb₂
      refine ⟨c, ?_⟩
      have h2 := congrArg e hc
      rw [revRow_actConj, conjInv_involutive, map_smul] at h2
      exact h2
    · rintro ⟨heP, h⟩
      refine ⟨fun h0 => heP (by rw [h0, map_zero]), fun b₁ b₂ hb₁ hb₂ => ?_⟩
      obtain ⟨c, hc⟩ := h (conjInv b₁) b₂ (conjInv_upperTriangular b₁ hb₁) hb₂
      refine ⟨c, ?_⟩
      apply e.injective
      rw [revRow_actConj, map_smul]
      exact hc
  have hT_iff : ∀ P, IsTorusWeightVector (actConj n m) P ↔
      IsTorusWeightVector (actTrans n m) (e P) := by
    intro P
    constructor
    · rintro ⟨hP, hUI, w₁, w₂, hT⟩
      refine ⟨fun h0 => hP (e.injective (by rw [h0, map_zero])), (hUI_iff P).mp hUI,
        fun i => -(w₁ (Fin.rev i)), w₂, fun t s => ?_⟩
      have h1 := hT (fun i => (t (Fin.rev i))⁻¹) s
      have h2 := congrArg e h1
      rw [revRow_actConj, conjInv_diagGL, map_smul] at h2
      have hrev_t : (fun i : Fin n => ((t (Fin.rev (Fin.rev i)))⁻¹)⁻¹) = t := by
        funext i; simp
      rw [hrev_t] at h2
      rw [h2]
      congr 2
      rw [← Equiv.prod_comp (Fin.revPerm (n := n))]
      refine Finset.prod_congr rfl fun i _ => by simp [zpow_neg]
    · rintro ⟨heP, hUI, w₁, w₂, hT⟩
      refine ⟨fun h0 => heP (by rw [h0, map_zero]), (hUI_iff P).mpr hUI,
        fun i => -(w₁ (Fin.rev i)), w₂, fun t s => ?_⟩
      apply e.injective
      rw [revRow_actConj, conjInv_diagGL, map_smul]
      rw [hT (fun i => (t (Fin.rev i))⁻¹) s]
      congr 2
      rw [← Equiv.prod_comp (Fin.revPerm (n := n))]
      refine Finset.prod_congr rfl fun i _ => by simp [zpow_neg]
  have hadj_iff : ∀ P, P ∈ Algebra.adjoin ℂ (Set.range (bottomLeftMinor n m)) ↔
      e P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) := by
    intro P
    constructor
    · intro hmem
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨k, rfl⟩
        rw [he_bl k]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range.mpr ⟨k, rfl⟩)) _
      · intro c; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    · intro hmem
      have hpre : e.symm (e P) ∈ Algebra.adjoin ℂ (Set.range (bottomLeftMinor n m)) := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨k, rfl⟩
          have h1 : e.symm (leadingMinor n m k) = (ε k)⁻¹ • bottomLeftMinor n m k := by
            apply e.injective
            rw [e.apply_symm_apply, map_smul, he_bl, smul_smul, inv_mul_cancel₀ (hε_ne k), one_smul]
          rw [h1]
          exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range.mpr ⟨k, rfl⟩)) _
        · intro c; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ _
        · intro x y _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
        · intro x y _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
      simpa using hpre
  constructor
  · intro P
    refine ⟨?_, ?_, ?_⟩
    · rw [hB_iff, hT_iff]; exact borel_iff_torus_leadingMinor n m (e P)
    · rw [hB_iff, borel_iff_monomial_leadingMinor]
      constructor
      · rintro ⟨c, hc, a, hEq⟩
        let d : ℂ := c * (∏ k : Fin (min n m), ε k ^ a k)⁻¹
        have hd : d ≠ 0 :=
          mul_ne_zero hc (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hε_ne k)))
        refine ⟨d, hd, a, ?_⟩
        apply e.injective
        rw [hEq, map_mul, show e (MvPolynomial.C d) = MvPolynomial.C d by simp [e, revRow], map_prod]
        simp_rw [map_pow, he_bl, smul_pow]
        rw [finset_prod_smul, mul_smul_comm, MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul,
          MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
        congr 1
        dsimp [d]
        rw [mul_comm (∏ k, ε k ^ a k), mul_assoc,
          inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hε_ne k)), mul_one]
      · rintro ⟨c, hc, a, rfl⟩
        let d : ℂ := c * ∏ k : Fin (min n m), ε k ^ a k
        have hd : d ≠ 0 :=
          mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hε_ne k))
        refine ⟨d, hd, a, ?_⟩
        rw [map_mul, show e (MvPolynomial.C c) = MvPolynomial.C c by simp [e, revRow], map_prod]
        simp_rw [map_pow, he_bl, smul_pow]
        rw [finset_prod_smul, mul_smul_comm, MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul,
          MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
        congr 1
        dsimp [d]; ring
    · rw [hUI_iff, hadj_iff]; exact unipotentInvariant_iff_adjoin_leadingMinor n m (e P)
  · rw [algebraicIndependent_iff]
    intro Q hQ
    let scaleHom : MvPolynomial (Fin (min n m)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (min n m)) ℂ :=
      { toFun := MvPolynomial.aeval fun k => ε k • MvPolynomial.X k
        invFun := MvPolynomial.aeval fun k => (ε k)⁻¹ • MvPolynomial.X k
        left_inv := fun p => by
          have hcomp : (MvPolynomial.aeval fun k => (ε k)⁻¹ • MvPolynomial.X k).comp
              (MvPolynomial.aeval fun k => ε k • MvPolynomial.X k) = AlgHom.id ℂ _ := by
            apply MvPolynomial.algHom_ext
            intro k; simp [smul_smul, mul_inv_cancel₀ (hε_ne k)]
          exact AlgHom.congr_fun hcomp p
        right_inv := fun p => by
          have hcomp : (MvPolynomial.aeval fun k => ε k • MvPolynomial.X k).comp
              (MvPolynomial.aeval fun k => (ε k)⁻¹ • MvPolynomial.X k) = AlgHom.id ℂ _ := by
            apply MvPolynomial.algHom_ext
            intro k; simp [smul_smul, inv_mul_cancel₀ (hε_ne k)]
          exact AlgHom.congr_fun hcomp p
        map_mul' := map_mul _
        map_add' := map_add _
        commutes' := fun c => by simp }
    have hcomp : (MvPolynomial.aeval (leadingMinor n m)).comp scaleHom.toAlgHom =
        e.toAlgHom.comp (MvPolynomial.aeval (bottomLeftMinor n m)) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [scaleHom, he_bl]
    have h0 : MvPolynomial.aeval (leadingMinor n m) (scaleHom Q) = 0 := by
      have := AlgHom.congr_fun hcomp Q
      simp only [AlgHom.comp_apply, hQ, map_zero] at this
      exact this
    have hsq0 : scaleHom Q = 0 := (algebraicIndependent_iff.mp (algIndep_leadingMinor n m)) _ h0
    exact scaleHom.injective (by rw [hsq0, map_zero])

end MO377532

theorem OMA.solution : type_of% @OMA.S_mo_377532.main := by
  intro n m
  have hconj := MO377532.actConj_all n m
  refine ⟨fun P => ⟨MO377532.borel_iff_torus_leadingMinor n m P,
      MO377532.borel_iff_monomial_leadingMinor n m P,
      MO377532.unipotentInvariant_iff_adjoin_leadingMinor n m P⟩,
    hconj.1, MO377532.algIndep_leadingMinor n m, hconj.2⟩

