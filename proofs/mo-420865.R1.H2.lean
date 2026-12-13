import OMAReductions.R_mo_420865_R1

-- Step mo-420865.R1.H2: hypothesis H2 of reduction mo-420865.R1
-- Credit: @longvvy

namespace OMA.P_mo_420865_R1_H2

open OMA.R_mo_420865_R1 MvPolynomial Finset

/-! ### Module 1: Vandermonde determinant, antisymmetry, and beta-set Murnaghan–Nakayama -/

/-- The Vandermonde polynomial `∏_{i < j} (X i - X j)` in `n` variables. -/
noncomputable def Δ (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)

/-- The `k`-th power sum symmetric polynomial `∑_i X_i^k`. -/
noncomputable def psum (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k

/-- Symmetric polynomial predicate. -/
def IsSymm {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ P = P

lemma isSymm_one (n : ℕ) : IsSymm (1 : MvPolynomial (Fin n) ℤ) := by
  intro σ; simp

lemma isSymm_mul {n : ℕ} {P Q : MvPolynomial (Fin n) ℤ} (hP : IsSymm P) (hQ : IsSymm Q) :
    IsSymm (P * Q) := by
  intro σ; rw [map_mul, hP σ, hQ σ]

lemma isSymm_psum (n k : ℕ) : IsSymm (psum n k) := by
  intro σ
  unfold psum
  rw [map_sum]
  simpa only [map_pow, rename_X] using
    Fintype.sum_equiv σ (fun i => (X (σ i) : MvPolynomial (Fin n) ℤ) ^ k)
      (fun i => (X i : MvPolynomial (Fin n) ℤ) ^ k) (fun _ => rfl)

lemma isSymm_multiset_prod {n : ℕ} (s : Multiset (MvPolynomial (Fin n) ℤ))
    (hs : ∀ P ∈ s, IsSymm P) : IsSymm s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using isSymm_one n
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact isSymm_mul (hs a (Multiset.mem_cons_self _ _))
      (ih (fun P hP => hs P (Multiset.mem_cons_of_mem hP)))

lemma isSymm_psum_prod (n : ℕ) (ms : Multiset ℕ) :
    IsSymm (ms.map (psum n)).prod :=
  isSymm_multiset_prod _ (by
    intro P hP
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hP
    exact isSymm_psum n k)

/-- Cyclic shift moving position `r` right by `h` steps (`r ↦ r+1 ↦ ... ↦ r+h ↦ r`). -/
def cycleShift {n : ℕ} (r h : ℕ) (hrh : r + h < n) : Equiv.Perm (Fin n) :=
  match h with
  | 0 => 1
  | h' + 1 =>
    cycleShift r h' (by omega) *
      Equiv.swap ⟨r + h', by omega⟩ ⟨r + h' + 1, by omega⟩

lemma sign_cycleShift {n : ℕ} (r h : ℕ) (hrh : r + h < n) :
    (Equiv.Perm.sign (cycleShift r h hrh) : ℤ) = (-1 : ℤ) ^ h := by
  induction h with
  | zero => simp [cycleShift]
  | succ h ih =>
    rw [cycleShift, map_mul, Units.val_mul, ih (by omega), Equiv.Perm.sign_swap]
    · simp [pow_succ]
    · intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega

lemma cycleShift_apply {n : ℕ} (r h : ℕ) (hrh : r + h < n) (i : Fin n) :
    (cycleShift r h hrh i).val =
      if i.val < r then i.val
      else if i.val < r + h then i.val + 1
      else if i.val = r + h then r
      else i.val := by
  induction h generalizing i with
  | zero =>
    simp only [cycleShift, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | succ h ih =>
    rw [cycleShift, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases h1 : i.val = r + h
    · have hi : i = ⟨r + h, by omega⟩ := Fin.ext h1
      rw [hi, Equiv.swap_apply_left]
      dsimp
      split_ifs <;> omega
    · by_cases h2 : i.val = r + h + 1
      · have hi : i = ⟨r + h + 1, by omega⟩ := Fin.ext h2
        rw [hi, Equiv.swap_apply_right]
        dsimp
        split_ifs <;> omega
      · have hi1 : i ≠ ⟨r + h, by omega⟩ := fun e => h1 (congrArg Fin.val e)
        have hi2 : i ≠ ⟨r + h + 1, by omega⟩ := fun e => h2 (congrArg Fin.val e)
        rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        split_ifs <;> omega

/-- Lift a permutation on `Fin n` to `Fin (n + 1)` fixing `0`. -/
def liftSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j => (τ j).succ)
  invFun := Fin.cases 0 (fun j => (τ⁻¹ j).succ)
  left_inv := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] lemma liftSucc_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) : liftSucc τ 0 = 0 := rfl
@[simp] lemma liftSucc_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftSucc τ j.succ = (τ j).succ := rfl

lemma liftSucc_one (n : ℕ) : liftSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma liftSucc_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    liftSucc (τ₁ * τ₂) = liftSucc τ₁ * liftSucc τ₂ := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma liftSucc_swap {n : ℕ} (x y : Fin n) :
    liftSucc (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
  · simp only [liftSucc_succ]
    by_cases h1 : j = x
    · subst h1; simp
    · by_cases h2 : j = y
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h1)
              (Fin.succ_injective _ |>.ne h2)]

lemma sign_liftSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftSucc τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => rw [liftSucc_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [liftSucc_mul, liftSucc_swap, map_mul, map_mul, ih,
        Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy)]

lemma sign_revPerm (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (Fin.revPerm (n := 0)) 1]
    simp
  | succ n ih =>
    have hdecomp : Fin.revPerm (n := n + 1) =
        liftSucc (Fin.revPerm (n := n)) * cycleShift 0 n (by omega) := by
      ext i
      rw [Equiv.Perm.mul_apply]
      have hc := cycleShift_apply (n := n + 1) 0 n (by omega) i
      by_cases hi : i.val = n
      · have hci : cycleShift 0 n (by omega) i = 0 := Fin.ext (by rw [hc]; simp [hi])
        rw [hci, liftSucc_zero]
        simp [Fin.revPerm, Fin.rev, hi]
      · have hlt : i.val < n := by omega
        have hci : cycleShift 0 n (by omega) i = Fin.succ ⟨i.val, hlt⟩ := Fin.ext (by
          rw [hc]; simp only [Fin.val_succ]; split_ifs <;> omega)
        rw [hci, liftSucc_succ]
        simp [Fin.revPerm, Fin.rev]
        omega
    rw [hdecomp, map_mul, Units.val_mul, sign_liftSucc, ih, sign_cycleShift, ← pow_add]
    congr 1
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- The Vandermonde polynomial equals the determinant of `(X_i ^ (n - 1 - j))`. -/
lemma Δ_eq_det (n : ℕ) :
    Δ n = (Matrix.of (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.1))).det := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    Matrix.of (fun i j => (X i) ^ (n - 1 - j.1))
  let V : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    Matrix.vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))
  have hM : M = V.submatrix id Fin.revPerm := by
    ext i j
    simp only [M, V, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
      Fin.revPerm_apply, Fin.val_rev]
    rw [show n - (j.1 + 1) = n - 1 - j.1 by omega]
  change Δ n = M.det
  rw [hM, Matrix.det_permute' Fin.revPerm V, Matrix.det_vandermonde]
  have hcard : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
    simp only [Fin.card_Ioi]
    have hsum : ∑ i : Fin n, (n - 1 - i.1) = ∑ k ∈ Finset.range n, k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm, Fin.rev]; omega)
    rw [hsum, Finset.sum_range_id]
  have hneg : Δ n = (-1 : MvPolynomial (Fin n) ℤ) ^ (n * (n - 1) / 2) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) := by
    unfold Δ
    have hfilt : ∀ i : Fin n, Finset.univ.filter (i < ·) = Finset.Ioi i := fun i => by
      ext j; simp
    simp_rw [hfilt]
    have hstep : ∀ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) ℤ) - X j) =
        (-1 : MvPolynomial (Fin n) ℤ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (X j - X i) := by
      intro i
      rw [← Finset.prod_neg]
      apply Finset.prod_congr rfl
      intro j _
      ring
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard]
  rw [hneg]
  have hs : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : MvPolynomial (Fin n) ℤ) =
      (-1 : MvPolynomial (Fin n) ℤ) ^ (n * (n - 1) / 2) := by
    rw [sign_revPerm]; push_cast; rfl
  rw [hs]

lemma Δ_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename σ (Δ n) = (Equiv.Perm.sign σ : ℤ) • Δ n := by
  rw [Δ_eq_det]
  change (rename σ).toRingHom (Matrix.det _) = _
  rw [RingHom.map_det]
  have hmat : (rename σ).toRingHom.mapMatrix
      (Matrix.of (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.1))) =
      (Matrix.of (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.1))).submatrix σ id := by
    ext i j
    simp
  rw [hmat, Matrix.det_permute, zsmul_eq_mul]

/-- Converting a tuple `w : Fin n → ℕ` to a `Finsupp`. -/
noncomputable def toFinsupp {n : ℕ} (w : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm w

@[simp]
lemma toFinsupp_apply {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : toFinsupp w i = w i := rfl

lemma coeff_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ)
    (Q : MvPolynomial (Fin n) ℤ) :
    coeff (toFinsupp w) (rename σ Q) = coeff (toFinsupp (w ∘ σ)) Q := by
  have h : Finsupp.mapDomain σ (toFinsupp (w ∘ σ)) = toFinsupp w := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp [toFinsupp]
  rw [← h, coeff_rename_mapDomain σ σ.injective]

lemma coeff_Δ_mul_perm {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P)
    (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ) :
    coeff (toFinsupp (w ∘ σ)) (Δ n * P) =
      (Equiv.Perm.sign σ : ℤ) * coeff (toFinsupp w) (Δ n * P) := by
  rw [← coeff_rename_perm σ w (Δ n * P), map_mul, Δ_rename, hP σ,
      smul_mul_assoc, coeff_smul, smul_eq_mul]

lemma coeff_Δ_mul_eq_zero_of_eq {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P)
    {w : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (hw : w i = w j) :
    coeff (toFinsupp w) (Δ n * P) = 0 := by
  have hcomp : w ∘ Equiv.swap i j = w := by
    funext k
    by_cases hk1 : k = i
    · subst hk1; simp [hw]
    · by_cases hk2 : k = j
      · subst hk2; simp [hw]
      · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have h := coeff_Δ_mul_perm hP (Equiv.swap i j) w
  rw [hcomp, Equiv.Perm.sign_swap hij] at h
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
  omega

lemma coeff_Δ_strictAnti {n : ℕ} {w : Fin n → ℕ} (hw : StrictAnti w) :
    coeff (toFinsupp w) (Δ n) = if w = (fun i : Fin n => n - 1 - i.1) then 1 else 0 := by
  rw [Δ_eq_det, Matrix.det_apply, coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      coeff (toFinsupp w) (Equiv.Perm.sign σ • ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.1)) =
        if w = (fun i : Fin n => n - 1 - (σ⁻¹ i).1) then (Equiv.Perm.sign σ : ℤ) else 0 := by
    intro σ
    rw [coeff_smul, Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.1) =
        monomial (toFinsupp (fun i : Fin n => n - 1 - (σ⁻¹ i).1)) (1 : ℤ) := by
      have hreidx : ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.1) =
          ∏ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (σ⁻¹ j).1) :=
        Fintype.prod_equiv σ _ _ (fun i => by simp)
      rw [hreidx, monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp [toFinsupp]
      · intro i; simp
    rw [hprod, coeff_monomial]
    have heq : (toFinsupp (fun i : Fin n => n - 1 - (σ⁻¹ i).1) = toFinsupp w) ↔
        (w = fun i : Fin n => n - 1 - (σ⁻¹ i).1) := by
      constructor
      · intro h; funext i; exact (congrArg (fun f => f i) h).symm
      · intro h; ext i; exact (congrFun h i).symm
    by_cases h1 : w = fun i : Fin n => n - 1 - (σ⁻¹ i).1
    · rw [if_pos (heq.mpr h1), if_pos h1, mul_one]; simp
    · rw [if_neg (mt heq.mp h1), if_neg h1, mul_zero]
  simp_rw [Matrix.of_apply, hterm]
  have huniq : ∀ σ : Equiv.Perm (Fin n), w = (fun i : Fin n => n - 1 - (σ⁻¹ i).1) → σ = 1 := by
    intro σ hσ
    have hstrict : StrictMono (⇑(σ⁻¹ : Equiv.Perm (Fin n))) := by
      intro i j hij
      have hlt : n - 1 - (σ⁻¹ j).1 < n - 1 - (σ⁻¹ i).1 := by
        have := hw hij
        rw [hσ] at this
        exact this
      have hi_lt : (σ⁻¹ i).1 < n := (σ⁻¹ i).2
      have hj_lt : (σ⁻¹ j).1 < n := (σ⁻¹ j).2
      show (σ⁻¹ i).1 < (σ⁻¹ j).1
      omega
    have hid : (σ⁻¹ : Equiv.Perm (Fin n)) = 1 := Equiv.ext (congrFun hstrict.eq_id)
    exact inv_eq_one.mp hid
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hne
    rw [if_neg (fun h => hne (huniq σ h))]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Strictly decreasing enumeration of a `Finset ℕ` of cardinality `n`. -/
noncomputable def descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) : Fin n → ℕ :=
  fun i => (S.sort (· ≥ ·)).get ⟨i.1, by rw [Finset.length_sort, hS]; exact i.2⟩

lemma descVec_strictAnti {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    StrictAnti (descVec S hS) := by
  intro i j hij
  have hpw := S.pairwise_sort (· ≥ ·)
  have hnodup := S.sort_nodup (· ≥ ·)
  have hge : descVec S hS i ≥ descVec S hS j :=
    List.pairwise_iff_get.mp hpw ⟨i.1, by rw [Finset.length_sort, hS]; exact i.2⟩
      ⟨j.1, by rw [Finset.length_sort, hS]; exact j.2⟩ hij
  have hne : descVec S hS i ≠ descVec S hS j := by
    intro heq
    have hidx := (List.nodup_iff_injective_get.mp hnodup) heq
    have hval := congrArg Fin.val hidx
    dsimp at hval
    exact hij.ne (Fin.ext hval)
  omega

lemma descVec_mem {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (i : Fin n) :
    descVec S hS i ∈ S := by
  rw [← Finset.mem_sort (r := (· ≥ ·))]
  exact List.get_mem _ _

lemma image_descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    Finset.univ.image (descVec S hS) = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact descVec_mem S hS i
  · rw [Finset.card_image_of_injective _ (descVec_strictAnti S hS).injective,
        Finset.card_univ, Fintype.card_fin, hS]

lemma descVec_unique {n : ℕ} {S : Finset ℕ} {hS : S.card = n} {w : Fin n → ℕ}
    (hw : StrictAnti w) (him : Finset.univ.image w = S) :
    w = descVec S hS := by
  have hperm : (List.ofFn w).Perm (S.sort (· ≥ ·)) := by
    have hnd1 : (List.ofFn w).Nodup := List.nodup_ofFn.mpr hw.injective
    have hnd2 : (S.sort (· ≥ ·)).Nodup := S.sort_nodup (· ≥ ·)
    apply (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr
    intro x
    rw [List.mem_ofFn, Finset.mem_sort, ← him, Finset.mem_image]
    simp
  have hpw1 : (List.ofFn w).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_ofFn]
    exact (hw hij).le
  have hpw2 : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := S.pairwise_sort (· ≥ ·)
  have heq : List.ofFn w = S.sort (· ≥ ·) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpw1 hpw2
  funext i
  have := congrArg (fun l : List ℕ => l[i.1]?) heq
  simp only [List.getElem?_ofFn, i.2, ↓reduceDIte] at this
  have hlen : i.1 < (S.sort (· ≥ ·)).length := by rw [Finset.length_sort, hS]; exact i.2
  rw [List.getElem?_eq_getElem hlen] at this
  exact Option.some.inj this

/-- Beta-set coefficient `[x^{descVec S}] (Δ_n * P)`, returning `0` if `S.card ≠ n`. -/
noncomputable def betaCoeff (n : ℕ) (S : Finset ℕ) (P : MvPolynomial (Fin n) ℤ) : ℤ :=
  if hS : S.card = n then coeff (toFinsupp (descVec S hS)) (Δ n * P) else 0

lemma betaCoeff_eq {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (P : MvPolynomial (Fin n) ℤ) :
    betaCoeff n S P = coeff (toFinsupp (descVec S hS)) (Δ n * P) := by
  simp [betaCoeff, hS]

lemma betaCoeff_one {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    betaCoeff n S 1 = if S = Finset.range n then 1 else 0 := by
  rw [betaCoeff_eq S hS, mul_one, coeff_Δ_strictAnti (descVec_strictAnti S hS)]
  have hiff : descVec S hS = (fun i : Fin n => n - 1 - i.1) ↔ S = Finset.range n := by
    constructor
    · intro h
      rw [← image_descVec S hS, h]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; omega
      · intro hx; exact ⟨⟨n - 1 - x, by omega⟩, by dsimp; omega⟩
    · intro h
      symm
      apply descVec_unique
      · intro i j hij; dsimp; omega
      · rw [h]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, rfl⟩; omega
        · intro hx; exact ⟨⟨n - 1 - x, by omega⟩, by dsimp; omega⟩
  by_cases h1 : S = Finset.range n
  · rw [if_pos (hiff.mpr h1), if_pos h1]
  · rw [if_neg (mt hiff.mp h1), if_neg h1]

/-- Fundamental Murnaghan–Nakayama recursion on beta-sets (`Finset ℕ`). -/
lemma betaCoeff_mul_psum {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P) {k : ℕ} (hk : 0 < k) :
    betaCoeff n S (P * psum n k) =
      ∑ a ∈ S.filter (fun a => k ≤ a ∧ a - k ∉ S),
        (-1 : ℤ) ^ ((S.filter (fun b => a - k < b ∧ b < a)).card) *
          betaCoeff n (insert (a - k) (S.erase a)) P := by
  rw [betaCoeff_eq S hS]
  let w := descVec S hS
  have hw_anti : StrictAnti w := descVec_strictAnti S hS
  have hw_im : Finset.univ.image w = S := image_descVec S hS
  have hmul : Δ n * (P * psum n k) = ∑ r : Fin n, (Δ n * P) * (X r : MvPolynomial (Fin n) ℤ) ^ k := by
    unfold psum
    rw [← mul_assoc, Finset.mul_sum]
  rw [hmul, coeff_sum]
  have hterm : ∀ r : Fin n,
      coeff (toFinsupp w) ((Δ n * P) * (X r : MvPolynomial (Fin n) ℤ) ^ k) =
        if k ≤ w r ∧ w r - k ∉ S then
          (-1 : ℤ) ^ ((S.filter (fun b => w r - k < b ∧ b < w r)).card) *
            betaCoeff n (insert (w r - k) (S.erase (w r))) P
        else 0 := by
    intro r
    have hXk : (X r : MvPolynomial (Fin n) ℤ) ^ k = monomial (Finsupp.single r k) (1 : ℤ) := by
      rw [X_pow_eq_monomial]
    rw [hXk, coeff_mul_monomial']
    by_cases hle : Finsupp.single r k ≤ toFinsupp w
    · have hkw : k ≤ w r := by simpa [Finsupp.single_le_iff] using hle
      rw [if_pos hle, mul_one]
      by_cases hnm : w r - k ∉ S
      · rw [if_pos ⟨hkw, hnm⟩]
        let h := (Finset.univ.filter (fun j : Fin n => r < j ∧ w r - k < w j)).card
        have hrh : r.1 + h < n := by
          have hsub : Finset.univ.filter (fun j : Fin n => r < j ∧ w r - k < w j) ⊆
              Finset.univ.filter (fun j : Fin n => r < j) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj.1
          have h1 := Finset.card_le_card hsub
          have h2 : (Finset.univ.filter (fun j : Fin n => r < j)).card = n - 1 - r.1 := by
            have : Finset.univ.filter (fun j : Fin n => r < j) = Finset.Ioi r := by ext j; simp
            rw [this, Fin.card_Ioi]
          dsimp [h]; omega
        let S' := insert (w r - k) (S.erase (w r))
        have hS' : S'.card = n := by
          rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem (descVec_mem S hS r), hS]
          · omega
          · intro hmem
            exact hnm (Finset.mem_of_mem_erase hmem)
        have hcard_eq : (S.filter (fun b => w r - k < b ∧ b < w r)).card = h := by
          dsimp [h]
          rw [← hw_im, Finset.filter_image, Finset.card_image_of_injective _ hw_anti.injective]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨hw_anti.lt_iff_gt.mp h2, h1⟩
          · intro ⟨h1, h2⟩; exact ⟨h2, hw_anti h1⟩
        let w' : Fin n → ℕ := Function.update w r (w r - k)
        have hsub_eq : toFinsupp w - Finsupp.single r k = toFinsupp w' := by
          ext i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, toFinsupp_apply, Finsupp.single_apply, w']
          by_cases hi : i = r
          · subst hi; simp
          · simp [Function.update_of_ne hi, Ne.symm hi]
        rw [hsub_eq, hcard_eq, betaCoeff_eq S' hS']
        let σ := cycleShift r.1 h hrh
        have hdesc : w' ∘ σ = descVec S' hS' := by
          apply descVec_unique
          · have hblock : ∀ j : Fin n, r < j → (j.1 ≤ r.1 + h ↔ w r - k < w j) := by
              intro j hj
              have hset : Finset.univ.filter (fun i : Fin n => r < i ∧ w r - k < w i) =
                  Finset.univ.filter (fun i : Fin n => r.1 < i.1 ∧ i.1 ≤ r.1 + h) := by
                have hcard_rhs : (Finset.univ.filter (fun i : Fin n => r.1 < i.1 ∧ i.1 ≤ r.1 + h)).card = h := by
                  have heq : Finset.univ.filter (fun i : Fin n => r.1 < i.1 ∧ i.1 ≤ r.1 + h) =
                      (Finset.Ioc r.1 (r.1 + h)).attach.image
                        (fun x => ⟨x.1, by have := (Finset.mem_Ioc.mp x.2).2; omega⟩) := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                      Finset.mem_attach, Subtype.exists, Finset.mem_Ioc]
                    constructor
                    · intro hi; exact ⟨i.1, hi, rfl⟩
                    · rintro ⟨x, hx, hxi⟩; rw [← hxi]; exact hx
                  rw [heq, Finset.card_image_of_injective]
                  · rw [Finset.card_attach, Nat.card_Ioc]; omega
                  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
                apply Finset.eq_of_subset_of_card_le _ (by rw [hcard_rhs])
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                refine ⟨hi.1, ?_⟩
                by_contra hgt
                have hsub2 : Finset.univ.filter (fun x : Fin n => r.1 < x.1 ∧ x.1 ≤ i.1) ⊆
                    Finset.univ.filter (fun x : Fin n => r < x ∧ w r - k < w x) := by
                  intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  exact ⟨hx.1, lt_of_lt_of_le hi.2 (hw_anti.antitone hx.2)⟩
                have hc2 := Finset.card_le_card hsub2
                have hcard_i : (Finset.univ.filter (fun x : Fin n => r.1 < x.1 ∧ x.1 ≤ i.1)).card = i.1 - r.1 := by
                  have heq : Finset.univ.filter (fun x : Fin n => r.1 < x.1 ∧ x.1 ≤ i.1) =
                      (Finset.Ioc r.1 i.1).attach.image
                        (fun x => ⟨x.1, by have := (Finset.mem_Ioc.mp x.2).2; omega⟩) := by
                    ext x
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                      Finset.mem_attach, Subtype.exists, Finset.mem_Ioc]
                    constructor
                    · intro hx; exact ⟨x.1, hx, rfl⟩
                    · rintro ⟨y, hy, hyx⟩; rw [← hyx]; exact hy
                  rw [heq, Finset.card_image_of_injective]
                  · rw [Finset.card_attach, Nat.card_Ioc]
                  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
                rw [hcard_i] at hc2
                dsimp [h] at hgt
                omega
              have hmem := Finset.ext_iff.mp hset j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact ⟨fun h1 => (hmem.mpr ⟨hj, h1⟩).2, fun h2 => (hmem.mp ⟨hj, h2⟩).2⟩
            have hw'_σ : ∀ i : Fin n, (w' ∘ σ) i =
                if hi1 : i.val < r.1 then w i
                else if hi2 : i.val < r.1 + h then w ⟨i.val + 1, by omega⟩
                else if hi3 : i.val = r.1 + h then w r - k
                else w i := by
              intro i
              dsimp [Function.comp, w']
              have hc := cycleShift_apply r.1 h hrh i
              split_ifs with h1 h2 h3
              · have hσ : σ i = i := Fin.ext (by rw [hc]; simp [h1])
                rw [hσ, Function.update_of_ne (fun e => by subst e; omega)]
              · have hσ : σ i = ⟨i.val + 1, by omega⟩ := Fin.ext (by rw [hc]; simp [h1, h2])
                rw [hσ, Function.update_of_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
              · have hσ : σ i = r := Fin.ext (by rw [hc, if_neg h1, if_neg h2, if_pos h3])
                rw [hσ, Function.update_self]
              · have hσ : σ i = i := Fin.ext (by rw [hc, if_neg h1, if_neg h2, if_neg h3])
                rw [hσ, Function.update_of_ne (fun e => by subst e; omega)]
            intro i j hij
            rw [hw'_σ i, hw'_σ j]
            have hlt_val : i.1 < j.1 := hij
            have hwr_gt : w r - k < w r := by omega
            by_cases hi1 : i.1 < r.1
            · rw [dif_pos hi1]
              by_cases hj1 : j.1 < r.1
              · rw [dif_pos hj1]; exact hw_anti hij
              · rw [dif_neg hj1]
                by_cases hj2 : j.1 < r.1 + h
                · rw [dif_pos hj2]
                  exact hw_anti (Fin.mk_lt_mk.mpr (by omega))
                · rw [dif_neg hj2]
                  by_cases hj3 : j.1 = r.1 + h
                  · rw [dif_pos hj3]
                    exact lt_trans hwr_gt (hw_anti (Fin.mk_lt_mk.mpr hi1))
                  · rw [dif_neg hj3]; exact hw_anti hij
            · rw [dif_neg hi1]
              have hj1 : ¬ j.1 < r.1 := by omega
              rw [dif_neg hj1]
              by_cases hi2 : i.1 < r.1 + h
              · rw [dif_pos hi2]
                by_cases hj2 : j.1 < r.1 + h
                · rw [dif_pos hj2]
                  exact hw_anti (Fin.mk_lt_mk.mpr (by omega))
                · rw [dif_neg hj2]
                  by_cases hj3 : j.1 = r.1 + h
                  · rw [dif_pos hj3]
                    exact (hblock ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).mp (by dsimp; omega)
                  · rw [dif_neg hj3]
                    exact hw_anti (Fin.mk_lt_mk.mpr (by omega))
              · rw [dif_neg hi2]
                have hj2 : ¬ j.1 < r.1 + h := by omega
                rw [dif_neg hj2]
                by_cases hi3 : i.1 = r.1 + h
                · rw [dif_pos hi3]
                  have hj3 : j.1 ≠ r.1 + h := by omega
                  rw [dif_neg hj3]
                  have hnot : ¬ (w r - k < w j) := by
                    rw [← hblock j (Fin.mk_lt_mk.mpr (by omega))]; omega
                  have hne : w j ≠ w r - k := fun e => hnm (e ▸ descVec_mem S hS j)
                  omega
                · rw [dif_neg hi3]
                  have hj3 : j.1 ≠ r.1 + h := by omega
                  rw [dif_neg hj3]; exact hw_anti hij
          · rw [Finset.image_comp, Finset.image_univ_of_surjective σ.surjective]
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, S', Finset.mem_insert,
              Finset.mem_erase, w']
            constructor
            · rintro ⟨i, rfl⟩
              by_cases hi : i = r
              · subst hi; simp
              · rw [Function.update_of_ne hi]
                exact Or.inr ⟨hw_anti.injective.ne hi, descVec_mem S hS i⟩
            · rintro (rfl | ⟨hne, hx⟩)
              · exact ⟨r, by simp⟩
              · rw [← hw_im] at hx
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
                exact ⟨i, Function.update_of_ne (fun e => hne (congrArg w e)) _ _⟩
        have hperm := coeff_Δ_mul_perm hP σ w'
        rw [hdesc, sign_cycleShift] at hperm
        have hsq : ((-1 : ℤ) ^ h) * ((-1 : ℤ) ^ h) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hmul_eq := congrArg (fun z : ℤ => (-1 : ℤ) ^ h * z) hperm
        rw [← mul_assoc, hsq, one_mul] at hmul_eq
        exact hmul_eq.symm
      · push Not at hnm
        rw [if_neg (fun hc => hc.2 hnm)]
        rw [← hw_im] at hnm
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hnm
        have hjne : j ≠ r := by
          intro heq; subst heq; omega
        let w' : Fin n → ℕ := Function.update w r (w r - k)
        have hsub_eq : toFinsupp w - Finsupp.single r k = toFinsupp w' := by
          ext i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, toFinsupp_apply, Finsupp.single_apply, w']
          by_cases hi : i = r
          · subst hi; simp
          · simp [Function.update_of_ne hi, Ne.symm hi]
        rw [hsub_eq]
        exact coeff_Δ_mul_eq_zero_of_eq hP hjne (by
          dsimp [w']
          rw [Function.update_of_ne hjne, Function.update_self]
          exact hj)
    · rw [if_neg hle]
      have hnk : ¬ (k ≤ w r) := by
        intro hkw; exact hle (Finsupp.single_le_iff.mpr hkw)
      rw [if_neg (fun hc => hnk hc.1)]
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  rw [← Finset.sum_filter]
  have hmap : (Finset.univ.filter (fun r : Fin n => k ≤ w r ∧ w r - k ∉ S)).image w =
      S.filter (fun a => k ≤ a ∧ a - k ∉ S) := by
    rw [← hw_im, Finset.filter_image]
  rw [← hmap, Finset.sum_image (fun i _ j _ hij => hw_anti.injective hij)]

/-! ### Module 2: Partition beta-sets, `myEntry`, and Part 1 (`n - sup = 0`) -/

/-- The `i`-th part (0-indexed, descending) of a partition `shape`, padded with `0`. -/
def shapePart {n : ℕ} (shape : n.Partition) (i : ℕ) : ℕ :=
  (shape.parts.sort (· ≥ ·))[i]?.getD 0

lemma shapePart_antitone {n : ℕ} (shape : n.Partition) : Antitone (shapePart shape) := by
  intro i j hij
  unfold shapePart
  set l := shape.parts.sort (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := shape.parts.pairwise_sort (· ≥ ·)
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
  · rw [List.getElem?_eq_none (not_lt.mp hj)]
    simp

lemma shapePart_eq_zero_of_ge_card {n : ℕ} (shape : n.Partition) {i : ℕ}
    (hi : shape.parts.card ≤ i) : shapePart shape i = 0 := by
  unfold shapePart
  have hlen : (shape.parts.sort (· ≥ ·)).length = shape.parts.card := Multiset.length_sort _
  rw [List.getElem?_eq_none (by omega)]
  rfl

lemma shapePart_pos_of_lt_card {n : ℕ} (shape : n.Partition) {i : ℕ}
    (hi : i < shape.parts.card) : 0 < shapePart shape i := by
  unfold shapePart
  have hlen : (shape.parts.sort (· ≥ ·)).length = shape.parts.card := Multiset.length_sort _
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  have hmem : (shape.parts.sort (· ≥ ·))[i]'(by omega) ∈ shape.parts := by
    rw [← Multiset.mem_sort (r := (· ≥ ·))]
    exact List.getElem_mem _
  exact shape.parts_pos hmem

lemma shape_card_le {n : ℕ} (shape : n.Partition) : shape.parts.card ≤ n := by
  have haux : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hih := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      omega
  exact (haux shape.parts (fun x hx => shape.parts_pos hx)).trans_eq shape.parts_sum

lemma shapePart_sum {n : ℕ} (shape : n.Partition) :
    ∑ i ∈ Finset.range n, shapePart shape i = n := by
  set l := shape.parts.sort (· ≥ ·)
  have hlen : l.length = shape.parts.card := Multiset.length_sort _
  have hle : l.length ≤ n := hlen ▸ shape_card_le shape
  have hsplit : ∑ i ∈ Finset.range n, shapePart shape i =
      ∑ i ∈ Finset.range l.length, shapePart shape i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hle)
    intro i _ hi
    exact shapePart_eq_zero_of_ge_card shape (by rw [← hlen]; exact not_lt.mp (Finset.mem_range.not.mp hi))
  rw [hsplit]
  have hsum : ∑ i ∈ Finset.range l.length, shapePart shape i = l.sum := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : (∑ i : Fin l.length, shapePart shape i.1) = ∑ i : Fin l.length, l[i.1] := by
      apply Finset.sum_congr rfl
      intro i _
      unfold shapePart
      rw [List.getElem?_eq_getElem i.2]
      rfl
    rw [hcongr, ← List.sum_ofFn, List.ofFn_getElem]
  have hlsum : l.sum = shape.parts.sum := by
    rw [← Multiset.sum_coe, shape.parts.sort_eq (· ≥ ·)]
  rw [hsum, hlsum, shape.parts_sum]

lemma shapePart_zero_eq_sup {n : ℕ} (shape : n.Partition) :
    shapePart shape 0 = shape.parts.sup := by
  set l := shape.parts.sort (· ≥ ·)
  have hlen : l.length = shape.parts.card := Multiset.length_sort _
  cases h : shape.parts.card with
  | zero =>
    have hempty : shape.parts = 0 := Multiset.card_eq_zero.mp h
    rw [shapePart_eq_zero_of_ge_card shape (by omega), hempty]
    rfl
  | succ m =>
    have h0 : 0 < l.length := by omega
    have hval : shapePart shape 0 = l[0]'h0 := by
      unfold shapePart
      rw [List.getElem?_eq_getElem h0]
      rfl
    rw [hval]
    apply le_antisymm
    · have hmem : l[0]'h0 ∈ shape.parts := by
        rw [← Multiset.mem_sort (r := (· ≥ ·))]
        exact List.getElem_mem h0
      exact Multiset.le_sup hmem
    · refine Multiset.sup_le.mpr ?_
      intro a ha
      have ha' : a ∈ l := (Multiset.mem_sort (r := (· ≥ ·))).mpr ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha'
      have := shapePart_antitone shape (Nat.zero_le i)
      rw [hval] at this
      unfold shapePart at this
      rw [List.getElem?_eq_getElem hi] at this
      exact this

lemma countP_shapePart {n : ℕ} (shape : n.Partition) (j : ℕ) :
    shape.parts.countP (j < ·) = ((Finset.range n).filter (fun i => j < shapePart shape i)).card := by
  set l := shape.parts.sort (· ≥ ·)
  have hlen : l.length = shape.parts.card := Multiset.length_sort _
  have hle : l.length ≤ n := hlen ▸ shape_card_le shape
  have hcoe : (l : Multiset ℕ) = shape.parts := shape.parts.sort_eq (· ≥ ·)
  rw [← hcoe, Multiset.coe_countP]
  have hfilt : (Finset.range n).filter (fun i => j < shapePart shape i) =
      (Finset.range l.length).filter (fun i => j < shapePart shape i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hlt⟩
      refine ⟨?_, hlt⟩
      by_contra hge
      have h0 := shapePart_eq_zero_of_ge_card shape (show shape.parts.card ≤ i by omega)
      omega
    · intro ⟨hi, hlt⟩
      exact ⟨lt_of_lt_of_le hi hle, hlt⟩
  rw [hfilt]
  have hlist_aux : ∀ L : List ℕ, L.countP (fun x => decide (j < x)) =
      ∑ i : Fin L.length, if j < L[i.1] then 1 else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.countP_cons, List.length_cons, Fin.sum_univ_succ, ih]
      by_cases hja : j < a
      · simp [hja, add_comm]
      · simp [hja]
  have hlist : l.countP (fun x => decide (j < x)) =
      ((Finset.range l.length).filter (fun i => j < shapePart shape i)).card := by
    rw [hlist_aux l, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hsp : shapePart shape i.1 = l[i.1] := by
      unfold shapePart
      rw [List.getElem?_eq_getElem i.2]
      rfl
    rw [hsp]
  exact hlist

/-- The beta-vector `β_i = λ_i + (n - 1 - i)` of a partition `shape : n.Partition`. -/
def beta {n : ℕ} (shape : n.Partition) (i : Fin n) : ℕ :=
  shapePart shape i.1 + (n - 1 - i.1)

lemma beta_strictAnti {n : ℕ} (shape : n.Partition) : StrictAnti (beta shape) := by
  intro i j hij
  unfold beta
  have h1 : shapePart shape j.1 ≤ shapePart shape i.1 := shapePart_antitone shape (le_of_lt hij)
  have h2 : j.1 < n := j.2
  have h3 : i.1 < j.1 := hij
  omega

/-- The beta-set `{λ_i + n - 1 - i | i : Fin n}` of a partition `shape : n.Partition`. -/
def betaSet {n : ℕ} (shape : n.Partition) : Finset ℕ :=
  Finset.univ.image (beta shape)

lemma betaSet_card {n : ℕ} (shape : n.Partition) : (betaSet shape).card = n := by
  unfold betaSet
  rw [Finset.card_image_of_injective _ (beta_strictAnti shape).injective,
      Finset.card_univ, Fintype.card_fin]

lemma descVec_betaSet {n : ℕ} (shape : n.Partition) :
    descVec (betaSet shape) (betaSet_card shape) = beta shape :=
  (descVec_unique (beta_strictAnti shape) rfl).symm

lemma betaSet_subset_range {n : ℕ} (shape : n.Partition) :
    betaSet shape ⊆ Finset.range (2 * n) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range]
  have hle : shapePart shape i.1 ≤ n := by
    have := shapePart_sum shape
    have hmem : i.1 ∈ Finset.range n := Finset.mem_range.mpr i.2
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq this
  unfold beta
  have hi : i.1 < n := i.2
  omega

/-- Local replica of `entry` via `betaCoeff`, matching `entry_formula`. -/
noncomputable def myEntry {n : ℕ} (shape cycles : n.Partition) : ℤ :=
  betaCoeff n (betaSet shape) (cycles.parts.map (psum n)).prod

lemma myEntry_eq_formula {n : ℕ} (shape cycles : n.Partition) :
    myEntry shape cycles =
      let X : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
      let weight : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i ↦ (shape.parts.sort (· ≥ ·))[(i : ℕ)]?.getD 0 + (n - 1 - i))
      MvPolynomial.coeff weight <|
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)) *
          (cycles.parts.map (fun k ↦ ∑ i : Fin n, X i ^ k)).prod := by
  unfold myEntry
  rw [betaCoeff_eq (betaSet shape) (betaSet_card shape), descVec_betaSet]
  rfl

/-- Part 1 helper: peeling any multiset `ms` of positive parts summing to `m` from
`insert (n - 1 + m) (Finset.range (n - 1))` always yields `1`. -/
lemma betaCoeff_single_row {n : ℕ} (hn : 1 ≤ n) (ms : Multiset ℕ)
    (hpos : ∀ k ∈ ms, 0 < k) :
    betaCoeff n (insert (n - 1 + ms.sum) (Finset.range (n - 1))) (ms.map (psum n)).prod = 1 := by
  induction ms using Multiset.induction_on with
  | empty =>
    have hset : insert (n - 1 + 0) (Finset.range (n - 1)) = Finset.range n := by
      ext x
      simp only [add_zero, Finset.mem_insert, Finset.mem_range]
      omega
    rw [Multiset.sum_zero, Multiset.map_zero, Multiset.prod_zero, hset, betaCoeff_one]
    · simp
    · exact Finset.card_range n
  | cons k s ih =>
    have hk : 0 < k := hpos k (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    set S := insert (n - 1 + (k ::ₘ s).sum) (Finset.range (n - 1))
    have hS : S.card = n := by
      rw [Finset.card_insert_of_notMem, Finset.card_range]
      · omega
      · simp only [Finset.mem_range, Multiset.sum_cons]; omega
    rw [betaCoeff_mul_psum S hS (isSymm_psum_prod n s) hk]
    have hfilt : S.filter (fun a => k ≤ a ∧ a - k ∉ S) = {n - 1 + (k ::ₘ s).sum} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_insert, Finset.mem_range,
        Multiset.sum_cons]
      constructor
      · rintro ⟨rfl | hlt, hka, hnm⟩
        · rfl
        · exfalso; apply hnm; right; omega
      · rintro rfl
        refine ⟨Or.inl rfl, by omega, ?_⟩
        rintro (heq | hlt) <;> omega
    rw [hfilt, Finset.sum_singleton]
    have hmid : (S.filter (fun b => n - 1 + (k ::ₘ s).sum - k < b ∧ b < n - 1 + (k ::ₘ s).sum)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb
      simp only [S, Finset.mem_insert, Finset.mem_range, Multiset.sum_cons] at hb ⊢
      omega
    have herase : insert (n - 1 + (k ::ₘ s).sum - k) (S.erase (n - 1 + (k ::ₘ s).sum)) =
        insert (n - 1 + s.sum) (Finset.range (n - 1)) := by
      have h1 : S.erase (n - 1 + (k ::ₘ s).sum) = Finset.range (n - 1) := by
        apply Finset.erase_insert
        simp only [Finset.mem_range, Multiset.sum_cons]; omega
      rw [h1, show n - 1 + (k ::ₘ s).sum - k = n - 1 + s.sum by simp [Multiset.sum_cons]; omega]
    rw [hmid, pow_zero, one_mul, herase]
    exact ih hs

/-- Part 1 of `H2`: if `n - shape.parts.sup = 0`, then `myEntry shape p = 1` for all `p`. -/
lemma part1_rowDefect_zero {n : ℕ} (hn : 1 ≤ n) (shape : n.Partition)
    (hdef : n - shape.parts.sup = 0) (p : n.Partition) :
    myEntry shape p = 1 := by
  unfold myEntry
  have hsup : shapePart shape 0 = n := by
    rw [shapePart_zero_eq_sup]
    have hle : shape.parts.sup ≤ n := Multiset.sup_le.mpr (fun a ha => by
      have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) a ha
      rw [shape.parts_sum] at this
      exact this)
    omega
  have hrest : ∀ i : ℕ, 1 ≤ i → shapePart shape i = 0 := by
    intro i hi
    by_contra hne
    by_cases hilt : i < n
    · have hsum := shapePart_sum shape
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hi' : i ∈ Finset.range n := Finset.mem_range.mpr hilt
      have hsub : ({0, i} : Finset ℕ) ⊆ Finset.range n := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := shapePart shape) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (by omega : 0 ≠ i), hsup, hsum] at hle
      omega
    · exact hne (shapePart_eq_zero_of_ge_card shape (le_trans (shape_card_le shape) (not_lt.mp hilt)))
  have hB : betaSet shape = insert (n - 1 + p.parts.sum) (Finset.range (n - 1)) := by
    rw [p.parts_sum]
    ext x
    simp only [betaSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      unfold beta
      by_cases hi : i.1 = 0
      · left; rw [hi, hsup]; omega
      · right; rw [hrest i.1 (by omega)]; omega
    · rintro (rfl | hlt)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        unfold beta; dsimp; rw [hsup]; omega
      · refine ⟨⟨n - 1 - x, by omega⟩, ?_⟩
        unfold beta; rw [hrest (n - 1 - x) (by omega)]; dsimp; omega
  rw [hB]
  exact betaCoeff_single_row hn p.parts (fun k hk => p.parts_pos hk)

/-! ### Module 3: Conjugate partitions, Transpose Identity (Part 3), and Self-Transpose (Part 4) -/

/-- The conjugate (transpose) partition of `shape : n.Partition`. -/
def conjPartition {n : ℕ} (shape : n.Partition) : n.Partition where
  parts := ((Finset.range n).val.map (fun j => shape.parts.countP (j < ·))).filter (0 < ·)
  parts_pos := by
    intro a ha
    exact (Multiset.mem_filter.mp ha).2
  parts_sum := by
    have hzero : ∀ s : Multiset ℕ, (s.filter (0 < ·)).sum = s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        by_cases ha : 0 < a
        · simp [Multiset.filter_cons_of_pos, ha, ih]
        · have ha0 : a = 0 := by omega
          subst ha0
          simp [Multiset.filter_cons_of_neg, ih]
    rw [hzero, ← Finset.sum_eq_multiset_sum]
    have hcount : ∀ j ∈ Finset.range n,
        shape.parts.countP (j < ·) = ∑ i ∈ Finset.range n, if j < shapePart shape i then 1 else 0 := by
      intro j _
      rw [countP_shapePart, Finset.card_filter]
    rw [Finset.sum_congr rfl hcount, Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.range n,
        (∑ j ∈ Finset.range n, if j < shapePart shape i then 1 else 0) = shapePart shape i := by
      intro i hi
      have hle : shapePart shape i ≤ n :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans_eq (shapePart_sum shape)
      rw [← Finset.card_filter]
      have : (Finset.range n).filter (fun j => j < shapePart shape i) = Finset.range (shapePart shape i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    rw [Finset.sum_congr rfl hinner, shapePart_sum]

lemma shapePart_conjPartition {n : ℕ} (shape : n.Partition) (j : ℕ) :
    shapePart (conjPartition shape) j = shape.parts.countP (j < ·) := by
  let f : ℕ → ℕ := fun r => shape.parts.countP (r < ·)
  have hf_anti : Antitone f := by
    intro a b hab
    simp only [f, countP_shapePart]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, lt_of_le_of_lt hab hi.2⟩
  let m := shape.parts.sup
  have hm_le : m ≤ n := Multiset.sup_le.mpr (fun a ha => by
    have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) a ha
    rw [shape.parts_sum] at this; exact this)
  have hf_pos : ∀ r, 0 < f r ↔ r < m := by
    intro r
    simp only [f, Multiset.countP_pos]
    constructor
    · rintro ⟨a, ha, hra⟩
      exact lt_of_lt_of_le hra (Multiset.le_sup ha)
    · intro hrm
      have hne : shape.parts ≠ 0 := by
        intro h0; simp [m, h0] at hrm
      obtain ⟨a, ha, heq⟩ : ∃ a ∈ shape.parts, a = m := by
        have h0 : 0 < shape.parts.card := Multiset.card_pos.mpr hne
        refine ⟨shapePart shape 0, ?_, shapePart_zero_eq_sup shape⟩
        unfold shapePart
        have hlen : (shape.parts.sort (· ≥ ·)).length = shape.parts.card := Multiset.length_sort _
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        exact (Multiset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem _)
      exact ⟨a, ha, heq.symm ▸ hrm⟩
  have hlist : ((conjPartition shape).parts.sort (· ≥ ·)) = (List.range m).map f := by
    have hperm : ((conjPartition shape).parts.sort (· ≥ ·)).Perm ((List.range m).map f) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      change (((Finset.range n).val.map f).filter (0 < ·)) = ((List.range m).map f : Multiset ℕ)
      have hfilt : ((Finset.range n).val.map f).filter (0 < ·) =
          (((Finset.range n).val.filter (fun r => 0 < f r)).map f) := by
        rw [Multiset.filter_map]; rfl
      rw [hfilt]
      have hrf : (Finset.range n).filter (fun r => 0 < f r) = Finset.range m := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, hf_pos]
        omega
      rw [show ((Finset.range n).val.filter (fun r => 0 < f r)) =
          ((Finset.range n).filter (fun r => 0 < f r)).val from rfl, hrf]
      rfl
    have hpw1 : ((conjPartition shape).parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      (conjPartition shape).parts.pairwise_sort (· ≥ ·)
    have hpw2 : ((List.range m).map f).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h => hf_anti (le_of_lt h))
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpw1 hpw2
  unfold shapePart
  rw [hlist]
  by_cases hjm : j < m
  · rw [List.getElem?_eq_getElem (by simp [hjm]), List.getElem_map, List.getElem_range]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    have h0 : ¬ 0 < f j := by rw [hf_pos]; exact hjm
    dsimp [f] at h0
    simp only [Option.getD_none]
    omega

lemma sup_conjPartition {n : ℕ} (shape : n.Partition) :
    (conjPartition shape).parts.sup = shape.parts.card := by
  rw [← shapePart_zero_eq_sup, shapePart_conjPartition, Multiset.countP_eq_card_filter]
  have : shape.parts.filter (fun x => 0 < x) = shape.parts :=
    Multiset.filter_eq_self.mpr (fun a ha => shape.parts_pos ha)
  rw [this]

/-- The reversed complement of a `Finset ℕ` inside `{0, ..., 2n - 1}`. -/
def revCompl (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (2 * n) \ S).image (fun x => 2 * n - 1 - x)

lemma revCompl_card {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n)) (hS : S.card = n) :
    (revCompl n S).card = n := by
  unfold revCompl
  rw [Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hsub, Finset.card_range, hS]
  · omega
  · intro x hx y hy heq
    have hx' := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1
    dsimp at heq
    omega

lemma revCompl_subset {n : ℕ} (S : Finset ℕ) : revCompl n S ⊆ Finset.range (2 * n) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx' := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
  rw [Finset.mem_range]
  omega

lemma mem_revCompl_iff {n : ℕ} (S : Finset ℕ) {y : ℕ} (hy : y < 2 * n) :
    y ∈ revCompl n S ↔ 2 * n - 1 - y ∉ S := by
  unfold revCompl
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rw [show 2 * n - 1 - (2 * n - 1 - x) = x by omega]
    exact hx2
  · intro hnm
    exact ⟨2 * n - 1 - y, ⟨by omega, hnm⟩, by omega⟩

lemma revCompl_range (n : ℕ) : revCompl n (Finset.range n) = Finset.range n := by
  ext y
  by_cases hy : y < 2 * n
  · rw [mem_revCompl_iff _ hy, Finset.mem_range, Finset.mem_range]
    omega
  · constructor
    · intro h; exact absurd (Finset.mem_range.mp (revCompl_subset _ h)) hy
    · intro h; exact absurd (lt_of_lt_of_le (Finset.mem_range.mp h) (by omega)) hy

lemma revCompl_invol {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n)) :
    revCompl n (revCompl n S) = S := by
  ext y
  by_cases hy : y < 2 * n
  · rw [mem_revCompl_iff _ hy, mem_revCompl_iff _ (by omega : 2 * n - 1 - y < 2 * n),
        show 2 * n - 1 - (2 * n - 1 - y) = y by omega, not_not]
  · constructor
    · intro h; exact absurd (Finset.mem_range.mp (revCompl_subset _ h)) hy
    · intro h; exact absurd (Finset.mem_range.mp (hsub h)) hy

/-- The beta-set of the conjugate partition is the reversed complement of the beta-set. -/
lemma betaSet_conjPartition {n : ℕ} (shape : n.Partition) :
    betaSet (conjPartition shape) = revCompl n (betaSet shape) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    have hylt : y < 2 * n := Finset.mem_range.mp (betaSet_subset_range _ hy)
    rw [mem_revCompl_iff _ hylt]
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hsum : shapePart shape i.1 + shapePart (conjPartition shape) j.1 = i.1 + j.1 + 1 := by
      unfold beta at hi
      have hi' : i.1 < n := i.2
      have hj' : j.1 < n := j.2
      have hylt' : shapePart (conjPartition shape) j.1 + (n - 1 - j.1) < 2 * n := hylt
      omega
    rw [shapePart_conjPartition, countP_shapePart] at hsum
    by_cases hgt : j.1 < shapePart shape i.1
    · have hsub : Finset.range (i.1 + 1) ⊆ (Finset.range n).filter (fun r => j.1 < shapePart shape r) := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := i.2; omega, lt_of_lt_of_le hgt (shapePart_antitone shape (by omega))⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
    · have hsub : (Finset.range n).filter (fun r => j.1 < shapePart shape r) ⊆ Finset.range i.1 := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_range]
        by_contra hge
        have := shapePart_antitone shape (not_lt.mp hge)
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
  · rw [revCompl_card (betaSet_subset_range shape) (betaSet_card shape), betaSet_card]

/-- Reversed-complement sign identity for `betaCoeff` along any multiset of positive parts. -/
lemma betaCoeff_revCompl {n : ℕ} (ms : Multiset ℕ) (hpos : ∀ k ∈ ms, 0 < k) :
    ∀ S : Finset ℕ, S ⊆ Finset.range (2 * n) → S.card = n →
      betaCoeff n (revCompl n S) (ms.map (psum n)).prod =
        (-1 : ℤ) ^ ((ms.map (fun k => k - 1)).sum) *
          betaCoeff n S (ms.map (psum n)).prod := by
  induction ms using Multiset.induction_on with
  | empty =>
    intro S hsub hS
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, pow_zero, one_mul]
    rw [betaCoeff_one _ (revCompl_card hsub hS), betaCoeff_one _ hS]
    have hiff : revCompl n S = Finset.range n ↔ S = Finset.range n := by
      constructor
      · intro h
        rw [← revCompl_invol hsub, h, revCompl_range]
      · rintro rfl; exact revCompl_range n
    by_cases h : S = Finset.range n
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  | cons k s ih =>
    intro S hsub hS
    have hk : 0 < k := hpos k (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm,
        Multiset.map_cons, Multiset.sum_cons, pow_add]
    rw [betaCoeff_mul_psum (revCompl n S) (revCompl_card hsub hS) (isSymm_psum_prod n s) hk,
        betaCoeff_mul_psum S hS (isSymm_psum_prod n s) hk]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun b => 2 * n - 1 - (b - k)) (fun a => 2 * n - 1 - (a - k)) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter] at hb ⊢
      obtain ⟨hbS, hkb, hbnm⟩ := hb
      have hblt : b < 2 * n := Finset.mem_range.mp (revCompl_subset S hbS)
      have ha_mem : 2 * n - 1 - (b - k) ∈ S := by
        by_contra hnm
        exact hbnm ((mem_revCompl_iff S (by omega : b - k < 2 * n)).mpr hnm)
      have ha_nm : 2 * n - 1 - (b - k) - k ∉ S := by
        rw [show 2 * n - 1 - (b - k) - k = 2 * n - 1 - b by omega]
        exact (mem_revCompl_iff S hblt).mp hbS
      exact ⟨ha_mem, by omega, ha_nm⟩
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      obtain ⟨haS, hka, hanm⟩ := ha
      have halt : a < 2 * n := Finset.mem_range.mp (hsub haS)
      have hb_mem : 2 * n - 1 - (a - k) ∈ revCompl n S :=
        (mem_revCompl_iff S (by omega : 2 * n - 1 - (a - k) < 2 * n)).mpr
          (by rw [show 2 * n - 1 - (2 * n - 1 - (a - k)) = a - k by omega]; exact hanm)
      have hb_nm : 2 * n - 1 - (a - k) - k ∉ revCompl n S := by
        rw [show 2 * n - 1 - (a - k) - k = 2 * n - 1 - a by omega,
            mem_revCompl_iff S (by omega : 2 * n - 1 - a < 2 * n),
            show 2 * n - 1 - (2 * n - 1 - a) = a by omega, not_not]
        exact haS
      exact ⟨hb_mem, by omega, hb_nm⟩
    · intro b hb
      have hblt : b < 2 * n := Finset.mem_range.mp (revCompl_subset S (Finset.mem_filter.mp hb).1)
      have hkb : k ≤ b := (Finset.mem_filter.mp hb).2.1
      omega
    · intro a ha
      have halt : a < 2 * n := Finset.mem_range.mp (hsub (Finset.mem_filter.mp ha).1)
      have hka : k ≤ a := (Finset.mem_filter.mp ha).2.1
      omega
    · intro b hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨hbS, hkb, hbnm⟩ := hb
      have hblt : b < 2 * n := Finset.mem_range.mp (revCompl_subset S hbS)
      set a := 2 * n - 1 - (b - k)
      have halt : a < 2 * n := by dsimp [a]; omega
      have hka : k ≤ a := by dsimp [a]; omega
      have haS : a ∈ S := by
        by_contra hnm
        exact hbnm ((mem_revCompl_iff S (by omega : b - k < 2 * n)).mpr hnm)
      have hanm : a - k ∉ S := by
        rw [show a - k = 2 * n - 1 - b by dsimp [a]; omega]
        exact (mem_revCompl_iff S hblt).mp hbS
      set S' := insert (a - k) (S.erase a)
      have hS'_sub : S' ⊆ Finset.range (2 * n) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr (by omega)
        · exact hsub (Finset.mem_of_mem_erase hx')
      have hS'_card : S'.card = n := by
        rw [Finset.card_insert_of_notMem (fun h => hanm (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem haS, hS]
        have : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
        omega
      have hrev_eq : insert (b - k) ((revCompl n S).erase b) = revCompl n S' := by
        ext y
        by_cases hylt : y < 2 * n
        · rw [Finset.mem_insert, Finset.mem_erase, mem_revCompl_iff S' hylt,
              mem_revCompl_iff S hylt]
          simp only [S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          constructor
          · rintro (rfl | ⟨hyb, hnm⟩)
            · refine ⟨by dsimp [a]; omega, fun hne _ => hne rfl⟩
            · refine ⟨by dsimp [a]; omega, fun _ hmem => hnm hmem⟩
          · rintro ⟨h1, h2⟩
            by_cases hy : y = b - k
            · exact Or.inl hy
            · refine Or.inr ⟨by dsimp [a] at h1; omega, ?_⟩
              intro hmem
              exact h2 (by dsimp [a]; omega) hmem
        · constructor
          · intro hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · omega
            · exact absurd (Finset.mem_range.mp (revCompl_subset S (Finset.mem_of_mem_erase hy'))) hylt
          · intro hy
            exact absurd (Finset.mem_range.mp (revCompl_subset S' hy)) hylt
      rw [hrev_eq, ih hs S' hS'_sub hS'_card]
      have hsum_card :
          ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card +
          (S.filter (fun x => a - k < x ∧ x < a)).card = k - 1 := by
        have h1 : ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card =
            ((Finset.Ioo (a - k) a).filter (fun y => y ∉ S)).card := by
          refine Finset.card_nbij' (fun x => 2 * n - 1 - x) (fun y => 2 * n - 1 - y) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
            exact ⟨⟨by dsimp [a]; omega, by dsimp [a]; omega⟩,
              (mem_revCompl_iff S (by omega : x < 2 * n)).mp hx.1⟩
          · intro y hy
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hy ⊢
            exact ⟨(mem_revCompl_iff S (by dsimp [a] at hy; omega)).mpr
              (by rw [show 2 * n - 1 - (2 * n - 1 - y) = y by dsimp [a] at hy; omega]; exact hy.2),
              by dsimp [a] at hy; omega, by dsimp [a] at hy; omega⟩
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter] at hx
            dsimp only
            omega
          · intro y hy
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hy
            dsimp only [a] at hy ⊢
            omega
        have h2 : S.filter (fun x => a - k < x ∧ x < a) =
            (Finset.Ioo (a - k) a).filter (fun y => y ∈ S) := by
          ext y; simp [Finset.mem_Ioo, and_comm]
        rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Ioo]
        omega
      have hsign : (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card =
          (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card := by
        have hsq : ((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) *
            ((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card
            = (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card * 1 := (mul_one _).symm
          _ = (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card *
                (((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) *
                 ((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card)) := by rw [hsq]
          _ = ((-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card *
                (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) *
                (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card := by ring
          _ = (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card := by
              rw [← pow_add, hsum_card]
      rw [hsign]
      ring

lemma parity_parts_sub_one {n : ℕ} (p : n.Partition) :
    (p.parts.map (fun k => k - 1)).sum + p.parts.card = n := by
  have haux : ∀ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) → (s.map (fun k => k - 1)).sum + s.card = s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hih := ih (fun k hk => hs k (Multiset.mem_cons_of_mem hk))
      omega
  exact (haux p.parts (fun k hk => p.parts_pos hk)).trans p.parts_sum

/-- Part 3 of `H2`: transpose identity for `myEntry`. -/
lemma part3_transpose {n : ℕ} (shape : n.Partition) :
    ∃ ν : n.Partition, n - ν.parts.sup = n - shape.parts.card ∧
      ∀ p : n.Partition, myEntry shape p =
        if (n + p.parts.card) % 2 = 1 then - myEntry ν p else myEntry ν p := by
  refine ⟨conjPartition shape, by rw [sup_conjPartition], ?_⟩
  intro p
  unfold myEntry
  rw [betaSet_conjPartition shape,
      betaCoeff_revCompl p.parts (fun k hk => p.parts_pos hk) (betaSet shape)
        (betaSet_subset_range shape) (betaSet_card shape)]
  have hpar := parity_parts_sub_one p
  by_cases hodd : (n + p.parts.card) % 2 = 1
  · rw [if_pos hodd]
    have hpow : (-1 : ℤ) ^ ((p.parts.map (fun k => k - 1)).sum) = -1 := by
      have hm : (p.parts.map (fun k => k - 1)).sum % 2 = 1 := by omega
      rw [show (p.parts.map (fun k => k - 1)).sum = 2 * ((p.parts.map (fun k => k - 1)).sum / 2) + 1 by omega,
          pow_succ, pow_mul]
      norm_num
    rw [hpow]; ring
  · rw [if_neg hodd]
    have hpow : (-1 : ℤ) ^ ((p.parts.map (fun k => k - 1)).sum) = 1 := by
      have hm : (p.parts.map (fun k => k - 1)).sum % 2 = 0 := by omega
      rw [show (p.parts.map (fun k => k - 1)).sum = 2 * ((p.parts.map (fun k => k - 1)).sum / 2) by omega,
          pow_mul]
      norm_num
    rw [hpow]; ring

/-- Part 4 of `H2`: self-transpose vanishing on odd partitions and hook gap on the diagonal. -/
lemma part4_selfTranspose {n : ℕ} (hn : 12 ≤ n) (shape : n.Partition)
    (hself : ∀ i : ℕ, shapePart shape i = shape.parts.countP (i < ·)) :
    (∀ p : n.Partition, (n + p.parts.card) % 2 = 1 → myEntry shape p = 0) ∧
    ∃ k : ℕ, (2 * n / 3 ≤ k ∧ k ≤ 2 * n / 3 + 3 ∧ Odd k) ∧
      ∀ p : n.Partition, k ∈ p.parts → myEntry shape p = 0 := by
  have hshape_eq : shape = conjPartition shape := by
    have hparts_eq : ∀ i, shapePart shape i = shapePart (conjPartition shape) i := fun i => by
      rw [shapePart_conjPartition]; exact hself i
    have hsort : shape.parts.sort (· ≥ ·) = (conjPartition shape).parts.sort (· ≥ ·) := by
      apply List.ext_getElem?
      intro i
      have h1 := hparts_eq i
      set l1 := shape.parts.sort (· ≥ ·)
      set l2 := (conjPartition shape).parts.sort (· ≥ ·)
      have hl1 : l1.length = shape.parts.card := shape.parts.length_sort (· ≥ ·)
      have hl2 : l2.length = (conjPartition shape).parts.card := (conjPartition shape).parts.length_sort (· ≥ ·)
      by_cases hi1 : i < l1.length
      · have hpos1 : 0 < shapePart shape i := shapePart_pos_of_lt_card shape (by omega)
        have hi2 : i < l2.length := by
          by_contra hge
          have h0 : shapePart (conjPartition shape) i = 0 :=
            shapePart_eq_zero_of_ge_card (conjPartition shape) (by omega)
          omega
        unfold shapePart at h1
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1 ⊢
        simpa using h1
      · by_cases hi2 : i < l2.length
        · have hpos2 : 0 < shapePart (conjPartition shape) i :=
            shapePart_pos_of_lt_card (conjPartition shape) (by omega)
          have h0 : shapePart shape i = 0 :=
            shapePart_eq_zero_of_ge_card shape (by omega)
          omega
        · rw [List.getElem?_eq_none (not_lt.mp hi1), List.getElem?_eq_none (not_lt.mp hi2)]
    ext1
    rw [← shape.parts.sort_eq (· ≥ ·), ← (conjPartition shape).parts.sort_eq (· ≥ ·), hsort]
  have hbeta_self : betaSet shape = revCompl n (betaSet shape) := by
    rw [← betaSet_conjPartition shape, ← hshape_eq]
  constructor
  · intro p hodd
    have h1 := betaCoeff_revCompl p.parts (fun k hk => p.parts_pos hk) (betaSet shape)
      (betaSet_subset_range shape) (betaSet_card shape)
    rw [← hbeta_self] at h1
    have hpar := parity_parts_sub_one p
    have hpow : (-1 : ℤ) ^ ((p.parts.map (fun k => k - 1)).sum) = -1 := by
      have hm : (p.parts.map (fun k => k - 1)).sum % 2 = 1 := by omega
      rw [show (p.parts.map (fun k => k - 1)).sum = 2 * ((p.parts.map (fun k => k - 1)).sum / 2) + 1 by omega,
          pow_succ, pow_mul]
      norm_num
    rw [hpow] at h1
    unfold myEntry
    omega
  · let a := shapePart shape 0
    let b := shapePart shape 1
    let k₁ := if (2 * n / 3) % 2 = 1 then 2 * n / 3 else 2 * n / 3 + 1
    let k₂ := k₁ + 2
    let k := if k₁ = 2 * a - 1 then k₂ else k₁
    have hk_long : 2 * n / 3 ≤ k ∧ k ≤ 2 * n / 3 + 3 ∧ Odd k := by
      dsimp [k, k₂, k₁]
      split_ifs <;> refine ⟨by omega, by omega, Nat.odd_iff.mpr (by omega)⟩
    have hk_ne : k ≠ 2 * a - 1 := by
      dsimp [k, k₂, k₁]
      split_ifs <;> omega
    have hab_bound : a + b ≤ n / 2 + 2 := by
      have ha_cnt : ((Finset.range n).filter (fun i => 0 < shapePart shape i)).card = a := by
        rw [← countP_shapePart]; exact (hself 0).symm
      have hb_cnt : ((Finset.range n).filter (fun i => 1 < shapePart shape i)).card = b := by
        rw [← countP_shapePart]; exact (hself 1).symm
      have ha_le : a ≤ n := by
        rw [← ha_cnt]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have hb_le_a : b ≤ a := shapePart_antitone shape (by omega : 0 ≤ 1)
      have hsum := shapePart_sum shape
      by_cases hb2 : 2 ≤ b
      · have hge1 : ∀ i < a, 1 ≤ shapePart shape i := by
          intro i hi
          by_contra hlt
          have hsub : (Finset.range n).filter (fun r => 0 < shapePart shape r) ⊆ Finset.range i := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_range]
            by_contra hge
            have := shapePart_antitone shape (not_lt.mp hge)
            omega
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_range i)
          omega
        have hge2 : ∀ i < b, 2 ≤ shapePart shape i := by
          intro i hi
          by_contra hlt
          have hsub : (Finset.range n).filter (fun r => 1 < shapePart shape r) ⊆ Finset.range i := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_range]
            by_contra hge
            have := shapePart_antitone shape (not_lt.mp hge)
            omega
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_range i)
          omega
        have hsub_a : Finset.range a ⊆ Finset.range n := Finset.range_mono ha_le
        have h1 : ∑ i ∈ Finset.range a, shapePart shape i ≤ n :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_a (fun _ _ _ => Nat.zero_le _)).trans_eq hsum
        have h2 : ∑ i ∈ Finset.range a, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) ≤
            ∑ i ∈ Finset.range a, shapePart shape i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          split_ifs with h0 h1' hlt
          · subst h0; exact le_rfl
          · subst h1'; exact le_rfl
          · exact hge2 i hlt
          · exact hge1 i hi
        have hcalc : ∑ i ∈ Finset.range a, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) =
            a + b + 2 * (b - 2) + (a - b) := by
          have hsplit1 : Finset.range a = {0, 1} ∪ Finset.Ico 2 b ∪ Finset.Ico b a := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Ico]; omega
          rw [hsplit1, Finset.sum_union, Finset.sum_union]
          · rw [Finset.sum_pair (by omega : 0 ≠ 1)]
            simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
            have hs1 : ∑ i ∈ Finset.Ico 2 b, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) =
                2 * (b - 2) := by
              rw [Finset.sum_congr rfl (g := fun _ => 2) (fun i hi => by
                rw [Finset.mem_Ico] at hi; rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]),
                Finset.sum_const, Nat.card_Ico]
              ring
            have hs2 : ∑ i ∈ Finset.Ico b a, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) =
                a - b := by
              rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
                rw [Finset.mem_Ico] at hi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]),
                Finset.sum_const, Nat.card_Ico]
              ring
            rw [hs1, hs2]
          · rw [Finset.disjoint_left]; intro i hi1 hi2
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2; omega
          · rw [Finset.disjoint_left]; intro i hi1 hi2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2; omega
        omega
      · have hge1 : ∀ i < a, 1 ≤ shapePart shape i := by
          intro i hi
          by_contra hlt
          have hsub : (Finset.range n).filter (fun r => 0 < shapePart shape r) ⊆ Finset.range i := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_range]
            by_contra hge
            have := shapePart_antitone shape (not_lt.mp hge)
            omega
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_range i)
          omega
        have ha_pos : 1 ≤ a := by
          by_contra h0
          have hzero : ∀ i ∈ Finset.range n, shapePart shape i = 0 := fun i _ => by
            have := shapePart_antitone shape (Nat.zero_le i); omega
          rw [Finset.sum_eq_zero hzero] at hsum; omega
        have hsub_a : Finset.range a ⊆ Finset.range n := Finset.range_mono ha_le
        have h1 : ∑ i ∈ Finset.range a, shapePart shape i ≤ n :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_a (fun _ _ _ => Nat.zero_le _)).trans_eq hsum
        have h2 : ∑ i ∈ Finset.range a, (if i = 0 then a else 1) ≤ ∑ i ∈ Finset.range a, shapePart shape i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          split_ifs with h0
          · subst h0; exact le_rfl
          · exact hge1 i hi
        have hcalc : ∑ i ∈ Finset.range a, (if i = 0 then a else 1) = a + (a - 1) := by
          have hsplit : Finset.range a = insert 0 (Finset.Ico 1 a) := by
            ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_insert (by simp), if_pos rfl,
              Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by rw [Finset.mem_Ico] at hi; rw [if_neg (by omega)]),
              Finset.sum_const, Nat.card_Ico]
          ring
        omega
    refine ⟨k, hk_long, ?_⟩
    intro p hkp
    unfold myEntry
    have hp_decomp : p.parts = k ::ₘ (p.parts.erase k) := (Multiset.cons_erase hkp).symm
    rw [hp_decomp, Multiset.map_cons, Multiset.prod_cons, mul_comm,
        betaCoeff_mul_psum (betaSet shape) (betaSet_card shape) (isSymm_psum_prod n _) (p.parts_pos hkp)]
    apply Finset.sum_eq_zero
    intro x hx
    exfalso
    simp only [Finset.mem_filter] at hx
    obtain ⟨hxB, hkx, hynm⟩ := hx
    have hxlt : x < 2 * n := Finset.mem_range.mp (betaSet_subset_range shape hxB)
    have hylt : x - k < 2 * n := by omega
    have hzB : 2 * n - 1 - (x - k) ∈ betaSet shape := by
      have : x - k ∉ revCompl n (betaSet shape) := hbeta_self ▸ hynm
      rw [mem_revCompl_iff _ hylt, not_not] at this
      exact this
    obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨iz, _, hiz⟩ := Finset.mem_image.mp hzB
    have hk_eq : k = beta shape ix + beta shape iz - (2 * n - 1) := by
      have h1 : beta shape ix < 2 * n := hxlt
      omega
    have hβ0 : beta shape ⟨0, by omega⟩ = a + n - 1 := by
      unfold beta; dsimp [a]; omega
    have hβ1 : beta shape ⟨1, by omega⟩ = b + n - 2 := by
      unfold beta; dsimp [b]; omega
    have hk_ge : 2 * n / 3 ≤ k := hk_long.1
    by_cases hix0 : ix.1 = 0
    · by_cases hiz0 : iz.1 = 0
      · have h1 : beta shape ix = a + n - 1 := by
          have : ix = ⟨0, by omega⟩ := Fin.ext hix0
          rw [this, hβ0]
        have h2 : beta shape iz = a + n - 1 := by
          have : iz = ⟨0, by omega⟩ := Fin.ext hiz0
          rw [this, hβ0]
        rw [h1, h2] at hk_eq
        omega
      · have h1 : beta shape ix = a + n - 1 := by
          have : ix = ⟨0, by omega⟩ := Fin.ext hix0
          rw [this, hβ0]
        have h2 : beta shape iz ≤ b + n - 2 := by
          have := (beta_strictAnti shape).antitone (show (⟨1, by omega⟩ : Fin n) ≤ iz from by
            change 1 ≤ iz.1; omega)
          rwa [hβ1] at this
        omega
    · have h1 : beta shape ix ≤ b + n - 2 := by
        have := (beta_strictAnti shape).antitone (show (⟨1, by omega⟩ : Fin n) ≤ ix from by
          change 1 ≤ ix.1; omega)
        rwa [hβ1] at this
      have h2 : beta shape iz ≤ a + n - 1 := by
        have := (beta_strictAnti shape).antitone (show (⟨0, by omega⟩ : Fin n) ≤ iz from Nat.zero_le _)
        rwa [hβ0] at this
      omega

/-! ### Module 4A: Big-parts collapse (`shortLocal`, `rough`), `sytCount`, and hook-path inequality -/

/-- Excess (partition weight) of a `Finset ℕ` of cardinality `n`: `∑ S - ∑ range n`. -/
def excess (n : ℕ) (S : Finset ℕ) : ℕ :=
  S.sum id - (Finset.range n).sum id

lemma descVec_ge {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (i : Fin n) :
    n - 1 - i.1 ≤ descVec S hS i := by
  have haux : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.1 = d → d ≤ descVec S hS i := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.zero_le _
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < n := by omega
      have hnext : d ≤ descVec S hS ⟨i.1 + 1, hlt⟩ := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      have hanti : descVec S hS ⟨i.1 + 1, hlt⟩ < descVec S hS i :=
        descVec_strictAnti S hS (Fin.mk_lt_mk.mpr (by omega))
      omega
  exact haux (n - 1 - i.1) i rfl

lemma sum_id_eq_sum_descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    S.sum id = ∑ i : Fin n, descVec S hS i := by
  conv_lhs => rw [← image_descVec S hS]
  rw [Finset.sum_image (fun a _ b _ h => (descVec_strictAnti S hS).injective h)]
  rfl

lemma sum_range_id_rev (n : ℕ) :
    (Finset.range n).sum id = ∑ i : Fin n, (n - 1 - i.1) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]; omega)

lemma sum_range_le_sum {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    (Finset.range n).sum id ≤ S.sum id := by
  rw [sum_id_eq_sum_descVec S hS, sum_range_id_rev n]
  exact Finset.sum_le_sum (fun i _ => descVec_ge S hS i)

lemma excess_eq_zero_iff {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    excess n S = 0 ↔ S = Finset.range n := by
  unfold excess
  have hle := sum_range_le_sum S hS
  constructor
  · intro h0
    have heq : S.sum id = (Finset.range n).sum id := by omega
    rw [sum_id_eq_sum_descVec S hS, sum_range_id_rev n] at heq
    have hall : ∀ i : Fin n, descVec S hS i = n - 1 - i.1 := by
      intro i
      by_contra hne
      have hgt : n - 1 - i.1 < descVec S hS i := lt_of_le_of_ne (descVec_ge S hS i) (Ne.symm hne)
      have hlt := Finset.sum_lt_sum (fun j _ => descVec_ge S hS j) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    rw [← image_descVec S hS]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, hall]
    constructor
    · rintro ⟨i, rfl⟩; omega
    · intro hx; exact ⟨⟨n - 1 - x, by omega⟩, by dsimp; omega⟩
  · rintro rfl; simp

lemma sum_insert_erase_sub {S : Finset ℕ} {a k : ℕ} (ha : a ∈ S) (hka : k ≤ a) (hnm : a - k ∉ S) :
    (insert (a - k) (S.erase a)).sum id + k = S.sum id := by
  have hnm' : a - k ∉ S.erase a := fun h => hnm (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnm']
  change a - k + (S.erase a).sum id + k = S.sum id
  have hsum := Finset.add_sum_erase S id ha
  change a + (S.erase a).sum id = S.sum id at hsum
  omega

lemma card_insert_erase_sub {S : Finset ℕ} {a k : ℕ} (ha : a ∈ S) (_hk : 0 < k) (hnm : a - k ∉ S) :
    (insert (a - k) (S.erase a)).card = S.card := by
  have hnm' : a - k ∉ S.erase a := fun h => hnm (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hnm', Finset.card_erase_of_mem ha]
  have : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

lemma excess_insert_erase_sub {n : ℕ} {S : Finset ℕ} (hS : S.card = n) {a k : ℕ}
    (ha : a ∈ S) (hk : 0 < k) (hka : k ≤ a) (hnm : a - k ∉ S) :
    excess n (insert (a - k) (S.erase a)) + k = excess n S := by
  have hS' : (insert (a - k) (S.erase a)).card = n := (card_insert_erase_sub ha hk hnm).trans hS
  have hle1 := sum_range_le_sum S hS
  have hle2 := sum_range_le_sum _ hS'
  have hsum := sum_insert_erase_sub ha hka hnm
  unfold excess
  omega

lemma mem_le_excess_add {n : ℕ} {S : Finset ℕ} (hS : S.card = n) {x : ℕ} (hx : x ∈ S) :
    x ≤ n - 1 + excess n S := by
  rw [← image_descVec S hS] at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have hdiff : descVec S hS i - (n - 1 - i.1) ≤ ∑ j : Fin n, (descVec S hS j - (n - 1 - j.1)) :=
    Finset.single_le_sum (f := fun j : Fin n => descVec S hS j - (n - 1 - j.1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsum_diff : (∑ j : Fin n, (descVec S hS j - (n - 1 - j.1))) + ∑ j : Fin n, (n - 1 - j.1) =
      ∑ j : Fin n, descVec S hS j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have := descVec_ge S hS j
    omega
  unfold excess
  rw [sum_id_eq_sum_descVec S hS, sum_range_id_rev n]
  have := descVec_ge S hS i
  omega

/-- Big-parts collapse lemma: peeling parts `> r` from `insert L B_rest` only ever acts on `L`. -/
lemma betaCoeff_big_collapse {n : ℕ} {B_rest : Finset ℕ} (hBcard : B_rest.card = n - 1)
    (hn : 1 ≤ n) {μ₀ ℓ r : ℕ} (hμℓ : μ₀ + ℓ ≤ r + 1)
    (hmax : ∀ x ∈ B_rest, x ≤ μ₀ + n - 2)
    (hlow : Finset.range (n - 1 - ℓ) ⊆ B_rest)
    (big : Multiset ℕ) (hbig : ∀ k ∈ big, r < k)
    (P : MvPolynomial (Fin n) ℤ) (hP : IsSymm P) :
    ∀ L : ℕ, L ∉ B_rest →
      betaCoeff n (insert L B_rest) (P * (big.map (psum n)).prod) =
        if big = 0 then betaCoeff n (insert L B_rest) P
        else if big.sum ≤ L ∧ L - big.sum ∉ B_rest then
          (-1 : ℤ) ^ ((B_rest.filter (fun b => L - big.sum < b ∧ b < L)).card) *
            betaCoeff n (insert (L - big.sum) B_rest) P
        else 0 := by
  induction big using Multiset.induction_on with
  | empty =>
    intro L _
    simp
  | cons k s ih =>
    intro L hLnm
    have hk : r < k := hbig k (Multiset.mem_cons_self _ _)
    have hk_pos : 0 < k := by omega
    have hs : ∀ j ∈ s, r < j := fun j hj => hbig j (Multiset.mem_cons_of_mem hj)
    have hcard : (insert L B_rest).card = n := by
      rw [Finset.card_insert_of_notMem hLnm, hBcard]; omega
    have hmul_eq : P * ((k ::ₘ s).map (psum n)).prod =
        (P * (s.map (psum n)).prod) * psum n k := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hmul_eq, betaCoeff_mul_psum (insert L B_rest) hcard (isSymm_mul hP (isSymm_psum_prod n s)) hk_pos]
    -- No element of B_rest can pass `k ≤ a ∧ a - k ∉ insert L B_rest`
    have hno_rest : ∀ x ∈ B_rest, ¬ (k ≤ x ∧ x - k ∉ insert L B_rest) := by
      intro x hx ⟨hkx, hnm⟩
      apply hnm
      apply Finset.mem_insert_of_mem
      apply hlow
      rw [Finset.mem_range]
      have hxle := hmax x hx
      omega
    have hfilt : (insert L B_rest).filter (fun a => k ≤ a ∧ a - k ∉ insert L B_rest) =
        if k ≤ L ∧ L - k ∉ B_rest then {L} else ∅ := by
      ext a
      by_cases hcond : k ≤ L ∧ L - k ∉ B_rest
      · rw [if_pos hcond, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | haB, hka, hanm⟩
          · rfl
          · exact absurd ⟨hka, hanm⟩ (hno_rest a haB)
        · rintro rfl
          refine ⟨Or.inl rfl, hcond.1, ?_⟩
          rw [Finset.mem_insert]
          rintro (heq | hmem)
          · omega
          · exact hcond.2 hmem
      · rw [if_neg hcond, Finset.mem_filter, Finset.mem_insert]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨rfl | haB, hka, hanm⟩
        · exact hcond ⟨hka, fun h => hanm (Finset.mem_insert_of_mem h)⟩
        · exact hno_rest a haB ⟨hka, hanm⟩
    rw [hfilt, if_neg Multiset.cons_ne_zero]
    by_cases hcond : k ≤ L ∧ L - k ∉ B_rest
    · rw [if_pos hcond, Finset.sum_singleton, Finset.erase_insert hLnm]
      have hmid_L : ((insert L B_rest).filter (fun b => L - k < b ∧ b < L)).card =
          (B_rest.filter (fun b => L - k < b ∧ b < L)).card := by
        congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hb, h1, h2⟩
          · omega
          · exact ⟨hb, h1, h2⟩
        · rintro ⟨hb, h1, h2⟩; exact ⟨Or.inr hb, h1, h2⟩
      rw [hmid_L, ih hs (L - k) hcond.2]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, hcond.1, hcond.2,
          not_false_eq_true, and_self, ↓reduceIte]
      · rw [if_neg hs0]
        simp only [Multiset.sum_cons]
        have hs_gt : r < s.sum := by
          obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hs0
          have hjr := hs j hj
          have hle := Multiset.single_le_sum (fun x _ => Nat.zero_le x) j hj
          omega
        by_cases hcond2 : s.sum ≤ L - k ∧ L - k - s.sum ∉ B_rest
        · rw [if_pos hcond2]
          have hcond_all : k + s.sum ≤ L ∧ L - (k + s.sum) ∉ B_rest := by
            refine ⟨by omega, ?_⟩
            rw [show L - (k + s.sum) = L - k - s.sum by omega]
            exact hcond2.2
          rw [if_pos hcond_all, show L - k - s.sum = L - (k + s.sum) by omega]
          have hadd_card :
              (B_rest.filter (fun b => L - k < b ∧ b < L)).card +
              (B_rest.filter (fun b => L - (k + s.sum) < b ∧ b < L - k)).card =
              (B_rest.filter (fun b => L - (k + s.sum) < b ∧ b < L)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext b
              simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩) <;> exact ⟨hb, by omega, by omega⟩
              · rintro ⟨hb, h1, h2⟩
                have hne : b ≠ L - k := fun e => hcond.2 (e ▸ hb)
                by_cases hlt : L - k < b
                · exact Or.inl ⟨hb, hlt, h2⟩
                · exact Or.inr ⟨hb, h1, by omega⟩
            · rw [Finset.disjoint_left]; intro b hb1 hb2
              simp only [Finset.mem_filter] at hb1 hb2; omega
          rw [← mul_assoc, ← pow_add, hadd_card]
        · rw [if_neg hcond2, mul_zero]
          have hnot_all : ¬ (k + s.sum ≤ L ∧ L - (k + s.sum) ∉ B_rest) := by
            rintro ⟨h1, h2⟩
            exact hcond2 ⟨by omega, by rwa [show L - k - s.sum = L - (k + s.sum) by omega]⟩
          rw [if_neg hnot_all]
    · rw [if_neg hcond, Finset.sum_empty]
      -- Show RHS is also 0
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        rw [if_neg hcond]
      · have hs_gt : r < s.sum := by
          obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hs0
          have hjr := hs j hj
          have hle := Multiset.single_le_sum (fun x _ => Nat.zero_le x) j hj
          omega
        have hnot_all : ¬ ((k ::ₘ s).sum ≤ L ∧ L - (k ::ₘ s).sum ∉ B_rest) := by
          simp only [Multiset.sum_cons]
          rintro ⟨hle, hnm⟩
          have hmem : L - k ∈ B_rest := by
            by_contra hnm2; exact hcond ⟨by omega, hnm2⟩
          have hle_max := hmax (L - k) hmem
          apply hnm
          apply hlow
          rw [Finset.mem_range]
          omega
        rw [if_neg hnot_all]

/-- Geometric properties of `B_rest = (betaSet shape).erase (beta shape 0)` for small `rowDefect`. -/
lemma betaRest_props {n : ℕ} (hn : 4 ≤ n) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup) (hr_le : n - shape.parts.sup ≤ n / 4) :
    let r := n - shape.parts.sup
    let l₀ := beta shape ⟨0, by omega⟩
    let B_rest := (betaSet shape).erase l₀
    let ℓ := shape.parts.card - 1
    let μ₀ := shapePart shape 1
    l₀ = 2 * n - 1 - r ∧
    l₀ ∉ B_rest ∧
    insert l₀ B_rest = betaSet shape ∧
    B_rest.card = n - 1 ∧
    μ₀ + ℓ ≤ r + 1 ∧
    (∀ x ∈ B_rest, x ≤ μ₀ + n - 2) ∧
    (∀ x ∈ B_rest, x ≤ r + n - 2) ∧
    Finset.range (n - 1 - ℓ) ⊆ B_rest ∧
    excess (n - 1) B_rest = r ∧
    (n - 1 - r ∈ B_rest ∨ n - r ∈ B_rest) := by
  intro r l₀ B_rest ℓ μ₀
  have hsup_le : shape.parts.sup ≤ n := Multiset.sup_le.mpr (fun a ha => by
    have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) a ha
    rw [shape.parts_sum] at this; exact this)
  have hsp0 : shapePart shape 0 = n - r := by
    rw [shapePart_zero_eq_sup]; omega
  have hl₀_eq : l₀ = 2 * n - 1 - r := by
    unfold l₀ beta; dsimp; rw [hsp0]; omega
  have hl₀_mem : l₀ ∈ betaSet shape := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl₀_nm : l₀ ∉ B_rest := Finset.notMem_erase _ _
  have hins : insert l₀ B_rest = betaSet shape := Finset.insert_erase hl₀_mem
  have hBcard : B_rest.card = n - 1 := by
    rw [Finset.card_erase_of_mem hl₀_mem, betaSet_card]
  have hsum_tail : ∑ i ∈ Finset.Ico 1 n, shapePart shape i = r := by
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsum := shapePart_sum shape
    rw [hsplit, Finset.sum_insert (by simp), hsp0] at hsum
    omega
  have hcard_ge2 : 2 ≤ shape.parts.card := by
    by_contra hlt
    have hzero : ∀ i ∈ Finset.Ico 1 n, shapePart shape i = 0 := fun i hi => by
      rw [Finset.mem_Ico] at hi
      exact shapePart_eq_zero_of_ge_card shape (by omega)
    rw [Finset.sum_eq_zero hzero] at hsum_tail
    omega
  have hℓ_le_r : ℓ ≤ r := by
    have hsub : Finset.Ico 1 shape.parts.card ⊆ Finset.Ico 1 n := by
      intro i hi; rw [Finset.mem_Ico] at hi ⊢; exact ⟨hi.1, lt_of_lt_of_le hi.2 (shape_card_le shape)⟩
    have h1 : ∑ i ∈ Finset.Ico 1 shape.parts.card, 1 ≤ ∑ i ∈ Finset.Ico 1 shape.parts.card, shapePart shape i :=
      Finset.sum_le_sum (fun i hi => shapePart_pos_of_lt_card shape (Finset.mem_Ico.mp hi).2)
    have h2 : ∑ i ∈ Finset.Ico 1 shape.parts.card, shapePart shape i ≤ ∑ i ∈ Finset.Ico 1 n, shapePart shape i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h1
    omega
  have hμℓ : μ₀ + ℓ ≤ r + 1 := by
    have hsub : Finset.Ico 1 shape.parts.card ⊆ Finset.Ico 1 n := by
      intro i hi; rw [Finset.mem_Ico] at hi ⊢; exact ⟨hi.1, lt_of_lt_of_le hi.2 (shape_card_le shape)⟩
    have hsplit : Finset.Ico 1 shape.parts.card = insert 1 (Finset.Ico 2 shape.parts.card) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : ∑ i ∈ Finset.Ico 1 shape.parts.card, shapePart shape i ≤ r :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq hsum_tail
    rw [hsplit, Finset.sum_insert (by simp)] at h2
    have h3 : ∑ i ∈ Finset.Ico 2 shape.parts.card, 1 ≤ ∑ i ∈ Finset.Ico 2 shape.parts.card, shapePart shape i :=
      Finset.sum_le_sum (fun i hi => shapePart_pos_of_lt_card shape (Finset.mem_Ico.mp hi).2)
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h3
    dsimp [μ₀, ℓ]; omega
  have hmax : ∀ x ∈ B_rest, x ≤ μ₀ + n - 2 := by
    intro x hx
    obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
    have hi0 : i.1 ≠ 0 := fun h0 => hne (by congr 1; exact Fin.ext h0)
    have hle := (beta_strictAnti shape).antitone (show (⟨1, by omega⟩ : Fin n) ≤ i from by
      change 1 ≤ i.1; omega)
    have hβ1 : beta shape ⟨1, by omega⟩ = μ₀ + n - 2 := by
      unfold beta; dsimp [μ₀]; omega
    omega
  have hmax_r : ∀ x ∈ B_rest, x ≤ r + n - 2 := fun x hx => by
    have := hmax x hx; dsimp [ℓ] at hμℓ; omega
  have hlow : Finset.range (n - 1 - ℓ) ⊆ B_rest := by
    intro x hx
    rw [Finset.mem_range] at hx
    let i : Fin n := ⟨n - 1 - x, by omega⟩
    have hi_ge : shape.parts.card ≤ i.1 := by dsimp [i, ℓ]; omega
    have hβi : beta shape i = x := by
      unfold beta
      rw [shapePart_eq_zero_of_ge_card shape hi_ge]
      dsimp [i]; omega
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hβi⟩⟩
    omega
  have hexcess : excess (n - 1) B_rest = r := by
    have hsum_all : (betaSet shape).sum id = (Finset.range n).sum id + n := by
      rw [betaSet, Finset.sum_image (fun a _ b _ hab => (beta_strictAnti shape).injective hab)]
      simp only [id_eq, beta]
      rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (shapePart shape), shapePart_sum,
          ← sum_range_id_rev n, add_comm]
      rfl
    have hsum_B : B_rest.sum id + l₀ = (betaSet shape).sum id := by
      have h1 := Finset.add_sum_erase (betaSet shape) id hl₀_mem
      change l₀ + B_rest.sum id = (betaSet shape).sum id at h1
      omega
    have hrange_succ : (Finset.range n).sum id = (Finset.range (n - 1)).sum id + (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, Finset.sum_range_succ]
      simp
    unfold excess
    omega
  have hor : n - 1 - r ∈ B_rest ∨ n - r ∈ B_rest := by
    by_cases h0 : n - 1 - r ∈ B_rest
    · exact Or.inl h0
    · right
      have hℓ_ge : r ≤ ℓ := by
        by_contra hlt
        exact h0 (hlow (Finset.mem_range.mpr (by omega)))
      have hℓ_eq : ℓ = r := by omega
      have hsp_r : shapePart shape r = 1 := by
        have hpos_r : 1 ≤ shapePart shape r := shapePart_pos_of_lt_card shape (by dsimp [ℓ] at hℓ_eq; omega)
        by_contra hne
        have hge2 : 2 ≤ shapePart shape r := by omega
        have hsub : Finset.Ico 1 (r + 1) ⊆ Finset.Ico 1 n := by
          intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        have hsum1 : ∑ i ∈ Finset.Ico 1 (r + 1), shapePart shape i ≤ r :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq hsum_tail
        have hsplit : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at hsum1
        have hrest_ge : ∑ i ∈ Finset.Ico 1 r, 1 ≤ ∑ i ∈ Finset.Ico 1 r, shapePart shape i :=
          Finset.sum_le_sum (fun i hi => shapePart_pos_of_lt_card shape (by
            rw [Finset.mem_Ico] at hi; dsimp [ℓ] at hℓ_eq; omega))
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hrest_ge
        omega
      let ir : Fin n := ⟨r, by omega⟩
      have hβr : beta shape ir = n - r := by
        unfold beta; dsimp [ir]; rw [hsp_r]; omega
      rw [Finset.mem_erase]
      exact ⟨by omega, Finset.mem_image.mpr ⟨ir, Finset.mem_univ _, hβr⟩⟩
  exact ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, hmax_r, hlow, hexcess, hor⟩

/-- Part 2a: `shortLocal` for `0 < rowDefect shape ≤ d`. -/
lemma part2_shortLocal {n d : ℕ} (hn : 4 ≤ n) (hd : d ≤ n / 4) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup) (hr_le : n - shape.parts.sup ≤ d)
    (p q : n.Partition) (hagree : ∀ k ≤ d, p.parts.count k = q.parts.count k) :
    myEntry shape p = myEntry shape q := by
  have ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, _, hlow, _, _⟩ :=
    betaRest_props hn shape hr_pos (hr_le.trans hd)
  let r := n - shape.parts.sup
  let l₀ := beta shape ⟨0, by omega⟩
  let B_rest := (betaSet shape).erase l₀
  have hfilter_eq : p.parts.filter (· ≤ d) = q.parts.filter (· ≤ d) := by
    ext k
    simp only [Multiset.count_filter]
    by_cases hkd : k ≤ d
    · rw [if_pos hkd, if_pos hkd, hagree k hkd]
    · rw [if_neg hkd, if_neg hkd]
  have hformula : ∀ t : n.Partition,
      let small := t.parts.filter (· ≤ d)
      let big := t.parts.filter (fun k => ¬ k ≤ d)
      myEntry shape t =
        if small.sum = n then betaCoeff n (insert l₀ B_rest) (small.map (psum n)).prod
        else if n - small.sum ≤ l₀ ∧ l₀ - (n - small.sum) ∉ B_rest then
          (-1 : ℤ) ^ ((B_rest.filter (fun b => l₀ - (n - small.sum) < b ∧ b < l₀)).card) *
            betaCoeff n (insert (l₀ - (n - small.sum)) B_rest) (small.map (psum n)).prod
        else 0 := by
    intro t small big
    unfold myEntry
    have hsplit : t.parts = small + big := (Multiset.filter_add_not (· ≤ d) t.parts).symm
    have hsum_eq : small.sum + big.sum = n := by
      have := congrArg Multiset.sum hsplit
      rw [Multiset.sum_add, t.parts_sum] at this
      exact this.symm
    have hbig_gt : ∀ k ∈ big, r < k := by
      intro k hk
      have hnot := (Multiset.mem_filter.mp hk).2
      omega
    rw [← hins, hsplit, Multiset.map_add, Multiset.prod_add,
        betaCoeff_big_collapse hBcard (by omega) hμℓ hmax hlow big hbig_gt _ (isSymm_psum_prod n small) l₀ hl₀_nm]
    have hbig0_iff : big = 0 ↔ small.sum = n := by
      constructor
      · intro h; simp [h] at hsum_eq; exact hsum_eq
      · intro h
        by_contra hne
        obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
        have hk_pos : 0 < k := t.parts_pos (Multiset.mem_filter.mp hk).1
        have hle := Multiset.single_le_sum (fun x _ => Nat.zero_le x) k hk
        omega
    have hbig_sum : big.sum = n - small.sum := by omega
    by_cases h0 : big = 0
    · rw [if_pos h0, if_pos (hbig0_iff.mp h0)]
    · rw [if_neg h0, if_neg (mt hbig0_iff.mpr h0), hbig_sum]
  rw [hformula p, hformula q, hfilter_eq]

/-- Part 2c: existence of `b ≤ 1` such that `rough d b p → myEntry shape p = 0`. -/
lemma part2_rough {n d : ℕ} (hn : 4 ≤ n) (hd : d ≤ n / 4) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup) (hr_le : n - shape.parts.sup ≤ d) :
    ∃ b ≤ 1, ∀ p : n.Partition,
      (p.parts.count 1 = b ∧ ∀ k, 2 ≤ k → k ≤ d → p.parts.count k = 0) →
      myEntry shape p = 0 := by
  have ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, _, hlow, _, hor⟩ :=
    betaRest_props hn shape hr_pos (hr_le.trans hd)
  let r := n - shape.parts.sup
  let l₀ := beta shape ⟨0, by omega⟩
  let B_rest := (betaSet shape).erase l₀
  have hrough_eval : ∀ (b : ℕ) (p : n.Partition), b ≤ 1 →
      (p.parts.count 1 = b ∧ ∀ k, 2 ≤ k → k ≤ d → p.parts.count k = 0) →
      n - 1 - r + b ∈ B_rest → myEntry shape p = 0 := by
    intro b p hb ⟨hc1, hc2⟩ hmem
    unfold myEntry
    let small := p.parts.filter (· ≤ d)
    let big := p.parts.filter (fun k => ¬ k ≤ d)
    have hsplit : p.parts = small + big := (Multiset.filter_add_not (· ≤ d) p.parts).symm
    have hsmall_eq : small = Multiset.replicate b 1 := by
      ext k
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hk1 : k = 1
      · subst hk1
        by_cases h1d : 1 ≤ d
        · simp [h1d, hc1]
        · omega
      · rw [if_neg (Ne.symm hk1)]
        by_cases hkd : k ≤ d
        · rw [if_pos hkd]
          by_cases hk0 : k = 0
          · subst hk0; exact Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl 0 (p.parts_pos h))
          · exact hc2 k (by omega) hkd
        · rw [if_neg hkd]
    have hsmall_sum : small.sum = b := by rw [hsmall_eq]; simp
    have hbig_sum : big.sum = n - b := by
      have := congrArg Multiset.sum hsplit
      rw [Multiset.sum_add, p.parts_sum, hsmall_sum] at this
      omega
    have hbig_ne : big ≠ 0 := by intro h0; simp [h0] at hbig_sum; omega
    have hbig_gt : ∀ k ∈ big, r < k := fun k hk => by
      have := (Multiset.mem_filter.mp hk).2; omega
    rw [← hins, hsplit, Multiset.map_add, Multiset.prod_add,
        betaCoeff_big_collapse hBcard (by omega) hμℓ hmax hlow big hbig_gt _ (isSymm_psum_prod n small) l₀ hl₀_nm,
        if_neg hbig_ne, hbig_sum]
    have htarget : l₀ - (n - b) = n - 1 - r + b := by omega
    rw [htarget]
    rw [if_neg (fun hc => hc.2 hmem)]
  rcases hor with h0 | h1
  · exact ⟨0, by omega, fun p hp => hrough_eval 0 p (by omega) hp (by rw [add_zero]; exact h0)⟩
  · exact ⟨1, by omega, fun p hp => hrough_eval 1 p (by omega) hp (by
      rw [show n - 1 - r + 1 = n - r by omega]; exact h1)⟩

/-- Number of Standard Young Tableaux of beta-set `S` (size `n`), defined recursively on `excess n S`. -/
def sytCount (n : ℕ) (S : Finset ℕ) : ℕ :=
  if hS : S.card = n then
    if h0 : excess n S = 0 then 1
    else ∑ a ∈ (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S)).attach,
      have : excess n (insert (a.1 - 1) (S.erase a.1)) < excess n S := by
        have hm := Finset.mem_filter.mp a.2
        have heq := excess_insert_erase_sub hS hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
        omega
      sytCount n (insert (a.1 - 1) (S.erase a.1))
  else 0
termination_by excess n S

lemma sytCount_eq_one_of_zero {n : ℕ} {S : Finset ℕ} (hS : S.card = n) (h0 : excess n S = 0) :
    sytCount n S = 1 := by
  rw [sytCount, dif_pos hS, dif_pos h0]

lemma sytCount_eq_sum {n : ℕ} {S : Finset ℕ} (hS : S.card = n) (h0 : excess n S ≠ 0) :
    sytCount n S = ∑ a ∈ S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S),
      sytCount n (insert (a - 1) (S.erase a)) := by
  rw [sytCount, dif_pos hS, dif_neg h0]
  rw [Finset.sum_attach (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S))
    (fun a => sytCount n (insert (a - 1) (S.erase a)))]

lemma betaCoeff_pow_psum_one {n : ℕ} (q : ℕ) :
    ∀ S : Finset ℕ, S.card = n → excess n S = q →
      betaCoeff n S ((psum n 1) ^ q) = (sytCount n S : ℤ) := by
  induction q with
  | zero =>
    intro S hS h0
    rw [pow_zero, betaCoeff_one S hS, sytCount_eq_one_of_zero hS h0,
        if_pos ((excess_eq_zero_iff S hS).mp h0)]
    rfl
  | succ q ih =>
    intro S hS hq
    rw [pow_succ, betaCoeff_mul_psum S hS (by
      have : (psum n 1) ^ q = ((Multiset.replicate q 1).map (psum n)).prod := by simp
      rw [this]; exact isSymm_psum_prod n _) (by decide : 0 < 1)]
    rw [sytCount_eq_sum hS (by omega), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hm := Finset.mem_filter.mp ha
    have hmid : (S.filter (fun b => a - 1 < b ∧ b < a)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _; omega
    rw [hmid, pow_zero, one_mul]
    have hS' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hS
    have hex' := excess_insert_erase_sub hS hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
    exact ih _ hS' (by omega)

lemma sytCount_pos {n : ℕ} (q : ℕ) :
    ∀ S : Finset ℕ, S.card = n → excess n S = q → 0 < sytCount n S := by
  induction q with
  | zero =>
    intro S hS h0
    rw [sytCount_eq_one_of_zero hS h0]; decide
  | succ q ih =>
    intro S hS hq
    rw [sytCount_eq_sum hS (by omega)]
    -- Since S ≠ range n, there is a minimal element in S \ range n (or any a ∈ S with a ≥ 1, a - 1 ∉ S)
    have hne : S ≠ Finset.range n := fun h => by
      have := (excess_eq_zero_iff S hS).mpr h; omega
    have hne_diff : (Finset.range n \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.eq_of_subset_of_card_le hempty (by rw [Finset.card_range, hS])).symm
    -- Take the smallest element m ∈ S with m > min(range n \ S)
    let y := (Finset.range n \ S).min' hne_diff
    have hy_mem : y ∈ Finset.range n \ S := Finset.min'_mem _ _
    have hy_nm : y ∉ S := (Finset.mem_sdiff.mp hy_mem).2
    have hgt_ne : (S.filter (fun x => y < x)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      have hsub : S ⊆ Finset.range y := by
        intro x hx
        rw [Finset.mem_range]
        have hnot := hempty hx
        have hne_xy : x ≠ y := fun e => hy_nm (e ▸ hx)
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range, hS] at hc
      have hylt : y < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hy_mem).1
      omega
    let a := (S.filter (fun x => y < x)).min' hgt_ne
    have ha_f : a ∈ S.filter (fun x => y < x) := Finset.min'_mem _ _
    have haS : a ∈ S := (Finset.mem_filter.mp ha_f).1
    have hay : y < a := (Finset.mem_filter.mp ha_f).2
    have ha_nm : a - 1 ∉ S := by
      intro hmem
      by_cases h1 : a - 1 = y
      · exact hy_nm (h1 ▸ hmem)
      · have hle := Finset.min'_le (S.filter (fun x => y < x)) (a - 1)
          (Finset.mem_filter.mpr ⟨hmem, by omega⟩)
        omega
    have ha_good : a ∈ S.filter (fun x => 1 ≤ x ∧ x - 1 ∉ S) :=
      Finset.mem_filter.mpr ⟨haS, by omega, ha_nm⟩
    have hS' := (card_insert_erase_sub haS (by decide : 0 < 1) ha_nm).trans hS
    have hex' := excess_insert_erase_sub hS haS (by decide : 0 < 1) (by omega) ha_nm
    have hpos_a := ih _ hS' (by omega)
    exact lt_of_lt_of_le hpos_a
      (Finset.single_le_sum (f := fun x => sytCount n (insert (x - 1) (S.erase x)))
        (fun _ _ => Nat.zero_le _) ha_good)

/-- Valid single-box removal paths of length `k` starting from `S`. -/
def sytPaths (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 =>
    (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S)).biUnion
      (fun a => (sytPaths (insert (a - 1) (S.erase a)) k).image (List.cons a))

/-- Applying a sequence of single-box decrements to `S`. -/
def applyPath (S : Finset ℕ) : List ℕ → Finset ℕ
  | [] => S
  | a :: rest => applyPath (insert (a - 1) (S.erase a)) rest

lemma applyPath_append (S : Finset ℕ) (p q : List ℕ) :
    applyPath S (p ++ q) = applyPath (applyPath S p) q := by
  induction p generalizing S with
  | nil => rfl
  | cons a rest ih => exact ih _

lemma sytPaths_append {S : Finset ℕ} {k₁ k₂ : ℕ} {p q : List ℕ}
    (hp : p ∈ sytPaths S k₁) (hq : q ∈ sytPaths (applyPath S p) k₂) :
    p ++ q ∈ sytPaths S (k₁ + k₂) := by
  induction k₁ generalizing S p with
  | zero =>
    simp only [sytPaths, Finset.mem_singleton] at hp
    subst hp
    simpa [applyPath] using hq
  | succ k₁ ih =>
    simp only [sytPaths, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨a, ha, p', hp', rfl⟩ := hp
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, List.cons_append]
    simp only [sytPaths, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨a, ha, p' ++ q, ih hp' hq, rfl⟩

lemma sytCount_eq_sum_paths {n : ℕ} (k : ℕ) :
    ∀ S : Finset ℕ, S.card = n → k ≤ excess n S →
      sytCount n S = ∑ p ∈ sytPaths S k, sytCount n (applyPath S p) := by
  induction k with
  | zero =>
    intro S _ _
    simp [sytPaths, applyPath]
  | succ k ih =>
    intro S hS hk
    rw [sytCount_eq_sum hS (by omega), sytPaths, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro a ha
      have hm := Finset.mem_filter.mp ha
      have hS' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hS
      have hex' := excess_insert_erase_sub hS hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      exact ih _ hS' (by omega)
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hab (List.cons.inj heq).1.symm

/-- Decrementing a single element `c` step-by-step down to `b` (`c > b`), when `(b, c) ∩ S = ∅`. -/
def downPath (c : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => c :: downPath (c - 1) d

lemma downPath_spec (d : ℕ) :
    ∀ (S : Finset ℕ) (c : ℕ), c ∈ S → d ≤ c →
      (∀ x, c - d ≤ x → x < c → x ∉ S) →
      downPath c d ∈ sytPaths S d ∧
      applyPath S (downPath c d) = insert (c - d) (S.erase c) := by
  induction d with
  | zero =>
    intro S c hc _ _
    simp [downPath, sytPaths, applyPath, Finset.insert_erase hc]
  | succ d ih =>
    intro S c hc hle hfree
    have hcm1 : c - 1 ∉ S := hfree (c - 1) (by omega) (by omega)
    set S₁ := insert (c - 1) (S.erase c)
    have hstep : c ∈ S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S) :=
      Finset.mem_filter.mpr ⟨hc, by omega, hcm1⟩
    have hih := ih S₁ (c - 1) (Finset.mem_insert_self _ _) (by omega) (fun x hx1 hx2 hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · omega
      · exact hfree x (by omega) (by omega) (Finset.mem_of_mem_erase hmem'))
    constructor
    · simp only [downPath, sytPaths, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨c, hstep, downPath (c - 1) d, hih.1, rfl⟩
    · simp only [downPath, applyPath]
      rw [hih.2]
      have her : S₁.erase (c - 1) = S.erase c :=
        Finset.erase_insert (fun h => hcm1 (Finset.mem_of_mem_erase h))
      rw [her, show c - 1 - d = c - (d + 1) by omega]

/-- Existence of a valid `k`-step single-box removal path realizing any `k`-rim hook `a ↦ a - k`. -/
lemma exists_hookPath (k : ℕ) :
    ∀ (S : Finset ℕ) (a : ℕ), a ∈ S → k ≤ a → a - k ∉ S →
      ∃ p ∈ sytPaths S k, applyPath S p = insert (a - k) (S.erase a) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S a ha hka hnm
    by_cases hk0 : k = 0
    · subst hk0; exact absurd (by simpa using ha) hnm
    let b := a - k
    have hgt_ne : (S.filter (fun x => b < x)).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨ha, by dsimp [b]; omega⟩⟩
    let c := (S.filter (fun x => b < x)).min' hgt_ne
    have hc_f : c ∈ S.filter (fun x => b < x) := Finset.min'_mem _ _
    have hcS : c ∈ S := (Finset.mem_filter.mp hc_f).1
    have hcb : b < c := (Finset.mem_filter.mp hc_f).2
    have hca : c ≤ a := Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha, by dsimp [b]; omega⟩)
    have hfree : ∀ x, b ≤ x → x < c → x ∉ S := by
      intro x hxb hxc hxS
      by_cases hxeq : x = b
      · rw [hxeq] at hxS; exact hnm hxS
      · have hle := Finset.min'_le (S.filter (fun y => b < y)) x
          (Finset.mem_filter.mpr ⟨hxS, by omega⟩)
        omega
    have hd1 := downPath_spec (c - b) S c hcS (by omega)
      (fun x hx1 hx2 => hfree x (by omega) hx2)
    have hcb_eq : c - (c - b) = b := by omega
    rw [hcb_eq] at hd1
    by_cases heq : c = a
    · have hlen : c - b = k := by dsimp [b]; omega
      rw [hlen, heq] at hd1
      exact ⟨downPath a k, hd1.1, hd1.2⟩
    · set S₁ := insert b (S.erase c)
      have haS₁ : a ∈ S₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm heq, ha⟩)
      have hc_nm₁ : c ∉ S₁ := by
        rw [Finset.mem_insert]; rintro (h | h)
        · omega
        · exact (Finset.mem_erase.mp h).1 rfl
      have hlt : a - c < k := by omega
      obtain ⟨q, hq_mem, hq_app⟩ := ih (a - c) hlt S₁ a haS₁ (by omega)
        (by rw [show a - (a - c) = c by omega]; exact hc_nm₁)
      refine ⟨downPath c (c - b) ++ q, ?_, ?_⟩
      · have hlen : (c - b) + (a - c) = k := by omega
        rw [← hlen]
        exact sytPaths_append hd1.1 (by rwa [hd1.2])
      · rw [applyPath_append, hd1.2, hq_app, show a - (a - c) = c by omega]
        ext x
        simp only [S₁, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxa, rfl | ⟨hxc, hxS⟩⟩)
          · exact Or.inr ⟨heq, hcS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxa, hxS⟩
        · rintro (rfl | ⟨hxa, hxS⟩)
          · exact Or.inr ⟨by omega, Or.inl rfl⟩
          · by_cases hxc : x = c
            · exact Or.inl hxc
            · exact Or.inr ⟨hxa, Or.inr ⟨hxc, hxS⟩⟩

/-- Key hook-path inequality: the sum of `sytCount` over all `k`-rim hook removals from `S`
is bounded above by `sytCount n S`. -/
lemma sytCount_hook_sum_le {n : ℕ} (S : Finset ℕ) (hS : S.card = n) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ S.filter (fun a => k ≤ a ∧ a - k ∉ S),
      sytCount n (insert (a - k) (S.erase a)) ≤ sytCount n S := by
  by_cases hfilt_empty : (S.filter (fun a => k ≤ a ∧ a - k ∉ S)) = ∅
  · rw [hfilt_empty, Finset.sum_empty]; exact Nat.zero_le _
  have hne : (S.filter (fun a => k ≤ a ∧ a - k ∉ S)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hfilt_empty
  obtain ⟨a₀, ha₀⟩ := hne
  have hm₀ := Finset.mem_filter.mp ha₀
  have hk_le_ex : k ≤ excess n S := by
    have := excess_insert_erase_sub hS hm₀.1 (by omega) hm₀.2.1 hm₀.2.2
    omega
  rw [sytCount_eq_sum_paths k S hS hk_le_ex]
  -- Choose one valid k-step path for each a ∈ filter; distinct a yield distinct paths!
  let F := S.filter (fun a => k ≤ a ∧ a - k ∉ S)
  have hex : ∀ a : {x // x ∈ F}, ∃ p ∈ sytPaths S k, applyPath S p = insert (a.1 - k) (S.erase a.1) := by
    rintro ⟨a, ha⟩
    have hm := Finset.mem_filter.mp ha
    exact exists_hookPath k S a hm.1 hm.2.1 hm.2.2
  choose φ hφ_mem hφ_app using hex
  have hφ_inj : Function.Injective φ := by
    intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
    have hm₁ := Finset.mem_filter.mp ha₁
    have hm₂ := Finset.mem_filter.mp ha₂
    have happ : insert (a₁ - k) (S.erase a₁) = insert (a₂ - k) (S.erase a₂) := by
      rw [← hφ_app ⟨a₁, ha₁⟩, ← hφ_app ⟨a₂, ha₂⟩, heq]
    have hnot : a₁ ∉ insert (a₂ - k) (S.erase a₂) := by
      rw [← happ, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨hne, _⟩)
      · omega
      · exact hne rfl
    rw [Finset.mem_insert, Finset.mem_erase] at hnot
    push Not at hnot
    have h2 := hnot.2
    by_contra hne
    have hne' : a₁ ≠ a₂ := fun e => hne (Subtype.ext e)
    exact h2 hne' hm₁.1
  calc ∑ a ∈ F, sytCount n (insert (a - k) (S.erase a))
      = ∑ a ∈ F.attach, sytCount n (applyPath S (φ a)) := by
        rw [← Finset.sum_attach F (fun a => sytCount n (insert (a - k) (S.erase a)))]
        exact Finset.sum_congr rfl (fun a _ => by rw [hφ_app a])
    _ = ∑ p ∈ F.attach.image φ, sytCount n (applyPath S p) := by
        rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
    _ ≤ ∑ p ∈ sytPaths S k, sytCount n (applyPath S p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
          exact hφ_mem a
        · intro _ _ _; exact Nat.zero_le _

/-! ### Module 4B: Pascal bounds on `sytCount`, `small₂` perturbation bounds, `typical` positivity, and `OMA.solution` -/

lemma excess_insert_gt {n : ℕ} {T : Finset ℕ} (hT : T.card = n - 1) (hn : 2 ≤ n)
    {L : ℕ} (hLT : ∀ x ∈ T, x < L) {q : ℕ} (hLu : L + excess (n - 1) T = n - 1 + q) :
    excess n (insert L T) = q := by
  have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
  have hleT := sum_range_le_sum T hT
  have hrange : (Finset.range n).sum id = (Finset.range (n - 1)).sum id + (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.sum_range_succ]
    simp
  unfold excess at hLu ⊢
  rw [Finset.sum_insert hLnm]
  change L + T.sum id - (Finset.range n).sum id = q
  omega

/-- Pascal upper bound for `sytCount` on `insert L T` when `L > max T`. -/
lemma sytCount_insert_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    ∀ (T : Finset ℕ), T.card = n - 1 → ∀ (L : ℕ), (∀ x ∈ T, x < L) →
      L + excess (n - 1) T = n - 1 + q →
      sytCount n (insert L T) ≤ Nat.choose q (excess (n - 1) T) * sytCount (n - 1) T := by
  induction q with
  | zero =>
    intro T hT L hLT hLu
    have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
    have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
    have hex0 : excess n (insert L T) = 0 := excess_insert_gt hT hn hLT hLu
    have hEq : insert L T = Finset.range n := (excess_eq_zero_iff _ hcard).mp hex0
    have hL_ge : n - 1 ≤ L := by
      have hsub : T ⊆ Finset.range L := fun x hx => Finset.mem_range.mpr (hLT x hx)
      have hc := Finset.card_le_card hsub
      rw [hT, Finset.card_range] at hc
      exact hc
    have hu0 : excess (n - 1) T = 0 := by omega
    rw [sytCount_eq_one_of_zero hcard hex0, hu0, Nat.choose_zero_right,
        sytCount_eq_one_of_zero hT hu0, mul_one]
  | succ q ih =>
    intro T hT L hLT hLu
    have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
    have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
    have hex : excess n (insert L T) = q + 1 := excess_insert_gt hT hn hLT hLu
    rw [sytCount_eq_sum hcard (by omega)]
    set F := (insert L T).filter (fun a => 1 ≤ a ∧ a - 1 ∉ insert L T)
    set FT := T.filter (fun a => 1 ≤ a ∧ a - 1 ∉ T)
    have hF_split : F = (if 1 ≤ L ∧ L - 1 ∉ T then {L} else ∅) ∪ FT := by
      ext a
      simp only [F, FT, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      by_cases hLgood : 1 ≤ L ∧ L - 1 ∉ T
      · rw [if_pos hLgood, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | haT, h1, hnm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨haT, h1, fun h => hnm (Or.inr h)⟩
        · rintro (rfl | ⟨haT, h1, hnm⟩)
          · refine ⟨Or.inl rfl, hLgood.1, ?_⟩
            rintro (heq | hmem)
            · omega
            · exact hLgood.2 hmem
          · refine ⟨Or.inr haT, h1, ?_⟩
            rintro (heq | hmem)
            · have := hLT a haT; omega
            · exact hnm hmem
      · rw [if_neg hLgood]
        simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨rfl | haT, h1, hnm⟩
          · exact absurd ⟨h1, fun h => hnm (Or.inr h)⟩ hLgood
          · exact ⟨haT, h1, fun h => hnm (Or.inr h)⟩
        · rintro ⟨haT, h1, hnm⟩
          refine ⟨Or.inr haT, h1, ?_⟩
          rintro (heq | hmem)
          · have := hLT a haT; omega
          · exact hnm hmem
    have hdisj : Disjoint (if 1 ≤ L ∧ L - 1 ∉ T then ({L} : Finset ℕ) else ∅) FT := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      split_ifs at ha1 with hLgood
      · rw [Finset.mem_singleton] at ha1; subst ha1
        exact hLnm (Finset.mem_filter.mp ha2).1
      · exact absurd ha1 (Finset.notMem_empty _)
    rw [hF_split, Finset.sum_union hdisj]
    have hL_bound : (∑ a ∈ (if 1 ≤ L ∧ L - 1 ∉ T then ({L} : Finset ℕ) else ∅),
        sytCount n (insert (a - 1) ((insert L T).erase a))) ≤
        Nat.choose q (excess (n - 1) T) * sytCount (n - 1) T := by
      split_ifs with hLgood
      · rw [Finset.sum_singleton, Finset.erase_insert hLnm]
        apply ih T hT (L - 1)
        · intro x hx
          have h1 := hLT x hx
          have hne : x ≠ L - 1 := fun e => hLgood.2 (e ▸ hx)
          omega
        · omega
      · rw [Finset.sum_empty]; exact Nat.zero_le _
    set u := excess (n - 1) T
    cases hu : u with
    | zero =>
      have hFT_empty : FT = ∅ := by
        have hTeq : T = Finset.range (n - 1) := (excess_eq_zero_iff T hT).mp hu
        ext a; simp only [FT, hTeq, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hFT_empty, Finset.sum_empty, add_zero]
      simpa [hu] using hL_bound
    | succ u' =>
      have hFT_bound : (∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a))) ≤
          Nat.choose q u' * sytCount (n - 1) T := by
        have hstep : ∀ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a)) ≤
            Nat.choose q u' * sytCount (n - 1) (insert (a - 1) (T.erase a)) := by
          intro a ha
          have hm := Finset.mem_filter.mp ha
          have haL : a ≠ L := (hLT a hm.1).ne
          have hset : insert (a - 1) ((insert L T).erase a) =
              insert L (insert (a - 1) (T.erase a)) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hxa, rfl | hxT⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hxa, hxT⟩)
            · rintro (rfl | rfl | ⟨hxa, hxT⟩)
              · exact Or.inr ⟨haL.symm, Or.inl rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxa, Or.inr hxT⟩
          rw [hset]
          have hT' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hT
          have hex' := excess_insert_erase_sub hT hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
          have hu' : excess (n - 1) (insert (a - 1) (T.erase a)) = u' := by omega
          rw [← hu']
          apply ih _ hT' L
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · have := hLT a hm.1; omega
            · exact hLT x (Finset.mem_of_mem_erase hx')
          · omega
        calc ∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a))
            ≤ ∑ a ∈ FT, Nat.choose q u' * sytCount (n - 1) (insert (a - 1) (T.erase a)) :=
              Finset.sum_le_sum hstep
          _ = Nat.choose q u' * ∑ a ∈ FT, sytCount (n - 1) (insert (a - 1) (T.erase a)) :=
              (Finset.mul_sum _ _ _).symm
          _ = Nat.choose q u' * sytCount (n - 1) T := by
              rw [sytCount_eq_sum hT (by omega)]
      calc _ ≤ Nat.choose q (u' + 1) * sytCount (n - 1) T + Nat.choose q u' * sytCount (n - 1) T :=
              Nat.add_le_add (by simpa [u, hu] using hL_bound) hFT_bound
        _ = (Nat.choose q u' + Nat.choose q (u' + 1)) * sytCount (n - 1) T := by ring
        _ = Nat.choose (q + 1) (u' + 1) * sytCount (n - 1) T := by rw [Nat.choose_succ_succ]

/-- Pascal lower bound for `sytCount` on `insert L T` when `L > max T`. -/
lemma sytCount_insert_ge {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    ∀ (T : Finset ℕ), T.card = n - 1 → ∀ (L : ℕ), (∀ x ∈ T, x < L) →
      L + excess (n - 1) T = n - 1 + q →
      Nat.choose (q - excess (n - 1) T - 1) (excess (n - 1) T) * sytCount (n - 1) T ≤
        sytCount n (insert L T) := by
  induction q with
  | zero =>
    intro T hT L hLT hLu
    have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
    have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
    have hex0 : excess n (insert L T) = 0 := excess_insert_gt hT hn hLT hLu
    have hEq : insert L T = Finset.range n := (excess_eq_zero_iff _ hcard).mp hex0
    have hL_ge : n - 1 ≤ L := by
      have hsub : T ⊆ Finset.range L := fun x hx => Finset.mem_range.mpr (hLT x hx)
      have hc := Finset.card_le_card hsub
      rw [hT, Finset.card_range] at hc
      exact hc
    have hu0 : excess (n - 1) T = 0 := by omega
    rw [sytCount_eq_one_of_zero hcard hex0, hu0, Nat.choose_zero_right,
        sytCount_eq_one_of_zero hT hu0, mul_one]
  | succ q ih =>
    intro T hT L hLT hLu
    set u := excess (n - 1) T
    have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
    have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
    have hex : excess n (insert L T) = q + 1 := excess_insert_gt hT hn hLT hLu
    by_cases hsmall : q + 1 - u - 1 < u
    · rw [Nat.choose_eq_zero_of_lt hsmall, zero_mul]; exact Nat.zero_le _
    cases hu : u with
    | zero =>
      rw [Nat.choose_zero_right, sytCount_eq_one_of_zero hT hu, mul_one]
      exact sytCount_pos (q + 1) _ hcard hex
    | succ u' =>
      have hq_ge : 2 * (u' + 1) ≤ q := by omega
      have hTmax : ∀ x ∈ T, x ≤ n - 2 + (u' + 1) := fun x hx => by
        have := mem_le_excess_add hT hx
        have : excess (n - 1) T = u' + 1 := hu
        omega
      have hLge : n + (u' + 1) ≤ L := by omega
      have hLm1_gt : ∀ x ∈ T, x < L - 1 := fun x hx => by have := hTmax x hx; omega
      have hLm1_nm : L - 1 ∉ T := fun h => Nat.lt_irrefl (L - 1) (hLm1_gt (L - 1) h)
      rw [sytCount_eq_sum hcard (by omega)]
      set F := (insert L T).filter (fun a => 1 ≤ a ∧ a - 1 ∉ insert L T)
      set FT := T.filter (fun a => 1 ≤ a ∧ a - 1 ∉ T)
      have hL_in_F : L ∈ F := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_insert_self L T, by omega, ?_⟩
        rw [Finset.mem_insert]; rintro (h | h)
        · omega
        · exact hLm1_nm h
      have hFT_sub : FT ⊆ F := by
        intro a ha
        have hm := Finset.mem_filter.mp ha
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_insert_of_mem hm.1, hm.2.1, ?_⟩
        rw [Finset.mem_insert]; rintro (h | h)
        · have := hLT a hm.1; omega
        · exact hm.2.2 h
      have hL_nm_FT : L ∉ FT := fun h => hLnm (Finset.mem_filter.mp h).1
      have hsub_all : insert L FT ⊆ F := Finset.insert_subset_iff.mpr ⟨hL_in_F, hFT_sub⟩
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun a => sytCount n (insert (a - 1) ((insert L T).erase a)))
        hsub_all (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hL_nm_FT, Finset.erase_insert hLnm] at hsum_ge
      have hL_term : Nat.choose (q - (u' + 1) - 1) (u' + 1) * sytCount (n - 1) T ≤
          sytCount n (insert (L - 1) T) := by
        have := ih T hT (L - 1) hLm1_gt (by omega)
        rwa [show excess (n - 1) T = u' + 1 from hu] at this
      have hFT_term : Nat.choose (q - (u' + 1) - 1) u' * sytCount (n - 1) T ≤
          ∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a)) := by
        rw [sytCount_eq_sum hT (by omega), Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a ha
        have hm := Finset.mem_filter.mp ha
        have haL : a ≠ L := (hLT a hm.1).ne
        have hset : insert (a - 1) ((insert L T).erase a) =
            insert L (insert (a - 1) (T.erase a)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxa, rfl | hxT⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hxa, hxT⟩)
          · rintro (rfl | rfl | ⟨hxa, hxT⟩)
            · exact Or.inr ⟨haL.symm, Or.inl rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxa, Or.inr hxT⟩
        rw [hset]
        have hT' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hT
        have hex' := excess_insert_erase_sub hT hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
        have hih := ih _ hT' L (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · have := hLT a hm.1; omega
          · exact hLT x (Finset.mem_of_mem_erase hx')) (by omega)
        rw [show excess (n - 1) (insert (a - 1) (T.erase a)) = u' by omega] at hih
        exact le_trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose u' (by omega))) hih
      have hcomb : Nat.choose (q + 1 - (u' + 1) - 1) (u' + 1) * sytCount (n - 1) T ≤
          sytCount n (insert (L - 1) T) + ∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a)) := by
        have hqeq : q + 1 - (u' + 1) - 1 = (q - (u' + 1) - 1) + 1 := by omega
        rw [hqeq, Nat.choose_succ_succ, add_mul, add_comm]
        exact Nat.add_le_add hL_term hFT_term
      exact le_trans hcomb hsum_ge

/-- Exponential bound `exp (1 / 2) ≤ 2` and `exp (1 / 5) < 5 / 4`. -/
lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma exp_fifth_lt : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
  have h1 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp (1 / 5 : ℝ)) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [← h2] at h1
  by_contra hge
  push Not at hge
  have hpow : (5 / 4 : ℝ) ^ 5 ≤ (Real.exp (1 / 5 : ℝ)) ^ 5 := by
    gcongr
  linarith

/-- Key binomial comparison lemma: `C(m₁, u) ≤ 2 * C(m₁ - r - 1, r) * (2 r / m₁)^(r - u)`. -/
lemma choose_ratio_le {m₁ r u : ℕ} (hr : 1 ≤ r) (hu : u ≤ r)
    (hm₁ : 4 * r + 4 ≤ m₁) (hsq : 8 * r ^ 2 ≤ m₁) :
    (Nat.choose m₁ u : ℝ) ≤
      2 * (Nat.choose (m₁ - r - 1) r : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hdesc_add : ∀ a b c : ℕ, a.descFactorial (b + c) = a.descFactorial b * (a - b).descFactorial c := by
    intro a b c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
      have hsub : a - (b + c) = a - b - c := by omega
      rw [hsub]; ring
  have hdesc_eq_nat : ∀ a k : ℕ, Nat.choose a k * k.factorial = a.descFactorial k := by
    intro a
    induction a with
    | zero => intro k; cases k <;> simp
    | succ a ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.choose_succ_succ, add_mul, Nat.factorial_succ]
        have h1 : Nat.choose a k * ((k + 1) * k.factorial) = (k + 1) * a.descFactorial k := by
          rw [← ih k]; ring
        have h2 : Nat.choose a (k + 1) * ((k + 1) * k.factorial) = a.descFactorial (k + 1) := by
          rw [← Nat.factorial_succ]; exact ih (k + 1)
        rw [h1, h2, Nat.descFactorial_succ]
        have h3 : (a + 1).descFactorial (k + 1) = (a + 1) * a.descFactorial k := by
          have := hdesc_add (a + 1) 1 k
          rw [Nat.descFactorial_one, Nat.add_sub_cancel, show 1 + k = k + 1 by omega] at this
          exact this
        rw [h3]
        by_cases hka : k ≤ a
        · rw [← add_mul, show k + 1 + (a - k) = a + 1 by omega]
        · have hz : a.descFactorial k = 0 := by
            rw [← ih k, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
          rw [hz]; simp
  have hdesc_eq : ∀ a k : ℕ, (Nat.choose a k : ℝ) * (k.factorial : ℝ) = (a.descFactorial k : ℝ) := by
    intro a k
    exact_mod_cast hdesc_eq_nat a k
  have hfac_u : (0 : ℝ) < (u.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u
  have hfac_r : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  -- Multiply both sides by u! * r! and reduce to descFactorial comparison
  suffices h : (m₁.descFactorial u : ℝ) * (r.factorial : ℝ) ≤
      2 * ((m₁ - r - 1).descFactorial r : ℝ) * (u.factorial : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) by
    have h1 := hdesc_eq m₁ u
    have h2 := hdesc_eq (m₁ - r - 1) r
    have h3 : (Nat.choose m₁ u : ℝ) * (u.factorial : ℝ) * (r.factorial : ℝ) ≤
        2 * ((Nat.choose (m₁ - r - 1) r : ℝ) * (r.factorial : ℝ)) * (u.factorial : ℝ) *
          ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by
      rw [h1, h2]; exact h
    have hpos : (0 : ℝ) < (u.factorial : ℝ) * (r.factorial : ℝ) := mul_pos hfac_u hfac_r
    nlinarith
  -- Bound r! ≤ u! * r ^ (r - u)
  have hfac_ratio : (r.factorial : ℝ) ≤ (u.factorial : ℝ) * (r : ℝ) ^ (r - u) := by
    have hnat : r.factorial ≤ u.factorial * r ^ (r - u) := by
      have haux : ∀ d : ℕ, (u + d).factorial ≤ u.factorial * (u + d) ^ d := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, Nat.factorial_succ, pow_succ]
          have hpow : (u + d) ^ d ≤ (u + d + 1) ^ d := Nat.pow_le_pow_left (by omega) d
          calc (u + d + 1) * (u + d).factorial
              ≤ (u + d + 1) * (u.factorial * (u + d) ^ d) := Nat.mul_le_mul_left _ ih
            _ ≤ (u + d + 1) * (u.factorial * (u + d + 1) ^ d) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
            _ = u.factorial * ((u + d + 1) ^ d * (u + d + 1)) := by ring
      simpa [show u + (r - u) = r by omega] using haux (r - u)
    exact_mod_cast hnat
  -- Split (m₁ - r - 1).descFactorial r = (m₁ - r - 1).descFactorial u * (m₁ - r - 1 - u).descFactorial (r - u)
  have hsplit_desc : (m₁ - r - 1).descFactorial r =
      (m₁ - r - 1).descFactorial u * (m₁ - r - 1 - u).descFactorial (r - u) := by
    have := hdesc_add (m₁ - r - 1) u (r - u)
    rwa [show u + (r - u) = r by omega] at this
  -- Lower bound the tail (m₁ - r - 1 - u).descFactorial (r - u) ≥ (m₁ / 2) ^ (r - u)
  have htail : ((m₁ : ℝ) / 2) ^ (r - u) ≤ ((m₁ - r - 1 - u).descFactorial (r - u) : ℝ) := by
    have haux : ∀ k a : ℕ, m₁ ≤ 2 * (a + 1 - k) → ((m₁ : ℝ) / 2) ^ k ≤ (a.descFactorial k : ℝ) := by
      intro k
      induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a ha
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
        have h1 : (m₁ : ℝ) / 2 ≤ ((a - k : ℕ) : ℝ) := by
          have : m₁ ≤ 2 * (a - k) := by omega
          have hcast : (m₁ : ℝ) ≤ 2 * ((a - k : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have h2 := ih a (by omega)
        have hnonneg : (0 : ℝ) ≤ ((m₁ : ℝ) / 2) ^ k := by positivity
        nlinarith
    apply haux (r - u) (m₁ - r - 1 - u)
    omega
  -- Upper bound head ratio: m₁.descFactorial u ≤ 2 * (m₁ - r - 1).descFactorial u
  have hhead : (m₁.descFactorial u : ℝ) ≤ 2 * ((m₁ - r - 1).descFactorial u : ℝ) := by
    have hprod_eq : ∀ a k : ℕ, (a.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((a - i : ℕ) : ℝ) := by
      intro a k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih, mul_comm]
    rw [hprod_eq m₁ u, hprod_eq (m₁ - r - 1) u]
    have hstep : ∀ i ∈ Finset.range u,
        ((m₁ - i : ℕ) : ℝ) ≤ Real.exp (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ - r - 1 - i : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hden_pos : (0 : ℝ) < ((m₁ - r - 1 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₁ - r - 1 - i)
      have hden_ge : (m₁ : ℝ) / 2 ≤ ((m₁ - r - 1 - i : ℕ) : ℝ) := by
        have : m₁ ≤ 2 * (m₁ - r - 1 - i) := by omega
        have hcast : (m₁ : ℝ) ≤ 2 * ((m₁ - r - 1 - i : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hnum_eq : ((m₁ - i : ℕ) : ℝ) = ((m₁ - r - 1 - i : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m₁ - i = (m₁ - r - 1 - i) + (r + 1))
      have hexp : 1 + 4 * (r : ℝ) / (m₁ : ℝ) ≤ Real.exp (4 * (r : ℝ) / (m₁ : ℝ)) := by
        linarith [Real.add_one_le_exp (4 * (r : ℝ) / (m₁ : ℝ))]
      have hrr : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ 2 * r)
      have hbound : ((r + 1 : ℕ) : ℝ) ≤ (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ - r - 1 - i : ℕ) : ℝ) := by
        have hmul : (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ : ℝ) / 2) = 2 * (r : ℝ) := by field_simp; ring
        have hnn : (0 : ℝ) ≤ 4 * (r : ℝ) / (m₁ : ℝ) := by positivity
        nlinarith
      rw [hnum_eq]
      nlinarith
    calc ∏ i ∈ Finset.range u, ((m₁ - i : ℕ) : ℝ)
        ≤ ∏ i ∈ Finset.range u, (Real.exp (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ - r - 1 - i : ℕ) : ℝ)) :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) hstep
      _ = (Real.exp (4 * (r : ℝ) / (m₁ : ℝ))) ^ u * ∏ i ∈ Finset.range u, ((m₁ - r - 1 - i : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ 2 * ∏ i ∈ Finset.range u, ((m₁ - r - 1 - i : ℕ) : ℝ) := by
          have hexp_u : (Real.exp (4 * (r : ℝ) / (m₁ : ℝ))) ^ u ≤ 2 := by
            rw [← Real.exp_nat_mul]
            refine le_trans (Real.exp_le_exp.mpr ?_) exp_half_le_two
            have h1 : (u : ℝ) * (4 * (r : ℝ)) ≤ 4 * (r : ℝ) ^ 2 := by
              have hu_le : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu
              nlinarith
            have h2 : 8 * (r : ℝ) ^ 2 ≤ (m₁ : ℝ) := by exact_mod_cast hsq
            rw [mul_div_assoc', div_le_div_iff₀ hm₁_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          exact mul_le_mul_of_nonneg_right hexp_u (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
  -- Combine hhead, htail, hfac_ratio!
  have hcancel : ((m₁ : ℝ) / 2) ^ (r - u) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) = (r : ℝ) ^ (r - u) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hhead_tail :
      (m₁.descFactorial u : ℝ) * (r : ℝ) ^ (r - u) ≤
      2 * ((m₁ - r - 1).descFactorial r : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by
    rw [hsplit_desc, Nat.cast_mul, ← hcancel]
    have hnn1 : (0 : ℝ) ≤ ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by positivity
    have hnn2 : (0 : ℝ) ≤ ((m₁ - r - 1).descFactorial u : ℝ) := Nat.cast_nonneg _
    have hnn3 : (0 : ℝ) ≤ ((m₁ : ℝ) / 2) ^ (r - u) := by positivity
    calc (m₁.descFactorial u : ℝ) * (((m₁ : ℝ) / 2) ^ (r - u) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u))
        ≤ (2 * ((m₁ - r - 1).descFactorial u : ℝ)) *
            (((m₁ - r - 1 - u).descFactorial (r - u) : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u)) := by
          apply mul_le_mul hhead (mul_le_mul_of_nonneg_right htail hnn1) (mul_nonneg hnn3 hnn1)
            (mul_nonneg (by norm_num) hnn2)
      _ = 2 * (((m₁ - r - 1).descFactorial u : ℝ) * ((m₁ - r - 1 - u).descFactorial (r - u) : ℝ)) *
            ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by ring
  calc (m₁.descFactorial u : ℝ) * (r.factorial : ℝ)
      ≤ (m₁.descFactorial u : ℝ) * ((u.factorial : ℝ) * (r : ℝ) ^ (r - u)) :=
        mul_le_mul_of_nonneg_left hfac_ratio (Nat.cast_nonneg _)
    _ = (u.factorial : ℝ) * ((m₁.descFactorial u : ℝ) * (r : ℝ) ^ (r - u)) := by ring
    _ ≤ (u.factorial : ℝ) * (2 * ((m₁ - r - 1).descFactorial r : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u)) :=
        mul_le_mul_of_nonneg_left hhead_tail (Nat.cast_nonneg _)
    _ = 2 * ((m₁ - r - 1).descFactorial r : ℝ) * (u.factorial : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by ring

/-- One-step `betaCoeff_mul_psum` split on `insert L T` when `L > max T + k`:
peeling `k` either decrements `L → L - k` (sign `+1`) or peels a `k`-hook from `T` (sign `±1`). -/
lemma betaCoeff_insert_mul_psum {n : ℕ} (hn : 2 ≤ n) {T : Finset ℕ} (hT : T.card = n - 1)
    {L k : ℕ} (hk : 0 < k) (hLgt : ∀ x ∈ T, x + k < L)
    {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P) :
    betaCoeff n (insert L T) (P * psum n k) =
      betaCoeff n (insert (L - k) T) P +
        ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          (-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) P := by
  have hLnm : L ∉ T := fun h => by have := hLgt L h; omega
  have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
  rw [betaCoeff_mul_psum (insert L T) hcard hP hk]
  have hL_in_f : L ∈ (insert L T).filter (fun a => k ≤ a ∧ a - k ∉ insert L T) := by
    rw [Finset.mem_filter]
    have hL_ge : k ≤ L := by
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hne
      have := hLgt x₀ hx₀; omega
    refine ⟨Finset.mem_insert_self L T, hL_ge, ?_⟩
    rw [Finset.mem_insert]; rintro (h | h)
    · omega
    · have := hLgt (L - k) h; omega
  have hfilt : (insert L T).filter (fun a => k ≤ a ∧ a - k ∉ insert L T) =
      insert L (T.filter (fun a => k ≤ a ∧ a - k ∉ T)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haT, hka, hnm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨haT, hka, fun h => hnm (Or.inr h)⟩
    · rintro (rfl | ⟨haT, hka, hnm⟩)
      · simpa only [Finset.mem_filter, Finset.mem_insert] using hL_in_f
      · refine ⟨Or.inr haT, hka, ?_⟩
        rintro (heq | hmem)
        · have := hLgt a haT; omega
        · exact hnm hmem
  have hL_nm_f : L ∉ T.filter (fun a => k ≤ a ∧ a - k ∉ T) := fun h => hLnm (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.sum_insert hL_nm_f, Finset.erase_insert hLnm]
  have hmid_L : ((insert L T).filter (fun b => L - k < b ∧ b < L)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbT
    · omega
    · have := hLgt b hbT; omega
  rw [hmid_L, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hm := Finset.mem_filter.mp ha
  have haL : a ≠ L := by have := hLgt a hm.1; omega
  have hmid_a : ((insert L T).filter (fun b => a - k < b ∧ b < a)).card =
      (T.filter (fun b => a - k < b ∧ b < a)).card := by
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hbT, h1, h2⟩
      · have := hLgt a hm.1; omega
      · exact ⟨hbT, h1, h2⟩
    · rintro ⟨hbT, h1, h2⟩; exact ⟨Or.inr hbT, h1, h2⟩
  have hset_a : insert (a - k) ((insert L T).erase a) = insert L (insert (a - k) (T.erase a)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hxa, rfl | hxT⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hxa, hxT⟩)
    · rintro (rfl | rfl | ⟨hxa, hxT⟩)
      · exact Or.inr ⟨haL.symm, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxa, Or.inr hxT⟩
  rw [hmid_a, hset_a]

/-- Induction 1 on `ms₂`: total magnitude bound for `betaCoeff` with `p_1^{m_1} * ∏_{k ∈ ms₂} p_k`. -/
lemma betaCoeff_small2_abs_le {n m₁ r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hm₁ : 4 * r + 4 ≤ m₁) (hsq : 8 * r ^ 2 ≤ m₁)
    (ms₂ : Multiset ℕ) (hms₂ : ∀ k ∈ ms₂, 2 ≤ k) :
    ∀ T : Finset ℕ, T.card = n - 1 → excess (n - 1) T ≤ r →
      let u := excess (n - 1) T
      let L := n - 1 + m₁ + ms₂.sum - u
      let α : ℝ := (2 * (r : ℝ)) / (m₁ : ℝ)
      let B₀ : ℝ := 2 * (Nat.choose (m₁ - r - 1) r : ℝ)
      |(betaCoeff n (insert L T) ((psum n 1) ^ m₁ * (ms₂.map (psum n)).prod) : ℝ)| ≤
        (ms₂.map (fun k => (1 : ℝ) + α ^ k)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
  induction ms₂ using Multiset.induction_on with
  | empty =>
    intro T hT hu u L α B₀
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, one_mul]
    have hLT : ∀ x ∈ T, x < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; omega
    have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
    have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
    have hex : excess n (insert L T) = m₁ := excess_insert_gt hT hn hLT (by dsimp [L, u]; omega)
    rw [betaCoeff_pow_psum_one m₁ (insert L T) hcard hex]
    have hcast : (((sytCount n (insert L T) : ℤ) : ℝ)) = (sytCount n (insert L T) : ℝ) := by simp
    rw [hcast, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle1 : (sytCount n (insert L T) : ℝ) ≤ (Nat.choose m₁ u : ℝ) * (sytCount (n - 1) T : ℝ) := by
      exact_mod_cast sytCount_insert_le hn m₁ T hT L hLT (by dsimp [L, u]; omega)
    have hle2 : (Nat.choose m₁ u : ℝ) ≤ B₀ * α ^ (r - u) := choose_ratio_le hr hu hm₁ hsq
    exact le_trans hle1 (mul_le_mul_of_nonneg_right hle2 (Nat.cast_nonneg _))
  | cons k s ih =>
    intro T hT hu u L α B₀
    have hk2 : 2 ≤ k := hms₂ k (Multiset.mem_cons_self _ _)
    have hs2 : ∀ j ∈ s, 2 ≤ j := fun j hj => hms₂ j (Multiset.mem_cons_of_mem hj)
    have hLgt : ∀ x ∈ T, x + k < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; simp only [Multiset.sum_cons]; omega
    have hmul : (psum n 1) ^ m₁ * ((k ::ₘ s).map (psum n)).prod =
        ((psum n 1) ^ m₁ * (s.map (psum n)).prod) * psum n k := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    have hsymm : IsSymm ((psum n 1) ^ m₁ * (s.map (psum n)).prod) := by
      apply isSymm_mul _ (isSymm_psum_prod n s)
      have : (psum n 1) ^ m₁ = ((Multiset.replicate m₁ 1).map (psum n)).prod := by simp
      rw [this]; exact isSymm_psum_prod n _
    rw [hmul, betaCoeff_insert_mul_psum hn hT (by omega) hLgt hsymm]
    rw [Int.cast_add, Int.cast_sum]
    have htri := abs_add_le
      (betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)
      (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
        (((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
          betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ))
    have hL_term : |(betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)| ≤
        (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hLk : L - k = n - 1 + m₁ + s.sum - u := by dsimp [L]; simp only [Multiset.sum_cons]; omega
      rw [hLk]
      exact ih hs2 T hT hu
    have hT_term :
        |∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)| ≤
        α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hprod_nn : (0 : ℝ) ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod := by
        apply Multiset.prod_nonneg
        intro x hx
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
        dsimp [α]; positivity
      have hB₀_nn : (0 : ℝ) ≤ B₀ := by dsimp [B₀]; positivity
      have hα_nn : (0 : ℝ) ≤ α := by dsimp [α]; positivity
      by_cases hku : k ≤ u
      · calc |∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
                  betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)|
            ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                |(betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
              rw [Int.cast_mul, abs_mul]
              have hsign : |(((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) : ℤ) : ℝ)| = 1 := by
                rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
              rw [hsign, one_mul]
          _ ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                ((s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) := by
              apply Finset.sum_le_sum
              intro a ha
              have hm := Finset.mem_filter.mp ha
              have hT' := (card_insert_erase_sub hm.1 (by omega) hm.2.2).trans hT
              have hex' := excess_insert_erase_sub hT hm.1 (by omega) hm.2.1 hm.2.2
              have hu' : excess (n - 1) (insert (a - k) (T.erase a)) = u - k := by dsimp [u]; omega
              have hL_eq : L = n - 1 + m₁ + s.sum - (u - k) := by
                dsimp [L]; simp only [Multiset.sum_cons]; omega
              rw [hL_eq]
              have hih := ih hs2 (insert (a - k) (T.erase a)) hT' (by omega)
              dsimp only at hih
              rwa [hu'] at hih
          _ = (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T), (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) * (sytCount (n - 1) T : ℝ) := by
              have hhook : (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) ≤ (sytCount (n - 1) T : ℝ) := by
                rw [← Nat.cast_sum]
                exact_mod_cast sytCount_hook_sum_le T hT (by omega)
              exact mul_le_mul_of_nonneg_left hhook (by positivity)
          _ = α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
              have hexp : r - (u - k) = (r - u) + k := by omega
              rw [hexp, pow_add]
              ring
      · have hempty : T.filter (fun a => k ≤ a ∧ a - k ∉ T) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha ⟨hka, hnm⟩
          have := excess_insert_erase_sub hT ha (by omega) hka hnm
          dsimp [u] at hku; omega
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
    rw [Multiset.map_cons, Multiset.prod_cons]
    calc _ ≤ _ := htri
      _ ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) +
            α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) :=
          add_le_add hL_term hT_term
      _ = ((1 : ℝ) + α ^ k) * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) *
            (sytCount (n - 1) T : ℝ) := by ring

/-- Induction 2 on `ms₂`: error from the main `sytCount` term is bounded by `(∏ (1 + α^k) - 1) * B₀ * α^(r - u) * f_rest T`. -/
lemma betaCoeff_small2_err_le {n m₁ r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hm₁ : 4 * r + 4 ≤ m₁) (hsq : 8 * r ^ 2 ≤ m₁)
    (ms₂ : Multiset ℕ) (hms₂ : ∀ k ∈ ms₂, 2 ≤ k) :
    ∀ T : Finset ℕ, T.card = n - 1 → excess (n - 1) T ≤ r →
      let u := excess (n - 1) T
      let L := n - 1 + m₁ + ms₂.sum - u
      let α : ℝ := (2 * (r : ℝ)) / (m₁ : ℝ)
      let B₀ : ℝ := 2 * (Nat.choose (m₁ - r - 1) r : ℝ)
      |(betaCoeff n (insert L T) ((psum n 1) ^ m₁ * (ms₂.map (psum n)).prod) : ℝ) -
        (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ)| ≤
        ((ms₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
  induction ms₂ using Multiset.induction_on with
  | empty =>
    intro T hT hu u L α B₀
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, sub_self, zero_mul]
    have hLT : ∀ x ∈ T, x < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; omega
    have hLnm : L ∉ T := fun h => Nat.lt_irrefl L (hLT L h)
    have hcard : (insert L T).card = n := by rw [Finset.card_insert_of_notMem hLnm, hT]; omega
    have hex : excess n (insert L T) = m₁ := excess_insert_gt hT hn hLT (by dsimp [L, u]; omega)
    rw [betaCoeff_pow_psum_one m₁ (insert L T) hcard hex]
    simp [L, u]
  | cons k s ih =>
    intro T hT hu u L α B₀
    have hk2 : 2 ≤ k := hms₂ k (Multiset.mem_cons_self _ _)
    have hs2 : ∀ j ∈ s, 2 ≤ j := fun j hj => hms₂ j (Multiset.mem_cons_of_mem hj)
    have hLgt : ∀ x ∈ T, x + k < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; simp only [Multiset.sum_cons]; omega
    have hmul : (psum n 1) ^ m₁ * ((k ::ₘ s).map (psum n)).prod =
        ((psum n 1) ^ m₁ * (s.map (psum n)).prod) * psum n k := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    have hsymm : IsSymm ((psum n 1) ^ m₁ * (s.map (psum n)).prod) := by
      apply isSymm_mul _ (isSymm_psum_prod n s)
      have : (psum n 1) ^ m₁ = ((Multiset.replicate m₁ 1).map (psum n)).prod := by simp
      rw [this]; exact isSymm_psum_prod n _
    rw [hmul, betaCoeff_insert_mul_psum hn hT (by omega) hLgt hsymm, Int.cast_add, Int.cast_sum]
    have hrearr :
        (betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) +
          (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
            ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
              betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)) -
          (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ) =
        ((betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) -
          (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ)) +
        (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)) := by
      ring
    rw [hrearr]
    have htri := abs_add_le
      ((betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) -
        (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ))
      (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
        ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
          betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ))
    have hL_err :
        |(betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) -
          (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ)| ≤
        ((s.map (fun j => (1 : ℝ) + α ^ j)).prod - 1) * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hLk : L - k = n - 1 + m₁ + s.sum - u := by dsimp [L]; simp only [Multiset.sum_cons]; omega
      rw [hLk]
      exact ih hs2 T hT hu
    have hT_abs :
        |∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)| ≤
        α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hprod_nn : (0 : ℝ) ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod := by
        apply Multiset.prod_nonneg
        intro x hx; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; dsimp [α]; positivity
      have hB₀_nn : (0 : ℝ) ≤ B₀ := by dsimp [B₀]; positivity
      have hα_nn : (0 : ℝ) ≤ α := by dsimp [α]; positivity
      by_cases hku : k ≤ u
      · calc _ ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                |(betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
              rw [Int.cast_mul, abs_mul]
              have hsign : |(((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) : ℤ) : ℝ)| = 1 := by
                rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
              rw [hsign, one_mul]
          _ ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                ((s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) := by
              apply Finset.sum_le_sum
              intro a ha
              have hm := Finset.mem_filter.mp ha
              have hT' := (card_insert_erase_sub hm.1 (by omega) hm.2.2).trans hT
              have hex' := excess_insert_erase_sub hT hm.1 (by omega) hm.2.1 hm.2.2
              have hu' : excess (n - 1) (insert (a - k) (T.erase a)) = u - k := by dsimp [u]; omega
              have hL_eq : L = n - 1 + m₁ + s.sum - (u - k) := by
                dsimp [L]; simp only [Multiset.sum_cons]; omega
              rw [hL_eq]
              have habs := betaCoeff_small2_abs_le hn hr hm₁ hsq s hs2 (insert (a - k) (T.erase a)) hT' (by omega)
              dsimp only at habs
              rwa [hu'] at habs
          _ = (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T), (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) * (sytCount (n - 1) T : ℝ) := by
              have hhook : (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) ≤ (sytCount (n - 1) T : ℝ) := by
                rw [← Nat.cast_sum]
                exact_mod_cast sytCount_hook_sum_le T hT (by omega)
              exact mul_le_mul_of_nonneg_left hhook (by positivity)
          _ = α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
              have hexp : r - (u - k) = (r - u) + k := by omega
              rw [hexp, pow_add]; ring
      · have hempty : T.filter (fun a => k ≤ a ∧ a - k ∉ T) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha ⟨hka, hnm⟩
          have := excess_insert_erase_sub hT ha (by omega) hka hnm
          dsimp [u] at hku; omega
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
    rw [Multiset.map_cons, Multiset.prod_cons]
    calc _ ≤ _ := htri
      _ ≤ ((s.map (fun j => (1 : ℝ) + α ^ j)).prod - 1) * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) +
            α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) :=
          add_le_add hL_err hT_abs
      _ = (((1 : ℝ) + α ^ k) * (s.map (fun j => (1 : ℝ) + α ^ j)).prod - 1) * B₀ * α ^ (r - u) *
            (sytCount (n - 1) T : ℝ) := by ring

lemma multiset_prod_one_add_le_exp (s : Multiset ℕ) (α : ℝ) (hα : 0 ≤ α) :
    (s.map (fun k => (1 : ℝ) + α ^ k)).prod ≤ Real.exp ((s.map (fun k => α ^ k)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons k s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Real.exp_add]
    have h1 : (1 : ℝ) + α ^ k ≤ Real.exp (α ^ k) := by linarith [Real.add_one_le_exp (α ^ k)]
    have hnn : (0 : ℝ) ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod := by
      apply Multiset.prod_nonneg
      intro x hx; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; positivity
    exact mul_le_mul h1 ih hnn (le_of_lt (Real.exp_pos _))

lemma multiset_sum_pow_le (s : Multiset ℕ) (d M : ℕ) (α : ℝ)
    (hs : ∀ k ∈ s, 2 ≤ k ∧ k ≤ d) (hcnt : ∀ k, 2 ≤ k → s.count k ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    (s.map (fun k => α ^ k)).sum ≤ 2 * (M : ℝ) * α ^ 2 := by
  have hsum_eq : (s.map (fun k => α ^ k)).sum = ∑ k ∈ Finset.Icc 2 d, (s.count k : ℝ) * α ^ k := by
    have haux : ∀ t : Multiset ℕ, (∀ k ∈ t, 2 ≤ k ∧ k ≤ d) →
        (t.map (fun k => α ^ k)).sum = ∑ k ∈ Finset.Icc 2 d, (t.count k : ℝ) * α ^ k := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        have ha := ht a (Multiset.mem_cons_self _ _)
        have ht' : ∀ k ∈ t, 2 ≤ k ∧ k ≤ d := fun k hk => ht k (Multiset.mem_cons_of_mem hk)
        rw [Multiset.map_cons, Multiset.sum_cons, ih ht']
        have hstep : ∑ k ∈ Finset.Icc 2 d, ((a ::ₘ t).count k : ℝ) * α ^ k =
            ∑ k ∈ Finset.Icc 2 d, ((if k = a then (1 : ℝ) else 0) * α ^ k + (t.count k : ℝ) * α ^ k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Multiset.count_cons]
          by_cases hka : k = a
          · subst hka; simp; ring
          · simp [hka]
        have h1 : ∑ k ∈ Finset.Icc 2 d, (if k = a then (1 : ℝ) else 0) * α ^ k = α ^ a := by
          have hcongr : ∑ k ∈ Finset.Icc 2 d, (if k = a then (1 : ℝ) else 0) * α ^ k =
              ∑ k ∈ Finset.Icc 2 d, (if k = a then α ^ k else 0) :=
            Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)
          rw [hcongr, Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ha)]
        rw [hstep, Finset.sum_add_distrib, h1]
    exact haux s hs
  rw [hsum_eq]
  calc ∑ k ∈ Finset.Icc 2 d, (s.count k : ℝ) * α ^ k
      ≤ ∑ k ∈ Finset.Icc 2 d, (M : ℝ) * α ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have h2 := (Finset.mem_Icc.mp hk).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt k h2) (by positivity)
    _ = (M : ℝ) * ∑ k ∈ Finset.Icc 2 d, α ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (2 * α ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Icc 2 m, α ^ k ≤ 2 * α ^ 2 := by
          intro m
          have hsub : ∑ k ∈ Finset.Icc 2 m, α ^ k =
              ∑ j ∈ Finset.range (m - 1), α ^ (j + 2) := by
            by_cases hm : 2 ≤ m
            · refine Finset.sum_nbij' (fun k => k - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
              · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
              · intro k hk; simp only [Finset.mem_Icc] at hk; omega
              · intro j _; omega
              · intro k hk; simp only [Finset.mem_Icc] at hk; rw [show k - 2 + 2 = k by omega]
            · have h1 : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
              have h2 : m - 1 = 0 ∨ m - 1 = 1 := by omega
              rw [h1, Finset.sum_empty]
              rcases h2 with h0 | h1'
              · rw [h0, Finset.sum_range_zero]
              · -- Wait: for m = 1, m - 1 = 0! For m = 0, m - 1 = 0!
                omega
          rw [hsub]
          have hpull : ∑ j ∈ Finset.range (m - 1), α ^ (j + 2) = α ^ 2 * ∑ j ∈ Finset.range (m - 1), α ^ j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _; rw [pow_add, mul_comm]
          rw [hpull]
          have hsum_le : ∑ j ∈ Finset.range (m - 1), α ^ j ≤ 2 := by
            have hhalf : ∑ j ∈ Finset.range (m - 1), α ^ j ≤ ∑ j ∈ Finset.range (m - 1), (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ hα0 hα1 j)
            have hgeom2 : ∀ t : ℕ, ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j ≤ 2 := by
              intro t
              have hcl : (∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j) * (1 - 1 / 2) = 1 - (1 / 2 : ℝ) ^ t := by
                have := geom_sum_mul_neg (1 / 2 : ℝ) t
                linarith
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
              linarith
            exact le_trans hhalf (hgeom2 (m - 1))
          have hnn2 : (0 : ℝ) ≤ α ^ 2 := by positivity
          nlinarith
        exact hgeom d
    _ = 2 * (M : ℝ) * α ^ 2 := by ring

/-- Part 2b: positivity of `myEntry shape p` for `typical p` when `n ≥ 2 ^ 200000` and `0 < r ≤ cutoff n`. -/
lemma part2_typical {n : ℕ} (hn : 2 ^ 200000 ≤ n) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup)
    (hr_le : n - shape.parts.sup ≤ Nat.sqrt (Nat.sqrt n) / (Nat.log2 (n + 1) + 1))
    (p : n.Partition)
    (hm1_ge : Nat.sqrt n / 10 ≤ p.parts.count 1)
    (hmk_le : ∀ k ≥ 2, p.parts.count k ≤ 10 * Nat.sqrt n * (Nat.log2 (n + 1) + 1)) :
    0 < myEntry shape p := by
  set L_log := Nat.log2 (n + 1) + 1
  set d := Nat.sqrt (Nat.sqrt n) / L_log
  set r := n - shape.parts.sup
  set m₁ := p.parts.count 1
  set M := 10 * Nat.sqrt n * L_log
  have hL_ge : 200001 ≤ L_log := by
    have hlog : 200000 ≤ Nat.log2 (n + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    dsimp [L_log]; omega
  have hsqrt_ge : 2 ^ 100000 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    calc 2 ^ 100000 * 2 ^ 100000 = 2 ^ 200000 := by rw [← pow_add]
      _ ≤ n := hn
  have hsqrt_big : 1000000 ≤ Nat.sqrt n := by
    have hpow : 1000000 ≤ 2 ^ 100000 :=
      le_trans (by decide : 1000000 ≤ 2 ^ 20) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 20 ≤ 100000))
    exact hpow.trans hsqrt_ge
  have hn_ge4 : 4 ≤ n := by
    have : 4 ≤ 2 ^ 200000 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 2 ≤ 200000))
    exact this.trans hn
  -- Bounds relating d, r, √n, n, m₁
  have hd_mul_L : d * L_log ≤ Nat.sqrt (Nat.sqrt n) := Nat.div_mul_le_self _ _
  have hssq : Nat.sqrt (Nat.sqrt n) ^ 2 ≤ Nat.sqrt n := by
    simpa [sq] using Nat.sqrt_le (Nat.sqrt n)
  have hsqn : Nat.sqrt n ^ 2 ≤ n := by
    simpa [sq] using Nat.sqrt_le n
  have hd_sq_L : d ^ 2 * L_log ^ 2 ≤ Nat.sqrt n := by
    calc d ^ 2 * L_log ^ 2 = (d * L_log) ^ 2 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hd_mul_L 2
      _ ≤ Nat.sqrt n := hssq
  have hr_sq_L : r ^ 2 * L_log ^ 2 ≤ Nat.sqrt n :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_le 2)) hd_sq_L
  have hd_le_n4 : d ≤ n / 4 := by
    have h1 : d ≤ Nat.sqrt n := by
      have : d ≤ Nat.sqrt (Nat.sqrt n) := Nat.div_le_self _ _
      exact this.trans (Nat.sqrt_le_self _)
    have h2 : 4 * Nat.sqrt n ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : 4 ≤ Nat.sqrt n)).trans (Nat.sqrt_le n)
    omega
  have hm1_sq : 8 * r ^ 2 ≤ m₁ := by
    have h1 : 80 * r ^ 2 ≤ Nat.sqrt n := by
      have : 80 ≤ L_log ^ 2 := by nlinarith
      calc 80 * r ^ 2 = r ^ 2 * 80 := by ring
        _ ≤ r ^ 2 * L_log ^ 2 := Nat.mul_le_mul_left _ this
        _ ≤ Nat.sqrt n := hr_sq_L
    omega
  have hm1_lin : 4 * r + 4 ≤ m₁ := by
    have h1 : 4 * r + 4 ≤ 8 * r ^ 2 := by nlinarith
    omega
  have ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, hmax_r, hlow, hexcess, _⟩ :=
    betaRest_props hn_ge4 shape hr_pos (hr_le.trans hd_le_n4)
  let l₀ := beta shape ⟨0, by omega⟩
  let B_rest := (betaSet shape).erase l₀
  -- Split p.parts into small (≤ d) and big (> d), then small = replicate m₁ 1 + small₂
  let small := p.parts.filter (· ≤ d)
  let big := p.parts.filter (fun k => ¬ k ≤ d)
  have hsplit : p.parts = small + big := (Multiset.filter_add_not (· ≤ d) p.parts).symm
  have hsum_sb : small.sum + big.sum = n := by
    have := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, p.parts_sum] at this
    exact this.symm
  have hd_ge1 : 1 ≤ d := by omega
  let small₂ := small.filter (2 ≤ ·)
  have hsmall_decomp : small = Multiset.replicate m₁ 1 + small₂ := by
    ext k
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter, Multiset.count_filter]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, show ¬ (2 ≤ (1 : ℕ)) by decide, add_zero, hd_ge1]
      rfl
    · rw [if_neg (Ne.symm hk1), zero_add]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2, Multiset.count_filter]
      · rw [if_neg hk2]
        have hk0 : k = 0 := by omega
        subst hk0
        rw [if_pos (Nat.zero_le _)]
        exact Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl 0 (p.parts_pos h))
  have hsmall_sum : small.sum = m₁ + small₂.sum := by
    have := congrArg Multiset.sum hsmall_decomp
    simpa using this
  have hbig_gt : ∀ k ∈ big, r < k := fun k hk => by
    have := (Multiset.mem_filter.mp hk).2; omega
  -- Collapse big parts
  have hentry_small : myEntry shape p =
      betaCoeff n (insert (n - 1 + m₁ + small₂.sum - r) B_rest)
        ((psum n 1) ^ m₁ * (small₂.map (psum n)).prod) := by
    unfold myEntry
    rw [← hins, hsplit, Multiset.map_add, Multiset.prod_add,
        betaCoeff_big_collapse hBcard (by omega) hμℓ hmax hlow big hbig_gt _ (isSymm_psum_prod n small) l₀ hl₀_nm]
    have hprod_small : (small.map (psum n)).prod = (psum n 1) ^ m₁ * (small₂.map (psum n)).prod := by
      rw [hsmall_decomp, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
    rw [hprod_small]
    by_cases hbig0 : big = 0
    · rw [if_pos hbig0]
      have hss : m₁ + small₂.sum = n := by simp [hbig0] at hsum_sb; omega
      rw [show l₀ = n - 1 + m₁ + small₂.sum - r by omega]
    · rw [if_neg hbig0]
      have hLnew : l₀ - big.sum = n - 1 + m₁ + small₂.sum - r := by omega
      have hLnew_gt : ∀ x ∈ B_rest, x < l₀ - big.sum := fun x hx => by
        have := hmax_r x hx; omega
      have hLnew_nm : l₀ - big.sum ∉ B_rest := fun h => Nat.lt_irrefl _ (hLnew_gt _ h)
      have hcond : big.sum ≤ l₀ ∧ l₀ - big.sum ∉ B_rest := ⟨by omega, hLnew_nm⟩
      rw [if_pos hcond]
      have hmid0 : (B_rest.filter (fun b => l₀ - big.sum < b ∧ b < l₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b hb; have := hLnew_gt b hb; omega
      rw [hmid0, pow_zero, one_mul, hLnew]
  -- Apply betaCoeff_small2_err_le to B_rest!
  have hsmall2_mem : ∀ k ∈ small₂, 2 ≤ k ∧ k ≤ d := by
    intro k hk
    have h1 := Multiset.mem_filter.mp hk
    have h2 := Multiset.mem_filter.mp h1.1
    exact ⟨h1.2, h2.2⟩
  have herr := betaCoeff_small2_err_le (n := n) (m₁ := m₁) (r := r)
    (by omega) hr_pos hm1_lin hm1_sq small₂ (fun k hk => (hsmall2_mem k hk).1) B_rest hBcard (by rw [hexcess])
  dsimp only at herr
  have hrr : r - (n - shape.parts.sup) = 0 := by omega
  rw [hexcess, hrr, pow_zero, mul_one, ← hentry_small] at herr
  -- Bound the product ∏_{k ∈ small₂} (1 + α ^ k) < 5 / 4
  set α : ℝ := (2 * (r : ℝ)) / (m₁ : ℝ)
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_half : α ≤ 1 / 2 := by
    dsimp [α]
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
    rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : 2 * r * 2 ≤ 1 * m₁)
  have hcount_small2 : ∀ k, 2 ≤ k → small₂.count k ≤ M := by
    intro k hk2
    have hle1 : small₂.count k ≤ p.parts.count k := by
      have hsub1 : small₂ ≤ small := Multiset.filter_le _ _
      have hsub2 : small ≤ p.parts := Multiset.filter_le _ _
      exact Multiset.count_le_of_le k (hsub1.trans hsub2)
    exact hle1.trans (hmk_le k hk2)
  have hsum_pow : (small₂.map (fun k => α ^ k)).sum ≤ 2 * (M : ℝ) * α ^ 2 :=
    multiset_sum_pow_le small₂ d M α hsmall2_mem hcount_small2 hα_nn hα_half
  have h2Mα2 : 2 * (M : ℝ) * α ^ 2 ≤ 1 / 5 := by
    have hm1_ge_real : (Nat.sqrt n : ℝ) / 20 ≤ (m₁ : ℝ) := by
      have h1 : Nat.sqrt n ≤ 20 * m₁ := by omega
      have h2 : (Nat.sqrt n : ℝ) ≤ 20 * (m₁ : ℝ) := by exact_mod_cast h1
      linarith
    have hsqrt_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt n)
    have hL_pos : (0 : ℝ) < (L_log : ℝ) := by exact_mod_cast (by omega : 0 < L_log)
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
    have hα_bound : α ≤ 40 * (r : ℝ) / (Nat.sqrt n : ℝ) := by
      dsimp [α]
      rw [div_le_div_iff₀ hm1_pos hsqrt_pos]
      have h1 : Nat.sqrt n ≤ 20 * m₁ := by omega
      have h2 : (Nat.sqrt n : ℝ) ≤ 20 * (m₁ : ℝ) := by exact_mod_cast h1
      calc 2 * (r : ℝ) * (Nat.sqrt n : ℝ)
          ≤ 2 * (r : ℝ) * (20 * (m₁ : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 40 * (r : ℝ) * (m₁ : ℝ) := by ring
    have hr_sq_real : (r : ℝ) ^ 2 * (L_log : ℝ) ^ 2 ≤ (Nat.sqrt n : ℝ) := by
      exact_mod_cast hr_sq_L
    have hα_sq : α ^ 2 ≤ 1600 * (r : ℝ) ^ 2 / (Nat.sqrt n : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hα_nn hα_bound 2
      have h2 : (40 * (r : ℝ) / (Nat.sqrt n : ℝ)) ^ 2 = 1600 * (r : ℝ) ^ 2 / (Nat.sqrt n : ℝ) ^ 2 := by ring
      rwa [h2] at h1
    have hM_cast : (M : ℝ) = 10 * (Nat.sqrt n : ℝ) * (L_log : ℝ) := by
      dsimp [M]; push_cast; ring
    have hL_ge_real : (200001 : ℝ) ≤ (L_log : ℝ) := by exact_mod_cast hL_ge
    calc 2 * (M : ℝ) * α ^ 2
        ≤ 2 * (10 * (Nat.sqrt n : ℝ) * (L_log : ℝ)) * (1600 * (r : ℝ) ^ 2 / (Nat.sqrt n : ℝ) ^ 2) := by
          rw [hM_cast]
          exact mul_le_mul_of_nonneg_left hα_sq (by positivity)
      _ = 32000 * ((r : ℝ) ^ 2 * (L_log : ℝ) ^ 2) / ((Nat.sqrt n : ℝ) * (L_log : ℝ)) := by
          field_simp; ring
      _ ≤ 32000 * (Nat.sqrt n : ℝ) / ((Nat.sqrt n : ℝ) * (L_log : ℝ)) := by
          gcongr
      _ = 32000 / (L_log : ℝ) := by field_simp
      _ ≤ 1 / 5 := by
          rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 5)]
          linarith
  have hprod_lt : (small₂.map (fun k => (1 : ℝ) + α ^ k)).prod < 5 / 4 :=
    lt_of_le_of_lt (le_trans (multiset_prod_one_add_le_exp small₂ α hα_nn)
      (Real.exp_le_exp.mpr (le_trans hsum_pow h2Mα2))) exp_fifth_lt
  -- Main term lower bound: main ≥ C(m₁ - r - 1, r) * sytCount (n - 1) B_rest > 0
  have hmain_ge : (Nat.choose (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) ≤
      (sytCount n (insert (n - 1 + m₁ - r) B_rest) : ℝ) := by
    have hLT : ∀ x ∈ B_rest, x < n - 1 + m₁ - r := fun x hx => by
      have := hmax_r x hx; omega
    have hnat := sytCount_insert_ge (by omega) m₁ B_rest hBcard (n - 1 + m₁ - r) hLT (by rw [hexcess]; omega)
    rw [hexcess] at hnat
    exact_mod_cast hnat
  have hchoose_pos : (0 : ℝ) < (Nat.choose (m₁ - r - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ m₁ - r - 1)
  have hf_pos : (0 : ℝ) < (sytCount (n - 1) B_rest : ℝ) := by
    exact_mod_cast sytCount_pos r B_rest hBcard hexcess
  have hprod_pos : (0 : ℝ) < (Nat.choose (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) :=
    mul_pos hchoose_pos hf_pos
  have herr_strict :
      ((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * (2 * (Nat.choose (m₁ - r - 1) r : ℝ)) *
        (sytCount (n - 1) B_rest : ℝ) <
      (Nat.choose (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) := by
    have hfactor : ((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * 2 < 1 := by
      linarith only [hprod_lt]
    calc ((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * (2 * (Nat.choose (m₁ - r - 1) r : ℝ)) *
          (sytCount (n - 1) B_rest : ℝ)
        = (((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * 2) *
          ((Nat.choose (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ)) := by ring
      _ < 1 * ((Nat.choose (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ)) :=
          mul_lt_mul_of_pos_right hfactor hprod_pos
      _ = (Nat.choose (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) := one_mul _
  have hentry_real_pos : (0 : ℝ) < (myEntry shape p : ℝ) := by
    have habs_sub := (abs_sub_le_iff.mp herr).2
    linarith only [habs_sub, hmain_ge, herr_strict]
  exact_mod_cast hentry_real_pos

end OMA.P_mo_420865_R1_H2

theorem OMA.solution : OMA.R_mo_420865_R1.H2 := by
  refine ⟨2 ^ 200000, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2 ^ 1) (le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn)
  have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 2 ^ 2) (le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn)
  have hn12 : 12 ≤ n := le_trans (by decide : 12 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: rowDefect shape = 0 → entry shape p = 1
    intro shape hdef p
    rw [OMA.R_mo_420865_R1.rowDefect_eq] at hdef
    rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
    exact OMA.P_mo_420865_R1_H2.part1_rowDefect_zero hn1 shape hdef p
  · -- Part 2: 0 < rowDefect shape ≤ cutoff n → shortLocal, typical > 0, rough = 0
    intro shape hpos hle
    rw [OMA.R_mo_420865_R1.rowDefect_eq] at hpos hle
    rw [OMA.R_mo_420865_R1.cutoff_eq] at hle
    have hsqrt_le : Nat.sqrt (Nat.sqrt n) / (Nat.log2 (n + 1) + 1) ≤ n / 4 := by
      have h1 : Nat.sqrt (Nat.sqrt n) / (Nat.log2 (n + 1) + 1) ≤ Nat.sqrt n :=
        (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
      have hsq : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hbig : 4 ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        exact le_trans (by decide : 16 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn)
      have h2 : 4 * Nat.sqrt n ≤ n := by nlinarith
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.R_mo_420865_R1.shortLocal_iff, OMA.R_mo_420865_R1.cutoff_eq]
      intro p q hagree
      rw [OMA.R_mo_420865_R1.entry_formula, OMA.R_mo_420865_R1.entry_formula,
          ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact OMA.P_mo_420865_R1_H2.part2_shortLocal hn4 hsqrt_le shape hpos hle p q hagree
    · intro p htyp
      rw [OMA.R_mo_420865_R1.typical_iff] at htyp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact OMA.P_mo_420865_R1_H2.part2_typical hn shape hpos hle p htyp.1 htyp.2
    · obtain ⟨b, hb, hrough⟩ := OMA.P_mo_420865_R1_H2.part2_rough hn4 hsqrt_le shape hpos hle
      refine ⟨b, hb, fun p hp => ?_⟩
      rw [OMA.R_mo_420865_R1.rough_iff, OMA.R_mo_420865_R1.cutoff_eq] at hp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact hrough p hp
  · -- Part 3: transpose identity
    intro shape
    obtain ⟨ν, hdef, htr⟩ := OMA.P_mo_420865_R1_H2.part3_transpose shape
    refine ⟨ν, ?_, ?_⟩
    · rw [OMA.R_mo_420865_R1.rowDefect_eq, OMA.R_mo_420865_R1.colDefect_eq]
      exact hdef
    · intro p
      rw [OMA.R_mo_420865_R1.entry_formula, OMA.R_mo_420865_R1.entry_formula,
          ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      have h := htr p
      by_cases h2 : (n + p.parts.card) % 2 = 1
      · rw [if_pos h2] at h
        split_ifs with h1
        · exact h
        · rw [OMA.R_mo_420865_R1.oddPart_iff] at h1; exact absurd h2 h1
      · rw [if_neg h2] at h
        split_ifs with h1
        · rw [OMA.R_mo_420865_R1.oddPart_iff] at h1; exact absurd h1 h2
        · exact h
  · -- Part 4: self-transpose
    intro shape hself
    rw [OMA.R_mo_420865_R1.selfTranspose_iff] at hself
    obtain ⟨hodd, k, hlong, hzero⟩ := OMA.P_mo_420865_R1_H2.part4_selfTranspose hn12 shape hself
    refine ⟨?_, k, ?_, ?_⟩
    · intro p hp
      rw [OMA.R_mo_420865_R1.oddPart_iff] at hp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact hodd p hp
    · rw [OMA.R_mo_420865_R1.longOdd_iff]; exact hlong
    · intro p hp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact hzero p hp
