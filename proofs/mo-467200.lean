import OMAStatements.S_mo_467200

open OMA.S_mo_467200

namespace OMA.P_mo_467200

private lemma insertNth_update {A : Type*} (a : A) {n : ℕ} (k : Fin (n + 2))
    (f : Fin (n + 1) → A) (i : Fin (n + 1)) (x : A) :
    k.insertNth (α := fun _ => A) a (Function.update f i x) =
      Function.update (k.insertNth (α := fun _ => A) a f) (k.succAbove i) x := by
  funext j
  by_cases hj : j = k
  · subst j
    rw [Fin.insertNth_apply_same, Function.update_of_ne (Fin.succAbove_ne k i).symm,
      Fin.insertNth_apply_same]
  · rcases Fin.exists_succAbove_eq hj with ⟨m, rfl⟩
    rw [Fin.insertNth_apply_succAbove]
    by_cases hm : m = i
    · subst m
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hm,
        Function.update_of_ne (fun h => hm (Fin.succAbove_right_injective h)),
        Fin.insertNth_apply_succAbove]

private lemma insertNth_val_lt {A : Type*} (a : A) {n : ℕ} (k : Fin (n + 2))
    (f : Fin (n + 1) → A) (j : Fin (n + 2)) (hlt : j.1 < k.1) :
    k.insertNth (α := fun _ => A) a f j = f ⟨j.1, by omega⟩ := by
  have hj : j = k.succAbove ⟨j.1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.succAbove, Fin.lt_def, hlt]
  conv_lhs => rw [hj]
  exact Fin.insertNth_apply_succAbove (α := fun _ => A) k a f ⟨j.1, by omega⟩

private lemma insertNth_val_gt {A : Type*} (a : A) {n : ℕ} (k : Fin (n + 2))
    (f : Fin (n + 1) → A) (j : Fin (n + 2)) (hgt : k.1 < j.1) :
    k.insertNth (α := fun _ => A) a f j = f ⟨j.1 - 1, by omega⟩ := by
  have hj : j = k.succAbove ⟨j.1 - 1, by omega⟩ := by
    apply Fin.ext
    unfold Fin.succAbove
    split_ifs with h
    · rw [Fin.lt_def] at h; dsimp at h; omega
    · dsimp; omega
  conv_lhs => rw [hj]
  exact Fin.insertNth_apply_succAbove (α := fun _ => A) k a f ⟨j.1 - 1, by omega⟩

private lemma insertNth_val_eq {A : Type*} (a : A) {n : ℕ} (k : Fin (n + 2))
    (f : Fin (n + 1) → A) (j : Fin (n + 2)) (heq : j.1 = k.1) :
    k.insertNth (α := fun _ => A) a f j = a := by
  have hjk : j = k := Fin.ext heq
  subst j
  exact Fin.insertNth_apply_same (α := fun _ => A) k a f

private lemma lof_tprod_eq_of_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {m n : ℕ} (h : m = n)
    (u : Fin (m + 1) → A) (v : Fin (n + 1) → A)
    (huv : ∀ k : Fin (m + 1), u k = v ⟨k.1, by omega⟩) :
    DirectSum.lof R ℕ (CechAlexander R A) m (PiTensorProduct.tprod R u) =
      DirectSum.lof R ℕ (CechAlexander R A) n (PiTensorProduct.tprod R v) := by
  subst h
  congr 1
  congr 1
  funext k
  exact huv k

/-! ### Construction of the differential `d` -/

private noncomputable def cofaceML (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) (k : Fin (n + 2)) :
    MultilinearMap R (fun _ : Fin (n + 1) => A) (CechAlexander R A (n + 1)) where
  toFun f := PiTensorProduct.tprod R (k.insertNth (α := fun _ => A) (1 : A) f)
  map_update_add' := by
    intro instD f i x y
    rcases Subsingleton.elim instD (instDecidableEqFin (n + 1)) with rfl
    rw [insertNth_update, insertNth_update, insertNth_update, MultilinearMap.map_update_add]
  map_update_smul' := by
    intro instD f i r x
    rcases Subsingleton.elim instD (instDecidableEqFin (n + 1)) with rfl
    rw [insertNth_update, insertNth_update, MultilinearMap.map_update_smul]

private noncomputable def diffDeg (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (n : ℕ) :
    CechAlexander R A n →ₗ[R] TotalComplex R A :=
  (DirectSum.lof R ℕ (CechAlexander R A) (n + 1)).comp
    (∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ) : R) • PiTensorProduct.lift (cofaceML R A n k))

private noncomputable def diffTotal (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    TotalComplex R A →ₗ[R] TotalComplex R A :=
  DirectSum.toModule R ℕ (TotalComplex R A) (diffDeg R A)

private lemma diffTotal_lof_tprod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) (f : Fin (n + 1) → A) :
    diffTotal R A (DirectSum.lof R ℕ (CechAlexander R A) n (PiTensorProduct.tprod R f)) =
      DirectSum.lof R ℕ (CechAlexander R A) (n + 1)
        (∑ k : Fin (n + 2),
          ((-1 : ℤ) ^ (k : ℕ) : R) • PiTensorProduct.tprod R (k.insertNth (1 : A) f)) := by
  dsimp [diffTotal]
  rw [DirectSum.toModule_lof]
  dsimp [diffDeg]
  rw [LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, PiTensorProduct.lift.tprod]
  rfl

/-! ### Construction of the Alexander-Whitney cup product `mul` -/

private lemma splice_update_left_lt {A : Type*} [Mul A] {p q : ℕ}
    (f : Fin (p + 1) → A) (g : Fin (q + 1) → A)
    (i : Fin (p + 1)) (hi : i.1 < p) (x : A) :
    splice (Function.update f i x) g = Function.update (splice f g) ⟨i.1, by omega⟩ x := by
  funext k
  by_cases hki : k.1 = i.1
  · have hkeq : k = ⟨i.1, by omega⟩ := Fin.ext hki
    rw [hkeq, Function.update_self]
    dsimp [splice]
    rw [dif_pos hi, Function.update_self]
  · have hkne : k ≠ ⟨i.1, by omega⟩ := fun h => hki (congrArg Fin.val h)
    rw [Function.update_of_ne hkne]
    dsimp [splice]
    split_ifs with hlt heq
    · rw [Function.update_of_ne (fun h => hki (congrArg Fin.val h))]
    · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    · rfl

private lemma splice_update_left_last {A : Type*} [Mul A] {p q : ℕ}
    (f : Fin (p + 1) → A) (g : Fin (q + 1) → A)
    (i : Fin (p + 1)) (hi : i.1 = p) (x : A) :
    splice (Function.update f i x) g =
      Function.update (splice f g) ⟨p, by omega⟩ (x * g ⟨0, by omega⟩) := by
  funext k
  have hieq : (⟨p, by omega⟩ : Fin (p + 1)) = i := Fin.ext hi.symm
  by_cases hkp : k.1 = p
  · have hkeq : k = ⟨p, by omega⟩ := Fin.ext hkp
    rw [hkeq, Function.update_self]
    dsimp [splice]
    simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    rw [hieq, Function.update_self]
  · have hkne : k ≠ ⟨p, by omega⟩ := fun h => hkp (congrArg Fin.val h)
    rw [Function.update_of_ne hkne]
    dsimp [splice]
    split_ifs with hlt
    · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    · rfl

private lemma splice_update_right_zero {A : Type*} [Mul A] {p q : ℕ}
    (f : Fin (p + 1) → A) (g : Fin (q + 1) → A)
    (j : Fin (q + 1)) (hj : j.1 = 0) (x : A) :
    splice f (Function.update g j x) =
      Function.update (splice f g) ⟨p, by omega⟩ (f ⟨p, by omega⟩ * x) := by
  funext k
  have hjeq : (0 : Fin (q + 1)) = j := Fin.ext hj.symm
  by_cases hkp : k.1 = p
  · have hkeq : k = ⟨p, by omega⟩ := Fin.ext hkp
    rw [hkeq, Function.update_self]
    dsimp [splice]
    simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    rw [hjeq, Function.update_self]
  · have hkne : k ≠ ⟨p, by omega⟩ := fun h => hkp (congrArg Fin.val h)
    rw [Function.update_of_ne hkne]
    dsimp [splice]
    split_ifs with hlt
    · rfl
    · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]

private lemma splice_update_right_pos {A : Type*} [Mul A] {p q : ℕ}
    (f : Fin (p + 1) → A) (g : Fin (q + 1) → A)
    (j : Fin (q + 1)) (hj : 0 < j.1) (x : A) :
    splice f (Function.update g j x) =
      Function.update (splice f g) ⟨p + j.1, by omega⟩ x := by
  funext k
  by_cases hkj : k.1 = p + j.1
  · have hkeq : k = ⟨p + j.1, by omega⟩ := Fin.ext hkj
    rw [hkeq, Function.update_self]
    dsimp [splice]
    have hnot1 : ¬ p + j.1 < p := by omega
    have hnot2 : ¬ p + j.1 = p := by omega
    rw [dif_neg hnot1, if_neg hnot2]
    have hsub : (⟨p + j.1 - p, by omega⟩ : Fin (q + 1)) = j := Fin.ext (by dsimp; omega)
    rw [hsub, Function.update_self]
  · have hkne : k ≠ ⟨p + j.1, by omega⟩ := fun h => hkj (congrArg Fin.val h)
    rw [Function.update_of_ne hkne]
    dsimp [splice]
    split_ifs with hlt heq
    · rfl
    · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]

private noncomputable def mulRightML (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    {p q : ℕ} (f : Fin (p + 1) → A) :
    MultilinearMap R (fun _ : Fin (q + 1) => A) (TotalComplex R A) where
  toFun g := DirectSum.lof R ℕ (CechAlexander R A) (p + q) (PiTensorProduct.tprod R (splice f g))
  map_update_add' := by
    intro instD g j x y
    rcases Subsingleton.elim instD (instDecidableEqFin (q + 1)) with rfl
    by_cases hj : j.1 = 0
    · rw [splice_update_right_zero f g j hj, splice_update_right_zero f g j hj,
        splice_update_right_zero f g j hj, mul_add, MultilinearMap.map_update_add, map_add]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      rw [splice_update_right_pos f g j hjpos, splice_update_right_pos f g j hjpos,
        splice_update_right_pos f g j hjpos, MultilinearMap.map_update_add, map_add]
  map_update_smul' := by
    intro instD g j r x
    rcases Subsingleton.elim instD (instDecidableEqFin (q + 1)) with rfl
    by_cases hj : j.1 = 0
    · rw [splice_update_right_zero f g j hj, splice_update_right_zero f g j hj,
        mul_smul_comm, MultilinearMap.map_update_smul, map_smul]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      rw [splice_update_right_pos f g j hjpos, splice_update_right_pos f g j hjpos,
        MultilinearMap.map_update_smul, map_smul]

private noncomputable def mulLeftML (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (p q : ℕ) :
    MultilinearMap R (fun _ : Fin (p + 1) => A) (CechAlexander R A q →ₗ[R] TotalComplex R A) where
  toFun f := PiTensorProduct.lift (mulRightML R A f)
  map_update_add' := by
    intro instD f i x y
    rcases Subsingleton.elim instD (instDecidableEqFin (p + 1)) with rfl
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro g
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, PiTensorProduct.lift.tprod]
    dsimp [mulRightML]
    by_cases hi : i.1 < p
    · rw [splice_update_left_lt f g i hi, splice_update_left_lt f g i hi,
        splice_update_left_lt f g i hi, MultilinearMap.map_update_add, map_add]
    · have hieq : i.1 = p := by omega
      rw [splice_update_left_last f g i hieq, splice_update_left_last f g i hieq,
        splice_update_left_last f g i hieq, add_mul, MultilinearMap.map_update_add, map_add]
  map_update_smul' := by
    intro instD f i r x
    rcases Subsingleton.elim instD (instDecidableEqFin (p + 1)) with rfl
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro g
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, PiTensorProduct.lift.tprod]
    dsimp [mulRightML]
    by_cases hi : i.1 < p
    · rw [splice_update_left_lt f g i hi, splice_update_left_lt f g i hi,
        MultilinearMap.map_update_smul, map_smul]
    · have hieq : i.1 = p := by omega
      rw [splice_update_left_last f g i hieq, splice_update_left_last f g i hieq,
        smul_mul_assoc, MultilinearMap.map_update_smul, map_smul]

private noncomputable def mulTotal (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    TotalComplex R A →ₗ[R] TotalComplex R A →ₗ[R] TotalComplex R A :=
  DirectSum.toModule R ℕ (TotalComplex R A →ₗ[R] TotalComplex R A) fun p =>
    (DirectSum.toModule R ℕ (CechAlexander R A p →ₗ[R] TotalComplex R A) fun q =>
      (PiTensorProduct.lift (mulLeftML R A p q)).flip).flip

private lemma mulTotal_lof_tprod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (p q : ℕ) (f : Fin (p + 1) → A) (g : Fin (q + 1) → A) :
    mulTotal R A
      (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
      (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g)) =
      DirectSum.lof R ℕ (CechAlexander R A) (p + q) (PiTensorProduct.tprod R (splice f g)) := by
  dsimp [mulTotal]
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply,
    PiTensorProduct.lift.tprod]
  dsimp [mulLeftML]
  rw [PiTensorProduct.lift.tprod]
  rfl

/-! ### Extensionality on `TotalComplex` -/

private lemma total_lin_ext {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommMonoid M] [Module R M]
    (L₁ L₂ : TotalComplex R A →ₗ[R] M)
    (h : ∀ (n : ℕ) (f : Fin (n + 1) → A),
      L₁ (DirectSum.lof R ℕ (CechAlexander R A) n (PiTensorProduct.tprod R f)) =
        L₂ (DirectSum.lof R ℕ (CechAlexander R A) n (PiTensorProduct.tprod R f))) :
    L₁ = L₂ := by
  apply DirectSum.linearMap_ext
  intro n
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  exact h n f

/-! ### Cochain condition `d ∘ d = 0` -/

private lemma insertNth_comm {A : Type*} (a : A) {n : ℕ} (j : Fin (n + 3)) (i : Fin (n + 2))
    (f : Fin (n + 1) → A) (hji : j.1 ≤ i.1) :
    j.insertNth (α := fun _ => A) a (i.insertNth (α := fun _ => A) a f) =
      i.succ.insertNth (α := fun _ => A) a
        ((⟨j.1, by omega⟩ : Fin (n + 2)).insertNth (α := fun _ => A) a f) := by
  funext k
  by_cases hkj : k.1 < j.1
  · rw [insertNth_val_lt a j _ k hkj, insertNth_val_lt a i f _ (by dsimp; omega),
      insertNth_val_lt a i.succ _ k (by simp; omega),
      insertNth_val_lt a ⟨j.1, by omega⟩ f _ (by simp; omega)]
  · by_cases hkjeq : k.1 = j.1
    · rw [insertNth_val_eq a j _ k hkjeq,
        insertNth_val_lt a i.succ _ k (by simp; omega),
        insertNth_val_eq a ⟨j.1, by omega⟩ f _ (by simp; omega)]
    · by_cases hki : k.1 < i.1 + 1
      · rw [insertNth_val_gt a j _ k (by omega),
          insertNth_val_lt a i f _ (by simp; omega),
          insertNth_val_lt a i.succ _ k (by simp; omega),
          insertNth_val_gt a ⟨j.1, by omega⟩ f _ (by simp; omega)]
      · by_cases hkieq : k.1 = i.1 + 1
        · rw [insertNth_val_gt a j _ k (by omega),
            insertNth_val_eq a i f _ (by simp; omega),
            insertNth_val_eq a i.succ _ k (by simp; omega)]
        · rw [insertNth_val_gt a j _ k (by omega),
            insertNth_val_gt a i f _ (by simp; omega),
            insertNth_val_gt a i.succ _ k (by simp; omega),
            insertNth_val_gt a ⟨j.1, by omega⟩ f _ (by simp; omega)]

private lemma diffTotal_comp_diffTotal {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : TotalComplex R A) :
    diffTotal R A (diffTotal R A x) = 0 := by
  have hlin : (diffTotal R A).comp (diffTotal R A) = 0 := by
    apply total_lin_ext
    intro n f
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [diffTotal_lof_tprod, map_sum, map_sum]
    simp_rw [map_smul, diffTotal_lof_tprod, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_product']
    let τ : Fin (n + 3) × Fin (n + 2) → Fin (n + 3) × Fin (n + 2) := fun p =>
      if h : p.1.1 ≤ p.2.1 then (p.2.succ, ⟨p.1.1, by omega⟩)
      else (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩)
    refine Finset.sum_involution (fun p _ => τ p) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro p _
      by_cases h : p.1.1 ≤ p.2.1
      · have hτ : τ p = (p.2.succ, ⟨p.1.1, by omega⟩) := dif_pos h
        rw [hτ]
        have hvec := insertNth_comm (1 : A) p.1 p.2 f h
        rw [hvec, ← add_smul]
        have hsign : (((-1 : ℤ) ^ p.2.1 : R) * ((-1 : ℤ) ^ p.1.1 : R)) +
            (((-1 : ℤ) ^ p.1.1 : R) * ((-1 : ℤ) ^ (p.2.succ : ℕ) : R)) = 0 := by
          simp only [Fin.val_succ, pow_succ]
          push_cast
          ring
        rw [hsign, zero_smul]
      · have hτ : τ p = (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩) := dif_neg h
        rw [hτ]
        have hle : p.2.castSucc.1 ≤ (⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).1 := by
          simp only [Fin.val_castSucc]
          omega
        have hvec := insertNth_comm (1 : A) p.2.castSucc ⟨p.1.1 - 1, by omega⟩ f hle
        have heq1 : (⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).succ = p.1 := by
          apply Fin.ext; simp only [Fin.val_succ]; omega
        have heq2 : (⟨p.2.castSucc.1, by omega⟩ : Fin (n + 2)) = p.2 := by
          apply Fin.ext; simp only [Fin.val_castSucc]
        rw [heq1, heq2] at hvec
        rw [← hvec, ← add_smul]
        have hsign : (((-1 : ℤ) ^ p.2.1 : R) * ((-1 : ℤ) ^ p.1.1 : R)) +
            (((-1 : ℤ) ^ (p.1.1 - 1) : R) * ((-1 : ℤ) ^ p.2.castSucc.1 : R)) = 0 := by
          have hp1 : p.1.1 = (p.1.1 - 1) + 1 := by omega
          conv_lhs => rw [hp1]
          simp only [Fin.val_castSucc, pow_succ]
          push_cast
          ring
        rw [hsign, zero_smul]
    · intro p _ _ hfix
      by_cases h : p.1.1 ≤ p.2.1
      · have hτ : τ p = (p.2.succ, ⟨p.1.1, by omega⟩) := dif_pos h
        rw [hτ] at hfix
        have h1 := congrArg (fun q : Fin (n + 3) × Fin (n + 2) => q.1.1) hfix
        simp only [Fin.val_succ] at h1
        omega
      · have hτ : τ p = (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩) := dif_neg h
        rw [hτ] at hfix
        have h1 := congrArg (fun q : Fin (n + 3) × Fin (n + 2) => q.1.1) hfix
        simp only [Fin.val_castSucc] at h1
        omega
    · intro p _
      by_cases h : p.1.1 ≤ p.2.1
      · have h1 : τ p = (p.2.succ, ⟨p.1.1, by omega⟩) := dif_pos h
        rw [h1]
        dsimp [τ]
        rw [dif_neg (by omega)]
      · have h1 : τ p = (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩) := dif_neg h
        rw [h1]
        dsimp [τ]
        rw [dif_pos (by omega)]
        ext
        · dsimp; omega
        · rfl
  exact LinearMap.congr_fun hlin x

/-! ### Associativity and unit of `mulTotal` -/

private lemma mulTotal_assoc {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x y z : TotalComplex R A) :
    mulTotal R A (mulTotal R A x y) z = mulTotal R A x (mulTotal R A y z) := by
  have h1 : ∀ (p : ℕ) (f : Fin (p + 1) → A) (q : ℕ) (g : Fin (q + 1) → A)
      (r : ℕ) (h : Fin (r + 1) → A),
      mulTotal R A
        (mulTotal R A
          (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
          (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g)))
        (DirectSum.lof R ℕ (CechAlexander R A) r (PiTensorProduct.tprod R h)) =
      mulTotal R A
        (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
        (mulTotal R A
          (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g))
          (DirectSum.lof R ℕ (CechAlexander R A) r (PiTensorProduct.tprod R h))) := by
    intro p f q g r h
    rw [mulTotal_lof_tprod, mulTotal_lof_tprod, mulTotal_lof_tprod, mulTotal_lof_tprod]
    refine lof_tprod_eq_of_eq (Nat.add_assoc p q r) _ _ fun k => ?_
    simp only [splice]
    split_ifs <;> try omega
    all_goals try rfl
    all_goals try (rw [mul_assoc]; congr 3; apply Fin.ext; dsimp; omega)
    all_goals try (congr 2; apply Fin.ext; dsimp; omega)
    all_goals try (congr 1; apply Fin.ext; dsimp; omega)
  have h2 : ∀ (p : ℕ) (f : Fin (p + 1) → A) (q : ℕ) (g : Fin (q + 1) → A),
      mulTotal R A
        (mulTotal R A
          (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
          (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g))) z =
      mulTotal R A
        (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
        (mulTotal R A
          (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g)) z) := by
    intro p f q g
    let L₁ : TotalComplex R A →ₗ[R] TotalComplex R A :=
      mulTotal R A (mulTotal R A
        (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
        (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g)))
    let L₂ : TotalComplex R A →ₗ[R] TotalComplex R A :=
      (mulTotal R A (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))).comp
        (mulTotal R A (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g)))
    exact LinearMap.congr_fun (total_lin_ext L₁ L₂ fun r h => h1 p f q g r h) z
  have h3 : ∀ (p : ℕ) (f : Fin (p + 1) → A),
      mulTotal R A
        (mulTotal R A (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f)) y) z =
      mulTotal R A
        (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
        (mulTotal R A y z) := by
    intro p f
    let L₁ : TotalComplex R A →ₗ[R] TotalComplex R A :=
      ((mulTotal R A).flip z).comp
        (mulTotal R A (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f)))
    let L₂ : TotalComplex R A →ₗ[R] TotalComplex R A :=
      (mulTotal R A (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))).comp
        ((mulTotal R A).flip z)
    exact LinearMap.congr_fun (total_lin_ext L₁ L₂ fun q g => h2 p f q g) y
  let L₁ : TotalComplex R A →ₗ[R] TotalComplex R A :=
    ((mulTotal R A).flip z).comp ((mulTotal R A).flip y)
  let L₂ : TotalComplex R A →ₗ[R] TotalComplex R A :=
    (mulTotal R A).flip (mulTotal R A y z)
  exact LinearMap.congr_fun (total_lin_ext L₁ L₂ fun p f => h3 p f) x

private lemma mulTotal_one_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : TotalComplex R A) :
    mulTotal R A (DirectSum.lof R ℕ (CechAlexander R A) 0
      (PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))) x = x := by
  let unit := DirectSum.lof R ℕ (CechAlexander R A) 0
    (PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))
  have hlin : mulTotal R A unit = LinearMap.id := by
    apply total_lin_ext
    intro n f
    rw [LinearMap.id_apply, mulTotal_lof_tprod]
    refine lof_tprod_eq_of_eq (Nat.zero_add n) _ _ fun k => ?_
    dsimp [splice]
    split_ifs with heq
    · rw [one_mul]; congr 1; apply Fin.ext; dsimp; omega
    · rfl
  exact LinearMap.congr_fun hlin x

private lemma mulTotal_one_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : TotalComplex R A) :
    mulTotal R A x (DirectSum.lof R ℕ (CechAlexander R A) 0
      (PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))) = x := by
  let unit := DirectSum.lof R ℕ (CechAlexander R A) 0
    (PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))
  have hlin : (mulTotal R A).flip unit = LinearMap.id := by
    apply total_lin_ext
    intro n f
    rw [LinearMap.flip_apply, LinearMap.id_apply, mulTotal_lof_tprod]
    refine lof_tprod_eq_of_eq (Nat.add_zero n) _ _ fun k => ?_
    dsimp [splice]
    split_ifs with hlt heq
    · rfl
    · rw [mul_one]; congr 1; apply Fin.ext; exact heq.symm
    · omega
  exact LinearMap.congr_fun hlin x

/-! ### Graded Leibniz rule -/

private lemma leibniz_tprod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (p q : ℕ) (f : Fin (p + 1) → A) (g : Fin (q + 1) → A) :
    diffTotal R A
      (mulTotal R A
        (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
        (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g))) =
      mulTotal R A
        (diffTotal R A (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f)))
        (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g)) +
      ((-1 : ℤ) ^ p : R) •
        mulTotal R A
          (DirectSum.lof R ℕ (CechAlexander R A) p (PiTensorProduct.tprod R f))
          (diffTotal R A (DirectSum.lof R ℕ (CechAlexander R A) q (PiTensorProduct.tprod R g))) := by
  rw [mulTotal_lof_tprod, diffTotal_lof_tprod, diffTotal_lof_tprod, diffTotal_lof_tprod]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mulTotal_lof_tprod]
  have hfirst : (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ) : R) •
      DirectSum.lof R ℕ (CechAlexander R A) (p + 1 + q)
        (PiTensorProduct.tprod R (splice (i.insertNth (1 : A) f) g))) =
      (∑ k : Fin (p + 1), ((-1 : ℤ) ^ (k : ℕ) : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
          (PiTensorProduct.tprod R ((⟨k.1, by omega⟩ : Fin (p + q + 2)).insertNth (1 : A) (splice f g)))) +
      ((-1 : ℤ) ^ (p + 1) : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + 1 + q)
          (PiTensorProduct.tprod R (splice ((Fin.last (p + 1)).insertNth (1 : A) f) g)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine lof_tprod_eq_of_eq (by omega) _ _ fun j => ?_
    dsimp [splice]
    split_ifs with hlt heq
    · by_cases hjk : j.1 < k.1
      · rw [insertNth_val_lt (1 : A) k.castSucc f _ (by simp; omega),
          insertNth_val_lt (1 : A) ⟨k.1, by omega⟩ (splice f g) _ (by simp; omega)]
        dsimp [splice]
        rw [dif_pos (by omega)]
      · by_cases hjkeq : j.1 = k.1
        · rw [insertNth_val_eq (1 : A) k.castSucc f _ (by simp; omega),
            insertNth_val_eq (1 : A) ⟨k.1, by omega⟩ (splice f g) _ (by simp; omega)]
        · rw [insertNth_val_gt (1 : A) k.castSucc f _ (by simp; omega),
            insertNth_val_gt (1 : A) ⟨k.1, by omega⟩ (splice f g) _ (by simp; omega)]
          dsimp [splice]
          rw [dif_pos (by omega)]
    · rw [insertNth_val_gt (1 : A) k.castSucc f _ (by simp; omega),
        insertNth_val_gt (1 : A) ⟨k.1, by omega⟩ (splice f g) _ (by simp; omega)]
      dsimp [splice]
      have hnot : ¬ (j.1 - 1 < p) := by omega
      have heqp : j.1 - 1 = p := by omega
      rw [dif_neg hnot, if_pos heqp]
    · rw [insertNth_val_gt (1 : A) ⟨k.1, by omega⟩ (splice f g) _ (by simp; omega)]
      dsimp [splice]
      have hnot1 : ¬ (j.1 - 1 < p) := by omega
      have hnot2 : ¬ (j.1 - 1 = p) := by omega
      rw [dif_neg hnot1, if_neg hnot2]
      congr 1; apply Fin.ext; simp only; omega
  have hsecond : ((-1 : ℤ) ^ p : R) •
      (∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ) : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + (q + 1))
          (PiTensorProduct.tprod R (splice f (j.insertNth (1 : A) g)))) =
      ((-1 : ℤ) ^ p : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + (q + 1))
          (PiTensorProduct.tprod R (splice f ((0 : Fin (q + 2)).insertNth (1 : A) g))) +
      ∑ l : Fin (q + 1), ((-1 : ℤ) ^ (p + 1 + l.1) : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
          (PiTensorProduct.tprod R
            ((⟨p + 1 + l.1, by omega⟩ : Fin (p + q + 2)).insertNth (1 : A) (splice f g))) := by
    rw [Fin.sum_univ_succ, smul_add, Finset.smul_sum]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul]
      have hsign : (((-1 : ℤ) ^ p : R) * ((-1 : ℤ) ^ (l.succ : ℕ) : R)) =
          ((-1 : ℤ) ^ (p + 1 + l.1) : R) := by
        simp only [Fin.val_succ]
        rw [show p + 1 + l.1 = p + (l.1 + 1) by omega, pow_add]
        push_cast
        ring
      rw [hsign]
      congr 1
      refine lof_tprod_eq_of_eq (by omega) _ _ fun j => ?_
      dsimp [splice]
      split_ifs with hlt heq
      · rw [insertNth_val_lt (1 : A) ⟨p + 1 + l.1, by omega⟩ (splice f g) _ (by simp; omega)]
        dsimp [splice]
        rw [dif_pos (by omega)]
      · rw [insertNth_val_lt (1 : A) l.succ g _ (by simp),
          insertNth_val_lt (1 : A) ⟨p + 1 + l.1, by omega⟩ (splice f g) _ (by simp; omega)]
        dsimp [splice]
        rw [dif_neg (by omega), if_pos (by omega)]
      · by_cases hjl : j.1 < p + 1 + l.1
        · rw [insertNth_val_lt (1 : A) l.succ g _ (by simp; omega),
            insertNth_val_lt (1 : A) ⟨p + 1 + l.1, by omega⟩ (splice f g) _ (by simp; omega)]
          dsimp [splice]
          rw [dif_neg (by omega), if_neg (by omega)]
        · by_cases hjleq : j.1 = p + 1 + l.1
          · rw [insertNth_val_eq (1 : A) l.succ g _ (by simp; omega),
              insertNth_val_eq (1 : A) ⟨p + 1 + l.1, by omega⟩ (splice f g) _ (by simp; omega)]
          · rw [insertNth_val_gt (1 : A) l.succ g _ (by simp; omega),
              insertNth_val_gt (1 : A) ⟨p + 1 + l.1, by omega⟩ (splice f g) _ (by simp; omega)]
            dsimp [splice]
            rw [dif_neg (by omega), if_neg (by omega)]
            congr 1; apply Fin.ext; simp only; omega
  have hmid : DirectSum.lof R ℕ (CechAlexander R A) (p + 1 + q)
        (PiTensorProduct.tprod R (splice ((Fin.last (p + 1)).insertNth (1 : A) f) g)) =
      DirectSum.lof R ℕ (CechAlexander R A) (p + (q + 1))
        (PiTensorProduct.tprod R (splice f ((0 : Fin (q + 2)).insertNth (1 : A) g))) := by
    refine lof_tprod_eq_of_eq (by omega) _ _ fun j => ?_
    dsimp [splice]
    split_ifs <;> try omega
    · rw [insertNth_val_lt (1 : A) (Fin.last (p + 1)) f _ (by simp; omega)]
    · rw [insertNth_val_lt (1 : A) (Fin.last (p + 1)) f _ (by simp; omega),
        Fin.insertNth_apply_same, mul_one]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [insertNth_val_eq (1 : A) (Fin.last (p + 1)) f _ (by simp), one_mul,
        insertNth_val_gt (1 : A) (0 : Fin (q + 2)) g _ (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [insertNth_val_gt (1 : A) (0 : Fin (q + 2)) g _ (by dsimp; omega)]
      congr 1
  have hlhs : (∑ k : Fin (p + q + 2), ((-1 : ℤ) ^ (k : ℕ) : R) •
      DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
        (PiTensorProduct.tprod R (k.insertNth (1 : A) (splice f g)))) =
      (∑ k : Fin (p + 1), ((-1 : ℤ) ^ (k : ℕ) : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
          (PiTensorProduct.tprod R ((⟨k.1, by omega⟩ : Fin (p + q + 2)).insertNth (1 : A) (splice f g)))) +
      ∑ l : Fin (q + 1), ((-1 : ℤ) ^ (p + 1 + l.1) : R) •
        DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
          (PiTensorProduct.tprod R
            ((⟨p + 1 + l.1, by omega⟩ : Fin (p + q + 2)).insertNth (1 : A) (splice f g))) := by
    let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1
  rw [hfirst, hsecond, hlhs, ← hmid]
  set S1 : TotalComplex R A :=
    ∑ k : Fin (p + 1), ((-1 : ℤ) ^ (k : ℕ) : R) •
      DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
        (PiTensorProduct.tprod R ((⟨k.1, by omega⟩ : Fin (p + q + 2)).insertNth (1 : A) (splice f g)))
  set S2 : TotalComplex R A :=
    ∑ l : Fin (q + 1), ((-1 : ℤ) ^ (p + 1 + l.1) : R) •
      DirectSum.lof R ℕ (CechAlexander R A) (p + q + 1)
        (PiTensorProduct.tprod R
          ((⟨p + 1 + l.1, by omega⟩ : Fin (p + q + 2)).insertNth (1 : A) (splice f g)))
  set M : TotalComplex R A := DirectSum.lof R ℕ (CechAlexander R A) (p + 1 + q)
    (PiTensorProduct.tprod R (splice ((Fin.last (p + 1)).insertNth (1 : A) f) g))
  have hcancel : ((-1 : ℤ) ^ (p + 1) : R) • M + ((-1 : ℤ) ^ p : R) • M = 0 := by
    rw [← add_smul]
    have hs : ((-1 : ℤ) ^ (p + 1) : R) + ((-1 : ℤ) ^ p : R) = 0 := by
      rw [pow_succ]
      push_cast
      ring
    rw [hs, zero_smul]
  rw [add_assoc S1, ← add_assoc (((-1 : ℤ) ^ (p + 1) : R) • M), hcancel, zero_add]

private lemma diffTotal_leibniz {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (p q : ℕ) (x : CechAlexander R A p) (y : CechAlexander R A q) :
    diffTotal R A
      (mulTotal R A
        (DirectSum.lof R ℕ (CechAlexander R A) p x)
        (DirectSum.lof R ℕ (CechAlexander R A) q y)) =
      mulTotal R A
        (diffTotal R A (DirectSum.lof R ℕ (CechAlexander R A) p x))
        (DirectSum.lof R ℕ (CechAlexander R A) q y) +
      ((-1 : ℤ) ^ p : R) •
        mulTotal R A
          (DirectSum.lof R ℕ (CechAlexander R A) p x)
          (diffTotal R A (DirectSum.lof R ℕ (CechAlexander R A) q y)) := by
  let ι := DirectSum.lof R ℕ (CechAlexander R A)
  have hforf : ∀ (f : Fin (p + 1) → A),
      diffTotal R A (mulTotal R A (ι p (PiTensorProduct.tprod R f)) (ι q y)) =
        mulTotal R A (diffTotal R A (ι p (PiTensorProduct.tprod R f))) (ι q y) +
          ((-1 : ℤ) ^ p : R) •
            mulTotal R A (ι p (PiTensorProduct.tprod R f)) (diffTotal R A (ι q y)) := by
    intro f
    let L₁ : CechAlexander R A q →ₗ[R] TotalComplex R A :=
      ((diffTotal R A).comp (mulTotal R A (ι p (PiTensorProduct.tprod R f)))).comp (ι q)
    let L₂ : CechAlexander R A q →ₗ[R] TotalComplex R A :=
      ((mulTotal R A (diffTotal R A (ι p (PiTensorProduct.tprod R f)))).comp (ι q)) +
        ((-1 : ℤ) ^ p : R) •
          (((mulTotal R A (ι p (PiTensorProduct.tprod R f))).comp (diffTotal R A)).comp (ι q))
    have heq : L₁ = L₂ := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro g
      exact leibniz_tprod p q f g
    exact LinearMap.congr_fun heq y
  let M₁ : CechAlexander R A p →ₗ[R] TotalComplex R A :=
    ((diffTotal R A).comp ((mulTotal R A).flip (ι q y))).comp (ι p)
  let M₂ : CechAlexander R A p →ₗ[R] TotalComplex R A :=
    ((((mulTotal R A).flip (ι q y)).comp (diffTotal R A)).comp (ι p)) +
      ((-1 : ℤ) ^ p : R) • (((mulTotal R A).flip (diffTotal R A (ι q y))).comp (ι p))
  have heq : M₁ = M₂ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    exact hforf f
  exact LinearMap.congr_fun heq x

end OMA.P_mo_467200

theorem OMA.solution : type_of% @OMA.S_mo_467200.main := by
  intro R A _ _ _
  refine ⟨OMA.P_mo_467200.diffTotal R A, OMA.P_mo_467200.mulTotal R A, ?_⟩
  refine ⟨OMA.P_mo_467200.diffTotal_lof_tprod, OMA.P_mo_467200.diffTotal_comp_diffTotal,
    OMA.P_mo_467200.mulTotal_lof_tprod, OMA.P_mo_467200.mulTotal_assoc,
    OMA.P_mo_467200.mulTotal_one_left, OMA.P_mo_467200.mulTotal_one_right,
    OMA.P_mo_467200.diffTotal_leibniz, ?_⟩
  intro d' mul' hd' hmul'
  constructor
  · apply OMA.P_mo_467200.total_lin_ext
    intro n f
    rw [hd', OMA.P_mo_467200.diffTotal_lof_tprod]
  · apply OMA.P_mo_467200.total_lin_ext
    intro p f
    apply OMA.P_mo_467200.total_lin_ext
    intro q g
    rw [hmul', OMA.P_mo_467200.mulTotal_lof_tprod]
