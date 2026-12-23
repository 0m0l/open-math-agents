import OMAStatements.S_mo_196685

open OMA.S_mo_196685

/-!
# Proof of MathOverflow 196685: Beck's Iterated Cobar Construction

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice`.
-/

/-! ### Part 1: Base Case `k = 0` -/

private lemma base_case_zero (C : Cat) (F U : Functor C C) (A : Adjunction F U)
    (X : MonadAlg (adjMonad (iterAdj A 0))) : X.act = C.id X.X := by
  let f : C.Hom X.X X.X := X.act
  have h : C.comp f (C.id X.X) = C.id X.X := X.act_eta
  rw [C.comp_id] at h
  exact h

/-! ### Part 2: Inner Monadic Bar Simplicial Identities -/

private lemma innerDegen_zero {C : Cat} (M : Monad C) (X : C.Obj) :
    ∀ (n : Nat) (h : 0 ≤ n), innerDegen M X n 0 h = M.eta (iterObj M.T n X)
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma innerFace_comp {C : Cat} (M : Monad C) (X : MonadAlg M) :
    ∀ (n i j : Nat) (hj : j ≤ n) (hij : i ≤ j),
      C.comp (innerFace M X n i (Nat.le_trans hij hj))
        (innerFace M X (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
      C.comp (innerFace M X n j hj)
        (innerFace M X (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | 0, 0, 0, _, _ => X.act_mu.symm
  | 0, 0, _ + 1, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | 0, _ + 1, _, hj, hij => False.elim (Nat.not_succ_le_zero _ (Nat.le_trans hij hj))
  | n + 1, 0, 0, _, _ => (M.mu_assoc (iterObj M.T n X.X)).symm
  | n + 1, 0, j + 1, hj, _ => (M.mu_nat (innerFace M X n j (Nat.le_of_succ_le_succ hj))).symm
  | _ + 1, _ + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hj, hij =>
      (M.T.map_comp _ _).symm.trans
        ((congrArg M.T.map
          (innerFace_comp M X n i j (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij))).trans
          (M.T.map_comp _ _))

private lemma innerDegen_comp {C : Cat} (M : Monad C) (X : C.Obj) :
    ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (_ : i ≤ j),
      C.comp (innerDegen M X (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
        (innerDegen M X n j hj) =
      C.comp (innerDegen M X (n + 1) (j + 1) (Nat.succ_le_succ hj))
        (innerDegen M X n i hi)
  | n, 0, j, _, hj, _ => by
      rw [innerDegen_zero M X (n + 1), innerDegen_zero M X n]
      dsimp only [innerDegen, iterObj]
      exact (M.eta_nat (innerDegen M X n j hj)).symm
  | 0, _ + 1, _, hi, _, _ => False.elim (Nat.not_succ_le_zero _ hi)
  | _ + 1, _ + 1, 0, _, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hi, hj, hij =>
      (M.T.map_comp _ _).symm.trans
        ((congrArg M.T.map
          (innerDegen_comp M X n i j (Nat.le_of_succ_le_succ hi)
            (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij))).trans
          (M.T.map_comp _ _))

private lemma innerFace_degen_lt {C : Cat} (M : Monad C) (X : MonadAlg M) :
    ∀ (n i j : Nat) (hj : j ≤ n) (hij : i < j),
      C.comp (innerFace M X (n + 1) i (Nat.le_trans (Nat.le_of_lt hij) (Nat.le_trans hj (Nat.le_succ _))))
        (innerDegen M X.X (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
      C.comp (innerDegen M X.X n j hj)
        (innerFace M X n i (Nat.le_trans (Nat.le_of_lt hij) hj))
  | _, _, 0, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | 0, _, _ + 1, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, j + 1, hj, _ =>
      (M.mu_nat (innerDegen M X.X n j (Nat.le_of_succ_le_succ hj))).symm
  | n + 1, i + 1, j + 1, hj, hij =>
      (M.T.map_comp _ _).symm.trans
        ((congrArg M.T.map
          (innerFace_degen_lt M X n i j (Nat.le_of_succ_le_succ hj) (Nat.lt_of_succ_lt_succ hij))).trans
          (M.T.map_comp _ _))

private lemma innerFace_degen_eq {C : Cat} (M : Monad C) (X : MonadAlg M) :
    ∀ (n j : Nat) (hj : j ≤ n),
      C.comp (innerFace M X n j hj) (innerDegen M X.X n j hj) = C.id (iterObj M.T n X.X)
  | 0, 0, _ => X.act_eta
  | 0, _ + 1, hj => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, _ => M.mu_eta_left (iterObj M.T n X.X)
  | n + 1, j + 1, hj =>
      (M.T.map_comp _ _).symm.trans
        ((congrArg M.T.map (innerFace_degen_eq M X n j (Nat.le_of_succ_le_succ hj))).trans
          (M.T.map_id _))

private lemma innerFace_degen_succ {C : Cat} (M : Monad C) (X : MonadAlg M) :
    ∀ (n j : Nat) (hj : j + 1 ≤ n),
      C.comp (innerFace M X n j (Nat.le_trans (Nat.le_succ j) hj))
        (innerDegen M X.X n (j + 1) hj) = C.id (iterObj M.T n X.X)
  | 0, _, hj => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, _ => by
      dsimp only [innerFace, innerDegen, iterObj]
      rw [innerDegen_zero M X.X n]
      exact M.mu_eta_right (iterObj M.T n X.X)
  | n + 1, j + 1, hj =>
      (M.T.map_comp _ _).symm.trans
        ((congrArg M.T.map (innerFace_degen_succ M X n j (Nat.le_of_succ_le_succ hj))).trans
          (M.T.map_id _))

private lemma innerFace_degen_gt {C : Cat} (M : Monad C) (X : MonadAlg M) :
    ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (_ : j ≤ i),
      C.comp (innerFace M X (n + 1) (i + 1) (Nat.succ_le_succ hi))
        (innerDegen M X.X (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
      C.comp (innerDegen M X.X n j hj) (innerFace M X n i hi)
  | n, i, 0, hi, _, _ => by
      rw [innerDegen_zero M X.X (n + 1), innerDegen_zero M X.X n]
      dsimp only [innerFace, iterObj]
      exact M.eta_nat (innerFace M X n i hi)
  | 0, _, _ + 1, _, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | _ + 1, 0, _ + 1, _, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hi, hj, hij =>
      (M.T.map_comp _ _).symm.trans
        ((congrArg M.T.map
          (innerFace_degen_gt M X n i j (Nat.le_of_succ_le_succ hi)
            (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij))).trans
          (M.T.map_comp _ _))

/-! ### Part 3: Beck's One-Step Delooping Simplicial `T₂`-Algebra `B_•` -/

private lemma beckFace_zero_U1_aux {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂) (Z : C.Obj) :
    U₁.map (D.comp ((adjMonad A₂).mu (F₁.obj Z))
      ((adjMonad A₂).T.map (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z))))) =
    (adjMonad (compAdj A₁ A₂)).mu Z := by
  change U₁.map (D.comp (U₂.map (A₂.eps (F₂.obj (F₁.obj Z))))
      (U₂.map (F₂.map (A₁.eps (U₂.obj (F₂.obj (F₁.obj Z))))))) =
    U₁.map (U₂.map (E.comp (A₂.eps (F₂.obj (F₁.obj Z)))
      (F₂.map (A₁.eps (U₂.obj (F₂.obj (F₁.obj Z)))))))
  rw [← U₂.map_comp]

private lemma beckFace_zero_U1 {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂))) (n : Nat) :
    U₁.map (beckFace A₁ A₂ X n 0 (Nat.zero_le _)) =
    (adjMonad (compAdj A₁ A₂)).mu (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X) :=
  beckFace_zero_U1_aux A₁ A₂ (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)

private lemma beckFace_zero_isAlgHom_aux {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂) (Z : C.Obj) :
    D.comp (D.comp ((adjMonad A₂).mu (F₁.obj Z))
        ((adjMonad A₂).T.map (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z)))))
      ((adjMonad A₂).mu (F₁.obj (U₁.obj ((adjMonad A₂).T.obj (F₁.obj Z))))) =
    D.comp ((adjMonad A₂).mu (F₁.obj Z))
      ((adjMonad A₂).T.map (D.comp ((adjMonad A₂).mu (F₁.obj Z))
        ((adjMonad A₂).T.map (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z)))))) := by
  rw [D.assoc, (adjMonad A₂).mu_nat (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z))), ← D.assoc,
      (adjMonad A₂).mu_assoc, D.assoc, ← (adjMonad A₂).T.map_comp]

private lemma beckFace_isAlgHom {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n i : Nat) (hi : i ≤ n + 1) :
    IsAlgHom (beckAlg A₁ A₂ X (n + 1)) (beckAlg A₁ A₂ X n) (beckFace A₁ A₂ X n i hi) := by
  cases i with
  | zero =>
    exact beckFace_zero_isAlgHom_aux A₁ A₂ (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)
  | succ i =>
    dsimp only [IsAlgHom, beckAlg, beckFace, beckObj]
    exact (adjMonad A₂).mu_nat _

private lemma beckDegen_isAlgHom {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n j : Nat) (hj : j ≤ n) :
    IsAlgHom (beckAlg A₁ A₂ X n) (beckAlg A₁ A₂ X (n + 1)) (beckDegen A₁ A₂ X n j hj) := by
  dsimp only [IsAlgHom, beckAlg, beckDegen, beckObj]
  exact (adjMonad A₂).mu_nat _

private lemma beckFace_zero_nat {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    {Y Z : C.Obj} (f : C.Hom Y Z) :
    D.comp (D.comp ((adjMonad A₂).mu (F₁.obj Z))
        ((adjMonad A₂).T.map (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z)))))
      ((adjMonad A₂).T.map (F₁.map ((adjMonad (compAdj A₁ A₂)).T.map f))) =
    D.comp ((adjMonad A₂).T.map (F₁.map f))
      (D.comp ((adjMonad A₂).mu (F₁.obj Y))
        ((adjMonad A₂).T.map (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Y))))) := by
  have heps : D.comp (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z)))
      (F₁.map (U₁.map ((adjMonad A₂).T.map (F₁.map f)))) =
      D.comp ((adjMonad A₂).T.map (F₁.map f)) (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Y))) :=
    (A₁.eps_nat ((adjMonad A₂).T.map (F₁.map f))).symm
  rw [D.assoc, ← (adjMonad A₂).T.map_comp]
  change D.comp ((adjMonad A₂).mu (F₁.obj Z))
      ((adjMonad A₂).T.map (D.comp (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z)))
        (F₁.map (U₁.map ((adjMonad A₂).T.map (F₁.map f)))))) = _
  rw [heps, (adjMonad A₂).T.map_comp, ← D.assoc, ← (adjMonad A₂).mu_nat (F₁.map f), D.assoc]

private lemma beckFace_zero_comp_aux {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂) (Z : C.Obj) :
    let T₂ := (adjMonad A₂).T
    let mu₂ := (adjMonad A₂).mu
    let d0Z : D.Hom (T₂.obj (F₁.obj (U₁.obj (T₂.obj (F₁.obj Z))))) (T₂.obj (F₁.obj Z)) :=
      D.comp (mu₂ (F₁.obj Z)) (T₂.map (A₁.eps (T₂.obj (F₁.obj Z))))
    D.comp d0Z (T₂.map (F₁.map (U₁.map d0Z))) =
    D.comp d0Z (D.comp (mu₂ (F₁.obj (U₁.obj (T₂.obj (F₁.obj Z)))))
      (T₂.map (A₁.eps (T₂.obj (F₁.obj (U₁.obj (T₂.obj (F₁.obj Z)))))))) := by
  intro T₂ mu₂ d0Z
  have h1 : D.comp d0Z (T₂.map (F₁.map (U₁.map d0Z))) =
      D.comp (D.comp (mu₂ (F₁.obj Z)) (T₂.map d0Z))
        (T₂.map (A₁.eps (T₂.obj (F₁.obj (U₁.obj (T₂.obj (F₁.obj Z))))))) := by
    dsimp only [d0Z]
    rw [D.assoc, ← T₂.map_comp, ← A₁.eps_nat d0Z, T₂.map_comp, ← D.assoc]
  rw [h1]
  have h2 : D.comp (mu₂ (F₁.obj Z)) (T₂.map d0Z) =
      D.comp d0Z (mu₂ (F₁.obj (U₁.obj (T₂.obj (F₁.obj Z))))) :=
    (beckFace_zero_isAlgHom_aux A₁ A₂ Z).symm
  rw [h2, D.assoc]

private lemma beckFace_comp {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n i j : Nat) (hj : j ≤ n + 1) (hij : i ≤ j) :
    D.comp (beckFace A₁ A₂ X n i (Nat.le_trans hij hj))
      (beckFace A₁ A₂ X (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
    D.comp (beckFace A₁ A₂ X n j hj)
      (beckFace A₁ A₂ X (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _))) := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      have h0 := beckFace_zero_U1_aux A₁ A₂ (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)
      have haux := beckFace_zero_comp_aux A₁ A₂ (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)
      exact (congrArg (fun f => D.comp _ ((adjMonad A₂).T.map (F₁.map f))) h0.symm).trans haux
    | succ j =>
      dsimp only [beckFace, beckObj, innerFace, iterObj]
      exact beckFace_zero_nat A₁ A₂
        (innerFace (adjMonad (compAdj A₁ A₂)) X n j (Nat.le_of_succ_le_succ hj))
  | succ i =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero i hij)
    | succ j =>
      dsimp only [beckFace, beckObj]
      rw [← (adjMonad A₂).T.map_comp, ← F₁.map_comp, ← (adjMonad A₂).T.map_comp, ← F₁.map_comp]
      exact congrArg (fun h => (adjMonad A₂).T.map (F₁.map h))
        (innerFace_comp (adjMonad (compAdj A₁ A₂)) X n i j
          (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij))

private lemma beckDegen_comp {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j) :
    D.comp (beckDegen A₁ A₂ X (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
      (beckDegen A₁ A₂ X n j hj) =
    D.comp (beckDegen A₁ A₂ X (n + 1) (j + 1) (Nat.succ_le_succ hj))
      (beckDegen A₁ A₂ X n i hi) := by
  dsimp only [beckDegen, beckObj]
  rw [← (adjMonad A₂).T.map_comp, ← F₁.map_comp, ← (adjMonad A₂).T.map_comp, ← F₁.map_comp]
  exact congrArg (fun h => (adjMonad A₂).T.map (F₁.map h))
    (innerDegen_comp (adjMonad (compAdj A₁ A₂)) X.X n i j hi hj hij)

private lemma beckFace_degen_lt {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n i j : Nat) (hj : j ≤ n) (hij : i ≤ j) :
    D.comp (beckFace A₁ A₂ X (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
      (beckDegen A₁ A₂ X (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
    D.comp (beckDegen A₁ A₂ X n j hj)
      (beckFace A₁ A₂ X n i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _))) := by
  cases i with
  | zero =>
    dsimp only [beckFace, beckDegen, beckObj, innerDegen, iterObj]
    exact beckFace_zero_nat A₁ A₂ (innerDegen (adjMonad (compAdj A₁ A₂)) X.X n j hj)
  | succ i =>
    dsimp only [beckFace, beckDegen, beckObj]
    rw [← (adjMonad A₂).T.map_comp, ← F₁.map_comp, ← (adjMonad A₂).T.map_comp, ← F₁.map_comp]
    exact congrArg (fun h => (adjMonad A₂).T.map (F₁.map h))
      (innerFace_degen_lt (adjMonad (compAdj A₁ A₂)) X n i j hj hij)

private lemma beckFace_degen_zero_aux {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂) (Z : C.Obj) :
    D.comp (D.comp ((adjMonad A₂).mu (F₁.obj Z))
        ((adjMonad A₂).T.map (A₁.eps ((adjMonad A₂).T.obj (F₁.obj Z)))))
      ((adjMonad A₂).T.map (F₁.map ((adjMonad (compAdj A₁ A₂)).eta Z))) =
    D.id ((adjMonad A₂).T.obj (F₁.obj Z)) := by
  change D.comp (D.comp (U₂.map (A₂.eps (F₂.obj (F₁.obj Z))))
        (U₂.map (F₂.map (A₁.eps (U₂.obj (F₂.obj (F₁.obj Z)))))))
      (U₂.map (F₂.map (F₁.map (C.comp (U₁.map (A₂.eta (F₁.obj Z))) (A₁.eta Z))))) =
    D.id (U₂.obj (F₂.obj (F₁.obj Z)))
  rw [D.assoc, ← U₂.map_comp, ← F₂.map_comp, F₁.map_comp, ← D.assoc (A₁.eps _),
      ← A₁.eps_nat (A₂.eta (F₁.obj Z)), D.assoc, A₁.tri_left Z, D.comp_id,
      ← U₂.map_comp, A₂.tri_left (F₁.obj Z), U₂.map_id]

private lemma beckFace_degen_id {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n j : Nat) (hj : j ≤ n) :
    D.comp (beckFace A₁ A₂ X n j (Nat.le_trans hj (Nat.le_succ _)))
      (beckDegen A₁ A₂ X n j hj) = D.id (beckObj A₁ A₂ X n) ∧
    D.comp (beckFace A₁ A₂ X n (j + 1) (Nat.succ_le_succ hj))
      (beckDegen A₁ A₂ X n j hj) = D.id (beckObj A₁ A₂ X n) := by
  constructor
  · cases j with
    | zero =>
      dsimp only [beckFace, beckDegen, beckObj]
      rw [innerDegen_zero (adjMonad (compAdj A₁ A₂)) X.X n]
      exact beckFace_degen_zero_aux A₁ A₂ (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)
    | succ j =>
      dsimp only [beckFace, beckDegen, beckObj]
      rw [← (adjMonad A₂).T.map_comp, ← F₁.map_comp,
          innerFace_degen_succ (adjMonad (compAdj A₁ A₂)) X n j hj,
          F₁.map_id, (adjMonad A₂).T.map_id]
  · dsimp only [beckFace, beckDegen, beckObj]
    rw [← (adjMonad A₂).T.map_comp, ← F₁.map_comp,
        innerFace_degen_eq (adjMonad (compAdj A₁ A₂)) X n j hj,
        F₁.map_id, (adjMonad A₂).T.map_id]

private lemma beckFace_degen_gt {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n) (hij : j < i) :
    D.comp (beckFace A₁ A₂ X (n + 1) (i + 1) (Nat.succ_le_succ hi))
      (beckDegen A₁ A₂ X (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
    D.comp (beckDegen A₁ A₂ X n j hj)
      (beckFace A₁ A₂ X n i hi) := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero j hij)
  | succ i =>
    dsimp only [beckFace, beckDegen, beckObj]
    rw [← (adjMonad A₂).T.map_comp, ← F₁.map_comp, ← (adjMonad A₂).T.map_comp, ← F₁.map_comp]
    exact congrArg (fun h => (adjMonad A₂).T.map (F₁.map h))
      (innerFace_degen_gt (adjMonad (compAdj A₁ A₂)) X n i j
        (Nat.le_of_succ_le_succ hi) hj (Nat.le_of_lt_succ hij))

private lemma beck_extra_degen_shift {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n i : Nat) (hi : i ≤ n + 1) :
    C.comp (U₁.map (beckFace A₁ A₂ X (n + 1) (i + 1) (Nat.succ_le_succ hi)))
      ((adjMonad (compAdj A₁ A₂)).eta (iterObj (adjMonad (compAdj A₁ A₂)).T (n + 2) X.X)) =
    C.comp ((adjMonad (compAdj A₁ A₂)).eta (iterObj (adjMonad (compAdj A₁ A₂)).T (n + 1) X.X))
      (U₁.map (beckFace A₁ A₂ X n i hi)) := by
  cases i with
  | zero =>
    have hnat := (adjMonad (compAdj A₁ A₂)).eta_nat
      ((adjMonad (compAdj A₁ A₂)).mu (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X))
    exact hnat.trans (congrArg (C.comp _) (beckFace_zero_U1 A₁ A₂ X n).symm)
  | succ i =>
    dsimp only [beckFace, innerFace]
    exact (adjMonad (compAdj A₁ A₂)).eta_nat
      ((adjMonad (compAdj A₁ A₂)).T.map
        (innerFace (adjMonad (compAdj A₁ A₂)) X n i (Nat.le_of_succ_le_succ hi)))

/-! ### Part 4: Beck's `k`-Fold Iterated Delooping via Reflexive Coequalizers -/

private lemma functor_preserves_reflPair {C D : Cat} (G : Functor C D)
    {A B : C.Obj} {f g : C.Hom A B} (h : IsReflPair C f g) :
    IsReflPair D (G.map f) (G.map g) := by
  rcases h with ⟨s, hfs, hgs⟩
  refine ⟨G.map s, ?_, ?_⟩
  · rw [← G.map_comp, hfs, G.map_id]
  · rw [← G.map_comp, hgs, G.map_id]

private lemma comp_preserves_reflCoeq {C D E : Cat}
    {G : Functor D E} {F : Functor C D}
    (hG : PreservesReflCoeq G) (hF : PreservesReflCoeq F) :
    PreservesReflCoeq (compFunctor G F) := by
  intro A B Q f g q hrefl hcoeq
  exact hG (F.map f) (F.map g) (F.map q)
    (functor_preserves_reflPair F hrefl) (hF f g q hrefl hcoeq)

private lemma id_preserves_reflCoeq (C : Cat) : PreservesReflCoeq (idFunctor C) :=
  fun _ _ _ _ hcoeq => hcoeq

private lemma leftAdj_preserves_reflCoeq {C D : Cat} {F : Functor C D} {U : Functor D C}
    (A : Adjunction F U) : PreservesReflCoeq F := by
  intro X Y Q f g q _ hcoeq
  constructor
  · rw [← F.map_comp, ← F.map_comp, hcoeq.1]
  · intro Z h hh
    let h' : C.Hom Y (U.obj Z) := C.comp (U.map h) (A.eta Y)
    have hh' : C.comp h' f = C.comp h' g := by
      dsimp only [h']
      rw [C.assoc, ← A.eta_nat f, ← C.assoc, ← U.map_comp, hh, U.map_comp, C.assoc,
          A.eta_nat g, ← C.assoc]
    rcases hcoeq.2 (U.obj Z) h' hh' with ⟨u', hu', huniq'⟩
    let u : D.Hom (F.obj Q) Z := D.comp (A.eps Z) (F.map u')
    refine ⟨u, ?_, ?_⟩
    · dsimp only [u]
      rw [D.assoc, ← F.map_comp, hu']
      dsimp only [h']
      rw [F.map_comp, ← D.assoc, ← A.eps_nat h, D.assoc, A.tri_left Y, D.comp_id]
    · intro v hv
      have hv' : C.comp (C.comp (U.map v) (A.eta Q)) q = h' := by
        dsimp only [h']
        rw [C.assoc, ← A.eta_nat q, ← C.assoc, ← U.map_comp, hv]
      have heq : C.comp (U.map v) (A.eta Q) = u' := huniq' _ hv'
      dsimp only [u]
      rw [← heq, F.map_comp, ← D.assoc, ← A.eps_nat v, D.assoc, A.tri_left Q, D.comp_id]

private lemma iterF_preserves_reflCoeq {C : Cat} {F : Functor C C}
    (hF : PreservesReflCoeq F) : ∀ m : Nat, PreservesReflCoeq (iterF F m)
  | 0 => id_preserves_reflCoeq C
  | m + 1 => comp_preserves_reflCoeq (iterF_preserves_reflCoeq hF m) hF

private lemma iterU_preserves_reflCoeq {C : Cat} {U : Functor C C}
    (hU : PreservesReflCoeq U) : ∀ m : Nat, PreservesReflCoeq (iterU U m)
  | 0 => id_preserves_reflCoeq C
  | m + 1 => comp_preserves_reflCoeq hU (iterU_preserves_reflCoeq hU m)

private lemma split_isCoeq (C : Cat) {A B Q : C.Obj}
    (f g : C.Hom A B) (q : C.Hom B Q) (s : C.Hom Q B) (t : C.Hom B A)
    (hfg : C.comp q f = C.comp q g)
    (hqs : C.comp q s = C.id Q)
    (hft : C.comp f t = C.id B)
    (hgt : C.comp g t = C.comp s q) : IsCoeq C f g q := by
  refine ⟨hfg, fun Z h hh => ?_⟩
  refine ⟨C.comp h s, ?_, ?_⟩
  · rw [C.assoc, ← hgt, ← C.assoc, ← hh, C.assoc, hft, C.comp_id]
  · intro u' hu'
    rw [← hu', C.assoc, hqs, C.comp_id]

private lemma coeq_unique_iso (C : Cat) {A B Q₁ Q₂ : C.Obj}
    {f g : C.Hom A B} {q₁ : C.Hom B Q₁} {q₂ : C.Hom B Q₂}
    (h₁ : IsCoeq C f g q₁) (h₂ : IsCoeq C f g q₂) : Nonempty (Iso C Q₁ Q₂) := by
  rcases h₁.2 Q₂ q₂ h₂.1 with ⟨u, hu, _⟩
  rcases h₂.2 Q₁ q₁ h₁.1 with ⟨v, hv, _⟩
  have hvu : C.comp v u = C.id Q₁ := by
    have h1 : C.comp (C.comp v u) q₁ = q₁ := by rw [C.assoc, hu, hv]
    have h2 : C.comp (C.id Q₁) q₁ = q₁ := C.id_comp q₁
    rcases h₁.2 Q₁ q₁ h₁.1 with ⟨w, _, huniq⟩
    rw [huniq (C.comp v u) h1, huniq (C.id Q₁) h2]
  have huv : C.comp u v = C.id Q₂ := by
    have h1 : C.comp (C.comp u v) q₂ = q₂ := by rw [C.assoc, hv, hu]
    have h2 : C.comp (C.id Q₂) q₂ = q₂ := C.id_comp q₂
    rcases h₂.2 Q₂ q₂ h₂.1 with ⟨w, _, huniq⟩
    rw [huniq (C.comp u v) h1, huniq (C.id Q₂) h2]
  exact ⟨⟨u, v, hvu, huv⟩⟩

private lemma coeq_epi (C : Cat) {A B Q Z : C.Obj}
    {f g : C.Hom A B} {q : C.Hom B Q} (hq : IsCoeq C f g q)
    {u₁ u₂ : C.Hom Q Z} (h : C.comp u₁ q = C.comp u₂ q) : u₁ = u₂ := by
  have hcomp : C.comp (C.comp u₂ q) f = C.comp (C.comp u₂ q) g := by
    rw [C.assoc, hq.1, ← C.assoc]
  rcases hq.2 Z (C.comp u₂ q) hcomp with ⟨w, _, huniq⟩
  rw [huniq u₁ h, huniq u₂ rfl]

private def iso_refl (C : Cat) (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  inv_hom := C.id_comp (C.id X)
  hom_inv := C.id_comp (C.id X)

private def iso_trans (C : Cat) {X Y Z : C.Obj} (e₁ : Iso C X Y) (e₂ : Iso C Y Z) :
    Iso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  inv_hom := by rw [C.assoc, ← C.assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]
  hom_inv := by rw [C.assoc, ← C.assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]

private def functor_map_iso {C D : Cat} (G : Functor C D) {X Y : C.Obj} (e : Iso C X Y) :
    Iso D (G.obj X) (G.obj Y) where
  hom := G.map e.hom
  inv := G.map e.inv
  inv_hom := by rw [← G.map_comp, e.inv_hom, G.map_id]
  hom_inv := by rw [← G.map_comp, e.hom_inv, G.map_id]

private lemma deloop_one_step {C : Cat} {F U : Functor C C}
    (A : Adjunction F U)
    (hcoeqC : HasReflCoeq C)
    (hU : PreservesReflCoeq U)
    (hF : PreservesReflCoeq F)
    (m : Nat)
    (X : MonadAlg (adjMonad (iterAdj A (m + 1)))) :
    ∃ Y : MonadAlg (adjMonad (iterAdj A m)), Nonempty (Iso C X.X (U.obj Y.X)) := by
  let A₂ := iterAdj A m
  let M₂ := adjMonad A₂
  let M₂₁ := adjMonad (compAdj A A₂)
  let X' : MonadAlg M₂₁ := X
  let d₀ := beckFace A A₂ X' 0 0 (Nat.zero_le _)
  let d₁ := beckFace A A₂ X' 0 1 (Nat.le_refl _)
  let s₀ := beckDegen A A₂ X' 0 0 (Nat.le_refl _)
  have hrefl : IsReflPair C d₀ d₁ := ⟨s₀, beckFace_degen_id A A₂ X' 0 0 (Nat.le_refl _)⟩
  rcases hcoeqC d₀ d₁ hrefl with ⟨Y₀, q, hq⟩
  have hUq : IsCoeq C (U.map d₀) (U.map d₁) (U.map q) := hU d₀ d₁ q hrefl hq
  have hXcoeq : IsCoeq C (U.map d₀) (U.map d₁) X'.act := by
    refine split_isCoeq C (U.map d₀) (U.map d₁) X'.act
      (M₂₁.eta X'.X) (M₂₁.eta (M₂₁.T.obj X'.X)) ?_ ?_ ?_ ?_
    · have h0 := beckFace_zero_U1 A A₂ X' 0
      dsimp only [iterObj] at h0
      rw [show U.map d₀ = M₂₁.mu X'.X from h0]
      exact X'.act_mu
    · exact X'.act_eta
    · have h0 := beckFace_zero_U1 A A₂ X' 0
      dsimp only [iterObj] at h0
      rw [show U.map d₀ = M₂₁.mu X'.X from h0]
      exact M₂₁.mu_eta_left X'.X
    · dsimp only [d₁, beckFace, innerFace]
      exact M₂₁.eta_nat X'.act
  have hiso : Nonempty (Iso C X'.X (U.obj Y₀)) := coeq_unique_iso C hXcoeq hUq
  have hM₂ : PreservesReflCoeq M₂.T :=
    comp_preserves_reflCoeq (iterU_preserves_reflCoeq hU m) (iterF_preserves_reflCoeq hF m)
  have hTq : IsCoeq C (M₂.T.map d₀) (M₂.T.map d₁) (M₂.T.map q) := hM₂ d₀ d₁ q hrefl hq
  have hTrefl : IsReflPair C (M₂.T.map d₀) (M₂.T.map d₁) :=
    functor_preserves_reflPair M₂.T hrefl
  have hTTq : IsCoeq C (M₂.T.map (M₂.T.map d₀)) (M₂.T.map (M₂.T.map d₁))
      (M₂.T.map (M₂.T.map q)) := hM₂ _ _ _ hTrefl hTq
  let a₀ : C.Hom (M₂.T.obj (beckObj A A₂ X' 0)) (beckObj A A₂ X' 0) :=
    (beckAlg A A₂ X' 0).act
  let a₁ : C.Hom (M₂.T.obj (beckObj A A₂ X' 1)) (beckObj A A₂ X' 1) :=
    (beckAlg A A₂ X' 1).act
  have ha₀_d0 : C.comp d₀ a₁ = C.comp a₀ (M₂.T.map d₀) :=
    beckFace_isAlgHom A A₂ X' 0 0 (Nat.zero_le _)
  have ha₀_d1 : C.comp d₁ a₁ = C.comp a₀ (M₂.T.map d₁) :=
    beckFace_isAlgHom A A₂ X' 0 1 (Nat.le_refl _)
  have ha₀_eta : C.comp a₀ (M₂.eta (beckObj A A₂ X' 0)) = C.id (beckObj A A₂ X' 0) :=
    (beckAlg A A₂ X' 0).act_eta
  have ha₀_mu : C.comp a₀ (M₂.mu (beckObj A A₂ X' 0)) = C.comp a₀ (M₂.T.map a₀) :=
    (beckAlg A A₂ X' 0).act_mu
  have hact_coeq : C.comp (C.comp q a₀) (M₂.T.map d₀) = C.comp (C.comp q a₀) (M₂.T.map d₁) := by
    rw [C.assoc, ← ha₀_d0, ← C.assoc, hq.1, C.assoc, ha₀_d1, ← C.assoc]
  rcases hTq.2 Y₀ (C.comp q a₀) hact_coeq with ⟨actY, hactY, _⟩
  have hact_eta : C.comp actY (M₂.eta Y₀) = C.id Y₀ := by
    apply coeq_epi C hq
    rw [C.assoc, ← M₂.eta_nat q, ← C.assoc, hactY, C.assoc, ha₀_eta, C.comp_id, C.id_comp]
  have hact_mu : C.comp actY (M₂.mu Y₀) = C.comp actY (M₂.T.map actY) := by
    apply coeq_epi C hTTq
    rw [C.assoc, ← M₂.mu_nat q, ← C.assoc, hactY, C.assoc, ha₀_mu, ← C.assoc, ← hactY,
        C.assoc, ← M₂.T.map_comp, ← hactY, M₂.T.map_comp, ← C.assoc]
  exact ⟨⟨Y₀, actY, hact_eta, hact_mu⟩, hiso⟩

private lemma deloop_iter {C : Cat} {F U : Functor C C}
    (A : Adjunction F U)
    (hcoeqC : HasReflCoeq C)
    (hU : PreservesReflCoeq U)
    (hF : PreservesReflCoeq F) :
    ∀ (k : Nat) (X : MonadAlg (adjMonad (iterAdj A k))),
      ∃ Y : C.Obj, Nonempty (Iso C X.X ((iterU U k).obj Y))
  | 0, X => ⟨X.X, ⟨iso_refl C X.X⟩⟩
  | m + 1, X => by
      rcases deloop_one_step A hcoeqC hU hF m X with ⟨Y₁, ⟨e₁⟩⟩
      rcases deloop_iter A hcoeqC hU hF m Y₁ with ⟨Y, ⟨e₂⟩⟩
      exact ⟨Y, ⟨iso_trans C e₁ (functor_map_iso U e₂)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_196685.main := by
  refine ⟨base_case_zero, ?_, ?_⟩
  · intro C D E F₁ U₁ F₂ U₂ A₁ A₂ X
    refine ⟨beckFace_isAlgHom A₁ A₂ X,
            beckDegen_isAlgHom A₁ A₂ X,
            beckFace_comp A₁ A₂ X,
            beckDegen_comp A₁ A₂ X,
            beckFace_degen_lt A₁ A₂ X,
            beckFace_degen_id A₁ A₂ X,
            beckFace_degen_gt A₁ A₂ X,
            beckFace_zero_U1 A₁ A₂ X,
            ?_, X.act_eta, ?_,
            beck_extra_degen_shift A₁ A₂ X⟩
    · exact (congrArg (C.comp X.act) (beckFace_zero_U1 A₁ A₂ X 0)).trans X.act_mu
    · intro n
      exact (congrArg (fun f => C.comp f _) (beckFace_zero_U1 A₁ A₂ X n)).trans
        ((adjMonad (compAdj A₁ A₂)).mu_eta_left _)
  · intro C F U A hcoeqC hU
    have hF : PreservesReflCoeq F := leftAdj_preserves_reflCoeq A
    exact ⟨hF, deloop_iter A hcoeqC hU hF⟩
