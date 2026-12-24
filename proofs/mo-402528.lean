import OMAStatements.S_mo_402528

open OMA.S_mo_402528

/-! ## Part 1: Comonadic Bar Resolution and Extra Degeneracy -/

private def barFaceAux {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → Fin (n + 2) → (Y : D.Obj) →
      D.Hom ((iterFunctor (compFunctor R L) (n + 2)).obj Y)
        ((iterFunctor (compFunctor R L) (n + 1)).obj Y)
  | n, ⟨0, _⟩, Y => A.counit.app ((iterFunctor (compFunctor R L) (n + 1)).obj Y)
  | n, ⟨i + 1, hi⟩, Y =>
    match n, hi with
    | 0, hi =>
      match i, hi with
      | 0, _ => L.map (R.map (A.counit.app Y))
      | i + 1, hi => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 i))
    | n + 1, hi => L.map (R.map (barFaceAux A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩ Y))

private def barDegenAux {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → Fin (n + 1) → (Y : D.Obj) →
      D.Hom ((iterFunctor (compFunctor R L) (n + 1)).obj Y)
        ((iterFunctor (compFunctor R L) (n + 2)).obj Y)
  | n, ⟨0, _⟩, Y => L.map (A.unit.app (R.obj ((iterFunctor (compFunctor R L) n).obj Y)))
  | n, ⟨i + 1, hi⟩, Y =>
    match n, hi with
    | 0, hi => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 1 i))
    | n + 1, hi => L.map (R.map (barDegenAux A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩ Y))

private lemma bar_delta_nat {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R)
    {X Y : D.Obj} (f : D.Hom X Y) :
    D.comp (L.map (A.unit.app (R.obj X))) (L.map (R.map (L.map (R.map f)))) =
    D.comp (L.map (R.map f)) (L.map (A.unit.app (R.obj Y))) :=
  (L.map_comp _ _).symm.trans <|
    (congrArg L.map (A.unit.natural (R.map f)).symm).trans (L.map_comp _ _)

private lemma barFace_face {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → (i j : Fin (n + 2)) → i.1 ≤ j.1 → (Y : D.Obj) →
    D.comp (barFaceAux A (n + 1) j.succ Y) (barFaceAux A n i Y) =
    D.comp (barFaceAux A (n + 1) i.castSucc Y) (barFaceAux A n j Y)
  | 0, ⟨0, _⟩, ⟨0, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux]
    exact A.counit.natural (A.counit.app (L.obj (R.obj Y)))
  | 0, ⟨0, _⟩, ⟨1, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux]
    exact A.counit.natural (L.map (R.map (A.counit.app Y)))
  | 0, ⟨1, _⟩, ⟨0, _⟩, h, _ => absurd h (Nat.not_succ_le_zero 0)
  | 0, ⟨1, _⟩, ⟨1, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (A.counit.natural (A.counit.app Y))).trans (R.map_comp _ _))).trans (L.map_comp _ _)
  | n + 1, ⟨0, _⟩, ⟨j, hj⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux]
    exact A.counit.natural (barFaceAux A (n + 1) ⟨j, hj⟩ Y)
  | n + 1, ⟨i + 1, _⟩, ⟨0, _⟩, h, _ => absurd h (Nat.not_succ_le_zero i)
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (barFace_face A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩
          ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.le_of_succ_le_succ h) Y)).trans (R.map_comp _ _))).trans
      (L.map_comp _ _)

private lemma barDegen_degen {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → (i j : Fin (n + 1)) → i.1 ≤ j.1 → (Y : D.Obj) →
    D.comp (barDegenAux A n i Y) (barDegenAux A (n + 1) j.succ Y) =
    D.comp (barDegenAux A n j Y) (barDegenAux A (n + 1) i.castSucc Y)
  | 0, ⟨0, _⟩, ⟨0, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map (A.unit.natural (A.unit.app (R.obj Y))).symm).trans (L.map_comp _ _)
  | n + 1, ⟨0, _⟩, ⟨0, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map (A.unit.natural (A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj Y)))).symm).trans
      (L.map_comp _ _)
  | n + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barDegenAux]
    exact bar_delta_nat A (barDegenAux A n ⟨j, Nat.lt_of_succ_lt_succ hj⟩ Y)
  | n + 1, ⟨i + 1, _⟩, ⟨0, _⟩, h, _ => absurd h (Nat.not_succ_le_zero i)
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (barDegen_degen A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩
          ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.le_of_succ_le_succ h) Y)).trans (R.map_comp _ _))).trans
      (L.map_comp _ _)

private lemma barFace_degen_lt {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) → i.1 ≤ j.1 → (Y : D.Obj) →
    D.comp (barDegenAux A (n + 1) j.succ Y) (barFaceAux A (n + 1) i.castSucc Y) =
    D.comp (barFaceAux A n i Y) (barDegenAux A n j Y)
  | 0, ⟨0, _⟩, ⟨0, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact A.counit.natural (L.map (A.unit.app (R.obj Y)))
  | 0, ⟨1, _⟩, ⟨0, _⟩, h, _ => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, ⟨0, _⟩, ⟨j, hj⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact A.counit.natural (barDegenAux A (n + 1) ⟨j, hj⟩ Y)
  | n + 1, ⟨i + 1, _⟩, ⟨0, _⟩, h, _ => absurd h (Nat.not_succ_le_zero i)
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (barFace_degen_lt A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩
          ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.le_of_succ_le_succ h) Y)).trans (R.map_comp _ _))).trans
      (L.map_comp _ _)

private lemma barFaceAux_zero {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R)
    (n : Nat) (h : 0 < n + 2) (Y : D.Obj) :
    barFaceAux A n ⟨0, h⟩ Y = A.counit.app ((iterFunctor (compFunctor R L) (n + 1)).obj Y) := by
  cases n <;> rfl

private lemma barDegenAux_zero {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R)
    (n : Nat) (h : 0 < n + 1) (Y : D.Obj) :
    barDegenAux A n ⟨0, h⟩ Y = L.map (A.unit.app (R.obj ((iterFunctor (compFunctor R L) n).obj Y))) := by
  cases n <;> rfl

private lemma barFace_degen_eq1 {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → (i : Fin (n + 1)) → (Y : D.Obj) →
    D.comp (barDegenAux A n i Y) (barFaceAux A n i.castSucc Y) =
    D.id ((iterFunctor (compFunctor R L) (n + 1)).obj Y)
  | n, ⟨0, _⟩, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
    rw [barDegenAux_zero, barFaceAux_zero]
    exact A.left_triangle (R.obj ((iterFunctor (compFunctor R L) n).obj Y))
  | n + 1, ⟨i + 1, hi⟩, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, barFaceAux, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (barFace_degen_eq1 A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩ Y)).trans (R.map_id _))).trans
      (L.map_id _)

private lemma barFace_degen_eq2 {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → (i : Fin (n + 1)) → (Y : D.Obj) →
    D.comp (barDegenAux A n i Y) (barFaceAux A n i.succ Y) =
    D.id ((iterFunctor (compFunctor R L) (n + 1)).obj Y)
  | 0, ⟨0, _⟩, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map (A.right_triangle Y)).trans (L.map_id _)
  | n + 1, ⟨0, _⟩, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    rw [barFaceAux_zero]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map (A.right_triangle ((iterFunctor (compFunctor R L) (n + 1)).obj Y))).trans (L.map_id _)
  | n + 1, ⟨i + 1, hi⟩, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (barFace_degen_eq2 A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩ Y)).trans (R.map_id _))).trans
      (L.map_id _)

private lemma barFace_degen_gt {C D : Cat} {L : Functor C D} {R : Functor D C} (A : Adjunction L R) :
    (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) → j.1 < i.1 → (Y : D.Obj) →
    D.comp (barDegenAux A (n + 1) j.castSucc Y) (barFaceAux A (n + 1) i.succ Y) =
    D.comp (barFaceAux A n i Y) (barDegenAux A n j Y)
  | 0, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd h (Nat.not_lt_zero 0)
  | 0, ⟨1, _⟩, ⟨0, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact bar_delta_nat A (A.counit.app Y)
  | n + 1, ⟨0, _⟩, ⟨_, _⟩, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨i + 1, hi⟩, ⟨0, _⟩, _, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact bar_delta_nat A (barFaceAux A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩ Y)
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h, Y => by
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, barFaceAux, barDegenAux]
    exact (L.map_comp _ _).symm.trans <|
      (congrArg L.map ((R.map_comp _ _).symm.trans <|
        (congrArg R.map (barFace_degen_gt A n ⟨i, Nat.lt_of_succ_lt_succ hi⟩
          ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ h) Y)).trans (R.map_comp _ _))).trans
      (L.map_comp _ _)

private def comonadBar {C D : Cat} {L : Functor C D} {R : Functor D C}
    (A : Adjunction L R) (X : D.Obj) : AugSimplicialObj D where
  obj n := (iterFunctor (compFunctor R L) (n + 1)).obj X
  face n i := barFaceAux A n i X
  degen n i := barDegenAux A n i X
  face_face n i j h := barFace_face A n i j h X
  degen_degen n i j h := barDegen_degen A n i j h X
  face_degen_lt n i j h := barFace_degen_lt A n i j h X
  face_degen_eq1 n i := barFace_degen_eq1 A n i X
  face_degen_eq2 n i := barFace_degen_eq2 A n i X
  face_degen_gt n i j h := barFace_degen_gt A n i j h X
  augObj := X
  aug := A.counit.app X
  aug_face := (A.counit.natural (A.counit.app X)).symm

private def comonadBarExtraDegen {C D : Cat} {L : Functor C D} {R : Functor D C}
    (A : Adjunction L R) (X : D.Obj) :
    ExtraDegen (mapAugSimplicial R (comonadBar A X)) where
  s_neg1 := A.unit.app (R.obj X)
  s_extra n := A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj X))
  aug_s_neg1 := A.right_triangle X
  face0_s_extra n := by
    dsimp only [mapAugSimplicial, mapSimplicial, comonadBar]
    rw [barFaceAux_zero]
    exact A.right_triangle ((iterFunctor (compFunctor R L) (n + 1)).obj X)
  face1_s_extra0 := (A.unit.natural (R.map (A.counit.app X))).symm
  face_succ_s_extra n i := (A.unit.natural (R.map (barFaceAux A n i X))).symm
  degen_s_extra n i := (A.unit.natural (R.map (barDegenAux A n i X))).symm

private theorem part1 :
    ∀ (C D : Cat) (L : Functor C D) (R : Functor D C) (_ : Adjunction L R) (X : D.Obj),
      ∃ (B : AugSimplicialObj D),
        B.augObj = X ∧
        (∀ k : Nat, B.obj k = (iterFunctor (compFunctor R L) (k + 1)).obj X) ∧
        Nonempty (ExtraDegen (mapAugSimplicial R B)) :=
  fun _ _ _ _ A X => ⟨comonadBar A X, rfl, fun _ => rfl, ⟨comonadBarExtraDegen A X⟩⟩

/-! ## Part 2: Combinatorial (n+1)-Sphere and Diagonal Wedge of Spheres -/

private def coface (m : Nat) (i : Fin (m + 2)) (x : Fin (m + 1)) : Fin (m + 2) :=
  if h : x.1 < i.1 then ⟨x.1, Nat.lt_trans x.2 (Nat.lt_succ_self _)⟩
  else ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩

private def codegen (m : Nat) (i : Fin (m + 1)) (x : Fin (m + 2)) : Fin (m + 1) :=
  if h : x.1 ≤ i.1 then ⟨x.1, Nat.lt_of_le_of_lt h i.2⟩
  else ⟨x.1 - 1, by omega⟩

private lemma coface_mono (m : Nat) (i : Fin (m + 2)) : IsMonoFin (coface m i) := by
  intro a b hab
  unfold coface
  split <;> split <;> simp_all <;> omega

private lemma codegen_mono (m : Nat) (i : Fin (m + 1)) : IsMonoFin (codegen m i) := by
  intro a b hab
  unfold codegen
  split <;> split <;> simp_all <;> omega

private lemma coface_val (m : Nat) (i : Fin (m + 2)) (x : Fin (m + 1)) :
    (coface m i x).1 = if x.1 < i.1 then x.1 else x.1 + 1 := by
  unfold coface; split <;> rfl

private lemma codegen_val (m : Nat) (i : Fin (m + 1)) (x : Fin (m + 2)) :
    (codegen m i x).1 = if x.1 ≤ i.1 then x.1 else x.1 - 1 := by
  unfold codegen; split <;> rfl

private lemma coface_coface (m : Nat) (i j : Fin (m + 2)) (h : i.1 ≤ j.1) (x : Fin (m + 1)) :
    coface (m + 1) j.succ (coface m i x) = coface (m + 1) i.castSucc (coface m j x) := by
  apply Fin.ext
  simp only [coface_val, Fin.val_succ, Fin.val_castSucc]
  repeat (first | split | omega)

private lemma codegen_codegen (m : Nat) (i j : Fin (m + 1)) (h : i.1 ≤ j.1) (x : Fin (m + 3)) :
    codegen m i (codegen (m + 1) j.succ x) = codegen m j (codegen (m + 1) i.castSucc x) := by
  apply Fin.ext
  simp only [codegen_val, Fin.val_succ, Fin.val_castSucc]
  repeat (first | split | omega)

private lemma coface_codegen_lt (m : Nat) (i : Fin (m + 2)) (j : Fin (m + 1)) (h : i.1 ≤ j.1)
    (x : Fin (m + 2)) :
    codegen (m + 1) j.succ (coface (m + 1) i.castSucc x) = coface m i (codegen m j x) := by
  apply Fin.ext
  simp only [coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  repeat (first | split | omega)

private lemma coface_codegen_eq1 (m : Nat) (i : Fin (m + 1)) (x : Fin (m + 1)) :
    codegen m i (coface m i.castSucc x) = x := by
  apply Fin.ext
  simp only [coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  repeat (first | split | omega)

private lemma coface_codegen_eq2 (m : Nat) (i : Fin (m + 1)) (x : Fin (m + 1)) :
    codegen m i (coface m i.succ x) = x := by
  apply Fin.ext
  simp only [coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  repeat (first | split | omega)

private lemma coface_codegen_gt (m : Nat) (i : Fin (m + 2)) (j : Fin (m + 1)) (h : j.1 < i.1)
    (x : Fin (m + 2)) :
    codegen (m + 1) j.castSucc (coface (m + 1) i.succ x) = coface m i (codegen m j x) := by
  apply Fin.ext
  simp only [coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  repeat (first | split | omega)

private lemma hasPreimage_iff {m k : Nat} (α : Fin m → Fin k) (y : Fin k) :
    ∀ r : Nat, hasPreimage α y r = true ↔ ∃ x : Fin m, x.1 < r ∧ α x = y
  | 0 => by simp [hasPreimage]
  | r + 1 => by
    unfold hasPreimage
    split
    · rename_i hr
      split
      · rename_i hα
        simp only [true_iff]
        exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hα⟩
      · rename_i hα
        rw [hasPreimage_iff α y r]
        constructor
        · rintro ⟨x, hx, hax⟩; exact ⟨x, Nat.lt_succ_of_lt hx, hax⟩
        · rintro ⟨x, hx, hax⟩
          by_cases hxr : x.1 = r
          · exfalso; apply hα; have : x = ⟨r, hr⟩ := Fin.ext hxr; rwa [← this]
          · exact ⟨x, by omega, hax⟩
    · rename_i hr
      rw [hasPreimage_iff α y r]
      constructor
      · rintro ⟨x, hx, hax⟩; exact ⟨x, Nat.lt_succ_of_lt hx, hax⟩
      · rintro ⟨x, hx, hax⟩; exact ⟨x, by omega, hax⟩

private lemma isSurjBoolAux_iff {m k : Nat} (α : Fin m → Fin k) :
    ∀ r : Nat, isSurjBoolAux α r = true ↔ ∀ y : Fin k, y.1 < r → ∃ x : Fin m, α x = y
  | 0 => by simp [isSurjBoolAux]
  | r + 1 => by
    unfold isSurjBoolAux
    split
    · rename_i hr
      simp only [Bool.and_eq_true, hasPreimage_iff, isSurjBoolAux_iff α r]
      constructor
      · rintro ⟨⟨x, _, hax⟩, hrest⟩ y hy
        by_cases hyr : y.1 = r
        · exact ⟨x, hax.trans (Fin.ext hyr.symm)⟩
        · exact hrest y (by omega)
      · intro h
        refine ⟨?_, fun y hy => h y (Nat.lt_succ_of_lt hy)⟩
        obtain ⟨x, hax⟩ := h ⟨r, hr⟩ (Nat.lt_succ_self r)
        exact ⟨x, x.2, hax⟩
    · rename_i hr
      rw [isSurjBoolAux_iff α r]
      constructor
      · intro h y hy; exact h y (by omega)
      · intro h y hy; exact h y (Nat.lt_succ_of_lt hy)

private lemma isSurjBool_iff {m k : Nat} (α : Fin m → Fin k) :
    isSurjBool α = true ↔ ∀ y : Fin k, ∃ x : Fin m, α x = y := by
  unfold isSurjBool
  rw [isSurjBoolAux_iff]
  exact ⟨fun h y => h y y.2, fun h y _ => h y⟩

private lemma isSurjBool_comp_codegen {m n : Nat} (α : Fin (m + 1) → Fin (n + 2))
    (hsurj : isSurjBool α = true) (i : Fin (m + 1)) :
    isSurjBool (fun x => α (codegen m i x)) = true := by
  rw [isSurjBool_iff] at hsurj ⊢
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨coface m i.castSucc x, ?_⟩
  rw [coface_codegen_eq1, hx]

private def combSphere (n : Nat) : PtdSSet where
  level m := Option (SphereCell n m)
  base _ := none
  face m i
    | none => none
    | some ⟨α, hmono, _⟩ =>
      let β := fun x => α (coface m i x)
      if h : isSurjBool β = true then
        some ⟨β, fun a b hab => hmono _ _ (coface_mono m i a b hab), h⟩
      else none
  degen m i
    | none => none
    | some ⟨α, hmono, hsurj⟩ =>
      some ⟨fun x => α (codegen m i x),
        fun a b hab => hmono _ _ (codegen_mono m i a b hab),
        isSurjBool_comp_codegen α hsurj i⟩
  face_base _ _ := rfl
  degen_base _ _ := rfl
  face_face m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      have hcomp : (fun z => α (coface (m + 1) j.succ (coface m i z))) =
          (fun z => α (coface (m + 1) i.castSucc (coface m j z))) := by
        funext z; exact congrArg α (coface_coface m i j hij z)
      dsimp only
      by_cases h1 : isSurjBool (fun x => α (coface (m + 1) j.succ x)) = true <;>
      by_cases h2 : isSurjBool (fun x => α (coface (m + 1) i.castSucc x)) = true <;>
      simp only [h1, h2, dite_true, dite_false]
      · by_cases h3 : isSurjBool (fun x => α (coface (m + 1) j.succ (coface m i x))) = true <;>
        by_cases h4 : isSurjBool (fun x => α (coface (m + 1) i.castSucc (coface m j x))) = true <;>
        simp only [h3, h4, dite_true, dite_false]
        · congr 1; apply Subtype.ext; exact hcomp
        · exact absurd (hcomp ▸ h3) h4
        · exact absurd (hcomp.symm ▸ h4) h3
        · rfl
      · by_cases h3 : isSurjBool (fun x => α (coface (m + 1) j.succ (coface m i x))) = true <;>
        simp only [h3, dite_true, dite_false]
        · exfalso; apply h2
          rw [isSurjBool_iff] at h3 ⊢
          intro y; obtain ⟨z, hz⟩ := h3 y
          exact ⟨coface m j z, (congrFun hcomp.symm z).trans hz⟩
        · rfl
      · by_cases h3 : isSurjBool (fun x => α (coface (m + 1) i.castSucc (coface m j x))) = true <;>
        simp only [h3, dite_true, dite_false]
        · exfalso; apply h1
          rw [isSurjBool_iff] at h3 ⊢
          intro y; obtain ⟨z, hz⟩ := h3 y
          exact ⟨coface m i z, (congrFun hcomp z).trans hz⟩
        · rfl
      · rfl
  degen_degen m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      dsimp only
      congr 1; apply Subtype.ext; funext z
      exact congrArg α (codegen_codegen m i j hij z)
  face_degen_lt m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      have hcomp : (fun z => α (codegen (m + 1) j.succ (coface (m + 1) i.castSucc z))) =
          (fun z => α (coface m i (codegen m j z))) := by
        funext z; exact congrArg α (coface_codegen_lt m i j hij z)
      dsimp only
      by_cases h1 : isSurjBool (fun x => α (codegen (m + 1) j.succ (coface (m + 1) i.castSucc x))) = true <;>
      by_cases h2 : isSurjBool (fun x => α (coface m i x)) = true <;>
      simp only [h1, h2, dite_true, dite_false]
      · congr 1; apply Subtype.ext; exact hcomp
      · exfalso; apply h2
        rw [isSurjBool_iff] at h1 ⊢
        intro y; obtain ⟨z, hz⟩ := h1 y
        exact ⟨codegen m j z, (congrFun hcomp.symm z).trans hz⟩
      · exfalso; apply h1
        rw [hcomp]; exact isSurjBool_comp_codegen _ h2 j
      · rfl
  face_degen_eq1 m i x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      have hcomp : (fun z => α (codegen m i (coface m i.castSucc z))) = α := by
        funext z; exact congrArg α (coface_codegen_eq1 m i z)
      dsimp only
      have h1 : isSurjBool (fun x => α (codegen m i (coface m i.castSucc x))) = true := hcomp.symm ▸ hsurj
      simp only [h1, dite_true]
      congr 1; apply Subtype.ext; exact hcomp
  face_degen_eq2 m i x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      have hcomp : (fun z => α (codegen m i (coface m i.succ z))) = α := by
        funext z; exact congrArg α (coface_codegen_eq2 m i z)
      dsimp only
      have h1 : isSurjBool (fun x => α (codegen m i (coface m i.succ x))) = true := hcomp.symm ▸ hsurj
      simp only [h1, dite_true]
      congr 1; apply Subtype.ext; exact hcomp
  face_degen_gt m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      have hcomp : (fun z => α (codegen (m + 1) j.castSucc (coface (m + 1) i.succ z))) =
          (fun z => α (coface m i (codegen m j z))) := by
        funext z; exact congrArg α (coface_codegen_gt m i j hij z)
      dsimp only
      by_cases h1 : isSurjBool (fun x => α (codegen (m + 1) j.castSucc (coface (m + 1) i.succ x))) = true <;>
      by_cases h2 : isSurjBool (fun x => α (coface m i x)) = true <;>
      simp only [h1, h2, dite_true, dite_false]
      · congr 1; apply Subtype.ext; exact hcomp
      · exfalso; apply h2
        rw [isSurjBool_iff] at h1 ⊢
        intro y; obtain ⟨z, hz⟩ := h1 y
        exact ⟨codegen m j z, (congrFun hcomp.symm z).trans hz⟩
      · exfalso; apply h1
        rw [hcomp]; exact isSurjBool_comp_codegen _ h2 j
      · rfl

private lemma mono_surj_le {m k : Nat} (α : Fin m → Fin k)
    (hmono : IsMonoFin α) (hsurj : ∀ y : Fin k, ∃ x : Fin m, α x = y) :
    ∀ j : Nat, (hj : j < k) → ∃ x : Fin m, j ≤ x.1 ∧ (α x).1 = j := by
  intro j hj
  induction j with
  | zero =>
    obtain ⟨x, hx⟩ := hsurj ⟨0, hj⟩
    exact ⟨x, Nat.zero_le _, congrArg Fin.val hx⟩
  | succ j ih =>
    obtain ⟨x0, hx0, hα0⟩ := ih (Nat.lt_of_succ_lt hj)
    obtain ⟨x1, hx1⟩ := hsurj ⟨j + 1, hj⟩
    have hlt : x0.1 < x1.1 := by
      cases Nat.lt_or_ge x0.1 x1.1 with
      | inl h => exact h
      | inr hle =>
        have := hmono x1 x0 hle
        have h1 : (α x1).1 = j + 1 := congrArg Fin.val hx1
        omega
    exact ⟨x1, by omega, congrArg Fin.val hx1⟩

private lemma combSphere_nReduced (n : Nat) : IsNReduced n (combSphere n) := by
  intro m hm x
  cases x with
  | none => rfl
  | some c =>
    rcases c with ⟨α, hmono, hsurj⟩
    exfalso
    rw [isSurjBool_iff] at hsurj
    obtain ⟨x, hx, _⟩ := mono_surj_le α hmono hsurj (n + 1) (Nat.lt_succ_self _)
    omega

private lemma mono_surj_eq_id {k : Nat} (α : Fin k → Fin k)
    (hmono : IsMonoFin α) (hsurj : ∀ y : Fin k, ∃ x : Fin k, α x = y) :
    α = fun x => x := by
  funext x
  apply Fin.ext
  have hle : ∀ a : Fin k, (α a).1 ≤ a.1 := by
    intro a
    by_cases h : (α a).1 ≤ a.1
    · exact h
    · obtain ⟨x0, hx0, hα0⟩ := mono_surj_le α hmono hsurj a.1 a.2
      by_cases hlt : x0.1 < a.1
      · omega
      · have := hmono a x0 (by omega)
        omega
  have hge2 : ∀ a : Fin k, a.1 ≤ (α a).1 := by
    intro a
    have hstep : ∀ d : Nat, d ≤ k - 1 → ∀ b : Fin k, k - 1 - d = b.1 → b.1 ≤ (α b).1 := by
      intro d
      induction d with
      | zero =>
        intro _ b hb
        have hlt : k - 1 < k := by have := b.2; omega
        obtain ⟨x1, hx1, hα1⟩ := mono_surj_le α hmono hsurj (k - 1) hlt
        have hx1le : x1.1 ≤ b.1 := by have := x1.2; omega
        have := hmono x1 b hx1le
        omega
      | succ d ih =>
        intro hd b hb
        rcases b with ⟨bv, hbv⟩
        dsimp only at hb ⊢
        by_cases hbk : bv + 1 < k
        · have hnext := ih (by omega) ⟨bv + 1, hbk⟩ (by dsimp only; omega)
          obtain ⟨x1, hx1, hα1⟩ := mono_surj_le α hmono hsurj bv hbv
          by_cases hxb : x1.1 ≤ bv
          · have := hmono x1 ⟨bv, hbv⟩ hxb; omega
          · have hle1 : (⟨bv + 1, hbk⟩ : Fin k).1 ≤ x1.1 := by dsimp only; omega
            have := hmono ⟨bv + 1, hbk⟩ x1 hle1
            dsimp only at hnext this
            omega
        · have hlt : k - 1 < k := by omega
          obtain ⟨x1, hx1, hα1⟩ := mono_surj_le α hmono hsurj (k - 1) hlt
          have hx1le : x1.1 ≤ bv := by have := x1.2; omega
          have := hmono x1 ⟨bv, hbv⟩ hx1le
          omega
    exact hstep (k - 1 - a.1) (by omega) a (by have := a.2; omega)
  exact Nat.le_antisymm (hle x) (hge2 x)

private def optionPair {n m : Nat} {I : Type 0} (idx : I) : Option (SphereCell n m) → WedgeSpheresLevel n I m
  | none => none
  | some c => some (idx, c)

private def wedgeFace (n m : Nat) (I : Type 0) (i : Fin (m + 2)) :
    WedgeSpheresLevel n I (m + 1) → WedgeSpheresLevel n I m
  | none => none
  | some (idx, c) => optionPair idx ((combSphere n).face m i (some c))

private def wedgeDegen (n m : Nat) (I : Type 0) (i : Fin (m + 1)) :
    WedgeSpheresLevel n I m → WedgeSpheresLevel n I (m + 1)
  | none => none
  | some (idx, c) => optionPair idx ((combSphere n).degen m i (some c))

private lemma wedgeFace_optionPair (n m : Nat) (I : Type 0) (i : Fin (m + 2)) (idx : I)
    (y : Option (SphereCell n (m + 1))) :
    wedgeFace n m I i (optionPair idx y) = optionPair idx ((combSphere n).face m i y) := by
  cases y <;> rfl

private lemma wedgeDegen_optionPair (n m : Nat) (I : Type 0) (i : Fin (m + 1)) (idx : I)
    (y : Option (SphereCell n m)) :
    wedgeDegen n m I i (optionPair idx y) = optionPair idx ((combSphere n).degen m i y) := by
  cases y <;> rfl

private def wedgeSpheres (n : Nat) (I : Type 0) : PtdSSet where
  level m := WedgeSpheresLevel n I m
  base _ := none
  face m i := wedgeFace n m I i
  degen m i := wedgeDegen n m I i
  face_base _ _ := rfl
  degen_base _ _ := rfl
  face_face m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      exact (wedgeFace_optionPair n m I i idx _).trans <|
        (congrArg (optionPair idx) ((combSphere n).face_face m i j hij (some c))).trans
        (wedgeFace_optionPair n m I j idx _).symm
  degen_degen m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      exact (wedgeDegen_optionPair n (m + 1) I j.succ idx _).trans <|
        (congrArg (optionPair idx) ((combSphere n).degen_degen m i j hij (some c))).trans
        (wedgeDegen_optionPair n (m + 1) I i.castSucc idx _).symm
  face_degen_lt m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      exact (wedgeFace_optionPair n (m + 1) I i.castSucc idx _).trans <|
        (congrArg (optionPair idx) ((combSphere n).face_degen_lt m i j hij (some c))).trans
        (wedgeDegen_optionPair n m I j idx _).symm
  face_degen_eq1 m i x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      exact (wedgeFace_optionPair n m I i.castSucc idx _).trans <|
        congrArg (optionPair idx) ((combSphere n).face_degen_eq1 m i (some c))
  face_degen_eq2 m i x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      exact (wedgeFace_optionPair n m I i.succ idx _).trans <|
        congrArg (optionPair idx) ((combSphere n).face_degen_eq2 m i (some c))
  face_degen_gt m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      exact (wedgeFace_optionPair n (m + 1) I i.succ idx _).trans <|
        (congrArg (optionPair idx) ((combSphere n).face_degen_gt m i j hij (some c))).trans
        (wedgeDegen_optionPair n m I j idx _).symm

private def wedgeSpheresMap (n : Nat) {I J : Type 0} (f : I → J) :
    PtdSSetHom (wedgeSpheres n I) (wedgeSpheres n J) where
  map _
    | none => none
    | some (idx, c) => some (f idx, c)
  map_base _ := rfl
  map_face m i x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheres, wedgeFace]
      cases (combSphere n).face m i (some c) <;> rfl
  map_degen m i x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheres, wedgeDegen]
      cases (combSphere n).degen m i (some c) <;> rfl

private def diagWedge (n : Nat) (Z : SimplicialObj PtdSSetCat) : SimplicialObj PtdSSetCat where
  obj m := wedgeSpheres n ((Z.obj m).level m)
  face m i := wedgeSpheresMap n (fun x => (Z.face m i).map m ((Z.obj (m + 1)).face m i x))
  degen m i := wedgeSpheresMap n (fun x => (Z.degen m i).map (m + 1) ((Z.obj m).degen m i x))
  face_face m i j hij := by
    dsimp only [PtdSSetCat]
    congr 1; funext k x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheresMap]
      congr 1; congr 1
      have h2 := congrArg (fun f => f.map m ((Z.obj (m + 2)).face m i ((Z.obj (m + 2)).face (m + 1) j.succ idx)))
        (Z.face_face m i j hij)
      have h3 := (Z.face (m + 1) j.succ).map_face m i ((Z.obj (m + 2)).face (m + 1) j.succ idx)
      have h4 := (Z.face (m + 1) i.castSucc).map_face m j ((Z.obj (m + 2)).face (m + 1) i.castSucc idx)
      have h5 := (Z.obj (m + 2)).face_face m i j hij idx
      dsimp only [PtdSSetCat] at h2
      rw [← h3, h2, h5, h4]
  degen_degen m i j hij := by
    dsimp only [PtdSSetCat]
    congr 1; funext k x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheresMap]
      congr 1; congr 1
      have h2 := congrArg (fun f => f.map (m + 2) ((Z.obj m).degen (m + 1) j.succ ((Z.obj m).degen m i idx)))
        (Z.degen_degen m i j hij)
      have h3 := (Z.degen m i).map_degen (m + 1) j.succ ((Z.obj m).degen m i idx)
      have h4 := (Z.degen m j).map_degen (m + 1) i.castSucc ((Z.obj m).degen m j idx)
      have h5 := (Z.obj m).degen_degen m i j hij idx
      dsimp only [PtdSSetCat] at h2
      rw [← h3, h2, h5, h4]
  face_degen_lt m i j hij := by
    dsimp only [PtdSSetCat]
    congr 1; funext k x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheresMap]
      congr 1; congr 1
      have h2 := congrArg (fun f => f.map (m + 1) ((Z.obj (m + 1)).face (m + 1) i.castSucc ((Z.obj (m + 1)).degen (m + 1) j.succ idx)))
        (Z.face_degen_lt m i j hij)
      have h3 := (Z.degen (m + 1) j.succ).map_face (m + 1) i.castSucc ((Z.obj (m + 1)).degen (m + 1) j.succ idx)
      have h4 := (Z.face m i).map_degen m j ((Z.obj (m + 1)).face m i idx)
      have h5 := (Z.obj (m + 1)).face_degen_lt m i j hij idx
      dsimp only [PtdSSetCat] at h2
      rw [← h3, h2, h5, h4]
  face_degen_eq1 m i := by
    dsimp only [PtdSSetCat]
    congr 1; funext k x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheresMap]
      congr 1; congr 1
      have h2 := congrArg (fun f => f.map m ((Z.obj m).face m i.castSucc ((Z.obj m).degen m i idx)))
        (Z.face_degen_eq1 m i)
      have h3 := (Z.degen m i).map_face m i.castSucc ((Z.obj m).degen m i idx)
      have h5 := (Z.obj m).face_degen_eq1 m i idx
      dsimp only [PtdSSetCat] at h2
      rw [← h3, h2, h5]
  face_degen_eq2 m i := by
    dsimp only [PtdSSetCat]
    congr 1; funext k x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheresMap]
      congr 1; congr 1
      have h2 := congrArg (fun f => f.map m ((Z.obj m).face m i.succ ((Z.obj m).degen m i idx)))
        (Z.face_degen_eq2 m i)
      have h3 := (Z.degen m i).map_face m i.succ ((Z.obj m).degen m i idx)
      have h5 := (Z.obj m).face_degen_eq2 m i idx
      dsimp only [PtdSSetCat] at h2
      rw [← h3, h2, h5]
  face_degen_gt m i j hij := by
    dsimp only [PtdSSetCat]
    congr 1; funext k x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, c⟩
      dsimp only [wedgeSpheresMap]
      congr 1; congr 1
      have h2 := congrArg (fun f => f.map (m + 1) ((Z.obj (m + 1)).face (m + 1) i.succ ((Z.obj (m + 1)).degen (m + 1) j.castSucc idx)))
        (Z.face_degen_gt m i j hij)
      have h3 := (Z.degen (m + 1) j.castSucc).map_face (m + 1) i.succ ((Z.obj (m + 1)).degen (m + 1) j.castSucc idx)
      have h4 := (Z.face m i).map_degen m j ((Z.obj (m + 1)).face m i idx)
      have h5 := (Z.obj (m + 1)).face_degen_gt m i j hij idx
      dsimp only [PtdSSetCat] at h2
      rw [← h3, h2, h5, h4]

private theorem part2 :
    ∀ (n : Nat),
      ∃ (S : PtdSSet),
        (∀ m : Nat, S.level m = Option (SphereCell n m)) ∧
        IsNReduced n S ∧
        (∃ c : S.level (n + 1), c ≠ S.base (n + 1) ∧
          ∀ c' : S.level (n + 1), c' ≠ S.base (n + 1) → c' = c) ∧
        (∀ Z : SimplicialObj PtdSSetCat,
          ∃ D : SimplicialObj PtdSSetCat,
            (∀ m : Nat, (D.obj m).level = WedgeSpheresLevel n ((Z.obj m).level m)) ∧
            (∀ m : Nat, IsNReduced n (D.obj m))) := by
  intro n
  refine ⟨combSphere n, fun _ => rfl, combSphere_nReduced n, ?_, ?_⟩
  · have hid_surj : isSurjBool (fun x : Fin (n + 2) => x) = true := by
      rw [isSurjBool_iff]; intro y; exact ⟨y, rfl⟩
    refine ⟨some ⟨fun x => x, fun _ _ h => h, hid_surj⟩, by simp [combSphere], ?_⟩
    intro c' hc'
    cases c' with
    | none => exact absurd rfl hc'
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      congr 1; apply Subtype.ext
      rw [isSurjBool_iff] at hsurj
      exact mono_surj_eq_id α hmono hsurj
  · intro Z
    refine ⟨diagWedge n Z, fun _ => rfl, ?_⟩
    intro m k hk x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨_, c⟩
      have := combSphere_nReduced n k hk (some c)
      simp [combSphere] at this

/-! ## Part 3: Pointed Homotopy Theory Bar Resolution Weak Equivalence -/

private def compAdj {C D E : Cat} {L1 : Functor C D} {R1 : Functor D C}
    {L2 : Functor D E} {R2 : Functor E D}
    (A1 : Adjunction L1 R1) (A2 : Adjunction L2 R2) :
    Adjunction (compFunctor L1 L2) (compFunctor R2 R1) where
  unit := {
    app := fun X => C.comp (A1.unit.app X) (R1.map (A2.unit.app (L1.obj X)))
    natural := fun f =>
      (C.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun x => C.comp x _) (A1.unit.natural f)).trans <|
        (C.comp_assoc _ _ _).trans <|
        (congrArg (C.comp _) ((R1.map_comp _ _).symm.trans <|
          (congrArg R1.map (A2.unit.natural (L1.map f))).trans (R1.map_comp _ _))).trans <|
        (C.comp_assoc _ _ _).symm
  }
  counit := {
    app := fun Z => E.comp (L2.map (A1.counit.app (R2.obj Z))) (A2.counit.app Z)
    natural := fun f =>
      (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun x => E.comp x _) ((L2.map_comp _ _).symm.trans <|
          (congrArg L2.map (A1.counit.natural (R2.map f))).trans (L2.map_comp _ _))).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (A2.counit.natural f)).trans <|
        (E.comp_assoc _ _ _).symm
  }
  left_triangle := fun X =>
    (E.comp_assoc _ _ _).symm.trans <|
      (congrArg (fun x => E.comp x _) ((congrArg (fun x => E.comp x _) ((congrArg L2.map (L1.map_comp _ _)).trans (L2.map_comp _ _))).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) ((L2.map_comp _ _).symm.trans <|
          (congrArg L2.map (A1.counit.natural (A2.unit.app (L1.obj X)))).trans (L2.map_comp _ _))).trans <|
        (E.comp_assoc _ _ _).symm)).trans <|
      (E.comp_assoc _ _ _).trans <|
      (congrArg (E.comp _) (A2.left_triangle (L1.obj X))).trans <|
      (E.comp_id _).trans <|
      (L2.map_comp _ _).symm.trans <|
      (congrArg L2.map (A1.left_triangle X)).trans (L2.map_id _)
  right_triangle := fun Z =>
    (C.comp_assoc _ _ _).trans <|
      (congrArg (C.comp _) ((R1.map_comp _ _).symm.trans <|
        (congrArg R1.map ((congrArg (D.comp _) (R2.map_comp _ _)).trans <|
          (D.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => D.comp x _) (A2.unit.natural (A1.counit.app (R2.obj Z))).symm).trans <|
          (D.comp_assoc _ _ _).trans <|
          (congrArg (D.comp _) (A2.right_triangle Z)).trans (D.comp_id _))))).trans <|
      A1.right_triangle (R2.obj Z)

private def iterAdj {C : Cat} {L R : Functor C C} (A : Adjunction L R) :
    (k : Nat) → Adjunction (iterFunctor L k) (iterFunctor R k)
  | 0 => {
      unit := { app := fun X => C.id X, natural := fun f => (C.comp_id f).trans (C.id_comp f).symm }
      counit := { app := fun X => C.id X, natural := fun f => (C.comp_id f).trans (C.id_comp f).symm }
      left_triangle := fun X => C.id_comp (C.id X)
      right_triangle := fun X => C.id_comp (C.id X)
    }
  | k + 1 =>
    -- iterFunctor L (k+1) = compFunctor (iterFunctor L k) L
    -- iterFunctor R (k+1) = compFunctor (iterFunctor R k) R
    -- Wait: compAdj gives compFunctor L1 L2 ⊣ compFunctor R2 R1!
    -- For L = R = endofunctors, compFunctor (iterFunctor R k) R = compFunctor R (iterFunctor R k)!
    let A' := compAdj (iterAdj A k) A
    have hcomm : compFunctor R (iterFunctor R k) = iterFunctor R (k + 1) := by
      clear A'
      induction k with
      | zero => rfl
      | succ m ih =>
        change compFunctor (compFunctor R (iterFunctor R m)) R = compFunctor (iterFunctor R (m + 1)) R
        rw [ih]
    hcomm ▸ A'

private lemma iterSusp_conn {C : Cat} (H : PointedHomotopyCat C) :
    (n : Nat) → (Z : C.Obj) → H.isConn n ((iterFunctor H.susp (n + 1)).obj Z)
  | 0, Z => H.susp_zero_conn Z
  | n + 1, Z => H.susp_conn n _ (iterSusp_conn H n Z)

private lemma iterLoop_conn {C : Cat} (H : PointedHomotopyCat C) :
    (j n : Nat) → (X : C.Obj) → H.isConn (n + j) X →
    H.isConn n ((iterFunctor H.loop j).obj X)
  | 0, _, _, hX => hX
  | j + 1, n, X, hX =>
    H.loop_conn n _ (iterLoop_conn H j (n + 1) X ((show n + 1 + j = n + (j + 1) by omega).symm ▸ hX))

private lemma conn_le {C : Cat} (H : PointedHomotopyCat C) :
    (a b : Nat) → a ≤ b → (X : C.Obj) → H.isConn b X → H.isConn a X := by
  intro a b hab X hX
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact hX
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact hX
    · exact ih (by omega) (H.conn_mono b X hX)

private lemma mapAugSimplicial_comp {C D E : Cat} (F : Functor C D) (G : Functor D E)
    (A : AugSimplicialObj C) :
    mapAugSimplicial (compFunctor F G) A = mapAugSimplicial G (mapAugSimplicial F A) := rfl

private theorem part3 :
    ∀ (C : Cat) (H : PointedHomotopyCat C) (n : Nat) (X : C.Obj),
      H.isConn n X →
      ∃ (B : AugSimplicialObj C),
        B.augObj = X ∧
        (∀ k : Nat, ∃ Z : C.Obj, B.obj k = (iterFunctor H.susp (n + 1)).obj Z) ∧
        (∀ k : Nat, H.isConn n (B.obj k)) ∧
        H.W (H.realizeAug B) := by
  intro C H n X hX
  let L := iterFunctor H.susp (n + 1)
  let R := iterFunctor H.loop (n + 1)
  let A := iterAdj H.adj (n + 1)
  let B := comonadBar A X
  have hobj : ∀ k : Nat, ∃ Z : C.Obj, B.obj k = L.obj Z :=
    fun k => ⟨R.obj ((iterFunctor (compFunctor R L) k).obj X), rfl⟩
  have hconn : ∀ k : Nat, H.isConn n (B.obj k) := by
    intro k
    obtain ⟨Z, hZ⟩ := hobj k
    rw [hZ]
    exact iterSusp_conn H n Z
  have htop : H.W (H.realizeAug (mapAugSimplicial (iterFunctor H.loop (n + 1)) B)) :=
    H.realize_extra_degen _ (comonadBarExtraDegen A X)
  have hdesc : ∀ m : Nat, m ≤ n + 1 →
      H.W (H.realizeAug (mapAugSimplicial (iterFunctor H.loop m) B)) →
      H.W (H.realizeAug B) := by
    intro m hm hWm
    induction m with
    | zero => exact hWm
    | succ m ih =>
      apply ih (by omega)
      let Bm := mapAugSimplicial (iterFunctor H.loop m) B
      have hBm_conn : ∀ k : Nat, H.isConn 0 (Bm.obj k) := by
        intro k
        have hk : H.isConn (n - m) (Bm.obj k) :=
          iterLoop_conn H m (n - m) (B.obj k) (conn_le H (n - m + m) n (by omega) _ (hconn k))
        exact conn_le H 0 (n - m) (Nat.zero_le _) _ hk
      have hBm_aug : H.isConn 0 Bm.augObj := by
        have haug : H.isConn (n - m) Bm.augObj :=
          iterLoop_conn H m (n - m) X (conn_le H (n - m + m) n (by omega) _ hX)
        exact conn_le H 0 (n - m) (Nat.zero_le _) _ haug
      have hloop_weq : H.W (H.loop.map (H.realizeAug Bm)) :=
        H.loop_realize_zero Bm hBm_conn hWm
      exact H.loop_reflects_weq (H.realizeAug Bm) (H.realize_conn 0 Bm.toSimplicialObj hBm_conn) hBm_aug hloop_weq
  exact ⟨B, rfl, hobj, hconn, hdesc (n + 1) (Nat.le_refl _) htop⟩

/-! ## Part 4: Chain Complexes Instance of PointedHomotopyCat -/

private lemma congrArg₂ {α β γ : Type _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private lemma ab_add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero :=
  (A.add_comm a (A.neg a)).trans (A.add_left_neg a)

private lemma ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  calc b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
    _ = A.add A.zero c := by rw [A.add_left_neg]
    _ = c := A.zero_add c

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  ab_add_left_cancel A ((ab_add_right_neg A A.zero).trans (A.add_zero A.zero).symm)

private lemma ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a :=
  ab_add_left_cancel A ((ab_add_right_neg A (A.neg a)).trans (A.add_left_neg a).symm)

private lemma ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [ab_add_right_neg]
  calc A.zero = A.add A.zero A.zero := (A.add_zero A.zero).symm
    _ = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by rw [ab_add_right_neg, ab_add_right_neg]
    _ = A.add (A.add a (A.neg a)) (A.add (A.neg b) b) := by rw [A.add_comm b (A.neg b)]
    _ = A.add a (A.add (A.neg a) (A.add (A.neg b) b)) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.add (A.neg a) (A.neg b)) b) := by rw [← A.add_assoc (A.neg a)]
    _ = A.add a (A.add b (A.add (A.neg a) (A.neg b))) := by rw [A.add_comm _ b]
    _ = A.add (A.add a b) (A.add (A.neg a) (A.neg b)) := (A.add_assoc _ _ _).symm

private lemma abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.fn (A.neg a) = B.neg (f.fn a) := by
  apply ab_add_left_cancel B (a := f.fn a)
  rw [← f.map_add, ab_add_right_neg, f.map_zero, ab_add_right_neg]

private lemma ab_sub_self (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero :=
  ab_add_right_neg A a

private lemma ab_add_sub_cancel (A : AbGroup) (a b : A.Carrier) :
    A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, ab_add_right_neg, A.add_zero]

private lemma ab_sub_add_cancel (A : AbGroup) (a b : A.Carrier) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, A.add_zero]

private lemma ab_sub_add_sub (A : AbGroup) (a b c : A.Carrier) :
    A.add (A.add a (A.neg b)) (A.add b (A.neg c)) = A.add a (A.neg c) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_left_neg, A.zero_add]

private lemma isCycle_zero (C : ChainComplex) (k : Nat) : IsCycle C k (C.deg k).zero := by
  cases k with
  | zero => trivial
  | succ k => exact (C.d k).map_zero

private lemma isCycle_add (C : ChainComplex) (k : Nat) {x y : (C.deg k).Carrier}
    (hx : IsCycle C k x) (hy : IsCycle C k y) : IsCycle C k ((C.deg k).add x y) := by
  cases k with
  | zero => trivial
  | succ k =>
    change (C.d k).fn ((C.deg (k + 1)).add x y) = (C.deg k).zero
    rw [(C.d k).map_add, hx, hy, (C.deg k).zero_add]

private lemma isCycle_neg (C : ChainComplex) (k : Nat) {x : (C.deg k).Carrier}
    (hx : IsCycle C k x) : IsCycle C k ((C.deg k).neg x) := by
  cases k with
  | zero => trivial
  | succ k =>
    change (C.d k).fn ((C.deg (k + 1)).neg x) = (C.deg k).zero
    rw [abHom_map_neg, hx, ab_neg_zero]

private lemma isCycle_of_isBoundary (C : ChainComplex) (k : Nat) {x : (C.deg k).Carrier}
    (hx : IsBoundary C k x) : IsCycle C k x := by
  cases k with
  | zero => trivial
  | succ k =>
    rcases hx with ⟨y, rfl⟩
    exact C.d_sq k y

private lemma isBoundary_zero (C : ChainComplex) (k : Nat) : IsBoundary C k (C.deg k).zero :=
  ⟨(C.deg (k + 1)).zero, (C.d k).map_zero⟩

private lemma isBoundary_add (C : ChainComplex) (k : Nat) {x y : (C.deg k).Carrier}
    (hx : IsBoundary C k x) (hy : IsBoundary C k y) : IsBoundary C k ((C.deg k).add x y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨(C.deg (k + 1)).add a b, (C.d k).map_add a b⟩

private lemma isBoundary_neg (C : ChainComplex) (k : Nat) {x : (C.deg k).Carrier}
    (hx : IsBoundary C k x) : IsBoundary C k ((C.deg k).neg x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨(C.deg (k + 1)).neg a, abHom_map_neg (C.d k) a⟩

private lemma chainHom_isCycle {A B : ChainComplex} (f : ChainHom A B) (k : Nat)
    {x : (A.deg k).Carrier} (hx : IsCycle A k x) : IsCycle B k ((f.fn k).fn x) := by
  cases k with
  | zero => trivial
  | succ k =>
    change (B.d k).fn ((f.fn (k + 1)).fn x) = (B.deg k).zero
    rw [f.comm k x, hx, (f.fn k).map_zero]

private lemma chainHom_isBoundary {A B : ChainComplex} (f : ChainHom A B) (k : Nat)
    {x : (A.deg k).Carrier} (hx : IsBoundary A k x) : IsBoundary B k ((f.fn k).fn x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨(f.fn (k + 1)).fn a, f.comm k a⟩

private lemma isQuasiIso_id (A : ChainComplex) : IsQuasiIso (ChCat.id A) := by
  refine ⟨fun k y hy => ⟨y, hy, ?_⟩, fun _ _ _ h => h⟩
  dsimp only [ChCat]
  rw [ab_sub_self]
  exact isBoundary_zero A k

private lemma isQuasiIso_comp {A B C : ChainComplex} {f : ChainHom A B} {g : ChainHom B C}
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) : IsQuasiIso (ChCat.comp f g) := by
  constructor
  · intro k z hz
    obtain ⟨y, hy, hzy⟩ := hg.1 k z hz
    obtain ⟨x, hx, hyx⟩ := hf.1 k y hy
    refine ⟨x, hx, ?_⟩
    have hgyx : IsBoundary C k ((C.deg k).add ((g.fn k).fn y) ((C.deg k).neg ((g.fn k).fn ((f.fn k).fn x)))) := by
      have := chainHom_isBoundary g k hyx
      rw [(g.fn k).map_add, abHom_map_neg] at this
      exact this
    have hsum := isBoundary_add C k hzy hgyx
    rw [ab_sub_add_sub] at hsum
    exact hsum
  · intro k x hx hgfx
    exact hf.2 k x hx (hg.2 k ((f.fn k).fn x) (chainHom_isCycle f k hx) hgfx)

private lemma isQuasiIso_two_of_three_left {A B C : ChainComplex} {f : ChainHom A B} {g : ChainHom B C}
    (hg : IsQuasiIso g) (hfg : IsQuasiIso (ChCat.comp f g)) : IsQuasiIso f := by
  constructor
  · intro k y hy
    obtain ⟨x, hx, hgx⟩ := hfg.1 k ((g.fn k).fn y) (chainHom_isCycle g k hy)
    refine ⟨x, hx, ?_⟩
    apply hg.2 k _ (isCycle_add B k hy (isCycle_neg B k (chainHom_isCycle f k hx)))
    rw [(g.fn k).map_add, abHom_map_neg]
    exact hgx
  · intro k x hx hfx
    exact hfg.2 k x hx (chainHom_isBoundary g k hfx)

private lemma isQuasiIso_two_of_three_right {A B C : ChainComplex} {f : ChainHom A B} {g : ChainHom B C}
    (hf : IsQuasiIso f) (hfg : IsQuasiIso (ChCat.comp f g)) : IsQuasiIso g := by
  constructor
  · intro k z hz
    obtain ⟨x, hx, hzx⟩ := hfg.1 k z hz
    exact ⟨(f.fn k).fn x, chainHom_isCycle f k hx, hzx⟩
  · intro k y hy hgy
    obtain ⟨x, hx, hyx⟩ := hf.1 k y hy
    have hgyx : IsBoundary C k ((C.deg k).add ((g.fn k).fn y) ((C.deg k).neg ((g.fn k).fn ((f.fn k).fn x)))) := by
      have := chainHom_isBoundary g k hyx
      rw [(g.fn k).map_add, abHom_map_neg] at this
      exact this
    have hgfx : IsBoundary C k ((g.fn k).fn ((f.fn k).fn x)) := by
      have h1 := isBoundary_add C k hgy (isBoundary_neg C k hgyx)
      rw [ab_neg_add, ab_neg_neg, ← (C.deg k).add_assoc, ab_add_right_neg, (C.deg k).zero_add] at h1
      exact h1
    have hbx := hfg.2 k x hx hgfx
    have hbfx := chainHom_isBoundary f k hbx
    have hsum := isBoundary_add B k hyx hbfx
    rw [ab_sub_add_cancel] at hsum
    exact hsum

/-! ### Suspension and Loop on Chain Complexes -/

private def zeroAbGroup : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

private def kerAbGroup {A B : AbGroup} (f : AbHom A B) : AbGroup where
  Carrier := { x : A.Carrier // f.fn x = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add a b := ⟨A.add a.1 b.1, by rw [f.map_add, a.2, b.2, B.zero_add]⟩
  neg a := ⟨A.neg a.1, by rw [abHom_map_neg, a.2, ab_neg_zero]⟩
  add_assoc a b c := Subtype.ext (A.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (A.zero_add a.1)
  add_zero a := Subtype.ext (A.add_zero a.1)
  add_left_neg a := Subtype.ext (A.add_left_neg a.1)
  add_comm a b := Subtype.ext (A.add_comm a.1 b.1)

private def chSuspObj (A : ChainComplex) : ChainComplex where
  deg
    | 0 => zeroAbGroup
    | k + 1 => A.deg k
  d
    | 0 => ⟨fun _ => PUnit.unit, rfl, fun _ _ => rfl⟩
    | k + 1 => A.d k
  d_sq
    | 0, _ => rfl
    | k + 1, x => A.d_sq k x

private def chSusp : Functor ChCat ChCat where
  obj := chSuspObj
  map {A B} f := {
    fn
      | 0 => ⟨fun _ => PUnit.unit, rfl, fun _ _ => rfl⟩
      | k + 1 => f.fn k
    comm
      | 0, _ => rfl
      | k + 1, x => f.comm k x
  }
  map_id A := by
    dsimp only [ChCat]
    congr 1; funext k; cases k <;> rfl
  map_comp f g := by
    dsimp only [ChCat]
    congr 1; funext k; cases k <;> rfl

private def chLoopObj (B : ChainComplex) : ChainComplex where
  deg
    | 0 => kerAbGroup (B.d 0)
    | k + 1 => B.deg (k + 2)
  d
    | 0 => {
        fn := fun x => ⟨(B.d 1).fn x, B.d_sq 0 x⟩
        map_zero := Subtype.ext (B.d 1).map_zero
        map_add := fun a b => Subtype.ext ((B.d 1).map_add a b)
      }
    | k + 1 => B.d (k + 2)
  d_sq
    | 0, x => Subtype.ext (B.d_sq 1 x)
    | k + 1, x => B.d_sq (k + 2) x

private def chLoop : Functor ChCat ChCat where
  obj := chLoopObj
  map {A B} f := {
    fn
      | 0 => {
          fn := fun x => ⟨(f.fn 1).fn x.1, by rw [f.comm 0 x.1, x.2, (f.fn 0).map_zero]⟩
          map_zero := Subtype.ext (f.fn 1).map_zero
          map_add := fun a b => Subtype.ext ((f.fn 1).map_add a.1 b.1)
        }
      | k + 1 => f.fn (k + 2)
    comm
      | 0, x => Subtype.ext (f.comm 1 x)
      | k + 1, x => f.comm (k + 2) x
  }
  map_id A := by
    dsimp only [ChCat]
    congr 1; funext k; cases k <;> rfl
  map_comp f g := by
    dsimp only [ChCat]
    congr 1; funext k; cases k <;> rfl

private def chAdj : Adjunction chSusp chLoop where
  unit := {
    app := fun A => {
      fn
        | 0 => ⟨fun x => ⟨x, rfl⟩, rfl, fun _ _ => rfl⟩
        | k + 1 => ⟨fun x => x, rfl, fun _ _ => rfl⟩
      comm
        | 0, _ => rfl
        | k + 1, _ => rfl
    }
    natural := fun f => by
      dsimp only [ChCat, idFunctor, compFunctor, chSusp, chLoop]
      congr 1; funext k; cases k <;> rfl
  }
  counit := {
    app := fun B => {
      fn
        | 0 => ⟨fun _ => (B.deg 0).zero, rfl, fun _ _ => ((B.deg 0).zero_add _).symm⟩
        | 1 => ⟨fun x => x.1, rfl, fun _ _ => rfl⟩
        | k + 2 => ⟨fun x => x, rfl, fun _ _ => rfl⟩
      comm
        | 0, x => x.2
        | 1, _ => rfl
        | k + 2, _ => rfl
    }
    natural := fun f => by
      dsimp only [ChCat, idFunctor, compFunctor, chSusp, chLoop]
      congr 1; funext k
      cases k with
      | zero =>
        congr 1; funext _; exact (f.fn 0).map_zero.symm
      | succ k => cases k <;> rfl
  }
  left_triangle := fun A => by
    dsimp only [ChCat, chSusp, chLoop]
    congr 1; funext k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  right_triangle := fun B => by
    dsimp only [ChCat, chSusp, chLoop]
    congr 1; funext k
    cases k <;> rfl

/-! ### Moore Alternating Totalization on Chain Complexes -/

private def signNeg (A : AbGroup) (k : Nat) (x : A.Carrier) : A.Carrier :=
  if k % 2 = 0 then x else A.neg x

private lemma signNeg_zero (A : AbGroup) (k : Nat) : signNeg A k A.zero = A.zero := by
  unfold signNeg; split
  · rfl
  · exact ab_neg_zero A

private lemma signNeg_add (A : AbGroup) (k : Nat) (a b : A.Carrier) :
    signNeg A k (A.add a b) = A.add (signNeg A k a) (signNeg A k b) := by
  unfold signNeg; split
  · rfl
  · exact ab_neg_add A a b

private lemma signNeg_neg (A : AbGroup) (k : Nat) (a : A.Carrier) :
    signNeg A k (A.neg a) = A.neg (signNeg A k a) := by
  unfold signNeg; split
  · rfl
  · rfl

private lemma signNeg_succ (A : AbGroup) (k : Nat) (a : A.Carrier) :
    signNeg A (k + 1) a = A.neg (signNeg A k a) := by
  unfold signNeg
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, ab_neg_neg]

private lemma signNeg_idem (A : AbGroup) (k : Nat) (a : A.Carrier) :
    signNeg A k (signNeg A k a) = a := by
  unfold signNeg; split
  · rfl
  · exact ab_neg_neg A a

private lemma abHom_signNeg {A B : AbGroup} (f : AbHom A B) (k : Nat) (a : A.Carrier) :
    f.fn (signNeg A k a) = signNeg B k (f.fn a) := by
  unfold signNeg; split
  · rfl
  · exact abHom_map_neg f a

private def abSum (A : AbGroup) : (m : Nat) → (Fin m → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | m + 1, f => A.add (abSum A m (fun i => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)

private lemma abSum_zero (A : AbGroup) : (m : Nat) → abSum A m (fun _ => A.zero) = A.zero
  | 0 => rfl
  | m + 1 => by simp only [abSum, abSum_zero A m, A.zero_add]

private lemma abSum_add (A : AbGroup) :
    (m : Nat) → (f g : Fin m → A.Carrier) →
    abSum A m (fun i => A.add (f i) (g i)) = A.add (abSum A m f) (abSum A m g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | m + 1, f, g => by
    simp only [abSum, abSum_add A m]
    rw [A.add_assoc, ← A.add_assoc (abSum A m fun i => g i.castSucc),
        A.add_comm (abSum A m fun i => g i.castSucc), A.add_assoc, ← A.add_assoc]

private lemma abHom_abSum {A B : AbGroup} (h : AbHom A B) :
    (m : Nat) → (f : Fin m → A.Carrier) →
    h.fn (abSum A m f) = abSum B m (fun i => h.fn (f i))
  | 0, _ => h.map_zero
  | m + 1, f => by simp only [abSum, h.map_add, abHom_abSum h m]

private lemma abSum_congr (A : AbGroup) {m : Nat} {f g : Fin m → A.Carrier}
    (h : ∀ i, f i = g i) : abSum A m f = abSum A m g :=
  congrArg (abSum A m) (funext h)

private lemma abSum_succ_first (A : AbGroup) :
    (m : Nat) → (f : Fin (m + 1) → A.Carrier) →
    abSum A (m + 1) f = A.add (f ⟨0, Nat.zero_lt_succ m⟩) (abSum A m (fun i => f i.succ))
  | 0, f => by simp only [abSum, A.zero_add, A.add_zero]
  | m + 1, f => by
    change A.add (abSum A (m + 1) (fun i => f i.castSucc)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
      A.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩) (A.add (abSum A m (fun i => f i.succ.castSucc)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
    rw [abSum_succ_first A m (fun i => f i.castSucc), A.add_assoc]
    rfl

private lemma abSum_comm (A : AbGroup) :
    (m k : Nat) → (f : Fin m → Fin k → A.Carrier) →
    abSum A m (fun i => abSum A k (fun j => f i j)) =
    abSum A k (fun j => abSum A m (fun i => f i j))
  | 0, k, _ => (abSum_zero A k).symm
  | m + 1, k, f => by
    simp only [abSum, abSum_comm A m k, ← abSum_add A k]

private lemma abSum_neg (A : AbGroup) :
    (m : Nat) → (f : Fin m → A.Carrier) →
    abSum A m (fun i => A.neg (f i)) = A.neg (abSum A m f)
  | 0, _ => (ab_neg_zero A).symm
  | m + 1, f => by simp only [abSum, abSum_neg A m, ab_neg_add]

private lemma abSum_pair_cancel (A : AbGroup) :
    (n : Nat) → (f : Fin (n + 1) → Fin (n + 2) → A.Carrier) →
    (∀ (i j : Fin (n + 1)), i.1 ≤ j.1 → f i j.succ = A.neg (f j i.castSucc)) →
    abSum A (n + 1) (fun i => abSum A (n + 2) (fun j => f i j)) = A.zero := by
  intro n
  induction n with
  | zero =>
    intro f hf
    simp only [abSum, A.zero_add]
    have h0 := hf ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (Nat.le_refl 0)
    have h0' : f ⟨0, Nat.zero_lt_one⟩ ⟨1, Nat.lt_succ_self 1⟩ = A.neg (f ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_two⟩) := h0
    have hc : (Fin.castSucc ⟨0, Nat.zero_lt_one⟩ : Fin 2) = ⟨0, Nat.zero_lt_two⟩ := rfl
    rw [hc, h0', ab_add_right_neg]
  | succ n ih =>
    intro f hf
    rw [abSum_succ_first A (n + 1)]
    -- Split j = 0 in the i = i'.succ sum
    have hrest : abSum A (n + 1) (fun i => abSum A (n + 3) (fun j => f i.succ j)) =
        A.add (abSum A (n + 1) (fun i => f i.succ ⟨0, Nat.zero_lt_succ _⟩))
          (abSum A (n + 1) (fun i => abSum A (n + 2) (fun j => f i.succ j.succ))) := by
      rw [← abSum_add A (n + 1)]
      exact abSum_congr A (fun i => abSum_succ_first A (n + 2) (fun j => f i.succ j))
    rw [hrest]
    have hih : abSum A (n + 1) (fun i => abSum A (n + 2) (fun j => f i.succ j.succ)) = A.zero :=
      ih (fun i j => f i.succ j.succ) (fun i j hij => hf i.succ j.succ (Nat.succ_le_succ hij))
    rw [hih, A.add_zero]
    -- Now split j = 0, j = 1, and j = j'.succ.succ in i = 0
    rw [abSum_succ_first A (n + 2), abSum_succ_first A (n + 1)]
    have h01 : f ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ ⟨0, Nat.zero_lt_succ _⟩) =
        A.neg (f ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩) :=
      hf ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Nat.le_refl 0)
    rw [h01, ← A.add_assoc, ab_add_right_neg, A.zero_add]
    have htail : abSum A (n + 1) (fun i => f ⟨0, Nat.zero_lt_succ _⟩ i.succ.succ) =
        A.neg (abSum A (n + 1) (fun i => f i.succ ⟨0, Nat.zero_lt_succ _⟩)) := by
      rw [← abSum_neg A (n + 1)]
      exact abSum_congr A (fun i => hf ⟨0, Nat.zero_lt_succ _⟩ i.succ (Nat.zero_le _))
    rw [htail, A.add_left_neg]

private def dH (X : SimplicialObj ChCat) (p q : Nat) :
    AbHom ((X.obj (p + 1)).deg q) ((X.obj p).deg q) where
  fn x := abSum ((X.obj p).deg q) (p + 2) (fun i =>
    signNeg ((X.obj p).deg q) i.1 (((X.face p i).fn q).fn x))
  map_zero :=
    (abSum_congr _ (fun i => by rw [((X.face p i).fn q).map_zero, signNeg_zero])).trans (abSum_zero _ (p + 2))
  map_add a b := by
    rw [← abSum_add]
    exact abSum_congr _ (fun i => by rw [((X.face p i).fn q).map_add, signNeg_add])

private lemma dH_sq (X : SimplicialObj ChCat) (p q : Nat) (x : ((X.obj (p + 2)).deg q).Carrier) :
    (dH X p q).fn ((dH X (p + 1) q).fn x) = ((X.obj p).deg q).zero := by
  dsimp only [dH]
  have hexp : abSum ((X.obj p).deg q) (p + 2) (fun i =>
      signNeg ((X.obj p).deg q) i.1 (((X.face p i).fn q).fn
        (abSum ((X.obj (p + 1)).deg q) (p + 3) (fun j =>
          signNeg ((X.obj (p + 1)).deg q) j.1 (((X.face (p + 1) j).fn q).fn x))))) =
      abSum ((X.obj p).deg q) (p + 2) (fun i =>
        abSum ((X.obj p).deg q) (p + 3) (fun j =>
          signNeg ((X.obj p).deg q) (i.1 + j.1) (((X.face p i).fn q).fn (((X.face (p + 1) j).fn q).fn x)))) := by
    apply abSum_congr
    intro i
    rw [abHom_abSum ((X.face p i).fn q)]
    have hsn : ∀ (m : Nat) (g : Fin m → ((X.obj p).deg q).Carrier),
        signNeg ((X.obj p).deg q) i.1 (abSum ((X.obj p).deg q) m g) =
        abSum ((X.obj p).deg q) m (fun j => signNeg ((X.obj p).deg q) i.1 (g j)) := by
      intro m g; unfold signNeg; split
      · rfl
      · exact (abSum_neg _ m g).symm
    rw [hsn]
    apply abSum_congr
    intro j
    rw [abHom_signNeg]
    unfold signNeg
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · have hij : (i.1 + j.1) % 2 = 0 := by omega
      simp [hi, hj, hij]
    · have hij : (i.1 + j.1) % 2 ≠ 0 := by omega
      simp [hi, hj, hij]
    · have hij : (i.1 + j.1) % 2 ≠ 0 := by omega
      simp [hi, hj, hij]
    · have hij : (i.1 + j.1) % 2 = 0 := by omega
      simp [hi, hj, hij, ab_neg_neg]
  rw [hexp]
  apply abSum_pair_cancel ((X.obj p).deg q) (p + 1)
  intro i j hij
  have hff := congrArg (fun h => (h.fn q).fn x) (X.face_face p i j hij)
  dsimp only [ChCat] at hff
  rw [hff]
  have hpar : (i.1 + j.succ.1) = (j.1 + i.castSucc.1) + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]; omega
  rw [hpar, signNeg_succ]

private lemma dH_dV_comm (X : SimplicialObj ChCat) (p q : Nat)
    (x : ((X.obj (p + 1)).deg (q + 1)).Carrier) :
    ((X.obj p).d q).fn ((dH X p (q + 1)).fn x) =
    (dH X p q).fn (((X.obj (p + 1)).d q).fn x) := by
  dsimp only [dH]
  rw [abHom_abSum ((X.obj p).d q)]
  apply abSum_congr
  intro i
  rw [abHom_signNeg, (X.face p i).comm q x]

private def piAbGroup {I : Type 0} (G : I → AbGroup) : AbGroup where
  Carrier := (i : I) → (G i).Carrier
  zero := fun i => (G i).zero
  add f g := fun i => (G i).add (f i) (g i)
  neg f := fun i => (G i).neg (f i)
  add_assoc f g h := funext fun i => (G i).add_assoc (f i) (g i) (h i)
  zero_add f := funext fun i => (G i).zero_add (f i)
  add_zero f := funext fun i => (G i).add_zero (f i)
  add_left_neg f := funext fun i => (G i).add_left_neg (f i)
  add_comm f g := funext fun i => (G i).add_comm (f i) (g i)

private def castDeg {A : ChainComplex} {q1 q2 : Nat} (h : q1 = q2) (x : (A.deg q1).Carrier) :
    (A.deg q2).Carrier := h ▸ x

private lemma castDeg_zero {A : ChainComplex} {q1 q2 : Nat} (h : q1 = q2) :
    castDeg h (A.deg q1).zero = (A.deg q2).zero := by cases h; rfl

private lemma castDeg_add {A : ChainComplex} {q1 q2 : Nat} (h : q1 = q2)
    (a b : (A.deg q1).Carrier) :
    castDeg h ((A.deg q1).add a b) = (A.deg q2).add (castDeg h a) (castDeg h b) := by cases h; rfl

private lemma castDeg_neg {A : ChainComplex} {q1 q2 : Nat} (h : q1 = q2)
    (a : (A.deg q1).Carrier) :
    castDeg h ((A.deg q1).neg a) = (A.deg q2).neg (castDeg h a) := by cases h; rfl

private lemma castDeg_trans {A : ChainComplex} {q1 q2 q3 : Nat} (h1 : q1 = q2) (h2 : q2 = q3)
    (x : (A.deg q1).Carrier) : castDeg h2 (castDeg h1 x) = castDeg (h1.trans h2) x := by
  cases h1; cases h2; rfl

private lemma castDeg_signNeg {A : ChainComplex} {q1 q2 : Nat} (h : q1 = q2) (k : Nat)
    (a : (A.deg q1).Carrier) :
    castDeg h (signNeg (A.deg q1) k a) = signNeg (A.deg q2) k (castDeg h a) := by cases h; rfl

private def totDeg (X : SimplicialObj ChCat) (n : Nat) : AbGroup :=
  piAbGroup (fun p : Fin (n + 1) => (X.obj p.1).deg (n - p.1))

private lemma ab_add4 (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc, ← A.add_assoc]

private def totDiff (X : SimplicialObj ChCat) (n : Nat) :
    AbHom (totDeg X (n + 1)) (totDeg X n) where
  fn x p :=
    ((X.obj p.1).deg (n - p.1)).add
      ((dH X p.1 (n - p.1)).fn
        (castDeg (show n + 1 - (p.1 + 1) = n - p.1 by omega)
          (x ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)))
      (signNeg ((X.obj p.1).deg (n - p.1)) p.1
        (((X.obj p.1).d (n - p.1)).fn
          (castDeg (show n + 1 - p.1 = n - p.1 + 1 by omega)
            (x ⟨p.1, Nat.lt_succ_of_lt p.2⟩))))
  map_zero := funext fun p =>
    (congrArg₂ ((X.obj p.1).deg (n - p.1)).add
      ((congrArg (dH X p.1 (n - p.1)).fn (castDeg_zero _)).trans (dH X p.1 (n - p.1)).map_zero)
      ((congrArg (signNeg _ p.1) ((congrArg ((X.obj p.1).d (n - p.1)).fn (castDeg_zero _)).trans
        ((X.obj p.1).d (n - p.1)).map_zero)).trans (signNeg_zero _ p.1))).trans
      (((X.obj p.1).deg (n - p.1)).zero_add _)
  map_add a b := funext fun p =>
    (congrArg₂ ((X.obj p.1).deg (n - p.1)).add
      ((congrArg (dH X p.1 (n - p.1)).fn (castDeg_add _ _ _)).trans ((dH X p.1 (n - p.1)).map_add _ _))
      ((congrArg (signNeg _ p.1) ((congrArg ((X.obj p.1).d (n - p.1)).fn (castDeg_add _ _ _)).trans
        (((X.obj p.1).d (n - p.1)).map_add _ _))).trans (signNeg_add _ p.1 _ _))).trans
      (ab_add4 ((X.obj p.1).deg (n - p.1)) _ _ _ _)

private lemma totDiff_sq (X : SimplicialObj ChCat) (n : Nat) (x : (totDeg X (n + 2)).Carrier) :
    (totDiff X n).fn ((totDiff X (n + 1)).fn x) = (totDeg X n).zero := by
  funext p
  let G := (X.obj p.1).deg (n - p.1)
  have hcast_dH : ∀ {p' q1 q2 : Nat} (hq : q1 = q2) (y : ((X.obj (p' + 1)).deg q1).Carrier),
      castDeg hq ((dH X p' q1).fn y) = (dH X p' q2).fn (castDeg hq y) := by
    intro _ q1 q2 hq y; cases hq; rfl
  have hcast_dV : ∀ {p' q1 q2 : Nat} (hq : q1 = q2) (y : ((X.obj p').deg (q1 + 1)).Carrier),
      castDeg hq (((X.obj p').d q1).fn y) = ((X.obj p').d q2).fn (castDeg (congrArg (· + 1) hq) y) := by
    intro _ q1 q2 hq y; cases hq; rfl
  have h1 : (dH X p.1 (n - p.1)).fn
      (castDeg (show n + 1 - (p.1 + 1) = n - p.1 by omega)
        (((X.obj (p.1 + 1)).deg (n + 1 - (p.1 + 1))).add
          ((dH X (p.1 + 1) (n + 1 - (p.1 + 1))).fn
            (castDeg (show n + 2 - (p.1 + 1 + 1) = n + 1 - (p.1 + 1) by omega)
              (x ⟨p.1 + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ p.2)⟩)))
          (signNeg ((X.obj (p.1 + 1)).deg (n + 1 - (p.1 + 1))) (p.1 + 1)
            (((X.obj (p.1 + 1)).d (n + 1 - (p.1 + 1))).fn
              (castDeg (show n + 2 - (p.1 + 1) = n + 1 - (p.1 + 1) + 1 by omega)
                (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩)))))) =
      G.neg (signNeg G p.1 ((dH X p.1 (n - p.1)).fn
        (((X.obj (p.1 + 1)).d (n - p.1)).fn
          (castDeg (show n + 2 - (p.1 + 1) = n - p.1 + 1 by omega)
            (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩))))) := by
    have hb : (dH X p.1 (n - p.1)).fn (castDeg (show n + 1 - (p.1 + 1) = n - p.1 by omega)
        ((dH X (p.1 + 1) (n + 1 - (p.1 + 1))).fn
          (castDeg (show n + 2 - (p.1 + 1 + 1) = n + 1 - (p.1 + 1) by omega)
            (x ⟨p.1 + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ p.2)⟩)))) = G.zero :=
      (congrArg (dH X p.1 (n - p.1)).fn (hcast_dH _ _)).trans (dH_sq X p.1 (n - p.1) _)
    have hc : (dH X p.1 (n - p.1)).fn (castDeg (show n + 1 - (p.1 + 1) = n - p.1 by omega)
        (signNeg ((X.obj (p.1 + 1)).deg (n + 1 - (p.1 + 1))) (p.1 + 1)
          (((X.obj (p.1 + 1)).d (n + 1 - (p.1 + 1))).fn
            (castDeg (show n + 2 - (p.1 + 1) = n + 1 - (p.1 + 1) + 1 by omega)
              (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩))))) =
        G.neg (signNeg G p.1 ((dH X p.1 (n - p.1)).fn
          (((X.obj (p.1 + 1)).d (n - p.1)).fn
            (castDeg (show n + 2 - (p.1 + 1) = n - p.1 + 1 by omega)
              (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩))))) := by
      have hcc : castDeg (show n + 1 - (p.1 + 1) = n - p.1 by omega)
          (signNeg ((X.obj (p.1 + 1)).deg (n + 1 - (p.1 + 1))) (p.1 + 1)
            (((X.obj (p.1 + 1)).d (n + 1 - (p.1 + 1))).fn
              (castDeg (show n + 2 - (p.1 + 1) = n + 1 - (p.1 + 1) + 1 by omega)
                (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩)))) =
          signNeg ((X.obj (p.1 + 1)).deg (n - p.1)) (p.1 + 1)
            (((X.obj (p.1 + 1)).d (n - p.1)).fn
              (castDeg (show n + 2 - (p.1 + 1) = n - p.1 + 1 by omega)
                (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩))) :=
        (castDeg_signNeg _ _ _).trans (congrArg (signNeg _ _) ((hcast_dV _ _).trans (congrArg _ (castDeg_trans _ _ _))))
      exact (congrArg (dH X p.1 (n - p.1)).fn hcc).trans <|
        (abHom_signNeg (dH X p.1 (n - p.1)) (p.1 + 1) _).trans (signNeg_succ G p.1 _)
    exact ((congrArg (dH X p.1 (n - p.1)).fn (castDeg_add _ _ _)).trans ((dH X p.1 (n - p.1)).map_add _ _)).trans
      ((congrArg₂ G.add hb hc).trans (G.zero_add _))
  have h2 : signNeg G p.1 (((X.obj p.1).d (n - p.1)).fn
      (castDeg (show n + 1 - p.1 = n - p.1 + 1 by omega)
        (((X.obj p.1).deg (n + 1 - p.1)).add
          ((dH X p.1 (n + 1 - p.1)).fn
            (castDeg (show n + 2 - (p.1 + 1) = n + 1 - p.1 by omega)
              (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩)))
          (signNeg ((X.obj p.1).deg (n + 1 - p.1)) p.1
            (((X.obj p.1).d (n + 1 - p.1)).fn
              (castDeg (show n + 2 - p.1 = n + 1 - p.1 + 1 by omega)
                (x ⟨p.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt p.2)⟩))))))) =
      signNeg G p.1 ((dH X p.1 (n - p.1)).fn
        (((X.obj (p.1 + 1)).d (n - p.1)).fn
          (castDeg (show n + 2 - (p.1 + 1) = n - p.1 + 1 by omega)
            (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩)))) := by
    have hb : signNeg G p.1 (((X.obj p.1).d (n - p.1)).fn
        (castDeg (show n + 1 - p.1 = n - p.1 + 1 by omega)
          ((dH X p.1 (n + 1 - p.1)).fn
            (castDeg (show n + 2 - (p.1 + 1) = n + 1 - p.1 by omega)
              (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩))))) =
        signNeg G p.1 ((dH X p.1 (n - p.1)).fn
          (((X.obj (p.1 + 1)).d (n - p.1)).fn
            (castDeg (show n + 2 - (p.1 + 1) = n - p.1 + 1 by omega)
              (x ⟨p.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2)⟩)))) :=
      congrArg (signNeg G p.1) <|
        (congrArg ((X.obj p.1).d (n - p.1)).fn ((hcast_dH _ _).trans (congrArg _ (castDeg_trans _ _ _)))).trans
        (dH_dV_comm X p.1 (n - p.1) _)
    have hc : signNeg G p.1 (((X.obj p.1).d (n - p.1)).fn
        (castDeg (show n + 1 - p.1 = n - p.1 + 1 by omega)
          (signNeg ((X.obj p.1).deg (n + 1 - p.1)) p.1
            (((X.obj p.1).d (n + 1 - p.1)).fn
              (castDeg (show n + 2 - p.1 = n + 1 - p.1 + 1 by omega)
                (x ⟨p.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt p.2)⟩)))))) = G.zero :=
      (congrArg (signNeg G p.1) ((congrArg ((X.obj p.1).d (n - p.1)).fn
        ((castDeg_signNeg _ _ _).trans (congrArg (signNeg _ _) (hcast_dV _ _)))).trans <|
        (abHom_signNeg ((X.obj p.1).d (n - p.1)) p.1 _).trans
        (congrArg (signNeg G p.1) ((X.obj p.1).d_sq (n - p.1) _)))).trans <|
        (signNeg_idem G p.1 _).trans rfl
    exact ((congrArg (signNeg G p.1) ((congrArg ((X.obj p.1).d (n - p.1)).fn (castDeg_add _ _ _)).trans
      (((X.obj p.1).d (n - p.1)).map_add _ _))).trans (signNeg_add G p.1 _ _)).trans
      ((congrArg₂ G.add hb hc).trans (G.add_zero _))
  exact (congrArg₂ G.add h1 h2).trans (G.add_left_neg _)

private def totComplex (X : SimplicialObj ChCat) : ChainComplex where
  deg := totDeg X
  d := totDiff X
  d_sq := totDiff_sq X

private def totRealizeAug (A : AugSimplicialObj ChCat) :
    ChainHom (totComplex A.toSimplicialObj) A.augObj where
  fn n := {
    fn := fun x => (A.aug.fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩)
    map_zero := (A.aug.fn n).map_zero
    map_add := fun a b => (A.aug.fn n).map_add _ _
  }
  comm n x := by
    have haug0 : (A.aug.fn n).fn ((dH A.toSimplicialObj 0 n).fn
        (castDeg (show n + 1 - (0 + 1) = n - 0 by omega) (x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))) =
        (A.augObj.deg n).zero := by
      let y := castDeg (show n + 1 - (0 + 1) = n - 0 by omega) (x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
      have h1 : (A.aug.fn n).fn ((dH A.toSimplicialObj 0 n).fn y) =
          (A.augObj.deg n).add ((A.aug.fn n).fn (((A.face 0 ⟨0, Nat.zero_lt_two⟩).fn n).fn y))
            ((A.augObj.deg n).neg ((A.aug.fn n).fn (((A.face 0 ⟨1, Nat.lt_succ_self 1⟩).fn n).fn y))) :=
        (abHom_abSum (A.aug.fn n) 2 (fun i => signNeg ((A.obj 0).deg n) i.1 (((A.face 0 i).fn n).fn y))).trans <|
          congrArg₂ (A.augObj.deg n).add ((A.augObj.deg n).zero_add _) (abHom_map_neg (A.aug.fn n) _)
      have haf := congrArg (fun h => (h.fn n).fn y) A.aug_face
      exact h1.trans <| (congrArg (fun a => (A.augObj.deg n).add a _) haf).trans (ab_add_right_neg _ _)
    exact (A.aug.comm n _).trans <|
      (((A.augObj.deg n).zero_add _).symm.trans <|
        (congrArg₂ (A.augObj.deg n).add haug0.symm rfl).trans
        ((A.aug.fn n).map_add _ _).symm)

private lemma tot_realize_extra_degen (A : AugSimplicialObj ChCat) (E : ExtraDegen A) :
    IsQuasiIso (totRealizeAug A) := by
  -- Section σ : A.augObj → Tot A
  let σ : ChainHom A.augObj (totComplex A.toSimplicialObj) := {
    fn := fun n => {
      fn := fun y p =>
        match p with
        | ⟨0, _⟩ => (E.s_neg1.fn n).fn y
        | ⟨_ + 1, _⟩ => ((A.obj _).deg _).zero
      map_zero := by
        funext p; cases p with | mk p hp => cases p with
        | zero => exact (E.s_neg1.fn n).map_zero
        | succ _ => rfl
      map_add := fun a b => by
        funext p; cases p with | mk p hp => cases p with
        | zero => exact (E.s_neg1.fn n).map_add a b
        | succ _ => exact (((A.obj _).deg _).zero_add _).symm
    }
    comm := fun n y => by
      funext p; cases p with | mk p hp => cases p with
      | zero =>
        exact (congrArg₂ ((A.obj 0).deg n).add
          ((congrArg (dH A.toSimplicialObj 0 n).fn (castDeg_zero _)).trans (dH A.toSimplicialObj 0 n).map_zero)
          (E.s_neg1.comm n y)).trans (((A.obj 0).deg n).zero_add _)
      | succ p =>
        exact (congrArg₂ ((A.obj (p + 1)).deg (n - (p + 1))).add
          ((congrArg (dH A.toSimplicialObj (p + 1) (n - (p + 1))).fn (castDeg_zero _)).trans
            (dH A.toSimplicialObj (p + 1) (n - (p + 1))).map_zero)
          ((congrArg (signNeg _ (p + 1)) ((congrArg ((A.obj (p + 1)).d (n - (p + 1))).fn (castDeg_zero _)).trans
            ((A.obj (p + 1)).d (n - (p + 1))).map_zero)).trans (signNeg_zero _ (p + 1)))).trans
          (((A.obj (p + 1)).deg (n - (p + 1))).zero_add _)
  }
  have hsec : ∀ (n : Nat) (y : (A.augObj.deg n).Carrier),
      ((totRealizeAug A).fn n).fn ((σ.fn n).fn y) = y := fun n y => by
    have := congrArg (fun h => (h.fn n).fn y) E.aug_s_neg1
    exact this
  -- Contracting homotopy h_n : Tot(A)_n → Tot(A)_{n+1}
  let h : (n : Nat) → (totDeg A.toSimplicialObj n).Carrier → (totDeg A.toSimplicialObj (n + 1)).Carrier :=
    fun n x p =>
      match p with
      | ⟨0, _⟩ => ((A.obj 0).deg (n + 1)).zero
      | ⟨p + 1, hp⟩ => castDeg (show n - p = n + 1 - (p + 1) by omega) (((E.s_extra p).fn (n - p)).fn (x ⟨p, Nat.lt_of_succ_lt_succ hp⟩))
  have hhomotopy : ∀ (n : Nat) (x : (totDeg A.toSimplicialObj n).Carrier),
      IsCycle (totComplex A.toSimplicialObj) n x →
      (totDiff A.toSimplicialObj n).fn (h n x) =
        (totDeg A.toSimplicialObj n).add x ((totDeg A.toSimplicialObj n).neg ((σ.fn n).fn (((totRealizeAug A).fn n).fn x))) := by
    intro n x hx
    funext p
    cases p with | mk p hp =>
    cases p with
    | zero =>
      have hv0 : signNeg ((A.obj 0).deg n) 0 (((A.obj 0).d n).fn
          (castDeg (show n + 1 - 0 = n - 0 + 1 by omega) ((A.obj 0).deg (n + 1)).zero)) = ((A.obj 0).deg n).zero :=
        (congrArg ((A.obj 0).d n).fn (castDeg_zero _)).trans ((A.obj 0).d n).map_zero
      have hcast0 : castDeg (show n + 1 - (0 + 1) = n - 0 by omega)
          (castDeg (show n - 0 = n + 1 - (0 + 1) by omega) (((E.s_extra 0).fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩))) =
          ((E.s_extra 0).fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩) := castDeg_trans _ _ _
      have hf0 := congrArg (fun m => (m.fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩)) (E.face0_s_extra 0)
      have hf1 := congrArg (fun m => (m.fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩)) E.face1_s_extra0
      have hh0 : (dH A.toSimplicialObj 0 n).fn
          (castDeg (show n + 1 - (0 + 1) = n - 0 by omega)
            (castDeg (show n - 0 = n + 1 - (0 + 1) by omega) (((E.s_extra 0).fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩)))) =
          ((A.obj 0).deg n).add (x ⟨0, Nat.zero_lt_succ n⟩)
            (((A.obj 0).deg n).neg ((E.s_neg1.fn n).fn ((A.aug.fn n).fn (x ⟨0, Nat.zero_lt_succ n⟩)))) :=
        (congrArg (dH A.toSimplicialObj 0 n).fn hcast0).trans <|
          (congrArg₂ ((A.obj 0).deg n).add (((A.obj 0).deg n).zero_add _) rfl).trans
          (congrArg₂ ((A.obj 0).deg n).add hf0 (congrArg ((A.obj 0).deg n).neg hf1))
      exact (congrArg₂ ((A.obj 0).deg n).add hh0 hv0).trans (((A.obj 0).deg n).add_zero _)
    | succ p =>
      cases n with
      | zero => omega
      | succ m =>
        have hxm : (totDiff A.toSimplicialObj m).fn x ⟨p, Nat.lt_of_succ_lt_succ hp⟩ = ((A.obj p).deg (m - p)).zero :=
          congrFun hx ⟨p, Nat.lt_of_succ_lt_succ hp⟩
        let G := (A.obj (p + 1)).deg (m + 1 - (p + 1))
        have hq : m + 1 - (p + 1) = m - p := by omega
        -- Prove in degree m - p then cast
        have hmain : (totDiff A.toSimplicialObj (m + 1)).fn (h (m + 1) x) ⟨p + 1, hp⟩ = x ⟨p + 1, hp⟩ := by
          have hdH_exp : ∀ (q : Nat) (hq' : m + 1 - (p + 1) = q) (y : ((A.obj (p + 1)).deg q).Carrier),
              (dH A.toSimplicialObj (p + 1) q).fn (((E.s_extra (p + 1)).fn q).fn y) =
              ((A.obj (p + 1)).deg q).add y
                (((A.obj (p + 1)).deg q).neg
                  (((E.s_extra p).fn q).fn ((dH A.toSimplicialObj p q).fn y))) := by
            intro q _ y
            dsimp only [dH]
            rw [abSum_succ_first _ (p + 2)]
            have hf0 := congrArg (fun f => (f.fn q).fn y) (E.face0_s_extra (p + 1))
            refine congrArg₂ ((A.obj (p + 1)).deg q).add hf0 ?_
            rw [abHom_abSum ((E.s_extra p).fn q), ← abSum_neg]
            apply abSum_congr; intro i
            exact (signNeg_succ _ i.1 _).trans <| congrArg ((A.obj (p + 1)).deg q).neg <|
              (congrArg (signNeg _ i.1) (congrArg (fun f => (f.fn q).fn y) (E.face_succ_s_extra p i))).trans
              (abHom_signNeg ((E.s_extra p).fn q) i.1 _).symm
          have hcast_h : castDeg (show m + 1 + 1 - (p + 1 + 1) = m + 1 - (p + 1) by omega)
              (castDeg (show m + 1 - (p + 1) = m + 1 + 1 - (p + 1 + 1) by omega)
                (((E.s_extra (p + 1)).fn (m + 1 - (p + 1))).fn (x ⟨p + 1, hp⟩))) =
              ((E.s_extra (p + 1)).fn (m + 1 - (p + 1))).fn (x ⟨p + 1, hp⟩) := castDeg_trans _ _ _
          have h1 := (congrArg (dH A.toSimplicialObj (p + 1) (m + 1 - (p + 1))).fn hcast_h).trans
            (hdH_exp (m + 1 - (p + 1)) rfl (x ⟨p + 1, hp⟩))
          have hcast_s : ∀ {q1 q2 : Nat} (heq : q1 = q2) (y : ((A.obj p).deg q1).Carrier),
              castDeg heq (((E.s_extra p).fn q1).fn y) = ((E.s_extra p).fn q2).fn (castDeg heq y) := by
            intro q1 q2 heq y; cases heq; rfl
          have h2 : signNeg G (p + 1) (((A.obj (p + 1)).d (m + 1 - (p + 1))).fn
              (castDeg (show m + 1 + 1 - (p + 1) = m + 1 - (p + 1) + 1 by omega)
                (castDeg (show m + 1 - p = m + 1 + 1 - (p + 1) by omega)
                  (((E.s_extra p).fn (m + 1 - p)).fn (x ⟨p, Nat.lt_of_succ_lt hp⟩))))) =
              G.neg (((E.s_extra p).fn (m + 1 - (p + 1))).fn
                (signNeg ((A.obj p).deg (m + 1 - (p + 1))) p
                  (((A.obj p).d (m + 1 - (p + 1))).fn
                    (castDeg (show m + 1 - p = m + 1 - (p + 1) + 1 by omega) (x ⟨p, Nat.lt_of_succ_lt hp⟩))))) :=
            (congrArg (signNeg G (p + 1)) ((congrArg ((A.obj (p + 1)).d (m + 1 - (p + 1))).fn
              ((castDeg_trans _ _ _).trans (hcast_s (show m + 1 - p = m + 1 - (p + 1) + 1 by omega) _))).trans
              ((E.s_extra p).comm (m + 1 - (p + 1)) _))).trans <|
              (signNeg_succ G p _).trans (congrArg G.neg (abHom_signNeg ((E.s_extra p).fn (m + 1 - (p + 1))) p _).symm)
          have hxm' : ((A.obj p).deg (m + 1 - (p + 1))).add
              ((dH A.toSimplicialObj p (m + 1 - (p + 1))).fn (x ⟨p + 1, hp⟩))
              (signNeg ((A.obj p).deg (m + 1 - (p + 1))) p
                (((A.obj p).d (m + 1 - (p + 1))).fn
                  (castDeg (show m + 1 - p = m + 1 - (p + 1) + 1 by omega) (x ⟨p, Nat.lt_of_succ_lt hp⟩)))) =
              ((A.obj p).deg (m + 1 - (p + 1))).zero := by
            have hcast_dH : ∀ {q1 q2 : Nat} (heq : q1 = q2) (y : ((A.obj (p + 1)).deg q1).Carrier),
                castDeg heq ((dH A.toSimplicialObj p q1).fn y) = (dH A.toSimplicialObj p q2).fn (castDeg heq y) := by
              intro q1 q2 heq y; cases heq; rfl
            have hcast_dV : ∀ {q1 q2 : Nat} (heq : q1 = q2) (y : ((A.obj p).deg (q1 + 1)).Carrier),
                castDeg heq (((A.obj p).d q1).fn y) = ((A.obj p).d q2).fn (castDeg (congrArg (· + 1) heq) y) := by
              intro q1 q2 heq y; cases heq; rfl
            have hc := (congrArg (castDeg hq.symm) hxm).trans (castDeg_zero hq.symm)
            have hexp : castDeg hq.symm ((totDiff A.toSimplicialObj m).fn x ⟨p, Nat.lt_of_succ_lt_succ hp⟩) =
                ((A.obj p).deg (m + 1 - (p + 1))).add
                  ((dH A.toSimplicialObj p (m + 1 - (p + 1))).fn (x ⟨p + 1, hp⟩))
                  (signNeg ((A.obj p).deg (m + 1 - (p + 1))) p
                    (((A.obj p).d (m + 1 - (p + 1))).fn
                      (castDeg (show m + 1 - p = m + 1 - (p + 1) + 1 by omega) (x ⟨p, Nat.lt_of_succ_lt hp⟩)))) :=
              (castDeg_add hq.symm _ _).trans <| congrArg₂ ((A.obj p).deg _).add
                ((hcast_dH hq.symm _).trans (congrArg _ (castDeg_trans _ _ _)))
                ((castDeg_signNeg hq.symm p _).trans (congrArg (signNeg _ p) ((hcast_dV hq.symm _).trans (congrArg _ (castDeg_trans _ _ _)))))
            exact hexp.symm.trans hc
          exact (congrArg₂ G.add h1 h2).trans <|
            (G.add_assoc _ _ _).trans <|
            (congrArg (G.add _) ((ab_neg_add G _ _).symm.trans <|
              (congrArg G.neg (((E.s_extra p).fn _).map_add _ _).symm).trans <|
              (congrArg G.neg ((congrArg ((E.s_extra p).fn _).fn hxm').trans ((E.s_extra p).fn _).map_zero)).trans
              (ab_neg_zero G))).trans (G.add_zero _)
        exact hmain.trans ((G.add_zero _).symm.trans (congrArg (G.add _) (ab_neg_zero G).symm))
  constructor
  · intro n y hy
    refine ⟨(σ.fn n).fn y, chainHom_isCycle σ n hy, ?_⟩
    rw [hsec n y, ab_sub_self]
    exact isBoundary_zero A.augObj n
  · intro n x hx hbx
    have hσbx := chainHom_isBoundary σ n hbx
    have hdiff : IsBoundary (totComplex A.toSimplicialObj) n
        ((totDeg A.toSimplicialObj n).add x
          ((totDeg A.toSimplicialObj n).neg ((σ.fn n).fn (((totRealizeAug A).fn n).fn x)))) :=
      ⟨h n x, hhomotopy n x hx⟩
    have hsum := isBoundary_add (totComplex A.toSimplicialObj) n hdiff hσbx
    exact (ab_sub_add_cancel (totDeg A.toSimplicialObj n) x _) ▸ hsum

private def singleTot (X : SimplicialObj ChCat) (n : Nat) (k : Fin (n + 1))
    (y : ((X.obj k.1).deg (n - k.1)).Carrier) : (totDeg X n).Carrier :=
  fun p =>
    if h : p = k then
      h.symm ▸ y
    else ((X.obj p.1).deg (n - p.1)).zero

private lemma isCycle_castDeg {A : ChainComplex} {q1 q2 : Nat} (h : q1 = q2)
    {x : (A.deg q1).Carrier} (hx : IsCycle A q1 x) : IsCycle A q2 (castDeg h x) := by
  cases h; exact hx

private lemma tot_realize_conn (n : Nat) (X : SimplicialObj ChCat)
    (hX : ∀ k : Nat, ChNConnected n (X.obj k)) :
    ChNConnected n (totComplex X) := by
  intro m hm x hx
  have hkill : ∀ (b : Nat), b ≤ m + 1 →
      ∀ (z : (totDeg X m).Carrier), IsCycle (totComplex X) m z →
      (∀ p : Fin (m + 1), b ≤ p.1 → z p = ((X.obj p.1).deg (m - p.1)).zero) →
      IsBoundary (totComplex X) m z := by
    intro b
    induction b with
    | zero =>
      intro _ z _ hz0
      have : z = (totDeg X m).zero := funext fun p => hz0 p (Nat.zero_le _)
      rw [this]; exact isBoundary_zero (totComplex X) m
    | succ b ih =>
      intro hb z hz hzb
      have hzb_cyc : IsCycle (X.obj b) (m - b) (z ⟨b, by omega⟩) := by
        by_cases hmb : m - b = 0
        · have h0 : IsCycle (X.obj b) 0 (castDeg hmb (z ⟨b, by omega⟩)) := trivial
          have h1 := isCycle_castDeg hmb.symm h0
          have hcc : castDeg hmb.symm (castDeg hmb (z ⟨b, by omega⟩)) = z ⟨b, by omega⟩ := castDeg_trans _ _ _
          rwa [hcc] at h1
        · cases m with
          | zero => omega
          | succ m' =>
            have hdz : (totDiff X m').fn z ⟨b, by omega⟩ = ((X.obj b).deg (m' - b)).zero :=
              congrFun hz ⟨b, by omega⟩
            have hz_succ : z ⟨b + 1, by omega⟩ = ((X.obj (b + 1)).deg (m' + 1 - (b + 1))).zero :=
              hzb ⟨b + 1, by omega⟩ (Nat.le_refl _)
            have hdH0 : (dH X b (m' - b)).fn (castDeg (show m' + 1 - (b + 1) = m' - b by omega) (z ⟨b + 1, by omega⟩)) =
                ((X.obj b).deg (m' - b)).zero :=
              (congrArg (dH X b (m' - b)).fn ((congrArg (castDeg _) hz_succ).trans (castDeg_zero _))).trans
                (dH X b (m' - b)).map_zero
            have hdz' : signNeg ((X.obj b).deg (m' - b)) b
                (((X.obj b).d (m' - b)).fn
                  (castDeg (show m' + 1 - b = m' - b + 1 by omega) (z ⟨b, by omega⟩))) =
                ((X.obj b).deg (m' - b)).zero :=
              (((X.obj b).deg (m' - b)).zero_add _).symm.trans <|
                (congrArg (fun a => ((X.obj b).deg (m' - b)).add a _) hdH0.symm).trans hdz
            have hdv0 : ((X.obj b).d (m' - b)).fn
                (castDeg (show m' + 1 - b = m' - b + 1 by omega) (z ⟨b, by omega⟩)) =
                ((X.obj b).deg (m' - b)).zero :=
              (signNeg_idem _ b _).symm.trans <| (congrArg (signNeg _ b) hdz').trans (signNeg_zero _ b)
            have h1 := isCycle_castDeg (show m' - b + 1 = m' + 1 - b by omega) hdv0
            have hcc : castDeg (show m' - b + 1 = m' + 1 - b by omega)
                (castDeg (show m' + 1 - b = m' - b + 1 by omega) (z ⟨b, by omega⟩)) =
                z ⟨b, by omega⟩ := castDeg_trans _ _ _
            rwa [hcc] at h1
      obtain ⟨y, hy⟩ := hX b (m - b) (by omega) (z ⟨b, by omega⟩) hzb_cyc
      let w : (totDeg X (m + 1)).Carrier :=
        singleTot X (m + 1) ⟨b, by omega⟩
          (castDeg (show m - b + 1 = m + 1 - b by omega) (signNeg ((X.obj b).deg (m - b + 1)) b y))
      let z' : (totDeg X m).Carrier :=
        (totDeg X m).add z ((totDeg X m).neg ((totDiff X m).fn w))
      have hz'_cyc : IsCycle (totComplex X) m z' :=
        isCycle_add (totComplex X) m hz (isCycle_neg (totComplex X) m (isCycle_of_isBoundary (totComplex X) m ⟨w, rfl⟩))
      have hz'_zero : ∀ p : Fin (m + 1), b ≤ p.1 → z' p = ((X.obj p.1).deg (m - p.1)).zero := by
        intro p hp
        rcases p with ⟨pv, hpv⟩
        dsimp only at hp ⊢
        by_cases hpb : pv = b
        · subst hpb
          have hne : (⟨pv + 1, Nat.succ_lt_succ hpv⟩ : Fin (m + 2)) ≠ ⟨pv, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have heq : (⟨pv, Nat.lt_succ_of_lt hpv⟩ : Fin (m + 2)) = ⟨pv, by omega⟩ := rfl
          have hw1 : w ⟨pv + 1, Nat.succ_lt_succ hpv⟩ = ((X.obj (pv + 1)).deg (m + 1 - (pv + 1))).zero := by
            dsimp only [w, singleTot]; simp only [hne, dite_false]
          have hw2 : w ⟨pv, Nat.lt_succ_of_lt hpv⟩ =
              castDeg (show m - pv + 1 = m + 1 - pv by omega) (signNeg ((X.obj pv).deg (m - pv + 1)) pv y) := by
            dsimp only [w, singleTot]; simp only [heq, dite_true]
          have hdw : (totDiff X m).fn w ⟨pv, hpv⟩ = z ⟨pv, hpv⟩ :=
            (congrArg₂ ((X.obj pv).deg (m - pv)).add
              ((congrArg (dH X pv (m - pv)).fn ((congrArg (castDeg _) hw1).trans (castDeg_zero _))).trans
                (dH X pv (m - pv)).map_zero)
              ((congrArg (signNeg _ pv) ((congrArg ((X.obj pv).d (m - pv)).fn
                ((congrArg (castDeg _) hw2).trans (castDeg_trans _ _ _))).trans
                (abHom_signNeg ((X.obj pv).d (m - pv)) pv y))).trans <|
                (signNeg_idem _ pv _).trans hy)).trans (((X.obj pv).deg (m - pv)).zero_add _)
          exact (congrArg (((X.obj pv).deg (m - pv)).add (z ⟨pv, hpv⟩)) (congrArg ((X.obj pv).deg (m - pv)).neg hdw)).trans
            (ab_add_right_neg _ _)
        · have hne1 : (⟨pv + 1, Nat.succ_lt_succ hpv⟩ : Fin (m + 2)) ≠ ⟨b, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨pv, Nat.lt_succ_of_lt hpv⟩ : Fin (m + 2)) ≠ ⟨b, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; exact hpb this
          have hw1 : w ⟨pv + 1, Nat.succ_lt_succ hpv⟩ = ((X.obj (pv + 1)).deg (m + 1 - (pv + 1))).zero := by
            dsimp only [w, singleTot]; simp only [hne1, dite_false]
          have hw2 : w ⟨pv, Nat.lt_succ_of_lt hpv⟩ = ((X.obj pv).deg (m + 1 - pv)).zero := by
            dsimp only [w, singleTot]; simp only [hne2, dite_false]
          have hdw : (totDiff X m).fn w ⟨pv, hpv⟩ = ((X.obj pv).deg (m - pv)).zero :=
            (congrArg₂ ((X.obj pv).deg (m - pv)).add
              ((congrArg (dH X pv (m - pv)).fn ((congrArg (castDeg _) hw1).trans (castDeg_zero _))).trans
                (dH X pv (m - pv)).map_zero)
              ((congrArg (signNeg _ pv) ((congrArg ((X.obj pv).d (m - pv)).fn
                ((congrArg (castDeg _) hw2).trans (castDeg_zero _))).trans
                ((X.obj pv).d (m - pv)).map_zero)).trans (signNeg_zero _ pv))).trans
              (((X.obj pv).deg (m - pv)).zero_add _)
          exact (congrArg₂ ((X.obj pv).deg (m - pv)).add (hzb ⟨pv, hpv⟩ (by dsimp only; omega))
            ((congrArg ((X.obj pv).deg (m - pv)).neg hdw).trans (ab_neg_zero _))).trans
            (((X.obj pv).deg (m - pv)).zero_add _)
      have hbz' := ih (by omega) z' hz'_cyc hz'_zero
      have hsum := isBoundary_add (totComplex X) m hbz' ⟨w, rfl⟩
      exact (ab_sub_add_cancel (totDeg X m) z _) ▸ hsum
  exact hkill (m + 1) (Nat.le_refl _) x hx (fun p hp => absurd hp (by omega))

private def loopToOrig (A : ChainComplex) : (q : Nat) → AbHom ((chLoopObj A).deg q) (A.deg (q + 1))
  | 0 => ⟨fun x => x.1, rfl, fun _ _ => rfl⟩
  | _ + 1 => ⟨fun x => x, rfl, fun _ _ => rfl⟩

private lemma loopToOrig_inj (A : ChainComplex) (q : Nat) {a b : ((chLoopObj A).deg q).Carrier}
    (h : (loopToOrig A q).fn a = (loopToOrig A q).fn b) : a = b := by
  cases q with
  | zero => exact Subtype.ext h
  | succ _ => exact h

private lemma loopToOrig_d (A : ChainComplex) (q : Nat) (x : ((chLoopObj A).deg (q + 1)).Carrier) :
    (A.d (q + 1)).fn ((loopToOrig A (q + 1)).fn x) = (loopToOrig A q).fn (((chLoopObj A).d q).fn x) := by
  cases q <;> rfl

private lemma loopToOrig_map {A B : ChainComplex} (f : ChainHom A B) (q : Nat)
    (x : ((chLoopObj A).deg q).Carrier) :
    (f.fn (q + 1)).fn ((loopToOrig A q).fn x) = (loopToOrig B q).fn (((chLoop.map f).fn q).fn x) := by
  cases q <;> rfl

private lemma loopToOrig_dH (X : SimplicialObj ChCat) (p q : Nat)
    (x : ((chLoopObj (X.obj (p + 1))).deg q).Carrier) :
    (dH X p (q + 1)).fn ((loopToOrig (X.obj (p + 1)) q).fn x) =
    (loopToOrig (X.obj p) q).fn ((dH (mapSimplicial chLoop X) p q).fn x) :=
  (abSum_congr ((X.obj p).deg (q + 1)) (fun i =>
    (congrArg (signNeg _ i.1) (loopToOrig_map (X.face p i) q x)).trans
      (abHom_signNeg (loopToOrig (X.obj p) q) i.1 _).symm)).trans
    (abHom_abSum (loopToOrig (X.obj p) q) (p + 2) _).symm

private def totLoopIncl (X : SimplicialObj ChCat) :
    ChainHom (totComplex (mapSimplicial chLoop X)) (chLoopObj (totComplex X)) where
  fn
    | 0 => {
        fn := fun x =>
          ⟨fun p =>
            match p with
            | ⟨0, _⟩ => (x ⟨0, Nat.zero_lt_one⟩).1
            | ⟨1, _⟩ => ((X.obj 1).deg 0).zero,
           by
            funext p; cases p with | mk p hp =>
            have : p = 0 := by omega
            subst this
            exact (congrArg₂ ((X.obj 0).deg 0).add
              ((congrArg (dH X 0 0).fn (castDeg_zero _)).trans (dH X 0 0).map_zero)
              (x ⟨0, Nat.zero_lt_one⟩).2).trans (((X.obj 0).deg 0).zero_add _)⟩
        map_zero := Subtype.ext (funext fun p => by
          rcases p with ⟨p, hp⟩
          cases p with
          | zero => rfl
          | succ p =>
            have : p = 0 := by omega
            subst this; rfl)
        map_add := fun a b => Subtype.ext (funext fun p => by
          cases p with | mk p hp => cases p with
          | zero => rfl
          | succ p =>
            have : p = 0 := by omega
            subst this
            exact (((X.obj 1).deg 0).zero_add _).symm)
      }
    | n + 1 => {
        fn := fun x p =>
          if h : p.1 < n + 2 then
            castDeg (show n + 1 - p.1 + 1 = n + 2 - p.1 by omega)
              ((loopToOrig (X.obj p.1) (n + 1 - p.1)).fn (x ⟨p.1, h⟩))
          else ((X.obj p.1).deg (n + 2 - p.1)).zero
        map_zero := by
          funext p
          dsimp only [totComplex, totDeg, piAbGroup, chLoopObj]
          split
          · exact (congrArg (castDeg _) (loopToOrig (X.obj p.1) (n + 1 - p.1)).map_zero).trans (castDeg_zero _)
          · rfl
        map_add := fun a b => by
          funext p
          dsimp only [totComplex, totDeg, piAbGroup, chLoopObj]
          split
          · exact (congrArg (castDeg _) ((loopToOrig (X.obj p.1) (n + 1 - p.1)).map_add _ _)).trans (castDeg_add _ _ _)
          · exact (((X.obj p.1).deg _).zero_add _).symm
      }
  comm n x := by
    cases n with
    | zero =>
      apply Subtype.ext
      funext p
      cases p with | mk p hp =>
      cases p with
      | zero =>
        dsimp only [totComplex, totDiff, totDeg, piAbGroup, chLoopObj, mapSimplicial, chLoop]
        have h1 : (1 : Nat) < 2 := by omega
        have h0 : (0 : Nat) < 2 := by omega
        simp only [h1, h0, dite_true]
        have hdH0 := loopToOrig_dH X 0 0 (x ⟨1, by omega⟩)
        exact congrArg (fun a => ((X.obj 0).deg 1).add a _) hdH0
      | succ p =>
        have : p = 0 := by omega
        subst this
        dsimp only [totComplex, totDiff, totDeg, piAbGroup, chLoopObj, mapSimplicial, chLoop]
        have h1 : ¬ ((2 : Nat) < 2) := by omega
        have h2 : (1 : Nat) < 2 := by omega
        simp only [h1, h2, dite_false, dite_true]
        exact (congrArg₂ ((X.obj 1).deg 0).add
          ((congrArg (dH X 1 0).fn (castDeg_zero _)).trans (dH X 1 0).map_zero)
          ((congrArg (signNeg _ 1) (x ⟨1, by omega⟩).2).trans (signNeg_zero _ 1))).trans
          (((X.obj 1).deg 0).zero_add _)
    | succ n =>
      funext p
      dsimp only [totComplex, totDiff, totDeg, piAbGroup, chLoopObj, mapSimplicial, chLoop]
      by_cases hp : p.1 < n + 2
      · have h2 : p.1 < n + 3 := by omega
        have h3 : p.1 + 1 < n + 3 := by omega
        simp only [hp, h2, h3, dite_true]
        have hcast_dH : ∀ {q1 q2 : Nat} (heq : q1 = q2) (y : ((X.obj (p.1 + 1)).deg q1).Carrier),
            (dH X p.1 q2).fn (castDeg heq y) = castDeg heq ((dH X p.1 q1).fn y) := by
          intro q1 q2 heq y; cases heq; rfl
        have hcast_dV : ∀ {q1 q2 : Nat} (heq : q1 = q2) (y : ((X.obj p.1).deg (q1 + 1)).Carrier),
            ((X.obj p.1).d q2).fn (castDeg (congrArg (· + 1) heq) y) = castDeg heq (((X.obj p.1).d q1).fn y) := by
          intro q1 q2 heq y; cases heq; rfl
        have hleft : (dH X p.1 (n + 2 - p.1)).fn
            (castDeg (show n + 3 - (p.1 + 1) = n + 2 - p.1 by omega)
              (castDeg (show n + 2 - (p.1 + 1) + 1 = n + 3 - (p.1 + 1) by omega)
                ((loopToOrig (X.obj (p.1 + 1)) (n + 2 - (p.1 + 1))).fn (x ⟨p.1 + 1, h3⟩)))) =
            castDeg (show n + 1 - p.1 + 1 = n + 2 - p.1 by omega)
              ((loopToOrig (X.obj p.1) (n + 1 - p.1)).fn
                ((dH (mapSimplicial chLoop X) p.1 (n + 1 - p.1)).fn
                  (castDeg (show n + 2 - (p.1 + 1) = n + 1 - p.1 by omega) (x ⟨p.1 + 1, h3⟩)))) := by
          have hl : ∀ (q1 q2 : Nat) (hq : q1 = q2) (y : ((chLoopObj (X.obj (p.1 + 1))).deg q1).Carrier),
              (loopToOrig (X.obj (p.1 + 1)) q2).fn (castDeg hq y) =
              castDeg (congrArg (· + 1) hq) ((loopToOrig (X.obj (p.1 + 1)) q1).fn y) := by
            intro q1 q2 hq y; cases hq; rfl
          exact (congrArg (dH X p.1 (n + 2 - p.1)).fn (castDeg_trans _ _ _)).trans <|
            (hcast_dH _ _).trans <|
            (congrArg (castDeg _) (loopToOrig_dH X p.1 (n + 2 - (p.1 + 1)) (x ⟨p.1 + 1, h3⟩))).trans <|
            (by have hq : n + 2 - (p.1 + 1) = n + 1 - p.1 := by omega
                have h1 : ∀ {q1 q2 : Nat} (heq : q1 = q2) (hq1 : q1 + 1 = n + 2 - p.1) (hq2 : q2 + 1 = n + 2 - p.1)
                    (y : ((chLoopObj (X.obj (p.1 + 1))).deg q1).Carrier),
                    castDeg hq1 ((loopToOrig (X.obj p.1) q1).fn ((dH (mapSimplicial chLoop X) p.1 q1).fn y)) =
                    castDeg hq2 ((loopToOrig (X.obj p.1) q2).fn ((dH (mapSimplicial chLoop X) p.1 q2).fn (castDeg heq y))) := by
                  intro q1 q2 heq hq1 hq2 y; cases heq; rfl
                exact h1 hq (by omega) (by omega) (x ⟨p.1 + 1, h3⟩))
        have hright : signNeg ((X.obj p.1).deg (n + 2 - p.1)) p.1
            (((X.obj p.1).d (n + 2 - p.1)).fn
              (castDeg (show n + 3 - p.1 = n + 2 - p.1 + 1 by omega)
                (castDeg (show n + 2 - p.1 + 1 = n + 3 - p.1 by omega)
                  ((loopToOrig (X.obj p.1) (n + 2 - p.1)).fn (x ⟨p.1, h2⟩))))) =
            castDeg (show n + 1 - p.1 + 1 = n + 2 - p.1 by omega)
              ((loopToOrig (X.obj p.1) (n + 1 - p.1)).fn
                (signNeg ((chLoopObj (X.obj p.1)).deg (n + 1 - p.1)) p.1
                  (((chLoopObj (X.obj p.1)).d (n + 1 - p.1)).fn
                    (castDeg (show n + 2 - p.1 = n + 1 - p.1 + 1 by omega) (x ⟨p.1, h2⟩))))) := by
          have hr : ∀ {q1 q2 : Nat} (heq : q1 = q2 + 1) (hq1 : q1 + 1 = n + 2 - p.1 + 1) (hq2 : q2 + 1 = n + 2 - p.1)
              (y : ((chLoopObj (X.obj p.1)).deg q1).Carrier),
              ((X.obj p.1).d (n + 2 - p.1)).fn (castDeg hq1 ((loopToOrig (X.obj p.1) q1).fn y)) =
              castDeg hq2 ((loopToOrig (X.obj p.1) q2).fn (((chLoopObj (X.obj p.1)).d q2).fn (castDeg heq y))) := by
            intro q1 q2 heq hq1 hq2 y; cases heq
            exact (hcast_dV hq2 _).trans (congrArg (castDeg hq2) (loopToOrig_d (X.obj p.1) q2 y))
          exact (congrArg (signNeg _ p.1) ((congrArg ((X.obj p.1).d (n + 2 - p.1)).fn (castDeg_trans _ _ _)).trans
            (hr (show n + 2 - p.1 = n + 1 - p.1 + 1 by omega) (by omega) (by omega) (x ⟨p.1, h2⟩)))).trans <|
            (castDeg_signNeg _ p.1 _).symm.trans (congrArg (castDeg _) (abHom_signNeg (loopToOrig (X.obj p.1) (n + 1 - p.1)) p.1 _).symm)
        exact (congrArg₂ ((X.obj p.1).deg (n + 2 - p.1)).add hleft hright).trans <|
          (castDeg_add _ _ _).symm.trans (congrArg (castDeg _) ((loopToOrig (X.obj p.1) (n + 1 - p.1)).map_add _ _).symm)
      · have hpeq : p.1 = n + 2 := by omega
        have h1 : ¬ (p.1 + 1 < n + 3) := by omega
        have h2 : p.1 < n + 3 := by omega
        simp only [hp, h1, h2, dite_false, dite_true]
        rcases p with ⟨pv, hpv⟩
        dsimp only at hpeq ⊢
        subst hpeq
        have hv0 : ((X.obj (n + 2)).d (n + 2 - (n + 2))).fn
            (castDeg (show n + 3 - (n + 2) = n + 2 - (n + 2) + 1 by omega)
              (castDeg (show n + 2 - (n + 2) + 1 = n + 3 - (n + 2) by omega)
                ((loopToOrig (X.obj (n + 2)) (n + 2 - (n + 2))).fn (x ⟨n + 2, by omega⟩)))) =
            ((X.obj (n + 2)).deg (n + 2 - (n + 2))).zero := by
          have hq : n + 2 - (n + 2) = 0 := by omega
          have haux : ∀ (q : Nat) (hq : q = 0) (y : ((chLoopObj (X.obj (n + 2))).deg q).Carrier),
              ((X.obj (n + 2)).d q).fn (castDeg (show n + 3 - (n + 2) = q + 1 by omega)
                (castDeg (show q + 1 = n + 3 - (n + 2) by omega) ((loopToOrig (X.obj (n + 2)) q).fn y))) =
              ((X.obj (n + 2)).deg q).zero := by
            intro q hq y; subst hq
            exact (congrArg ((X.obj (n + 2)).d 0).fn (castDeg_trans _ _ _)).trans y.2
          exact haux (n + 2 - (n + 2)) hq (x ⟨n + 2, by omega⟩)
        exact (congrArg₂ ((X.obj (n + 2)).deg (n + 2 - (n + 2))).add
          ((congrArg (dH X (n + 2) _).fn (castDeg_zero _)).trans (dH X (n + 2) _).map_zero)
          ((congrArg (signNeg _ (n + 2)) hv0).trans (signNeg_zero _ (n + 2)))).trans
          (((X.obj (n + 2)).deg _).zero_add _)

private lemma totLoopIncl_inj (X : SimplicialObj ChCat) (n : Nat)
    {x1 x2 : (totDeg (mapSimplicial chLoop X) n).Carrier}
    (h : ((totLoopIncl X).fn n).fn x1 = ((totLoopIncl X).fn n).fn x2) : x1 = x2 := by
  funext p
  cases n with
  | zero =>
    have hp0 : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp0
    exact Subtype.ext (congrFun (congrArg Subtype.val h) ⟨0, by omega⟩)
  | succ m =>
    have h0p := congrFun h ⟨p.1, Nat.lt_succ_of_lt p.2⟩
    dsimp only [totLoopIncl] at h0p
    simp only [p.2, dite_true] at h0p
    have h1 := (castDeg_trans _ _ _).symm.trans <|
      (congrArg (castDeg (show m + 2 - p.1 = m + 1 - p.1 + 1 by omega)) h0p).trans (castDeg_trans _ _ _)
    exact loopToOrig_inj (X.obj p.1) (m + 1 - p.1) h1

private lemma totLoopIncl_isQuasiIso (X : SimplicialObj ChCat)
    (hX : ∀ k : Nat, ChNConnected 0 (X.obj k)) :
    IsQuasiIso (totLoopIncl X) := by
  -- Helper 1: kill the top p = k component of z : totDeg X k using ChNConnected 0 (X.obj k)
  have hkill_top : ∀ (k : Nat) (z : (totDeg X k).Carrier),
      ∃ w : (totDeg X (k + 1)).Carrier,
        ((totDeg X k).add z ((totDeg X k).neg ((totDiff X k).fn w))) ⟨k, Nat.lt_succ_self k⟩ =
          ((X.obj k).deg (k - k)).zero := by
    intro k z
    obtain ⟨u, hu⟩ := hX k 0 (Nat.le_refl 0) (castDeg (show k - k = 0 by omega) (z ⟨k, Nat.lt_succ_self k⟩)) trivial
    let w : (totDeg X (k + 1)).Carrier :=
      singleTot X (k + 1) ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
        (castDeg (show 1 = k + 1 - k by omega) (signNeg ((X.obj k).deg 1) k u))
    refine ⟨w, ?_⟩
    have hne : (⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_self k)⟩ : Fin (k + 2)) ≠ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hw1 : w ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_self k)⟩ = ((X.obj (k + 1)).deg (k + 1 - (k + 1))).zero := by
      dsimp only [w, singleTot]; simp only [hne, dite_false]
    have hw2 : w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ =
        castDeg (show 1 = k + 1 - k by omega) (signNeg ((X.obj k).deg 1) k u) := by
      dsimp only [w, singleTot]; exact dif_pos rfl
    have hcast_dV : ∀ {q1 q2 : Nat} (hq : q1 = q2) (y : ((X.obj k).deg (q1 + 1)).Carrier),
        castDeg hq (((X.obj k).d q1).fn y) = ((X.obj k).d q2).fn (castDeg (congrArg (· + 1) hq) y) := by
      intro q1 q2 hq y; cases hq; rfl
    have hdw : (totDiff X k).fn w ⟨k, Nat.lt_succ_self k⟩ = z ⟨k, Nat.lt_succ_self k⟩ :=
      (congrArg₂ ((X.obj k).deg (k - k)).add
        ((congrArg (dH X k (k - k)).fn ((congrArg (castDeg _) hw1).trans (castDeg_zero _))).trans (dH X k (k - k)).map_zero)
        ((congrArg (signNeg _ k) ((congrArg ((X.obj k).d (k - k)).fn ((congrArg (castDeg _) hw2).trans (castDeg_trans _ _ _))).trans <|
          (hcast_dV (show 0 = k - k by omega) _).symm.trans <|
          congrArg (castDeg (show 0 = k - k by omega)) ((abHom_signNeg ((X.obj k).d 0) k u).trans (congrArg (signNeg _ k) hu)))).trans <|
          (congrArg (signNeg _ k) (castDeg_signNeg _ k _)).trans <|
          (signNeg_idem _ k _).trans (castDeg_trans _ _ _))).trans (((X.obj k).deg (k - k)).zero_add _)
    exact (congrArg (((X.obj k).deg (k - k)).add _) (congrArg ((X.obj k).deg (k - k)).neg hdw)).trans (ab_add_right_neg _ _)
  -- Helper 2: lift z : totDeg X (n + 1) with z_{n+1} = 0 and dV z_n = 0 to totDeg (loop X) n
  have hlift : ∀ (n : Nat) (z : (totDeg X (n + 1)).Carrier),
      z ⟨n + 1, Nat.lt_succ_self _⟩ = ((X.obj (n + 1)).deg (n + 1 - (n + 1))).zero →
      ((X.obj n).d 0).fn (castDeg (show n + 1 - n = 1 by omega) (z ⟨n, by omega⟩)) = ((X.obj n).deg 0).zero →
      ∃ x : (totDeg (mapSimplicial chLoop X) n).Carrier,
        ∀ p : Fin (n + 2),
          (if h : p.1 < n + 1 then
            castDeg (show n - p.1 + 1 = n + 1 - p.1 by omega)
              ((loopToOrig (X.obj p.1) (n - p.1)).fn (x ⟨p.1, h⟩))
          else ((X.obj p.1).deg (n + 1 - p.1)).zero) = z p := by
    intro n z hz1 hz2
    refine ⟨fun p => ?_, ?_⟩
    · by_cases h : n - p.1 = 0
      · exact castDeg h.symm (⟨castDeg (show n + 1 - p.1 = 1 by omega) (z ⟨p.1, Nat.lt_succ_of_lt p.2⟩),
          by have hp : p.1 = n := by omega
             cases p with | mk pv hpv => dsimp only at hp ⊢; subst hp; exact hz2⟩ : ((chLoopObj (X.obj p.1)).deg 0).Carrier)
      · exact castDeg (A := chLoopObj (X.obj p.1)) (show (n - p.1 - 1) + 1 = n - p.1 by omega)
          (castDeg (A := X.obj p.1) (show n + 1 - p.1 = (n - p.1 - 1) + 2 by omega) (z ⟨p.1, Nat.lt_succ_of_lt p.2⟩))
    · intro p
      by_cases hp : p.1 < n + 1
      · simp only [hp, dite_true]
        by_cases h2 : n - p.1 = 0
        · have haux : ∀ (q : Nat) (hq : q = 0) (hq1 : q + 1 = n + 1 - p.1) (y : ((chLoopObj (X.obj p.1)).deg 0).Carrier),
              castDeg hq1 ((loopToOrig (X.obj p.1) q).fn (castDeg hq.symm y)) =
              castDeg (show 1 = n + 1 - p.1 by omega) y.1 := by
            intro q hq hq1 y; subst hq; rfl
          exact (congrArg (castDeg _) (congrArg (loopToOrig (X.obj p.1) (n - p.1)).fn (dif_pos h2))).trans <|
            (haux (n - p.1) h2 (by omega) _).trans (castDeg_trans _ _ _)
        · have haux : ∀ (q1 q2 : Nat) (hq : q1 + 1 = q2) (hq1 : q2 + 1 = n + 1 - p.1) (hq2 : q1 + 2 = n + 1 - p.1)
              (y : ((X.obj p.1).deg (q1 + 2)).Carrier),
              castDeg hq1 ((loopToOrig (X.obj p.1) q2).fn (castDeg hq (y : ((chLoopObj (X.obj p.1)).deg (q1 + 1)).Carrier))) =
              castDeg hq2 y := by
            intro q1 q2 hq hq1 hq2 y; subst hq; rfl
          exact (congrArg (castDeg _) (congrArg (loopToOrig (X.obj p.1) (n - p.1)).fn (dif_neg h2))).trans <|
            (haux (n - p.1 - 1) (n - p.1) (by omega) (by omega) (by omega) _).trans (castDeg_trans _ _ _)
      · simp only [hp, dite_false]
        have : p.1 = n + 1 := by omega
        have hp_eq : p = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext this
        subst hp_eq
        exact hz1.symm
  -- Helper 3: if d_tot z = 0 and z_{n+1} = 0 then dV z_n = 0
  have hdV_zero : ∀ (n : Nat) (z : (totDeg X (n + 1)).Carrier),
      (totDiff X n).fn z = (totDeg X n).zero →
      z ⟨n + 1, Nat.lt_succ_self _⟩ = ((X.obj (n + 1)).deg (n + 1 - (n + 1))).zero →
      ((X.obj n).d 0).fn (castDeg (show n + 1 - n = 1 by omega) (z ⟨n, by omega⟩)) = ((X.obj n).deg 0).zero := by
    intro n z hdz hz1
    have h0 := congrFun hdz ⟨n, Nat.lt_succ_self n⟩
    have hdH0 : (dH X n (n - n)).fn (castDeg (show n + 1 - (n + 1) = n - n by omega) (z ⟨n + 1, Nat.lt_succ_self _⟩)) =
        ((X.obj n).deg (n - n)).zero :=
      (congrArg (dH X n (n - n)).fn ((congrArg (castDeg _) hz1).trans (castDeg_zero _))).trans (dH X n (n - n)).map_zero
    have hs0 : signNeg ((X.obj n).deg (n - n)) n
        (((X.obj n).d (n - n)).fn (castDeg (show n + 1 - n = n - n + 1 by omega) (z ⟨n, by omega⟩))) =
        ((X.obj n).deg (n - n)).zero :=
      (((X.obj n).deg (n - n)).zero_add _).symm.trans <|
        (congrArg (fun a => ((X.obj n).deg (n - n)).add a _) hdH0.symm).trans h0
    have hd0 : ((X.obj n).d (n - n)).fn (castDeg (show n + 1 - n = n - n + 1 by omega) (z ⟨n, by omega⟩)) =
        ((X.obj n).deg (n - n)).zero :=
      (signNeg_idem _ n _).symm.trans <| (congrArg (signNeg _ n) hs0).trans (signNeg_zero _ n)
    have hcast_dV : ∀ {q1 q2 : Nat} (hq : q1 = q2) (y : ((X.obj n).deg (q1 + 1)).Carrier),
        castDeg hq (((X.obj n).d q1).fn y) = ((X.obj n).d q2).fn (castDeg (congrArg (· + 1) hq) y) := by
      intro q1 q2 hq y; cases hq; rfl
    exact (congrArg ((X.obj n).d 0).fn (castDeg_trans (show n + 1 - n = n - n + 1 by omega) (show n - n + 1 = 1 by omega) _).symm).trans <|
      (hcast_dV (show n - n = 0 by omega) _).symm.trans <|
      (congrArg (castDeg (show n - n = 0 by omega)) hd0).trans (castDeg_zero _)
  constructor
  · intro n y hy
    cases n with
    | zero =>
      obtain ⟨w, hw1⟩ := hkill_top 1 y.1
      let y' := (totDeg X 1).add y.1 ((totDeg X 1).neg ((totDiff X 1).fn w))
      have hdy' : (totDiff X 0).fn y' = (totDeg X 0).zero :=
        ((totDiff X 0).map_add _ _).trans <|
          (congrArg₂ (totDeg X 0).add y.2 ((abHom_map_neg (totDiff X 0) _).trans
            ((congrArg (totDeg X 0).neg (totDiff_sq X 0 w)).trans (ab_neg_zero _)))).trans ((totDeg X 0).zero_add _)
      have hy'0 := hdV_zero 0 y' hdy' hw1
      refine ⟨fun p => match p with | ⟨0, _⟩ => ⟨y' ⟨0, by omega⟩, hy'0⟩, trivial, w, Subtype.ext (funext fun p => ?_)⟩
      rcases p with ⟨pv, hpv⟩
      cases pv with
      | zero =>
        exact ((ab_neg_neg ((X.obj 0).deg 1) _).symm.trans (((X.obj 0).deg 1).zero_add _).symm).trans <|
          (congrArg (fun a => ((X.obj 0).deg 1).add a _) (ab_add_right_neg ((X.obj 0).deg 1) _).symm).trans <|
          (((X.obj 0).deg 1).add_assoc _ _ _).trans <|
          congrArg (((X.obj 0).deg 1).add _) (ab_neg_add ((X.obj 0).deg 1) _ _).symm
      | succ pv =>
        have : pv = 0 := by omega
        subst this
        have hdw1 : (totDiff X 1).fn w ⟨1, by omega⟩ = y.1 ⟨1, by omega⟩ :=
          (((X.obj 1).deg 0).add_zero _).symm.trans <|
            (congrArg (((X.obj 1).deg 0).add _) hw1.symm).trans <|
            (((X.obj 1).deg 0).add_comm _ _).trans <|
            (((X.obj 1).deg 0).add_assoc _ _ _).trans <|
            (congrArg (((X.obj 1).deg 0).add _) (((X.obj 1).deg 0).add_left_neg _)).trans (((X.obj 1).deg 0).add_zero _)
        exact hdw1.trans ((((X.obj 1).deg 0).add_zero _).symm.trans (congrArg (((X.obj 1).deg 0).add _) (ab_neg_zero _).symm))
    | succ n =>
      obtain ⟨w, hw1⟩ := hkill_top (n + 2) y
      let y' := (totDeg X (n + 2)).add y ((totDeg X (n + 2)).neg ((totDiff X (n + 2)).fn w))
      have hdy' : (totDiff X (n + 1)).fn y' = (totDeg X (n + 1)).zero :=
        ((totDiff X (n + 1)).map_add _ _).trans <|
          (congrArg₂ (totDeg X (n + 1)).add (by cases n with | zero => exact congrArg Subtype.val hy | succ _ => exact hy)
            ((abHom_map_neg (totDiff X (n + 1)) _).trans
              ((congrArg (totDeg X (n + 1)).neg (totDiff_sq X (n + 1) w)).trans (ab_neg_zero _)))).trans
          ((totDeg X (n + 1)).zero_add _)
      have hy'2 := hdV_zero (n + 1) y' hdy' hw1
      obtain ⟨x, hx⟩ := hlift (n + 1) y' hw1 hy'2
      have hιx : ((totLoopIncl X).fn (n + 1)).fn x = y' := funext hx
      have hx_cyc : IsCycle (totComplex (mapSimplicial chLoop X)) (n + 1) x := by
        apply totLoopIncl_inj X n
        have hcomm := (totLoopIncl X).comm n x
        rw [hιx] at hcomm
        have h0 : ((totLoopIncl X).fn n).fn ((totDiff (mapSimplicial chLoop X) n).fn x) =
            ((chLoopObj (totComplex X)).deg n).zero :=
          hcomm.symm.trans (by cases n with | zero => exact Subtype.ext hdy' | succ _ => exact hdy')
        exact h0.trans ((totLoopIncl X).fn n).map_zero.symm
      refine ⟨x, hx_cyc, w, ?_⟩
      change (totDiff X (n + 2)).fn w = (totDeg X (n + 2)).add y ((totDeg X (n + 2)).neg (((totLoopIncl X).fn (n + 1)).fn x))
      rw [hιx]
      funext p
      exact ((ab_neg_neg _ _).symm.trans (((X.obj p.1).deg _).zero_add _).symm).trans <|
        (congrArg (fun a => ((X.obj p.1).deg _).add a _) (ab_add_right_neg _ _).symm).trans <|
        (((X.obj p.1).deg _).add_assoc _ _ _).trans <|
        congrArg (((X.obj p.1).deg _).add _) (ab_neg_add _ _ _).symm
  · intro n x _ hbx
    rcases hbx with ⟨w, hw⟩
    obtain ⟨v, hv1⟩ := hkill_top (n + 2) w
    let w' := (totDeg X (n + 2)).add w ((totDeg X (n + 2)).neg ((totDiff X (n + 2)).fn v))
    have hdw' : (totDiff X (n + 1)).fn w' = (totDiff X (n + 1)).fn w :=
      ((totDiff X (n + 1)).map_add _ _).trans <|
        (congrArg ((totDeg X (n + 1)).add _) ((abHom_map_neg (totDiff X (n + 1)) _).trans
          ((congrArg (totDeg X (n + 1)).neg (totDiff_sq X (n + 1) v)).trans (ab_neg_zero _)))).trans
        ((totDeg X (n + 1)).add_zero _)
    have hw'2 : ((X.obj (n + 1)).d 0).fn (castDeg (show n + 2 - (n + 1) = 1 by omega) (w' ⟨n + 1, by omega⟩)) =
        ((X.obj (n + 1)).deg 0).zero := by
      have h0 : (totDiff X (n + 1)).fn w' ⟨n + 1, Nat.lt_succ_self _⟩ = ((X.obj (n + 1)).deg (n + 1 - (n + 1))).zero := by
        rw [hdw']
        cases n with
        | zero => exact congrFun (congrArg Subtype.val hw) ⟨1, by omega⟩
        | succ m =>
          have := congrFun hw ⟨m + 2, by omega⟩
          dsimp only [totLoopIncl] at this
          have hne : ¬ (m + 2 < m + 2) := by omega
          simp only [hne, dite_false] at this
          exact this
      have hdH0 : (dH X (n + 1) (n + 1 - (n + 1))).fn
          (castDeg (show n + 2 - (n + 2) = n + 1 - (n + 1) by omega) (w' ⟨n + 2, Nat.lt_succ_self _⟩)) =
          ((X.obj (n + 1)).deg (n + 1 - (n + 1))).zero :=
        (congrArg (dH X (n + 1) _).fn ((congrArg (castDeg _) hv1).trans (castDeg_zero _))).trans (dH X (n + 1) _).map_zero
      have hs0 : signNeg ((X.obj (n + 1)).deg (n + 1 - (n + 1))) (n + 1)
          (((X.obj (n + 1)).d (n + 1 - (n + 1))).fn (castDeg (show n + 2 - (n + 1) = n + 1 - (n + 1) + 1 by omega) (w' ⟨n + 1, by omega⟩))) =
          ((X.obj (n + 1)).deg (n + 1 - (n + 1))).zero :=
        (((X.obj (n + 1)).deg _).zero_add _).symm.trans <|
          (congrArg (fun a => ((X.obj (n + 1)).deg _).add a _) hdH0.symm).trans h0
      have hd0 : ((X.obj (n + 1)).d (n + 1 - (n + 1))).fn
          (castDeg (show n + 2 - (n + 1) = n + 1 - (n + 1) + 1 by omega) (w' ⟨n + 1, by omega⟩)) =
          ((X.obj (n + 1)).deg (n + 1 - (n + 1))).zero :=
        (signNeg_idem _ (n + 1) _).symm.trans <| (congrArg (signNeg _ (n + 1)) hs0).trans (signNeg_zero _ (n + 1))
      have hcast_dV : ∀ {q1 q2 : Nat} (hq : q1 = q2) (y : ((X.obj (n + 1)).deg (q1 + 1)).Carrier),
          castDeg hq (((X.obj (n + 1)).d q1).fn y) = ((X.obj (n + 1)).d q2).fn (castDeg (congrArg (· + 1) hq) y) := by
        intro q1 q2 hq y; cases hq; rfl
      exact (congrArg ((X.obj (n + 1)).d 0).fn (castDeg_trans (show n + 2 - (n + 1) = n + 1 - (n + 1) + 1 by omega)
        (show n + 1 - (n + 1) + 1 = 1 by omega) _).symm).trans <|
        (hcast_dV (show n + 1 - (n + 1) = 0 by omega) _).symm.trans <|
        (congrArg (castDeg (show n + 1 - (n + 1) = 0 by omega)) hd0).trans (castDeg_zero _)
    obtain ⟨w_lift, hw_lift⟩ := hlift (n + 1) w' hv1 hw'2
    refine ⟨w_lift, totLoopIncl_inj X n ?_⟩
    have hιw : ((totLoopIncl X).fn (n + 1)).fn w_lift = w' := funext hw_lift
    have hcomm := (totLoopIncl X).comm n w_lift
    rw [hιw] at hcomm
    exact hcomm.symm.trans (by cases n with | zero => exact (Subtype.ext hdw').trans hw | succ _ => exact hdw'.trans hw)

private def chPointedHomotopyCat : PointedHomotopyCat ChCat where
  W := @IsQuasiIso
  w_id := isQuasiIso_id
  w_comp := isQuasiIso_comp
  w_two_of_three_left := isQuasiIso_two_of_three_left
  w_two_of_three_right := isQuasiIso_two_of_three_right
  susp := chSusp
  loop := chLoop
  adj := chAdj
  isConn := ChNConnected
  conn_mono := fun n A hA k hk x hx => hA k (Nat.le_succ_of_le hk) x hx
  susp_zero_conn := fun A k hk x _ => by
    have : k = 0 := by omega
    subst this
    exact ⟨(A.deg 0).zero, rfl⟩
  susp_conn := fun n A hA k hk x hx => by
    cases k with
    | zero => exact ⟨(A.deg 0).zero, rfl⟩
    | succ k =>
      apply hA k (Nat.le_of_succ_le_succ hk) x
      cases k with
      | zero => trivial
      | succ k => exact hx
  loop_conn := fun n B hB k hk x hx => by
    cases k with
    | zero =>
      obtain ⟨y, hy⟩ := hB 1 (Nat.succ_le_succ (Nat.zero_le n)) x.1 x.2
      exact ⟨y, Subtype.ext hy⟩
    | succ k =>
      apply hB (k + 2) (Nat.succ_le_succ hk) x
      cases k with
      | zero => exact congrArg Subtype.val hx
      | succ k => exact hx
  loop_weq := fun {A B f} hf => by
    constructor
    · intro k y hy
      cases k with
      | zero =>
        obtain ⟨x, hx, hbx⟩ := hf.1 1 y.1 y.2
        rcases hbx with ⟨w, hw⟩
        exact ⟨⟨x, hx⟩, trivial, w, Subtype.ext hw⟩
      | succ k =>
        have hy' : IsCycle B (k + 2) y := by
          cases k with
          | zero => exact congrArg Subtype.val hy
          | succ k => exact hy
        obtain ⟨x, hx, hbx⟩ := hf.1 (k + 2) y hy'
        refine ⟨x, ?_, hbx⟩
        cases k with
        | zero => exact Subtype.ext hx
        | succ k => exact hx
    · intro k x hx hbx
      cases k with
      | zero =>
        rcases hbx with ⟨w, hw⟩
        obtain ⟨v, hv⟩ := hf.2 1 x.1 x.2 ⟨w, congrArg Subtype.val hw⟩
        exact ⟨v, Subtype.ext hv⟩
      | succ k =>
        have hx' : IsCycle A (k + 2) x := by
          cases k with
          | zero => exact congrArg Subtype.val hx
          | succ k => exact hx
        exact hf.2 (k + 2) x hx' hbx
  loop_reflects_weq := fun {A B} f hA hB hf => by
    constructor
    · intro k y hy
      cases k with
      | zero =>
        refine ⟨(A.deg 0).zero, trivial, ?_⟩
        rw [(f.fn 0).map_zero, ab_neg_zero, (B.deg 0).add_zero]
        exact hB 0 (Nat.le_refl 0) y trivial
      | succ k =>
        cases k with
        | zero =>
          obtain ⟨x, _, hbx⟩ := hf.1 0 ⟨y, hy⟩ trivial
          rcases hbx with ⟨w, hw⟩
          exact ⟨x.1, x.2, w, congrArg Subtype.val hw⟩
        | succ k =>
          have hy' : IsCycle (chLoop.obj B) (k + 1) y := by
            cases k with
            | zero => exact Subtype.ext hy
            | succ k => exact hy
          obtain ⟨x, hx, hbx⟩ := hf.1 (k + 1) y hy'
          refine ⟨x, ?_, hbx⟩
          cases k with
          | zero => exact congrArg Subtype.val hx
          | succ k => exact hx
    · intro k x hx hbx
      cases k with
      | zero => exact hA 0 (Nat.le_refl 0) x trivial
      | succ k =>
        cases k with
        | zero =>
          rcases hbx with ⟨w, hw⟩
          obtain ⟨v, hv⟩ := hf.2 0 ⟨x, hx⟩ trivial ⟨w, Subtype.ext hw⟩
          exact ⟨v, congrArg Subtype.val hv⟩
        | succ k =>
          have hx' : IsCycle (chLoop.obj A) (k + 1) x := by
            cases k with
            | zero => exact Subtype.ext hx
            | succ k => exact hx
          exact hf.2 (k + 1) x hx' hbx
  realize := totComplex
  realizeAug := totRealizeAug
  realize_extra_degen := tot_realize_extra_degen
  realize_conn := tot_realize_conn
  loop_realize_zero := fun A hA hW => by
    have hcomp : ChCat.comp (totLoopIncl A.toSimplicialObj) (chLoop.map (totRealizeAug A)) =
        totRealizeAug (mapAugSimplicial chLoop A) := by
      dsimp only [ChCat]
      congr 1; funext n
      cases n with
      | zero => rfl
      | succ n => rfl
    exact isQuasiIso_two_of_three_right (totLoopIncl_isQuasiIso A.toSimplicialObj hA) (hcomp ▸ hW)

private theorem part4 :
    ∃ H : PointedHomotopyCat ChCat,
      (∀ (A B : ChainComplex) (f : ChainHom A B), H.W f ↔ IsQuasiIso f) ∧
      (∀ (n : Nat) (A : ChainComplex), H.isConn n A ↔ ChNConnected n A) :=
  ⟨chPointedHomotopyCat, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_402528.main :=
  ⟨part1, part2, part3, part4⟩

