import OMAStatements.S_mo_416149
import Mathlib.Init

open OMA.S_mo_416149

/-!
# Proof of MathOverflow #416149: Two Models for the Tensor Product of Modules

We prove both parts of `OMA.S_mo_416149.main` from first principles with zero
`Classical.choice`:
1. For any symmetric 1-operad `C : Operad1`, we construct `CAlg(C)^⊗`,
   `Alg_{CM}(C)^⊗`, `CAlg(C)`, `Alg_{CM}(C)`, `Mod(C)^⊗`, `Mod(C)`, the forgetful
   operad map `forgetOp`, the diagonal functor `diagFun` (HA 2.4.3.6), and the
   canonical comparison functor `modToAlgCM`. We prove the square is a strict
   pullback of categories (`IsCatPullback` and `CatIso` to `pullbackCat`), and
   that on the fiber over `<1>`, `Mod(C) ≅ Alg_{CM}(C)`.
   The heart of the proof is the equivalence between simultaneous action
   compatibility (`nat` on `act2` in `Alg_{CM}(C)^⊗` over `diagFun`) and
   separate single-slot `A`-linearity (`compat` in `Mod(C)^⊗`).
2. We construct the concrete `F_2`-multilinear operad `f2Op`, the dual-numbers
   commutative algebra `A = F_2[x]/(x^2)`, its regular module `M = A`, and prove
   that `dualNumSepEval` fails to lift to `Mod(f2Op)^⊗` over `(act2, id A)` by
   evaluating on `(x, 1, 1)`.
-/

/-! ### Section 1: Basic Combinatorics on `Fin`, `FinStarHom`, and `Operad1` -/

private theorem finFst_finProdIdx {a b : Nat} (i : Fin a) (j : Fin b) :
    finFst (finProdIdx i j) = i := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  apply Fin.ext
  dsimp only [finFst, finProdIdx]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theorem finSnd_finProdIdx {a b : Nat} (i : Fin a) (j : Fin b) :
    finSnd (finProdIdx i j) = j := by
  apply Fin.ext
  dsimp only [finSnd, finProdIdx]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem finProdIdx_finFst_finSnd {a b : Nat} (k : Fin (a * b)) :
    finProdIdx (finFst k) (finSnd k) = k := by
  apply Fin.ext
  dsimp only [finProdIdx, finFst, finSnd]
  rw [Nat.mul_comm (k.val / b) b]
  exact Nat.div_add_mod k.val b

private theorem finProdIdx_inj_snd {a b : Nat} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b}
    (h : finProdIdx i₁ j₁ = finProdIdx i₂ j₂) : j₁ = j₂ := by
  have h1 := congrArg finSnd h
  rw [finSnd_finProdIdx, finSnd_finProdIdx] at h1
  exact h1

private theorem finStarComp_id_left {m n : Nat} (α : FinStarHom m n) :
    finStarComp (finStarId n) α = α := by
  funext i; dsimp only [finStarComp, finStarId]; cases α i <;> rfl

private theorem finStarComp_id_right {m n : Nat} (α : FinStarHom m n) :
    finStarComp α (finStarId m) = α := rfl

private theorem finStarComp_assoc {j k m n : Nat}
    (γ : FinStarHom m n) (β : FinStarHom k m) (α : FinStarHom j k) :
    finStarComp (finStarComp γ β) α = finStarComp γ (finStarComp β α) := by
  funext i; dsimp only [finStarComp]
  cases α i with
  | none => rfl
  | some r => cases β r <;> rfl

private theorem inertProj_one_zero :
    inertProj 1 ⟨0, Nat.zero_lt_one⟩ = finStarId 1 := by
  funext ⟨i, hi⟩
  have h0 : i = 0 := Nat.lt_one_iff.1 hi
  subst h0
  rfl

private theorem finStarSmash_id (m q : Nat) :
    finStarSmash (finStarId m) (finStarId q) = finStarId (m * q) := by
  funext k
  dsimp only [finStarSmash, finStarId]
  rw [finProdIdx_finFst_finSnd]

private theorem finStarSmash_comp {m n l p q r : Nat}
    (β : FinStarHom n l) (α : FinStarHom m n)
    (δ : FinStarHom q r) (γ : FinStarHom p q) :
    finStarComp (finStarSmash β δ) (finStarSmash α γ) =
      finStarSmash (finStarComp β α) (finStarComp δ γ) := by
  funext k
  dsimp only [finStarComp, finStarSmash]
  cases α (finFst k) with
  | none => rfl
  | some j =>
    cases γ (finSnd k) with
    | none => dsimp only; cases β j <;> rfl
    | some s =>
      dsimp only
      rw [finFst_finProdIdx, finSnd_finProdIdx]

private theorem operadCast_rfl {C : Operad1} {m n : Nat}
    {X : Fin m → C.Color} {Y : Fin n → C.Color} (f : C.Hom m n X Y) :
    operadCast rfl rfl f = f := rfl

private theorem operadCast_over {C : Operad1} {m n : Nat}
    {X₁ X₂ : Fin m → C.Color} {Y₁ Y₂ : Fin n → C.Color}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom m n X₁ Y₁) :
    C.over (operadCast hX hY f) = C.over f := by
  subst hX; subst hY; rfl

private theorem operadCast_trans {C : Operad1} {m n : Nat}
    {X₁ X₂ X₃ : Fin m → C.Color} {Y₁ Y₂ Y₃ : Fin n → C.Color}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃)
    (f : C.Hom m n X₁ Y₁) :
    operadCast hX₂ hY₂ (operadCast hX₁ hY₁ f) = operadCast (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl

private theorem comp_operadCast {C : Operad1} {k m n : Nat}
    {X₁ X₂ : Fin k → C.Color} {Y₁ Y₂ : Fin m → C.Color} {Z₁ Z₂ : Fin n → C.Color}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom m n Y₁ Z₁) (f : C.Hom k m X₁ Y₁) :
    C.comp (operadCast hY hZ g) (operadCast hX hY f) = operadCast hX hZ (C.comp g f) := by
  subst hX; subst hY; subst hZ; rfl

private theorem operad_inert_sliceLeft {C : Operad1} {m p : Nat}
    (X : Fin m → Fin p → C.Color) (r : Fin p) (i : Fin m) :
    C.comp (C.inert (fun i' => X i' r) i) (operadSliceLeft C X r) =
      operadCast rfl
        (congrArg (fun c _ => c) (by rw [finFst_finProdIdx, finSnd_finProdIdx]))
        (C.inert (fun k => X (finFst k) (finSnd k)) (finProdIdx i r)) := by
  dsimp only [operadSliceLeft]
  exact C.inert_comp_segal_mk _ _ _ _ _ i

private theorem operad_inert_sliceRight {C : Operad1} {m p : Nat}
    (X : Fin m → Fin p → C.Color) (i : Fin m) (r : Fin p) :
    C.comp (C.inert (fun r' => X i r') r) (operadSliceRight C X i) =
      operadCast rfl
        (congrArg (fun c _ => c) (by rw [finFst_finProdIdx, finSnd_finProdIdx]))
        (C.inert (fun k => X (finFst k) (finSnd k)) (finProdIdx i r)) := by
  dsimp only [operadSliceRight]
  exact C.inert_comp_segal_mk _ _ _ _ _ r

private theorem operad_segal_id {C : Operad1} {n : Nat} (X : Fin n → C.Color)
    (f : C.Hom n n X X) (ho : C.over f = finStarId n)
    (h : ∀ j : Fin n, C.comp (C.inert X j) f = C.inert X j) :
    f = C.id X := by
  apply C.segal_ext
  · rw [ho, C.over_id]
  · intro j; rw [h j, C.comp_id]


private theorem gridColor_finProdIdx {O C : Operad1} {m p : Nat}
    (F : Fin m → OperadMap O C) (X : Fin p → O.Color) (i : Fin m) (r : Fin p) :
    gridColor F X (finProdIdx i r) = (F i).obj (X r) := by
  dsimp only [gridColor]; rw [finFst_finProdIdx, finSnd_finProdIdx]

private theorem operadSliceLeft_over {C : Operad1} {m p : Nat}
    (X : Fin m → Fin p → C.Color) (r : Fin p) :
    C.over (operadSliceLeft C X r) = sliceLeft m p r :=
  C.over_segal_mk _ _ _ _ _

private theorem operadSliceRight_over {C : Operad1} {m p : Nat}
    (X : Fin m → Fin p → C.Color) (i : Fin m) :
    C.over (operadSliceRight C X i) = sliceRight m p i :=
  C.over_segal_mk _ _ _ _ _

private theorem algAppGrid_over {O C : Operad1} {m n q : Nat} {α : FinStarHom m n}
    {F : Fin m → OperadMap O C} {G : Fin n → OperadMap O C}
    (app : ∀ c : O.Color, C.Hom m n (fun i => (F i).obj c) (fun j => (G j).obj c))
    (happ : ∀ c : O.Color, C.over (app c) = α) (Y : Fin q → O.Color) :
    C.over (algAppGrid app happ Y) = finStarSmash α (finStarId q) :=
  C.over_segal_mk _ _ _ _ _

private theorem inert_algAppGrid {O C : Operad1} {m n q : Nat} {α : FinStarHom m n}
    {F : Fin m → OperadMap O C} {G : Fin n → OperadMap O C}
    (app : ∀ c : O.Color, C.Hom m n (fun i => (F i).obj c) (fun j => (G j).obj c))
    (happ : ∀ c : O.Color, C.over (app c) = α) (Y : Fin q → O.Color) (js : Fin (n * q)) :
    C.comp (C.inert (gridColor G Y) js) (algAppGrid app happ Y) =
      C.comp (C.inert (fun j' => (G j').obj (Y (finSnd js))) (finFst js))
        (C.comp (app (Y (finSnd js)))
          (operadSliceLeft C (fun i r => (F i).obj (Y r)) (finSnd js))) :=
  C.inert_comp_segal_mk _ _ _ _ _ js

private theorem inert_algOpGrid {O C : Operad1} {m p q : Nat}
    (F : Fin m → OperadMap O C) {X : Fin p → O.Color} {Y : Fin q → O.Color}
    (u : O.Hom p q X Y) (is : Fin (m * q)) :
    C.comp (C.inert (gridColor F Y) is) (algOpGrid F u) =
      C.comp (C.inert (fun r => (F (finFst is)).obj (Y r)) (finSnd is))
        (C.comp ((F (finFst is)).map u)
          (operadSliceRight C (fun i' r => (F i').obj (X r)) (finFst is))) :=
  C.inert_comp_segal_mk _ _ _ _ _ is

/-! ### Section 2: Pointwise Algebra Operad `Alg_O(C)^⊗` and Category `Alg_O(C)` -/

private theorem algAppGrid_id {O C : Operad1} {m q : Nat}
    (F : Fin m → OperadMap O C) (Y : Fin q → O.Color) :
    algAppGrid (fun c => C.id (fun i => (F i).obj c)) (fun _ => C.over_id _) Y =
      C.id (gridColor F Y) := by
  apply C.segal_ext
  · dsimp only [algAppGrid]; rw [C.over_segal_mk, C.over_id, finStarSmash_id]
  · intro js
    dsimp only [algAppGrid]
    rw [C.inert_comp_segal_mk, C.id_comp, C.comp_id]
    have h1 := operad_inert_sliceLeft (C := C) (fun i r => (F i).obj (Y r)) (finSnd js) (finFst js)
    rw [h1]
    have hidx : finProdIdx (finFst js) (finSnd js) = js := finProdIdx_finFst_finSnd js
    have hcast : ∀ (k : Fin (m * q)) (hk : k = js) (hY : (fun _ : Fin 1 => gridColor F Y k) = (fun _ => gridColor F Y js)),
        operadCast rfl hY (C.inert (gridColor F Y) k) = C.inert (gridColor F Y) js := by
      intro k hk hY; subst hk; rfl
    exact hcast (finProdIdx (finFst js) (finSnd js)) hidx _

private theorem sliceLeft_comp_algAppGrid {O C : Operad1} {m n q : Nat} {α : FinStarHom m n}
    {F : Fin m → OperadMap O C} {G : Fin n → OperadMap O C}
    (app : ∀ c : O.Color, C.Hom m n (fun i => (F i).obj c) (fun j => (G j).obj c))
    (happ : ∀ c, C.over (app c) = α)
    (Y : Fin q → O.Color) (s : Fin q) :
    C.comp (operadSliceLeft C (fun j r => (G j).obj (Y r)) s) (algAppGrid app happ Y) =
      C.comp (app (Y s)) (operadSliceLeft C (fun i r => (F i).obj (Y r)) s) := by
  apply C.segal_ext
  · rw [C.over_comp, C.over_comp, operadSliceLeft_over, algAppGrid_over, operadSliceLeft_over, happ]
    funext k
    dsimp only [finStarComp, sliceLeft, finStarSmash, finStarId]
    cases Decidable.em (finSnd k = s) with
    | inl hsk =>
      rw [if_pos hsk]; dsimp only
      cases hα : α (finFst k) with
      | none => rfl
      | some j =>
        dsimp only
        rw [finSnd_finProdIdx, if_pos hsk, finFst_finProdIdx]
    | inr hsk =>
      rw [if_neg hsk]
      cases α (finFst k) with
      | none => rfl
      | some j =>
        dsimp only
        rw [finSnd_finProdIdx, if_neg hsk]
  · intro j
    rw [← C.comp_assoc, operad_inert_sliceLeft (X := fun j r => (G j).obj (Y r))]
    have h1 : C.comp (operadCast rfl
        (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
        (C.inert (gridColor G Y) (finProdIdx j s))) (algAppGrid app happ Y) =
      operadCast rfl
        (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
        (C.comp (C.inert (gridColor G Y) (finProdIdx j s)) (algAppGrid app happ Y)) := by
      exact comp_operadCast rfl rfl _ _ (algAppGrid app happ Y)
    rw [h1]
    dsimp only [algAppGrid]
    rw [C.inert_comp_segal_mk]
    have h2 : ∀ (j' : Fin n) (s' : Fin q) (hj : j' = j) (hs : s' = s)
        (hY : (fun _ : Fin 1 => (G j').obj (Y s')) = (fun _ => (G j).obj (Y s))),
        operadCast rfl hY
          (C.comp (C.inert (fun j'' => (G j'').obj (Y s')) j')
            (C.comp (app (Y s')) (operadSliceLeft C (fun i r => (F i).obj (Y r)) s'))) =
        C.comp (C.inert (fun j'' => (G j'').obj (Y s)) j)
          (C.comp (app (Y s)) (operadSliceLeft C (fun i r => (F i).obj (Y r)) s)) := by
      intro j' s' hj hs hY; subst hj; subst hs; rfl
    exact h2 (finFst (finProdIdx j s)) (finSnd (finProdIdx j s))
      (finFst_finProdIdx j s) (finSnd_finProdIdx j s) _

private theorem algAppGrid_comp {O C : Operad1} {k m n q : Nat}
    {β : FinStarHom m n} {α : FinStarHom k m}
    {F : Fin k → OperadMap O C} {G : Fin m → OperadMap O C} {H : Fin n → OperadMap O C}
    (appG : ∀ c : O.Color, C.Hom m n (fun i => (G i).obj c) (fun j => (H j).obj c))
    (happG : ∀ c, C.over (appG c) = β)
    (appF : ∀ c : O.Color, C.Hom k m (fun i => (F i).obj c) (fun j => (G j).obj c))
    (happF : ∀ c, C.over (appF c) = α)
    (Y : Fin q → O.Color) :
    algAppGrid (fun c => C.comp (appG c) (appF c))
      (fun c => by rw [C.over_comp, happG, happF]) Y =
      C.comp (algAppGrid appG happG Y) (algAppGrid appF happF Y) := by
  apply C.segal_ext
  · rw [C.over_comp]
    dsimp only [algAppGrid]
    rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, finStarSmash_comp, finStarComp_id_left]
  · intro js
    rw [← C.comp_assoc, inert_algAppGrid, inert_algAppGrid]
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
    rw [sliceLeft_comp_algAppGrid appF happF Y (finSnd js)]

private theorem sliceRight_comp_algAppGrid_inert {O C : Operad1} {m p : Nat}
    (F : Fin m → OperadMap O C) (X : Fin p → O.Color) (j : Fin m) :
    C.comp (operadSliceRight C (fun (_ : Fin 1) r => (F j).obj (X r)) ⟨0, Nat.zero_lt_one⟩)
      (algAppGrid (G := fun _ : Fin 1 => F j)
        (fun c => C.inert (fun i => (F i).obj c) j)
        (fun _ => C.over_inert _ j) X) =
      operadSliceRight C (fun i r => (F i).obj (X r)) j := by
  apply C.segal_ext
  · rw [C.over_comp, operadSliceRight_over, algAppGrid_over, operadSliceRight_over]
    funext k
    dsimp only [finStarComp, sliceRight, finStarSmash, inertProj, finStarId]
    cases Decidable.em (finFst k = j) with
    | inl hfj =>
      rw [if_pos hfj, if_pos hfj]
      dsimp only
      rw [finFst_finProdIdx, if_pos rfl, finSnd_finProdIdx]
    | inr hfj =>
      rw [if_neg hfj, if_neg hfj]
  · intro r
    rw [← C.comp_assoc, operad_inert_sliceRight (X := fun (_ : Fin 1) r => (F j).obj (X r))]
    have h1 : C.comp (operadCast rfl
        (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
        (C.inert (gridColor (fun _ : Fin 1 => F j) X) (finProdIdx ⟨0, Nat.zero_lt_one⟩ r)))
        (algAppGrid (G := fun _ : Fin 1 => F j)
          (fun c => C.inert (fun i => (F i).obj c) j)
          (fun c => C.over_inert _ j) X) =
      operadCast rfl
        (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
        (C.comp (C.inert (gridColor (fun _ : Fin 1 => F j) X) (finProdIdx ⟨0, Nat.zero_lt_one⟩ r))
          (algAppGrid (G := fun _ : Fin 1 => F j)
            (fun c => C.inert (fun i => (F i).obj c) j)
            (fun c => C.over_inert _ j) X)) := by
      exact comp_operadCast rfl rfl _ _ _
    rw [h1]
    dsimp only [algAppGrid]
    rw [C.inert_comp_segal_mk]
    rw [operad_inert_sliceRight (X := fun i r => (F i).obj (X r))]
    have h2 : ∀ (z : Fin 1) (r' : Fin p) (hz : z = ⟨0, Nat.zero_lt_one⟩) (hr : r' = r)
        (hY : (fun _ : Fin 1 => (F j).obj (X r')) = (fun _ => (F j).obj (X r))),
        operadCast rfl hY
          (C.comp (C.inert (fun _ : Fin 1 => (F j).obj (X r')) z)
            (C.comp (C.inert (fun i => (F i).obj (X r')) j)
              (operadSliceLeft C (fun i s => (F i).obj (X s)) r'))) =
        operadCast rfl
          (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
          (C.inert (fun k => (F (finFst k)).obj (X (finSnd k))) (finProdIdx j r)) := by
      intro z r' hz hr hY
      subst hz; subst hr
      rw [operadCast_rfl, C.inert_one, C.id_comp, operad_inert_sliceLeft (X := fun i s => (F i).obj (X s))]
    exact h2 (finFst (finProdIdx ⟨0, Nat.zero_lt_one⟩ r)) (finSnd (finProdIdx ⟨0, Nat.zero_lt_one⟩ r))
      (finFst_finProdIdx _ _) (finSnd_finProdIdx _ _) _

private theorem algOperadHom_ext {O C : Operad1} {m n : Nat}
    {F : Fin m → OperadMap O C} {G : Fin n → OperadMap O C}
    {f₁ f₂ : AlgOperadHom O C m n F G}
    (ho : f₁.over = f₂.over) (ha : ∀ c, f₁.app c = f₂.app c) :
    f₁ = f₂ := by
  cases f₁ with | mk o₁ a₁ _ _ =>
  cases f₂ with | mk o₂ a₂ _ _ =>
  dsimp only at ho ha
  subst ho
  have hfun : a₁ = a₂ := funext ha
  subst hfun
  rfl

private def algOperadOn (O C : Operad1) :
    Operad1On (OperadMap O C) (AlgOperadHom O C) where
  over := fun f => f.over
  id := fun F =>
    { over := finStarId _
      app := fun c => C.id (fun i => (F i).obj c)
      over_app := fun _ => C.over_id _
      nat := fun u => by
        rw [algAppGrid_id, algAppGrid_id, C.id_comp, C.comp_id] }
  comp := fun g f =>
    { over := finStarComp g.over f.over
      app := fun c => C.comp (g.app c) (f.app c)
      over_app := fun c => by rw [C.over_comp, g.over_app c, f.over_app c]
      nat := fun u => by
        rw [algAppGrid_comp g.app g.over_app f.app f.over_app,
            algAppGrid_comp g.app g.over_app f.app f.over_app,
            C.comp_assoc, f.nat u, ← C.comp_assoc, g.nat u, C.comp_assoc] }
  over_id := fun _ => rfl
  over_comp := fun _ _ => rfl
  id_comp := fun f => algOperadHom_ext (finStarComp_id_left f.over) (fun c => C.id_comp (f.app c))
  comp_id := fun f => algOperadHom_ext (finStarComp_id_right f.over) (fun c => C.comp_id (f.app c))
  comp_assoc := fun h g f =>
    algOperadHom_ext (finStarComp_assoc h.over g.over f.over)
      (fun c => C.comp_assoc (h.app c) (g.app c) (f.app c))
  inert := fun F j =>
    { over := inertProj _ j
      app := fun c => C.inert (fun i => (F i).obj c) j
      over_app := fun c => C.over_inert _ j
      nat := fun {p q X Y} u => by
        apply C.segal_ext
        · rw [C.over_comp, C.over_comp]
          dsimp only [algAppGrid, algOpGrid]
          rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
          rw [finStarSmash_comp, finStarSmash_comp, finStarComp_id_left, finStarComp_id_right,
              finStarComp_id_left, finStarComp_id_right]
        · intro s1
          rw [← C.comp_assoc, ← C.comp_assoc, inert_algAppGrid, inert_algOpGrid]
          have h0 : finFst s1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 (finFst s1).isLt)
          rw [h0, C.inert_one, C.id_comp]
          rw [C.comp_assoc (C.inert (fun i => (F i).obj (Y (finSnd s1))) j)]
          have hL : C.comp (operadSliceLeft C (fun i r => (F i).obj (Y r)) (finSnd s1)) (algOpGrid F u) =
              C.segal_mk (finStarComp (sliceLeft _ q (finSnd s1)) (finStarSmash (finStarId _) (O.over u)))
                (gridColor F X) (fun i => (F i).obj (Y (finSnd s1)))
                (fun i => C.comp (C.inert (fun r => (F i).obj (Y r)) (finSnd s1))
                  (C.comp ((F i).map u) (operadSliceRight C (fun i' r => (F i').obj (X r)) i)))
                (fun i => by
                  rw [C.over_comp, C.over_comp, C.over_inert, (F i).over_map u]
                  dsimp only [operadSliceRight]; rw [C.over_segal_mk]
                  funext k
                  dsimp only [finStarComp, inertProj, sliceRight, sliceLeft, finStarSmash, finStarId]
                  cases Decidable.em (finFst k = i) with
                  | inl hfi =>
                    rw [if_pos hfi]; dsimp only
                    cases O.over u (finSnd k) with
                    | none => rfl
                    | some r' =>
                      dsimp only
                      rw [finSnd_finProdIdx]
                      cases Decidable.em (r' = finSnd s1) with
                      | inl hr' => rw [if_pos hr', if_pos hr']; dsimp only; rw [finFst_finProdIdx, if_pos hfi]
                      | inr hr' => rw [if_neg hr', if_neg hr']
                  | inr hfi =>
                    rw [if_neg hfi]
                    cases O.over u (finSnd k) with
                    | none => rfl
                    | some r' =>
                      dsimp only
                      rw [finSnd_finProdIdx]
                      cases Decidable.em (r' = finSnd s1) with
                      | inl hr' => rw [if_pos hr']; dsimp only; rw [finFst_finProdIdx, if_neg hfi]
                      | inr hr' => rw [if_neg hr']) := by
            apply C.segal_ext
            · rw [C.over_comp]; dsimp only [operadSliceLeft, algOpGrid]
              rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
            · intro i
              rw [C.inert_comp_segal_mk, ← C.comp_assoc, operad_inert_sliceLeft (X := fun i r => (F i).obj (Y r))]
              have hc := comp_operadCast (C := C) rfl rfl
                (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
                (C.inert (gridColor F Y) (finProdIdx i (finSnd s1))) (algOpGrid F u)
              rw [operadCast_rfl] at hc; rw [hc, inert_algOpGrid]
              have hcast : ∀ (i' : Fin _) (r' : Fin q) (hi : i' = i) (hr : r' = finSnd s1)
                  (hY : (fun _ : Fin 1 => (F i').obj (Y r')) = (fun _ => (F i).obj (Y (finSnd s1)))),
                  operadCast rfl hY
                    (C.comp (C.inert (fun r => (F i').obj (Y r)) r')
                      (C.comp ((F i').map u) (operadSliceRight C (fun i'' r => (F i'').obj (X r)) i'))) =
                  C.comp (C.inert (fun r => (F i).obj (Y r)) (finSnd s1))
                    (C.comp ((F i).map u) (operadSliceRight C (fun i'' r => (F i'').obj (X r)) i)) := by
                intro i' r' hi hr hY; subst hi; subst hr; rfl
              exact hcast (finFst (finProdIdx i (finSnd s1))) (finSnd (finProdIdx i (finSnd s1)))
                (finFst_finProdIdx _ _) (finSnd_finProdIdx _ _) _
          rw [hL, C.inert_comp_segal_mk]
          rw [C.comp_assoc, C.comp_assoc]
          rw [sliceRight_comp_algAppGrid_inert F X j] }
  over_inert := fun _ _ => rfl
  inert_one := fun c => algOperadHom_ext inertProj_one_zero (fun a => C.inert_one (c.obj a))
  segal_ext := fun {m n F G f₁ f₂} ho hcomp =>
    algOperadHom_ext ho (fun c => C.segal_ext
      (by rw [f₁.over_app c, f₂.over_app c, ho])
      (fun j => congrArg (fun x => x.app c) (hcomp j)))
  segal_mk := fun {m n} α F G gs hgs =>
    { over := α
      app := fun c =>
        C.segal_mk α (fun i => (F i).obj c) (fun j => (G j).obj c)
          (fun j => (gs j).app c)
          (fun j => by rw [(gs j).over_app c, hgs j])
      over_app := fun _ => C.over_segal_mk _ _ _ _ _
      nat := fun {p q X Y} u => by
        apply C.segal_ext
        · rw [C.over_comp, C.over_comp]
          dsimp only [algAppGrid, algOpGrid]
          rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
          rw [finStarSmash_comp, finStarSmash_comp, finStarComp_id_left, finStarComp_id_right,
              finStarComp_id_left, finStarComp_id_right]
        · intro js
          let hj := finFst js
          let hs := finSnd js
          have hgnat := (gs hj).nat u
          have hproj := congrArg (fun x => C.comp (C.inert (gridColor (fun _ : Fin 1 => G hj) Y) (finProdIdx ⟨0, Nat.zero_lt_one⟩ hs)) x) hgnat
          rw [← C.comp_assoc, ← C.comp_assoc] at hproj
          rw [← C.comp_assoc, ← C.comp_assoc]
          rw [inert_algAppGrid, inert_algOpGrid] at hproj ⊢
          have hL1 : C.comp (C.inert (fun j' => (G j').obj (Y hs)) hj)
              (C.segal_mk α (fun i => (F i).obj (Y hs)) (fun j' => (G j').obj (Y hs))
                (fun j' => (gs j').app (Y hs))
                (fun j' => by rw [(gs j').over_app, hgs j'])) = (gs hj).app (Y hs) :=
            C.inert_comp_segal_mk _ _ _ _ _ hj
          rw [← C.comp_assoc, hL1]
          have hproj_s : C.comp ((gs hj).app (Y hs))
              (C.comp (operadSliceLeft C (fun i r => (F i).obj (Y r)) hs) (algOpGrid F u)) =
            C.comp (C.inert (fun r => (G hj).obj (Y r)) hs)
              (C.comp ((G hj).map u)
                (C.comp (operadSliceRight C (fun (_ : Fin 1) r => (G hj).obj (X r)) ⟨0, Nat.zero_lt_one⟩)
                  (algAppGrid (gs hj).app (gs hj).over_app X))) := by
            have hgen : ∀ (z : Fin 1) (r' : Fin q) (hz : z = ⟨0, Nat.zero_lt_one⟩) (hr : r' = hs),
                C.comp (C.comp (C.inert (fun _ : Fin 1 => (G hj).obj (Y r')) z)
                  (C.comp ((gs hj).app (Y r')) (operadSliceLeft C (fun i r => (F i).obj (Y r)) r'))) (algOpGrid F u) =
                C.comp (C.comp (C.inert (fun r => (G hj).obj (Y r)) r')
                  (C.comp ((G hj).map u) (operadSliceRight C (fun (_ : Fin 1) r => (G hj).obj (X r)) z)))
                  (algAppGrid (gs hj).app (gs hj).over_app X) →
                C.comp ((gs hj).app (Y hs))
                  (C.comp (operadSliceLeft C (fun i r => (F i).obj (Y r)) hs) (algOpGrid F u)) =
                C.comp (C.inert (fun r => (G hj).obj (Y r)) hs)
                  (C.comp ((G hj).map u)
                    (C.comp (operadSliceRight C (fun (_ : Fin 1) r => (G hj).obj (X r)) ⟨0, Nat.zero_lt_one⟩)
                      (algAppGrid (gs hj).app (gs hj).over_app X))) := by
              intro z r' hz hr heq
              subst hz; subst hr
              rw [C.inert_one, C.id_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc] at heq
              exact heq
            exact hgen (finFst (finProdIdx ⟨0, Nat.zero_lt_one⟩ hs)) (finSnd (finProdIdx ⟨0, Nat.zero_lt_one⟩ hs))
              (finFst_finProdIdx _ _) (finSnd_finProdIdx _ _) hproj
          rw [C.comp_assoc, hproj_s]
          have hR1 : C.comp (operadSliceRight C (fun (_ : Fin 1) r => (G hj).obj (X r))
                ⟨0, Nat.zero_lt_one⟩)
              (algAppGrid (gs hj).app (gs hj).over_app X) =
            C.comp (operadSliceRight C (fun j' r => (G j').obj (X r)) hj)
              (algAppGrid
                (fun c => C.segal_mk α (fun i => (F i).obj c) (fun j' => (G j').obj c)
                  (fun j' => (gs j').app c)
                  (fun j' => by rw [(gs j').over_app c, hgs j']))
                (fun _ => C.over_segal_mk _ _ _ _ _) X) := by
            apply C.segal_ext
            · rw [C.over_comp, C.over_comp]
              dsimp only [operadSliceRight, algAppGrid]
              rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, hgs hj]
              funext k
              dsimp only [finStarComp, sliceRight, finStarSmash, inertProj, finStarId]
              cases α (finFst k) with
              | none => rfl
              | some j' =>
                dsimp only
                cases Decidable.em (j' = hj) with
                | inl hj' =>
                  rw [if_pos hj']
                  dsimp only
                  rw [finFst_finProdIdx, if_pos rfl, finSnd_finProdIdx,
                      finFst_finProdIdx, if_pos hj', finSnd_finProdIdx]
                | inr hj' =>
                  rw [if_neg hj']
                  dsimp only
                  rw [finFst_finProdIdx, if_neg hj']
            · intro r
              rw [← C.comp_assoc, ← C.comp_assoc, operad_inert_sliceRight (X := fun (_ : Fin 1) r => (G hj).obj (X r)), operad_inert_sliceRight (X := fun j' r => (G j').obj (X r))]
              have hc1 := comp_operadCast (C := C) rfl rfl
                (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
                (C.inert (gridColor (fun _ : Fin 1 => G hj) X) (finProdIdx ⟨0, Nat.zero_lt_one⟩ r))
                (algAppGrid (gs hj).app (gs hj).over_app X)
              have hc2 := comp_operadCast (C := C) rfl rfl
                (congrArg (fun c _ => c) (gridColor_finProdIdx _ _ _ _))
                (C.inert (gridColor G X) (finProdIdx hj r))
                (algAppGrid
                  (fun c => C.segal_mk α (fun i => (F i).obj c) (fun j' => (G j').obj c)
                    (fun j' => (gs j').app c) (fun j' => by rw [(gs j').over_app c, hgs j']))
                  (fun _ => C.over_segal_mk _ _ _ _ _) X)
              rw [operadCast_rfl] at hc1 hc2
              dsimp only [algAppGrid] at hc1 hc2 ⊢
              rw [hc1, hc2, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
              have hcast1 : ∀ (z : Fin 1) (r' : Fin p) (hz : z = ⟨0, Nat.zero_lt_one⟩) (hr : r' = r)
                  (hY : (fun _ : Fin 1 => (G hj).obj (X r')) = (fun _ => (G hj).obj (X r))),
                  operadCast rfl hY
                    (C.comp (C.inert (fun _ : Fin 1 => (G hj).obj (X r')) z)
                      (C.comp ((gs hj).app (X r')) (operadSliceLeft C (fun i s => (F i).obj (X s)) r'))) =
                  C.comp ((gs hj).app (X r)) (operadSliceLeft C (fun i s => (F i).obj (X s)) r) := by
                intro z r' hz hr hY; subst hz; subst hr; rw [operadCast_rfl, C.inert_one, C.id_comp]
              have hcast2 : ∀ (j' : Fin n) (r' : Fin p) (hj' : j' = hj) (hr : r' = r)
                  (hY : (fun _ : Fin 1 => (G j').obj (X r')) = (fun _ => (G hj).obj (X r))),
                  operadCast rfl hY
                    (C.comp (C.inert (fun j'' => (G j'').obj (X r')) j')
                      (C.comp (C.segal_mk α (fun i => (F i).obj (X r')) (fun j'' => (G j'').obj (X r'))
                        (fun j'' => (gs j'').app (X r')) (fun j'' => by rw [(gs j'').over_app, hgs j'']))
                        (operadSliceLeft C (fun i s => (F i).obj (X s)) r'))) =
                  C.comp ((gs hj).app (X r)) (operadSliceLeft C (fun i s => (F i).obj (X s)) r) := by
                intro j' r' hj' hr hY; subst hj'; subst hr
                rw [operadCast_rfl, ← C.comp_assoc, C.inert_comp_segal_mk]
              rw [hcast1 _ _ (finFst_finProdIdx _ _) (finSnd_finProdIdx _ _) _,
                  hcast2 _ _ (finFst_finProdIdx _ _) (finSnd_finProdIdx _ _) _]
          rw [C.comp_assoc, C.comp_assoc]
          dsimp only [algAppGrid] at hR1 ⊢
          rw [hR1] }
  over_segal_mk := fun _ _ _ _ _ => rfl
  inert_comp_segal_mk := fun α F G gs hgs j =>
    algOperadHom_ext (hgs j).symm (fun c => C.inert_comp_segal_mk _ _ _ _ _ j)
  comp_active_ext := fun {k m n _ _ _} g {f₁ f₂} hact =>
    algOperadHom_ext
      (commOperad.comp_active_ext (X := fun _ => ()) (Y := fun _ => ()) (Z := fun _ => ())
        g.over (f₁ := f₁.over) (f₂ := f₂.over)
        (fun i hi => congrArg (fun x => x.over) (hact i hi)))
      (fun c => C.comp_active_ext (g.app c) (fun i hi =>
        congrArg (fun x => x.app c) (hact i (by rw [g.over_app c] at hi; exact hi))))

private def algCatOn (O C : Operad1) :
    CatOn (OperadMap O C)
      (fun F G => { f : AlgOperadHom O C 1 1 (fun _ => F) (fun _ => G) // f.over = finStarId 1 }) where
  id := fun F => ⟨(algOperadOn O C).id (fun _ : Fin 1 => F), (algOperadOn O C).over_id (fun _ : Fin 1 => F)⟩
  comp := fun g f => ⟨(algOperadOn O C).comp g.1 f.1, by
    dsimp only [algOperadOn]; rw [g.2, f.2]; exact finStarComp_id_left _⟩
  id_comp := fun f => Subtype.ext ((algOperadOn O C).id_comp f.1)
  comp_id := fun f => Subtype.ext ((algOperadOn O C).comp_id f.1)
  comp_assoc := fun h g f => Subtype.ext ((algOperadOn O C).comp_assoc h.1 g.1 f.1)

private def forgetOpDef (C : Operad1) :
    OperadMap (algOperadOn cmOperad C).toOperad1 (algOperadOn commOperad C).toOperad1 where
  obj := fun X => X.comp commToCM
  map := fun {m n F G} f =>
    { over := f.over
      app := fun _ => f.app false
      over_app := fun _ => f.over_app false
      nat := fun {p q X Y} u => by
        have h := f.nat (commToCM.map u)
        exact h }
  over_map := fun _ => rfl
  map_id := fun _ => algOperadHom_ext rfl (fun _ => rfl)
  map_comp := fun _ _ => by dsimp only [algOperadOn]; exact algOperadHom_ext rfl (fun _ => rfl)
  map_inert := fun _ _ => by
    dsimp only [algOperadOn]
    apply algOperadHom_ext
    · rfl
    · intro _; rfl

/-! ### Section 3: Diagonal Functor `diagFun : Fin_* × CAlg(C) → CAlg(C)^⊗` (HA 2.4.3.6) -/

private def diagHomApp {C : Operad1} {m n : Nat} {A B : CAlgObj C}
    (α : FinStarHom m n) (φ : CAlgHom A B) :
    C.Hom m n (fun _ => A.obj ()) (fun _ => B.obj ()) :=
  C.segal_mk α (fun _ => A.obj ()) (fun _ => B.obj ())
    (fun j => C.comp (φ.1.app ()) (A.map (finStarComp (inertProj n j) α)))
    (fun j => by
      rw [C.over_comp, φ.1.over_app (), φ.2, A.over_map, finStarComp_id_left])

private theorem diagHomApp_over {C : Operad1} {m n : Nat} {A B : CAlgObj C}
    (α : FinStarHom m n) (φ : CAlgHom A B) :
    C.over (diagHomApp α φ) = α :=
  C.over_segal_mk _ _ _ _ _

private theorem algOpGrid_const_comm {C : Operad1} {m p q : Nat}
    (A : CAlgObj C) (u : FinStarHom p q) :
    algOpGrid (O := commOperad) (fun _ : Fin m => A) (X := fun _ => ()) (Y := fun _ => ()) u =
      A.map (X := fun _ => ()) (Y := fun _ => ()) (finStarSmash (finStarId m) u) := by
  apply C.segal_ext
  · dsimp only [algOpGrid]; rw [C.over_segal_mk, A.over_map]
  · intro is
    dsimp only [algOpGrid]
    rw [C.inert_comp_segal_mk]
    have h1 : operadSliceRight C (fun (_ : Fin m) (_ : Fin p) => A.obj ()) (finFst is) =
        A.map (sliceRight m p (finFst is)) := by
      apply C.segal_ext
      · dsimp only [operadSliceRight]; rw [C.over_segal_mk, A.over_map]
      · intro r
        rw [operad_inert_sliceRight (X := fun (_ : Fin m) (_ : Fin p) => A.obj ()), operadCast_rfl, ← A.map_inert, ← A.map_inert, ← A.map_comp]
        congr 1
        funext k
        dsimp only [finStarComp, inertProj, sliceRight]
        cases Decidable.em (finFst k = finFst is) with
        | inl hfk =>
          rw [if_pos hfk]
          dsimp only
          cases Decidable.em (finSnd k = r) with
          | inl hsk =>
            have hk : k = finProdIdx (finFst is) r := by
              rw [← hfk, ← hsk]; exact (finProdIdx_finFst_finSnd k).symm
            rw [if_pos hsk, if_pos hk]
          | inr hsk =>
            have hk : k ≠ finProdIdx (finFst is) r := by
              intro heq; apply hsk; rw [heq, finSnd_finProdIdx]
            rw [if_neg hsk, if_neg hk]
        | inr hfk =>
          have hk : k ≠ finProdIdx (finFst is) r := by
            intro heq; apply hfk; rw [heq, finFst_finProdIdx]
          rw [if_neg hfk, if_neg hk]
    rw [h1, ← A.map_inert, ← A.map_comp, ← A.map_comp, ← A.map_inert, ← A.map_comp]
    congr 1
    funext k
    dsimp only [finStarComp, inertProj, sliceRight, finStarSmash, finStarId]
    cases Decidable.em (finFst k = finFst is) with
    | inl hfk =>
      rw [if_pos hfk]
      dsimp only
      cases hu : u (finSnd k) with
      | none => rfl
      | some s' =>
        dsimp only
        cases Decidable.em (s' = finSnd is) with
        | inl hs' =>
          have hEq : finProdIdx (finFst k) s' = is := by
            rw [hfk, hs']; exact finProdIdx_finFst_finSnd is
          rw [if_pos hs', if_pos hEq]
        | inr hs' =>
          have hNe : finProdIdx (finFst k) s' ≠ is := by
            intro hEq; apply hs'; rw [← hEq, finSnd_finProdIdx]
          rw [if_neg hs', if_neg hNe]
    | inr hfk =>
      rw [if_neg hfk]
      cases u (finSnd k) with
      | none => rfl
      | some s' =>
        dsimp only
        have hNe : finProdIdx (finFst k) s' ≠ is := by
          intro hEq; apply hfk; rw [← hEq, finFst_finProdIdx]
        rw [if_neg hNe]

private theorem calgHom_comm_map {C : Operad1} {A B : CAlgObj C}
    (φ : CAlgHom A B) {p : Nat} (u : FinStarHom p 1) :
    C.comp (φ.1.app ()) (A.map (X := fun _ => ()) (Y := fun _ => ()) u) =
      C.comp (B.map (X := fun _ => ()) (Y := fun _ => ()) u)
        (C.segal_mk (finStarId p) (fun _ => A.obj ()) (fun _ => B.obj ())
          (fun r => C.comp (φ.1.app ()) (C.inert (fun _ => A.obj ()) r))
          (fun r => by rw [C.over_comp, φ.1.over_app (), φ.2, C.over_inert, finStarComp_id_left]; rfl)) := by
  have hnat := φ.1.nat (X := fun _ : Fin p => ()) (Y := fun _ : Fin 1 => ()) u
  let toGridA : C.Hom p (1 * p) (fun _ => A.obj ()) (gridColor (O := commOperad) (fun _ : Fin 1 => A) (fun _ : Fin p => ())) :=
    A.map (X := fun _ => ()) (Y := fun _ => ()) (fun i => some (finProdIdx ⟨0, Nat.zero_lt_one⟩ i))
  let fromGridB : C.Hom (1 * 1) 1 (gridColor (O := commOperad) (fun _ : Fin 1 => B) (fun _ : Fin 1 => ())) (fun _ => B.obj ()) :=
    C.inert (gridColor (O := commOperad) (fun _ : Fin 1 => B) (fun _ : Fin 1 => ())) (finProdIdx ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
  have hstep := congrArg (fun f => C.comp fromGridB (C.comp f toGridA)) hnat
  -- Simplify LHS of hstep
  have hLHS : C.comp fromGridB (C.comp (C.comp (algAppGrid (O := commOperad) (F := fun _ : Fin 1 => A) (G := fun _ : Fin 1 => B)
        φ.1.app φ.1.over_app (fun _ : Fin 1 => ()))
      (algOpGrid (O := commOperad) (fun _ : Fin 1 => A) (X := fun _ => ()) (Y := fun _ => ()) u)) toGridA) =
      C.comp (φ.1.app ()) (A.map (X := fun _ => ()) (Y := fun _ => ()) u) := by
    rw [← C.comp_assoc, ← C.comp_assoc]
    dsimp only [fromGridB]
    dsimp only [algAppGrid]; rw [C.inert_comp_segal_mk, finFst_finProdIdx, finSnd_finProdIdx, C.inert_one, C.id_comp]
    rw [C.comp_assoc (φ.1.app ()), C.comp_assoc (φ.1.app ())]
    congr 1
    rw [algOpGrid_const_comm]
    have hslice : operadSliceLeft C (fun (_ : Fin 1) (_ : Fin 1) => A.obj ()) ⟨0, Nat.zero_lt_one⟩ =
        A.map (X := fun _ => ()) (Y := fun _ => ()) (sliceLeft 1 1 ⟨0, Nat.zero_lt_one⟩) := by
      apply C.segal_ext
      · rw [operadSliceLeft_over, A.over_map]
      · intro z
        have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
        subst hz
        rw [operad_inert_sliceLeft (X := fun (_ : Fin 1) (_ : Fin 1) => A.obj ()), operadCast_rfl,
            ← A.map_inert, ← A.map_inert, ← A.map_comp]
        congr 1; funext ⟨k, hk⟩
        have hk0 : k = 0 := Nat.lt_one_iff.1 (by rw [Nat.one_mul] at hk; exact hk)
        subst hk0; dsimp only [commOperad, finStarComp, inertProj, sliceLeft, finProdIdx, finFst, finSnd]; rfl
    rw [hslice, ← A.map_comp, ← A.map_comp]
    congr 1; funext i
    dsimp only [finStarComp, sliceLeft, finStarSmash, finStarId]
    rw [finFst_finProdIdx, finSnd_finProdIdx]
    cases u i with
    | none => rfl
    | some z =>
      have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
      subst hz; dsimp only
      rw [finSnd_finProdIdx, if_pos rfl, finFst_finProdIdx]
  -- Simplify RHS of hstep
  have hRHS : C.comp fromGridB (C.comp (C.comp (algOpGrid (O := commOperad) (fun _ : Fin 1 => B) (X := fun _ => ()) (Y := fun _ => ()) u)
      (algAppGrid (O := commOperad) (F := fun _ : Fin 1 => A) (G := fun _ : Fin 1 => B)
        φ.1.app φ.1.over_app (fun _ : Fin p => ()))) toGridA) =
      C.comp (B.map (X := fun _ => ()) (Y := fun _ => ()) u)
        (C.segal_mk (finStarId p) (fun _ => A.obj ()) (fun _ => B.obj ())
          (fun r => C.comp (φ.1.app ()) (C.inert (fun _ => A.obj ()) r))
          (fun r => by rw [C.over_comp, φ.1.over_app (), φ.2, C.over_inert, finStarComp_id_left]; rfl)) := by
    rw [← C.comp_assoc, ← C.comp_assoc]
    dsimp only [fromGridB]
    rw [inert_algOpGrid, finFst_finProdIdx, finSnd_finProdIdx, C.inert_one, C.id_comp]
    rw [C.comp_assoc (B.map _), C.comp_assoc (B.map _)]
    congr 1
    apply C.segal_ext
    · rw [C.over_comp, C.over_comp, operadSliceRight_over, algAppGrid_over, A.over_map, C.over_segal_mk]
      funext i
      dsimp only [finStarComp, sliceRight, finStarSmash, finStarId]
      rw [finFst_finProdIdx, finSnd_finProdIdx, φ.2]
      dsimp only [finStarId]
      rw [finFst_finProdIdx, if_pos rfl, finSnd_finProdIdx]
    · intro r
      rw [C.inert_comp_segal_mk, ← C.comp_assoc, ← C.comp_assoc,
          operad_inert_sliceRight (X := fun (_ : Fin 1) (_ : Fin p) => B.obj ()), operadCast_rfl]
      dsimp only [algAppGrid]; rw [C.inert_comp_segal_mk, finFst_finProdIdx, finSnd_finProdIdx, C.inert_one, C.id_comp]
      rw [C.comp_assoc (φ.1.app ())]
      congr 1
      apply C.segal_ext
      · rw [C.over_comp, operadSliceLeft_over, A.over_map, C.over_inert]
        funext i
        dsimp only [finStarComp, sliceLeft, inertProj]
        rw [finSnd_finProdIdx, finFst_finProdIdx]
      · intro z
        have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
        subst hz
        rw [← C.comp_assoc, operad_inert_sliceLeft (X := fun (_ : Fin 1) (_ : Fin p) => A.obj ()), operadCast_rfl]
        rw [C.inert_one, C.id_comp, ← A.map_inert, ← A.map_comp, ← A.map_inert]
        congr 1; funext i
        dsimp only [finStarComp, inertProj]
        cases Decidable.em (i = r) with
        | inl hir => rw [hir, if_pos rfl, if_pos rfl]
        | inr hir =>
          have hne : finProdIdx (⟨0, Nat.zero_lt_one⟩ : Fin 1) i ≠ finProdIdx ⟨0, Nat.zero_lt_one⟩ r :=
            fun hEq => hir (finProdIdx_inj_snd hEq)
          rw [if_neg hne, if_neg hir]
  rw [hLHS, hRHS] at hstep
  exact hstep

private def diagAlgHom {C : Operad1} {m n : Nat} {A B : CAlgObj C}
    (α : FinStarHom m n) (φ : CAlgHom A B) :
    AlgOperadHom commOperad C m n (fun _ => A) (fun _ => B) where
  over := α
  app := fun _ => diagHomApp α φ
  over_app := fun _ => diagHomApp_over α φ
  nat := fun {p q _ _} u => by
    apply C.segal_ext
    · rw [C.over_comp, C.over_comp]
      dsimp only [algAppGrid, algOpGrid]
      rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
      rw [finStarSmash_comp, finStarSmash_comp, finStarComp_id_left, finStarComp_id_right,
          finStarComp_id_left, finStarComp_id_right]
    · intro js
      rw [← C.comp_assoc, ← C.comp_assoc, inert_algAppGrid, inert_algOpGrid]
      rw [← C.comp_assoc (C.inert (fun _ => B.obj ()) (finFst js))]
      have hdg : C.comp (C.inert (fun _ => B.obj ()) (finFst js)) (diagHomApp α φ) =
          C.comp (φ.1.app ()) (A.map (X := fun _ => ()) (Y := fun _ => ()) (finStarComp (inertProj n (finFst js)) α)) :=
        C.inert_comp_segal_mk _ _ _ _ _ (finFst js)
      rw [hdg]
      rw [C.comp_assoc (φ.1.app ()), C.comp_assoc]
      have hL : C.comp (A.map (X := fun _ => ()) (Y := fun _ => ()) (finStarComp (inertProj n (finFst js)) α))
          (C.comp (operadSliceLeft C (fun (_ : Fin m) (_ : Fin q) => A.obj ()) (finSnd js))
            (algOpGrid (O := commOperad) (fun _ : Fin m => A) (X := fun _ => ()) (Y := fun _ => ()) u)) =
        A.map (X := fun _ => ()) (Y := fun _ => ()) (finStarComp (inertProj (n * q) js) (finStarSmash α u)) := by
        rw [algOpGrid_const_comm]
        have hslice : operadSliceLeft C (fun (_ : Fin m) (_ : Fin q) => A.obj ()) (finSnd js) =
            A.map (sliceLeft m q (finSnd js)) := by
          apply C.segal_ext
          · dsimp only [operadSliceLeft]; rw [C.over_segal_mk, A.over_map]
          · intro i
            rw [operad_inert_sliceLeft (X := fun (_ : Fin m) (_ : Fin q) => A.obj ()), operadCast_rfl, ← A.map_inert, ← A.map_inert, ← A.map_comp]
            congr 1
            funext k
            dsimp only [finStarComp, inertProj, sliceLeft]
            cases Decidable.em (finSnd k = finSnd js) with
            | inl hsk =>
              rw [if_pos hsk]; dsimp only
              cases Decidable.em (finFst k = i) with
              | inl hfk =>
                have hk : k = finProdIdx i (finSnd js) := by
                  rw [← hfk, ← hsk]; exact (finProdIdx_finFst_finSnd k).symm
                rw [if_pos hfk, if_pos hk]
              | inr hfk =>
                have hk : k ≠ finProdIdx i (finSnd js) := by
                  intro hEq; apply hfk; rw [hEq, finFst_finProdIdx]
                rw [if_neg hfk, if_neg hk]
            | inr hsk =>
              have hk : k ≠ finProdIdx i (finSnd js) := by
                intro hEq; apply hsk; rw [hEq, finSnd_finProdIdx]
              rw [if_neg hsk, if_neg hk]
        rw [hslice, ← A.map_comp, ← A.map_comp]
        congr 1
        funext k
        dsimp only [finStarComp, inertProj, sliceLeft, finStarSmash, finStarId]
        cases hu : u (finSnd k) with
        | none =>
          cases α (finFst k) <;> rfl
        | some s' =>
          dsimp only
          rw [finSnd_finProdIdx]
          cases Decidable.em (s' = finSnd js) with
          | inl hs' =>
            rw [if_pos hs']; dsimp only; rw [finFst_finProdIdx]
            cases hα : α (finFst k) with
            | none => rfl
            | some j' =>
              dsimp only
              cases Decidable.em (j' = finFst js) with
              | inl hj' =>
                have hEq : finProdIdx j' s' = js := by
                  rw [hj', hs']; exact finProdIdx_finFst_finSnd js
                rw [if_pos hj', if_pos hEq]
              | inr hj' =>
                have hNe : finProdIdx j' s' ≠ js := by
                  intro hEq; apply hj'; rw [← hEq, finFst_finProdIdx]
                rw [if_neg hj', if_neg hNe]
          | inr hs' =>
            rw [if_neg hs']
            cases α (finFst k) with
            | none => rfl
            | some j' =>
              dsimp only
              have hNe : finProdIdx j' s' ≠ js := by
                intro hEq; apply hs'; rw [← hEq, finSnd_finProdIdx]
              rw [if_neg hNe]
      rw [C.comp_assoc, hL]
      -- Now simplify RHS
      rw [← C.comp_assoc (C.inert (fun _ => B.obj ()) (finSnd js)), ← B.map_inert, ← B.map_comp]
      rw [C.comp_assoc (B.map _)]
      have hR : C.comp (operadSliceRight C (fun (_ : Fin n) (_ : Fin p) => B.obj ()) (finFst js))
          (algAppGrid (O := commOperad) (F := fun _ : Fin m => A) (G := fun _ : Fin n => B)
            (fun _ => diagHomApp α φ) (fun _ => diagHomApp_over α φ) (fun _ : Fin p => ())) =
        C.comp
          (C.segal_mk (finStarId p) (fun _ => A.obj ()) (fun _ => B.obj ())
            (fun r => C.comp (φ.1.app ()) (C.inert (fun _ => A.obj ()) r))
            (fun r => by rw [C.over_comp, φ.1.over_app (), φ.2, C.over_inert, finStarComp_id_left, finStarComp_id_right]))
          (A.map ((fun k : Fin (m * p) => match finStarComp (inertProj n (finFst js)) α (finFst k) with | some _ => some (finSnd k) | none => none))) := by
        apply C.segal_ext
        · rw [C.over_comp, C.over_comp]
          dsimp only [operadSliceRight, algAppGrid]
          rw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, A.over_map, finStarComp_id_left]
          funext k
          dsimp only [finStarComp, sliceRight, finStarSmash, inertProj, finStarId]
          cases α (finFst k) with
          | none => rfl
          | some j' =>
            dsimp only
            cases Decidable.em (j' = finFst js) with
            | inl hj' =>
              rw [if_pos hj', finFst_finProdIdx, if_pos hj', finSnd_finProdIdx]
            | inr hj' =>
              rw [if_neg hj', finFst_finProdIdx, if_neg hj']
        · intro r
          rw [← C.comp_assoc, operad_inert_sliceRight (X := fun (_ : Fin n) (_ : Fin p) => B.obj ()), operadCast_rfl]
          dsimp only [algAppGrid]
          rw [C.inert_comp_segal_mk, finFst_finProdIdx, finSnd_finProdIdx]
          rw [← C.comp_assoc (C.inert (fun _ => B.obj ()) (finFst js))]
          dsimp only [diagHomApp]
          rw [C.inert_comp_segal_mk]
          rw [← C.comp_assoc, C.inert_comp_segal_mk]
          rw [C.comp_assoc (φ.1.app ()), C.comp_assoc (φ.1.app ())]
          congr 1
          rw [← A.map_inert, ← A.map_comp]
          have hslice : operadSliceLeft C (fun (_ : Fin m) (_ : Fin p) => A.obj ()) r =
              A.map (sliceLeft m p r) := by
            apply C.segal_ext
            · dsimp only [operadSliceLeft]; rw [C.over_segal_mk, A.over_map]
            · intro i
              rw [operad_inert_sliceLeft (X := fun (_ : Fin m) (_ : Fin p) => A.obj ()), operadCast_rfl, ← A.map_inert, ← A.map_inert, ← A.map_comp]
              congr 1
              funext k
              dsimp only [finStarComp, inertProj, sliceLeft]
              cases Decidable.em (finSnd k = r) with
              | inl hsk =>
                rw [if_pos hsk]; dsimp only
                cases Decidable.em (finFst k = i) with
                | inl hfk =>
                  have hk : k = finProdIdx i r := by
                    rw [← hfk, ← hsk]; exact (finProdIdx_finFst_finSnd k).symm
                  rw [if_pos hfk, if_pos hk]
                | inr hfk =>
                  have hk : k ≠ finProdIdx i r := by
                    intro hEq; apply hfk; rw [hEq, finFst_finProdIdx]
                  rw [if_neg hfk, if_neg hk]
              | inr hsk =>
                have hk : k ≠ finProdIdx i r := by
                  intro hEq; apply hsk; rw [hEq, finSnd_finProdIdx]
                rw [if_neg hsk, if_neg hk]
          rw [hslice, ← A.map_comp]
          congr 1
          funext k
          dsimp only [finStarComp, inertProj, sliceLeft, finStarSmash, finStarId]
          cases Decidable.em (finSnd k = r) with
          | inl hsk =>
            rw [if_pos hsk]; dsimp only
            cases α (finFst k) with
            | none => rfl
            | some j' =>
              dsimp only
              cases Decidable.em (j' = finFst js) with
              | inl hj' =>
                rw [if_pos hj']; dsimp only; rw [if_pos hsk]
              | inr hj' => rw [if_neg hj']
          | inr hsk =>
            rw [if_neg hsk]
            cases α (finFst k) with
            | none => rfl
            | some j' =>
              dsimp only
              cases Decidable.em (j' = finFst js) with
              | inl hj' =>
                rw [if_pos hj']; dsimp only; rw [if_neg hsk]
              | inr hj' => rw [if_neg hj']
      -- Finish by calgHom_comm_map
      have hcomm := calgHom_comm_map φ (finStarComp (inertProj q (finSnd js)) u)
      --Wait: we need finStarSmash (1 * p) vs p; cast via rfl
      rw [hR, ← C.comp_assoc]
      have hcomm2 := congrArg (fun x => C.comp x (A.map (X := fun _ => ()) (Y := fun _ => ()) ((fun k : Fin (m * p) => match finStarComp (inertProj n (finFst js)) α (finFst k) with | some _ => some (finSnd k) | none => none)))) hcomm
      rw [← hcomm2, C.comp_assoc, ← A.map_comp]
      congr 2
      funext k
      dsimp only [finStarComp, inertProj, finStarSmash, finStarId]
      cases α (finFst k) with
      | none => rfl
      | some j' =>
        dsimp only
        cases Decidable.em (j' = finFst js) with
        | inl hj' =>
          rw [if_pos hj']; dsimp only
          cases hu : u (finSnd k) with
          | none => rfl
          | some s' =>
            dsimp only
            cases Decidable.em (s' = finSnd js) with
            | inl hs' =>
              have hEq : finProdIdx j' s' = js := by
                rw [hj', hs']; exact finProdIdx_finFst_finSnd js
              rw [if_pos hEq, if_pos hs']
            | inr hs' =>
              have hNe : finProdIdx j' s' ≠ js := by
                intro hEq; apply hs'; rw [← hEq, finSnd_finProdIdx]
              rw [if_neg hNe, if_neg hs']
        | inr hj' =>
          rw [if_neg hj']
          cases u (finSnd k) with
          | none => rfl
          | some s' =>
            dsimp only
            have hNe : finProdIdx j' s' ≠ js := by
              intro hEq; apply hj'; rw [← hEq, finFst_finProdIdx]
            rw [if_neg hNe]

private theorem diagHomApp_comp {C : Operad1} {mX mY mZ : Nat} {AX AY AZ : CAlgObj C}
    (β : FinStarHom mY mZ) (α : FinStarHom mX mY)
    (ψ : CAlgHom AY AZ) (φ : CAlgHom AX AY) :
    diagHomApp (finStarComp β α) ((algCatOn commOperad C).comp ψ φ) =
      C.comp (diagHomApp β ψ) (diagHomApp α φ) := by
  apply C.segal_ext
  · rw [C.over_comp, diagHomApp_over, diagHomApp_over, diagHomApp_over]
  · intro k
    rw [← C.comp_assoc]
    have h1 : C.comp (C.inert (fun _ => AZ.obj ()) k)
        (diagHomApp (finStarComp β α) ((algCatOn commOperad C).comp ψ φ)) =
        C.comp (C.comp (ψ.1.app ()) (φ.1.app ()))
          (AX.map (X := fun _ => ()) (Y := fun _ => ()) (finStarComp (inertProj mZ k) (finStarComp β α))) :=
      C.inert_comp_segal_mk _ _ _ _ _ k
    have h2 : C.comp (C.inert (fun _ => AZ.obj ()) k) (diagHomApp β ψ) =
        C.comp (ψ.1.app ()) (AY.map (X := fun _ => ()) (Y := fun _ => ()) (finStarComp (inertProj mZ k) β)) :=
      C.inert_comp_segal_mk _ _ _ _ _ k
    rw [h1, h2, C.comp_assoc (ψ.1.app ()), C.comp_assoc (ψ.1.app ())]
    congr 1
    have hcomm := calgHom_comm_map φ (finStarComp (inertProj mZ k) β)
    have hfac : diagHomApp α φ =
        C.comp
          (C.segal_mk (finStarId mY) (fun _ => AX.obj ()) (fun _ => AY.obj ())
            (fun j => C.comp (φ.1.app ()) (C.inert (fun _ => AX.obj ()) j))
            (fun j => by rw [C.over_comp, φ.1.over_app (), φ.2, C.over_inert, finStarComp_id_left, finStarComp_id_right]))
          (AX.map (X := fun _ => ()) (Y := fun _ => ()) α) := by
      apply C.segal_ext
      · rw [C.over_comp, diagHomApp_over, C.over_segal_mk, AX.over_map, finStarComp_id_left]
      · intro j
        dsimp only [diagHomApp]
        rw [C.inert_comp_segal_mk, ← C.comp_assoc, C.inert_comp_segal_mk, C.comp_assoc,
            ← AX.map_inert, ← AX.map_comp]
    rw [hfac, ← C.comp_assoc, ← hcomm, C.comp_assoc, ← AX.map_comp]
    exact congrArg (C.comp _) (congrArg AX.map (finStarComp_assoc _ _ _).symm)

private def diagFunDef (C : Operad1) :
    Functor (prodCat finStarCat (algCatOn commOperad C).toCat)
      (operadCat (algOperadOn commOperad C).toOperad1) where
  obj := fun p => ⟨p.1, fun _ => p.2⟩
  map := fun f => diagAlgHom f.1 f.2
  map_id := fun p => by
    dsimp only [prodCat, finStarCat, algCatOn, operadCat]
    apply algOperadHom_ext
    · rfl
    intro _
    apply operad_segal_id
    · exact diagHomApp_over _ _
    · intro j
      dsimp only [diagAlgHom, diagHomApp, algCatOn, algOperadOn]
      rw [C.inert_comp_segal_mk, finStarComp_id_right, C.id_comp, p.2.map_inert]
  map_comp := fun g f =>
    algOperadHom_ext rfl (fun _ => diagHomApp_comp g.1 f.1 g.2 f.2)

/-! ### Section 4: Strict Bijection `ModOver C A ≃ { X : AlgCMObj C // X.comp commToCM = A }` -/

private theorem pair2_comp {α β : Type} (f : α → β) (a m : α) :
    (fun i => f (pair2 a m i)) = pair2 (f a) (f m) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ r => rfl

private theorem triple3_comp {α β : Type} (f : α → β) (a m : α) :
    (fun i => f (triple3 a m i)) = triple3 (f a) (f m) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem comp_operadCast_right {C : Operad1} {k m n : Nat}
    {X X' : Fin k → C.Color} {Y Y' : Fin m → C.Color} {Z : Fin n → C.Color}
    (hX : X = X') (hY : Y = Y')
    (g : C.Hom m n Y' Z) (f : C.Hom k m X Y) :
    C.comp g (operadCast hX hY f) = operadCast hX rfl (C.comp (operadCast hY.symm rfl g) f) := by
  subst hX; subst hY; rfl

private def cmAct2 : cmOperad.Hom 2 1 (pair2 false true) (fun _ => true) :=
  ⟨act2, fun ⟨z, hz⟩ => by
    have hz0 : z = 0 := Nat.lt_one_iff.1 hz
    subst hz0
    refine ⟨⟨1, by omega⟩, rfl, rfl, fun ⟨i, hi⟩ _ hci => ?_⟩
    match i, hi with
    | 0, _ => cases hci
    | 1, _ => rfl⟩

private def cmEUnit : cmOperad.Hom 1 2 (fun _ => true) (pair2 false true) :=
  ⟨fun _ => some ⟨1, by omega⟩, fun ⟨j, hj⟩ => by
    match j, hj with
    | 0, _ =>
      intro i hi; cases hi
    | 1, _ =>
      refine ⟨⟨0, Nat.zero_lt_one⟩, rfl, rfl, fun ⟨i, hi⟩ _ _ => ?_⟩
      have h0 : i = 0 := Nat.lt_one_iff.1 hi
      subst h0; rfl⟩

private def cmLeftStep : cmOperad.Hom 3 2 (triple3 false true) (pair2 false true) :=
  ⟨fun i => if i.val = 2 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩, fun ⟨j, hj⟩ => by
    match j, hj with
    | 0, _ =>
      intro ⟨i, hi⟩ hα
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => cases hα
    | 1, _ =>
      refine ⟨⟨2, by omega⟩, rfl, rfl, fun ⟨i, hi⟩ hα _ => ?_⟩
      match i, hi with
      | 0, _ => cases hα
      | 1, _ => cases hα
      | 2, _ => rfl⟩

private def cmRightStep : cmOperad.Hom 3 2 (triple3 false true) (pair2 false true) :=
  ⟨fun i => if i.val = 0 then some ⟨0, by omega⟩ else some ⟨1, by omega⟩, fun ⟨j, hj⟩ => by
    match j, hj with
    | 0, _ =>
      intro ⟨i, hi⟩ hα
      match i, hi with
      | 0, _ => rfl
      | 1, _ => cases hα
      | 2, _ => cases hα
    | 1, _ =>
      refine ⟨⟨2, by omega⟩, rfl, rfl, fun ⟨i, hi⟩ _ hci => ?_⟩
      match i, hi with
      | 0, _ => cases hci
      | 1, _ => cases hci
      | 2, _ => rfl⟩

private theorem comp_operadCast_mid {C : Operad1} {k m n : Nat}
    {X X' : Fin k → C.Color} {Y Y' : Fin m → C.Color} {Z : Fin n → C.Color}
    (hX : X = X') (hY : Y = Y')
    (g : C.Hom m n Y Z) (f : C.Hom k m X Y) :
    C.comp (operadCast hY rfl g) (operadCast hX hY f) = operadCast hX rfl (C.comp g f) := by
  subst hX; subst hY; rfl

private theorem inert_comp_operadCast {C : Operad1} {m n : Nat}
    {X X' : Fin m → C.Color} {Y Y' : Fin n → C.Color}
    (hX : X = X') (hY : Y = Y') (j : Fin n) (f : C.Hom m n X Y) :
    C.comp (C.inert Y' j) (operadCast hX hY f) =
      operadCast hX (congrArg (fun g _ => g j) hY) (C.comp (C.inert Y j) f) := by
  subst hX; subst hY; rfl

private theorem operadCast_inert {C : Operad1} {n : Nat}
    {Y Y' : Fin n → C.Color} (hY : Y = Y') (j : Fin n) :
    operadCast hY (congrArg (fun g _ => g j) hY) (C.inert Y j) = C.inert Y' j := by
  subst hY; rfl

private def cmToMod {C : Operad1} (X : AlgCMObj C) : ModOver C (X.comp commToCM) where
  obj := X.obj true
  act := operadCast (pair2_comp X.obj false true) rfl (X.map cmAct2)
  over_act := by erw [operadCast_over, X.over_map]; rfl
  unit_act := by
    have hEq : operadCast rfl (pair2_comp X.obj false true) (X.map cmEUnit) =
        C.segal_mk (fun _ => some ⟨1, by omega⟩) (fun _ => X.obj true)
          (pair2 ((X.comp commToCM).obj ()) (X.obj true))
          (fun j =>
            match j with
            | ⟨0, _⟩ =>
              C.comp ((X.comp commToCM).map (fun i : Fin 0 => Fin.elim0 i))
                (C.segal_mk (fun _ : Fin 1 => none) (fun _ => X.obj true) (fun _ : Fin 0 => (X.comp commToCM).obj ())
                  (fun k => Fin.elim0 k) (fun k => Fin.elim0 k))
            | ⟨1, _⟩ => C.id (fun _ => X.obj true))
          (fun j => by
            match j with
            | ⟨0, _⟩ =>
              dsimp only; erw [C.over_comp, (X.comp commToCM).over_map, C.over_segal_mk]
              funext ⟨i, hi⟩; have h0 := Nat.lt_one_iff.1 hi; subst h0; rfl
            | ⟨1, _⟩ =>
              dsimp only; erw [C.over_id]; funext ⟨i, hi⟩; have h0 := Nat.lt_one_iff.1 hi; subst h0; rfl) := by
      apply C.segal_ext
      · erw [operadCast_over, X.over_map, C.over_segal_mk]; rfl
      · intro ⟨j, hj⟩
        erw [C.inert_comp_segal_mk, inert_comp_operadCast]
        match j, hj with
        | 0, _ =>
          erw [operadCast_rfl, ← X.map_inert, ← X.map_comp]
          have h0 : C.segal_mk (fun _ : Fin 1 => none) (fun _ => X.obj true)
              (fun _ : Fin 0 => X.obj false) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) =
              X.map (X := fun _ => true) (Y := fun _ : Fin 0 => false)
                ⟨fun _ : Fin 1 => none, fun k => Fin.elim0 k⟩ := by
            apply C.segal_ext
            · erw [C.over_segal_mk, X.over_map]; rfl
            · intro k; exact Fin.elim0 k
          dsimp only [OperadMap.comp]
          erw [h0, ← X.map_comp]
          congr 1
        | 1, _ =>
          erw [operadCast_rfl, ← X.map_inert, ← X.map_comp, ← X.map_id (fun _ : Fin 1 => true)]
          congr 1; apply Subtype.ext; funext ⟨i, hi⟩
          have hi0 := Nat.lt_one_iff.1 hi; subst hi0; rfl
    dsimp only
    erw [← hEq, comp_operadCast_mid, operadCast_rfl, ← X.map_comp, ← X.map_id (fun _ : Fin 1 => true)]
    congr 1; apply Subtype.ext; funext ⟨i, hi⟩
    have hi0 := Nat.lt_one_iff.1 hi; subst hi0; rfl
  assoc_act := by
    have hL : operadCast (triple3_comp X.obj false true) (pair2_comp X.obj false true) (X.map cmLeftStep) =
        C.segal_mk (fun i => if i.val = 2 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩)
          (triple3 ((X.comp commToCM).obj ()) (X.obj true)) (pair2 ((X.comp commToCM).obj ()) (X.obj true))
          (fun j =>
            match j with
            | ⟨0, _⟩ =>
              C.comp ((X.comp commToCM).map act2)
                (C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
                  (triple3 ((X.comp commToCM).obj ()) (X.obj true)) (fun _ : Fin 2 => (X.comp commToCM).obj ())
                  (fun k => match k with
                    | ⟨0, _⟩ => C.inert (triple3 ((X.comp commToCM).obj ()) (X.obj true)) ⟨0, by omega⟩
                    | ⟨1, _⟩ => C.inert (triple3 ((X.comp commToCM).obj ()) (X.obj true)) ⟨1, by omega⟩)
                  (fun k => by
                    match k with
                    | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                    | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl))
            | ⟨1, _⟩ => C.inert (triple3 ((X.comp commToCM).obj ()) (X.obj true)) ⟨2, by omega⟩)
          (fun j => by
            match j with
            | ⟨0, _⟩ =>
              dsimp only; erw [C.over_comp, (X.comp commToCM).over_map, C.over_segal_mk]
              funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
            | ⟨1, _⟩ =>
              dsimp only; erw [C.over_inert]
              funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl) := by
      apply C.segal_ext
      · erw [operadCast_over, X.over_map, C.over_segal_mk]; rfl
      · intro ⟨j, hj⟩
        erw [C.inert_comp_segal_mk, inert_comp_operadCast]
        match j, hj with
        | 0, _ =>
          erw [← X.map_inert, ← X.map_comp]
          have hpair : C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
              (triple3 (X.obj false) (X.obj true)) (fun _ : Fin 2 => X.obj false)
              (fun k => match k with
                | ⟨0, _⟩ => C.inert (triple3 (X.obj false) (X.obj true)) ⟨0, by omega⟩
                | ⟨1, _⟩ => C.inert (triple3 (X.obj false) (X.obj true)) ⟨1, by omega⟩)
              (fun k => by
                match k with
                | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl) =
              operadCast (triple3_comp X.obj false true) rfl
                (X.map (X := triple3 false true) (Y := fun _ : Fin 2 => false)
                  ⟨fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none,
                   fun ⟨k, hk⟩ ⟨i, hi⟩ h => by
                     match k, hk, i, hi with
                     | 0, _, 0, _ => rfl | 0, _, 1, _ => cases h | 0, _, 2, _ => cases h
                     | 1, _, 0, _ => cases h | 1, _, 1, _ => rfl | 1, _, 2, _ => cases h⟩) := by
            apply C.segal_ext
            · erw [C.over_segal_mk, operadCast_over, X.over_map]; rfl
            · intro ⟨k, hk⟩
              erw [C.inert_comp_segal_mk, inert_comp_operadCast, ← X.map_inert, ← X.map_comp]
              match k, hk with
              | 0, _ =>
                dsimp only; erw [← operadCast_inert (triple3_comp X.obj false true) ⟨0, by omega⟩, ← X.map_inert]
                congr 2; apply Subtype.ext; funext ⟨i, hi⟩
                match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
              | 1, _ =>
                dsimp only; erw [← operadCast_inert (triple3_comp X.obj false true) ⟨1, by omega⟩, ← X.map_inert]
                congr 2; apply Subtype.ext; funext ⟨i, hi⟩
                match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          dsimp only [OperadMap.comp]
          erw [hpair, comp_operadCast_right, operadCast_rfl, ← X.map_comp]
          congr 1; dsimp only [operadCast]; congr 1; apply Subtype.ext; funext ⟨i, hi⟩
          match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | 1, _ =>
          erw [← X.map_inert, ← X.map_comp, ← operadCast_inert (triple3_comp X.obj false true) ⟨2, by omega⟩, ← X.map_inert]
          congr 2; apply Subtype.ext; funext ⟨i, hi⟩
          match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    have hR : operadCast (triple3_comp X.obj false true) (pair2_comp X.obj false true) (X.map cmRightStep) =
        C.segal_mk (fun i => if i.val = 0 then some ⟨0, by omega⟩ else some ⟨1, by omega⟩)
          (triple3 ((X.comp commToCM).obj ()) (X.obj true)) (pair2 ((X.comp commToCM).obj ()) (X.obj true))
          (fun j =>
            match j with
            | ⟨0, _⟩ => C.inert (triple3 ((X.comp commToCM).obj ()) (X.obj true)) ⟨0, by omega⟩
            | ⟨1, _⟩ =>
              C.comp (operadCast (pair2_comp X.obj false true) rfl (X.map cmAct2))
                (C.segal_mk (fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none)
                  (triple3 ((X.comp commToCM).obj ()) (X.obj true)) (pair2 ((X.comp commToCM).obj ()) (X.obj true))
                  (fun k => match k with
                    | ⟨0, _⟩ => C.inert (triple3 ((X.comp commToCM).obj ()) (X.obj true)) ⟨1, by omega⟩
                    | ⟨1, _⟩ => C.inert (triple3 ((X.comp commToCM).obj ()) (X.obj true)) ⟨2, by omega⟩)
                  (fun k => by
                    match k with
                    | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                    | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)))
          (fun j => by
            match j with
            | ⟨0, _⟩ =>
              dsimp only; erw [C.over_inert]
              funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
            | ⟨1, _⟩ =>
              dsimp only; erw [C.over_comp, operadCast_over, X.over_map, C.over_segal_mk]
              funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl) := by
      apply C.segal_ext
      · erw [operadCast_over, X.over_map, C.over_segal_mk]; rfl
      · intro ⟨j, hj⟩
        erw [C.inert_comp_segal_mk, inert_comp_operadCast]
        match j, hj with
        | 0, _ =>
          erw [← X.map_inert, ← X.map_comp, ← operadCast_inert (triple3_comp X.obj false true) ⟨0, by omega⟩, ← X.map_inert]
          congr 2; apply Subtype.ext; funext ⟨i, hi⟩
          match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | 1, _ =>
          erw [← X.map_inert, ← X.map_comp]
          have hpair : C.segal_mk (fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none)
              (triple3 (X.obj false) (X.obj true)) (pair2 (X.obj false) (X.obj true))
              (fun k => match k with
                | ⟨0, _⟩ => C.inert (triple3 (X.obj false) (X.obj true)) ⟨1, by omega⟩
                | ⟨1, _⟩ => C.inert (triple3 (X.obj false) (X.obj true)) ⟨2, by omega⟩)
              (fun k => by
                match k with
                | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl) =
              operadCast (triple3_comp X.obj false true) (pair2_comp X.obj false true)
                (X.map (X := triple3 false true) (Y := pair2 false true)
                  ⟨fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none,
                   fun ⟨k, hk⟩ => by
                     match k, hk with
                     | 0, _ => intro ⟨i, hi⟩ h; match i, hi with | 0, _ => cases h | 1, _ => rfl | 2, _ => cases h
                     | 1, _ =>
                       refine ⟨⟨2, by omega⟩, rfl, rfl, fun ⟨i, hi⟩ h _ => ?_⟩
                       match i, hi with | 0, _ => cases h | 1, _ => cases h | 2, _ => rfl⟩) := by
            apply C.segal_ext
            · erw [C.over_segal_mk, operadCast_over, X.over_map]; rfl
            · intro ⟨k, hk⟩
              erw [C.inert_comp_segal_mk, inert_comp_operadCast, ← X.map_inert, ← X.map_comp]
              match k, hk with
              | 0, _ =>
                dsimp only; erw [← operadCast_inert (triple3_comp X.obj false true) ⟨1, by omega⟩, ← X.map_inert]
                congr 2; apply Subtype.ext; funext ⟨i, hi⟩
                match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
              | 1, _ =>
                dsimp only; erw [← operadCast_inert (triple3_comp X.obj false true) ⟨2, by omega⟩, ← X.map_inert]
                congr 2; apply Subtype.ext; funext ⟨i, hi⟩
                match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          dsimp only [OperadMap.comp]
          erw [hpair, comp_operadCast_mid, ← X.map_comp]
          congr 2; apply Subtype.ext; funext ⟨i, hi⟩
          match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    dsimp only
    erw [← hL, ← hR, comp_operadCast_mid, comp_operadCast_mid, ← X.map_comp, ← X.map_comp]
    congr 2; apply Subtype.ext; funext ⟨i, hi⟩
    match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl


private def findIdxAux : (m : Nat) → (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, P =>
    if P ⟨0, Nat.zero_lt_succ m⟩ then some ⟨0, Nat.zero_lt_succ m⟩
    else match findIdxAux m (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
      | some i => some ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      | none => none

private theorem findIdxAux_some {m : Nat} {P : Fin m → Bool} {i : Fin m}
    (h : findIdxAux m P = some i) : P i = true := by
  induction m with
  | zero => cases h
  | succ m ih =>
    unfold findIdxAux at h
    cases hp : P ⟨0, Nat.zero_lt_succ m⟩ with
    | true =>
      rw [hp] at h
      have hi : ⟨0, Nat.zero_lt_succ m⟩ = i := Option.some.inj h
      rw [← hi]; exact hp
    | false =>
      rw [hp] at h
      cases hf : findIdxAux m (fun j => P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf] at h; dsimp only at h
        have hi : ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = i := Option.some.inj h
        rw [← hi]; exact ih hf

private theorem findIdxAux_ne_none {m : Nat} {P : Fin m → Bool}
    (hex : ∃ i : Fin m, P i = true) : findIdxAux m P ≠ none := by
  induction m with
  | zero => obtain ⟨i, _⟩ := hex; exact Fin.elim0 i
  | succ m ih =>
    unfold findIdxAux
    cases hp : P ⟨0, Nat.zero_lt_succ m⟩ with
    | true => intro h; cases h
    | false =>
      have hex' : ∃ j : Fin m, P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = true := by
        obtain ⟨⟨k, hk⟩, hpk⟩ := hex
        cases k with
        | zero => rw [hp] at hpk; cases hpk
        | succ r => exact ⟨⟨r, Nat.lt_of_succ_lt_succ hk⟩, hpk⟩
      cases hf : findIdxAux m (fun j => P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none => exact False.elim (ih hex' hf)
      | some _ => intro h; cases h

private def findUniqueTrue {m : Nat} {c : Fin m → Bool} {α : FinStarHom m 1}
    (h : CMValid α c (fun _ => true)) :
    { i₀ : Fin m // α i₀ = some ⟨0, Nat.zero_lt_one⟩ ∧ c i₀ = true } :=
  let P : Fin m → Bool := fun i => decide (α i = some ⟨0, Nat.zero_lt_one⟩ ∧ c i = true)
  match hf : findIdxAux m P with
  | some i₀ =>
    ⟨i₀, of_decide_eq_true (findIdxAux_some hf)⟩
  | none =>
    False.elim (findIdxAux_ne_none (by
      obtain ⟨i₀, hα, hc, _⟩ := h ⟨0, Nat.zero_lt_one⟩
      exact ⟨i₀, decide_eq_true ⟨hα, hc⟩⟩) hf)

private def listIdxOf {α : Type} [DecidableEq α] : (L : List α) → α → Option (Fin L.length)
  | [], _ => none
  | a :: t, x =>
    if x = a then some ⟨0, Nat.zero_lt_succ _⟩
    else match listIdxOf t x with
      | some r => some ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
      | none => none

private theorem listIdxOf_eq_none_iff {α : Type} [DecidableEq α] (L : List α) (x : α) :
    listIdxOf L x = none ↔ x ∉ L := by
  induction L with
  | nil => simp [listIdxOf]
  | cons a t ih =>
    unfold listIdxOf
    cases Decidable.em (x = a) with
    | inl hxa =>
      rw [if_pos hxa]; subst hxa; simp
    | inr hxa =>
      rw [if_neg hxa]
      cases h : listIdxOf t x with
      | none =>
        have hnt : x ∉ t := ih.1 h
        constructor
        · intro _ hmem; cases hmem with | head => exact hxa rfl | tail _ hm => exact hnt hm
        · intro _; rfl
      | some r =>
        have hmt : x ∈ t := Decidable.byContradiction fun hnt => by
          have := ih.2 hnt; rw [h] at this; cases this
        constructor
        · intro hnone; cases hnone
        · intro hmem; exact False.elim (hmem (List.Mem.tail a hmt))

private theorem listIdxOf_eq_some_iff {α : Type} [DecidableEq α] {L : List α}
    (hNodup : L.Nodup) (x : α) (r : Fin L.length) :
    listIdxOf L x = some r ↔ x = L[r.val] := by
  induction L with
  | nil => exact Fin.elim0 r
  | cons a t ih =>
    have hcons := List.nodup_cons.1 hNodup
    unfold listIdxOf
    cases Decidable.em (x = a) with
    | inl hxa =>
      rw [if_pos hxa]; subst hxa
      constructor
      · intro h
        have hr : ⟨0, Nat.zero_lt_succ t.length⟩ = r := Option.some.inj h
        rw [← hr]; rfl
      · intro h
        cases r with | mk rv hr =>
        cases rv with
        | zero => rfl
        | succ s =>
          dsimp only [List.getElem_cons_succ] at h
          exact False.elim (hcons.1 (h ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hr)))
    | inr hxa =>
      rw [if_neg hxa]
      cases r with | mk rv hr =>
      cases rv with
      | zero =>
        dsimp only [List.getElem_cons_zero]
        constructor
        · intro h
          cases hlt : listIdxOf t x with
          | none => rw [hlt] at h; cases h
          | some s =>
            rw [hlt] at h; dsimp only at h
            have h0 := congrArg Fin.val (Option.some.inj h)
            exact False.elim (Nat.succ_ne_zero s.val h0)
        · intro h; exact False.elim (hxa h)
      | succ s =>
        dsimp only [List.getElem_cons_succ]
        have hsLt : s < t.length := Nat.lt_of_succ_lt_succ hr
        constructor
        · intro h
          cases hlt : listIdxOf t x with
          | none => rw [hlt] at h; cases h
          | some s' =>
            rw [hlt] at h; dsimp only at h
            have hEq : s'.val = s := Nat.succ.inj (congrArg Fin.val (Option.some.inj h))
            have hFin : s' = ⟨s, hsLt⟩ := Fin.ext hEq
            rw [hFin] at hlt
            exact (ih hcons.2 ⟨s, hsLt⟩).1 hlt
        · intro h
          have hlt : listIdxOf t x = some ⟨s, hsLt⟩ := (ih hcons.2 ⟨s, hsLt⟩).2 h
          rw [hlt]

private def activeList (m : Nat) (P : Fin m → Bool) : List (Fin m) :=
  (List.finRange m).filter P

private theorem activeList_nodup (m : Nat) (P : Fin m → Bool) : (activeList m P).Nodup :=
  (List.nodup_finRange m).filter P

private theorem mem_activeList {m : Nat} {P : Fin m → Bool} (i : Fin m) :
    i ∈ activeList m P ↔ P i = true := by
  simp [activeList]

private def projSubList {C : Operad1} {m : Nat} (X : Fin m → C.Color) (c₀ : C.Color)
    (L : List (Fin m)) (hNodup : L.Nodup) (hAll : ∀ i ∈ L, X i = c₀) :
    C.Hom m L.length X (fun _ => c₀) :=
  C.segal_mk (listIdxOf L) X (fun _ => c₀)
    (fun r => operadCast rfl (congrArg (fun c _ => c) (hAll L[r.val] (List.getElem_mem r.isLt)))
      (C.inert X L[r.val]))
    (fun r => by
      rw [operadCast_over, C.over_inert]
      funext k
      dsimp only [finStarComp, inertProj]
      cases hidx : listIdxOf L k with
      | none =>
        have hne : k ≠ L[r.val] := fun hEq =>
          (listIdxOf_eq_none_iff L k).1 hidx (hEq ▸ List.getElem_mem r.isLt)
        rw [if_neg hne]
      | some s =>
        have hk : k = L[s.val] := (listIdxOf_eq_some_iff hNodup k s).1 hidx
        cases Decidable.em (s = r) with
        | inl hsr => subst hsr; dsimp only; rw [if_pos hk, if_pos rfl]
        | inr hsr =>
          have hne : k ≠ L[r.val] := by
            intro hEq; apply hsr
            have hidx2 : listIdxOf L k = some r := (listIdxOf_eq_some_iff hNodup k r).2 hEq
            rw [hidx] at hidx2; exact Option.some.inj hidx2
          dsimp only; rw [if_neg hne, if_neg hsr])

private def algActList {C : Operad1} (A : CAlgObj C) {m : Nat} (X : Fin m → C.Color)
    (L : List (Fin m)) (hNodup : L.Nodup) (hAll : ∀ i ∈ L, X i = A.obj ()) :
    C.Hom m 1 X (fun _ => A.obj ()) :=
  C.comp (A.map (X := fun _ => ()) (Y := fun _ => ()) (fun _ : Fin L.length => some ⟨0, Nat.zero_lt_one⟩))
    (projSubList X (A.obj ()) L hNodup hAll)

private theorem algActList_over {C : Operad1} (A : CAlgObj C) {m : Nat} (X : Fin m → C.Color)
    (L : List (Fin m)) (hNodup : L.Nodup) (hAll : ∀ i ∈ L, X i = A.obj ()) :
    C.over (algActList A X L hNodup hAll) =
      fun k => if k ∈ L then some ⟨0, Nat.zero_lt_one⟩ else none := by
  dsimp only [algActList, projSubList]
  rw [C.over_comp, A.over_map, C.over_segal_mk]
  funext k
  dsimp only [finStarComp]
  cases hidx : listIdxOf L k with
  | none =>
    have hnm : k ∉ L := (listIdxOf_eq_none_iff L k).1 hidx
    rw [if_neg hnm]
  | some r =>
    have hm : k ∈ L := (listIdxOf_eq_some_iff hNodup k r).1 hidx ▸ List.getElem_mem r.isLt
    rw [if_pos hm]

private theorem algActList_subset_map {C : Operad1} (A : CAlgObj C) {m : Nat} (X : Fin m → C.Color)
    (L₁ L₂ : List (Fin m)) (hN1 : L₁.Nodup) (hN2 : L₂.Nodup)
    (hA1 : ∀ i ∈ L₁, X i = A.obj ()) (hA2 : ∀ i ∈ L₂, X i = A.obj ())
    (hSub : ∀ i ∈ L₁, i ∈ L₂) :
    C.comp (A.map (X := fun _ => ()) (Y := fun _ => ())
        (fun t : Fin L₂.length => if L₂[t.val] ∈ L₁ then some ⟨0, Nat.zero_lt_one⟩ else none))
      (projSubList X (A.obj ()) L₂ hN2 hA2) =
      algActList A X L₁ hN1 hA1 := by
  let γ : FinStarHom L₂.length L₁.length := fun t => listIdxOf L₁ L₂[t.val]
  have hfac : C.comp (A.map (X := fun _ => ()) (Y := fun _ => ()) γ)
      (projSubList X (A.obj ()) L₂ hN2 hA2) = projSubList X (A.obj ()) L₁ hN1 hA1 := by
    apply C.segal_ext
    · dsimp only [projSubList]
      rw [C.over_comp, A.over_map, C.over_segal_mk, C.over_segal_mk]
      funext k
      dsimp only [finStarComp, γ]
      cases h2 : listIdxOf L₂ k with
      | none =>
        have hnm2 : k ∉ L₂ := (listIdxOf_eq_none_iff L₂ k).1 h2
        have hnm1 : k ∉ L₁ := fun hm1 => hnm2 (hSub k hm1)
        exact ((listIdxOf_eq_none_iff L₁ k).2 hnm1).symm
      | some t =>
        have hk : k = L₂[t.val] := (listIdxOf_eq_some_iff hN2 k t).1 h2
        dsimp only; rw [← hk]
    · intro r
      dsimp only [projSubList]
      rw [C.inert_comp_segal_mk, ← C.comp_assoc, ← A.map_inert, ← A.map_comp]
      have hmem2 : L₁[r.val] ∈ L₂ := hSub L₁[r.val] (List.getElem_mem r.isLt)
      cases ht : listIdxOf L₂ L₁[r.val] with
      | none => exact False.elim ((listIdxOf_eq_none_iff L₂ _).1 ht hmem2)
      | some t =>
        have hEq : L₁[r.val] = L₂[t.val] := (listIdxOf_eq_some_iff hN2 _ t).1 ht
        have hγr : finStarComp (inertProj L₁.length r) γ = inertProj L₂.length t := by
          funext s
          dsimp only [finStarComp, inertProj, γ]
          cases Decidable.em (s = t) with
          | inl hst =>
            subst hst; rw [if_pos rfl, ← hEq]
            have hr1 : listIdxOf L₁ L₁[r.val] = some r := (listIdxOf_eq_some_iff hN1 _ r).2 rfl
            rw [hr1]; dsimp only; rw [if_pos rfl]
          | inr hst =>
            rw [if_neg hst]
            cases h1 : listIdxOf L₁ L₂[s.val] with
            | none => rfl
            | some r' =>
              dsimp only
              cases Decidable.em (r' = r) with
              | inl hrr =>
                subst hrr
                have hs2 : L₂[s.val] = L₁[r'.val] := (listIdxOf_eq_some_iff hN1 _ r').1 h1
                rw [hEq] at hs2
                have hidx_s : listIdxOf L₂ L₂[s.val] = some s := (listIdxOf_eq_some_iff hN2 _ s).2 rfl
                have hidx_t : listIdxOf L₂ L₂[s.val] = some t := (listIdxOf_eq_some_iff hN2 _ t).2 hs2
                rw [hidx_s] at hidx_t
                exact False.elim (hst (Option.some.inj hidx_t))
              | inr hrr => rw [if_neg hrr]
        have hmap : A.map (X := fun _ => ()) (Y := fun _ => ()) (finStarComp (inertProj L₁.length r) γ) =
            C.inert (fun _ => A.obj ()) t := by
          rw [hγr, A.map_inert]
        rw [hmap, C.inert_comp_segal_mk]
        have hgen : ∀ (i₁ i₂ : Fin m) (hi : i₁ = i₂) (h1 : X i₁ = A.obj ()) (h2 : X i₂ = A.obj ()),
            operadCast rfl (congrArg (fun c _ => c) h2) (C.inert X i₂) =
              operadCast rfl (congrArg (fun c _ => c) h1) (C.inert X i₁) := by
          intro i₁ i₂ hi h1 h2; subst hi; rfl
        exact hgen L₁[r.val] L₂[t.val] hEq (hA1 _ (List.getElem_mem r.isLt)) (hA2 _ (List.getElem_mem t.isLt))
  dsimp only [algActList]
  rw [← hfac, ← C.comp_assoc, ← A.map_comp]
  congr 1; congr 1
  funext t
  dsimp only [finStarComp, γ]
  cases h1 : listIdxOf L₁ L₂[t.val] with
  | none =>
    have hnm : L₂[t.val] ∉ L₁ := (listIdxOf_eq_none_iff L₁ _).1 h1
    rw [if_neg hnm]
  | some r =>
    have hm : L₂[t.val] ∈ L₁ := (listIdxOf_eq_some_iff hN1 _ r).1 h1 ▸ List.getElem_mem r.isLt
    rw [if_pos hm]

private theorem algActList_perm {C : Operad1} (A : CAlgObj C) {m : Nat} (X : Fin m → C.Color)
    (L₁ L₂ : List (Fin m)) (hN1 : L₁.Nodup) (hN2 : L₂.Nodup)
    (hA1 : ∀ i ∈ L₁, X i = A.obj ()) (hA2 : ∀ i ∈ L₂, X i = A.obj ())
    (hSame : ∀ i, i ∈ L₁ ↔ i ∈ L₂) :
    algActList A X L₁ hN1 hA1 = algActList A X L₂ hN2 hA2 := by
  have h := algActList_subset_map A X L₁ L₂ hN1 hN2 hA1 hA2 (fun i hi => (hSame i).1 hi)
  rw [← h]
  dsimp only [algActList]
  congr 1; congr 1
  funext t
  have hm : L₂[t.val] ∈ L₁ := (hSame L₂[t.val]).2 (List.getElem_mem t.isLt)
  rw [if_pos hm]

private theorem algActList_comp_active {C : Operad1} (A : CAlgObj C) {k m : Nat}
    {W : Fin k → C.Color} {X : Fin m → C.Color} (g : C.Hom k m W X)
    (L : List (Fin m)) (hN : L.Nodup) (hA : ∀ i ∈ L, X i = A.obj ())
    (L' : List (Fin k)) (hN' : L'.Nodup) (hA' : ∀ w ∈ L', W w = A.obj ())
    (hMem : ∀ w, w ∈ L' ↔ ∃ i ∈ L, C.over g w = some i)
    (hSub : ∀ r : Fin L.length,
      ∃ (M : List (Fin k)) (hNM : M.Nodup) (hAM : ∀ w ∈ M, W w = A.obj ()),
        (∀ w, w ∈ M ↔ C.over g w = some L[r.val]) ∧
        operadCast rfl (congrArg (fun c _ => c) (hA L[r.val] (List.getElem_mem r.isLt)))
          (C.comp (C.inert X L[r.val]) g) = algActList A W M hNM hAM) :
    C.comp (algActList A X L hN hA) g = algActList A W L' hN' hA' := by
  let β : FinStarHom L'.length L.length := fun t =>
    match C.over g L'[t.val] with
    | some i => listIdxOf L i
    | none => none
  have hfac : C.comp (projSubList X (A.obj ()) L hN hA) g =
      C.comp (A.map (X := fun _ => ()) (Y := fun _ => ()) β)
        (projSubList W (A.obj ()) L' hN' hA') := by
    apply C.segal_ext
    · dsimp only [projSubList]
      rw [C.over_comp, C.over_comp, A.over_map, C.over_segal_mk, C.over_segal_mk]
      funext w
      dsimp only [finStarComp, β]
      cases hgw : C.over g w with
      | none =>
        cases hidx' : listIdxOf L' w with
        | none => rfl
        | some t =>
          have hw : w = L'[t.val] := (listIdxOf_eq_some_iff hN' w t).1 hidx'
          dsimp only; rw [← hw, hgw]
      | some i =>
        cases hidxL : listIdxOf L i with
        | none =>
          have hni : i ∉ L := (listIdxOf_eq_none_iff L i).1 hidxL
          have hnw : w ∉ L' := by
            intro hw'; obtain ⟨i', hi', hgw'⟩ := (hMem w).1 hw'
            rw [hgw] at hgw'; exact hni (Option.some.inj hgw' ▸ hi')
          dsimp only; rw [(listIdxOf_eq_none_iff L' w).2 hnw, hidxL]
        | some r =>
          have hiL : i ∈ L := (listIdxOf_eq_some_iff hN i r).1 hidxL ▸ List.getElem_mem r.isLt
          have hw' : w ∈ L' := (hMem w).2 ⟨i, hiL, hgw⟩
          cases hidx' : listIdxOf L' w with
          | none => exact False.elim ((listIdxOf_eq_none_iff L' w).1 hidx' hw')
          | some t =>
            have hw : w = L'[t.val] := (listIdxOf_eq_some_iff hN' w t).1 hidx'
            dsimp only; rw [← hw, hgw]
    · intro r
      rw [← C.comp_assoc, ← C.comp_assoc]
      dsimp only [projSubList]
      rw [C.inert_comp_segal_mk, ← A.map_inert, ← A.map_comp]
      have hc := comp_operadCast (C := C) rfl rfl (congrArg (fun c _ => c) (hA L[r.val] (List.getElem_mem r.isLt))) (C.inert X L[r.val]) g
      rw [operadCast_rfl] at hc
      rw [hc]
      obtain ⟨M, hNM, hAM, hMspec, hMeq⟩ := hSub r
      rw [hMeq]
      have hSubM : ∀ w ∈ M, w ∈ L' := fun w hw =>
        (hMem w).2 ⟨L[r.val], List.getElem_mem r.isLt, (hMspec w).1 hw⟩
      rw [← algActList_subset_map A W M L' hNM hN' hAM hA' hSubM]
      congr 1; congr 1
      funext t
      dsimp only [finStarComp, inertProj, β]
      cases hgw : C.over g L'[t.val] with
      | none =>
        have hnm : L'[t.val] ∉ M := fun hm => by
          have := (hMspec L'[t.val]).1 hm; rw [hgw] at this; cases this
        rw [if_neg hnm]
      | some i =>
        dsimp only
        cases hidx : listIdxOf L i with
        | none =>
          have hnm : L'[t.val] ∉ M := fun hm => by
            have := (hMspec L'[t.val]).1 hm; rw [hgw] at this
            have hEq := Option.some.inj this
            exact (listIdxOf_eq_none_iff L i).1 hidx (hEq ▸ List.getElem_mem r.isLt)
          dsimp only; rw [if_neg hnm]
        | some r' =>
          dsimp only
          have hi : i = L[r'.val] := (listIdxOf_eq_some_iff hN i r').1 hidx
          cases Decidable.em (r' = r) with
          | inl hrr =>
            subst hrr
            have hm : L'[t.val] ∈ M := (hMspec L'[t.val]).2 (by rw [hgw, hi])
            rw [if_pos rfl, if_pos hm]
          | inr hrr =>
            have hnm : L'[t.val] ∉ M := fun hm => by
              have hEq := Option.some.inj (hgw.symm.trans ((hMspec L'[t.val]).1 hm))
              have hidx2 : listIdxOf L i = some r := (listIdxOf_eq_some_iff hN i r).2 hEq
              rw [hidx] at hidx2; exact hrr (Option.some.inj hidx2)
            rw [if_neg hrr, if_neg hnm]
  dsimp only [algActList]
  rw [C.comp_assoc, hfac, ← C.comp_assoc, ← A.map_comp]
  congr 1; congr 1
  funext t
  dsimp only [finStarComp, β]
  obtain ⟨i, hiL, hgw⟩ := (hMem L'[t.val]).1 (List.getElem_mem t.isLt)
  rw [hgw]
  dsimp only
  cases hidx : listIdxOf L i with
  | none => exact False.elim ((listIdxOf_eq_none_iff L i).1 hidx hiL)
  | some _ => rfl


private abbrev modObj {C : Operad1} (A : CAlgObj C) (M : ModOver C A) : Bool → C.Color
  | false => A.obj ()
  | true => M.obj

private def modToCMMap1 {C : Operad1} (A : CAlgObj C) (M : ModOver C A)
    {m : Nat} {c : Fin m → Bool} {b : Bool} (u : cmOperad.Hom m 1 c (fun _ => b)) :
    C.Hom m 1 (fun i => modObj A M (c i)) (fun _ => modObj A M b) :=
  match b, u with
  | false, u =>
    let L := activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩))
    algActList A (fun i => modObj A M (c i)) L (activeList_nodup _ _) (fun i hi => by
      have hα : u.1 i = some ⟨0, Nat.zero_lt_one⟩ := of_decide_eq_true ((mem_activeList i).1 hi)
      have hci : c i = false := u.2 ⟨0, Nat.zero_lt_one⟩ i hα
      rw [hci])
  | true, u =>
    let p := findUniqueTrue u.2
    let i₀ := p.1
    let hi₀_act := p.2.1
    let hi₀_true := p.2.2
    let L := activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ i₀))
    let algPart : C.Hom m 1 (fun i => modObj A M (c i)) (fun _ => A.obj ()) :=
      algActList A (fun i => modObj A M (c i)) L (activeList_nodup _ _) (fun i hi => by
        have hpair := of_decide_eq_true ((mem_activeList i).1 hi)
        cases hci : c i with
        | false => rfl
        | true =>
          obtain ⟨j₀, _, _, huniq⟩ := u.2 ⟨0, Nat.zero_lt_one⟩
          have h1 : i = j₀ := huniq i hpair.1 hci
          have h2 : i₀ = j₀ := huniq i₀ hi₀_act hi₀_true
          exact False.elim (hpair.2 (h1.trans h2.symm)))
    let modPart : C.Hom m 1 (fun i => modObj A M (c i)) (fun _ => M.obj) :=
      operadCast rfl (congrArg (fun x _ => x) (by dsimp only [modObj]; rw [hi₀_true]))
        (C.inert (fun i => modObj A M (c i)) i₀)
    let β : FinStarHom m 2 := fun i =>
      if i = i₀ then some ⟨1, by omega⟩
      else if u.1 i = some ⟨0, Nat.zero_lt_one⟩ then some ⟨0, by omega⟩
      else none
    let toPair : C.Hom m 2 (fun i => modObj A M (c i)) (pair2 (A.obj ()) M.obj) :=
      C.segal_mk β (fun i => modObj A M (c i)) (pair2 (A.obj ()) M.obj)
        (fun j => match j with | ⟨0, _⟩ => algPart | ⟨1, _⟩ => modPart)
        (fun j => by
          match j with
          | ⟨0, _⟩ =>
            dsimp only [algPart]
            rw [algActList_over]
            funext k
            dsimp only [finStarComp, inertProj, β]
            cases Decidable.em (k = i₀) with
            | inl hki =>
              have hnm : k ∉ L := fun hm => (of_decide_eq_true ((mem_activeList k).1 hm)).2 hki
              rw [if_pos hki, if_neg hnm]; rfl
            | inr hki =>
              rw [if_neg hki]
              cases Decidable.em (u.1 k = some ⟨0, Nat.zero_lt_one⟩) with
              | inl huk =>
                have hm : k ∈ L := (mem_activeList k).2 (decide_eq_true ⟨huk, hki⟩)
                rw [if_pos huk, if_pos hm]; rfl
              | inr huk =>
                have hnm : k ∉ L := fun hm => huk (of_decide_eq_true ((mem_activeList k).1 hm)).1
                rw [if_neg huk, if_neg hnm]
          | ⟨1, _⟩ =>
            dsimp only [modPart]
            rw [operadCast_over, C.over_inert]
            funext k
            dsimp only [finStarComp, inertProj, β]
            cases Decidable.em (k = i₀) with
            | inl hki => rw [if_pos hki, if_pos hki]; rfl
            | inr hki =>
              rw [if_neg hki, if_neg hki]
              cases Decidable.em (u.1 k = some ⟨0, Nat.zero_lt_one⟩) with
              | inl huk => rw [if_pos huk]; rfl
              | inr huk => rw [if_neg huk])
    C.comp M.act toPair

private theorem modToCMMap1_over {C : Operad1} (A : CAlgObj C) (M : ModOver C A)
    {m : Nat} {c : Fin m → Bool} {b : Bool} (u : cmOperad.Hom m 1 c (fun _ => b)) :
    C.over (modToCMMap1 A M u) = u.1 := by
  cases b with
  | false =>
    dsimp only [modToCMMap1]
    rw [algActList_over]
    funext k
    cases huk : u.1 k with
    | none =>
      have hnm : k ∉ activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩)) := by
        intro hm; have := of_decide_eq_true ((mem_activeList k).1 hm); rw [huk] at this; cases this
      rw [if_neg hnm]
    | some z =>
      have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
      subst hz
      have hm : k ∈ activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩)) :=
        (mem_activeList k).2 (decide_eq_true huk)
      rw [if_pos hm]
  | true =>
    dsimp only [modToCMMap1]
    rw [C.over_comp, M.over_act, C.over_segal_mk]
    funext k
    dsimp only [finStarComp, act2]
    cases Decidable.em (k = (findUniqueTrue u.2).1) with
    | inl hki =>
      rw [if_pos hki]; dsimp only
      exact (hki ▸ (findUniqueTrue u.2).2.1).symm
    | inr hki =>
      rw [if_neg hki]
      cases huk : u.1 k with
      | none =>
        rw [if_neg (fun h => by cases h)]
      | some z =>
        have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
        subst hz
        rw [if_pos rfl]

private def modToCMMap {C : Operad1} (A : CAlgObj C) (M : ModOver C A)
    {m n : Nat} {c : Fin m → Bool} {d : Fin n → Bool} (u : cmOperad.Hom m n c d) :
    C.Hom m n (fun i => modObj A M (c i)) (fun j => modObj A M (d j)) :=
  C.segal_mk u.1 (fun i => modObj A M (c i)) (fun j => modObj A M (d j))
    (fun j => modToCMMap1 A M (cmOperad.comp (cmOperad.inert d j) u))
    (fun _ => modToCMMap1_over A M _)

private theorem modToCMMap1_inert {C : Operad1} (A : CAlgObj C) (M : ModOver C A)
    {m : Nat} (c : Fin m → Bool) (j : Fin m) :
    modToCMMap1 A M (cmOperad.inert c j) = C.inert (fun i => modObj A M (c i)) j := by
  have hgen : ∀ (b : Bool) (hb : c j = b)
      (u : cmOperad.Hom m 1 c (fun _ => b)) (hu : u.1 = inertProj m j),
      modToCMMap1 A M u =
        operadCast rfl (congrArg (fun x _ => modObj A M x) hb) (C.inert (fun i => modObj A M (c i)) j) := by
    intro b hb u hu
    cases b with
    | false =>
      dsimp only [modToCMMap1]
      have hSame : ∀ i : Fin m, i ∈ activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩)) ↔ i ∈ [j] := by
        intro i; rw [mem_activeList, decide_eq_true_eq, hu]; dsimp only [inertProj]
        cases Decidable.em (i = j) with
        | inl hij => subst hij; simp
        | inr hij => rw [if_neg hij]; simp [hij]
      have hperm := algActList_perm A (fun i => modObj A M (c i))
        (activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩))) [j]
        (activeList_nodup _ _) (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
        (fun i hi => by
          have hα := of_decide_eq_true ((mem_activeList i).1 hi)
          have hci : c i = false := u.2 ⟨0, Nat.zero_lt_one⟩ i hα
          rw [hci])
        (fun i hi => by
          have hij : i = j := List.mem_singleton.1 hi
          subst hij; rw [hb])
        hSame
      rw [hperm]
      dsimp only [algActList, projSubList]
      have hid : A.map (X := fun _ => ()) (Y := fun _ => ()) (fun _ : Fin 1 => some ⟨0, Nat.zero_lt_one⟩) =
          C.id (fun _ => A.obj ()) := by
        have heq : (fun _ : Fin 1 => some ⟨0, Nat.zero_lt_one⟩) = finStarId 1 := by
          funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl
        rw [heq]; exact A.map_id (fun _ => ())
      erw [hid, C.id_comp]
      have h1 := C.inert_comp_segal_mk (listIdxOf [j]) (fun i => modObj A M (c i)) (fun _ => A.obj ())
        (fun r => operadCast rfl (congrArg (fun x _ => x) (by
          have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 r.isLt)
          subst hr0; dsimp only [List.getElem_cons_zero]; rw [hb])) (C.inert (fun i => modObj A M (c i)) [j][r.val]))
        (by intro r; rw [operadCast_over, C.over_inert]; funext k; dsimp only [finStarComp, inertProj, listIdxOf]
            have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 r.isLt)
            subst hr0; dsimp only [List.getElem_cons_zero]
            cases Decidable.em (k = j) with
            | inl hkj => subst hkj; rw [if_pos rfl]; dsimp only; rw [if_pos rfl]
            | inr hkj => rw [if_neg hkj])
        ⟨0, Nat.zero_lt_one⟩
      erw [C.inert_one, C.id_comp] at h1
      exact h1
    | true =>
      dsimp only [modToCMMap1]
      have hi₀ : (findUniqueTrue u.2).1 = j := by
        have hact := (congrFun hu (findUniqueTrue u.2).1).symm.trans (findUniqueTrue u.2).2.1
        dsimp only [inertProj] at hact
        cases Decidable.em ((findUniqueTrue u.2).1 = j) with
        | inl heq => exact heq
        | inr hne => rw [if_neg hne] at hact; cases hact
      have hLempty : activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ (findUniqueTrue u.2).1)) = [] := by
        cases hL : activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ (findUniqueTrue u.2).1)) with
        | nil => rfl
        | cons a t =>
          have hm : a ∈ activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ (findUniqueTrue u.2).1)) := by
            rw [hL]; exact List.Mem.head t
          have hp := of_decide_eq_true ((mem_activeList a).1 hm)
          have hpa := (congrFun hu a).symm.trans hp.1
          dsimp only [inertProj] at hpa
          cases Decidable.em (a = j) with
          | inl haj => exact False.elim (hp.2 (haj.trans hi₀.symm))
          | inr haj => rw [if_neg haj] at hpa; cases hpa
      have hfactor : ∀ (toPair : C.Hom m 2 (fun i => modObj A M (c i)) (pair2 (A.obj ()) M.obj)),
          C.over toPair = (fun i => if i = j then some ⟨1, by omega⟩ else none) →
          C.comp (C.inert (pair2 (A.obj ()) M.obj) ⟨0, by omega⟩) toPair =
            C.comp (A.map (fun i : Fin 0 => Fin.elim0 i))
              (C.segal_mk (fun _ : Fin m => none) (fun i => modObj A M (c i)) (fun _ : Fin 0 => A.obj ())
                (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)) →
          C.comp (C.inert (pair2 (A.obj ()) M.obj) ⟨1, by omega⟩) toPair =
            operadCast rfl (congrArg (fun x _ => modObj A M x) hb) (C.inert (fun i => modObj A M (c i)) j) →
          C.comp M.act toPair =
            operadCast rfl (congrArg (fun x _ => modObj A M x) hb) (C.inert (fun i => modObj A M (c i)) j) := by
        intro toPair hov h0 h1
        let eUnit : C.Hom 1 2 (fun _ => M.obj) (pair2 (A.obj ()) M.obj) :=
          C.segal_mk (fun _ => some ⟨1, by omega⟩) (fun _ => M.obj) (pair2 (A.obj ()) M.obj)
            (fun r => match r with
              | ⟨0, _⟩ => C.comp (A.map (fun i : Fin 0 => Fin.elim0 i))
                (C.segal_mk (fun _ : Fin 1 => none) (fun _ => M.obj) (fun _ : Fin 0 => A.obj ())
                  (fun k => Fin.elim0 k) (fun k => Fin.elim0 k))
              | ⟨1, _⟩ => C.id (fun _ => M.obj))
            (fun r => by
              match r with
              | ⟨0, _⟩ => dsimp only; erw [C.over_comp, A.over_map, C.over_segal_mk]; funext ⟨z, hz⟩; have hz0 := Nat.lt_one_iff.1 hz; subst hz0; rfl
              | ⟨1, _⟩ => dsimp only; erw [C.over_id]; funext ⟨z, hz⟩; have hz0 := Nat.lt_one_iff.1 hz; subst hz0; rfl)
        have htp : toPair = C.comp eUnit
            (operadCast rfl (congrArg (fun x _ => modObj A M x) hb) (C.inert (fun i => modObj A M (c i)) j)) := by
          apply C.segal_ext
          · rw [hov, C.over_comp, operadCast_over, C.over_inert]
            dsimp only [eUnit]; rw [C.over_segal_mk]
            funext k; dsimp only [finStarComp, inertProj]
            cases Decidable.em (k = j) with
            | inl hkj => rw [if_pos hkj, if_pos hkj]
            | inr hkj => rw [if_neg hkj, if_neg hkj]
          · intro ⟨r, hr⟩
            rw [← C.comp_assoc]; dsimp only [eUnit]; rw [C.inert_comp_segal_mk]
            match r, hr with
            | 0, _ =>
              rw [h0, C.comp_assoc]
              congr 1; apply C.segal_ext
              · rw [C.over_comp, C.over_segal_mk, C.over_segal_mk, operadCast_over, C.over_inert]
                funext k; dsimp only [finStarComp, inertProj]
                cases Decidable.em (k = j) with
                | inl hkj => rw [if_pos hkj]
                | inr hkj => rw [if_neg hkj]
              · intro k; exact Fin.elim0 k
            | 1, _ => rw [h1, C.id_comp]
        rw [htp, ← C.comp_assoc]; dsimp only [eUnit]; erw [M.unit_act, C.id_comp]
      apply hfactor
      · rw [C.over_segal_mk]
        funext k
        have hk : u.1 k = inertProj m j k := congrFun hu k
        simp [hi₀, hk, inertProj]
        cases Decidable.em (k = j) with | inl h => simp [h] | inr h => simp [h]
      · rw [C.inert_comp_segal_mk]
        have hperm := algActList_perm A (fun i => modObj A M (c i))
          (activeList m (fun i => decide (u.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ (findUniqueTrue u.2).1))) []
          (activeList_nodup _ _) List.nodup_nil
          (fun i hi => by
            have hp := of_decide_eq_true ((mem_activeList i).1 hi)
            cases hci : c i with
            | false => rfl
            | true =>
              obtain ⟨j₀, _, _, huniq⟩ := u.2 ⟨0, Nat.zero_lt_one⟩
              exact False.elim (hp.2 ((huniq i hp.1 hci).trans (huniq _ (findUniqueTrue u.2).2.1 (findUniqueTrue u.2).2.2).symm)))
          (fun _ hi => by cases hi)
          (fun i => by rw [hLempty])
        erw [hperm]; dsimp only [algActList, projSubList]
        congr 1
        · congr 1; funext k; exact Fin.elim0 k
        · apply C.segal_ext
          · erw [C.over_segal_mk, C.over_segal_mk]; funext _; rfl
          · intro k; exact Fin.elim0 k
      · rw [C.inert_comp_segal_mk]
        have hcast : ∀ (i₁ i₂ : Fin m) (hi : i₁ = i₂) (h1 : modObj A M (c i₁) = M.obj) (h2 : modObj A M (c i₂) = M.obj),
            operadCast rfl (congrArg (fun x _ => x) h1) (C.inert (fun i => modObj A M (c i)) i₁) =
              operadCast rfl (congrArg (fun x _ => x) h2) (C.inert (fun i => modObj A M (c i)) i₂) := by
          intro i₁ i₂ hi _ _; subst hi; rfl
        exact hcast (findUniqueTrue u.2).1 j hi₀ (by dsimp only [modObj]; rw [(findUniqueTrue u.2).2.2]) (by dsimp only [modObj]; rw [hb])
  have h := hgen (c j) rfl (cmOperad.inert c j) rfl
  rw [operadCast_rfl] at h
  exact h


private theorem modToCMMap_comp {C : Operad1} (A : CAlgObj C) (M : ModOver C A)
    {k m n : Nat} {c : Fin k → Bool} {d : Fin m → Bool} {e : Fin n → Bool}
    (v : cmOperad.Hom m n d e) (u : cmOperad.Hom k m c d) :
    modToCMMap A M (cmOperad.comp v u) = C.comp (modToCMMap A M v) (modToCMMap A M u) := by
  apply C.segal_ext
  · dsimp only [modToCMMap]
    erw [C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]; rfl
  · intro j
    rw [← C.comp_assoc]
    dsimp only [modToCMMap]
    erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
    have hcomp : cmOperad.comp (cmOperad.inert e j) (cmOperad.comp v u) =
        cmOperad.comp (cmOperad.comp (cmOperad.inert e j) v) u :=
      (cmOperad.comp_assoc (cmOperad.inert e j) v u).symm
    rw [hcomp]
    have h1 : ∀ (b : Bool) (w : cmOperad.Hom m 1 d (fun _ => b)),
        modToCMMap1 A M (cmOperad.comp w u) =
          C.comp (modToCMMap1 A M w) (modToCMMap A M u) := by
      intro b w
      cases b with
      | false =>
      have hw : ∀ (w' : cmOperad.Hom m 1 d (fun _ => false)),
          modToCMMap1 A M (cmOperad.comp w' u) =
            C.comp (modToCMMap1 A M w') (modToCMMap A M u) := by
        intro w'
        dsimp only [modToCMMap1]
        symm
        apply algActList_comp_active A (modToCMMap A M u)
        · intro x
          rw [mem_activeList, decide_eq_true_eq]
          dsimp only [modToCMMap]; erw [C.over_segal_mk]
          constructor
          · intro hx
            dsimp only [cmOperad, finStarComp] at hx
            cases hux : u.1 x with
            | none => rw [hux] at hx; cases hx
            | some i =>
              rw [hux] at hx
              exact ⟨i, (mem_activeList i).2 (decide_eq_true hx), rfl⟩
          · rintro ⟨i, hi, hux⟩
            have hwi : w'.1 i = some ⟨0, Nat.zero_lt_one⟩ := of_decide_eq_true ((mem_activeList i).1 hi)
            dsimp only [cmOperad, finStarComp]; rw [hux]; exact hwi
        · intro r
          let L := activeList m (fun i => decide (w'.1 i = some ⟨0, Nat.zero_lt_one⟩))
          let i := L[r.val]
          have hiL : i ∈ L := List.getElem_mem r.isLt
          have hwi : w'.1 i = some ⟨0, Nat.zero_lt_one⟩ := of_decide_eq_true ((mem_activeList i).1 hiL)
          have hdi : d i = false := w'.2 ⟨0, Nat.zero_lt_one⟩ i hwi
          let u_i := cmOperad.comp (cmOperad.inert d i) u
          let M_i := activeList k (fun x => decide (u.1 x = some i))
          refine ⟨M_i, activeList_nodup _ _, (fun x hx => by
            have hux : u.1 x = some i := of_decide_eq_true ((mem_activeList x).1 hx)
            have hcx : c x = false := by
              have hci := u.2 i; rw [hdi] at hci; exact hci x hux
            rw [hcx]), (fun x => by
              rw [mem_activeList, decide_eq_true_eq]
              dsimp only [modToCMMap]; erw [C.over_segal_mk]), ?_⟩
          dsimp only [modToCMMap]; erw [C.inert_comp_segal_mk]
          have hgen : ∀ (b : Bool) (hb : b = false) (ui : cmOperad.Hom k 1 c (fun _ => b))
              (hui : ui.1 = finStarComp (inertProj m i) u.1)
              (hEq : modObj A M b = A.obj ()),
              operadCast rfl (congrArg (fun z _ => z) hEq) (modToCMMap1 A M ui) =
                algActList A (fun x => modObj A M (c x)) M_i (activeList_nodup _ _) (fun x hx => by
                  have hux : u.1 x = some i := of_decide_eq_true ((mem_activeList x).1 hx)
                  have hcx : c x = false := by have hci := u.2 i; rw [hdi] at hci; exact hci x hux
                  rw [hcx]) := by
            intro b hb ui hui hEq
            subst hb
            rw [operadCast_rfl]
            dsimp only [modToCMMap1]
            apply algActList_perm
            intro x
            rw [mem_activeList, mem_activeList, decide_eq_true_eq, decide_eq_true_eq, hui]
            dsimp only [finStarComp, inertProj]
            cases hux : u.1 x with
            | none => simp
            | some i' =>
              dsimp only
              cases Decidable.em (i' = i) with
              | inl heq => subst heq; simp
              | inr hne => rw [if_neg hne]; simp [hne]
          exact hgen (d i) hdi (cmOperad.comp (cmOperad.inert d i) u) rfl (by dsimp only [modObj]; rw [hdi])
      exact hw w
      | true =>
      have hw : ∀ (w' : cmOperad.Hom m 1 d (fun _ => true)),
          modToCMMap1 A M (cmOperad.comp w' u) =
            C.comp (modToCMMap1 A M w') (modToCMMap A M u) := by
        intro w'
        let pj := findUniqueTrue w'.2
        let j₀ := pj.1
        have hj₀_act : w'.1 j₀ = some ⟨0, Nat.zero_lt_one⟩ := pj.2.1
        have hj₀_true : d j₀ = true := pj.2.2
        let L_w := activeList m (fun i => decide (w'.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ j₀))
        have hLw_all : ∀ i ∈ L_w, modObj A M (d i) = A.obj () := fun i hi => by
          have hp := of_decide_eq_true ((mem_activeList i).1 hi)
          cases hdi : d i with
          | false => rfl
          | true =>
            obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
            exact False.elim (hp.2 ((huniq i hp.1 hdi).trans (huniq j₀ hj₀_act hj₀_true).symm))
        let pwu := findUniqueTrue (cmOperad.comp w' u).2
        let i₀ := pwu.1
        have hi₀_act : (cmOperad.comp w' u).1 i₀ = some ⟨0, Nat.zero_lt_one⟩ := pwu.2.1
        have hi₀_true : c i₀ = true := pwu.2.2
        have hui₀ : u.1 i₀ = some j₀ := by
          dsimp only [cmOperad, finStarComp] at hi₀_act
          cases h : u.1 i₀ with
          | none => rw [h] at hi₀_act; cases hi₀_act
          | some j' =>
            rw [h] at hi₀_act
            cases hdj' : d j' with
            | false =>
              have hci := u.2 j'; rw [hdj'] at hci
              have := hci i₀ h; rw [hi₀_true] at this; cases this
            | true =>
              obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
              rw [(huniq j' hi₀_act hdj').trans (huniq j₀ hj₀_act hj₀_true).symm]
        let L₁ := activeList k (fun x => decide (∃ i ∈ L_w, u.1 x = some i))
        have hL1_all : ∀ x ∈ L₁, modObj A M (c x) = A.obj () := fun x hx => by
          obtain ⟨i, hiL, hux⟩ := of_decide_eq_true ((mem_activeList x).1 hx)
          have hdi : d i = false := by
            have hp := of_decide_eq_true ((mem_activeList i).1 hiL)
            cases hd : d i with
            | false => rfl
            | true =>
              obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
              exact False.elim (hp.2 ((huniq i hp.1 hd).trans (huniq j₀ hj₀_act hj₀_true).symm))
          have hcx : c x = false := by have h := u.2 i; rw [hdi] at h; exact h x hux
          rw [hcx]
        let L₂ := activeList k (fun x => decide (u.1 x = some j₀ ∧ x ≠ i₀))
        have hL2_all : ∀ x ∈ L₂, modObj A M (c x) = A.obj () := fun x hx => by
          have hp := of_decide_eq_true ((mem_activeList x).1 hx)
          cases hcx : c x with
          | false => rfl
          | true =>
            have hu2 := u.2 j₀; rw [hj₀_true] at hu2
            obtain ⟨r₀, _, _, huniq⟩ := hu2
            exact False.elim (hp.2 ((huniq x hp.1 hcx).trans (huniq i₀ hui₀ hi₀_true).symm))
        let L_wu := activeList k (fun x => decide ((cmOperad.comp w' u).1 x = some ⟨0, Nat.zero_lt_one⟩ ∧ x ≠ i₀))
        have hLwu_all : ∀ x ∈ L_wu, modObj A M (c x) = A.obj () := fun x hx => by
          have hp := of_decide_eq_true ((mem_activeList x).1 hx)
          cases hcx : c x with
          | false => rfl
          | true =>
            obtain ⟨r₀, _, _, huniq⟩ := (cmOperad.comp w' u).2 ⟨0, Nat.zero_lt_one⟩
            exact False.elim (hp.2 ((huniq x hp.1 hcx).trans (huniq i₀ hi₀_act hi₀_true).symm))
        let γ : FinStarHom k 3 := fun x =>
          if x = i₀ then some ⟨2, by omega⟩
          else if u.1 x = some j₀ then some ⟨1, by omega⟩
          else if x ∈ L₁ then some ⟨0, by omega⟩
          else none
        let toTriple : C.Hom k 3 (fun x => modObj A M (c x)) (triple3 (A.obj ()) M.obj) :=
          C.segal_mk γ (fun x => modObj A M (c x)) (triple3 (A.obj ()) M.obj)
            (fun r => match r with
              | ⟨0, _⟩ => algActList A (fun x => modObj A M (c x)) L₁ (activeList_nodup _ _) hL1_all
              | ⟨1, _⟩ => algActList A (fun x => modObj A M (c x)) L₂ (activeList_nodup _ _) hL2_all
              | ⟨2, _⟩ => operadCast rfl (congrArg (fun z _ => z) (show modObj A M (c i₀) = M.obj by dsimp only [modObj]; rw [hi₀_true]))
                  (C.inert (fun x => modObj A M (c x)) i₀))
            (fun r => by
              match r with
              | ⟨0, _⟩ =>
                dsimp only; rw [algActList_over]; funext x
                dsimp only [finStarComp, inertProj, γ]
                cases Decidable.em (x = i₀) with
                | inl hxi =>
                  have hnm : x ∉ L₁ := fun hm => by
                    obtain ⟨i, hiL, hux⟩ := of_decide_eq_true ((mem_activeList x).1 hm)
                    rw [hxi, hui₀] at hux
                    exact (of_decide_eq_true ((mem_activeList i).1 hiL)).2 (Option.some.inj hux).symm
                  rw [if_pos hxi, if_neg hnm]; rfl
                | inr hxi =>
                  rw [if_neg hxi]
                  cases Decidable.em (u.1 x = some j₀) with
                  | inl hux =>
                    have hnm : x ∉ L₁ := fun hm => by
                      obtain ⟨i, hiL, hux'⟩ := of_decide_eq_true ((mem_activeList x).1 hm)
                      rw [hux] at hux'
                      exact (of_decide_eq_true ((mem_activeList i).1 hiL)).2 (Option.some.inj hux').symm
                    rw [if_pos hux, if_neg hnm]; rfl
                  | inr hux =>
                    rw [if_neg hux]
                    cases Decidable.em (x ∈ L₁) with
                    | inl hm => rw [if_pos hm, if_pos hm]; rfl
                    | inr hm => rw [if_neg hm, if_neg hm]
              | ⟨1, _⟩ =>
                dsimp only; rw [algActList_over]; funext x
                dsimp only [finStarComp, inertProj, γ]
                cases Decidable.em (x = i₀) with
                | inl hxi =>
                  have hnm : x ∉ L₂ := fun hm => (of_decide_eq_true ((mem_activeList x).1 hm)).2 hxi
                  rw [if_pos hxi, if_neg hnm]; rfl
                | inr hxi =>
                  rw [if_neg hxi]
                  cases Decidable.em (u.1 x = some j₀) with
                  | inl hux =>
                    have hm : x ∈ L₂ := (mem_activeList x).2 (decide_eq_true ⟨hux, hxi⟩)
                    rw [if_pos hux, if_pos hm]; rfl
                  | inr hux =>
                    have hnm : x ∉ L₂ := fun hm => hux (of_decide_eq_true ((mem_activeList x).1 hm)).1
                    rw [if_neg hux, if_neg hnm]
                    cases Decidable.em (x ∈ L₁) with
                    | inl hm1 => rw [if_pos hm1]; rfl
                    | inr hm1 => rw [if_neg hm1]
              | ⟨2, _⟩ =>
                dsimp only; rw [operadCast_over, C.over_inert]; funext x
                dsimp only [finStarComp, inertProj, γ]
                cases Decidable.em (x = i₀) with
                | inl hxi => rw [if_pos hxi, if_pos hxi]; rfl
                | inr hxi =>
                  rw [if_neg hxi, if_neg hxi]
                  cases Decidable.em (u.1 x = some j₀) with
                  | inl hux => rw [if_pos hux]; rfl
                  | inr hux =>
                    rw [if_neg hux]
                    cases Decidable.em (x ∈ L₁) with
                    | inl hm1 => rw [if_pos hm1]; rfl
                    | inr hm1 => rw [if_neg hm1])
        -- Now connect via M.assoc_act
        let leftStep : C.Hom 3 2 (triple3 (A.obj ()) M.obj) (pair2 (A.obj ()) M.obj) :=
          C.segal_mk (fun i => if i.val = 2 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩)
            (triple3 (A.obj ()) M.obj) (pair2 (A.obj ()) M.obj)
            (fun j => match j with
              | ⟨0, _⟩ => C.comp (A.map act2)
                (C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
                  (triple3 (A.obj ()) M.obj) (fun _ : Fin 2 => A.obj ())
                  (fun k => match k with
                    | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨0, by omega⟩
                    | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨1, by omega⟩)
                  (fun k => by match k with
                    | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                    | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl))
              | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨2, by omega⟩)
            (fun j => by match j with
              | ⟨0, _⟩ => dsimp only; erw [C.over_comp, A.over_map, C.over_segal_mk]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
              | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
        let rightStep : C.Hom 3 2 (triple3 (A.obj ()) M.obj) (pair2 (A.obj ()) M.obj) :=
          C.segal_mk (fun i => if i.val = 0 then some ⟨0, by omega⟩ else some ⟨1, by omega⟩)
            (triple3 (A.obj ()) M.obj) (pair2 (A.obj ()) M.obj)
            (fun j => match j with
              | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨0, by omega⟩
              | ⟨1, _⟩ => C.comp M.act
                (C.segal_mk (fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none)
                  (triple3 (A.obj ()) M.obj) (pair2 (A.obj ()) M.obj)
                  (fun k => match k with
                    | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨1, by omega⟩
                    | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨2, by omega⟩)
                  (fun k => by match k with
                    | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                    | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)))
            (fun j => by match j with
              | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
              | ⟨1, _⟩ => dsimp only; erw [C.over_comp, M.over_act, C.over_segal_mk]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
        dsimp only [modToCMMap1]
        rw [C.comp_assoc]
        have hLHS : C.comp leftStep toTriple =
            C.segal_mk (fun x => if x = i₀ then some ⟨1, by omega⟩ else if (cmOperad.comp w' u).1 x = some ⟨0, Nat.zero_lt_one⟩ then some ⟨0, by omega⟩ else none)
              (fun x => modObj A M (c x)) (pair2 (A.obj ()) M.obj)
              (fun b => match b with
                | ⟨0, _⟩ => algActList A (fun x => modObj A M (c x)) L_wu (activeList_nodup _ _) hLwu_all
                | ⟨1, _⟩ => operadCast rfl (congrArg (fun z _ => z) (show modObj A M (c i₀) = M.obj by dsimp only [modObj]; rw [hi₀_true]))
                    (C.inert (fun x => modObj A M (c x)) i₀))
              (by
                intro b; match b with
                | ⟨0, _⟩ =>
                  dsimp only; rw [algActList_over]; funext x; dsimp only [finStarComp, inertProj]
                  cases Decidable.em (x = i₀) with
                  | inl hxi =>
                    have hnm : x ∉ L_wu := fun hm => (of_decide_eq_true ((mem_activeList x).1 hm)).2 hxi
                    rw [if_pos hxi, if_neg hnm]; rfl
                  | inr hxi =>
                    rw [if_neg hxi]
                    cases Decidable.em ((cmOperad.comp w' u).1 x = some ⟨0, Nat.zero_lt_one⟩) with
                    | inl hact => rw [if_pos hact, if_pos ((mem_activeList x).2 (decide_eq_true ⟨hact, hxi⟩))]; rfl
                    | inr hact =>
                      have hnm : x ∉ L_wu := fun hm => hact (of_decide_eq_true ((mem_activeList x).1 hm)).1
                      rw [if_neg hact, if_neg hnm]
                | ⟨1, _⟩ =>
                  dsimp only; rw [operadCast_over, C.over_inert]; funext x; dsimp only [finStarComp, inertProj]
                  cases Decidable.em (x = i₀) with
                  | inl hxi => rw [if_pos hxi, if_pos hxi]; rfl
                  | inr hxi =>
                    rw [if_neg hxi, if_neg hxi]
                    cases Decidable.em ((cmOperad.comp w' u).1 x = some ⟨0, Nat.zero_lt_one⟩) with
                    | inl hact => rw [if_pos hact]; rfl
                    | inr hact => rw [if_neg hact]) := by
          apply C.segal_ext
          · dsimp only [leftStep, toTriple]
            rw [C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
            funext x; dsimp only [finStarComp, γ]
            cases Decidable.em (x = i₀) with
            | inl hxi => rw [if_pos hxi, if_pos hxi]; rfl
            | inr hxi =>
              rw [if_neg hxi, if_neg hxi]
              cases hux : u.1 x with
              | none =>
                have hnm1 : x ∉ L₁ := fun hm => by
                  obtain ⟨_, _, h⟩ := of_decide_eq_true ((mem_activeList x).1 hm); rw [hux] at h; cases h
                have hne : (cmOperad.comp w' u).1 x ≠ some ⟨0, Nat.zero_lt_one⟩ := by
                  dsimp only [cmOperad, finStarComp]; rw [hux]; intro h; cases h
                rw [if_neg (fun h => by cases h), if_neg hnm1, if_neg hne]
              | some i =>
                cases Decidable.em (i = j₀) with
                | inl hij =>
                  subst hij
                  have hact : (cmOperad.comp w' u).1 x = some ⟨0, Nat.zero_lt_one⟩ := by
                    dsimp only [cmOperad, finStarComp]; rw [hux]; exact hj₀_act
                  rw [if_pos rfl, if_pos hact]; rfl
                | inr hij =>
                  rw [if_neg (fun h => hij (Option.some.inj h))]
                  cases Decidable.em (w'.1 i = some ⟨0, Nat.zero_lt_one⟩) with
                  | inl hwi =>
                    have hm1 : x ∈ L₁ := (mem_activeList x).2 (decide_eq_true ⟨i, (mem_activeList i).2 (decide_eq_true ⟨hwi, hij⟩), hux⟩)
                    have hact : (cmOperad.comp w' u).1 x = some ⟨0, Nat.zero_lt_one⟩ := by
                      dsimp only [cmOperad, finStarComp]; rw [hux]; exact hwi
                    rw [if_pos hm1, if_pos hact]; rfl
                  | inr hwi =>
                    have hnm1 : x ∉ L₁ := fun hm => by
                      obtain ⟨i', hi', hux'⟩ := of_decide_eq_true ((mem_activeList x).1 hm)
                      rw [hux] at hux'; have heq := Option.some.inj hux'; subst heq
                      exact hwi (of_decide_eq_true ((mem_activeList i).1 hi')).1
                    have hact : (cmOperad.comp w' u).1 x ≠ some ⟨0, Nat.zero_lt_one⟩ := by
                      dsimp only [cmOperad, finStarComp]; rw [hux]; exact hwi
                    rw [if_neg hnm1, if_neg hact]
          · intro ⟨b, hb⟩
            rw [← C.comp_assoc]
            match b, hb with
            | 0, _ =>
              have h01 : C.comp (C.inert (pair2 (A.obj ()) M.obj) ⟨0, by omega⟩) leftStep =
                  algActList A (triple3 (A.obj ()) M.obj) [⟨0, by omega⟩, ⟨1, by omega⟩]
                    (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> rfl) := by
                dsimp only [leftStep]; erw [C.inert_comp_segal_mk]
                dsimp only [algActList, projSubList]
                congr 1
                apply C.segal_ext
                · erw [C.over_segal_mk, C.over_segal_mk]
                  funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                · intro ⟨r, hr⟩
                  erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
                  match r, hr with | 0, _ => rfl | 1, _ => rfl
              erw [h01, C.inert_comp_segal_mk]
              apply algActList_comp_active A toTriple
              · intro x
                rw [mem_activeList, decide_eq_true_eq]
                dsimp only [toTriple]; rw [C.over_segal_mk]
                constructor
                · rintro ⟨hact, hxi⟩
                  dsimp only [cmOperad, finStarComp] at hact
                  cases hux : u.1 x with
                  | none => rw [hux] at hact; cases hact
                  | some i =>
                    rw [hux] at hact
                    cases Decidable.em (i = j₀) with
                    | inl hij =>
                      subst hij
                      refine ⟨⟨1, by omega⟩, by simp, ?_⟩
                      dsimp only [γ]; rw [if_neg hxi, if_pos hux]
                    | inr hij =>
                      have hm1 : x ∈ L₁ := (mem_activeList x).2 (decide_eq_true ⟨i, (mem_activeList i).2 (decide_eq_true ⟨hact, hij⟩), hux⟩)
                      refine ⟨⟨0, by omega⟩, by simp, ?_⟩
                      dsimp only [γ]; rw [if_neg hxi, if_neg (fun h => hij (Option.some.inj (hux.symm.trans h))), if_pos hm1]
                · rintro ⟨r, hr, hγx⟩
                  dsimp only [γ] at hγx
                  cases Decidable.em (x = i₀) with
                  | inl hxi =>
                    rw [if_pos hxi] at hγx
                    have hr2 := Option.some.inj hγx
                    simp at hr; rcases hr with rfl | rfl <;> cases hr2
                  | inr hxi =>
                    rw [if_neg hxi] at hγx
                    cases Decidable.em (u.1 x = some j₀) with
                    | inl hux =>
                      refine ⟨?_, hxi⟩
                      dsimp only [cmOperad, finStarComp]; rw [hux]; exact hj₀_act
                    | inr hux =>
                      rw [if_neg hux] at hγx
                      cases Decidable.em (x ∈ L₁) with
                      | inl hm1 =>
                        obtain ⟨i, hiL, hux'⟩ := of_decide_eq_true ((mem_activeList x).1 hm1)
                        have hwi := (of_decide_eq_true ((mem_activeList i).1 hiL)).1
                        refine ⟨?_, hxi⟩
                        dsimp only [cmOperad, finStarComp]; rw [hux']; exact hwi
                      | inr hm1 => rw [if_neg hm1] at hγx; cases hγx
              · intro ⟨r, hr⟩
                match r, hr with
                | 0, _ =>
                  refine ⟨L₁, activeList_nodup _ _, hL1_all, (fun x => by
                    dsimp only [toTriple]; rw [C.over_segal_mk]; dsimp only [γ]
                    cases Decidable.em (x = i₀) with
                    | inl hxi =>
                      rw [if_pos hxi]
                      have hnm : x ∉ L₁ := fun hm => by
                        obtain ⟨i, hiL, hux⟩ := of_decide_eq_true ((mem_activeList x).1 hm)
                        rw [hxi, hui₀] at hux
                        exact (of_decide_eq_true ((mem_activeList i).1 hiL)).2 (Option.some.inj hux).symm
                      simp [hnm]
                    | inr hxi =>
                      rw [if_neg hxi]
                      cases Decidable.em (u.1 x = some j₀) with
                      | inl hux =>
                        rw [if_pos hux]
                        have hnm : x ∉ L₁ := fun hm => by
                          obtain ⟨i, hiL, hux'⟩ := of_decide_eq_true ((mem_activeList x).1 hm)
                          rw [hux] at hux'
                          exact (of_decide_eq_true ((mem_activeList i).1 hiL)).2 (Option.some.inj hux').symm
                        simp [hnm]
                      | inr hux =>
                        rw [if_neg hux]
                        cases Decidable.em (x ∈ L₁) with
                        | inl hm1 => rw [if_pos hm1]; simp [hm1]
                        | inr hm1 => rw [if_neg hm1]; simp [hm1]), ?_⟩
                  dsimp only [toTriple, List.getElem_cons_zero, List.getElem_cons_succ]; erw [C.inert_comp_segal_mk, operadCast_rfl]
                | 1, _ =>
                  refine ⟨L₂, activeList_nodup _ _, hL2_all, (fun x => by
                    dsimp only [toTriple]; rw [C.over_segal_mk]; dsimp only [γ]
                    rw [mem_activeList, decide_eq_true_eq]
                    cases Decidable.em (x = i₀) with
                    | inl hxi => rw [if_pos hxi]; simp [hxi]
                    | inr hxi =>
                      rw [if_neg hxi]
                      cases Decidable.em (u.1 x = some j₀) with
                      | inl hux => rw [if_pos hux]; simp [hux, hxi]
                      | inr hux =>
                        rw [if_neg hux]
                        cases Decidable.em (x ∈ L₁) with
                        | inl hm1 => rw [if_pos hm1]; simp [hux]
                        | inr hm1 => rw [if_neg hm1]; simp [hux]), ?_⟩
                  dsimp only [toTriple, List.getElem_cons_zero, List.getElem_cons_succ]; erw [C.inert_comp_segal_mk, operadCast_rfl]
            | 1, _ =>
              dsimp only [leftStep]; rw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
              dsimp only [toTriple, List.getElem_cons_zero, List.getElem_cons_succ]; erw [C.inert_comp_segal_mk]
        have hRHS : C.comp rightStep toTriple =
            C.comp
              (C.segal_mk (fun i => if i = j₀ then some ⟨1, by omega⟩ else if w'.1 i = some ⟨0, Nat.zero_lt_one⟩ then some ⟨0, by omega⟩ else none)
                (fun i => modObj A M (d i)) (pair2 (A.obj ()) M.obj)
                (fun b => match b with
                  | ⟨0, _⟩ => algActList A (fun i => modObj A M (d i)) L_w (activeList_nodup _ _) hLw_all
                  | ⟨1, _⟩ => operadCast rfl (congrArg (fun z _ => z) (show modObj A M (d j₀) = M.obj by dsimp only [modObj]; rw [hj₀_true]))
                      (C.inert (fun i => modObj A M (d i)) j₀))
                (by
                  intro b; match b with
                  | ⟨0, _⟩ =>
                    dsimp only; rw [algActList_over]; funext i; dsimp only [finStarComp, inertProj]
                    cases Decidable.em (i = j₀) with
                    | inl hij =>
                      have hnm : i ∉ L_w := fun hm => (of_decide_eq_true ((mem_activeList i).1 hm)).2 hij
                      rw [if_pos hij, if_neg hnm]; rfl
                    | inr hij =>
                      rw [if_neg hij]
                      cases Decidable.em (w'.1 i = some ⟨0, Nat.zero_lt_one⟩) with
                      | inl hwi => rw [if_pos hwi, if_pos ((mem_activeList i).2 (decide_eq_true ⟨hwi, hij⟩))]; rfl
                      | inr hwi =>
                        have hnm : i ∉ L_w := fun hm => hwi (of_decide_eq_true ((mem_activeList i).1 hm)).1
                        rw [if_neg hwi, if_neg hnm]
                  | ⟨1, _⟩ =>
                    dsimp only; rw [operadCast_over, C.over_inert]; funext i; dsimp only [finStarComp, inertProj]
                    cases Decidable.em (i = j₀) with
                    | inl hij => rw [if_pos hij, if_pos hij]; rfl
                    | inr hij =>
                      rw [if_neg hij, if_neg hij]
                      cases Decidable.em (w'.1 i = some ⟨0, Nat.zero_lt_one⟩) with
                      | inl hwi => rw [if_pos hwi]; rfl
                      | inr hwi => rw [if_neg hwi]))
              (modToCMMap A M u) := by
          apply C.segal_ext
          · erw [C.over_comp, C.over_comp]
            dsimp only [rightStep, toTriple, modToCMMap]
            erw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
            funext x; dsimp only [finStarComp, γ]
            cases hux : u.1 x with
            | none =>
              have hxi : x ≠ i₀ := fun h => by rw [h, hui₀] at hux; cases hux
              have hnm1 : x ∉ L₁ := fun hm => by
                obtain ⟨_, _, h⟩ := of_decide_eq_true ((mem_activeList x).1 hm); rw [hux] at h; cases h
              rw [if_neg hxi, if_neg (fun h => by cases h), if_neg hnm1]
            | some i =>
              dsimp only
              cases Decidable.em (i = j₀) with
              | inl hij =>
                subst hij
                rw [if_pos rfl]
                cases Decidable.em (x = i₀) with
                | inl hxi => rw [if_pos hxi, if_pos rfl]; rfl
                | inr hxi => rw [if_neg hxi, if_pos rfl]; rfl
              | inr hij =>
                have hxi : x ≠ i₀ := fun h => by rw [h, hui₀] at hux; exact hij (Option.some.inj hux).symm
                rw [if_neg hxi, if_neg (fun h => hij (Option.some.inj h)), if_neg hij]
                cases Decidable.em (w'.1 i = some ⟨0, Nat.zero_lt_one⟩) with
                | inl hwi =>
                  have hm1 : x ∈ L₁ := (mem_activeList x).2 (decide_eq_true ⟨i, (mem_activeList i).2 (decide_eq_true ⟨hwi, hij⟩), hux⟩)
                  rw [if_pos hm1, if_pos hwi]; rfl
                | inr hwi =>
                  have hnm1 : x ∉ L₁ := fun hm => by
                    obtain ⟨i', hi', hux'⟩ := of_decide_eq_true ((mem_activeList x).1 hm)
                    rw [hux] at hux'; have heq := Option.some.inj hux'; subst heq
                    exact hwi (of_decide_eq_true ((mem_activeList i).1 hi')).1
                  rw [if_neg hnm1, if_neg hwi]
          · intro ⟨b, hb⟩
            rw [← C.comp_assoc, ← C.comp_assoc]; dsimp only [rightStep]
            erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
            match b, hb with
            | 0, _ =>
              dsimp only [toTriple]; rw [C.inert_comp_segal_mk]
              symm
              apply algActList_comp_active A (modToCMMap A M u)
              · intro x; rw [mem_activeList, decide_eq_true_eq]
                dsimp only [modToCMMap]; erw [C.over_segal_mk]
              · intro r
                let i := L_w[r.val]
                have hiL : i ∈ L_w := List.getElem_mem r.isLt
                have hdi : d i = false := by
                  have hp := of_decide_eq_true ((mem_activeList i).1 hiL)
                  cases hd : d i with
                  | false => rfl
                  | true =>
                    obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
                    exact False.elim (hp.2 ((huniq i hp.1 hd).trans (huniq j₀ hj₀_act hj₀_true).symm))
                let M_i := activeList k (fun x => decide (u.1 x = some i))
                refine ⟨M_i, activeList_nodup _ _, (fun x hx => by
                  have hux : u.1 x = some i := of_decide_eq_true ((mem_activeList x).1 hx)
                  have hcx : c x = false := by have h := u.2 i; rw [hdi] at h; exact h x hux
                  rw [hcx]), (fun x => by
                    rw [mem_activeList, decide_eq_true_eq]
                    dsimp only [modToCMMap]; erw [C.over_segal_mk]), ?_⟩
                dsimp only [modToCMMap]; erw [C.inert_comp_segal_mk]
                have hgen : ∀ (b' : Bool) (hb' : b' = false) (ui : cmOperad.Hom k 1 c (fun _ => b'))
                    (hui : ui.1 = finStarComp (inertProj m i) u.1)
                    (hEq : modObj A M b' = A.obj ()),
                    operadCast rfl (congrArg (fun z _ => z) hEq) (modToCMMap1 A M ui) =
                      algActList A (fun x => modObj A M (c x)) M_i (activeList_nodup _ _) (fun x hx => by
                        have hux : u.1 x = some i := of_decide_eq_true ((mem_activeList x).1 hx)
                        have hcx : c x = false := by have h := u.2 i; rw [hdi] at h; exact h x hux
                        rw [hcx]) := by
                  intro b' hb' ui hui hEq
                  subst hb'; rw [operadCast_rfl]; dsimp only [modToCMMap1]
                  apply algActList_perm; intro x
                  rw [mem_activeList, mem_activeList, decide_eq_true_eq, decide_eq_true_eq, hui]
                  dsimp only [finStarComp, inertProj]
                  cases hux : u.1 x with
                  | none => simp
                  | some i' =>
                    dsimp only
                    cases Decidable.em (i' = i) with
                    | inl heq => subst heq; simp
                    | inr hne => rw [if_neg hne]; simp [hne]
                exact hgen (d i) hdi (cmOperad.comp (cmOperad.inert d i) u) rfl (by dsimp only [modObj]; rw [hdi])
            | 1, _ =>
              have hc := comp_operadCast (C := C) rfl rfl
                (congrArg (fun z _ => z) (show modObj A M (d j₀) = M.obj by dsimp only [modObj]; rw [hj₀_true]))
                (C.inert (fun i => modObj A M (d i)) j₀) (modToCMMap A M u)
              rw [operadCast_rfl] at hc; rw [hc]
              dsimp only [modToCMMap]; erw [C.inert_comp_segal_mk]
              have hgen : ∀ (b' : Bool) (hb' : b' = true) (uj : cmOperad.Hom k 1 c (fun _ => b'))
                  (huj : uj.1 = finStarComp (inertProj m j₀) u.1)
                  (hEq : modObj A M b' = M.obj),
                  C.comp (C.comp M.act
                    (C.segal_mk (fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none)
                      (triple3 (A.obj ()) M.obj) (pair2 (A.obj ()) M.obj)
                      (fun r => match r with
                        | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨1, by omega⟩
                        | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) M.obj) ⟨2, by omega⟩)
                      (fun r => by match r with
                        | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                        | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)))
                    toTriple =
                  operadCast rfl (congrArg (fun z _ => z) hEq) (modToCMMap1 A M uj) := by
                intro b' hb' uj huj hEq
                subst hb'; rw [operadCast_rfl]; dsimp only [modToCMMap1]
                rw [C.comp_assoc]; congr 1
                have hi₀' : (findUniqueTrue uj.2).1 = i₀ := by
                  have hact := (congrFun huj (findUniqueTrue uj.2).1).symm.trans (findUniqueTrue uj.2).2.1
                  dsimp only [finStarComp, inertProj] at hact
                  cases h : u.1 (findUniqueTrue uj.2).1 with
                  | none => rw [h] at hact; cases hact
                  | some j' =>
                    rw [h] at hact; dsimp only at hact
                    cases Decidable.em (j' = j₀) with
                    | inl heq =>
                      subst heq
                      have hu2 := u.2 j₀; rw [hj₀_true] at hu2
                      obtain ⟨r₀, _, _, huniq⟩ := hu2
                      exact (huniq _ h (findUniqueTrue uj.2).2.2).trans (huniq i₀ hui₀ hi₀_true).symm
                    | inr hne => rw [if_neg hne] at hact; cases hact
                apply C.segal_ext
                · dsimp only [toTriple]
                  rw [C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
                  funext x; dsimp only [finStarComp, γ]
                  rw [hi₀', huj]; dsimp only [finStarComp, inertProj]
                  cases Decidable.em (x = i₀) with
                  | inl hxi => rw [if_pos hxi, if_pos hxi]; rfl
                  | inr hxi =>
                    rw [if_neg hxi, if_neg hxi]
                    have hux_opt : u.1 x = none ∨ ∃ j', u.1 x = some j' := by
                      cases u.1 x with | none => exact Or.inl rfl | some j' => exact Or.inr ⟨j', rfl⟩
                    rcases hux_opt with hux | ⟨j', hux⟩
                    · simp only [hux]
                      have hnm1 : x ∉ L₁ := fun hm => by
                        obtain ⟨_, _, h⟩ := of_decide_eq_true ((mem_activeList x).1 hm); rw [hux] at h; cases h
                      rw [if_neg (fun h => by cases h), if_neg hnm1]; rfl
                    · simp only [hux]
                      cases Decidable.em (j' = j₀) with
                      | inl heq => subst heq; rw [if_pos rfl]; dsimp only; rw [if_pos rfl, if_pos rfl]; rfl
                      | inr hne =>
                        rw [if_neg (fun h => hne (Option.some.inj h))]
                        rw [if_neg hne]
                        cases Decidable.em (x ∈ L₁) with
                        | inl hm1 => rw [if_pos hm1]; rfl
                        | inr hm1 => rw [if_neg hm1]; rfl
                · intro ⟨r, hr⟩
                  rw [← C.comp_assoc, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
                  match r, hr with
                  | 0, _ =>
                    dsimp only [toTriple]; rw [C.inert_comp_segal_mk]
                    apply algActList_perm; intro x
                    rw [mem_activeList, mem_activeList, decide_eq_true_eq, decide_eq_true_eq, hi₀', huj]
                    dsimp only [finStarComp, inertProj]
                    cases hux : u.1 x with
                    | none => simp
                    | some j' =>
                      dsimp only
                      cases Decidable.em (j' = j₀) with
                      | inl heq => subst heq; simp
                      | inr hne => rw [if_neg hne]; simp [hne]
                  | 1, _ =>
                    dsimp only [toTriple]; rw [C.inert_comp_segal_mk]
                    have hcast : ∀ (i₁ i₂ : Fin k) (hi : i₁ = i₂) (h1 : modObj A M (c i₁) = M.obj) (h2 : modObj A M (c i₂) = M.obj),
                        operadCast rfl (congrArg (fun z _ => z) h1) (C.inert (fun x => modObj A M (c x)) i₁) =
                          operadCast rfl (congrArg (fun z _ => z) h2) (C.inert (fun x => modObj A M (c x)) i₂) := by
                      intro i₁ i₂ hi _ _; subst hi; rfl
                    exact hcast i₀ (findUniqueTrue uj.2).1 hi₀'.symm (by dsimp only [modObj]; rw [hi₀_true]) (by dsimp only [modObj]; rw [(findUniqueTrue uj.2).2.2])
              exact hgen (d j₀) hj₀_true (cmOperad.comp (cmOperad.inert d j₀) u) rfl (by dsimp only [modObj]; rw [hj₀_true])
        rw [← hLHS, ← hRHS, ← C.comp_assoc, ← C.comp_assoc]; dsimp only [leftStep, rightStep]; erw [M.assoc_act]; rfl
      exact hw w
    exact h1 (e j) (cmOperad.comp (cmOperad.inert e j) v)

private def modToCMObj {C : Operad1} (A : CAlgObj C) (M : ModOver C A) : AlgCMObj C where
  obj := modObj A M
  map := fun u => modToCMMap A M u
  over_map := fun _ => C.over_segal_mk _ _ _ _ _
  map_id := fun c => by
    apply operad_segal_id
    · exact C.over_segal_mk _ _ _ _ _
    · intro j
      dsimp only [modToCMMap]; erw [C.inert_comp_segal_mk, cmOperad.comp_id]
      exact modToCMMap1_inert A M c j
  map_comp := fun v u => modToCMMap_comp A M v u
  map_inert := fun c j => by
    apply C.segal_ext
    · dsimp only [modToCMMap]; erw [C.over_segal_mk, C.over_inert]; rfl
    · intro z
      have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
      subst hz
      dsimp only [modToCMMap]; erw [C.inert_comp_segal_mk, C.inert_one, C.id_comp, cmOperad.inert_one, cmOperad.id_comp]
      exact modToCMMap1_inert A M c j


private theorem operadMap_ext {O C : Operad1} {F G : OperadMap O C}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {m n} {X : Fin m → O.Color} {Y : Fin n → O.Color} (u : O.Hom m n X Y),
      operadCast (funext fun i => congrFun hobj (X i)) (funext fun j => congrFun hobj (Y j)) (F.map u) =
        G.map u) :
    F = G := by
  cases F with | mk oF mF _ _ _ _ =>
  cases G with | mk oG mG _ _ _ _ =>
  dsimp only at hobj hmap
  subst hobj
  have hm : @mF = @mG := by
    funext m n X Y u
    have h := hmap u
    rw [operadCast_rfl] at h
    exact h
  subst hm; rfl

private theorem modOver_ext {C : Operad1} {A : CAlgObj C} {M₁ M₂ : ModOver C A}
    (hobj : M₁.obj = M₂.obj)
    (hact : operadCast (congrArg (pair2 (A.obj ())) hobj) (congrArg (fun x _ => x) hobj) M₁.act = M₂.act) :
    M₁ = M₂ := by
  cases M₁ with | mk o₁ a₁ _ _ _ =>
  cases M₂ with | mk o₂ a₂ _ _ _ =>
  dsimp only at hobj hact
  subst hobj
  rw [operadCast_rfl] at hact
  subst hact; rfl

private theorem modToCMObj_comp_commToCM {C : Operad1} (A : CAlgObj C) (M : ModOver C A) :
    (modToCMObj A M).comp commToCM = A := by
  have hobj : ((modToCMObj A M).comp commToCM).obj = A.obj := by
    funext ⟨⟩; rfl
  apply operadMap_ext hobj
  intro m n X Y u
  have hX : X = fun _ => () := funext fun _ => rfl
  have hY : Y = fun _ => () := funext fun _ => rfl
  subst hX; subst hY
  erw [operadCast_rfl]
  dsimp only [OperadMap.comp, modToCMObj, modToCMMap]
  apply C.segal_ext
  · erw [C.over_segal_mk, A.over_map]; rfl
  · intro j
    erw [C.inert_comp_segal_mk, ← A.map_inert, ← A.map_comp]
    dsimp only [modToCMMap1]
    let L := activeList m (fun i => decide (finStarComp (inertProj n j) u i = some ⟨0, Nat.zero_lt_one⟩))
    have hproj : projSubList (fun _ : Fin m => A.obj ()) (A.obj ()) L
        (activeList_nodup _ _) (fun _ _ => rfl) =
        A.map (X := fun _ => ()) (Y := fun _ => ()) (listIdxOf L) := by
      apply C.segal_ext
      · dsimp only [projSubList]; rw [C.over_segal_mk, A.over_map]
      · intro r
        dsimp only [projSubList]; rw [C.inert_comp_segal_mk, operadCast_rfl, ← A.map_inert, ← A.map_inert, ← A.map_comp]
        congr 1; funext k
        dsimp only [commOperad, finStarComp, inertProj]
        cases hidx : listIdxOf L k with
        | none =>
          have hne : k ≠ L[r.val] := fun hEq => (listIdxOf_eq_none_iff _ k).1 hidx (hEq ▸ List.getElem_mem r.isLt)
          rw [if_neg hne]
        | some s =>
          have hk := (listIdxOf_eq_some_iff (activeList_nodup _ _) k s).1 hidx
          dsimp only
          cases Decidable.em (s = r) with
          | inl hsr => subst hsr; rw [if_pos rfl, if_pos hk]
          | inr hsr =>
            have hne : k ≠ L[r.val] := by
              intro hEq; apply hsr
              have hidx2 := (listIdxOf_eq_some_iff (activeList_nodup _ _) k r).2 hEq
              rw [hidx] at hidx2; exact Option.some.inj hidx2
            rw [if_neg hsr, if_neg hne]
    dsimp only [algActList]
    change C.comp (A.map (fun _ => some ⟨0, Nat.zero_lt_one⟩))
      (projSubList (fun _ : Fin m => A.obj ()) (A.obj ()) L (activeList_nodup _ _) (fun _ _ => rfl)) = _
    rw [hproj, ← A.map_comp]
    congr 1; funext k
    dsimp only [commOperad]
    have hLHS : finStarComp (fun _ : Fin L.length => some ⟨0, Nat.zero_lt_one⟩) (listIdxOf L) k =
        match listIdxOf L k with | none => none | some _ => some ⟨0, Nat.zero_lt_one⟩ := by
      dsimp only [finStarComp]; cases listIdxOf L k <;> rfl
    rw [hLHS]
    cases hidx : listIdxOf L k with
    | none =>
      have hnm := (listIdxOf_eq_none_iff _ k).1 hidx
      cases h : finStarComp (inertProj n j) u k with
      | none => rfl
      | some z =>
        have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
        subst hz
        exact False.elim (hnm ((mem_activeList k).2 (decide_eq_true h)))
    | some r =>
      have hm : k ∈ L := (listIdxOf_eq_some_iff (activeList_nodup _ _) k r).1 hidx ▸ List.getElem_mem r.isLt
      exact (of_decide_eq_true ((mem_activeList k).1 hm)).symm

private theorem cmToMod_modToCMObj {C : Operad1} (A : CAlgObj C) (M : ModOver C A) :
    (modToCMObj_comp_commToCM A M) ▸ cmToMod (modToCMObj A M) = M := by
  have hgen : ∀ (A₁ A₂ : CAlgObj C) (hA : A₁ = A₂) (M₁ : ModOver C A₁) (M₂ : ModOver C A₂),
      M₁.obj = M₂.obj →
      (∀ (hX : pair2 (A₁.obj ()) M₁.obj = pair2 (A₂.obj ()) M₂.obj)
         (hY : (fun _ : Fin 1 => M₁.obj) = (fun _ : Fin 1 => M₂.obj)),
        operadCast hX hY M₁.act = M₂.act) →
      hA ▸ M₁ = M₂ := by
    intro A₁ A₂ hA M₁ M₂ hobj hact
    subst hA
    exact modOver_ext hobj (hact _ _)
  apply hgen _ _ (modToCMObj_comp_commToCM A M) _ _ rfl
  intro hX hY
  dsimp only [cmToMod, modToCMObj, modToCMMap]
  have h1 : operadCast hX hY (operadCast (pair2_comp (modObj A M) false true) rfl
      (C.segal_mk cmAct2.1 (fun i => modObj A M (pair2 false true i)) (fun _ => M.obj)
        (fun j => modToCMMap1 A M (cmOperad.comp (cmOperad.inert (fun _ => true) j) cmAct2))
        (fun _ => modToCMMap1_over A M _))) =
      operadCast (pair2_comp (modObj A M) false true) rfl (modToCMMap1 A M cmAct2) := by
    erw [operadCast_trans]
    have hsegal : C.segal_mk cmAct2.1 (fun i => modObj A M (pair2 false true i)) (fun _ => M.obj)
        (fun j => modToCMMap1 A M (cmOperad.comp (cmOperad.inert (fun _ => true) j) cmAct2))
        (fun _ => modToCMMap1_over A M _) = modToCMMap1 A M cmAct2 := by
      have hi := C.inert_comp_segal_mk cmAct2.1 (fun i => modObj A M (pair2 false true i)) (fun _ => M.obj)
        (fun j => modToCMMap1 A M (cmOperad.comp (cmOperad.inert (fun _ => true) j) cmAct2))
        (fun _ => modToCMMap1_over A M _) ⟨0, Nat.zero_lt_one⟩
      erw [C.inert_one, C.id_comp, cmOperad.inert_one, cmOperad.id_comp] at hi
      exact hi
    erw [hsegal]; rfl
  erw [h1]
  dsimp only [modToCMMap1]
  have hi₀ : (findUniqueTrue cmAct2.2).1 = ⟨1, by omega⟩ := by
    have ht := (findUniqueTrue cmAct2.2).2.2
    cases h : (findUniqueTrue cmAct2.2).1 with | mk v hv =>
    match v, hv with
    | 0, _ => rw [h] at ht; cases ht
    | 1, _ => rfl
  erw [← comp_operadCast_right (pair2_comp (modObj A M) false true) rfl]
  refine Eq.trans ?_ (C.comp_id M.act)
  congr 1
  apply operad_segal_id
  · rw [operadCast_over, C.over_segal_mk]
    funext ⟨i, hi⟩; erw [hi₀]; match i, hi with | 0, _ => rfl | 1, _ => rfl
  · intro ⟨b, hb⟩
    rw [inert_comp_operadCast, C.inert_comp_segal_mk]
    match b, hb with
    | 0, _ =>
      have hL : activeList 2 (fun i => decide (cmAct2.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ (findUniqueTrue cmAct2.2).1)) = [⟨0, by omega⟩] := by
        rw [hi₀]; rfl
      have hperm := algActList_perm A (fun i => modObj A M (pair2 false true i))
        (activeList 2 (fun i => decide (cmAct2.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ (findUniqueTrue cmAct2.2).1)))
        [⟨0, by omega⟩] (activeList_nodup _ _) (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
        (fun i hi => by
          have hp := of_decide_eq_true ((mem_activeList i).1 hi)
          rw [hi₀] at hp
          cases i with | mk v hv => match v, hv with | 0, _ => rfl | 1, _ => exact False.elim (hp.2 rfl))
        (fun i hi => by have := List.mem_singleton.1 hi; subst this; rfl)
        (fun i => by rw [hL])
      erw [hperm]; dsimp only [algActList, projSubList]
      have hid : A.map (X := fun _ => ()) (Y := fun _ => ()) (fun _ : Fin 1 => some ⟨0, Nat.zero_lt_one⟩) =
          C.id (fun _ => A.obj ()) := by
        have heq : (fun _ : Fin 1 => some ⟨0, Nat.zero_lt_one⟩) = finStarId 1 := by
          funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl
        rw [heq]; exact A.map_id (fun _ => ())
      erw [hid, C.id_comp]
      have hs := C.inert_comp_segal_mk (listIdxOf ([⟨0, by omega⟩] : List (Fin 2)))
        (fun i => modObj A M (pair2 false true i)) (fun _ => A.obj ())
        (fun r => operadCast rfl (congrArg (fun x _ => x) (by
          have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 r.isLt)
          subst hr0; rfl)) (C.inert (fun i => modObj A M (pair2 false true i)) ([⟨0, by omega⟩] : List (Fin 2))[r.val]))
        (by intro r; have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 r.isLt); subst hr0; rw [operadCast_over, C.over_inert]; funext ⟨k, hk⟩; match k, hk with | 0, _ => simp [finStarComp, inertProj, listIdxOf] | 1, _ => simp [finStarComp, inertProj, listIdxOf])
        ⟨0, Nat.zero_lt_one⟩
      erw [C.inert_one, C.id_comp] at hs
      erw [hs, operadCast_trans]; exact operadCast_inert (pair2_comp (modObj A M) false true) ⟨0, by omega⟩
    | 1, _ =>
      have hcast : ∀ (i₁ i₂ : Fin 2) (hi : i₁ = i₂)
          (h1 : modObj A M (pair2 false true i₁) = M.obj)
          (h2 : modObj A M (pair2 false true i₂) = M.obj),
          operadCast rfl (congrArg (fun x _ => x) h1) (C.inert (fun i => modObj A M (pair2 false true i)) i₁) =
            operadCast rfl (congrArg (fun x _ => x) h2) (C.inert (fun i => modObj A M (pair2 false true i)) i₂) := by
        intro i₁ i₂ hi _ _; subst hi; rfl
      erw [hcast (findUniqueTrue cmAct2.2).1 ⟨1, by omega⟩ hi₀ (by dsimp only [modObj]; erw [(findUniqueTrue cmAct2.2).2.2]) rfl, operadCast_trans]; exact operadCast_inert (pair2_comp (modObj A M) false true) ⟨1, by omega⟩


private theorem modToCMObj_cmToMod {C : Operad1} (X : AlgCMObj C) :
    modToCMObj (X.comp commToCM) (cmToMod X) = X := by
  have hobj : (modToCMObj (X.comp commToCM) (cmToMod X)).obj = X.obj := by
    funext b; cases b <;> rfl
  apply operadMap_ext hobj
  intro m n c d u
  apply C.segal_ext
  · erw [operadCast_over, C.over_segal_mk, X.over_map]; rfl
  · intro j
    erw [inert_comp_operadCast, ← X.map_inert, ← X.map_comp]
    dsimp only [modToCMObj, modToCMMap]
    erw [C.inert_comp_segal_mk]
    generalize hw : cmOperad.comp (cmOperad.inert d j) u = w
    have hgen : ∀ (b : Bool) (hb : d j = b) (w' : cmOperad.Hom m 1 c (fun _ => b)),
        operadCast (funext fun i => congrFun hobj (c i)) (funext fun _ => congrFun hobj b)
          (modToCMMap1 (X.comp commToCM) (cmToMod X) w') = X.map w' := by
      intro b hb w'
      cases b with
      | false =>
        dsimp only [modToCMMap1, algActList]
        let L := activeList m (fun i => decide (w'.1 i = some ⟨0, Nat.zero_lt_one⟩))
        have hproj : operadCast (funext fun i => congrFun hobj (c i)) rfl
            (projSubList (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) (X.obj false) L
              (activeList_nodup _ _) (fun i hi => by
                have hα := of_decide_eq_true ((mem_activeList i).1 hi)
                have hci : c i = false := w'.2 ⟨0, Nat.zero_lt_one⟩ i hα
                rw [hci]; rfl)) =
            X.map (X := c) (Y := fun _ : Fin L.length => false)
              ⟨listIdxOf L, fun r i hi => by
                have hEq := (listIdxOf_eq_some_iff (activeList_nodup _ _) i r).1 hi
                have hm : i ∈ L := hEq ▸ List.getElem_mem r.isLt
                exact w'.2 ⟨0, Nat.zero_lt_one⟩ i (of_decide_eq_true ((mem_activeList i).1 hm))⟩ := by
          apply C.segal_ext
          · erw [operadCast_over]; dsimp only [projSubList]; erw [C.over_segal_mk, X.over_map]; rfl
          · intro r
            erw [inert_comp_operadCast]
            dsimp only [projSubList]; erw [C.inert_comp_segal_mk, operadCast_trans]
            erw [← X.map_inert, ← X.map_comp]
            have hcr : c L[r.val] = false := w'.2 ⟨0, Nat.zero_lt_one⟩ L[r.val]
              (of_decide_eq_true ((mem_activeList L[r.val]).1 (List.getElem_mem r.isLt)))
            have hcompEq : cmOperad.comp (cmOperad.inert (fun _ : Fin L.length => false) r)
                ⟨listIdxOf L, fun r' i hi => by
                  have hEq := (listIdxOf_eq_some_iff (activeList_nodup _ _) i r').1 hi
                  have hm : i ∈ L := hEq ▸ List.getElem_mem r'.isLt
                  exact w'.2 ⟨0, Nat.zero_lt_one⟩ i (of_decide_eq_true ((mem_activeList i).1 hm))⟩ =
                ⟨inertProj m L[r.val], fun _ k hk => by
                  dsimp only [inertProj] at hk
                  cases Decidable.em (k = L[r.val]) with
                  | inl hEq => subst hEq; exact hcr
                  | inr hne => rw [if_neg hne] at hk; cases hk⟩ := by
              apply Subtype.ext; funext k
              dsimp only [cmOperad, finStarComp, inertProj]
              cases hidx : listIdxOf L k with
              | none =>
                have hne : k ≠ L[r.val] := fun hEq => (listIdxOf_eq_none_iff L k).1 hidx (hEq ▸ List.getElem_mem r.isLt)
                rw [if_neg hne]
              | some s =>
                have hk := (listIdxOf_eq_some_iff (activeList_nodup _ _) k s).1 hidx
                dsimp only
                cases Decidable.em (s = r) with
                | inl hsr => subst hsr; rw [if_pos hk, if_pos rfl]
                | inr hsr =>
                  have hne : k ≠ L[r.val] := by
                    intro hEq; apply hsr
                    have hidx2 := (listIdxOf_eq_some_iff (activeList_nodup _ _) k r).2 hEq
                    rw [hidx] at hidx2; exact Option.some.inj hidx2
                  rw [if_neg hne, if_neg hsr]
            rw [hcompEq]
            have hin : ∀ (b : Bool) (hb : c L[r.val] = b) (hp : cmOperad.Hom m 1 c (fun _ => b))
                (hval : hp.1 = inertProj m L[r.val])
                (hY : (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) = fun i => X.obj (c i))
                (hZ : (fun _ : Fin 1 => modObj (X.comp commToCM) (cmToMod X) (c L[r.val])) = fun _ => X.obj b),
                operadCast hY hZ (C.inert (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) L[r.val]) =
                  X.map hp := by
              intro b hb hp hval hY hZ; subst hb
              have hpEq : hp = cmOperad.inert c L[r.val] := Subtype.ext hval
              subst hpEq; rw [X.map_inert]; exact operadCast_inert hY L[r.val]
            exact hin false hcr _ rfl _ _
        erw [← comp_operadCast_right (funext fun i => congrFun hobj (c i)) rfl]
        erw [hproj, ← X.map_comp]
        congr 1; apply Subtype.ext; funext k
        dsimp only [cmOperad, commToCM, finStarComp]
        cases hidx : listIdxOf L k with
        | none =>
          have hnm := (listIdxOf_eq_none_iff L k).1 hidx
          cases h : w'.1 k with
          | none => rfl
          | some z =>
            have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
            subst hz; exact False.elim (hnm ((mem_activeList k).2 (decide_eq_true h)))
        | some r =>
          have hm : k ∈ L := (listIdxOf_eq_some_iff (activeList_nodup _ _) k r).1 hidx ▸ List.getElem_mem r.isLt
          exact (of_decide_eq_true ((mem_activeList k).1 hm)).symm
      | true =>
        dsimp only [modToCMMap1, cmToMod]
        let i₀ := (findUniqueTrue w'.2).1
        let L := activeList m (fun i => decide (w'.1 i = some ⟨0, Nat.zero_lt_one⟩ ∧ i ≠ i₀))
        have hfinal : ∀ {U₁ U₂ : Fin m → C.Color} {V₁ V₂ : Fin 2 → C.Color}
            (hU : U₁ = U₂) (hV : V₁ = V₂) (g : C.Hom 2 1 V₁ (fun _ => X.obj true))
            (f : C.Hom m 2 U₁ V₂),
            operadCast hU rfl (C.comp (operadCast hV rfl g) f) =
              C.comp g (operadCast hU hV.symm f) := by
          intro U₁ U₂ V₁ V₂ hU hV g f; subst hU; subst hV; rfl
        erw [hfinal (funext fun i => congrFun hobj (c i)) (pair2_comp X.obj false true)]
        let midHom : cmOperad.Hom m 2 c (pair2 false true) :=
          ⟨fun i => if i = i₀ then some ⟨1, by omega⟩ else if w'.1 i = some ⟨0, Nat.zero_lt_one⟩ then some ⟨0, by omega⟩ else none,
               fun ⟨b', hb'⟩ => by
                 match b', hb' with
                 | 0, _ =>
                   intro i hi; dsimp only at hi
                   cases Decidable.em (i = i₀) with
                   | inl h => rw [if_pos h] at hi; cases hi
                   | inr h =>
                     rw [if_neg h] at hi
                     cases Decidable.em (w'.1 i = some ⟨0, Nat.zero_lt_one⟩) with
                     | inl hw1 =>
                       cases hci : c i with
                       | false => rfl
                       | true =>
                         obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
                         exact False.elim (h ((huniq i hw1 hci).trans (huniq i₀ (findUniqueTrue w'.2).2.1 (findUniqueTrue w'.2).2.2).symm))
                     | inr hw1 => rw [if_neg hw1] at hi; cases hi
                 | 1, _ =>
                   refine ⟨i₀, by dsimp only; rw [if_pos rfl], (findUniqueTrue w'.2).2.2, fun i hi _ => ?_⟩
                   dsimp only at hi
                   cases Decidable.em (i = i₀) with
                   | inl h => exact h
                   | inr h =>
                     rw [if_neg h] at hi
                     cases Decidable.em (w'.1 i = some ⟨0, Nat.zero_lt_one⟩) with
                     | inl hw1 => rw [if_pos hw1] at hi; cases hi
                     | inr hw1 => rw [if_neg hw1] at hi; cases hi⟩
        refine Eq.trans (congrArg (C.comp (X.map cmAct2)) (show _ = X.map midHom by
          apply C.segal_ext
          · erw [operadCast_over, C.over_segal_mk, X.over_map]; rfl
          · intro ⟨b', hb'⟩
            erw [inert_comp_operadCast, ← X.map_inert, ← X.map_comp, C.inert_comp_segal_mk]
            match b', hb' with
            | 0, _ =>
              dsimp only [algActList]
              have hproj : operadCast (funext fun i => congrFun hobj (c i)) rfl
                  (projSubList (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) (X.obj false) L
                    (activeList_nodup _ _) (fun i hi => by
                      have hp := of_decide_eq_true ((mem_activeList i).1 hi)
                      cases hci : c i with
                      | false => rfl
                      | true =>
                        obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
                        exact False.elim (hp.2 ((huniq i hp.1 hci).trans (huniq i₀ (findUniqueTrue w'.2).2.1 (findUniqueTrue w'.2).2.2).symm)))) =
                  X.map (X := c) (Y := fun _ : Fin L.length => false)
                    ⟨listIdxOf L, fun r i hi => by
                      have hEq := (listIdxOf_eq_some_iff (activeList_nodup _ _) i r).1 hi
                      have hp := of_decide_eq_true ((mem_activeList i).1 (hEq ▸ List.getElem_mem r.isLt))
                      cases hci : c i with
                      | false => rfl
                      | true =>
                        obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
                        exact False.elim (hp.2 ((huniq i hp.1 hci).trans (huniq i₀ (findUniqueTrue w'.2).2.1 (findUniqueTrue w'.2).2.2).symm))⟩ := by
                apply C.segal_ext
                · erw [operadCast_over]; dsimp only [projSubList]; erw [C.over_segal_mk, X.over_map]; rfl
                · intro r
                  erw [inert_comp_operadCast]
                  dsimp only [projSubList]; erw [C.inert_comp_segal_mk, operadCast_trans]
                  erw [← X.map_inert, ← X.map_comp]
                  have hcr : c L[r.val] = false := by
                    have hp := of_decide_eq_true ((mem_activeList L[r.val]).1 (List.getElem_mem r.isLt))
                    cases hci : c L[r.val] with
                    | false => rfl
                    | true =>
                      obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
                      exact False.elim (hp.2 ((huniq L[r.val] hp.1 hci).trans (huniq i₀ (findUniqueTrue w'.2).2.1 (findUniqueTrue w'.2).2.2).symm))
                  have hcompEq : cmOperad.comp (X := c) (Y := fun _ : Fin L.length => false) (Z := fun _ => false)
                      (cmOperad.inert (fun _ : Fin L.length => false) r)
                      ⟨listIdxOf L, fun r' i hi => by
                        have hEq := (listIdxOf_eq_some_iff (activeList_nodup _ _) i r').1 hi
                        have hm : i ∈ L := hEq ▸ List.getElem_mem r'.isLt
                        have hp := of_decide_eq_true ((mem_activeList i).1 hm)
                        cases hci : c i with
                        | false => rfl
                        | true =>
                          obtain ⟨r₀, _, _, huniq⟩ := w'.2 ⟨0, Nat.zero_lt_one⟩
                          exact False.elim (hp.2 ((huniq i hp.1 hci).trans (huniq i₀ (findUniqueTrue w'.2).2.1 (findUniqueTrue w'.2).2.2).symm))⟩ =
                      ⟨inertProj m L[r.val], fun _ k hk => by
                        dsimp only [inertProj] at hk
                        cases Decidable.em (k = L[r.val]) with
                        | inl hEq => subst hEq; exact hcr
                        | inr hne => rw [if_neg hne] at hk; cases hk⟩ := by
                    apply Subtype.ext; funext k
                    dsimp only [cmOperad, finStarComp, inertProj]
                    cases hidx : listIdxOf L k with
                    | none =>
                      have hne : k ≠ L[r.val] := fun hEq => (listIdxOf_eq_none_iff L k).1 hidx (hEq ▸ List.getElem_mem r.isLt)
                      rw [if_neg hne]
                    | some s =>
                      have hk := (listIdxOf_eq_some_iff (activeList_nodup _ _) k s).1 hidx
                      dsimp only
                      cases Decidable.em (s = r) with
                      | inl hsr => subst hsr; rw [if_pos hk, if_pos rfl]
                      | inr hsr =>
                        have hne : k ≠ L[r.val] := by
                          intro hEq; apply hsr
                          have hidx2 := (listIdxOf_eq_some_iff (activeList_nodup _ _) k r).2 hEq
                          rw [hidx] at hidx2; exact Option.some.inj hidx2
                        rw [if_neg hne, if_neg hsr]
                  rw [hcompEq]
                  have hin : ∀ (b : Bool) (hb : c L[r.val] = b) (hp : cmOperad.Hom m 1 c (fun _ => b))
                      (hval : hp.1 = inertProj m L[r.val])
                      (hY : (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) = fun i => X.obj (c i))
                      (hZ : (fun _ : Fin 1 => modObj (X.comp commToCM) (cmToMod X) (c L[r.val])) = fun _ => X.obj b),
                      operadCast hY hZ (C.inert (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) L[r.val]) =
                        X.map hp := by
                    intro b hb hp hval hY hZ; subst hb
                    have hpEq : hp = cmOperad.inert c L[r.val] := Subtype.ext hval
                    subst hpEq; rw [X.map_inert]; exact operadCast_inert hY L[r.val]
                  exact hin false hcr _ rfl _ _
              erw [← comp_operadCast_right (funext fun i => congrFun hobj (c i)) rfl, hproj, ← X.map_comp]
              congr 1; apply Subtype.ext; funext k
              dsimp only [cmOperad, commToCM, midHom, finStarComp, inertProj]
              cases Decidable.em (k = i₀) with
              | inl hki =>
                have hnm : k ∉ L := fun hm => (of_decide_eq_true ((mem_activeList k).1 hm)).2 hki
                rw [if_pos hki, (listIdxOf_eq_none_iff L k).2 hnm]; rfl
              | inr hki =>
                rw [if_neg hki]
                cases Decidable.em (w'.1 k = some ⟨0, Nat.zero_lt_one⟩) with
                | inl hwk =>
                  have hm : k ∈ L := (mem_activeList k).2 (decide_eq_true ⟨hwk, hki⟩)
                  rw [if_pos hwk]
                  cases hidx : listIdxOf L k with
                  | none => exact False.elim ((listIdxOf_eq_none_iff L k).1 hidx hm)
                  | some _ => rfl
                | inr hwk =>
                  have hnm : k ∉ L := fun hm => hwk (of_decide_eq_true ((mem_activeList k).1 hm)).1
                  rw [if_neg hwk, (listIdxOf_eq_none_iff L k).2 hnm]
            | 1, _ =>
              erw [operadCast_trans]
              have hcompEq : cmOperad.comp (cmOperad.inert (pair2 false true) ⟨1, by omega⟩) midHom =
                  ⟨inertProj m i₀, fun z => ⟨i₀, by have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt); subst hz; dsimp only [inertProj]; rw [if_pos rfl], (findUniqueTrue w'.2).2.2,
                    fun r hr _ => by
                      dsimp only [inertProj] at hr
                      cases Decidable.em (r = i₀) with
                      | inl h => exact h
                      | inr h => rw [if_neg h] at hr; cases hr⟩⟩ := by
                apply Subtype.ext; funext k
                dsimp only [cmOperad, midHom, finStarComp, inertProj]
                cases Decidable.em (k = i₀) with
                | inl hki => rw [if_pos hki, if_pos hki]; rfl
                | inr hki =>
                  rw [if_neg hki, if_neg hki]
                  cases Decidable.em (w'.1 k = some ⟨0, Nat.zero_lt_one⟩) with
                  | inl hwk => rw [if_pos hwk]; rfl
                  | inr hwk => rw [if_neg hwk]
              rw [hcompEq]
              have hin : ∀ (b : Bool) (hb : c i₀ = b) (hp : cmOperad.Hom m 1 c (fun _ => b))
                  (hval : hp.1 = inertProj m i₀)
                  (hY : (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) = fun i => X.obj (c i))
                  (hZ : (fun _ : Fin 1 => modObj (X.comp commToCM) (cmToMod X) (c i₀)) = fun _ => X.obj b),
                  operadCast hY hZ (C.inert (fun i => modObj (X.comp commToCM) (cmToMod X) (c i)) i₀) =
                    X.map hp := by
                intro b hb hp hval hY hZ; subst hb
                have hpEq : hp = cmOperad.inert c i₀ := Subtype.ext hval
                subst hpEq; rw [X.map_inert]; exact operadCast_inert hY i₀
              exact hin true (findUniqueTrue w'.2).2.2 _ rfl _ _
        )) ?_
        erw [← X.map_comp]
        congr 1; apply Subtype.ext; funext k
        dsimp only [cmOperad, cmAct2, midHom, finStarComp, act2]
        cases Decidable.em (k = i₀) with
        | inl hki => subst hki; rw [if_pos rfl]; exact (findUniqueTrue w'.2).2.1.symm
        | inr hki =>
          rw [if_neg hki]
          cases hwk : w'.1 k with
          | none => rw [if_neg (fun h => by cases h)]
          | some z =>
            have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
            subst hz; rw [if_pos rfl]
    exact hgen (d j) rfl w



/-! ### Section 5: Morphism Bijection `Mod(C)^⊗ ↔ Alg_{CM}(C)^⊗`, Pullback & `CatIso` -/

private theorem functor_ext {C D : Cat} {F G : Functor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with | mk Fobj Fmap Fmid Fmc =>
  cases G with | mk Gobj Gmap Gmid Gmc =>
  dsimp only at hobj hmap
  subst hobj
  have hm : @Fmap = @Gmap := by
    funext X Y f
    exact eq_of_heq (hmap f)
  subst hm
  rfl

private def pbProj1 {A B C : Cat} (F : Functor A C) (G : Functor B C) :
    Functor (pullbackCat F G) A where
  obj := fun X => X.1.1
  map := fun f => f.1.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def pbProj2 {A B C : Cat} (F : Functor A C) (G : Functor B C) :
    Functor (pullbackCat F G) B where
  obj := fun X => X.1.2
  map := fun f => f.1.2
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem pullbackCat_isCatPullback {A B C : Cat}
    (F : Functor A C) (G : Functor B C) :
    IsCatPullback (pbProj1 F G) (pbProj2 F G) F G := by
  refine ⟨?_, ?_⟩
  · apply functor_ext
    · funext X; exact X.2
    · intro X Y f; exact f.2
  · intro X q₁ q₂ hcomm
    have hobj : ∀ x : X.Obj, F.obj (q₁.obj x) = G.obj (q₂.obj x) :=
      fun x => congrFun (congrArg Functor.obj hcomm) x
    have hfg : ∀ {D : Cat} {F₁ F₂ : Functor X D} (h : F₁ = F₂) {x y : X.Obj} (f : X.Hom x y),
        HEq (F₁.map f) (F₂.map f) := fun h _ _ _ => by subst h; exact HEq.rfl
    have hmap : ∀ {x y : X.Obj} (f : X.Hom x y), HEq (F.map (q₁.map f)) (G.map (q₂.map f)) :=
      fun f => hfg hcomm f
    let u : Functor X (pullbackCat F G) :=
      { obj := fun x => ⟨(q₁.obj x, q₂.obj x), hobj x⟩
        map := fun f => ⟨(q₁.map f, q₂.map f), hmap f⟩
        map_id := fun x => Subtype.ext (Prod.ext (q₁.map_id x) (q₂.map_id x))
        map_comp := fun g f => Subtype.ext (Prod.ext (q₁.map_comp g f) (q₂.map_comp g f)) }
    refine ⟨u, ⟨rfl, rfl⟩, ?_⟩
    intro u' hu1 hu2
    apply functor_ext
    · funext x
      apply Subtype.ext
      exact Prod.ext (congrFun (congrArg Functor.obj hu1) x) (congrFun (congrArg Functor.obj hu2) x)
    · intro x y f
      have h1 : HEq ((pbProj1 F G).map (u'.map f)) (q₁.map f) := hfg hu1 f
      have h2 : HEq ((pbProj2 F G).map (u'.map f)) (q₂.map f) := hfg hu2 f
      have hsub : ∀ {X₁ X₂ Y₁ Y₂ : (pullbackCat F G).Obj}
          (hX : X₁ = X₂) (hY : Y₁ = Y₂)
          (f₁ : (pullbackCat F G).Hom X₁ Y₁) (f₂ : (pullbackCat F G).Hom X₂ Y₂),
          HEq f₁.1.1 f₂.1.1 → HEq f₁.1.2 f₂.1.2 → HEq f₁ f₂ := by
        intro X₁ X₂ Y₁ Y₂ hX hY f₁ f₂ hf1 hf2
        subst hX; subst hY
        exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq hf1) (eq_of_heq hf2)))
      exact hsub
        (Subtype.ext (Prod.ext (congrFun (congrArg Functor.obj hu1) x) (congrFun (congrArg Functor.obj hu2) x)))
        (Subtype.ext (Prod.ext (congrFun (congrArg Functor.obj hu1) y) (congrFun (congrArg Functor.obj hu2) y)))
        (u'.map f) (u.map f) h1 h2

private theorem iso_isCatPullback {P A B C : Cat}
    {p₁ : Functor P A} {p₂ : Functor P B} {F : Functor A C} {G : Functor B C}
    (iso : CatIso P (pullbackCat F G))
    (hp1 : (pbProj1 F G).comp iso.toFun = p₁)
    (hp2 : (pbProj2 F G).comp iso.toFun = p₂) :
    IsCatPullback p₁ p₂ F G := by
  obtain ⟨hpbComm, hpbUniv⟩ := pullbackCat_isCatPullback F G
  refine ⟨?_, ?_⟩
  · rw [← hp1, ← hp2]
    have hassoc : ∀ {W X Y Z : Cat} (h : Functor Y Z) (g : Functor X Y) (f : Functor W X),
        h.comp (g.comp f) = (h.comp g).comp f := fun _ _ _ => rfl
    rw [hassoc, hassoc, hpbComm]
  · intro X q₁ q₂ hcomm
    obtain ⟨u, ⟨hu1, hu2⟩, huniq⟩ := hpbUniv X q₁ q₂ hcomm
    have hassoc : ∀ {W X Y Z : Cat} (h : Functor Y Z) (g : Functor X Y) (f : Functor W X),
        h.comp (g.comp f) = (h.comp g).comp f := fun _ _ _ => rfl
    refine ⟨iso.invFun.comp u, ⟨?_, ?_⟩, ?_⟩
    · rw [← hp1, ← hassoc, hassoc iso.toFun iso.invFun u, iso.right_inv]
      exact hu1
    · rw [← hp2, ← hassoc, hassoc iso.toFun iso.invFun u, iso.right_inv]
      exact hu2
    · intro u' hu1' hu2'
      have hu_eq : iso.toFun.comp u' = u := by
        apply huniq
        · rw [hassoc, hp1]; exact hu1'
        · rw [hassoc, hp2]; exact hu2'
      calc u' = (Functor.id P).comp u' := rfl
        _ = (iso.invFun.comp iso.toFun).comp u' := by rw [iso.left_inv]
        _ = iso.invFun.comp (iso.toFun.comp u') := rfl
        _ = iso.invFun.comp u := by rw [hu_eq]

private theorem modOperadHom_ext {C : Operad1} {m n : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    {f g : ModOperadHom M N}
    (hover : f.over = g.over)
    (halg : f.algHom = g.algHom)
    (hhom : f.hom = g.hom) :
    f = g := by
  cases f with | mk fo fa fh fov fm =>
  cases g with | mk go ga gh gov gm =>
  dsimp only at hover halg hhom
  subst hover; subst halg; subst hhom
  rfl

private theorem algActList_eq_map {C : Operad1} (A : CAlgObj C) {m : Nat}
    (α : FinStarHom m 1) :
    A.map (X := fun _ => ()) (Y := fun _ => ()) α =
      algActList A (fun _ : Fin m => A.obj ())
        (activeList m (fun i => decide (α i = some ⟨0, Nat.zero_lt_one⟩)))
        (activeList_nodup _ _) (fun _ _ => rfl) := by
  let L := activeList m (fun i => decide (α i = some ⟨0, Nat.zero_lt_one⟩))
  dsimp only [algActList, projSubList]
  have hpr : C.segal_mk (listIdxOf L) (fun _ : Fin m => A.obj ()) (fun _ : Fin L.length => A.obj ())
      (fun r => operadCast rfl rfl (C.inert (fun _ => A.obj ()) L[r.val]))
      (fun r => by rw [operadCast_over, C.over_inert]; funext k; dsimp only [finStarComp, inertProj]
                   cases hidx : listIdxOf L k with
                   | none =>
                     have hne : k ≠ L[r.val] := fun hEq => (listIdxOf_eq_none_iff L k).1 hidx (hEq ▸ List.getElem_mem r.isLt)
                     rw [if_neg hne]
                   | some s =>
                     have hk := (listIdxOf_eq_some_iff (activeList_nodup _ _) k s).1 hidx
                     dsimp only
                     cases Decidable.em (s = r) with
                     | inl hsr => subst hsr; rw [if_pos hk, if_pos rfl]
                     | inr hsr =>
                       have hne : k ≠ L[r.val] := by
                         intro hEq; apply hsr
                         have hidx2 := (listIdxOf_eq_some_iff (activeList_nodup _ _) k r).2 hEq
                         rw [hidx] at hidx2; exact Option.some.inj hidx2
                       rw [if_neg hne, if_neg hsr]) =
      A.map (X := fun _ => ()) (Y := fun _ => ()) (listIdxOf L) := by
    apply C.segal_ext
    · erw [C.over_segal_mk, A.over_map]
    · intro r; erw [C.inert_comp_segal_mk, operadCast_rfl, ← A.map_inert, ← A.map_inert, ← A.map_comp]
      congr 1; funext i; dsimp only [commOperad, finStarComp, inertProj]
      cases hidx : listIdxOf L i with
      | none =>
        have hne : i ≠ L[r.val] := fun hEq => (listIdxOf_eq_none_iff L i).1 hidx (hEq ▸ List.getElem_mem r.isLt)
        rw [if_neg hne]
      | some s =>
        have hk := (listIdxOf_eq_some_iff (activeList_nodup _ _) i s).1 hidx
        dsimp only
        cases Decidable.em (s = r) with
        | inl hsr => subst hsr; rw [if_pos rfl, if_pos hk]
        | inr hsr =>
          have hne : i ≠ L[r.val] := by
            intro hEq; apply hsr
            have hidx2 := (listIdxOf_eq_some_iff (activeList_nodup _ _) i r).2 hEq
            rw [hidx] at hidx2; exact Option.some.inj hidx2
          rw [if_neg hsr, if_neg hne]
  erw [hpr, ← A.map_comp]; congr 1; funext i
  dsimp only [commOperad]
  have h1 : finStarComp (fun _ : Fin L.length => some ⟨0, Nat.zero_lt_one⟩) (listIdxOf L) i =
      match listIdxOf L i with | none => none | some _ => some ⟨0, Nat.zero_lt_one⟩ := by
    dsimp only [finStarComp]; cases listIdxOf L i <;> rfl
  rw [h1]
  cases hidx : listIdxOf L i with
  | none =>
    have hnm := (listIdxOf_eq_none_iff L i).1 hidx
    cases hα : α i with
    | none => rfl
    | some z =>
      have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
      subst hz; exact False.elim (hnm ((mem_activeList i).2 (decide_eq_true hα)))
  | some r =>
    have hm : i ∈ L := (listIdxOf_eq_some_iff (activeList_nodup _ _) i r).1 hidx ▸ List.getElem_mem r.isLt
    exact of_decide_eq_true ((mem_activeList i).1 hm)

private theorem algActList_singleton {C : Operad1} (A : CAlgObj C) {m : Nat}
    (X : Fin m → C.Color) (i₀ : Fin m) (hi₀ : X i₀ = A.obj ()) :
    algActList A X [i₀] (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
      (fun k hk => by rw [List.mem_singleton.1 hk]; exact hi₀) =
      operadCast rfl (congrArg (fun z _ => z) hi₀) (C.inert X i₀) := by
  dsimp only [algActList, projSubList]
  have hid1 : A.map (X := fun _ => ()) (Y := fun _ => ()) (fun _ : Fin 1 => some ⟨0, Nat.zero_lt_one⟩) = C.id (fun _ => A.obj ()) := by
    have h : (fun _ : Fin 1 => some ⟨0, Nat.zero_lt_one⟩) = finStarId 1 := by
      funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl
    rw [h]; exact A.map_id (fun _ => ())
  erw [hid1, C.id_comp]
  have h1 := C.inert_comp_segal_mk (listIdxOf [i₀]) X (fun _ => A.obj ())
    (fun t => operadCast rfl (congrArg (fun z _ => z) (by
      have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 t.isLt)
      subst ht0; exact hi₀)) (C.inert X [i₀][t.val]))
    (by intro t; have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 t.isLt); subst ht0
        rw [operadCast_over, C.over_inert]; funext k; dsimp only [finStarComp, inertProj, listIdxOf, List.getElem_cons_zero]
        cases Decidable.em (k = i₀) with
        | inl hEq => rw [if_pos hEq]; rfl
        | inr hEq => rw [if_neg hEq])
    ⟨0, Nat.zero_lt_one⟩
  erw [C.inert_one, C.id_comp] at h1
  erw [h1]; rfl


private theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 h
    exact List.nodup_cons.2 ⟨fun hm => by
      obtain ⟨b, hb, hEq⟩ := List.mem_map.1 hm
      exact ha (hf b a hEq ▸ hb), nodup_map hf hl⟩

private theorem algActList_comp_sliceRight {C : Operad1} (A : CAlgObj C) {m p : Nat}
    (Z : Fin m → Fin p → C.Color) (i : Fin m)
    (S : List (Fin p)) (hS_nd : S.Nodup)
    (hS : ∀ r, r ∈ S → Z i r = A.obj ())
    (hp0 : 0 < p) :
    C.comp (algActList A (fun r => Z i r) S hS_nd hS) (operadSliceRight C Z i) =
      algActList A (fun k => Z (finFst k) (finSnd k)) (S.map (fun r => finProdIdx i r))
        (nodup_map (fun r₁ r₂ h => by
          have h1 := congrArg (fun z : Fin (m * p) => z.val % p) h
          dsimp only [finProdIdx] at h1
          rw [Nat.add_comm, Nat.mul_comm i.val p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt,
              Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt] at h1
          exact Fin.ext h1) hS_nd)
        (fun k hk => by
          obtain ⟨r, hrS, rfl⟩ := List.mem_map.1 hk
          have hf : finFst (finProdIdx i r) = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hs : finSnd (finProdIdx i r) = r := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          rw [hf, hs]; exact hS r hrS) := by
  apply algActList_comp_active A (operadSliceRight C Z i)
  · intro k; dsimp only [operadSliceRight]; erw [C.over_segal_mk]; dsimp only [sliceRight]
    constructor
    · intro hm; obtain ⟨r, hrS, rfl⟩ := List.mem_map.1 hm
      have hf : finFst (finProdIdx i r) = i := by
        apply Fin.ext; dsimp only [finFst, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      have hs : finSnd (finProdIdx i r) = r := by
        apply Fin.ext; dsimp only [finSnd, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      exact ⟨r, hrS, by rw [if_pos hf, hs]⟩
    · rintro ⟨r, hrS, hval⟩
      cases Decidable.em (finFst k = i) with
      | inl hfi =>
        rw [if_pos hfi] at hval
        have hs : finSnd k = r := Option.some.inj hval
        refine List.mem_map.2 ⟨r, hrS, ?_⟩
        rw [← hfi, ← hs]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
        rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
      | inr hfi => rw [if_neg hfi] at hval; cases hval
  · intro r'
    let s' := S[r'.val]
    have hs'_col : Z (finFst (finProdIdx i s')) (finSnd (finProdIdx i s')) = A.obj () := by
      have hf : finFst (finProdIdx i s') = i := by
        apply Fin.ext; dsimp only [finFst, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s'.isLt, Nat.zero_add]
      have hs : finSnd (finProdIdx i s') = s' := by
        apply Fin.ext; dsimp only [finSnd, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s'.isLt]
      rw [hf, hs]; exact hS s' (List.getElem_mem r'.isLt)
    refine ⟨[finProdIdx i s'], List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
      (fun k hk => by rw [List.mem_singleton.1 hk]; exact hs'_col),
      (fun k => by
        dsimp only [operadSliceRight]; erw [C.over_segal_mk]; dsimp only [sliceRight]
        rw [List.mem_singleton]
        constructor
        · intro hEq; subst hEq
          have hf : finFst (finProdIdx i s') = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s'.isLt, Nat.zero_add]
          have hs : finSnd (finProdIdx i s') = s' := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s'.isLt]
          rw [if_pos hf, hs]
        · intro hval
          cases Decidable.em (finFst k = i) with
          | inl hfi =>
            rw [if_pos hfi] at hval
            have hs : finSnd k = s' := Option.some.inj hval
            rw [← hfi, ← hs]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
            have hdm := Nat.div_add_mod k.val p; rw [Nat.mul_comm p (k.val / p)] at hdm; exact hdm.symm
          | inr hfi => rw [if_neg hfi] at hval; cases hval), ?_⟩
    dsimp only [operadSliceRight]; erw [C.inert_comp_segal_mk]
    erw [algActList_singleton A (fun k => Z (finFst k) (finSnd k)) (finProdIdx i s') hs'_col]
    have hcast : ∀ {c₁ c₂ : C.Color} (h1 : c₁ = A.obj ()) (h2 : c₂ = A.obj ()) (h12 : c₁ = c₂)
        (f : C.Hom (m * p) 1 (fun k => Z (finFst k) (finSnd k)) (fun _ => c₁)),
        operadCast rfl (congrArg (fun z _ => z) h2) (operadCast rfl (congrArg (fun z _ => z) h12) f) =
          operadCast rfl (congrArg (fun z _ => z) h1) f := by
      intro c₁ c₂ h1 h2 h12 f; subst h12; rfl
    exact hcast hs'_col (hS s' (List.getElem_mem r'.isLt)) (by rw [hs'_col, hS s' (List.getElem_mem r'.isLt)]) _

private theorem algActList_comp_sliceLeft {C : Operad1} (A : CAlgObj C) {m p : Nat}
    (Z : Fin m → Fin p → C.Color) (s : Fin p)
    (L : List (Fin m)) (hL_nd : L.Nodup)
    (hL : ∀ i, i ∈ L → Z i s = A.obj ()) :
    have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
    C.comp (algActList A (fun i => Z i s) L hL_nd hL) (operadSliceLeft C Z s) =
      algActList A (fun k => Z (finFst k) (finSnd k)) (L.map (fun i => finProdIdx i s))
        (nodup_map (fun i₁ i₂ h => by
          have h1 := congrArg (fun z : Fin (m * p) => z.val / p) h
          dsimp only [finProdIdx] at h1
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s.isLt, Nat.zero_add,
              Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s.isLt, Nat.zero_add] at h1
          exact Fin.ext h1) hL_nd)
        (fun k hk => by
          obtain ⟨i, hiL, rfl⟩ := List.mem_map.1 hk
          have hf : finFst (finProdIdx i s) = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
          have hs : finSnd (finProdIdx i s) = s := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
          rw [hf, hs]; exact hL i hiL) := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  apply algActList_comp_active A (operadSliceLeft C Z s)
  · intro k; dsimp only [operadSliceLeft]; erw [C.over_segal_mk]; dsimp only [sliceLeft]
    constructor
    · intro hm; obtain ⟨i, hiL, rfl⟩ := List.mem_map.1 hm
      have hf : finFst (finProdIdx i s) = i := by
        apply Fin.ext; dsimp only [finFst, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
      have hs : finSnd (finProdIdx i s) = s := by
        apply Fin.ext; dsimp only [finSnd, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
      exact ⟨i, hiL, by rw [if_pos hs, hf]⟩
    · rintro ⟨i, hiL, hval⟩
      cases Decidable.em (finSnd k = s) with
      | inl hsr =>
        rw [if_pos hsr] at hval
        have hf : finFst k = i := Option.some.inj hval
        refine List.mem_map.2 ⟨i, hiL, ?_⟩
        rw [← hf, ← hsr]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
        rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
      | inr hsr => rw [if_neg hsr] at hval; cases hval
  · intro r'
    let i := L[r'.val]
    have hi_col : Z (finFst (finProdIdx i s)) (finSnd (finProdIdx i s)) = A.obj () := by
      have hf : finFst (finProdIdx i s) = i := by
        apply Fin.ext; dsimp only [finFst, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
      have hs : finSnd (finProdIdx i s) = s := by
        apply Fin.ext; dsimp only [finSnd, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
      rw [hf, hs]; exact hL i (List.getElem_mem r'.isLt)
    refine ⟨[finProdIdx i s], List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
      (fun k hk => by rw [List.mem_singleton.1 hk]; exact hi_col),
      (fun k => by
        dsimp only [operadSliceLeft]; erw [C.over_segal_mk]; dsimp only [sliceLeft]
        rw [List.mem_singleton]
        constructor
        · intro hEq; subst hEq
          have hf : finFst (finProdIdx i s) = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
          have hs : finSnd (finProdIdx i s) = s := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
          rw [if_pos hs, hf]
        · intro hval
          cases Decidable.em (finSnd k = s) with
          | inl hsr =>
            rw [if_pos hsr] at hval
            have hf : finFst k = i := Option.some.inj hval
            rw [← hf, ← hsr]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
            have hdm := Nat.div_add_mod k.val p; rw [Nat.mul_comm p (k.val / p)] at hdm; exact hdm.symm
          | inr hsr => rw [if_neg hsr] at hval; cases hval), ?_⟩
    dsimp only [operadSliceLeft]; erw [C.inert_comp_segal_mk]
    erw [algActList_singleton A (fun k => Z (finFst k) (finSnd k)) (finProdIdx i s) hi_col]
    have hcast : ∀ {c₁ c₂ : C.Color} (h1 : c₁ = A.obj ()) (h2 : c₂ = A.obj ()) (h12 : c₁ = c₂)
        (f : C.Hom (m * p) 1 (fun k => Z (finFst k) (finSnd k)) (fun _ => c₁)),
        operadCast rfl (congrArg (fun z _ => z) h2) (operadCast rfl (congrArg (fun z _ => z) h12) f) =
          operadCast rfl (congrArg (fun z _ => z) h1) f := by
      intro c₁ c₂ h1 h2 h12 f; subst h12; rfl
    exact hcast hi_col (hL i (List.getElem_mem r'.isLt)) (by rw [hi_col, hL i (List.getElem_mem r'.isLt)]) _

private theorem empty_alg_eq {C : Operad1} {m : Nat} {Z : Fin m → C.Color} (A : CAlgObj C)
    (g₁ : C.Hom m 0 Z (fun _ : Fin 0 => A.obj ())) :
    C.comp (A.map (X := fun _ : Fin 0 => ()) (Y := fun _ => ()) (fun _ => some ⟨0, Nat.zero_lt_one⟩)) g₁ =
    C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
      (C.segal_mk (fun _ => none) Z (fun i => A.obj (Fin.elim0 i))
        (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)) := by
  have hgen : ∀ (U₁ U₂ : Fin 0 → PUnit) (hU : U₁ = U₂) (u₁ u₂ : FinStarHom 0 1) (hu : u₁ = u₂)
      (g₁ : C.Hom m 0 Z (fun i => A.obj (U₁ i))) (g₂ : C.Hom m 0 Z (fun i => A.obj (U₂ i))),
      C.comp (A.map (X := U₁) (Y := fun _ => ()) u₁) g₁ =
        C.comp (A.map (X := U₂) (Y := fun _ => ()) u₂) g₂ := by
    intro U₁ U₂ hU u₁ u₂ hu g₁ g₂
    subst hU; subst hu
    have hg : g₁ = g₂ := by
      apply C.segal_ext
      · funext k; cases h1 : C.over g₁ k with
        | none => cases h2 : C.over g₂ k with | none => rfl | some z => exact Fin.elim0 z
        | some z => exact Fin.elim0 z
      · intro j; exact Fin.elim0 j
    rw [hg]
  exact hgen (fun _ => ()) Fin.elim0 (funext fun x => Fin.elim0 x)
    (fun _ => some ⟨0, Nat.zero_lt_one⟩) Fin.elim0 (funext fun x => Fin.elim0 x) _ _

private theorem empty_alg_calgHom {C : Operad1} {m : Nat} {Z : Fin m → C.Color}
    {A B : CAlgObj C} (φ : CAlgHom A B) :
    C.comp (φ.1.app ())
      (C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
        (C.segal_mk (fun _ => none) Z (fun i => A.obj (Fin.elim0 i))
          (fun k => Fin.elim0 k) (fun k => Fin.elim0 k))) =
    C.comp (B.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
      (C.segal_mk (fun _ => none) Z (fun i => B.obj (Fin.elim0 i))
        (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)) := by
  have hcm := calgHom_comm_map φ (Fin.elim0 : FinStarHom 0 1)
  have hgen : ∀ (U₁ U₂ : Fin 0 → PUnit) (hU : U₁ = U₂)
      (g₁ : C.Hom m 0 Z (fun i => A.obj (U₁ i))) (g₂ : C.Hom m 0 Z (fun i => B.obj (U₂ i))),
      C.comp (φ.1.app ()) (C.comp (A.map (X := U₁) (Y := fun _ => ()) Fin.elim0) g₁) =
        C.comp (B.map (X := U₂) (Y := fun _ => ()) Fin.elim0) g₂ := by
    intro U₁ U₂ hU g₁ g₂
    subst hU
    have hUeq : U₁ = fun _ => () := funext fun x => Fin.elim0 x
    subst hUeq
    rw [← C.comp_assoc, hcm, C.comp_assoc]
    congr 1
    apply C.segal_ext
    · funext k; cases h1 : C.over _ k with
      | none => cases h2 : C.over g₂ k with | none => rfl | some z => exact Fin.elim0 z
      | some z => exact Fin.elim0 z
    · intro j; exact Fin.elim0 j
  exact hgen Fin.elim0 Fin.elim0 rfl _ _

private theorem modHom_act_list_mulA {C : Operad1} {m n p : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    (φ : ModOperadHom M N) (j : Fin n)
    {X : Fin p → Bool} (r₀ : Fin p)
    (S : List (Fin p)) (hS_nd : S.Nodup)
    (hS_false : ∀ r, r ∈ S → X r = false)
    (hS_ne : ∀ r, r ∈ S → r ≠ r₀)
    (i₀ : Fin m) (rest : List (Fin m)) (hi₀_not_rest : i₀ ∉ rest)
    (toTriple : C.Hom (m * p) 3 (gridColor (fun i => modToCMObj A (M i)) X) (triple3 (B.obj ()) (N j).obj))
    (htoTriple_over : C.over toTriple = fun k =>
      if finSnd k = r₀ then (if φ.over (finFst k) = some j then some ⟨2, by omega⟩ else none)
      else if finFst k = i₀ ∧ finSnd k ∈ S then some ⟨0, by omega⟩
      else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨1, by omega⟩
      else none)
    (aRow : Fin m → C.Hom (m * p) 1 (gridColor (fun i => modToCMObj A (M i)) X) (fun _ => A.obj ()))
    (haRow : aRow i₀ = algActList A (gridColor (fun i => modToCMObj A (M i)) X) (S.map (fun r => finProdIdx i₀ r))
      (nodup_map (fun r₁ r₂ h => by
        have h1 := congrArg (fun z : Fin (m * p) => z.val % p) h
        dsimp only [finProdIdx] at h1
        rw [Nat.add_comm, Nat.mul_comm i₀.val p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt,
            Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt] at h1
        exact Fin.ext h1) hS_nd)
      (fun k hk => by
        obtain ⟨r, hrS, rfl⟩ := List.mem_map.1 hk
        dsimp only [gridColor, modToCMObj, modObj]
        have hmod : (finSnd (finProdIdx i₀ r)) = r := by
          apply Fin.ext; dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        rw [hmod, hS_false r hrS]))
    (htoTriple_0 : C.comp (C.inert (triple3 (B.obj ()) (N j).obj) ⟨0, by omega⟩) toTriple =
      C.comp (φ.algHom.1.app ()) (aRow i₀))
    (htoTriple_1 : C.comp (C.inert (triple3 (B.obj ()) (N j).obj) ⟨1, by omega⟩) toTriple =
      C.comp (φ.algHom.1.app ())
        (algActList A (gridColor (fun i => modToCMObj A (M i)) X)
          (activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S)))
          (activeList_nodup _ _) (fun k hk => by
            have hp := of_decide_eq_true ((mem_activeList k).1 hk)
            dsimp only [gridColor, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2]))) :
    C.comp
      (C.comp (B.map act2)
        (C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
          (triple3 (B.obj ()) (N j).obj) (fun _ : Fin 2 => B.obj ())
          (fun k => match k with
            | ⟨0, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨0, by omega⟩
            | ⟨1, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨1, by omega⟩)
          (fun k => by
            match k with
            | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
            | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)))
      toTriple =
    C.comp (φ.algHom.1.app ())
      (algActList A (gridColor (fun i => modToCMObj A (M i)) X)
        (activeList (m * p) (fun k => decide (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S)))
        (activeList_nodup _ _) (fun k hk => by
          have hp := of_decide_eq_true ((mem_activeList k).1 hk)
          dsimp only [gridColor, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2])) := by
  let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
  let Z : Fin (m * p) → C.Color := gridColor F X
  let P_rest : List (Fin (m * p)) := activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S))
  have haRow_over : C.over (aRow i₀) = fun k => if k ∈ S.map (fun r => finProdIdx i₀ r) then some ⟨0, Nat.zero_lt_one⟩ else none := by
    rw [haRow, algActList_over]
  rw [C.comp_assoc]
  have hpairA : C.comp
      (C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
        (triple3 (B.obj ()) (N j).obj) (fun _ : Fin 2 => B.obj ())
        (fun k => match k with
          | ⟨0, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨0, by omega⟩
          | ⟨1, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨1, by omega⟩)
        (fun k => by
          match k with
          | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl))
      toTriple =
      C.comp (C.segal_mk (finStarId 2) (fun _ : Fin 2 => A.obj ()) (fun _ : Fin 2 => B.obj ())
        (fun r => C.comp (φ.algHom.1.app ()) (C.inert (fun _ => A.obj ()) r))
        (fun r => by
          erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, C.over_inert]
          funext ⟨z, hz⟩; dsimp only [finStarComp, finStarId, inertProj]
          cases Decidable.em ((⟨z, hz⟩ : Fin 2) = r) with
          | inl h => rw [if_pos h]
          | inr h => rw [if_neg h]))
        (C.segal_mk (fun k =>
          if finSnd k = r₀ then none
          else if finFst k = i₀ ∧ finSnd k ∈ S then some ⟨0, by omega⟩
          else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨1, by omega⟩
          else none)
          Z (fun _ : Fin 2 => A.obj ())
          (fun r => match r with
            | ⟨0, _⟩ => aRow i₀
            | ⟨1, _⟩ => algActList A Z P_rest (activeList_nodup _ _) (fun k hk => by
                have hp := of_decide_eq_true ((mem_activeList k).1 hk)
                dsimp only [Z, gridColor, F, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2]))
          (fun r => by
            have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
            match r with
            | ⟨0, _⟩ =>
              rw [haRow_over]; funext k; dsimp only [finStarComp, inertProj]
              cases Decidable.em (finSnd k = r₀) with
              | inl hsr =>
                rw [if_pos hsr]
                have hnm : k ∉ S.map (fun r => finProdIdx i₀ r) := by
                  intro hm; obtain ⟨r', hrS, hEq⟩ := List.mem_map.1 hm
                  have hs : finSnd k = r' := by
                    rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.isLt]
                  exact hS_ne r' hrS (hs.symm.trans hsr)
                rw [if_neg hnm]
              | inr hsr =>
                rw [if_neg hsr]
                cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
                | inl h1 =>
                  have hm : k ∈ S.map (fun r => finProdIdx i₀ r) := by
                    refine List.mem_map.2 ⟨finSnd k, h1.2, ?_⟩
                    rw [← h1.1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                    rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
                  rw [if_pos h1, if_pos hm]; rfl
                | inr h1 =>
                  have hnm : k ∉ S.map (fun r => finProdIdx i₀ r) := by
                    intro hm; obtain ⟨r', hrS, hEq⟩ := List.mem_map.1 hm
                    apply h1; constructor
                    · rw [← hEq]; apply Fin.ext; dsimp only [finFst, finProdIdx]
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r'.isLt, Nat.zero_add]
                    · have hs : finSnd k = r' := by
                        rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.isLt]
                      rw [hs]; exact hrS
                  rw [if_neg h1, if_neg hnm]
                  cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                  | inl h2 => rw [if_pos h2]; rfl
                  | inr h2 => rw [if_neg h2]
            | ⟨1, _⟩ =>
              dsimp only; rw [algActList_over]; funext k; dsimp only [finStarComp, inertProj]
              cases Decidable.em (finSnd k = r₀) with
              | inl hsr =>
                rw [if_pos hsr]
                have hnm : k ∉ P_rest := fun hm =>
                  hS_ne (finSnd k) (of_decide_eq_true ((mem_activeList k).1 hm)).2 hsr
                rw [if_neg hnm]
              | inr hsr =>
                rw [if_neg hsr]
                cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
                | inl h1 =>
                  have hnm : k ∉ P_rest := fun hm =>
                    hi₀_not_rest (h1.1 ▸ (of_decide_eq_true ((mem_activeList k).1 hm)).1)
                  rw [if_pos h1, if_neg hnm]; rfl
                | inr h1 =>
                  rw [if_neg h1]
                  cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                  | inl h2 =>
                    have hm : k ∈ P_rest := (mem_activeList k).2 (decide_eq_true h2)
                    rw [if_pos h2, if_pos hm]; rfl
                  | inr h2 =>
                    have hnm : k ∉ P_rest := fun hm => h2 (of_decide_eq_true ((mem_activeList k).1 hm))
                    rw [if_neg h2, if_neg hnm])) := by
    apply C.segal_ext
    · erw [C.over_comp, C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
      rw [htoTriple_over]
      funext k; dsimp only [finStarComp, finStarId]
      cases Decidable.em (finSnd k = r₀) with
      | inl h2 =>
        rw [if_pos h2, if_pos h2]
        cases Decidable.em (φ.over (finFst k) = some j) with
        | inl h => rw [if_pos h]; rfl
        | inr h => rw [if_neg h]
      | inr h2 =>
        rw [if_neg h2, if_neg h2]
        cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
        | inl h1 => rw [if_pos h1, if_pos h1]; rfl
        | inr h1 =>
          rw [if_neg h1, if_neg h1]
          cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
          | inl h3 => rw [if_pos h3, if_pos h3]; rfl
          | inr h3 => rw [if_neg h3, if_neg h3]
    · intro ⟨r, hr⟩
      rw [← C.comp_assoc, ← C.comp_assoc, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
      rw [C.comp_assoc, C.inert_comp_segal_mk]
      match r, hr with
      | 0, _ => exact htoTriple_0
      | 1, _ => exact htoTriple_1
  rw [hpairA, ← C.comp_assoc, ← calgHom_comm_map φ.algHom act2, C.comp_assoc]
  congr 1
  rw [algActList_eq_map A act2]
  apply algActList_comp_active A
  · intro k; rw [mem_activeList, decide_eq_true_eq]
    erw [C.over_segal_mk]
    constructor
    · rintro ⟨hm, hS⟩
      have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) hS
      rw [if_neg hne_r0]
      rcases List.mem_cons.1 hm with heq | hrest
      · exact ⟨⟨0, by omega⟩, (mem_activeList _).2 rfl, by rw [if_pos ⟨heq, hS⟩]⟩
      · cases Decidable.em (finFst k = i₀) with
        | inl heq => exact ⟨⟨0, by omega⟩, (mem_activeList _).2 rfl, by rw [if_pos ⟨heq, hS⟩]⟩
        | inr hne =>
          exact ⟨⟨1, by omega⟩, (mem_activeList _).2 rfl,
            by rw [if_neg (fun h => hne h.1), if_pos ⟨hrest, hS⟩]⟩
    · rintro ⟨r, hr, hval⟩
      cases Decidable.em (finSnd k = r₀) with
      | inl h2 => rw [if_pos h2] at hval; cases hval
      | inr h2 =>
        rw [if_neg h2] at hval
        cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
        | inl h1 => exact ⟨h1.1.symm ▸ List.mem_cons_self, h1.2⟩
        | inr h1 =>
          rw [if_neg h1] at hval
          cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
          | inl h3 => exact ⟨List.mem_cons_of_mem i₀ h3.1, h3.2⟩
          | inr h3 => rw [if_neg h3] at hval; cases hval
  · intro ⟨r, hr⟩
    have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
    have hact2L : activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)) = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
    have hr2 : r < 2 := by rw [hact2L] at hr; exact hr
    cases r with
    | zero =>
      refine ⟨S.map (fun r => finProdIdx i₀ r),
        nodup_map (fun r₁ r₂ h => by
          have h1 := congrArg (fun z : Fin (m * p) => z.val % p) h
          dsimp only [finProdIdx] at h1
          have h1' : (r₁.val + p * i₀.val) % p = (r₂.val + p * i₀.val) % p := by
            have ha1 : i₀.val * p + r₁.val = r₁.val + p * i₀.val := by rw [Nat.add_comm, Nat.mul_comm]
            have ha2 : i₀.val * p + r₂.val = r₂.val + p * i₀.val := by rw [Nat.add_comm, Nat.mul_comm]
            rw [← ha1, ← ha2]; exact h1
          have hmod1 : (r₁.val + p * i₀.val) % p = r₁.val := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt]
          have hmod2 : (r₂.val + p * i₀.val) % p = r₂.val := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt]
          exact Fin.ext (hmod1.symm.trans (h1'.trans hmod2))) hS_nd,
        (fun k hk => by
          obtain ⟨r', hrS, rfl⟩ := List.mem_map.1 hk
          dsimp only [Z, gridColor, F, modToCMObj, modObj]
          have hs : finSnd (finProdIdx i₀ r') = r' := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.isLt]
          rw [hs, hS_false r' hrS]),
        (fun k => by
          erw [C.over_segal_mk]
          have he0 : (activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)))[0] = ⟨0, by omega⟩ := rfl
          erw [he0]
          constructor
          · intro hm; obtain ⟨r', hrS, rfl⟩ := List.mem_map.1 hm
            have hf : finFst (finProdIdx i₀ r') = i₀ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r'.isLt, Nat.zero_add]
            have hs : finSnd (finProdIdx i₀ r') = r' := by
              apply Fin.ext; dsimp only [finSnd, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.isLt]
            rw [if_neg (by rw [hs]; exact hS_ne r' hrS), if_pos ⟨hf, hs.symm ▸ hrS⟩]
          · intro hval
            cases Decidable.em (finSnd k = r₀) with
            | inl h2 => rw [if_pos h2] at hval; cases hval
            | inr h2 =>
              rw [if_neg h2] at hval
              cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
              | inl h1 =>
                refine List.mem_map.2 ⟨finSnd k, h1.2, ?_⟩
                rw [← h1.1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
              | inr h1 =>
                rw [if_neg h1] at hval
                cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                | inl h3 => rw [if_pos h3] at hval; cases hval
                | inr h3 => rw [if_neg h3] at hval; cases hval), ?_⟩
      have he0 : (activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)))[0] = ⟨0, by omega⟩ := rfl
      erw [he0, C.inert_comp_segal_mk, operadCast_rfl]; exact haRow
    | succ r' =>
      cases r' with
      | succ _ => exact False.elim (by omega)
      | zero =>
        refine ⟨P_rest, activeList_nodup _ _,
          (fun k hk => by
            have hp := of_decide_eq_true ((mem_activeList k).1 hk)
            dsimp only [Z, gridColor, F, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2]),
          (fun k => by
            erw [C.over_segal_mk]
            have he1 : (activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)))[1] = ⟨1, by omega⟩ := rfl
            erw [he1]; rw [mem_activeList, decide_eq_true_eq]
            constructor
            · intro h3
              have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) h3.2
              have hne1 : ¬ (finFst k = i₀ ∧ finSnd k ∈ S) := fun h => hi₀_not_rest (h.1 ▸ h3.1)
              rw [if_neg hne_r0, if_neg hne1, if_pos h3]
            · intro hval
              cases Decidable.em (finSnd k = r₀) with
              | inl h2 => rw [if_pos h2] at hval; cases hval
              | inr h2 =>
                rw [if_neg h2] at hval
                cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
                | inl h1 => rw [if_pos h1] at hval; cases hval
                | inr h1 =>
                  rw [if_neg h1] at hval
                  cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                  | inl h3 => exact h3
                  | inr h3 => rw [if_neg h3] at hval; cases hval), ?_⟩
        have he1 : (activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)))[1] = ⟨1, by omega⟩ := rfl
        erw [he1, C.inert_comp_segal_mk, operadCast_rfl]

private theorem modHom_act_list_step {C : Operad1} {m n p : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    (φ : ModOperadHom M N) (j : Fin n)
    {X : Fin p → Bool} (r₀ : Fin p)
    (S : List (Fin p)) (hS_nd : S.Nodup)
    (hS_false : ∀ r, r ∈ S → X r = false)
    (hS_ne : ∀ r, r ∈ S → r ≠ r₀)
    (i₀ : Fin m) (rest : List (Fin m)) (hi₀_not_rest : i₀ ∉ rest)
    (hrest_over : ∀ i, i ∈ rest → φ.over i = some j)
    (aRow : Fin m → C.Hom (m * p) 1 (gridColor (fun i => modToCMObj A (M i)) X) (fun _ => A.obj ()))
    (haRow : aRow i₀ = algActList A (gridColor (fun i => modToCMObj A (M i)) X) (S.map (fun r => finProdIdx i₀ r))
      (nodup_map (fun r₁ r₂ h => by
        have h1 := congrArg (fun z : Fin (m * p) => z.val % p) h
        dsimp only [finProdIdx] at h1
        rw [Nat.add_comm, Nat.mul_comm i₀.val p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt,
            Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt] at h1
        exact Fin.ext h1) hS_nd)
      (fun k hk => by
        obtain ⟨r, hrS, rfl⟩ := List.mem_map.1 hk
        dsimp only [gridColor, modToCMObj, modObj]
        have hmod : (finSnd (finProdIdx i₀ r)) = r := by
          apply Fin.ext; dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        rw [hmod, hS_false r hrS]))
    (actRest : C.Hom (m * p) m (gridColor (fun i => modToCMObj A (M i)) X) (fun i => (M i).obj))
    (modBase : C.Hom (m * p) 1 (gridColor (fun i => modToCMObj A (M i)) X) (fun _ => (N j).obj))
    (hmodBase_over : C.over modBase = fun k => if finSnd k = r₀ then (if φ.over (finFst k) = some j then some ⟨0, Nat.zero_lt_one⟩ else none) else none)
    (prep : C.Hom (m * p) (m + 1) (gridColor (fun i => modToCMObj A (M i)) X) (prependAlg M))
    (prep_over : C.over prep = fun k =>
      if finFst k = i₀ ∧ finSnd k ∈ S then some ⟨0, Nat.zero_lt_succ m⟩
      else if finSnd k = r₀ then some ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩
      else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩
      else none)
    (prep_inert_zero : C.comp (C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩) prep = aRow i₀)
    (hdrop : C.comp (C.segal_mk (fun k : Fin (m + 1) => match k with | ⟨0, _⟩ => none | ⟨r + 1, hr⟩ => some ⟨r, Nat.lt_of_succ_lt_succ hr⟩)
      (prependAlg M) (fun i => (M i).obj)
      (fun i => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => by
        erw [C.over_inert]; funext ⟨k, hk⟩; cases k with
        | zero => rfl
        | succ r =>
          dsimp only [finStarComp, inertProj]
          cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i) with
          | inl h =>
            have h1 : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := Fin.ext (congrArg (fun z : Fin m => z.val + 1) h)
            rw [if_pos h1, if_pos h]
          | inr h =>
            have h1 : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := fun heq =>
              h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
            rw [if_neg h1, if_neg h])) prep = actRest)
    (hih : C.comp (C.inert (fun j' => (N j').obj) j) (C.comp φ.hom actRest) =
      C.comp (N j).act
        (C.segal_mk (fun k =>
          if finSnd k = r₀ then (if φ.over (finFst k) = some j then some ⟨1, by omega⟩ else none)
          else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨0, by omega⟩
          else none)
          (gridColor (fun i => modToCMObj A (M i)) X) (pair2 (B.obj ()) (N j).obj)
          (fun b => match b with
            | ⟨0, _⟩ => C.comp (φ.algHom.1.app ())
                (algActList A (gridColor (fun i => modToCMObj A (M i)) X)
                  (activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S)))
                  (activeList_nodup _ _) (fun k hk => by
                    have hp := of_decide_eq_true ((mem_activeList k).1 hk)
                    dsimp only [gridColor, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2]))
            | ⟨1, _⟩ => modBase)
          (fun b => by
            match b with
            | ⟨0, _⟩ =>
              erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, algActList_over]
              funext k; dsimp only [finStarComp, finStarId, inertProj]
              cases Decidable.em (finSnd k = r₀) with
              | inl hsr =>
                rw [if_pos hsr]
                have hnm : k ∉ activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S)) := fun hm =>
                  hS_ne (finSnd k) (of_decide_eq_true ((mem_activeList k).1 hm)).2 hsr
                rw [if_neg hnm]
                cases Decidable.em (φ.over (finFst k) = some j) with
                | inl h => rw [if_pos h]; rfl
                | inr h => rw [if_neg h]
              | inr hsr =>
                rw [if_neg hsr]
                cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                | inl h2 =>
                  have hm : k ∈ activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S)) := (mem_activeList k).2 (decide_eq_true h2)
                  rw [if_pos h2, if_pos hm]; rfl
                | inr h2 =>
                  have hnm : k ∉ activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S)) := fun hm => h2 (of_decide_eq_true ((mem_activeList k).1 hm))
                  rw [if_neg h2, if_neg hnm]
            | ⟨1, _⟩ =>
              rw [hmodBase_over]; funext k; dsimp only [finStarComp, inertProj]
              cases Decidable.em (finSnd k = r₀) with
              | inl hsr =>
                rw [if_pos hsr, if_pos hsr]
                cases Decidable.em (φ.over (finFst k) = some j) with
                | inl h => rw [if_pos h, if_pos h]; rfl
                | inr h => rw [if_neg h, if_neg h]
              | inr hsr =>
                rw [if_neg hsr, if_neg hsr]
                cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                | inl h2 => rw [if_pos h2]; rfl
                | inr h2 => rw [if_neg h2]))) :
    C.comp (C.comp (N j).act
      (C.segal_mk
        (fun k : Fin (m + 1) => match k with
          | ⟨0, _⟩ => some ⟨0, by omega⟩
          | ⟨r + 1, hr⟩ => match φ.over ⟨r, Nat.lt_of_succ_lt_succ hr⟩ with
            | some j' => if j' = j then some ⟨1, by omega⟩ else none
            | none => none)
        (prependAlg M) (pair2 (B.obj ()) (N j).obj)
        (fun b => match b with
          | ⟨0, _⟩ => C.comp (φ.algHom.1.app ()) (C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩)
          | ⟨1, _⟩ => C.comp (C.inert (fun j' => (N j').obj) j)
            (C.comp φ.hom
              (C.segal_mk
                (fun k : Fin (m + 1) => match k with
                  | ⟨0, _⟩ => none
                  | ⟨r + 1, hr⟩ => some ⟨r, Nat.lt_of_succ_lt_succ hr⟩)
                (prependAlg M) (fun i => (M i).obj)
                (fun i => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                (fun i => by
                  erw [C.over_inert]; funext ⟨k, hk⟩; cases k with
                  | zero => rfl
                  | succ r =>
                    dsimp only [finStarComp, inertProj]
                    cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i) with
                    | inl h =>
                      have h1 : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := Fin.ext (congrArg (fun z : Fin m => z.val + 1) h)
                      rw [if_pos h1, if_pos h]
                    | inr h =>
                      have h1 : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := fun heq =>
                        h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
                      rw [if_neg h1, if_neg h]))))
        (fun b => by
          match b with
          | ⟨0, _⟩ =>
            erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, C.over_inert]
            funext ⟨k, hk⟩; cases k with
            | zero => rfl
            | succ r =>
              dsimp only [finStarComp, finStarId, inertProj]
              cases φ.over ⟨r, Nat.lt_of_succ_lt_succ hk⟩ with
              | none => rfl
              | some j' =>
                dsimp only; cases Decidable.em (j' = j) with
                | inl h => rw [if_pos h]; rfl
                | inr h => rw [if_neg h]; rfl
          | ⟨1, _⟩ =>
            erw [C.over_comp, C.over_inert, C.over_comp, φ.over_hom, C.over_segal_mk]
            funext ⟨k, hk⟩; cases k with
            | zero => rfl
            | succ r =>
              dsimp only [finStarComp, inertProj]
              cases φ.over ⟨r, Nat.lt_of_succ_lt_succ hk⟩ with
              | none => rfl
              | some j' =>
                dsimp only; cases Decidable.em (j' = j) with
                | inl h => rw [if_pos h, if_pos h]; rfl
                | inr h => rw [if_neg h, if_neg h])))
      prep =
    C.comp (N j).act
      (C.segal_mk (fun k =>
        if finSnd k = r₀ then (if φ.over (finFst k) = some j then some ⟨1, by omega⟩ else none)
        else if finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S then some ⟨0, by omega⟩
        else none)
        (gridColor (fun i => modToCMObj A (M i)) X) (pair2 (B.obj ()) (N j).obj)
        (fun b => match b with
          | ⟨0, _⟩ => C.comp (φ.algHom.1.app ())
              (algActList A (gridColor (fun i => modToCMObj A (M i)) X)
                (activeList (m * p) (fun k => decide (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S)))
                (activeList_nodup _ _) (fun k hk => by
                  have hp := of_decide_eq_true ((mem_activeList k).1 hk)
                  dsimp only [gridColor, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2]))
          | ⟨1, _⟩ => modBase)
        (fun b => by
          match b with
          | ⟨0, _⟩ =>
            erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, algActList_over]
            funext k; dsimp only [finStarComp, finStarId, inertProj]
            cases Decidable.em (finSnd k = r₀) with
            | inl hsr =>
              rw [if_pos hsr]
              have hnm : k ∉ activeList (m * p) (fun k => decide (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S)) := fun hm =>
                hS_ne (finSnd k) (of_decide_eq_true ((mem_activeList k).1 hm)).2 hsr
              rw [if_neg hnm]
              cases Decidable.em (φ.over (finFst k) = some j) with
              | inl h => rw [if_pos h]; rfl
              | inr h => rw [if_neg h]
            | inr hsr =>
              rw [if_neg hsr]
              cases Decidable.em (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S) with
              | inl h2 =>
                have hm : k ∈ activeList (m * p) (fun k => decide (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S)) := (mem_activeList k).2 (decide_eq_true h2)
                rw [if_pos h2, if_pos hm]; rfl
              | inr h2 =>
                have hnm : k ∉ activeList (m * p) (fun k => decide (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S)) := fun hm => h2 (of_decide_eq_true ((mem_activeList k).1 hm))
                rw [if_neg h2, if_neg hnm]
          | ⟨1, _⟩ =>
            rw [hmodBase_over]; funext k; dsimp only [finStarComp, inertProj]
            cases Decidable.em (finSnd k = r₀) with
            | inl hsr =>
              rw [if_pos hsr, if_pos hsr]
              cases Decidable.em (φ.over (finFst k) = some j) with
              | inl h => rw [if_pos h, if_pos h]; rfl
              | inr h => rw [if_neg h, if_neg h]
            | inr hsr =>
              rw [if_neg hsr, if_neg hsr]
              cases Decidable.em (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S) with
              | inl h2 => rw [if_pos h2]; rfl
              | inr h2 => rw [if_neg h2])) := by
  let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
  let Z : Fin (m * p) → C.Color := gridColor F X
  have haRow_over : C.over (aRow i₀) = fun k => if k ∈ S.map (fun r => finProdIdx i₀ r) then some ⟨0, Nat.zero_lt_one⟩ else none := by
    rw [haRow, algActList_over]
  let P_rest := activeList (m * p) (fun k => decide (finFst k ∈ rest ∧ finSnd k ∈ S))
  let aRest : C.Hom (m * p) 1 Z (fun _ => B.obj ()) :=
    C.comp (φ.algHom.1.app ())
      (algActList A Z P_rest (activeList_nodup _ _) (fun k hk => by
        have hp := of_decide_eq_true ((mem_activeList k).1 hk)
        dsimp only [Z, gridColor, F, modToCMObj, modObj]
        rw [hS_false (finSnd k) hp.2]))
  let toTriple : C.Hom (m * p) 3 Z (triple3 (B.obj ()) (N j).obj) :=
    C.segal_mk (fun k =>
      if finSnd k = r₀ then (if φ.over (finFst k) = some j then some ⟨2, by omega⟩ else none)
      else if finFst k = i₀ ∧ finSnd k ∈ S then some ⟨0, by omega⟩
      else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨1, by omega⟩
      else none)
      Z (triple3 (B.obj ()) (N j).obj)
      (fun r => match r with
        | ⟨0, _⟩ => C.comp (φ.algHom.1.app ()) (aRow i₀)
        | ⟨1, _⟩ => aRest
        | ⟨2, _⟩ => modBase)
      (fun r => by
        have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
        match r with
        | ⟨0, _⟩ =>
          erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, haRow_over]
          funext k; dsimp only [finStarComp, finStarId, inertProj]
          cases Decidable.em (finSnd k = r₀) with
          | inl hsr =>
            rw [if_pos hsr]
            have hnm : k ∉ S.map (fun r => finProdIdx i₀ r) := by
              intro hm; obtain ⟨r', hrS, hEq⟩ := List.mem_map.1 hm
              have hs : finSnd k = r' := by
                rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.isLt]
              exact hS_ne r' hrS (hs.symm.trans hsr)
            rw [if_neg hnm]
            cases Decidable.em (φ.over (finFst k) = some j) with
            | inl h => rw [if_pos h]; rfl
            | inr h => rw [if_neg h]
          | inr hsr =>
            rw [if_neg hsr]
            cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
            | inl h1 =>
              have hm : k ∈ S.map (fun r => finProdIdx i₀ r) := by
                refine List.mem_map.2 ⟨finSnd k, h1.2, ?_⟩
                rw [← h1.1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
              rw [if_pos h1, if_pos hm]; rfl
            | inr h1 =>
              have hnm : k ∉ S.map (fun r => finProdIdx i₀ r) := by
                intro hm; obtain ⟨r', hrS, hEq⟩ := List.mem_map.1 hm
                apply h1; constructor
                · rw [← hEq]; apply Fin.ext; dsimp only [finFst, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r'.isLt, Nat.zero_add]
                · have hs : finSnd k = r' := by
                    rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.isLt]
                  rw [hs]; exact hrS
              rw [if_neg h1, if_neg hnm]
              cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
              | inl h2 => rw [if_pos h2]; rfl
              | inr h2 => rw [if_neg h2]
        | ⟨1, _⟩ =>
          dsimp only [aRest]
          erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, algActList_over]
          funext k; dsimp only [finStarComp, finStarId, inertProj]
          cases Decidable.em (finSnd k = r₀) with
          | inl hsr =>
            rw [if_pos hsr]
            have hnm : k ∉ P_rest := fun hm =>
              hS_ne (finSnd k) (of_decide_eq_true ((mem_activeList k).1 hm)).2 hsr
            rw [if_neg hnm]
            cases Decidable.em (φ.over (finFst k) = some j) with
            | inl h => rw [if_pos h]; rfl
            | inr h => rw [if_neg h]
          | inr hsr =>
            rw [if_neg hsr]
            cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
            | inl h1 =>
              have hnm : k ∉ P_rest := fun hm =>
                hi₀_not_rest (h1.1 ▸ (of_decide_eq_true ((mem_activeList k).1 hm)).1)
              rw [if_pos h1, if_neg hnm]; rfl
            | inr h1 =>
              rw [if_neg h1]
              cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
              | inl h2 =>
                have hm : k ∈ P_rest := (mem_activeList k).2 (decide_eq_true h2)
                rw [if_pos h2, if_pos hm]; rfl
              | inr h2 =>
                have hnm : k ∉ P_rest := fun hm => h2 (of_decide_eq_true ((mem_activeList k).1 hm))
                rw [if_neg h2, if_neg hnm]
        | ⟨2, _⟩ =>
          rw [hmodBase_over]; funext k; dsimp only [finStarComp, inertProj]
          cases Decidable.em (finSnd k = r₀) with
          | inl hsr =>
            rw [if_pos hsr, if_pos hsr]
            cases Decidable.em (φ.over (finFst k) = some j) with
            | inl h => rw [if_pos h, if_pos h]; rfl
            | inr h => rw [if_neg h, if_neg h]
          | inr hsr =>
            rw [if_neg hsr, if_neg hsr]
            cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
            | inl h1 => rw [if_pos h1]; rfl
            | inr h1 =>
              rw [if_neg h1]
              cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
              | inl h2 => rw [if_pos h2]; rfl
              | inr h2 => rw [if_neg h2])
  let leftStep : C.Hom 3 2 (triple3 (B.obj ()) (N j).obj) (pair2 (B.obj ()) (N j).obj) :=
    C.segal_mk (fun i => if i.val = 2 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩)
      (triple3 (B.obj ()) (N j).obj) (pair2 (B.obj ()) (N j).obj)
      (fun b => match b with
        | ⟨0, _⟩ => C.comp (B.map act2)
          (C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
            (triple3 (B.obj ()) (N j).obj) (fun _ : Fin 2 => B.obj ())
            (fun k => match k with
              | ⟨0, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨0, by omega⟩
              | ⟨1, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨1, by omega⟩)
            (fun k => by match k with
              | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
              | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl))
        | ⟨1, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨2, by omega⟩)
      (fun b => by match b with
        | ⟨0, _⟩ => dsimp only; erw [C.over_comp, B.over_map, C.over_segal_mk]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
  let rightStep : C.Hom 3 2 (triple3 (B.obj ()) (N j).obj) (pair2 (B.obj ()) (N j).obj) :=
    C.segal_mk (fun i => if i.val = 0 then some ⟨0, by omega⟩ else some ⟨1, by omega⟩)
      (triple3 (B.obj ()) (N j).obj) (pair2 (B.obj ()) (N j).obj)
      (fun b => match b with
        | ⟨0, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨0, by omega⟩
        | ⟨1, _⟩ => C.comp (N j).act
          (C.segal_mk (fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none)
            (triple3 (B.obj ()) (N j).obj) (pair2 (B.obj ()) (N j).obj)
            (fun k => match k with
              | ⟨0, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨1, by omega⟩
              | ⟨1, _⟩ => C.inert (triple3 (B.obj ()) (N j).obj) ⟨2, by omega⟩)
            (fun k => by match k with
              | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
              | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)))
      (fun b => by match b with
        | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | ⟨1, _⟩ => dsimp only; erw [C.over_comp, (N j).over_act, C.over_segal_mk]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
  rw [C.comp_assoc]
  refine Eq.trans (congrArg (C.comp (N j).act) (show _ = C.comp rightStep toTriple by
    apply C.segal_ext
    · erw [C.over_comp, C.over_segal_mk, prep_over]
      dsimp only [rightStep, toTriple]; erw [C.over_comp, C.over_segal_mk, C.over_segal_mk]
      funext k; dsimp only [finStarComp]
      cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
      | inl h1 =>
        have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) h1.2
        rw [if_pos h1, if_neg hne_r0, if_pos h1]; rfl
      | inr h1 =>
        rw [if_neg h1]
        cases Decidable.em (finSnd k = r₀) with
        | inl h2 =>
          rw [if_pos h2]; dsimp only
          cases hφ : φ.over (finFst k) with
          | none => rw [if_pos h2, if_neg (fun h => by cases h)]
          | some j' =>
            dsimp only
            cases Decidable.em (j' = j) with
            | inl hj' => subst hj'; rw [if_pos rfl, if_pos h2, if_pos rfl]; rfl
            | inr hj' => rw [if_neg hj', if_pos h2, if_neg (fun h => hj' (Option.some.inj h))]
        | inr h2 =>
          rw [if_neg h2, if_neg h2, if_neg h1]
          cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
          | inl h3 =>
            have hφ := hrest_over (finFst k) h3.1
            rw [if_pos h3, if_pos h3]; dsimp only; rw [hφ]; dsimp only; rw [if_pos rfl]; rfl
          | inr h3 => rw [if_neg h3, if_neg h3]
    · intro ⟨b, hb⟩
      refine Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans (congrArg (fun g => C.comp g prep) (C.inert_comp_segal_mk _ _ _ _ _ ⟨b, hb⟩)) ?_)
      refine Eq.trans ?_ (Eq.trans (congrArg (fun g => C.comp g toTriple) (C.inert_comp_segal_mk _ _ _ _ _ ⟨b, hb⟩).symm) (C.comp_assoc _ _ toTriple))
      match b, hb with
      | 0, _ =>
        dsimp only [toTriple]; rw [C.inert_comp_segal_mk, C.comp_assoc, prep_inert_zero]
      | 1, _ =>
        rw [C.comp_assoc, C.comp_assoc, hdrop, hih, C.comp_assoc]
        congr 1; apply C.segal_ext
        · erw [C.over_segal_mk, C.over_comp, C.over_segal_mk]; dsimp only [toTriple]; erw [C.over_segal_mk]
          funext k; dsimp only [finStarComp]
          cases Decidable.em (finSnd k = r₀) with
          | inl h2 =>
            rw [if_pos h2, if_pos h2]
            cases Decidable.em (φ.over (finFst k) = some j) with
            | inl h => rw [if_pos h, if_pos h]; rfl
            | inr h => rw [if_neg h, if_neg h]
          | inr h2 =>
            rw [if_neg h2, if_neg h2]
            cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
            | inl h1 =>
              have hnm : ¬ (finFst k ∈ rest ∧ finSnd k ∈ S) := fun h => hi₀_not_rest (h1.1 ▸ h.1)
              rw [if_neg hnm, if_pos h1]; rfl
            | inr h1 =>
              rw [if_neg h1]
              cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
              | inl h3 => rw [if_pos h3, if_pos h3]; rfl
              | inr h3 => rw [if_neg h3, if_neg h3]
        · intro ⟨r, hr⟩
          rw [← C.comp_assoc, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
          match r, hr with
          | 0, _ => dsimp only [toTriple]; rw [C.inert_comp_segal_mk]
          | 1, _ => dsimp only [toTriple]; rw [C.inert_comp_segal_mk])) ?_
  have hassoc : C.comp (N j).act (C.comp rightStep toTriple) = C.comp (N j).act (C.comp leftStep toTriple) := by
    rw [← C.comp_assoc, ← C.comp_assoc]; dsimp only [leftStep, rightStep]; erw [(N j).assoc_act]; rfl
  refine Eq.trans hassoc (congrArg (C.comp (N j).act) ?_)
  apply C.segal_ext
  · erw [C.over_comp, C.over_segal_mk]; dsimp only [leftStep, toTriple]; erw [C.over_segal_mk, C.over_segal_mk]
    funext k; dsimp only [finStarComp]
    cases Decidable.em (finSnd k = r₀) with
    | inl h2 =>
      rw [if_pos h2, if_pos h2]
      cases Decidable.em (φ.over (finFst k) = some j) with
      | inl h => rw [if_pos h, if_pos h]; rfl
      | inr h => rw [if_neg h, if_neg h]
    | inr h2 =>
      rw [if_neg h2, if_neg h2]
      cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
      | inl h1 =>
        rw [if_pos h1, if_pos ⟨h1.1.symm ▸ List.mem_cons_self, h1.2⟩]; rfl
      | inr h1 =>
        rw [if_neg h1]
        cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
        | inl h3 => rw [if_pos h3, if_pos ⟨List.mem_cons_of_mem i₀ h3.1, h3.2⟩]; rfl
        | inr h3 =>
          have hnm : ¬ (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S) := by
            rintro ⟨hm, hS⟩; rcases List.mem_cons.1 hm with heq | hrest
            · exact h1 ⟨heq, hS⟩
            · exact h3 ⟨hrest, hS⟩
          rw [if_neg h3, if_neg hnm]
  · intro ⟨b, hb⟩
    erw [← C.comp_assoc, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
    match b, hb with
    | 0, _ =>
      exact modHom_act_list_mulA φ j r₀ S hS_nd hS_false hS_ne i₀ rest hi₀_not_rest toTriple
        (by dsimp only [toTriple]; exact C.over_segal_mk _ _ _ _ _)
        aRow haRow
        (by dsimp only [toTriple]; exact C.inert_comp_segal_mk _ _ _ _ _ ⟨0, by omega⟩)
        (by dsimp only [toTriple]; exact C.inert_comp_segal_mk _ _ _ _ _ ⟨1, by omega⟩)
    | 1, _ => dsimp only [toTriple]; rw [C.inert_comp_segal_mk]

private theorem modHom_act_list {C : Operad1} {m n p : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    (φ : ModOperadHom M N) (j : Fin n)
    {X : Fin p → Bool} (r₀ : Fin p) (hr₀ : X r₀ = true)
    (S : List (Fin p)) (hS_nd : S.Nodup)
    (hS_false : ∀ r, r ∈ S → X r = false)
    (hS_ne : ∀ r, r ∈ S → r ≠ r₀)
    (L : List (Fin m)) (hL_nd : L.Nodup)
    (hL_over : ∀ i, i ∈ L → φ.over i = some j) :
    let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
    let Z : Fin (m * p) → C.Color := gridColor F X
    let aRow : Fin m → C.Hom (m * p) 1 Z (fun _ => A.obj ()) :=
      fun i => algActList A Z (S.map (fun r => finProdIdx i r))
        (nodup_map (fun r₁ r₂ h => by
          have h1 := congrArg (fun z : Fin (m * p) => z.val % p) h
          dsimp only [finProdIdx] at h1
          rw [Nat.add_comm, Nat.mul_comm i.val p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt,
              Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt] at h1
          exact Fin.ext h1) hS_nd)
        (fun k hk => by
          obtain ⟨r, hrS, rfl⟩ := List.mem_map.1 hk
          dsimp only [Z, gridColor, F, modToCMObj, modObj]
          have hmod : (finSnd (finProdIdx i r)) = r := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          rw [hmod, hS_false r hrS])
    let mRow : ∀ i : Fin m, C.Hom (m * p) 1 Z (fun _ => (M i).obj) :=
      fun i => operadCast rfl (congrArg (fun z _ => z) (by
        dsimp only [Z, gridColor, F, modToCMObj, modObj]
        have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
        have hfst : finFst (finProdIdx i r₀) = i := by
          apply Fin.ext; dsimp only [finFst, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r₀.isLt, Nat.zero_add]
        have hsnd : finSnd (finProdIdx i r₀) = r₀ := by
          apply Fin.ext; dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₀.isLt]
        rw [hfst, hsnd, hr₀])) (C.inert Z (finProdIdx i r₀))
    let actOn : (K : List (Fin m)) → C.Hom (m * p) m Z (fun i => (M i).obj) := fun K =>
      C.segal_mk (fun k =>
        if finSnd k = r₀ then some (finFst k)
        else if finFst k ∈ K ∧ finSnd k ∈ S then some (finFst k)
        else none)
        Z (fun i => (M i).obj)
        (fun i =>
          if i ∈ K then
            C.comp (M i).act
              (C.segal_mk (fun k =>
                if finFst k = i ∧ finSnd k = r₀ then some ⟨1, by omega⟩
                else if finFst k = i ∧ finSnd k ∈ S then some ⟨0, by omega⟩
                else none)
                Z (pair2 (A.obj ()) (M i).obj)
                (fun b => match b with | ⟨0, _⟩ => aRow i | ⟨1, _⟩ => mRow i)
                (fun b => by
                  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
                  match b with
                  | ⟨0, _⟩ =>
                    dsimp only [aRow]; rw [algActList_over]; funext k
                    dsimp only [finStarComp, inertProj]
                    cases Decidable.em (finFst k = i ∧ finSnd k = r₀) with
                    | inl h1 =>
                      rw [if_pos h1]
                      have hnm : k ∉ S.map (fun r => finProdIdx i r) := by
                        intro hm; obtain ⟨r, hrS, hEq⟩ := List.mem_map.1 hm
                        have hs : finSnd k = r := by
                          rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
                        exact hS_ne r hrS (hs.symm.trans h1.2)
                      rw [if_neg hnm]; rfl
                    | inr h1 =>
                      rw [if_neg h1]
                      cases Decidable.em (finFst k = i ∧ finSnd k ∈ S) with
                      | inl h2 =>
                        have hmem : k ∈ S.map (fun r => finProdIdx i r) := by
                          refine List.mem_map.2 ⟨finSnd k, h2.2, ?_⟩
                          rw [← h2.1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                          rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
                        rw [if_pos h2, if_pos hmem]; rfl
                      | inr h2 =>
                        have hnm : k ∉ S.map (fun r => finProdIdx i r) := by
                          intro hm; obtain ⟨r, hrS, hEq⟩ := List.mem_map.1 hm
                          apply h2; constructor
                          · rw [← hEq]; apply Fin.ext; dsimp only [finFst, finProdIdx]
                            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
                          · have hs : finSnd k = r := by
                              rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
                            rw [hs]; exact hrS
                        rw [if_neg h2, if_neg hnm]
                  | ⟨1, _⟩ =>
                    dsimp only [mRow]; rw [operadCast_over, C.over_inert]; funext k
                    dsimp only [finStarComp, inertProj]
                    cases Decidable.em (finFst k = i ∧ finSnd k = r₀) with
                    | inl h1 =>
                      have hkEq : k = finProdIdx i r₀ := by
                        rw [← h1.1, ← h1.2]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                        have hdm := Nat.div_add_mod k.val p; rw [Nat.mul_comm p (k.val / p)] at hdm; exact hdm.symm
                      rw [if_pos h1, if_pos hkEq]; rfl
                    | inr h1 =>
                      have hkNe : k ≠ finProdIdx i r₀ := by
                        intro hEq; apply h1; rw [hEq]; constructor
                        · apply Fin.ext; dsimp only [finFst, finProdIdx]
                          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r₀.isLt, Nat.zero_add]
                        · apply Fin.ext; dsimp only [finSnd, finProdIdx]
                          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₀.isLt]
                      rw [if_neg h1, if_neg hkNe]
                      cases Decidable.em (finFst k = i ∧ finSnd k ∈ S) with
                      | inl h2 => rw [if_pos h2]; rfl
                      | inr h2 => rw [if_neg h2]))
          else mRow i)
        (fun i => by
          have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
          cases Decidable.em (i ∈ K) with
          | inl hiK =>
            rw [if_pos hiK, C.over_comp, (M i).over_act, C.over_segal_mk]
            funext k; dsimp only [finStarComp, act2, inertProj]
            cases Decidable.em (finSnd k = r₀) with
            | inl hsr =>
              rw [if_pos hsr]
              cases Decidable.em (finFst k = i) with
              | inl hfi => rw [if_pos ⟨hfi, hsr⟩]; dsimp only; rw [if_pos hfi]
              | inr hfi =>
                have hnm : ¬ (finFst k = i ∧ finSnd k ∈ S) := fun h => hfi h.1
                rw [if_neg (fun h => hfi h.1), if_neg hnm]; dsimp only; rw [if_neg hfi]
            | inr hsr =>
              rw [if_neg hsr]
              cases Decidable.em (finFst k = i ∧ finSnd k ∈ S) with
              | inl h2 =>
                rw [if_neg (fun h => hsr h.2), if_pos h2, if_pos ⟨h2.1.symm ▸ hiK, h2.2⟩]; dsimp only; rw [if_pos h2.1]
              | inr h2 =>
                rw [if_neg (fun h => hsr h.2), if_neg h2]
                cases Decidable.em (finFst k ∈ K ∧ finSnd k ∈ S) with
                | inl h3 =>
                  have hne : finFst k ≠ i := fun hfi => h2 ⟨hfi, h3.2⟩
                  rw [if_pos h3]; dsimp only; rw [if_neg hne]
                | inr h3 => rw [if_neg h3]
          | inr hiK =>
            rw [if_neg hiK]; dsimp only [mRow]; rw [operadCast_over, C.over_inert]
            funext k; dsimp only [finStarComp, inertProj]
            cases Decidable.em (finSnd k = r₀) with
            | inl hsr =>
              rw [if_pos hsr]
              cases Decidable.em (finFst k = i) with
              | inl hfi =>
                have hkEq : k = finProdIdx i r₀ := by
                  rw [← hfi, ← hsr]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                  have hdm := Nat.div_add_mod k.val p; rw [Nat.mul_comm p (k.val / p)] at hdm; exact hdm.symm
                rw [if_pos hkEq]; dsimp only; rw [if_pos hfi]
              | inr hfi =>
                have hkNe : k ≠ finProdIdx i r₀ := by
                  intro hEq; apply hfi; rw [hEq]; apply Fin.ext; dsimp only [finFst, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r₀.isLt, Nat.zero_add]
                rw [if_neg hkNe]; dsimp only; rw [if_neg hfi]
            | inr hsr =>
              have hkNe : k ≠ finProdIdx i r₀ := by
                intro hEq; apply hsr; rw [hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₀.isLt]
              rw [if_neg hsr, if_neg hkNe]
              cases Decidable.em (finFst k ∈ K ∧ finSnd k ∈ S) with
              | inl h3 =>
                have hne : finFst k ≠ i := fun hfi => hiK (hfi ▸ h3.1)
                rw [if_pos h3]; dsimp only; rw [if_neg hne]
              | inr h3 => rw [if_neg h3])
    let P_L : List (Fin (m * p)) := activeList (m * p) (fun k => decide (finFst k ∈ L ∧ finSnd k ∈ S))
    let aL : C.Hom (m * p) 1 Z (fun _ => B.obj ()) :=
      C.comp (φ.algHom.1.app ())
        (algActList A Z P_L (activeList_nodup _ _) (fun k hk => by
          have hp := of_decide_eq_true ((mem_activeList k).1 hk)
          dsimp only [Z, gridColor, F, modToCMObj, modObj]
          rw [hS_false (finSnd k) hp.2]))
    let modBase : C.Hom (m * p) 1 Z (fun _ => (N j).obj) :=
      C.comp (C.inert (fun j' => (N j').obj) j) (C.comp φ.hom (actOn []))
    C.comp (C.inert (fun j' => (N j').obj) j) (C.comp φ.hom (actOn L)) =
      C.comp (N j).act
        (C.segal_mk (fun k =>
          if finSnd k = r₀ then (if φ.over (finFst k) = some j then some ⟨1, by omega⟩ else none)
          else if finFst k ∈ L ∧ finSnd k ∈ S then some ⟨0, by omega⟩
          else none)
          Z (pair2 (B.obj ()) (N j).obj)
          (fun b => match b with | ⟨0, _⟩ => aL | ⟨1, _⟩ => modBase)
          (fun b => by
            match b with
            | ⟨0, _⟩ =>
              dsimp only [aL]
              erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, algActList_over]
              funext k; dsimp only [finStarComp, finStarId, inertProj]
              cases Decidable.em (finSnd k = r₀) with
              | inl hsr =>
                rw [if_pos hsr]
                have hnm : k ∉ P_L := fun hm =>
                  hS_ne (finSnd k) (of_decide_eq_true ((mem_activeList k).1 hm)).2 hsr
                rw [if_neg hnm]
                cases Decidable.em (φ.over (finFst k) = some j) with
                | inl h => rw [if_pos h]; rfl
                | inr h => rw [if_neg h]
              | inr hsr =>
                rw [if_neg hsr]
                cases Decidable.em (finFst k ∈ L ∧ finSnd k ∈ S) with
                | inl h2 =>
                  have hm : k ∈ P_L := (mem_activeList k).2 (decide_eq_true h2)
                  rw [if_pos h2, if_pos hm]; rfl
                | inr h2 =>
                  have hnm : k ∉ P_L := fun hm => h2 (of_decide_eq_true ((mem_activeList k).1 hm))
                  rw [if_neg h2, if_neg hnm]
            | ⟨1, _⟩ =>
              dsimp only [modBase]
              erw [C.over_comp, C.over_comp, C.over_inert, φ.over_hom, C.over_segal_mk]
              funext k; dsimp only [finStarComp, inertProj]
              cases Decidable.em (finSnd k = r₀) with
              | inl hsr =>
                rw [if_pos hsr, if_pos hsr]; dsimp only
                cases Decidable.em (φ.over (finFst k) = some j) with
                | inl h => rw [if_pos h, h]; dsimp only; rw [if_pos rfl, if_pos rfl]
                | inr h =>
                  rw [if_neg h]
                  cases hφ : φ.over (finFst k) with
                  | none => rfl
                  | some j' =>
                    have hne : j' ≠ j := fun hEq => h (hφ.trans (congrArg some hEq))
                    dsimp only; rw [if_neg hne]
              | inr hsr =>
                rw [if_neg hsr, if_neg hsr, if_neg (fun h : finFst k ∈ [] ∧ finSnd k ∈ S => List.not_mem_nil h.1)]
                cases Decidable.em (finFst k ∈ L ∧ finSnd k ∈ S) with
                | inl h2 => rw [if_pos h2]; dsimp only; rw [if_neg (fun h => Nat.zero_ne_one (congrArg Fin.val h))]
                | inr h2 => rw [if_neg h2])) := by
  intro F Z aRow mRow actOn P_L aL modBase
  have actOn_over : ∀ (K : List (Fin m)), C.over (actOn K) = fun k =>
      if finSnd k = r₀ then some (finFst k)
      else if finFst k ∈ K ∧ finSnd k ∈ S then some (finFst k)
      else none := fun K => C.over_segal_mk _ _ _ _ _
  have h_actOn_ov : ∀ (i : Fin m) (b : Fin 2),
      C.over (((fun b : Fin 2 => match b with | ⟨0, _⟩ => aRow i | ⟨1, _⟩ => mRow i) : ∀ b : Fin 2, C.Hom (m * p) 1 Z (fun _ => pair2 (A.obj ()) (M i).obj b)) b) =
        finStarComp (inertProj 2 b) (fun k =>
          if finFst k = i ∧ finSnd k = r₀ then some ⟨1, by omega⟩
          else if finFst k = i ∧ finSnd k ∈ S then some ⟨0, by omega⟩
          else none) := fun i =>
    (fun b => by
                  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
                  match b with
                  | ⟨0, _⟩ =>
                    dsimp only [aRow]; rw [algActList_over]; funext k
                    dsimp only [finStarComp, inertProj]
                    cases Decidable.em (finFst k = i ∧ finSnd k = r₀) with
                    | inl h1 =>
                      rw [if_pos h1]
                      have hnm : k ∉ S.map (fun r => finProdIdx i r) := by
                        intro hm; obtain ⟨r, hrS, hEq⟩ := List.mem_map.1 hm
                        have hs : finSnd k = r := by
                          rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
                        exact hS_ne r hrS (hs.symm.trans h1.2)
                      rw [if_neg hnm]; rfl
                    | inr h1 =>
                      rw [if_neg h1]
                      cases Decidable.em (finFst k = i ∧ finSnd k ∈ S) with
                      | inl h2 =>
                        have hmem : k ∈ S.map (fun r => finProdIdx i r) := by
                          refine List.mem_map.2 ⟨finSnd k, h2.2, ?_⟩
                          rw [← h2.1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                          rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
                        rw [if_pos h2, if_pos hmem]; rfl
                      | inr h2 =>
                        have hnm : k ∉ S.map (fun r => finProdIdx i r) := by
                          intro hm; obtain ⟨r, hrS, hEq⟩ := List.mem_map.1 hm
                          apply h2; constructor
                          · rw [← hEq]; apply Fin.ext; dsimp only [finFst, finProdIdx]
                            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
                          · have hs : finSnd k = r := by
                              rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
                            rw [hs]; exact hrS
                        rw [if_neg h2, if_neg hnm]
                  | ⟨1, _⟩ =>
                    dsimp only [mRow]; rw [operadCast_over, C.over_inert]; funext k
                    dsimp only [finStarComp, inertProj]
                    cases Decidable.em (finFst k = i ∧ finSnd k = r₀) with
                    | inl h1 =>
                      have hkEq : k = finProdIdx i r₀ := by
                        rw [← h1.1, ← h1.2]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                        have hdm := Nat.div_add_mod k.val p; rw [Nat.mul_comm p (k.val / p)] at hdm; exact hdm.symm
                      rw [if_pos h1, if_pos hkEq]; rfl
                    | inr h1 =>
                      have hkNe : k ≠ finProdIdx i r₀ := by
                        intro hEq; apply h1; rw [hEq]; constructor
                        · apply Fin.ext; dsimp only [finFst, finProdIdx]
                          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r₀.isLt, Nat.zero_add]
                        · apply Fin.ext; dsimp only [finSnd, finProdIdx]
                          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₀.isLt]
                      rw [if_neg h1, if_neg hkNe]
                      cases Decidable.em (finFst k = i ∧ finSnd k ∈ S) with
                      | inl h2 => rw [if_pos h2]; rfl
                      | inr h2 => rw [if_neg h2])
  have actOn_inert_mem : ∀ (K : List (Fin m)) (i : Fin m), i ∈ K →
      C.comp (C.inert (fun i' => (M i').obj) i) (actOn K) =
        C.comp (M i).act
          (C.segal_mk (fun k =>
            if finFst k = i ∧ finSnd k = r₀ then some ⟨1, by omega⟩
            else if finFst k = i ∧ finSnd k ∈ S then some ⟨0, by omega⟩
            else none)
            Z (pair2 (A.obj ()) (M i).obj)
            (fun b => match b with | ⟨0, _⟩ => aRow i | ⟨1, _⟩ => mRow i) (h_actOn_ov i)) := by
    intro K i hiK; dsimp only [actOn]; rw [C.inert_comp_segal_mk, if_pos hiK]
  have actOn_inert_not_mem : ∀ (K : List (Fin m)) (i : Fin m), i ∉ K →
      C.comp (C.inert (fun i' => (M i').obj) i) (actOn K) = mRow i := by
    intro K i hiK; dsimp only [actOn]; rw [C.inert_comp_segal_mk, if_neg hiK]
  induction L with
  | nil =>
    have hPnil : P_L = [] := by
      cases h : P_L with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ P_L := h ▸ List.mem_cons_self
        exact False.elim (List.not_mem_nil (of_decide_eq_true ((mem_activeList x).1 hx)).1)
    have haL_unit : aL = C.comp (B.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
        (C.segal_mk (fun _ => none) Z (fun i => B.obj (Fin.elim0 i)) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)) := by
      dsimp only [aL]
      have hperm := algActList_perm A Z P_L [] (activeList_nodup _ _) List.nodup_nil
        (fun k hk => by rw [hPnil] at hk; exact False.elim (List.not_mem_nil hk))
        (fun k hk => False.elim (List.not_mem_nil hk))
        (fun k => by rw [hPnil])
      rw [hperm]; dsimp only [algActList, projSubList]
      erw [empty_alg_eq A _]
      exact empty_alg_calgHom φ.algHom
    symm
    refine Eq.trans (congrArg (C.comp (N j).act) (show _ = C.comp (C.segal_mk (fun _ => some ⟨1, by omega⟩) (fun _ => (N j).obj) (pair2 (B.obj ()) (N j).obj)
          (fun b => match b with
            | ⟨0, _⟩ => C.comp (B.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                (C.segal_mk (fun _ => none) (fun _ => (N j).obj) (fun i => B.obj (Fin.elim0 i)) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k))
            | ⟨1, _⟩ => C.id (fun _ => (N j).obj))
          (fun b => by
            match b with
            | ⟨0, _⟩ => erw [C.over_comp, B.over_map, C.over_segal_mk]; funext _; rfl
            | ⟨1, _⟩ => erw [C.over_id]; funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl))
          modBase by
      apply C.segal_ext
      · erw [C.over_segal_mk, C.over_comp, C.over_segal_mk]
        dsimp only [modBase]
        erw [C.over_comp, C.over_comp, C.over_inert, φ.over_hom, actOn_over]
        funext k; dsimp only [finStarComp, inertProj]
        cases Decidable.em (finSnd k = r₀) with
        | inl hsr =>
          rw [if_pos hsr, if_pos hsr]
          cases Decidable.em (φ.over (finFst k) = some j) with
          | inl h => rw [if_pos h]; dsimp only; rw [h]; dsimp only; rw [if_pos rfl]
          | inr h =>
            rw [if_neg h]; dsimp only
            cases hφ : φ.over (finFst k) with
            | none => rfl
            | some j' =>
              have hne : j' ≠ j := fun hEq => h (hφ.trans (congrArg some hEq))
              dsimp only; rw [if_neg hne]
        | inr hsr =>
          rw [if_neg hsr, if_neg hsr, if_neg (fun h : finFst k ∈ [] ∧ finSnd k ∈ S => List.not_mem_nil h.1)]; rfl
      · intro ⟨b, hb⟩
        rw [C.inert_comp_segal_mk, ← C.comp_assoc, C.inert_comp_segal_mk]
        match b, hb with
        | 0, _ =>
          dsimp only; rw [haL_unit, C.comp_assoc]; congr 1
          apply C.segal_ext
          · erw [C.over_segal_mk, C.over_comp, C.over_segal_mk]; funext k; dsimp only [finStarComp]; cases C.over modBase k <;> rfl
          · intro k; exact Fin.elim0 k
        | 1, _ => rw [C.id_comp])) ?_
    erw [← C.comp_assoc, (N j).unit_act, C.id_comp]
  | cons i₀ rest ih =>
    have hi₀_not_rest : i₀ ∉ rest := (List.nodup_cons.1 hL_nd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.1 hL_nd).2
    have hi₀_over : φ.over i₀ = some j := hL_over i₀ List.mem_cons_self
    have hrest_over : ∀ i, i ∈ rest → φ.over i = some j :=
      fun i hi => hL_over i (List.mem_cons_of_mem i₀ hi)
    let prep : C.Hom (m * p) (m + 1) Z (prependAlg M) :=
      C.segal_mk (fun k =>
        if finFst k = i₀ ∧ finSnd k ∈ S then some ⟨0, Nat.zero_lt_succ m⟩
        else if finSnd k = r₀ then some ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩
        else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩
        else none)
        Z (prependAlg M)
        (fun idx => match idx with
          | ⟨0, _⟩ => aRow i₀
          | ⟨i + 1, hi⟩ => C.comp (C.inert (fun i' => (M i').obj) ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (actOn rest))
        (fun idx => by
          have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
          match idx with
          | ⟨0, _⟩ =>
            dsimp only [aRow]; rw [algActList_over]; funext k
            dsimp only [finStarComp, inertProj]
            cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
            | inl h1 =>
              have hmem : k ∈ S.map (fun r => finProdIdx i₀ r) := by
                refine List.mem_map.2 ⟨finSnd k, h1.2, ?_⟩
                rw [← h1.1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                rw [Nat.mul_comm]; exact Nat.div_add_mod k.val p
              rw [if_pos h1, if_pos hmem]; rfl
            | inr h1 =>
              have hnm : k ∉ S.map (fun r => finProdIdx i₀ r) := by
                intro hm; obtain ⟨r, hrS, hEq⟩ := List.mem_map.1 hm
                apply h1; constructor
                · rw [← hEq]; apply Fin.ext; dsimp only [finFst, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
                · have hs : finSnd k = r := by
                    rw [← hEq]; apply Fin.ext; dsimp only [finSnd, finProdIdx]
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
                  rw [hs]; exact hrS
              rw [if_neg h1, if_neg hnm]
              cases Decidable.em (finSnd k = r₀) with
              | inl h2 => rw [if_pos h2]; dsimp only; rw [if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h))]
              | inr h2 =>
                rw [if_neg h2]
                cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                | inl h3 => rw [if_pos h3]; dsimp only; rw [if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h))]
                | inr h3 => rw [if_neg h3]
          | ⟨i + 1, hi⟩ =>
            dsimp only [actOn]; erw [C.over_comp, C.over_inert, C.over_segal_mk]
            funext k; dsimp only [finStarComp, inertProj]
            cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
            | inl h1 =>
              have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) h1.2
              have hne_rest : ¬ (finFst k ∈ rest ∧ finSnd k ∈ S) := fun h => hi₀_not_rest (h1.1 ▸ h.1)
              rw [if_pos h1, if_neg hne_r0, if_neg hne_rest]
              dsimp only; rw [if_neg (fun h => Nat.succ_ne_zero i (congrArg Fin.val h).symm)]
            | inr h1 =>
              rw [if_neg h1]
              cases Decidable.em (finSnd k = r₀) with
              | inl h2 =>
                rw [if_pos h2, if_pos h2]; dsimp only
                cases Decidable.em (finFst k = ⟨i, Nat.lt_of_succ_lt_succ hi⟩) with
                | inl hfi =>
                  have heq : (⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩ : Fin (m + 1)) = ⟨i + 1, hi⟩ := by
                    apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hfi)
                  rw [if_pos hfi, if_pos heq]
                | inr hfi =>
                  have hne : (⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩ : Fin (m + 1)) ≠ ⟨i + 1, hi⟩ := by
                    intro hEq; apply hfi; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                  rw [if_neg hfi, if_neg hne]
              | inr h2 =>
                rw [if_neg h2, if_neg h2]
                cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                | inl h3 =>
                  rw [if_pos h3, if_pos h3]; dsimp only
                  cases Decidable.em (finFst k = ⟨i, Nat.lt_of_succ_lt_succ hi⟩) with
                  | inl hfi =>
                    have heq : (⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩ : Fin (m + 1)) = ⟨i + 1, hi⟩ := by
                      apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hfi)
                    rw [if_pos hfi, if_pos heq]
                  | inr hfi =>
                    have hne : (⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩ : Fin (m + 1)) ≠ ⟨i + 1, hi⟩ := by
                      intro hEq; apply hfi; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                    rw [if_neg hfi, if_neg hne]
                | inr h3 => rw [if_neg h3, if_neg h3])
    have prep_over : C.over prep = fun k =>
        if finFst k = i₀ ∧ finSnd k ∈ S then some ⟨0, Nat.zero_lt_succ m⟩
        else if finSnd k = r₀ then some ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩
        else if finFst k ∈ rest ∧ finSnd k ∈ S then some ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩
        else none := C.over_segal_mk _ _ _ _ _
    have prep_inert_zero : C.comp (C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩) prep = aRow i₀ :=
      C.inert_comp_segal_mk _ _ _ _ _ ⟨0, Nat.zero_lt_succ m⟩
    have prep_inert_succ : ∀ i : Fin m,
        C.comp (C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) prep =
          C.comp (C.inert (fun i' => (M i').obj) i) (actOn rest) :=
      fun i => C.inert_comp_segal_mk _ _ _ _ _ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hfactor : actOn (i₀ :: rest) = C.comp (slotActHom M i₀) prep := by
      apply C.segal_ext
      · rw [actOn_over, C.over_comp, prep_over]
        dsimp only [slotActHom]
        rw [C.over_segal_mk]
        funext k; dsimp only [finStarComp]
        cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
        | inl h1 =>
          have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) h1.2
          rw [if_neg hne_r0, if_pos ⟨h1.1.symm ▸ List.mem_cons_self, h1.2⟩, if_pos h1]
          dsimp only; rw [h1.1]
        | inr h1 =>
          rw [if_neg h1]
          cases Decidable.em (finSnd k = r₀) with
          | inl h2 => rw [if_pos h2, if_pos h2]
          | inr h2 =>
            rw [if_neg h2, if_neg h2]
            cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
            | inl h3 =>
              rw [if_pos ⟨List.mem_cons_of_mem i₀ h3.1, h3.2⟩, if_pos h3]
            | inr h3 =>
              have hnm : ¬ (finFst k ∈ i₀ :: rest ∧ finSnd k ∈ S) := by
                rintro ⟨hm, hS⟩; rcases List.mem_cons.1 hm with heq | hrest
                · exact h1 ⟨heq, hS⟩
                · exact h3 ⟨hrest, hS⟩
              rw [if_neg hnm, if_neg h3]
      · intro i
        symm; rw [← C.comp_assoc]; dsimp only [slotActHom]
        rw [C.inert_comp_segal_mk]; symm
        cases Decidable.em (i = i₀) with
        | inl hi =>
          subst hi
          rw [actOn_inert_mem (i :: rest) i List.mem_cons_self, dif_pos rfl, operadCast_rfl, C.comp_assoc]
          congr 1; apply C.segal_ext
          · rw [C.over_segal_mk, C.over_comp, C.over_segal_mk, prep_over]
            funext k; dsimp only [finStarComp]
            cases Decidable.em (finFst k = i ∧ finSnd k ∈ S) with
            | inl h1 =>
              have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) h1.2
              rw [if_neg (fun h => hne_r0 h.2), if_pos h1, if_pos h1]
            | inr h1 =>
              rw [if_neg h1, if_neg h1]
              cases Decidable.em (finSnd k = r₀) with
              | inl h2 =>
                rw [if_pos h2]; dsimp only
                cases Decidable.em (finFst k = i) with
                | inl hfi => rw [if_pos ⟨hfi, h2⟩, if_pos hfi]
                | inr hfi => rw [if_neg (fun h => hfi h.1), if_neg hfi]
              | inr h2 =>
                rw [if_neg h2, if_neg (fun h => h2 h.2)]
                cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
                | inl h3 =>
                  have hne : finFst k ≠ i := fun hfi => hi₀_not_rest (hfi ▸ h3.1)
                  rw [if_pos h3]; dsimp only; rw [if_neg hne]
                | inr h3 => rw [if_neg h3]
          · intro ⟨b, hb⟩
            rw [← C.comp_assoc, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
            match b, hb with
            | 0, _ => exact prep_inert_zero.symm
            | 1, _ =>
              rw [prep_inert_succ i]
              exact (actOn_inert_not_mem rest i hi₀_not_rest).symm
        | inr hi =>
          rw [dif_neg hi, prep_inert_succ i]
          cases Decidable.em (i ∈ rest) with
          | inl hr =>
            rw [actOn_inert_mem (i₀ :: rest) i (List.mem_cons_of_mem i₀ hr), actOn_inert_mem rest i hr]
          | inr hr =>
            have hnm : i ∉ i₀ :: rest := fun hm => by
              rcases List.mem_cons.1 hm with h | h; exact hi h; exact hr h
            rw [actOn_inert_not_mem (i₀ :: rest) i hnm, actOn_inert_not_mem rest i hr]
    have hml := congrArg (fun f => C.comp f prep) (φ.multilin i₀ j hi₀_over)
    rw [hfactor, ← C.comp_assoc φ.hom, ← C.comp_assoc (C.inert _ j), hml]
    have hdrop : C.comp (C.segal_mk (fun k => match k with | ⟨0, _⟩ => none | ⟨i + 1, hi⟩ => some ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
          (prependAlg M) (fun i => (M i).obj)
          (fun i => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i => by
            rw [C.over_inert]; funext ⟨k, hk⟩
            cases k with
            | zero => dsimp only [finStarComp, inertProj]; rw [if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h).symm)]
            | succ r =>
              dsimp only [finStarComp, inertProj]
              cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i) with
              | inl h =>
                have heq : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                  apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val h)
                rw [if_pos heq, if_pos h]
              | inr h =>
                have hne : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                  intro hEq; apply h; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                rw [if_neg hne, if_neg h])) prep = actOn rest := by
      apply C.segal_ext
      · rw [C.over_comp, C.over_segal_mk, prep_over, actOn_over]
        funext k; dsimp only [finStarComp]
        cases Decidable.em (finFst k = i₀ ∧ finSnd k ∈ S) with
        | inl h1 =>
          have hne_r0 : finSnd k ≠ r₀ := hS_ne (finSnd k) h1.2
          have hne_rest : ¬ (finFst k ∈ rest ∧ finSnd k ∈ S) := fun h => hi₀_not_rest (h1.1 ▸ h.1)
          rw [if_pos h1, if_neg hne_r0, if_neg hne_rest]
        | inr h1 =>
          rw [if_neg h1]
          cases Decidable.em (finSnd k = r₀) with
          | inl h2 => rw [if_pos h2, if_pos h2]
          | inr h2 =>
            rw [if_neg h2, if_neg h2]
            cases Decidable.em (finFst k ∈ rest ∧ finSnd k ∈ S) with
            | inl h3 => rw [if_pos h3, if_pos h3]
            | inr h3 => rw [if_neg h3, if_neg h3]
      · intro i
        rw [← C.comp_assoc, C.inert_comp_segal_mk, prep_inert_succ i]
    exact modHom_act_list_step φ j r₀ S hS_nd hS_false hS_ne i₀ rest hi₀_not_rest hrest_over
      aRow rfl (actOn rest) modBase
      (by
        dsimp only [modBase]
        erw [C.over_comp, C.over_comp, C.over_inert, φ.over_hom, actOn_over]
        funext k; dsimp only [finStarComp, inertProj]
        cases Decidable.em (finSnd k = r₀) with
        | inl hsr =>
          rw [if_pos hsr, if_pos hsr]
          cases Decidable.em (φ.over (finFst k) = some j) with
          | inl h => rw [if_pos h]; dsimp only; rw [h]; dsimp only; rw [if_pos rfl]
          | inr h =>
            rw [if_neg h]; dsimp only
            cases hφ : φ.over (finFst k) with
            | none => rfl
            | some j' =>
              have hne : j' ≠ j := fun hEq => h (hφ.trans (congrArg some hEq))
              dsimp only; rw [if_neg hne]
        | inr hsr =>
          rw [if_neg hsr, if_neg hsr, if_neg (fun h : finFst k ∈ [] ∧ finSnd k ∈ S => List.not_mem_nil h.1)])
      prep prep_over prep_inert_zero hdrop (ih hrest_nd hrest_over)

private theorem algActList_B_pull_step {C : Operad1} {m n p : Nat} {A B : CAlgObj C}
    {M : Fin m → ModOver C A} {N : Fin n → ModOver C B} (φ : ModOperadHom M N)
    (j : Fin n) {X : Fin p → Bool} (S : List (Fin p)) (hS_nd : S.Nodup)
    (hS_false : ∀ r, r ∈ S → X r = false)
    (Ms : C.Hom (m * p) S.length (gridColor (fun i => modToCMObj A (M i)) X) (fun _ => A.obj ()))
    (hMs_over : C.over Ms = fun k => match φ.over (finFst k) with | none => none | some j' => if j' = j then listIdxOf S (finSnd k) else none)
    (hMs_inert : ∀ t : Fin S.length,
      C.comp (C.inert (fun _ : Fin S.length => A.obj ()) t) Ms =
        C.comp (A.map (finStarComp (inertProj n j) φ.over))
          (operadCast rfl (funext fun i => by dsimp only [modToCMObj, modObj]; rw [hS_false S[t.val] (List.getElem_mem t.isLt)])
            (operadSliceLeft C (fun i r' => (modToCMObj A (M i)).obj (X r')) S[t.val]))) :
    C.comp (A.map (fun _ : Fin S.length => some ⟨0, Nat.zero_lt_one⟩)) Ms =
      algActList A (gridColor (fun i => modToCMObj A (M i)) X)
        (activeList (m * p) (fun k => decide (φ.over (finFst k) = some j ∧ finSnd k ∈ S)))
        (activeList_nodup _ _)
        (fun k hk => by
          have hp := of_decide_eq_true ((mem_activeList k).1 hk)
          dsimp only [gridColor, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2]) := by
  let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
  rw [algActList_eq_map A (fun _ : Fin S.length => some ⟨0, Nat.zero_lt_one⟩)]
  apply algActList_comp_active A Ms
  · intro k; rw [mem_activeList, decide_eq_true_eq]; rw [hMs_over]
    constructor
    · rintro ⟨hφ, hmS⟩
      cases hidx : listIdxOf S (finSnd k) with
      | none => exact False.elim ((listIdxOf_eq_none_iff S (finSnd k)).1 hidx hmS)
      | some t => exact ⟨t, (mem_activeList t).2 rfl, by dsimp only; rw [hφ]; dsimp only; rw [if_pos rfl, hidx]⟩
    · rintro ⟨t, _, hval⟩
      dsimp only at hval
      cases hφ : φ.over (finFst k) with
      | none => rw [hφ] at hval; cases hval
      | some j' =>
        rw [hφ] at hval; dsimp only at hval
        cases Decidable.em (j' = j) with
        | inl hj' =>
          subst hj'; rw [if_pos rfl] at hval
          have hmS : finSnd k ∈ S := (listIdxOf_eq_some_iff hS_nd (finSnd k) t).1 hval ▸ List.getElem_mem t.isLt
          exact ⟨rfl, hmS⟩
        | inr hj' => rw [if_neg hj'] at hval; cases hval
  · intro r
    let t := (activeList S.length (fun _ => decide ((some ⟨0, Nat.zero_lt_one⟩ : Option (Fin 1)) = some ⟨0, Nat.zero_lt_one⟩)))[r.val]
    let L_i := activeList m (fun i => decide (finStarComp (inertProj n j) φ.over i = some ⟨0, Nat.zero_lt_one⟩))
    have hXt : X S[t.val] = false := hS_false S[t.val] (List.getElem_mem t.isLt)
    have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) S[t.val].isLt
    refine ⟨L_i.map (fun i => finProdIdx i S[t.val]),
      nodup_map (fun i₁ i₂ h => by
        have h1 := congrArg (fun z : Fin (m * p) => z.val / p) h
        dsimp only [finProdIdx] at h1
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt S[t.val].isLt, Nat.zero_add,
            Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt S[t.val].isLt, Nat.zero_add] at h1
        exact Fin.ext h1) (activeList_nodup _ _),
      (fun k hk => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hk
        dsimp only [gridColor, F, modToCMObj, modObj]
        have hs : finSnd (finProdIdx i S[t.val]) = S[t.val] := by
          apply Fin.ext; dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt S[t.val].isLt]
        rw [hs, hXt]),
      (fun k => by
        rw [hMs_over]; dsimp only
        constructor
        · intro hm; obtain ⟨i, hiL, rfl⟩ := List.mem_map.1 hm
          have hφi : φ.over i = some j := by
            have h := of_decide_eq_true ((mem_activeList i).1 hiL)
            dsimp only [finStarComp, inertProj] at h
            cases h' : φ.over i with
            | none => rw [h'] at h; cases h
            | some j' =>
              rw [h'] at h; dsimp only at h
              cases Decidable.em (j' = j) with
              | inl hj' => rw [hj']
              | inr hj' => rw [if_neg hj'] at h; cases h
          have hf : finFst (finProdIdx i S[t.val]) = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt S[t.val].isLt, Nat.zero_add]
          have hs : finSnd (finProdIdx i S[t.val]) = S[t.val] := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt S[t.val].isLt]
          rw [hf, hφi]; dsimp only; rw [if_pos rfl, hs, (listIdxOf_eq_some_iff hS_nd S[t.val] t).2 rfl]
        · intro hval
          cases hφ : φ.over (finFst k) with
          | none => rw [hφ] at hval; cases hval
          | some j' =>
            rw [hφ] at hval; dsimp only at hval
            cases Decidable.em (j' = j) with
            | inl hj' =>
              subst hj'; rw [if_pos rfl] at hval
              have hsr : finSnd k = S[t.val] := (listIdxOf_eq_some_iff hS_nd (finSnd k) t).1 hval
              refine List.mem_map.2 ⟨finFst k, (mem_activeList (finFst k)).2 (decide_eq_true (by dsimp only [finStarComp, inertProj]; rw [hφ]; dsimp only; rw [if_pos rfl])), ?_⟩
              rw [← hsr]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
              have hdm := Nat.div_add_mod k.val p; rw [Nat.mul_comm p (k.val / p)] at hdm; exact hdm
            | inr hj' => rw [if_neg hj'] at hval; cases hval), ?_⟩
    refine Eq.trans (operadCast_rfl _) (Eq.trans (hMs_inert t) ?_)
    rw [algActList_eq_map A (finStarComp (inertProj n j) φ.over)]
    have hslice := algActList_comp_sliceLeft A (fun i r' => (F i).obj (X r')) S[t.val] L_i (activeList_nodup _ _)
      (fun i _ => by dsimp only [F, modToCMObj, modObj]; rw [hXt])
    have hgen : ∀ (Y₁ Y₂ : Fin m → C.Color) (hY : Y₁ = Y₂)
        (h1 : ∀ i, i ∈ L_i → Y₁ i = A.obj ()) (h2 : ∀ i, i ∈ L_i → Y₂ i = A.obj ())
        (h : C.Hom (m * p) m (gridColor F X) Y₁),
        C.comp (algActList A Y₂ L_i (activeList_nodup _ _) h2) (operadCast rfl hY h) =
          C.comp (algActList A Y₁ L_i (activeList_nodup _ _) h1) h := by
      intro Y₁ Y₂ hY h1 h2 h; subst hY; exact congrArg (C.comp _) (operadCast_rfl _)
    exact Eq.trans (hgen _ _ _ _ _ _) hslice

private theorem algActList_B_pull {C : Operad1} {m n p : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    (φ : ModOperadHom M N) (j : Fin n) {X : Fin p → Bool}
    (S : List (Fin p)) (hS_nd : S.Nodup)
    (hS_false : ∀ r, r ∈ S → X r = false)
    (fRHS : C.Hom (m * p) p (gridColor (fun i => modToCMObj A (M i)) X) (fun r => (modToCMObj B (N j)).obj (X r)))
    (hfRHS_over : C.over fRHS = fun k => match φ.over (finFst k) with | none => none | some j' => if j' = j then some (finSnd k) else none)
    (hfRHS_inert : ∀ r, C.comp (C.inert (fun r' => (modToCMObj B (N j)).obj (X r')) r) fRHS =
      C.comp (C.inert (fun j' => (modToCMObj B (N j')).obj (X r)) j)
        (C.comp (((fun b : Bool => match b with | false => diagHomApp φ.over φ.algHom | true => φ.hom) : ∀ b, C.Hom m n (fun i => (modToCMObj A (M i)).obj b) (fun j' => (modToCMObj B (N j')).obj b)) (X r))
          (operadSliceLeft C (fun i r' => (modToCMObj A (M i)).obj (X r')) r))) :
    let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
    let G : Fin n → OperadMap cmOperad C := fun j' => modToCMObj B (N j')
    let P_S := activeList (m * p) (fun k => decide (φ.over (finFst k) = some j ∧ finSnd k ∈ S))
    C.comp (algActList B (fun r => (G j).obj (X r)) S hS_nd (fun r hr => by dsimp only [G, modToCMObj, modObj]; rw [hS_false r hr])) fRHS =
      C.comp (φ.algHom.1.app ())
        (algActList A (gridColor F X) P_S (activeList_nodup _ _) (fun k hk => by
          have hp := of_decide_eq_true ((mem_activeList k).1 hk)
          dsimp only [gridColor, F, modToCMObj, modObj]; rw [hS_false (finSnd k) hp.2])) := by
  intro F G P_S
  let app : ∀ b : cmOperad.Color, C.Hom m n (fun i => (F i).obj b) (fun j' => (G j').obj b) :=
    fun b => match b with | false => diagHomApp φ.over φ.algHom | true => φ.hom
  let M_segal : C.Hom (m * p) S.length (gridColor F X) (fun _ : Fin S.length => A.obj ()) :=
    C.segal_mk (fun k =>
      match φ.over (finFst k) with
      | none => none
      | some j' => if j' = j then listIdxOf S (finSnd k) else none)
      (gridColor F X) (fun _ : Fin S.length => A.obj ())
      (fun r => C.comp (A.map (finStarComp (inertProj n j) φ.over))
        (operadCast rfl (funext fun i => by dsimp only [F, modToCMObj, modObj]; rw [hS_false S[r.val] (List.getElem_mem r.isLt)])
          (operadSliceLeft C (fun i r' => (F i).obj (X r')) S[r.val])))
      (fun r => by
              erw [C.over_comp, A.over_map, operadCast_over]; dsimp only [operadSliceLeft]; erw [C.over_segal_mk]
              funext k; dsimp only [finStarComp, sliceLeft, inertProj]
              cases Decidable.em (finSnd k = S[r.val]) with
              | inl hsr =>
                rw [if_pos hsr]
                have hidx := (listIdxOf_eq_some_iff hS_nd (finSnd k) r).2 hsr
                dsimp only
                cases hφ : φ.over (finFst k) with
                | none => rfl
                | some j' =>
                  dsimp only
                  cases Decidable.em (j' = j) with
                  | inl hj' => rw [if_pos hj', if_pos hj', hidx]; dsimp only; rw [if_pos rfl]
                  | inr hj' => rw [if_neg hj', if_neg hj']
              | inr hsr =>
                rw [if_neg hsr]
                cases hφ : φ.over (finFst k) with
                | none => rfl
                | some j' =>
                  dsimp only
                  cases Decidable.em (j' = j) with
                  | inl hj' =>
                    rw [if_pos hj']
                    cases hidx : listIdxOf S (finSnd k) with
                    | none => rfl
                    | some s' =>
                      have hne : s' ≠ r := fun hEq => hsr ((listIdxOf_eq_some_iff hS_nd (finSnd k) s').1 hidx ▸ congrArg (fun t : Fin S.length => S[t.val]) hEq)
                      dsimp only; rw [if_neg hne]
                  | inr hj' => rw [if_neg hj'])
  have M_segal_over : C.over M_segal = fun k =>
      match φ.over (finFst k) with
      | none => none
      | some j' => if j' = j then listIdxOf S (finSnd k) else none := C.over_segal_mk _ _ _ _ _
  have M_segal_inert : ∀ t : Fin S.length,
      C.comp (C.inert (fun _ : Fin S.length => A.obj ()) t) M_segal =
        C.comp (A.map (finStarComp (inertProj n j) φ.over))
          (operadCast rfl (funext fun i => by dsimp only [F, modToCMObj, modObj]; rw [hS_false S[t.val] (List.getElem_mem t.isLt)])
            (operadSliceLeft C (fun i r' => (F i).obj (X r')) S[t.val])) :=
    fun t => C.inert_comp_segal_mk _ _ _ _ _ t
  have hpull : C.comp (algActList B (fun r => (G j).obj (X r)) S hS_nd (fun r hr => by dsimp only [G, modToCMObj, modObj]; rw [hS_false r hr])) fRHS =
      C.comp (φ.algHom.1.app ())
        (C.comp (A.map (fun _ : Fin S.length => some ⟨0, Nat.zero_lt_one⟩)) M_segal) := by
    dsimp only [algActList]; rw [C.comp_assoc]
    have hmid : C.comp (projSubList (fun r => (G j).obj (X r)) (B.obj ()) S hS_nd (fun r hr => by dsimp only [G, modToCMObj, modObj]; rw [hS_false r hr])) fRHS =
        C.comp (C.segal_mk (finStarId S.length) (fun _ => A.obj ()) (fun _ => B.obj ())
          (fun r => C.comp (φ.algHom.1.app ()) (C.inert (fun _ => A.obj ()) r))
          (fun r => by
            erw [C.over_comp, φ.algHom.1.over_app (), φ.algHom.2, C.over_inert]
            funext ⟨z, hz⟩; dsimp only [finStarComp, finStarId, inertProj]
            cases Decidable.em ((⟨z, hz⟩ : Fin S.length) = r) with
            | inl h => rw [if_pos h]
            | inr h => rw [if_neg h]))
          M_segal := by
      apply C.segal_ext
      · dsimp only [projSubList]
        erw [C.over_comp, C.over_comp, C.over_segal_mk, C.over_segal_mk, M_segal_over, hfRHS_over]
        funext k; dsimp only [finStarComp, finStarId]
        cases hφ : φ.over (finFst k) with
        | none => rfl
        | some j' =>
          dsimp only
          cases Decidable.em (j' = j) with
          | inl hj' => rw [if_pos hj', if_pos hj']; dsimp only; cases listIdxOf S (finSnd k) <;> rfl
          | inr hj' => rw [if_neg hj', if_neg hj']
      · intro r
        rw [← C.comp_assoc, ← C.comp_assoc]
        dsimp only [projSubList]; erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
        rw [C.comp_assoc, M_segal_inert r]
        have hXr : X S[r.val] = false := hS_false S[r.val] (List.getElem_mem r.isLt)
        have hc := comp_operadCast (C := C) rfl rfl
          (congrArg (fun z _ => z) (show (G j).obj (X S[r.val]) = B.obj () by dsimp only [G, modToCMObj, modObj]; rw [hXr]))
          (C.inert (fun r' => (G j).obj (X r')) S[r.val]) fRHS
        rw [operadCast_rfl] at hc; erw [hc, hfRHS_inert S[r.val]]
        have hgen3 : ∀ (b'' : Bool) (hb'' : b'' = false) (hEq : (G j).obj b'' = B.obj ())
            (sl : C.Hom (m * p) m (gridColor F X) (fun i => (F i).obj b''))
            (hF : (fun i => (F i).obj b'') = fun _ => A.obj ()),
            operadCast rfl (congrArg (fun z _ => z) hEq)
              (C.comp (C.inert (fun j' => (G j').obj b'') j) (C.comp (app b'') sl)) =
            C.comp (φ.algHom.1.app ()) (C.comp (A.map (finStarComp (inertProj n j) φ.over))
              (operadCast rfl hF sl)) := by
          intro b'' hb'' hEq sl hF; subst hb''
          erw [operadCast_rfl, operadCast_rfl]
          dsimp only [app, diagHomApp]
          erw [← C.comp_assoc, C.inert_comp_segal_mk, C.comp_assoc]; rfl
        exact hgen3 (X S[r.val]) hXr (by dsimp only [G, modToCMObj, modObj]; rw [hXr])
          (operadSliceLeft C (fun i r' => (F i).obj (X r')) S[r.val])
          (funext fun i => by dsimp only [F, modToCMObj, modObj]; rw [hXr])
    erw [hmid, ← C.comp_assoc, ← calgHom_comm_map φ.algHom (fun _ : Fin S.length => some ⟨0, Nat.zero_lt_one⟩), C.comp_assoc]
  rw [hpull]; congr 1
  exact algActList_B_pull_step φ j S hS_nd hS_false M_segal M_segal_over M_segal_inert

private theorem modHomToAlgCM_nat_true {C : Operad1} {m n p : Nat} {A B : CAlgObj C}
    {M : Fin m → ModOver C A} {N : Fin n → ModOver C B} (φ : ModOperadHom M N)
    (j : Fin n) (X : Fin p → cmOperad.Color) (us : cmOperad.Hom p 1 X (fun _ => true))
    (fLHS : C.Hom (m * p) m (gridColor (fun i => modToCMObj A (M i)) X) (fun i => (modToCMObj A (M i)).obj true))
    (_hfLHS_over : C.over fLHS = fun k => match us.1 (finSnd k) with | none => none | some _ => some (finFst k))
    (hfLHS_inert : ∀ i, C.comp (C.inert (fun i' => (modToCMObj A (M i')).obj true) i) fLHS =
      C.comp (modToCMMap1 A (M i) us) (operadSliceRight C (fun i' r => (modToCMObj A (M i')).obj (X r)) i))
    (fRHS : C.Hom (m * p) p (gridColor (fun i => modToCMObj A (M i)) X) (fun r => (modToCMObj B (N j)).obj (X r)))
    (hfRHS_over : C.over fRHS = fun k => match φ.over (finFst k) with | none => none | some j' => if j' = j then some (finSnd k) else none)
    (hfRHS_inert : ∀ r, C.comp (C.inert (fun r' => (modToCMObj B (N j)).obj (X r')) r) fRHS =
      C.comp (C.inert (fun j' => (modToCMObj B (N j')).obj (X r)) j)
        (C.comp (((fun b : Bool => match b with | false => diagHomApp φ.over φ.algHom | true => φ.hom) : ∀ b : Bool, C.Hom m n (fun i => (modToCMObj A (M i)).obj b) (fun j' => (modToCMObj B (N j')).obj b)) (X r))
          (operadSliceLeft C (fun i r' => (modToCMObj A (M i)).obj (X r')) r))) :
    C.comp (C.inert (fun j' => (modToCMObj B (N j')).obj true) j) (C.comp φ.hom fLHS) =
      C.comp (modToCMMap1 B (N j) us) fRHS := by
  let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
  let G : Fin n → OperadMap cmOperad C := fun j' => modToCMObj B (N j')
  let app : ∀ b : cmOperad.Color, C.Hom m n (fun i => (F i).obj b) (fun j' => (G j').obj b) :=
    fun b => match b with | false => diagHomApp φ.over φ.algHom | true => φ.hom
  dsimp only [modToCMMap1]
  let r₀ := (findUniqueTrue us.2).1
  have hr₀_act : us.1 r₀ = some ⟨0, Nat.zero_lt_one⟩ := (findUniqueTrue us.2).2.1
  have hr₀_true : X r₀ = true := (findUniqueTrue us.2).2.2
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
  let S := activeList p (fun r => decide (us.1 r = some ⟨0, Nat.zero_lt_one⟩ ∧ r ≠ r₀))
  have hS_false : ∀ r, r ∈ S → X r = false := by
    intro r hr
    have hp := of_decide_eq_true ((mem_activeList r).1 hr)
    cases hXr : X r with
    | false => rfl
    | true =>
      obtain ⟨t₀, _, _, huniq⟩ := us.2 ⟨0, Nat.zero_lt_one⟩
      exact False.elim (hp.2 ((huniq r hp.1 hXr).trans (huniq r₀ hr₀_act hr₀_true).symm))
  have hS_ne : ∀ r, r ∈ S → r ≠ r₀ := fun r hr => (of_decide_eq_true ((mem_activeList r).1 hr)).2
  let L_j := activeList m (fun i => decide (φ.over i = some j))
  have hL_j_over : ∀ i, i ∈ L_j → φ.over i = some j := fun i hi => of_decide_eq_true ((mem_activeList i).1 hi)
  have hmain := modHom_act_list φ j r₀ hr₀_true S (activeList_nodup _ _) hS_false hS_ne L_j (activeList_nodup _ _) hL_j_over
  dsimp only at hmain
  refine Eq.trans ?_ (hmain.trans ?_)
  · erw [← C.comp_assoc, ← C.comp_assoc]
    apply C.comp_active_ext
    intro i hi_act
    erw [C.over_comp, C.over_inert, φ.over_hom] at hi_act
    have hφi : φ.over i = some j := by
      dsimp only [finStarComp, inertProj] at hi_act
      cases h : φ.over i with
      | none => rw [h] at hi_act; exact False.elim (hi_act rfl)
      | some j' =>
        rw [h] at hi_act; dsimp only at hi_act
        cases Decidable.em (j' = j) with
        | inl hj' => rw [hj']
        | inr hj' => rw [if_neg hj'] at hi_act; exact False.elim (hi_act rfl)
    have hiL : i ∈ L_j := (mem_activeList i).2 (decide_eq_true hφi)
    erw [hfLHS_inert i, C.inert_comp_segal_mk, if_pos hiL]
    dsimp only [modToCMMap1]
    erw [C.comp_assoc]; apply congrArg (C.comp (M i).act)
    apply C.segal_ext
    · erw [C.over_comp, C.over_segal_mk, C.over_segal_mk]; erw [C.over_segal_mk]
      funext k; dsimp only [finStarComp, sliceRight]
      cases Decidable.em (finFst k = i) with
      | inl hfi =>
        rw [if_pos hfi]; dsimp only
        cases Decidable.em (finSnd k = r₀) with
        | inl hsr => rw [if_pos hsr, if_pos ⟨hfi, hsr⟩]
        | inr hsr =>
          have hne1 : ¬ (finFst k = i ∧ finSnd k = r₀) := fun h => hsr h.2
          rw [if_neg hsr, if_neg hne1]
          cases Decidable.em (us.1 (finSnd k) = some ⟨0, Nat.zero_lt_one⟩) with
          | inl hus' =>
            have hmS : finSnd k ∈ S := (mem_activeList (finSnd k)).2 (decide_eq_true ⟨hus', hsr⟩)
            rw [if_pos hus', if_pos ⟨hfi, hmS⟩]
          | inr hus' =>
            have hnmS : finSnd k ∉ S := fun hm => hus' (of_decide_eq_true ((mem_activeList (finSnd k)).1 hm)).1
            have hne2 : ¬ (finFst k = i ∧ finSnd k ∈ S) := fun h => hnmS h.2
            rw [if_neg hus', if_neg hne2]
      | inr hfi =>
        rw [if_neg hfi, if_neg (fun h => hfi h.1), if_neg (fun h => hfi h.1)]
    · intro ⟨b', hb'⟩
      erw [← C.comp_assoc, C.inert_comp_segal_mk, C.inert_comp_segal_mk]
      match b', hb' with
      | 0, _ =>
        exact algActList_comp_sliceRight A (fun i' r' => (F i').obj (X r')) i S (activeList_nodup _ _)
          (fun r' hr' => by dsimp only [F, modToCMObj, modObj]; rw [hS_false r' hr']) hp0
      | 1, _ =>
        have hc := comp_operadCast (C := C) rfl rfl
          (congrArg (fun z _ => z) (show modObj A (M i) (X r₀) = (M i).obj by dsimp only [modObj]; rw [hr₀_true]))
          (C.inert (fun r' => modObj A (M i) (X r')) r₀)
          (operadSliceRight C (fun i' r' => (F i').obj (X r')) i)
        erw [operadCast_rfl] at hc; erw [hc]
        dsimp only [operadSliceRight]; erw [C.inert_comp_segal_mk]
        have hcast2 : ∀ {a b : Nat} {X1 X2 X3 : Fin a → C.Color} {Y1 Y2 Y3 : Fin b → C.Color}
            (hX1 : X1 = X2) (hX2 : X2 = X3) (hY1 : Y1 = Y2) (hY2 : Y2 = Y3) (f : C.Hom a b X1 Y1),
            operadCast hX2 hY2 (operadCast hX1 hY1 f) = operadCast (hX1.trans hX2) (hY1.trans hY2) f := by
          intro _ _ _ _ _ _ _ _ hX1 hX2 hY1 hY2 f; subst hX1; subst hX2; subst hY1; subst hY2; rfl
        exact hcast2 _ _ _ _ _
  · symm; refine Eq.trans (C.comp_assoc (N j).act _ fRHS) ?_; symm; apply congrArg (C.comp (N j).act)
    apply C.segal_ext
    · erw [C.over_segal_mk, C.over_comp, C.over_segal_mk, hfRHS_over]
      funext k; dsimp only [finStarComp]
      cases hφ : φ.over (finFst k) with
      | none =>
        have hnmL : finFst k ∉ L_j := fun hm => by
          have h := of_decide_eq_true ((mem_activeList (finFst k)).1 hm); rw [hφ] at h; cases h
        cases Decidable.em (finSnd k = r₀) with
        | inl hsr => rw [if_pos hsr, if_neg (fun h => by cases h)]
        | inr hsr => rw [if_neg hsr, if_neg (fun h => hnmL h.1)]
      | some j' =>
        dsimp only
        cases Decidable.em (j' = j) with
        | inl hj' =>
          subst hj'; rw [if_pos rfl, if_pos rfl]
          have hmL : finFst k ∈ L_j := (mem_activeList (finFst k)).2 (decide_eq_true hφ)
          cases Decidable.em (finSnd k = r₀) with
          | inl hsr => rw [if_pos hsr]; dsimp only; rw [if_pos hsr]
          | inr hsr =>
            rw [if_neg hsr]; dsimp only; rw [if_neg hsr]
            cases Decidable.em (us.1 (finSnd k) = some ⟨0, Nat.zero_lt_one⟩) with
            | inl hus' =>
              have hmS : finSnd k ∈ S := (mem_activeList (finSnd k)).2 (decide_eq_true ⟨hus', hsr⟩)
              rw [if_pos ⟨hmL, hmS⟩, if_pos hus']
            | inr hus' =>
              have hnmS : finSnd k ∉ S := fun hm => hus' (of_decide_eq_true ((mem_activeList (finSnd k)).1 hm)).1
              rw [if_neg (fun h => hnmS h.2), if_neg hus']
        | inr hj' =>
          rw [if_neg hj']
          have hnmL : finFst k ∉ L_j := fun hm => hj' (Option.some.inj (hφ.symm.trans (of_decide_eq_true ((mem_activeList (finFst k)).1 hm))))
          cases Decidable.em (finSnd k = r₀) with
          | inl hsr => rw [if_pos hsr, if_neg (fun h => hj' (Option.some.inj h))]
          | inr hsr => rw [if_neg hsr, if_neg (fun h => hnmL h.1)]
    · intro ⟨b', hb'⟩
      refine Eq.trans (C.inert_comp_segal_mk _ _ _ _ _ ⟨b', hb'⟩) (Eq.trans ?_
        (Eq.trans (congrArg (fun g => C.comp g fRHS) (C.inert_comp_segal_mk _ _ _ _ _ ⟨b', hb'⟩).symm)
          (C.comp_assoc _ _ fRHS)))
      match b', hb' with
      | 0, _ =>
        dsimp only
        erw [algActList_B_pull φ j S (activeList_nodup _ _) hS_false fRHS hfRHS_over hfRHS_inert]
        congr 1; apply algActList_perm; intro k
        dsimp only [L_j]; simp only [mem_activeList, decide_eq_true_eq]
      | 1, _ =>
        dsimp only
        have hc := comp_operadCast (C := C) rfl rfl
          (congrArg (fun z _ => z) (show (G j).obj (X r₀) = (N j).obj by dsimp only [G, modToCMObj, modObj]; rw [hr₀_true]))
          (C.inert (fun r' => (G j).obj (X r')) r₀) fRHS
        rw [operadCast_rfl] at hc; erw [hc, hfRHS_inert r₀]
        have hgen4 : ∀ (b'' : Bool) (hb'' : b'' = true) (hEq : (G j).obj b'' = (N j).obj)
            (hEqF : (fun i => (F i).obj b'') = fun i => (M i).obj)
            (sl : C.Hom (m * p) m (gridColor F X) (fun i => (F i).obj b'')),
            operadCast rfl (congrArg (fun z _ => z) hEq)
              (C.comp (C.inert (fun j' => (G j').obj b'') j) (C.comp (app b'') sl)) =
            C.comp (C.inert (fun j' => (N j').obj) j) (C.comp φ.hom (operadCast rfl hEqF sl)) := by
          intro b'' hb'' hEq hEqF sl; subst hb''
          erw [operadCast_rfl, operadCast_rfl]; rfl
        have h4 := hgen4 (X r₀) hr₀_true
          (by dsimp only [G, modToCMObj, modObj]; rw [hr₀_true])
          (by funext i; dsimp only [F, modToCMObj, modObj]; rw [hr₀_true])
          (operadSliceLeft C (fun i r' => (F i).obj (X r')) r₀)
        erw [h4]
        congr 1; congr 1
        apply C.segal_ext
        · erw [operadCast_over, C.over_segal_mk]; dsimp only [operadSliceLeft]; erw [C.over_segal_mk]
          funext k; dsimp only [sliceLeft]
          cases Decidable.em (finSnd k = r₀) with
          | inl hsr => rw [if_pos hsr, if_pos hsr]
          | inr hsr => rw [if_neg hsr, if_neg hsr, if_neg (fun h : finFst k ∈ [] ∧ finSnd k ∈ S => List.not_mem_nil h.1)]
        · intro i
          erw [inert_comp_operadCast, C.inert_comp_segal_mk, if_neg List.not_mem_nil]
          dsimp only [operadSliceLeft]; erw [C.inert_comp_segal_mk]
          have hcast2 : ∀ {a b : Nat} {X1 X2 X3 : Fin a → C.Color} {Y1 Y2 Y3 : Fin b → C.Color}
              (hX1 : X1 = X2) (hX2 : X2 = X3) (hY1 : Y1 = Y2) (hY2 : Y2 = Y3) (f : C.Hom a b X1 Y1),
              operadCast hX2 hY2 (operadCast hX1 hY1 f) = operadCast (hX1.trans hX2) (hY1.trans hY2) f := by
            intro _ _ _ _ _ _ _ _ hX1 hX2 hY1 hY2 f; subst hX1; subst hX2; subst hY1; subst hY2; rfl
          exact (hcast2 _ _ _ _ _).symm

private def modHomToAlgCM {C : Operad1} {m n : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    (φ : ModOperadHom M N) :
    AlgOperadHom cmOperad C m n (fun i => modToCMObj A (M i)) (fun j => modToCMObj B (N j)) where
  over := φ.over
  app := fun b => match b with
    | false => diagHomApp φ.over φ.algHom
    | true => φ.hom
  over_app := fun b => match b with
    | false => diagHomApp_over φ.over φ.algHom
    | true => φ.over_hom
  nat := fun {p q} {X Y} u => by
    let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
    let G : Fin n → OperadMap cmOperad C := fun j => modToCMObj B (N j)
    let app : ∀ b : cmOperad.Color, C.Hom m n (fun i => (F i).obj b) (fun j => (G j).obj b) :=
      fun b => match b with | false => diagHomApp φ.over φ.algHom | true => φ.hom
    let happ : ∀ b : cmOperad.Color, C.over (app b) = φ.over :=
      fun b => match b with | false => diagHomApp_over φ.over φ.algHom | true => φ.over_hom
    apply C.segal_ext
    · dsimp only [algAppGrid, algOpGrid]
      erw [C.over_comp, C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
      funext k
      have hp0 : 0 < p := by
        cases p with
        | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_zero m)))
        | succ _ => exact Nat.zero_lt_succ _
      dsimp only [finStarComp, finStarSmash, finStarId, cmOperad]
      cases hα : φ.over (finFst k) with
      | none =>
        cases hu : u.1 (finSnd k) with
        | none => rfl
        | some s =>
          have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
          have hf : finFst (finProdIdx (finFst k) s) = finFst k := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm (k.val / p) q, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
          dsimp only; rw [hf, hα]
      | some j =>
        have hs : finSnd (finProdIdx j (finSnd k)) = finSnd k := by
          apply Fin.ext; dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm j.val p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt k.val hp0)]
        have hf1 : finFst (finProdIdx j (finSnd k)) = j := by
          apply Fin.ext; dsimp only [finFst, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm j.val p, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (finSnd k).isLt, Nat.zero_add]
        cases hu : u.1 (finSnd k) with
        | none => dsimp only; rw [hs, hu]
        | some s =>
          have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
          have hf2 : finFst (finProdIdx (finFst k) s) = finFst k := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm (k.val / p) q, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
          have hs2 : finSnd (finProdIdx (finFst k) s) = s := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm (finFst k).val q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
          dsimp only; rw [hf2, hs2, hα, hf1, hs, hu]
    · intro js
      let j := finFst js
      let s := finSnd js
      have hq0 : 0 < q := by
        cases q with
        | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq js.isLt (Nat.mul_zero n)))
        | succ _ => exact Nat.zero_lt_succ _
      rw [← C.comp_assoc, ← C.comp_assoc]
      dsimp only [algAppGrid, algOpGrid]
      erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
      let u_s : cmOperad.Hom p 1 X (fun _ => Y s) := cmOperad.comp (cmOperad.inert Y s) u
      have hLHS_red : C.comp (C.comp (C.inert (fun j' => (G j').obj (Y s)) j)
          (C.comp (app (Y s)) (operadSliceLeft C (fun i r => (F i).obj (Y r)) s)))
          (algOpGrid F u) =
          C.comp (C.inert (fun j' => (G j').obj (Y s)) j)
            (C.comp (app (Y s))
              (C.segal_mk (fun k => match u_s.1 (finSnd k) with | none => none | some _ => some (finFst k))
                (gridColor F X) (fun i => (F i).obj (Y s))
                (fun i => C.comp (modToCMMap1 A (M i) u_s) (operadSliceRight C (fun i' r => (F i').obj (X r)) i))
                (fun i => by
                  erw [C.over_comp, modToCMMap1_over]; dsimp only [operadSliceRight]; erw [C.over_segal_mk]
                  funext k; dsimp only [finStarComp, sliceRight, inertProj]
                  cases Decidable.em (finFst k = i) with
                  | inl hfi =>
                    rw [if_pos hfi]; dsimp only
                    cases h : u_s.1 (finSnd k) with
                    | none => rfl
                    | some z =>
                      have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
                      subst hz; dsimp only; rw [if_pos hfi]
                  | inr hfi =>
                    rw [if_neg hfi]
                    cases h : u_s.1 (finSnd k) with
                    | none => rfl
                    | some _ => dsimp only; rw [if_neg hfi]))) := by
        rw [C.comp_assoc, C.comp_assoc]; congr 1; congr 1
        apply C.segal_ext
        · dsimp only [operadSliceLeft, algOpGrid]
          erw [C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
          funext k; dsimp only [finStarComp, sliceLeft, finStarSmash, finStarId, u_s, cmOperad, inertProj]
          cases hu : u.1 (finSnd k) with
          | none => rfl
          | some s' =>
            dsimp only
            have hf : finFst (finProdIdx (finFst k) s') = finFst k := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt s'.isLt, Nat.zero_add]
            have hs' : finSnd (finProdIdx (finFst k) s') = s' := by
              apply Fin.ext; dsimp only [finSnd, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s'.isLt]
            rw [hs', hf]
            cases Decidable.em (s' = s) with
            | inl h => rw [if_pos h, if_pos h]
            | inr h => rw [if_neg h, if_neg h]
        · intro i
          rw [← C.comp_assoc, C.inert_comp_segal_mk]
          dsimp only [operadSliceLeft, algOpGrid]
          rw [C.inert_comp_segal_mk]
          have hf : finFst (finProdIdx i s) = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
          have hs' : finSnd (finProdIdx i s) = s := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
          have hc1 : ∀ (c₁ c₂ : C.Color) (hc : c₁ = c₂) (g : C.Hom (m * q) 1 (gridColor F Y) (fun _ => c₁))
              (h : C.Hom (m * p) (m * q) (gridColor F X) (gridColor F Y)),
              C.comp (operadCast rfl (congrArg (fun z _ => z) hc) g) h = operadCast rfl (congrArg (fun z _ => z) hc) (C.comp g h) := by
            intro c₁ c₂ hc g h; subst hc; rw [operadCast_rfl, operadCast_rfl]
          rw [hc1 _ _ (by rw [hf, hs']), C.inert_comp_segal_mk]
          have hgen_cast : ∀ (i' : Fin m) (s' : Fin q) (hi' : i' = i) (hs'' : s' = s)
              (hEq : (F i').obj (Y s') = (F i).obj (Y s)),
              operadCast rfl (congrArg (fun z _ => z) hEq)
                (C.comp (C.inert (fun r => (F i').obj (Y r)) s')
                  (C.comp ((F i').map u) (operadSliceRight C (fun i'' r => (F i'').obj (X r)) i'))) =
              C.comp (modToCMMap1 A (M i) u_s) (operadSliceRight C (fun i'' r => (F i'').obj (X r)) i) := by
            intro i' s' hi' hs'' hEq; subst hi'; subst hs''; rw [operadCast_rfl]
            dsimp only [F, modToCMObj, modToCMMap]; rw [← C.comp_assoc]; erw [C.inert_comp_segal_mk]
          exact hgen_cast (finFst (finProdIdx i s)) (finSnd (finProdIdx i s)) hf hs' (by rw [hf, hs'])
      have hRHS_red : C.comp (C.comp (C.inert (fun r => (G j).obj (Y r)) s)
          (C.comp ((G j).map u) (operadSliceRight C (fun j' r => (G j').obj (X r)) j)))
          (algAppGrid app happ X) =
          C.comp (modToCMMap1 B (N j) u_s)
            (C.segal_mk (fun k => match φ.over (finFst k) with | none => none | some j' => if j' = j then some (finSnd k) else none)
              (gridColor F X) (fun r => (G j).obj (X r))
              (fun r => C.comp (C.inert (fun j' => (G j').obj (X r)) j)
                (C.comp (app (X r)) (operadSliceLeft C (fun i r' => (F i).obj (X r')) r)))
              (fun r => by
                erw [C.over_comp, C.over_comp, C.over_inert, happ (X r)]; dsimp only [operadSliceLeft]; erw [C.over_segal_mk]
                funext k; dsimp only [finStarComp, sliceLeft, inertProj]
                cases Decidable.em (finSnd k = r) with
                | inl hsr =>
                  rw [if_pos hsr]; dsimp only
                  cases hφ : φ.over (finFst k) with
                  | none => rfl
                  | some j' =>
                    dsimp only
                    cases Decidable.em (j' = j) with
                    | inl h => rw [if_pos h, if_pos h]; dsimp only; rw [if_pos hsr]
                    | inr h => rw [if_neg h, if_neg h]
                | inr hsr =>
                  rw [if_neg hsr]
                  cases hφ : φ.over (finFst k) with
                  | none => rfl
                  | some j' =>
                    dsimp only
                    cases Decidable.em (j' = j) with
                    | inl h => rw [if_pos h]; dsimp only; rw [if_neg hsr]
                    | inr h => rw [if_neg h])) := by
        rw [← C.comp_assoc (C.inert _ s), C.comp_assoc]
        have hm1 : C.comp (C.inert (fun r => (G j).obj (Y r)) s) ((G j).map u) = modToCMMap1 B (N j) u_s := by
          dsimp only [G, modToCMObj, modToCMMap]; erw [C.inert_comp_segal_mk]
        rw [hm1]; congr 1
        apply C.segal_ext
        · dsimp only [operadSliceRight, algAppGrid]
          erw [C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
          funext k
          have hp0 : 0 < p := by
            cases p with
            | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_zero m)))
            | succ _ => exact Nat.zero_lt_succ _
          dsimp only [finStarComp, sliceRight, finStarSmash, finStarId]
          cases hφ : φ.over (finFst k) with
          | none => rfl
          | some j' =>
            dsimp only
            have hf : finFst (finProdIdx j' (finSnd k)) = j' := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm j'.val p, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (finSnd k).isLt, Nat.zero_add]
            have hs' : finSnd (finProdIdx j' (finSnd k)) = finSnd k := by
              apply Fin.ext; dsimp only [finSnd, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm j'.val p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt k.val hp0)]
            rw [hf, hs']
        · intro r
          rw [← C.comp_assoc, C.inert_comp_segal_mk]
          dsimp only [operadSliceRight, algAppGrid]
          rw [C.inert_comp_segal_mk]
          have hc1 : ∀ (Y₁ Y₂ : Fin 1 → C.Color) (hY : Y₁ = Y₂) (g : C.Hom (n * p) 1 (gridColor G X) Y₁)
              (h : C.Hom (m * p) (n * p) (gridColor F X) (gridColor G X)),
              C.comp (operadCast rfl hY g) h = operadCast rfl hY (C.comp g h) := by
            intro Y₁ Y₂ hY g h; subst hY; rw [operadCast_rfl, operadCast_rfl]
          rw [hc1, C.inert_comp_segal_mk]
          have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
          have hf : finFst (finProdIdx j r) = j := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hs' : finSnd (finProdIdx j r) = r := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          have hgen_cast : ∀ (j' : Fin n) (r' : Fin p) (hj' : j' = j) (hr' : r' = r)
              (hEq : (fun _ : Fin 1 => (G j').obj (X r')) = (fun _ : Fin 1 => (G j).obj (X r))),
              operadCast rfl hEq
                (C.comp (C.inert (fun j'' => (G j'').obj (X r')) j')
                  (C.comp (app (X r')) (operadSliceLeft C (fun i r'' => (F i).obj (X r'')) r'))) =
              C.comp (C.inert (fun j'' => (G j'').obj (X r)) j)
                (C.comp (app (X r)) (operadSliceLeft C (fun i r'' => (F i).obj (X r'')) r)) := by
            intro j' r' hj' hr' hEq; subst hj'; subst hr'; exact operadCast_rfl _
          exact hgen_cast (finFst (finProdIdx j r)) (finSnd (finProdIdx j r)) hf hs' (by rw [hf, hs'])
      erw [hLHS_red, hRHS_red]
      have hgen : ∀ (b : Bool) (us : cmOperad.Hom p 1 X (fun _ => b))
          (fLHS : C.Hom (m * p) m (gridColor F X) (fun i => (F i).obj b))
          (hfLHS_over : C.over fLHS = fun k => match us.1 (finSnd k) with | none => none | some _ => some (finFst k))
          (hfLHS_inert : ∀ i, C.comp (C.inert (fun i' => (F i').obj b) i) fLHS =
            C.comp (modToCMMap1 A (M i) us) (operadSliceRight C (fun i' r => (F i').obj (X r)) i))
          (fRHS : C.Hom (m * p) p (gridColor F X) (fun r => (G j).obj (X r)))
          (hfRHS_over : C.over fRHS = fun k => match φ.over (finFst k) with | none => none | some j' => if j' = j then some (finSnd k) else none)
          (hfRHS_inert : ∀ r, C.comp (C.inert (fun r' => (G j).obj (X r')) r) fRHS =
            C.comp (C.inert (fun j' => (G j').obj (X r)) j)
              (C.comp (app (X r)) (operadSliceLeft C (fun i r' => (F i).obj (X r')) r))),
          C.comp (C.inert (fun j' => (G j').obj b) j) (C.comp (app b) fLHS) =
            C.comp (modToCMMap1 B (N j) us) fRHS := by
        intro b us fLHS hfLHS_over hfLHS_inert fRHS hfRHS_over hfRHS_inert
        cases b with
        | false =>
          dsimp only [app, diagHomApp, modToCMMap1]
          erw [← C.comp_assoc, C.inert_comp_segal_mk, C.comp_assoc]
          let S_us := activeList p (fun r => decide (us.1 r = some ⟨0, Nat.zero_lt_one⟩))
          have hS_false : ∀ r, r ∈ S_us → X r = false :=
            fun r hr => us.2 ⟨0, Nat.zero_lt_one⟩ r (of_decide_eq_true ((mem_activeList r).1 hr))
          erw [algActList_B_pull φ j S_us (activeList_nodup _ _) hS_false fRHS hfRHS_over hfRHS_inert]
          congr 1
          rw [algActList_eq_map A (finStarComp (inertProj n j) φ.over)]
          apply algActList_comp_active A fLHS
          · intro k; rw [mem_activeList, decide_eq_true_eq, hfLHS_over]
            constructor
            · rintro ⟨hφ, hmS⟩
              have hus' : us.1 (finSnd k) = some ⟨0, Nat.zero_lt_one⟩ := of_decide_eq_true ((mem_activeList (finSnd k)).1 hmS)
              refine ⟨finFst k, (mem_activeList (finFst k)).2 (decide_eq_true (by dsimp only [finStarComp, inertProj]; rw [hφ]; dsimp only; rw [if_pos rfl])), by dsimp only; rw [hus']⟩
            · rintro ⟨i, hiL, hval⟩
              dsimp only at hval
              cases hu' : us.1 (finSnd k) with
              | none => rw [hu'] at hval; cases hval
              | some z =>
                rw [hu'] at hval
                have hi : finFst k = i := Option.some.inj hval
                have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
                have hφi : φ.over i = some j := by
                  have h := of_decide_eq_true ((mem_activeList i).1 hiL)
                  dsimp only [finStarComp, inertProj] at h
                  cases h' : φ.over i with
                  | none => rw [h'] at h; cases h
                  | some j' =>
                    rw [h'] at h; dsimp only at h
                    cases Decidable.em (j' = j) with
                    | inl hj' => rw [hj']
                    | inr hj' => rw [if_neg hj'] at h; cases h
                exact ⟨hi ▸ hφi, (mem_activeList (finSnd k)).2 (decide_eq_true (hz ▸ hu'))⟩
          · intro r
            let i := (activeList m (fun i' => decide (finStarComp (inertProj n j) φ.over i' = some ⟨0, Nat.zero_lt_one⟩)))[r.val]
            cases p with
            | zero =>
              refine ⟨[], List.nodup_nil, (fun k => Fin.elim0 (finSnd k)), (fun k => Fin.elim0 (finSnd k)), ?_⟩
              erw [operadCast_rfl, hfLHS_inert i]
              dsimp only [modToCMMap1]
              have hS0 : S_us = [] := by cases S_us with | nil => rfl | cons x _ => exact Fin.elim0 x
              have hperm : algActList A (fun r' => modObj A (M i) (X r')) S_us (activeList_nodup _ _) (fun r' hr' => by dsimp only [modObj]; rw [hS_false r' hr']) =
                  algActList A (fun r' => modObj A (M i) (X r')) [] List.nodup_nil (fun x => Fin.elim0 x) := by
                apply algActList_perm; intro x; exact Fin.elim0 x
              erw [hperm]; dsimp only [algActList, projSubList]; erw [C.comp_assoc]; congr 1
              apply C.segal_ext
              · erw [C.over_comp, C.over_segal_mk, C.over_segal_mk]; funext k; exact Fin.elim0 (finSnd k)
              · intro x; exact Fin.elim0 x
            | succ p' =>
              have hp0 : 0 < p' + 1 := Nat.zero_lt_succ p'
              refine ⟨S_us.map (fun t => finProdIdx i t),
                nodup_map (fun r₁ r₂ h => by
                  have h1 := congrArg (fun z : Fin (m * (p' + 1)) => z.val % (p' + 1)) h
                  dsimp only [finProdIdx] at h1
                  have hmod1 : (i.val * (p' + 1) + r₁.val) % (p' + 1) = r₁.val := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt]
                  have hmod2 : (i.val * (p' + 1) + r₂.val) % (p' + 1) = r₂.val := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt]
                  rw [hmod1, hmod2] at h1
                  exact Fin.ext h1) (activeList_nodup _ _),
                (fun k hk => by
                  obtain ⟨t, htS, rfl⟩ := List.mem_map.1 hk
                  dsimp only [gridColor, F, modToCMObj, modObj]
                  have hs : finSnd (finProdIdx i t) = t := by
                    apply Fin.ext; dsimp only [finSnd, finProdIdx]
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
                  rw [hs, hS_false t htS]),
                (fun k => by
                  rw [hfLHS_over]; dsimp only
                  constructor
                  · intro hm; obtain ⟨t, htS, rfl⟩ := List.mem_map.1 hm
                    have hf : finFst (finProdIdx i t) = i := by
                      apply Fin.ext; dsimp only [finFst, finProdIdx]
                      rw [Nat.add_comm, Nat.mul_comm i.val (p' + 1), Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
                    have hs : finSnd (finProdIdx i t) = t := by
                      apply Fin.ext; dsimp only [finSnd, finProdIdx]
                      rw [Nat.add_comm, Nat.mul_comm i.val (p' + 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
                    rw [hs, of_decide_eq_true ((mem_activeList t).1 htS), hf]
                  · intro hval
                    cases hu' : us.1 (finSnd k) with
                    | none => rw [hu'] at hval; cases hval
                    | some z =>
                      rw [hu'] at hval
                      have hz : z = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
                      have hfi : finFst k = i := Option.some.inj hval
                      refine List.mem_map.2 ⟨finSnd k, (mem_activeList (finSnd k)).2 (decide_eq_true (hz ▸ hu')), ?_⟩
                      rw [← hfi]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                      have hdm := Nat.div_add_mod k.val (p' + 1); rw [Nat.mul_comm (p' + 1) (k.val / (p' + 1))] at hdm; exact hdm), ?_⟩
              erw [operadCast_rfl, hfLHS_inert i]
              dsimp only [modToCMMap1]
              exact algActList_comp_sliceRight A (fun i' r' => (F i').obj (X r')) i S_us (activeList_nodup _ _)
                (fun r' hr' => by dsimp only [F, modToCMObj, modObj]; rw [hS_false r' hr']) hp0
        | true =>
          exact modHomToAlgCM_nat_true φ j X us fLHS hfLHS_over hfLHS_inert fRHS hfRHS_over hfRHS_inert
      exact hgen (Y s) u_s _ (C.over_segal_mk _ _ _ _ _) (fun i => C.inert_comp_segal_mk _ _ _ _ _ i)
        _ (C.over_segal_mk _ _ _ _ _) (fun r => C.inert_comp_segal_mk _ _ _ _ _ r)


private theorem map_mul_units_single {C : Operad1} (A : CAlgObj C) {k m : Nat}
    (Z : Fin k → C.Color) (α : FinStarHom m 1) (i₀ : Fin m)
    (hi₀ : α i₀ = some ⟨0, Nat.zero_lt_one⟩)
    (x₀ : Fin k) (hx₀ : Z x₀ = A.obj ())
    (g : C.Hom k m Z (fun _ => A.obj ()))
    (hg_over : C.over g = fun x => if x = x₀ then some i₀ else none)
    (hg_i0 : C.comp (C.inert (fun _ => A.obj ()) i₀) g = operadCast rfl (congrArg (fun z _ => z) hx₀) (C.inert Z x₀))
    (hg_ne : ∀ i, i ≠ i₀ → C.comp (C.inert (fun _ => A.obj ()) i) g =
      C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
        (C.segal_mk (fun _ => none) Z (fun i => A.obj (Fin.elim0 i)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t))) :
    C.comp (A.map (X := fun _ => ()) (Y := fun _ => ()) α) g =
      operadCast rfl (congrArg (fun z _ => z) hx₀) (C.inert Z x₀) := by
  rw [algActList_eq_map A α]
  have hsing : algActList A Z [x₀] (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
      (fun x hx => by rw [List.mem_singleton.1 hx]; exact hx₀) =
      operadCast rfl (congrArg (fun z _ => z) hx₀) (C.inert Z x₀) :=
    algActList_singleton A Z x₀ hx₀
  rw [← hsing]
  apply algActList_comp_active A g
  · intro x; rw [List.mem_singleton, hg_over]
    constructor
    · intro hx; subst hx
      exact ⟨i₀, (mem_activeList i₀).2 (decide_eq_true hi₀), by dsimp only; rw [if_pos rfl]⟩
    · rintro ⟨i, _, hval⟩
      dsimp only at hval
      cases Decidable.em (x = x₀) with
      | inl hx => exact hx
      | inr hx => rw [if_neg hx] at hval; cases hval
  · intro r
    let L := activeList m (fun i => decide (α i = some ⟨0, Nat.zero_lt_one⟩))
    let i := L[r.val]
    cases Decidable.em (i = i₀) with
    | inl hi =>
      refine ⟨[x₀], List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
        (fun x hx => by rw [List.mem_singleton.1 hx]; exact hx₀),
        (fun x => by
          rw [List.mem_singleton, hg_over]; dsimp only
          change x = x₀ ↔ (if x = x₀ then some i₀ else none) = some i
          rw [hi]
          cases Decidable.em (x = x₀) with
          | inl hx => rw [if_pos hx]; simp [hx]
          | inr hx => rw [if_neg hx]; simp [hx]), ?_⟩
      change operadCast _ _ (C.comp (C.inert (fun _ => A.obj ()) i) g) = _
      rw [operadCast_rfl, hi, hg_i0, hsing]
    | inr hi =>
      refine ⟨[], List.nodup_nil, (fun _ h => False.elim (List.not_mem_nil h)),
        (fun x => by
          rw [hg_over]; dsimp only
          change x ∈ ([] : List (Fin k)) ↔ (if x = x₀ then some i₀ else none) = some i
          constructor
          · intro h; exact False.elim (List.not_mem_nil h)
          · intro hval
            cases Decidable.em (x = x₀) with
            | inl hx => rw [if_pos hx] at hval; exact False.elim (hi (Option.some.inj hval).symm)
            | inr hx => rw [if_neg hx] at hval; cases hval), ?_⟩
      change operadCast _ _ (C.comp (C.inert (fun _ => A.obj ()) i) g) = _
      rw [operadCast_rfl, hg_ne i hi]
      dsimp only [algActList, projSubList]
      exact (empty_alg_eq A _).symm

private def algCMToModHom {C : Operad1} {m n : Nat}
    {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
    (f : AlgOperadHom cmOperad C m n (fun i => modToCMObj A (M i)) (fun j => modToCMObj B (N j)))
    (φ_alg : CAlgHom A B)
    (hfalse : f.app false = diagHomApp f.over φ_alg) :
    ModOperadHom M N where
  over := f.over
  algHom := φ_alg
  hom := f.app true
  over_hom := f.over_app true
  multilin := fun i₀ j hα => by
    let F : Fin m → OperadMap cmOperad C := fun i => modToCMObj A (M i)
    let G : Fin n → OperadMap cmOperad C := fun j' => modToCMObj B (N j')
    let insAct : C.Hom (m + 1) (m * 2) (prependAlg M) (gridColor F (pair2 false true)) :=
      C.segal_mk (fun idx => match idx with
        | ⟨0, _⟩ => some (finProdIdx i₀ ⟨0, by omega⟩)
        | ⟨i + 1, hi⟩ => some (finProdIdx ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨1, by omega⟩))
        (prependAlg M) (gridColor F (pair2 false true))
        (fun k =>
          if h0 : (finSnd k).val = 0 then
            operadCast rfl (congrArg (fun z _ => z) (by
              have hs0 : finSnd k = ⟨0, by omega⟩ := Fin.ext h0
              dsimp only [gridColor, F, modToCMObj, modObj]; rw [hs0]; rfl))
              (if finFst k = i₀ then
                C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
              else
                C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                  (C.segal_mk (fun _ => none) (prependAlg M) (fun i => A.obj (Fin.elim0 i)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)))
          else
            operadCast rfl (congrArg (fun z _ => z) (by
              have hs1 : finSnd k = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have hlt := (finSnd k).isLt; omega)
              dsimp only [gridColor, F, modToCMObj, modObj]; rw [hs1]; rfl))
              (C.inert (prependAlg M) ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩))
        (fun k => by
          cases Decidable.em ((finSnd k).val = 0) with
          | inl h0 =>
            rw [dif_pos h0, operadCast_over]
            have hs0 : finSnd k = ⟨0, by omega⟩ := Fin.ext h0
            cases Decidable.em (finFst k = i₀) with
            | inl hfi =>
              rw [if_pos hfi, C.over_inert]; funext ⟨idx, hidx⟩
              cases idx with
              | zero =>
                dsimp only [finStarComp, inertProj]
                have hkEq : finProdIdx i₀ ⟨0, by omega⟩ = k := by
                  rw [← hfi, ← hs0]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                  rw [Nat.mul_comm]; exact Nat.div_add_mod k.val 2
                rw [if_pos rfl, if_pos hkEq]
              | succ r =>
                dsimp only [finStarComp, inertProj]
                have hkNe : finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ ⟨1, by omega⟩ ≠ k := by
                  intro hEq
                  have hmod := congrArg (fun z : Fin (m * 2) => z.val % 2) hEq
                  dsimp only [finProdIdx] at hmod
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left] at hmod
                  change 1 = (finSnd k).val at hmod; omega
                rw [if_neg (fun h => Nat.succ_ne_zero r (congrArg Fin.val h)), if_neg hkNe]
            | inr hfi =>
              rw [if_neg hfi, C.over_comp, A.over_map, C.over_segal_mk]; funext ⟨idx, hidx⟩
              cases idx with
              | zero =>
                dsimp only [finStarComp, inertProj]
                have hkNe : finProdIdx i₀ ⟨0, by omega⟩ ≠ k := by
                  intro hEq; apply hfi
                  have hdiv := congrArg (fun z : Fin (m * 2) => z.val / 2) hEq
                  dsimp only [finProdIdx] at hdiv
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 0 < 2), Nat.zero_add] at hdiv
                  exact (Fin.ext hdiv).symm
                rw [if_neg hkNe]
              | succ r =>
                dsimp only [finStarComp, inertProj]
                have hkNe : finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ ⟨1, by omega⟩ ≠ k := by
                  intro hEq
                  have hmod := congrArg (fun z : Fin (m * 2) => z.val % 2) hEq
                  dsimp only [finProdIdx] at hmod
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left] at hmod
                  change 1 = (finSnd k).val at hmod; omega
                rw [if_neg hkNe]
          | inr h0 =>
            rw [dif_neg h0, operadCast_over, C.over_inert]
            have hs1 : finSnd k = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := (finSnd k).isLt; omega)
            funext ⟨idx, hidx⟩
            cases idx with
            | zero =>
              dsimp only [finStarComp, inertProj]
              have hkNe : finProdIdx i₀ ⟨0, by omega⟩ ≠ k := by
                intro hEq
                have hmod := congrArg (fun z : Fin (m * 2) => z.val % 2) hEq
                dsimp only [finProdIdx] at hmod
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left] at hmod
                change 0 = (finSnd k).val at hmod; omega
              rw [if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h).symm), if_neg hkNe]
            | succ r =>
              dsimp only [finStarComp, inertProj]
              cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) = finFst k) with
              | inl hr =>
                have hkEq : finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ ⟨1, by omega⟩ = k := by
                  rw [hr, ← hs1]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
                  rw [Nat.mul_comm]; exact Nat.div_add_mod k.val 2
                have hiEq : (⟨r + 1, hidx⟩ : Fin (m + 1)) = ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩ := by
                  apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hr)
                rw [if_pos hiEq, if_pos hkEq]
              | inr hr =>
                have hkNe : finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ ⟨1, by omega⟩ ≠ k := by
                  intro hEq; apply hr
                  have hdiv := congrArg (fun z : Fin (m * 2) => z.val / 2) hEq
                  dsimp only [finProdIdx] at hdiv
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_add] at hdiv
                  exact Fin.ext hdiv
                have hiNe : (⟨r + 1, hidx⟩ : Fin (m + 1)) ≠ ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩ := by
                  intro hEq; apply hr; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                rw [if_neg hiNe, if_neg hkNe])
    have hnat := f.nat cmAct2
    let j0 : Fin (n * 1) := finProdIdx j ⟨0, Nat.zero_lt_one⟩
    have hj0_fst : finFst j0 = j := by
      apply Fin.ext; dsimp only [j0, finFst, finProdIdx]; rw [Nat.mul_one, Nat.add_zero, Nat.div_one]
    have hj0_snd : finSnd j0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.mod_one _)
    have hEq_nat := congrArg (fun h => C.comp (C.comp (C.inert (gridColor G (fun _ => true)) j0) h) insAct) hnat
    -- Reduce LHS of `hEq_nat` to `C.comp (C.inert _ j) (C.comp (f.app true) (slotActHom M i₀))`
    have hLHS : C.comp (C.comp (C.inert (gridColor G (fun _ => true)) j0)
        (C.comp (algAppGrid f.app f.over_app (fun _ => true)) (algOpGrid F cmAct2))) insAct =
        operadCast rfl (congrArg (fun z _ => z) (show (N j).obj = (N (finFst j0)).obj by rw [hj0_fst]))
          (C.comp (C.inert (fun j' => (N j').obj) j) (C.comp (f.app true) (slotActHom M i₀))) := by
      rw [← C.comp_assoc (C.inert _ j0)]
      dsimp only [algAppGrid]; erw [C.inert_comp_segal_mk]; rw [C.comp_assoc, C.comp_assoc]
      have hL1 : C.comp (C.comp (operadSliceLeft C (fun i r => (F i).obj true) (finSnd j0)) (algOpGrid F cmAct2)) insAct =
          slotActHom M i₀ := by
        apply C.segal_ext
        · dsimp only [operadSliceLeft, algOpGrid, slotActHom, insAct]
          erw [C.over_comp, C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
          funext ⟨idx, hidx⟩
          cases idx with
          | zero =>
            dsimp only [finStarComp, sliceLeft, finStarSmash, finStarId, cmOperad, cmAct2, act2]
            have hf : finFst (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = i₀ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
            rw [hf]
            have hf1 : finFst (finProdIdx i₀ ⟨0, Nat.zero_lt_one⟩) = i₀ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.mul_one, Nat.add_zero, Nat.div_one]
            have hs1 : finSnd (finProdIdx i₀ ⟨0, Nat.zero_lt_one⟩) = finSnd j0 := by
              rw [hj0_snd]; exact Fin.ext (Nat.mod_one _)
            rw [hs1, if_pos rfl, hf1]
          | succ r =>
            dsimp only [finStarComp, sliceLeft, finStarSmash, finStarId, cmOperad, cmAct2, act2]
            have hf : finFst (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ (⟨1, by omega⟩ : Fin 2)) = ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_add]
            rw [hf]
            have hf1 : finFst (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ ⟨0, Nat.zero_lt_one⟩) = ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.mul_one, Nat.add_zero, Nat.div_one]
            have hs1 : finSnd (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ ⟨0, Nat.zero_lt_one⟩) = finSnd j0 := by
              rw [hj0_snd]; exact Fin.ext (Nat.mod_one _)
            rw [hs1, if_pos rfl, hf1]
        · intro i
          rw [← C.comp_assoc, ← C.comp_assoc]
          dsimp only [F, modToCMObj, modObj, operadSliceLeft, algOpGrid, slotActHom]
          rw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
          have hc_inert_segal : ∀ {m1 m2 : Nat} {X1 X2 : Fin m2 → C.Color} {Y2 : Fin 1 → C.Color} {W : Fin m1 → C.Color}
              (k : Fin m2) (hX : X1 = X2) (hY : (fun _ : Fin 1 => X1 k) = Y2)
              (α : FinStarHom m1 m2) (gs : ∀ j : Fin m2, C.Hom m1 1 W (fun _ => X2 j))
              (hgs : ∀ j, C.over (gs j) = finStarComp (inertProj m2 j) α),
              C.comp (operadCast hX hY (C.inert X1 k)) (C.segal_mk α W X2 gs hgs) =
                operadCast rfl ((congrArg (fun f _ => f k) hX).symm.trans hY) (gs k) := by
            intro _ _ _ _ _ _ k hX hY α gs hgs
            subst hX; subst hY
            rw [operadCast_rfl, operadCast_rfl, C.inert_comp_segal_mk]
          rw [hc_inert_segal]
          have hf1 : finFst (finProdIdx i (finSnd j0)) = i := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [hj0_snd, Nat.mul_one, Nat.add_zero, Nat.div_one]
          have hs1 : finSnd (finProdIdx i (finSnd j0)) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.mod_one _)
          have hcm : C.comp (C.inert (fun r => (F i).obj true) ⟨0, Nat.zero_lt_one⟩) ((F i).map cmAct2) =
              operadCast (pair2_comp (modObj A (M i)) false true).symm rfl (M i).act := by
            have h := cmToMod_modToCMObj A (M i)
            have hact : (cmToMod (modToCMObj A (M i))).act =
                operadCast (pair2_comp (modObj A (M i)) false true) rfl (modToCMMap1 A (M i) cmAct2) := by
              dsimp only [cmToMod, modToCMObj, modToCMMap]
              have hc := C.inert_comp_segal_mk cmAct2.1 (fun k => modObj A (M i) (pair2 false true k)) (fun _ => (M i).obj)
                (fun r => modToCMMap1 A (M i) (cmOperad.comp (cmOperad.inert (fun _ => true) r) cmAct2))
                (fun _ => modToCMMap1_over A (M i) _) ⟨0, Nat.zero_lt_one⟩
              erw [C.inert_one, C.id_comp, cmOperad.inert_one, cmOperad.id_comp] at hc
              erw [hc]; rfl
            have h2 : operadCast (pair2_comp (modObj A (M i)) false true) rfl (modToCMMap1 A (M i) cmAct2) = (M i).act := by
              have hgen : ∀ (A₁ A₂ : CAlgObj C) (hA : A₁ = A₂) (M₁ : ModOver C A₁) (M₂ : ModOver C A₂)
                  (hM : hA ▸ M₁ = M₂) (hX : pair2 (A₁.obj ()) M₁.obj = pair2 (A₂.obj ()) M₂.obj)
                  (hY : (fun _ : Fin 1 => M₁.obj) = fun _ => M₂.obj),
                  operadCast hX hY M₁.act = M₂.act := by
                intro A₁ A₂ hA M₁ M₂ hM hX hY; subst hA; subst hM; exact operadCast_rfl _
              have hg := hgen _ A (modToCMObj_comp_commToCM A (M i)) (cmToMod (modToCMObj A (M i))) (M i) h
                (by funext ⟨b, hb⟩; match b, hb with | 0, _ => rfl | 1, _ => rfl) rfl
              rw [hact] at hg; erw [operadCast_trans] at hg; exact hg
            dsimp only [F, modToCMObj, modToCMMap]
            erw [C.inert_comp_segal_mk]
            have heq : cmOperad.comp (cmOperad.inert (fun _ => true) ⟨0, Nat.zero_lt_one⟩) cmAct2 = cmAct2 := by
              apply Subtype.ext; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
            rw [heq, ← h2, operadCast_trans, operadCast_rfl]; rfl
          have hclear : ∀ (i' : Fin m) (s' : Fin 1) (hi' : i' = i) (hs' : s' = ⟨0, Nat.zero_lt_one⟩)
              (hY : (fun _ : Fin 1 => (M i').obj) = fun _ => (M i).obj),
              operadCast rfl hY
                (C.comp (C.inert (fun r => (M i').obj) s')
                  (C.comp (modToCMMap A (M i') cmAct2)
                    (operadSliceRight C (fun i'' r => (F i'').obj (pair2 false true r)) i'))) =
              C.comp (C.inert (fun r => (F i).obj true) ⟨0, Nat.zero_lt_one⟩)
                (C.comp ((F i).map cmAct2)
                  (operadSliceRight C (fun i'' r => (F i'').obj (pair2 false true r)) i)) := by
            intro i' s' hi' hs' hY; subst hi'; subst hs'; exact operadCast_rfl _
          erw [hclear (finFst (finProdIdx i (finSnd j0))) (finSnd (finProdIdx i (finSnd j0))) hf1 hs1]
          erw [← C.comp_assoc (C.inert (fun r => (F i).obj true) ⟨0, Nat.zero_lt_one⟩), hcm, C.comp_assoc]
          have hpair : operadCast rfl (pair2_comp (modObj A (M i)) false true)
              (C.comp (operadSliceRight C (fun i' r => (F i').obj (pair2 false true r)) i) insAct) =
              C.segal_mk (fun idx => match idx with
                | ⟨0, _⟩ => if i = i₀ then some ⟨0, by omega⟩ else none
                | ⟨r + 1, hr⟩ => if (⟨r, Nat.lt_of_succ_lt_succ hr⟩ : Fin m) = i then some ⟨1, by omega⟩ else none)
                (prependAlg M) (pair2 (A.obj ()) (M i).obj)
                (fun b => match b with
                  | ⟨0, _⟩ => if i = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                    else C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                      (C.segal_mk (fun _ => none) (prependAlg M) (fun t => A.obj (Fin.elim0 t)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t))
                  | ⟨1, _⟩ => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                (fun b => by
                  match b with
                  | ⟨0, _⟩ =>
                    cases Decidable.em (i = i₀) with
                    | inl hi =>
                      dsimp only; rw [if_pos hi, C.over_inert]; funext ⟨idx, hidx⟩
                      cases idx with
                      | zero => dsimp only [finStarComp, inertProj]; rw [if_pos rfl, if_pos hi]; rfl
                      | succ r =>
                        dsimp only [finStarComp, inertProj]
                        rw [if_neg (fun h => Nat.succ_ne_zero r (congrArg Fin.val h))]
                        cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) = i) with
                        | inl h => rw [if_pos h]; rfl
                        | inr h => rw [if_neg h]
                    | inr hi =>
                      dsimp only; rw [if_neg hi, C.over_comp, A.over_map, C.over_segal_mk]; funext ⟨idx, hidx⟩
                      cases idx with
                      | zero => dsimp only [finStarComp, inertProj]; rw [if_neg hi]
                      | succ r =>
                        dsimp only [finStarComp, inertProj]
                        cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) = i) with
                        | inl h => rw [if_pos h]; rfl
                        | inr h => rw [if_neg h]
                  | ⟨1, _⟩ =>
                    rw [C.over_inert]; funext ⟨idx, hidx⟩
                    cases idx with
                    | zero =>
                      dsimp only [finStarComp, inertProj]
                      rw [if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h).symm)]
                      cases Decidable.em (i = i₀) with
                      | inl h => rw [if_pos h]; rfl
                      | inr h => rw [if_neg h]
                    | succ r =>
                      dsimp only [finStarComp, inertProj]
                      cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) = i) with
                      | inl hr =>
                        have heq : (⟨r + 1, hidx⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                          apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hr)
                        rw [if_pos heq, if_pos hr]; rfl
                      | inr hr =>
                        have hne : (⟨r + 1, hidx⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                          intro hEq; apply hr; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                        rw [if_neg hne, if_neg hr]) := by
            apply C.segal_ext
            · erw [operadCast_over, C.over_comp, C.over_segal_mk]
              dsimp only [operadSliceRight, insAct]; erw [C.over_segal_mk, C.over_segal_mk]
              funext ⟨idx, hidx⟩
              cases idx with
              | zero =>
                dsimp only [finStarComp, sliceRight]
                have hf : finFst (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = i₀ := by
                  apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
                have hs : finSnd (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
                  apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
                rw [hf, hs]
                cases Decidable.em (i = i₀) with
                | inl hi => rw [if_pos hi.symm, if_pos hi]
                | inr hi => rw [if_neg (Ne.symm hi), if_neg hi]
              | succ r =>
                dsimp only [finStarComp, sliceRight]
                have hf : finFst (finProdIdx (⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) (⟨1, by omega⟩ : Fin 2)) = ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ := by
                  apply Fin.ext; dsimp only [finFst, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_add]
                have hs : finSnd (finProdIdx (⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) (⟨1, by omega⟩ : Fin 2)) = (⟨1, by omega⟩ : Fin 2) := by
                  apply Fin.ext; dsimp only [finSnd, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
                rw [hf, hs]
            · intro ⟨b, hb⟩
              erw [inert_comp_operadCast, ← C.comp_assoc, C.inert_comp_segal_mk]
              dsimp only [operadSliceRight, insAct]
              erw [C.inert_comp_segal_mk, hc_inert_segal]
              have hf0 : finFst (finProdIdx i ⟨b, hb⟩) = i := by
                apply Fin.ext; dsimp only [finFst, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hb, Nat.zero_add]
              have hs0 : finSnd (finProdIdx i ⟨b, hb⟩) = ⟨b, hb⟩ := by
                apply Fin.ext; dsimp only [finSnd, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
              have hgen_ins : ∀ (k : Fin (m * 2)) (hf' : finFst k = i) (hs' : finSnd k = ⟨b, hb⟩)
                  (hY1 : (fun _ : Fin 1 => gridColor F (pair2 false true) k) = fun _ => pair2 (A.obj ()) (M i).obj ⟨b, hb⟩),
                  operadCast rfl hY1
                    (if h0 : (finSnd k).val = 0 then
                      operadCast rfl (by funext _; dsimp only [gridColor, F, modToCMObj, modObj, pair2]; cases hsk : finSnd k with | mk v hv => cases v with | zero => rfl | succ v' => rw [hsk] at h0; cases h0)
                        (if finFst k = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                         else C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                           (C.segal_mk (fun _ => none) (prependAlg M) (fun t => A.obj (Fin.elim0 t)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)))
                     else
                      operadCast rfl (by funext _; dsimp only [gridColor, F, modToCMObj, modObj, pair2]; cases hsk : finSnd k with | mk v hv => cases v with | zero => exact False.elim (h0 (congrArg Fin.val hsk)) | succ v' => rfl)
                        (C.inert (prependAlg M) ⟨(finFst k).val + 1, Nat.succ_lt_succ (finFst k).isLt⟩)) =
                  match (⟨b, hb⟩ : Fin 2) with
                  | ⟨0, _⟩ => if i = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                    else C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                      (C.segal_mk (fun _ => none) (prependAlg M) (fun t => A.obj (Fin.elim0 t)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t))
                  | ⟨1, _⟩ => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                intro k hf' hs' hY1
                match b, hb with
                | 0, _ =>
                  have h0 : (finSnd k).val = 0 := congrArg Fin.val hs'
                  rw [dif_pos h0, operadCast_trans]; dsimp only
                  have hgen_idx0 : ∀ (i' : Fin m) (hi' : i' = i) (hY' : (fun _ : Fin 1 => A.obj ()) = fun _ => A.obj ()),
                      operadCast rfl hY'
                        (if i' = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                         else C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                           (C.segal_mk (fun _ => none) (prependAlg M) (fun t => A.obj (Fin.elim0 t)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t))) =
                        (if i = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                         else C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                           (C.segal_mk (fun _ => none) (prependAlg M) (fun t => A.obj (Fin.elim0 t)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t))) := by
                    intro i' hi' hY'; subst hi'; exact operadCast_rfl _
                  exact hgen_idx0 (finFst k) hf' _
                | 1, _ =>
                  have h1 : (finSnd k).val ≠ 0 := by rw [congrArg Fin.val hs']; exact Nat.one_ne_zero
                  rw [dif_neg h1, operadCast_trans]; dsimp only
                  have hgen_idx : ∀ (i' : Fin m) (hi' : i' = i) (hY' : (fun _ : Fin 1 => (M i').obj) = fun _ => (M i).obj),
                      operadCast rfl hY' (C.inert (prependAlg M) ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩) =
                        C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                    intro i' hi' hY'; subst hi'; exact operadCast_rfl _
                  exact hgen_idx (finFst k) hf' _
              rw [operadCast_trans]
              exact hgen_ins (finProdIdx i ⟨b, hb⟩) hf0 hs0 _
          have hmid : C.comp (operadCast (pair2_comp (modObj A (M i)) false true).symm rfl (M i).act)
              (C.comp (operadSliceRight C (fun i' r => (F i').obj (pair2 false true r)) i) insAct) =
              C.comp (M i).act (operadCast rfl (pair2_comp (modObj A (M i)) false true)
                (C.comp (operadSliceRight C (fun i' r => (F i').obj (pair2 false true r)) i) insAct)) := by
            have hgen : ∀ (X₁ X₂ : Fin 2 → C.Color) (hX : X₁ = X₂)
                (g : C.Hom 2 1 X₂ (fun _ => (M i).obj)) (h : C.Hom (m + 1) 2 (prependAlg M) X₁),
                C.comp (operadCast hX.symm rfl g) h = C.comp g (operadCast rfl hX h) := by
              intro X₁ X₂ hX g h; subst hX; rw [operadCast_rfl, operadCast_rfl]
            exact hgen _ _ (pair2_comp (modObj A (M i)) false true) _ _
          erw [hmid, hpair]
          cases Decidable.em (i = i₀) with
          | inl hi =>
            subst hi; rw [dif_pos rfl, operadCast_rfl]; congr 1
            apply C.segal_ext
            · erw [C.over_segal_mk, C.over_segal_mk]; funext ⟨idx, hidx⟩
              cases idx with
              | zero => rw [if_pos rfl]
              | succ r => rfl
            · intro ⟨b, hb⟩
              erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk]
              match b, hb with | 0, _ => dsimp only; rw [if_pos rfl] | 1, _ => rfl
          | inr hi =>
            rw [dif_neg hi]
            refine Eq.trans (congrArg (C.comp (M i).act) (show _ =
                C.comp (C.segal_mk (fun _ => some ⟨1, by omega⟩) (fun _ => (M i).obj) (pair2 (A.obj ()) (M i).obj)
                  (fun b => match b with
                    | ⟨0, _⟩ => C.comp (A.map (X := Fin.elim0) (Y := fun _ => ()) Fin.elim0)
                        (C.segal_mk (fun _ => none) (fun _ => (M i).obj) (fun t => A.obj (Fin.elim0 t)) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t))
                    | ⟨1, _⟩ => C.id (fun _ => (M i).obj))
                  (fun b => by
                    match b with
                    | ⟨0, _⟩ => erw [C.over_comp, A.over_map, C.over_segal_mk]; funext _; rfl
                    | ⟨1, _⟩ => erw [C.over_id]; funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl))
                  (C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) by
              apply C.segal_ext
              · erw [C.over_segal_mk, C.over_comp, C.over_segal_mk, C.over_inert]
                funext ⟨idx, hidx⟩
                cases idx with
                | zero =>
                  dsimp only [finStarComp, inertProj]
                  rw [if_neg hi, if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h).symm)]
                | succ r =>
                  dsimp only [finStarComp, inertProj]
                  cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hidx⟩ : Fin m) = i) with
                  | inl hr =>
                    have heq : (⟨r + 1, hidx⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                      apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hr)
                    rw [if_pos hr, if_pos heq]
                  | inr hr =>
                    have hne : (⟨r + 1, hidx⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                      intro hEq; apply hr; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                    rw [if_neg hr, if_neg hne]
              · intro ⟨b, hb⟩
                rw [C.inert_comp_segal_mk, ← C.comp_assoc, C.inert_comp_segal_mk]
                match b, hb with
                | 0, _ =>
                  dsimp only; rw [if_neg hi, C.comp_assoc]; congr 1
                  apply C.segal_ext
                  · erw [C.over_segal_mk, C.over_comp, C.over_segal_mk]; funext k; dsimp only [finStarComp]; cases C.over (C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) k <;> rfl
                  · intro x; exact Fin.elim0 x
                | 1, _ => rw [C.id_comp])) ?_
            erw [← C.comp_assoc, (M i).unit_act, C.id_comp]
      have hL1' : C.comp (operadSliceLeft C (fun i r => (F i).obj true) (finSnd j0)) (C.comp (algOpGrid F cmAct2) insAct) = slotActHom M i₀ := by rw [← C.comp_assoc]; exact hL1
      rw [C.comp_assoc (f.app true)]; erw [hL1']
      have hcastj : ∀ (j₁ j₂ : Fin n) (hj : j₁ = j₂) (hEq : (N j₁).obj = (N j₂).obj),
          C.comp (C.inert (fun j' => (N j').obj) j₂) (C.comp (f.app true) (slotActHom M i₀)) =
            operadCast rfl (congrArg (fun z _ => z) hEq)
              (C.comp (C.inert (fun j' => (N j').obj) j₁) (C.comp (f.app true) (slotActHom M i₀))) := by
        intro j₁ j₂ hj hEq; subst hj; exact (operadCast_rfl _).symm
      exact hcastj j (finFst j0) hj0_fst.symm (by rw [hj0_fst])
    -- Reduce RHS of `hEq_nat` to `C.comp (N j).act toPair`
    let rhsArg : C.Hom (m + 1) 2 (prependAlg M) (pair2 (B.obj ()) (N j).obj) :=
      (C.segal_mk (fun k => match k with
              | ⟨0, _⟩ => some ⟨0, by omega⟩
              | ⟨r + 1, hr⟩ => match f.over ⟨r, Nat.lt_of_succ_lt_succ hr⟩ with
                | some j' => if j' = j then some ⟨1, by omega⟩ else none
                | none => none)
              (prependAlg M) (pair2 (B.obj ()) (N j).obj)
              (fun b => match b with
                | ⟨0, _⟩ => C.comp (φ_alg.1.app ()) (C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩)
                | ⟨1, _⟩ => C.comp (C.inert (fun j' => (N j').obj) j)
                    (C.comp (f.app true)
                      (C.segal_mk (fun k => match k with | ⟨0, _⟩ => none | ⟨i + 1, hi⟩ => some ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
                        (prependAlg M) (fun i => (M i).obj)
                        (fun i => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                        (fun i => by
                          rw [C.over_inert]; funext ⟨k, hk⟩
                          cases k with
                          | zero => dsimp only [finStarComp, inertProj]; rw [if_neg (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h).symm)]
                          | succ r =>
                            dsimp only [finStarComp, inertProj]
                            cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i) with
                            | inl h =>
                              have heq : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                                apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val h)
                              rw [if_pos heq, if_pos h]
                            | inr h =>
                              have hne : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                                intro hEq; apply h; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val hEq)
                              rw [if_neg hne, if_neg h]))))
              (fun b => by
                match b with
                | ⟨0, _⟩ =>
                  erw [C.over_comp, φ_alg.1.over_app (), φ_alg.2, C.over_inert]
                  funext ⟨k, hk⟩; cases k with
                  | zero => rfl
                  | succ r =>
                    dsimp only [finStarComp, finStarId, inertProj]
                    rw [if_neg (fun h => Nat.succ_ne_zero r (congrArg Fin.val h))]
                    cases f.over ⟨r, Nat.lt_of_succ_lt_succ hk⟩ with
                    | none => rfl
                    | some j' =>
                      dsimp only; cases Decidable.em (j' = j) with
                      | inl hj' => rw [if_pos hj']; rfl
                      | inr hj' => rw [if_neg hj']
                | ⟨1, _⟩ =>
                  erw [C.over_comp, C.over_inert, C.over_comp, f.over_app true, C.over_segal_mk]
                  funext ⟨k, hk⟩; cases k with
                  | zero => rfl
                  | succ r =>
                    dsimp only [finStarComp, inertProj]
                    cases f.over ⟨r, Nat.lt_of_succ_lt_succ hk⟩ with
                    | none => rfl
                    | some j' =>
                      dsimp only; cases Decidable.em (j' = j) with
                      | inl hj' => rw [if_pos hj', if_pos hj']; rfl
                      | inr hj' => rw [if_neg hj', if_neg hj']))
    have hRHS : C.comp (C.comp (C.inert (gridColor G (fun _ => true)) j0)
        (C.comp (algOpGrid G cmAct2) (algAppGrid f.app f.over_app (pair2 false true)))) insAct =
        operadCast rfl (congrArg (fun z _ => z) (show (N j).obj = (N (finFst j0)).obj by rw [hj0_fst]))
          (C.comp (N j).act
            rhsArg) := by
      rw [C.comp_assoc, C.comp_assoc (algOpGrid G cmAct2), ← C.comp_assoc (C.inert _ j0)]
      dsimp only [algOpGrid]; erw [C.inert_comp_segal_mk]
      have hgen_j : ∀ (j' : Fin n) (hj' : j = j') (s' : Fin 1) (hEq : (N j).obj = (N j').obj),
          C.comp (C.comp (C.inert (fun r => (G j').obj true) s')
            (C.comp ((G j').map cmAct2) (operadSliceRight C (fun j'' r => (G j'').obj (pair2 false true r)) j')))
            (C.comp (algAppGrid f.app f.over_app (pair2 false true)) insAct) =
          operadCast rfl (congrArg (fun z _ => z) hEq) (C.comp (N j).act rhsArg) := by
        intro j' hj' s' hEq; subst hj'
        have hs0 : s' = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 s'.isLt)
        subst hs0; rw [operadCast_rfl]
        have hcm : C.comp (C.inert (fun r => (G j).obj true) ⟨0, Nat.zero_lt_one⟩) ((G j).map cmAct2) =
            operadCast (pair2_comp (modObj B (N j)) false true).symm rfl (N j).act := by
          erw [C.inert_one, C.id_comp]
          have h := cmToMod_modToCMObj B (N j)
          have hgen : ∀ (A₁ A₂ : CAlgObj C) (hA : A₁ = A₂) (M₁ : ModOver C A₁) (M₂ : ModOver C A₂)
              (hM : hA ▸ M₁ = M₂) (hX : pair2 (A₁.obj ()) M₁.obj = pair2 (A₂.obj ()) M₂.obj)
              (hY : (fun _ : Fin 1 => M₁.obj) = fun _ => M₂.obj),
              operadCast hX hY M₁.act = M₂.act := by
            intro A₁ A₂ hA M₁ M₂ hM hX hY; subst hA; subst hM; exact operadCast_rfl _
          have hg := hgen _ B (modToCMObj_comp_commToCM B (N j)) (cmToMod (modToCMObj B (N j))) (N j) h
            (by funext ⟨b, hb⟩; match b, hb with | 0, _ => rfl | 1, _ => rfl) rfl
          dsimp only [cmToMod] at hg
          erw [operadCast_trans] at hg
          erw [← hg, operadCast_trans, operadCast_rfl]
        rw [C.comp_assoc, C.comp_assoc ((G j).map cmAct2), ← C.comp_assoc (C.inert _ ⟨0, _⟩)]
        erw [hcm]
        have hmid : ∀ (Y₁ Y₂ : Fin 2 → C.Color) (hY : Y₁ = Y₂)
            (g : C.Hom 2 1 Y₁ (fun _ => (N j).obj)) (h : C.Hom (m + 1) 2 (prependAlg M) Y₂),
            C.comp (operadCast hY rfl g) h = C.comp g (operadCast rfl hY.symm h) := by
          intro _ _ hY g h; subst hY; rw [operadCast_rfl, operadCast_rfl]
        erw [hmid]; congr 1
        apply C.segal_ext
        · erw [operadCast_over, C.over_comp, C.over_comp, C.over_segal_mk]
          dsimp only [operadSliceRight, algAppGrid, insAct]
          erw [C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
          funext ⟨idx, hidx⟩
          cases idx with
          | zero =>
            dsimp only [finStarComp, sliceRight, finStarSmash, finStarId]
            have hf : finFst (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = i₀ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
            have hs : finSnd (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
              apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
            rw [hf, hs, hα]; dsimp only
            have hf2 : finFst (finProdIdx j (⟨0, by omega⟩ : Fin 2)) = j := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
            have hs2 : finSnd (finProdIdx j (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
              apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
            rw [hf2, if_pos rfl, hs2]
          | succ r =>
            dsimp only [finStarComp, sliceRight, finStarSmash, finStarId]
            have hf : finFst (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ (⟨1, by omega⟩ : Fin 2)) = ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ := by
              apply Fin.ext; dsimp only [finFst, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
            have hs : finSnd (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ (⟨1, by omega⟩ : Fin 2)) = (⟨1, by omega⟩ : Fin 2) := by
              apply Fin.ext; dsimp only [finSnd, finProdIdx]
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
            rw [hf, hs]
            cases hφ : f.over ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ with
            | none => rfl
            | some j' =>
              dsimp only
              have hf2 : finFst (finProdIdx j' (⟨1, by omega⟩ : Fin 2)) = j' := by
                apply Fin.ext; dsimp only [finFst, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
              have hs2 : finSnd (finProdIdx j' (⟨1, by omega⟩ : Fin 2)) = (⟨1, by omega⟩ : Fin 2) := by
                apply Fin.ext; dsimp only [finSnd, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
              rw [hf2, hs2]
        · intro ⟨b, hb⟩
          have hpull : ∀ {a b c : Nat} {X : Fin a → C.Color} {Y : Fin b → C.Color} {Z₁ Z₂ : Fin c → C.Color}
              (hZ : Z₁ = Z₂) (g : C.Hom b c Y Z₁) (h : C.Hom a b X Y),
              C.comp (operadCast rfl hZ g) h = operadCast rfl hZ (C.comp g h) := by
            intro _ _ _ _ _ _ _ hZ g h; subst hZ; rw [operadCast_rfl, operadCast_rfl]
          erw [inert_comp_operadCast, ← C.comp_assoc, C.inert_comp_segal_mk]
          dsimp only [operadSliceRight, algAppGrid]
          erw [C.inert_comp_segal_mk, ← C.comp_assoc, hpull, C.inert_comp_segal_mk, hpull, operadCast_trans]
          have hfb : finFst (finProdIdx j ⟨b, hb⟩) = j := by
            apply Fin.ext; dsimp only [finFst, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hb, Nat.zero_add]
          have hsb : finSnd (finProdIdx j ⟨b, hb⟩) = ⟨b, hb⟩ := by
            apply Fin.ext; dsimp only [finSnd, finProdIdx]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
          have hsub : ∀ (j' : Fin n) (s' : Fin 2) (h1 : j' = j) (h2 : s' = ⟨b, hb⟩)
              (hEq : (fun _ : Fin 1 => (modToCMObj B (N j')).obj (pair2 false true s')) = fun _ => pair2 (B.obj ()) (N j).obj ⟨b, hb⟩)
              (hEq2 : (fun _ : Fin 1 => (modToCMObj B (N j)).obj (pair2 false true ⟨b, hb⟩)) = fun _ => pair2 (B.obj ()) (N j).obj ⟨b, hb⟩),
              operadCast rfl hEq
                (C.comp (C.comp (C.inert (fun j'' => (modToCMObj B (N j'')).obj (pair2 false true s')) j')
                  (C.comp (f.app (pair2 false true s')) (operadSliceLeft C (fun i r => (modToCMObj A (M i)).obj (pair2 false true r)) s')))
                  insAct) =
              operadCast rfl hEq2
                (C.comp (C.comp (C.inert (fun j'' => (modToCMObj B (N j'')).obj (pair2 false true ⟨b, hb⟩)) j)
                  (C.comp (f.app (pair2 false true ⟨b, hb⟩)) (operadSliceLeft C (fun i r => (modToCMObj A (M i)).obj (pair2 false true r)) ⟨b, hb⟩)))
                  insAct) := by
            intro j' s' h1 h2 hEq hEq2; subst h1; subst h2; rfl
          erw [hsub _ _ hfb hsb _ (by funext _; cases b <;> rfl)]
          match b, hb with
          | 0, _ =>
            erw [operadCast_rfl, hfalse]
            dsimp only [diagHomApp]
            erw [← C.comp_assoc (C.inert _ j), C.inert_comp_segal_mk, C.comp_assoc, C.comp_assoc]
            congr 1
            apply map_mul_units_single A (prependAlg M) (finStarComp (inertProj n j) f.over) i₀
              (by dsimp only [finStarComp, inertProj]; rw [hα]; dsimp only; rw [if_pos rfl])
              ⟨0, Nat.zero_lt_succ m⟩ rfl
            · dsimp only [operadSliceLeft, insAct]; erw [C.over_comp, C.over_segal_mk, C.over_segal_mk]
              funext ⟨idx, hidx⟩
              cases idx with
              | zero =>
                dsimp only [finStarComp, sliceLeft]
                have hf : finFst (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = i₀ := by
                  apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
                have hs : finSnd (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
                  apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
                rw [hs, if_pos rfl, hf, if_pos rfl]
              | succ r =>
                dsimp only [finStarComp, sliceLeft]
                have hs : finSnd (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ (⟨1, by omega⟩ : Fin 2)) = (⟨1, by omega⟩ : Fin 2) := by
                  apply Fin.ext; dsimp only [finSnd, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
                rw [hs, if_neg (fun h => Nat.succ_ne_zero 0 (congrArg Fin.val h)),
                    if_neg (fun h => Nat.succ_ne_zero r (congrArg Fin.val h))]
            · erw [← C.comp_assoc]; dsimp only [operadSliceLeft, insAct]
              erw [C.inert_comp_segal_mk, hpull, C.inert_comp_segal_mk]
              have hf : finFst (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = i₀ := by
                apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
              have hs : finSnd (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
                apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
              have hstep0 : ∀ (a : Fin m) (s : Fin 2) (ha : a = i₀) (hs' : s = (⟨0, by omega⟩ : Fin 2))
                  (h1 : (fun _ : Fin 1 => (modToCMObj A (M a)).obj (pair2 false true s)) = fun _ => A.obj ())
                  (h2 : s.val = 0 → (fun _ : Fin 1 => prependAlg M ⟨0, Nat.zero_lt_succ m⟩) = fun _ => (modToCMObj A (M a)).obj (pair2 false true s))
                  (h3 : ¬s.val = 0 → (fun _ : Fin 1 => prependAlg M ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩) = fun _ => (modToCMObj A (M a)).obj (pair2 false true s))
                  (h4 : (fun _ : Fin 1 => prependAlg M ⟨0, Nat.zero_lt_succ m⟩) = fun _ => A.obj ()),
                  operadCast rfl h1
                    (if h0 : s.val = 0 then
                      operadCast rfl (h2 h0) (if a = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                        else C.comp (A.map Fin.elim0) (C.segal_mk (fun _ => none) (prependAlg M) (fun i => A.obj i.elim0) (fun t => t.elim0) (fun t => t.elim0)))
                    else operadCast rfl (h3 h0) (C.inert (prependAlg M) ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩)) =
                  operadCast rfl h4 (C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩) := by
                intro a s ha hs' h1 h2 h3 h4; subst ha; subst hs'
                rw [dif_pos rfl, if_pos rfl]; erw [operadCast_rfl, operadCast_rfl]
              exact hstep0 _ _ hf hs _ (fun h0 => by
                funext _; dsimp only [modToCMObj, pair2, prependAlg]; cases s_eq : finSnd (finProdIdx i₀ ⟨0, by omega⟩) with
                | mk v hv => cases v with | zero => rfl | succ _ => exfalso; exact Nat.succ_ne_zero _ (by rw [← h0, s_eq])) (fun h0 => by
                funext _; dsimp only [modToCMObj, pair2, prependAlg]; cases s_eq : finSnd (finProdIdx i₀ ⟨0, by omega⟩) with
                | mk v hv => cases v with | zero => exfalso; exact h0 (by rw [s_eq]) | succ _ => rfl) _
            · intro i hi
              erw [← C.comp_assoc]; dsimp only [operadSliceLeft, insAct]
              erw [C.inert_comp_segal_mk, hpull, C.inert_comp_segal_mk]
              have hf : finFst (finProdIdx i (⟨0, by omega⟩ : Fin 2)) = i := by
                apply Fin.ext; dsimp only [finFst, finProdIdx]; rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < 2)]
              have hs : finSnd (finProdIdx i (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
                apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
              have hstep1 : ∀ (a : Fin m) (s : Fin 2) (ha : a = i) (hs' : s = (⟨0, by omega⟩ : Fin 2))
                  (h1 : (fun _ : Fin 1 => (modToCMObj A (M a)).obj (pair2 false true s)) = fun _ => A.obj ())
                  (h2 : s.val = 0 → (fun _ : Fin 1 => prependAlg M ⟨0, Nat.zero_lt_succ m⟩) = fun _ => (modToCMObj A (M a)).obj (pair2 false true s))
                  (h3 : ¬s.val = 0 → (fun _ : Fin 1 => prependAlg M ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩) = fun _ => (modToCMObj A (M a)).obj (pair2 false true s)),
                  operadCast rfl h1
                    (if h0 : s.val = 0 then
                      operadCast rfl (h2 h0) (if a = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                        else C.comp (A.map Fin.elim0) (C.segal_mk (fun _ => none) (prependAlg M) (fun i => A.obj i.elim0) (fun t => t.elim0) (fun t => t.elim0)))
                    else operadCast rfl (h3 h0) (C.inert (prependAlg M) ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩)) =
                  C.comp (A.map Fin.elim0) (C.segal_mk (fun _ => none) (prependAlg M) (fun i => A.obj i.elim0) (fun t => t.elim0) (fun t => t.elim0)) := by
                intro a s ha hs' h1 h2 h3; subst ha; subst hs'
                rw [dif_pos rfl, if_neg hi]; erw [operadCast_rfl, operadCast_rfl]
              exact hstep1 _ _ hf hs _ (fun h0 => by
                funext _; dsimp only [modToCMObj, pair2, prependAlg]; cases s_eq : finSnd (finProdIdx i ⟨0, by omega⟩) with
                | mk v hv => cases v with | zero => rfl | succ _ => exfalso; exact Nat.succ_ne_zero _ (by rw [← h0, s_eq])) (fun h0 => by
                funext _; dsimp only [modToCMObj, pair2, prependAlg]; cases s_eq : finSnd (finProdIdx i ⟨0, by omega⟩) with
                | mk v hv => cases v with | zero => exfalso; exact h0 (by rw [s_eq]) | succ _ => rfl)
          | 1, _ =>
            erw [operadCast_rfl]; rw [C.comp_assoc, C.comp_assoc]
            congr 1; congr 1
            apply C.segal_ext
            · dsimp only [operadSliceLeft, insAct]; erw [C.over_comp, C.over_segal_mk, C.over_segal_mk, C.over_segal_mk]
              funext ⟨idx, hidx⟩
              cases idx with
              | zero =>
                dsimp only [finStarComp, sliceLeft]
                have hs : finSnd (finProdIdx i₀ (⟨0, by omega⟩ : Fin 2)) = (⟨0, by omega⟩ : Fin 2) := by
                  apply Fin.ext; dsimp only [finSnd, finProdIdx]; rw [Nat.add_zero, Nat.mul_mod_left]
                rw [hs, if_neg (fun h => Nat.zero_ne_one (congrArg Fin.val h))]
              | succ r =>
                dsimp only [finStarComp, sliceLeft]
                have hf : finFst (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ (⟨1, by omega⟩ : Fin 2)) = ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ := by
                  apply Fin.ext; dsimp only [finFst, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
                have hs : finSnd (finProdIdx ⟨r, Nat.lt_of_succ_lt_succ hidx⟩ (⟨1, by omega⟩ : Fin 2)) = (⟨1, by omega⟩ : Fin 2) := by
                  apply Fin.ext; dsimp only [finSnd, finProdIdx]
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
                rw [hs, if_pos rfl, hf]
            · intro i
              rw [← C.comp_assoc]; dsimp only [operadSliceLeft, insAct]
              erw [C.inert_comp_segal_mk, C.inert_comp_segal_mk, hpull, C.inert_comp_segal_mk]
              have hf : finFst (finProdIdx i (⟨1, by omega⟩ : Fin 2)) = i := by
                apply Fin.ext; dsimp only [finFst, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
              have hs : finSnd (finProdIdx i (⟨1, by omega⟩ : Fin 2)) = (⟨1, by omega⟩ : Fin 2) := by
                apply Fin.ext; dsimp only [finSnd, finProdIdx]
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
              have hstep : ∀ (a : Fin m) (s : Fin 2) (ha : a = i) (hs' : s = (⟨1, by omega⟩ : Fin 2))
                  (h1 : (fun _ : Fin 1 => (modToCMObj A (M a)).obj (pair2 false true s)) = fun _ => (M i).obj)
                  (h2 : s.val = 0 → (fun _ : Fin 1 => prependAlg M ⟨0, Nat.zero_lt_succ m⟩) = fun _ => (modToCMObj A (M a)).obj (pair2 false true s))
                  (h3 : ¬s.val = 0 → (fun _ : Fin 1 => prependAlg M ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩) = fun _ => (modToCMObj A (M a)).obj (pair2 false true s)),
                  operadCast rfl h1
                    (if h0 : s.val = 0 then
                      operadCast rfl (h2 h0) (if a = i₀ then C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
                        else C.comp (A.map Fin.elim0) (C.segal_mk (fun _ => none) (prependAlg M) (fun i => A.obj i.elim0) (fun t => t.elim0) (fun t => t.elim0)))
                    else operadCast rfl (h3 h0) (C.inert (prependAlg M) ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩)) =
                  C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                intro a s ha hs' h1 h2 h3; subst ha; subst hs'
                rw [dif_neg (fun h => Nat.succ_ne_zero 0 h)]
                erw [operadCast_rfl, operadCast_rfl]
              exact hstep _ _ hf hs _ (fun h0 => by
                funext _; dsimp only [modToCMObj, pair2, prependAlg]; cases s_eq : finSnd (finProdIdx i ⟨1, by omega⟩) with
                | mk v hv => cases v with | zero => rfl | succ _ => exfalso; exact Nat.succ_ne_zero _ (by rw [← h0, s_eq])) (fun h0 => by
                funext _; dsimp only [modToCMObj, pair2, prependAlg]; cases s_eq : finSnd (finProdIdx i ⟨1, by omega⟩) with
                | mk v hv => cases v with | zero => exfalso; exact h0 (by rw [s_eq]) | succ _ => rfl)
      exact hgen_j (finFst j0) hj0_fst.symm (finSnd j0) (congrArg (fun x => (N x).obj) hj0_fst.symm)
    rw [hLHS, hRHS] at hEq_nat
    have hinj : ∀ {Y₁ Y₂ : Fin 1 → C.Color} (hY : Y₁ = Y₂)
        (g₁ g₂ : C.Hom (m + 1) 1 (prependAlg M) Y₁),
        operadCast rfl hY g₁ = operadCast rfl hY g₂ → g₁ = g₂ := by
      intro Y₁ Y₂ hY g₁ g₂ h; subst hY; rw [operadCast_rfl, operadCast_rfl] at h; exact h
    exact hinj _ _ _ hEq_nat

/-! ### Category structures, Comparison Functors, Pullback & `CatIso` -/

private def modCatDef (C : Operad1) :
    CatOn (ModOperadObj C) (fun X Y => ModOperadHom X.2.2 Y.2.2) where
  id := fun X =>
    algCMToModHom ((algOperadOn cmOperad C).id (fun i => modToCMObj X.2.1 (X.2.2 i)))
      ((algCatOn commOperad C).id X.2.1)
      (by
        dsimp only [algOperadOn, diagHomApp]
        symm; apply operad_segal_id
        · erw [C.over_segal_mk]
        · intro j; erw [C.inert_comp_segal_mk]
          dsimp only [algCatOn, algOperadOn]
          rw [C.id_comp, ← X.2.1.map_inert]
          congr 1)
  comp := fun {X Y Z} g f =>
    algCMToModHom
      ((algOperadOn cmOperad C).comp (modHomToAlgCM g) (modHomToAlgCM f))
      ((algCatOn commOperad C).comp g.algHom f.algHom)
      (by
        dsimp only [algOperadOn, modHomToAlgCM]
        exact (diagHomApp_comp g.over f.over g.algHom f.algHom).symm)
  id_comp := fun f => by
    apply modOperadHom_ext
    · exact finStarCat.id_comp f.over
    · exact (algCatOn commOperad C).id_comp f.algHom
    · exact C.id_comp f.hom
  comp_id := fun f => by
    apply modOperadHom_ext
    · exact finStarCat.comp_id f.over
    · exact (algCatOn commOperad C).comp_id f.algHom
    · exact C.comp_id f.hom
  comp_assoc := fun h g f => by
    apply modOperadHom_ext
    · exact finStarCat.comp_assoc h.over g.over f.over
    · exact (algCatOn commOperad C).comp_assoc h.algHom g.algHom f.algHom
    · exact C.comp_assoc h.hom g.hom f.hom

private def modUnderCatDef (C : Operad1) :
    CatOn (ModUnderlyingObj C) ModUnderlyingHom where
  id := fun X => ⟨(modCatDef C).id ⟨1, X.1, fun _ => X.2⟩, rfl⟩
  comp := fun {X Y Z} g f =>
    ⟨(modCatDef C).comp (X := ⟨1, X.1, fun _ => X.2⟩) (Y := ⟨1, Y.1, fun _ => Y.2⟩) (Z := ⟨1, Z.1, fun _ => Z.2⟩) g.1 f.1,
     by change finStarComp g.1.over f.1.over = finStarId 1; rw [g.2, f.2]; exact finStarCat.id_comp (finStarId 1)⟩
  id_comp := fun f => Subtype.ext (modOperadHom_ext (finStarCat.id_comp f.1.over) ((algCatOn commOperad C).id_comp f.1.algHom) (C.id_comp f.1.hom))
  comp_id := fun f => Subtype.ext (modOperadHom_ext (finStarCat.comp_id f.1.over) ((algCatOn commOperad C).comp_id f.1.algHom) (C.comp_id f.1.hom))
  comp_assoc := fun h g f => Subtype.ext (modOperadHom_ext (finStarCat.comp_assoc h.1.over g.1.over f.1.over) ((algCatOn commOperad C).comp_assoc h.1.algHom g.1.algHom f.1.algHom) (C.comp_assoc h.1.hom g.1.hom f.1.hom))

private def modProjDef (C : Operad1) :
    Functor (modCatDef C).toCat (prodCat finStarCat (algCatOn commOperad C).toCat) where
  obj := fun X => (X.1, X.2.1)
  map := fun f => (f.over, f.algHom)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def modToAlgCMDef (C : Operad1) :
    Functor (modCatDef C).toCat (operadCat (algOperadOn cmOperad C).toOperad1) where
  obj := fun X => ⟨X.1, fun i => modToCMObj X.2.1 (X.2.2 i)⟩
  map := fun f => modHomToAlgCM f
  map_id := fun X => by
    apply algOperadHom_ext
    · rfl
    · intro b; cases b with
    | false =>
      dsimp only [modHomToAlgCM, modCatDef, algCMToModHom, algOperadOn, diagHomApp]
      apply operad_segal_id
      · erw [C.over_segal_mk]
      · intro j; erw [C.inert_comp_segal_mk]
        dsimp only [algCatOn, algOperadOn]
        rw [C.id_comp, ← X.2.1.map_inert]
        congr 1
    | true => rfl
  map_comp := fun g f => by
    apply algOperadHom_ext
    · rfl
    · intro b; cases b with
    | false =>
      dsimp only [modHomToAlgCM, modCatDef, algCMToModHom, algOperadOn]
      exact diagHomApp_comp g.over f.over g.algHom f.algHom
    | true => rfl

private def pbInvObj (C : Operad1)
    (P : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj) :
    ModOperadObj C :=
  let n := P.1.1.1
  let A := P.1.1.2
  have hlen : P.1.2.1 = n := (congrArg Sigma.fst P.2).symm
  let Xs : Fin n → AlgCMObj C := fun i => P.1.2.2 (hlen ▸ i)
  have hA : ∀ i : Fin n, (Xs i).comp commToCM = A := by
    intro i
    have h2 : HEq (fun _ : Fin n => A) (fun k : Fin P.1.2.1 => (P.1.2.2 k).comp commToCM) := by
      have := P.2; dsimp only [diagFunDef, operadMapFunctor, forgetOpDef] at this
      exact (Sigma.mk.inj this).2
    have hfn : ∀ {n₁ n₂ : Nat} (hn : n₂ = n₁) (f : Fin n₁ → CAlgObj C) (g : Fin n₂ → CAlgObj C),
        HEq f g → ∀ i : Fin n₁, g (hn ▸ i) = f i := by
      intro n₁ n₂ hn f g hfg i; subst hn; exact (congrFun (eq_of_heq hfg) i).symm
    exact hfn hlen (fun _ => A) (fun k => (P.1.2.2 k).comp commToCM) h2 i
  ⟨n, A, fun i => (hA i) ▸ cmToMod (Xs i)⟩

private theorem pbInvObj_modToCM {C : Operad1}
    (P : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj) :
    (fun i : Fin P.1.1.1 => modToCMObj (pbInvObj C P).2.1 ((pbInvObj C P).2.2 i)) =
      fun i => P.1.2.2 ((congrArg Sigma.fst P.2).symm ▸ i) := by
  funext i
  dsimp only [pbInvObj]
  have hgen : ∀ (A₁ A₂ : CAlgObj C) (hA : A₁ = A₂) (M₁ : ModOver C A₁),
      modToCMObj A₂ (hA ▸ M₁) = modToCMObj A₁ M₁ := fun _ _ hA _ => by subst hA; rfl
  exact (hgen _ P.1.1.2 _ (cmToMod _)).trans (modToCMObj_cmToMod _)

private theorem pbInvObj_modToCM_eq {C : Operad1} {n : Nat} {A : CAlgObj C} {Xs : Fin n → AlgCMObj C}
    (hp : (diagFunDef C).obj (n, A) = (operadMapFunctor (forgetOpDef C)).obj ⟨n, Xs⟩) :
    (fun i : Fin n => modToCMObj (pbInvObj C ⟨((n, A), ⟨n, Xs⟩), hp⟩).2.1 ((pbInvObj C ⟨((n, A), ⟨n, Xs⟩), hp⟩).2.2 i)) = Xs :=
  pbInvObj_modToCM ⟨((n, A), ⟨n, Xs⟩), hp⟩

private def pbInvMap {C : Operad1}
    {P Q : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj}
    (fg : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Hom P Q) :
    ModOperadHom (pbInvObj C P).2.2 (pbInvObj C Q).2.2 :=
  let m := P.1.1.1; let A := P.1.1.2
  let n := Q.1.1.1; let B := Q.1.1.2
  have hm : P.1.2.1 = m := (congrArg Sigma.fst P.2).symm
  have hn : Q.1.2.1 = n := (congrArg Sigma.fst Q.2).symm
  have hmodP := pbInvObj_modToCM P
  have hmodQ := pbInvObj_modToCM Q
  have hbuild : ∀ {m' n' : Nat} (hm' : m' = m) (hn' : n' = n)
      (F' : Fin m' → AlgCMObj C) (G' : Fin n' → AlgCMObj C)
      (hF : (fun i : Fin m => F' (hm' ▸ i)) = fun i => modToCMObj A ((pbInvObj C P).2.2 i))
      (hG : (fun j : Fin n => G' (hn' ▸ j)) = fun j => modToCMObj B ((pbInvObj C Q).2.2 j))
      (u : AlgOperadHom cmOperad C m' n' F' G'),
      HEq (diagAlgHom fg.1.1.1 fg.1.1.2) ((forgetOpDef C).map u) →
      ModOperadHom (pbInvObj C P).2.2 (pbInvObj C Q).2.2 := by
    intro m' n' hm' hn' F' G' hF hG u hu
    subst hm'; subst hn'
    change F' = _ at hF; change G' = _ at hG
    subst hF; subst hG
    have hover_eq : u.over = fg.1.1.1 := by
      have hgen : ∀ {F₁ F₂ : Fin m → CAlgObj C} {G₁ G₂ : Fin n → CAlgObj C}
          (hF : F₁ = F₂) (hG : G₁ = G₂)
          (u₁ : AlgOperadHom commOperad C m n F₁ G₁) (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
          HEq u₁ u₂ → u₂.over = u₁.over := fun hF hG _ _ h => by subst hF; subst hG; cases h; rfl
      exact hgen (funext fun i => (modToCMObj_comp_commToCM A _).symm) (funext fun j => (modToCMObj_comp_commToCM B _).symm)
        (diagAlgHom fg.1.1.1 fg.1.1.2) ((forgetOpDef C).map u) hu
    have hfalse_eq : u.app false = diagHomApp u.over fg.1.1.2 := by
      have hgen : ∀ {F₁ F₂ : Fin m → CAlgObj C} {G₁ G₂ : Fin n → CAlgObj C}
          (hF : F₁ = F₂) (hG : G₁ = G₂)
          (u₁ : AlgOperadHom commOperad C m n F₁ G₁) (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
          HEq u₁ u₂ → HEq (u₂.app ()) (u₁.app ()) := fun hF hG _ _ h => by subst hF; subst hG; cases h; exact HEq.rfl
      have happ := hgen (funext fun i => (modToCMObj_comp_commToCM A _).symm) (funext fun j => (modToCMObj_comp_commToCM B _).symm)
        (diagAlgHom fg.1.1.1 fg.1.1.2) ((forgetOpDef C).map u) hu
      rw [hover_eq]; exact eq_of_heq happ
    exact algCMToModHom u fg.1.1.2 hfalse_eq
  hbuild hm hn P.1.2.2 Q.1.2.2 hmodP.symm hmodQ.symm fg.1.2 fg.2

private theorem pbInvMap_fields {C : Operad1}
    {P Q : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj}
    (fg : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Hom P Q) :
    (pbInvMap fg).over = fg.1.1.1 ∧ (pbInvMap fg).algHom = fg.1.1.2 ∧ HEq (pbInvMap fg).hom (fg.1.2.app true) := by
  have haux : ∀ {m n m' n' : Nat} (A B : CAlgObj C) (M : Fin m → ModOver C A) (N : Fin n → ModOver C B)
      (hm' : m' = m) (hn' : n' = n)
      (F' : Fin m' → AlgCMObj C) (G' : Fin n' → AlgCMObj C)
      (hF : (fun i : Fin m => F' (hm' ▸ i)) = fun i => modToCMObj A (M i))
      (hG : (fun j : Fin n => G' (hn' ▸ j)) = fun j => modToCMObj B (N j))
      (α : FinStarHom m n) (φ_alg : CAlgHom A B)
      (u : AlgOperadHom cmOperad C m' n' F' G')
      (hu : HEq (diagAlgHom α φ_alg) ((forgetOpDef C).map u)),
      let res : ModOperadHom M N := by
        subst m'; subst n'
        change F' = _ at hF; change G' = _ at hG
        subst hF; subst hG
        have hover_eq : u.over = α := by
          have hg : ∀ {F₁ F₂ : Fin m → CAlgObj C} {G₁ G₂ : Fin n → CAlgObj C}
              (hF' : F₁ = F₂) (hG' : G₁ = G₂)
              (u₁ : AlgOperadHom commOperad C m n F₁ G₁) (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
              HEq u₁ u₂ → u₂.over = u₁.over := fun hF' hG' _ _ h => by subst hF'; subst hG'; cases h; rfl
          exact hg (funext fun i => (modToCMObj_comp_commToCM A _).symm) (funext fun j => (modToCMObj_comp_commToCM B _).symm)
            (diagAlgHom α φ_alg) ((forgetOpDef C).map u) hu
        have hfalse_eq : u.app false = diagHomApp u.over φ_alg := by
          have hg : ∀ {F₁ F₂ : Fin m → CAlgObj C} {G₁ G₂ : Fin n → CAlgObj C}
              (hF' : F₁ = F₂) (hG' : G₁ = G₂)
              (u₁ : AlgOperadHom commOperad C m n F₁ G₁) (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
              HEq u₁ u₂ → HEq (u₂.app ()) (u₁.app ()) := fun hF' hG' _ _ h => by subst hF'; subst hG'; cases h; exact HEq.rfl
          have happ := hg (funext fun i => (modToCMObj_comp_commToCM A _).symm) (funext fun j => (modToCMObj_comp_commToCM B _).symm)
            (diagAlgHom α φ_alg) ((forgetOpDef C).map u) hu
          rw [hover_eq]; exact eq_of_heq happ
        exact algCMToModHom u φ_alg hfalse_eq
      res.over = α ∧ res.algHom = φ_alg ∧ HEq res.hom (u.app true) := by
    intro m n m' n' A B M N hm' hn' F' G' hF hG α φ_alg u hu
    subst m'; subst n'
    change F' = _ at hF; change G' = _ at hG
    subst hF; subst hG
    refine ⟨?_, rfl, HEq.rfl⟩
    have hg : ∀ {F₁ F₂ : Fin m → CAlgObj C} {G₁ G₂ : Fin n → CAlgObj C}
        (hF' : F₁ = F₂) (hG' : G₁ = G₂)
        (u₁ : AlgOperadHom commOperad C m n F₁ G₁) (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
        HEq u₁ u₂ → u₂.over = u₁.over := fun hF' hG' _ _ h => by subst hF'; subst hG'; cases h; rfl
    exact hg (funext fun i => (modToCMObj_comp_commToCM A _).symm) (funext fun j => (modToCMObj_comp_commToCM B _).symm)
      (diagAlgHom α φ_alg) ((forgetOpDef C).map u) hu
  exact haux P.1.1.2 Q.1.1.2 (pbInvObj C P).2.2 (pbInvObj C Q).2.2
    (congrArg Sigma.fst P.2).symm (congrArg Sigma.fst Q.2).symm
    P.1.2.2 Q.1.2.2 (pbInvObj_modToCM P).symm (pbInvObj_modToCM Q).symm
    fg.1.1.1 fg.1.1.2 fg.1.2 fg.2

private def modPullbackIso (C : Operad1) :
    CatIso (modCatDef C).toCat
      (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))) where
  toFun :=
    { obj := fun X => ⟨((X.1, X.2.1), ⟨X.1, fun i => modToCMObj X.2.1 (X.2.2 i)⟩), by
        dsimp only [diagFunDef, operadMapFunctor, forgetOpDef]
        congr 1; funext i; exact (modToCMObj_comp_commToCM X.2.1 (X.2.2 i)).symm⟩
      map := fun {X Y} f => ⟨((f.over, f.algHom), modHomToAlgCM f), by
        have hEq : ∀ {m n : Nat} {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
            (φ : ModOperadHom M N)
            (hX : (fun _ : Fin m => A) = fun i => (modToCMObj A (M i)).comp commToCM)
            (hY : (fun _ : Fin n => B) = fun j => (modToCMObj B (N j)).comp commToCM),
            HEq (diagAlgHom φ.over φ.algHom) ((forgetOpDef C).map (modHomToAlgCM φ)) := by
          intro m n A B M N φ hX hY
          have hgen : ∀ (F₁ F₂ : Fin m → CAlgObj C) (G₁ G₂ : Fin n → CAlgObj C)
              (hF : F₁ = F₂) (hG : G₁ = G₂)
              (u₁ : AlgOperadHom commOperad C m n F₁ G₁)
              (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
              u₁.over = u₂.over → HEq (u₁.app ()) (u₂.app ()) → HEq u₁ u₂ := by
            intro F₁ F₂ G₁ G₂ hF hG u₁ u₂ hov happ
            subst hF; subst hG
            exact heq_of_eq (algOperadHom_ext hov (fun ⟨⟩ => eq_of_heq happ))
          exact hgen _ _ _ _ hX hY _ _ rfl HEq.rfl
        exact hEq f (funext fun i => (modToCMObj_comp_commToCM X.2.1 (X.2.2 i)).symm)
          (funext fun j => (modToCMObj_comp_commToCM Y.2.1 (Y.2.2 j)).symm)⟩
      map_id := fun X => Subtype.ext (Prod.ext rfl ((modToAlgCMDef C).map_id X))
      map_comp := fun g f => Subtype.ext (Prod.ext rfl ((modToAlgCMDef C).map_comp g f)) }
  invFun :=
    { obj := pbInvObj C
      map := fun fg => pbInvMap fg
      map_id := fun P => by
        obtain ⟨h1, h2, h3⟩ := pbInvMap_fields ((pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).id P)
        apply modOperadHom_ext h1 h2
        apply eq_of_heq
        refine h3.trans ?_
        have hlen : P.1.2.1 = P.1.1.1 := (congrArg Sigma.fst P.2).symm
        have hmod := pbInvObj_modToCM P
        have hgen : ∀ {m m' : Nat} (hm : m' = m) (F₁ : Fin m' → AlgCMObj C) (F₂ : Fin m → AlgCMObj C),
            (fun i => F₁ (hm ▸ i)) = F₂ →
            HEq (((algOperadOn cmOperad C).id F₁).app true) (((algOperadOn cmOperad C).id F₂).app true) := by
          intro m m' hm F₁ F₂ hF; subst hm; change F₁ = F₂ at hF; subst hF; exact HEq.rfl
        exact hgen hlen P.1.2.2 (fun i => modToCMObj (pbInvObj C P).2.1 ((pbInvObj C P).2.2 i)) hmod.symm
      map_comp := fun {P Q R} g f => by
        obtain ⟨hg1, hg2, hg3⟩ := pbInvMap_fields g
        obtain ⟨hf1, hf2, hf3⟩ := pbInvMap_fields f
        obtain ⟨hc1, hc2, hc3⟩ := pbInvMap_fields ((pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).comp g f)
        apply modOperadHom_ext
        · exact hc1.trans ((congrArg (fun x => finStarComp x _) hg1.symm).trans (congrArg (finStarComp (pbInvMap g).over) hf1.symm))
        · exact hc2.trans ((congrArg (fun x => (algCatOn commOperad C).comp x _) hg2.symm).trans (congrArg ((algCatOn commOperad C).comp _) hf2.symm))
        · apply eq_of_heq
          refine hc3.trans ?_
          have hcomp_heq : ∀ {m k n : Nat} {X₁ X₂ : Fin m → C.Color} {Y₁ Y₂ : Fin k → C.Color} {Z₁ Z₂ : Fin n → C.Color}
              (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
              (v₁ : C.Hom k n Y₁ Z₁) (v₂ : C.Hom k n Y₂ Z₂)
              (u₁ : C.Hom m k X₁ Y₁) (u₂ : C.Hom m k X₂ Y₂),
              HEq v₁ v₂ → HEq u₁ u₂ → HEq (C.comp v₁ u₁) (C.comp v₂ u₂) := by
            intro m k n X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX hY hZ v₁ v₂ u₁ u₂ hv hu
            subst hX; subst hY; subst hZ; rw [eq_of_heq hv, eq_of_heq hu]
          have hm : P.1.2.1 = P.1.1.1 := (congrArg Sigma.fst P.2).symm
          have hk : Q.1.2.1 = Q.1.1.1 := (congrArg Sigma.fst Q.2).symm
          have hn : R.1.2.1 = R.1.1.1 := (congrArg Sigma.fst R.2).symm
          have hgen : ∀ {m m' k k' n n' : Nat} (hm' : m' = m) (hk' : k' = k) (hn' : n' = n)
              (X₁ : Fin m' → C.Color) (X₂ : Fin m → C.Color)
              (Y₁ : Fin k' → C.Color) (Y₂ : Fin k → C.Color)
              (Z₁ : Fin n' → C.Color) (Z₂ : Fin n → C.Color)
              (hX : (fun i => X₁ (hm' ▸ i)) = X₂)
              (hY : (fun j => Y₁ (hk' ▸ j)) = Y₂)
              (hZ : (fun l => Z₁ (hn' ▸ l)) = Z₂)
              (v₁ : C.Hom k' n' Y₁ Z₁) (v₂ : C.Hom k n Y₂ Z₂)
              (u₁ : C.Hom m' k' X₁ Y₁) (u₂ : C.Hom m k X₂ Y₂),
              HEq v₁ v₂ → HEq u₁ u₂ → HEq (C.comp v₁ u₁) (C.comp v₂ u₂) := by
            intro m m' k k' n n' hm' hk' hn' X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX hY hZ v₁ v₂ u₁ u₂ hv hu
            subst hm'; subst hk'; subst hn'
            exact hcomp_heq hX hY hZ v₁ v₂ u₁ u₂ hv hu
          exact hgen hm hk hn _ _ _ _ _ _
            (congrArg (fun F i => (F i).obj true) (pbInvObj_modToCM P).symm)
            (congrArg (fun F i => (F i).obj true) (pbInvObj_modToCM Q).symm)
            (congrArg (fun F i => (F i).obj true) (pbInvObj_modToCM R).symm)
            (g.1.2.app true) (pbInvMap g).hom (f.1.2.app true) (pbInvMap f).hom hg3.symm hf3.symm }
  left_inv := by
    apply functor_ext
    · funext ⟨n, A, M⟩
      dsimp only [Functor.comp, Functor.id, pbInvObj]
      congr 1; congr 1; funext i
      exact cmToMod_modToCMObj A (M i)
    · intro ⟨m, A, M⟩ ⟨n, B, N⟩ φ
      let P0 : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj := ⟨((m, A), ⟨m, fun i => modToCMObj A (M i)⟩), by dsimp only [diagFunDef, operadMapFunctor, forgetOpDef]; congr 1; funext i; exact (modToCMObj_comp_commToCM A (M i)).symm⟩
      let Q0 : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj := ⟨((n, B), ⟨n, fun j => modToCMObj B (N j)⟩), by dsimp only [diagFunDef, operadMapFunctor, forgetOpDef]; congr 1; funext j; exact (modToCMObj_comp_commToCM B (N j)).symm⟩
      have hf := pbInvMap_fields (P := P0) (Q := Q0) (⟨((φ.over, φ.algHom), modHomToAlgCM φ), by
        have hEq : ∀ {m n : Nat} {A B : CAlgObj C} {M : Fin m → ModOver C A} {N : Fin n → ModOver C B}
            (φ : ModOperadHom M N)
            (hX : (fun _ : Fin m => A) = fun i => (modToCMObj A (M i)).comp commToCM)
            (hY : (fun _ : Fin n => B) = fun j => (modToCMObj B (N j)).comp commToCM),
            HEq (diagAlgHom φ.over φ.algHom) ((forgetOpDef C).map (modHomToAlgCM φ)) := by
          intro m n A B M N φ hX hY
          have hgen : ∀ (F₁ F₂ : Fin m → CAlgObj C) (G₁ G₂ : Fin n → CAlgObj C)
              (hF : F₁ = F₂) (hG : G₁ = G₂)
              (u₁ : AlgOperadHom commOperad C m n F₁ G₁)
              (u₂ : AlgOperadHom commOperad C m n F₂ G₂),
              u₁.over = u₂.over → HEq (u₁.app ()) (u₂.app ()) → HEq u₁ u₂ := by
            intro F₁ F₂ G₁ G₂ hF hG u₁ u₂ hov happ
            subst hF; subst hG
            exact heq_of_eq (algOperadHom_ext hov (fun ⟨⟩ => eq_of_heq happ))
          exact hgen _ _ _ _ hX hY _ _ rfl HEq.rfl
        exact hEq φ (funext fun i => (modToCMObj_comp_commToCM A (M i)).symm)
          (funext fun j => (modToCMObj_comp_commToCM B (N j)).symm)⟩ :
        (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Hom P0 Q0)
      have hgen : ∀ (M' : Fin m → ModOver C A) (N' : Fin n → ModOver C B)
          (hM : M' = M) (hN : N' = N)
          (ψ : ModOperadHom M' N'),
          ψ.over = φ.over → ψ.algHom = φ.algHom → HEq ψ.hom φ.hom → HEq ψ φ := by
        intro M' N' hM hN ψ hov halg hhom; subst hM; subst hN
        exact heq_of_eq (modOperadHom_ext hov halg (eq_of_heq hhom))
      exact hgen _ _ (funext fun i => cmToMod_modToCMObj A (M i)) (funext fun j => cmToMod_modToCMObj B (N j)) _
        hf.1 hf.2.1 hf.2.2
  right_inv := by
    apply functor_ext
    · funext ⟨⟨⟨n, A⟩, ⟨n', Xs⟩⟩, hp⟩
      dsimp only [Functor.comp, Functor.id, diagFunDef, operadMapFunctor, forgetOpDef] at hp ⊢
      have hn : n' = n := (congrArg Sigma.fst hp).symm
      subst n'
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact congrArg (Sigma.mk n) (pbInvObj_modToCM_eq hp)
    · intro P Q fg
      obtain ⟨h1, h2, h3⟩ := pbInvMap_fields fg
      have hP_obj : (⟨((P.1.1.1, P.1.1.2), ⟨P.1.1.1, fun i => modToCMObj (pbInvObj C P).2.1 ((pbInvObj C P).2.2 i)⟩), by
          dsimp only [diagFunDef, operadMapFunctor, forgetOpDef]
          congr 1; funext i; exact (modToCMObj_comp_commToCM (pbInvObj C P).2.1 ((pbInvObj C P).2.2 i)).symm⟩ :
          (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj) = P := by
        rcases P with ⟨⟨⟨m, A⟩, ⟨m', Xs⟩⟩, hp⟩
        dsimp only [diagFunDef, operadMapFunctor, forgetOpDef] at hp ⊢
        have hm : m' = m := (congrArg Sigma.fst hp).symm; subst m'
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact congrArg (Sigma.mk m) (pbInvObj_modToCM_eq hp)
      have hQ_obj : (⟨((Q.1.1.1, Q.1.1.2), ⟨Q.1.1.1, fun j => modToCMObj (pbInvObj C Q).2.1 ((pbInvObj C Q).2.2 j)⟩), by
          dsimp only [diagFunDef, operadMapFunctor, forgetOpDef]
          congr 1; funext j; exact (modToCMObj_comp_commToCM (pbInvObj C Q).2.1 ((pbInvObj C Q).2.2 j)).symm⟩ :
          (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj) = Q := by
        rcases Q with ⟨⟨⟨n, B⟩, ⟨n', Ys⟩⟩, hq⟩
        dsimp only [diagFunDef, operadMapFunctor, forgetOpDef] at hq ⊢
        have hn : n' = n := (congrArg Sigma.fst hq).symm; subst n'
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact congrArg (Sigma.mk n) (pbInvObj_modToCM_eq hq)
      have hsub : ∀ {X₁ X₂ Y₁ Y₂ : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj}
          (hX' : X₁ = X₂) (hY' : Y₁ = Y₂)
          (f₁ : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Hom X₁ Y₁)
          (f₂ : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Hom X₂ Y₂),
          HEq f₁.1.1 f₂.1.1 → HEq f₁.1.2 f₂.1.2 → HEq f₁ f₂ := by
        intro X₁ X₂ Y₁ Y₂ hX' hY' f₁ f₂ ha hb; subst hX'; subst hY'
        exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq ha) (eq_of_heq hb)))
      apply hsub hP_obj hQ_obj
      · exact heq_of_eq (Prod.ext h1 h2)
      · rcases P with ⟨⟨⟨m, A⟩, ⟨m', Xs⟩⟩, hp⟩
        rcases Q with ⟨⟨⟨n, B⟩, ⟨n', Ys⟩⟩, hq⟩
        rcases fg with ⟨⟨⟨α, φ_alg⟩, u⟩, hcomm⟩
        dsimp only [diagFunDef, operadMapFunctor, forgetOpDef] at hp hq hcomm
        have hm : m' = m := (congrArg Sigma.fst hp).symm
        have hn : n' = n := (congrArg Sigma.fst hq).symm
        subst m'; subst n'
        have hmodP := pbInvObj_modToCM (⟨((m, A), ⟨m, Xs⟩), hp⟩ : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj)
        have hmodQ := pbInvObj_modToCM (⟨((n, B), ⟨n, Ys⟩), hq⟩ : (pullbackCat (diagFunDef C) (operadMapFunctor (forgetOpDef C))).Obj)
        have hgenU : ∀ (F₁ F₂ : Fin m → AlgCMObj C) (G₁ G₂ : Fin n → AlgCMObj C)
            (hF : F₁ = F₂) (hG : G₁ = G₂)
            (u₁ : AlgOperadHom cmOperad C m n F₁ G₁) (u₂ : AlgOperadHom cmOperad C m n F₂ G₂),
            u₁.over = u₂.over → (∀ b, HEq (u₁.app b) (u₂.app b)) → HEq u₁ u₂ := by
          intro F₁ F₂ G₁ G₂ hF hG u₁ u₂ hov happ; subst hF; subst hG
          exact heq_of_eq (algOperadHom_ext hov (fun b => eq_of_heq (happ b)))
        have hover_u : u.over = α := by
          have hF2 : (fun _ : Fin m => A) = fun i => (Xs i).comp commToCM :=
            funext fun i => (congrFun (eq_of_heq (Sigma.mk.inj hp).2) i)
          have hG2 : (fun _ : Fin n => B) = fun j => (Ys j).comp commToCM :=
            funext fun j => (congrFun (eq_of_heq (Sigma.mk.inj hq).2) j)
          have hg : ∀ {U₁ U₂ : Fin m → CAlgObj C} {V₁ V₂ : Fin n → CAlgObj C}
              (hU : U₁ = U₂) (hV : V₁ = V₂)
              (w₁ : AlgOperadHom commOperad C m n U₁ V₁) (w₂ : AlgOperadHom commOperad C m n U₂ V₂),
              HEq w₁ w₂ → w₂.over = w₁.over := fun hU hV _ _ h => by subst hU; subst hV; cases h; rfl
          exact hg hF2 hG2 _ _ hcomm
        apply hgenU _ _ _ _ hmodP hmodQ
        · exact h1.trans hover_u.symm
        · intro b; cases b with
          | false =>
            have hF2 : (fun _ : Fin m => A) = fun i => (Xs i).comp commToCM :=
              funext fun i => (congrFun (eq_of_heq (Sigma.mk.inj hp).2) i)
            have hG2 : (fun _ : Fin n => B) = fun j => (Ys j).comp commToCM :=
              funext fun j => (congrFun (eq_of_heq (Sigma.mk.inj hq).2) j)
            have hg : ∀ {U₁ U₂ : Fin m → CAlgObj C} {V₁ V₂ : Fin n → CAlgObj C}
                (hU : U₁ = U₂) (hV : V₁ = V₂)
                (w₁ : AlgOperadHom commOperad C m n U₁ V₁) (w₂ : AlgOperadHom commOperad C m n U₂ V₂),
                HEq w₁ w₂ → HEq (w₁.app ()) (w₂.app ()) := fun hU hV _ _ h => by subst hU; subst hV; cases h; exact HEq.rfl
            have happ := hg hF2 hG2 _ _ hcomm
            dsimp only [Functor.comp, Functor.id, modHomToAlgCM]
            rw [h1, h2]; exact happ
          | true => exact h3

private def modUnderInvMap {C : Operad1} {X Y : AlgCMObj C}
    (f : (algCatOn cmOperad C).toCat.Hom X Y) :
    ModUnderlyingHom ⟨X.comp commToCM, cmToMod X⟩ ⟨Y.comp commToCM, cmToMod Y⟩ :=
  let φ_alg : CAlgHom (X.comp commToCM) (Y.comp commToCM) := ⟨(forgetOpDef C).map f.1, f.2⟩
  have hfalse : f.1.app false = diagHomApp f.1.over φ_alg := by
    dsimp only [diagHomApp, φ_alg, forgetOpDef]
    apply C.segal_ext
    · erw [f.1.over_app false, C.over_segal_mk]
    · intro j
      have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      subst hj0; erw [C.inert_comp_segal_mk, C.inert_one, C.id_comp]
      have hid : finStarComp (inertProj 1 ⟨0, Nat.zero_lt_one⟩) f.1.over = finStarId 1 := by
        rw [f.2]; funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl
      erw [hid, (X.comp commToCM).map_id, C.comp_id]
  have hmodX : (fun _ : Fin 1 => modToCMObj (X.comp commToCM) (cmToMod X)) = fun _ => X :=
    funext fun _ => modToCMObj_cmToMod X
  have hmodY : (fun _ : Fin 1 => modToCMObj (Y.comp commToCM) (cmToMod Y)) = fun _ => Y :=
    funext fun _ => modToCMObj_cmToMod Y
  have hbuild : ∀ (F₁ G₁ : Fin 1 → AlgCMObj C)
      (hF : F₁ = fun _ => modToCMObj (X.comp commToCM) (cmToMod X))
      (hG : G₁ = fun _ => modToCMObj (Y.comp commToCM) (cmToMod Y)),
      (f' : AlgOperadHom cmOperad C 1 1 F₁ G₁) → f'.over = finStarId 1 →
      HEq (f'.app false) (diagHomApp f'.over φ_alg) →
      ModUnderlyingHom ⟨X.comp commToCM, cmToMod X⟩ ⟨Y.comp commToCM, cmToMod Y⟩ := by
    intro F₁ G₁ hF hG f' hf'over hf'false
    subst hF; subst hG
    exact ⟨algCMToModHom f' φ_alg (eq_of_heq hf'false), hf'over⟩
  hbuild (fun _ => X) (fun _ => Y) hmodX.symm hmodY.symm f.1 f.2 (heq_of_eq hfalse)

private theorem modUnderInvMap_fields {C : Operad1} {X Y : AlgCMObj C}
    (f : (algCatOn cmOperad C).toCat.Hom X Y) :
    (modUnderInvMap f).1.over = f.1.over ∧
    (modUnderInvMap f).1.algHom = ⟨(forgetOpDef C).map f.1, f.2⟩ ∧
    HEq (modUnderInvMap f).1.hom (f.1.app true) := by
  have haux : ∀ (F₁ G₁ : Fin 1 → AlgCMObj C)
      (hF : F₁ = fun _ => modToCMObj (X.comp commToCM) (cmToMod X))
      (hG : G₁ = fun _ => modToCMObj (Y.comp commToCM) (cmToMod Y))
      (φ_alg : CAlgHom (X.comp commToCM) (Y.comp commToCM))
      (f' : AlgOperadHom cmOperad C 1 1 F₁ G₁) (hf'over : f'.over = finStarId 1)
      (hf'false : HEq (f'.app false) (diagHomApp f'.over φ_alg)),
      let res : ModUnderlyingHom ⟨X.comp commToCM, cmToMod X⟩ ⟨Y.comp commToCM, cmToMod Y⟩ := by
        subst hF; subst hG; exact ⟨algCMToModHom f' φ_alg (eq_of_heq hf'false), hf'over⟩
      res.1.over = f'.over ∧ res.1.algHom = φ_alg ∧ HEq res.1.hom (f'.app true) := by
    intro F₁ G₁ hF hG φ_alg f' hf'over hf'false
    subst hF; subst hG; exact ⟨rfl, rfl, HEq.rfl⟩
  exact haux (fun _ => X) (fun _ => Y) (funext fun _ => (modToCMObj_cmToMod X).symm)
    (funext fun _ => (modToCMObj_cmToMod Y).symm) ⟨(forgetOpDef C).map f.1, f.2⟩ f.1 f.2 _

private def modUnderIso (C : Operad1) :
    CatIso (modUnderCatDef C).toCat (algCatOn cmOperad C).toCat where
  toFun :=
    { obj := fun X => modToCMObj X.1 X.2
      map := fun {X Y} f => ⟨modHomToAlgCM f.1, f.2⟩
      map_id := fun X => Subtype.ext (algOperadHom_ext rfl (fun b => by
        cases b with
        | false =>
          change diagHomApp (finStarId 1) ((algCatOn commOperad C).id X.1) = C.id (fun _ => X.1.obj ())
          dsimp only [diagHomApp]
          apply operad_segal_id
          · erw [C.over_segal_mk]
          · intro j; erw [C.inert_comp_segal_mk]
            dsimp only [algCatOn, algOperadOn]
            rw [C.id_comp, ← X.1.map_inert]; congr 1
        | true => rfl))
      map_comp := fun g f => Subtype.ext (algOperadHom_ext rfl (fun b => by
        cases b with
        | false =>
          dsimp only [modHomToAlgCM, modCatDef, algCMToModHom, algOperadOn]
          exact diagHomApp_comp g.1.over f.1.over g.1.algHom f.1.algHom
        | true => rfl)) }
  invFun :=
    { obj := fun X => ⟨X.comp commToCM, cmToMod X⟩
      map := fun f => modUnderInvMap f
      map_id := fun X => by
        obtain ⟨h1, h2, h3⟩ := modUnderInvMap_fields ((algCatOn cmOperad C).id X)
        apply Subtype.ext; apply modOperadHom_ext h1
        · rw [h2]; apply Subtype.ext; apply algOperadHom_ext rfl; intro ⟨⟩; rfl
        · apply eq_of_heq; refine h3.trans ?_
          have hgen : ∀ (F₁ F₂ : Fin 1 → AlgCMObj C), F₁ = F₂ →
              HEq (((algOperadOn cmOperad C).id F₁).app true) (((algOperadOn cmOperad C).id F₂).app true) := by
            intro F₁ F₂ hF; subst hF; exact HEq.rfl
          exact hgen (fun _ => X) (fun _ => modToCMObj (X.comp commToCM) (cmToMod X)) (funext fun _ => (modToCMObj_cmToMod X).symm)
      map_comp := fun {X Y Z} g f => by
        obtain ⟨hg1, hg2, hg3⟩ := modUnderInvMap_fields g
        obtain ⟨hf1, hf2, hf3⟩ := modUnderInvMap_fields f
        obtain ⟨hc1, hc2, hc3⟩ := modUnderInvMap_fields ((algCatOn cmOperad C).comp g f)
        apply Subtype.ext; apply modOperadHom_ext
        · exact hc1.trans ((congrArg (fun x => finStarComp x _) hg1.symm).trans (congrArg (finStarComp (modUnderInvMap g).1.over) hf1.symm))
        · dsimp only [modUnderCatDef, modCatDef, algCMToModHom]; rw [hc2, hg2, hf2]; apply Subtype.ext; apply algOperadHom_ext rfl; intro ⟨⟩; rfl
        · apply eq_of_heq; refine hc3.trans ?_
          have hcomp_heq : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Fin 1 → C.Color}
              (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
              (v₁ : C.Hom 1 1 Y₁ Z₁) (v₂ : C.Hom 1 1 Y₂ Z₂)
              (u₁ : C.Hom 1 1 X₁ Y₁) (u₂ : C.Hom 1 1 X₂ Y₂),
              HEq v₁ v₂ → HEq u₁ u₂ → HEq (C.comp v₁ u₁) (C.comp v₂ u₂) := by
            intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX hY hZ v₁ v₂ u₁ u₂ hv hu
            subst hX; subst hY; subst hZ; rw [eq_of_heq hv, eq_of_heq hu]
          exact hcomp_heq
            (funext fun _ => congrArg (fun F => F.obj true) (modToCMObj_cmToMod X).symm)
            (funext fun _ => congrArg (fun F => F.obj true) (modToCMObj_cmToMod Y).symm)
            (funext fun _ => congrArg (fun F => F.obj true) (modToCMObj_cmToMod Z).symm)
            (g.1.app true) (modUnderInvMap g).1.hom (f.1.app true) (modUnderInvMap f).1.hom hg3.symm hf3.symm }
  left_inv := by
    apply functor_ext
    · funext ⟨A, M⟩
      dsimp only [Functor.comp, Functor.id]
      have hA : (modToCMObj A M).comp commToCM = A := modToCMObj_comp_commToCM A M
      have hgen : ∀ (A₁ A₂ : CAlgObj C) (hA' : A₁ = A₂) (M₁ : ModOver C A₁) (M₂ : ModOver C A₂),
          hA' ▸ M₁ = M₂ → (⟨A₁, M₁⟩ : ModUnderlyingObj C) = ⟨A₂, M₂⟩ := by
        intro A₁ A₂ hA' M₁ M₂ hM; subst hA'; subst hM; rfl
      exact hgen _ A hA (cmToMod (modToCMObj A M)) M (cmToMod_modToCMObj A M)
    · intro ⟨A, M⟩ ⟨B, N⟩ ⟨φ, hφ⟩
      obtain ⟨h1, h2, h3⟩ := modUnderInvMap_fields (⟨modHomToAlgCM φ, hφ⟩ : (algCatOn cmOperad C).toCat.Hom (modToCMObj A M) (modToCMObj B N))
      have hA : (modToCMObj A M).comp commToCM = A := modToCMObj_comp_commToCM A M
      have hB : (modToCMObj B N).comp commToCM = B := modToCMObj_comp_commToCM B N
      have hgen : ∀ (A₁ A₂ : CAlgObj C) (hA' : A₁ = A₂) (M₁ : ModOver C A₁) (M₂ : ModOver C A₂) (hM : hA' ▸ M₁ = M₂)
          (B₁ B₂ : CAlgObj C) (hB' : B₁ = B₂) (N₁ : ModOver C B₁) (N₂ : ModOver C B₂) (hN : hB' ▸ N₁ = N₂)
          (ψ : ModUnderlyingHom ⟨A₁, M₁⟩ ⟨B₁, N₁⟩) (φ' : ModUnderlyingHom ⟨A₂, M₂⟩ ⟨B₂, N₂⟩),
          ψ.1.over = φ'.1.over → HEq ψ.1.algHom φ'.1.algHom → HEq ψ.1.hom φ'.1.hom → HEq ψ φ' := by
        intro A₁ A₂ hA' M₁ M₂ hM B₁ B₂ hB' N₁ N₂ hN ψ φ' hov halg hhom
        subst hA'; subst hB'; dsimp only at hM hN; subst hM; subst hN
        exact heq_of_eq (Subtype.ext (modOperadHom_ext hov (eq_of_heq halg) (eq_of_heq hhom)))
      apply hgen _ A hA _ M (cmToMod_modToCMObj A M) _ B hB _ N (cmToMod_modToCMObj B N) _ _ h1
      · dsimp only [Functor.comp, Functor.id]; rw [h2]
        have hcalg : ∀ (A₁ A₂ : CAlgObj C) (hA' : A₁ = A₂) (B₁ B₂ : CAlgObj C) (hB' : B₁ = B₂)
            (u₁ : CAlgHom A₁ B₁) (u₂ : CAlgHom A₂ B₂),
            u₁.1.over = u₂.1.over → HEq (u₁.1.app ()) (u₂.1.app ()) → HEq u₁ u₂ := by
          intro A₁ A₂ hA' B₁ B₂ hB' u₁ u₂ hov happ; subst hA'; subst hB'
          exact heq_of_eq (Subtype.ext (algOperadHom_ext hov (fun ⟨⟩ => eq_of_heq happ)))
        apply hcalg _ A hA _ B hB _ _ (by dsimp only [forgetOpDef, modHomToAlgCM]; rw [hφ, φ.algHom.2])
        dsimp only [forgetOpDef, modHomToAlgCM]
        have happ : diagHomApp φ.over φ.algHom = φ.algHom.1.app () := by
          dsimp only [diagHomApp]
          apply C.segal_ext
          · erw [C.over_segal_mk, φ.algHom.1.over_app (), φ.algHom.2, hφ]
          · intro j; have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
            subst hj0; erw [C.inert_comp_segal_mk, C.inert_one, C.id_comp]
            have hid : finStarComp (inertProj 1 ⟨0, Nat.zero_lt_one⟩) φ.over = finStarId 1 := by
              rw [hφ]; funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl
            erw [hid, A.map_id, C.comp_id]
        exact heq_of_eq happ
      · exact h3
  right_inv := by
    apply functor_ext
    · funext X; exact modToCMObj_cmToMod X
    · intro X Y f
      obtain ⟨h1, h2, h3⟩ := modUnderInvMap_fields f
      have hgen : ∀ (X₁ X₂ Y₁ Y₂ : AlgCMObj C) (hX : X₁ = X₂) (hY : Y₁ = Y₂)
          (u₁ : (algCatOn cmOperad C).toCat.Hom X₁ Y₁) (u₂ : (algCatOn cmOperad C).toCat.Hom X₂ Y₂),
          u₁.1.over = u₂.1.over → (∀ b, HEq (u₁.1.app b) (u₂.1.app b)) → HEq u₁ u₂ := by
        intro X₁ X₂ Y₁ Y₂ hX hY u₁ u₂ hov happ; subst hX; subst hY
        exact heq_of_eq (Subtype.ext (algOperadHom_ext hov (fun b => eq_of_heq (happ b))))
      apply hgen _ X _ Y (modToCMObj_cmToMod X) (modToCMObj_cmToMod Y) _ f h1
      intro b; cases b with
      | false =>
        dsimp only [Functor.comp, Functor.id, modHomToAlgCM]; rw [h1, h2]
        have hfalse : diagHomApp f.1.over ⟨(forgetOpDef C).map f.1, f.2⟩ = f.1.app false := by
          dsimp only [diagHomApp, forgetOpDef]
          apply C.segal_ext
          · erw [C.over_segal_mk, f.1.over_app false]
          · intro j; have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
            subst hj0; erw [C.inert_comp_segal_mk, C.inert_one, C.id_comp]
            have hid : finStarComp (inertProj 1 ⟨0, Nat.zero_lt_one⟩) f.1.over = finStarId 1 := by
              rw [f.2]; funext ⟨z, hz⟩; have h0 := Nat.lt_one_iff.1 hz; subst h0; rfl
            erw [hid, (X.comp commToCM).map_id, C.comp_id]
        exact heq_of_eq hfalse
      | true => exact h3


/-! ### Section 6: Concrete F2-Multilinear Operad, Dual Numbers Obstruction, and `OMA.solution` -/

private theorem f2MultiHom_ext {m n : Nat} {X : Fin m → Nat} {Y : Fin n → Nat}
    {f g : F2MultiHom m n X Y} (ho : f.over = g.over) (he : f.eval = g.eval) : f = g := by
  cases f; cases g; cases ho; cases he; rfl

private theorem updateVec_self {m : Nat} {X : Fin m → Nat}
    (v : ∀ i : Fin m, Fin (X i) → Bool) (i : Fin m) (u : Fin (X i) → Bool) :
    updateVec v i u i = u := by
  dsimp only [updateVec]; rw [dif_pos rfl]

private theorem updateVec_ne {m : Nat} {X : Fin m → Nat}
    (v : ∀ i : Fin m, Fin (X i) → Bool) {i k : Fin m} (h : k ≠ i) (u : Fin (X i) → Bool) :
    updateVec v i u k = v k := by
  dsimp only [updateVec]; rw [dif_neg h]

private def f2Id {m : Nat} (X : Fin m → Nat) : F2MultiHom m m X X where
  over := finStarId m
  eval j v := v j
  depends_only j _ _ h := h j rfl
  map_zero_slot j i hi v r := by
    have hij : i = j := Option.some.inj hi
    subst hij; rw [updateVec_self]
  map_add_slot j i hi v u₁ u₂ r := by
    have hij : i = j := Option.some.inj hi
    subst hij; rw [updateVec_self, updateVec_self, updateVec_self]

private def f2Comp {k m n : Nat} {X : Fin k → Nat} {Y : Fin m → Nat} {Z : Fin n → Nat}
    (g : F2MultiHom m n Y Z) (f : F2MultiHom k m X Y) : F2MultiHom k n X Z where
  over := finStarComp g.over f.over
  eval j v := g.eval j (fun i => f.eval i v)
  depends_only j v w h := by
    apply g.depends_only j; intro i hgi
    apply f.depends_only i; intro t hft
    exact h t (by dsimp only [finStarComp]; rw [hft]; exact hgi)
  map_zero_slot j t ht v r := by
    dsimp only [finStarComp] at ht
    cases hft : f.over t with
    | none => rw [hft] at ht; cases ht
    | some i₀ =>
      rw [hft] at ht
      have hvec : (fun i => f.eval i (updateVec v t (fun _ => false))) =
          updateVec (fun i => f.eval i v) i₀ (fun _ => false) := by
        funext i
        cases Decidable.em (i = i₀) with
        | inl h =>
          subst h; rw [updateVec_self]; funext s; exact f.map_zero_slot i t hft v s
        | inr h =>
          rw [updateVec_ne _ h]
          apply f.depends_only i; intro t' hft'
          have hne : t' ≠ t := fun heq => h (Option.some.inj (hft'.symm.trans (heq ▸ hft)))
          exact updateVec_ne v hne _
      rw [hvec]; exact g.map_zero_slot j i₀ ht (fun i => f.eval i v) r
  map_add_slot j t ht v u₁ u₂ r := by
    dsimp only [finStarComp] at ht
    cases hft : f.over t with
    | none => rw [hft] at ht; cases ht
    | some i₀ =>
      rw [hft] at ht
      have h1 : (fun i => f.eval i (updateVec v t (fun s => xor (u₁ s) (u₂ s)))) =
          updateVec (fun i => f.eval i v) i₀
            (fun s => xor (f.eval i₀ (updateVec v t u₁) s) (f.eval i₀ (updateVec v t u₂) s)) := by
        funext i
        cases Decidable.em (i = i₀) with
        | inl h =>
          subst h; rw [updateVec_self]; funext s; exact f.map_add_slot i t hft v u₁ u₂ s
        | inr h =>
          rw [updateVec_ne _ h]
          apply f.depends_only i; intro t' hft'
          have hne : t' ≠ t := fun heq => h (Option.some.inj (hft'.symm.trans (heq ▸ hft)))
          exact updateVec_ne v hne _
      have h2 : (fun i => f.eval i (updateVec v t u₁)) =
          updateVec (fun i => f.eval i v) i₀ (f.eval i₀ (updateVec v t u₁)) := by
        funext i
        cases Decidable.em (i = i₀) with
        | inl h => subst h; rw [updateVec_self]
        | inr h =>
          rw [updateVec_ne _ h]
          apply f.depends_only i; intro t' hft'
          have hne : t' ≠ t := fun heq => h (Option.some.inj (hft'.symm.trans (heq ▸ hft)))
          exact updateVec_ne v hne _
      have h3 : (fun i => f.eval i (updateVec v t u₂)) =
          updateVec (fun i => f.eval i v) i₀ (f.eval i₀ (updateVec v t u₂)) := by
        funext i
        cases Decidable.em (i = i₀) with
        | inl h => subst h; rw [updateVec_self]
        | inr h =>
          rw [updateVec_ne _ h]
          apply f.depends_only i; intro t' hft'
          have hne : t' ≠ t := fun heq => h (Option.some.inj (hft'.symm.trans (heq ▸ hft)))
          exact updateVec_ne v hne _
      rw [h1, h2, h3]; exact g.map_add_slot j i₀ ht (fun i => f.eval i v) _ _ r

private def f2Inert {m : Nat} (X : Fin m → Nat) (j : Fin m) :
    F2MultiHom m 1 X (fun _ => X j) where
  over := inertProj m j
  eval _ v := v j
  depends_only j' _ _ h := by
    have h0 : j' = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j'.isLt)
    subst h0; exact h j (by dsimp only [inertProj]; rw [if_pos rfl])
  map_zero_slot _ i hi v r := by
    dsimp only [inertProj] at hi
    cases Decidable.em (i = j) with
    | inl h => subst h; rw [updateVec_self]
    | inr h => rw [if_neg h] at hi; cases hi
  map_add_slot _ i hi v u₁ u₂ r := by
    dsimp only [inertProj] at hi
    cases Decidable.em (i = j) with
    | inl h => subst h; rw [updateVec_self, updateVec_self, updateVec_self]
    | inr h => rw [if_neg h] at hi; cases hi

private def f2SegalMk {m n : Nat} (α : FinStarHom m n) (X : Fin m → Nat) (Y : Fin n → Nat)
    (gs : ∀ j : Fin n, F2MultiHom m 1 X (fun _ => Y j))
    (hgs : ∀ j : Fin n, (gs j).over = finStarComp (inertProj n j) α) :
    F2MultiHom m n X Y where
  over := α
  eval j v := (gs j).eval ⟨0, Nat.zero_lt_one⟩ v
  depends_only j v w h := by
    apply (gs j).depends_only ⟨0, Nat.zero_lt_one⟩; intro i hi
    rw [hgs j] at hi; dsimp only [finStarComp, inertProj] at hi
    cases hα : α i with
    | none => rw [hα] at hi; cases hi
    | some j' =>
      rw [hα] at hi; dsimp only at hi
      cases Decidable.em (j' = j) with
      | inl heq => subst heq; exact h i hα
      | inr heq => rw [if_neg heq] at hi; cases hi
  map_zero_slot j i hi v r :=
    (gs j).map_zero_slot ⟨0, Nat.zero_lt_one⟩ i
      (by rw [hgs j]; dsimp only [finStarComp, inertProj]; rw [hi]; dsimp only; rw [if_pos rfl]) v r
  map_add_slot j i hi v u₁ u₂ r :=
    (gs j).map_add_slot ⟨0, Nat.zero_lt_one⟩ i
      (by rw [hgs j]; dsimp only [finStarComp, inertProj]; rw [hi]; dsimp only; rw [if_pos rfl]) v u₁ u₂ r

private def f2OpDef : Operad1On Nat F2MultiHom where
  over f := f.over
  id X := f2Id X
  comp g f := f2Comp g f
  id_comp f := f2MultiHom_ext (finStarCat.id_comp f.over) rfl
  comp_id f := f2MultiHom_ext (finStarCat.comp_id f.over) rfl
  comp_assoc h g f := f2MultiHom_ext (finStarCat.comp_assoc h.over g.over f.over) rfl
  over_id _ := rfl
  over_comp _ _ := rfl
  inert X j := f2Inert X j
  over_inert _ _ := rfl
  inert_one _ := f2MultiHom_ext
    (by funext ⟨i, hi⟩; have h0 := Nat.lt_one_iff.1 hi; subst h0; rfl)
    (by funext ⟨j, hj⟩ v; have h0 := Nat.lt_one_iff.1 hj; subst h0; rfl)
  segal_mk α X Y gs hgs := f2SegalMk α X Y gs hgs
  over_segal_mk _ _ _ _ _ := rfl
  inert_comp_segal_mk _ _ _ gs hgs j := by
    apply f2MultiHom_ext
    · exact (hgs j).symm
    · funext ⟨r, hr⟩ v; have h0 := Nat.lt_one_iff.1 hr; subst h0; rfl
  segal_ext ho hcomp := by
    apply f2MultiHom_ext ho
    funext j v
    exact congrArg (fun u => u.eval ⟨0, Nat.zero_lt_one⟩ v) (hcomp j)
  comp_active_ext g f₁ f₂ hact := by
    apply f2MultiHom_ext
    · funext t; dsimp only [f2Comp, finStarComp]
      cases h1 : f₁.over t with
      | none =>
        cases h2 : f₂.over t with
        | none => rfl
        | some i₂ =>
          cases hg : g.over i₂ with
          | none => exact hg.symm
          | some j =>
            have hne : g.over i₂ ≠ none := by rw [hg]; intro h; cases h
            have h := congrArg (fun u => u.over t) (hact i₂ hne)
            dsimp only [f2Comp, f2Inert, finStarComp, inertProj] at h
            rw [h1, h2] at h; dsimp only at h; rw [if_pos rfl] at h; cases h
      | some i₁ =>
        cases hg1 : g.over i₁ with
        | none =>
          cases h2 : f₂.over t with
          | none => exact hg1
          | some i₂ =>
            cases hg2 : g.over i₂ with
            | none => exact hg1.trans hg2.symm
            | some j =>
              have hne : g.over i₂ ≠ none := by rw [hg2]; intro h; cases h
              have h := congrArg (fun u => u.over t) (hact i₂ hne)
              dsimp only [f2Comp, f2Inert, finStarComp, inertProj] at h
              rw [h1, h2] at h; dsimp only at h; rw [if_pos rfl] at h
              cases Decidable.em (i₁ = i₂) with
              | inl heq => subst heq; rw [hg1] at hg2
              | inr heq => rw [if_neg heq] at h; cases h
        | some j =>
          have hne : g.over i₁ ≠ none := by rw [hg1]; intro h; cases h
          have h := congrArg (fun u => u.over t) (hact i₁ hne)
          dsimp only [f2Comp, f2Inert, finStarComp, inertProj] at h
          rw [h1] at h; dsimp only at h; rw [if_pos rfl] at h
          cases h2 : f₂.over t with
          | none => rw [h2] at h; cases h
          | some i₂ =>
            rw [h2] at h; dsimp only at h
            cases Decidable.em (i₂ = i₁) with
            | inl heq => subst heq; rfl
            | inr heq => rw [if_neg heq] at h; cases h
    · funext j v; dsimp only [f2Comp]
      apply g.depends_only j; intro i hgi
      have hne : g.over i ≠ none := by rw [hgi]; intro h; cases h
      exact congrArg (fun u => u.eval ⟨0, Nat.zero_lt_one⟩ v) (hact i hne)

private def oneDual : Fin 2 → Bool := fun r => decide (r.val = 0)

private def mulDual (a b : Fin 2 → Bool) : Fin 2 → Bool := fun r =>
  if r.val = 0 then and (a ⟨0, by omega⟩) (b ⟨0, by omega⟩)
  else xor (and (a ⟨0, by omega⟩) (b ⟨1, by omega⟩)) (and (a ⟨1, by omega⟩) (b ⟨0, by omega⟩))

private theorem mulDual_one_left (a : Fin 2 → Bool) : mulDual oneDual a = a := by
  funext ⟨r, hr⟩; cases r with
  | zero => dsimp only [mulDual, oneDual]; cases a ⟨0, by omega⟩ <;> rfl
  | succ r' =>
    cases r' with
    | zero => dsimp only [mulDual, oneDual]; cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;> rfl
    | succ _ => omega

private theorem mulDual_comm (a b : Fin 2 → Bool) : mulDual a b = mulDual b a := by
  funext ⟨r, hr⟩; cases r with
  | zero => dsimp only [mulDual]; cases a ⟨0, by omega⟩ <;> cases b ⟨0, by omega⟩ <;> rfl
  | succ r' =>
    cases r' with
    | zero =>
      dsimp only [mulDual]
      cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;> cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> rfl
    | succ _ => omega

private theorem mulDual_assoc (a b c : Fin 2 → Bool) :
    mulDual (mulDual a b) c = mulDual a (mulDual b c) := by
  funext ⟨r, hr⟩; cases r with
  | zero =>
    dsimp only [mulDual]
    cases a ⟨0, by omega⟩ <;> cases b ⟨0, by omega⟩ <;> cases c ⟨0, by omega⟩ <;> rfl
  | succ r' =>
    cases r' with
    | zero =>
      dsimp only [mulDual]
      cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;>
        cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;>
        cases c ⟨0, by omega⟩ <;> cases c ⟨1, by omega⟩ <;> rfl
    | succ _ => omega

private theorem mulDual_zero_left (b : Fin 2 → Bool) : mulDual (fun _ => false) b = fun _ => false := by
  funext ⟨r, hr⟩; cases r with
  | zero => rfl
  | succ r' => cases r' with | zero => rfl | succ _ => omega

private theorem mulDual_add_left (a₁ a₂ b : Fin 2 → Bool) :
    mulDual (fun t => xor (a₁ t) (a₂ t)) b = fun r => xor (mulDual a₁ b r) (mulDual a₂ b r) := by
  funext ⟨r, hr⟩; cases r with
  | zero =>
    dsimp only [mulDual]
    cases a₁ ⟨0, by omega⟩ <;> cases a₂ ⟨0, by omega⟩ <;> cases b ⟨0, by omega⟩ <;> rfl
  | succ r' =>
    cases r' with
    | zero =>
      dsimp only [mulDual]
      cases a₁ ⟨0, by omega⟩ <;> cases a₁ ⟨1, by omega⟩ <;>
        cases a₂ ⟨0, by omega⟩ <;> cases a₂ ⟨1, by omega⟩ <;>
        cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> rfl
    | succ _ => omega

private def mulDualList {m : Nat} (L : List (Fin m)) (v : Fin m → Fin 2 → Bool) : Fin 2 → Bool :=
  L.foldr (fun i acc => mulDual (v i) acc) oneDual

private theorem mulDualList_cons {m : Nat} (x : Fin m) (xs : List (Fin m)) (v : Fin m → Fin 2 → Bool) :
    mulDualList (x :: xs) v = mulDual (v x) (mulDualList xs v) := rfl

private theorem mulDualList_append {m : Nat} (L₁ L₂ : List (Fin m)) (v : Fin m → Fin 2 → Bool) :
    mulDualList (L₁ ++ L₂) v = mulDual (mulDualList L₁ v) (mulDualList L₂ v) := by
  induction L₁ with
  | nil => exact (mulDual_one_left _).symm
  | cons x xs ih =>
    rw [List.cons_append, mulDualList_cons, mulDualList_cons, ih, mulDual_assoc]

private theorem mulDualList_perm {m : Nat} (L₁ L₂ : List (Fin m)) (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (heq : ∀ i, i ∈ L₁ ↔ i ∈ L₂) (v : Fin m → Fin 2 → Bool) :
    mulDualList L₁ v = mulDualList L₂ v := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((heq y).2 List.mem_cons_self))
  | cons x xs ih =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.1 h1).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.1 h1).2
    have hx_L2 : x ∈ L₂ := (heq x).1 List.mem_cons_self
    obtain ⟨L₂a, L₂b, hsplit⟩ := List.append_of_mem hx_L2
    subst hsplit
    have hnd_ab : (L₂a ++ L₂b).Nodup := by
      have h := h2; rw [List.nodup_append] at h
      obtain ⟨ha, hxb, hdisj⟩ := h
      rw [List.nodup_cons] at hxb
      rw [List.nodup_append]
      exact ⟨ha, hxb.2, fun a ha' b hb' => hdisj a ha' b (List.mem_cons_of_mem x hb')⟩
    have hx_not_ab : x ∉ L₂a ++ L₂b := by
      have h := h2; rw [List.nodup_append] at h
      obtain ⟨_, hxb, hdisj⟩ := h
      rw [List.nodup_cons] at hxb
      intro hm; rcases List.mem_append.1 hm with ha | hb
      · exact hdisj x ha x List.mem_cons_self rfl
      · exact hxb.1 hb
    have hmem : ∀ i, i ∈ xs ↔ i ∈ L₂a ++ L₂b := by
      intro i; constructor
      · intro hi
        have hne : i ≠ x := fun h => hx_not_xs (h ▸ hi)
        have h2m := (heq i).1 (List.mem_cons_of_mem x hi)
        rcases List.mem_append.1 h2m with ha | hxb
        · exact List.mem_append.2 (Or.inl ha)
        · rcases List.mem_cons.1 hxb with hix | hb
          · exact False.elim (hne hix)
          · exact List.mem_append.2 (Or.inr hb)
      · intro hi
        have hne : i ≠ x := fun h => hx_not_ab (h ▸ hi)
        have h2m : i ∈ L₂a ++ x :: L₂b := by
          rcases List.mem_append.1 hi with ha | hb
          · exact List.mem_append.2 (Or.inl ha)
          · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem x hb))
        rcases List.mem_cons.1 ((heq i).2 h2m) with hix | hxs
        · exact False.elim (hne hix)
        · exact hxs
    rw [mulDualList_cons, ih (L₂a ++ L₂b) hxs_nd hnd_ab hmem, mulDualList_append, mulDualList_append, mulDualList_cons]
    rw [← mulDual_assoc, mulDual_comm (v x) (mulDualList L₂a v), mulDual_assoc]

private theorem mulDualList_depends_only {m : Nat} (L : List (Fin m))
    (v w : Fin m → Fin 2 → Bool) (h : ∀ i, i ∈ L → v i = w i) :
    mulDualList L v = mulDualList L w := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [mulDualList_cons, mulDualList_cons, h x List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem x hi))]

private theorem mulDualList_zero_mem {m : Nat} (L : List (Fin m)) (hnd : L.Nodup)
    (i : Fin m) (hi : i ∈ L) (v : Fin m → Fin 2 → Bool) :
    mulDualList L (updateVec v i (fun _ => false)) = fun _ => false := by
  induction L with
  | nil => cases hi
  | cons x xs ih =>
    rw [mulDualList_cons]
    rcases List.mem_cons.1 hi with rfl | hxs
    · rw [updateVec_self, mulDual_zero_left]
    · rw [ih (List.nodup_cons.1 hnd).2 hxs, mulDual_comm, mulDual_zero_left]

private theorem mulDualList_add_mem {m : Nat} (L : List (Fin m)) (hnd : L.Nodup)
    (i : Fin m) (hi : i ∈ L) (v : Fin m → Fin 2 → Bool) (u₁ u₂ : Fin 2 → Bool) :
    mulDualList L (updateVec v i (fun t => xor (u₁ t) (u₂ t))) =
      fun r => xor (mulDualList L (updateVec v i u₁) r) (mulDualList L (updateVec v i u₂) r) := by
  induction L with
  | nil => cases hi
  | cons x xs ih =>
    rw [mulDualList_cons]
    have hx_not_xs : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.1 hnd).2
    rcases List.mem_cons.1 hi with rfl | hxs
    · have h1 : mulDualList xs (updateVec v i (fun t => xor (u₁ t) (u₂ t))) = mulDualList xs v :=
        mulDualList_depends_only xs _ _ (fun k hk => updateVec_ne v (fun h => hx_not_xs (by subst h; exact hk)) _)
      have h2 : mulDualList xs (updateVec v i u₁) = mulDualList xs v :=
        mulDualList_depends_only xs _ _ (fun k hk => updateVec_ne v (fun h => hx_not_xs (by subst h; exact hk)) _)
      have h3 : mulDualList xs (updateVec v i u₂) = mulDualList xs v :=
        mulDualList_depends_only xs _ _ (fun k hk => updateVec_ne v (fun h => hx_not_xs (by subst h; exact hk)) _)
      rw [updateVec_self, h1, mulDual_add_left]
      funext r; rw [mulDualList_cons, mulDualList_cons, updateVec_self, updateVec_self, h2, h3]
    · have hne : x ≠ i := fun h => hx_not_xs (h ▸ hxs)
      rw [updateVec_ne v hne, ih hxs_nd hxs, mulDual_comm (v x), mulDual_add_left]
      funext r; rw [mulDualList_cons, mulDualList_cons, updateVec_ne v hne, updateVec_ne v hne,
        mulDual_comm _ (v x), mulDual_comm _ (v x)]

private theorem mulDualList_flatMap_eq {k m : Nat} (L : List (Fin m)) (hL : L.Nodup)
    (f : FinStarHom k m) (v : Fin k → Fin 2 → Bool) :
    mulDualList L (fun i => mulDualList (activeList k (fun t => decide (f t = some i))) v) =
      mulDualList (L.flatMap (fun i => activeList k (fun t => decide (f t = some i)))) v := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [mulDualList_cons, List.flatMap_cons, ih (List.nodup_cons.1 hL).2, mulDualList_append]

private theorem nodup_flatMap_fibers {k m : Nat} (L : List (Fin m)) (hL : L.Nodup)
    (f : FinStarHom k m) :
    (L.flatMap (fun i => activeList k (fun t => decide (f t = some i)))).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨activeList_nodup _ _, ih (List.nodup_cons.1 hL).2, ?_⟩
    intro t₁ ht₁ t₂ ht₂ heq
    subst heq
    have hf1 := of_decide_eq_true ((mem_activeList t₁).1 ht₁)
    obtain ⟨y, hyxs, ht2⟩ := List.mem_flatMap.1 ht₂
    have hf2 := of_decide_eq_true ((mem_activeList t₁).1 ht2)
    have hxy : x = y := Option.some.inj (hf1.symm.trans hf2)
    exact (List.nodup_cons.1 hL).1 (hxy ▸ hyxs)

private def dualNumAlg : CAlgObj f2OpDef.toOperad1 where
  obj _ := 2
  map {m n _ _} u :=
    { over := u
      eval := fun j v => mulDualList (activeList m (fun i => decide (u i = some j))) v
      depends_only := fun j v w h =>
        mulDualList_depends_only _ v w (fun i hi => h i (of_decide_eq_true ((mem_activeList i).1 hi)))
      map_zero_slot := fun j i hi v r =>
        congrFun (mulDualList_zero_mem _ (activeList_nodup _ _) i
          ((mem_activeList i).2 (decide_eq_true hi)) v) r
      map_add_slot := fun j i hi v u₁ u₂ r =>
        congrFun (mulDualList_add_mem _ (activeList_nodup _ _) i
          ((mem_activeList i).2 (decide_eq_true hi)) v u₁ u₂) r }
  over_map _ := rfl
  map_id _ := by
    dsimp only [f2OpDef, Operad1On.toOperad1]
    apply f2MultiHom_ext
    · rfl
    · funext j v; dsimp only [f2Id]
      have hperm := mulDualList_perm (activeList _ (fun i => decide (finStarId _ i = some j))) [j]
        (activeList_nodup _ _) (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
        (fun i => by
          rw [mem_activeList, decide_eq_true_eq, List.mem_singleton]
          dsimp only [finStarId]; exact ⟨Option.some.inj, congrArg some⟩) v
      rw [hperm]; rw [mulDualList_cons]; dsimp only [mulDualList, List.foldr_nil]
      rw [mulDual_comm, mulDual_one_left]
  map_comp {k m n _ _ _} g f := by
    dsimp only [f2OpDef, Operad1On.toOperad1]
    apply f2MultiHom_ext
    · rfl
    · funext j v; dsimp only [f2Comp]
      let L := activeList m (fun i => decide (g i = some j))
      rw [mulDualList_flatMap_eq L (activeList_nodup _ _) f v]
      apply mulDualList_perm _ _ (activeList_nodup _ _) (nodup_flatMap_fibers L (activeList_nodup _ _) f)
      intro t
      rw [mem_activeList, decide_eq_true_eq, List.mem_flatMap]
      dsimp only [finStarComp]
      constructor
      · intro h
        cases hft : f t with
        | none => rw [hft] at h; cases h
        | some i =>
          rw [hft] at h
          exact ⟨i, (mem_activeList i).2 (decide_eq_true h), (mem_activeList t).2 (decide_eq_true hft)⟩
      · rintro ⟨i, hiL, hti⟩
        have hgi := of_decide_eq_true ((mem_activeList i).1 hiL)
        have hft := of_decide_eq_true ((mem_activeList t).1 hti)
        rw [hft]; exact hgi
  map_inert {m _} j := by
    dsimp only [f2OpDef, Operad1On.toOperad1]
    apply f2MultiHom_ext
    · rfl
    · funext j' v; dsimp only [f2Inert]
      have h0 : j' = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j'.isLt)
      subst h0
      have hperm := mulDualList_perm (activeList m (fun i => decide (inertProj m j i = some ⟨0, Nat.zero_lt_one⟩))) [j]
        (activeList_nodup _ _) (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
        (fun i => by
          rw [mem_activeList, decide_eq_true_eq, List.mem_singleton]
          dsimp only [inertProj]
          cases Decidable.em (i = j) with
          | inl h => rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
          | inr h => rw [if_neg h]; exact ⟨fun hc => (by cases hc), fun hc => False.elim (h hc)⟩) v
      rw [hperm, mulDualList_cons]; dsimp only [mulDualList, List.foldr_nil]
      rw [mulDual_comm, mulDual_one_left]

private def dualNumMod : ModOver f2OpDef.toOperad1 dualNumAlg where
  obj := 2
  act := operadCast (C := f2OpDef.toOperad1)
    (by funext ⟨b, hb⟩; match b, hb with | 0, _ => rfl | 1, _ => rfl) rfl
    (dualNumAlg.map (X := fun _ => ()) (Y := fun _ => ()) act2)
  over_act := operadCast_over _ _ _
  unit_act := by
    have hpair : (fun _ : Fin 2 => (2 : Nat)) = pair2 (dualNumAlg.obj ()) 2 := by
      funext ⟨b, hb⟩; match b, hb with | 0, _ => rfl | 1, _ => rfl
    have hgen : ∀ (X : Fin 2 → Nat) (hX : (fun _ : Fin 2 => (2 : Nat)) = X)
        (g : F2MultiHom 2 1 (fun _ => 2) (fun _ => 2))
        (f : F2MultiHom 1 2 (fun _ => 2) X),
        f2OpDef.comp (operadCast (C := f2OpDef.toOperad1) hX rfl g) f =
          f2OpDef.comp g (operadCast (C := f2OpDef.toOperad1) rfl hX.symm f) := by
      intro X hX g f; subst hX; rw [operadCast_rfl, operadCast_rfl]
    dsimp only; erw [hgen _ hpair]
    apply f2MultiHom_ext
    · have hover_cast : ∀ (Y₁ Y₂ : Fin 2 → Nat) (hY : Y₁ = Y₂) (f : F2MultiHom 1 2 (fun _ => 2) Y₁),
          (operadCast (C := f2OpDef.toOperad1) rfl hY f).over = f.over := by
        intro Y₁ Y₂ hY f; subst hY; rw [operadCast_rfl]
      dsimp only [f2OpDef, Operad1On.toOperad1, f2Comp, f2Id]
      erw [hover_cast _ _ _]
      funext ⟨i, hi⟩; have h0 := Nat.lt_one_iff.1 hi; subst h0; rfl
    · funext ⟨j, hj⟩ v
      have h0 := Nat.lt_one_iff.1 hj; subst h0
      have hcast_ev : ∀ (Y : Fin 2 → Nat) (hY : Y = fun _ => 2) (f : F2MultiHom 1 2 (fun _ => 2) Y)
          (b : Fin 2), (operadCast (C := f2OpDef.toOperad1) rfl hY f).eval b v =
            (by rw [hY] : Fin (Y b) = Fin 2) ▸ f.eval b v := by
        intro Y hY f b; subst hY; rw [operadCast_rfl]
      dsimp only [f2OpDef, Operad1On.toOperad1, f2Comp, dualNumAlg]
      have ha2 : activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)) = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
      rw [ha2, mulDualList_cons, mulDualList_cons]
      dsimp only [mulDualList, List.foldr_nil]
      erw [hcast_ev _ _, hcast_ev _ _]
      dsimp only [f2SegalMk, f2Id, dualNumAlg]
      have ha0 : activeList 0 (fun i => decide ((Fin.elim0 : FinStarHom 0 1) i = some ⟨0, Nat.zero_lt_one⟩)) = [] := rfl
      rw [ha0]; dsimp only [mulDualList, List.foldr_nil]
      rw [mulDual_one_left, mulDual_comm, mulDual_one_left]
  assoc_act := by
    have hpair : (fun _ : Fin 2 => (2 : Nat)) = pair2 (dualNumAlg.obj ()) 2 := by
      funext ⟨b, hb⟩; match b, hb with | 0, _ => rfl | 1, _ => rfl
    have hgen : ∀ (X : Fin 2 → Nat) (hX : (fun _ : Fin 2 => (2 : Nat)) = X)
        (g : F2MultiHom 2 1 (fun _ => 2) (fun _ => 2))
        (f : F2MultiHom 3 2 (triple3 (dualNumAlg.obj ()) 2) X),
        f2OpDef.comp (operadCast (C := f2OpDef.toOperad1) hX rfl g) f =
          f2OpDef.comp g (operadCast (C := f2OpDef.toOperad1) rfl hX.symm f) := by
      intro X hX g f; subst hX; rw [operadCast_rfl, operadCast_rfl]
    dsimp only; erw [hgen _ hpair, hgen _ hpair]
    apply f2MultiHom_ext
    · have hover_cast : ∀ (Y₁ Y₂ : Fin 2 → Nat) (hY : Y₁ = Y₂) (f : F2MultiHom 3 2 (triple3 (dualNumAlg.obj ()) 2) Y₁),
          (operadCast (C := f2OpDef.toOperad1) rfl hY f).over = f.over := by
        intro Y₁ Y₂ hY f; subst hY; rw [operadCast_rfl]
      dsimp only [f2OpDef, Operad1On.toOperad1, f2Comp]
      erw [hover_cast _ _ _, hover_cast _ _ _]
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    · funext ⟨j, hj⟩ v
      have h0 := Nat.lt_one_iff.1 hj; subst h0
      have hcast_ev : ∀ (Y : Fin 2 → Nat) (hY : Y = fun _ => 2) (f : F2MultiHom 3 2 (triple3 (dualNumAlg.obj ()) 2) Y)
          (b : Fin 2), (operadCast (C := f2OpDef.toOperad1) rfl hY f).eval b v =
            (by rw [hY] : Fin (Y b) = Fin 2) ▸ f.eval b v := by
        intro Y hY f b; subst hY; rw [operadCast_rfl]
      have hcast_ev_dom : ∀ (X : Fin 2 → Nat) (hX : (fun _ : Fin 2 => (2 : Nat)) = X)
          (g : F2MultiHom 2 1 (fun _ => 2) (fun _ => 2)) (w : ∀ b : Fin 2, Fin (X b) → Bool),
          (operadCast (C := f2OpDef.toOperad1) hX rfl g).eval ⟨0, Nat.zero_lt_one⟩ w =
            g.eval ⟨0, Nat.zero_lt_one⟩ (fun b => (by rw [← hX] : Fin (X b) = Fin 2) ▸ w b) := by
        intro X hX g w; subst hX; rw [operadCast_rfl]
      dsimp only [f2OpDef, Operad1On.toOperad1, f2Comp, dualNumAlg]
      have ha2 : activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)) = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
      rw [ha2, mulDualList_cons, mulDualList_cons, mulDualList_cons, mulDualList_cons]
      dsimp only [mulDualList, List.foldr_nil]
      erw [hcast_ev _ _, hcast_ev _ _, hcast_ev _ _, hcast_ev _ _]
      dsimp only [f2SegalMk, f2Inert, f2Comp, dualNumAlg]
      erw [hcast_ev_dom _ _]
      dsimp only [dualNumAlg]
      rw [ha2]
      dsimp only [mulDualList, List.foldr_cons, List.foldr_nil, f2SegalMk, f2Inert]
      erw [mulDual_comm _ oneDual, mulDual_one_left]
      erw [mulDual_comm _ oneDual, mulDual_one_left]
      erw [mulDual_comm _ oneDual, mulDual_one_left]
      exact mulDual_assoc (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩)

private def dualNumSepHom : F2MultiHom 2 1 (fun _ => 2) (fun _ => 2) where
  over := act2
  eval := dualNumSepEval
  depends_only j' v w h := by
    have h0 : j' = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 j'.isLt)
    subst h0; funext ⟨r, hr⟩; dsimp only [dualNumSepEval]
    rw [h ⟨0, by omega⟩ rfl, h ⟨1, by omega⟩ rfl]
  map_zero_slot _ i _ v r := by
    dsimp only [dualNumSepEval]
    cases Decidable.em (r.val = 0) with
    | inl h0 =>
      rw [if_pos h0]
      match i with
      | ⟨0, _⟩ => rw [updateVec_self]; rfl
      | ⟨1, _⟩ => rw [updateVec_self]; cases (updateVec v ⟨1, by omega⟩ (fun _ => false) ⟨0, by omega⟩ ⟨0, by omega⟩) <;> rfl
    | inr h0 => rw [if_neg h0]
  map_add_slot _ i _ v u₁ u₂ r := by
    dsimp only [dualNumSepEval]
    cases Decidable.em (r.val = 0) with
    | inl h0 =>
      rw [if_pos h0, if_pos h0, if_pos h0]
      match i with
      | ⟨0, _⟩ =>
        have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := fun h => Nat.succ_ne_zero 0 (congrArg Fin.val h)
        rw [updateVec_self, updateVec_self, updateVec_self, updateVec_ne v hne, updateVec_ne v hne, updateVec_ne v hne]
        cases u₁ ⟨0, by omega⟩ <;> cases u₂ ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ ⟨1, by omega⟩ <;> rfl
      | ⟨1, _⟩ =>
        have hne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
        rw [updateVec_self, updateVec_self, updateVec_self, updateVec_ne v hne, updateVec_ne v hne, updateVec_ne v hne]
        cases v ⟨0, by omega⟩ ⟨0, by omega⟩ <;> cases u₁ ⟨1, by omega⟩ <;> cases u₂ ⟨1, by omega⟩ <;> rfl
    | inr h0 => rw [if_neg h0, if_neg h0, if_neg h0]; rfl

private theorem dualNum_obstruction
    (φ : ModOperadHom (C := f2OpDef.toOperad1) (A := dualNumAlg) (B := dualNumAlg)
      (fun _ : Fin 2 => dualNumMod) (fun _ : Fin 1 => dualNumMod))
    (hφover : φ.over = act2)
    (hφalg : φ.algHom.1.app () = f2OpDef.id (fun _ : Fin 1 => dualNumAlg.obj ())) :
    φ.hom ≠ operadCast (C := f2OpDef.toOperad1)
      (funext fun _ => (rfl : (2 : Nat) = dualNumMod.obj))
      (funext fun _ => (rfl : (2 : Nat) = dualNumMod.obj)) dualNumSepHom := by
  intro hhom
  have hhom' : φ.hom = dualNumSepHom := by
    erw [operadCast_rfl] at hhom; exact hhom
  have hml := φ.multilin ⟨0, by omega⟩ ⟨0, by omega⟩ (by rw [hφover]; rfl)
  let vTest : ∀ k : Fin 3, Fin (prependAlg (C := f2OpDef.toOperad1) (fun _ : Fin 2 => dualNumMod) k) → Bool :=
    fun k r => if k.val = 1 then decide (r.val = 0) else decide (r.val = 1)
  have heval := congrArg (fun h => h.eval ⟨0, Nat.zero_lt_one⟩ vTest ⟨1, (by decide : 1 < dualNumMod.obj)⟩) hml
  have hRHS_val : ∀ (w : ∀ k : Fin 2, Fin (pair2 (dualNumAlg.obj ()) dualNumMod.obj k) → Bool),
      dualNumMod.act.eval ⟨0, Nat.zero_lt_one⟩ w ⟨1, (by decide : 1 < dualNumMod.obj)⟩ =
        xor (and (w ⟨0, by omega⟩ ⟨0, (by decide : 0 < dualNumAlg.obj ())⟩) (w ⟨1, by omega⟩ ⟨1, (by decide : 1 < dualNumMod.obj)⟩))
            (and (w ⟨0, by omega⟩ ⟨1, (by decide : 1 < dualNumAlg.obj ())⟩) (w ⟨1, by omega⟩ ⟨0, (by decide : 0 < dualNumMod.obj)⟩)) := by
    intro w
    have hce : ∀ (Y : Fin 2 → Nat) (hY : (fun _ : Fin 2 => (2 : Nat)) = Y)
        (g : F2MultiHom 2 1 (fun _ => 2) (fun _ => 2)) (w : ∀ k : Fin 2, Fin (Y k) → Bool),
        (operadCast (C := f2OpDef.toOperad1) hY rfl g).eval ⟨0, Nat.zero_lt_one⟩ w ⟨1, by omega⟩ =
          g.eval ⟨0, Nat.zero_lt_one⟩ (fun k => (by rw [← hY] : Fin (Y k) = Fin 2) ▸ w k) ⟨1, by omega⟩ := by
      intro Y hY g w; subst hY; rw [operadCast_rfl]
    dsimp only [dualNumMod]
    erw [hce _ _]
    have ha2 : activeList 2 (fun i => decide (act2 i = some ⟨0, Nat.zero_lt_one⟩)) = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
    dsimp only [dualNumAlg]
    rw [ha2, mulDualList_cons, mulDualList_cons]
    dsimp only [mulDualList, List.foldr_nil]
    erw [mulDual_comm _ oneDual, mulDual_one_left]
    rfl
  dsimp only [f2OpDef, Operad1On.toOperad1, f2Comp, f2Inert, f2SegalMk, slotActHom] at heval
  rw [hhom'] at heval
  dsimp only [dualNumSepHom, dualNumSepEval] at heval
  erw [hRHS_val, hφalg] at heval
  cases heval

theorem OMA.solution : type_of% @OMA.S_mo_416149.main := by
  constructor
  · intro C
    refine ⟨algOperadOn commOperad C, algOperadOn cmOperad C,
      algCatOn commOperad C, algCatOn cmOperad C,
      modCatDef C, modUnderCatDef C,
      forgetOpDef C, diagFunDef C, modProjDef C, modToAlgCMDef C,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X; rfl
    · intro X; rfl
    · intro p; rfl
    · exact iso_isCatPullback (modPullbackIso C)
        (functor_ext rfl (fun _ => HEq.rfl))
        (functor_ext rfl (fun _ => HEq.rfl))
    · exact ⟨modPullbackIso C⟩
    · exact ⟨modUnderIso C⟩
  · refine ⟨f2OpDef, dualNumAlg, dualNumMod, rfl, rfl, dualNumSepHom, rfl, rfl, ?_⟩
    exact dualNum_obstruction
