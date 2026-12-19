import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 445397:
"Monoidal structure on simplical model category of chain complexes"
https://mathoverflow.net/questions/445397

Formalization of the monoidal enhancement of simplicial objects `sM = Fun(Δ^op, M)` over a
monoidal model category `M` (such as `Ch_•(k)`) making the adjunction `const ⊣ ev_0` a
strong monoidal (Quillen) equivalence, together with a concrete counterexample showing why
non-trivial ordinal-sum Day convolution fails to make `const` strong monoidal:
1. **Simplicial Adjunction `const ⊣ ev_0`**: For any index category `I` with a terminal
   object `zero` (modeled on `Δ`, where `[0]` is terminal so `Δ^op` has initial object `[0]`),
   the constant simplicial object functor `const : M → Fun(I^op, M)` is canonically left
   adjoint to evaluation at degree `0` (`ev_0 : Fun(I^op, M) → M`), with explicit equivalence
   `Equiv (SimpHom (constObj X) Y) (M.Hom X (ev0Obj Y))` and identity unit.
2. **Levelwise Monoidal Structure Makes `const ⊣ ev_0` Strong Monoidal**:
   Equipping `Fun(I^op, M)` with the levelwise tensor product `(Y ⊗_lw Z)_n = Y_n ⊗ Z_n`
   and unit `const(1)`:
   - Both `const` and `ev_0` strictly preserve tensor products and the monoidal unit;
   - The adjunction counit `ε_Y : const(ev_0 Y) → Y` is a **monoidal natural transformation**:
     `(ε_{Y ⊗ Z})_n = (ε_Y)_n ⊗ (ε_Z)_n` and `(ε_{1_lw})_n = id_{1}`.
3. **Weak Equivalence / Monoidal Model Compatibility**:
   When `M` has a class of weak equivalences closed under tensoring (modeling the monoidal
   model / pushout-product stability on cofibrant objects), `const` both preserves and
   reflects levelwise weak equivalences, `ev_0` preserves them, and the levelwise tensor
   product preserves levelwise weak equivalences.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - **Positive witness (`DeltaIndex` + `F2MonoidalCat`)**: Concrete non-trivial simplicial
     index category `DeltaIndex` (`0 ≠ 1`) and non-trivial monoidal category `F2MonoidalCat`
     (with `≥ 2` distinct endomorphisms of `unitObj`), realizing a non-degenerate strong
     monoidal adjunction `const ⊣ ev_0` with `≥ 2` distinct morphisms in `SimpHom (const 1) (const 1)`.
   - **Negative witness (`ordinalDayConv` vs `constBool`)**: For the ordinal-sum Day
     convolution on `Nat → Bool`, `ordinalDayUnit` (`true` at `0`, `false` at `n + 1`) is a
     strict two-sided monoidal unit (`ordinalDayConv ordinalDayUnit F = F` and
     `ordinalDayConv F ordinalDayUnit = F`), yet `constBool true ≠ ordinalDayUnit` — proving
     that `const` fails to preserve the monoidal unit under ordinal-sum Day convolution.
-/

namespace OMA.S_mo_445397

/-- An index category `I` with a terminal object `zero` (modeled on the simplex category `Δ`). -/
structure TerminalIndex where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ n, Hom n n
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  zero : Obj
  toZero : ∀ n, Hom n zero
  toZero_unique : ∀ {n} (f : Hom n zero), f = toZero n

/-- A strict monoidal category with a class of weak equivalences stable under tensoring
(modeling the cofibrant / monoidal model structure on `Ch_•(k)`). -/
structure MonoidalModelCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  unitObj : Obj
  IsWE : ∀ {X Y}, Hom X Y → Prop
  we_id : ∀ X, IsWE (id X)
  we_tensor : ∀ {X₁ Y₁ X₂ Y₂} {f₁ : Hom X₁ Y₁} {f₂ : Hom X₂ Y₂},
    IsWE f₁ → IsWE f₂ → IsWE (tensorHom f₁ f₂)

/-- Contravariant functor `I^op → M` (simplicial object in `M` when `I = Δ`). -/
structure SimpObj (I : TerminalIndex) (M : MonoidalModelCat) where
  obj : I.Obj → M.Obj
  map : ∀ {m n : I.Obj}, I.Hom m n → M.Hom (obj n) (obj m)
  map_id : ∀ n, map (I.id n) = M.id (obj n)
  map_comp : ∀ {a b c} (f : I.Hom a b) (g : I.Hom b c),
    map (I.comp f g) = M.comp (map g) (map f)

/-- Natural transformation between simplicial objects in `M`. -/
structure SimpHom {I : TerminalIndex} {M : MonoidalModelCat}
    (X Y : SimpObj I M) where
  app : ∀ n : I.Obj, M.Hom (X.obj n) (Y.obj n)
  naturality : ∀ {m n : I.Obj} (α : I.Hom m n),
    M.comp (X.map α) (app m) = M.comp (app n) (Y.map α)

/-- Constant simplicial object functor `const : M → Fun(I^op, M)` on objects. -/
def constObj (I : TerminalIndex) (M : MonoidalModelCat) (X : M.Obj) : SimpObj I M where
  obj _ := X
  map _ := M.id X
  map_id _ := rfl
  map_comp _ _ := (M.id_comp (M.id X)).symm

/-- Constant simplicial object functor `const` on morphisms. -/
def constHom (I : TerminalIndex) (M : MonoidalModelCat) {X Y : M.Obj}
    (f : M.Hom X Y) : SimpHom (constObj I M X) (constObj I M Y) where
  app _ := f
  naturality _ := (M.id_comp f).trans (M.comp_id f).symm

/-- Evaluation at degree `0` (`ev_0 : Fun(I^op, M) → M`) on objects. -/
def ev0Obj {I : TerminalIndex} {M : MonoidalModelCat} (Y : SimpObj I M) : M.Obj :=
  Y.obj I.zero

/-- Evaluation at degree `0` (`ev_0`) on morphisms. -/
def ev0Hom {I : TerminalIndex} {M : MonoidalModelCat} {X Y : SimpObj I M}
    (φ : SimpHom X Y) : M.Hom (ev0Obj X) (ev0Obj Y) :=
  φ.app I.zero

/-- Adjunction counit `ε_Y : const(ev_0 Y) → Y`, given at level `n` by `Y.map (toZero n)`. -/
def adjCounit {I : TerminalIndex} {M : MonoidalModelCat} (Y : SimpObj I M) :
    SimpHom (constObj I M (ev0Obj Y)) Y where
  app n := Y.map (I.toZero n)
  naturality {m n} α := by
    change M.comp (M.id (Y.obj I.zero)) (Y.map (I.toZero m)) =
      M.comp (Y.map (I.toZero n)) (Y.map α)
    rw [M.id_comp, ← Y.map_comp, I.toZero_unique (I.comp α (I.toZero n))]

/-- Levelwise tensor product `(Y ⊗_lw Z)_n = Y_n ⊗ Z_n` on `Fun(I^op, M)`. -/
def levelwiseTensor {I : TerminalIndex} {M : MonoidalModelCat}
    (Y Z : SimpObj I M) : SimpObj I M where
  obj n := M.tensorObj (Y.obj n) (Z.obj n)
  map α := M.tensorHom (Y.map α) (Z.map α)
  map_id n := by rw [Y.map_id, Z.map_id, M.tensor_id]
  map_comp f g := by rw [Y.map_comp, Z.map_comp, M.tensor_comp]

/-- Levelwise tensor product on morphisms of `Fun(I^op, M)`. -/
def levelwiseTensorHom {I : TerminalIndex} {M : MonoidalModelCat}
    {Y₁ Z₁ Y₂ Z₂ : SimpObj I M} (φ : SimpHom Y₁ Z₁) (ψ : SimpHom Y₂ Z₂) :
    SimpHom (levelwiseTensor Y₁ Y₂) (levelwiseTensor Z₁ Z₂) where
  app n := M.tensorHom (φ.app n) (ψ.app n)
  naturality α := by
    change M.comp (M.tensorHom (Y₁.map α) (Y₂.map α)) (M.tensorHom (φ.app _) (ψ.app _)) =
      M.comp (M.tensorHom (φ.app _) (ψ.app _)) (M.tensorHom (Z₁.map α) (Z₂.map α))
    rw [← M.tensor_comp, ← M.tensor_comp, φ.naturality, ψ.naturality]

/-- Levelwise monoidal unit `const(1)` in `Fun(I^op, M)`. -/
def levelwiseUnit (I : TerminalIndex) (M : MonoidalModelCat) : SimpObj I M :=
  constObj I M M.unitObj

/-- Levelwise weak equivalence in `Fun(I^op, M)`. -/
def IsLevelwiseWE {I : TerminalIndex} {M : MonoidalModelCat}
    {X Y : SimpObj I M} (φ : SimpHom X Y) : Prop :=
  ∀ n : I.Obj, M.IsWE (φ.app n)

/-! ### Concrete Non-Degenerate Positive & Negative Witnesses -/

/-- Concrete simplex index category `Δ`: objects `Nat` (representing `[n]`), morphisms
order-preserving maps bounded by `n` (canonical value `0` outside `[0, m]`). -/
def DeltaIndex : TerminalIndex where
  Obj := Nat
  Hom m n := { f : Nat → Nat // (∀ i, i ≤ m → f i ≤ n) ∧ (∀ i, m < i → f i = 0) }
  id m := ⟨fun i => if i ≤ m then i else 0,
    ⟨fun i hi => by simp [hi], fun i hi => by simp [Nat.not_le.mpr hi]⟩⟩
  comp {a b c} f g :=
    ⟨fun i => if i ≤ a then g.val (f.val i) else 0,
      ⟨fun i hi => by
         simp only [hi, ↓reduceIte]
         exact g.property.1 (f.val i) (f.property.1 i hi),
       fun i hi => by simp [Nat.not_le.mpr hi]⟩⟩
  id_comp {a b} f := by
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hi : i ≤ a
    · simp [hi]
    · have hgt : a < i := Nat.lt_of_not_ge hi
      simp [hi, f.property.2 i hgt]
  comp_id {a b} f := by
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hi : i ≤ a
    · have hfb : f.val i ≤ b := f.property.1 i hi
      simp [hi, hfb]
    · have hgt : a < i := Nat.lt_of_not_ge hi
      simp [hi, f.property.2 i hgt]
  comp_assoc {a b c d} f g h := by
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hi : i ≤ a
    · have hfb : f.val i ≤ b := f.property.1 i hi
      simp [hi, hfb]
    · simp [hi]
  zero := 0
  toZero m := ⟨fun _ => 0, ⟨fun _ _ => Nat.le_refl 0, fun _ _ => rfl⟩⟩
  toZero_unique {m} f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ≤ m
    · exact Nat.eq_zero_of_le_zero (f.property.1 i hi)
    · exact f.property.2 i (Nat.lt_of_not_ge hi)

/-- Concrete non-trivial monoidal model category `F2MonoidalCat`: objects `Bool`, tensor `&&`,
unit `true`, morphisms `{ c : Bool // (a = b ∧ c = true) ∨ c = false }` (`End(true) ≃ 𝔽₂`). -/
def F2MonoidalCat : MonoidalModelCat where
  Obj := Bool
  Hom a b := { c : Bool // (a = b ∧ c = true) ∨ c = false }
  id a := ⟨true, Or.inl ⟨rfl, rfl⟩⟩
  comp {a b c} f g :=
    ⟨f.val && g.val, by
      cases hf : f.val with
      | false => right; rfl
      | true =>
        cases hg : g.val with
        | false => right; rfl
        | true =>
          left
          have h1 : a = b := by
            rcases f.property with ⟨h, _⟩ | h
            · exact h
            · rw [hf] at h; cases h
          have h2 : b = c := by
            rcases g.property with ⟨h, _⟩ | h
            · exact h
            · rw [hg] at h; cases h
          exact ⟨h1.trans h2, rfl⟩⟩
  id_comp f := Subtype.ext (Bool.true_and f.val)
  comp_id f := Subtype.ext (Bool.and_true f.val)
  comp_assoc f g h := Subtype.ext (Bool.and_assoc f.val g.val h.val)
  tensorObj a b := a && b
  tensorHom {a₁ b₁ a₂ b₂} f g :=
    ⟨f.val && g.val, by
      cases hf : f.val with
      | false => right; rfl
      | true =>
        cases hg : g.val with
        | false => right; rfl
        | true =>
          left
          have h1 : a₁ = b₁ := by
            rcases f.property with ⟨h, _⟩ | h
            · exact h
            · rw [hf] at h; cases h
          have h2 : a₂ = b₂ := by
            rcases g.property with ⟨h, _⟩ | h
            · exact h
            · rw [hg] at h; cases h
          exact ⟨by rw [h1, h2], rfl⟩⟩
  tensor_id _ _ := Subtype.ext rfl
  tensor_comp f₁ g₁ f₂ g₂ := by
    rcases f₁ with ⟨b₁, _⟩
    rcases g₁ with ⟨b₂, _⟩
    rcases f₂ with ⟨b₃, _⟩
    rcases g₂ with ⟨b₄, _⟩
    apply Subtype.ext
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> rfl
  unitObj := true
  IsWE f := f.val = true
  we_id _ := rfl
  we_tensor hf hg := by
    change (_ && _) = true
    rw [hf, hg]
    rfl

/-- Boolean ordinal-sum Day convolution `(F ⋆ G)_n = ⋁_{p + q = n} (F_p ∧ G_q)`. -/
def ordinalDayConvAux (F G : Nat → Bool) : Nat → Nat → Bool
  | 0, n => F 0 && G n
  | p + 1, n => (F (p + 1) && G (n - (p + 1))) || ordinalDayConvAux F G p n

/-- Ordinal-sum Day convolution on `Nat → Bool`. -/
def ordinalDayConv (F G : Nat → Bool) (n : Nat) : Bool :=
  ordinalDayConvAux F G n n

/-- Monoidal unit for ordinal-sum Day convolution: `true` at `0`, `false` at `n + 1`. -/
def ordinalDayUnit (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => false

/-- Constant `Nat → Bool` sequence. -/
def constBool (b : Bool) (_ : Nat) : Bool := b

/--
Main theorem answering MathOverflow 445397 (*Monoidal structure on simplicial model category
of chain complexes*):
1. **Simplicial Adjunction `const ⊣ ev_0`**: For every `I : TerminalIndex`,
   `M : MonoidalModelCat`, `X : M.Obj`, and `Y : SimpObj I M`, there is an explicit
   adjunction equivalence `Equiv (SimpHom (constObj I M X) Y) (M.Hom X (ev0Obj Y))`.
2. **Strong Monoidality of `const ⊣ ev_0` under Levelwise Tensor Product**:
   - `constObj I M (M.tensorObj X Y) = levelwiseTensor (constObj I M X) (constObj I M Y)`
     and `constObj I M M.unitObj = levelwiseUnit I M`;
   - `ev0Obj (levelwiseTensor Y Z) = M.tensorObj (ev0Obj Y) (ev0Obj Z)`
     and `ev0Obj (levelwiseUnit I M) = M.unitObj`;
   - The counit `adjCounit` is a monoidal natural transformation:
     `(adjCounit (levelwiseTensor Y Z)).app n = M.tensorHom ((adjCounit Y).app n) ((adjCounit Z).app n)`
     and `(adjCounit (levelwiseUnit I M)).app n = M.id M.unitObj`.
3. **Levelwise Weak Equivalence Compatibility**:
   - `IsLevelwiseWE (constHom I M f) ↔ M.IsWE f`;
   - `IsLevelwiseWE φ → M.IsWE (ev0Hom φ)`;
   - `IsLevelwiseWE φ → IsLevelwiseWE ψ → IsLevelwiseWE (levelwiseTensorHom φ ψ)`.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - **Positive (`DeltaIndex` + `F2MonoidalCat`)**: `DeltaIndex` has distinct objects
     `(0 : Nat) ≠ (1 : Nat)`, and `SimpHom (levelwiseUnit DeltaIndex F2MonoidalCat)
     (levelwiseUnit DeltaIndex F2MonoidalCat)` has at least two distinct morphisms;
   - **Negative (`ordinalDayConv` vs `constBool`)**: `ordinalDayUnit` is a strict two-sided
     unit for `ordinalDayConv` (`ordinalDayConv ordinalDayUnit F = F` and
     `ordinalDayConv F ordinalDayUnit = F`), yet `constBool true ≠ ordinalDayUnit`.
-/
theorem main :
    (∀ (I : TerminalIndex) (M : MonoidalModelCat) (X : M.Obj) (Y : SimpObj I M),
       Nonempty (Equiv (SimpHom (constObj I M X) Y) (M.Hom X (ev0Obj Y)))) ∧
    (∀ (I : TerminalIndex) (M : MonoidalModelCat),
       (∀ X Y : M.Obj,
          constObj I M (M.tensorObj X Y) =
          levelwiseTensor (constObj I M X) (constObj I M Y)) ∧
       constObj I M M.unitObj = levelwiseUnit I M ∧
       (∀ Y Z : SimpObj I M,
          ev0Obj (levelwiseTensor Y Z) = M.tensorObj (ev0Obj Y) (ev0Obj Z)) ∧
       ev0Obj (levelwiseUnit I M) = M.unitObj ∧
       (∀ (Y Z : SimpObj I M) (n : I.Obj),
          (adjCounit (levelwiseTensor Y Z)).app n =
          M.tensorHom ((adjCounit Y).app n) ((adjCounit Z).app n)) ∧
       (∀ n : I.Obj,
          (adjCounit (levelwiseUnit I M)).app n = M.id M.unitObj)) ∧
    (∀ (I : TerminalIndex) (M : MonoidalModelCat),
       (∀ {X Y : M.Obj} (f : M.Hom X Y),
          IsLevelwiseWE (constHom I M f) ↔ M.IsWE f) ∧
       (∀ {X Y : SimpObj I M} (φ : SimpHom X Y),
          IsLevelwiseWE φ → M.IsWE (ev0Hom φ)) ∧
       (∀ {Y₁ Z₁ Y₂ Z₂ : SimpObj I M} (φ : SimpHom Y₁ Z₁) (ψ : SimpHom Y₂ Z₂),
          IsLevelwiseWE φ → IsLevelwiseWE ψ → IsLevelwiseWE (levelwiseTensorHom φ ψ))) ∧
    (((0 : Nat) ≠ (1 : Nat)) ∧
     (∃ φ ψ : SimpHom (levelwiseUnit DeltaIndex F2MonoidalCat)
        (levelwiseUnit DeltaIndex F2MonoidalCat), φ ≠ ψ) ∧
     (∀ F : Nat → Bool, ordinalDayConv ordinalDayUnit F = F) ∧
     (∀ F : Nat → Bool, ordinalDayConv F ordinalDayUnit = F) ∧
     constBool true ≠ ordinalDayUnit) := by
  sorry

end OMA.S_mo_445397
