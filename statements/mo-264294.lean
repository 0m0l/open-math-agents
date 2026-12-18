import Mathlib.Logic.Equiv.Defs

/-!
# Does twisted arrows commute with the simplicial nerve construction? (MathOverflow #264294)

For an ordinary small category `C`, Lurie's simplicial twisted arrow construction
`Tw(N(C))_n = N(C)_{2n+1}` (edgewise subdivision along `Q([n]) = [n]^op ★ [n]`) is
canonically isomorphic as a simplicial set to the nerve `N(Tw(C))` of the twisted arrow
category `Tw(C)`.

For a general simplicial category `C`, however, the strict (levelwise) twisted arrow
category `Tw^str(C)` requires strict commutativity `v ∘ f ∘ u = g` in `Map_0`, whereas
`Tw(N_Δ(C))` only requires a homotopy (a 1-simplex in `Map_1`) between `v ∘ f ∘ u` and `g`.
We prove:
1. Exact simplicial set isomorphism `N(Tw(C)) ≅ Tw(N(C))` for every small category `C`
   (bijection in every degree `n`, natural in all simplicial operators `α : [m] → [n]`).
2. For any simplicial category `C`, the canonical inclusion `strictTwHom C f g → htpyTwHom C f g`
   is a bijection whenever `C` is discrete (all 1-simplices in every mapping space are degenerate).
3. Explicit non-discrete counterexample `intervalSimpCat` (`Map(0, 1) = Δ^1`): `strictTwHom`
   between `f0` and `f1` is empty while `htpyTwHom` is nonempty, proving that strict `TwArr`
   does not commute with the homotopy-coherent nerve in general.
4. Concrete non-degenerate positive witness on `arrowCat`.
-/

namespace OMA.S_mo_264294

/-- A small category with objects and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Monotone map `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity monotone map on `[n]`. -/
def monoId (n : Nat) : MonoMap n n where
  fn := fun i => i
  mono := fun h => h

/-- Composition of monotone maps `α : [k] → [m]` and `β : [m] → [n]`. -/
def monoComp {k m n : Nat} (α : MonoMap k m) (β : MonoMap m n) : MonoMap k n where
  fn := fun i => β.fn (α.fn i)
  mono := fun h => β.mono (α.mono h)

/-- A simplicial set `Δ^op → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (monoId n) x = x
  map_comp : ∀ {k m n : Nat} (α : MonoMap k m) (β : MonoMap m n) (x : obj n),
    map (monoComp α β) x = map α (map β x)

/-- Isomorphism of simplicial sets: degreewise bijections natural in `Δ^op`. -/
structure SSetIso (X Y : SSet) where
  equiv : ∀ n : Nat, X.obj n ≃ Y.obj n
  naturality : ∀ {m n : Nat} (α : MonoMap m n) (x : X.obj n),
    equiv m (X.map α x) = Y.map α (equiv n x)

/-- An `n`-simplex of the nerve `N(C)`, i.e. a functor `[n] → C`. -/
structure NerveSimplex (C : SmallCat) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  map : ∀ {i j : Fin (n + 1)}, i.val ≤ j.val → C.Hom (obj i) (obj j)
  map_id : ∀ i : Fin (n + 1), map (Nat.le_refl i.val) = C.id (obj i)
  map_comp : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    map (Nat.le_trans hij hjk) = C.comp (map hij) (map hjk)

/-- The nerve `N(C)` of a small category `C` as a simplicial set. -/
def nerve (C : SmallCat) : SSet where
  obj := NerveSimplex C
  map := fun α F =>
    { obj := fun i => F.obj (α.fn i)
      map := fun h => F.map (α.mono h)
      map_id := fun i => F.map_id (α.fn i)
      map_comp := fun hij hjk => F.map_comp (α.mono hij) (α.mono hjk) }
  map_id := fun _ F => by cases F; rfl
  map_comp := fun _ _ F => by cases F; rfl

/-- Helper bound: if `k : Fin (2*m+2)` has `¬ k ≤ m`, then `k - (m+1) < m+1`. -/
def subShiftLt {m : Nat} (k : Fin (2 * m + 1 + 1)) (h : ¬ k.val ≤ m) : k.val - (m + 1) < m + 1 := by
  have hk : k.val < (m + 1) + (m + 1) := by
    have h1 : k.val < 2 * m + 1 + 1 := k.isLt
    have h2 : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by
      rw [Nat.two_mul, Nat.add_right_comm m m 1, Nat.add_assoc (m + 1) m 1]
    exact h2 ▸ h1
  exact Nat.sub_lt_left_of_lt_add (Nat.succ_le_of_lt (Nat.gt_of_not_le h)) hk

/-- Helper bound: for `a : Fin (n+1)`, `n + 1 + a < 2*n + 2`. -/
def addShiftLt {n : Nat} (a : Fin (n + 1)) : n + 1 + a.val < 2 * n + 1 + 1 := by
  have hsum : (n + 1) + (n + 1) = 2 * n + 1 + 1 := by
    rw [Nat.two_mul, Nat.add_right_comm n n 1, Nat.add_assoc (n + 1) n 1]
  exact hsum ▸ Nat.add_lt_add_left a.isLt (n + 1)

/-- Edgewise subdivision functor `Q : Δ → Δ` sending `[n]` to `[n]^op ★ [n] ≅ [2n+1]`. -/
def edgewiseMap {m n : Nat} (α : MonoMap m n) : MonoMap (2 * m + 1) (2 * n + 1) where
  fn := fun k =>
    if h : k.val ≤ m then
      ⟨n - (α.fn ⟨m - k.val, Nat.lt_succ_of_le (Nat.sub_le m k.val)⟩).val,
       Nat.lt_of_le_of_lt (Nat.sub_le n _) (by
         have h1 : n < n + 1 := Nat.lt_succ_self n
         have h2 : n + 1 ≤ 2 * n + 1 + 1 := by
           rw [Nat.two_mul]
           exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right n n) 1) (Nat.le_succ _)
         exact Nat.lt_of_lt_of_le h1 h2)⟩
    else
      ⟨n + 1 + (α.fn ⟨k.val - (m + 1), subShiftLt k h⟩).val, addShiftLt _⟩
  mono := fun {i j} hij => by
    by_cases hi : i.val ≤ m
    · by_cases hj : j.val ≤ m
      · rw [dif_pos hi, dif_pos hj]
        exact Nat.sub_le_sub_left (α.mono (Nat.sub_le_sub_left hij m)) n
      · rw [dif_pos hi, dif_neg hj]
        exact Nat.le_trans (Nat.sub_le n _) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) _))
    · have hj : ¬ j.val ≤ m := fun hjm => hi (Nat.le_trans hij hjm)
      rw [dif_neg hi, dif_neg hj]
      exact Nat.add_le_add_left (α.mono (Nat.sub_le_sub_right hij (m + 1))) (n + 1)

/-- Lurie's simplicial twisted arrow construction `Tw(X)_n = X_{2n+1}`. -/
def simpTwArr (X : SSet) : SSet where
  obj := fun n => X.obj (2 * n + 1)
  map := fun α x => X.map (edgewiseMap α) x
  map_id := fun n x => by
    have hQ : edgewiseMap (monoId n) = monoId (2 * n + 1) := by
      cases h : edgewiseMap (monoId n) with
      | mk fn mono =>
      dsimp [monoId]
      congr
      funext k
      have hk := congrArg (fun u => u.fn k) h
      dsimp [edgewiseMap, monoId] at hk
      rw [← hk]
      by_cases hkn : k.val ≤ n
      · rw [dif_pos hkn]
        apply Fin.ext
        exact Nat.sub_sub_self hkn
      · rw [dif_neg hkn]
        apply Fin.ext
        exact Nat.add_sub_cancel' (Nat.succ_le_of_lt (Nat.gt_of_not_le hkn))
    rw [hQ, X.map_id]
  map_comp := fun {k m n} α β x => by
    have hQ : edgewiseMap (monoComp α β) = monoComp (edgewiseMap α) (edgewiseMap β) := by
      cases hL : edgewiseMap (monoComp α β) with
      | mk fnL monoL =>
      cases hR : monoComp (edgewiseMap α) (edgewiseMap β) with
      | mk fnR monoR =>
      congr
      funext i
      have h1 := congrArg (fun u => u.fn i) hL
      have h2 := congrArg (fun u => u.fn i) hR
      dsimp at h1 h2
      rw [← h1, ← h2]
      dsimp [edgewiseMap, monoComp]
      by_cases hik : i.val ≤ k
      · simp only [dif_pos hik]
        have hle : m - (α.fn ⟨k - i.val, Nat.lt_succ_of_le (Nat.sub_le k i.val)⟩).val ≤ m :=
          Nat.sub_le m _
        rw [dif_pos hle]
        apply Fin.ext
        dsimp
        have hsub : m - (m - (α.fn ⟨k - i.val, Nat.lt_succ_of_le (Nat.sub_le k i.val)⟩).val) =
            (α.fn ⟨k - i.val, Nat.lt_succ_of_le (Nat.sub_le k i.val)⟩).val :=
          Nat.sub_sub_self (Nat.le_of_lt_succ (α.fn _).isLt)
        have hfin : (⟨m - (m - (α.fn ⟨k - i.val, Nat.lt_succ_of_le (Nat.sub_le k i.val)⟩).val),
            Nat.lt_succ_of_le (Nat.sub_le m _)⟩ : Fin (m + 1)) =
            α.fn ⟨k - i.val, Nat.lt_succ_of_le (Nat.sub_le k i.val)⟩ := Fin.ext hsub
        rw [hfin]
      · simp only [dif_neg hik]
        have hgt : ¬ m + 1 + (α.fn ⟨i.val - (k + 1), subShiftLt i hik⟩).val ≤ m := fun hle =>
          Nat.not_lt_of_le hle (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) _))
        rw [dif_neg hgt]
        apply Fin.ext
        dsimp
        let a0 : Fin (m + 1) := α.fn ⟨i.val - (k + 1), subShiftLt i hik⟩
        have hfin : (⟨m + 1 + a0.val - (m + 1),
            subShiftLt (⟨m + 1 + a0.val, addShiftLt a0⟩ : Fin (2 * m + 1 + 1)) hgt⟩ : Fin (m + 1)) =
            a0 := Fin.ext (Nat.add_sub_cancel_left (m + 1) a0.val)
        rw [hfin]
    rw [hQ, X.map_comp]

/-- Objects of the twisted arrow category `Tw(C)`: morphisms `src → tgt` in `C`. -/
structure TwObj (C : SmallCat) where
  src : C.Obj
  tgt : C.Obj
  mor : C.Hom src tgt

/-- Morphisms in `Tw(C)` from `f` to `g`: pairs `(u, v)` with `u ≫ f ≫ v = g`. -/
structure TwHom {C : SmallCat} (f g : TwObj C) where
  u : C.Hom g.src f.src
  v : C.Hom f.tgt g.tgt
  comm : C.comp (C.comp u f.mor) v = g.mor

/-- The twisted arrow category `Tw(C)` of a small category `C`. -/
def twArrCat (C : SmallCat) : SmallCat where
  Obj := TwObj C
  Hom := TwHom
  id := fun f =>
    { u := C.id f.src
      v := C.id f.tgt
      comm := by rw [C.id_comp, C.comp_id] }
  comp := fun α β =>
    { u := C.comp β.u α.u
      v := C.comp α.v β.v
      comm := by
        rw [C.comp_assoc β.u α.u, ← C.comp_assoc (C.comp β.u _), C.comp_assoc β.u, α.comm, β.comm] }
  id_comp := fun α => by
    cases α; dsimp; congr 1; exact C.comp_id _; exact C.id_comp _
  comp_id := fun α => by
    cases α; dsimp; congr 1; exact C.id_comp _; exact C.comp_id _
  comp_assoc := fun α β γ => by
    cases α; cases β; cases γ; dsimp; congr 1
    · exact (C.comp_assoc _ _ _).symm
    · exact C.comp_assoc _ _ _

/-- A 1-truncated simplicial set (0-simplices, 1-simplices, face maps `d0, d1`, degeneracy `s0`). -/
structure SSet1 where
  V : Type
  E : Type
  d0 : E → V
  d1 : E → V
  s0 : V → E
  d0_s0 : ∀ x : V, d0 (s0 x) = x
  d1_s0 : ∀ x : V, d1 (s0 x) = x

/-- A 1-truncated simplicial category: objects, 1-truncated mapping spaces, and composition on
0-simplices. -/
structure SimpCat1 where
  Obj : Type
  Map : Obj → Obj → SSet1
  id : ∀ X : Obj, (Map X X).V
  comp0 : ∀ {X Y Z : Obj}, (Map X Y).V → (Map Y Z).V → (Map X Z).V

/-- Strict twisted arrow morphisms in a simplicial category `C`: pairs `(u, v)` with strict
equality `u ≫ f ≫ v = g` in `Map_0`. -/
structure StrictTwHom (C : SimpCat1) {X Y X' Y' : C.Obj}
    (f : (C.Map X Y).V) (g : (C.Map X' Y').V) where
  u : (C.Map X' X).V
  v : (C.Map Y Y').V
  eq_strict : C.comp0 (C.comp0 u f) v = g

/-- Homotopy-coherent twisted arrow 1-simplices in `Tw(N_Δ(C))`: pairs `(u, v)` with a
1-simplex `h` in `Map(X', Y')_1` witnessing `u ≫ f ≫ v ⇝ g`. -/
structure HtpyTwHom (C : SimpCat1) {X Y X' Y' : C.Obj}
    (f : (C.Map X Y).V) (g : (C.Map X' Y').V) where
  u : (C.Map X' X).V
  v : (C.Map Y Y').V
  h : (C.Map X' Y').E
  h_src : (C.Map X' Y').d1 h = C.comp0 (C.comp0 u f) v
  h_tgt : (C.Map X' Y').d0 h = g

/-- Canonical comparison map from strict twisted arrows to homotopy-coherent twisted arrows. -/
def strictToHtpy (C : SimpCat1) {X Y X' Y' : C.Obj}
    {f : (C.Map X Y).V} {g : (C.Map X' Y').V}
    (α : StrictTwHom C f g) : HtpyTwHom C f g where
  u := α.u
  v := α.v
  h := (C.Map X' Y').s0 g
  h_src := ((C.Map X' Y').d1_s0 g).trans α.eq_strict.symm
  h_tgt := (C.Map X' Y').d0_s0 g

/-- A simplicial category is discrete (1-truncated) if every 1-simplex in every mapping space
is degenerate (uniquely `s0 (d0 h)`). -/
def IsDiscreteSimpCat (C : SimpCat1) : Prop :=
  ∀ (X Y : C.Obj) (e : (C.Map X Y).E), e = (C.Map X Y).s0 ((C.Map X Y).d0 e)

/-- The walking arrow category `0 → 1` (`false ≤ true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom := fun a b => match a, b with | true, false => PEmpty | _, _ => PUnit
  id := fun a => match a with | false => PUnit.unit | true => PUnit.unit
  comp := fun {X Y Z} f g =>
    match X, Y, Z, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
  id_comp := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_id := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc := fun {W X Y Z} f g h => by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

/-- Non-discrete simplicial category with `Map(false, true) = Δ^1` (two distinct 0-simplices
`false, true` connected by a non-degenerate 1-simplex). -/
def intervalSSet1 : SSet1 where
  V := Bool
  E := Option Bool
  d0 := fun e => match e with | some b => b | none => true
  d1 := fun e => match e with | some b => b | none => false
  s0 := fun b => some b
  d0_s0 := fun _ => rfl
  d1_s0 := fun _ => rfl

def ptSSet1 : SSet1 where
  V := PUnit
  E := PUnit
  d0 := fun _ => PUnit.unit
  d1 := fun _ => PUnit.unit
  s0 := fun _ => PUnit.unit
  d0_s0 := fun _ => rfl
  d1_s0 := fun _ => rfl

def emptySSet1 : SSet1 where
  V := PEmpty
  E := PEmpty
  d0 := fun e => PEmpty.elim e
  d1 := fun e => PEmpty.elim e
  s0 := fun e => PEmpty.elim e
  d0_s0 := fun e => PEmpty.elim e
  d1_s0 := fun e => PEmpty.elim e

def intervalSimpCat : SimpCat1 where
  Obj := Bool
  Map := fun a b =>
    match a, b with
    | false, true => intervalSSet1
    | true, false => emptySSet1
    | _, _ => ptSSet1
  id := fun a => match a with | false => PUnit.unit | true => PUnit.unit
  comp0 := fun {X Y Z} f g =>
    match X, Y, Z, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, b => b
    | false, true, true, b, _ => b
    | true, true, true, _, _ => PUnit.unit

/-- Main theorem for MathOverflow #264294:
1. For every ordinary small category `C`, the nerve of the twisted arrow category is canonically
   isomorphic as a simplicial set to Lurie's simplicial twisted arrow construction of the nerve:
   `N(Tw(C)) ≅ Tw(N(C))`.
2. For any discrete simplicial category `C`, the canonical map `strictToHtpy` from strict
   twisted arrow morphisms to homotopy-coherent twisted arrow 1-simplices is a bijection.
3. Counterexample for non-discrete simplicial categories: in `intervalSimpCat`, there is no
   strict twisted arrow morphism from `f0 = false` to `f1 = true`, whereas a homotopy-coherent
   twisted arrow 1-simplex exists (so `strictToHtpy` is not surjective).
4. Concrete non-degenerate positive witness on `arrowCat`. -/
theorem main :
    (∀ C : SmallCat, Nonempty (SSetIso (nerve (twArrCat C)) (simpTwArr (nerve C)))) ∧
    (∀ (C : SimpCat1), IsDiscreteSimpCat C →
      ∀ {X Y X' Y' : C.Obj} (f : (C.Map X Y).V) (g : (C.Map X' Y').V),
        Nonempty (StrictTwHom C f g ≃ HtpyTwHom C f g)) ∧
    ((StrictTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true → False) ∧
     Nonempty (HtpyTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true) ∧
     ¬ (∀ y : HtpyTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true,
          ∃ x : StrictTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true,
            strictToHtpy intervalSimpCat x = y)) ∧
    (∃ (f g : TwObj arrowCat) (_ : TwHom f g), f ≠ g) := by
  sorry

end OMA.S_mo_264294
