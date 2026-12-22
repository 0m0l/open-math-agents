import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_171629

/-!
# Non-Degenerate Limits of Localic Topoi (`mo-171629`)

By the duality `LTop / E ≃ Loc(E) ≃ Frm(E)ᵒᵖ`, cofiltered limits of localic
topoi correspond to filtered colimits of frames. We formalize:
1. Frames (complete lattices satisfying the infinite distributive law), frame
   homomorphisms, non-degeneracy (`bot ≠ top`), and filtered colimits of frames
   via the explicit `C`-ideal construction without Choice.
2. Universal property of the frame colimit in `Frm`.
3. Exact non-degeneracy criterion: the frame colimit `L` is non-degenerate if
   and only if there exists a non-degenerate frame `M` admitting a compatible
   cocone from `S` (equivalently, the minimal `C`-ideal does not contain `top`).
4. Sufficient criterion (Dense Transitions): if every vertex frame `L_i` is
   non-degenerate and every transition morphism `φ_{ij}` reflects `bot`
   (`φ_{ij}(a) = bot → a = bot`, i.e., dense localic geometric morphisms),
   then every frame colimit of `S` is non-degenerate.
5. Non-degenerate positive witness (`denseNatSystem`): the 2-adic finite-set
   frame system `P(Fin (2^n))` over `ℕ`, whose transitions are injective (hence
   dense) and whose `ℕᵒᵖ`-limit localic topos (Cantor locale) is non-degenerate.
6. Non-degenerate negative witness (`tailNatSystem`): the cofinite-tail discrete
   frame system `P({k : ℕ | k ≥ n})` over `ℕ`, where every vertex `L_n` is
   non-degenerate, yet its `ℕᵒᵖ`-limit localic topos degenerates (`bot = top`).
-/

/-! ## Part 1: Frames and Frame Homomorphisms -/

/-- A frame (complete Heyting algebra / dual of a locale). -/
structure Frame where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  top : Carrier
  le_top : ∀ a, le a top
  bot : Carrier
  bot_le : ∀ a, le bot a
  inf : Carrier → Carrier → Carrier
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {c a b}, le c a → le c b → le c (inf a b)
  sSup : ∀ {α : Type}, (α → Carrier) → Carrier
  le_sSup : ∀ {α : Type} (f : α → Carrier) (x : α), le (f x) (sSup f)
  sSup_le : ∀ {α : Type} (f : α → Carrier) (b : Carrier),
    (∀ x : α, le (f x) b) → le (sSup f) b
  inf_sSup : ∀ {α : Type} (a : Carrier) (f : α → Carrier),
    le (inf a (sSup f)) (sSup (fun x => inf a (f x)))

/-- A frame is non-degenerate (dual to a non-degenerate localic topos) iff `bot ≠ top`. -/
def NonDegenerate (L : Frame) : Prop :=
  L.bot ≠ L.top

/-- A frame homomorphism (preserving `top`, binary `inf`, and arbitrary `sSup`,
hence automatically `bot` and `le`). -/
structure FrameHom (L M : Frame) where
  toFun : L.Carrier → M.Carrier
  map_top : toFun L.top = M.top
  map_inf : ∀ a b, toFun (L.inf a b) = M.inf (toFun a) (toFun b)
  map_sSup : ∀ {α : Type} (f : α → L.Carrier),
    toFun (L.sSup f) = M.sSup (fun x => toFun (f x))

/-- Identity frame homomorphism. -/
def FrameHom.id (L : Frame) : FrameHom L L where
  toFun a := a
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup _ := rfl

/-- Composition of frame homomorphisms. -/
def FrameHom.comp {L M N : Frame} (g : FrameHom M N) (f : FrameHom L M) : FrameHom L N where
  toFun a := g.toFun (f.toFun a)
  map_top := (congrArg g.toFun f.map_top).trans g.map_top
  map_inf a b := (congrArg g.toFun (f.map_inf a b)).trans (g.map_inf (f.toFun a) (f.toFun b))
  map_sSup f' := (congrArg g.toFun (f.map_sSup f')).trans (g.map_sSup (fun x => f.toFun (f' x)))

/-! ## Part 2: Directed Systems of Frames, Cocones, and `C`-Ideal Colimit -/

/-- A nonempty directed preorder (dual to a cofiltered poset). -/
structure DirectedPoset where
  Idx : Type
  le : Idx → Idx → Prop
  nonempty : Nonempty Idx
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k

/-- A directed system of frames indexed by `I` (dual to a cofiltered diagram of locales). -/
structure FrameDirSys (I : DirectedPoset) where
  frm : I.Idx → Frame
  trans : ∀ {i j : I.Idx}, I.le i j → FrameHom (frm i) (frm j)
  trans_refl : ∀ (i : I.Idx) (a : (frm i).Carrier), (trans (I.le_refl i)).toFun a = a
  trans_comp : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k) (a : (frm i).Carrier),
    (trans hjk).toFun ((trans hij).toFun a) = (trans (I.le_trans hij hjk)).toFun a

/-- A cocone of frame homomorphisms under a directed system `S` with nadir `M`. -/
structure FrameCocone {I : DirectedPoset} (S : FrameDirSys I) (M : Frame) where
  leg : ∀ i : I.Idx, FrameHom (S.frm i) M
  comm : ∀ {i j : I.Idx} (h : I.le i j) (a : (S.frm i).Carrier),
    (leg j).toFun ((S.trans h).toFun a) = (leg i).toFun a

/-- Universal property of a colimit cocone in `Frm` (dual to a limit cone in `LTop / E`). -/
def IsFrameColimit {I : DirectedPoset} (S : FrameDirSys I)
    (L : Frame) (κ : FrameCocone S L) : Prop :=
  ∀ (M : Frame) (ψ : FrameCocone S M),
    ∃! u : FrameHom L M, ∀ (i : I.Idx) (a : (S.frm i).Carrier),
      u.toFun ((κ.leg i).toFun a) = (ψ.leg i).toFun a

/-- A `C`-ideal (compatible family of downsets closed under all vertex joins)
representing an element of the frame colimit `lim_→ S`. -/
structure CIdeal {I : DirectedPoset} (S : FrameDirSys I) where
  mem : ∀ i : I.Idx, (S.frm i).Carrier → Prop
  down : ∀ {i : I.Idx} {a b : (S.frm i).Carrier}, (S.frm i).le a b → mem i b → mem i a
  compat : ∀ {i j : I.Idx} (h : I.le i j) (a : (S.frm i).Carrier),
    mem j ((S.trans h).toFun a) ↔ mem i a
  join_closed : ∀ (i : I.Idx) {α : Type} (f : α → (S.frm i).Carrier),
    (∀ x : α, mem i (f x)) → mem i ((S.frm i).sSup f)

/-- A transition morphism `φ` reflects `bot` (dual to a dense geometric morphism). -/
def ReflectsBot {L M : Frame} (φ : FrameHom L M) : Prop :=
  ∀ a : L.Carrier, φ.toFun a = M.bot → a = L.bot

/-- A directed system of frames has dense transitions iff every transition map reflects `bot`. -/
def HasDenseTransitions {I : DirectedPoset} (S : FrameDirSys I) : Prop :=
  ∀ {i j : I.Idx} (h : I.le i j), ReflectsBot (S.trans h)

/-! ## Part 3: Concrete `ℕ`-Indexed Positive and Negative Witnesses -/

/-- The directed poset `(ℕ, ≤)` (dual to `ℕᵒᵖ`). -/
def natPoset : DirectedPoset where
  Idx := Nat
  le := (· ≤ ·)
  nonempty := ⟨0⟩
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  directed i j := ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

/-- The powerset frame `P(A) = (A → Prop)` on any type `A`. -/
def powersetFrame (A : Type) : Frame where
  Carrier := A → Prop
  le U V := ∀ x, U x → V x
  le_refl _ _ h := h
  le_trans h1 h2 x hx := h2 x (h1 x hx)
  le_antisymm h1 h2 := funext fun x => propext ⟨h1 x, h2 x⟩
  top _ := True
  le_top _ _ _ := trivial
  bot _ := False
  bot_le _ _ h := False.elim h
  inf U V x := U x ∧ V x
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf h1 h2 x hx := ⟨h1 x hx, h2 x hx⟩
  sSup f x := ∃ i, f i x
  le_sSup f i x hx := ⟨i, hx⟩
  sSup_le _ _ h x hx := by
    rcases hx with ⟨i, hi⟩
    exact h i x hi
  inf_sSup _ _ _ h := by
    rcases h with ⟨ha, i, hi⟩
    exact ⟨i, ha, hi⟩

/-- Positive witness: the 2-adic Cantor tower `L_n = P(Fin (2^n))` with pullback
along `x ↦ x mod 2^n`, whose transition maps are injective (hence dense). -/
def denseNatSystem : FrameDirSys natPoset where
  frm (n : Nat) := powersetFrame (Fin (2 ^ n))
  trans {n _ : Nat} _ :=
    { toFun := fun U x => U ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sSup := fun _ => rfl }
  trans_refl (n : Nat) U := by
    funext x
    exact congrArg U (Fin.ext (Nat.mod_eq_of_lt x.2))
  trans_comp {n m _ : Nat} hnm _ U := by
    funext x
    exact congrArg U (Fin.ext (Nat.mod_mod_of_dvd x.1 (Nat.pow_dvd_pow 2 hnm)))

/-- Negative witness: the cofinite-tail discrete tower `L_n = P({k : ℕ // n ≤ k})`
with restriction maps `U ↦ U ∩ {k ≥ m}` (dual to the `ℕᵒᵖ`-chain of inclusions
`{k ≥ m} ↪ {k ≥ n}` whose intersection is empty). -/
def tailNatSystem : FrameDirSys natPoset where
  frm (n : Nat) := powersetFrame { k : Nat // n ≤ k }
  trans {_ _ : Nat} hnm :=
    { toFun := fun U x => U ⟨x.1, Nat.le_trans hnm x.2⟩
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sSup := fun _ => rfl }
  trans_refl (_ : Nat) _ := rfl
  trans_comp {_ _ _ : Nat} _ _ _ := rfl

/-! ## Part 4: Main Theorem -/

/--
**Non-Degenerate Limits of Localic Topoi (`mo-171629`)**:
1. **Existence & Exact Non-Degeneracy Criterion**: Every directed system of frames
   `S : FrameDirSys I` admits a strict frame colimit `(L, κ)` (dual to the cofiltered
   limit in `LTop / E`), and `NonDegenerate L` holds if and only if there exists a
   non-degenerate frame `M` receiving a cocone from `S` (equivalently, the minimal
   `C`-ideal `∀ i a, (∀ U : CIdeal S, U.mem i a)` does not contain `top`).
2. **Sufficient Criterion (Dense Transitions)**: If every vertex `S.frm i` is
   non-degenerate and `HasDenseTransitions S`, then every frame colimit of `S`
   is non-degenerate.
3. **Non-Degenerate Positive Witness (`denseNatSystem`)**: Every vertex of
   `denseNatSystem` is non-degenerate, `HasDenseTransitions denseNatSystem` holds,
   and its `ℕᵒᵖ`-limit localic topos (frame colimit) is non-degenerate.
4. **Non-Degenerate Negative Witness (`tailNatSystem`)**: Every vertex of
   `tailNatSystem` is non-degenerate (`∀ n, NonDegenerate (tailNatSystem.frm n)`),
   yet its `ℕᵒᵖ`-limit localic topos (frame colimit) is degenerate
   (`∀ L κ, IsFrameColimit tailNatSystem L κ → ¬ NonDegenerate L`).
-/
theorem main :
    (∀ (I : DirectedPoset) (S : FrameDirSys I),
      ∃ (L : Frame) (κ : FrameCocone S L),
        IsFrameColimit S L κ ∧
        (NonDegenerate L ↔
          ∃ M : Frame, NonDegenerate M ∧ Nonempty (FrameCocone S M)) ∧
        (NonDegenerate L ↔
          ¬ ∀ (i : I.Idx) (U : CIdeal S), U.mem i (S.frm i).top)) ∧
    (∀ (I : DirectedPoset) (S : FrameDirSys I),
      (∀ i : I.Idx, NonDegenerate (S.frm i)) →
      HasDenseTransitions S →
      ∀ (L : Frame) (κ : FrameCocone S L), IsFrameColimit S L κ → NonDegenerate L) ∧
    ((∀ n : Nat, NonDegenerate (denseNatSystem.frm n)) ∧
      HasDenseTransitions denseNatSystem ∧
      ∃ (L : Frame) (κ : FrameCocone denseNatSystem L),
        IsFrameColimit denseNatSystem L κ ∧ NonDegenerate L) ∧
    ((∀ n : Nat, NonDegenerate (tailNatSystem.frm n)) ∧
      ∀ (L : Frame) (κ : FrameCocone tailNatSystem L),
        IsFrameColimit tailNatSystem L κ → ¬ NonDegenerate L) := by
  sorry

end OMA.S_mo_171629
