import OMAStatements.S_mo_256732
import Mathlib.Tactic
import Mathlib.Data.Int.Init

open OMA.S_mo_256732

namespace OMA.P_mo_256732

theorem eqv {α β : Type} (e : α ≃ β) : HasEquiv α β :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

theorem refl (α : Type) : HasEquiv α α := eqv (Equiv.refl α)

theorem unpack {α β : Type} (h : HasEquiv α β) : Nonempty (α ≃ β) := by
  obtain ⟨f, g, hl, hr⟩ := h
  exact ⟨⟨f, g, hl, hr⟩⟩

theorem flip {α β : Type} (h : HasEquiv α β) : HasEquiv β α := by
  obtain ⟨e⟩ := unpack h
  exact eqv e.symm

theorem chain {α β γ : Type} (h : HasEquiv α β) (h' : HasEquiv β γ) : HasEquiv α γ := by
  obtain ⟨e⟩ := unpack h
  obtain ⟨e'⟩ := unpack h'
  exact eqv (e.trans e')

theorem gammaExt {m n : Nat} {f g : GammaOpHom m n} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem ptExt {H : HomotopySpaceCat} {X Y : PtSpace H} {f g : PtMap X Y}
    (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

def point {H : HomotopySpaceCat} (A : GammaSpace H) (x : H.Map H.pt (A.obj 0)) :
    PtGammaSpace H where
  obj n := ⟨A.obj n, H.comp x (A.map (zeroTo n))⟩
  map f := ⟨A.map f, by
    rw [H.comp_assoc, ← A.map_comp]
    congr 2
    apply gammaExt
    funext u
    cases u with
    | none => exact f.map_base
    | some i => exact Fin.elim0 i⟩
  map_id n := ptExt (A.map_id n)
  map_comp f g := ptExt (A.map_comp f g)

theorem connected {H : HomotopySpaceCat} {A : GammaSpace H} (h : IsSpecial A) :
    HasEquiv (H.pi0 (A.obj 0)) Unit := by
  obtain ⟨g, hl, hr⟩ := H.pi0_we (h 0)
  exact chain ⟨H.pi0_map (segalMap A 0), g, hl, hr⟩ H.pi0_pt

theorem disjointFails {H : HomotopySpaceCat} {A : GammaSpace H} (h : IsSpecial A) :
    ¬ IsSpecial (adjoinDisjointPt A) := by
  intro h'
  obtain ⟨e⟩ := unpack (connected h)
  have hOpt : HasEquiv (Option (H.pi0 (A.obj 0))) Unit :=
    chain (flip (H.pi0_disjoint (A.obj 0))) (connected h')
  obtain ⟨f⟩ := unpack hOpt
  have he : f none = f (some (e.symm ())) := Subsingleton.elim _ _
  have hh := f.injective he
  contradiction

theorem loopWE (L : LoopSystem) (k : Nat) {X Y : PtSpace L.H} (f : PtMap X Y)
    (h : L.H.IsWE f.map) : L.H.IsWE (iterLoopMap L k f).map := by
  induction k with
  | zero => exact h
  | succ k ih => exact L.loop_preserves_we _ ih

def completed (L : LoopSystem) (E : PosOmegaSpectrum L) : OmegaSpectrum L where
  level
    | 0 => L.loop (E.level 1)
    | n + 1 => E.level (n + 1)
  structMap
    | 0 => ptId _
    | n + 1 => E.structMap (n + 1)
  isOmega
    | 0 => L.H.we_id _
    | n + 1 => E.isPosOmega (n + 1) (by omega)

def pLevel (L : LoopSystem) (K : PtSpace L.H) : Nat → PtSpace L.H
  | 0 => K
  | 1 => L.loop K
  | n + 2 => pLevel L K n

def pMap (L : LoopSystem) {K : PtSpace L.H} (b : PtMap K (iterLoop L 2 K)) :
    ∀ n, PtMap (pLevel L K n) (L.loop (pLevel L K (n + 1)))
  | 0 => b
  | 1 => ptId _
  | n + 2 => pMap L b n

theorem pWE (L : LoopSystem) {K : PtSpace L.H} {b : PtMap K (iterLoop L 2 K)}
    (hb : L.H.IsWE b.map) : ∀ n, L.H.IsWE (pMap L b n).map
  | 0 => hb
  | 1 => L.H.we_id _
  | n + 2 => pWE L hb n

def periodic (L : LoopSystem) {K : PtSpace L.H} (b : PtMap K (iterLoop L 2 K))
    (hb : L.H.IsWE b.map) : OmegaSpectrum L :=
  ⟨pLevel L K, pMap L b, pWE L hb⟩

theorem iterTwo (L : LoopSystem) (K : PtSpace L.H) (k : Nat) :
    iterLoop L k (iterLoop L 2 K) = iterLoop L (2 + k) K := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg L.loop ih

theorem period (L : LoopSystem) {K : PtSpace L.H} {b : PtMap K (iterLoop L 2 K)}
    (hb : L.H.IsWE b.map) (m : Int) :
    HasEquiv (stablePi L (periodic L b hb) m) (stablePi L (periodic L b hb) (m + 2)) := by
  cases m with
  | ofNat k =>
    change HasEquiv (homotopySet L k K) (homotopySet L (k + 2) K)
    change HasEquiv (L.H.pi0 (iterLoop L k K).space) (L.H.pi0 (iterLoop L (k + 2) K).space)
    rw [Nat.add_comm k 2, ← iterTwo]
    obtain ⟨g, hl, hr⟩ := L.H.pi0_we (loopWE L k b hb)
    exact ⟨_, g, hl, hr⟩
  | negSucc k =>
    match k with
    | 0 => exact refl _
    | 1 => exact refl _
    | n + 2 =>
      rw [show Int.negSucc (n + 2) + 2 = Int.negSucc n by omega]
      exact refl _

theorem evenLevel (L : LoopSystem) (K : PtSpace L.H) (j : Nat) :
    pLevel L K (2 * j) = K := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [Nat.mul_succ, pLevel] using ih

theorem oddLevel (L : LoopSystem) (K : PtSpace L.H) (j : Nat) :
    pLevel L K (2 * j + 1) = L.loop K := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
    exact ih

theorem periodicCompare {G F : Int → Type}
    (hg : ∀ m, HasEquiv (G m) (G (m + 2))) (hf : ∀ m, HasEquiv (F m) (F (m + 2)))
    (h0 : HasEquiv (G 0) (F 0)) (h1 : HasEquiv (G 1) (F 1)) (m : Int) :
    HasEquiv (G m) (F m) := by
  have h : ∀ m : Int, HasEquiv (G m) (F m) ∧ HasEquiv (G (m + 1)) (F (m + 1)) := by
    intro m
    refine Int.inductionOn' (motive := fun m => HasEquiv (G m) (F m) ∧
      HasEquiv (G (m + 1)) (F (m + 1))) m 0 ⟨h0, h1⟩ ?_ ?_
    · intro n _ ih
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by omega]
      exact chain (flip (hg n)) (chain ih.1 (hf n))
    · intro n _ ih
      have he : n - 1 + 2 = n + 1 := by omega
      have he' : n - 1 + 1 = n := by omega
      exact ⟨chain (hg (n - 1)) (chain (he.symm ▸ ih.2) (flip (hf (n - 1)))),
        he'.symm ▸ ih.1⟩
  exact (h m).1

inductive Code where
  | one
  | two
  | pair : Code → Code → Code
  | opt : Code → Code

def Val : Code → Type
  | .one => Unit
  | .two => Bool
  | .pair X Y => Val X × Val Y
  | .opt X => Option (Val X)

def base : (X : Code) → Val X
  | .one => ()
  | .two => false
  | .pair X Y => (base X, base Y)
  | .opt _ => none

def graded : HomotopySpaceCat where
  Space := Nat → Code
  Map X Y := ∀ k, Val (X k) → Val (Y k)
  id _ _ x := x
  comp f g k x := g k (f k x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsWE f := ∀ k, IsBijective (f k)
  we_id _ _ := ⟨id, fun _ => rfl, fun _ => rfl⟩
  we_comp hf hg k := by
    obtain ⟨f', fl, fr⟩ := hf k
    obtain ⟨g', gl, gr⟩ := hg k
    exact ⟨fun x => f' (g' x), fun x => by simp only [gl, fl], fun x => by simp only [fr, gr]⟩
  we_two_of_three_left := by
    intro X Y Z f g hg hfg k
    obtain ⟨g', gl, gr⟩ := hg k
    obtain ⟨h', hl, hr⟩ := hfg k
    exact ⟨fun y => h' (g k y), hl, fun y => by simpa only [gl] using congrArg g' (hr (g k y))⟩
  we_two_of_three_right := by
    intro X Y Z f g hf hfg k
    obtain ⟨f', fl, fr⟩ := hf k
    obtain ⟨h', hl, hr⟩ := hfg k
    exact ⟨fun z => f k (h' z), fun y => by simpa only [fr] using congrArg (f k) (hl (f' y)), hr⟩
  pt _ := .one
  toPt _ _ _ := ()
  toPt_unique _ _ := by funext k x; exact @Subsingleton.elim Unit inferInstance _ _
  prod X Y k := .pair (X k) (Y k)
  fst _ _ _ x := x.1
  snd _ _ _ x := x.2
  pair f g k x := (f k x, g k x)
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_unique _ _ h₁ h₂ := by
    funext k x
    exact Prod.ext (congrFun (congrFun h₁ k) x) (congrFun (congrFun h₂ k) x)
  addDisjointPt X k := .opt (X k)
  disjointMap f k := Option.map (f k)
  disjointMap_id _ := by funext k x; cases x <;> rfl
  disjointMap_comp _ _ := by funext k x; cases x <;> rfl
  disjointInl _ _ := some
  disjointBase _ _ _ := none
  disjointRec f p k x := x.elim (p k ()) (f k)
  disjointRec_inl _ _ := rfl
  disjointRec_base _ _ := by funext k x; cases x; rfl
  disjointRec_unique _ _ hl hr := by
    funext k x
    cases x with
    | none => exact congrFun (congrFun hr k) ()
    | some x => exact congrFun (congrFun hl k) x
  pi0 X := Val (X 0)
  pi0_map f := f 0
  pi0_map_id _ _ := rfl
  pi0_map_comp _ _ _ := rfl
  pi0_we h := h 0
  pi0_pt := refl _
  pi0_disjoint _ := refl _

def shift : LoopSystem where
  H := graded
  loop X := ⟨fun k => X.space (k + 1), fun k => X.base (k + 1)⟩
  loopMap f := ⟨fun k => f.map (k + 1), by
    funext k
    exact congrFun f.preserves_base (k + 1)⟩
  loopMap_id _ := rfl
  loopMap_comp _ _ := rfl
  loop_preserves_we _ h k := h (k + 1)

def simpleGamma : GammaSpace graded where
  obj _ := graded.pt
  map _ := graded.id _
  map_id _ := rfl
  map_comp _ _ := rfl

theorem terminalVals (n k : Nat) : Subsingleton (Val (iterProd graded graded.pt n k)) := by
  induction n with
  | zero => exact inferInstanceAs (Subsingleton Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Subsingleton (Unit × Val (iterProd graded graded.pt n k)))

theorem simpleSpecial : IsSpecial simpleGamma := by
  intro n k
  letI := terminalVals n k
  exact ⟨fun _ => (), fun _ => rfl, fun y => @Subsingleton.elim
    (Val (iterProd graded graded.pt n k)) inferInstance _ y⟩

def levels : Nat → Nat → Code
  | 0, _ => .two
  | _ + 1, 0 => .one
  | n + 1, k + 1 => levels n k

def concreteLevel (n : Nat) : PtSpace graded :=
  ⟨levels n, fun k _ => base (levels n k)⟩

def concrete : PosOmegaSpectrum shift where
  level := concreteLevel
  structMap n := ptId (concreteLevel n)
  isPosOmega n _ := graded.we_id _

def concreteBott : BottPeriodicityData shift concrete :=
  ⟨ptId (concreteLevel 0), graded.we_id _⟩

end OMA.P_mo_256732

open OMA.P_mo_256732

theorem OMA.solution : type_of% @OMA.S_mo_256732.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H A
    refine ⟨?_, ?_, disjointFails⟩
    · intro h
      let x : H.Map H.pt (A.obj 0) := h.symm ▸ H.id H.pt
      exact ⟨point A x, fun _ => rfl, fun _ => HEq.rfl⟩
    · intro h x y
      refine ⟨⟨point A x, fun _ => rfl, fun _ => HEq.rfl⟩, ?_⟩
      intro n u
      obtain ⟨e⟩ := unpack (connected h)
      have hh : H.pi0_map x u = H.pi0_map y u := e.injective (Subsingleton.elim _ _)
      rw [H.pi0_map_comp, H.pi0_map_comp, hh]
  · intro L E B
    refine ⟨completed L E, periodic L B.bottMap B.bott_we, fun _ => refl _, period L B.bott_we,
      ?_, ?_, fun h k => h (k + 1) (by omega), ?_, ?_⟩
    · intro j
      change HasEquiv (L.H.pi0 (pLevel L _ ((2 * j + 1) + 1)).space) _
      rw [show (2 * j + 1) + 1 = 2 * (j + 1) by omega, evenLevel]
      exact refl _
    · intro j
      change HasEquiv (L.H.pi0 (pLevel L _ (2 * j + 1)).space) _
      rw [oddLevel]
      exact refl _
    · intro F hf h0 h1
      exact periodicCompare hf (period L B.bott_we) h0 h1
    · intro f hf k
      exact L.H.pi0_we (loopWE L k (f.levelMap 0) hf)
  · refine ⟨shift, simpleGamma, concrete, concreteBott, periodic shift concreteBott.bottMap concreteBott.bott_we,
      rfl, simpleSpecial, disjointFails simpleSpecial, ?_, period shift concreteBott.bott_we, ?_, ?_⟩
    · intro n hn
      cases n with
      | zero => omega
      | succ n => exact refl _
    · exact ⟨false, true, Bool.false_ne_true⟩
    · exact ⟨false, true, Bool.false_ne_true⟩
