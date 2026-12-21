import OMAStatements.S_mo_361572
import Mathlib

-- Problem: mo-361572
-- Upstream: https://mathoverflow.net/questions/361572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P361572
open OMA.S_mo_361572

abbrev gi (G : Grp) : Group G.G :=
  letI : Mul G.G := ⟨G.mul⟩
  letI : One G.G := ⟨G.one⟩
  letI : Inv G.G := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem npow_eq (G : Grp) (g : G.G) (n : ℕ) :
    G.npow g n = (letI := gi G; g ^ n) := by
  letI := gi G
  induction n with
  | zero => exact (pow_zero g).symm
  | succ k ih =>
    show G.mul g (G.npow g k) = g ^ (k + 1)
    rw [ih, pow_succ']; rfl

theorem zpow_eq (G : Grp) (g : G.G) (n : ℤ) :
    G.zpow g n = (letI := gi G; g ^ n) := by
  letI := gi G
  cases n with
  | ofNat k =>
    show G.npow g k = g ^ (Int.ofNat k)
    rw [npow_eq]; exact (zpow_natCast g k).symm
  | negSucc k =>
    show G.inv (G.npow g (k + 1)) = g ^ (Int.negSucc k)
    rw [npow_eq, zpow_negSucc]; rfl

def negOne : SL2IntMat := ⟨-1, 0, 0, -1, by decide⟩
def W0 : TorusBundleOverPuncturedTorus := ⟨sl2IntOne, negOne, by rfl⟩

section abs
variable {H : Type} [Group H]

def ev (A B : H) : List SignedGen2 → H
  | [] => 1
  | (Gen2.a, true) :: r => A * ev A B r
  | (Gen2.a, false) :: r => A⁻¹ * ev A B r
  | (Gen2.b, true) :: r => B * ev A B r
  | (Gen2.b, false) :: r => B⁻¹ * ev A B r

theorem ev_red (A B : H) (x : SignedGen2) (w : List SignedGen2) :
    ev A B (reduceCons x w) = ev A B (x :: w) := by
  cases w with
  | nil => rfl
  | cons y r =>
    simp only [reduceCons]
    split
    · rename_i h
      rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
      cases gx <;> cases gy <;> cases sx <;> cases sy <;>
        first
        | (exact absurd h (by decide))
        | simp [ev]
    · rfl

theorem ev_cons (A B : H) (x : SignedGen2) (w : List SignedGen2) :
    ev A B (x :: w) = ev A B [x] * ev A B w := by
  rcases x with ⟨g, s⟩
  cases g <;> cases s <;> simp [ev]

theorem ev_act (A B : H) (u : List SignedGen2) (v : ReducedWord2) :
    ev A B (actRawWord u v).word = ev A B u * ev A B v.word := by
  induction u with
  | nil => simp [ev, actRawWord]
  | cons x xs ih =>
    show ev A B (reduceCons x (actRawWord xs v).word) = _
    rw [ev_red, ev_cons, ih, ev_cons A B x xs, mul_assoc]

def PP (Y Z : H) (v : ℤ × ℤ) : H := Y ^ v.1 * Z ^ v.2

theorem PP_add (Y Z : H) (h : Commute Y Z) (v w : ℤ × ℤ) :
    PP Y Z (v.1 + w.1, v.2 + w.2) = PP Y Z v * PP Y Z w := by
  have h1 : Y ^ w.1 * Z ^ v.2 = Z ^ v.2 * Y ^ w.1 := h.zpow_zpow _ _
  simp only [PP, zpow_add]
  rw [mul_assoc, mul_assoc, ← mul_assoc (Y ^ w.1), h1, mul_assoc]

theorem PP_neg (g Y Z : H) (hY : SemiconjBy g Y Y⁻¹) (hZ : SemiconjBy g Z Z⁻¹) (v : ℤ × ℤ) :
    g * PP Y Z v = PP Y Z (-v.1, -v.2) * g := by
  have h := (hY.zpow_right v.1).mul_right (hZ.zpow_right v.2)
  rw [inv_zpow', inv_zpow'] at h
  exact h

theorem semi_inv (g Y : H) (h : SemiconjBy g Y Y⁻¹) : SemiconjBy g⁻¹ Y Y⁻¹ := by
  have := h.inv_symm_left.inv_right
  rwa [inv_inv] at this

theorem act_mul (M N : SL2IntMat) (v : ℤ × ℤ) :
    sl2IntAct (sl2IntMul M N) v = sl2IntAct M (sl2IntAct N v) := by
  simp only [sl2IntAct, sl2IntMul, Prod.mk.injEq]
  constructor <;> ring

theorem ev_PP (A B Y Z : H) (hAY : Commute A Y) (hAZ : Commute A Z)
    (hBY : SemiconjBy B Y Y⁻¹) (hBZ : SemiconjBy B Z Z⁻¹) (w : List SignedGen2) (v : ℤ × ℤ) :
    ev A B w * PP Y Z v = PP Y Z (sl2IntAct (monodromyWord W0 w) v) * ev A B w := by
  induction w with
  | nil => simp [ev, monodromyWord, sl2IntAct, sl2IntOne]
  | cons x xs ih =>
    have h1 : ∀ t : ℤ × ℤ, sl2IntAct sl2IntOne t = t := by
      intro t; simp [sl2IntAct, sl2IntOne]
    have h2 : ∀ t : ℤ × ℤ, sl2IntAct (sl2IntInv sl2IntOne) t = t := by
      intro t; simp [sl2IntAct, sl2IntOne, sl2IntInv]
    have h3 : ∀ t : ℤ × ℤ, sl2IntAct negOne t = (-t.1, -t.2) := by
      intro t; simp [sl2IntAct, negOne]
    have h4 : ∀ t : ℤ × ℤ, sl2IntAct (sl2IntInv negOne) t = (-t.1, -t.2) := by
      intro t; simp [sl2IntAct, negOne, sl2IntInv]
    have c1 : ∀ t, A * PP Y Z t = PP Y Z t * A := fun t =>
      (hAY.zpow_right t.1).mul_right (hAZ.zpow_right t.2)
    have c2 : ∀ t, A⁻¹ * PP Y Z t = PP Y Z t * A⁻¹ := fun t =>
      (hAY.inv_left.zpow_right t.1).mul_right (hAZ.inv_left.zpow_right t.2)
    have c3 := PP_neg B Y Z hBY hBZ
    have c4 := PP_neg B⁻¹ Y Z (semi_inv _ _ hBY) (semi_inv _ _ hBZ)
    rcases x with ⟨g, s⟩
    cases g <;> cases s <;> simp only [ev, monodromyWord, W0, act_mul] at ih ⊢ <;>
      rw [mul_assoc, ih, ← mul_assoc]
    · rw [h2, c2, mul_assoc]
    · rw [h1, c1, mul_assoc]
    · rw [h4, c4, mul_assoc]
    · rw [h3, c3, mul_assoc]

theorem ev_mul (A B Y Z : H) (hAY : Commute A Y) (hAZ : Commute A Z) (hYZ : Commute Y Z)
    (hBY : SemiconjBy B Y Y⁻¹) (hBZ : SemiconjBy B Z Z⁻¹) (v v' : ℤ × ℤ) (w w' : ReducedWord2) :
    PP Y Z (v.1 + (sl2IntAct (monodromyWord W0 w.word) v').1,
      v.2 + (sl2IntAct (monodromyWord W0 w.word) v').2) * ev A B (actRawWord w.word w').word =
    PP Y Z v * ev A B w.word * (PP Y Z v' * ev A B w'.word) := by
  rw [PP_add Y Z hYZ, ev_act]
  have := ev_PP A B Y Z hAY hAZ hBY hBZ w.word v'
  simp only [mul_assoc]
  rw [← mul_assoc (ev A B w.word), this, mul_assoc]

theorem key (A B X Y Z : H) (hAY : Commute A Y) (hAZ : Commute A Z) (hYZ : Commute Y Z)
    (hBY : SemiconjBy B Y Y⁻¹) (hBZ : SemiconjBy B Z Z⁻¹) (hBA : SemiconjBy B A A⁻¹)
    (hX : A * A = X) :
    ∃ f : (pi1W W0).G → H, (∀ p q, f ((pi1W W0).mul p q) = f p * f q) ∧
      (∀ k1 k2 k3 : ℤ, f ((boundaryIncl W0).toFun (k1, k2, k3)) = X ^ k1 * Y ^ k2 * Z ^ k3) ∧
      f ((0, 0), genA) = A ∧ f ((0, 0), genB) = B := by
  refine ⟨fun p => PP Y Z p.1 * ev A B p.2.word, ?_, ?_, ?_, ?_⟩
  · rintro ⟨v, w⟩ ⟨v', w'⟩
    exact ev_mul A B Y Z hAY hAZ hYZ hBY hBZ v v' w w'
  · intro k1 k2 k3
    letI := gi FreeGroup2
    let F : FreeGroup2.G →* H := MonoidHom.mk' (fun w => ev A B w.word) (fun u v => ev_act A B u.word v)
    show PP Y Z (k2, k3) * F (FreeGroup2.zpow boundaryLoopF2 k1) = _
    rw [zpow_eq, map_zpow]
    have hc : F boundaryLoopF2 = X := by
      show ev A B [(Gen2.a, true), (Gen2.b, true), (Gen2.a, false), (Gen2.b, false)] = X
      simp only [ev, mul_one]
      have h5 : B * A⁻¹ = A * B := by
        have := hBA.inv_right; rwa [inv_inv] at this
      rw [← mul_assoc B, h5, mul_assoc, mul_inv_cancel, mul_one, hX]
    rw [hc]
    have cY : Commute X Y := hX ▸ hAY.mul_left hAY
    have cZ : Commute X Z := hX ▸ hAZ.mul_left hAZ
    have := ((cY.zpow_zpow k1 k2).mul_right (cZ.zpow_zpow k1 k3)).eq
    simp only [PP]
    rw [← this, mul_assoc]
  · simp [PP, ev, genA]
  · simp [PP, ev, genB]
end abs

abbrev ci (R : CommRingData) : CommRing R.R where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_zero := fun a => (R.add_comm a R.zero).trans (R.zero_add a)
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one := fun a => (R.mul_comm a R.one).trans (R.one_mul a)
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    have h1 := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h1
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    rw [R.mul_comm, ← h2]
  mul_zero := fun a => by
    show R.mul a R.zero = R.zero
    have h1 := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h1
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm
  nsmul := @nsmulRec R.R ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec R.R ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec R.R ⟨R.zero⟩ ⟨R.add⟩)

theorem ext2 {R : CommRingData} {X Y : SL2Mat R} (h1 : X.a = Y.a) (h2 : X.b = Y.b)
    (h3 : X.c = Y.c) (h4 : X.d = Y.d) : X = Y := by
  cases X; cases Y; cases h1; cases h2; cases h3; cases h4; rfl

def BB (R : CommRingData) : SL2Mat R where
  a := R.zero
  b := R.one
  c := R.neg R.one
  d := R.zero
  det_eq_one := by
    letI := ci R
    show (0 : R.R) * 0 + -(1 * -1) = 1
    ring

theorem dcomm (R : CommRingData) (u v : UnitElem R) :
    sl2Mul R (diagMat R u) (diagMat R v) = sl2Mul R (diagMat R v) (diagMat R u) := by
  letI := ci R
  apply ext2
  · show u.val * v.val + 0 * 0 = v.val * u.val + 0 * 0
    ring
  · show u.val * 0 + 0 * v.inv = v.val * 0 + 0 * u.inv
    ring
  · show 0 * v.val + u.inv * 0 = 0 * u.val + v.inv * 0
    ring
  · show 0 * 0 + u.inv * v.inv = 0 * 0 + v.inv * u.inv
    ring

theorem bconj (R : CommRingData) (u : UnitElem R) :
    sl2Mul R (BB R) (diagMat R u) = sl2Mul R (sl2Inv R (diagMat R u)) (BB R) := by
  letI := ci R
  apply ext2
  · show 0 * u.val + 1 * 0 = u.inv * 0 + -0 * -1
    ring
  · show 0 * 0 + 1 * u.inv = u.inv * 1 + -0 * 0
    ring
  · show -1 * u.val + 0 * 0 = -0 * 0 + u.val * -1
    ring
  · show -1 * 0 + 0 * u.inv = -0 * 1 + u.val * 0
    ring

theorem dsq (R : CommRingData) (x u : UnitElem R) (h : R.mul u.val u.val = x.val) :
    sl2Mul R (diagMat R u) (diagMat R u) = diagMat R x := by
  letI := ci R
  have h' : u.val * u.val = x.val := h
  have hu : u.val * u.inv = 1 := u.mul_inv
  have hx : x.val * x.inv = 1 := x.mul_inv
  apply ext2
  · show u.val * u.val + 0 * 0 = x.val
    rw [h']; ring
  · show u.val * 0 + 0 * u.inv = 0
    ring
  · show 0 * u.val + u.inv * 0 = 0
    ring
  · show 0 * 0 + u.inv * u.inv = x.inv
    rw [← h'] at hx
    linear_combination (-(u.inv * u.inv)) * hx + x.inv * (u.val * u.inv + 1) * hu

theorem part1 (R : CommRingData) (x y z u : UnitElem R) (h : R.mul u.val u.val = x.val) :
    ∃ ρExt : GrpHom (pi1W W0) (SL2Grp R),
      (∀ v : Z3Grp.G, ρExt.toFun ((boundaryIncl W0).toFun v) = (diagT3Rep R x y z).toFun v) ∧
      (u.val ≠ u.inv →
        (SL2Grp R).mul (ρExt.toFun ((0, 0), genA)) (ρExt.toFun ((0, 0), genB)) ≠
        (SL2Grp R).mul (ρExt.toFun ((0, 0), genB)) (ρExt.toFun ((0, 0), genA))) := by
  letI := gi (SL2Grp R)
  obtain ⟨f, hf, hb, hA, hB⟩ := key (H := (SL2Grp R).G) (diagMat R u) (BB R) (diagMat R x)
    (diagMat R y) (diagMat R z) (dcomm R u y) (dcomm R u z) (dcomm R y z)
    (bconj R y) (bconj R z) (bconj R u) (dsq R x u h)
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · rintro ⟨k1, k2, k3⟩
    refine (hb k1 k2 k3).trans ?_
    exact (congrArg₂ (SL2Grp R).mul (congrArg₂ (SL2Grp R).mul
      (zpow_eq (SL2Grp R) (diagMat R x) k1) (zpow_eq (SL2Grp R) (diagMat R y) k2))
      (zpow_eq (SL2Grp R) (diagMat R z) k3)).symm
  · intro hne he
    apply hne
    change (SL2Grp R).mul (f ((0, 0), genA)) (f ((0, 0), genB)) =
      (SL2Grp R).mul (f ((0, 0), genB)) (f ((0, 0), genA)) at he
    rw [hA, hB] at he
    have h2 : (sl2Mul R (diagMat R u) (BB R)).b = (sl2Mul R (BB R) (diagMat R u)).b :=
      congrArg SL2Mat.b he
    letI := ci R
    have h3 : u.val * 1 + 0 * 0 = 0 * 0 + 1 * u.inv := h2
    linear_combination h3

theorem part2 (A : Grp) (hA : isAbelian A) (ρ : GrpHom (pi1W W0) A) :
    ρ.toFun ((boundaryIncl W0).toFun z3e1) = A.one := by
  letI := gi A
  let a : (pi1W W0).G := ((0, 0), genA)
  let b : (pi1W W0).G := ((0, 0), genB)
  let a' : (pi1W W0).G := ((0, 0), FreeGroup2.inv genA)
  let b' : (pi1W W0).G := ((0, 0), FreeGroup2.inv genB)
  have h0 : (boundaryIncl W0).toFun z3e1 =
      (pi1W W0).mul ((pi1W W0).mul a b) ((pi1W W0).mul a' b') := by rfl
  have hm : ∀ p q, ρ.toFun ((pi1W W0).mul p q) = ρ.toFun p * ρ.toFun q := ρ.map_mul
  have h1 : ρ.toFun (pi1W W0).one = 1 := by
    have := hm (pi1W W0).one (pi1W W0).one
    rw [(pi1W W0).one_mul] at this
    exact left_eq_mul.mp this
  have ha : ρ.toFun a * ρ.toFun a' = 1 := by
    rw [← hm, ← h1]; rfl
  have hb : ρ.toFun b * ρ.toFun b' = 1 := by
    rw [← hm, ← h1]; rfl
  have hc : ρ.toFun b * ρ.toFun a' = ρ.toFun a' * ρ.toFun b := hA _ _
  rw [h0, hm, hm, hm]
  show _ = (1 : A.G)
  rw [mul_assoc, ← mul_assoc (ρ.toFun b), hc, mul_assoc, hb, mul_one, ha]

theorem eval_append {G : Grp} (φ : G.G × G.G × G.G → ℤ) (c d : BarChain3 G) :
    evalChain3Fn φ (c ++ d) = evalChain3Fn φ c + evalChain3Fn φ d := by
  induction c with
  | nil => simp [evalChain3Fn]
  | cons t r ih =>
    obtain ⟨n, t⟩ := t
    simp only [List.cons_append, evalChain3Fn, ih]; ring

theorem part3 (G : Grp) (g1 g2 g3 : G.G) (h : isBarBoundary3 G (t3Cycle G g1 g2 g3))
    (A : Grp) (ρ : GrpHom G A) (ω : AltTrilinearForm A) :
    ω.eval (ρ.toFun g1) (ρ.toFun g2) (ρ.toFun g3) = 0 := by
  obtain ⟨d, hd⟩ := h
  have h1 := hd (fun t => ω.eval (ρ.toFun t.1) (ρ.toFun t.2.1) (ρ.toFun t.2.2))
  have h2 : evalChain3Fn (fun t => ω.eval (ρ.toFun t.1) (ρ.toFun t.2.1) (ρ.toFun t.2.2))
      (barBoundary4 G d) = 0 := by
    clear h1 hd
    induction d with
    | nil => rfl
    | cons t r ih =>
      obtain ⟨n, a, b, c, e⟩ := t
      rw [barBoundary4, eval_append, ih]
      simp only [barBoundary4Gen, evalChain3Fn, ρ.map_mul, ω.add_left, ω.add_mid, ω.add_right]
      ring
  rw [h2] at h1
  simp only [t3Cycle, evalChain3Fn] at h1
  have s12 : ∀ a b c, ω.eval a b c = - ω.eval b a c := by
    intro a b c
    have := ω.alt_12 (A.mul a b) c
    rw [ω.add_left, ω.add_mid, ω.add_mid, ω.alt_12, ω.alt_12] at this
    linarith
  have s23 : ∀ a b c, ω.eval a b c = - ω.eval a c b := by
    intro a b c
    have := ω.alt_23 a (A.mul b c)
    rw [ω.add_mid, ω.add_right, ω.add_right, ω.alt_23, ω.alt_23] at this
    linarith
  generalize ρ.toFun g1 = a at *
  generalize ρ.toFun g2 = b at *
  generalize ρ.toFun g3 = c at *
  have e1 := s23 a b c
  have e2 := s12 a b c
  have e3 := s23 b a c
  have e4 := s12 a c b
  have e5 := s23 c a b
  linarith

def det3 : AltTrilinearForm Z3Grp where
  eval := fun a b c => a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1)
    + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)
  add_left := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
    simp only [Z3Grp]; ring
  add_mid := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
    simp only [Z3Grp]; ring
  add_right := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
    simp only [Z3Grp]; ring
  alt_12 := by intro a c; ring
  alt_23 := by intro a c; ring
  alt_13 := by intro a c; ring

theorem z3ab : isAbelian Z3Grp := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  exact Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))

end OMA.P361572

theorem OMA.solution : type_of% @OMA.S_mo_361572.main := by
  refine ⟨⟨OMA.P361572.W0, OMA.P361572.part1, OMA.P361572.part2⟩, ?_, OMA.P361572.z3ab,
    OMA.P361572.det3, by rfl⟩
  intro G ι h A _ ρ ω
  exact OMA.P361572.part3 G _ _ _ h A ρ ω
