import OMAStatements.S_mo_313069
import Mathlib

open OMA.S_mo_313069

namespace Enveloping

variable {R : Type} {r : CommRingData R}

local instance group (M : RModule r) : AddCommGroup M.Carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_comm := M.add_comm
  add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
  neg_add_cancel := M.add_left_neg
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)

private lemma plus (M : RModule r) (x y : M.Carrier) : M.add x y = x + y := rfl
private lemma minus (M : RModule r) (x : M.Carrier) : M.neg x = -x := rfl
private lemma nul (M : RModule r) : M.zero = 0 := rfl

variable {M N : RModule r}

private lemma negMap (f : M.Carrier → N.Carrier)
    (h : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : M.Carrier) :
    f (M.neg x) = N.neg (f x) :=
  map_neg (AddMonoidHom.mk' f h) x

private lemma zeroMap (f : RLinearMap M N) : f.toFun M.zero = N.zero :=
  map_zero (AddMonoidHom.mk' f.toFun f.map_add)

variable (A : A3Alg r)

private lemma structureL : IsL3Structure A.mod (symL2 A) (symL3 A) := by
  have n2l (x y) : A.mu2 (A.mod.neg x) y = A.mod.neg (A.mu2 x y) :=
    negMap (fun t => A.mu2 t y) (fun u v => A.mu2_add_left u v y) x
  have n2r (x y) : A.mu2 x (A.mod.neg y) = A.mod.neg (A.mu2 x y) :=
    negMap _ (A.mu2_add_right x) y
  have n31 (x y z) : A.mu3 (A.mod.neg x) y z = A.mod.neg (A.mu3 x y z) :=
    negMap (fun t => A.mu3 t y z) (fun u v => A.mu3_add_1 u v y z) x
  have n32 (x y z) : A.mu3 x (A.mod.neg y) z = A.mod.neg (A.mu3 x y z) :=
    negMap (fun t => A.mu3 x t z) (fun u v => A.mu3_add_2 x u v z) y
  have n33 (x y z) : A.mu3 x y (A.mod.neg z) = A.mod.neg (A.mu3 x y z) :=
    negMap _ (A.mu3_add_3 x y) z
  have ns (s x) : A.mod.smul s (A.mod.neg x) = A.mod.neg (A.mod.smul s x) :=
    negMap _ (A.mod.smul_add s) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_15 =>
    intro a b c d
    let S := fun x y z w =>
      A.mod.add (A.mod.add (A.mod.add
        (A.mod.sub (A.mu2 (A.mu3 x y z) w) (A.mu3 (A.mu2 x y) z w))
        (A.mu3 x (A.mu2 y z) w)) (A.mod.neg (A.mu3 x y (A.mu2 z w))))
        (A.mu2 x (A.mu3 y z w))
    have hS : ∀ x y z w, S x y z w = 0 := A.stasheff4
    let T := fun x y z w => S x y z w - S x z y w + S y z x w - S y x z w +
      S z x y w - S z y x w
    have h : T a b c d - T a b d c + T a c d b - T b c d a = A.mod.zero := by
      simp only [T, hS, nul, sub_self, add_zero]
    rw [← h]
    simp only [symL2, symL3, T, S, RModule.sub, A.mu2_add_left, A.mu2_add_right,
      A.mu3_add_1, A.mu3_add_2, A.mu3_add_3, n2l, n2r, n31, n32, n33]
    simp only [plus, minus]
    grind only
  all_goals
    intros
    simp only [symL2, symL3, RModule.sub, A.mu2_add_left, A.mu2_add_right,
      A.mu3_add_1, A.mu3_add_2, A.mu3_add_3, n2l, n2r, A.mu2_assoc,
      A.mu2_smul_left, A.mu2_smul_right, A.mu3_smul_1, A.mu3_smul_2,
      A.mu3_smul_3, A.mod.smul_add, ns]
  all_goals
    simp only [plus, minus, nul]
    abel

variable {A} {B : A3Alg r}

private lemma mapTwo (g : A3Hom A B) (x y : A.mod.Carrier) :
    g.toLinear.toFun (symL2 A x y) = symL2 B (g.toLinear.toFun x) (g.toLinear.toFun y) := by
  simp only [symL2, RModule.sub, g.toLinear.map_add, negMap _ g.toLinear.map_add, g.map_mu2]

private lemma mapThree (g : A3Hom A B) (x y z : A.mod.Carrier) :
    g.toLinear.toFun (symL3 A x y z) =
      symL3 B (g.toLinear.toFun x) (g.toLinear.toFun y) (g.toLinear.toFun z) := by
  simp only [symL3, RModule.sub, g.toLinear.map_add, negMap _ g.toLinear.map_add, g.map_mu3]

variable {L : L3Alg r} {η : RLinearMap L.mod A.mod}

private def post (η : RLinearMap L.mod A.mod) (g : A3Hom A B) : RLinearMap L.mod B.mod where
  toFun x := g.toLinear.toFun (η.toFun x)
  map_add x y := by rw [η.map_add, g.toLinear.map_add]
  map_smul s x := by rw [η.map_smul, g.toLinear.map_smul]

private lemma postHom (h : IsL3HomToSym L A η) (g : A3Hom A B) :
    IsL3HomToSym L B (post η g) := by
  constructor <;> intros <;> simp only [post, h.1, h.2, mapTwo, mapThree]

private lemma unique (h : IsUniversalEnvelopingA3 L A η) (f g : A3Hom A B)
    (e : ∀ x, f.toLinear.toFun (η.toFun x) = g.toLinear.toFun (η.toFun x)) :
    ∀ a, f.toLinear.toFun a = g.toLinear.toFun a := by
  obtain ⟨k, _, hk⟩ := h.2 B (post η g) (postHom h.1 g)
  exact fun a => (hk f e a).trans (hk g (fun _ => rfl) a).symm

private def sumMap (f g : RLinearMap M N) : RLinearMap M N where
  toFun x := N.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add]
    simp only [plus]
    abel
  map_smul s x := by rw [f.map_smul, g.map_smul, N.smul_add]

private lemma diagonal (h : IsL3HomToSym L A η) {i j : A3Hom A B}
    (m : SatisfiesMixedRelations i j) :
    IsL3HomToSym L B (sumMap (post η i) (post η j)) := by
  obtain ⟨a, b, _, _, _, _, c, d, e, _⟩ := structureL B
  have hi := postHom h i
  have hj := postHom h j
  have rev (x y) : symL2 B (j.toLinear.toFun y) (i.toLinear.toFun x) = B.mod.zero := by
    have H := m.1 x y
    simp only [symL2, RModule.sub, plus, minus, nul] at H ⊢
    grind only
  have cyc (x y z) : symL3 B x y z = symL3 B y z x := by
    simp only [symL3, RModule.sub, plus, minus]
    abel
  constructor
  · intro x y
    simp only [sumMap, hi.1, hj.1, a, b]
    simp only [post, m.1, rev]
    simp only [plus, nul, add_zero, zero_add]
  · intro x y z
    simp only [sumMap, hi.2, hj.2, c, d, e]
    simp only [post, m.2.1, m.2.2]
    rw [cyc (i.toLinear.toFun _) (j.toLinear.toFun _) (i.toLinear.toFun _),
      cyc (j.toLinear.toFun _) (i.toLinear.toFun _) (i.toLinear.toFun _), m.2.1,
      cyc (j.toLinear.toFun _) (i.toLinear.toFun _) (i.toLinear.toFun _), m.2.1,
      cyc (j.toLinear.toFun _) (i.toLinear.toFun _) (j.toLinear.toFun _), m.2.2,
      cyc (j.toLinear.toFun _) (j.toLinear.toFun _) (i.toLinear.toFun _),
      cyc (j.toLinear.toFun _) (i.toLinear.toFun _) (j.toLinear.toFun _), m.2.2]
    simp only [plus, nul, add_zero, zero_add]


private abbrev Z5 := ℤ × ℤ × ℤ × ℤ × ℤ

private def five : RModule ringInt where
  Carrier := Z5
  zero := (0, 0, 0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1,
    x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2)
  smul s x := (s * x.1, s * x.2.1, s * x.2.2.1, s * x.2.2.2.1, s * x.2.2.2.2)
  add_assoc := by intros; simp only [Int.add_assoc]
  zero_add := by intros; simp only [Int.zero_add]
  add_comm := by intros; simp only [Int.add_comm]
  add_left_neg := by intros; simp only [Int.add_left_neg]
  smul_add := by intros; simp only [Int.mul_add]
  add_smul := by intros; simp only [Int.add_mul]
  mul_smul := by intros; simp only [Int.mul_assoc]
  one_smul := by intros; simp only [Int.one_mul]

private def testAlg : A3Alg ringInt where
  mod := five
  mu2 _ _ := (0, 0, 0, 0, 0)
  mu3 x y z := (0, 0, x.1 * y.1 * z.2.1, x.1 * y.2.1 * z.1, x.2.1 * y.1 * z.1)
  mu2_add_left := fun _ _ _ => rfl
  mu2_add_right := fun _ _ _ => rfl
  mu2_smul_left := by intros; simp [five]
  mu2_smul_right := by intros; simp [five]
  mu3_add_1 := by intros; simp [five, add_mul]
  mu3_add_2 := by intros; simp [five, mul_add, add_mul]
  mu3_add_3 := by intros; simp [five, mul_add]
  mu3_smul_1 := by intros; simp [five, mul_assoc]
  mu3_smul_2 := by intros; simp [five, mul_left_comm, mul_comm]
  mu3_smul_3 := by intros; simp [five, mul_left_comm, mul_comm]
  mu2_assoc := fun _ _ _ => rfl
  stasheff4 := by intros; simp [RModule.sub, five]

private def first : A3Hom trivA3Z testAlg where
  toLinear :=
    { toFun := fun n => (n, 0, 0, 0, 0)
      map_add := fun _ _ => rfl
      map_smul := by intros; simp [testAlg, five] }
  map_mu2 := fun _ _ => rfl
  map_mu3 := by intros; simp [testAlg]; rfl

private def second : A3Hom trivA3Z testAlg where
  toLinear :=
    { toFun := fun n => (0, n, 0, 0, 0)
      map_add := fun _ _ => rfl
      map_smul := by intros; simp [testAlg, five] }
  map_mu2 := fun _ _ => rfl
  map_mu3 := by intros; simp [testAlg]; rfl

private lemma mixed : SatisfiesMixedRelations first second := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  all_goals
    intros
    simp [symL3, RModule.sub, first, second, testAlg, five, trivA3Z, trivZMod,
      mul_comm, mul_left_comm]

private lemma obstruction (V : RModule ringInt) (x y z u v : V.Carrier)
    (I : ∀ a b c d e : ℤ,
      V.add (V.add (V.add (V.add (V.smul a x) (V.smul b y))
        (V.smul c z)) (V.smul d u)) (V.smul e v) = V.zero →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) :
    ¬ ∃ (f : RLinearMap V z4Mod), ∀ s t, f.toFun s = f.toFun t → s = t := by
  rintro ⟨f, hf⟩
  let w : Fin 5 → ℤ × ℤ × ℤ × ℤ := ![f.toFun x, f.toFun y, f.toFun z, f.toFun u, f.toFun v]
  have hw : LinearIndependent ℤ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have H := I (g 0) (g 1) (g 2) (g 3) (g 4) (by
      apply hf
      simp only [f.map_add, f.map_smul, zeroMap]
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        ← add_assoc] at hg
      exact hg)
    intro k
    fin_cases k
    · exact H.1
    · exact H.2.1
    · exact H.2.2.1
    · exact H.2.2.2.1
    · exact H.2.2.2.2
  have le := hw.fintype_card_le_finrank
  simp [Module.finrank_prod] at le

private lemma chooseInt (n k : ℕ) : binom n k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k => rw [binom, Nat.choose_succ_succ, Nat.cast_add, ih, ih]

private def W (i j : ℕ) := binom (i + j) i

private lemma wLeft (j : ℕ) : W 0 j = 1 := by simp [W, chooseInt]
private lemma wRight (i : ℕ) : W i 0 = 1 := by simp [W, chooseInt]

private lemma pascal (i j : ℕ) : W (i+1) (j+1) = W i (j+1) + W (i+1) j := by
  unfold W
  rw [show i+1+(j+1) = (i+(j+1))+1 by omega, binom, show i+(j+1) = i+1+j by omega]

private lemma coassoc (i j k : ℕ) :
    W (i+j) k * W i j = W i (j+k) * W j k := by
  have h := Nat.choose_mul (n := i+j+k) (Nat.le_add_right i j)
  rw [show i+j+k-i = j+k by omega, Nat.add_sub_cancel_left, Nat.add_assoc] at h
  simp only [W, chooseInt, Nat.add_assoc]
  exact_mod_cast h

private lemma sumEq {n : ℕ} {f g : ℕ → ℤ}
    (h : ∀ i, i ≤ n → f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [sumFin, sumFin, ih (fun i hi => h i (by omega)), h _ le_rfl]

private lemma sumAdd (n : ℕ) (f g : ℕ → ℤ) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; ring

private def K (f : ℕ → ℤ) (i j a b : ℕ) :=
  W a b * W (i-a) (j-b) * f (a+b)

private def rect (f : ℕ → ℤ) (i j : ℕ) :=
  sumFin i (fun a => sumFin j (K f i j a))

private lemma step (f : ℕ → ℤ) (i j : ℕ) :
    rect f (i+1) (j+1) = rect f i (j+1) + rect f (i+1) j +
      W (i+1) (j+1) * f (i+1+(j+1)) := by
  have inside :
      sumFin i (fun a => sumFin j (K f (i+1) (j+1) a)) =
      sumFin i (fun a => sumFin j (K f i (j+1) a)) +
      sumFin i (fun a => sumFin j (K f (i+1) j a)) := by
    rw [← sumAdd]
    apply sumEq
    intro a ha
    rw [← sumAdd]
    apply sumEq
    intro b hb
    unfold K
    rw [show i+1-a = i-a+1 by omega, show j+1-b = j-b+1 by omega, pascal]
    ring
  simp only [rect, sumFin, sumAdd]
  rw [inside]
  unfold K
  simp only [Nat.sub_self, wLeft, wRight, mul_one]
  ring

private lemma rectangle (f : ℕ → ℤ) (i j : ℕ) :
    rect f i j = W i j * sumFin (i+j) f := by
  induction i generalizing j with
  | zero =>
    unfold rect K
    simp [sumFin, wLeft]
  | succ i hi =>
    induction j with
    | zero => simp [rect, sumFin, K, wRight]
    | succ j hj =>
      rw [step, hi, hj, pascal, show i+(j+1) = i+1+j by omega,
        show i+1+(j+1) = (i+1+j)+1 by omega, sumFin]
      ring

private lemma compatible (p q : ℕ → ℤ) (i j : ℕ) :
    polyDelta (polyMul p q) i j = polyTensorMul (polyDelta p) (polyDelta q) i j := by
  change W i j * sumFin (i+j) (fun k => p k * q (i+j-k)) = _
  rw [← rectangle]
  unfold rect polyTensorMul
  apply sumEq
  intro a ha
  apply sumEq
  intro b hb
  simp only [K, W, polyDelta]
  rw [show i+j-(a+b) = i-a+(j-b) by omega]
  ring

end Enveloping

open Enveloping

theorem OMA.solution : type_of% @OMA.S_mo_313069.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R r A
    exact ⟨structureL A, fun _ g => ⟨mapTwo g, mapThree g⟩⟩
  · intro R r L U η P i j h box
    obtain ⟨D, gen, uniq⟩ := h.2 P _ (diagonal h.1 box.1)
    dsimp only [sumMap, post] at gen uniq
    refine ⟨D, gen, uniq, ?_, ?_⟩
    · intro t ti tj
      apply uniq
      intro x
      simp only [A3Hom.comp, gen, t.toLinear.map_add, ti, tj]
      exact P.mod.add_comm _ _
    · intro f g fi fj gi gj
      constructor
      · apply unique h
        intro x
        simp only [A3Hom.comp, A3Hom.id, gen, f.toLinear.map_add, fi, fj]
        rw [U.mod.add_comm, U.mod.zero_add]
      · apply unique h
        intro x
        simp only [A3Hom.comp, A3Hom.id, gen, g.toLinear.map_add, gi, gj, U.mod.zero_add]
  · intro R r L U η P i j Q a b c D ab bc l t h _ _ gen ab₁ ab₂ bc₁ bc₂ l₁ l₂ t₁ t₂
    apply unique h
    intro x
    simp only [A3Hom.comp, gen, l.toLinear.map_add, t.toLinear.map_add,
      l₁, l₂, t₁, t₂, ab.toLinear.map_add, bc.toLinear.map_add, ab₁, ab₂, bc₁, bc₂,
      Q.mod.add_assoc]
  · intro P i j box
    let x := i.toLinear.toFun 1
    let y := j.toLinear.toFun 1
    refine (fun h => And.intro h (obstruction P.mod x y (P.mu3 x x y)
      (P.mu3 x y x) (P.mu3 y x x) h)) ?_
    obtain ⟨f, ⟨fi, fj⟩, _⟩ := box.2 testAlg first second mixed
    intro a b c d e he
    have H := congrArg f.toLinear.toFun he
    simp only [x, y, f.toLinear.map_add, f.toLinear.map_smul, f.map_mu3, fi, fj, zeroMap] at H
    simpa [first, second, testAlg, five, trivA3Z, trivZMod] using H
  · intro p q
    refine ⟨?_, ?_, ?_, compatible p q⟩
    · intro i j k
      have h := coassoc i j k
      unfold W at h
      unfold polyDelta
      rw [← mul_assoc, ← mul_assoc, mul_comm (binom (i+j) i) (binom (i+j+k) (i+j)),
        mul_comm (binom (j+k) j) (binom (i+(j+k)) i), h, Nat.add_assoc]
    · intro i j
      simp only [polyDelta, chooseInt]
      rw [Nat.add_comm j i, Nat.choose_symm_add]
    · intro i
      simp [polyDelta, chooseInt, polyCounit]
