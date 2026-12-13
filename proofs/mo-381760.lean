import OMAStatements.S_mo_381760
import Mathlib

open OMA.S_mo_381760
open scoped BigOperators

namespace OMA.P_mo_381760

section Algebra

variable {K : Type*} [CommRing K] {m : ℕ}
variable {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}

lemma sub_of_add {A B : Type*} [AddGroup A] [AddGroup B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  have hz := h (x - y) y
  rw [sub_add_cancel] at hz
  exact eq_sub_of_add_eq hz.symm

lemma zero_of_add {A B : Type*} [AddGroup A] [AddGroup B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  simpa using (add_left_cancel (show f 0 + f 0 = f 0 + 0 by simpa using (h 0 0).symm))

lemma anti (h : isLieAlgebra br) (x y : Fin m → K) : br x y = -br y x := by
  have e := h.2.1 (x + y)
  simp only [(h.1.1 _).1, (h.1.2 _).1, h.2.1, zero_add, add_zero] at e
  rw [add_comm] at e
  exact eq_neg_of_add_eq_zero_left e

lemma normalLie (h : isLieAlgebra br) (q : isNormalMod br φ) :
    isLieAlgebra (modBracket br φ) ∧ (∀ x y z, φ (modBracket br φ x y) z = 0) := by
  have ba := fun x => (h.1.1 x).1
  have bb (x u v : Fin m → K) : br (u + v) x = br u x + br v x := (h.1.2 x).1 u v
  have bs (x u v : Fin m → K) : br (u - v) x = br u x - br v x :=
    sub_of_add (fun w => br w x) (bb x) u v
  have pa := fun x => (q.1.1 x).1
  have pb (x u v : Fin m → K) : φ (u + v) x = φ u x + φ v x := (q.1.2 x).1 u v
  have ps (x u v : Fin m → K) : φ (u - v) x = φ u x - φ v x :=
    sub_of_add (fun w => φ w x) (pb x) u v
  have van (x y z : Fin m → K) : φ (modBracket br φ x y) z = 0 := by
    simp [modBracket, ps, pb, q.2.2.1, q.2.2.2.1]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, van⟩
  · intro x
    constructor <;> intros <;>
      simp only [modBracket, ba, pb, pa, (h.1.1 x).2, (q.1.1 x).2, (q.1.2 x).2,
        smul_add, smul_sub] <;> abel
  · intro x
    constructor <;> intros <;>
      simp only [modBracket, bb, pb, pa, (h.1.2 x).2, (q.1.1 x).2, (q.1.2 x).2,
        smul_add, smul_sub] <;> abel
  · intro x
    simp [modBracket, h.2.1]
  · intro x y z
    simp only [show ∀ a b c, modBracket br φ (modBracket br φ a b) c =
      br (modBracket br φ a b) c - φ c (modBracket br φ a b) by
        intro a b c
        change br (modBracket br φ a b) c + φ (modBracket br φ a b) c -
          φ c (modBracket br φ a b) = _
        rw [van, add_zero]]
    calc
      _ = br (br x y) z + br (br y z) x + br (br z x) y := by
        simp only [modBracket, bs, sub_of_add _ (pa _), bb, pa,
          fun a => (q.2.1 a).2]
        rw [anti h (φ x y) z, anti h (φ y z) x, anti h (φ z x) y,
          anti h (φ y x) z, anti h (φ z y) x, anti h (φ x z) y,
          q.2.2.2.2 z x y, q.2.2.2.2 z y x, q.2.2.2.2 x y z]
        abel
      _ = 0 := h.2.2 x y z

end Algebra

section Metric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
variable {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}

def lin {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V → W) (a : ∀ x y, f (x + y) = f x + f y)
    (s : ∀ (c : K) x, f (c • x) = c • f x) : V →ₗ[K] W := ⟨⟨f, a⟩, s⟩

def leftDot (v : Fin m → K) : (Fin m → K) →ₗ[K] K :=
  lin (fun w => dot w v) (fun _ _ => add_dotProduct ..) (fun _ _ => smul_dotProduct ..)

def rightDot (v : Fin m → K) : (Fin m → K) →ₗ[K] K :=
  lin (dot v) (fun _ _ => dotProduct_add ..) (fun _ _ => dotProduct_smul ..)

lemma dotAddL {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot (u + v) w = dot u w + dot v w := add_dotProduct ..
lemma dotAddR {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot u (v + w) = dot u v + dot u w := dotProduct_add ..
lemma dotSubL {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot (u - v) w = dot u w - dot v w := sub_dotProduct ..

lemma basisDot (v : Fin m → K) (i : Fin m) : dot v (stdBasis i) = v i := by
  have e : (stdBasis i : Fin m → K) = Pi.single i 1 := by
    funext j; by_cases hj : j = i <;> simp [stdBasis, hj]
  rw [e]
  exact dotProduct_single_one v i

lemma koszul (h : isBilinearOp br) (x y w : Fin m → K) :
    dot (leviCivita br x y) w =
      (1 / 2) * (dot (br x y) w - dot (br y w) x + dot (br w x) y) := by
  let f := rightDot (leviCivita br x y)
  let g := (1 / 2 : K) • (rightDot (br x y) -
    (leftDot x).comp (lin (br y) (h.1 y).1 (h.1 y).2) +
    (leftDot y).comp (lin (fun z => br z x) (h.2 x).1 (h.2 x).2))
  change f w = g w
  have e : f = g := by
    apply LinearMap.pi_ext
    intro i c
    rw [show Pi.single i c = c • (stdBasis i : Fin m → K) by
      ext j; by_cases hj : j = i <;> simp [hj, stdBasis]]
    rw [map_smul, map_smul]
    congr 1
    change dot (leviCivita br x y) (stdBasis i) = leviCivita br x y i
    exact basisDot _ _
  rw [e]

lemma metric (h : isLieAlgebra br) (q : isNormalMod br φ) (s : ∀ x, isSkewSymm (φ x)) :
    (∀ x y, leviCivita (modBracket br φ) x y = leviCivita br x y + φ x y) ∧
    (∀ x y z, riemannCurv (modBracket br φ) x y z = riemannCurv br x y z) := by
  have sk (x y z : Fin m → K) : dot (φ x y) z = -dot y (φ x z) :=
    eq_neg_of_add_eq_zero_left (s x y z)
  have sy (x y : Fin m → K) : dot x y = dot y x := dotProduct_comm x y
  have shift (x y : Fin m → K) : leviCivita (modBracket br φ) x y = leviCivita br x y + φ x y := by
    funext i
    let e : Fin m → K := stdBasis i
    simp only [leviCivita, Pi.add_apply, modBracket, dotAddL, dotSubL]
    rw [← basisDot (φ x y) i]
    have a := s x y e
    have b := s y x e
    have c := s e x y
    rw [sy y (φ x e)] at a
    rw [sy x (φ y e)] at b
    rw [sy x (φ e y)] at c
    linarith
  refine ⟨shift, ?_⟩
  have cov (a x y : Fin m → K) : φ a (leviCivita br x y) =
      leviCivita br (φ a x) y + leviCivita br x (φ a y) := by
    funext i
    let e : Fin m → K := stdBasis i
    change _ = (leviCivita br (φ a x) y + leviCivita br x (φ a y)) i
    rw [← basisDot (φ a (leviCivita br x y)) i,
      ← basisDot (leviCivita br (φ a x) y + leviCivita br x (φ a y)) i, sk]
    change -dot (leviCivita br x y) (φ a e) = _
    rw [dotAddL]
    simp only [koszul h.1]
    have d := (q.2.1 a).2
    have h₁ := s a (br x y) e
    have h₂ := s a (br y e) x
    have h₃ := s a (br e x) y
    rw [d] at h₁ h₂ h₃
    simp only [dotAddL] at h₁ h₂ h₃
    linarith
  have addR (x y z : Fin m → K) : leviCivita br x (y + z) =
      leviCivita br x y + leviCivita br x z := by
    funext i
    simp only [leviCivita, (h.1.1 _).1, (h.1.2 _).1, Pi.add_apply]
    simp only [dotAddL, dotAddR]
    ring
  have addL (x y z : Fin m → K) : leviCivita br (x + y) z =
      leviCivita br x z + leviCivita br y z := by
    funext i
    simp only [leviCivita, (h.1.1 _).1, (h.1.2 _).1, Pi.add_apply]
    simp only [dotAddL, dotAddR]
    ring
  intro x y z
  have van := (normalLie h q).2 x y z
  have subL (u v : Fin m → K) : leviCivita br (u - v) z =
      leviCivita br u z - leviCivita br v z :=
    sub_of_add (fun u => leviCivita br u z) (fun u v => addL u v z) u v
  simp only [riemannCurv, shift, van, add_zero]
  simp only [addR, (q.1.1 _).1, modBracket, subL, addL, cov, q.2.2.2.2 x y z]
  abel

end Metric

section Split

variable {K : Type*} [CommRing K] {k n : ℕ}
variable {B : (Fin n → K) → (Fin n → K) → (Fin n → K)}
variable {D T : (Fin k → K) → (Fin n → K) → (Fin n → K)}

def front (x : Fin (k + n) → K) (i : Fin k) : K := x (i.castAdd n)
def back (x : Fin (k + n) → K) (i : Fin n) : K := x (i.natAdd k)

lemma splitExt {x y : Fin (k + n) → K} (a : front x = front y) (b : back x = back y) :
    x = y := funext (Fin.addCases (congrFun a) (congrFun b))

@[simp] lemma frontZero : front (0 : Fin (k + n) → K) = 0 := rfl
@[simp] lemma backZero : back (0 : Fin (k + n) → K) = 0 := rfl
@[simp] lemma frontAdd (x y : Fin (k + n) → K) : front (x + y) = front x + front y := rfl
@[simp] lemma backAdd (x y : Fin (k + n) → K) : back (x + y) = back x + back y := rfl
@[simp] lemma frontSub (x y : Fin (k + n) → K) : front (x - y) = front x - front y := rfl
@[simp] lemma backSub (x y : Fin (k + n) → K) : back (x - y) = back x - back y := rfl
@[simp] lemma frontSmul (c : K) (x : Fin (k + n) → K) : front (c • x) = c • front x := rfl
@[simp] lemma backSmul (c : K) (x : Fin (k + n) → K) : back (c • x) = c • back x := rfl

@[simp] lemma frontBr (x y : Fin (k + n) → K) : front (sdpBracket B D x y) = 0 := by
  funext i
  simp [front, sdpBracket, i.isLt]
@[simp] lemma backBr (x y : Fin (k + n) → K) :
    back (sdpBracket B D x y) = B (back x) (back y) + D (front x) (back y) - D (front y) (back x) := by
  funext i
  have e : ¬ k + i.val < k := by omega
  simp [sdpBracket, front, back, e]; rfl
@[simp] lemma frontMod (x y : Fin (k + n) → K) : front (sdpModMap T x y) = 0 := by
  funext i
  simp [front, sdpModMap, i.isLt]
@[simp] lemma backMod (x y : Fin (k + n) → K) :
    back (sdpModMap T x y) = -T (front x) (back y) := by
  funext i
  have e : ¬ k + i.val < k := by omega
  simp [sdpModMap, front, back, e]; rfl

lemma splitDot (x y : Fin (k + n) → K) :
    dot x y = dot (front x) (front y) + dot (back x) (back y) := Fin.sum_univ_add _

lemma splitLie (h : isLieAlgebra B)
    (da : ∀ a b u, D (a + b) u = D a u + D b u)
    (ds : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (dd : ∀ a, isDerivation B (D a)) (dc : ∀ a b u, D a (D b u) = D b (D a u)) :
    isLieAlgebra (sdpBracket B D) := by
  have d0 (u : Fin n → K) : D 0 u = 0 := zero_of_add (fun a => D a u) (fun a b => da a b u)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    constructor <;> intros <;> apply splitExt <;>
      simp [da, ds, (dd _).1.1, (dd _).1.2, (h.1.1 _).1, (h.1.1 _).2, smul_sub, smul_add] <;> abel
  · intro x
    constructor <;> intros <;> apply splitExt <;>
      simp [da, ds, (dd _).1.1, (dd _).1.2, (h.1.2 _).1, (h.1.2 _).2, smul_sub, smul_add] <;> abel
  · intro x
    apply splitExt <;> simp [h.2.1]
  · intro x y z
    apply splitExt
    · simp
    have ba (a b c : Fin n → K) : B (a + b) c = B a c + B b c := (h.1.2 c).1 a b
    have bs (a b c : Fin n → K) : B (a - b) c = B a c - B b c :=
      sub_of_add (fun u => B u c) (fun a b => ba a b c) a b
    simp only [backAdd, backBr, frontBr, backZero, d0, add_zero, ba, bs,
      sub_of_add _ (dd _).1.1, (dd _).1.1, (dd _).2]
    rw [anti h (D (front x) (back y)) (back z), anti h (D (front y) (back z)) (back x),
      anti h (D (front z) (back x)) (back y),
      anti h (D (front y) (back x)) (back z), anti h (D (front z) (back y)) (back x),
      anti h (D (front x) (back z)) (back y),
      dc (front z) (front x) (back y), dc (front z) (front y) (back x),
      dc (front x) (front y) (back z)]
    calc
      _ = B (B (back x) (back y)) (back z) + B (B (back y) (back z)) (back x) +
          B (B (back z) (back x)) (back y) := by abel
      _ = 0 := h.2.2 _ _ _

lemma splitNormal (h : isLieAlgebra B) (dFirstZero : ∀ u, D 0 u = 0)
    (dd : ∀ a, isDerivation B (D a))
    (ta : ∀ a b u, T (a + b) u = T a u + T b u)
    (ts : ∀ (c : K) a u, T (c • a) u = c • T a u)
    (td : ∀ a, isDerivation B (T a)) (tc : ∀ a b u, T a (T b u) = T b (T a u))
    (dt : ∀ a b u, D a (T b u) = T b (D a u)) :
    isNormalMod (sdpBracket B D) (sdpModMap T) := by
  have t0 (u : Fin n → K) : T 0 u = 0 := zero_of_add (fun a => T a u) (fun a b => ta a b u)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor <;> intros <;> apply splitExt <;> simp [(td _).1.1, (td _).1.2, smul_neg]; abel
  · intro x
    constructor <;> intros <;> apply splitExt <;> simp [ta, ts, smul_neg]; abel
  · intro x
    refine ⟨?_, ?_⟩
    · constructor <;> intros <;> apply splitExt <;> simp [(td _).1.1, (td _).1.2, smul_neg]; abel
    · intro y z
      apply splitExt
      · simp
      simp only [backMod, backBr, frontMod, backAdd, dFirstZero, sub_zero,
        (td _).1.1, (td _).2, sub_of_add _ (td _).1.1]
      have negD (a : Fin k → K) (u : Fin n → K) : D a (-u) = -D a u :=
        map_neg (AddMonoidHom.mk' (D a) (dd a).1.1) u
      have negB₁ (u v : Fin n → K) : B (-u) v = -B u v :=
        map_neg (AddMonoidHom.mk' (fun w => B w v) (h.1.2 v).1) u
      have negB₂ (u v : Fin n → K) : B u (-v) = -B u v :=
        map_neg (AddMonoidHom.mk' (B u) (h.1.1 u).1) v
      simp only [negD, negB₁, negB₂, dt]
      abel
  · intros; apply splitExt <;> simp [t0]
  · intros; apply splitExt <;> simp [t0]
  · intro x y z
    have negT (a : Fin k → K) (u : Fin n → K) : T a (-u) = -T a u :=
      map_neg (AddMonoidHom.mk' (T a) (td a).1.1) u
    apply splitExt <;> simp [negT, tc (front x) (front y)]

end Split

lemma actionOne {A N : Type*} [AddCommGroup A] [Group N] {σ : A → N → N}
    (h : isGroupActionByAut σ) (a : A) : σ a 1 = 1 := by
  simpa using (mul_left_cancel (show σ a 1 * σ a 1 = σ a 1 * 1 by simpa using (h.2.2 a 1 1).symm))

lemma spiralCurv {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α β : K) (x y : Fin 3 → K) :
    dot (riemannCurv (spiralHeintzeBracket α β) x y y) x =
      -(α * α) * (dot x x * dot y y - dot x y * dot x y) := by
  have b₀ (u v : Fin 3 → K) : spiralHeintzeBracket α β u v 0 = 0 := rfl
  have b₁ (u v : Fin 3 → K) : spiralHeintzeBracket α β u v 1 =
      u 0 * (α * v 1 - β * v 2) - v 0 * (α * u 1 - β * u 2) := rfl
  have b₂ (u v : Fin 3 → K) : spiralHeintzeBracket α β u v 2 =
      u 0 * (β * v 1 + α * v 2) - v 0 * (β * u 1 + α * u 2) := rfl
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have c₀ (u v : Fin 3 → K) : leviCivita (spiralHeintzeBracket α β) u v 0 =
      α * (u 1 * v 1 + u 2 * v 2) := by
    simp only [leviCivita, dot, Fin.sum_univ_three, b₀, b₁, b₂]
    simp only [stdBasis, if_true, if_neg (Ne.symm h₀₁), if_neg (Ne.symm h₀₂)]
    ring
  have c₁ (u v : Fin 3 → K) : leviCivita (spiralHeintzeBracket α β) u v 1 =
      -(α * u 1 * v 0) - β * u 0 * v 2 := by
    simp only [leviCivita, dot, Fin.sum_univ_three, b₀, b₁, b₂]
    simp only [stdBasis, if_true, if_neg h₀₁, if_neg (Ne.symm h₁₂)]
    ring
  have c₂ (u v : Fin 3 → K) : leviCivita (spiralHeintzeBracket α β) u v 2 =
      -(α * u 2 * v 0) + β * u 0 * v 1 := by
    simp only [leviCivita, dot, Fin.sum_univ_three, b₀, b₁, b₂]
    simp only [stdBasis, if_true, if_neg h₀₂, if_neg h₁₂]
    ring
  simp only [riemannCurv, dot, Fin.sum_univ_three, Pi.sub_apply, c₀, c₁, c₂, b₀, b₁, b₂]
  ring

end OMA.P_mo_381760

open OMA.P_mo_381760

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m br φ h q
    exact normalLie h q
  · intro K _ _ _ m br φ h q s
    obtain ⟨a, b⟩ := metric h q s
    exact ⟨a, b, fun x y => by rw [b]⟩
  · intro A N D _ _ σ κ d hs hk hc hl hi
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro v; simp only [hk.1, hs.1]
    · intro a b v; dsimp only; rw [hs.2.1, hk.2.1, hc b a]
    · intro a u v; simp only [hk.2.2, hs.2.2]
    · intro p q r
      simp only [sdpMul, add_assoc, hs.2.1, hs.2.2, mul_assoc]
    · intro p
      simp [sdpMul, hs.1, actionOne hs]
    · intro p
      refine ⟨(-p.1, σ (-p.1) p.2⁻¹), ?_, ?_⟩
      · simp [sdpMul, ← hs.2.1, hs.1]
      · simp [sdpMul, ← hs.2.2, actionOne hs]
    · intro p q r
      simpa only [sdpMul, ← hk.2.1, add_neg_cancel, hk.1] using
        hl p (q.1, κ (-p.1) q.2) (r.1, κ (-p.1) r.2) |>.trans (hi (-p.1) q r)
  · intro K _ _ _ k n B S T h sa ss sd ta ts td sk sc tc st
    let D := fun a u => S a u + T a u
    change isLieAlgebra (sdpBracket B D) ∧ _
    have da (a b : Fin k → K) (u : Fin n → K) : D (a + b) u = D a u + D b u := by
      dsimp [D]; rw [sa, ta]; abel
    have ds (c : K) (a : Fin k → K) (u : Fin n → K) : D (c • a) u = c • D a u := by
      simp [D, ss, ts, smul_add]
    have dd (a : Fin k → K) : isDerivation B (D a) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros
      · dsimp [D]; rw [(sd a).1.1, (td a).1.1]; abel
      · simp [D, (sd a).1.2, (td a).1.2, smul_add]
      · dsimp [D]; simp only [(sd a).2, (td a).2, (h.1.2 _).1, (h.1.1 _).1]; abel
    have dc (a b : Fin k → K) (u : Fin n → K) : D a (D b u) = D b (D a u) := by
      dsimp [D]
      simp only [(sd _).1.1, (td _).1.1]
      rw [sc a b, tc a b, st a b, ← st b a]
      abel
    have dt (a b : Fin k → K) (u : Fin n → K) : D a (T b u) = T b (D a u) := by
      simp [D, (td _).1.1, st, tc a b]
    have l := splitLie h da ds dd dc
    have dz (u : Fin n → K) : D 0 u = 0 := zero_of_add (fun a => D a u) (fun a b => da a b u)
    have q := splitNormal h dz dd ta ts td tc dt
    have skew (x : Fin (k + n) → K) : isSkewSymm (sdpModMap T x) := by
      intro y z
      rw [splitDot, splitDot]
      simp only [frontMod, backMod]
      change dotProduct 0 _ + dotProduct (-T (front x) (back y)) _ +
        (dotProduct _ 0 + dotProduct _ (-T (front x) (back z))) = 0
      have hsk := sk (front x) (back y) (back z)
      change dotProduct (T (front x) (back y)) (back z) +
        dotProduct (back y) (T (front x) (back z)) = 0 at hsk
      simpa only [zero_dotProduct, dotProduct_zero, zero_add, neg_dotProduct, dotProduct_neg, ← neg_add,
        neg_eq_zero] using hsk
    have e : modBracket (sdpBracket B D) (sdpModMap T) = sdpBracket B S := by
      funext x y
      apply splitExt
      · simp [modBracket]
      · simp [modBracket, D]; abel
    exact ⟨l, q, skew, e, fun x y z => by rw [← e, (metric l q skew).2]⟩
  · intro K _ _ _ α β
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; constructor <;> intros <;> funext i <;> fin_cases i <;>
        norm_num [spiralHeintzeBracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    · intro y; constructor <;> intros <;> funext i <;> fin_cases i <;>
        norm_num [spiralHeintzeBracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    · intro x; funext i; fin_cases i <;> norm_num [spiralHeintzeBracket]
    · intro x y z; funext i; fin_cases i <;> norm_num [spiralHeintzeBracket, Pi.add_apply] <;> ring
    · intro x; constructor <;> intros <;> funext i <;> fin_cases i <;>
        norm_num [spiralModMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    · intro y; constructor <;> intros <;> funext i <;> fin_cases i <;>
        norm_num [spiralModMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    · intro x
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intros; funext i; fin_cases i <;> norm_num [spiralModMap, Pi.add_apply] <;> ring
      · intros; funext i; fin_cases i <;> norm_num [spiralModMap, Pi.smul_apply, smul_eq_mul] <;> ring
      · intros; funext i; fin_cases i <;>
          norm_num [spiralModMap, spiralHeintzeBracket, Pi.add_apply] <;> ring
    · intros; funext i; fin_cases i <;> norm_num [spiralModMap, spiralHeintzeBracket]
    · intros; funext i; fin_cases i <;> norm_num [spiralModMap]
    · intros; funext i; fin_cases i <;> norm_num [spiralModMap] <;> ring
    · intro x y z
      have e₀ (u v : Fin 3 → K) : spiralModMap β u v 0 = 0 := rfl
      have e₁ (u v : Fin 3 → K) : spiralModMap β u v 1 = u 0 * (β * v 2) := rfl
      have e₂ (u v : Fin 3 → K) : spiralModMap β u v 2 = -(u 0 * (β * v 1)) := rfl
      simp only [dot, Fin.sum_univ_three, e₀, e₁, e₂]
      ring
    · funext x y i
      fin_cases i <;> norm_num [modBracket, spiralHeintzeBracket, spiralModMap, Pi.add_apply, Pi.sub_apply] <;> ring
    · intro hb lam v hv hn e
      have e₁ := congrFun e (1 : Fin 3)
      have e₂ := congrFun e (2 : Fin 3)
      norm_num [spiralHeintzeBracket, stdBasis, hv, Pi.smul_apply, smul_eq_mul] at e₁ e₂
      have z : β * (v 1 ^ 2 + v 2 ^ 2) = 0 := by linear_combination v 1 * e₂ - v 2 * e₁
      have z := (mul_eq_zero.mp z).resolve_left hb
      rcases hn with h₁ | h₂
      · nlinarith [sq_pos_of_ne_zero h₁, sq_nonneg (v 2)]
      · nlinarith [sq_nonneg (v 1), sq_pos_of_ne_zero h₂]
    · intro x v hv
      funext i
      fin_cases i
      · change spiralHeintzeBracket α 0 x v 0 = (α * x 0) * v 0
        norm_num [spiralHeintzeBracket, hv]
      · change spiralHeintzeBracket α 0 x v 1 = (α * x 0) * v 1
        norm_num [spiralHeintzeBracket, hv]; ring
      · change spiralHeintzeBracket α 0 x v 2 = (α * x 0) * v 2
        norm_num [spiralHeintzeBracket, hv]; ring
    · intro x y
      refine ⟨spiralCurv α β x y, spiralCurv α 0 x y, ?_⟩
      rw [spiralCurv]
      apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg α))
      apply sub_nonneg.mpr
      simpa [dot, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
