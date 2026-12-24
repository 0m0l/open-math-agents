import OMAStatements.S_mo_381760
import Mathlib

open OMA.S_mo_381760
namespace Shadow
abbrev V (K : Type) (m : ℕ) := Fin m → K
section
variable {K : Type} [CommRing K] {m : ℕ} {B P : V K m → V K m → V K m}

lemma lin {f : V K m → V K m} (h : isLinearMap f) : ∀ x y, f (x-y) = f x - f y := by
  intro x y
  exact eq_sub_of_add_eq (by rw [← h.1, sub_add_cancel])

lemma anti (h : isLieAlgebra B) (x y) : B x y = -B y x := by
  have e := h.2.1 (x+y)
  simp only [(h.1.2 _).1, (h.1.1 _).1, h.2.1, zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

set_option maxHeartbeats 1000000 in
lemma modify (h : isLieAlgebra B) (p : isNormalMod B P) :
    isLieAlgebra (modBracket B P) ∧ ∀ x y z, P (modBracket B P x y) z = 0 := by
  have van : ∀ x y z, P (modBracket B P x y) z = 0 := by
    intros
    simp only [modBracket, lin (p.1.2 _), (p.1.2 _).1, p.2.2.1, p.2.2.2.1, add_zero, sub_zero]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, van⟩
  · intro x
    constructor <;> intros <;>
      simp only [modBracket, (h.1.1 _).1, (p.1.1 _).1, (p.1.2 _).1,
        (h.1.1 _).2, (p.1.1 _).2, (p.1.2 _).2, smul_add, smul_sub] <;> abel
  · intro y
    constructor <;> intros <;>
      simp only [modBracket, (h.1.2 _).1, (p.1.1 _).1, (p.1.2 _).1,
        (h.1.2 _).2, (p.1.1 _).2, (p.1.2 _).2, smul_add, smul_sub] <;> abel
  · intro x
    simp [modBracket, h.2.1]
  · intro x y z
    unfold modBracket
    simp only [lin (h.1.2 _), (h.1.2 _).1, lin (p.1.2 _), (p.1.2 _).1,
      p.2.2.1, p.2.2.2.1, lin (p.1.1 _), (p.1.1 _).1, (p.2.1 _).2]
    rw [anti h x (P z y), anti h y (P x z), anti h z (P y x),
      p.2.2.2.2 z x y, p.2.2.2.2 z y x, p.2.2.2.2 y x z]
    conv_rhs => rw [← h.2.2 x y z]
    abel
end

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
  {B P : V K m → V K m → V K m}
lemma da (x y z : V K m) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma ds (x y z : V K m) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
lemma dc (x y : V K m) : dot x y = dot y x := by simp [dot, mul_comm]
lemma db (x : V K m) (i) : dot x (stdBasis i) = x i := by simp [dot, stdBasis]
lemma skew {D : V K m → V K m} (h : isSkewSymm D) (x y) :
    dot (D x) y = -dot (D y) x := by
  rw [← dc x (D y)]
  exact eq_neg_of_add_eq_zero_left (h x y)

lemma kos (h : isLieAlgebra B) (x y z : V K m) :
    dot (leviCivita B x y) z =
    1/2 * (dot (B x y) z - dot (B y z) x + dot (B z x) y) := by
  let L : V K m →ₗ[K] V K m := ⟨⟨B y, (h.1.1 y).1⟩, (h.1.1 y).2⟩
  let R : V K m →ₗ[K] V K m := ⟨⟨fun t => B t x, (h.1.2 x).1⟩, (h.1.2 x).2⟩
  have aux (F : V K m →ₗ[K] V K m) (u : V K m) :
      dot (F z) u = ∑ i, dot (F (stdBasis i)) u * z i := by
    have e : z = ∑ i, z i • stdBasis i := by
      ext j
      simp [Finset.sum_apply, stdBasis]
    conv_lhs => rw [e, map_sum]
    simp only [dot, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  change _ = _ * (dot (B x y) z - dot (L z) x + dot (R z) y)
  rw [aux L, aux R]
  conv_lhs => unfold dot
  conv_rhs => arg 2; lhs; lhs; unfold dot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [leviCivita, db, L, R, LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma equivLC (h : isLieAlgebra B) {D : V K m → V K m} (d : isDerivation B D)
    (s : isSkewSymm D) (x y) :
    D (leviCivita B x y) = leviCivita B (D x) y + leviCivita B x (D y) := by
  ext i
  rw [← db (D (leviCivita B x y)) i, ← db (_ + _) i, da, eq_neg_of_add_eq_zero_left (s _ _),
    kos h, kos h, kos h]
  have t (u v : V K m) : dot u (D v) = -(dot (D u) v) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (s u v))
  rw [t, t, t, d.2, d.2, d.2, da, da, da]
  ring

set_option maxHeartbeats 1000000 in
lemma curve (h : isLieAlgebra B) (p : isNormalMod B P) (s : ∀ x, isSkewSymm (P x)) :
    (∀ x y, leviCivita (modBracket B P) x y = leviCivita B x y + P x y) ∧
    ∀ x y z, riemannCurv (modBracket B P) x y z = riemannCurv B x y z := by
  have shift (x y) : leviCivita (modBracket B P) x y = leviCivita B x y + P x y := by
    ext i
    simp only [leviCivita, modBracket, ds, da, Pi.add_apply]
    rw [skew (s y) x (stdBasis i), skew (s (stdBasis i)) y x, skew (s x) (stdBasis i) y, db (P x y)]
    ring
  refine ⟨shift, ?_⟩
  have l (x y z) : leviCivita B (x+y) z = leviCivita B x z + leviCivita B y z := by
    ext i
    simp only [leviCivita, Pi.add_apply, (h.1.1 _).1, (h.1.2 _).1, da]
    rw [dc _ (x+y), da, dc x (B z _), dc y (B z _)] <;> ring
  have r (x y z) : leviCivita B x (y+z) = leviCivita B x y + leviCivita B x z := by
    ext i
    simp only [leviCivita, Pi.add_apply, (h.1.1 _).1, (h.1.2 _).1, da]
    rw [dc _ (y+z), da, dc y (B _ x), dc z (B _ x)]
    ring
  have sub (x y z) : leviCivita B (x-y) z = leviCivita B x z - leviCivita B y z :=
    eq_sub_of_add_eq (by rw [← l, sub_add_cancel])
  intro x y z
  simp only [riemannCurv, shift, (modify h p).2, add_zero, r, (p.1.1 _).1]
  rw [equivLC h (p.2.1 x) (s x), equivLC h (p.2.1 y) (s y), p.2.2.2.2 x y z,
    modBracket, sub, l]
  abel
end

section
variable {K : Type} [Field K] {k n : ℕ}
abbrev fstV (x : V K (k+n)) : V K k := fun i => x (Fin.castAdd n i)
abbrev sndV (x : V K (k+n)) : V K n := fun i => x (Fin.natAdd k i)
def up (k : ℕ) (u : V K n) : V K (k+n) :=
  fun i => if h : i.val < k then 0 else u ⟨i.val-k, by omega⟩
lemma front (u : V K n) : fstV (up k u) = 0 := by
  ext i
  simp [fstV, up]
lemma back (u : V K n) : sndV (up k u) = u := by
  ext i
  simp [sndV, up]
lemma ua (u v : V K n) : up k (u+v) = up k u + up k v := by
  ext i
  simp [up]
  split <;> simp
lemma um (c : K) (u : V K n) : up k (c • u) = c • up k u := by
  ext i
  simp [up]
lemma uz : up k (0 : V K n) = 0 := by ext; simp [up]
lemma us (u v : V K n) : up k (u-v) = up k u - up k v :=
  eq_sub_of_add_eq (by rw [← ua, sub_add_cancel])

variable {B : V K n → V K n → V K n} {F D : V K k → V K n → V K n}
def base (k : ℕ) (B : V K n → V K n → V K n) (x y : V K (k+n)) :=
  up k (B (sndV x) (sndV y))
def liftD (F : V K k → V K n → V K n) (x y : V K (k+n)) :=
  up k (F (fstV x) (sndV y))
lemma baseLie (h : isLieAlgebra B) : isLieAlgebra (base k B) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    constructor
    · intro y z
      exact (congrArg (up k) ((h.1.1 (sndV x)).1 (sndV y) (sndV z))).trans (ua _ _)
    · intro c y
      exact (congrArg (up k) ((h.1.1 (sndV x)).2 c (sndV y))).trans (um _ _)
  · intro y
    constructor
    · intro x z
      exact (congrArg (up k) ((h.1.2 (sndV y)).1 (sndV x) (sndV z))).trans (ua _ _)
    · intro c x
      exact (congrArg (up k) ((h.1.2 (sndV y)).2 c (sndV x))).trans (um _ _)
  · intro x
    simp only [base, h.2.1, uz]
  · intros
    simp only [base, back, ← ua, h.2.2, uz]

structure Action (B : V K n → V K n → V K n) (F : V K k → V K n → V K n) : Prop where
  add : ∀ a b u, F (a+b) u = F a u + F b u
  mul : ∀ (c : K) a u, F (c • a) u = c • F a u
  der : ∀ a, isDerivation B (F a)
  comm : ∀ a b u, F a (F b u) = F b (F a u)

lemma lifted (f : Action B F) : isNormalMod (base k B) (liftD F) := by
  have bil : isBilinearOp (liftD F) := by
    constructor
    · intro x
      constructor
      · intro y z
        exact (congrArg (up k) ((f.der (fstV x)).1.1 (sndV y) (sndV z))).trans (ua _ _)
      · intro c y
        exact (congrArg (up k) ((f.der (fstV x)).1.2 c (sndV y))).trans (um _ _)
    · intro y
      constructor
      · intro x z
        exact (congrArg (up k) (f.add (fstV x) (fstV z) (sndV y))).trans (ua _ _)
      · intro c x
        exact (congrArg (up k) (f.mul c (fstV x) (sndV y))).trans (um _ _)
  have zero (u) : F 0 u = 0 := by simpa using f.mul 0 0 u
  refine ⟨bil, fun x => ⟨bil.1 x, ?_⟩, ?_, ?_, ?_⟩
  · intros
    simp only [base, liftD, back, (f.der _).2, ua]
  · intros
    simp only [base, liftD, front, zero, uz]
  · intros
    simp only [liftD, front, zero, uz]
  · intro x y z
    simp only [liftD, back]
    rw [f.comm]

lemma sdpEq : sdpBracket B F = modBracket (base k B) (liftD F) := by
  funext x y i
  simp only [sdpBracket, modBracket, base, liftD, Pi.sub_apply, Pi.add_apply, up]
  split
  · simp
  · rfl

lemma second (f : Action B F) (d : Action B D)
    (c : ∀ a b u, F a (D b u) = D b (F a u)) :
    isNormalMod (sdpBracket B D) (liftD F) := by
  rw [sdpEq]
  obtain ⟨b,t,v,w,r⟩ := lifted f
  have e (x y z) : liftD F x (liftD D y z) = liftD D y (liftD F x z) := by
    simp only [liftD, back]
    rw [c]
  have zf (u) : F 0 u = 0 := by simpa using f.mul 0 0 u
  have zd (u) : D 0 u = 0 := by simpa using d.mul 0 0 u
  have g (x y z) : liftD F (liftD D x y) z = 0 := by simp only [liftD, front, zf, uz]
  have j (x y z) : liftD D (liftD F x y) z = 0 := by simp only [liftD, front, zd, uz]
  refine ⟨b, fun x => ⟨b.1 x, ?_⟩, ?_, w, r⟩
  · intro y z
    simp only [modBracket, lin (b.1 _), (b.1 _).1, (t _).2, e, j]
    abel
  · intros
    simp only [modBracket, lin (b.2 _), (b.2 _).1, v, g, add_zero, sub_zero]
end
end Shadow
open Shadow
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨fun _ _ _ _ _ h p => modify h p, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m B P h p s
    obtain ⟨l,r⟩ := curve h p s
    exact ⟨l,r,fun x y => by rw [r]⟩
  · intro A N D _ _ σ κ d h g c l t
    have one (a) : σ a 1 = 1 := by
      exact mul_left_cancel (show σ a 1 * σ a 1 = σ a 1 * 1 by rw [← h.2.2, mul_one, mul_one])
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [g.1, h.1]
    · intro a b v
      simp only [g.2.1, h.2.1, c b a]
    · intro a u v
      simp only [g.2.2, h.2.2]
    · intros
      simp [sdpMul, add_assoc, mul_assoc, h.2.1, h.2.2]
    · intro p
      simp [sdpMul, h.1, one]
    · rintro ⟨a,u⟩
      refine ⟨(-a, σ (-a) u⁻¹), ?_, ?_⟩
      · simp [sdpMul, ← h.2.1, h.1]
      · simp [sdpMul, ← h.2.2, one]
    · intro p q r
      have e := (l p (q.1, κ (-p.1) q.2) (r.1, κ (-p.1) r.2)).trans (t (-p.1) q r)
      simpa [sdpMul, ← g.2.1, g.1] using e
  · intro K _ _ _ k n B S T h sa sm sd ta tm td sk ss tt st
    let D := fun a u => S a u + T a u
    let F := fun a u => -T a u
    have d : Action B D := by
      refine ⟨?_, ?_, fun a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intros; simp only [D, sa, ta]; abel
      · intros; simp only [D, sm, tm, smul_add]
      · intros; simp only [D, (sd _).1.1, (td _).1.1]; abel
      · intros; simp only [D, (sd _).1.2, (td _).1.2, smul_add]
      · intros
        simp only [D, (sd _).2, (td _).2, (h.1.1 _).1, (h.1.2 _).1]
        abel
      · intro a b u
        simp only [D, (sd _).1.1, (td _).1.1, st]
        rw [ss a b, tt a b]
        abel
    have neg {f : V K n → V K n} (p : isLinearMap f) (x) : f (-x) = -f x := by
      simpa using p.2 (-1) x
    have f : Action B F := by
      refine ⟨?_, ?_, fun a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intros; simp [F, ta, add_comm]
      · intros; simp [F, tm]
      · intros; simp [F, (td _).1.1, add_comm]
      · intros; simp [F, (td _).1.2]
      · intros
        simp only [F, (td _).2, neg (h.1.1 _), neg (h.1.2 _)]
        abel
      · intro a b u
        simp only [F, neg (td _).1, neg_neg]
        rw [tt]
    have lie : isLieAlgebra (sdpBracket B D) := by
      rw [sdpEq]
      exact (modify (baseLie h) (lifted d)).1
    have eq : sdpModMap T = liftD F := by
      funext x y i
      simp only [sdpModMap, liftD, up, F, Pi.neg_apply, zero_sub]
      rfl
    have norm : isNormalMod (sdpBracket B D) (sdpModMap T) := by
      rw [eq]
      apply second f d
      intro a b u
      simp only [D, F, (td _).1.1, neg (sd _).1, neg (td _).1, st]
      rw [tt a b]
      abel
    have skewT (x) : isSkewSymm (sdpModMap T x) := by
      rw [eq]
      intro y z
      have aux (u : V K n) (v : V K (k+n)) : dot (up k u) v = dot u (sndV v) := by
        unfold dot
        rw [Fin.sum_univ_add]
        change (∑ i, fstV (up k u) i * _) + (∑ i, sndV (up k u) i * _) = _
        rw [front, back]
        simp [sndV]
      unfold liftD
      rw [dc y, aux, aux, dc _ (sndV y)]
      simpa [F, dot, Finset.sum_neg_distrib, add_comm] using congrArg Neg.neg (sk (fstV x) (sndV y) (sndV z))
    have same : modBracket (sdpBracket B D) (sdpModMap T) = sdpBracket B S := by
      funext x y i
      simp only [modBracket, sdpBracket, sdpModMap, Pi.add_apply, Pi.sub_apply, D]
      split <;> abel
    refine ⟨lie, norm, skewT, same, ?_⟩
    rw [← same]
    exact (curve lie norm skewT).2
  · intro K _ _ _ a b
    have lie : isLieAlgebra (spiralHeintzeBracket a b) := by
      unfold isLieAlgebra isBilinearOp isLinearMap
      repeat' first | constructor | intro
      all_goals
        funext i
        fin_cases i <;> simp [spiralHeintzeBracket] <;> ring
    have norm : isNormalMod (spiralHeintzeBracket a b) (spiralModMap b) := by
      unfold isNormalMod isBilinearOp isDerivation isLinearMap
      repeat' first | constructor | intro
      all_goals
        funext i
        fin_cases i <;> simp [spiralHeintzeBracket, spiralModMap] <;> ring
    have sk (x) : isSkewSymm (spiralModMap b x) := by
      intro y z
      simp [dot, Fin.sum_univ_three, spiralModMap]
      ring
    have eq : modBracket (spiralHeintzeBracket a b) (spiralModMap b) =
        spiralHeintzeBracket a 0 := by
      funext x y i
      fin_cases i <;> simp [modBracket, spiralHeintzeBracket, spiralModMap] <;> ring
    refine ⟨lie, norm, sk, eq, ?_, ?_, ?_⟩
    · intro hb l v v0 hv e
      have p := congrFun e 1
      have q := congrFun e 2
      simp [spiralHeintzeBracket, stdBasis, v0] at p q
      have t : b * (v 1 ^ 2 + v 2 ^ 2) = 0 := by
        linear_combination v 1 * q - v 2 * p
      have u := (mul_eq_zero.mp t).resolve_left hb
      rcases hv with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 2)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1)]
    · intro x v v0
      funext i
      fin_cases i <;> simp [spiralHeintzeBracket, v0] <;> ring
    · intro x y
      have rr := (curve lie norm sk).2 x y y
      rw [eq] at rr
      have lc (u v : V K 3) : leviCivita (spiralHeintzeBracket a 0) u v =
          ![a * (u 1 * v 1 + u 2 * v 2), -a * u 1 * v 0, -a * u 2 * v 0] := by
        funext i
        fin_cases i <;> simp [leviCivita, dot, Fin.sum_univ_three, stdBasis,
          spiralHeintzeBracket] <;> ring
      have val : dot (riemannCurv (spiralHeintzeBracket a 0) x y y) x =
          -(a*a) * (dot x x * dot y y - dot x y * dot x y) := by
        simp [riemannCurv, lc, dot, Fin.sum_univ_three, spiralHeintzeBracket]
        ring
      rw [← rr, val]
      refine ⟨rfl, rfl, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg a)) ?_⟩
      have gram : dot x x * dot y y - dot x y * dot x y =
          (x 0*y 1-x 1*y 0)^2 + (x 0*y 2-x 2*y 0)^2 + (x 1*y 2-x 2*y 1)^2 := by
        simp [dot, Fin.sum_univ_three]
        ring
      rw [gram]
      positivity
