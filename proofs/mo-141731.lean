import OMAStatements.S_mo_141731
import Mathlib

-- Problem: mo-141731
-- Upstream: https://mathoverflow.net/questions/141731
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.X
open OMA.S_mo_141731

theorem push4 (a0 a1 a2 a3 e0 e1 e2 e3 α β γ δ : Int)
    (h0 : e0 = (a1 - a0) * (a2 - a0) * (a3 - a0))
    (h1 : e1 = (a0 - a1) * (a2 - a1) * (a3 - a1))
    (h2 : e2 = (a0 - a2) * (a1 - a2) * (a3 - a2))
    (h3 : e3 = (a0 - a3) * (a1 - a3) * (a2 - a3))
    (f0 f1 f2 f3 : Int)
    (g0 : f0 = α + β * a0 + γ * (a0 * a0) + δ * (a0 * a0 * a0))
    (g1 : f1 = α + β * a1 + γ * (a1 * a1) + δ * (a1 * a1 * a1))
    (g2 : f2 = α + β * a2 + γ * (a2 * a2) + δ * (a2 * a2 * a2))
    (g3 : f3 = α + β * a3 + γ * (a3 * a3) + δ * (a3 * a3 * a3)) :
    f0 * e1 * e2 * e3 + f1 * e0 * e2 * e3 + f2 * e0 * e1 * e3 + f3 * e0 * e1 * e2
      = -δ * (e0 * e1 * e2 * e3) := by
  have key : f0 * ((a2 - a1) * (a3 - a1) * (a3 - a2)) - f1 * ((a2 - a0) * (a3 - a0) * (a3 - a2))
      + f2 * ((a1 - a0) * (a3 - a0) * (a3 - a1)) - f3 * ((a1 - a0) * (a2 - a0) * (a2 - a1))
      = -δ * ((a1 - a0) * (a2 - a0) * (a3 - a0) * (a2 - a1) * (a3 - a1) * (a3 - a2)) := by
    subst g0 g1 g2 g3
    clear h0 h1 h2 h3
    grind
  have n1 : a0 - a1 = -(a1 - a0) := by omega
  have n2 : a0 - a2 = -(a2 - a0) := by omega
  have n3 : a0 - a3 = -(a3 - a0) := by omega
  have n4 : a1 - a2 = -(a2 - a1) := by omega
  have n5 : a1 - a3 = -(a3 - a1) := by omega
  have n6 : a2 - a3 = -(a3 - a2) := by omega
  rw [n1] at h1
  rw [n2, n4] at h2
  rw [n3, n5, n6] at h3
  clear n1 n2 n3 n4 n5 n6 g0 g1 g2 g3
  generalize a1 - a0 = x at *
  generalize a2 - a0 = y at *
  generalize a3 - a0 = z at *
  generalize a2 - a1 = u at *
  generalize a3 - a1 = v at *
  generalize a3 - a2 = w at *
  subst h0 h1 h2 h3
  have e : f0 * (-x * u * v) * (-y * -u * w) * (-z * -v * -w) + f1 * (x * y * z) * (-y * -u * w) * (-z * -v * -w)
      + f2 * (x * y * z) * (-x * u * v) * (-z * -v * -w) + f3 * (x * y * z) * (-x * u * v) * (-y * -u * w)
      = (x * y * z * u * v * w) * (f0 * (u * v * w) - f1 * (y * z * w) + f2 * (x * z * v) - f3 * (x * y * u)) := by
    clear key
    grind
  rw [e, key]
  clear e key
  grind

theorem push (D : CP3FixedData) (h : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i)
    (f : Fin 4 → Int) (α β γ δ : Int)
    (g : ∀ i, f i = α + β * D.a i + γ * (D.a i * D.a i) + δ * (D.a i * D.a i * D.a i)) :
    D.abbvNum f = -δ * D.totalEuler :=
  push4 (D.a 0) (D.a 1) (D.a 2) (D.a 3) _ _ _ _ α β γ δ (h 0) (h 1) (h 2) (h 3)
    _ _ _ _ (g 0) (g 1) (g 2) (g 3)

theorem smooth (D : CP3FixedData) (h : ∀ i : Fin 4, (D.w i).euler = D.cohomEuler i)
    (α β : Int) (hp : ∀ i, (D.w i).p1 = α + β * D.a i + 4 * (D.a i * D.a i))
    (hg : ∀ t : Int, D.gsigCleared t = 0) : D.IsSmoothCP3 := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, hg⟩
  · rw [push D h _ 1 0 0 0 (fun i => by grind)]; grind
  · rw [push D h _ 0 1 0 0 (fun i => by grind)]; grind
  · rw [push D h _ 0 0 1 0 (fun i => by grind)]; grind
  · rw [push D h _ 0 0 0 1 (fun i => by grind)]; grind
  · rw [push D h _ α β 4 0 (fun i => by rw [hp i]; grind)]; grind
  · rw [push D h _ 0 α β 4 (fun i => by rw [hp i]; grind)]

def U (t d : Int) : Int := intSign d * (t ^ d.natAbs + 1)
def M (t d : Int) : Int := t ^ d.natAbs - 1

theorem sg_pos {d : Int} (h : 0 < d) : intSign d = 1 := if_pos h
theorem sg_neg {d : Int} (h : d < 0) : intSign d = -1 := if_neg (by omega)

theorem sign_mul (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    intSign (a * b) = intSign a * intSign b := by
  rcases Int.lt_or_gt_of_ne ha with h | h <;> rcases Int.lt_or_gt_of_ne hb with h' | h'
  · rw [sg_pos (Int.mul_pos_of_neg_of_neg h h'), sg_neg h, sg_neg h']; rfl
  · rw [sg_neg (Int.mul_neg_of_neg_of_pos h h'), sg_neg h, sg_pos h']; rfl
  · rw [sg_neg (Int.mul_neg_of_pos_of_neg h h'), sg_pos h, sg_neg h']; rfl
  · rw [sg_pos (Int.mul_pos h h'), sg_pos h, sg_pos h']; rfl

theorem gnum (w : WeightTriple) (t : Int) : w.gsigNum t = U t w.w1 * U t w.w2 * U t w.w3 := by
  unfold WeightTriple.gsigNum WeightTriple.euler U
  rw [sign_mul _ _ (Int.mul_ne_zero w.hw1 w.hw2) w.hw3, sign_mul _ _ w.hw1 w.hw2]
  grind

theorem gden (w : WeightTriple) (t : Int) : w.gsigDen t = M t w.w1 * M t w.w2 * M t w.w3 := rfl

theorem U_neg (t d : Int) (h : d ≠ 0) : U t (-d) = -U t d := by
  unfold U
  rw [Int.natAbs_neg]
  rcases Int.lt_or_gt_of_ne h with h | h
  · rw [sg_neg h, sg_pos (by omega)]; grind
  · rw [sg_pos h, sg_neg (by omega)]; grind

theorem M_neg (t d : Int) : M t (-d) = M t d := by
  unfold M
  rw [Int.natAbs_neg]

theorem tri (t d e f : Int) (hf : f = d + e) (h1 : d ≠ 0) (h2 : e ≠ 0) (h3 : f ≠ 0) :
    U t d * U t e * M t f - U t e * U t f * M t d - U t f * U t d * M t e
      + M t d * M t e * M t f = 0 := by
  unfold U M
  rcases Int.lt_or_gt_of_ne h1 with a | a <;> rcases Int.lt_or_gt_of_ne h2 with b | b <;>
    rcases Int.lt_or_gt_of_ne h3 with c | c <;> try omega
  · have : f.natAbs = d.natAbs + e.natAbs := by omega
    rw [this, Int.pow_add, sg_neg a, sg_neg b, sg_neg c]; grind
  · have : d.natAbs = f.natAbs + e.natAbs := by omega
    rw [this, Int.pow_add, sg_neg a, sg_pos b, sg_neg c]; grind
  · have : e.natAbs = f.natAbs + d.natAbs := by omega
    rw [this, Int.pow_add, sg_neg a, sg_pos b, sg_pos c]; grind
  · have : e.natAbs = f.natAbs + d.natAbs := by omega
    rw [this, Int.pow_add, sg_pos a, sg_neg b, sg_neg c]; grind
  · have : d.natAbs = f.natAbs + e.natAbs := by omega
    rw [this, Int.pow_add, sg_pos a, sg_neg b, sg_pos c]; grind
  · have : f.natAbs = d.natAbs + e.natAbs := by omega
    rw [this, Int.pow_add, sg_pos a, sg_pos b, sg_pos c]; grind

theorem comb (u01 u02 u03 u12 u13 u23 m01 m02 m03 m12 m13 m23 : Int)
    (r012 : u01 * u12 * m02 - u12 * u02 * m01 - u02 * u01 * m12 + m01 * m12 * m02 = 0)
    (r013 : u01 * u13 * m03 - u13 * u03 * m01 - u03 * u01 * m13 + m01 * m13 * m03 = 0)
    (r123 : u12 * u23 * m13 - u23 * u13 * m12 - u13 * u12 * m23 + m12 * m23 * m13 = 0)
    (r023 : u02 * u23 * m03 - u23 * u03 * m02 - u03 * u02 * m23 + m02 * m23 * m03 = 0) :
    u01 * u02 * u03 * (m12 * m13 * m23) - u01 * u12 * u13 * (m02 * m03 * m23)
      + u02 * u12 * u23 * (m01 * m03 * m13) - u03 * u13 * u23 * (m01 * m02 * m12) = 0 := by
  have : u01 * u02 * u03 * (m12 * m13 * m23) - u01 * u12 * u13 * (m02 * m03 * m23)
      + u02 * u12 * u23 * (m01 * m03 * m13) - u03 * u13 * u23 * (m01 * m02 * m12)
      = -(u13 * m03 * m23) * (u01 * u12 * m02 - u12 * u02 * m01 - u02 * u01 * m12 + m01 * m12 * m02)
        - (u02 * m12 * m23) * (u01 * u13 * m03 - u13 * u03 * m01 - u03 * u01 * m13 + m01 * m13 * m03)
        + (u02 * m01 * m03) * (u12 * u23 * m13 - u23 * u13 * m12 - u13 * u12 * m23 + m12 * m23 * m13)
        + (u13 * m01 * m12) * (u02 * u23 * m03 - u23 * u03 * m02 - u03 * u02 * m23 + m02 * m23 * m03) := by
    clear r012 r013 r123 r023
    grind
  rw [this, r012, r013, r123, r023]
  simp

theorem lin_gsig (a : Fin 4 → Int) (ha : ∀ i j : Fin 4, a i = a j → i = j) (t : Int) :
    (linearCP3Data a ha).gsigCleared t = 0 := by
  have d01 : a 1 - a 0 ≠ 0 := fun h => absurd (ha 1 0 (by omega)) (by decide)
  have d02 : a 2 - a 0 ≠ 0 := fun h => absurd (ha 2 0 (by omega)) (by decide)
  have d03 : a 3 - a 0 ≠ 0 := fun h => absurd (ha 3 0 (by omega)) (by decide)
  have d12 : a 2 - a 1 ≠ 0 := fun h => absurd (ha 2 1 (by omega)) (by decide)
  have d13 : a 3 - a 1 ≠ 0 := fun h => absurd (ha 3 1 (by omega)) (by decide)
  have d23 : a 3 - a 2 ≠ 0 := fun h => absurd (ha 3 2 (by omega)) (by decide)
  have c := comb _ _ _ _ _ _ _ _ _ _ _ _
    (tri t (a 1 - a 0) (a 2 - a 1) (a 2 - a 0) (by omega) d01 d12 d02)
    (tri t (a 1 - a 0) (a 3 - a 1) (a 3 - a 0) (by omega) d01 d13 d03)
    (tri t (a 2 - a 1) (a 3 - a 2) (a 3 - a 1) (by omega) d12 d23 d13)
    (tri t (a 2 - a 0) (a 3 - a 2) (a 3 - a 0) (by omega) d02 d23 d03)
  unfold CP3FixedData.gsigCleared
  simp only [gnum, gden]
  change U t (a 1 - a 0) * U t (a 2 - a 0) * U t (a 3 - a 0)
      * (M t (a 0 - a 1) * M t (a 2 - a 1) * M t (a 3 - a 1))
      * (M t (a 0 - a 2) * M t (a 1 - a 2) * M t (a 3 - a 2))
      * (M t (a 0 - a 3) * M t (a 1 - a 3) * M t (a 2 - a 3))
    + U t (a 0 - a 1) * U t (a 2 - a 1) * U t (a 3 - a 1)
      * (M t (a 1 - a 0) * M t (a 2 - a 0) * M t (a 3 - a 0))
      * (M t (a 0 - a 2) * M t (a 1 - a 2) * M t (a 3 - a 2))
      * (M t (a 0 - a 3) * M t (a 1 - a 3) * M t (a 2 - a 3))
    + U t (a 0 - a 2) * U t (a 1 - a 2) * U t (a 3 - a 2)
      * (M t (a 1 - a 0) * M t (a 2 - a 0) * M t (a 3 - a 0))
      * (M t (a 0 - a 1) * M t (a 2 - a 1) * M t (a 3 - a 1))
      * (M t (a 0 - a 3) * M t (a 1 - a 3) * M t (a 2 - a 3))
    + U t (a 0 - a 3) * U t (a 1 - a 3) * U t (a 2 - a 3)
      * (M t (a 1 - a 0) * M t (a 2 - a 0) * M t (a 3 - a 0))
      * (M t (a 0 - a 1) * M t (a 2 - a 1) * M t (a 3 - a 1))
      * (M t (a 0 - a 2) * M t (a 1 - a 2) * M t (a 3 - a 2)) = 0
  rw [show a 0 - a 1 = -(a 1 - a 0) by omega, show a 0 - a 2 = -(a 2 - a 0) by omega,
    show a 0 - a 3 = -(a 3 - a 0) by omega, show a 1 - a 2 = -(a 2 - a 1) by omega,
    show a 1 - a 3 = -(a 3 - a 1) by omega, show a 2 - a 3 = -(a 3 - a 2) by omega]
  simp only [M_neg, U_neg t _ d01, U_neg t _ d02, U_neg t _ d03, U_neg t _ d12, U_neg t _ d13,
    U_neg t _ d23]
  clear d01 d02 d03 d12 d13 d23
  generalize U t (a 1 - a 0) = u01 at *
  generalize U t (a 2 - a 0) = u02 at *
  generalize U t (a 3 - a 0) = u03 at *
  generalize U t (a 2 - a 1) = u12 at *
  generalize U t (a 3 - a 1) = u13 at *
  generalize U t (a 3 - a 2) = u23 at *
  generalize M t (a 1 - a 0) = m01 at *
  generalize M t (a 2 - a 0) = m02 at *
  generalize M t (a 3 - a 0) = m03 at *
  generalize M t (a 2 - a 1) = m12 at *
  generalize M t (a 3 - a 1) = m13 at *
  generalize M t (a 3 - a 2) = m23 at *
  have h := congrArg (fun z => (m01 * m02 * m03 * m12 * m13 * m23) * z) c
  simp only [Int.mul_zero] at h
  rw [← h]
  clear h c
  grind

theorem fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

theorem part1 (a : Fin 4 → Int) (ha : ∀ i j : Fin 4, a i = a j → i = j) :
    (linearCP3Data a ha).IsStandardAlmostComplexCP3 := by
  have he : ∀ i : Fin 4, ((linearCP3Data a ha).w i).euler = (linearCP3Data a ha).cohomEuler i :=
    fin4 rfl rfl rfl rfl
  have hc1 : ∀ i : Fin 4, ((linearCP3Data a ha).w i).c1
      = (a 0 + a 1 + a 2 + a 3) - 4 * a i := by
    refine fin4 ?_ ?_ ?_ ?_
    · change (a 1 - a 0) + (a 2 - a 0) + (a 3 - a 0) = _; omega
    · change (a 0 - a 1) + (a 2 - a 1) + (a 3 - a 1) = _; omega
    · change (a 0 - a 2) + (a 1 - a 2) + (a 3 - a 2) = _; omega
    · change (a 0 - a 3) + (a 1 - a 3) + (a 2 - a 3) = _; omega
  have hp1 : ∀ i : Fin 4, ((linearCP3Data a ha).w i).p1
      = (a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3) + (-2 * (a 0 + a 1 + a 2 + a 3)) * a i
        + 4 * (a i * a i) := by
    refine fin4 ?_ ?_ ?_ ?_
    · change (a 1 - a 0) * (a 1 - a 0) + (a 2 - a 0) * (a 2 - a 0) + (a 3 - a 0) * (a 3 - a 0) = _
      grind
    · change (a 0 - a 1) * (a 0 - a 1) + (a 2 - a 1) * (a 2 - a 1) + (a 3 - a 1) * (a 3 - a 1) = _
      grind
    · change (a 0 - a 2) * (a 0 - a 2) + (a 1 - a 2) * (a 1 - a 2) + (a 3 - a 2) * (a 3 - a 2) = _
      grind
    · change (a 0 - a 3) * (a 0 - a 3) + (a 1 - a 3) * (a 1 - a 3) + (a 2 - a 3) * (a 2 - a 3) = _
      grind
  have hc2 : ∀ i : Fin 4, ((linearCP3Data a ha).w i).c2
      = (a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3)
        + (-3 * (a 0 + a 1 + a 2 + a 3)) * a i + 6 * (a i * a i) := by
    refine fin4 ?_ ?_ ?_ ?_
    · change (a 1 - a 0) * (a 2 - a 0) + (a 2 - a 0) * (a 3 - a 0) + (a 3 - a 0) * (a 1 - a 0) = _
      grind
    · change (a 0 - a 1) * (a 2 - a 1) + (a 2 - a 1) * (a 3 - a 1) + (a 3 - a 1) * (a 0 - a 1) = _
      grind
    · change (a 0 - a 2) * (a 1 - a 2) + (a 1 - a 2) * (a 3 - a 2) + (a 3 - a 2) * (a 0 - a 2) = _
      grind
    · change (a 0 - a 3) * (a 1 - a 3) + (a 1 - a 3) * (a 2 - a 3) + (a 2 - a 3) * (a 0 - a 3) = _
      grind
  have hs := smooth _ he _ _ hp1 (lin_gsig a ha)
  have ea : ∀ i, (linearCP3Data a ha).a i = a i := fun _ => rfl
  generalize linearCP3Data a ha = D at *
  generalize a 0 + a 1 + a 2 + a 3 = s at *
  generalize a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3 = e at *
  refine ⟨hs, ⟨s, fun i => by rw [hc1, ea]⟩, ?_, ?_, ?_, ?_⟩
  · rw [push D he _ e (-3 * s) 6 0 (fun i => by simp only [hc2, ea]; grind)]; grind
  · rw [push D he _ 0 e (-3 * s) 6 (fun i => by simp only [hc2, ea]; grind)]
  · rw [push D he _ (s * s * s) (-12 * (s * s)) (48 * s) (-64)
      (fun i => by simp only [hc1, ea]; grind)]; grind
  · rw [push D he _ (s * e) (-3 * (s * s) - 4 * e) (18 * s) (-24)
      (fun i => by simp only [hc1, hc2, ea]; grind)]; grind

theorem gs_cancel (D : CP3FixedData) (t : Int)
    (h1 : (D.w 3).gsigNum t = -(D.w 0).gsigNum t) (h2 : (D.w 3).gsigDen t = (D.w 0).gsigDen t)
    (h3 : (D.w 2).gsigNum t = -(D.w 1).gsigNum t) (h4 : (D.w 2).gsigDen t = (D.w 1).gsigDen t) :
    D.gsigCleared t = 0 := by
  unfold CP3FixedData.gsigCleared
  rw [h1, h2, h3, h4]
  grind

theorem smooth1 (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) : (petrieFamily1 p q hp hq).IsSmoothCP3 := by
  have hN : 2 * 2 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
  refine smooth _ ?_ (p * p + q * q + (p * q + 1) * (p * q + 1)) (-4 * (p * q) - 4) ?_ ?_
  · refine fin4 ?_ ?_ ?_ ?_
    · change p * q * (p * q + 1) = (1 - 0) * (p * q - 0) * (p * q + 1 - 0); grind
    · change -p * q * (p * q - 1) = (0 - 1) * (p * q - 1) * (p * q + 1 - 1); grind
    · change -p * -q * (p * q - 1) = (0 - p * q) * (1 - p * q) * (p * q + 1 - p * q); grind
    · change -p * -q * -(p * q + 1) = (0 - (p * q + 1)) * (1 - (p * q + 1)) * (p * q - (p * q + 1))
      grind
  · refine fin4 ?_ ?_ ?_ ?_
    · change p * p + q * q + (p * q + 1) * (p * q + 1) = _ + _ * 0 + 4 * (0 * 0); grind
    · change -p * -p + q * q + (p * q - 1) * (p * q - 1) = _ + _ * 1 + 4 * (1 * 1); grind
    · change -p * -p + -q * -q + (p * q - 1) * (p * q - 1)
        = _ + _ * (p * q) + 4 * (p * q * (p * q)); grind
    · change -p * -p + -q * -q + -(p * q + 1) * -(p * q + 1)
        = _ + _ * (p * q + 1) + 4 * ((p * q + 1) * (p * q + 1)); grind
  · intro t
    apply gs_cancel
    · rw [gnum, gnum]
      change U t (-p) * U t (-q) * U t (-(p * q + 1)) = -(U t p * U t q * U t (p * q + 1))
      rw [U_neg t p (by omega), U_neg t q (by omega), U_neg t (p * q + 1) (by omega)]; grind
    · rw [gden, gden]
      change M t (-p) * M t (-q) * M t (-(p * q + 1)) = (M t p * M t q * M t (p * q + 1))
      simp only [M_neg]
    · rw [gnum, gnum]
      change U t (-p) * U t (-q) * U t (p * q - 1) = -(U t (-p) * U t q * U t (p * q - 1))
      rw [U_neg t q (by omega)]; grind
    · rw [gden, gden]
      change M t (-p) * M t (-q) * M t (p * q - 1) = (M t (-p) * M t q * M t (p * q - 1))
      simp only [M_neg]

theorem smooth2 (p q : Int) (hp : 2 ≤ p) (hq : p < q) : (petrieFamily2 p q hp hq).IsSmoothCP3 := by
  have hN : 2 * 2 ≤ p * q := Int.mul_le_mul hp (by omega) (by omega) (by omega)
  refine smooth _ ?_ (1 + p * q * (p * q) + (p + q) * (p + q)) (-4 * (p + q)) ?_ ?_
  · refine fin4 ?_ ?_ ?_ ?_
    · change 1 * (p * q) * (p + q) = (p - 0) * (q - 0) * (p + q - 0); grind
    · change -1 * (p * q) * (q - p) = (0 - p) * (q - p) * (p + q - p); grind
    · change -1 * -(p * q) * (q - p) = (0 - q) * (p - q) * (p + q - q); grind
    · change -1 * -(p * q) * -(p + q) = (0 - (p + q)) * (p - (p + q)) * (q - (p + q)); grind
  · refine fin4 ?_ ?_ ?_ ?_
    · change 1 * 1 + p * q * (p * q) + (p + q) * (p + q) = _ + _ * 0 + 4 * (0 * 0); grind
    · change -1 * -1 + p * q * (p * q) + (q - p) * (q - p) = _ + _ * p + 4 * (p * p); grind
    · change -1 * -1 + -(p * q) * -(p * q) + (q - p) * (q - p) = _ + _ * q + 4 * (q * q); grind
    · change -1 * -1 + -(p * q) * -(p * q) + -(p + q) * -(p + q)
        = _ + _ * (p + q) + 4 * ((p + q) * (p + q)); grind
  · intro t
    apply gs_cancel
    · rw [gnum, gnum]
      change U t (-1) * U t (-(p * q)) * U t (-(p + q)) = -(U t 1 * U t (p * q) * U t (p + q))
      rw [U_neg t 1 (by omega), U_neg t (p * q) (by omega), U_neg t (p + q) (by omega)]; grind
    · rw [gden, gden]
      change M t (-1) * M t (-(p * q)) * M t (-(p + q)) = (M t 1 * M t (p * q) * M t (p + q))
      simp only [M_neg]
    · rw [gnum, gnum]
      change U t (-1) * U t (-(p * q)) * U t (q - p) = -(U t (-1) * U t (p * q) * U t (q - p))
      rw [U_neg t (p * q) (by omega)]; grind
    · rw [gden, gden]
      change M t (-1) * M t (-(p * q)) * M t (q - p) = (M t (-1) * M t (p * q) * M t (q - p))
      simp only [M_neg]

theorem mags (b : Fin 4 → Int) (hb : ∀ i j : Fin 4, b i = b j → i = j) (u : WeightTriple) :
    ∀ r : Fin 4, u.SameMags ((linearCP3Data b hb).w r) →
    (∀ j, j ≠ r → (b j - b r).natAbs = u.w1.natAbs ∨ (b j - b r).natAbs = u.w2.natAbs ∨
      (b j - b r).natAbs = u.w3.natAbs) ∧
    (∃ j, j ≠ r ∧ (b j - b r).natAbs = u.w2.natAbs) ∧
    (∃ j, j ≠ r ∧ (b j - b r).natAbs = u.w3.natAbs) := by
  have aux : ∀ (r x y z : Fin 4), x ≠ r → y ≠ r → z ≠ r → (∀ j, j ≠ r → j = x ∨ j = y ∨ j = z) →
      SameUnorderedTriple
        (Int.ofNat u.w1.natAbs, Int.ofNat u.w2.natAbs, Int.ofNat u.w3.natAbs)
        (Int.ofNat (b x - b r).natAbs, Int.ofNat (b y - b r).natAbs, Int.ofNat (b z - b r).natAbs) →
      (∀ j, j ≠ r → (b j - b r).natAbs = u.w1.natAbs ∨ (b j - b r).natAbs = u.w2.natAbs ∨
        (b j - b r).natAbs = u.w3.natAbs) ∧
      (∃ j, j ≠ r ∧ (b j - b r).natAbs = u.w2.natAbs) ∧
      (∃ j, j ≠ r ∧ (b j - b r).natAbs = u.w3.natAbs) := by
    intro r x y z hx hy hz hall h
    simp only [SameUnorderedTriple, Int.ofNat_eq_natCast, Int.natCast_inj] at h
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases hall j hj with rfl | rfl | rfl <;> omega
    · rcases h with h | h | h | h | h | h
      · exact ⟨y, hy, h.2.1.symm⟩
      · exact ⟨z, hz, h.2.1.symm⟩
      · exact ⟨x, hx, h.2.1.symm⟩
      · exact ⟨z, hz, h.2.1.symm⟩
      · exact ⟨x, hx, h.2.1.symm⟩
      · exact ⟨y, hy, h.2.1.symm⟩
    · rcases h with h | h | h | h | h | h
      · exact ⟨z, hz, h.2.2.symm⟩
      · exact ⟨y, hy, h.2.2.symm⟩
      · exact ⟨z, hz, h.2.2.symm⟩
      · exact ⟨x, hx, h.2.2.symm⟩
      · exact ⟨y, hy, h.2.2.symm⟩
      · exact ⟨x, hx, h.2.2.symm⟩
  refine fin4 ?_ ?_ ?_ ?_
  · exact aux 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact aux 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact aux 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
  · exact aux 3 0 1 2 (by decide) (by decide) (by decide) (by decide)

theorem surj (f : Fin 4 → Fin 4) (h : ∀ i j, f i = f j → i = j) (j : Fin 4) :
    j = f 0 ∨ j = f 1 ∨ j = f 2 ∨ j = f 3 := by
  have a1 : f 0 ≠ f 1 := fun e => absurd (h _ _ e) (by decide)
  have a2 : f 0 ≠ f 2 := fun e => absurd (h _ _ e) (by decide)
  have a3 : f 0 ≠ f 3 := fun e => absurd (h _ _ e) (by decide)
  have a4 : f 1 ≠ f 2 := fun e => absurd (h _ _ e) (by decide)
  have a5 : f 1 ≠ f 3 := fun e => absurd (h _ _ e) (by decide)
  have a6 : f 2 ≠ f 3 := fun e => absurd (h _ _ e) (by decide)
  omega

theorem mul_ge (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) : p + q ≤ p * q := by
  have : 0 ≤ (p - 2) * (q - 2) := Int.mul_nonneg (by omega) (by omega)
  have e : (p - 2) * (q - 2) = p * q - 2 * p - 2 * q + 4 := by grind
  omega

theorem nonlin1 (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ (petrieFamily1 p q hp hq).IsLinearSmooth := by
  rintro ⟨b, hb, f, hf, h⟩
  have hN := mul_ge p q hp hq
  have hN1 : 2 * q ≤ p * q := Int.mul_le_mul_of_nonneg_right hp (by omega)
  have hN2 : p * 2 ≤ p * q := Int.mul_le_mul_of_nonneg_left hq (by omega)
  obtain ⟨m0, -, j, hj, e0⟩ := mags b hb _ _ (h 0)
  obtain ⟨m1, -, -⟩ := mags b hb _ _ (h 1)
  obtain ⟨m2, -, -⟩ := mags b hb _ _ (h 2)
  obtain ⟨m3, -, -⟩ := mags b hb _ _ (h 3)
  have n01 : f 1 ≠ f 0 := fun e => absurd (hf _ _ e) (by decide)
  have n31 : f 1 ≠ f 3 := fun e => absurd (hf _ _ e) (by decide)
  change ∀ j, j ≠ f 0 → (b j - b (f 0)).natAbs = p.natAbs ∨ (b j - b (f 0)).natAbs = q.natAbs ∨
    (b j - b (f 0)).natAbs = (p * q + 1).natAbs at m0
  change ∀ j, j ≠ f 1 → (b j - b (f 1)).natAbs = (-p).natAbs ∨ (b j - b (f 1)).natAbs = q.natAbs ∨
    (b j - b (f 1)).natAbs = (p * q - 1).natAbs at m1
  change ∀ j, j ≠ f 2 → (b j - b (f 2)).natAbs = (-p).natAbs ∨ (b j - b (f 2)).natAbs = (-q).natAbs ∨
    (b j - b (f 2)).natAbs = (p * q - 1).natAbs at m2
  change ∀ j, j ≠ f 3 → (b j - b (f 3)).natAbs = (-p).natAbs ∨ (b j - b (f 3)).natAbs = (-q).natAbs ∨
    (b j - b (f 3)).natAbs = (-(p * q + 1)).natAbs at m3
  change (b j - b (f 0)).natAbs = (p * q + 1).natAbs at e0
  clear h
  generalize p * q = N at *
  rcases surj f hf j with r | r | r | r
  · exact hj r
  · subst r
    have := m1 (f 0) (Ne.symm n01)
    omega
  · subst r
    have := m2 (f 0) (Ne.symm hj)
    omega
  · subst r
    have x1 := m0 (f 1) n01
    have x2 := m1 (f 0) (Ne.symm n01)
    have x3 := m3 (f 1) n31
    have x4 := m1 (f 3) (Ne.symm n31)
    clear m0 m1 m2 m3
    have y1 : (b (f 1) - b (f 0)).natAbs = p.natAbs ∨ (b (f 1) - b (f 0)).natAbs = q.natAbs := by
      clear x3 x4 e0; omega
    have y2 : (b (f 1) - b (f 3)).natAbs = p.natAbs ∨ (b (f 1) - b (f 3)).natAbs = q.natAbs := by
      clear x1 x2 e0; omega
    clear x1 x2 x3 x4
    omega

theorem nonlin2 (p q : Int) (hp : 2 ≤ p) (hq : p < q) :
    ¬ (petrieFamily2 p q hp hq).IsLinearSmooth := by
  rintro ⟨b, hb, f, hf, h⟩
  have hN := mul_ge p q hp (by omega)
  have all : ∀ i, (∀ j, j ≠ f i → (b j - b (f i)).natAbs ≤ (p * q).natAbs) ∧
      ∃ j, j ≠ f i ∧ (b j - b (f i)).natAbs = (p * q).natAbs := by
    refine fin4 ?_ ?_ ?_ ?_
    · obtain ⟨m, e, -⟩ := mags b hb _ _ (h 0)
      refine ⟨fun j hj => ?_, e⟩
      have := m j hj
      change _ = (1 : Int).natAbs ∨ _ = (p * q).natAbs ∨ _ = (p + q).natAbs at this
      omega
    · obtain ⟨m, e, -⟩ := mags b hb _ _ (h 1)
      refine ⟨fun j hj => ?_, e⟩
      have := m j hj
      change _ = (-1 : Int).natAbs ∨ _ = (p * q).natAbs ∨ _ = (q - p).natAbs at this
      omega
    · obtain ⟨m, ⟨j, hj, e⟩, -⟩ := mags b hb _ _ (h 2)
      change _ = (-(p * q)).natAbs at e
      refine ⟨fun j hj => ?_, j, hj, by omega⟩
      have := m j hj
      change _ = (-1 : Int).natAbs ∨ _ = (-(p * q)).natAbs ∨ _ = (q - p).natAbs at this
      omega
    · obtain ⟨m, ⟨j, hj, e⟩, -⟩ := mags b hb _ _ (h 3)
      change _ = (-(p * q)).natAbs at e
      refine ⟨fun j hj => ?_, j, hj, by omega⟩
      have := m j hj
      change _ = (-1 : Int).natAbs ∨ _ = (-(p * q)).natAbs ∨ _ = (-(p + q)).natAbs at this
      omega
  have all' : ∀ r, (∀ j, j ≠ r → (b j - b r).natAbs ≤ (p * q).natAbs) ∧
      ∃ j, j ≠ r ∧ (b j - b r).natAbs = (p * q).natAbs := by
    intro r
    rcases surj f hf r with e | e | e | e <;> rw [e] <;> exact all _
  clear all h
  generalize p * q = N at *
  have le : ∀ r j, (b j - b r).natAbs ≤ N.natAbs := by
    intro r j
    by_cases hj : j = r
    · subst hj; omega
    · exact (all' r).1 j hj
  obtain ⟨j, hj, e⟩ := (all' 0).2
  obtain ⟨s, s0, sj⟩ : ∃ s : Fin 4, s ≠ 0 ∧ s ≠ j := by
    by_cases h1 : j = 1
    · exact ⟨2, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
  obtain ⟨k, hk, e'⟩ := (all' s).2
  have x1 : b s ≠ b 0 := fun h => s0 (hb _ _ h)
  have x2 : b s ≠ b j := fun h => sj (hb _ _ h)
  have y1 := le 0 s
  have y2 := le j s
  have y3 := le 0 k
  have y4 := le j k
  omega

theorem core (x y z A B C : Int) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : A.natAbs = x.natAbs) (hy : B.natAbs = y.natAbs) (hz : C.natAbs = z.natAbs)
    (E S : Int) (hE : E = x * y * z) (hS : S = x + y + z) :
    (0 < E → S = A + B + C ∨ S = A - B - C ∨ S = -A + B - C ∨ S = -A - B + C) ∧
    (E < 0 → S = -A - B - C ∨ S = -A + B + C ∨ S = A - B + C ∨ S = A + B - C) := by
  have hP : 0 < A * B * C := Int.mul_pos (Int.mul_pos hA hB) hC
  have hx' : x = A ∨ x = -A := by omega
  have hy' : y = B ∨ y = -B := by omega
  have hz' : z = C ∨ z = -C := by omega
  clear hx hy hz
  rcases hx' with hx | hx <;> rcases hy' with hy | hy <;> rcases hz' with hz | hz <;>
    rw [hx, hy, hz] at hE hS <;> clear hx hy hz <;>
    (try simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hE) <;>
    generalize A * B * C = P at * <;> constructor <;> intro h <;>
    first
    | (exfalso; clear hS; omega)
    | (clear hE hP h; omega)

theorem lift_c1 (u v : WeightTriple) (h : u.IsOrientedLift v) (A B C : Int)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : u.w1.natAbs = A.natAbs) (h2 : u.w2.natAbs = B.natAbs) (h3 : u.w3.natAbs = C.natAbs) :
    (0 < u.euler → v.c1 = A + B + C ∨ v.c1 = A - B - C ∨ v.c1 = -A + B - C ∨ v.c1 = -A - B + C) ∧
    (u.euler < 0 → v.c1 = -A - B - C ∨ v.c1 = -A + B + C ∨ v.c1 = A - B + C ∨ v.c1 = A + B - C) := by
  obtain ⟨hs, he⟩ := h
  simp only [WeightTriple.SameMags, SameUnorderedTriple, Int.ofNat_eq_natCast, Int.natCast_inj] at hs
  rw [← he]
  clear he
  unfold WeightTriple.euler WeightTriple.c1
  rw [h1, h2, h3] at hs
  rcases hs with h | h | h | h | h | h <;>
    exact core _ _ _ A B C hA hB hC h.1 h.2.1 h.2.2 _ _ (by ac_rfl) (by ac_rfl)

theorem lift1 (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ (petrieFamily1 p q hp hq).HasStandardAlmostComplexLift := by
  rintro ⟨v, hv, lam, hl⟩
  have hN := mul_ge p q hp hq
  have c0 := (lift_c1 _ _ (hv 0) p q (p * q + 1) (by omega) (by omega) (by omega) rfl rfl rfl).1
    (Int.mul_pos (Int.mul_pos (by omega : 0 < p) (by omega : 0 < q)) (by omega : 0 < p * q + 1))
  have c3 := (lift_c1 _ _ (hv 3) p q (p * q + 1) (by omega) (by omega) (by omega)
    (Int.natAbs_neg p) (Int.natAbs_neg q) (Int.natAbs_neg _)).2
    (Int.mul_neg_of_pos_of_neg (Int.mul_pos_of_neg_of_neg (by omega : -p < 0)
      (by omega : -q < 0)) (by omega : -(p * q + 1) < 0))
  have l : ((v 0).c1 = lam - 4 * 0 ∧ (v 3).c1 = lam - 4 * (p * q + 1)) ∨
      ((v 0).c1 = lam + 4 * 0 ∧ (v 3).c1 = lam + 4 * (p * q + 1)) :=
    hl.imp (fun h => ⟨h 0, h 3⟩) (fun h => ⟨h 0, h 3⟩)
  clear hl hv
  generalize p * q = N at *
  have b0 : -(p + q + (N + 1)) ≤ (v 0).c1 ∧ (v 0).c1 ≤ p + q + (N + 1) := by
    clear c3 l
    omega
  have b3 : -(p + q + (N + 1)) ≤ (v 3).c1 ∧ (v 3).c1 ≤ p + q + (N + 1) := by
    clear c0 l
    omega
  clear c0 c3
  omega

theorem pair (N m x y : Int) (hm : 0 < m) (hN : 2 < N)
    (hx : x = 1 + N + m ∨ x = 1 - N - m ∨ x = -1 + N - m ∨ x = -1 - N + m)
    (hy : y = -1 - N - m ∨ y = -1 + N + m ∨ y = 1 - N + m ∨ y = 1 + N - m)
    (h : x - y = 4 * m ∨ y - x = 4 * m) :
    N = 2 * m ∨ N = m + 1 ∨ N = m - 1 ∨ N = 3 * m + 1 ∨ N = 3 * m - 1 := by
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> omega

theorem lift2 (p q : Int) (hp : 2 ≤ p) (hq : p < q) :
    ¬ (petrieFamily2 p q hp hq).HasStandardAlmostComplexLift := by
  rintro ⟨v, hv, lam, hl⟩
  have hN := mul_ge p q hp (by omega)
  have c0 := (lift_c1 _ _ (hv 0) 1 (p * q) (p + q) (by omega) (by omega) (by omega) rfl rfl rfl).1
    (Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 1) (by omega : 0 < p * q)) (by omega : 0 < p + q))
  have c1 := (lift_c1 _ _ (hv 1) 1 (p * q) (q - p) (by omega) (by omega) (by omega) rfl rfl rfl).2
    (Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos (by decide : (-1:Int) < 0)
      (by omega : 0 < p * q)) (by omega : 0 < q - p))
  have c2 := (lift_c1 _ _ (hv 2) 1 (p * q) (q - p) (by omega) (by omega) (by omega) rfl
    (Int.natAbs_neg _) rfl).1
    (Int.mul_pos (Int.mul_pos_of_neg_of_neg (by decide : (-1:Int) < 0)
      (by omega : -(p * q) < 0)) (by omega : 0 < q - p))
  have c3 := (lift_c1 _ _ (hv 3) 1 (p * q) (p + q) (by omega) (by omega) (by omega) rfl
    (Int.natAbs_neg _) (Int.natAbs_neg _)).2
    (Int.mul_neg_of_pos_of_neg (Int.mul_pos_of_neg_of_neg (by decide : (-1:Int) < 0)
      (by omega : -(p * q) < 0)) (by omega : -(p + q) < 0))
  have l : ((v 0).c1 = lam - 4 * 0 ∧ (v 1).c1 = lam - 4 * p ∧ (v 2).c1 = lam - 4 * q ∧
        (v 3).c1 = lam - 4 * (p + q)) ∨
      ((v 0).c1 = lam + 4 * 0 ∧ (v 1).c1 = lam + 4 * p ∧ (v 2).c1 = lam + 4 * q ∧
        (v 3).c1 = lam + 4 * (p + q)) :=
    hl.imp (fun h => ⟨h 0, h 1, h 2, h 3⟩) (fun h => ⟨h 0, h 1, h 2, h 3⟩)
  have r1 := pair (p * q) (p + q) _ _ (by omega) (by omega) c0 c3 (by clear c0 c1 c2 c3; omega)
  have r2 := pair (p * q) (q - p) _ _ (by omega) (by omega) c2 c1 (by clear c0 c1 c2 c3; omega)
  clear c0 c1 c2 c3 l hl hv
  by_cases h2 : p = 2
  · subst h2; omega
  · have : 3 * q ≤ p * q := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem part5 (k c2 : Int) (hk : ∃ m : Int, k = 2 * m) (h : k * k - 2 * c2 = 4) :
    (∃ td : Int, k * c2 = 24 * td) ∧ (k * c2 = 24 ↔ k = 4 ∧ c2 = 6 ∧ k * k * k = 64) := by
  obtain ⟨m, rfl⟩ := hk
  have hc : c2 = 2 * (m * m) - 2 := by
    have : 2 * m * (2 * m) = 4 * (m * m) := by grind
    omega
  subst hc
  have e : 2 * m * (2 * (m * m) - 2) = 4 * (m * m * m - m) := by grind
  rw [e]
  constructor
  · obtain ⟨n, r, hr, r0, r6⟩ : ∃ n r : Int, m = 6 * n + r ∧ 0 ≤ r ∧ r < 6 :=
      ⟨m / 6, m % 6, by omega⟩
    have hh : m * m * m - m = 6 * (36 * (n * n * n) + 18 * (n * n) * r + 3 * n * (r * r) - n)
        + (r * r * r - r) := by subst hr; grind
    have : ∃ s, r * r * r - r = 6 * s := by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases this with h | h | h | h | h | h <;> rw [h]
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨10, rfl⟩
      · exact ⟨20, rfl⟩
    obtain ⟨s, hs⟩ := this
    exact ⟨36 * (n * n * n) + 18 * (n * n) * r + 3 * n * (r * r) - n + s, by rw [hh, hs]; omega⟩
  · constructor
    · intro h6
      have f : (m - 2) * (m * m + 2 * m + 3) = 0 := by grind
      have : m = 2 := by
        rcases Int.mul_eq_zero.mp f with f | f
        · omega
        · have : 0 ≤ (m + 1) * (m + 1) := by
            rcases Int.le_total 0 (m + 1) with g | g
            · exact Int.mul_nonneg g g
            · exact Int.mul_nonneg_of_nonpos_of_nonpos g g
          have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
          omega
      subst this
      decide
    · rintro ⟨h1, -, -⟩
      have : m = 2 := by omega
      subst this
      decide

theorem bd (x y n : Int) (h : x * y = n) (hn : n ≠ 0) (B : Nat) (hB : n.natAbs ≤ B) :
    -(B : Int) ≤ x ∧ x ≤ B := by
  have : x.natAbs ≤ n.natAbs :=
    Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.mpr ⟨y, h.symm⟩)
  omega

theorem cl2 (x y z : Int) (h : x * y * z = 2) :
    (x + y + z = 4 ∨ x + y + z = 0 ∨ x + y + z = -2) ∧
    (x + y + z = -2 → SameUnorderedTriple (x, y, z) (-2, -1, 1)) := by
  have hx := bd x (y * z) 2 (by rw [← h, Int.mul_assoc]) (by decide) 2 (by decide)
  have hy := bd y (x * z) 2 (by rw [← h]; grind) (by decide) 2 (by decide)
  simp only [SameUnorderedTriple]
  have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy' : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy' with rfl | rfl | rfl | rfl | rfl <;> omega

theorem cl6 (x y z : Int) (h : x * y * z = 6) (hs : x + y + z = 6) :
    SameUnorderedTriple (x, y, z) (1, 2, 3) := by
  have hx := bd x (y * z) 6 (by rw [← h, Int.mul_assoc]) (by decide) 6 (by decide)
  have hy := bd y (x * z) 6 (by rw [← h]; grind) (by decide) 6 (by decide)
  simp only [SameUnorderedTriple]
  have hx' : x = -6 ∨ x = -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨
    x = 4 ∨ x = 5 ∨ x = 6 := by omega
  have hy' : y = -6 ∨ y = -5 ∨ y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨
    y = 4 ∨ y = 5 ∨ y = 6 := by omega
  have hz : z = 6 - x - y := by omega
  subst hz
  clear hx hy hs
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

theorem rev (x y z a b c : Int) (h : SameUnorderedTriple (-x, -y, -z) (a, b, c)) :
    SameUnorderedTriple (x, y, z) (-c, -b, -a) := by
  have n : ∀ u v : Int, -u = v → u = -v := fun u v h => by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inr (.inr (.inr (.inr (.inr ⟨n _ _ h1, n _ _ h2, n _ _ h3⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨n _ _ h1, n _ _ h2, n _ _ h3⟩))))
  · exact .inr (.inr (.inr (.inl ⟨n _ _ h1, n _ _ h2, n _ _ h3⟩)))
  · exact .inr (.inr (.inl ⟨n _ _ h1, n _ _ h2, n _ _ h3⟩))
  · exact .inr (.inl ⟨n _ _ h1, n _ _ h2, n _ _ h3⟩)
  · exact .inl ⟨n _ _ h1, n _ _ h2, n _ _ h3⟩

theorem part6 (D : CP3FixedData) (ha : D.a = minimalCohomWeights)
    (h : D.IsStandardAlmostComplexCP3) :
    ∀ i : Fin 4, (D.w i).SameSigned (minimalLinearCP3Data.w i) := by
  obtain ⟨⟨he, -⟩, ⟨lam, hl⟩, -⟩ := h
  obtain ⟨a, ai, w⟩ := D
  change a = _ at ha
  subst ha
  have e0 : (w 0).w1 * (w 0).w2 * (w 0).w3 = 6 := he 0
  have e1 : (w 1).w1 * (w 1).w2 * (w 1).w3 = -2 := he 1
  have e2 : (w 2).w1 * (w 2).w2 * (w 2).w3 = 2 := he 2
  have e3 : (w 3).w1 * (w 3).w2 * (w 3).w3 = -6 := he 3
  have l0 : (w 0).w1 + (w 0).w2 + (w 0).w3 = lam - 4 * 0 := hl 0
  have l1 : (w 1).w1 + (w 1).w2 + (w 1).w3 = lam - 4 * 1 := hl 1
  have l2 : (w 2).w1 + (w 2).w2 + (w 2).w3 = lam - 4 * 2 := hl 2
  have l3 : (w 3).w1 + (w 3).w2 + (w 3).w3 = lam - 4 * 3 := hl 3
  have k1 := cl2 (-(w 1).w1) (-(w 1).w2) (-(w 1).w3) (by grind)
  have k2 := cl2 _ _ _ e2
  have hlam : lam = 6 := by
    have := k1.1
    have := k2.1
    clear k1 k2
    omega
  subst hlam
  have g0 := cl6 _ _ _ e0 (by omega)
  have g1 := k1.2 (by omega)
  have g2 := k2.2 (by omega)
  have g3 := cl6 (-(w 3).w1) (-(w 3).w2) (-(w 3).w3) (by grind) (by omega)
  refine fin4 ?_ ?_ ?_ ?_
  · exact g0
  · exact rev _ _ _ _ _ _ g1
  · exact g2
  · exact rev _ _ _ _ _ _ g3

end OMA.X

theorem OMA.solution : type_of% @OMA.S_mo_141731.main := by
  exact ⟨OMA.X.part1,
    fun p q hp hq => ⟨OMA.X.smooth1 p q hp hq, OMA.X.nonlin1 p q hp hq⟩,
    fun p q hp hq => ⟨OMA.X.smooth2 p q hp hq, OMA.X.nonlin2 p q hp hq⟩,
    ⟨OMA.X.lift1, OMA.X.lift2⟩, OMA.X.part5, OMA.X.part6⟩
