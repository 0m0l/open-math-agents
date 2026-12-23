import OMAStatements.S_community_hadwigerdebrunner_s_three_of_four_piercing_problem

/-!
Dohyeon Lee, *The planar Hadwiger-Debrunner (4,3) number equals 4*,
https://arxiv.org/abs/2612.11695, Section 3.2 and table (5).

We use Lee's eleven polygons with integer vertices. The positive incidences
are witnessed by the vertices themselves. To bound all incidences, including
at non-vertices, we give integer separating inequalities for triples. Each
inequality is checked on the generators of one hull and extended by convexity.
The remaining finite incidence and covering tests use kernel reduction.
-/

open OMA.S_community_hadwigerdebrunner_s_three_of_four_piercing_problem

namespace LeePolygons

abbrev Idx := Fin 11

/-- Coordinates in the order x₀,…,x₄, y₀,…,y₄, z₀,…,z₄. -/
def dataPt (j : ℕ) : ℤ × ℤ :=
  ([(-10, -13), (17, -13), (18, 8), (-5, 10), (-14, 3),
    (-1, -9), (14, -11), (7, 3), (-5, 9), (-6, -1),
    (2, -5), (5, -1), (2, 2), (-2, 2), (-4, -2)][j]?).getD (0,0)

/-- Bit j of row i records whether vertex j generates polygon i.
The polygons are A₀,C₀,…,A₄,C₄,B₀, in that order. -/
def row (i : Idx) : ℕ :=
  ([16947, 20048, 1127, 7329, 2254, 14658, 4508, 29316, 8985, 25896, 18033][i.val]?).getD 0

def vertices (i : Idx) : List ℕ :=
  (List.range 15).filter (row i).testBit

def shared (i j k : Idx) : Prop :=
  row i &&& row j &&& row k ≠ 0

instance (i j k : Idx) : Decidable (shared i j k) :=
  inferInstanceAs (Decidable (row i &&& row j &&& row k ≠ 0))

theorem small : ∀ i : Idx, row i < 2^15 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem four : ∀ i j k l : Idx,
    shared i j k ∨ shared i j l ∨ shared i k l ∨ shared j k l := by
  decide +kernel

/-- The upper bound a*x + b*y ≤ c on the polygon numbered i. -/
structure Bound where
  i : Idx
  a : ℤ
  b : ℤ
  c : ℤ

def Bound.check (e : Bound) : Bool :=
  (vertices e.i).all fun j =>
    decide (e.a * (dataPt j).1 + e.b * (dataPt j).2 ≤ e.c)

structure Obstruction where
  u : Bound
  v : Bound
  w : Bound

def Obstruction.check (t : Obstruction) : Bool :=
  t.u.check && t.v.check && t.w.check &&
    decide (t.u.a + t.v.a + t.w.a = 0) &&
    decide (t.u.b + t.v.b + t.w.b = 0) &&
    decide (t.u.c + t.v.c + t.w.c < 0)

/-- Each row gives three inequalities that sum to a contradiction. -/
def obstacles : List Obstruction :=
  [
    ⟨⟨0, 110, 210, -860⟩, ⟨1, -107, -214, 856⟩, ⟨2, -3, 4, -22⟩⟩,
    ⟨⟨0, 154, 294, -1204⟩, ⟨1, -149, -298, 1192⟩, ⟨3, -5, 4, -2⟩⟩,
    ⟨⟨0, 11, 21, -86⟩, ⟨1, -9, -18, 72⟩, ⟨4, -2, -3, 5⟩⟩,
    ⟨⟨0, 11, 21, -86⟩, ⟨1, -9, -18, 72⟩, ⟨5, -2, -3, 5⟩⟩,
    ⟨⟨0, 11, 22, -88⟩, ⟨2, -21, 28, -154⟩, ⟨6, 10, -50, -80⟩⟩,
    ⟨⟨0, 13, 26, -104⟩, ⟨2, -63, 84, -462⟩, ⟨7, 50, -110, 20⟩⟩,
    ⟨⟨0, 8, 16, -64⟩, ⟨3, 2, -1, 11⟩, ⟨4, -10, -15, 25⟩⟩,
    ⟨⟨0, 8, 16, -64⟩, ⟨3, 2, -1, 11⟩, ⟨5, -10, -15, 25⟩⟩,
    ⟨⟨0, 3, 6, -24⟩, ⟨3, -5, 4, -2⟩, ⟨6, 2, -10, -16⟩⟩,
    ⟨⟨0, 5, 10, -40⟩, ⟨3, -15, 12, -6⟩, ⟨7, 10, -22, 4⟩⟩,
    ⟨⟨0, 13, 26, -104⟩, ⟨4, -14, -21, 35⟩, ⟨6, 1, -5, -8⟩⟩,
    ⟨⟨0, 11, 21, -86⟩, ⟨4, -2, -3, 5⟩, ⟨7, -9, -18, 72⟩⟩,
    ⟨⟨0, 18, 36, -144⟩, ⟨4, -26, -39, 65⟩, ⟨8, 8, 3, -10⟩⟩,
    ⟨⟨0, 6, 12, -48⟩, ⟨4, -21, -19, -85⟩, ⟨9, 15, 7, -5⟩⟩,
    ⟨⟨0, 33, 63, -258⟩, ⟨4, -34, -51, 85⟩, ⟨10, 1, -12, 146⟩⟩,
    ⟨⟨0, 11, 21, -86⟩, ⟨5, -14, -6, 16⟩, ⟨6, 3, -15, -24⟩⟩,
    ⟨⟨0, 11, 21, -86⟩, ⟨5, -2, -3, 5⟩, ⟨7, -9, -18, 72⟩⟩,
    ⟨⟨0, 3, 6, -24⟩, ⟨5, -91, -39, 104⟩, ⟨8, 88, 33, -110⟩⟩,
    ⟨⟨0, 18, 36, -144⟩, ⟨5, -22, -33, 55⟩, ⟨9, 4, -3, 23⟩⟩,
    ⟨⟨0, 33, 63, -258⟩, ⟨5, -34, -51, 85⟩, ⟨10, 1, -12, 146⟩⟩,
    ⟨⟨0, 11, 22, -88⟩, ⟨6, 10, -50, -80⟩, ⟨7, -21, 28, 98⟩⟩,
    ⟨⟨0, 5, 10, -40⟩, ⟨6, 2, -10, -16⟩, ⟨9, -7, 0, 35⟩⟩,
    ⟨⟨0, 101, 202, -808⟩, ⟨8, 165, -88, -506⟩, ⟨9, -266, -114, 1292⟩⟩,
    ⟨⟨1, 44, 209, 11⟩, ⟨2, -117, 156, -858⟩, ⟨6, 73, -365, -584⟩⟩,
    ⟨⟨1, 52, 247, 13⟩, ⟨2, -417, 556, -3058⟩, ⟨7, 365, -803, 146⟩⟩,
    ⟨⟨1, -41, -82, 328⟩, ⟨2, -39, 52, -286⟩, ⟨8, 80, 30, -100⟩⟩,
    ⟨⟨1, 28, 133, 7⟩, ⟨3, -65, 52, -26⟩, ⟨6, 37, -185, -296⟩⟩,
    ⟨⟨1, 140, 665, 35⟩, ⟨3, -695, 556, -278⟩, ⟨7, 555, -1221, 222⟩⟩,
    ⟨⟨1, -10, -20, 80⟩, ⟨3, -95, 76, -38⟩, ⟨8, 105, -56, -322⟩⟩,
    ⟨⟨1, 116, 551, 29⟩, ⟨4, -90, -135, 225⟩, ⟨6, -26, -416, -884⟩⟩,
    ⟨⟨1, 1304, 6194, 326⟩, ⟨4, -2919, -2641, -11815⟩, ⟨7, 1615, -3553, 646⟩⟩,
    ⟨⟨1, 356, 1691, 89⟩, ⟨4, -2940, -2660, -11900⟩, ⟨8, 2584, 969, -3230⟩⟩,
    ⟨⟨1, 552, 2622, 138⟩, ⟨4, -5397, -4883, -21845⟩, ⟨9, 4845, 2261, -1615⟩⟩,
    ⟨⟨1, 108, 513, 27⟩, ⟨5, -169, -208, -78⟩, ⟨6, 61, -305, -488⟩⟩,
    ⟨⟨1, 892, 4237, 223⟩, ⟨5, -1807, -2224, -834⟩, ⟨7, 915, -2013, 366⟩⟩,
    ⟨⟨1, 12, 57, 3⟩, ⟨5, -980, -420, 1120⟩, ⟨8, 968, 363, -1210⟩⟩,
    ⟨⟨1, 596, 2831, 149⟩, ⟨5, -3341, -4112, -1542⟩, ⟨9, 2745, 1281, -915⟩⟩,
    ⟨⟨1, 44, 209, 11⟩, ⟨6, 73, -365, -584⟩, ⟨7, -117, 156, 546⟩⟩,
    ⟨⟨1, 64, 304, 16⟩, ⟨6, -19, -304, -646⟩, ⟨9, -45, 0, 225⟩⟩,
    ⟨⟨2, -177, 236, -1298⟩, ⟨3, 282, -141, 1551⟩, ⟨4, -105, -95, -425⟩⟩,
    ⟨⟨2, -309, 412, -2266⟩, ⟨3, 400, -300, 2300⟩, ⟨5, -91, -112, -42⟩⟩,
    ⟨⟨2, -27, 36, -198⟩, ⟨3, 22, -11, 121⟩, ⟨6, 5, -25, -40⟩⟩,
    ⟨⟨2, -42, 56, -308⟩, ⟨3, -13, 65, 104⟩, ⟨7, 55, -121, 22⟩⟩,
    ⟨⟨2, -54, 72, -396⟩, ⟨4, -82, -123, 205⟩, ⟨8, 136, 51, -170⟩⟩,
    ⟨⟨2, -93, 124, -682⟩, ⟨4, -162, -243, 405⟩, ⟨9, 255, 119, -85⟩⟩,
    ⟨⟨2, -18, 24, -132⟩, ⟨5, 11, 11, 44⟩, ⟨6, 7, -35, -56⟩⟩,
    ⟨⟨2, -48, 64, -352⟩, ⟨5, 13, 13, 52⟩, ⟨7, 35, -77, 14⟩⟩,
    ⟨⟨2, -9, 12, -66⟩, ⟨5, -287, -123, 328⟩, ⟨8, 296, 111, -370⟩⟩,
    ⟨⟨2, -93, 124, -682⟩, ⟨5, -162, -243, 405⟩, ⟨9, 255, 119, -85⟩⟩,
    ⟨⟨2, -129, 172, -946⟩, ⟨6, 41, -205, -328⟩, ⟨8, 88, 33, -110⟩⟩,
    ⟨⟨2, -51, 68, -374⟩, ⟨6, 7, -35, -56⟩, ⟨9, 44, -33, 253⟩⟩,
    ⟨⟨2, -21, 28, -154⟩, ⟨6, 10, -50, -80⟩, ⟨10, 11, 22, -88⟩⟩,
    ⟨⟨2, -39, 52, -286⟩, ⟨7, -41, -82, 328⟩, ⟨8, 80, 30, -100⟩⟩,
    ⟨⟨2, -87, 116, -638⟩, ⟨7, 35, -77, 14⟩, ⟨9, 52, -39, 299⟩⟩,
    ⟨⟨2, -63, 84, -462⟩, ⟨7, 50, -110, 20⟩, ⟨10, 13, 26, -104⟩⟩,
    ⟨⟨2, -6, 8, -44⟩, ⟨8, 15, -8, -46⟩, ⟨9, -9, 0, 45⟩⟩,
    ⟨⟨3, -90, 72, -36⟩, ⟨4, -94, -141, 235⟩, ⟨8, 184, 69, -230⟩⟩,
    ⟨⟨3, -69, 345, 552⟩, ⟨4, -861, -779, -3485⟩, ⟨9, 930, 434, -310⟩⟩,
    ⟨⟨3, 2, -1, 11⟩, ⟨4, -10, -15, 25⟩, ⟨10, 8, 16, -64⟩⟩,
    ⟨⟨3, -90, 72, -36⟩, ⟨5, -94, -141, 235⟩, ⟨8, 184, 69, -230⟩⟩,
    ⟨⟨3, -745, 596, -298⟩, ⟨5, -1235, -1520, -570⟩, ⟨9, 1980, 924, -660⟩⟩,
    ⟨⟨3, 2, -1, 11⟩, ⟨5, -10, -15, 25⟩, ⟨10, 8, 16, -64⟩⟩,
    ⟨⟨3, -125, 100, -50⟩, ⟨6, 20, -44, 8⟩, ⟨8, 105, -56, -322⟩⟩,
    ⟨⟨3, -200, 160, -80⟩, ⟨6, 95, -209, 38⟩, ⟨9, 105, 49, -35⟩⟩,
    ⟨⟨3, -5, 4, -2⟩, ⟨6, 2, -10, -16⟩, ⟨10, 3, 6, -24⟩⟩,
    ⟨⟨3, -125, 100, -50⟩, ⟨7, 20, -44, 8⟩, ⟨8, 105, -56, -322⟩⟩,
    ⟨⟨3, -200, 160, -80⟩, ⟨7, 95, -209, 38⟩, ⟨9, 105, 49, -35⟩⟩,
    ⟨⟨3, -15, 12, -6⟩, ⟨7, 10, -22, 4⟩, ⟨10, 5, 10, -40⟩⟩,
    ⟨⟨3, -10, 8, -4⟩, ⟨8, 15, -8, -46⟩, ⟨9, -5, 0, 25⟩⟩,
    ⟨⟨4, -63, -57, -255⟩, ⟨5, 62, 62, 248⟩, ⟨6, 1, -5, -8⟩⟩,
    ⟨⟨4, -168, -152, -680⟩, ⟨5, 163, 163, 652⟩, ⟨7, 5, -11, 2⟩⟩,
    ⟨⟨4, -105, -95, -425⟩, ⟨5, 89, 89, 356⟩, ⟨8, 16, 6, -20⟩⟩,
    ⟨⟨4, -84, -76, -340⟩, ⟨5, 69, 69, 276⟩, ⟨9, 15, 7, -5⟩⟩,
    ⟨⟨4, -14, -21, 35⟩, ⟨6, 1, -5, -8⟩, ⟨10, 13, 26, -104⟩⟩,
    ⟨⟨4, -21, -19, -85⟩, ⟨7, -3, 10, 26⟩, ⟨8, 24, 9, -30⟩⟩,
    ⟨⟨4, -567, -513, -2295⟩, ⟨7, -138, 184, 644⟩, ⟨9, 705, 329, -235⟩⟩,
    ⟨⟨4, -42, -63, 105⟩, ⟨7, 5, -11, 2⟩, ⟨10, 37, 74, -296⟩⟩,
    ⟨⟨4, -26, -39, 65⟩, ⟨8, 8, 3, -10⟩, ⟨10, 18, 36, -144⟩⟩,
    ⟨⟨4, -21, -19, -85⟩, ⟨9, 15, 7, -5⟩, ⟨10, 6, 12, -48⟩⟩,
    ⟨⟨5, -14, -21, 35⟩, ⟨6, 1, -5, -8⟩, ⟨10, 13, 26, -104⟩⟩,
    ⟨⟨5, -42, -63, 105⟩, ⟨7, 5, -11, 2⟩, ⟨10, 37, 74, -296⟩⟩,
    ⟨⟨5, -91, -39, 104⟩, ⟨8, 88, 33, -110⟩, ⟨10, 3, 6, -24⟩⟩,
    ⟨⟨5, -22, -33, 55⟩, ⟨9, 4, -3, 23⟩, ⟨10, 18, 36, -144⟩⟩,
    ⟨⟨6, -9, -144, -306⟩, ⟨7, -186, 248, 868⟩, ⟨8, 195, -104, -598⟩⟩,
    ⟨⟨6, -171, -2736, -5814⟩, ⟨7, -699, 2330, 6058⟩, ⟨9, 870, 406, -290⟩⟩,
    ⟨⟨6, 10, -50, -80⟩, ⟨7, -21, 28, 98⟩, ⟨10, 11, 22, -88⟩⟩,
    ⟨⟨6, 2, -10, -16⟩, ⟨9, -7, 0, 35⟩, ⟨10, 5, 10, -40⟩⟩,
    ⟨⟨8, 165, -88, -506⟩, ⟨9, -266, -114, 1292⟩, ⟨10, 101, 202, -808⟩⟩]

set_option maxHeartbeats 3000000 in
theorem verified : obstacles.all Obstruction.check = true := by decide +kernel

/-- Upper bounds for the set of polygons hit by a single point. -/
def faces : List ℕ := [53, 58, 212, 216, 232, 848, 864, 898, 928, 1078, 1293, 1347, 1411, 1549, 1550, 1667]

def Obstruction.inside (t : Obstruction) (m : ℕ) : Bool :=
  m.testBit t.u.i.val && m.testBit t.v.i.val && m.testBit t.w.i.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem classify : (List.range 2048).all (fun m =>
    (faces.any fun f => m &&& f == m) ||
    (obstacles.any fun t => t.inside m)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noCover : faces.all (fun f => faces.all (fun g => faces.all
    (fun h => decide (f ||| g ||| h < 2047)))) = true := by
  decide +kernel

theorem encode {n : ℕ} (P : Fin n → Prop) :
    ∃ m : ℕ, m < 2 ^ n ∧ ∀ i : Fin n, m.testBit i.val = true ↔ P i := by
  classical
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m, hm, hs⟩ := ih (fun i => P i.succ)
    let b : ℕ := if P 0 then 1 else 0
    have hb : b ≤ 1 := by unfold b; split <;> decide
    refine ⟨2*m+b, by rw [Nat.pow_succ]; omega, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change (2*m+b).testBit 0 = true ↔ P 0
      rw [Nat.testBit_zero, decide_eq_true_eq]
      unfold b
      split <;> simp_all
    | succ i =>
      change (2*m+b).testBit (i.val+1) = true ↔ P i.succ
      rw [Nat.testBit_succ, show (2*m+b)/2 = m by omega]
      exact hs i

abbrev Point := ℝ × ℝ

def pt (j : ℕ) : Point := ((dataPt j).1, (dataPt j).2)

def generators (i : Idx) : Set Point := pt '' {j | j ∈ vertices i}

def polygon (i : Idx) : Set Point := convexHull ℝ (generators i)

lemma compact (i : Idx) : IsCompact (polygon i) := by
  have h : Set.Finite {j | j ∈ vertices i} := by
    exact Set.Finite.subset (Set.finite_Iio 15) fun j hj =>
      List.mem_range.mp (List.mem_filter.mp hj).1
  exact (h.image pt).isCompact_convexHull ℝ

lemma vertex {i : Idx} {u : ℕ} (hu : u < 15) (hb : (row i).testBit u = true) :
    pt u ∈ polygon i := by
  apply subset_convexHull ℝ (generators i)
  exact ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu, hb⟩, rfl⟩

lemma meet {i j k : Idx} (h : shared i j k) :
    (polygon i ∩ polygon j ∩ polygon k).Nonempty := by
  unfold shared at h
  obtain ⟨u, hu⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [Nat.testBit_and, Bool.and_eq_true] at hu
  have hu' : u < 15 := by
    by_contra! h'
    have he := Nat.ge_two_pow_of_testBit hu.1.1
    exact (small i).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h').trans he)
  exact ⟨pt u, ⟨vertex hu' hu.1.1, vertex hu' hu.1.2⟩, vertex hu' hu.2⟩

lemma property : ThreeOfFour polygon := by
  intro i j k l _ _ _ _ _ _
  rcases four i j k l with h | h | h | h
  · exact Or.inl (meet h)
  · exact Or.inr (Or.inl (meet h))
  · exact Or.inr (Or.inr (Or.inl (meet h)))
  · exact Or.inr (Or.inr (Or.inr (meet h)))

lemma nonempty (i : Idx) : (polygon i).Nonempty := by
  have h : shared i i i := by simpa only [or_self] using four i i i i
  obtain ⟨p, _, hp⟩ := meet h
  exact ⟨p, hp⟩

lemma Bound.sound (e : Bound) (he : e.check = true) (p : Point) (hp : p ∈ polygon e.i) :
    (e.a : ℝ) * p.1 + (e.b : ℝ) * p.2 ≤ (e.c : ℝ) := by
  let H : Set Point := {q | (e.a : ℝ) * q.1 + (e.b : ℝ) * q.2 ≤ (e.c : ℝ)}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change (e.a : ℝ) * x.1 + (e.b : ℝ) * x.2 ≤ (e.c : ℝ) at hx
    change (e.a : ℝ) * y.1 + (e.b : ℝ) * y.2 ≤ (e.c : ℝ) at hy
    change (e.a : ℝ) * (a*x.1 + b*y.1) + (e.b : ℝ) * (a*x.2 + b*y.2) ≤ (e.c : ℝ)
    calc
      _ = a * (e.a * x.1 + e.b * x.2) + b * (e.a * y.1 + e.b * y.2) := by ring
      _ ≤ a * e.c + b * e.c := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hsub : generators e.i ⊆ H := by
    rintro _ ⟨j, hj, rfl⟩
    have hi := of_decide_eq_true ((List.all_eq_true.mp he) j hj)
    change (e.a : ℝ) * (dataPt j).1 + (e.b : ℝ) * (dataPt j).2 ≤ (e.c : ℝ)
    exact_mod_cast hi
  exact convexHull_min hsub hH hp

lemma excluded (t : Obstruction) (ht : t ∈ obstacles) (p : Point)
    (hu : p ∈ polygon t.u.i) (hv : p ∈ polygon t.v.i) (hw : p ∈ polygon t.w.i) :
    False := by
  have hc := List.all_eq_true.mp verified t ht
  simp only [Obstruction.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ha⟩, hb⟩, hneg⟩ := hc
  have H := add_le_add (add_le_add (t.u.sound h₁ p hu) (t.v.sound h₂ p hv)) (t.w.sound h₃ p hw)
  have A : (t.u.a : ℝ) + t.v.a + t.w.a = 0 := by exact_mod_cast ha
  have B : (t.u.b : ℝ) + t.v.b + t.w.b = 0 := by exact_mod_cast hb
  have C : (t.u.c : ℝ) + t.v.c + t.w.c < 0 := by exact_mod_cast hneg
  linarith only [H, C, congrArg (fun x : ℝ => x * p.1) A, congrArg (fun x : ℝ => x * p.2) B]

lemma face (p : Point) :
    ∃ f ∈ faces, ∀ i : Idx, p ∈ polygon i → Nat.testBit f i.val = true := by
  obtain ⟨m, hm, h⟩ := encode (fun i : Idx => p ∈ polygon i)
  have hc := List.all_eq_true.mp classify m (List.mem_range.mpr hm)
  rcases Bool.or_eq_true_iff.mp hc with hgood | hbad
  · obtain ⟨f, hf, he⟩ := List.any_eq_true.mp hgood
    refine ⟨f, hf, fun i hi => ?_⟩
    have bit := (h i).mpr hi
    have heq : m &&& f = m := eq_of_beq he
    have hb := congrArg (fun v : ℕ => v.testBit i.val) heq
    simpa only [Nat.testBit_and, bit, Bool.true_and] using hb
  · obtain ⟨t, ht, hinside⟩ := List.any_eq_true.mp hbad
    simp only [Obstruction.inside, Bool.and_eq_true] at hinside
    exact (excluded t ht p ((h _).mp hinside.1.1) ((h _).mp hinside.1.2)
      ((h _).mp hinside.2)).elim

lemma miss (p q r : Point) : ¬ ∀ i : Idx, p ∈ polygon i ∨ q ∈ polygon i ∨ r ∈ polygon i := by
  intro hc
  obtain ⟨f, hf, hp⟩ := face p
  obtain ⟨g, hg, hq⟩ := face q
  obtain ⟨h, hh, hr⟩ := face r
  have lt : f ||| g ||| h < 2047 := by
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp noCover f hf) g hg) h hh)
  apply lt.not_ge
  change 2 ^ 11 - 1 ≤ f ||| g ||| h
  apply Nat.le_of_testBit
  intro j hj
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj
  rw [Nat.testBit_or, Nat.testBit_or]
  rcases hc ⟨j, hj⟩ with h₁ | h₂ | h₃
  · simp [show f.testBit j = true from hp _ h₁]
  · simp [show g.testBit j = true from hq _ h₂]
  · simp [show h.testBit j = true from hr _ h₃]

lemma impossible : ¬ PiercedBy polygon 3 := by
  classical
  rintro ⟨S, hS, h⟩
  have extra (p q r : Point) : ∃ x ∈ S, x ≠ p ∧ x ≠ q ∧ x ≠ r := by
    by_contra! hall
    apply miss p q r
    intro i
    obtain ⟨x, hx, hi⟩ := h i
    by_cases hp : x = p
    · exact Or.inl (hp ▸ hi)
    by_cases hq : x = q
    · exact Or.inr (Or.inl (hq ▸ hi))
    exact Or.inr (Or.inr (hall x hx hp hq ▸ hi))
  obtain ⟨p, hp, _⟩ := extra 0 0 0
  obtain ⟨q, hq, hqp, _⟩ := extra p p p
  obtain ⟨r, hr, hrp, hrq, _⟩ := extra p q q
  obtain ⟨s, hs, hsp, hsq, hsr⟩ := extra p q r
  have hc := Finset.card_le_card (show ({s, r, q, p} : Finset Point) ⊆ S by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hs
    · exact hr
    · exact hq
    · exact hp)
  simp [hqp, hrp, hrq, hsp, hsq, hsr] at hc
  omega

end LeePolygons

open LeePolygons

theorem OMA.disproof : ¬ (type_of% @OMA.S_community_hadwigerdebrunner_s_three_of_four_piercing_problem.main) := by
  intro h
  exact impossible (h 11 (by decide) polygon nonempty compact (fun _ => convex_convexHull _ _) property)
