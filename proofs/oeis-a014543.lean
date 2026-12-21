import OMAStatements.S_oeis_a014543

/-! An explicit drawing of the complete graph on eleven vertices. The integer coordinates

are in units of 1/1000003, and the crossing table is verified by kernel computation. -/

/- CertificateData -/
namespace OMA.S_oeis_a014543.Certificate

abbrev Edge := Fin 55
abbrev Offset := Fin 3
abbrev Row := Edge × Edge × Offset × Offset

def scale : ℤ := 1000003

private def vertexTable : Vector (ℤ × ℤ) 11 := #v[
  (72274, 67850), (98894, 799102), (249762, 557955),
  (324824, 277419), (389614, 939525), (445396, 731385),
  (600048, 425141), (693687, 151707), (789156, 898854),
  (868620, 581268), (964160, 307750)]

def point (vertex : Fin 11) : ℤ × ℤ := vertexTable[vertex]

private def edgeTable : Vector (Fin 11 × Fin 11) 55 := #v[
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
  (0, 9), (0, 10), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
  (1, 8), (1, 9), (1, 10), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
  (2, 8), (2, 9), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8),
  (3, 9), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10),
  (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9),
  (6, 10), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10)]

def source (edge : Edge) : Fin 11 := edgeTable[edge].1
def target (edge : Edge) : Fin 11 := edgeTable[edge].2

/-- Index of an edge whose endpoints are in increasing order. -/
def index (i j : Fin 11) : Edge :=
  Fin.ofNat 55 (i.val * (21 - i.val) / 2 + (j.val - i.val - 1))

private def shiftTable : Vector (ℤ × ℤ) 55 := #v[
  (0, -1), (0, -1), (0, 0), (0, -1), (0, -1), (-1, 0), (0, 0), (-1, -1),
  (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 1), (-1, 1),
  (-1, 0), (-1, 0), (-1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (-1, 0), (-1, 0), (0, 0), (0, -1), (0, 0), (0, 0), (0, 0), (-1, 0),
  (-1, 0), (-1, 0), (0, 0), (0, 1), (0, 1), (0, 0), (0, 0), (-1, 1),
  (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, -1), (0, 0),
  (0, 0), (0, -1), (0, -1), (0, 0), (0, 0), (0, 1), (0, 0)]

def shift (edge : Edge) : ℤ × ℤ := shiftTable[edge]

def start (edge : Edge) : ℤ × ℤ := point (source edge)

def finish (edge : Edge) : ℤ × ℤ :=
  ((point (target edge)).1 + scale * (shift edge).1,
   (point (target edge)).2 + scale * (shift edge).2)

def direction (edge : Edge) : ℤ × ℤ :=
  ((finish edge).1 - (start edge).1, (finish edge).2 - (start edge).2)

def offset (value : Offset) : ℤ := (value.val : ℤ) - 1

def det (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

def vertexDelta (i : Edge) (v : Fin 11) (a b : Offset) : ℤ × ℤ :=
  ((point v).1 + scale * offset a - (start i).1,
   (point v).2 + scale * offset b - (start i).2)

def relative (i j : Edge) (a b : Offset) : ℤ × ℤ :=
  vertexDelta i (source j) a b

def den (i j : Edge) : ℤ := det (direction i) (direction j)
def firstNum (i j : Edge) (a b : Offset) : ℤ := det (relative i j a b) (direction j)
def secondNum (i j : Edge) (a b : Offset) : ℤ := det (relative i j a b) (direction i)

def between (num denom : ℤ) : Prop :=
  (0 < num ∧ num < denom) ∨ (denom < num ∧ num < 0)

instance (num denom : ℤ) : Decidable (between num denom) := by unfold between; infer_instance

def IsCrossing (i j : Edge) (a b : Offset) : Prop :=
  i < j ∧ between (firstNum i j a b) (den i j) ∧ between (secondNum i j a b) (den i j)

instance (i j : Edge) (a b : Offset) : Decidable (IsCrossing i j a b) := by
  unfold IsCrossing
  infer_instance

/-- The second lifted segment is translated by `(offset a, offset b)` in row `(i,j,a,b)`. -/
def crossings : List Row := [
  (1, 12, 1, 0), (1, 13, 1, 0), (2, 39, 1, 0), (4, 12, 1, 0), (4, 20, 1, 0),
  (5, 18, 1, 0), (5, 51, 0, 1), (5, 53, 0, 0), (6, 27, 1, 1), (6, 35, 1, 0),
  (6, 39, 1, 0), (7, 14, 1, 0), (7, 15, 1, 0), (7, 18, 1, 0), (8, 33, 1, 1),
  (8, 39, 1, 0), (11, 24, 1, 1), (11, 25, 1, 1), (13, 20, 1, 1), (14, 51, 0, 2),
  (14, 53, 0, 1), (15, 46, 0, 2), (15, 53, 0, 1), (17, 24, 1, 1), (17, 31, 1, 1),
  (22, 28, 1, 1), (23, 28, 1, 1), (23, 29, 1, 1), (23, 35, 1, 0), (25, 31, 1, 1),
  (26, 28, 1, 1), (26, 40, 1, 1), (26, 47, 1, 1), (30, 35, 1, 0), (37, 41, 1, 1),
  (37, 50, 1, 2), (38, 41, 1, 1), (38, 42, 1, 1), (42, 50, 1, 2), (44, 47, 1, 1),
  (46, 51, 1, 1)]

end OMA.S_oeis_a014543.Certificate

/- Certificate -/
namespace OMA.S_oeis_a014543.Certificate

theorem scale_pos : 0 < scale := by decide +kernel

theorem source_lt_target : ∀ i : Edge, source i < target i := by decide +kernel

private theorem index_check : ∀ i j : Fin 11, i < j →
    source (index i j) = i ∧ target (index i j) = j := by decide +kernel

theorem source_index {i j : Fin 11} (h : i < j) : source (index i j) = i :=
  (index_check i j h).1

theorem target_index {i j : Fin 11} (h : i < j) : target (index i j) = j :=
  (index_check i j h).2

theorem index_source_target : ∀ i : Edge, index (source i) (target i) = i := by
  decide +kernel

theorem index_injective :
    Function.Injective (fun e : {p : Fin 11 × Fin 11 // p.1 < p.2} =>
      index e.val.1 e.val.2) := by
  intro i j h
  apply Subtype.ext
  exact Prod.ext
    (by simpa only [source_index i.property, source_index j.property] using congrArg source h)
    (by simpa only [target_index i.property, target_index j.property] using congrArg target h)

theorem point_bounds : ∀ v : Fin 11,
    0 ≤ (point v).1 ∧ (point v).1 < scale ∧ 0 ≤ (point v).2 ∧ (point v).2 < scale := by
  decide +kernel

theorem point_first_injective : Function.Injective (fun v : Fin 11 => (point v).1) := by
  change ∀ v w : Fin 11, (point v).1 = (point w).1 → v = w
  decide +kernel

theorem start_bounds : ∀ i : Edge,
    -500000 < (start i).1 ∧ (start i).1 < 1500000 ∧
    -500000 < (start i).2 ∧ (start i).2 < 1500000 := by
  decide +kernel

theorem finish_bounds : ∀ i : Edge,
    -500000 < (finish i).1 ∧ (finish i).1 < 1500000 ∧
    -500000 < (finish i).2 ∧ (finish i).2 < 1500000 := by
  decide +kernel

theorem direction_bounds : ∀ i : Edge,
    -scale < (direction i).1 ∧ (direction i).1 < scale ∧
    -scale < (direction i).2 ∧ (direction i).2 < scale := by
  decide +kernel

theorem direction_first_ne_zero : ∀ i : Edge, (direction i).1 ≠ 0 := by
  decide +kernel

theorem offset_bounds : ∀ a : Offset, -1 ≤ offset a ∧ offset a ≤ 1 := by decide +kernel

theorem offset_onto {value : ℤ} (lo : -1 ≤ value) (hi : value ≤ 1) :
    ∃ a : Offset, offset a = value := by
  refine ⟨⟨(value + 1).toNat, by omega⟩, ?_⟩
  change ((value + 1).toNat : ℤ) - 1 = value
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem den_nonzero : ∀ i j : Edge, i ≠ j → den i j ≠ 0 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem vertex_collinear : ∀ (i : Edge) (v : Fin 11) (a b : Offset),
    det (direction i) (vertexDelta i v a b) = 0 →
    vertexDelta i v a b = (0, 0) ∨ vertexDelta i v a b = direction i := by
  intro i
  fin_cases i <;> decide +kernel

private def rowsAt (i : Edge) : List Row :=
  (List.finRange 55).flatMap fun j =>
    (List.finRange 3).flatMap fun a =>
      (List.finRange 3).map fun b => (i, j, a, b)

private theorem rowsAt_contains (i j : Edge) (a b : Offset) :
    (i, j, a, b) ∈ rowsAt i := by
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
    List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
      List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩⟩

private def computedAt (i : Edge) : List Row :=
  (rowsAt i).filter fun row => decide (IsCrossing row.1 row.2.1 row.2.2.1 row.2.2.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem computedAt_eq : ∀ i : Edge,
    computedAt i = crossings.filter (fun row => row.1 == i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem mem_crossings (i j : Edge) (a b : Offset) :
    (i, j, a, b) ∈ crossings ↔ IsCrossing i j a b := by
  have h : (i, j, a, b) ∈ computedAt i ↔ (i, j, a, b) ∈ crossings := by
    rw [computedAt_eq]
    simp
  rw [← h]
  simp [computedAt, rowsAt_contains]

theorem crossings_length : crossings.length = 41 := rfl

private def rowFirstNum (row : Row) : ℤ := firstNum row.1 row.2.1 row.2.2.1 row.2.2.2
private def rowDen (row : Row) : ℤ := den row.1 row.2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem parameters_distinct_check :
    crossings.all (fun r => crossings.all fun s => decide
      (r.1 = s.1 → rowFirstNum r * rowDen s = rowFirstNum s * rowDen r → r = s)) = true := by
  decide +kernel

theorem crossings_parameter_unique {i j k : Edge} {a b c d : Offset}
    (hr : (i, j, a, b) ∈ crossings) (hs : (i, k, c, d) ∈ crossings)
    (ht : firstNum i j a b * den i k = firstNum i k c d * den i j) : j = k := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp parameters_distinct_check _ hr) _ hs
  exact congrArg (fun row : Row => row.2.1) ((of_decide_eq_true h) rfl ht)

end OMA.S_oeis_a014543.Certificate

/- Projection -/
namespace OMA.S_oeis_a014543

private theorem scaled_eq_iff (m : ℝ) (hm : m ≠ 0) (x y : ℝ) :
    ((x / m : ℝ) : AddCircle (1 : ℝ)) = (y / m : ℝ) ↔
      ∃ a : ℤ, x - y = (a : ℝ) * m := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [zsmul_eq_mul, mul_one, ← sub_div] at ha
    exact ((div_eq_iff hm).mp ha.symm)
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [zsmul_eq_mul, mul_one, ← sub_div]
    exact ((div_eq_iff hm).mpr ha).symm

noncomputable def scaledProject (m : ℝ) (p : ℝ × ℝ) : Torus :=
  ((p.1 / m : ℝ), (p.2 / m : ℝ))

theorem scaledProject_eq_iff (m : ℝ) (hm : m ≠ 0) (p q : ℝ × ℝ) :
    scaledProject m p = scaledProject m q ↔
      ∃ a b : ℤ, p.1 - q.1 = (a : ℝ) * m ∧ p.2 - q.2 = (b : ℝ) * m := by
  simp only [scaledProject, Prod.mk.injEq, scaled_eq_iff m hm]
  aesop

theorem continuous_scaledProject (m : ℝ) : Continuous (scaledProject m) := by
  exact (continuous_quotient_mk'.comp (continuous_fst.div_const m)).prodMk
    (continuous_quotient_mk'.comp (continuous_snd.div_const m))

def intPoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

def linePoint (p v : ℤ × ℤ) (t : ℝ) : ℝ × ℝ :=
  (p.1 + t * v.1, p.2 + t * v.2)

theorem continuous_linePoint (p v : ℤ × ℤ) : Continuous (linePoint p v) := by
  unfold linePoint
  fun_prop

theorem abs_parameter_diff (s t : unitInterval) : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
  have hs := s.property
  have ht := t.property
  rw [abs_le]
  exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

theorem int_eq_zero_of_abs_mul_lt {m : ℝ} (hm : 0 < m) {a : ℤ}
    (ha : |(a : ℝ) * m| < m) : a = 0 := by
  have h' : |(a : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos hm] at ha
    by_contra! hn
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hn) hm.le]
  have hlo : (-1 : ℤ) < a := by exact_mod_cast (abs_lt.mp h').1
  have hhi : a < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h').2
  omega

theorem scaledLine_injective {m : ℝ} (hm : 0 < m) (p v : ℤ × ℤ)
    (hvx : |(v.1 : ℝ)| < m) (hvy : |(v.2 : ℝ)| < m)
    (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    Function.Injective (fun t : unitInterval => scaledProject m (linePoint p v t)) := by
  intro s t h
  obtain ⟨a, b, ha, hb⟩ := (scaledProject_eq_iff m hm.ne' _ _).mp h
  have hx : ((s : ℝ) - t) * v.1 = (a : ℝ) * m := by
    dsimp [linePoint] at ha
    linarith only [ha, sub_mul (s : ℝ) (t : ℝ) (v.1 : ℝ)]
  have hy : ((s : ℝ) - t) * v.2 = (b : ℝ) * m := by
    dsimp [linePoint] at hb
    linarith only [hb, sub_mul (s : ℝ) (t : ℝ) (v.2 : ℝ)]
  have ha0 : a = 0 := int_eq_zero_of_abs_mul_lt hm (by
    rw [← hx, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_parameter_diff s t)) hvx)
  have hb0 : b = 0 := int_eq_zero_of_abs_mul_lt hm (by
    rw [← hy, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_parameter_diff s t)) hvy)
  subst a b
  push_cast at hx hy
  rw [zero_mul] at hx hy
  apply Subtype.ext
  rcases hv with hv | hv
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (by exact_mod_cast hv))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right (by exact_mod_cast hv))

theorem scaledVertex_injective {n : ℕ} {m : ℝ} (hm : 0 < m) (point : Fin n → ℤ × ℤ)
    (hinj : Function.Injective point)
    (hbox : ∀ i, 0 ≤ (point i).1 ∧ (point i).1 < m ∧
      0 ≤ (point i).2 ∧ (point i).2 < m) :
    Function.Injective (fun i => scaledProject m (intPoint (point i))) := by
  intro i j h
  obtain ⟨a, b, ha, hb⟩ := (scaledProject_eq_iff m hm.ne' _ _).mp h
  simp only [intPoint] at ha hb
  obtain ⟨hix, hix', hiy, hiy'⟩ := hbox i
  obtain ⟨hjx, hjx', hjy, hjy'⟩ := hbox j
  have hix0 : (0 : ℝ) ≤ (point i).1 := by exact_mod_cast hix
  have hiy0 : (0 : ℝ) ≤ (point i).2 := by exact_mod_cast hiy
  have hjx0 : (0 : ℝ) ≤ (point j).1 := by exact_mod_cast hjx
  have hjy0 : (0 : ℝ) ≤ (point j).2 := by exact_mod_cast hjy
  have ha0 : a = 0 := int_eq_zero_of_abs_mul_lt hm (by rw [← ha, abs_lt]; constructor <;> linarith)
  have hb0 : b = 0 := int_eq_zero_of_abs_mul_lt hm (by rw [← hb, abs_lt]; constructor <;> linarith)
  subst a b
  push_cast at ha hb
  rw [zero_mul] at ha hb
  exact hinj (Prod.ext (by exact_mod_cast sub_eq_zero.mp ha) (by exact_mod_cast sub_eq_zero.mp hb))

end OMA.S_oeis_a014543

/- SegmentAlgebra -/
namespace OMA.S_oeis_a014543

def detR (p q : ℝ × ℝ) : ℝ := p.1*q.2 - p.2*q.1

theorem cramer_scaled {v w d : ℝ × ℝ} {s t : ℝ}
    (hx : s*v.1 - t*w.1 = d.1) (hy : s*v.2 - t*w.2 = d.2) :
    s * detR v w = detR d w ∧ t * detR v w = detR d v := by
  unfold detR
  rw [← hx, ← hy]
  constructor <;> ring

theorem signedBounds {t d n : ℝ} (ht : 0 < t ∧ t < 1) (h : t*d = n) (hd : d ≠ 0) :
    (0 < n ∧ n < d) ∨ (d < n ∧ n < 0) := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · right
    rw [← h]
    exact ⟨by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hd], mul_neg_of_pos_of_neg ht.1 hd⟩
  · left
    rw [← h]
    exact ⟨mul_pos ht.1 hd, by nlinarith [mul_pos (sub_pos.mpr ht.2) hd]⟩

theorem segment_coordinate_box {a b t : ℝ} (ha : -500000 < a ∧ a < 1500000)
    (hb : -500000 < b ∧ b < 1500000) (ht : 0 ≤ t ∧ t ≤ 1) :
    -500000 < a + t * (b - a) ∧ a + t * (b - a) < 1500000 := by
  rcases le_total a b with h | h
  · have hlo := mul_nonneg ht.1 (sub_nonneg.mpr h)
    have hhi := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
    constructor <;> nlinarith [ha.1, hb.2]
  · have hhi := mul_nonneg ht.1 (sub_nonneg.mpr h)
    have hlo := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
    constructor <;> nlinarith [ha.2, hb.1]

theorem small_offsets {x y : ℝ} {a : ℤ}
    (hx : -500000 < x ∧ x < 1500000) (hy : -500000 < y ∧ y < 1500000)
    (ha : x - y = (a : ℝ) * 1000003) : -1 ≤ a ∧ a ≤ 1 := by
  have hlo : (-2 : ℝ) < (a : ℝ) := by linarith [hx.1, hy.2]
  have hhi : (a : ℝ) < (2 : ℝ) := by linarith [hx.2, hy.1]
  have hlo' : (-2 : ℤ) < a := by exact_mod_cast hlo
  have hhi' : a < (2 : ℤ) := by exact_mod_cast hhi
  omega

end OMA.S_oeis_a014543

/- Construction -/
namespace OMA.S_oeis_a014543

open Certificate

private theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

noncomputable def vertexOf (i : Fin 11) : Torus := scaledProject scale (intPoint (point i))

noncomputable def segment (i : Edge) (t : unitInterval) : Torus :=
  scaledProject scale (linePoint (start i) (direction i) t)

theorem continuous_segment (i : Edge) : Continuous (segment i) :=
  (continuous_scaledProject _).comp ((continuous_linePoint _ _).comp continuous_subtype_val)

theorem injective_segment (i : Edge) : Function.Injective (segment i) := by
  apply scaledLine_injective scale_pos
  · rw [abs_lt]
    exact_mod_cast (And.intro (direction_bounds i).1 (direction_bounds i).2.1)
  · rw [abs_lt]
    exact_mod_cast (direction_bounds i).2.2
  · exact Or.inl (direction_first_ne_zero i)

theorem segment_zero (i : Edge) : segment i 0 = vertexOf (source i) := by
  simp [segment, vertexOf, linePoint, intPoint, start]

theorem segment_one (i : Edge) : segment i 1 = vertexOf (target i) := by
  apply (scaledProject_eq_iff _ scale_pos.ne' _ _).2
  refine ⟨(shift i).1, (shift i).2, ?_, ?_⟩ <;>
    dsimp [linePoint, intPoint, direction, finish] <;> push_cast <;> ring

def parameterPoint (i : Edge) (t : unitInterval) : ℝ × ℝ :=
  linePoint (start i) (direction i) t

private theorem parameterPoint_box (i : Edge) (t : unitInterval) :
    (-500000 < (parameterPoint i t).1 ∧ (parameterPoint i t).1 < 1500000) ∧
    (-500000 < (parameterPoint i t).2 ∧ (parameterPoint i t).2 < 1500000) := by
  obtain ⟨halx, haux, haly, hauy⟩ := start_bounds i
  obtain ⟨hblx, hbux, hbly, hbuy⟩ := finish_bounds i
  have ht : 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := t.property
  constructor <;> dsimp [parameterPoint, linePoint, direction] <;> push_cast
  · exact segment_coordinate_box (by exact_mod_cast (And.intro halx haux))
      (by exact_mod_cast (And.intro hblx hbux)) ht
  · exact segment_coordinate_box (by exact_mod_cast (And.intro haly hauy))
      (by exact_mod_cast (And.intro hbly hbuy)) ht

private theorem intPoint_box (i : Fin 11) :
    (-500000 < (intPoint (point i)).1 ∧ (intPoint (point i)).1 < 1500000) ∧
    (-500000 < (intPoint (point i)).2 ∧ (intPoint (point i)).2 < 1500000) := by
  obtain ⟨hx, hx', hy, hy'⟩ := point_bounds i
  change ((-500000 : ℝ) < ((point i).1 : ℝ) ∧ ((point i).1 : ℝ) < 1500000) ∧
    ((-500000 : ℝ) < ((point i).2 : ℝ) ∧ ((point i).2 : ℝ) < 1500000)
  change (point i).1 < 1000003 at hx'
  change (point i).2 < 1000003 at hy'
  exact_mod_cast (show ((-500000 : ℤ) < (point i).1 ∧ (point i).1 < 1500000) ∧
     ((-500000 : ℤ) < (point i).2 ∧ (point i).2 < 1500000) by
    constructor <;> constructor <;> omega)

private def toOffset (a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) : Offset :=
  ⟨(a + 1).toNat, by omega⟩

private theorem offset_toOffset (a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) :
    offset (toOffset a ha) = a := by
  change ((a + 1).toNat : ℤ) - 1 = a
  omega

private theorem recover_offsets (p q : ℝ × ℝ)
    (hp : (-500000 < p.1 ∧ p.1 < 1500000) ∧ (-500000 < p.2 ∧ p.2 < 1500000))
    (hq : (-500000 < q.1 ∧ q.1 < 1500000) ∧ (-500000 < q.2 ∧ q.2 < 1500000))
    (h : scaledProject scale p = scaledProject scale q) :
    ∃ a b : Offset, p.1 - q.1 = (offset a : ℝ) * scale ∧
      p.2 - q.2 = (offset b : ℝ) * scale := by
  obtain ⟨a, b, hx, hy⟩ := (scaledProject_eq_iff _ scale_pos.ne' _ _).1 h
  refine ⟨toOffset a (small_offsets hp.1 hq.1 hx), toOffset b (small_offsets hp.2 hq.2 hy), ?_, ?_⟩
  · simpa only [offset_toOffset] using hx
  · simpa only [offset_toOffset] using hy

theorem segment_avoids (i : Edge) (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
    (j : Fin 11) : segment i t ≠ vertexOf j := by
  intro h
  obtain ⟨a, b, hx, hy⟩ := recover_offsets _ _ (parameterPoint_box i t) (intPoint_box j) h
  have hx' : (t : ℝ) * (direction i).1 = (vertexDelta i j a b).1 := by
    dsimp [parameterPoint, linePoint, intPoint] at hx
    dsimp [vertexDelta]
    push_cast
    linarith only [hx, mul_comm (offset a : ℝ) (scale : ℝ)]
  have hy' : (t : ℝ) * (direction i).2 = (vertexDelta i j a b).2 := by
    dsimp [parameterPoint, linePoint, intPoint] at hy
    dsimp [vertexDelta]
    push_cast
    linarith only [hy, mul_comm (offset b : ℝ) (scale : ℝ)]
  have hdet : det (direction i) (vertexDelta i j a b) = 0 := by
    suffices ((det (direction i) (vertexDelta i j a b) : ℤ) : ℝ) = 0 by exact_mod_cast this
    unfold det
    push_cast
    rw [← hx', ← hy']
    ring
  have hdir : ((direction i).1 : ℝ) ≠ 0 := by exact_mod_cast direction_first_ne_zero i
  have hts : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := ht
  rcases vertex_collinear i j a b hdet with hs | hs
  · simp only [hs, Int.cast_zero] at hx'
    exact hdir ((mul_eq_zero.mp hx').resolve_left hts.1.ne')
  · rw [hs] at hx'
    have hz : ((t : ℝ) - 1) * (direction i).1 = 0 := by linarith only [hx', sub_mul (t : ℝ) 1 (direction i).1]
    exact hdir ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hts.2.ne))

def edgeIndex (i : CompleteEdge 11) : Edge := index i.val.1 i.val.2

theorem edgeIndex_injective : Function.Injective edgeIndex := by
  intro a b h
  apply Subtype.ext
  exact Prod.ext (by simpa [edgeIndex, source_index a.property, source_index b.property] using congrArg source h)
    (by simpa [edgeIndex, target_index a.property, target_index b.property] using congrArg target h)

noncomputable def continuousDrawing : ContinuousDrawing (completeGraph 11) where
  vertex := vertexOf
  vertex_injective := scaledVertex_injective scale_pos _ (fun _ _ h => point_first_injective (congrArg Prod.fst h)) (by
    intro i
    obtain ⟨hx, hx', hy, hy'⟩ := point_bounds i
    exact ⟨hx, by exact_mod_cast hx', hy, by exact_mod_cast hy'⟩)
  edge := fun i => {
    toContinuousMap := ⟨segment (edgeIndex i), continuous_segment _⟩
    source' := by simpa [edgeIndex, completeGraph, source_index i.property] using segment_zero (edgeIndex i)
    target' := by simpa [edgeIndex, completeGraph, target_index i.property] using segment_one (edgeIndex i)
  }
  edge_injective := fun i => injective_segment (edgeIndex i)
  interior_avoids_vertices := fun i => segment_avoids (edgeIndex i)

theorem decode_crossing {i j : Edge} {s t : unitInterval} (hij : i < j)
    (hs : s ∈ Set.Ioo (0 : unitInterval) 1) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
    (heq : segment i s = segment j t) :
    ∃ a b : Offset, (i,j,a,b) ∈ crossings ∧
      (s : ℝ) * (den i j : ℝ) = (firstNum i j a b : ℝ) ∧
      (t : ℝ) * (den i j : ℝ) = (secondNum i j a b : ℝ) := by
  obtain ⟨a, b, hx, hy⟩ := recover_offsets _ _ (parameterPoint_box i s) (parameterPoint_box j t) heq
  have hx' : (s : ℝ) * (direction i).1 - (t : ℝ) * (direction j).1 = (relative i j a b).1 := by
    dsimp [parameterPoint, linePoint] at hx
    dsimp [relative, vertexDelta, start] at hx ⊢
    push_cast
    linarith only [hx, mul_comm (offset a : ℝ) (scale : ℝ)]
  have hy' : (s : ℝ) * (direction i).2 - (t : ℝ) * (direction j).2 = (relative i j a b).2 := by
    dsimp [parameterPoint, linePoint] at hy
    dsimp [relative, vertexDelta, start] at hy ⊢
    push_cast
    linarith only [hy, mul_comm (offset b : ℝ) (scale : ℝ)]
  obtain ⟨hfirst, hsecond⟩ := cramer_scaled (v := intPoint (direction i))
    (w := intPoint (direction j)) (d := intPoint (relative i j a b)) hx' hy'
  have hfirst' : (s : ℝ) * (den i j : ℝ) = (firstNum i j a b : ℝ) := by
    simpa only [den, firstNum, det, Int.cast_sub, Int.cast_mul, detR, intPoint] using hfirst
  have hsecond' : (t : ℝ) * (den i j : ℝ) = (secondNum i j a b : ℝ) := by
    simpa only [den, secondNum, det, Int.cast_sub, Int.cast_mul, detR, intPoint] using hsecond
  have hn : (den i j : ℝ) ≠ 0 := by exact_mod_cast den_nonzero i j hij.ne
  refine ⟨a, b, (mem_crossings i j a b).2 ⟨hij, ?_, ?_⟩, hfirst', hsecond'⟩
  · unfold between
    exact_mod_cast signedBounds hs hfirst' hn
  · unfold between
    exact_mod_cast signedBounds ht hsecond' hn

end OMA.S_oeis_a014543

/- CrossingCount -/
namespace OMA.S_oeis_a014543

open Certificate

private noncomputable def crossingLocation (r : Row) : Torus :=
  let (i,j,a,b) := r
  scaledProject scale (linePoint (start i) (direction i)
    ((firstNum i j a b : ℝ) / (den i j : ℝ)))

private noncomputable def witnessPoints : Finset Torus := by
  classical
  exact crossings.toFinset.image crossingLocation

private theorem crossing_mem_table {i j : Edge} {s t : unitInterval} {p : Torus}
    (hij : i < j) (hs : s ∈ Set.Ioo (0 : unitInterval) 1)
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hsp : segment i s = p) (htp : segment j t = p) :
    p ∈ witnessPoints := by
  classical
  obtain ⟨a, b, hrow, hfirst, _⟩ := decode_crossing hij hs ht (hsp.trans htp.symm)
  have hn : (den i j : ℝ) ≠ 0 := by exact_mod_cast den_nonzero i j hij.ne
  have hparameter := (eq_div_iff hn).mpr hfirst
  refine Finset.mem_image.mpr ⟨(i,j,a,b), List.mem_toFinset.mpr hrow, ?_⟩
  change scaledProject scale (linePoint (start i) (direction i) _) = p
  rw [← hparameter]
  exact hsp

theorem crossing_subset : crossingPoints continuousDrawing ⊆ (witnessPoints : Set Torus) := by
  intro p hp
  rcases hp with ⟨i, j, hij, ⟨s, hs, hsp⟩, ⟨t, ht, htp⟩⟩
  have hne := fun h => hij (edgeIndex_injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact crossing_mem_table h hs ht hsp htp
  · exact crossing_mem_table h ht hs htp hsp

theorem finite_crossings : (crossingPoints continuousDrawing).Finite :=
  witnessPoints.finite_toSet.subset crossing_subset

private theorem no_three_min {i j k : Edge} {s t u : unitInterval} {p : Torus}
    (hij : i < j) (hik : i < k) (hjk : j ≠ k)
    (hs : s ∈ Set.Ioo (0 : unitInterval) 1) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
    (hu : u ∈ Set.Ioo (0 : unitInterval) 1)
    (hsp : segment i s = p) (htp : segment j t = p) (hup : segment k u = p) : False := by
  obtain ⟨a, b, hrow, hfirst, _⟩ := decode_crossing hij hs ht (hsp.trans htp.symm)
  obtain ⟨c, d, hrow', hfirst', _⟩ := decode_crossing hik hs hu (hsp.trans hup.symm)
  apply hjk (crossings_parameter_unique hrow hrow' ?_)
  have heq : (firstNum i j a b : ℝ) * (den i k : ℝ) =
      (firstNum i k c d : ℝ) * (den i j : ℝ) := by
    rw [← hfirst, ← hfirst']
    ring
  exact_mod_cast heq

theorem no_triple_crossings (i j k : CompleteEdge 11) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    edgeInterior continuousDrawing i ∩ edgeInterior continuousDrawing j ∩
      edgeInterior continuousDrawing k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨⟨s, hs, hsp⟩, ⟨t, ht, htp⟩⟩, ⟨u, hu, hup⟩⟩
  have hneij : edgeIndex i ≠ edgeIndex j := fun h => hij (edgeIndex_injective h)
  have hneik : edgeIndex i ≠ edgeIndex k := fun h => hik (edgeIndex_injective h)
  have hnejk : edgeIndex j ≠ edgeIndex k := fun h => hjk (edgeIndex_injective h)
  rcases lt_or_gt_of_ne hneij with hij | hij
  · rcases lt_or_gt_of_ne hneik with hik | hik
    · exact no_three_min hij hik hnejk hs ht hu hsp htp hup
    · exact no_three_min hik (hik.trans hij) hneij hu hs ht hup hsp htp
  · rcases lt_or_gt_of_ne hnejk with hjk | hjk
    · exact no_three_min hij hjk hneik ht hs hu htp hsp hup
    · exact no_three_min (hjk.trans hij) hjk hneij hu hs ht hup hsp htp

theorem count_bound (drawing : AdmissibleDrawing (completeGraph 11))
    (h : drawing.toContinuousDrawing = continuousDrawing) : crossingCount drawing ≤ 41 := by
  classical
  calc
    crossingCount drawing ≤ witnessPoints.card := by
      apply Finset.card_le_card
      intro p hp
      apply crossing_subset
      rw [← h]
      exact (Set.Finite.mem_toFinset _).mp hp
    _ ≤ crossings.toFinset.card := Finset.card_image_le
    _ ≤ crossings.length := List.toFinset_card_le _
    _ = 41 := crossings_length

end OMA.S_oeis_a014543

/- Charts -/
open Set

namespace OMA.S_oeis_a014543

def torusProjectionForChart (z : ℝ × ℝ) : Torus := (z.1, z.2)

theorem torusProjectionForChart_add (p q : ℝ × ℝ) :
    torusProjectionForChart (p + q) = torusProjectionForChart p + torusProjectionForChart q := rfl

private theorem torusProjectionForChart_isLocalHomeomorph :
    IsLocalHomeomorph torusProjectionForChart := by
  intro p
  obtain ⟨e₁, hp₁, he₁⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.1
  obtain ⟨e₂, hp₂, he₂⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.2
  refine ⟨e₁.prod e₂, ⟨hp₁, hp₂⟩, ?_⟩
  funext z
  change ((↑z.1 : AddCircle (1 : ℝ)), (↑z.2 : AddCircle (1 : ℝ))) = (e₁ z.1, e₂ z.2)
  rw [← he₁, ← he₂]

private noncomputable def straighteningHomeomorph (p v w : ℝ × ℝ)
    (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (p.1 + z.1 * v.1 + z.2 * w.1, p.2 + z.1 * v.2 + z.2 * w.2)
  invFun z := (((z.1 - p.1) * w.2 - (z.2 - p.2) * w.1) / (v.1 * w.2 - v.2 * w.1),
    (v.1 * (z.2 - p.2) - v.2 * (z.1 - p.1)) / (v.1 * w.2 - v.2 * w.1))
  left_inv z := by
    apply Prod.ext <;> dsimp only <;> apply (div_eq_iff hdet).2 <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp only <;> apply mul_right_cancel₀ hdet
    all_goals
      simp only [add_mul, mul_right_comm (_ / _) _ (v.1 * w.2 - v.2 * w.1),
        div_mul_cancel₀ _ hdet]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem straighteningHomeomorph_horizontal (p v w : ℝ × ℝ) (hdet) (r : ℝ) :
    straighteningHomeomorph p v w hdet (r, 0) = p + r • v := by
  ext <;> simp [straighteningHomeomorph, smul_eq_mul]

private theorem straighteningHomeomorph_vertical (p v w : ℝ × ℝ) (hdet) (r : ℝ) :
    straighteningHomeomorph p v w hdet (0, r) = p + r • w := by
  ext <;> simp [straighteningHomeomorph, smul_eq_mul]

private theorem translatedInterior (r : unitInterval) {s : ℝ}
    (hs : s ∈ Ioo (-(r : ℝ)) (1 - (r : ℝ))) :
    ∃ t ∈ Ioo (0 : unitInterval) 1, (t : ℝ) - (r : ℝ) = s := by
  have h₀ : 0 < s + (r : ℝ) := by linarith [hs.1]
  have h₁ : s + (r : ℝ) < 1 := by linarith [hs.2]
  exact ⟨⟨s + (r : ℝ), h₀.le, h₁.le⟩, ⟨h₀, h₁⟩, by simp⟩

/-- Two simple projected straight segments with distinct directions cross properly at a
common interior lift. -/
theorem projectedSegments_properCrossing
    {first second : unitInterval → Torus} {time otherTime : unitInterval}
    {p v w : ℝ × ℝ}
    (hfcont : Continuous first) (hgcont : Continuous second)
    (hfinj : Function.Injective first) (hginj : Function.Injective second)
    (ht : time ∈ Ioo (0 : unitInterval) 1) (hu : otherTime ∈ Ioo (0 : unitInterval) 1)
    (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    (hf : ∀ t : unitInterval, first t = torusProjectionForChart (p + ((t : ℝ) - (time : ℝ)) • v))
    (hg : ∀ t : unitInterval, second t =
      torusProjectionForChart (p + ((t : ℝ) - (otherTime : ℝ)) • w)) :
    ProperCrossing (first '' Ioo (0 : unitInterval) 1) (second '' Ioo (0 : unitInterval) 1)
      (torusProjectionForChart p) := by
  let A := straighteningHomeomorph p v w hdet
  obtain ⟨e, hzero, he⟩ := (torusProjectionForChart_isLocalHomeomorph.comp A.isLocalHomeomorph)
    ((0, 0) : ℝ × ℝ)
  have hcenter : e (0, 0) = torusProjectionForChart p := by
    rw [← he]
    change torusProjectionForChart (A (0, 0)) = torusProjectionForChart p
    rw [straighteningHomeomorph_horizontal, zero_smul, add_zero]
  let horizontal (s : ℝ) : ℝ × ℝ := (s, 0)
  let vertical (s : ℝ) : ℝ × ℝ := (0, s)
  have hfirst (t : unitInterval) : first t = e (horizontal ((t : ℝ) - (time : ℝ))) := by
    rw [hf, ← he]
    change _ = torusProjectionForChart (A (((t : ℝ) - (time : ℝ)), 0))
    rw [straighteningHomeomorph_horizontal]
  have hsecond (t : unitInterval) : second t = e (vertical ((t : ℝ) - (otherTime : ℝ))) := by
    rw [hg, ← he]
    change _ = torusProjectionForChart (A (0, (t : ℝ) - (otherTime : ℝ)))
    rw [straighteningHomeomorph_vertical]
  -- Compactness rules out other pieces of either arc returning arbitrarily close to the center.
  let far (f : unitInterval → Torus) (r : unitInterval) (axis : ℝ → ℝ × ℝ) :=
    f '' ((fun t : unitInterval => axis ((t : ℝ) - (r : ℝ))) ⁻¹' e.source)ᶜ
  have farComplOpen (f : unitInterval → Torus) (r : unitInterval) (axis : ℝ → ℝ × ℝ)
      (hcf : Continuous f) (haxis : Continuous axis) : IsOpen (far f r axis)ᶜ := by
    have hpar : Continuous (fun t : unitInterval => axis ((t : ℝ) - (r : ℝ))) :=
      haxis.comp (continuous_subtype_val.sub continuous_const)
    have hcompact := (e.open_source.preimage hpar).isClosed_compl.isCompact.image hcf
    exact hcompact.isClosed.isOpen_compl
  have centerNotFar (f : unitInterval → Torus) (r : unitInterval) (axis : ℝ → ℝ × ℝ)
      (hinj : Function.Injective f) (haxis : axis 0 = (0, 0))
      (hlocal : ∀ t : unitInterval, f t = e (axis ((t : ℝ) - (r : ℝ)))) :
      e (0, 0) ∈ (far f r axis)ᶜ := by
    rintro ⟨t, ht, heq⟩
    have hfr : f r = e (0, 0) := by rw [hlocal, sub_self, haxis]
    have htr : t = r := hinj (heq.trans hfr.symm)
    subst t
    apply ht
    change axis ((r : ℝ) - (r : ℝ)) ∈ e.source
    simpa only [sub_self, haxis] using hzero
  let good := (far first time horizontal)ᶜ ∩ (far second otherTime vertical)ᶜ
  have hgood : IsOpen good :=
    (farComplOpen first time horizontal hfcont (by dsimp [horizontal]; fun_prop)).inter
      (farComplOpen second otherTime vertical hgcont (by dsimp [vertical]; fun_prop))
  have centerGood : e (0, 0) ∈ good :=
    ⟨centerNotFar first time horizontal hfinj rfl hfirst,
      centerNotFar second otherTime vertical hginj rfl hsecond⟩
  -- The rectangle keeps both coordinate axes within the open parameter intervals.
  let rect := Ioo (-(time : ℝ)) (1 - (time : ℝ)) ×ˢ
    Ioo (-(otherTime : ℝ)) (1 - (otherTime : ℝ))
  have hrect : IsOpen rect := isOpen_Ioo.prod isOpen_Ioo
  have zeroRect : (0, 0) ∈ rect := by
    have ht₀ : 0 < (time : ℝ) := ht.1
    have ht₁ : (time : ℝ) < 1 := ht.2
    have hu₀ : 0 < (otherTime : ℝ) := hu.1
    have hu₁ : (otherTime : ℝ) < 1 := hu.2
    exact ⟨⟨neg_lt_zero.mpr ht₀, sub_pos.mpr ht₁⟩, ⟨neg_lt_zero.mpr hu₀, sub_pos.mpr hu₁⟩⟩
  let rectChart := e.restrOpen rect hrect
  let chart := rectChart.symm.restrOpen good hgood
  have pointSource : e (0, 0) ∈ chart.source :=
    ⟨rectChart.map_source ⟨hzero, zeroRect⟩, centerGood⟩
  have targetRect (z) (hz : z ∈ chart.target) : z ∈ rect := by
    exact hz.1.2
  have axisImage (f : unitInterval → Torus) (r : unitInterval)
      (axis : ℝ → ℝ × ℝ) (coord : ℝ × ℝ → ℝ)
      (hlocal : ∀ t : unitInterval, f t = e (axis ((t : ℝ) - (r : ℝ))))
      (hcoord : ∀ s, coord (axis s) = 0) (hfar : good ⊆ (far f r axis)ᶜ)
      (hin : ∀ z ∈ rect, coord z = 0 →
        ∃ t ∈ Ioo (0 : unitInterval) 1, axis ((t : ℝ) - (r : ℝ)) = z) :
      chart '' (chart.source ∩ f '' Ioo (0 : unitInterval) 1) =
        chart.target ∩ {z | coord z = 0} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, t, ht, rfl⟩, rfl⟩
      have haxis : axis ((t : ℝ) - (r : ℝ)) ∈ e.source := by
        by_contra hbad
        exact hfar hx.2 ⟨t, hbad, rfl⟩
      refine ⟨chart.map_source hx, ?_⟩
      change coord (e.symm (f t)) = 0
      rw [hlocal, e.left_inv haxis, hcoord]
    · rintro ⟨hz, hc⟩
      obtain ⟨t, ht, htz⟩ := hin z (targetRect z hz) hc
      refine ⟨chart.symm z, ⟨chart.map_target hz, t, ht, ?_⟩, chart.right_inv hz⟩
      change f t = e z
      rw [hlocal, htz]
  refine ⟨chart, hcenter ▸ pointSource, ?_, ?_, ?_⟩
  · rw [← hcenter]
    exact e.left_inv hzero
  · apply axisImage first time horizontal Prod.snd hfirst (fun _ => rfl) (fun _ hx => hx.1)
    intro z hz hc
    obtain ⟨t, ht, heq⟩ := translatedInterior time hz.1
    exact ⟨t, ht, Prod.ext heq hc.symm⟩
  · apply axisImage second otherTime vertical Prod.fst hsecond (fun _ => rfl) (fun _ hx => hx.2)
    intro z hz hc
    obtain ⟨t, ht, heq⟩ := translatedInterior otherTime hz.2
    exact ⟨t, ht, Prod.ext hc.symm heq⟩

/-- The interior lifts may differ by a period in either coordinate. -/
theorem projectedSegments_properCrossing_of_eq
    {first second : unitInterval → Torus} {time otherTime : unitInterval}
    {p q v w : ℝ × ℝ}
    (hfcont : Continuous first) (hgcont : Continuous second)
    (hfinj : Function.Injective first) (hginj : Function.Injective second)
    (ht : time ∈ Ioo (0 : unitInterval) 1) (hu : otherTime ∈ Ioo (0 : unitInterval) 1)
    (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    (hf : ∀ t : unitInterval, first t = torusProjectionForChart (p + ((t : ℝ) - (time : ℝ)) • v))
    (hg : ∀ t : unitInterval, second t =
      torusProjectionForChart (q + ((t : ℝ) - (otherTime : ℝ)) • w))
    (hpoint : first time = second otherTime) :
    ProperCrossing (first '' Ioo (0 : unitInterval) 1) (second '' Ioo (0 : unitInterval) 1)
      (first time) := by
  have hfp : first time = torusProjectionForChart p := by
    simpa only [sub_self, zero_smul, add_zero] using hf time
  have hgq : second otherTime = torusProjectionForChart q := by
    simpa only [sub_self, zero_smul, add_zero] using hg otherTime
  have hproj := hfp.symm.trans (hpoint.trans hgq)
  rw [hfp]
  apply projectedSegments_properCrossing hfcont hgcont hfinj hginj ht hu hdet hf
  intro t
  rw [hg, torusProjectionForChart_add, ← hproj, ← torusProjectionForChart_add]

end OMA.S_oeis_a014543

/- Disproof -/
namespace OMA.S_oeis_a014543

open Certificate

private noncomputable def normalizedPoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (scale : ℝ), p.2 / (scale : ℝ))

private theorem segment_in_chart (i : Edge) (s t : unitInterval) :
    segment i t = torusProjectionForChart
      (normalizedPoint (parameterPoint i s) + ((t : ℝ) - (s : ℝ)) •
        normalizedPoint (intPoint (direction i))) := by
  change torusProjectionForChart (normalizedPoint (parameterPoint i t)) = _
  congr 1
  apply Prod.ext <;>
    simp only [normalizedPoint, parameterPoint, linePoint, intPoint, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem segmentDirections_det_ne_zero {i j : Edge} (h : i ≠ j) :
    detR (normalizedPoint (intPoint (direction i))) (normalizedPoint (intPoint (direction j))) ≠ 0 := by
  have hn : (den i j : ℝ) ≠ 0 := by exact_mod_cast den_nonzero i j h
  intro hz
  apply hn
  unfold den det
  push_cast
  unfold detR normalizedPoint intPoint at hz
  dsimp only at hz
  have hm := scale_pos.ne'
  field_simp [hm] at hz
  linarith

private theorem chart_at_crossing (i j : CompleteEdge 11) (hij : i ≠ j) (p : Torus)
    (hp : p ∈ edgeInterior continuousDrawing i) (hq : p ∈ edgeInterior continuousDrawing j) :
    ProperCrossing (edgeInterior continuousDrawing i) (edgeInterior continuousDrawing j) p := by
  rcases hp with ⟨s, hs, hsp⟩
  rcases hq with ⟨t, ht, htp⟩
  change segment (edgeIndex i) s = p at hsp
  change segment (edgeIndex j) t = p at htp
  rw [← hsp]
  exact projectedSegments_properCrossing_of_eq
    (continuous_segment _) (continuous_segment _) (injective_segment _) (injective_segment _)
    hs ht (segmentDirections_det_ne_zero (fun h => hij (edgeIndex_injective h)))
    (segment_in_chart _ s) (segment_in_chart _ t) (hsp.trans htp.symm)

private noncomputable def witnessDrawing : AdmissibleDrawing (completeGraph 11) where
  toContinuousDrawing := continuousDrawing
  crossings_finite := finite_crossings
  crossings_proper := chart_at_crossing
  no_triples := no_triple_crossings

theorem toroidalCrossingNumber_K11_le_41 : toroidalCrossingNumber (completeGraph 11) ≤ 41 := by
  have hmin : toroidalCrossingNumber (completeGraph 11) ≤ crossingCount witnessDrawing := by
    exact Nat.sInf_le ⟨witnessDrawing, rfl⟩
  exact hmin.trans (count_bound witnessDrawing rfl)

end OMA.S_oeis_a014543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a014543.main) := by
  intro h
  have hb := OMA.S_oeis_a014543.toroidalCrossingNumber_K11_le_41
  change OMA.S_oeis_a014543.toroidalCrossingNumber (OMA.S_oeis_a014543.completeGraph 11) = 42 at h
  omega
