import OMAStatements.S_oeis_a014543

/- Crux: There exists D : AdmissibleDrawing (completeGraph 11) such that
   crossingCount D ≤ 41. The witness uses rational straight segments lifted
   to the plane. Every interior intersection must correspond to a listed pair
   of edges and lattice translate, with transverse directions. -/

open OMA.S_oeis_a014543
open Set

namespace OMA.ToroidalWitness

private abbrev E := Fin 55
private abbrev V := Fin 11
private abbrev Shift := Fin 3
private abbrev P := ℝ × ℝ
private abbrev Z := ℤ × ℤ

private def edgeNumber (a b : V) : E :=
  Fin.ofNat 55 (a.val * (21 - a.val) / 2 + (b.val - a.val - 1))

private def index (e : CompleteEdge 11) : E := edgeNumber e.val.1 e.val.2

private def ends : Fin 55 → V × V := ![
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
  (0, 6), (0, 7), (0, 8), (0, 9), (0, 10),
  (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
  (1, 7), (1, 8), (1, 9), (1, 10), (2, 3),
  (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
  (2, 9), (2, 10), (3, 4), (3, 5), (3, 6),
  (3, 7), (3, 8), (3, 9), (3, 10), (4, 5),
  (4, 6), (4, 7), (4, 8), (4, 9), (4, 10),
  (5, 6), (5, 7), (5, 8), (5, 9), (5, 10),
  (6, 7), (6, 8), (6, 9), (6, 10), (7, 8),
  (7, 9), (7, 10), (8, 9), (8, 10), (9, 10)]

private def vertices : Fin 11 → Z := ![
  (2719, 4739), (9921, 251), (6898, 5857), (7090, 5484), (1321, 508),
  (6445, 1536), (3531, 7620), (6699, 4841), (8531, 2338), (2329, 8057),
  (1685, 76)]

private def wrap : Fin 55 → Z := ![
  (0, 1), (0, 0), (-1, 0), (0, 0), (0, 1),
  (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0),
  (0, -1), (0, -1), (1, 0), (0, 0), (0, -1),
  (0, 0), (0, 0), (1, -1), (1, 0), (0, 0),
  (0, 0), (0, 1), (0, 0), (0, 0), (0, 0),
  (1, 0), (0, 0), (1, 0), (0, 0), (1, 0),
  (0, 0), (0, 0), (1, 0), (1, 1), (-1, 0),
  (0, 0), (0, 0), (-1, 0), (0, -1), (0, 0),
  (0, -1), (0, 0), (0, 0), (0, -1), (0, 0),
  (0, 1), (-1, 0), (0, 0), (0, 1), (0, 0),
  (0, -1), (0, 0), (1, 0), (1, 0), (0, 1)]

private def cert : Fin 41 → E × E × Shift × Shift := ![
  (0, 21, 1, 1), (0, 22, 1, 1), (2, 35, 1, 1), (2, 46, 1, 1), (2, 52, 0, 1),
  (4, 14, 1, 2), (4, 22, 1, 1), (6, 20, 1, 1), (6, 26, 1, 1), (7, 27, 0, 1),
  (7, 35, 1, 1), (8, 29, 0, 1), (8, 35, 1, 1), (8, 46, 1, 1), (9, 20, 1, 1),
  (9, 36, 1, 1), (11, 25, 1, 0), (12, 53, 1, 1), (14, 21, 1, 0), (15, 28, 1, 1),
  (15, 34, 2, 1), (15, 42, 1, 1), (16, 34, 2, 1), (17, 33, 1, 0), (18, 38, 2, 1),
  (24, 28, 1, 1), (24, 30, 1, 1), (25, 33, 1, 1), (26, 36, 1, 1), (27, 46, 2, 1),
  (27, 52, 1, 1), (28, 49, 1, 1), (29, 52, 1, 1), (33, 38, 2, 2), (34, 53, 0, 1),
  (38, 53, 0, 1), (43, 45, 1, 0), (43, 48, 1, 0), (44, 45, 1, 0), (44, 50, 1, 1),
  (48, 50, 1, 2)]

private theorem ends_edgeNumber : ∀ a b : V, a < b → ends (edgeNumber a b) = (a,b) := by decide

private theorem ends_index (e : CompleteEdge 11) : ends (index e) = e.val :=
  ends_edgeNumber e.val.1 e.val.2 e.property

private theorem index_inj : Function.Injective index := by
  intro a b h
  apply Subtype.ext
  rw [← ends_index a, ← ends_index b, h]

private def start (e : E) : Z := vertices (ends e).1
private def finish (e : E) : Z :=
  vertices (ends e).2 + (10000 * (wrap e).1, 10000 * (wrap e).2)
private def direction (e : E) : Z := finish e - start e
private def shift (k : Shift) : ℤ := (k.val : ℤ) - 1
private def shiftVec (k l : Shift) : Z := (10000 * shift k, 10000 * shift l)

private def det {R : Type} [Ring R] (u v : R × R) : R := u.1 * v.2 - u.2 * v.1
private def strictBetween (n d : ℤ) : Prop := (0 < n ∧ n < d) ∨ (d < n ∧ n < 0)

private instance (n d : ℤ) : Decidable (strictBetween n d) :=
  inferInstanceAs (Decidable ((0 < n ∧ n < d) ∨ (d < n ∧ n < 0)))

private theorem vertex_bounds : ∀ v : V,
    0 ≤ (vertices v).1 ∧ (vertices v).1 < 10000 ∧
    0 ≤ (vertices v).2 ∧ (vertices v).2 < 10000 := by decide

private theorem vertex_x_inj : ∀ v w : V, (vertices v).1 = (vertices w).1 → v = w := by decide

private theorem direction_bounds : ∀ e : E,
    |(direction e).1| < 10000 ∧ |(direction e).2| < 10000 ∧ (direction e).1 ≠ 0 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem independent_dirs (e : E) : ∀ f : E, e ≠ f → det (direction e) (direction f) ≠ 0 := by
  fin_cases e <;> decide

private def vertexDelta (e : E) (v : V) (k l : Shift) : Z :=
  vertices v + shiftVec k l - start e

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2048 in
private theorem vertices_clear (e : E) : ∀ (v : V) (k l : Shift),
    det (vertexDelta e v k l) (direction e) ≠ 0 ∨
    ¬ strictBetween (vertexDelta e v k l).1 (direction e).1 := by
  fin_cases e <;> decide

private def edgeDelta (e f : E) (k l : Shift) : Z := start f + shiftVec k l - start e

private def crossTest (e f : E) (k l : Shift) : Prop :=
  let u := direction e
  let v := direction f
  let w := edgeDelta e f k l
  strictBetween (det w v) (det u v) ∧ strictBetween (det w u) (det u v)

private instance (e f : E) (k l : Shift) : Decidable (crossTest e f k l) := by
  unfold crossTest
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2048 in
private theorem cert_complete (e : E) : ∀ (f : E) (k l : Shift),
    e < f → crossTest e f k l → ∃ i : Fin 41, cert i = (e,f,k,l) := by
  fin_cases e <;> decide

private def param (e f : E) (k l : Shift) : ℚ :=
  ((det (edgeDelta e f k l) (direction f) : ℤ) : ℚ) / ((det (direction e) (direction f) : ℤ) : ℚ)

private def candidateX (i : Fin 41) : ℚ :=
  let (e,f,k,l) := cert i
  (start e).1 + param e f k l * (direction e).1

private def xResidue (i : Fin 41) : ℤ := (candidateX i).floor % 10000

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem residue_inj (i : Fin 41) : ∀ j : Fin 41, xResidue i = xResidue j → i = j := by
  fin_cases i <;> decide +kernel

private theorem finish_bounds : ∀ e : E,
    (-5000 < (finish e).1 ∧ (finish e).1 < 15000) ∧
    (-5000 < (finish e).2 ∧ (finish e).2 < 15000) := by decide

private def re (p : Z) : P := (p.1,p.2)

private theorem re_add (p q : Z) : re (p+q) = re p + re q := by
  ext <;> simp [re]

private theorem re_sub (p q : Z) : re (p-q) = re p - re q := by
  ext <;> simp [re]

private theorem re_det (p q : Z) : ((det p q : ℤ) : ℝ) = det (re p) (re q) := by
  simp [det,re]

private noncomputable def circle (x : ℝ) : AddCircle (1 : ℝ) := ((x / 10000 : ℝ) : AddCircle (1 : ℝ))

private noncomputable def project (p : P) : Torus := (circle p.1, circle p.2)

private theorem circle_eq {x y : ℝ} : circle x = circle y ↔
    ∃ n : ℤ, x = y + 10000 * (n : ℝ) := by
  change ((x / 10000 : ℝ) : AddCircle (1 : ℝ)) =
    ((y / 10000 : ℝ) : AddCircle (1 : ℝ)) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hn
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    linarith

private theorem project_eq {x y : P} : project x = project y ↔
    ∃ n m : ℤ, x = y + (10000 * (n : ℝ), 10000 * (m : ℝ)) := by
  rw [project, project, Prod.mk.injEq, circle_eq, circle_eq]
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨n, m, Prod.ext hn hm⟩
  · rintro ⟨n, m, h⟩
    exact ⟨⟨n, congrArg Prod.fst h⟩, ⟨m, congrArg Prod.snd h⟩⟩

private theorem equal_of_close {x y : ℝ} (h : circle x = circle y)
    (hd : |x - y| < 10000) : x = y := by
  obtain ⟨n, hn⟩ := circle_eq.mp h
  rw [abs_lt] at hd
  have h₁ : (-1 : ℝ) < n := by linarith [hd.1]
  have h₂ : (n : ℝ) < 1 := by linarith [hd.2]
  have h₃ : (-1 : ℤ) < n := by exact_mod_cast h₁
  have h₄ : n < (1 : ℤ) := by exact_mod_cast h₂
  have : n = 0 := by omega
  simpa [this] using hn

private def line (a u : P) (t : ℝ) : P := a + t • u
private def lift (e : E) (t : ℝ) : P := line (re (start e)) (re (direction e)) t

private theorem segment_bounds (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (-5000 < (lift e t).1 ∧ (lift e t).1 < 15000) ∧
    (-5000 < (lift e t).2 ∧ (lift e t).2 < 15000) := by
  have ha := vertex_bounds (ends e).1
  have hb := finish_bounds e
  have aux (a b : ℝ) (ha : -5000 < a ∧ a < 15000) (hb : -5000 < b ∧ b < 15000) :
      -5000 < a + t * (b-a) ∧ a + t * (b-a) < 15000 := by
    have h₀ := ht.1
    have h₁ := ht.2
    have hlow := mul_le_mul_of_nonneg_left (show -5000 ≤ b by linarith [hb.1]) h₀
    have hhi := mul_le_mul_of_nonneg_left (show b ≤ 15000 by linarith [hb.2]) h₀
    rcases eq_or_lt_of_le h₁ with h | h
    · simp [h, hb]
    · have hpos : 0 < 1-t := by linarith
      have hlow' := mul_lt_mul_of_pos_left ha.1 hpos
      have hhi' := mul_lt_mul_of_pos_left ha.2 hpos
      constructor <;> nlinarith
  have auxInt (a b : ℤ) (ha : 0 ≤ a) (ha' : a < 10000)
      (hb : -5000 < b ∧ b < 15000) :
      -5000 < (a : ℝ) + t * ((b : ℝ)-(a : ℝ)) ∧
      (a : ℝ) + t * ((b : ℝ)-(a : ℝ)) < 15000 :=
    aux _ _ ⟨by exact_mod_cast (show -5000 < a by omega),
      by exact_mod_cast (show a < 15000 by omega)⟩
      ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  simpa [lift, line, direction, start, re, smul_eq_mul] using
    And.intro (auxInt _ _ ha.1 ha.2.1 hb.1) (auxInt _ _ ha.2.2.1 ha.2.2.2 hb.2)

private theorem bounded_shift {x y : ℝ} {n : ℤ}
    (hx : -5000 < x ∧ x < 15000) (hy : -5000 < y ∧ y < 15000)
    (h : x = y + 10000 * (n : ℝ)) : ∃ k : Shift, n = shift k := by
  have ha : (-2 : ℝ) < n := by linarith [hx.1, hy.2]
  have hb : (n : ℝ) < 2 := by linarith [hx.2, hy.1]
  have ha' : (-2 : ℤ) < n := by exact_mod_cast ha
  have hb' : n < (2 : ℤ) := by exact_mod_cast hb
  refine ⟨⟨(n+1).toNat, by omega⟩, ?_⟩
  simp only [shift]
  omega

private theorem strictBetween_real {n d : ℤ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd : d ≠ 0) (he : (n : ℝ) = t * (d : ℝ)) :
    strictBetween n d := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · have hn : (d : ℝ) < 0 := by exact_mod_cast hd
    have h₁ : (d : ℝ) < n := by
      rw [he]
      simpa using mul_lt_mul_of_neg_right ht.2 hn
    have h₂ : (n : ℝ) < 0 := by rw [he]; exact mul_neg_of_pos_of_neg ht.1 hn
    exact Or.inr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · have hn : (0 : ℝ) < d := by exact_mod_cast hd
    have h₁ : (0 : ℝ) < n := by rw [he]; exact mul_pos ht.1 hn
    have h₂ : (n : ℝ) < d := by
      rw [he]
      simpa using mul_lt_mul_of_pos_right ht.2 hn
    exact Or.inl ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem continuous_circle : Continuous circle :=
  QuotientAddGroup.continuous_mk.comp (continuous_id.div_const _)

private theorem continuous_project : Continuous project :=
  (continuous_circle.comp continuous_fst).prodMk (continuous_circle.comp continuous_snd)

private theorem line_continuous (a u : P) : Continuous (line a u) := by
  unfold line
  fun_prop

private theorem stays_close {a u t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |(a + t*u) - (a + s*u)| ≤ |u| := by
  have h : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  rw [show a + t*u - (a + s*u) = (t-s)*u by ring, abs_mul]
  simpa using mul_le_mul_of_nonneg_right h (abs_nonneg u)

private theorem projected_lift_inj (e : E) :
    Function.Injective (fun t : unitInterval => project (lift e t.val)) := by
  intro t s h
  have he : circle (lift e t.val).1 = circle (lift e s.val).1 := congrArg Prod.fst h
  have h₀ : |(re (direction e)).1| < 10000 := by
    change |((direction e).1 : ℝ)| < 10000
    exact_mod_cast (direction_bounds e).1
  have hl := equal_of_close he ((stays_close t.property s.property).trans_lt h₀)
  have hn : (re (direction e)).1 ≠ 0 := by
    change ((direction e).1 : ℝ) ≠ 0
    exact_mod_cast (direction_bounds e).2.2
  change (re (start e)).1 + t.val * (re (direction e)).1 =
    (re (start e)).1 + s.val * (re (direction e)).1 at hl
  exact Subtype.ext (mul_right_cancel₀ hn (add_left_cancel hl))

private theorem projected_vertex_inj : Function.Injective (project ∘ re ∘ vertices) := by
  intro a b h
  have ha := vertex_bounds a
  have hb := vertex_bounds b
  have he : circle ((vertices a).1 : ℝ) = circle ((vertices b).1 : ℝ) :=
    congrArg Prod.fst h
  apply vertex_x_inj
  exact_mod_cast equal_of_close he (by
    have a₁ : (0 : ℝ) ≤ (vertices a).1 := by exact_mod_cast ha.1
    have a₂ : ((vertices a).1 : ℝ) < 10000 := by exact_mod_cast ha.2.1
    have b₁ : (0 : ℝ) ≤ (vertices b).1 := by exact_mod_cast hb.1
    have b₂ : ((vertices b).1 : ℝ) < 10000 := by exact_mod_cast hb.2.1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)

private theorem shifted_eq {a b : P} (h : project a = project b)
    (ha : (-5000 < a.1 ∧ a.1 < 15000) ∧ (-5000 < a.2 ∧ a.2 < 15000))
    (hb : (-5000 < b.1 ∧ b.1 < 15000) ∧ (-5000 < b.2 ∧ b.2 < 15000)) :
    ∃ k l : Shift, a = b + re (shiftVec k l) := by
  obtain ⟨n,m,hm⟩ := project_eq.mp h
  obtain ⟨k,rfl⟩ := bounded_shift ha.1 hb.1 (congrArg Prod.fst hm)
  obtain ⟨l,rfl⟩ := bounded_shift ha.2 hb.2 (congrArg Prod.snd hm)
  exact ⟨k,l,by simpa [re,shiftVec] using hm⟩

private theorem projected_avoids_vertex (e : E) (v : V) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    project (lift e t) ≠ project (re (vertices v)) := by
  intro heq
  have hv := vertex_bounds v
  have hb (a : ℤ) (h₁ : 0 ≤ a) (h₂ : a < 10000) : -5000 < (a : ℝ) ∧ (a : ℝ) < 15000 :=
    ⟨by exact_mod_cast (show -5000 < a by omega),
      by exact_mod_cast (show a < 15000 by omega)⟩
  obtain ⟨k,l,hkl⟩ := shifted_eq heq (segment_bounds e ⟨ht.1.le,ht.2.le⟩)
    ⟨hb _ hv.1 hv.2.1, hb _ hv.2.2.1 hv.2.2.2⟩
  have hw : re (vertexDelta e v k l) = t • re (direction e) := by
    simp only [vertexDelta, re_sub, re_add]
    rw [← hkl, lift, line, add_sub_cancel_left]
  have hd : det (vertexDelta e v k l) (direction e) = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, re_det, hw]
    change (t * (re (direction e)).1) * (re (direction e)).2 -
      (t * (re (direction e)).2) * (re (direction e)).1 = 0
    ring
  rcases vertices_clear e v k l with h | h
  · exact h hd
  · apply h
    exact strictBetween_real ht (direction_bounds e).2.2 (congrArg Prod.fst hw)

private noncomputable def torusPath (e : CompleteEdge 11) :
    Path ((project ∘ re ∘ vertices) ((completeGraph 11).src e))
      ((project ∘ re ∘ vertices) ((completeGraph 11).dst e)) where
  toFun t := project (lift (index e) t.val)
  continuous_toFun := continuous_project.comp ((line_continuous _ _).comp continuous_subtype_val)
  source' := by simp [lift, line, start, ends_index, completeGraph]
  target' := by
    change project (line (re (start (index e))) (re (direction (index e))) 1) =
      project (re (vertices e.val.2))
    have hl : line (re (start (index e))) (re (direction (index e))) 1 = re (finish (index e)) := by
      simp only [line, one_smul, direction, re_sub]
      abel
    rw [hl, finish, ends_index, re_add]
    exact project_eq.mpr ⟨(wrap (index e)).1,(wrap (index e)).2,by simp [re]⟩

private noncomputable def drawing : ContinuousDrawing (completeGraph 11) where
  vertex := project ∘ re ∘ vertices
  vertex_injective := projected_vertex_inj
  edge := torusPath
  edge_injective e := projected_lift_inj (index e)
  interior_avoids_vertices e _t ht v := projected_avoids_vertex (index e) v ⟨ht.1, ht.2⟩

private def arc (a u : P) : Set Torus := (project ∘ line a u) '' Ioo (0 : ℝ) 1

private theorem interior_eq (e : CompleteEdge 11) :
    edgeInterior drawing e = arc (re (start (index e))) (re (direction (index e))) := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.val,⟨ht.1,ht.2⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,⟨ht.1,ht.2⟩,rfl⟩

private theorem line_translate (a u b : P) (t : ℝ) :
    line (a+b) u t = line a u t + b := by
  simp [line, add_right_comm]

private theorem arc_translate (a u : P) (k l : Shift) :
    arc (a + re (shiftVec k l)) u = arc a u := by
  have h (t : ℝ) : project (line (a + re (shiftVec k l)) u t) = project (line a u t) := by
    apply project_eq.mpr
    refine ⟨shift k,shift l,?_⟩
    rw [line_translate]
    simp [re,shiftVec]
  simp only [arc, Function.comp_def, h]

private theorem det_of_intersection {a b u v : P} {t s : ℝ}
    (h : line a u t = line b v s) :
    det (b-a) v = t * det u v ∧ det (b-a) u = s * det u v := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change a.1 + t*u.1 = b.1 + s*v.1 at hx
  change a.2 + t*u.2 = b.2 + s*v.2 at hy
  constructor
  · change (b.1-a.1)*v.2 - (b.2-a.2)*v.1 = t*(u.1*v.2-u.2*v.1)
    linear_combination -v.2 * hx + v.1 * hy
  · change (b.1-a.1)*u.2 - (b.2-a.2)*u.1 = s*(u.1*v.2-u.2*v.1)
    linear_combination -u.2 * hx + u.1 * hy

private theorem line_intersection (e f : E) {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : project (lift e t) = project (lift f s)) :
    ∃ k l : Shift, line (re (start e)) (re (direction e)) t =
      line (re (start f) + re (shiftVec k l)) (re (direction f)) s := by
  obtain ⟨k,l,h⟩ := shifted_eq h (segment_bounds e ⟨ht.1.le,ht.2.le⟩)
    (segment_bounds f ⟨hs.1.le,hs.2.le⟩)
  exact ⟨k,l,by rwa [line_translate]⟩

private theorem open_circle : IsOpenMap circle := by
  have h : IsOpenMap (fun x : ℝ => x / 10000) := by
    have hh : IsOpenMap (fun x : ℝ => x * (10000 : ℝ)⁻¹) :=
      (Homeomorph.mulRight₀ ((10000 : ℝ)⁻¹) (by norm_num)).isOpenMap
    simpa only [div_eq_mul_inv] using hh
  exact QuotientAddGroup.isOpenMap_coe.comp h

private theorem open_project : IsOpenMap project := open_circle.prodMap open_circle

private noncomputable def coordinates (c u v : P) (hd : det u v ≠ 0) : P ≃ₜ P where
  toFun x := (det (x-c) v / det u v, det u (x-c) / det u v)
  invFun y := c + y.1 • u + y.2 • v
  left_inv x := by
    have hh : (u.1 * v.2 - u.2 * v.1) * (det u v)⁻¹ = 1 := mul_inv_cancel₀ hd
    apply Prod.ext
    · change c.1 + ((x.1-c.1)*v.2 - (x.2-c.2)*v.1) / det u v * u.1 +
        (u.1*(x.2-c.2) - u.2*(x.1-c.1)) / det u v * v.1 = x.1
      simp only [div_eq_mul_inv]
      linear_combination (x.1-c.1) * hh
    · change c.2 + ((x.1-c.1)*v.2 - (x.2-c.2)*v.1) / det u v * u.2 +
        (u.1*(x.2-c.2) - u.2*(x.1-c.1)) / det u v * v.2 = x.2
      simp only [div_eq_mul_inv]
      linear_combination (x.2-c.2) * hh
  right_inv y := by
    apply Prod.ext
    · change det (c + y.1 • u + y.2 • v - c) v / det u v = y.1
      apply (div_eq_iff hd).mpr
      simp [det, smul_eq_mul]
      ring
    · change det u (c + y.1 • u + y.2 • v - c) / det u v = y.2
      apply (div_eq_iff hd).mpr
      simp [det, smul_eq_mul]
      ring
  continuous_toFun := by dsimp [det]; fun_prop
  continuous_invFun := by fun_prop

private theorem coordinates_value (c u v : P) (hd : det u v ≠ 0) (p q : ℝ) :
    coordinates c u v hd (c + p • u + q • v) = (p,q) :=
  (coordinates c u v hd).apply_symm_apply (p,q)

private theorem line_recenter (a u : P) (t r : ℝ) :
    line a u r = line a u t + (r-t) • u := by
  apply Prod.ext <;> simp [line, smul_eq_mul] <;> ring

private def box (c : P) : Set P :=
  Ioo (c.1-1) (c.1+1) ×ˢ Ioo (c.2-1) (c.2+1)

private theorem project_inj_box (c : P) : InjOn project (box c) := by
  rintro x ⟨⟨hx₁,hx₂⟩,⟨hx₃,hx₄⟩⟩ y ⟨⟨hy₁,hy₂⟩,⟨hy₃,hy₄⟩⟩ heq
  exact Prod.ext
    (equal_of_close (congrArg Prod.fst heq) (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (equal_of_close (congrArg Prod.snd heq) (abs_lt.mpr ⟨by linarith,by linarith⟩))

private theorem local_lift {a u x : P} {t r : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : |u.1| ≤ 9999 ∧ |u.2| ≤ 9999)
    (hx : x ∈ box (line a u t))
    (hp : project x = project (line a u r)) : x = line a u r := by
  have close {x a u : ℝ} (h₁ : a+t*u-1 < x) (h₂ : x < a+t*u+1)
      (hu : |u| ≤ 9999) : |x-(a+r*u)| < 10000 := by
    have hb : |x-(a+t*u)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (abs_sub_le x (a+t*u) (a+r*u)).trans_lt
      (by linarith [(stays_close (a:=a) (u:=u) ht hr).trans hu])
  exact Prod.ext
    (equal_of_close (congrArg Prod.fst hp) (close hx.1.1 hx.1.2 hu.1))
    (equal_of_close (congrArg Prod.snd hp) (close hx.2.1 hx.2.2 hu.2))

private theorem chart_image {C : OpenPartialHomeomorph Torus P} {U : Set P}
    {F : P → P} {S : Set Torus} {A : Set P}
    (hsource : C.source = project '' U)
    (happly : ∀ x ∈ U, C (project x) = F x)
    (htrace : ∀ x ∈ U, project x ∈ S ↔ F x ∈ A) :
    C '' (C.source ∩ S) = C.target ∩ A := by
  ext z
  constructor
  · rintro ⟨p,⟨hp,hS⟩,rfl⟩
    refine ⟨C.map_source hp,?_⟩
    rw [hsource] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    rw [happly x hx]
    exact (htrace x hx).mp hS
  · rintro ⟨hz,hA⟩
    have hp := C.map_target hz
    refine ⟨C.symm z,⟨hp,?_⟩,C.right_inv hz⟩
    rw [hsource] at hp
    obtain ⟨x,hx,he⟩ := hp
    rw [← he]
    apply (htrace x hx).mpr
    rw [← happly x hx, he, C.right_inv hz]
    exact hA

private theorem proper_arc_crossing {a b u v : P} {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hu : |u.1| ≤ 9999 ∧ |u.2| ≤ 9999) (hv : |v.1| ≤ 9999 ∧ |v.2| ≤ 9999)
    (hd : det u v ≠ 0) (he : line a u t = line b v s) :
    ProperCrossing (arc a u) (arc b v) (project (line a u t)) := by
  let c := line a u t
  let F := coordinates c u v hd
  let U := box c ∩ F ⁻¹' (Ioo (-t) (1-t) ×ˢ Ioo (-s) (1-s))
  have ho : IsOpen U :=
    (isOpen_Ioo.prod isOpen_Ioo).inter ((isOpen_Ioo.prod isOpen_Ioo).preimage F.continuous)
  have hi : InjOn project U := (project_inj_box c).mono inter_subset_left
  let B := OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv project U)
    continuous_project.continuousOn open_project ho
  let C := B.symm.transHomeomorph F
  have hsource : C.source = project '' U := rfl
  have hC (x : P) (hx : x ∈ U) : C (project x) = F x := congrArg F (B.left_inv hx)
  have hzero : F c = (0,0) := by
    simpa using coordinates_value c u v hd 0 0
  have hc : c ∈ U := by
    refine ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,?_⟩
    change F c ∈ Ioo (-t) (1-t) ×ˢ Ioo (-s) (1-s)
    rw [hzero]
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
  have hleft (r : ℝ) : F (line a u r) = (r-t,0) := by
    rw [line_recenter a u t r]
    simpa using coordinates_value c u v hd (r-t) 0
  have hright (r : ℝ) : F (line b v r) = (0,r-s) := by
    rw [line_recenter b v s r, ← he]
    simpa using coordinates_value c u v hd 0 (r-s)
  refine ⟨C,⟨c,hc,rfl⟩,(hC c hc).trans hzero,chart_image hsource hC ?_,chart_image hsource hC ?_⟩
  · intro x hx
    change project x ∈ arc a u ↔ (F x).2 = 0
    constructor
    · rintro ⟨r,hr,hp⟩
      have heq := local_lift ⟨ht.1.le,ht.2.le⟩ ⟨hr.1.le,hr.2.le⟩ hu hx.1 hp.symm
      rw [heq,hleft]
    · intro hz
      have hh : (F x).1 ∈ Ioo (-t) (1-t) := hx.2.1
      refine ⟨t+(F x).1,⟨by linarith [hh.1],by linarith [hh.2]⟩,?_⟩
      apply congrArg project
      apply F.injective
      rw [hleft]
      exact Prod.ext (by simp) hz.symm
  · intro x hx
    change project x ∈ arc b v ↔ (F x).1 = 0
    constructor
    · rintro ⟨r,hr,hp⟩
      have hx' : x ∈ box (line b v s) := by rw [← he]; exact hx.1
      have heq := local_lift ⟨hs.1.le,hs.2.le⟩ ⟨hr.1.le,hr.2.le⟩ hv hx' hp.symm
      rw [heq,hright]
    · intro hz
      have hh : (F x).2 ∈ Ioo (-s) (1-s) := hx.2.2
      refine ⟨s+(F x).2,⟨by linarith [hh.1],by linarith [hh.2]⟩,?_⟩
      apply congrArg project
      apply F.injective
      rw [hright]
      exact Prod.ext hz.symm (by simp)

private theorem direction_bound_real (e : E) :
    |(re (direction e)).1| ≤ 9999 ∧ |(re (direction e)).2| ≤ 9999 := by
  have h := direction_bounds e
  change |((direction e).1 : ℝ)| ≤ 9999 ∧ |((direction e).2 : ℝ)| ≤ 9999
  exact ⟨by exact_mod_cast (show |(direction e).1| ≤ 9999 by have := h.1; omega),
    by exact_mod_cast (show |(direction e).2| ≤ 9999 by have := h.2.1; omega)⟩

private theorem proper_for_drawing (e f : CompleteEdge 11) (hef : e ≠ f) (p : Torus) :
    p ∈ edgeInterior drawing e → p ∈ edgeInterior drawing f →
    ProperCrossing (edgeInterior drawing e) (edgeInterior drawing f) p := by
  rw [interior_eq e, interior_eq f]
  rintro ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
  obtain ⟨k,l,h⟩ := line_intersection (index e) (index f) ht hs he.symm
  have hd : det (re (direction (index e))) (re (direction (index f))) ≠ 0 := by
    rw [← re_det]
    exact_mod_cast independent_dirs (index e) (index f) (fun h => hef (index_inj h))
  have hp := proper_arc_crossing ht hs (direction_bound_real (index e))
    (direction_bound_real (index f)) hd h
  rwa [arc_translate] at hp

private noncomputable def candidatePoint (i : Fin 41) : Torus :=
  let (e,f,k,l) := cert i
  project (lift e (param e f k l : ℝ))

private theorem candidatePoint_first (i : Fin 41) :
    (candidatePoint i).1 = circle (candidateX i : ℝ) := by
  unfold candidatePoint candidateX
  generalize cert i = c
  rcases c with ⟨e,f,k,l⟩
  simp [lift, line, project, re, smul_eq_mul]

private theorem candidatePoint_inj : Function.Injective candidatePoint := by
  intro i j h
  have h₁ : circle (candidateX i : ℝ) = circle (candidateX j : ℝ) := by
    simpa only [candidatePoint_first] using congrArg Prod.fst h
  obtain ⟨n, hn⟩ := circle_eq.mp h₁
  have hq : candidateX i = candidateX j + (10000 : ℚ) * (n : ℚ) := by exact_mod_cast hn
  have hh : candidateX i = candidateX j + ((10000*n : ℤ) : ℚ) := by push_cast; exact hq
  apply residue_inj i j
  change (⌊candidateX i⌋ : ℤ) % 10000 = (⌊candidateX j⌋ : ℤ) % 10000
  rw [hh, Int.floor_add_intCast]
  omega

private theorem crossing_ordered (e f : E) (hef : e < f) {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : project (lift e t) = project (lift f s)) :
    ∃ i : Fin 41, candidatePoint i = project (lift e t) ∧
      (cert i).1 = e ∧ (cert i).2.1 = f := by
  obtain ⟨k,l,hl⟩ := line_intersection e f ht hs h
  have hdet := det_of_intersection hl
  have h₁ : ((det (edgeDelta e f k l) (direction f) : ℤ) : ℝ) =
      t * ((det (direction e) (direction f) : ℤ) : ℝ) := by
    simpa only [re_det, edgeDelta, re_add, re_sub] using hdet.1
  have h₂ : ((det (edgeDelta e f k l) (direction e) : ℤ) : ℝ) =
      s * ((det (direction e) (direction f) : ℤ) : ℝ) := by
    simpa only [re_det, edgeDelta, re_add, re_sub] using hdet.2
  have hd := independent_dirs e f hef.ne
  obtain ⟨i,hi⟩ := cert_complete e f k l hef
    ⟨strictBetween_real ht hd h₁,strictBetween_real hs hd h₂⟩
  have hdr : ((det (direction e) (direction f) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd
  have hp : (param e f k l : ℝ) = t := by
    simp only [param, Rat.cast_div, Rat.cast_intCast]
    exact (div_eq_iff hdr).mpr h₁
  exact ⟨i, by simp [candidatePoint, hi, hp], by simp [hi], by simp [hi]⟩

private theorem crossing_record {e f : CompleteEdge 11} (hef : e ≠ f) {p : Torus}
    (he : p ∈ edgeInterior drawing e) (hf : p ∈ edgeInterior drawing f) :
    ∃ i : Fin 41, candidatePoint i = p ∧
      (((cert i).1 = index e ∧ (cert i).2.1 = index f) ∨
        ((cert i).1 = index f ∧ (cert i).2.1 = index e)) := by
  rw [interior_eq e] at he
  rw [interior_eq f] at hf
  obtain ⟨t,ht,he⟩ := he
  obtain ⟨s,hs,hf⟩ := hf
  rcases lt_or_gt_of_ne (show index e ≠ index f from fun h => hef (index_inj h)) with h | h
  · obtain ⟨i,hi,h₁,h₂⟩ := crossing_ordered (index e) (index f) h ht hs (he.trans hf.symm)
    exact ⟨i,hi.trans he,Or.inl ⟨h₁,h₂⟩⟩
  · obtain ⟨i,hi,h₁,h₂⟩ := crossing_ordered (index f) (index e) h hs ht (hf.trans he.symm)
    exact ⟨i,hi.trans hf,Or.inr ⟨h₁,h₂⟩⟩

private theorem crossing_subset : crossingPoints drawing ⊆ Set.range candidatePoint := by
  rintro p ⟨e,f,hef,he,hf⟩
  obtain ⟨i,hi,_⟩ := crossing_record hef he hf
  exact ⟨i,hi⟩

private theorem no_triples_for_drawing (e f g : CompleteEdge 11) (hef : e ≠ f)
    (heg : e ≠ g) (hfg : f ≠ g) :
    edgeInterior drawing e ∩ edgeInterior drawing f ∩ edgeInterior drawing g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨he,hf⟩,hg⟩
  obtain ⟨i,hi,hi'⟩ := crossing_record hef he hf
  obtain ⟨j,hj,hj'⟩ := crossing_record heg he hg
  have heq := candidatePoint_inj (hi.trans hj.symm)
  subst j
  rcases hi' with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hj' with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact hfg (index_inj (hb.symm.trans hd))
  · exact heg (index_inj (ha.symm.trans hc))
  · exact hef (index_inj (hc.symm.trans ha))
  · exact hfg (index_inj (ha.symm.trans hc))

private noncomputable def admissible : AdmissibleDrawing (completeGraph 11) where
  toContinuousDrawing := drawing
  crossings_finite := (Set.finite_range candidatePoint).subset crossing_subset
  crossings_proper := proper_for_drawing
  no_triples := no_triples_for_drawing

private theorem witness_bound : toroidalCrossingNumber (completeGraph 11) ≤ 41 := by
  classical
  have hc : crossingCount admissible ≤ 41 := by
    let c : Finset Torus := Finset.univ.image candidatePoint
    have hsub : admissible.crossings_finite.toFinset ⊆ c := by
      intro p hp
      have hp' : p ∈ crossingPoints drawing := by simpa [admissible] using hp
      obtain ⟨i,hi⟩ := crossing_subset hp'
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩
    unfold crossingCount
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin 41)).card ≤ 41))
  have hmem : crossingCount admissible ∈
      Set.range (@crossingCount (Fin 11) (CompleteEdge 11) (completeGraph 11)) :=
    ⟨admissible,rfl⟩
  exact (Nat.sInf_le hmem).trans hc

end OMA.ToroidalWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a014543.main) := by
  exact Nat.ne_of_lt (Nat.lt_succ_of_le OMA.ToroidalWitness.witness_bound)
