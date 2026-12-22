import OMAStatements.S_mo_437719
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Mathoverflow437719

open MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def PolygonalRegion (S : Set Plane) : Prop :=
  IsCompact S ∧ (interior S).Nonempty ∧ closure (interior S) = S ∧
    ∃ (n : ℕ) (u v : Fin n → Plane), frontier S = ⋃ i, segment ℝ (u i) (v i)

def Polygon (S : Set Plane) : Prop :=
  PolygonalRegion S ∧ Nonempty (S ≃ₜ Metric.closedBall (0 : Plane) 1)

structure Dissection (A B : Set Plane) where
  /-- Number of pieces in the dissection. -/
  n : ℕ
  /-- The pieces covering `A`. -/
  piece : Fin n → Set Plane
  /-- The rigid motion applied to each piece. -/
  move : Fin n → Plane ≃ᵢ Plane
  /-- Every piece is a closed polygonal region. -/
  polygonal : ∀ i, PolygonalRegion (piece i)
  /-- The pieces cover `A`. -/
  cover : (⋃ i, piece i) = A
  /-- The moved pieces cover `B`. -/
  coverMoved : (⋃ i, move i '' piece i) = B
  /-- Distinct pieces have disjoint interiors. -/
  disjointPieces : Pairwise (fun i j => Disjoint (interior (piece i)) (interior (piece j)))
  /-- Distinct moved pieces have disjoint interiors. -/
  disjointMoved : Pairwise (fun i j =>
    Disjoint (interior (move i '' piece i)) (interior (move j '' piece j)))

noncomputable def cost {A B : Set Plane} (D : Dissection A B) : ℝ≥0∞ :=
  (Measure.hausdorffMeasure 1) ((⋃ i, frontier (D.piece i)) \ frontier A)

open ENNReal (add_ne_top mul_ne_top ofReal ofReal_add ofReal_coe_nnreal ofReal_le_ofReal
 ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_mul ofReal_natCast ofReal_ne_top ofReal_one
 ofReal_pos ofReal_sub toReal_ofNat toReal_pos toReal_sum)
open Set (Icc Ioo image_inter image_union mem_image mem_preimage range union_subset)
open Real (hasDerivAt_arctan lt_sqrt sq_sqrt sqrt sqrt_lt' sqrt_nonneg sqrt_sq volume_Icc)
open Metric (closedBall mem_closedBall sphere)
open Finset (card_le_card mem_Ico mem_range single_le_sum sum_Ico_succ_top)
open Finset (univ mem_image_of_mem mem_biUnion univ_nonempty sum_const)
open Metric (ball continuousAt_iff)
open ENNReal (toReal)
open Real (norm_eq_abs)
open Nat (even_or_odd)
open Bool (false_eq_true)
private alias Ir0 := IsometryEquiv.refl
private alias Ia0 := IsometryEquiv.apply_symm_apply
private alias Lt0 := LinearIsometryEquiv.trans_apply
private alias La0 := LinearIsometryEquiv.apply_symm_apply
private alias Mi0 := mem_image_of_mem
private alias Hp0 := half_pos
private alias Cm0 := closure_minimal
private alias Ss0 := sub_sub_cancel
private noncomputable abbrev H1 : Measure Plane := Measure.hausdorffMeasure 1
private abbrev PL := Plane
private alias eT := ENNReal.ofReal_lt_top
private alias M0 := List.pairwise_iff_getElem
private alias M1 := List.mem_iff_getElem
private alias M2 := Set.mem_iUnion
private alias M3 := Set.disjoint_left
private alias M4 := Set.inter_subset_left
private alias M5 := Set.inter_subset_right
private alias M6 := Set.subset_union_left
private alias M7 := Set.subset_union_right
private alias M8 := Set.sdiff_subset
private lemma M9 (x y : Plane) : openSegment ℝ x y ⊆ segment ℝ x y := openSegment_subset_segment ℝ
 x y
private alias Ma := lt_of_le_of_lt
private alias Mb := Real.norm_of_nonneg
private lemma fM {s : Set Plane} : MeasurableSet (frontier s) := isClosed_frontier.measurableSet
private alias Mc := measure_mono
private alias Md := measure_union_le
private alias mD := measure_union'
private alias Me := measure_inter_add_sdiff
private alias Mf := measure_iUnion_fintype_le
private alias Mg := interior_subset
private alias Mh := interior_mono
private alias Mi := subset_closure
private alias Mj := closure_mono
private lemma Mk (x y : Plane) : x ∈ segment ℝ x y := left_mem_segment ℝ x y
private lemma Ml (x y : Plane) : y ∈ segment ℝ x y := right_mem_segment ℝ x y
private alias Mm := segment_symm
private alias Mn := ENNReal.toReal_add
private alias Mo := ENNReal.toReal_mul
private alias Mp := ENNReal.toReal_ofReal
private alias Mq := ENNReal.toReal_mono
private alias Ms := ENNReal.toReal_nonneg
private alias Mt := ENNReal.add_lt_top
private alias Mu := ENNReal.mul_lt_top
private alias Mw := ENNReal.sum_lt_top
private alias My := Finset.mem_univ
private alias Mz := Finset.mem_filter
private alias MA := Finset.mem_union_left
private alias MB := Finset.mem_union_right
private alias MC := Finset.mem_union
private alias ME := Finset.sum_le_sum
private alias MF := Finset.sum_congr
private alias MG := Finset.sum_nonneg
private alias MH := Finset.mul_sum
private alias MI := Finset.sum_add_distrib
private alias MK := Set.mem_image_of_mem
private alias ML := Set.subset_iUnion
private alias MQ := Set.image_mono
private alias MR := Set.image_iUnion
private alias MV := IsometryEquiv.hausdorffMeasure_image
private alias MW := LinearIsometryEquiv.coe_mk
private alias MX := LinearEquiv.coe_mk
private alias MY := LinearMap.coe_mk
private alias MZ := AddHom.coe_mk
private alias W0 := LinearIsometryEquiv.norm_map
private alias W1 := dist_eq_norm
private alias W2 := continuous_const
private alias W3 := eq_or_lt_of_le
private alias W4 := mul_inv_cancel₀
private alias W5 := inv_mul_cancel₀
private alias W6 := mul_inv_cancel_left₀
private alias W7 := inv_mul_cancel_left₀
private alias W8 := div_mul_cancel₀
private alias W9 := mul_nonneg
private alias Wa := div_nonneg
private alias Wb := sub_nonneg
private alias Wc := mul_pos
private alias Wd := div_pos
private alias Wf := sub_pos
private alias Wg := isOpen_interior
private alias Wh := isClosed_frontier
private alias Wk := real_inner_comm
private alias Wm := real_inner_smul_right
private alias Wn := real_inner_self_eq_norm_sq
private alias Wq := Metric.mem_ball
private alias Wr := Metric.isOpen_iff
private alias Ws := Metric.mem_closure_iff
private alias Wt := Classical.choose_spec
private alias Wz := Set.not_disjoint_iff
private alias WA := Set.mem_inter_iff
private alias WB := Real.volume_Ioo
private alias WD := Real.dist_eq
private alias WH := continuous_id
private alias WL := sub_ne_zero
private alias WN := inv_nonneg
private alias WO := pow_nonneg
private alias WP := sq_pos_of_pos
private alias WQ := mul_le_mul_of_nonneg_left
private alias WR := mul_le_mul_of_nonneg_right
private alias WV := div_lt_one
private alias WW := div_le_one
private alias X2 := sub_eq_zero
private alias X3 := mul_eq_zero
private alias X5 := norm_smul
private alias X6 := ENNReal.ofReal_toReal
private alias X8 := ENNReal.ofReal_le_iff_le_toReal
private alias Xe := Finset.mem_image
private alias Xg := Finset.mem_singleton
private alias Xh := Finset.mem_insert
private alias Xk := smul_add
private alias Xl := smul_smul
private alias Xm := smul_sub
private alias Xn := sub_smul
private alias Xo := add_smul
private alias Xp := one_smul
private alias Xq := map_smul
private alias Xr := map_add
private alias Xt := mul_assoc
private alias Xu := mul_comm
private alias Xv := add_assoc
private alias Xz := mul_zero
private alias XA := zero_mul
private alias XB := mul_one
private alias XC := one_mul
private alias XD := add_zero
private alias XE := zero_add
private alias XF := sub_zero
private alias XG := sub_self
private alias XH := abs_of_pos
private alias XL := lt_trans
private alias XM := le_trans
private alias XN := lt_of_lt_of_le
private alias XP := dist_comm
private alias XQ := dist_nonneg
private alias XR := congr_arg
private alias XS := sub_add_cancel
private alias Uq := add_sub_add_left_eq_sub
private alias Us := norm_sub_sq_real
private alias Uu := norm_pos_iff
private alias Uv := norm_nonneg
private alias Uw := norm_eq_zero
private alias Ux := inner_neg_right
private alias Uy := inner_neg_left
private alias Uz := sq_eq_zero_iff
private alias UB := sq_eq_sq₀
private alias UC := sq_nonneg
private alias UD := lt_of_le_of_ne
private alias UF := not_le
private alias UG := not_lt
private alias UM := Finset.sum_eq_zero
private alias UO := Finset.sum_sub_distrib
private alias UT := Set.mem_singleton_iff
private alias UU := Set.mem_union
private alias UY := List.getElem_mem
private abbrev Gd := PolygonalRegion
private abbrev Ge := Dissection
private alias K03 := add_sub_cancel_left
private alias K04 := Classical.propDecidable
private alias K05 := ENNReal.ofReal_sum_of_nonneg
private alias K14 := pow_pos
private alias K16 := one_pow
private alias K24 := le_max_right
private alias K30 := lt_irrefl
private noncomputable def pt (x y : ℝ) : PL := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]
private noncomputable def px (z : PL) : ℝ := z.ofLp 0
private noncomputable def py (z : PL) : ℝ := z.ofLp 1
@[simp] private lemma Z (x y : ℝ) : px (pt x y) = x := rfl
@[simp] private lemma J (x y : ℝ) : py (pt x y) = y := rfl
private lemma Y (z : PL) : pt (px z) (py z) = z := by
 ext i
 fin_cases i <;> rfl
private lemma za {u v : PL} (hx : px u = px v) (hy : py u = py v) : u = v := by
 ext i; fin_cases i
 · exact hx
 · exact hy
@[simp] private lemma zb : px 0 = 0 := rfl
@[simp] private lemma zd : py 0 = 0 := rfl
@[simp] private lemma ze (u v : PL) : px (u + v) = px u + px v := rfl
@[simp] private lemma zf (u v : PL) : py (u + v) = py u + py v := rfl
@[simp] private lemma zg (u v : PL) : px (u - v) = px u - px v := rfl
@[simp] private lemma zh (u v : PL) : py (u - v) = py u - py v := rfl
@[simp] private lemma zi (u : PL) : px (-u) = -px u := rfl
@[simp] private lemma zj (u : PL) : py (-u) = -py u := rfl
@[simp] private lemma zk (c : ℝ) (u : PL) : px (c • u) = c * px u := rfl
@[simp] private lemma zl (c : ℝ) (u : PL) : py (c • u) = c * py u := rfl
private lemma zm : Continuous px := PiLp.continuous_apply 2 _ 0
private lemma zn : Continuous py := PiLp.continuous_apply 2 _ 1
private lemma zo {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
 (hf : Continuous f) (hg : Continuous g) :
 Continuous (fun a => pt (f a) (g a)) :=
 (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by fin_cases i; exacts [hf, hg]
private lemma zp (z : PL) : ‖z‖ ^ 2 = px z ^ 2 + py z ^ 2 := by
 rw [EuclideanSpace.norm_eq, sq_sqrt (MG fun i _ => UC _), Fin.sum_univ_two]
 simp [px, py]
private lemma zq (z : PL) : ‖z‖ = sqrt (px z ^ 2 + py z ^ 2) := by rw [← zp, sqrt_sq (Uv z)]
private lemma zr (u v : PL) : dist u v ^ 2 = (px u - px v) ^ 2 + (py u - py v) ^ 2 := by
 rw [W1, zp, zg, zh]
private lemma zt (z : PL) : |px z| ≤ ‖z‖ := by
 rw [← Real.sqrt_sq_eq_abs, zq]; exact Real.sqrt_le_sqrt (by linarith [UC (py z)])
private lemma zu (z : PL) : |py z| ≤ ‖z‖ := by
 rw [← Real.sqrt_sq_eq_abs, zq]; exact Real.sqrt_le_sqrt (by linarith [UC (px z)])
private lemma zv : LipschitzWith 1 px := LipschitzWith.mk_one fun u v => by
 rw [WD, ← zg, W1]; exact zt (u - v)
private lemma zw : LipschitzWith 1 py := LipschitzWith.mk_one fun u v => by
 rw [WD, ← zh, W1]; exact zu (u - v)
private lemma zx (u v : PL) : @inner ℝ PL _ u v = px u * px v + py u * py v := by
 rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [px, py, Xu]
private noncomputable def zy (u v : PL) : ℝ := px u * py v - py u * px v
private lemma zz {α : Type*} [TopologicalSpace α] {f g : α → PL}
 (hf : Continuous f) (hg : Continuous g) :
 Continuous (fun a => zy (f a) (g a)) :=
 ((zm.comp hf).mul (zn.comp hg)).sub ((zn.comp hf).mul (zm.comp hg))
private lemma zA (u : PL) : zy u u = 0 := by simp only [zy]; ring
private lemma zB (u v : PL) : zy u v = -zy v u := by simp only [zy]; ring
private lemma zC (u v w : PL) : zy u (v + w) = zy u v + zy u w := by simp only [zy, ze, zf]; ring
private lemma zD (u v w : PL) : zy u (v - w) = zy u v - zy u w := by simp only [zy, zg, zh]; ring
private lemma zE (u : PL) (c : ℝ) (v : PL) : zy u (c • v) = c * zy u v := by
 simp only [zy, zk, zl]; ring
private lemma zF (c : ℝ) (u v : PL) : zy (c • u) v = c * zy u v := by simp only [zy, zk, zl]; ring
private lemma zG (u v : PL) : (@inner ℝ PL _ u v) ^ 2 + zy u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
 rw [zx, zy, zp, zp]; ring
private noncomputable def zI (c s ε : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hε : ε ^ 2 = 1) :
 PL ≃ₗᵢ[ℝ] PL where
 toFun z := pt (c * px z - ε * s * py z) (s * px z + ε * c * py z)
 map_add' u v := by apply za <;> simp <;> ring
 map_smul' r u := by apply za <;> simp <;> ring
 invFun w := pt (c * px w + s * py w) (-ε * s * px w + ε * c * py w)
 left_inv z := by
  apply za <;> simp only [Z, J]
  · calc c * (c * px z - ε * s * py z) + s * (s * px z + ε * c * py z)
        = (c ^ 2 + s ^ 2) * px z := by ring
      _ = px z := by rw [hcs, XC]
  · calc -ε * s * (c * px z - ε * s * py z) + ε * c * (s * px z + ε * c * py z)
        = ε ^ 2 * (c ^ 2 + s ^ 2) * py z := by ring
      _ = py z := by rw [hε, hcs]; ring
 right_inv w := by
  apply za <;> simp only [Z, J]
  · calc c * (c * px w + s * py w) - ε * s * (-ε * s * px w + ε * c * py w)
        = (c ^ 2 + ε ^ 2 * s ^ 2) * px w + s * c * (1 - ε ^ 2) * py w := by ring
      _ = px w := by rw [hε]; linear_combination px w * hcs
  · calc s * (c * px w + s * py w) + ε * c * (-ε * s * px w + ε * c * py w)
        = s * c * (1 - ε ^ 2) * px w + (s ^ 2 + ε ^ 2 * c ^ 2) * py w := by ring
      _ = py w := by rw [hε]; linear_combination py w * hcs
 norm_map' z := by
  refine (UB (Uv _) (Uv _)).mp ?_
  rw [zp, zp]; simp only [MX, MY, MZ, Z, J]
  calc (c * px z - ε * s * py z) ^ 2 + (s * px z + ε * c * py z) ^ 2
      = (c ^ 2 + s ^ 2) * px z ^ 2 + ε ^ 2 * (c ^ 2 + s ^ 2) * py z ^ 2 := by ring
    _ = px z ^ 2 + py z ^ 2 := by rw [hε, hcs]; ring
private lemma zJ (c s ε : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hε : ε ^ 2 = 1) (u v : PL) :
 zy (zI c s ε hcs hε u) (zI c s ε hcs hε v) = ε * zy u v := by
 simp only [zI, MW, MX, MY, MZ, zy, Z, J]
 calc (c * px u - ε * s * py u) * (s * px v + ε * c * py v) -
       (s * px u + ε * c * py u) * (c * px v - ε * s * py v)
     = ε * (c ^ 2 + s ^ 2) * (px u * py v - py u * px v) := by ring
   _ = ε * (px u * py v - py u * px v) := by rw [hcs, XB]
private noncomputable def zK (t : PL) (R : PL ≃ₗᵢ[ℝ] PL) : PL ≃ᵢ PL where
 toFun z := t + R z
 invFun w := R.symm (w - t)
 left_inv z := by simp
 right_inv w := by simp
 isometry_toFun := Isometry.of_dist_eq fun u v => by rw [W1, W1, Uq, ← map_sub, R.norm_map]
@[simp] private lemma zL (t : PL) (R : PL ≃ₗᵢ[ℝ] PL) (z : PL) :
 zK t R z = t + R z := rfl
private noncomputable def zM (t : PL) : PL ≃ᵢ PL := zK t (LinearIsometryEquiv.refl ℝ PL)
private noncomputable def zN (p : PL) : PL ≃ᵢ PL :=
 zK p (zI (-1) 0 1 (by norm_num) (by norm_num))
private lemma zO (p z : PL) : zN p z = p - z := by apply za <;> simp [zN, zK, zI] <;> ring
private lemma zP (g : PL ≃ᵢ PL) : ∃ (c s ε : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hε : ε ^ 2 = 1),
 (ε = 1 ∨ ε = -1) ∧ ∀ z : PL, g z = g 0 + zI c s ε hcs hε z := by
 let f : PL → PL := fun z => g z - g 0
 have i : ∀ u v : PL, ‖f u - f v‖ = ‖u - v‖ := fun u v => by
  have h : f u - f v = g u - g v := sub_sub_sub_cancel_right (g u) (g v) (g 0)
  rw [h, ← W1, ← W1, g.dist_eq]
 have e : ∀ u : PL, ‖f u‖ = ‖u‖ := fun u => by simpa [f] using i u 0
 have d : ∀ u v : PL, @inner ℝ PL _ (f u) (f v) = @inner ℝ PL _ u v := by
  intro u v; have h1 := Us (f u) (f v); have h2 := Us u v; rw [i, e, e] at h1; linarith
 let ex : PL := pt 1 0; let ey : PL := pt 0 1; let c : ℝ := px (f ex); let s : ℝ := py (f ex)
 have hcs : c ^ 2 + s ^ 2 = 1 := by
  have h := e ex
  have h2 : ‖f ex‖ ^ 2 = ‖ex‖ ^ 2 := by rw [h]
  rw [zp, zp] at h2; simpa [c, s, ex] using h2
 have b : px (f ey) ^ 2 + py (f ey) ^ 2 = 1 := by
  have h := e ey
  have h2 : ‖f ey‖ ^ 2 = ‖ey‖ ^ 2 := by rw [h]
  rw [zp, zp] at h2; simpa [ey] using h2
 have o : c * px (f ey) + s * py (f ey) = 0 := by
  have h := d ex ey; rw [zx, zx] at h; simpa [c, s, ex, ey] using h
 let ε : ℝ := c * py (f ey) - s * px (f ey)
 have hε : ε ^ 2 = 1 := by
  calc ε ^ 2 = (c ^ 2 + s ^ 2) * (px (f ey) ^ 2 + py (f ey) ^ 2) -
        (c * px (f ey) + s * py (f ey)) ^ 2 := by simp only [ε]; ring
    _ = 1 := by rw [hcs, b, o]; ring
 have hε_cases : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
 have j : px (f ey) = -ε * s := by
  calc px (f ey) = (c ^ 2 + s ^ 2) * px (f ey) := by rw [hcs, XC]
    _ = c * (c * px (f ey) + s * py (f ey)) - s * ε := by simp only [ε]; ring
    _ = -ε * s := by rw [o]; ring
 have l : py (f ey) = ε * c := by
  calc py (f ey) = (c ^ 2 + s ^ 2) * py (f ey) := by rw [hcs, XC]
    _ = s * (c * px (f ey) + s * py (f ey)) + c * ε := by simp only [ε]; ring
    _ = ε * c := by rw [o]; ring
 refine ⟨c, s, ε, hcs, hε, hε_cases, fun z => ?_⟩
 have aa : f z = px z • f ex + py z • f ey := by
  have hz : z = px z • ex + py z • ey := by apply za <;> simp [ex, ey]
  let w : PL := f z - (px z • f ex + py z • f ey)
  suffices hw : ‖w‖ ^ 2 = 0 by
   have ab : w = 0 := Uw.mp (Uz.mp hw); exact X2.mp ab
  rw [← Wn]
  simp only [w, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
   real_inner_smul_left, Wm, d]
  have ah : @inner ℝ PL _ z ex = px z := by rw [zx]; simp [ex]
  have aj : @inner ℝ PL _ z ey = py z := by rw [zx]; simp [ey]
  have ad : @inner ℝ PL _ ex ex = 1 := by rw [zx]; simp [ex]
  have ag : @inner ℝ PL _ ey ey = 1 := by rw [zx]; simp [ey]
  have ae : @inner ℝ PL _ ex ey = 0 := by rw [zx]; simp [ex, ey]
  have af : @inner ℝ PL _ ey ex = 0 := by rw [zx]; simp [ex, ey]
  have ak : @inner ℝ PL _ z z = px z ^ 2 + py z ^ 2 := by rw [zx]; ring
  have p : @inner ℝ PL _ ex z = px z := by rw [Wk, ah]
  have q : @inner ℝ PL _ ey z = py z := by rw [Wk, aj]
  rw [ak, ah, aj, p, q, ad, ag, ae, af]; ring
 have r : f z = zI c s ε hcs hε z := by
  rw [aa]
  apply za
  · simp only [ze, zk, zI, MW, MX, MY, MZ, Z, j]
    change px z * c + py z * (-ε * s) = c * px z - ε * s * py z; ring
  · simp only [zf, zl, zI, MW, MX, MY, MZ, J, l]
    change px z * s + py z * (ε * c) = s * px z + ε * c * py z; ring
 exact eq_add_of_sub_eq' r
private structure zQ where
 sh : PL
 sc : ℝ
 scale_pos : 0 < sc
 ot : PL ≃ₗᵢ[ℝ] PL
private noncomputable def zQ.ap (Φ : zQ) (z : PL) : PL := Φ.sh + Φ.sc • Φ.ot z
private noncomputable def zQ.inv (Φ : zQ) (w : PL) : PL := Φ.ot.symm (Φ.sc⁻¹ • (w - Φ.sh))
private lemma zQ.left_inv (Φ : zQ) (z : PL) : Φ.inv (Φ.ap z) = z := by
 simp [zQ.ap, zQ.inv, inv_smul_smul₀ Φ.scale_pos.ne']
private lemma zQ.right_inv (Φ : zQ) (w : PL) : Φ.ap (Φ.inv w) = w := by
 simp [zQ.ap, zQ.inv, smul_inv_smul₀ Φ.scale_pos.ne']
private noncomputable def zQ.toHomeomorph (Φ : zQ) : PL ≃ₜ PL where
 toFun := Φ.ap
 invFun := Φ.inv
 left_inv := Φ.left_inv; right_inv := Φ.right_inv
 continuous_toFun := W2.add (Φ.ot.continuous.const_smul Φ.sc)
 continuous_invFun := Φ.ot.symm.continuous.comp ((WH.sub W2).const_smul Φ.sc⁻¹)
private lemma zQ.zR (Φ : zQ) (u v : PL) : dist (Φ.ap u) (Φ.ap v) = Φ.sc * dist u v := by
 rw [W1, W1, zQ.ap, zQ.ap, Uq, ← Xm, X5, Mb Φ.scale_pos.le, ← map_sub, Φ.ot.norm_map]
private lemma zQ.zS (Φ : zQ) (a b : ℝ) (c : a + b = 1) (u v : PL) :
 Φ.ap (a • u + b • v) = a • Φ.ap u + b • Φ.ap v := by
 simp only [zQ.ap, Xr, Xq, Xk, smul_comm Φ.sc]
 conv_lhs => rw [← Xp ℝ Φ.sh, ← c, Xo]
 abel
private lemma zQ.iS (Φ : zQ) (u v : PL) :
 Φ.ap '' segment ℝ u v = segment ℝ (Φ.ap u) (Φ.ap v) := by
 ext w; simp only [segment_eq_image, mem_image]; constructor
 · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (Φ.zS (1 - t) t (XS 1 t) u v).symm⟩
 · rintro ⟨t, ht, rfl⟩; exact ⟨(1 - t) • u + t • v, ⟨t, ht, rfl⟩, Φ.zS (1 - t) t (XS 1 t) u v⟩
private lemma zQ.iO (Φ : zQ) (u v : PL) :
 Φ.ap '' openSegment ℝ u v = openSegment ℝ (Φ.ap u) (Φ.ap v) := by
 ext w; simp only [openSegment_eq_image, mem_image]; constructor
 · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (Φ.zS (1 - t) t (XS 1 t) u v).symm⟩
 · rintro ⟨t, ht, rfl⟩; exact ⟨(1 - t) • u + t • v, ⟨t, ht, rfl⟩, Φ.zS (1 - t) t (XS 1 t) u v⟩
private noncomputable def zQ.comp (Φ Ψ : zQ) : zQ where
 sh := Φ.sh + Φ.sc • Φ.ot Ψ.sh
 sc := Φ.sc * Ψ.sc
 scale_pos := Wc Φ.scale_pos Ψ.scale_pos
 ot := Ψ.ot.trans Φ.ot
private lemma zQ.zT (Φ Ψ : zQ) (z : PL) : (Φ.comp Ψ).ap z = Φ.ap (Ψ.ap z) := by
 simp only [zQ.comp, zQ.ap, Lt0, Xr, Xq, Xk, mul_smul, Xv]
private noncomputable def zQ.zU (Φ : zQ) : ℕ → zQ
 | 0 => ⟨0, 1, one_pos, LinearIsometryEquiv.refl ℝ PL⟩
 | m + 1 => (Φ.zU m).comp Φ
private lemma zQ.zV (Φ : zQ) (m : ℕ) : (Φ.zU m).sc = Φ.sc ^ m := by
 induction m with
 | zero => simp [zQ.zU]
 | succ m ih => simp [zQ.zU, zQ.comp, ih, pow_succ]
private lemma zQ.zW (Φ : zQ) (z : PL) : (Φ.zU 0).ap z = z := by simp [zQ.zU, zQ.ap]
private lemma zQ.zX (Φ : zQ) (m : ℕ) (z : PL) : (Φ.zU (m + 1)).ap z = (Φ.zU m).ap (Φ.ap z) :=
 zQ.zT (Φ.zU m) Φ z
private lemma zQ.iter_succ_apply' (Φ : zQ) (m : ℕ) (z : PL) :
 (Φ.zU (m + 1)).ap z = Φ.ap ((Φ.zU m).ap z) := by
 induction m generalizing z with
 | zero => simp [zW, zX]
 | succ m ih => rw [zX, ih, ← zX]
private noncomputable def zY (Φ Ψ : zQ) (b : Φ.sc = Ψ.sc) (g : PL ≃ᵢ PL) : PL ≃ᵢ PL where
 toFun z := Ψ.ap (g (Φ.inv z))
 invFun w := Φ.ap (g.symm (Ψ.inv w))
 left_inv z := by simp [Ψ.left_inv, Φ.right_inv]
 right_inv w := by simp [Φ.left_inv, Ψ.right_inv]
 isometry_toFun := Isometry.of_dist_eq fun u v => by
  rw [Ψ.zR, g.dist_eq]; have h1 := Φ.zR (Φ.inv u) (Φ.inv v)
  rw [Φ.right_inv, Φ.right_inv, b] at h1; exact h1.symm
private lemma zZ (Φ Ψ : zQ) (b : Φ.sc = Ψ.sc) (g : PL ≃ᵢ PL) (z : PL) :
 zY Φ Ψ b g (Φ.ap z) = Ψ.ap (g z) := by
 simp [zY, Φ.left_inv]
private lemma z1 (Φ Ψ : zQ) (b : Φ.sc = Ψ.sc) (g : PL ≃ᵢ PL) (S : Set PL) :
 zY Φ Ψ b g '' (Φ.ap '' S) = Ψ.ap '' (g '' S) := by
 ext w; simp only [mem_image]; constructor
 · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨g z, ⟨z, hz, rfl⟩, (zZ Φ Ψ b g z).symm⟩
 · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨Φ.ap z, ⟨z, hz, rfl⟩, zZ Φ Ψ b g z⟩
private lemma z2 (Φ : zQ) (S : Set PL) : H1 (Φ.ap '' S) = ofReal Φ.sc * H1 S := by
 open scoped Pointwise in
 have heq : Φ.ap '' S =
  IsometryEquiv.vaddConst Φ.sh '' (Φ.sc • (Φ.ot.toIsometryEquiv '' S)) := by
  ext w
  simp only [zQ.ap, mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add,
   Set.mem_smul_set, LinearIsometryEquiv.coe_toIsometryEquiv]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by rw [← h, add_comm]⟩,
   fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩ => ⟨x, hx, by rw [← h, add_comm]⟩⟩
 open scoped Pointwise in
 rw [heq, MV, Measure.hausdorffMeasure_smul₀ zero_le_one Φ.scale_pos.ne',
  MV, NNReal.rpow_one, ENNReal.smul_def, smul_eq_mul]
 congr 1; rw [← ofReal_coe_nnreal, coe_nnnorm, Mb Φ.scale_pos.le]
private lemma z3 (Φ : zQ) {S : Set PL} (hS : Gd S) : Gd (Φ.ap '' S) := by
 let h := Φ.toHomeomorph; have c : Φ.ap '' S = (h : PL → PL) '' S := rfl
 rcases hS with ⟨b, d, e, k, u, v, g⟩
 refine ⟨b.image h.continuous, ?_, ?_, k, fun i => Φ.ap (u i), fun i => Φ.ap (v i), ?_⟩
 · rw [c, ← h.image_interior]; exact d.image h
 · rw [c, ← h.image_interior, ← h.image_closure, e]
 · rw [c, ← h.image_frontier, g, MR]
   exact Set.iUnion_congr fun i => Φ.iS (u i) (v i)
private lemma z4 (g : PL ≃ᵢ PL) {S : Set PL} (hS : Gd S) : Gd (g '' S) := by
 rcases zP g with ⟨c, s, ε, hcs, hε, _, b⟩
 let Φ : zQ := ⟨g 0, 1, one_pos, zI c s ε hcs hε⟩
 have heq : g '' S = Φ.ap '' S := by
  refine Set.image_congr fun z _ => ?_
  simp only [Φ, zQ.ap, Xp]; exact b z
 rw [heq]; exact z3 Φ hS
private noncomputable def z5 {k : ℕ} (i : Fin (k + 3)) : Fin (k + 3) :=
 ⟨(i.val + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩
private noncomputable def z6 {k : ℕ} (i : Fin (k + 3)) : Fin (k + 3) :=
 ⟨(i.val + (k + 2)) % (k + 3), Nat.mod_lt _ (by omega)⟩
private lemma z7 {k : ℕ} (i : Fin (k + 3)) :
 (z5 i).val = if i.val = k + 2 then 0 else i.val + 1 := by
 simp only [z5]; split_ifs with h
 · rw [h, show k + 2 + 1 = k + 3 by omega, Nat.mod_self]
 · exact Nat.mod_eq_of_lt (by omega)
private lemma z8 {k : ℕ} (i : Fin (k + 3)) :
 (z6 i).val = if i.val = 0 then k + 2 else i.val - 1 := by
 simp only [z6]; split_ifs with h
 · rw [h, XE, Nat.mod_eq_of_lt (by omega)]
 · have hlt : i.val - 1 < k + 3 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
   have heq : i.val + (k + 2) = (i.val - 1) + (k + 3) := by
    rcases Nat.exists_eq_succ_of_ne_zero h with ⟨m, hm⟩; rw [hm]; omega
   rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
private lemma z9 {k : ℕ} (i : Fin (k + 3)) : z5 (z6 i) = i := by
 ext; rw [z7, z8]; have := i.isLt; split_ifs <;> omega
private lemma Za {k : ℕ} (i : Fin (k + 3)) : z6 (z5 i) = i := by
 ext; rw [z8, z7]; by_cases h1 : i.val = k + 2 <;> simp [h1]
private lemma Zb {k : ℕ} (i : Fin (k + 3)) : z5 i ≠ i := by
 intro h; have hv := XR Fin.val h; rw [z7] at hv
 have := i.isLt; split_ifs at hv <;> omega
private lemma Zc {k : ℕ} (i : Fin (k + 3)) : z5 (z5 i) ≠ i := by
 intro h; have hv := XR Fin.val h; rw [z7, z7] at hv
 have := i.isLt; split_ifs at hv <;> omega
private def Zd {k : ℕ} (v : Fin (k + 3) → PL) : Set PL :=
 {z : PL | ∀ i : Fin (k + 3), 0 ≤ zy (v (z5 i) - v i) (z - v i)}
private def Ze {k : ℕ} (v : Fin (k + 3) → PL) : Prop := ∀ i j : Fin (k + 3), j ≠ i → j ≠ z5 i →
 0 < zy (v (z5 i) - v i) (v j - v i)
private lemma Ze.Zf {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v)
 (i : Fin (k + 3)) : v (z5 i) ≠ v i := by
 intro heq; have b := hv i (z5 (z5 i)) (Zc i) (Zb (z5 i)); rw [heq, XG] at b; simp [zy] at b
private lemma Ze.vM2 {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v)
 (j : Fin (k + 3)) : v j ∈ Zd v := by
 intro i
 by_cases h1 : j = i
 · subst h1; simp [zy]
 · by_cases h2 : j = z5 i
   · subst h2; rw [zA]
   · exact (hv i j h1 h2).le
private lemma Zg {k : ℕ} (v : Fin (k + 3) → PL) : Convex ℝ (Zd v) := by
 intro x hx y hy a b ha hb c i
 have hS0 : a • x + b • y - v i = a • (x - v i) + b • (y - v i) := by
  calc a • x + b • y - v i = a • x + b • y - (a + b) • v i := by rw [c, Xp]
    _ = a • (x - v i) + b • (y - v i) := by rw [Xo, Xm, Xm]; abel
 rw [hS0, zC, zE, zE]; exact add_nonneg (W9 ha (hx i)) (W9 hb (hy i))
private lemma Zh {k : ℕ} (v : Fin (k + 3) → PL) : IsClosed (Zd v) := by
 have heq : Zd v = ⋂ i : Fin (k + 3), {z | 0 ≤ zy (v (z5 i) - v i) (z - v i)} := by ext z; simp [Zd]
 rw [heq]
 exact isClosed_iInter fun i => isClosed_le W2 (zz W2 (WH.sub W2))
private noncomputable def Zi {k : ℕ} (v : Fin (k + 3) → PL) : PL :=
 ((k + 3 : ℝ)⁻¹) • ∑ j : Fin (k + 3), v j
private lemma Ze.Zj {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v)
 (i : Fin (k + 3)) : 0 < zy (v (z5 i) - v i) (Zi v - v i) := by
 have b : (0 : ℝ) < (k + 3 : ℝ) := by positivity
 have hS0 : Zi v - v i = ((k + 3 : ℝ)⁻¹) • ∑ j : Fin (k + 3), (v j - v i) := by
  simp only [Zi, UO, sum_const, Finset.card_univ, Fintype.card_fin, Xm]
  rw [show (k + 3) • v i = (k + 3 : ℝ) • v i by
   rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl, inv_smul_smul₀ b.ne']
 rw [hS0, zE]; refine Wc (inv_pos.mpr b) ?_
 have hU0 : zy (v (z5 i) - v i) (∑ j : Fin (k + 3), (v j - v i)) =
  ∑ j : Fin (k + 3), zy (v (z5 i) - v i) (v j - v i) := by
  induction (univ : Finset (Fin (k + 3))) using Finset.induction_on with
  | empty => simp [zy]
  | @insert a s ha ih => rw [Finset.sum_insert ha, zC, ih, Finset.sum_insert ha]
 rw [hU0]
 exact Finset.sum_pos' (fun j _ => hv.vM2 j i) ⟨z5 (z5 i), My _, hv i _ (Zc i) (Zb (z5 i))⟩
private lemma Ze.iE {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) : interior (Zd v) =
 {z : PL | ∀ i : Fin (k + 3), 0 < zy (v (z5 i) - v i) (z - v i)} := by
 let U : Set PL := {z : PL | ∀ i : Fin (k + 3), 0 < zy (v (z5 i) - v i) (z - v i)}
 have b : IsOpen U := by
  have heq : U = ⋂ i : Fin (k + 3), {z | 0 < zy (v (z5 i) - v i) (z - v i)} := by ext z; simp [U]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt W2 (zz W2 (WH.sub W2))
 refine Set.Subset.antisymm ?_ (interior_maximal (fun z hz i => (hz i).le) b)
 intro z hz i
 rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨ε, hε, j⟩
 let e : PL := v (z5 i) - v i; have he : e ≠ 0 := WL.mpr (hv.Zf i)
 have c : 0 < ‖e‖ := Uu.mpr he; let n : PL := pt (py e) (-px e)
 have d : ‖n‖ = ‖e‖ := by rw [zq, zq]; simp only [n, Z, J]; congr 1; ring
 let w : PL := z + ((ε / (2 * ‖e‖)) • n)
 have g : w ∈ Zd v := by
  apply j
  rw [Wq, W1]; simp only [w, K03, X5, d]; rw [Mb (Wa hε.le (by positivity))]
  have : ε / (2 * ‖e‖) * ‖e‖ = ε / 2 := by have := c.ne'; field_simp
  linarith
 have p : 0 ≤ zy e (w - v i) := g i
 have hS0 : w - v i = (z - v i) + (ε / (2 * ‖e‖)) • n := by simp [w, add_sub_right_comm]
 have o : zy e n = -‖e‖ ^ 2 := by rw [zy, zp]; simp only [n, Z, J]; ring
 rw [hS0, zC, zE, o] at p
 have l : 0 < (ε / (2 * ‖e‖)) * ‖e‖ ^ 2 := by positivity
 linarith
private lemma Ze.Zk {k : ℕ} {v : Fin (k + 3) → PL}
 (hv : Ze v) : closure (interior (Zd v)) = Zd v := by
 refine Set.Subset.antisymm (Cm0 Mg (Zh v)) fun z hz => ?_
 rw [Ws]; intro ε hε; let c := Zi v; let t : ℝ := min (1 / 2) (ε / (2 * (‖c - z‖ + 1)))
 have b : 0 < t := lt_min (by norm_num) (Wd hε (by positivity))
 have d : t < 1 := Ma (min_le_left _ _) (by norm_num)
 refine ⟨(1 - t) • z + t • c, ?_, ?_⟩
 · rw [hv.iE]; intro i
   have hS0 : (1 - t) • z + t • c - v i = (1 - t) • (z - v i) + t • (c - v i) := by
    simp only [Xn, Xp, Xm]; abel
   rw [hS0, zC, zE, zE]
   exact add_pos_of_nonneg_of_pos (W9 (by linarith) (hz i)) (Wc b (hv.Zj i))
 · rw [W1]
   have hS0 : z - ((1 - t) • z + t • c) = -(t • (c - z)) := by rw [Xm, Xn, Xp]; abel
   rw [hS0, norm_neg, X5, Mb b.le]; have hle : t ≤ ε / (2 * (‖c - z‖ + 1)) := min_le_right _ _
   have h1 : t * ‖c - z‖ ≤ (ε / (2 * (‖c - z‖ + 1))) * (‖c - z‖ + 1) :=
    mul_le_mul hle (by linarith) (Uv _) (by positivity)
   have e : ‖c - z‖ + 1 ≠ 0 := by positivity
   have h2 : (ε / (2 * (‖c - z‖ + 1))) * (‖c - z‖ + 1) = ε / 2 := by field_simp
   linarith
private lemma Ze.fE {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) :
 frontier (Zd v) = ⋃ i : Fin (k + 3), segment ℝ (v i) (v (z5 i)) := by
 rw [frontier, (Zh v).closure_eq, hv.iE]; ext z
 simp only [Set.mem_sdiff, Set.mem_ofPred_eq, M2]; constructor
 · rintro ⟨hz, hN1⟩
   have aa : ∃ i : Fin (k + 3), zy (v (z5 i) - v i) (z - v i) = 0 := by
    by_contra h
    exact hN1 fun i => UD (hz i) fun heq => h ⟨i, heq.symm⟩
   rcases aa with ⟨i, ab⟩
   refine ⟨i, ?_⟩
   let e := v (z5 i) - v i; have he : 0 < ‖e‖ ^ 2 := WP (Uu.mpr (WL.mpr (hv.Zf i)))
   let t : ℝ := @inner ℝ PL _ e (z - v i) / ‖e‖ ^ 2
   have ad : z - v i = t • e := by
    apply za
    · simp only [t, zk]; rw [zx, zp]
      have w : px e * py (z - v i) = py e * px (z - v i) := X2.mp ab
      have p : px e ^ 2 + py e ^ 2 ≠ 0 := by rw [← zp]; exact he.ne'
      rw [div_mul_eq_mul_div, eq_div_iff p]
      simp only [zg, zh] at w ⊢; linear_combination -py e * w
    · simp only [t, zl]; rw [zx, zp]
      have w : px e * py (z - v i) = py e * px (z - v i) := X2.mp ab
      have p : px e ^ 2 + py e ^ 2 ≠ 0 := by rw [← zp]; exact he.ne'
      rw [div_mul_eq_mul_div, eq_div_iff p]
      simp only [zg, zh] at w ⊢; linear_combination px e * w
   have ht0 : 0 ≤ t := by
    let ip := z6 i; have b : z5 ip = i := z9 i
    have c : z5 i ≠ ip := fun h => Zc ip (by rw [b, h])
    have d : z5 i ≠ z5 ip := b.symm ▸ Zb i
    have q : 0 < zy (v i - v ip) e := by
     have h := hv ip (z5 i) c d; rw [b, show v (z5 i) - v ip = (v i - v ip) + e by simp [e]] at h
     rwa [zC, zA, XE] at h
    have ae : 0 ≤ zy (v i - v ip) (z - v ip) := by simpa [b] using hz ip
    have l : z - v ip = (v i - v ip) + t • e := by rw [← ad]; abel
    rw [l, zC, zA, XE, zE] at ae; exact nonneg_of_mul_nonneg_left ae q
   have ht1 : t ≤ 1 := by
    let af := z5 i; have g : i ≠ af := (Zb i).symm; have j : i ≠ z5 af := (Zc i).symm
    have q : 0 < zy (v (z5 af) - v af) (-e) := by
     have h := hv af i g j; simpa [e, af, neg_sub] using h
    have ae : 0 ≤ zy (v (z5 af) - v af) (z - v af) := hz af
    have l : z - v af = (1 - t) • (-e) := by
     have h1 : z = v i + t • e := eq_add_of_sub_eq' ad
     rw [h1]; simp only [e, af, Xn, Xp, Xm, neg_sub]; abel
    rw [l, zE] at ae; have u : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left ae q; linarith
   rw [segment_eq_image]; refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
   have o : z = v i + t • (v (z5 i) - v i) := eq_add_of_sub_eq' ad
   dsimp only; rw [o, Xm, Xn, Xp]; abel
 · rintro ⟨i, r⟩; rw [segment_eq_image] at r
   rcases r with ⟨t, ⟨ht0, ht1⟩, rfl⟩
   refine ⟨Zg v (hv.vM2 i) (hv.vM2 (z5 i)) (by linarith) ht0 (XS 1 t), fun hA1 => ?_⟩
   have hS0 : (1 - t) • v i + t • v (z5 i) - v i = t • (v (z5 i) - v i) := by rw [Xn, Xp, Xm]; abel
   have hi := hA1 i; rw [hS0, zE, zA, Xz] at hi; exact K30 0 hi
private noncomputable def Zl {k : ℕ} (v : Fin (k + 3) → PL) (w : PL) : ℝ :=
 univ.sup' univ_nonempty fun i : Fin (k + 3) =>
  (-zy (v (z5 i) - v i) w) / zy (v (z5 i) - v i) (Zi v - v i)
private lemma Zm {k : ℕ} (v : Fin (k + 3) → PL) : Continuous (Zl v) :=
 Continuous.finset_sup'_apply univ_nonempty fun _ _ => ((zz W2 WH).neg).div_const _
private lemma Ze.Zn {k : ℕ} {v : Fin (k + 3) → PL} (_hv : Ze v) {t : ℝ} (ht : 0 ≤ t) (w : PL) :
 Zl v (t • w) = t * Zl v w := by
 rcases W3 ht with rfl | b
 · simp [Zl, zy]
 · apply le_antisymm
   · refine Finset.sup'_le univ_nonempty _ fun i _ => ?_
     rw [zE, neg_mul_eq_mul_neg, mul_div_assoc]
     exact WQ (Finset.le_sup' (f := fun j => (-zy (v (z5 j) - v j) w) /
      zy (v (z5 j) - v j) (Zi v - v j)) (My i)) ht
   · rw [← le_div_iff₀' b]
     refine Finset.sup'_le univ_nonempty _ fun i _ => ?_
     rw [le_div_iff₀' b, ← mul_div_assoc, ← neg_mul_eq_mul_neg, ← zE]
     exact Finset.le_sup' (f := fun j => (-zy (v (z5 j) - v j) (t • w)) /
      zy (v (z5 j) - v j) (Zi v - v j)) (My i)
private lemma Ze.Zo {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) (z : PL) :
 z ∈ Zd v ↔ Zl v (z - Zi v) ≤ 1 := by
 simp only [Zl, Finset.sup'_le_iff, My, forall_true_left, Zd, Set.mem_ofPred_eq]
 refine forall_congr' fun i => ?_
 have hc : 0 < zy (v (z5 i) - v i) (Zi v - v i) := hv.Zj i; rw [WW hc]
 have b : zy (v (z5 i) - v i) (z - v i) = zy (v (z5 i) - v i) (z - Zi v) +
  zy (v (z5 i) - v i) (Zi v - v i) := by
  rw [← zC, sub_add_sub_cancel]
 constructor <;> intro h <;> linarith
private lemma Ze.isBounded {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) :
 Bornology.IsBounded (Zd v) := by
 have c : ∀ u ∈ sphere (0 : PL) 1, 0 < Zl v u := by
  intro u hu; rw [Metric.mem_sphere, dist_zero_right] at hu
  by_contra hle
  have hA1 : ∀ i : Fin (k + 3), 0 ≤ zy (v (z5 i) - v i) u := by
   intro i
   have hi : (-zy (v (z5 i) - v i) u) / zy (v (z5 i) - v i) (Zi v - v i) ≤ 0 :=
    XM (Finset.le_sup' (f := fun j => (-zy (v (z5 j) - v j) u) /
     zy (v (z5 j) - v j) (Zi v - v j)) (My i))
     (UG.mp hle)
   have hc := hv.Zj i
   have af : -zy (v (z5 i) - v i) u ≤ 0 := by
    have := WR hi hc.le; rwa [W8 _ hc.ne', XA] at this
   linarith
  have p : ∑ i : Fin (k + 3), zy (v (z5 i) - v i) u = 0 := by
   have ab : ∀ i : Fin (k + 3), zy (v (z5 i) - v i) u = zy (v (z5 i)) u - zy (v i) u := by
    intro i; simp only [zy, zg, zh]; ring
   simp_rw [ab, UO]
   have g : Function.Bijective (z5 (k := k)) := ⟨fun a b h => by simpa [Za] using XR z6 h,
    fun b => ⟨z6 b, z9 b⟩⟩
   have w : ∑ i : Fin (k + 3), zy (v (z5 i)) u = ∑ i : Fin (k + 3), zy (v i) u :=
    Fintype.sum_bijective z5 g _ _ fun _ => rfl
   rw [w, XG]
  have l : ∀ i : Fin (k + 3), zy (v (z5 i) - v i) u = 0 := fun i =>
   (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hA1 j).mp p i (My i)
  have h0 := l 0; have h1 := l (z5 0); let e0 := v (z5 0) - v 0
  let e1 := v (z5 (z5 0)) - v (z5 0)
  have o : 0 < zy e0 e1 := by
   have h := hv 0 (z5 (z5 0)) (Zc 0) (Zb _)
   have hS0 : v (z5 (z5 0)) - v 0 = e0 + e1 := by simp [e0, e1]
   rw [hS0, zC, zA, XE] at h; exact h
  have q : px u ^ 2 + py u ^ 2 = 1 := by rw [← zp, hu, K16]
  have r : zy e0 e1 * (px u ^ 2 + py u ^ 2) = 0 := by
   have ha : px e0 * py u - py e0 * px u = 0 := h0
   have hb : px e1 * py u - py e1 * px u = 0 := h1
   calc zy e0 e1 * (px u ^ 2 + py u ^ 2)
       = (px e1 * px u + py e1 * py u) * (px e0 * py u - py e0 * px u) -
         (px e0 * px u + py e0 * py u) * (px e1 * py u - py e1 * px u) := by
         dsimp only [zy]; ring
     _ = 0 := by rw [ha, hb]; ring
  rw [q, XB] at r; linarith
 have d : IsCompact (sphere (0 : PL) 1) := isCompact_sphere 0 1
 have e : (sphere (0 : PL) 1).Nonempty := ⟨pt 1 0, by simp [zq]⟩
 rcases d.exists_isMinOn e (Zm v).continuousOn with
  ⟨u0, ah, ad⟩
 have hm : 0 < Zl v u0 := c u0 ah
 refine Metric.isBounded_iff_subset_closedBall (Zi v) |>.mpr ⟨(Zl v u0)⁻¹, ?_⟩
 intro z hz; rw [mem_closedBall, W1]
 by_cases aj : z = Zi v
 · rw [aj, XG, norm_zero]; exact WN.mpr hm.le
 · have hn : 0 < ‖z - Zi v‖ := Uu.mpr (WL.mpr aj); let u := ‖z - Zi v‖⁻¹ • (z - Zi v)
   have hu : u ∈ sphere (0 : PL) 1 := by simp [u, X5, W5 hn.ne']
   have ag : Zl v u0 ≤ Zl v u := ad hu; rw [hv.Zn (WN.mpr hn.le)] at ag
   have aa : Zl v (z - Zi v) ≤ 1 := (hv.Zo z).mp hz
   have ae : ‖z - Zi v‖ * Zl v u0 ≤ 1 := by
    have := WQ ag hn.le; rw [W6 hn.ne'] at this; exact this.trans aa
   exact (le_div_iff₀ hm).mpr ae |>.trans_eq (one_div _)
private lemma Ze.polygonalRegion {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) : Gd (Zd v) :=
 ⟨Metric.isCompact_of_isClosed_isBounded (Zh v) hv.isBounded,
  ⟨Zi v, hv.iE.symm ▸ fun i => hv.Zj i⟩,
  hv.Zk,
  k + 3, v, fun i => v (z5 i), hv.fE⟩
private lemma Ze.Zp {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) :
 ∃ m : ℝ, 0 < m ∧ ∀ w : PL, m * ‖w‖ ≤ Zl v w := by
 rcases Metric.isBounded_iff_subset_closedBall (Zi v) |>.mp hv.isBounded with ⟨R, hR⟩
 let R1 : ℝ := max R 1; have i : 0 < R1 := XN one_pos (K24 R 1)
 refine ⟨(2 * R1)⁻¹, by positivity, fun w => ?_⟩
 by_cases hw : w = 0
 · subst hw; simp [Zl, zy]
 · have j : 0 < ‖w‖ := Uu.mpr hw
   by_contra hlt
   have e : Zl v w < (2 * R1)⁻¹ * ‖w‖ := UF.mp hlt; let z : PL := Zi v + ((2 * R1) / ‖w‖) • w
   have c : z ∈ Zd v := by
    rw [hv.Zo]; simp only [z, K03]; rw [hv.Zn (by positivity)]
    have h1 : (2 * R1 / ‖w‖) * Zl v w ≤ (2 * R1 / ‖w‖) * ((2 * R1)⁻¹ * ‖w‖) :=
     WQ e.le (by positivity)
    have h2 : (2 * R1 / ‖w‖) * ((2 * R1)⁻¹ * ‖w‖) = 1 := by
     have g : 2 * R1 ≠ 0 := by positivity
     have h : ‖w‖ ≠ 0 := j.ne'; field_simp
    linarith
   have b : dist z (Zi v) ≤ R := hR c
   have d : dist z (Zi v) = 2 * R1 := by
    simp only [z, W1, K03, X5]; rw [Mb (Wa (by positivity) j.le), W8 _ j.ne']
   have : R ≤ R1 := le_max_left R 1; linarith
private lemma Ze.polygon {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) : Polygon (Zd v) := by
 refine ⟨hv.polygonalRegion, ?_⟩
 rcases hv.Zp with ⟨m, hm, p⟩
 let c := Zi v; let g := Zl v
 have o : ∀ {w : PL}, w ≠ 0 → 0 < g w := fun hw => XN (Wc hm (Uu.mpr hw)) (p _)
 have d : ∀ w : PL, 0 ≤ g w := fun w => XM (W9 hm.le (Uv w)) (p w)
 let ao : PL → PL := fun z => if z = c then 0 else (g (z - c) / ‖z - c‖) • (z - c)
 let r : PL → PL := fun u => if u = 0 then c else c + (‖u‖ / g u) • u
 have l : ∀ z ∈ Zd v, ao z ∈ closedBall (0 : PL) 1 := by
  intro z hz; rw [mem_closedBall, dist_zero_right]
  by_cases an : z = c
  · simp [ao, an]
  · have hn : 0 < ‖z - c‖ := Uu.mpr (WL.mpr an)
    simp only [ao, if_neg an, X5, Mb (Wa (d _) hn.le), W8 _ hn.ne']; exact (hv.Zo z).mp hz
 have i : ∀ u ∈ closedBall (0 : PL) 1, r u ∈ Zd v := by
  intro u hu; rw [mem_closedBall, dist_zero_right] at hu; rw [hv.Zo]
  by_cases aj : u = 0
  · simp [r, aj, c, Zl, zy]
  · have ad : 0 < g u := o aj; simp only [r, if_neg aj, c, K03]
    change Zl v ((‖u‖ / g u) • u) ≤ 1; rw [hv.Zn (Wa (Uv u) ad.le)]; change (‖u‖ / g u) * g u ≤ 1
    rwa [W8 _ ad.ne']
 have j : Continuous ao := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases an : z = c
  · subst an; rw [continuousAt_iff]; intro ε hε
    have aa : ContinuousAt (fun z => g (z - c)) c :=
     (Zm v).continuousAt.comp (WH.sub W2).continuousAt
    have q : g (c - c) = 0 := by simp [g, Zl, zy]
    rcases continuousAt_iff.mp aa ε hε with ⟨δ, hδ, hδ_lt⟩
    refine ⟨δ, hδ, fun w hw => ?_⟩
    simp only [ao, if_pos rfl, dist_zero_right]
    by_cases al : w = c
    · simp [al, hε]
    · have hn : 0 < ‖w - c‖ := Uu.mpr (WL.mpr al)
      simp only [if_neg al, X5, Mb (Wa (d _) hn.le), W8 _ hn.ne']; have h1 := hδ_lt hw
      rw [q, WD, XF, abs_of_nonneg (d _)] at h1; exact h1
  · have b : ContinuousAt (fun w => (g (w - c) / ‖w - c‖) • (w - c)) z := by
     have hS0 : ContinuousAt (fun w => w - c) z := (WH.sub W2).continuousAt
     exact (((Zm v).continuousAt.comp hS0).div hS0.norm
      (norm_ne_zero_iff.mpr (WL.mpr an))).smul hS0
    refine b.congr ?_
    filter_upwards [isOpen_ne.mem_nhds an] with w al
    simp [ao, al]
 have e : Continuous r := by
  rw [continuous_iff_continuousAt]; intro u
  by_cases aj : u = 0
  · subst aj; rw [continuousAt_iff]; intro ε hε
    refine ⟨m * ε, Wc hm hε, fun w hw => ?_⟩
    rw [dist_zero_right] at hw; simp only [r, if_pos rfl]
    by_cases ak : w = 0
    · simp [ak, hε]
    · have ae : 0 < g w := o ak; simp only [if_neg ak, W1, K03, X5, Mb (Wa (Uv w) ae.le)]
      calc (‖w‖ / g w) * ‖w‖ ≤ (‖w‖ / (m * ‖w‖)) * ‖w‖ := by
            refine WR ?_ (Uv w)
            exact div_le_div_of_nonneg_left (Uv w) (Wc hm (Uu.mpr ak)) (p w)
        _ = ‖w‖ / m := by
            have am : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr ak; have ag : m ≠ 0 := hm.ne'; field_simp
        _ < ε := by rwa [div_lt_iff₀' hm]
  · have b : ContinuousAt (fun w => c + (‖w‖ / g w) • w) u := continuousAt_const.add
     ((continuousAt_id.norm.div (Zm v).continuousAt (o aj).ne').smul continuousAt_id)
    refine b.congr ?_
    filter_upwards [isOpen_ne.mem_nhds aj] with w ak
    simp [r, ak]
 refine ⟨{
  toFun := fun z => ⟨ao z.1, l z.1 z.2⟩
  invFun := fun u => ⟨r u.1, i u.1 u.2⟩
  left_inv := fun ⟨z, hz⟩ => by
   ext1
   by_cases an : z = c
   · simp [ao, r, an]
   · have hS0 : z - c ≠ 0 := WL.mpr an; have hn : 0 < ‖z - c‖ := Uu.mpr hS0
     have af : 0 < g (z - c) := o hS0
     have hne : (g (z - c) / ‖z - c‖) • (z - c) ≠ 0 :=
      smul_ne_zero (div_ne_zero af.ne' hn.ne') hS0
     simp only [ao, if_neg an, r, if_neg hne]
     have ab : g ((g (z - c) / ‖z - c‖) • (z - c)) = g (z - c) ^ 2 / ‖z - c‖ := by
      change Zl v _ = _; rw [hv.Zn (Wa af.le hn.le)]
      change (g (z - c) / ‖z - c‖) * g (z - c) = _; ring
     have ah : ‖(g (z - c) / ‖z - c‖) • (z - c)‖ = g (z - c) := by
      rw [X5, Mb (Wa af.le hn.le), W8 _ hn.ne']
     rw [ah, ab, Xl]
     have h1 : (g (z - c) / (g (z - c) ^ 2 / ‖z - c‖)) * (g (z - c) / ‖z - c‖) = 1 := by
      have ha : g (z - c) ≠ 0 := af.ne'; have hb : ‖z - c‖ ≠ 0 := hn.ne'; field_simp
     rw [h1, Xp, add_sub_cancel]
  right_inv := fun ⟨u, hu⟩ => by
   ext1
   by_cases aj : u = 0
   · simp [ao, r, aj]
   · have hn : 0 < ‖u‖ := Uu.mpr aj; have ad : 0 < g u := o aj
     have hne : c + (‖u‖ / g u) • u ≠ c := by simp [aj, hn.ne', ad.ne']
     simp only [r, if_neg aj, ao, if_neg hne, K03]
     have ab : g ((‖u‖ / g u) • u) = ‖u‖ := by
      change Zl v _ = _; rw [hv.Zn (Wa hn.le ad.le)]; change (‖u‖ / g u) * g u = ‖u‖
      exact W8 _ ad.ne'
     have ah : ‖(‖u‖ / g u) • u‖ = ‖u‖ ^ 2 / g u := by rw [X5, Mb (Wa hn.le ad.le)]; ring
     rw [ab, ah, Xl]
     have h1 : (‖u‖ / (‖u‖ ^ 2 / g u)) * (‖u‖ / g u) = 1 := by
      have ha : ‖u‖ ≠ 0 := hn.ne'; have hb : g u ≠ 0 := ad.ne'; field_simp
     rw [h1, Xp]
  continuous_toFun := (j.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.comp continuous_subtype_val).subtype_mk _
 }⟩
private lemma Zq {k₁ k₂ : ℕ} {v₁ : Fin (k₁ + 3) → PL}
 {v₂ : Fin (k₂ + 3) → PL} (hv₁ : Ze v₁) (i : Fin (k₁ + 3))
 (b : ∀ z ∈ Zd v₂, zy (v₁ (z5 i) - v₁ i) (z - v₁ i) ≤ 0) :
 Disjoint (interior (Zd v₁)) (interior (Zd v₂)) := by
 rw [M3, hv₁.iE]; intro z hz₁ hz₂; exact UF.mpr (hz₁ i) (b z (Mg hz₂))
private lemma Zr (p q : PL) : IsCompact (segment ℝ p q) := by
 rw [segment_eq_image]; exact isCompact_Icc.image ((W2.sub WH).smul W2 |>.add (WH.smul W2))
private lemma Zs {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
 L.getD i d = L[i] := by
 simp [hi]
private lemma Zt {P : Fin (0 + 3) → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
 ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i; exacts [h0, h1, h2]⟩
private lemma Zu {P : Fin (1 + 3) → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
 ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩,
  fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i; exacts [h0, h1, h2, h3]⟩
private lemma Zv {p q z : PL} :
 z ∈ openSegment ℝ p q ↔ ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z := by
 rw [openSegment_eq_image]; rfl
private lemma Zw {p q z : PL} :
 z ∈ segment ℝ p q ↔ ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q = z := by
 rw [segment_eq_image]; rfl
private lemma Zx {p q u v : PL} (h : p ∈ segment ℝ u v ∧ q ∈ segment ℝ u v) :
 segment ℝ p q ⊆ segment ℝ u v :=
 (convex_segment u v).segment_subset h.1 h.2
private lemma Zy {p q : PL} (h : p ≠ q) : closure (openSegment ℝ p q) = segment ℝ p q := by
 refine Set.Subset.antisymm (Cm0 (M9 p q) (Zr p q).isClosed) ?_
 intro z hz
 rcases (segment_eq_image ℝ p q).subset hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
 rw [Ws]; intro ε hε; have hd : 0 < dist p q := dist_pos.mpr h
 let δ : ℝ := min (1 / 2) (ε / (2 * dist p q))
 have hδ : 0 < δ := lt_min (by norm_num) (Wd hε (by positivity))
 let s : ℝ := (1 - δ) * t + δ * (1 / 2); have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
 refine ⟨(1 - s) • p + s • q, Zv.mpr
  ⟨s, ⟨by simp only [s]; nlinarith, by simp only [s]; nlinarith⟩, rfl⟩, ?_⟩
 have hS0 : ((1 - t) • p + t • q) - ((1 - s) • p + s • q) = (s - t) • (p - q) := by
  simp only [Xn, Xp, Xm]; module
 rw [W1, hS0, X5, show ‖p - q‖ = dist p q from (W1 p q).symm, norm_eq_abs]
 have b : |s - t| ≤ δ := by simp only [s]; rw [abs_le]; constructor <;> nlinarith
 have hδ2 : δ * dist p q ≤ ε / 2 := by
  have := WR (min_le_right (1 / 2) (ε / (2 * dist p q))) hd.le
  have heq : ε / (2 * dist p q) * dist p q = ε / 2 := by have := hd.ne'; field_simp
  linarith
 nlinarith [WR b hd.le]
private lemma Zz (s : Finset ℝ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
 rw [M0]; intro i j hi hj b
 exact UD (M0.mp (s.pairwise_sort (· ≤ ·)) i j hi hj b)
  fun heq => b.ne ((s.sort_nodup (· ≤ ·)).getElem_inj_iff.mp heq)
private lemma ZA (p q : PL) : H1 (segment ℝ p q) = ofReal (dist p q) := by
 rw [hausdorffMeasure_segment, edist_dist]
private lemma ZB (p : PL) : H1 {p} = 0 := by simpa [segment_same] using ZA p p
private lemma ZC {S : Set PL} (hS : S.Finite) : H1 S = 0 := by
 classical
 rw [← hS.coe_toFinset]
 induction hS.toFinset using Finset.induction_on with
 | empty => simp
 | insert a t _ ih => rw [Finset.coe_insert, Set.insert_eq, measure_union_null (ZB a) ih]
private lemma ZD (p q : PL) : H1 (openSegment ℝ p q) = ofReal (dist p q) := by
 have hS0 : openSegment ℝ p q = AffineMap.lineMap p q '' Ioo (0 : ℝ) 1 := by
  ext z; simp only [openSegment_eq_image, AffineMap.lineMap_apply_module', mem_image]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [show x • (q - p) + p = (1 - x) • p + x • q by rw [Xm, Xn, Xp]; abel]
 rw [hS0, hausdorffMeasure_lineMap_image, hausdorffMeasure_real, WB,
  XF, ofReal_one, ENNReal.smul_def, smul_eq_mul, XB,
  ← edist_nndist, edist_dist]
private lemma ZE (p q : PL) : MeasurableSet (openSegment ℝ p q) := by
 by_cases d : p = q
 · subst d; rw [openSegment_same]; exact measurableSet_singleton p
 have hS0 : openSegment ℝ p q = segment ℝ p q \ ({p, q} : Set PL) := by
  ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, UT]; constructor
  · intro hz; refine ⟨M9 p q hz, ?_⟩
    rintro (rfl | rfl)
    · exact d (left_mem_openSegment_iff.mp hz)
    · exact d (right_mem_openSegment_iff.mp hz)
  · rintro ⟨hz, hne⟩
    rcases Zw.mp hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have b : 0 < t := UD ht0 fun h => by subst h; simp at hne
    have c : t < 1 := UD ht1 fun h => by subst h; simp at hne
    exact Zv.mpr ⟨t, ⟨b, c⟩, rfl⟩
 rw [hS0]
 exact (Zr p q).isClosed.measurableSet.diff
  ((Set.finite_singleton q).insert p).isClosed.measurableSet
private lemma ZF {K : NNReal} {f : PL → ℝ} (hf : LipschitzWith K f)
 (S : Set PL) : volume (f '' S) ≤ (K : ℝ≥0∞) * H1 S := by
 rw [← hausdorffMeasure_real]; simpa using hf.hausdorffMeasure_image_le zero_le_one S
private lemma ZG (S F : Set PL) (hF : F.Finite) : H1 (S \ F) = H1 S :=
 measure_sdiff_null (ZC hF)
private lemma ZH {k : ℕ} {v : Fin (k + 3) → PL} (hv : Ze v) : H1 (frontier (Zd v)) =
 ofReal (∑ i : Fin (k + 3), dist (v i) (v (z5 i))) := by
 have d : (⋃ i : Fin (k + 3), openSegment ℝ (v i) (v (z5 i))) ⊆ frontier (Zd v) := by
  rw [hv.fE]
  exact Set.iUnion_mono fun i => M9 _ _
 have e : frontier (Zd v) \ (⋃ i : Fin (k + 3), openSegment ℝ (v i) (v (z5 i))) ⊆ range v := by
  rw [hv.fE]; intro z ⟨hz, hN1⟩
  rcases M2.mp hz with ⟨i, hi⟩
  rw [segment_eq_image] at hi
  rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases W3 ht0 with rfl | r
  · simp
  · rcases W3 ht1 with rfl | u
    · simp
    · exfalso
      exact hN1 (M2.mpr ⟨i, by
       rw [openSegment_eq_image]; exact ⟨t, ⟨r, u⟩, rfl⟩⟩)
 have g : Pairwise fun i j : Fin (k + 3) =>
  Disjoint (openSegment ℝ (v i) (v (z5 i))) (openSegment ℝ (v j) (v (z5 j))) := by
  intro i j w; rw [M3]; intro z ae af; rw [openSegment_eq_image] at ae af
  rcases ae with ⟨s, ⟨ab, ad⟩, rfl⟩
  rcases af with ⟨t, ⟨ht0, ht1⟩, heq⟩
  have h0 : zy (v (z5 i) - v i) (((1 - t) • v j + t • v (z5 j)) - v i) = 0 := by
   change (1 - t) • v j + t • v (z5 j) = (1 - s) • v i + s • v (z5 i) at heq; rw [heq]
   have hS0 : (1 - s) • v i + s • v (z5 i) - v i = s • (v (z5 i) - v i) := by rw [Xn, Xp, Xm]; abel
   rw [hS0, zE, zA, Xz]
  have c : (1 - t) • v j + t • v (z5 j) - v i =
   (1 - t) • (v j - v i) + t • (v (z5 j) - v i) := by
   simp only [Xn, Xp, Xm]; abel
  rw [c, zC, zE, zE] at h0; have h1 : 0 ≤ zy (v (z5 i) - v i) (v j - v i) := hv.vM2 j i
  have h2 : 0 ≤ zy (v (z5 i) - v i) (v (z5 j) - v i) := hv.vM2 (z5 j) i
  by_cases aa : j = z5 i
  · have o : z5 j ≠ i := aa ▸ Zc i; have p : z5 j ≠ z5 i := aa ▸ Zb j
    have q : 0 < t * zy (v (z5 i) - v i) (v (z5 j) - v i) := Wc ht0 (hv i (z5 j) o p)
    linarith [W9 (Wb.mpr ht1.le) h1]
  · have q : 0 < (1 - t) * zy (v (z5 i) - v i) (v j - v i) := Wc (Wf.mpr ht1) (hv i j w.symm aa)
    linarith [W9 ht0.le h2]
 have b : H1 (frontier (Zd v)) = H1 (⋃ i : Fin (k + 3), openSegment ℝ (v i) (v (z5 i))) := by
  have h : H1 (frontier (Zd v) \ ⋃ i : Fin (k + 3), openSegment ℝ (v i) (v (z5 i))) = 0 :=
   measure_mono_null e (ZC (Set.finite_range v))
  have l : frontier (Zd v) = (⋃ i : Fin (k + 3), openSegment ℝ (v i) (v (z5 i))) ∪
   (frontier (Zd v) \ ⋃ i : Fin (k + 3), openSegment ℝ (v i) (v (z5 i))) :=
   (Set.union_sdiff_cancel d).symm
  refine le_antisymm ?_ (Mc d)
  conv_lhs => rw [l]
  exact (Md _ _).trans (by simp [h])
 rw [b, measure_iUnion g fun i => ZE _ _, tsum_fintype]
 simp_rw [ZD]
 rw [K05 fun i _ => XQ]
private lemma ZI {a b p q : PL} (an : a ≠ b) (av : p ≠ q)
 (c : p ∉ openSegment ℝ a b ∧ q ∉ openSegment ℝ a b)
 (nc : ∀ z ∈ openSegment ℝ a b, z ∈ segment ℝ p q → zy (b - a) (q - p) = 0) :
 openSegment ℝ a b ⊆ segment ℝ p q ∨ Disjoint (openSegment ℝ a b) (segment ℝ p q) := by
 by_cases u : Disjoint (openSegment ℝ a b) (segment ℝ p q)
 · exact Or.inr u
 · refine Or.inl ?_
   rcases Wz.mp u with ⟨z0, g, l⟩
   have ak : zy (b - a) (q - p) = 0 := nc z0 g l; let e := q - p
   have he2 : 0 < ‖e‖ ^ 2 := WP (Uu.mpr (WL.mpr av.symm))
   let φ : PL → ℝ := fun z => @inner ℝ PL _ e (z - p) / ‖e‖ ^ 2
   have v : ∀ z : PL, zy e (z - p) = 0 → z = p + φ z • e := by
    intro z ar; have ah : px e * py (z - p) = py e * px (z - p) := X2.mp ar
    have aj : px e ^ 2 + py e ^ 2 ≠ 0 := by rw [← zp]; exact he2.ne'
    apply za
    · simp only [φ, ze, zk, zx, zp]
      have : px (z - p) = (px e * px (z - p) + py e * py (z - p)) / (px e ^ 2 + py e ^ 2) *
       px e := by field_simp; linear_combination -py e * ah
      linarith [zg z p]
    · simp only [φ, zf, zl, zx, zp]
      have : py (z - p) = (px e * px (z - p) + py e * py (z - p)) / (px e ^ 2 + py e ^ 2) *
       py e := by field_simp; linear_combination px e * ah
      linarith [zh z p]
   have i : zy e (z0 - p) = 0 := by
    rw [segment_eq_image] at l
    rcases l with ⟨t, _, rfl⟩
    have : (1 - t) • p + t • q - p = t • e := by simp [e, Xn, Xm]; abel
    rw [this, zE, zA, Xz]
   rw [openSegment_eq_image] at g
   rcases g with ⟨s0, ⟨ad, ae⟩, j⟩
   have d : zy e (b - a) = 0 := by rw [zB]; exact neg_eq_zero.mpr ak
   have o : zy e (a - p) = 0 := by
    have : a - p = (z0 - p) - s0 • (b - a) := by dsimp only at j; rw [← j, Xn, Xp, Xm]; abel
    rw [this, zD, i, zE, d, Xz, XF]
   have r : zy e (b - p) = 0 := by
    have : b - p = (a - p) + (b - a) := by abel
    rw [this, zC, o, d, XD]
   have hφ_aff : ∀ s : ℝ, φ ((1 - s) • a + s • b) = (1 - s) * φ a + s * φ b := by
    intro s
    have : (1 - s) • a + s • b - p = (1 - s) • (a - p) + s • (b - p) := by
     simp only [Xn, Xp, Xm]; abel
    simp only [φ, this, inner_add_right, Wm]; ring
   have hφ_ne : φ a ≠ φ b := fun heq => an (by rw [v a o, v b r, heq])
   have hφ0_not : ¬(min (φ a) (φ b) < 0 ∧ 0 < max (φ a) (φ b)) := by
    rintro ⟨h1, h2⟩; let s : ℝ := (0 - φ a) / (φ b - φ a)
    have aw : 0 < s := by
     rcases lt_or_gt_of_ne hφ_ne with hlt | au
     · rw [min_eq_left hlt.le] at h1; rw [max_eq_right hlt.le] at h2
       exact Wd (by linarith) (by linarith)
     · rw [min_eq_right au.le] at h1; rw [max_eq_left au.le] at h2
       exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ax : s < 1 := by
     rcases lt_or_gt_of_ne hφ_ne with hlt | au
     · rw [min_eq_left hlt.le] at h1; rw [max_eq_right hlt.le] at h2
       exact (WV (by linarith)).mpr (by linarith)
     · rw [min_eq_right au.le] at h1; rw [max_eq_left au.le] at h2
       exact (div_lt_one_of_neg (by linarith)).mpr (by linarith)
    let w := (1 - s) • a + s • b
    have af : zy e (w - p) = 0 := by
     have : w - p = (a - p) + s • (b - a) := by simp [w, Xn, Xm]; abel
     rw [this, zC, o, zE, d, Xz, XD]
    have hφw : φ w = 0 := by
     simp only [w]; rw [hφ_aff]; have hne : φ b - φ a ≠ 0 := WL.mpr hφ_ne.symm
     simp only [s]; field_simp; ring
    have ay : w = p := by rw [v w af, hφw, zero_smul, XD]
    exact c.1 (ay ▸ (Zv.mpr ⟨s, ⟨aw, ax⟩, rfl⟩))
   have hφ1_not : ¬(min (φ a) (φ b) < 1 ∧ 1 < max (φ a) (φ b)) := by
    rintro ⟨h1, h2⟩; let s : ℝ := (1 - φ a) / (φ b - φ a)
    have aw : 0 < s := by
     rcases lt_or_gt_of_ne hφ_ne with hlt | au
     · rw [min_eq_left hlt.le] at h1; rw [max_eq_right hlt.le] at h2
       exact Wd (by linarith) (by linarith)
     · rw [min_eq_right au.le] at h1; rw [max_eq_left au.le] at h2
       exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ax : s < 1 := by
     rcases lt_or_gt_of_ne hφ_ne with hlt | au
     · rw [min_eq_left hlt.le] at h1; rw [max_eq_right hlt.le] at h2
       exact (WV (by linarith)).mpr (by linarith)
     · rw [min_eq_right au.le] at h1; rw [max_eq_left au.le] at h2
       exact (div_lt_one_of_neg (by linarith)).mpr (by linarith)
    let w := (1 - s) • a + s • b
    have af : zy e (w - p) = 0 := by
     have : w - p = (a - p) + s • (b - a) := by simp [w, Xn, Xm]; abel
     rw [this, zC, o, zE, d, Xz, XD]
    have hφw : φ w = 1 := by
     simp only [w]; rw [hφ_aff]; have hne : φ b - φ a ≠ 0 := WL.mpr hφ_ne.symm
     simp only [s]; field_simp; ring
    have az : w = q := by rw [v w af, hφw, Xp]; simp [e]
    exact c.2 (az ▸ (Zv.mpr ⟨s, ⟨aw, ax⟩, rfl⟩))
   have hφz0 : 0 ≤ φ z0 ∧ φ z0 ≤ 1 := by
    rw [segment_eq_image] at l
    rcases l with ⟨t, ht, rfl⟩
    have : φ ((1 - t) • p + t • q) = t := by
     have hS0 : (1 - t) • p + t • q - p = t • e := by simp [e, Xn, Xm]; abel
     simp only [φ, hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']
    rwa [this]
   have hφz0_in : min (φ a) (φ b) < φ z0 ∧ φ z0 < max (φ a) (φ b) := by
    rw [← j, hφ_aff]
    rcases lt_or_gt_of_ne hφ_ne with hlt | au
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      constructor <;> nlinarith
    · rw [min_eq_right au.le, max_eq_left au.le]
      constructor <;> nlinarith
   have ab : 0 ≤ min (φ a) (φ b) := by by_contra h; exact hφ0_not ⟨UF.mp h, by linarith⟩
   have aa : max (φ a) (φ b) ≤ 1 := by by_contra h; exact hφ1_not ⟨by linarith, UF.mp h⟩
   intro z hz; rw [openSegment_eq_image] at hz
   rcases hz with ⟨s, ⟨aw, ax⟩, rfl⟩
   have ag : zy e (((1 - s) • a + s • b) - p) = 0 := by
    have : (1 - s) • a + s • b - p = (a - p) + s • (b - a) := by rw [Xn, Xp, Xm]; abel
    rw [this, zC, o, zE, d, Xz, XD]
   let t := φ ((1 - s) • a + s • b)
   have ht0 : 0 ≤ t := by
    change 0 ≤ φ _; rw [hφ_aff]; have al : 0 ≤ φ a := ab.trans (min_le_left _ _)
    have ao : 0 ≤ φ b := ab.trans (min_le_right _ _); nlinarith
   have ht1 : t ≤ 1 := by
    change φ _ ≤ 1; rw [hφ_aff]; have am : φ a ≤ 1 := (le_max_left _ _).trans aa
    have aq : φ b ≤ 1 := (K24 _ _).trans aa; nlinarith
   rw [segment_eq_image]; refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
   have h1 := v ((1 - s) • a + s • b) ag; change (1 - s) • a + s • b = p + t • (q - p) at h1
   dsimp only; rw [h1, Xm, Xn, Xp]; abel
private noncomputable def ZJ (p₁ q₁ p₂ q₂ : PL) : PL :=
 p₁ + (zy (p₂ - p₁) (q₂ - p₂) / zy (q₁ - p₁) (q₂ - p₂)) • (q₁ - p₁)
private lemma ZK {p₁ q₁ p₂ q₂ z : PL} (e : zy (q₁ - p₁) (q₂ - p₂) ≠ 0)
 (hz₁ : zy (q₁ - p₁) (z - p₁) = 0) (hz₂ : zy (q₂ - p₂) (z - p₂) = 0) :
 z = ZJ p₁ q₁ p₂ q₂ := by
 have he1 : q₁ - p₁ ≠ 0 := fun h => e (by simp [h, zy])
 have he2 : 0 < ‖q₁ - p₁‖ ^ 2 := WP (Uu.mpr he1)
 let t : ℝ := @inner ℝ PL _ (q₁ - p₁) (z - p₁) / ‖q₁ - p₁‖ ^ 2
 have b : z = p₁ + t • (q₁ - p₁) := by
  have c : px (q₁ - p₁) * py (z - p₁) = py (q₁ - p₁) * px (z - p₁) := X2.mp hz₁
  have d : px (q₁ - p₁) ^ 2 + py (q₁ - p₁) ^ 2 ≠ 0 := by rw [← zp]; exact he2.ne'
  apply za
  · simp only [t, ze, zk, zx, zp]
    have : px (z - p₁) = (px (q₁ - p₁) * px (z - p₁) + py (q₁ - p₁) * py (z - p₁)) /
     (px (q₁ - p₁) ^ 2 + py (q₁ - p₁) ^ 2) * px (q₁ - p₁) := by
     field_simp; linear_combination -py (q₁ - p₁) * c
    linarith [zg z p₁]
  · simp only [t, zf, zl, zx, zp]
    have : py (z - p₁) = (px (q₁ - p₁) * px (z - p₁) + py (q₁ - p₁) * py (z - p₁)) /
     (px (q₁ - p₁) ^ 2 + py (q₁ - p₁) ^ 2) * py (q₁ - p₁) := by
     field_simp; linear_combination px (q₁ - p₁) * c
    linarith [zh z p₁]
 have ht : t = zy (p₂ - p₁) (q₂ - p₂) / zy (q₁ - p₁) (q₂ - p₂) := by
  rw [eq_div_iff e]
  have hS0 : z - p₂ = t • (q₁ - p₁) - (p₂ - p₁) := by rw [b]; abel
  rw [hS0, zD, zE] at hz₂; rw [zB (q₁ - p₁), zB (p₂ - p₁)]; linarith
 rw [b, ht]; rfl
private lemma ZL {m : ℕ} (u v : Fin m → PL) : ∃ (V : Set PL) (K : ℕ) (a b : Fin K → PL),
 V.Finite ∧
 (∀ j, a j ≠ b j) ∧ (∀ j, Disjoint (openSegment ℝ (a j) (b j)) V) ∧
 Pairwise (fun j₁ j₂ =>
  Disjoint (openSegment ℝ (a j₁) (b j₁)) (openSegment ℝ (a j₂) (b j₂))) ∧
 (∀ j i, openSegment ℝ (a j) (b j) ⊆ segment ℝ (u i) (v i) ∨
  Disjoint (openSegment ℝ (a j) (b j)) (segment ℝ (u i) (v i))) ∧
 (∀ i, ∀ z ∈ segment ℝ (u i) (v i) \ V,
  ∃ j, openSegment ℝ (a j) (b j) ⊆ segment ℝ (u i) (v i) ∧
   z ∈ openSegment ℝ (a j) (b j)) := by
 classical
 let bt : Finset PL := (univ.image u) ∪ (univ.image v) ∪
  ((univ ×ˢ univ).image fun p : Fin m × Fin m =>
   ZJ (u p.1) (v p.1) (u p.2) (v p.2))
 let ab : Fin m → Finset (Set PL) := fun i =>
  if h : u i = v i then ∅
  else
   let e := v i - u i
   let ts : Finset ℝ := ({0, 1} : Finset ℝ) ∪
    ((bt.filter fun z => z ∈ segment ℝ (u i) (v i)).image fun z =>
     @inner ℝ PL _ e (z - u i) / ‖e‖ ^ 2)
   let L : List ℝ := ts.sort (· ≤ ·)
   (Finset.range (L.length - 1)).image fun r =>
    let t₁ := L.getD r 0; let t₂ := L.getD (r + 1) 0
    openSegment ℝ (u i + t₁ • e) (u i + t₂ • e)
 let aj : Finset (Set PL) := univ.biUnion ab
 have ad : ∀ S ∈ aj, ∃ p q : PL, p ≠ q ∧ S = openSegment ℝ p q ∧ Disjoint S (bt : Set PL) ∧
  ∀ i : Fin m, S ⊆ segment ℝ (u i) (v i) ∨ Disjoint S (segment ℝ (u i) (v i)) := by
  intro S hS
  rcases mem_biUnion.mp hS with ⟨i0, _, bb⟩
  by_cases bC : u i0 = v i0
  · simp [ab, bC] at bb
  · simp only [ab, dif_neg bC] at bb; let e := v i0 - u i0
    have he2 : 0 < ‖e‖ ^ 2 := WP (Uu.mpr (WL.mpr (Ne.symm bC)))
    let ts : Finset ℝ := ({0, 1} : Finset ℝ) ∪
     ((bt.filter fun z => z ∈ segment ℝ (u i0) (v i0)).image fun z =>
      @inner ℝ PL _ e (z - u i0) / ‖e‖ ^ 2)
    let L : List ℝ := ts.sort (· ≤ ·)
    rcases Xe.mp bb with ⟨r, hr, rfl⟩
    rw [mem_range] at hr; change r < L.length - 1 at hr
    have bJ : r + 1 < L.length := by omega
    have bI : r < L.length := by omega
    have au : L.Pairwise (· < ·) := (Zz ts)
    have hlt : L[r] < L[r + 1] := M0.mp au r (r + 1) bI bJ (by omega)
    have aO : L.getD r 0 = L[r] := Zs L 0 bI; have aP : L.getD (r + 1) 0 = L[r + 1] := Zs L 0 bJ
    rw [aO, aP]
    have l : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1 := by
     intro t ht; simp only [ts, MC, Xh, Xg, Xe, Mz] at ht
     rcases ht with (rfl | rfl) | ⟨z, ⟨_, hz⟩, rfl⟩
     · exact ⟨le_rfl, zero_le_one⟩
     · exact ⟨zero_le_one, le_rfl⟩
     · rw [segment_eq_image] at hz
       rcases hz with ⟨s, hs, rfl⟩
       have hS0 : (1 - s) • u i0 + s • v i0 - u i0 = s • e := by simp [e, Xn, Xm]; abel
       rwa [hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']
    have aw : L[r] ∈ ts := (ts.mem_sort (· ≤ ·)).mp (UY bI)
    have ax : L[r + 1] ∈ ts := (ts.mem_sort (· ≤ ·)).mp (UY bJ)
    have d : ∀ t ∈ ts, ¬(L[r] < t ∧ t < L[r + 1]) := by
     intro t ht ⟨ha, hb⟩; have bO : t ∈ L := (ts.mem_sort (· ≤ ·)).mpr ht
     rcases M1.mp bO with ⟨idx, be, rfl⟩
     by_cases hle : idx ≤ r
     · rcases W3 hle with rfl | bi
       · exact K30 _ ha
       · exact UG.mpr ha.le (M0.mp au idx r be bI bi)
     · have hge : r + 1 ≤ idx := by omega
       rcases W3 hge with rfl | bi
       · exact K30 _ hb
       · exact UG.mpr hb.le (M0.mp au (r + 1) idx bJ be bi)
    let p := u i0 + L[r] • e; let q := u i0 + L[r + 1] • e
    have bG : p ≠ q := fun heq => by
     have bN : (L[r + 1] - L[r]) • e = 0 := by rw [Xn]; exact X2.mpr (add_left_cancel heq.symm)
     rcases smul_eq_zero.mp bN with h0 | bA
     · linarith
     · exact bC (X2.mp bA).symm
    have av : openSegment ℝ p q ⊆ segment ℝ (u i0) (v i0) := by
     intro z hz; rw [openSegment_eq_image] at hz
     rcases hz with ⟨s, ⟨bL, bM⟩, rfl⟩
     let t := (1 - s) * L[r] + s * L[r + 1]; have bx := l L[r] aw; have bz := l L[r + 1] ax
     rw [segment_eq_image]; refine ⟨t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
     dsimp only; simp only [p, q, e, t, Xk, Xl, Xm, Xn, Xp]; module
    have ak : Disjoint (openSegment ℝ p q) (bt : Set PL) := by
     rw [M3]; intro z hz bT; have br : z ∈ segment ℝ (u i0) (v i0) := av hz
     rw [openSegment_eq_image] at hz
     rcases hz with ⟨s, ⟨bL, bM⟩, rfl⟩
     let w := (1 - s) • p + s • q; let t := @inner ℝ PL _ e (w - u i0) / ‖e‖ ^ 2
     have aZ : t = (1 - s) * L[r] + s * L[r + 1] := by
      have hS0 : w - u i0 = ((1 - s) * L[r] + s * L[r + 1]) • e := by
       simp only [w, p, q, Xk, Xl, Xo, Xn, Xp]; abel
      simp only [t, hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']
     have aI : t ∈ ts := MB _ (Xe.mpr ⟨w, Mz.mpr ⟨bT, br⟩, rfl⟩)
     exact d t aI ⟨by rw [aZ]; nlinarith, by rw [aZ]; nlinarith⟩
    refine ⟨p, q, bG, rfl, ak, fun i => ?_⟩
    by_cases hi : u i = v i
    · refine Or.inr ?_
      rw [hi, segment_same, Set.disjoint_singleton_right]; intro bl
      have bQ : v i ∈ bt := MA _ (MB _ (Mi0 v (My i))); exact M3.mp ak bl bQ
    · apply ZI bG hi
      · refine ⟨fun h => M3.mp ak h (MA _ (MA _ (Mi0 u (My i)))),
         fun h => M3.mp ak h
         (MA _ (MB _ (Mi0 v (My i))))⟩
      · intro z a6 bq
        have bH : q - p = (L[r + 1] - L[r]) • e := by simp [p, q, Xn]
        rw [bH, zF]
        by_contra hne
        have aF : zy e (v i - u i) ≠ 0 := right_ne_zero_of_mul hne
        have hz1 : zy e (z - u i0) = 0 := by
         rcases Zw.mp (av a6) with ⟨τ, _, rfl⟩
         have : (1 - τ) • u i0 + τ • v i0 - u i0 = τ • e := by simp [e, Xn, Xm]; abel
         rw [this, zE, zA, Xz]
        have hz2 : zy (v i - u i) (z - u i) = 0 := by
         rcases Zw.mp bq with ⟨τ, _, rfl⟩
         have : (1 - τ) • u i + τ • v i - u i = τ • (v i - u i) := by rw [Xn, Xp, Xm]; abel
         rw [this, zE, zA, Xz]
        have hzeq : z = ZJ (u i0) (v i0) (u i) (v i) := ZK aF hz1 hz2
        have bT : z ∈ bt := by
         rw [hzeq]; exact MB _ (Xe.mpr ⟨(i0, i), My _, rfl⟩)
        exact M3.mp ak a6 bT
 let K := aj.card; let a8 : Fin K ≃ {S // S ∈ aj} := aj.equivFin.symm
 choose fa fb hne hEq hdisjV hdich using fun j : Fin K => ad (a8 j).1 (a8 j).2
 refine ⟨(bt : Set PL), K, fa, fb, bt.finite_toSet, hne,
  fun j => hEq j ▸ hdisjV j, ?_, fun j i => hEq j ▸ hdich j i, ?_⟩
 · intro j₁ j₂ hj
   have aL : (a8 j₁).1 ≠ (a8 j₂).1 := fun h => hj (a8.injective (Subtype.ext h))
   rw [← hEq j₁, ← hEq j₂]
   by_contra hnd
   rcases Wz.mp hnd with ⟨z0, hz1, hz2⟩
   rcases mem_biUnion.mp (a8 j₂).2 with ⟨i2, _, bE⟩
   by_cases bg : u i2 = v i2
   · simp [ab, bg] at bE
   · simp only [ab, dif_neg bg] at bE; let e2 := v i2 - u i2
     have he2 : 0 < ‖e2‖ ^ 2 := WP (Uu.mpr (WL.mpr (Ne.symm bg)))
     let bW : Finset ℝ := ({0, 1} : Finset ℝ) ∪
      ((bt.filter fun z => z ∈ segment ℝ (u i2) (v i2)).image fun z =>
       @inner ℝ PL _ e2 (z - u i2) / ‖e2‖ ^ 2)
     let L2 : List ℝ := bW.sort (· ≤ ·)
     rcases Xe.mp bE with ⟨r2, bK, aC⟩
     rw [mem_range] at bK; change r2 < L2.length - 1 at bK
     have aV : r2 < L2.length := by omega
     have aW : r2 + 1 < L2.length := by omega
     rw [Zs L2 0 aV, Zs L2 0 aW] at aC
     have bk : L2[r2] < L2[r2 + 1] := M0.mp (Zz bW) r2 (r2 + 1) aV aW (by omega)
     have c : ∀ (p₁ q₁ : PL) (hp1 : p₁ ≠ q₁), Disjoint (openSegment ℝ p₁ q₁) (bt : Set PL) →
      (openSegment ℝ p₁ q₁ ⊆ segment ℝ (u i2) (v i2) ∨
       Disjoint (openSegment ℝ p₁ q₁) (segment ℝ (u i2) (v i2))) →
      z0 ∈ openSegment ℝ p₁ q₁ →
      (∀ t ∈ bW, u i2 + t • e2 ∉ openSegment ℝ p₁ q₁) →
      openSegment ℝ p₁ q₁ ⊆ openSegment ℝ (u i2 + L2[r2] • e2) (u i2 + L2[r2 + 1] • e2) := by
      intro p₁ q₁ _ _ hd1 hz0_1 hno_ts
      have aY : openSegment ℝ (u i2 + L2[r2] • e2) (u i2 + L2[r2 + 1] • e2) ⊆
       segment ℝ (u i2) (v i2) := by
       have a0 : ∀ t ∈ bW, 0 ≤ t ∧ t ≤ 1 := by
        intro t ht; simp only [bW, MC, Xh, Xg, Xe, Mz] at ht
        rcases ht with (rfl | rfl) | ⟨z, ⟨_, hz⟩, rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · rcases Zw.mp hz with ⟨s, hs, rfl⟩
          have hS0 : (1 - s) • u i2 + s • v i2 - u i2 = s • e2 := by simp [e2, Xn, Xm]; abel
          rwa [hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']
       have bx := a0 L2[r2] ((bW.mem_sort (· ≤ ·)).mp (UY aV))
       have bz := a0 L2[r2 + 1] ((bW.mem_sort (· ≤ ·)).mp (UY aW)); intro z hz
       rcases Zv.mp hz with ⟨s, ⟨bL, bM⟩, rfl⟩
       rw [segment_eq_image]
       refine ⟨(1 - s) * L2[r2] + s * L2[r2 + 1], ⟨by nlinarith, by nlinarith⟩, ?_⟩
       dsimp only; simp only [e2, Xk, Xl, Xm, Xn, Xp]; module
      have a4 : z0 ∈ openSegment ℝ (u i2 + L2[r2] • e2) (u i2 + L2[r2 + 1] • e2) := aC ▸ hz2
      have aX : openSegment ℝ p₁ q₁ ⊆ segment ℝ (u i2) (v i2) :=
       hd1.resolve_right (Wz.mpr ⟨z0, hz0_1, aY a4⟩)
      let φ : PL → ℝ := fun z => @inner ℝ PL _ e2 (z - u i2) / ‖e2‖ ^ 2
      have af : ∀ z ∈ segment ℝ (u i2) (v i2), z = u i2 + φ z • e2 := by
       intro z hz
       rcases Zw.mp hz with ⟨s, _, rfl⟩
       have hS0 : (1 - s) • u i2 + s • v i2 - u i2 = s • e2 := by simp [e2, Xn, Xm]; abel
       simp only [φ, hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']; simp [e2, Xn, Xm]; abel
      have hφz0 : L2[r2] < φ z0 ∧ φ z0 < L2[r2 + 1] := by
       rcases Zv.mp a4 with ⟨s, ⟨bL, bM⟩, rfl⟩
       have hS0 : (1 - s) • (u i2 + L2[r2] • e2) + s • (u i2 + L2[r2 + 1] • e2) - u i2 =
        ((1 - s) * L2[r2] + s * L2[r2 + 1]) • e2 := by
        simp only [Xk, Xl, Xn, Xp]; module
       have bo : φ ((1 - s) • (u i2 + L2[r2] • e2) + s • (u i2 + L2[r2 + 1] • e2)) =
        (1 - s) * L2[r2] + s * L2[r2 + 1] := by
        simp only [φ, hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']
       rw [bo]; constructor <;> nlinarith
      intro z hz
      have hφ_in : L2[r2] < φ z ∧ φ z < L2[r2 + 1] := by
       have aN : IsConnected (φ '' openSegment ℝ p₁ q₁) := (convex_openSegment p₁ q₁).isConnected
        (by
         rcases Zv.mp hz0_1 with ⟨s, hs, h⟩
         exact ⟨z0, Zv.mpr ⟨s, hs, h⟩⟩) |>.image φ
        (((W2.inner (WH.sub W2)).div_const _).continuousOn)
       have ao : L2[r2] ∉ φ '' openSegment ℝ p₁ q₁ := by
        rintro ⟨w, hw, hφw⟩
        have bp : w = u i2 + L2[r2] • e2 := by rw [← hφw]; exact af w (aX hw)
        exact hno_ts L2[r2] ((bW.mem_sort (· ≤ ·)).mp (UY aV)) (bp ▸ hw)
       have aq : L2[r2 + 1] ∉ φ '' openSegment ℝ p₁ q₁ := by
        rintro ⟨w, hw, hφw⟩
        have bp : w = u i2 + L2[r2 + 1] • e2 := by rw [← hφw]; exact af w (aX hw)
        exact hno_ts L2[r2 + 1] ((bW.mem_sort (· ≤ ·)).mp (UY aW)) (bp ▸ hw)
       have aK : φ z0 ∈ φ '' openSegment ℝ p₁ q₁ := ⟨z0, hz0_1, rfl⟩
       have a5 : φ z ∈ φ '' openSegment ℝ p₁ q₁ := ⟨z, hz, rfl⟩
       refine ⟨?_, ?_⟩
       · by_contra hle
         exact ao (aN.isPreconnected.Icc_subset a5 aK ⟨UG.mp hle, hφz0.1.le⟩)
       · by_contra hge
         exact aq (aN.isPreconnected.Icc_subset aK a5 ⟨hφz0.2.le, UG.mp hge⟩)
      let s : ℝ := (φ z - L2[r2]) / (L2[r2 + 1] - L2[r2]); rw [openSegment_eq_image]
      refine ⟨s, ⟨Wd (by linarith) (by linarith),
       (WV (by linarith)).mpr (by linarith)⟩, ?_⟩
      have bh : (1 - s) * L2[r2] + s * L2[r2 + 1] = φ z := by
       have bc : L2[r2 + 1] - L2[r2] ≠ 0 := by linarith
       simp only [s]; field_simp; ring
      calc (1 - s) • (u i2 + L2[r2] • e2) + s • (u i2 + L2[r2 + 1] • e2)
          = u i2 + ((1 - s) * L2[r2] + s * L2[r2 + 1]) • e2 := by simp [Xl, Xo, Xn]; abel
        _ = z := by rw [bh, ← af z (aX hz)]
     have aa : ∀ t ∈ bW, u i2 + t • e2 ∈ (bt : Set PL) := by
      intro t ht; simp only [bW, MC, Xh, Xg, Xe, Mz] at ht
      rcases ht with (rfl | rfl) | ⟨z, ⟨bT, a7⟩, rfl⟩
      · simp only [zero_smul, XD]; exact MA _ (MA _ (Mi0 u (My i2)))
      · have : u i2 + (1 : ℝ) • e2 = v i2 := by simp [e2]
        rw [this]; exact MA _ (MB _ (Mi0 v (My i2)))
      · rcases Zw.mp a7 with ⟨s, _, rfl⟩
        have hS0 : (1 - s) • u i2 + s • v i2 - u i2 = s • e2 := by simp [e2, Xn, Xm]; abel
        rw [hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne']
        have : u i2 + s • e2 = (1 - s) • u i2 + s • v i2 := by simp [e2, Xn, Xm]; abel
        rwa [this]
     have h12 : (a8 j₁).1 ⊆ (a8 j₂).1 := by
      rw [hEq j₁, ← aC]
      exact c (fa j₁) (fb j₁) (hne j₁) (hEq j₁ ▸ hdisjV j₁) (hEq j₁ ▸ hdich j₁ i2) (hEq j₁ ▸ hz1)
       fun t ht bl => M3.mp (hEq j₁ ▸ hdisjV j₁) bl (aa t ht)
     rcases mem_biUnion.mp (a8 j₁).2 with ⟨i1, _, bD⟩
     by_cases bf : u i1 = v i1
     · simp [ab, bf] at bD
     · simp only [ab, dif_neg bf] at bD; let e1 := v i1 - u i1
       have he1 : 0 < ‖e1‖ ^ 2 := WP (Uu.mpr (WL.mpr (Ne.symm bf)))
       let bV : Finset ℝ := ({0, 1} : Finset ℝ) ∪
        ((bt.filter fun z => z ∈ segment ℝ (u i1) (v i1)).image fun z =>
         @inner ℝ PL _ e1 (z - u i1) / ‖e1‖ ^ 2)
       let L1 : List ℝ := bV.sort (· ≤ ·)
       rcases Xe.mp bD with ⟨r1, bJ, aB⟩
       rw [mem_range] at bJ; change r1 < L1.length - 1 at bJ
       have aT : r1 < L1.length := by omega
       have aU : r1 + 1 < L1.length := by omega
       rw [Zs L1 0 aT, Zs L1 0 aU] at aB
       have bj : L1[r1] < L1[r1 + 1] := M0.mp (Zz bV) r1 (r1 + 1) aT aU (by omega)
       have o : ∀ t ∈ bV, u i1 + t • e1 ∈ (bt : Set PL) := by
        intro t ht; simp only [bV, MC, Xh, Xg, Xe, Mz] at ht
        rcases ht with (rfl | rfl) | ⟨z, ⟨bT, a7⟩, rfl⟩
        · simp only [zero_smul, XD]; exact MA _ (MA _ (Mi0 u (My i1)))
        · have : u i1 + (1 : ℝ) • e1 = v i1 := by simp [e1]
          rw [this]; exact MA _ (MB _ (Mi0 v (My i1)))
        · rcases Zw.mp a7 with ⟨s, _, rfl⟩
          have hS0 : (1 - s) • u i1 + s • v i1 - u i1 = s • e1 := by simp [e1, Xn, Xm]; abel
          rw [hS0, Wm, Wn, mul_div_cancel_right₀ _ he1.ne']
          have : u i1 + s • e1 = (1 - s) • u i1 + s • v i1 := by simp [e1, Xn, Xm]; abel
          rwa [this]
       have aR : u i1 + L1[r1] • e1 ∈ (bt : Set PL) := o L1[r1] ((bV.mem_sort (· ≤ ·)).mp (UY aT))
       have aS : u i1 + L1[r1 + 1] • e1 ∈ (bt : Set PL) :=
        o L1[r1 + 1] ((bV.mem_sort (· ≤ ·)).mp (UY aU))
       have aM : segment ℝ (u i1 + L1[r1] • e1) (u i1 + L1[r1 + 1] • e1) ⊆
        segment ℝ (u i2 + L2[r2] • e2) (u i2 + L2[r2 + 1] • e2) := by
        have aG : u i1 + L1[r1] • e1 ≠ u i1 + L1[r1 + 1] • e1 := fun heq => by
         have h0 : (L1[r1] - L1[r1 + 1]) • e1 = 0 := by rw [Xn]; exact X2.mpr (add_left_cancel heq)
         exact bf (X2.mp ((smul_eq_zero.mp h0).resolve_left (by linarith))).symm
        have aH : u i2 + L2[r2] • e2 ≠ u i2 + L2[r2 + 1] • e2 := fun heq => by
         have h0 : (L2[r2] - L2[r2 + 1]) • e2 = 0 := by rw [Xn]; exact X2.mpr (add_left_cancel heq)
         exact bg (X2.mp ((smul_eq_zero.mp h0).resolve_left (by linarith))).symm
        rw [← Zy aG, ← Zy aH]; exact Mj (aB ▸ aC ▸ h12)
       have ae : ∀ w ∈ ({u i1 + L1[r1] • e1, u i1 + L1[r1 + 1] • e1} : Set PL),
        w = u i2 + L2[r2] • e2 ∨ w = u i2 + L2[r2 + 1] • e2 := by
        intro w hw
        have bR : w ∈ (bt : Set PL) := by rcases hw with rfl | rfl <;> assumption
        have a2 : w ∈ segment ℝ (u i2 + L2[r2] • e2) (u i2 + L2[r2 + 1] • e2) := by
         apply aM
         rcases hw with rfl | rfl
         · exact Mk _ _
         · exact Ml _ _
        rcases Zw.mp a2 with ⟨s, ⟨bL, bM⟩, rfl⟩
        rcases W3 bL with rfl | bm
        · left; simp
        · rcases W3 bM with rfl | bn
          · right; simp
          · exfalso; exact M3.mp (aC ▸ hdisjV j₂) (Zv.mpr ⟨s, ⟨bm, bn⟩, rfl⟩) bR
       have al := ae _ (Or.inl rfl); have am := ae _ (Or.inr rfl)
       have aG : u i1 + L1[r1] • e1 ≠ u i1 + L1[r1 + 1] • e1 := fun heq => by
        have h0 : (L1[r1] - L1[r1 + 1]) • e1 = 0 := by rw [Xn]; exact X2.mpr (add_left_cancel heq)
        exact bf (X2.mp ((smul_eq_zero.mp h0).resolve_left (by linarith))).symm
       have ba : (a8 j₁).1 = (a8 j₂).1 := by
        rw [← aB, ← aC]
        rcases al with hA | hA <;> rcases am with hB | hB
        · exact absurd (hA.trans hB.symm) aG
        · rw [hA, hB]
        · rw [hA, hB, openSegment_symm]
        · exact absurd (hA.trans hB.symm) aG
       exact aL ba
 · intro i z ⟨hz, bT⟩
   by_cases hi : u i = v i
   · rw [hi, segment_same, UT] at hz; subst hz
     exact absurd (MA _ (MB _ (Mi0 v (My i)))) bT
   · let e := v i - u i; have he2 : 0 < ‖e‖ ^ 2 := WP (Uu.mpr (WL.mpr (Ne.symm hi)))
     let ts : Finset ℝ := ({0, 1} : Finset ℝ) ∪
      ((bt.filter fun w => w ∈ segment ℝ (u i) (v i)).image fun w =>
       @inner ℝ PL _ e (w - u i) / ‖e‖ ^ 2)
     let L : List ℝ := ts.sort (· ≤ ·)
     rcases Zw.mp hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
     let w := (1 - t) • u i + t • v i
     have a1 : w = u i + t • e := by simp [w, e, Xn, Xm]; abel
     have aJ : t ∉ ts := by
      intro ht; simp only [ts, MC, Xh, Xg, Xe, Mz] at ht
      rcases ht with (rfl | rfl) | ⟨y, ⟨bS, a3⟩, bP⟩
      · simp only [XF, Xp, zero_smul, XD] at bT
        exact bT (MA _ (MA _ (Mi0 u (My i))))
      · simp only [XG, zero_smul, Xp, XE] at bT
        exact bT (MA _ (MB _ (Mi0 v (My i))))
      · rcases Zw.mp a3 with ⟨s, _, rfl⟩
        have hS0 : (1 - s) • u i + s • v i - u i = s • e := by simp [e, Xn, Xm]; abel
        rw [hS0, Wm, Wn, mul_div_cancel_right₀ _ he2.ne'] at bP; subst bP; exact bT bS
     have bu : (0 : ℝ) ∈ L := (ts.mem_sort (· ≤ ·)).mpr (by simp [ts])
     have bv : (1 : ℝ) ∈ L := (ts.mem_sort (· ≤ ·)).mpr (by simp [ts])
     let bU : Finset ℝ := ts.filter (· < t)
     have an : bU.Nonempty := ⟨0, Mz.mpr ⟨by simp [ts], UD ht0 fun h => aJ (h ▸ by simp [ts])⟩⟩
     let bs := bU.max' an; have az : bs ∈ ts := (Mz.mp (bU.max'_mem an)).1
     have ay : bs < t := (Mz.mp (bU.max'_mem an)).2
     rcases M1.mp ((ts.mem_sort (· ≤ ·)).mpr az) with ⟨r, hr, bw⟩
     rcases M1.mp bv with ⟨r1, bJ, a9⟩
     have ah : r < r1 := by
      by_contra hge
      have hle : r1 ≤ r := UG.mp hge
      rcases W3 hle with rfl | hlt
      · linarith
      · have := M0.mp (Zz ts) r1 r bJ hr hlt; linarith
     have ar : r + 1 < L.length := by omega
     have g : t < L[r + 1] := by
      have ag : L[r + 1] ∈ ts := (ts.mem_sort (· ≤ ·)).mp (UY ar)
      by_contra hge
      have hlt : L[r + 1] < t := UD (UG.mp hge) fun h => aJ (h ▸ ag)
      have hle : L[r + 1] ≤ bs := bU.le_max' _ (Mz.mpr ⟨ag, hlt⟩)
      have bB : L[r] < L[r + 1] := M0.mp (Zz ts) r (r + 1) hr ar (by omega); linarith
     let S := openSegment ℝ (u i + L[r] • e) (u i + L[r + 1] • e)
     have aD : S ∈ aj := by
      refine mem_biUnion.mpr ⟨i, My i, ?_⟩
      simp only [ab, dif_neg hi]
      refine Xe.mpr ⟨r, mem_range.mpr (by change r < L.length - 1; omega), ?_⟩
      rw [Zs L 0 hr, Zs L 0 ar]
     let j : Fin K := a8.symm ⟨S, aD⟩
     have bF : openSegment ℝ (fa j) (fb j) = S := by
      have := (hEq j).symm; simpa [j] using this
     have aA : w ∈ S := by
      let s : ℝ := (t - L[r]) / (L[r + 1] - L[r])
      have aQ : L[r] < L[r + 1] := by linarith
      simp only [S, openSegment_eq_image]
      refine ⟨s, ⟨Wd (by linarith) (by linarith),
       (WV (by linarith)).mpr (by linarith)⟩, ?_⟩
      have bh : (1 - s) * L[r] + s * L[r + 1] = t := by
       have bc : L[r + 1] - L[r] ≠ 0 := by linarith
       simp only [s]; field_simp; ring
      rw [a1]
      calc (1 - s) • (u i + L[r] • e) + s • (u i + L[r + 1] • e)
          = u i + ((1 - s) * L[r] + s * L[r + 1]) • e := by simp [Xl, Xo, Xn]; abel
        _ = u i + t • e := by rw [bh]
     have bd : S ⊆ segment ℝ (u i) (v i) ∨ Disjoint S (segment ℝ (u i) (v i)) := by
      have h := hdich j i; rwa [hEq j, bF] at h
     have aE : S ⊆ segment ℝ (u i) (v i) := bd.resolve_right (Wz.mpr ⟨w, aA, hz⟩)
     exact ⟨j, bF.symm ▸ aE, bF.symm ▸ aA⟩
private lemma ZM {X : Set PL} (hX : Gd X) {n : ℕ} (P : Fin n → Set PL) (hP : ∀ i, Gd (P i))
 (bc : (⋃ i, P i) = X) (aS : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
 H1 (frontier X) < ⊤ ∧ (∀ i, H1 (frontier (P i)) < ⊤) ∧ (∑ i : Fin n, H1 (frontier (P i))) =
  H1 (frontier X) + 2 * H1 ((⋃ i, frontier (P i)) \ frontier X) := by
 classical
 rcases hX with ⟨an, _, aO, mX, uX, vX, aP⟩
 choose mP uP vP pF0 using fun i => (hP i).2.2.2
 have aA : H1 (frontier X) < ⊤ := by
  rw [aP]; refine Ma (Mf H1 _) ?_
  simp_rw [ZA]
  exact Mw.mpr fun _ _ => eT
 have aw : ∀ i, H1 (frontier (P i)) < ⊤ := fun i => by
  rw [pF0 i]; refine Ma (Mf H1 _) ?_
  simp_rw [ZA]
  exact Mw.mpr fun _ _ => eT
 let av := Fin mX ⊕ (Σ i : Fin n, Fin (mP i))
 let a9 : Fin (Fintype.card av) ≃ av := (Fintype.equivFin av).symm
 let U : Fin (Fintype.card av) → PL := fun r =>
  match a9 r with
  | .inl a => uX a
  | .inr ⟨i, b⟩ => uP i b
 let W : Fin (Fintype.card av) → PL := fun r =>
  match a9 r with
  | .inl a => vX a
  | .inr ⟨i, b⟩ => vP i b
 rcases ZL U W with ⟨V, K, a, b, az, bz, hdisjV, a3, hdich, aj⟩
 let E : Fin K → Set PL := fun j => openSegment ℝ (a j) (b j)
 have ad : ∀ (F : Set PL) (b8 : Fin (Fintype.card av) → Prop),
  F = (⋃ r, if b8 r then segment ℝ (U r) (W r) else ∅) →
  (∀ j, E j ⊆ F ∨ Disjoint (E j) F) ∧ H1 F = ∑ j : Fin K, if E j ⊆ F then H1 (E j) else 0 := by
  intro F b8 ba
  have bC : ∀ j, E j ⊆ F ∨ Disjoint (E j) F := by
   intro j
   by_cases bE : ∃ r, b8 r ∧ E j ⊆ segment ℝ (U r) (W r)
   · rcases bE with ⟨r, bQ, hS0⟩
     exact Or.inl (hS0.trans fun z hz => ba ▸ M2.mpr ⟨r, by simp [bQ, hz]⟩)
   · refine Or.inr ?_
     rw [ba, Set.disjoint_iUnion_right]; intro r
     by_cases bQ : b8 r
     · simp only [if_pos bQ]
       exact (hdich j r).resolve_left fun h => bE ⟨r, bQ, h⟩
     · simp [bQ]
  refine ⟨bC, ?_⟩
  have bu : F \ V = ⋃ j : Fin K, if E j ⊆ F then E j else ∅ := by
   ext z; simp only [Set.mem_sdiff, M2]; constructor
   · rintro ⟨b0, b2⟩; rw [ba, M2] at b0
     rcases b0 with ⟨r, b5⟩
     by_cases bQ : b8 r
     · simp only [if_pos bQ] at b5
       rcases aj r z ⟨b5, b2⟩ with ⟨j, hS0, hj⟩
       have br : E j ⊆ F := hS0.trans fun w hw => ba ▸ M2.mpr ⟨r, by simp [bQ, hw]⟩
       exact ⟨j, by rw [if_pos br]; exact hj⟩
     · simp [bQ] at b5
   · rintro ⟨j, hj⟩
     by_cases br : E j ⊆ F
     · rw [if_pos br] at hj; exact ⟨br hj, M3.mp (hdisjV j) hj⟩
     · rw [if_neg br] at hj; exact hj.elim
  rw [← ZG F V az, bu, measure_iUnion, tsum_fintype]
  · congr 1; ext j; by_cases h : E j ⊆ F <;> simp [h]
  · intro j₁ j₂ hj
    change Disjoint (if E j₁ ⊆ F then E j₁ else ∅) (if E j₂ ⊆ F then E j₂ else ∅)
    by_cases h1 : E j₁ ⊆ F <;> by_cases h2 : E j₂ ⊆ F
    · rw [if_pos h1, if_pos h2]; exact a3 hj
    · rw [if_pos h1, if_neg h2]; exact Set.disjoint_empty _
    · rw [if_neg h1]; exact Set.empty_disjoint _
    · rw [if_neg h1]; exact Set.empty_disjoint _
  · intro j
    by_cases h : E j ⊆ F
    · simp only [if_pos h]; exact ZE _ _
    · simp [h]
 have aB : frontier X = ⋃ r, if (∃ c, a9 r = .inl c) then segment ℝ (U r) (W r) else ∅ := by
  rw [aP]; ext z; simp only [M2]; constructor
  · rintro ⟨c, hc⟩; refine ⟨a9.symm (.inl c), ?_⟩
    rw [if_pos ⟨c, by simp⟩]; simpa [U, W] using hc
  · rintro ⟨r, hr⟩
    by_cases h : ∃ c, a9 r = .inl c
    · rcases h with ⟨c, hc⟩; rw [if_pos ⟨c, hc⟩] at hr; exact ⟨c, by simpa [U, W, hc] using hr⟩
    · rw [if_neg h] at hr; exact hr.elim
 have ax : ∀ i, frontier (P i) =
  ⋃ r, if (∃ c, a9 r = .inr ⟨i, c⟩) then segment ℝ (U r) (W r) else ∅ := by
  intro i; rw [pF0 i]; ext z; simp only [M2]; constructor
  · rintro ⟨c, hc⟩; refine ⟨a9.symm (.inr ⟨i, c⟩), ?_⟩
    rw [if_pos ⟨c, by simp⟩]; simpa [U, W] using hc
  · rintro ⟨r, hr⟩
    by_cases h : ∃ c, a9 r = .inr ⟨i, c⟩
    · rcases h with ⟨c, hc⟩; rw [if_pos ⟨c, hc⟩] at hr; exact ⟨c, by simpa [U, W, hc] using hr⟩
    · rw [if_neg h] at hr; exact hr.elim
 have ⟨hdX, hH1X⟩ := ad (frontier X) (fun r => ∃ c, a9 r = .inl c) (by convert aB)
 have bD : ∀ i j, E j ⊆ frontier (P i) ∨ Disjoint (E j) (frontier (P i)) :=
  fun i => (ad (frontier (P i)) (fun r => ∃ c, a9 r = .inr ⟨i, c⟩) (by convert ax i)).1
 have bb : ∀ i, H1 (frontier (P i)) =
  ∑ j : Fin K, if E j ⊆ frontier (P i) then H1 (E j) else 0 :=
  fun i => (ad (frontier (P i)) (fun r => ∃ c, a9 r = .inr ⟨i, c⟩) (by convert ax i)).2
 let a6 : Set PL := (⋃ i, frontier (P i)) \ frontier X
 have am : H1 a6 =
  ∑ j : Fin K, if (¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i)) then H1 (E j) else 0 := by
  have ay : a6 \ V = ⋃ j : Fin K,
   if (¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i)) then E j else ∅ := by
   ext z; simp only [a6, Set.mem_sdiff, M2]; constructor
   · rintro ⟨⟨⟨i, b4⟩, b3⟩, b2⟩; rw [ax i, M2] at b4
     rcases b4 with ⟨r, b5⟩
     by_cases bQ : ∃ c, a9 r = .inr ⟨i, c⟩
     · rw [if_pos bQ] at b5
       rcases aj r z ⟨b5, b2⟩ with ⟨j, hS0, hj⟩
       have bs : E j ⊆ frontier (P i) := hS0.trans fun w hw =>
        ax i ▸ M2.mpr ⟨r, by rw [if_pos bQ]; exact hw⟩
       have bM : ¬ E j ⊆ frontier X := fun h => b3 (h hj)
       exact ⟨j, by rw [if_pos ⟨bM, i, bs⟩]; exact hj⟩
     · rw [if_neg bQ] at b5; exact b5.elim
   · rintro ⟨j, hj⟩
     by_cases h : ¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i)
     · rw [if_pos h] at hj
       rcases h with ⟨bM, i, bs⟩
       have bh : Disjoint (E j) (frontier X) := (hdX j).resolve_left bM
       exact ⟨⟨⟨i, bs hj⟩, M3.mp bh hj⟩, M3.mp (hdisjV j) hj⟩
     · rw [if_neg h] at hj; exact hj.elim
  rw [← ZG a6 V az, ay, measure_iUnion, tsum_fintype]
  · congr 1; ext j
    by_cases h : ¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i) <;> simp [h]
  · intro j₁ j₂ hj
    change Disjoint (if ¬ E j₁ ⊆ frontier X ∧ ∃ i, E j₁ ⊆ frontier (P i) then E j₁ else ∅)
     (if ¬ E j₂ ⊆ frontier X ∧ ∃ i, E j₂ ⊆ frontier (P i) then E j₂ else ∅)
    by_cases h1 : ¬ E j₁ ⊆ frontier X ∧ ∃ i, E j₁ ⊆ frontier (P i) <;>
     by_cases h2 : ¬ E j₂ ⊆ frontier X ∧ ∃ i, E j₂ ⊆ frontier (P i)
    · rw [if_pos h1, if_pos h2]; exact a3 hj
    · rw [if_pos h1, if_neg h2]; exact Set.disjoint_empty _
    · rw [if_neg h1]; exact Set.empty_disjoint _
    · rw [if_neg h1]; exact Set.empty_disjoint _
  · intro j
    by_cases h : ¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i)
    · rw [if_pos h]; exact ZE _ _
    · simp [h]
 have aW : ∀ j : Fin K, (univ.filter fun i : Fin n => E j ⊆ frontier (P i)).card =
  (if E j ⊆ frontier X then 1 else 0) +
   2 * (if ¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i) then 1 else 0) := by
  intro j; let b7 : PL := (1 / 2 : ℝ) • a j + (1 / 2 : ℝ) • b j
  have aH : b7 ∈ E j := Zv.mpr ⟨1 / 2, by norm_num, by simp only [b7]; norm_num⟩
  let ab : Set PL := ({a j, b j} : Set PL) ∪ ⋃ r : Fin (Fintype.card av),
   if E j ⊆ segment ℝ (U r) (W r) then ∅ else segment ℝ (U r) (W r)
  have g : IsClosed ab := (((Set.finite_singleton (b j)).insert (a j)).isClosed).union <|
   isClosed_iUnion_of_finite fun r => by
    by_cases h : E j ⊆ segment ℝ (U r) (W r)
    · simp [h]
    · simp only [if_neg h]; exact (Zr _ _).isClosed
  have e : b7 ∉ ab := by
   rintro ((hma | hmb) | hU)
   · exact bz j (by
      have : (1 / 2 : ℝ) • (b j - a j) = 0 := by
       calc (1 / 2 : ℝ) • (b j - a j) = b7 - a j := by simp only [b7]; module
         _ = 0 := X2.mpr hma
      exact (X2.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))).symm)
   · exact bz j (by
      have : (1 / 2 : ℝ) • (a j - b j) = 0 := by
       calc (1 / 2 : ℝ) • (a j - b j) = b7 - b j := by simp only [b7]; module
         _ = 0 := X2.mpr hmb
      exact X2.mp ((smul_eq_zero.mp this).resolve_left (by norm_num)))
   · rcases M2.mp hU with ⟨r, hr⟩
     by_cases h : E j ⊆ segment ℝ (U r) (W r)
     · simp [h] at hr
     · rw [if_neg h] at hr; exact M3.mp ((hdich j r).resolve_left h) aH hr
  rcases Wr.mp g.isOpen_compl b7 e with ⟨ε, hε, aQ⟩
  let bq := b j - a j; have bi : 0 < ‖bq‖ := Uu.mpr (WL.mpr (bz j).symm)
  let a8 : Set PL := {z ∈ ball b7 ε | 0 < zy bq (z - a j)}
  let a7 : Set PL := {z ∈ ball b7 ε | zy bq (z - a j) < 0}
  have d : ∀ {z : PL}, z ∈ ball b7 ε → zy bq (z - a j) ≠ 0 →
   ∀ r, z ∉ segment ℝ (U r) (W r) := by
   intro z hz bB r b5
   by_cases hS0 : E j ⊆ segment ℝ (U r) (W r)
   · have ao : segment ℝ (U r) (W r) ⊇ segment ℝ (a j) (b j) :=
      Zy (bz j) ▸ Cm0 hS0 (Zr _ _).isClosed
     have aC : a j ∈ segment ℝ (U r) (W r) := ao (Mk _ _)
     have aD : b j ∈ segment ℝ (U r) (W r) := ao (Ml _ _)
     rcases Zw.mp aC with ⟨ta, _, bR⟩
     rcases Zw.mp aD with ⟨tb, _, bS⟩
     rcases Zw.mp b5 with ⟨tz, _, bT⟩
     have h1 : bq = (tb - ta) • (W r - U r) := by
      simp only [bq]; rw [← bR, ← bS]; simp [Xn, Xm]; abel
     have h2 : z - a j = (tz - ta) • (W r - U r) := by rw [← bR, ← bT]; simp [Xn, Xm]; abel
     rw [h1, h2, zF, zE, zA, Xz, Xz] at bB; exact bB rfl
   · exact aQ hz (Or.inr (M2.mpr ⟨r, by rw [if_neg hS0]; exact b5⟩))
  have aq : zy bq (b7 - a j) = 0 := by
   have : b7 - a j = (1 / 2 : ℝ) • bq := by simp [b7, bq, Xm]; module
   rw [this, zE, zA, Xz]
  let bp : PL := pt (-py bq) (px bq)
  have au : ‖bp‖ = ‖bq‖ := by rw [zq, zq]; simp only [bp, Z, J]; congr 1; ring
  have aX : zy bq bp = ‖bq‖ ^ 2 := by rw [zy, zp]; simp only [bp, Z, J]; ring
  have ah : a8.Nonempty := by
   let z := b7 + (ε / (2 * ‖bq‖)) • bp
   refine ⟨z, ?_, ?_⟩
   · rw [Wq, W1]; simp only [z, K03, X5, au]; rw [Mb (Wa hε.le (by positivity))]
     have hne : ‖bq‖ ≠ 0 := bi.ne'
     have : ε / (2 * ‖bq‖) * ‖bq‖ = ε / 2 := by field_simp
     linarith
   · have : z - a j = (b7 - a j) + (ε / (2 * ‖bq‖)) • bp := by simp [z]; abel
     rw [this, zC, aq, XE, zE, aX]; positivity
  have ag : a7.Nonempty := by
   let z := b7 - (ε / (2 * ‖bq‖)) • bp
   refine ⟨z, ?_, ?_⟩
   · rw [Wq, W1]; simp only [z, sub_sub_cancel_left, norm_neg, X5, au]
     rw [Mb (Wa hε.le (by positivity))]; have hne : ‖bq‖ ≠ 0 := bi.ne'
     have : ε / (2 * ‖bq‖) * ‖bq‖ = ε / 2 := by field_simp
     linarith
   · have : z - a j = (b7 - a j) - (ε / (2 * ‖bq‖)) • bp := by simp [z]; abel
     rw [this, zD, aq, zero_sub, zE, aX]
     have : 0 < ε / (2 * ‖bq‖) * ‖bq‖ ^ 2 := by positivity
     linarith
  have u : IsPreconnected a8 := ((convex_ball b7 ε).inter fun x hx y hy c₁ c₂ hc₁ hc₂ hU0 => by
   change 0 < zy bq _
   have : c₁ • x + c₂ • y - a j = c₁ • (x - a j) + c₂ • (y - a j) := by
    calc c₁ • x + c₂ • y - a j = c₁ • x + c₂ • y - (c₁ + c₂) • a j := by
          rw [hU0, Xp]
      _ = c₁ • (x - a j) + c₂ • (y - a j) := by rw [Xo, Xm, Xm]; abel
   rw [this, zC, zE, zE]; have bY : 0 < zy bq (x - a j) := hx
   have bZ : 0 < zy bq (y - a j) := hy
   rcases W3 hc₁ with rfl | hc₁'
   · simp only [XE] at hU0; subst hU0; linarith
   · exact add_pos_of_pos_of_nonneg (Wc hc₁' bY) (W9 hc₂ bZ.le)).isPreconnected
  have q : IsPreconnected a7 := ((convex_ball b7 ε).inter fun x hx y hy c₁ c₂ hc₁ hc₂ hU0 => by
   change zy bq _ < 0
   have : c₁ • x + c₂ • y - a j = c₁ • (x - a j) + c₂ • (y - a j) := by
    calc c₁ • x + c₂ • y - a j = c₁ • x + c₂ • y - (c₁ + c₂) • a j := by
          rw [hU0, Xp]
      _ = c₁ • (x - a j) + c₂ • (y - a j) := by rw [Xo, Xm, Xm]; abel
   rw [this, zC, zE, zE]; have bY : zy bq (x - a j) < 0 := hx
   have bZ : zy bq (y - a j) < 0 := hy
   rcases W3 hc₁ with rfl | hc₁'
   · simp only [XE] at hU0; subst hU0; linarith
   · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hc₁' bY)
      (mul_nonpos_of_nonneg_of_nonpos hc₂ bZ.le)).isPreconnected
  have o : b7 ∈ closure a8 := by
   rw [Ws]; intro δ hδ; let η := min (ε / 2) (δ / 2)
   have hη : 0 < η := lt_min (Hp0 hε) (Hp0 hδ)
   refine ⟨b7 + (η / ‖bq‖) • bp, ⟨?_, ?_⟩, ?_⟩
   · rw [Wq, W1, K03, X5, au, Mb (Wa hη.le bi.le), W8 _ bi.ne']
     exact Ma (min_le_left _ _) (half_lt_self hε)
   · have : b7 + (η / ‖bq‖) • bp - a j = (b7 - a j) + (η / ‖bq‖) • bp := by abel
     rw [this, zC, aq, XE, zE, aX]; positivity
   · rw [W1, sub_add_cancel_left, norm_neg, X5, au, Mb (Wa hη.le bi.le), W8 _ bi.ne']
     exact Ma (min_le_right _ _) (half_lt_self hδ)
  have l : b7 ∈ closure a7 := by
   rw [Ws]; intro δ hδ; let η := min (ε / 2) (δ / 2)
   have hη : 0 < η := lt_min (Hp0 hε) (Hp0 hδ)
   refine ⟨b7 - (η / ‖bq‖) • bp, ⟨?_, ?_⟩, ?_⟩
   · rw [Wq, W1, sub_sub_cancel_left, norm_neg, X5, au, Mb (Wa hη.le bi.le), W8 _ bi.ne']
     exact Ma (min_le_left _ _) (half_lt_self hε)
   · have : b7 - (η / ‖bq‖) • bp - a j = (b7 - a j) - (η / ‖bq‖) • bp := by abel
     rw [this, zD, aq, zero_sub, zE, aX]
     have : 0 < η / ‖bq‖ * ‖bq‖ ^ 2 := by positivity
     linarith
   · rw [W1, Ss0, X5, au, Mb (Wa hη.le bi.le), W8 _ bi.ne']
     exact Ma (min_le_right _ _) (half_lt_self hδ)
  have aa : ∀ {H S : Set PL}, IsPreconnected H → IsClosed S →
   Disjoint H (frontier S) → H ⊆ interior S ∨ Disjoint H S := by
   intro H S bw bx hd
   have aE : H ⊆ interior S ∪ Sᶜ := fun z hz => by
    by_cases b1 : z ∈ S
    · left
      by_contra hni
      exact M3.mp hd hz ⟨Mi b1, hni⟩
    · exact Or.inr b1
   rcases isPreconnected_iff_subset_of_disjoint.mp bw (interior S) (Sᶜ)
    Wg bx.isOpen_compl aE
    (Set.subset_empty_iff.mp fun z ⟨_, hz1, hz2⟩ => hz2 (Mg hz1)) with h1 | h2
   · exact Or.inl h1
   · exact Or.inr (M3.mpr fun z hz => h2 hz)
  have ak : ∀ {H : Set PL}, (∀ z ∈ H, z ∈ ball b7 ε ∧ zy bq (z - a j) ≠ 0) →
   Disjoint H (frontier X) ∧ ∀ i, Disjoint H (frontier (P i)) := by
   intro H hH
   refine ⟨M3.mpr fun z hz b3 => ?_, fun i =>
    M3.mpr fun z hz hzP => ?_⟩
   · rcases M2.mp (aB ▸ b3) with ⟨r, hr⟩
     by_cases hs : ∃ c, a9 r = .inl c
     · rw [if_pos hs] at hr; exact d (hH z hz).1 (hH z hz).2 r hr
     · simp [hs] at hr
   · rcases M2.mp (ax i ▸ hzP) with ⟨r, hr⟩
     by_cases hs : ∃ c, a9 r = .inr ⟨i, c⟩
     · rw [if_pos hs] at hr; exact d (hH z hz).1 (hH z hz).2 r hr
     · simp [hs] at hr
  have ⟨hdXp, hdPp⟩ := ak (H := a8) fun z hz => ⟨hz.1, hz.2.ne'⟩
  have ⟨hdXn, hdPn⟩ := ak (H := a7) fun z hz => ⟨hz.1, hz.2.ne⟩
  have aR : ∀ (S : Set PL), IsClosed S → closure (interior S) = S →
   (E j ⊆ frontier S ∨ Disjoint (E j) (frontier S)) →
   Disjoint a8 (frontier S) → Disjoint a7 (frontier S) →
   (E j ⊆ frontier S ↔ ((a8 ⊆ interior S) ≠ (a7 ⊆ interior S))) := by
   intro S bx aN bd bg bf; have hp := aa u bx bg; have hn := aa q bx bf
   have ar : E j ⊆ frontier S ↔ b7 ∈ frontier S :=
    ⟨fun h => h aH, fun h => bd.resolve_right (Wz.mpr ⟨b7, aH, h⟩)⟩
   rw [ar]; constructor
   · intro bJ bj
     by_cases bN : a8 ⊆ interior S
     · have bL : a7 ⊆ interior S := bj ▸ bN
       have ae : ball b7 ε ⊆ S := by
        intro z hz
        rcases lt_trichotomy (zy bq (z - a j)) 0 with hlt | heq | bF
        · exact Mg (bL ⟨hz, hlt⟩)
        · have bn : z ∈ closure a8 := by
           rw [Ws]; intro δ hδ; let η := min ((ε - dist z b7) / 2) (δ / 2)
           have hη : 0 < η := lt_min (Hp0 (Wf.mpr hz)) (Hp0 hδ)
           refine ⟨z + (η / ‖bq‖) • bp, ⟨?_, ?_⟩, ?_⟩
           · rw [Wq]
             have hd1 : dist (z + (η / ‖bq‖) • bp) z = η := by
              rw [W1, K03, X5, au, Mb (Wa hη.le bi.le), W8 _ bi.ne']
             have : η ≤ (ε - dist z b7) / 2 := min_le_left _ _
             linarith [dist_triangle (z + (η / ‖bq‖) • bp) z b7]
           · have : z + (η / ‖bq‖) • bp - a j = (z - a j) + (η / ‖bq‖) • bp := by abel
             rw [this, zC, heq, XE, zE, aX]; positivity
           · rw [W1, sub_add_cancel_left, norm_neg, X5, au, Mb (Wa hη.le bi.le), W8 _ bi.ne']
             exact Ma (min_le_right _ _) (half_lt_self hδ)
          exact Cm0 (bN.trans Mg) bx bn
        · exact Mg (bN ⟨hz, bF⟩)
       exact bJ.2 (mem_interior.mpr ⟨ball b7 ε, ae, Metric.isOpen_ball,
        Metric.mem_ball_self hε⟩)
     · have bL : ¬ a7 ⊆ interior S := fun h => bN (bj.symm ▸ h)
       have bP : Disjoint a8 S := hp.resolve_left bN
       have hnd : Disjoint a7 S := hn.resolve_left bL
       have v : Disjoint (ball b7 ε) (interior S) := by
        rw [M3]; intro z hz b4
        rcases lt_trichotomy (zy bq (z - a j)) 0 with hlt | heq | bF
        · exact M3.mp hnd ⟨hz, hlt⟩ (Mg b4)
        · rcases Wr.mp (Metric.isOpen_ball.inter Wg) z ⟨hz, b4⟩
           with ⟨δ, hδ, hδsub⟩
          let w := z + (δ / (2 * ‖bq‖)) • bp
          have hw : w ∈ ball z δ := by
           rw [Wq, W1, K03, X5, au]; rw [Mb (Wa hδ.le (by positivity))]
           have hne : ‖bq‖ ≠ 0 := bi.ne'
           have : δ / (2 * ‖bq‖) * ‖bq‖ = δ / 2 := by field_simp
           linarith
          have a5 : 0 < zy bq (w - a j) := by
           have : w - a j = (z - a j) + (δ / (2 * ‖bq‖)) • bp := add_sub_right_comm z _ (a j)
           rw [this, zC, heq, XE, zE, aX]; positivity
          exact M3.mp bP ⟨(hδsub hw).1, a5⟩ (Mg (hδsub hw).2)
        · exact M3.mp bP ⟨hz, bF⟩ (Mg b4)
       have al : b7 ∉ closure (interior S) := fun bA => by
        rcases Ws.mp bA ε hε with ⟨z, b4, hz⟩
        rw [XP] at hz; exact M3.mp v hz b4
       rw [aN, ← bx.closure_eq] at al; exact al bJ.1
   · intro hne
     by_cases bN : a8 ⊆ interior S
     · have bL : Disjoint a7 S :=
        hn.resolve_left fun h => hne (propext ⟨fun _ => h, fun _ => bN⟩)
       refine ⟨Mi (Cm0 (bN.trans Mg) bx o), fun bK => ?_⟩
       rcases Wr.mp Wg b7 bK with ⟨r, hr, a4⟩
       rcases Ws.mp l r hr with ⟨w, bW, bU⟩
       have bV : w ∈ ball b7 r := by rw [Wq, XP]; exact bU
       exact M3.mp bL bW (Mg (a4 bV))
     · have bL : a7 ⊆ interior S := by
        by_contra h
        exact hne (propext ⟨fun h1 => absurd h1 bN, fun h2 => absurd h2 h⟩)
       have bP : Disjoint a8 S := hp.resolve_left bN
       refine ⟨Mi (Cm0 (bL.trans Mg) bx l), fun bK => ?_⟩
       rcases Wr.mp Wg b7 bK with ⟨r, hr, a4⟩
       rcases Ws.mp o r hr with ⟨w, bX, bU⟩
       have bV : w ∈ ball b7 r := by rw [Wq, XP]; exact bU
       exact M3.mp bP bX (Mg (a4 bV))
  have aG := aR X an.isClosed aO (hdX j) hdXp hdXn
  have aF : ∀ i, E j ⊆ frontier (P i) ↔ ((a8 ⊆ interior (P i)) ≠ (a7 ⊆ interior (P i))) :=
   fun i => aR (P i) (hP i).1.isClosed (hP i).2.2.1 (bD i j) (hdPp i) (hdPn i)
  have p : ∀ {H : Set PL}, H.Nonempty → IsPreconnected H → (∀ i, Disjoint H (frontier (P i))) →
   (H ⊆ interior X → ∃! i : Fin n, H ⊆ interior (P i)) ∧
   (Disjoint H X → ∀ i : Fin n, ¬ H ⊆ interior (P i)) := by
   intro H ⟨zH, hzH⟩ bw hdHP
   refine ⟨fun bv => ?_, fun be i hi =>
    M3.mp be hzH (bc ▸ M2.mpr ⟨i, Mg (hi hzH)⟩)⟩
   have b3 : zH ∈ X := Mg (bv hzH)
   rcases M2.mp (bc ▸ b3) with ⟨i0, bo⟩
   have bG : H ⊆ interior (P i0) := (aa bw (hP i0).1.isClosed (hdHP i0)).resolve_right
    (Wz.mpr ⟨zH, hzH, bo⟩)
   refine ⟨i0, bG, fun i hi => ?_⟩
   by_contra hne
   exact M3.mp (aS hne) (hi hzH) (bG hzH)
  have aL := p ah u hdPp; have aK := p ag q hdPn; have bO := aa u an.isClosed hdXp
  have bM := aa q an.isClosed hdXn
  rcases bO with a2 | aM <;> rcases bM with aY | aI
  · have bl : ¬ E j ⊆ frontier X := fun h => (aG.mp h) (by simp [a2, aY])
    rcases aL.1 a2 with ⟨ip, bI, aV⟩
    rcases aK.1 aY with ⟨b6, bH, aU⟩
    by_cases heq : ip = b6
    · subst heq
      have a1 : ∀ i, ¬ E j ⊆ frontier (P i) := fun i hi => by
       apply aF i |>.mp hi
       by_cases bk : i = ip
       · subst bk; simp [bI, bH]
       · have h1 : ¬ a8 ⊆ interior (P i) := fun h => bk (aV i h)
         have h2 : ¬ a7 ⊆ interior (P i) := fun h => bk (aU i h)
         simp [h1, h2]
      have aT : (univ.filter fun i : Fin n => E j ⊆ frontier (P i)) = ∅ := by
       ext i; simp [a1 i]
      have aJ : ¬ ∃ i, E j ⊆ frontier (P i) := fun ⟨i, hi⟩ => a1 i hi
      simp [aT, bl, aJ]
    · have aT : (univ.filter fun i : Fin n => E j ⊆ frontier (P i)) = {ip, b6} := by
       ext i; simp only [Mz, My, true_and, Xh, Xg, aF]; constructor
       · intro bm
         by_cases h1 : a8 ⊆ interior (P i)
         · exact Or.inl (aV i h1)
         · have h2 : a7 ⊆ interior (P i) := by
            by_contra h2; exact bm (by simp [h1, h2])
           exact Or.inr (aU i h2)
       · rintro (hi | hi)
         · rw [hi]; intro h; exact heq (aU ip (Eq.mp h bI))
         · rw [hi]; intro h; exact heq (aV b6 (Eq.mpr h bH)).symm
      have bE : ∃ i, E j ⊆ frontier (P i) := ⟨ip, by
       have : ip ∈ ({ip, b6} : Finset (Fin n)) := by simp
       rw [← aT, Mz] at this; exact this.2⟩
      simp [aT, Finset.card_pair heq, bl, bE]
  · have aZ : ¬ a7 ⊆ interior X := fun h => M3.mp aI ag.choose_spec (Mg (h ag.choose_spec))
    have bt : E j ⊆ frontier X := aG.mpr (by simp [a2, aZ])
    rcases aL.1 a2 with ⟨ip, bI, aV⟩
    have aT : (univ.filter fun i : Fin n => E j ⊆ frontier (P i)) = {ip} := by
     ext i; simp only [Mz, My, true_and, Xg, aF]; have h2 : ¬ a7 ⊆ interior (P i) := aK.2 aI i
     simp only [h2, ne_eq, eq_iff_iff, iff_false, Classical.not_not]
     exact ⟨aV i, fun h => h ▸ bI⟩
    simp [aT, bt]
  · have a0 : ¬ a8 ⊆ interior X := fun h => M3.mp aM ah.choose_spec (Mg (h ah.choose_spec))
    have bt : E j ⊆ frontier X := aG.mpr (by simp [a0, aY])
    rcases aK.1 aY with ⟨b6, bH, aU⟩
    have aT : (univ.filter fun i : Fin n => E j ⊆ frontier (P i)) = {b6} := by
     ext i; simp only [Mz, My, true_and, Xg, aF]; have h1 : ¬ a8 ⊆ interior (P i) := aL.2 aM i
     simp only [h1, ne_eq, eq_iff_iff, false_iff, Classical.not_not]
     exact ⟨aU i, fun h => h ▸ bH⟩
    simp [aT, bt]
  · have a0 : ¬ a8 ⊆ interior X := fun h => M3.mp aM ah.choose_spec (Mg (h ah.choose_spec))
    have aZ : ¬ a7 ⊆ interior X := fun h => M3.mp aI ag.choose_spec (Mg (h ag.choose_spec))
    have bl : ¬ E j ⊆ frontier X := fun h => (aG.mp h) (by simp [a0, aZ])
    have a1 : ∀ i, ¬ E j ⊆ frontier (P i) := fun i hi =>
     (aF i).mp hi (by simp [aL.2 aM i, aK.2 aI i])
    have aT : (univ.filter fun i : Fin n => E j ⊆ frontier (P i)) = ∅ := by ext i; simp [a1 i]
    have aJ : ¬ ∃ i, E j ⊆ frontier (P i) := fun ⟨i, hi⟩ => a1 i hi
    simp [aT, bl, aJ]
 refine ⟨aA, aw, ?_⟩
 simp_rw [bb]; rw [Finset.sum_comm, hH1X, am, MH, ← MI]
 refine MF rfl fun j _ => ?_
 have af : (∑ i : Fin n, if E j ⊆ frontier (P i) then H1 (E j) else 0) =
  ((univ.filter fun i : Fin n => E j ⊆ frontier (P i)).card : ℝ≥0∞) * H1 (E j) := by
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
 rw [af, aW j]
 by_cases h1 : E j ⊆ frontier X <;>
  by_cases h2 : ¬ E j ⊆ frontier X ∧ ∃ i, E j ⊆ frontier (P i) <;>
  simp [h1, h2, two_mul]
private lemma dissection_seam_balance {A B : Set PL} (hA : Gd A) (hB : Gd B) (D : Ge A B) :
 let d : Set PL := (⋃ i, frontier (D.piece i)) \ frontier A
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier B
 H1 d < ⊤ ∧ H1 seamB < ⊤ ∧ (H1 (frontier A)).toReal + 2 * (H1 d).toReal =
  (H1 (frontier B)).toReal + 2 * (H1 seamB).toReal := by
 intro d seamB; have ⟨hAf, hPf, hidA⟩ := ZM hA D.piece D.polygonal D.cover D.disjointPieces
 have ⟨hBf, _, hidB⟩ := ZM hB (fun i => D.move i '' D.piece i)
  (fun i => z4 (D.move i) (D.polygonal i))
  D.coverMoved D.disjointMoved
 have c : (∑ i : Fin D.n, H1 (frontier (D.move i '' D.piece i))) =
  ∑ i : Fin D.n, H1 (frontier (D.piece i)) := by
  refine MF rfl fun i _ => ?_
  change H1 (frontier ((D.move i).toHomeomorph '' D.piece i)) = _
  rw [← (D.move i).toHomeomorph.image_frontier]; exact MV (D.move i) 1 _
 have b : (∑ i : Fin D.n, H1 (frontier (D.piece i))) < ⊤ := Mw.mpr fun i _ => hPf i
 have hS1 : H1 d < ⊤ := by
  have h2 : 2 * H1 d < ⊤ := Ma (le_add_self.trans hidA.symm.le) b
  exact Ma (by simpa using le_mul_of_one_le_left' (a := H1 d) one_le_two) h2
 have hS2 : H1 seamB < ⊤ := by
  have h2 : 2 * H1 seamB < ⊤ := Ma (le_add_self.trans (hidB.symm.trans c).le) b
  exact Ma (by simpa using le_mul_of_one_le_left' (a := H1 seamB) one_le_two) h2
 have hbal : H1 (frontier A) + 2 * H1 d = H1 (frontier B) + 2 * H1 seamB :=
  hidA.symm.trans (c.symm.trans hidB)
 have e : (2 : ℝ≥0∞) * H1 d ≠ ⊤ := mul_ne_top (by norm_num) hS1.ne
 have g : (2 : ℝ≥0∞) * H1 seamB ≠ ⊤ := mul_ne_top (by norm_num) hS2.ne; refine ⟨hS1, hS2, ?_⟩
 have h := XR toReal hbal; rw [Mn hAf.ne e, Mn hBf.ne g, Mo, Mo, toReal_ofNat] at h
 exact h
private noncomputable def ZN : ℝ := 1 / 100
private noncomputable def ZO : ℝ := 1 / 400
private noncomputable def ZP : ℝ := 399 / 401
private noncomputable def ZQ : ℝ := 7 / 10
private noncomputable def ZR : ℝ := 1
private noncomputable def ZS : ℝ := 399 / 401
private noncomputable def ZT : ℝ := 10001 / 9999
private noncomputable def ZU : ℝ := 200 / 9999
private noncomputable def ZV : ℝ := ZS * ZT
private noncomputable def ZW : ℝ := ZS * ZU
private noncomputable def ZX : ℝ := 1 / 99
private noncomputable def ZY : ℝ := 133 / 13233
private noncomputable def ZZ : ℝ := 800 / 39699
private noncomputable def Z0 : ℝ := 533283333 / 533383333
private noncomputable def Z1 : ℝ := sqrt (1 - Z0 ^ 2)
private lemma Z2 : Z0 ^ 2 + Z1 ^ 2 = 1 := by
 simp only [Z1]; rw [sq_sqrt (by simp only [Z0]; norm_num)]; ring
private lemma Z3 : (1936 : ℝ) / 100000 < Z1 ∧ Z1 < 1937 / 100000 := by
 refine ⟨?_, ?_⟩
 · rw [Z1, lt_sqrt (by norm_num)]; simp only [Z0]; norm_num
 · rw [Z1, sqrt_lt' (by norm_num)]; simp only [Z0]; norm_num
private lemma Z4 : 0 < Z1 := XL (by norm_num) Z3.1
private lemma Z5 : ZR ^ 2 + ZV ^ 2 - 2 * ZR * ZV * Z0 = ZW ^ 2 := by
 simp only [ZR, ZV, ZW, ZS, ZT, ZU, Z0]; norm_num
private lemma Z6 : ZS ^ 2 + ZT ^ 2 - 2 * ZS * ZT * Z0 = ZU ^ 2 := by
 simp only [ZS, ZT, ZU, Z0]; norm_num
private lemma Z7 : (ZR + ZV + ZW) + 2 * ZX = (ZS + ZT + ZU) + 2 * ZY := by
 simp only [ZR, ZV, ZW, ZS, ZT, ZU, ZX, ZY]; norm_num
private lemma Z8 : ZZ = ZX + ZY := by simp only [ZZ, ZX, ZY]; norm_num
private lemma Z9 : ZZ = ZN * (1 + ZP) + ZN * ZZ := by simp only [ZZ, ZN, ZP]; norm_num
private noncomputable def qa : PL := pt Z0 Z1
private noncomputable def qb : PL := pt 0 0
private noncomputable def qc : PL := pt 1 0
private noncomputable def qd : PL := ZV • qa
private noncomputable def qe : PL := pt ZT 0
private noncomputable def qf : PL := ZS • qa
private noncomputable def qg : ℝ := (1 - ZN ^ 2) / 2
private noncomputable def qh : PL := (1 - qg) • qc + qg • qd
private lemma qi : qh = qg • qe + (1 - qg) • qf := by
 apply za <;>
  simp only [qh, qc, qd, qe, qf, qa, qg, ZN, ZV, ZS, ZT, ze, zf, zk, zl, Z, J] <;> ring
private lemma qj : dist qb qc = ZR := by
 refine (UB XQ (by simp [ZR])).mp ?_
 rw [zr]; simp [qb, qc, ZR]
private lemma ql : dist qb qd = ZV := by
 refine (UB XQ (by norm_num [ZV, ZS, ZT])).mp ?_
 rw [zr]; simp only [qb, qd, qa, zk, zl, Z, J, zero_sub, neg_sq]; linear_combination ZV ^ 2 * Z2
private lemma qn : dist qc qd = ZW := by
 refine (UB XQ (by norm_num [ZW, ZS, ZU])).mp ?_
 rw [zr]; simp only [qc, qd, qa, zk, zl, Z, J]; have h1 := Z5; simp only [ZR] at h1
 linear_combination ZV ^ 2 * Z2 + h1
private lemma qo : dist qb qe = ZT := by
 refine (UB XQ (by norm_num [ZT])).mp ?_
 rw [zr]; simp [qb, qe, ZT]
private lemma qp : dist qb qf = ZS := by
 refine (UB XQ (by norm_num [ZS])).mp ?_
 rw [zr]; simp only [qb, qf, qa, zk, zl, Z, J, zero_sub, neg_sq]; linear_combination ZS ^ 2 * Z2
private lemma qq : dist qe qf = ZU := by
 refine (UB XQ (by norm_num [ZU])).mp ?_
 rw [zr]; simp only [qe, qf, qa, zk, zl, Z, J]; linear_combination ZS ^ 2 * Z2 + Z6
private lemma qr : dist qh qf = ZN := by
 rw [qi, W1]
 have hS0 : qg • qe + (1 - qg) • qf - qf = qg • (qe - qf) := by rw [Xn, Xp, Xm]; abel
 rw [hS0, X5, ← W1, qq, Mb (by norm_num [qg, ZN])]; simp only [qg, ZN, ZU]; norm_num
private lemma qs : dist qh qc = ZN * ZP := by
 rw [W1]
 have hS0 : qh - qc = qg • (qd - qc) := by simp only [qh, Xn, Xp, Xm]; abel
 rw [hS0, X5, ← W1, XP, qn, Mb (by norm_num [qg, ZN])]
 simp only [qg, ZN, ZP, ZW, ZS, ZU]; norm_num
private lemma qt : dist qh qd = ZN * ZV := by
 rw [W1]
 have hS0 : qh - qd = (1 - qg) • (qc - qd) := by simp only [qh, Xn, Xp, Xm]; abel
 rw [hS0, X5, show ‖qc - qd‖ = dist qc qd from (W1 _ _).symm, qn, Mb (by norm_num [qg, ZN])]
 simp only [qg, ZN, ZV, ZW, ZS, ZT, ZU]; norm_num
private lemma qu : dist qh qe = ZN * ZT := by
 rw [qi, W1]
 have hS0 : qg • qe + (1 - qg) • qf - qe = (1 - qg) • (qf - qe) := by simp only [Xn, Xp, Xm]; abel
 rw [hS0, X5, show ‖qf - qe‖ = dist qe qf by
  rw [← W1, XP], qq,
  Mb (by norm_num [qg, ZN])]
 simp only [qg, ZN, ZT, ZU]; norm_num
private noncomputable def qv (x y : ℝ) : PL := pt (x + y * Z0) (y * Z1)
private lemma qw (x₁ y₁ x₂ y₂ : ℝ) : zy (qv x₁ y₁) (qv x₂ y₂) = (x₁ * y₂ - y₁ * x₂) * Z1 := by
 simp only [zy, qv, Z, J]; ring
private lemma qx (x₁ y₁ x₂ y₂ : ℝ) : qv x₁ y₁ - qv x₂ y₂ = qv (x₁ - x₂) (y₁ - y₂) := by
 apply za <;> simp [qv] <;> ring
private lemma qy {k : ℕ} (vx vy : Fin (k + 3) → ℝ) (h : ∀ i j : Fin (k + 3), j ≠ i → j ≠ z5 i →
 0 < (vx (z5 i) - vx i) * (vy j - vy i) - (vy (z5 i) - vy i) * (vx j - vx i)) :
 Ze (fun i => qv (vx i) (vy i)) := by
 intro i j h1 h2; rw [qx, qx, qw]; exact Wc (h i j h1 h2) Z4
private lemma qz : qb = qv 0 0 := by apply za <;> simp [qb, qv]
private lemma qA : qc = qv 1 0 := by apply za <;> simp [qc, qv]
private lemma qB : qd = qv 0 ZV := by apply za <;> simp [qd, qa, qv]
private lemma qC : qe = qv ZT 0 := by apply za <;> simp [qe, qv]
private lemma qD : qf = qv 0 ZS := by apply za <;> simp [qf, qa, qv]
private lemma qE : qh = qv (1 - qg) (qg * ZV) := by apply za <;> simp [qh, qc, qd, qa, qv, Xt]
private noncomputable def qF : Fin 3 → PL := ![qb, qc, qd]
private noncomputable def qG : Fin 3 → PL := ![qb, qe, qf]
private noncomputable def qH : Fin 4 → PL := ![qb, qc, qh, qf]
private noncomputable def qI : Fin 3 → PL := ![qh, qd, qf]
private noncomputable def qJ : Fin 3 → PL := ![qh, qc, qe]
private noncomputable def qM : Set PL := Zd qF
private noncomputable def qN : Set PL := Zd qG
private noncomputable def qO : Set PL := Zd qH
private noncomputable def qP : Set PL := Zd qI
private noncomputable def qQ : Set PL := Zd qJ
private lemma qR : Ze qF := by
 have heq : qF = fun i => qv (![0, 1, 0] i) (![0, 0, ZV] i) := by
  ext i : 1; fin_cases i
  · exact qz
  · exact qA
  · exact qB
 rw [heq]; apply qy
 intro i j h1 h2
 fin_cases i <;> fin_cases j <;> simp_all [z5, ZV, ZS, ZT]
private lemma qT : Ze qG := by
 have heq : qG = fun i => qv (![0, ZT, 0] i) (![0, 0, ZS] i) := by
  ext i : 1; fin_cases i
  · exact qz
  · exact qC
  · exact qD
 rw [heq]; apply qy
 intro i j h1 h2
 fin_cases i <;> fin_cases j <;> simp_all [z5, ZS, ZT]
private lemma qU : Ze qH := by
 have heq : qH = fun i =>
  qv (![0, 1, 1 - qg, 0] i) (![0, 0, qg * ZV, ZS] i) := by
  ext i : 1; fin_cases i
  · exact qz
  · exact qA
  · exact qE
  · exact qD
 rw [heq]; apply qy
 intro i j h1 h2
 fin_cases i <;> fin_cases j <;>
  simp_all [z5, qg, ZN, ZV, ZS, ZT] <;> norm_num
private lemma qV : Ze qI := by
 have heq : qI = fun i =>
  qv (![1 - qg, 0, 0] i) (![qg * ZV, ZV, ZS] i) := by
  ext i : 1; fin_cases i
  · exact qE
  · exact qB
  · exact qD
 rw [heq]; apply qy
 intro i j h1 h2
 fin_cases i <;> fin_cases j <;>
  simp_all [z5, qg, ZN, ZV, ZS, ZT] <;> norm_num
private lemma qW : Ze qJ := by
 have heq : qJ = fun i =>
  qv (![1 - qg, 1, ZT] i) (![qg * ZV, 0, 0] i) := by
  ext i : 1; fin_cases i
  · exact qE
  · exact qA
  · exact qC
 rw [heq]; apply qy
 intro i j h1 h2
 fin_cases i <;> fin_cases j <;>
  simp_all [z5, qg, ZN, ZV, ZS, ZT] <;> norm_num
private lemma qX : Polygon qM := qR.polygon
private lemma qY : Polygon qN := qT.polygon
private lemma qZ : volume qM = volume qN := by
 have ak : Z1 ≠ 0 := Z4.ne'; let α : ℝ := (ZT⁻¹ - ZT) * (Z0 / Z1)
 let M : PL →ₗ[ℝ] PL := {
  toFun := fun z => pt (ZT * px z + α * py z) (ZT⁻¹ * py z)
  map_add' := fun u v => by apply za <;> simp <;> ring
  map_smul' := fun c u => by apply za <;> simp <;> ring
 }
 have aj : ZT ≠ 0 := by norm_num [ZT]
 have g : ∀ x y : ℝ, M (qv x y) = qv (ZT * x) (ZT⁻¹ * y) := by
  intro x y
  apply za
  · simp only [M, α, qv, MY, MZ, Z, J]; field_simp; ring
  · simp only [M, qv, MY, MZ, J]; ring
 have e : ∀ z : PL, z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  intro z
  apply za
  · simp only [qv, Z]; field_simp; ring
  · simp only [qv, J]; field_simp
 have b : ∀ x y : ℝ, qv x y ∈ qM ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y / ZV ≤ 1 := by
  intro x y; simp only [qM, Zd, Set.mem_ofPred_eq, Zt, z5, qF]
  change (0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qd - qc) (qv x y - qc) ∧
   0 ≤ zy (qb - qd) (qv x y - qd)) ↔ _
  rw [qz, qA, qB]; simp only [qx, qw]; have q := Z4
  have ah : (0 : ℝ) < ZV := by norm_num [ZV, ZS, ZT]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have aa : 0 ≤ y := by nlinarith
    have ad : 0 ≤ ZV * (1 - x) - y := by nlinarith
    have ag : 0 ≤ ZV * x := by nlinarith
    refine ⟨by nlinarith, aa, ?_⟩
    rw [← mul_le_mul_iff_right₀ ah]
    have : (x + y / ZV) * ZV = ZV * x + y := by field_simp
    linarith
  · rintro ⟨hx, hy, al⟩
    have r : ZV * x + y ≤ ZV := by
     have := WR al ah.le
     have heq : (x + y / ZV) * ZV = ZV * x + y := by field_simp
     linarith
    exact ⟨W9 (by linarith) q.le, W9 (by linarith) q.le,
     W9 (by nlinarith) q.le⟩
 have d : ∀ x y : ℝ, qv x y ∈ qN ↔ 0 ≤ x ∧ 0 ≤ y ∧ x / ZT + y / ZS ≤ 1 := by
  intro x y; simp only [qN, Zd, Set.mem_ofPred_eq, Zt, z5, qG]
  change (0 ≤ zy (qe - qb) (qv x y - qb) ∧ 0 ≤ zy (qf - qe) (qv x y - qe) ∧
   0 ≤ zy (qb - qf) (qv x y - qf)) ↔ _
  rw [qz, qC, qD]; simp only [qx, qw]; have q := Z4
  have j : (0 : ℝ) < ZS := by norm_num [ZS]
  have l : (0 : ℝ) < ZT := by norm_num [ZT]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have aa : 0 ≤ ZT * y := by nlinarith
    have ad : 0 ≤ ZS * (ZT - x) - ZT * y := by nlinarith
    have ag : 0 ≤ ZS * x := by nlinarith
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have h : 0 < ZS * ZT := Wc j l; rw [← mul_le_mul_iff_right₀ h]
    have : (x / ZT + y / ZS) * (ZS * ZT) = ZS * x + ZT * y := by field_simp
    linarith
  · rintro ⟨hx, hy, al⟩
    have r : ZS * x + ZT * y ≤ ZS * ZT := by
     have := WR al (Wc j l).le
     have heq : (x / ZT + y / ZS) * (ZS * ZT) = ZS * x + ZT * y := by field_simp
     linarith
    exact ⟨W9 (by nlinarith) q.le, W9 (by linarith) q.le,
     W9 (by nlinarith) q.le⟩
 have p : M '' qM = qN := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; rw [e z] at hz ⊢; set x := px z - py z * Z0 / Z1; set y := py z / Z1
    rw [b] at hz; rw [g, d]
    have l : (0 : ℝ) < ZT := by norm_num [ZT]
    refine ⟨W9 l.le hz.1, W9 (WN.mpr l.le) hz.2.1, ?_⟩
    have heq : ZT * x / ZT + ZT⁻¹ * y / ZS = x + y / ZV := by simp only [ZV]; field_simp
    rw [heq]; exact hz.2.2
  · intro hw; rw [e w] at hw ⊢; set x := px w - py w * Z0 / Z1; set y := py w / Z1; rw [d] at hw
    refine ⟨qv (ZT⁻¹ * x) (ZT * y), ?_, ?_⟩
    · rw [b]
      have l : (0 : ℝ) < ZT := by norm_num [ZT]
      refine ⟨W9 (WN.mpr l.le) hw.1, W9 l.le hw.2.1, ?_⟩
      have heq : ZT⁻¹ * x + ZT * y / ZV = x / ZT + y / ZS := by simp only [ZV]; field_simp
      rw [heq]; exact hw.2.2
    · rw [g, W6 aj, W7 aj]
 have o : LinearMap.det M = 1 := by
  let i := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix i, Matrix.det_fin_two]
  have ab : LinearMap.toMatrix i i M 0 0 = ZT := by
   simp [LinearMap.toMatrix_apply, i, M, pt, px, py]
  have ae : LinearMap.toMatrix i i M 1 0 = 0 := by simp [LinearMap.toMatrix_apply, i, M, pt, px, py]
  have af : LinearMap.toMatrix i i M 1 1 = ZT⁻¹ := by
   simp [LinearMap.toMatrix_apply, i, M, pt, px, py]
  rw [ab, ae, af, Xz, XF, W4 aj]
 rw [← p, Measure.addHaar_image_linearMap, o, abs_one, ofReal_one, XC]
private lemma q0 : (H1 (frontier qM)).toReal = ZR + ZV + ZW := by
 rw [qM, ZH qR, Fin.sum_univ_three]
 have hU0 : dist (qF 0) (qF (z5 0)) + dist (qF 1) (qF (z5 1)) +
  dist (qF 2) (qF (z5 2)) = ZR + ZV + ZW := by
  change dist qb qc + dist qc qd + dist qd qb = _; rw [qj, qn, XP qd qb, ql]; ring
 rw [hU0, Mp (by norm_num [ZR, ZV, ZW, ZS, ZT, ZU])]
private lemma q1 : (H1 (frontier qN)).toReal = ZS + ZT + ZU := by
 rw [qN, ZH qT, Fin.sum_univ_three]
 have hU0 : dist (qG 0) (qG (z5 0)) + dist (qG 1) (qG (z5 1)) +
  dist (qG 2) (qG (z5 2)) = ZS + ZT + ZU := by
  change dist qb qe + dist qe qf + dist qf qb = _; rw [qo, qq, XP qf qb, qp]; ring
 rw [hU0, Mp (by norm_num [ZS, ZT, ZU])]
private lemma q2 : qO ∪ qP = qM := by
 ext z; have c := Z4
 have hz : z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  apply za
  · simp only [qv, Z]; have := c.ne'; field_simp; ring
  · simp only [qv, J]; have := c.ne'; field_simp
 rw [hz]; set x := px z - py z * Z0 / Z1; set y := py z / Z1
 simp only [UU, qO, qP, qM, Zd, Set.mem_ofPred_eq, Zu, Zt, z5, qH, qI, qF]
 change ((0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qh - qc) (qv x y - qc) ∧
  0 ≤ zy (qf - qh) (qv x y - qh) ∧
  0 ≤ zy (qb - qf) (qv x y - qf)) ∨
  (0 ≤ zy (qd - qh) (qv x y - qh) ∧ 0 ≤ zy (qf - qd) (qv x y - qd) ∧
   0 ≤ zy (qh - qf) (qv x y - qf))) ↔
  (0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qd - qc) (qv x y - qc) ∧
   0 ≤ zy (qb - qd) (qv x y - qd))
 rw [qz, qA, qB, qD, qE]
 simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos c, qg, ZN, ZV, ZS, ZT]; norm_num
 constructor
 · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩) <;> refine ⟨by linarith, by linarith, by linarith⟩
 · rintro ⟨h1, h2, h3⟩
   by_cases b : 0 ≤ (-(10001 / 20000) : ℝ) * (y - 9999 / 20000 * (1330133 / 1336533)) -
    (399 / 401 - 9999 / 20000 * (1330133 / 1336533)) * (x - 10001 / 20000)
   · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
   · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
private lemma q3 : qO ∪ qQ = qN := by
 ext z; have c := Z4
 have hz : z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  apply za
  · simp only [qv, Z]; have := c.ne'; field_simp; ring
  · simp only [qv, J]; have := c.ne'; field_simp
 rw [hz]; set x := px z - py z * Z0 / Z1; set y := py z / Z1
 simp only [UU, qO, qQ, qN, Zd, Set.mem_ofPred_eq, Zu, Zt, z5, qH, qJ, qG]
 change ((0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qh - qc) (qv x y - qc) ∧
  0 ≤ zy (qf - qh) (qv x y - qh) ∧
  0 ≤ zy (qb - qf) (qv x y - qf)) ∨
  (0 ≤ zy (qc - qh) (qv x y - qh) ∧ 0 ≤ zy (qe - qc) (qv x y - qc) ∧
   0 ≤ zy (qh - qe) (qv x y - qe))) ↔
  (0 ≤ zy (qe - qb) (qv x y - qb) ∧ 0 ≤ zy (qf - qe) (qv x y - qe) ∧
   0 ≤ zy (qb - qf) (qv x y - qf))
 rw [qz, qA, qC, qD, qE]
 simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos c, qg, ZN, ZV, ZS, ZT]; norm_num
 constructor
 · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩) <;> refine ⟨by linarith, by linarith, by linarith⟩
 · rintro ⟨h1, h2, h3⟩
   by_cases b : 0 ≤ (-(9999 / 20000) : ℝ) * y - (9999 / 20000 * (1330133 / 1336533)) * (x - 1)
   · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
   · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
private lemma q4 : qO = qM ∩ qN := by
 ext z
 refine ⟨fun hz => ⟨q2 ▸ Or.inl hz, q3 ▸ Or.inl hz⟩, fun ⟨hzA, hzB⟩ => Zu.mpr ⟨?_, ?_, ?_, ?_⟩⟩
 · exact hzA 0
 · have h := hzA 1; change 0 ≤ zy (qd - qc) (z - qc) at h
   have heq : qh - qc = qg • (qd - qc) := by simp [qh, Xn, Xm]; abel
   change 0 ≤ zy (qh - qc) (z - qc); rw [heq, zF]; exact W9 (by norm_num [qg, ZN]) h
 · have h := hzB 1; change 0 ≤ zy (qf - qe) (z - qe) at h
   have heq : qf - qh = qg • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
   have d : z - qh = (z - qe) - (1 - qg) • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
   change 0 ≤ zy (qf - qh) (z - qh); rw [heq, d, zD, zF, zE, zF, zA, Xz, Xz, XF]
   exact W9 (by norm_num [qg, ZN]) h
 · have h := hzA 2; change 0 ≤ zy (qb - qd) (z - qd) at h
   have b : ZV ≠ 0 := by norm_num [ZV, ZS, ZT]
   have e : qf = (ZS / ZV) • qd := by simp only [qf, qd, Xl, W8 _ b]
   have c : zy (qb - qf) (z - qf) = (ZS / ZV) * zy (qb - qd) (z - qd) := by
    rw [e]; simp only [qb, zy, zg, zh, zk, zl, Z, J]; ring
   change 0 ≤ zy (qb - qf) (z - qf); rw [c]; exact W9 (by norm_num [ZS, ZV, ZT]) h
private lemma q5 : Disjoint (interior qO) (interior qP) := by
 refine Zq qU 2 fun z hz => ?_
 have h := hz 2; change 0 ≤ zy (qh - qf) (z - qf) at h; change zy (qf - qh) (z - qh) ≤ 0
 have : zy (qf - qh) (z - qh) = -zy (qh - qf) (z - qf) := by simp only [zy, zg, zh]; ring
 linarith
private lemma q6 : Disjoint (interior qO) (interior qQ) := by
 refine Zq qU 1 fun z hz => ?_
 have h := hz 0; change 0 ≤ zy (qc - qh) (z - qh) at h; change zy (qh - qc) (z - qc) ≤ 0
 have : zy (qh - qc) (z - qc) = -zy (qc - qh) (z - qh) := by simp only [zy, zg, zh]; ring
 linarith
private noncomputable def q7 : PL := ZN⁻¹ • (qf - qh)
private lemma q8 : px q7 ^ 2 + py q7 ^ 2 = 1 := by
 rw [← zp]; simp only [q7, X5, ← W1, XP qf qh, qr, Mb (by norm_num [ZN] : (0 : ℝ) ≤ ZN⁻¹)]
 simp [ZN]
private noncomputable def q9 : zQ where
 sh := qh
 sc := ZN
 scale_pos := by norm_num [ZN]
 ot := zI (px q7) (py q7) (-1) q8 (by norm_num)
private noncomputable def Qa : PL := (ZN * ZT)⁻¹ • (qe - qh)
private lemma Qb : px Qa ^ 2 + py Qa ^ 2 = 1 := by
 rw [← zp]
 simp only [Qa, X5, ← W1, XP qe qh, qu, Mb (by norm_num [ZN, ZT] : (0 : ℝ) ≤ (ZN * ZT)⁻¹)]
 have hne : ZN * ZT ≠ 0 := by norm_num [ZN, ZT]
 rw [W5 hne, K16]
private noncomputable def Qc : zQ where
 sh := qh
 sc := ZN
 scale_pos := by norm_num [ZN]
 ot := zI (px Qa) (py Qa) (-1) Qb (by norm_num)
private lemma Qd : q9.ap qb = qh := by apply za <;> simp [q9, zQ.ap, zI, qb]
private lemma Qe : q9.ap qc = qf := by
 have hq : ZN ≠ 0 := by norm_num [ZN]
 apply za <;>
  simp [q9, zQ.ap, zI, qc, q7, W6 hq]
private lemma Qf : q9.ap qd = qd := by
 apply za
 · simp only [q9, zQ.ap, zI, MW, MX, MY, MZ, ze, zk, Z, J, q7, zg, zh,
    qd, qa, qf, qh, qc, zf, zl]
   have h1 := Z2; simp only [ZN, qg, ZV, ZS, ZT, Z0] at h1 ⊢; nlinarith only [h1]
 · simp only [q9, zQ.ap, zI, MW, MX, MY, MZ, zf, zl, Z, J, q7, zg, zh,
    qd, qa, qf, qh, qc, ze, zk]
   simp only [ZN, qg, ZV, ZS, ZT, Z0]; ring
private lemma Qg : Qc.ap qb = qh := by apply za <;> simp [Qc, zQ.ap, zI, qb]
private lemma Qh : Qc.ap qe = qe := by
 have hq : ZN * ZT ≠ 0 := by simp [ZN, ZT]
 apply za <;>
  simp only [Qc, zQ.ap, zI, MW, MX, MY, MZ, ze, zf, zk, zl, Z, J, qe, Qa, zg, zh]
 · simp only [ZT, ZN] at hq ⊢; field_simp; ring
 · simp only [ZT, ZN] at hq ⊢; field_simp; ring
private lemma Qi : Qc.ap qf = qc := by
 apply za
 · simp only [Qc, zQ.ap, zI, MW, MX, MY, MZ, ze, zk, Z, J, Qa, zg, zh,
    qf, qa, qe, qh, qc, qd, zf, zl]
   have h1 := Z2; simp only [ZN, qg, ZV, ZS, ZT, Z0] at h1 ⊢; nlinarith only [h1]
 · simp only [Qc, zQ.ap, zI, MW, MX, MY, MZ, zf, zl, Z, J, Qa, zg, zh,
    qf, qa, qe, qh, qc, qd, ze, zk]
   simp only [ZN, qg, ZV, ZS, ZT, Z0]; ring
private lemma Qj (Φ : zQ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
 (b : Φ.ot = zI c s (-1) hcs (by norm_num)) (p q r : PL) :
 Φ.ap '' Zd ![p, q, r] = Zd ![Φ.ap p, Φ.ap r, Φ.ap q] := by
 have h : ∀ u v : PL, zy (Φ.ap u - Φ.ap v) =
  fun w => -Φ.sc ^ 2 * zy (u - v) (Φ.ot.symm (Φ.sc⁻¹ • w)) := by
  intro u v; funext w
  have h1 : Φ.ap u - Φ.ap v = Φ.sc • Φ.ot (u - v) := by simp [zQ.ap, ← Xm, ← map_sub]
  have h2 : w = Φ.sc • Φ.ot (Φ.ot.symm (Φ.sc⁻¹ • w)) := by simp [smul_inv_smul₀ Φ.scale_pos.ne']
  conv_lhs => rw [h1, h2]
  rw [zF, zE, b, zJ]
  have : Φ.ot.symm = (zI c s (-1) hcs (by norm_num)).symm := by rw [b]
  rw [← this]; ring
 have d : ∀ u v z : PL, zy (Φ.ap u - Φ.ap v) (Φ.ap z - Φ.ap v) =
  -(Φ.sc ^ 2) * zy (u - v) (z - v) := by
  intro u v z
  have h1 : Φ.ap u - Φ.ap v = Φ.sc • Φ.ot (u - v) := by simp [zQ.ap, Xm]
  have h2 : Φ.ap z - Φ.ap v = Φ.sc • Φ.ot (z - v) := by simp [zQ.ap, Xm]
  rw [h1, h2, zF, zE, b, zJ]; ring
 let _ := h; have g : 0 < Φ.sc ^ 2 := WP Φ.scale_pos
 have e : ∀ z : PL, z ∈ Zd ![p, q, r] ↔ Φ.ap z ∈ Zd ![Φ.ap p, Φ.ap r, Φ.ap q] := by
  intro z; simp only [Zd, Set.mem_ofPred_eq, Zt, z5]
  change (0 ≤ zy (q - p) (z - p) ∧ 0 ≤ zy (r - q) (z - q) ∧ 0 ≤ zy (p - r) (z - r)) ↔
   (0 ≤ zy (Φ.ap r - Φ.ap p) (Φ.ap z - Φ.ap p) ∧ 0 ≤ zy (Φ.ap q - Φ.ap r) (Φ.ap z - Φ.ap r) ∧
    0 ≤ zy (Φ.ap p - Φ.ap q) (Φ.ap z - Φ.ap q))
  rw [d r p z, d q r z, d p q z]
  have e1 : zy (r - p) (z - p) = -zy (p - r) (z - r) := by simp only [zy, zg, zh]; ring
  have e2 : zy (q - r) (z - r) = -zy (r - q) (z - q) := by simp only [zy, zg, zh]; ring
  have e3 : zy (p - q) (z - q) = -zy (q - p) (z - p) := by simp only [zy, zg, zh]; ring
  rw [e1, e2, e3]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
 ext w; constructor
 · rintro ⟨z, hz, rfl⟩; exact (e z).mp hz
 · intro hw; refine ⟨Φ.inv w, (e (Φ.inv w)).mpr ?_, Φ.right_inv w⟩
   rwa [Φ.right_inv]
private lemma Qk : q9.ap '' qM = qP := by
 rw [qM, qF, Qj q9 (px q7) (py q7) q8 rfl, Qd, Qe, Qf, qP, qI]
private lemma Ql : Qc.ap '' qN = qQ := by
 rw [qN, qG, Qj Qc (px Qa) (py Qa) Qb rfl, Qg, Qh, Qi, qQ, qJ]
private noncomputable def Qm : ℝ := ZV / 2
private noncomputable def Qn : ℝ := ZS / 2
private noncomputable def Qo : ℝ := ZT - ZR
private noncomputable def Qp : ℝ := ZT / 2 - Qo
private noncomputable def Qq : ℝ := ZR * ZT / (2 * ZT - ZR)
private noncomputable def Qr : ℝ := Qm * (1 - Qq / ZT)
private noncomputable def Qs : ℝ := 2 * Qn * (1 - Qo / ZT) + (Qm - Qn)
private noncomputable def Qt : ℝ := (Qs - 2 * Qm) / (-2 * Qm - (Qm - Qn - Qs))
private noncomputable def Qu : ℝ := 2 * Qm * (1 - Qt)
private noncomputable def Qv : (i : Fin 7) → Σ k : ℕ, (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)
 | 0 => ⟨0, ![0, Qo, 0], ![Qn, Qn, Qm]⟩
 | 1 => ⟨2, ![0, 1, Qq, Qo, 0], ![0, 0, Qr, Qn, Qn]⟩
 | 2 => ⟨1, ![0, Qq, Qt, Qp], ![Qm, Qr, Qu, Qm]⟩
 | 3 => ⟨0, ![Qp, Qt, 1 / 2], ![Qm, Qu, Qm]⟩
 | 4 => ⟨0, ![1, 1, Qq], ![0, Qm - Qn, Qr]⟩
 | 5 => ⟨0, ![Qq, 1, Qt], ![Qr, Qm - Qn, Qu]⟩
 | 6 => ⟨1, ![1 / 2, Qt, 1, 1], ![Qm, Qu, Qm - Qn, Qm]⟩
private noncomputable def Qw : Fin 7 → Bool
 | 0 | 1 | 2 | 3 => false
 | 4 | 5 | 6 => true
private noncomputable def Qx (i : Fin 7) : Fin ((Qv i).1 + 3) → PL :=
 let vx := (Qv i).2.1; let vy := (Qv i).2.2
 if Qw i then fun r => qv (1 - vx r) (2 * Qm - vy r)
 else fun r => qv (vx r) (vy r)
private noncomputable def Qy (i : Fin 7) : Set PL := Zd (Qx i)
private noncomputable def Qz : Fin 7 → PL ≃ᵢ PL
 | 0 => zM (qv 1 (-Qn))
 | 1 => Ir0 PL
 | 2 => zM (qv Qo (Qn - Qm))
 | 3 => (zM (qv Qo (Qn - Qm))).trans
    (zN (qv ZT (2 * Qn)))
 | 4 => Ir0 PL
 | 5 => zM (qv Qo (Qn - Qm))
 | 6 => (zM (qv Qo (Qn - Qm))).trans
    (zN (qv ZT (2 * Qn)))
private noncomputable def QA (i : Fin 7) : PL ≃ᵢ PL :=
 if Qw i then (zN (qv 1 (2 * Qm))).trans (Qz i)
 else Qz i
@[simp] private lemma QB (z : PL) : (Ir0 PL) z = z := rfl
private lemma QC (i : Fin 7) : ∃ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1),
 ∀ z : PL, QA i z = QA i 0 + zI c s 1 hcs (by norm_num) z := by
 have d : ∀ t : PL, ∃ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1),
  ∀ z : PL, t + z = t + zI c s 1 hcs (by norm_num) z := fun t =>
  ⟨1, 0, by norm_num, fun z => by apply za <;> simp [zI]⟩
 have b : ∀ t : PL, ∃ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1),
  ∀ z : PL, t - z = t + zI c s 1 hcs (by norm_num) z := fun t =>
  ⟨-1, 0, by norm_num, fun z => by
   apply za <;> simp [zI, sub_eq_add_neg]⟩
 fin_cases i <;>
  dsimp only [QA, Qw, Qz, zM] <;>
  simp only [false_eq_true, ↓reduceIte, IsometryEquiv.trans_apply, QB,
   zL, LinearIsometryEquiv.coe_refl, id_eq, zO]
 · simpa using d (qv 1 (-Qn))
 · exact ⟨1, 0, by norm_num, fun z => by apply za <;> simp [zI]⟩
 · simpa using d (qv Qo (Qn - Qm))
 · rcases b (qv ZT (2 * Qn) - qv Qo (Qn - Qm)) with
    ⟨c, s, hcs, hf⟩
   exact ⟨c, s, hcs, fun z => by simpa [sub_add_eq_sub_sub, XF] using hf z⟩
 · exact ⟨-1, 0, by norm_num, fun z => by apply za <;> simp [zI, sub_eq_add_neg]⟩
 · rcases b (qv Qo (Qn - Qm) + qv 1 (2 * Qm)) with ⟨c, s, hcs, hf⟩
   refine ⟨c, s, hcs, fun z => ?_⟩
   simpa [add_sub_assoc, XF] using hf z
 · rcases d (qv ZT (2 * Qn) - (qv Qo (Qn - Qm) + qv 1 (2 * Qm))) with ⟨c, s, hcs, hf⟩
   refine ⟨c, s, hcs, fun z => ?_⟩
   have h0 := hf z
   refine (by abel : _ = qv ZT (2 * Qn) -
    (qv Qo (Qn - Qm) + qv 1 (2 * Qm)) + z).trans ?_
   simpa [XF] using h0
private lemma QD (i : Fin 7) : Ze (Qx i) := by
 have c : Ze (fun r => qv ((Qv i).2.1 r) ((Qv i).2.2 r)) := by
  fin_cases i <;> apply qy <;> intro a b h1 h2 <;>
   fin_cases a <;> fin_cases b <;>
   simp_all [Qv, z5, Qm, Qn, Qo, Qp, Qq, Qr, Qs, Qt, Qu, ZR, ZV, ZS, ZT] <;>
   norm_num
 by_cases hT0 : Qw i = true
 · intro a b h1 h2; have h := c a b h1 h2; simp only [Qx, hT0, ↓reduceIte]
   simp only [qx, qw] at h ⊢
   convert h using 2; ring
 · simp only [Qx, hT0, false_eq_true, ↓reduceIte]; exact c
private noncomputable def QE : Fin 7 → ℝ → ℝ → Prop
 | 0, x, y => 0 ≤ x ∧ Qn ≤ y ∧ y ≤ Qm * (1 - x / ZT)
 | 1, x, y => 0 ≤ x ∧ 0 ≤ y ∧ y ≤ Qn ∧ y ≤ Qm * (1 - x / ZT) ∧ y ≤ 2 * Qm * (1 - x)
 | 2, x, y => 0 ≤ x ∧ y ≤ Qm ∧ Qm * (1 - x / ZT) ≤ y ∧
    y ≤ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) ∧
    y ≤ 2 * Qm * (1 - x)
 | 3, x, y => y ≤ Qm ∧ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) ≤ y ∧ y ≤ 2 * Qm * (1 - x)
 | 4, x, y => x ≤ 1 ∧ 0 ≤ y ∧ y ≤ Qm * (1 - x / ZT) ∧ 2 * Qm * (1 - x) ≤ y
 | 5, x, y => x ≤ 1 ∧ Qm * (1 - x / ZT) ≤ y ∧ y ≤ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) ∧
    2 * Qm * (1 - x) ≤ y
 | 6, x, y => x ≤ 1 ∧ y ≤ Qm ∧ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) ≤ y ∧
    2 * Qm * (1 - x) ≤ y
private noncomputable def QF : Fin 7 → ℝ → ℝ → Prop
 | 0, x, y => 0 < x ∧ Qn < y ∧ y < Qm * (1 - x / ZT)
 | 1, x, y => 0 < x ∧ 0 < y ∧ y < Qn ∧ y < Qm * (1 - x / ZT) ∧ y < 2 * Qm * (1 - x)
 | 2, x, y => 0 < x ∧ y < Qm ∧ Qm * (1 - x / ZT) < y ∧
    y < 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) ∧
    y < 2 * Qm * (1 - x)
 | 3, x, y => y < Qm ∧ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) < y ∧ y < 2 * Qm * (1 - x)
 | 4, x, y => x < 1 ∧ 0 < y ∧ y < Qm * (1 - x / ZT) ∧ 2 * Qm * (1 - x) < y
 | 5, x, y => x < 1 ∧ Qm * (1 - x / ZT) < y ∧ y < 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) ∧
    2 * Qm * (1 - x) < y
 | 6, x, y => x < 1 ∧ y < Qm ∧ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn) < y ∧
    2 * Qm * (1 - x) < y
private lemma QG (i : Fin 7) (x y : ℝ) :
 qv x y ∈ Zd (fun r => qv ((Qv i).2.1 r) ((Qv i).2.2 r)) ↔ QE i x y := by
 have b := Z4
 fin_cases i <;>
  simp only [Zd, Set.mem_ofPred_eq, Qv, QE, qx, qw, mul_nonneg_iff_left_nonneg_of_pos b,
   Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, z5, Fin.reduceFinMk,
   Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
   Qm, Qn, Qo, Qp, Qq, Qr, Qs, Qt, Qu,
   ZR, ZV, ZS, ZT] <;>
  norm_num <;>
  constructor <;> intro h <;> repeat (first | constructor | linarith)
private lemma QH (i : Fin 7) (x y : ℝ) : (∀ r, 0 < zy (qv ((Qv i).2.1 (z5 r))
 ((Qv i).2.2 (z5 r)) -
 qv ((Qv i).2.1 r) ((Qv i).2.2 r))
 (qv x y - qv ((Qv i).2.1 r) ((Qv i).2.2 r))) ↔
 QF i x y := by
 have b := Z4
 fin_cases i <;>
  simp only [Qv, QF, qx, qw, mul_pos_iff_of_pos_right b,
   Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, z5, Fin.reduceFinMk,
   Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
   Qm, Qn, Qo, Qp, Qq, Qr, Qs, Qt, Qu,
   ZR, ZV, ZS, ZT] <;>
  norm_num <;>
  constructor <;> intro h <;> repeat (first | constructor | linarith)
private lemma QI (i : Fin 7) (x y : ℝ) : qv x y ∈ Qy i ↔
 if Qw i then QE i (1 - x) (2 * Qm - y) else QE i x y := by
 by_cases hT0 : Qw i = true
 · simp only [hT0, ↓reduceIte, ← QG, Qy, Qx, Zd, Set.mem_ofPred_eq, qx, qw]
   refine forall_congr' fun r => ?_
   have heq : (1 - (Qv i).2.1 (z5 r) - (1 - (Qv i).2.1 r)) * (y - (2 * Qm - (Qv i).2.2 r)) -
    (2 * Qm - (Qv i).2.2 (z5 r) - (2 * Qm - (Qv i).2.2 r)) * (x - (1 - (Qv i).2.1 r)) =
    ((Qv i).2.1 (z5 r) - (Qv i).2.1 r) * (2 * Qm - y - (Qv i).2.2 r) -
     ((Qv i).2.2 (z5 r) - (Qv i).2.2 r) * (1 - x - (Qv i).2.1 r) := by ring
   rw [heq]
 · simp only [hT0, false_eq_true, ↓reduceIte, ← QG, Qy, Qx]
private lemma QJ (i : Fin 7) (x y : ℝ) : qv x y ∈ interior (Qy i) ↔
 if Qw i then QF i (1 - x) (2 * Qm - y)
 else QF i x y := by
 rw [Qy, (QD i).iE, Set.mem_ofPred_eq]
 by_cases hT0 : Qw i = true
 · simp only [hT0, ↓reduceIte, ← QH, Qx, qx, qw]
   refine forall_congr' fun r => ?_
   have heq : (1 - (Qv i).2.1 (z5 r) - (1 - (Qv i).2.1 r)) * (y - (2 * Qm - (Qv i).2.2 r)) -
    (2 * Qm - (Qv i).2.2 (z5 r) - (2 * Qm - (Qv i).2.2 r)) * (x - (1 - (Qv i).2.1 r)) =
    ((Qv i).2.1 (z5 r) - (Qv i).2.1 r) * (2 * Qm - y - (Qv i).2.2 r) -
     ((Qv i).2.2 (z5 r) - (Qv i).2.2 r) * (1 - x - (Qv i).2.1 r) := by ring
   rw [heq]
 · simp only [hT0, false_eq_true, ↓reduceIte, ← QH, Qx]
private lemma QK (i : Fin 7) (x y : ℝ) : (Qz i).symm (qv x y) =
 match i with
 | 0 => qv (x - 1) (y + Qn)
 | 1 => qv x y
 | 2 => qv (x - Qo) (y - (Qn - Qm))
 | 3 => qv (ZT - x - Qo) (2 * Qn - y - (Qn - Qm))
 | 4 => qv x y
 | 5 => qv (x - Qo) (y - (Qn - Qm))
 | 6 => qv (ZT - x - Qo) (2 * Qn - y - (Qn - Qm)) := by
 apply (Qz i).injective
 rw [Ia0]
 fin_cases i <;> apply za <;>
  simp [Qz, zM, zK, zO, qv] <;> ring
private lemma QL (i : Fin 7) (x y : ℝ) : qv x y ∈ QA i '' Qy i ↔
 match i with
 | 0 => QE 0 (x - 1) (y + Qn)
 | 1 => QE 1 x y
 | 2 => QE 2 (x - Qo) (y - (Qn - Qm))
 | 3 => QE 3 (ZT - x - Qo) (2 * Qn - y - (Qn - Qm))
 | 4 => QE 4 x y
 | 5 => QE 5 (x - Qo) (y - (Qn - Qm))
 | 6 => QE 6 (ZT - x - Qo) (2 * Qn - y - (Qn - Qm)) := by
 have heq : (qv x y ∈ QA i '' Qy i) ↔ (QA i).symm (qv x y) ∈ Qy i :=
  ⟨by rintro ⟨z, hz, h⟩; rw [← h, IsometryEquiv.symm_apply_apply]; exact hz,
   fun h => ⟨_, h, Ia0 _ _⟩⟩
 rw [heq]
 have b : ∀ u v : ℝ, (zN (qv 1 (2 * Qm))).symm (qv u v) =
  qv (1 - u) (2 * Qm - v) := fun u v => by
  apply (zN (qv 1 (2 * Qm))).injective
  rw [Ia0, zO]
  apply za <;> simp [qv] <;> ring
 by_cases hT0 : Qw i = true
 · have c : (QA i).symm (qv x y) = (zN (qv 1 (2 * Qm))).symm ((Qz i).symm (qv x y)) := by
    rw [QA, if_pos hT0]; rfl
   rw [c, QK]
   fin_cases i <;> dsimp only [Qw] at hT0 <;> try cases hT0
   all_goals (
    dsimp only; rw [b, QI]; dsimp only [Qw]
    simp only [↓reduceIte, Ss0]; rfl)
 · have c : (QA i).symm (qv x y) = (Qz i).symm (qv x y) := by
    rw [QA, if_neg hT0]
   rw [c, QK]
   fin_cases i <;> dsimp only [Qw] at hT0 <;> try exact (hT0 rfl).elim
   all_goals dsimp only; rw [QI]; rfl
private lemma QM (i : Fin 7) (x y : ℝ) : qv x y ∈ interior (QA i '' Qy i) ↔
 match i with
 | 0 => QF 0 (x - 1) (y + Qn)
 | 1 => QF 1 x y
 | 2 => QF 2 (x - Qo) (y - (Qn - Qm))
 | 3 => QF 3 (ZT - x - Qo) (2 * Qn - y - (Qn - Qm))
 | 4 => QF 4 x y
 | 5 => QF 5 (x - Qo) (y - (Qn - Qm))
 | 6 => QF 6 (ZT - x - Qo) (2 * Qn - y - (Qn - Qm)) := by
 change qv x y ∈ interior ((QA i).toHomeomorph '' Qy i) ↔ _
 rw [← (QA i).toHomeomorph.image_interior]
 have heq : (qv x y ∈ (QA i).toHomeomorph '' interior (Qy i)) ↔
  (QA i).symm (qv x y) ∈ interior (Qy i) :=
  ⟨by
   rintro ⟨z, hz, h⟩; change QA i z = _ at h
   rw [← h, IsometryEquiv.symm_apply_apply]; exact hz,
   fun h => ⟨_, h, Ia0 _ _⟩⟩
 rw [heq]
 have b : ∀ u v : ℝ, (zN (qv 1 (2 * Qm))).symm (qv u v) =
  qv (1 - u) (2 * Qm - v) := fun u v => by
  apply (zN (qv 1 (2 * Qm))).injective
  rw [Ia0, zO]
  apply za <;> simp [qv] <;> ring
 by_cases hT0 : Qw i = true
 · have c : (QA i).symm (qv x y) = (zN (qv 1 (2 * Qm))).symm ((Qz i).symm (qv x y)) := by
    rw [QA, if_pos hT0]; rfl
   rw [c, QK]
   fin_cases i <;> dsimp only [Qw] at hT0 <;> try cases hT0
   all_goals (
    dsimp only; rw [b, QJ]; dsimp only [Qw]; simp only [↓reduceIte, Ss0]; rfl)
 · have c : (QA i).symm (qv x y) = (Qz i).symm (qv x y) := by
    rw [QA, if_neg hT0]
   rw [c, QK]
   fin_cases i <;> dsimp only [Qw] at hT0 <;> try exact (hT0 rfl).elim
   all_goals dsimp only; rw [QJ]; rfl
private lemma QN : (⋃ i, Qy i) = qM := by
 have j := Z4; ext z
 have hz : z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  apply za
  · simp only [qv, Z]; have := j.ne'; field_simp; ring
  · simp only [qv, J]; have := j.ne'; field_simp
 rw [hz]; set x := px z - py z * Z0 / Z1; set y := py z / Z1
 have b : qv x y ∈ qM ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ 2 * Qm * (1 - x) := by
  simp only [qM, Zd, Set.mem_ofPred_eq, Zt, z5, qF]
  change (0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qd - qc) (qv x y - qc) ∧
   0 ≤ zy (qb - qd) (qv x y - qd)) ↔ _
  rw [qz, qA, qB]; simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos j, Qm, ZV, ZS, ZT]
  norm_num; constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
 rw [M2, b]; simp_rw [QI]; constructor
 · rintro ⟨i, hi⟩
   fin_cases i <;>
    simp only [Qw, QE, Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hi ⊢ <;>
    norm_num at hi ⊢ <;> exact ⟨by linarith, by linarith, by linarith⟩
 · rintro ⟨hx, hy, l⟩
   by_cases hT0 : y ≤ Qm
   · by_cases hL : y ≤ Qm * (1 - x / ZT)
     · by_cases hB : y ≤ Qn
       · refine ⟨1, ?_⟩; simp [Qw, QE, hx, hy, hB, hL, l]
       · exact ⟨0, hx, by linarith, hL⟩
     · by_cases hK : y ≤ 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn)
       · refine ⟨2, ?_⟩; simp [Qw, QE, hx, hT0, hK, l]; linarith
       · refine ⟨3, ?_⟩; simp [Qw, QE, hT0, l]; linarith
   · let x' := 1 - x; let y' := 2 * Qm - y
     have c : x' ≤ 1 := by simp only [x']; linarith
     have d : 0 ≤ y' := by simp only [y', Qm, ZV, ZS, ZT] at l hx ⊢; linarith
     have e : y' ≤ Qm := by simp only [y']; linarith
     have g : 2 * Qm * (1 - x') ≤ y' := by simp only [x', y']; linarith
     by_cases hL : y' ≤ Qm * (1 - x' / ZT)
     · refine ⟨4, ?_⟩; exact ⟨c, d, hL, g⟩
     · by_cases hK : y' ≤ 2 * Qn * (1 - (x' + Qo) / ZT) + (Qm - Qn)
       · refine ⟨5, ?_⟩; exact ⟨c, by linarith, hK, g⟩
       · refine ⟨6, ?_⟩; exact ⟨c, e, by linarith, g⟩
private lemma QO : (⋃ i, QA i '' Qy i) = qN := by
 have c := Z4; ext z
 have hz : z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  apply za
  · simp only [qv, Z]; have := c.ne'; field_simp; ring
  · simp only [qv, J]; have := c.ne'; field_simp
 rw [hz]; set x := px z - py z * Z0 / Z1; set y := py z / Z1
 have b : qv x y ∈ qN ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ 2 * Qn * (1 - x / ZT) := by
  simp only [qN, Zd, Set.mem_ofPred_eq, Zt, z5, qG]
  change (0 ≤ zy (qe - qb) (qv x y - qb) ∧ 0 ≤ zy (qf - qe) (qv x y - qe) ∧
   0 ≤ zy (qb - qf) (qv x y - qf)) ↔ _
  rw [qz, qC, qD]; simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos c, Qn, ZS, ZT]
  norm_num; constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
 rw [M2, b]; simp_rw [QL]; constructor
 · rintro ⟨i, hi⟩
   fin_cases i <;>
    simp only [QE, Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hi ⊢ <;>
    norm_num at hi ⊢ <;> exact ⟨by linarith, by linarith, by linarith⟩
 · rintro ⟨hx, hy, d⟩
   by_cases hT0 : y ≤ Qn
   · by_cases hL : y ≤ Qm * (1 - x / ZT)
     · by_cases hx1 : x ≤ 1
       · by_cases hM : y ≤ 2 * Qm * (1 - x)
         · refine ⟨1, ?_⟩; exact ⟨hx, hy, hT0, hL, hM⟩
         · refine ⟨4, ?_⟩; exact ⟨hx1, hy, hL, by linarith⟩
       · refine ⟨0, ?_⟩
         simp only [QE, Qm, Qn, ZV, ZS, ZT] at hx hy hT0 hL hx1 ⊢
         norm_num at hL ⊢; exact ⟨by linarith, by linarith, by linarith⟩
     · by_cases hM : y - (Qn - Qm) ≤ 2 * Qm * (1 - (x - Qo))
       · refine ⟨2, ?_⟩
         simp only [QE, Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hx hy d hT0 hL hM ⊢; norm_num at d hL hM ⊢
         exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
       · refine ⟨5, ?_⟩
         simp only [QE, Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hx hy d hT0 hL hM ⊢; norm_num at d hL hM ⊢
         exact ⟨by linarith, by linarith, by linarith, by linarith⟩
   · by_cases hM : 2 * Qn - y - (Qn - Qm) ≤ 2 * Qm * (1 - (ZT - x - Qo))
     · refine ⟨3, ?_⟩
       simp only [QE, Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hx hy d hT0 hM ⊢
       norm_num at d hM ⊢; exact ⟨by linarith, by linarith, by linarith⟩
     · refine ⟨6, ?_⟩
       simp only [QE, Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hx hy d hT0 hM ⊢
       norm_num at d hM ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma QP : Pairwise (fun i j => Disjoint (interior (Qy i)) (interior (Qy j))) := by
 have d := Z4; intro i j c; rw [M3]; intro z e g
 have hz : z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  apply za
  · simp only [qv, Z]; have := d.ne'; field_simp; ring
  · simp only [qv, J]; have := d.ne'; field_simp
 rw [hz] at e g; set x := px z - py z * Z0 / Z1; set y := py z / Z1; let pL := Qm * (1 - x / ZT)
 let pK := 2 * Qn * (1 - (x + Qo) / ZT) + (Qm - Qn); let qL := Qm * (1 - (1 - x) / ZT)
 let qK := 2 * Qn * (1 - (1 - x + Qo) / ZT) + (Qm - Qn); let tag : Fin 7 → Prop
  | 0 => y < Qm ∧ y < pL ∧ Qn < y
  | 1 => y < Qm ∧ y < pL ∧ y < Qn
  | 2 => y < Qm ∧ pL < y ∧ y < pK
  | 3 => y < Qm ∧ pK < y ∧ y < 2 * Qm * (1 - x)
  | 4 => Qm < y ∧ 2 * Qm - y < qL ∧ 2 * Qm * x < 2 * Qm - y
  | 5 => Qm < y ∧ qL < 2 * Qm - y ∧ 2 * Qm - y < qK
  | 6 => Qm < y ∧ qK < 2 * Qm - y ∧ 0 < x
 have b : ∀ k : Fin 7, qv x y ∈ interior (Qy k) → tag k := by
  intro k hk; rw [QJ] at hk
  fin_cases k <;> dsimp only [Qw, QF, tag, pL, pK, qL, qK] at hk ⊢
  · exact ⟨by norm_num [Qm, Qn, ZV, ZS, ZT] at hk ⊢; linarith,
     hk.2.2, hk.2.1⟩
  · exact ⟨by norm_num [Qm, Qn, ZV, ZS, ZT] at hk ⊢; linarith,
     hk.2.2.2.1, hk.2.2.1⟩
  · exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
  · exact ⟨hk.1, hk.2.1, hk.2.2⟩
  · exact ⟨by norm_num [Qm, ZV, ZS, ZT] at hk ⊢; linarith, hk.2.2.1,
     by linarith [hk.2.2.2]⟩
  · norm_num [Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hk ⊢; exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith [hk.2.1], hk.2.2.1, by linarith [hk.1]⟩
 have hi := b i e; have hj := b j g
 fin_cases i <;> fin_cases j <;> first | exact c rfl |
  (dsimp only [tag, pL, pK, qL, qK] at hi hj;
   norm_num [Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hi hj; linarith)
private lemma QQ : Pairwise (fun i j => Disjoint (interior (QA i '' Qy i))
 (interior (QA j '' Qy j))) := by
 have d := Z4; intro i j c; rw [M3]; intro z e g
 have hz : z = qv (px z - py z * Z0 / Z1) (py z / Z1) := by
  apply za
  · simp only [qv, Z]; have := d.ne'; field_simp; ring
  · simp only [qv, J]; have := d.ne'; field_simp
 rw [hz] at e g; set x := px z - py z * Z0 / Z1; set y := py z / Z1; let pL := Qm * (1 - x / ZT)
 let h := 2 * Qm * (1 - x); let l := 2 * Qm * (1 - (x - Qo)) + (Qn - Qm)
 let o := 2 * Qm * (1 - (ZT - x - Qo)); let tag : Fin 7 → Prop
  | 0 => y < Qn ∧ y < pL ∧ 1 < x
  | 1 => y < Qn ∧ y < pL ∧ x < 1 ∧ y < h
  | 2 => y < Qn ∧ pL < y ∧ y < l
  | 3 => Qn < y ∧ 2 * Qn - y - (Qn - Qm) < o
  | 4 => y < Qn ∧ y < pL ∧ x < 1 ∧ h < y
  | 5 => y < Qn ∧ pL < y ∧ l < y
  | 6 => Qn < y ∧ o < 2 * Qn - y - (Qn - Qm)
 have b : ∀ k : Fin 7, qv x y ∈ interior (QA k '' Qy k) → tag k := by
  intro k hk; rw [QM] at hk
  fin_cases k <;> dsimp only [QF, tag, pL, h, l, o] at hk ⊢
  · norm_num [Qm, Qn, ZV, ZS, ZT] at hk ⊢; exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨hk.2.2.1, hk.2.2.2.1, by norm_num [Qm, ZV, ZS, ZT] at hk ⊢; linarith, hk.2.2.2.2⟩
  · norm_num [Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hk ⊢; exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith [hk.1], hk.2.2⟩
  · exact ⟨by norm_num [Qm, Qn, ZV, ZS, ZT] at hk ⊢; linarith,
     hk.2.2.1, hk.1, hk.2.2.2⟩
  · norm_num [Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hk ⊢; exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith [hk.2.1], hk.2.2.2⟩
 have hi := b i e; have hj := b j g
 fin_cases i <;> fin_cases j <;> first | exact c rfl |
  (dsimp only [tag, pL, h, l, o] at hi hj;
   norm_num [Qm, Qn, Qo, ZR, ZV, ZS, ZT] at hi hj; linarith)
private noncomputable def QR : Ge qM qN where
 n := 7
 piece := Qy
 move := QA
 polygonal := fun i => (QD i).polygonalRegion
 cover := QN
 coverMoved := QO
 disjointPieces := QP
 disjointMoved := QQ
private def QS {A B : Set PL} (D : Ge A B) : Prop := (∀ i, Convex ℝ (D.piece i)) ∧
 ∀ i, ∃ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1),
  ∀ z : PL, D.move i z = D.move i 0 + zI c s 1 hcs (by norm_num) z
private lemma QT : QS QR := ⟨fun i => Zg (Qx i), QC⟩
private lemma QU : cost QR < ⊤ := (dissection_seam_balance qX.1 qY.1 QR).1
private lemma QV {α : Type*} {n : ℕ} (s0 : Set α) (s : Fin n → Set α) :
 (⋃ i : Fin (n + 1), Fin.cases s0 s i) = s0 ∪ ⋃ i : Fin n, s i := by
 ext x; simp [Fin.exists_fin_succ]
private noncomputable def QW (D : Ge qM qN) : Ge qM qN where
 n := D.n + 1
 piece := Fin.cases qO (fun i => q9.ap '' D.piece i)
 move := Fin.cases (Ir0 PL)
  (fun i => zY q9 Qc rfl (D.move i))
 polygonal := Fin.cases qU.polygonalRegion
  (fun i => z3 q9 (D.polygonal i))
 cover := by rw [QV, ← MR, D.cover, Qk, q2]
 coverMoved := by
  have h1 : (⋃ i : Fin (D.n + 1), (Fin.cases (Ir0 PL)
   (fun k => zY q9 Qc rfl (D.move k)) i : PL ≃ᵢ PL) ''
   (Fin.cases qO (fun k => q9.ap '' D.piece k) i : Set PL)) =
   ⋃ i : Fin (D.n + 1),
    (Fin.cases qO (fun k => Qc.ap '' (D.move k '' D.piece k)) i : Set PL) :=
   Set.iUnion_congr fun i => Fin.cases (by ext z; simp)
    (fun k => z1 q9 Qc rfl (D.move k) (D.piece k)) i
  rw [h1, QV, ← MR, D.coverMoved, Ql, q3]
 disjointPieces := by
  intro i j; refine Fin.cases ?_ (fun i' => ?_) i <;>
   refine Fin.cases ?_ (fun j' => ?_) j <;> intro b
  · exact absurd rfl b
  · simp only [Fin.cases_zero, Fin.cases_succ]
    have hS0 : interior (q9.ap '' D.piece j') ⊆ interior qP := Mh (Qk ▸ MQ
     (fun z hz => D.cover ▸ M2.mpr ⟨j', hz⟩))
    exact q5.mono_right hS0
  · simp only [Fin.cases_zero, Fin.cases_succ]
    have hS0 : interior (q9.ap '' D.piece i') ⊆ interior qP := Mh (Qk ▸ MQ
     (fun z hz => D.cover ▸ M2.mpr ⟨i', hz⟩))
    exact q5.symm.mono_left hS0
  · simp only [Fin.cases_succ]
    have hne : i' ≠ j' := fun h => b (XR Fin.succ h)
    change Disjoint (interior (q9.toHomeomorph '' D.piece i'))
     (interior (q9.toHomeomorph '' D.piece j'))
    rw [← q9.toHomeomorph.image_interior, ← q9.toHomeomorph.image_interior]
    exact Set.disjoint_image_of_injective q9.toHomeomorph.injective (D.disjointPieces hne)
 disjointMoved := by
  intro i j; refine Fin.cases ?_ (fun i' => ?_) i <;>
   refine Fin.cases ?_ (fun j' => ?_) j <;> intro b
  · exact absurd rfl b
  · change Disjoint (interior ((Ir0 PL : PL → PL) '' qO))
     (interior (zY q9 Qc rfl (D.move j') '' (q9.ap '' D.piece j')))
    rw [z1 q9 Qc rfl (D.move j') (D.piece j'),
     show (Ir0 PL : PL → PL) '' qO = qO by ext z; simp]
    have hS0 : interior (Qc.ap '' (D.move j' '' D.piece j')) ⊆ interior qQ := Mh (Ql ▸ MQ
     (fun z hz => D.coverMoved ▸ M2.mpr ⟨j', hz⟩))
    exact q6.mono_right hS0
  · change Disjoint
     (interior (zY q9 Qc rfl (D.move i') '' (q9.ap '' D.piece i')))
     (interior ((Ir0 PL : PL → PL) '' qO))
    rw [z1 q9 Qc rfl (D.move i') (D.piece i'),
     show (Ir0 PL : PL → PL) '' qO = qO by ext z; simp]
    have hS0 : interior (Qc.ap '' (D.move i' '' D.piece i')) ⊆ interior qQ := Mh (Ql ▸ MQ
     (fun z hz => D.coverMoved ▸ M2.mpr ⟨i', hz⟩))
    exact q6.symm.mono_left hS0
  · have hne : i' ≠ j' := fun h => b (XR Fin.succ h)
    change Disjoint (interior (zY q9 Qc rfl (D.move i') '' (q9.ap '' D.piece i')))
     (interior (zY q9 Qc rfl (D.move j') '' (q9.ap '' D.piece j')))
    rw [z1 q9 Qc rfl (D.move i') (D.piece i'), z1 q9 Qc rfl (D.move j') (D.piece j')]
    change Disjoint (interior (Qc.toHomeomorph '' (D.move i' '' D.piece i')))
     (interior (Qc.toHomeomorph '' (D.move j' '' D.piece j')))
    rw [← Qc.toHomeomorph.image_interior, ← Qc.toHomeomorph.image_interior]
    exact Set.disjoint_image_of_injective Qc.toHomeomorph.injective (D.disjointMoved hne)
private lemma QX {D : Ge qM qN} (hD : QS D) : QS (QW D) := by
 refine ⟨Fin.cases (Zg qH) fun i => ?_, Fin.cases ?_ fun i => ?_⟩
 · intro x hx y hy a b ha hb e
   rcases hx with ⟨x0, hx0, rfl⟩
   rcases hy with ⟨y0, hy0, rfl⟩
   exact ⟨a • x0 + b • y0, hD.1 i hx0 hy0 ha hb e, q9.zS a b e x0 y0⟩
 · exact ⟨1, 0, by norm_num, fun z => by
    change z = (0 : PL) + zI 1 0 1 (by norm_num) (by norm_num) z
    apply za <;> simp [zI]⟩
 · rcases hD.2 i with ⟨c, s, hcs, g⟩
   let cA := px q7; let sA := py q7; let cB := px Qa; let sB := py Qa
   have hA : cA ^ 2 + sA ^ 2 = 1 := q8; have hB : cB ^ 2 + sB ^ 2 = 1 := Qb
   let c1 := c * cA - s * sA; let s1 := c * sA + s * cA; let C := cB * c1 + sB * s1
   let S := sB * c1 - cB * s1
   have d : C ^ 2 + S ^ 2 = 1 := by
    calc C ^ 2 + S ^ 2
        = (cB ^ 2 + sB ^ 2) * (c ^ 2 + s ^ 2) * (cA ^ 2 + sA ^ 2) := by
           simp only [C, S, c1, s1]; ring
      _ = 1 := by rw [hB, hcs, hA]; ring
   refine ⟨C, S, d, fun z => ?_⟩
   have hq : ZN ≠ 0 := by norm_num [ZN]
   change zY q9 Qc rfl (D.move i) z = zY q9 Qc rfl (D.move i) 0 + zI C S 1 d (by norm_num) z
   change Qc.ap (D.move i (q9.inv z)) = Qc.ap (D.move i (q9.inv 0)) + zI C S 1 d (by norm_num) z
   rw [g (q9.inv z), g (q9.inv 0)]; simp only [Qc, q9, zQ.ap, zQ.inv]
   apply za <;> (
    dsimp only [zI, LinearIsometryEquiv.symm]; have h : ZN ≠ 0 := by norm_num [ZN]
    simp only [MW, MX, MY, LinearEquiv.coe_symm_mk, MZ, ze, zf, zg, zh,
     zk, zl, Z, J, zb, zd, C, S, c1, s1, cA, sA, cB, sB]
    field_simp; ring)
private lemma QY (D : Ge qM qN) : cost (QW D) ≤ ofReal ZN + ofReal ZN * cost D := by
 have b : frontier qO \ frontier qM ⊆ segment ℝ qh qf := by
  rw [qO, qU.fE, qM, qR.fE]; intro z ⟨hzP, hzA⟩
  rcases M2.mp hzP with ⟨i, hi⟩
  fin_cases i
  · exfalso; exact hzA (M2.mpr ⟨0, hi⟩)
  · exfalso; refine hzA (M2.mpr ⟨1, ?_⟩)
    change z ∈ segment ℝ qc qh at hi; refine Zx ⟨Mk qc qd, ?_⟩ hi
    exact Zw.mpr ⟨qg, by norm_num [qg, ZN], rfl⟩
  · exact hi
  · exfalso; refine hzA (M2.mpr ⟨2, ?_⟩)
    change z ∈ segment ℝ qf qb at hi; refine Zx ⟨?_, Ml qd qb⟩ hi
    rw [Mm]; refine Zw.mpr ⟨ZS / ZV, by norm_num [ZS, ZV, ZT], ?_⟩
    apply za <;> simp [qb, qd, qf, qa] <;>
     norm_num [ZV, ZS, ZT] <;> ring
 have c : ∀ w ∈ frontier qM, q9.ap w ∈ frontier qM ∪ segment ℝ qh qf := by
  rw [qM, qR.fE]; intro w hw
  rcases M2.mp hw with ⟨i, hi⟩
  have d := q9.iS (qF i) (qF (z5 i)) ▸ MK _ hi; fin_cases i
  · right; change q9.ap w ∈ segment ℝ (q9.ap qb) (q9.ap qc) at d; rwa [Qd, Qe] at d
  · left; refine M2.mpr ⟨2, ?_⟩
    change q9.ap w ∈ segment ℝ (q9.ap qc) (q9.ap qd) at d; rw [Qe, Qf] at d
    refine Zx ⟨?_, Mk qd qb⟩ d
    rw [Mm]; refine Zw.mpr ⟨ZS / ZV, by norm_num [ZS, ZV, ZT], ?_⟩
    apply za <;> simp [qb, qd, qf, qa] <;>
     norm_num [ZV, ZS, ZT] <;> ring
  · left; refine M2.mpr ⟨1, ?_⟩
    change q9.ap w ∈ segment ℝ (q9.ap qd) (q9.ap qb) at d; rw [Qf, Qd, Mm] at d
    refine Zx ⟨?_, Ml qc qd⟩ d
    exact Zw.mpr ⟨qg, by norm_num [qg, ZN], rfl⟩
 have hS0 : (⋃ j, frontier ((QW D).piece j)) \ frontier qM ⊆ segment ℝ qh qf ∪
  q9.ap '' ((⋃ i, frontier (D.piece i)) \ frontier qM) := by
  intro z ⟨hz, hnotA⟩
  rcases M2.mp hz with ⟨j, hj⟩
  have g : z ∈ frontier qO ∪ ⋃ i, frontier (q9.ap '' D.piece i) := by
   revert hj; refine Fin.cases ?_ (fun i => ?_) j
   · exact Or.inl
   · exact fun h => Or.inr (M2.mpr ⟨i, h⟩)
  rcases g with hz0 | hz1
  · exact Or.inl (b ⟨hz0, hnotA⟩)
  · rcases M2.mp hz1 with ⟨i, hi⟩
    change z ∈ frontier (q9.toHomeomorph '' D.piece i) at hi
    rw [← q9.toHomeomorph.image_frontier] at hi
    rcases hi with ⟨w, hw, rfl⟩
    by_cases e : w ∈ frontier qM
    · rcases c w e with h1 | h2
      · exact absurd h1 hnotA
      · exact Or.inl h2
    · exact Or.inr ⟨w, ⟨M2.mpr ⟨i, hw⟩, e⟩, rfl⟩
 calc cost (QW D)
     ≤ H1 (segment ℝ qh qf ∪ q9.ap '' ((⋃ i, frontier (D.piece i)) \ frontier qM)) := Mc hS0
   _ ≤ H1 (segment ℝ qh qf) + H1 (q9.ap '' ((⋃ i, frontier (D.piece i)) \ frontier qM)) := Md _ _
   _ = ofReal ZN + ofReal ZN * cost D := by rw [ZA, qr, z2]; rfl
private lemma exists_dissection_cost_lt (ε : ℝ) (hε : 0 < ε) :
 ∃ D : Ge qM qN, QS D ∧ cost D < ofReal (ZX + ε) := by
 let C0 : ℝ := (cost QR).toReal; have d : cost QR = ofReal C0 := (X6 QU.ne).symm
 have e : 0 ≤ C0 := Ms
 let o : ℕ → Ge qM qN := fun N => QW^[N] QR
 have b : ∀ N : ℕ, QS (o N) ∧ cost (o N) ≤ ofReal (ZX * (1 - ZN ^ N) + ZN ^ N * C0) := by
  intro N
  induction N with
  | zero =>
    refine ⟨QT, ?_⟩
    simp [o, d]
  | succ N ih =>
    have i : 0 ≤ ZN := by norm_num [ZN]
    have c : 0 ≤ ZX * (1 - ZN ^ N) + ZN ^ N * C0 := by
     have q : ZN ^ N ≤ 1 := pow_le_one₀ i (by norm_num [ZN])
     have g : 0 ≤ ZX := by norm_num [ZX]
     nlinarith [WO i N]
    have j : o (N + 1) = QW (o N) := Function.iterate_succ_apply' QW N QR
    refine ⟨j ▸ QX ih.1, ?_⟩
    rw [j]
    calc cost (QW (o N))
        ≤ ofReal ZN + ofReal ZN * cost (o N) := QY (o N)
      _ ≤ ofReal ZN + ofReal ZN * ofReal (ZX * (1 - ZN ^ N) + ZN ^ N * C0) := by gcongr; exact ih.2
      _ = ofReal (ZX * (1 - ZN ^ (N + 1)) + ZN ^ (N + 1) * C0) := by
          rw [← ofReal_mul i, ← ofReal_add i (W9 i c)]; congr 1; simp only [ZN, ZX, pow_succ]; ring
 have l : Filter.Tendsto (fun N : ℕ => ZN ^ N * (C0 + 1)) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
   (by norm_num [ZN]) (by norm_num [ZN])).mul_const (C0 + 1)
 rcases (Metric.tendsto_atTop.mp l ε hε) with ⟨N, hN⟩
 have hlt : ZN ^ N * (C0 + 1) < ε := by
  have h := hN N le_rfl
  have p : 0 ≤ ZN ^ N * (C0 + 1) := W9 (WO (by norm_num [ZN]) N) (by positivity)
  rwa [WD, XF, abs_of_nonneg p] at h
 refine ⟨o N, (b N).1, Ma (b N).2 ?_⟩
 refine ofReal_lt_ofReal_iff (by simp only [ZX]; linarith) |>.mpr ?_
 have q : 0 ≤ ZN ^ N := WO (by norm_num [ZN]) N
 have hc : 0 < ZX := by norm_num [ZX]
 nlinarith
private noncomputable def QZ : ℝ := Z1 / (1 + Z0)
private noncomputable def Q0 (z : PL) : ℝ := px z + QZ * py z
private lemma Q1 : 0 < QZ := Wd Z4 (by norm_num [Z0])
private lemma Q2 : QZ < 1 / 100 := by
 rw [QZ, div_lt_iff₀ (by norm_num [Z0])]; have h := Z3.2; simp only [Z0]; linarith
private lemma Q3 (t : ℝ) : Q0 (t • qc) = t := by simp [Q0, qc]
private lemma Q4 (t : ℝ) : Q0 (t • qa) = t := by
 simp only [Q0, QZ, qa, zk, zl, Z, J]
 have b : 1 + Z0 ≠ 0 := by norm_num [Z0]
 have h1 := Z2; field_simp; linear_combination t * h1
private lemma Q5 (a b : ℝ) (u v : PL) : Q0 (a • u + b • v) = a * Q0 u + b * Q0 v := by
 simp only [Q0, ze, zf, zk, zl]; ring
private noncomputable def Q6 (t : ℝ) : Set PL := segment ℝ (t • qc) (t • qa)
private noncomputable def Q7 (t : ℝ) : Set PL := openSegment ℝ (t • qc) (t • qa)
private lemma Q8 {t : ℝ} {z : PL} (hz : z ∈ Q6 t) : Q0 z = t := by
 rcases Zw.mp hz with ⟨s, _, rfl⟩
 rw [Q5, Q3, Q4]; ring
private noncomputable def Q9 : NNReal := ⟨sqrt (1 + QZ ^ 2), sqrt_nonneg _⟩
private lemma va : (Q9 : ℝ) = sqrt (2 / (1 + Z0)) := by
 change sqrt (1 + QZ ^ 2) = _; congr 1; simp only [QZ]
 have b : 1 + Z0 ≠ 0 := by norm_num [Z0]
 have h1 := Z2; field_simp; linear_combination h1
private lemma vb : 1 ≤ (Q9 : ℝ) ∧ (Q9 : ℝ) < 10001 / 10000 := by
 rw [va]
 refine ⟨?_, ?_⟩
 · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num [Z0])
 · rw [sqrt_lt' (by norm_num)]; simp only [Z0]; norm_num
private lemma vc : LipschitzWith Q9 Q0 := by
 rw [lipschitzWith_iff_dist_le_mul]; intro u v; rw [WD, W1]
 have hS0 : Q0 u - Q0 v = px (u - v) + QZ * py (u - v) := by simp only [Q0, zg, zh]; ring
 rw [hS0]; refine le_of_sq_le_sq ?_ (W9 Q9.2 (Uv _))
 rw [sq_abs, mul_pow, zp]
 change (px (u - v) + QZ * py (u - v)) ^ 2 ≤
  sqrt (1 + QZ ^ 2) ^ 2 * (px (u - v) ^ 2 + py (u - v) ^ 2)
 rw [sq_sqrt (by positivity)]; nlinarith [UC (QZ * px (u - v) - py (u - v))]
private lemma vd {z : PL} {t : ℝ} (ht : ZQ ≤ t) (hz : t ≤ Q0 z) : (100 : ℝ) / 143 ≤ ‖z‖ := by
 have h1 : ZQ ≤ (Q9 : ℝ) * ‖z‖ := by
  have hd := vc.dist_le_mul z 0; simp only [Q0, zb, zd, Xz, XD, dist_zero_right] at hd
  exact (ht.trans hz).trans ((le_abs_self _).trans hd)
 have h2 : (Q9 : ℝ) < 10001 / 10000 := vb.2; have b : 0 ≤ ‖z‖ := Uv z; simp only [ZQ] at h1
 nlinarith
private noncomputable def ve (z : PL) : ℝ := Real.arctan (py z / px z)
private noncomputable def vf (p q : PL) : ℝ := ve q - ve p
private lemma vg (f f' : ℝ → ℝ) (e : ContinuousOn f (Icc 0 1))
 (c : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) :
 ∃ s ∈ Ioo (0 : ℝ) 1, f' s = (f 1 - f 0) / (1 - 0) := by
 let g : ℝ → ℝ := fun t => f t - (f 1 - f 0) * t
 have v : ContinuousOn g (Icc 0 1) := e.sub (continuousOn_const.mul continuousOn_id)
 have i : g 0 = g 1 := by simp [g]
 have w : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (f' t - (f 1 - f 0)) t := fun t ht =>
  (c t ht).sub (((hasDerivAt_id t).const_mul (f 1 - f 0)).congr_deriv (XB _))
 have b : ∀ {h : ℝ → ℝ} {s d : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
  (∀ t ∈ Icc (0 : ℝ) 1, h t ≤ h s) → HasDerivAt h d s → d = 0 := by
  intro h s d hs hle hd
  have l : d ≤ 0 := le_of_tendsto hd.tendsto_slope_zero_right
   (Filter.eventually_of_mem (Ioo_mem_nhdsGT (Wf.mpr hs.2)) fun u hu =>
    smul_nonpos_of_nonneg_of_nonpos (WN.mpr hu.1.le)
     (sub_nonpos.mpr (hle (s + u) ⟨by linarith [hs.1, hu.1], by linarith [hu.2]⟩)))
  have j : 0 ≤ d := ge_of_tendsto hd.tendsto_slope_zero_left
   (Filter.eventually_of_mem (Ioo_mem_nhdsLT (neg_neg_of_pos hs.1)) fun u hu =>
    smul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu.2.le)
     (sub_nonpos.mpr (hle (s + u) ⟨by linarith [hu.1], by linarith [hs.2, hu.2]⟩)))
  exact le_antisymm l j
 have r : ∃ s ∈ Ioo (0 : ℝ) 1,
  (∀ t ∈ Icc (0 : ℝ) 1, g t ≤ g s) ∨ (∀ t ∈ Icc (0 : ℝ) 1, -g t ≤ -g s) := by
  rcases isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ v with ⟨s₁, hs₁, o⟩
  by_cases h1 : s₁ ∈ Ioo (0 : ℝ) 1
  · exact ⟨s₁, h1, Or.inl o⟩
  · rcases isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ v with ⟨s₂, hs₂, p⟩
    by_cases h2 : s₂ ∈ Ioo (0 : ℝ) 1
    · exact ⟨s₂, h2, Or.inr fun t ht => neg_le_neg (p ht)⟩
    · have q : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u ∉ Ioo (0 : ℝ) 1 → g u = g 0 :=
       fun hu aa => (W3 hu.1).elim (fun h => h ▸ rfl) fun ha =>
        (W3 hu.2).elim (fun h => h ▸ i.symm) fun hb => (aa ⟨ha, hb⟩).elim
      refine ⟨1 / 2, by norm_num, Or.inl fun t ht => ?_⟩
      calc g t ≤ g s₁ := o ht
        _ = g s₂ := (q hs₁ h1).trans (q hs₂ h2).symm
        _ ≤ g (1 / 2) := p (by norm_num)
 rcases r with ⟨s, hs, hm | hm⟩
 · have := b hs hm (w s hs); exact ⟨s, hs, by linarith⟩
 · have := b hs hm (w s hs).neg; exact ⟨s, hs, by linarith⟩
private lemma vh {p q : PL} {s : ℝ} (hx : 0 < px (p + s • (q - p))) :
 HasDerivAt (fun τ : ℝ => ve (p + τ • (q - p)))
  (zy (p + s • (q - p)) (q - p) / ‖p + s • (q - p)‖ ^ 2) s := by
 let z : ℝ → PL := fun τ => p + τ • (q - p)
 have d : HasDerivAt (fun τ => px (z τ)) (px (q - p)) s := by
  simpa [z] using ((hasDerivAt_id s).mul_const (px (q - p))).const_add (px p)
 have e : HasDerivAt (fun τ => py (z τ)) (py (q - p)) s := by
  simpa [z] using ((hasDerivAt_id s).mul_const (py (q - p))).const_add (py p)
 have c : HasDerivAt (fun τ => py (z τ) / px (z τ))
  ((py (q - p) * px (z s) - py (z s) * px (q - p)) / px (z s) ^ 2) s :=
  e.div d hx.ne'
 have b := (hasDerivAt_arctan (py (z s) / px (z s))).comp s c; refine b.congr_deriv ?_
 rw [zp, zy]; have h : px (z s) ≠ 0 := hx.ne'
 have g : px (z s) ^ 2 + py (z s) ^ 2 ≠ 0 := by positivity
 field_simp; ring
private lemma vi {p q : PL} (hx : ∀ z ∈ segment ℝ p q, 0 < px z)
 (hn : ∀ z ∈ segment ℝ p q, (100 : ℝ) / 143 ≤ ‖z‖) :
 |vf p q| ≤ (143 / 100 : ℝ) * dist p q := by
 let f : ℝ → ℝ := fun τ => ve (p + τ • (q - p))
 have j : ∀ τ ∈ Icc (0 : ℝ) 1, p + τ • (q - p) ∈ segment ℝ p q := fun τ hτ => by
  exact Zw.mpr ⟨τ, hτ, by rw [Xn, Xp, Xm]; abel⟩
 have d : ∀ τ ∈ Icc (0 : ℝ) 1,
  HasDerivAt f (zy (p + τ • (q - p)) (q - p) / ‖p + τ • (q - p)‖ ^ 2) τ :=
  fun τ hτ => vh (hx _ (j τ hτ))
 have g : ContinuousOn f (Icc 0 1) := fun τ hτ => (d τ hτ).continuousAt.continuousWithinAt
 rcases vg f _ g
  (fun τ hτ => d τ ⟨hτ.1.le, hτ.2.le⟩) with ⟨s, hs, e⟩
 have i : f 1 - f 0 = vf p q := by simp [f, vf]
 rw [i, XF, div_one] at e; rw [← e, abs_div]; set zs := p + s • (q - p)
 have c : zs ∈ segment ℝ p q := j s ⟨hs.1.le, hs.2.le⟩
 have o : (100 : ℝ) / 143 ≤ ‖zs‖ := hn zs c; have b : 0 < ‖zs‖ := XN (by norm_num) o
 have l : |zy zs (q - p)| ≤ ‖zs‖ * ‖q - p‖ := by
  refine le_of_sq_le_sq ?_ (W9 b.le (Uv _))
  rw [sq_abs, mul_pow]; linarith [zG zs (q - p), UC (@inner ℝ PL _ zs (q - p))]
 rw [XH (WP b), div_le_iff₀ (WP b), XP, W1]
 calc |zy zs (q - p)| ≤ ‖zs‖ * ‖q - p‖ := l
   _ ≤ (143 / 100 : ℝ) * ‖q - p‖ * ‖zs‖ ^ 2 := by
       have h1 : 1 ≤ (143 / 100 : ℝ) * ‖zs‖ := by linarith
       have h2 := WR h1 (W9 b.le (Uv (q - p)))
       have h3 : (143 / 100 : ℝ) * ‖zs‖ * (‖zs‖ * ‖q - p‖) =
           (143 / 100 : ℝ) * ‖q - p‖ * ‖zs‖ ^ 2 := by ring
       linarith
private lemma vj {A C p' q' : PL} (hx : ∀ z ∈ segment ℝ A C, 0 < px z)
 (l : (24 / 25 : ℝ) * dist A C * max (‖A‖ ^ 2) (‖C‖ ^ 2) ≤ zy A C)
 (u : p' ∈ segment ℝ A C) (v : q' ∈ segment ℝ A C)
 (o : ∃ lam : ℝ, 0 ≤ lam ∧ q' - p' = lam • (C - A)) :
 (24 / 25 : ℝ) * dist p' q' ≤ vf p' q' := by
 rcases o with ⟨lam, q, w⟩
 have hS0 : segment ℝ p' q' ⊆ segment ℝ A C := Zx ⟨u, v⟩
 let f : ℝ → ℝ := fun τ => ve (p' + τ • (q' - p'))
 have r : ∀ τ ∈ Icc (0 : ℝ) 1, p' + τ • (q' - p') ∈ segment ℝ A C := fun τ hτ =>
  hS0 (Zw.mpr ⟨τ, hτ, by rw [Xn, Xp, Xm]; abel⟩)
 have i : ∀ τ ∈ Icc (0 : ℝ) 1,
  HasDerivAt f (zy (p' + τ • (q' - p')) (q' - p') / ‖p' + τ • (q' - p')‖ ^ 2) τ :=
  fun τ hτ => vh (hx _ (r τ hτ))
 rcases vg f _
  (fun τ hτ => (i τ hτ).continuousAt.continuousWithinAt)
  (fun τ hτ => i τ ⟨hτ.1.le, hτ.2.le⟩) with ⟨s, hs, j⟩
 have p : f 1 - f 0 = vf p' q' := by simp [f, vf]
 rw [p, XF, div_one] at j; rw [← j]; set zs := p' + s • (q' - p')
 have d : zs ∈ segment ℝ A C := r s ⟨hs.1.le, hs.2.le⟩
 have e : 0 < ‖zs‖ ^ 2 := by rw [zp]; have := hx zs d; positivity
 have c : ‖zs‖ ^ 2 ≤ max (‖A‖ ^ 2) (‖C‖ ^ 2) := by
  rcases Zw.mp d with ⟨t, ⟨ht0, ht1⟩, hzeq⟩
  have hn : ‖zs‖ ≤ (1 - t) * ‖A‖ + t * ‖C‖ := by
   rw [← hzeq]
   calc ‖(1 - t) • A + t • C‖ ≤ ‖(1 - t) • A‖ + ‖t • C‖ := norm_add_le _ _
     _ = (1 - t) * ‖A‖ + t * ‖C‖ := by
         rw [X5, X5, Mb (by linarith),
           Mb ht0]
  have aa : ‖zs‖ ^ 2 ≤ (1 - t) * ‖A‖ ^ 2 + t * ‖C‖ ^ 2 := by
   have h1 : ‖zs‖ ^ 2 ≤ ((1 - t) * ‖A‖ + t * ‖C‖) ^ 2 := sq_le_sq' (by linarith [Uv zs]) hn
   have h2 : ((1 - t) * ‖A‖ + t * ‖C‖) ^ 2 ≤ (1 - t) * ‖A‖ ^ 2 + t * ‖C‖ ^ 2 := by
    have : (1 - t) * ‖A‖ ^ 2 + t * ‖C‖ ^ 2 - ((1 - t) * ‖A‖ + t * ‖C‖) ^ 2 =
     t * (1 - t) * (‖A‖ - ‖C‖) ^ 2 := by ring
    nlinarith [W9 (W9 ht0 (Wb.mpr ht1)) (UC (‖A‖ - ‖C‖))]
   exact h1.trans h2
  have hA : ‖A‖ ^ 2 ≤ max (‖A‖ ^ 2) (‖C‖ ^ 2) := le_max_left _ _
  have hC : ‖C‖ ^ 2 ≤ max (‖A‖ ^ 2) (‖C‖ ^ 2) := K24 _ _; nlinarith
 have g : zy zs (q' - p') = lam * zy A C := by
  rcases Zw.mp d with ⟨t, _, hzeq⟩
  rw [← hzeq, w, zE]; congr 1; simp only [zy, ze, zf, zk, zl, zg, zh]; ring
 have b : dist p' q' = lam * dist A C := by rw [XP, W1, w, X5, Mb q, ← W1, XP]
 rw [le_div_iff₀ e, g, b]
 calc (24 / 25 : ℝ) * (lam * dist A C) * ‖zs‖ ^ 2
     ≤ lam * ((24 / 25 : ℝ) * dist A C * max (‖A‖ ^ 2) (‖C‖ ^ 2)) := by
       have : 0 ≤ (24 / 25 : ℝ) * (lam * dist A C) := by positivity
       nlinarith
   _ ≤ lam * zy A C := WQ l q
private lemma vk {e p q : PL} (hp : ∃ s : ℝ, 0 < s ∧ p = s • e)
 (hq : ∃ s : ℝ, 0 < s ∧ q = s • e) (_hex : px e ≠ 0) : vf p q = 0 := by
 rcases hp with ⟨sp, b, rfl⟩
 rcases hq with ⟨sq, c, rfl⟩
 simp only [vf, ve, zk, zl, mul_div_mul_left _ _ b.ne', mul_div_mul_left _ _ c.ne', XG]
private lemma vl (f : ℝ → ℝ) (ys : List ℝ) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (h2 : i₂ < ys.length) :
 f ys[i₂] - f ys[i₁] = ∑ r ∈ Finset.Ico i₁ i₂, (f (ys.getD (r + 1) 0) - f (ys.getD r 0)) := by
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
 induction d with
 | zero => simp
 | succ d ih =>
   have hd : i₁ + d < ys.length := by omega
   have hd1 : i₁ + d + 1 < ys.length := by omega
   have hU0 : ∑ r ∈ Finset.Ico i₁ (i₁ + (d + 1)), (f (ys.getD (r + 1) 0) - f (ys.getD r 0)) =
    (∑ r ∈ Finset.Ico i₁ (i₁ + d), (f (ys.getD (r + 1) 0) - f (ys.getD r 0))) +
     (f ys[i₁ + d + 1] - f ys[i₁ + d]) := by
    rw [show i₁ + (d + 1) = (i₁ + d) + 1 by omega, sum_Ico_succ_top (Nat.le_add_right i₁ d),
     Zs ys 0 hd, Zs ys 0 hd1]
   have b : f ys[i₁ + (d + 1)] = f ys[i₁ + d + 1] := by congr 2
   rw [hU0, ← ih (Nat.le_add_right i₁ d) hd, b]; ring
private structure vn where
 x2 : ℝ
 yT : ℝ
 vM : PL
 xL : ZP ≤ x2
 xU : x2 < 3 / 2
 yL : ZP ≤ yT
 yU : yT < 3 / 2
 hMid_ell : ZP < Q0 vM
 m6 : px vM ≠ x2
 m7 : px vM ≠ yT * Z0
 m8 : 0 < px vM ∧ px vM < 3 / 2 ∧ 0 < py vM ∧ py vM < 1 / 2
 cW : Ze ![qb, pt x2 0, vM, yT • qa]
 fB : (24 / 25 : ℝ) * dist (pt x2 0) vM * max (‖pt x2 0‖ ^ 2) (‖vM‖ ^ 2) ≤ zy (pt x2 0) vM
 fA : (24 / 25 : ℝ) * dist vM (yT • qa) * max (‖vM‖ ^ 2) (‖yT • qa‖ ^ 2) ≤ zy vM (yT • qa)
private noncomputable def vn.vt (C : vn) : Fin 4 → PL := ![qb, pt C.x2 0, C.vM, C.yT • qa]
private noncomputable def vn.rg (C : vn) : Set PL := Zd C.vt
private noncomputable def vn.vB (C : vn) : PL := pt C.x2 0
private noncomputable def vn.vT (C : vn) : PL := C.yT • qa
private lemma vo {a b : ℝ} (p : a < b) {la lb : ℝ × ℝ}
 (c : ∀ x ∈ Ioo a b, la.1 * x + la.2 ≠ lb.1 * x + lb.2)
 (g : la.1 * ((a + b) / 2) + la.2 < lb.1 * ((a + b) / 2) + lb.2) :
 (∀ x ∈ Ioo a b, la.1 * x + la.2 < lb.1 * x + lb.2) ∧
  (∀ x ∈ Icc a b, la.1 * x + la.2 ≤ lb.1 * x + lb.2) := by
 let d : ℝ → ℝ := fun x => (lb.1 - la.1) * x + (lb.2 - la.2)
 have v : 0 < d ((a + b) / 2) := by dsimp only [d]; linarith
 have hne : ∀ x ∈ Ioo a b, d x ≠ 0 := fun x hx h => c x hx (by dsimp only [d] at h; linarith)
 have j : ∀ e : ℝ, (a ≤ e ∧ e ≤ b) → 0 ≤ d e := fun e ⟨he1, he2⟩ => by
  by_contra h
  let m := (a + b) / 2; let t := d e / (d e - d m)
  have i : d e - d m < 0 := by linarith
  have ht0 : 0 < t := div_pos_of_neg_of_neg (UF.mp h) i
  have ht1 : t < 1 := (div_lt_one_of_neg i).mpr (by linarith); let x0 := (1 - t) * e + t * m
  have hx0 : x0 ∈ Ioo a b :=
   ⟨by dsimp only [x0, m]; nlinarith, by dsimp only [x0, m]; nlinarith⟩
  have l : d x0 = (1 - t) * d e + t * d m := by dsimp only [d, x0]; ring
  have o : t * (d e - d m) = d e := W8 _ i.ne; exact hne x0 hx0 (by linarith)
 have r := j a ⟨le_rfl, p.le⟩; have u := j b ⟨p.le, le_rfl⟩
 have q : ∀ x ∈ Icc a b, 0 ≤ d x := fun x ⟨h1, h2⟩ => by
  let t := (x - a) / (b - a); have i : 0 < b - a := Wf.mpr p
  have ht0 : 0 ≤ t := Wa (Wb.mpr h1) i.le
  have ht1 : 0 ≤ 1 - t := Wb.mpr ((WW i).mpr (by linarith))
  have hx : x = (1 - t) * a + t * b := by
   have : t * (b - a) = x - a := W8 _ i.ne'; linarith
  have l : d x = (1 - t) * d a + t * d b := by
   conv_lhs => rw [hx]
   dsimp only [d]; ring
  nlinarith [W9 ht1 r, W9 ht0 u]
 refine ⟨fun x hx => ?_, fun x hx => by have := q x hx; dsimp only [d] at this; linarith⟩
 have hle := q x ⟨hx.1.le, hx.2.le⟩; have w := hne x hx
 dsimp only [d] at hle w; exact UD (by linarith) (fun h => w (by linarith))
private structure vp where
 C : vn
 t₀ : ℝ
 ht₀_lo : ZQ < t₀
 ht₀_hi : t₀ < ZP
 P : Set PL
 pC : IsClosed P
 m : ℕ
 pS : Fin m → PL
 qS : Fin m → PL
 pF0 : frontier P = ⋃ i, segment ℝ (pS i) (qS i)
 hslice : Q7 t₀ ⊆ interior P
 dO : Disjoint (interior P)
  (openSegment ℝ C.vB C.vM ∪ openSegment ℝ C.vM C.vT)
private noncomputable def vp.Q (S : vp) : Set PL := S.C.rg
private noncomputable def vp.U (S : vp) : Set PL :=
 {z | z ∈ interior S.Q ∧ S.t₀ < Q0 z ∧ z ∉ S.P}
private noncomputable def vp.vq (S : vp) (r : Fin (5 + S.m)) : PL := if r.val = 0 then qb
 else if r.val = 1 then S.C.vB
 else if r.val = 2 then S.C.vM
 else if r.val = 3 then S.C.vT
 else if h : r.val < 5 then S.t₀ • qc
 else S.pS ⟨r.val - 5, by omega⟩
private noncomputable def vp.vr (S : vp) (r : Fin (5 + S.m)) : PL := if r.val = 0 then S.C.vB
 else if r.val = 1 then S.C.vM
 else if r.val = 2 then S.C.vT
 else if r.val = 3 then qb
 else if h : r.val < 5 then S.t₀ • qa
 else S.qS ⟨r.val - 5, by omega⟩
private noncomputable def vp.vs (S : vp) (r : Fin (5 + S.m)) : Option (ℝ × ℝ) :=
 if px (S.vq r) = px (S.vr r) then none
 else
  let a := (py (S.vr r) - py (S.vq r)) / (px (S.vr r) - px (S.vq r))
  some (a, py (S.vq r) - a * px (S.vq r))
private noncomputable def vp.vu (S : vp) : Finset (ℝ × ℝ) := by
 classical
 exact ({(0, -1), (0, 1)} : Finset (ℝ × ℝ)) ∪ univ.biUnion fun r : Fin (5 + S.m) =>
  match S.vs r with
  | none => ∅
  | some l => {l}
private noncomputable def vp.vv (S : vp) : Finset ℝ := by
 classical
 exact ({0, 2} : Finset ℝ) ∪ (univ.image fun r : Fin (5 + S.m) => px (S.vq r)) ∪
  (univ.image fun r : Fin (5 + S.m) => px (S.vr r)) ∪ ((S.vu ×ˢ S.vu).biUnion fun p =>
   if p.1.1 = p.2.1 then ∅ else {(p.2.2 - p.1.2) / (p.1.1 - p.2.1)})
private noncomputable def vp.vw (S : vp) : Finset ℝ := by
 classical exact S.vv.filter fun x => 0 ≤ x ∧ x ≤ 2
private noncomputable def vp.xs (S : vp) : List ℝ := S.vw.sort (· ≤ ·)
private lemma vp.vz (S : vp) : S.xs.Pairwise (· < ·) := Zz S.vw
private lemma vp.vA (S : vp) (x : ℝ) : x ∈ S.xs ↔ x ∈ S.vv ∧ 0 ≤ x ∧ x ≤ 2 := by
 classical rw [vp.xs, Finset.mem_sort, vp.vw, Mz]
private lemma vp.vC (S : vp) : (0 : ℝ) ∈ S.xs := by
 classical exact (S.vA 0).mpr ⟨by simp [vp.vv], by norm_num⟩
private lemma vp.vD (S : vp) : (2 : ℝ) ∈ S.xs := by
 classical exact (S.vA 2).mpr ⟨by simp [vp.vv], by norm_num⟩
private lemma vp.xN (S : vp) : 2 ≤ S.xs.length := by
 rcases M1.mp S.vC with ⟨i0, d, b⟩
 rcases M1.mp S.vD with ⟨i2, e, c⟩
 have : i0 ≠ i2 := fun h => by subst h; linarith
 omega
private lemma vp.vE (S : vp) : S.xs[0]'(by have := S.xN; omega) = 0 := by
 rcases M1.mp S.vC with ⟨i0, c, b⟩
 by_cases h : i0 = 0
 · subst h; exact b
 · have hlt := M0.mp S.vz 0 i0 (by omega) c (by omega)
   linarith [((S.vA S.xs[0]).mp (UY (by omega))).2.1]
private lemma vp.vF (S : vp) : S.xs[S.xs.length - 1]'(by have := S.xN; omega) = 2 := by
 have c := S.xN
 rcases M1.mp S.vD with ⟨i2, d, b⟩
 by_cases h : i2 = S.xs.length - 1
 · subst h; exact b
 · have hlt := M0.mp S.vz i2 (S.xs.length - 1) d (by omega)
    (by omega)
   linarith [((S.vA S.xs[S.xs.length - 1]).mp (UY (by omega))).2.2]
private lemma vp.vG (S : vp) (j : ℕ) (hj : j + 1 < S.xs.length)
 (l₁ l₂ : ℝ × ℝ) (hl₁ : l₁ ∈ S.vu) (hl₂ : l₂ ∈ S.vu) (hne : l₁ ≠ l₂) :
 let xm := (S.xs[j] + S.xs[j + 1]) / 2
 l₁.1 * xm + l₁.2 < l₂.1 * xm + l₂.2 ∧
  (∀ x ∈ Ioo S.xs[j] S.xs[j + 1], l₁.1 * x + l₁.2 < l₂.1 * x + l₂.2) ∧
  (∀ x ∈ Icc S.xs[j] S.xs[j + 1], l₁.1 * x + l₁.2 ≤ l₂.1 * x + l₂.2) ∨
 l₂.1 * xm + l₂.2 < l₁.1 * xm + l₁.2 ∧
  (∀ x ∈ Ioo S.xs[j] S.xs[j + 1], l₂.1 * x + l₂.2 < l₁.1 * x + l₁.2) ∧
  (∀ x ∈ Icc S.xs[j] S.xs[j + 1], l₂.1 * x + l₂.2 ≤ l₁.1 * x + l₁.2) := by
 classical
 have p : S.xs[j] < S.xs[j + 1] := M0.mp S.vz j (j + 1) (by omega) hj (by omega)
 have i := ((S.vA S.xs[j]).mp (UY (by omega))).2; have d := ((S.vA S.xs[j + 1]).mp (UY hj)).2
 have b : ∀ x ∈ Ioo S.xs[j] S.xs[j + 1], l₁.1 * x + l₁.2 ≠ l₂.1 * x + l₂.2 := by
  intro x ⟨hx1, hx2⟩ heq
  by_cases ha : l₁.1 = l₂.1
  · exact hne (Prod.ext ha (by rw [ha] at heq; linarith))
  · have e : x = (l₂.2 - l₁.2) / (l₁.1 - l₂.1) := by
     rw [eq_div_iff (WL.mpr ha)]; linarith
    have c : x ∈ S.vv := by
     rw [e, vp.vv]
     refine MB _ (mem_biUnion.mpr
      ⟨(l₁, l₂), Finset.mem_product.mpr ⟨hl₁, hl₂⟩, by simp [ha]⟩)
    have g : x ∈ S.xs := (S.vA x).mpr ⟨c, by linarith, by linarith⟩
    rcases M1.mp g with ⟨idx, l, rfl⟩
    rcases lt_trichotomy idx j with hlt | rfl | o
    · exact UG.mpr hx1.le
       (M0.mp S.vz idx j l (by omega) hlt)
    · exact K30 _ hx1
    · rcases W3 (show j + 1 ≤ idx by omega) with rfl | hlt
      · exact K30 _ hx2
      · exact UG.mpr hx2.le
         (M0.mp S.vz (j + 1) idx hj l hlt)
 have q : (S.xs[j] + S.xs[j + 1]) / 2 ∈ Ioo S.xs[j] S.xs[j + 1] := ⟨by linarith, by linarith⟩
 rcases lt_or_gt_of_ne (b _ q) with hlt | o
 · exact Or.inl ⟨hlt, vo p b hlt⟩
 · exact Or.inr ⟨o, vo p (fun x hx h => b x hx h.symm) o⟩
private noncomputable def vp.Ks (S : vp) : ℕ := S.xs.length - 1
private noncomputable def vp.Lc (S : vp) : ℕ := S.vu.card
private lemma vp.kA (S : vp) : S.Ks + 1 = S.xs.length := by have := S.xN; dsimp [vp.Ks]; omega
private lemma vp.kP (S : vp) : 0 < S.Ks := by have := S.xN; dsimp [vp.Ks]; omega
private def vH (xm : ℝ) (l₁ l₂ : ℝ × ℝ) : Prop := l₁.1 * xm + l₁.2 < l₂.1 * xm + l₂.2 ∨
 (l₁.1 * xm + l₁.2 = l₂.1 * xm + l₂.2 ∧ l₁.1 ≤ l₂.1)
private lemma vI (xm : ℝ) :
 IsTrans (ℝ × ℝ) (vH xm) ∧ Std.Antisymm (vH xm) ∧ Std.Total (vH xm) :=
 ⟨⟨by
  rintro a b c (h1 | ⟨h1, g1⟩) (h2 | ⟨h2, g2⟩)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, g1.trans g2⟩⟩,
  ⟨by
   rintro a b (h1 | ⟨h1, g1⟩) (h2 | ⟨h2, g2⟩) <;> try linarith
   have ha : a.1 = b.1 := le_antisymm g1 g2
   exact Prod.ext ha (by rw [ha] at h1; linarith)⟩,
  ⟨fun a b => by
   rcases lt_trichotomy (a.1 * xm + a.2) (b.1 * xm + b.2) with h | h | h
   · exact Or.inl (Or.inl h)
   · exact (le_total a.1 b.1).imp (fun g => Or.inr ⟨h, g⟩) (fun g => Or.inr ⟨h.symm, g⟩)
   · exact Or.inr (Or.inl h)⟩⟩
private noncomputable def vp.sl (S : vp) (j : Fin S.Ks) : List (ℝ × ℝ) :=
 let xm := (S.xs[j.val]'(by have := S.kA; omega) +
  S.xs[j.val + 1]'(by have := S.kA; omega)) / 2
 @Finset.sort (ℝ × ℝ) S.vu (vH xm) (fun _ _ => K04 _)
  (vI xm).1 (vI xm).2.1 (vI xm).2.2
private lemma vp.vJ (S : vp) (j : Fin S.Ks) :
 let xm := (S.xs[j.val]'(by have := S.kA; omega) +
  S.xs[j.val + 1]'(by have := S.kA; omega)) / 2
 (S.sl j).length = S.Lc ∧ (∀ l, l ∈ S.sl j ↔ l ∈ S.vu) ∧ (S.sl j).Pairwise (vH xm) ∧
 (S.sl j).Nodup := by
 intro xm
 exact ⟨@Finset.length_sort (ℝ × ℝ) S.vu (vH xm) (fun _ _ => K04 _)
  (vI xm).1 (vI xm).2.1 (vI xm).2.2,
  fun l => @Finset.mem_sort (ℝ × ℝ) S.vu (vH xm) (fun _ _ => K04 _)
   (vI xm).1 (vI xm).2.1 (vI xm).2.2 l,
  @Finset.pairwise_sort (ℝ × ℝ) S.vu (vH xm) (fun _ _ => K04 _)
   (vI xm).1 (vI xm).2.1 (vI xm).2.2,
  @Finset.sort_nodup (ℝ × ℝ) S.vu (vH xm) (fun _ _ => K04 _)
   (vI xm).1 (vI xm).2.1 (vI xm).2.2⟩
private noncomputable def vp.gL (S : vp) (j : Fin S.Ks) (k : ℕ) : ℝ × ℝ :=
 (S.sl j).getD k (0, 0)
private noncomputable def vp.vK (S : vp) (j : Fin S.Ks) (k : Fin (S.Lc - 1)) : Set PL :=
 have := S.kA; let x₁ := S.xs[j.val]'(by omega); let x₂ := S.xs[j.val + 1]'(by omega)
 let l₁ := S.gL j k.val; let l₂ := S.gL j (k.val + 1)
 {z : PL | x₁ < px z ∧ px z < x₂ ∧ l₁.1 * px z + l₁.2 < py z ∧ py z < l₂.1 * px z + l₂.2}
private noncomputable def vp.vL (S : vp) (j : Fin S.Ks) (k : Fin (S.Lc - 1)) : PL :=
 have := S.kA; let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
 let l₁ := S.gL j k.val; let l₂ := S.gL j (k.val + 1)
 pt xm ((l₁.1 * xm + l₁.2 + (l₂.1 * xm + l₂.2)) / 2)
private def vp.ac (S : vp) (j : Fin S.Ks) (k : Fin (S.Lc - 1)) : Prop := S.vL j k ∈ S.U
private noncomputable def vp.pA (S : vp) (j : Fin S.Ks) (i : ℕ) (right : Bool) : PL :=
 have := S.kA; let x := if right then S.xs[j.val + 1]'(by omega) else S.xs[j.val]'(by omega)
 pt x ((S.gL j i).1 * x + (S.gL j i).2)
private noncomputable def vp.vN (S : vp) : ℝ := by
 classical
 exact ∑ j : Fin S.Ks, ∑ i : Fin S.Lc,
  let c : Prop := if h : 0 < i.val ∧ i.val - 1 < S.Lc - 1
   then S.ac j ⟨i.val - 1, h.2⟩ else False
  let b : Prop := if h : i.val < S.Lc - 1 then S.ac j ⟨i.val, h⟩ else False
  (if b ∧ ¬ c then vf (S.pA j i.val false) (S.pA j i.val true)
   else if c ∧ ¬ b then vf (S.pA j i.val true) (S.pA j i.val false)
   else 0)
private noncomputable def vp.vO (S : vp) : ℝ := by
 classical
 exact ∑ j : Fin S.Ks, ∑ k : Fin (S.Lc - 1), if S.ac j k then
  vf (S.pA j k.val true) (S.pA j (k.val + 1) true) +
   vf (S.pA j (k.val + 1) false) (S.pA j k.val false)
  else 0
private noncomputable def vp.vQ (S : vp) : Set PL := openSegment ℝ S.C.vB S.C.vM
private noncomputable def vp.vR (S : vp) : Set PL := openSegment ℝ S.C.vM S.C.vT
private noncomputable def vp.vU (S : vp) : Set PL :=
 frontier S.P ∩ (interior S.Q ∩ {z | S.t₀ < Q0 z})
private noncomputable def vp.nS (S : vp) (j : Fin S.Ks) (i : Fin S.Lc) : Set PL :=
 openSegment ℝ (S.pA j i.val false) (S.pA j i.val true)
private def vp.oN (S : vp) (j : Fin S.Ks) (i : Fin S.Lc) : Prop :=
 (S.nS j i ⊆ S.vQ ∨ S.nS j i ⊆ S.vR) ∧ Disjoint (S.nS j i) (frontier S.P)
private def vp.iN0 (S : vp) (j : Fin S.Ks) (i : Fin S.Lc) : Prop := S.nS j i ⊆ S.vU
private structure vV (S : vp) : Prop where
 cont_ell : Continuous Q0
 U_open : IsOpen S.U
 Q_y0 : ∀ z ∈ S.Q, 0 ≤ py z
 Q_ray : ∀ z ∈ S.Q, py z * Z0 ≤ px z * Z1
 Q_box : ∀ z ∈ S.Q, 0 ≤ px z ∧ px z < 3 / 2 ∧ 0 ≤ py z ∧ py z < 1 / 2
 clU_sub : ∀ z ∈ closure S.U, z ∈ S.Q ∧ S.t₀ ≤ Q0 z ∧ z ∉ interior S.P
 cX : ∀ z ∈ closure S.U, (3 / 5 : ℝ) < px z ∧ (100 : ℝ) / 143 ≤ ‖z‖
 slab_len : ∀ j : Fin S.Ks, (S.sl j).length = S.Lc
 slab_mem : ∀ (j : Fin S.Ks) (l : ℝ × ℝ), l ∈ S.sl j ↔ l ∈ S.vu
 slab_ord : ∀ (j : Fin S.Ks) {k₁ k₂ : ℕ} (hk1 : k₁ < (S.sl j).length)
  (hk2 : k₂ < (S.sl j).length), k₁ < k₂ → (∀ x ∈ Ioo (S.xs[j.val]'(by have := S.kA; omega))
   (S.xs[j.val + 1]'(by have := S.kA; omega)),
   ((S.sl j)[k₁]).1 * x + ((S.sl j)[k₁]).2 < ((S.sl j)[k₂]).1 * x + ((S.sl j)[k₂]).2) ∧
   (∀ x ∈ Icc (S.xs[j.val]'(by have := S.kA; omega))
    (S.xs[j.val + 1]'(by have := S.kA; omega)),
    ((S.sl j)[k₁]).1 * x + ((S.sl j)[k₁]).2 ≤ ((S.sl j)[k₂]).1 * x + ((S.sl j)[k₂]).2)
 lG : 2 ≤ S.Lc
 getL_eq : ∀ (j : Fin S.Ks) (k : ℕ) (hk : k < S.Lc),
  S.gL j k = (S.sl j)[k]'(by rw [slab_len j]; exact hk)
 center_mem : ∀ j k, S.vL j k ∈ S.vK j k
 seg_line : ∀ (r : Fin (5 + S.m)) {z : PL}, z ∈ segment ℝ (S.vq r) (S.vr r) →
  (px (S.vq r) = px (S.vr r) ∧ px z = px (S.vq r)) ∨
   ∃ l ∈ S.vu, S.vs r = some l ∧ py z = l.1 * px z + l.2
 trap_no_seg : ∀ j k r, Disjoint (S.vK j k) (segment ℝ (S.vq r) (S.vr r))
 Q_fr_segs : ∀ z ∈ frontier S.Q,
  ∃ r : Fin (5 + S.m), r.val < 4 ∧ z ∈ segment ℝ (S.vq r) (S.vr r)
 P_fr_segs : ∀ z ∈ frontier S.P,
  ∃ r : Fin (5 + S.m), 5 ≤ r.val ∧ z ∈ segment ℝ (S.vq r) (S.vr r)
 slice_eq : S.Q ∩ {z | Q0 z = S.t₀} = Q6 S.t₀
 frU_sub : ∀ z ∈ frontier S.U, ∃ r : Fin (5 + S.m), z ∈ segment ℝ (S.vq r) (S.vr r)
 trap_dich : ∀ j k, (S.ac j k ∧ S.vK j k ⊆ S.U) ∨ (¬ S.ac j k ∧ Disjoint (S.vK j k) S.U)
 not_bot : ∀ j : Fin S.Ks, ¬ S.ac j ⟨0, by omega⟩
 not_top : ∀ j : Fin S.Ks, ¬ S.ac j ⟨S.Lc - 2, by omega⟩
 corn_cl : ∀ (j : Fin S.Ks) (k : Fin (S.Lc - 1)), S.ac j k →
  ∀ z ∈ segment ℝ (pt (S.xs[j.val]'(by have := S.kA; omega))
   ((S.gL j k.val).1 * S.xs[j.val]'(by have := S.kA; omega) + (S.gL j k.val).2))
   (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
    ((S.gL j k.val).1 * S.xs[j.val + 1]'(by
     have := S.kA; omega) + (S.gL j k.val).2)) ∪
   segment ℝ (pt (S.xs[j.val]'(by have := S.kA; omega))
    ((S.gL j (k.val + 1)).1 * S.xs[j.val]'(by
     have := S.kA; omega) + (S.gL j (k.val + 1)).2))
    (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
     ((S.gL j (k.val + 1)).1 * S.xs[j.val + 1]'(by
      have := S.kA; omega) + (S.gL j (k.val + 1)).2)) ∪
   segment ℝ (pt (S.xs[j.val]'(by have := S.kA; omega))
    ((S.gL j k.val).1 * S.xs[j.val]'(by have := S.kA; omega) + (S.gL j k.val).2))
    (pt (S.xs[j.val]'(by have := S.kA; omega))
     ((S.gL j (k.val + 1)).1 * S.xs[j.val]'(by
      have := S.kA; omega) + (S.gL j (k.val + 1)).2)) ∪
   segment ℝ (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
    ((S.gL j k.val).1 * S.xs[j.val + 1]'(by
     have := S.kA; omega) + (S.gL j k.val).2))
    (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
     ((S.gL j (k.val + 1)).1 * S.xs[j.val + 1]'(by
      have := S.kA; omega) + (S.gL j (k.val + 1)).2)),
   z ∈ closure S.U
 not_left : ∀ k, ¬ S.ac ⟨0, S.kP⟩ k
 not_right : ∀ k, ¬ S.ac ⟨S.Ks - 1, by have := S.kP; omega⟩ k
private lemma vp.vW (S : vp) (r : Fin (5 + S.m)) : px (S.vq r) ∈ S.vv := by
 classical rw [vp.vv]
 exact MA _ (MA _ (MB _ (Mi0 _ (My r))))
private lemma vp.vY (S : vp) (r : Fin (5 + S.m)) : px (S.vr r) ∈ S.vv := by
 classical rw [vp.vv]
 exact MA _ (MB _ (Mi0 _ (My r)))
private lemma vp.vZ (S : vp) (c : ∀ z ∈ S.Q, 0 ≤ py z) (b : ∀ z ∈ S.Q, py z * Z0 ≤ px z * Z1) :
 S.Q ∩ {z | Q0 z = S.t₀} = Q6 S.t₀ := by
 have g : 0 < S.t₀ := XL (by norm_num [ZQ]) S.ht₀_lo; have o := Z4; ext z; constructor
 · rintro ⟨hzQ, hzell⟩; let s := py z / (S.t₀ * Z1); have j : 0 ≤ s := Wa (c z hzQ) (Wc g o).le
   have i : py z = s * (S.t₀ * Z1) := (W8 _ (Wc g o).ne').symm
   have h : px z = (1 - s) * S.t₀ + s * (S.t₀ * Z0) := by
    change px z + QZ * py z = S.t₀ at hzell
    have h1 : 1 + Z0 ≠ 0 := by norm_num [Z0]
    have d : Z1 ^ 2 = (1 - Z0) * (1 + Z0) := by linear_combination Z2
    have p : QZ * (s * (S.t₀ * Z1)) = s * S.t₀ * (1 - Z0) := by
     rw [QZ, Xu, mul_div_assoc', show s * (S.t₀ * Z1) * Z1 = s * S.t₀ * Z1 ^ 2 by ring, d,
      show s * S.t₀ * ((1 - Z0) * (1 + Z0)) = s * S.t₀ * (1 - Z0) * (1 + Z0) by ring,
      mul_div_cancel_right₀ _ h1]
    rw [i, p] at hzell; linarith
   have l : s ≤ 1 := by
    have e := b z hzQ; rw [i, h] at e; nlinarith [Wc g o]
   exact Zw.mpr ⟨s, ⟨j, l⟩, za (by simp [qc, qa, h]) (by simp [qc, qa, i])⟩
 · intro hz; refine ⟨?_, Q8 hz⟩
   have q : 0 < S.C.x2 := XN (by norm_num [ZP]) S.C.xL
   have r : 0 < S.C.yT := XN (by norm_num [ZP]) S.C.yL
   have h0 : S.t₀ • qc ∈ S.Q := by
    refine (Zg S.C.vt).segment_subset (S.C.cW.vM2 0) (S.C.cW.vM2 1) (Zw.mpr ⟨S.t₀ / S.C.x2,
     ⟨Wa g.le q.le, (WW q).mpr (S.ht₀_hi.le.trans S.C.xL)⟩, ?_⟩)
    apply za <;> simp [qb, qc, W8 _ q.ne']
   have h1 : S.t₀ • qa ∈ S.Q := by
    refine (Zg S.C.vt).segment_subset (S.C.cW.vM2 0) (S.C.cW.vM2 3) (Zw.mpr ⟨S.t₀ / S.C.yT,
     ⟨Wa g.le r.le, (WW r).mpr (S.ht₀_hi.le.trans S.C.yL)⟩, ?_⟩)
    have hne := r.ne'
    apply za
    · change (1 - S.t₀ / S.C.yT) * 0 + S.t₀ / S.C.yT * (S.C.yT * Z0) = S.t₀ * Z0
      field_simp; ring
    · change (1 - S.t₀ / S.C.yT) * 0 + S.t₀ / S.C.yT * (S.C.yT * Z1) = S.t₀ * Z1
      field_simp; ring
   exact (Zg S.C.vt).segment_subset h0 h1 hz
private lemma vp.v0 (S : vp) (j : ∀ z ∈ S.Q, 0 ≤ py z) (b : ∀ z ∈ S.Q, py z * Z0 ≤ px z * Z1) :
 ∀ z ∈ S.Q, 0 ≤ px z ∧ px z < 3 / 2 ∧ 0 ≤ py z ∧ py z < 1 / 2 := by
 intro z hz; have ae := Z4; have g := Z3.2
 have aa : (99 / 100 : ℝ) < Z0 ∧ Z0 < 1 := by norm_num [Z0]
 have ao : 0 < S.C.x2 := XN (by norm_num [ZP]) S.C.xL
 have aq : 0 < S.C.yT := XN (by norm_num [ZP]) S.C.yL
 have hD : 0 < S.C.x2 * (S.C.yT * Z1) := by positivity
 let v := py z / (S.C.yT * Z1); let u := (px z - v * (S.C.yT * Z0)) / S.C.x2
 have av : py z = v * (S.C.yT * Z1) := by simp only [v]; exact (W8 _ (Wc aq ae).ne').symm
 have au : px z = u * S.C.x2 + v * (S.C.yT * Z0) := by
  simp only [u]; linarith [W8 (px z - v * (S.C.yT * Z0)) ao.ne']
 have ak : 0 ≤ v := Wa (j z hz) (Wc aq ae).le
 have af : 0 ≤ u := by
  have := b z hz; rw [au, av] at this
  have : 0 ≤ u * (S.C.x2 * Z1) := by linarith
  exact nonneg_of_mul_nonneg_left this (by positivity)
 let vm := py S.C.vM / (S.C.yT * Z1); let um := (px S.C.vM - vm * (S.C.yT * Z0)) / S.C.x2
 have ad : py S.C.vM = vm * (S.C.yT * Z1) := by simp only [vm]; exact (W8 _ (Wc aq ae).ne').symm
 have ab : px S.C.vM = um * S.C.x2 + vm * (S.C.yT * Z0) := by
  simp only [um]; linarith [W8 (px S.C.vM - vm * (S.C.yT * Z0)) ao.ne']
 have al : 0 < vm := Wd S.C.m8.2.2.1 (Wc aq ae)
 have ag : 0 < um := by
  have w := S.C.cW 3 2 (by intro h; cases h) (by intro h; cases h)
  change 0 < zy (qb - S.C.yT • qa) (S.C.vM - S.C.yT • qa) at w
  simp only [zy, qb, qa, zg, zh, zk, zl, Z, J, ab, ad] at w
  have : 0 < um * (S.C.x2 * (S.C.yT * Z1)) := by linarith
  exact pos_of_mul_pos_left this hD.le
 have h1 : (u - 1) * vm ≤ v * (um - 1) := by
  have h := hz 1; change 0 ≤ zy (S.C.vM - pt S.C.x2 0) (z - pt S.C.x2 0) at h
  simp only [zy, zg, zh, Z, J, au, av, ab, ad] at h
  have : 0 ≤ (v * (um - 1) - (u - 1) * vm) * (S.C.x2 * (S.C.yT * Z1)) := by linarith
  linarith [nonneg_of_mul_nonneg_left this hD]
 have h2 : (v - 1) * um ≤ u * (vm - 1) := by
  have h := hz 2; change 0 ≤ zy (S.C.yT • qa - S.C.vM) (z - S.C.vM) at h
  simp only [zy, qa, zg, zh, zk, zl, Z, J, au, av, ab, ad] at h
  have : 0 ≤ (u * (vm - 1) - (v - 1) * um) * (S.C.x2 * (S.C.yT * Z1)) := by linarith
  linarith [nonneg_of_mul_nonneg_left this hD]
 have hU0 : 1 < um + vm := by
  have h := S.C.cW 1 3 (by intro h; cases h) (by intro h; cases h)
  change 0 < zy (S.C.vM - pt S.C.x2 0) (S.C.yT • qa - pt S.C.x2 0) at h
  simp only [zy, qa, zg, zh, zk, zl, Z, J, ab, ad] at h
  have : 0 < (um + vm - 1) * (S.C.x2 * (S.C.yT * Z1)) := by linarith
  linarith [pos_of_mul_pos_left this hD.le]
 have d : 0 ≤ px z := by
  rw [au]; exact add_nonneg (W9 af ao.le) (W9 ak (Wc aq (by
   linarith)).le)
 have c : px z < 3 / 2 := by
  by_cases hv : v ≤ vm
  · have hle : vm * px z ≤ (vm - v) * S.C.x2 + v * px S.C.vM := by
     rw [au, ab]
     have : (vm - v) * S.C.x2 + v * (um * S.C.x2 + vm * (S.C.yT * Z0)) -
      vm * (u * S.C.x2 + v * (S.C.yT * Z0)) =
      (v * (um - 1) - (u - 1) * vm) * S.C.x2 := by ring
     nlinarith only [this, h1, ao]
    have p : (vm - v) * S.C.x2 ≤ (vm - v) * (3 / 2) := WQ S.C.xU.le (Wb.mpr hv)
    have r : v * px S.C.vM ≤ v * (3 / 2) := WQ S.C.m8.2.1.le ak
    by_cases an : v = 0
    · have : u ≤ 1 := by rw [an] at h1; nlinarith only [h1, al]
      rw [au, an]; nlinarith only [this, af, ao, S.C.xU]
    · have am : 0 < v := UD ak (Ne.symm an)
      have : v * px S.C.vM < v * (3 / 2) := mul_lt_mul_of_pos_left S.C.m8.2.1 am
      nlinarith only [hle, p, this, al]
  · have hu : u ≤ um := by
     by_contra hug
     have o : (u - um) * vm ≤ (v - vm) * (um - 1) := by linarith
     have q : (v - vm) * um ≤ (u - um) * (vm - 1) := by linarith
     have : 0 < (u - um) * (v - vm) := Wc (by linarith) (by linarith); nlinarith
    have hle : um * px z ≤ (um - u) * (S.C.yT * Z0) + u * px S.C.vM := by
     rw [au, ab]
     have : (um - u) * (S.C.yT * Z0) + u * (um * S.C.x2 + vm * (S.C.yT * Z0)) -
      um * (u * S.C.x2 + v * (S.C.yT * Z0)) =
      (u * (vm - 1) - (v - 1) * um) * (S.C.yT * Z0) := by ring
     have ar : 0 < S.C.yT * Z0 := Wc aq (by linarith only [aa.1]); nlinarith only [this, h2, ar]
    have i : S.C.yT * Z0 < 3 / 2 := by nlinarith only [S.C.yU, aq, aa.1, aa.2]
    have p : (um - u) * (S.C.yT * Z0) ≤ (um - u) * (3 / 2) := WQ i.le (Wb.mpr hu)
    by_cases aj : u = 0
    · have : v ≤ 1 := by rw [aj] at h2; nlinarith only [h2, ag]
      rw [au, aj, XA, XE]
      have l : v * (S.C.yT * Z0) ≤ 1 * (S.C.yT * Z0) := WR this (Wc aq (by linarith)).le; linarith
    · have ah : 0 < u := UD af (Ne.symm aj)
      have : u * px S.C.vM < u * (3 / 2) := mul_lt_mul_of_pos_left S.C.m8.2.1 ah
      nlinarith only [hle, p, this, ag]
 have e : py z < 1 / 2 := by nlinarith [b z hz]
 exact ⟨d, c, j z hz, e⟩
private lemma vp.v1 (S : vp) (b : ∀ j : Fin S.Ks, (S.sl j).length = S.Lc)
 (c : ∀ (j : Fin S.Ks) {k₁ k₂ : ℕ} (hk1 : k₁ < (S.sl j).length)
  (hk2 : k₂ < (S.sl j).length), k₁ < k₂ → (∀ x ∈ Ioo (S.xs[j.val]'(by have := S.kA; omega))
   (S.xs[j.val + 1]'(by have := S.kA; omega)),
   ((S.sl j)[k₁]).1 * x + ((S.sl j)[k₁]).2 < ((S.sl j)[k₂]).1 * x + ((S.sl j)[k₂]).2) ∧
   (∀ x ∈ Icc (S.xs[j.val]'(by have := S.kA; omega))
    (S.xs[j.val + 1]'(by have := S.kA; omega)),
    ((S.sl j)[k₁]).1 * x + ((S.sl j)[k₁]).2 ≤ ((S.sl j)[k₂]).1 * x + ((S.sl j)[k₂]).2))
 (d : ∀ (j : Fin S.Ks) (k : ℕ) (hk : k < S.Lc), S.gL j k = (S.sl j)[k]'(by rw [b j]; exact hk))
 {j : Fin S.Ks} {k : Fin (S.Lc - 1)} (g : S.vL j k ∈ S.vK j k) (hS0 : S.vK j k ⊆ S.U) :
 ∀ z ∈ segment ℝ (pt (S.xs[j.val]'(by have := S.kA; omega))
  ((S.gL j k.val).1 * S.xs[j.val]'(by have := S.kA; omega) + (S.gL j k.val).2))
  (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
   ((S.gL j k.val).1 * S.xs[j.val + 1]'(by
    have := S.kA; omega) + (S.gL j k.val).2)) ∪
  segment ℝ (pt (S.xs[j.val]'(by have := S.kA; omega))
   ((S.gL j (k.val + 1)).1 * S.xs[j.val]'(by
    have := S.kA; omega) + (S.gL j (k.val + 1)).2))
   (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
    ((S.gL j (k.val + 1)).1 * S.xs[j.val + 1]'(by
     have := S.kA; omega) + (S.gL j (k.val + 1)).2)) ∪
  segment ℝ (pt (S.xs[j.val]'(by have := S.kA; omega))
   ((S.gL j k.val).1 * S.xs[j.val]'(by have := S.kA; omega) + (S.gL j k.val).2))
   (pt (S.xs[j.val]'(by have := S.kA; omega))
    ((S.gL j (k.val + 1)).1 * S.xs[j.val]'(by
     have := S.kA; omega) + (S.gL j (k.val + 1)).2)) ∪
  segment ℝ (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
   ((S.gL j k.val).1 * S.xs[j.val + 1]'(by
    have := S.kA; omega) + (S.gL j k.val).2))
   (pt (S.xs[j.val + 1]'(by have := S.kA; omega))
    ((S.gL j (k.val + 1)).1 * S.xs[j.val + 1]'(by
     have := S.kA; omega) + (S.gL j (k.val + 1)).2)),
  z ∈ closure S.U := by
 have i := S.kA; intro z hz; have hS0 := hS0
 have e := (c j (by rw [b]; omega) (by rw [b]; omega)
  (show k.val < k.val + 1 by omega)).2
 have q : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
  M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
 have l : S.xs[j.val]'(by omega) ≤ px z ∧ px z ≤ S.xs[j.val + 1]'(by omega) ∧
  (S.gL j k.val).1 * px z + (S.gL j k.val).2 ≤ py z ∧
  py z ≤ (S.gL j (k.val + 1)).1 * px z + (S.gL j (k.val + 1)).2 := by
  have h1 : ∀ x ∈ Icc (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)),
   (S.gL j k.val).1 * x + (S.gL j k.val).2 ≤
    (S.gL j (k.val + 1)).1 * x + (S.gL j (k.val + 1)).2 := fun x hx => by
   simpa [d j k.val (by omega), d j (k.val + 1) (by omega)] using e x hx
  rcases hz with ((h | h) | h) | h <;>
   rcases Zw.mp h with ⟨s, ⟨o, p⟩, rfl⟩ <;>
   simp only [ze, zf, zk, zl, Z, J]
  · have hx : (1 - s) * S.xs[j.val] + s * S.xs[j.val + 1] ∈ Icc S.xs[j.val] S.xs[j.val + 1] :=
     ⟨by nlinarith, by nlinarith⟩
    exact ⟨hx.1, hx.2, by linarith, by linarith [h1 _ hx]⟩
  · have hx : (1 - s) * S.xs[j.val] + s * S.xs[j.val + 1] ∈ Icc S.xs[j.val] S.xs[j.val + 1] :=
     ⟨by nlinarith, by nlinarith⟩
    exact ⟨hx.1, hx.2, by linarith [h1 _ hx], by linarith⟩
  · have hx : S.xs[j.val] ∈ Icc S.xs[j.val] S.xs[j.val + 1] := ⟨le_rfl, q.le⟩
    have hle := h1 _ hx
    have r : (1 - s) * S.xs[j.val] + s * S.xs[j.val] = S.xs[j.val] := by ring
    rw [r]; exact ⟨le_rfl, q.le, by nlinarith, by nlinarith⟩
  · have hx : S.xs[j.val + 1] ∈ Icc S.xs[j.val] S.xs[j.val + 1] := ⟨q.le, le_rfl⟩
    have hle := h1 _ hx
    have r : (1 - s) * S.xs[j.val + 1] + s * S.xs[j.val + 1] = S.xs[j.val + 1] := by ring
    rw [r]; exact ⟨q.le, le_rfl, by nlinarith, by nlinarith⟩
 rw [Ws]; intro ε hε; let t := min (1 / 2) (ε / (2 * (dist z (S.vL j k) + 1)))
 have ht0 : 0 < t := lt_min (by norm_num) (Wd hε (by positivity))
 have ht1 : t < 1 := Ma (min_le_left _ _) (by norm_num)
 refine ⟨(1 - t) • z + t • S.vL j k, ?_, ?_⟩
 · apply hS0
   simp only [vp.vK, Set.mem_ofPred_eq, ze, zf, zk, zl] at g ⊢
   exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
 · rw [W1]
   have : z - ((1 - t) • z + t • S.vL j k) = t • (z - S.vL j k) := by rw [Xn, Xp, Xm]; abel
   rw [this, X5, Mb ht0.le, ← W1]
   have hle : t ≤ ε / (2 * (dist z (S.vL j k) + 1)) := min_le_right _ _
   have hm := mul_le_mul hle (show dist z (S.vL j k) ≤ dist z (S.vL j k) + 1 by linarith)
    XQ (by positivity)
   have heq : ε / (2 * (dist z (S.vL j k) + 1)) * (dist z (S.vL j k) + 1) = ε / 2 := by
    have hne : dist z (S.vL j k) + 1 ≠ 0 := by positivity
    field_simp
   linarith
private lemma vp.v2 (S : vp) : vV S := by
 classical
 have aR := S.xN; have aC := S.kA; have aD := S.kP; have v : Continuous Q0 := zm.add (W2.mul zn)
 have aq : IsOpen S.U := Wg.inter ((isOpen_lt W2 v).inter S.pC.isOpen_compl)
 have aA : ∀ z ∈ S.Q, 0 ≤ py z := by
  intro z hz; have h0 := hz 0; change 0 ≤ zy (pt S.C.x2 0 - qb) (z - qb) at h0
  simp only [zy, qb, zg, zh, Z, J, XF, XA] at h0
  have bj : 0 < S.C.x2 := XN (by norm_num [ZP]) S.C.xL; nlinarith
 have aw : ∀ z ∈ S.Q, py z * Z0 ≤ px z * Z1 := by
  intro z hz; have h3 := hz 3; change 0 ≤ zy (qb - S.C.yT • qa) (z - S.C.yT • qa) at h3
  simp only [zy, qb, qa, zg, zh, zk, zl, Z, J, zero_sub] at h3
  have bm : 0 < S.C.yT := XN (by norm_num [ZP]) S.C.yL; nlinarith
 have av := S.v0 aA aw
 have aj : ∀ z ∈ closure S.U, z ∈ S.Q ∧ S.t₀ ≤ Q0 z ∧ z ∉ interior S.P := by
  intro z hz; have hzQ : z ∈ S.Q := Cm0 (fun w hw => Mg hw.1) (Zh S.C.vt) hz
  have hzell : S.t₀ ≤ Q0 z := Cm0 (fun w hw => hw.2.1.le) (isClosed_le W2 v) hz
  have hzP : z ∉ interior S.P := fun bp => by
   rcases Ws.mp hz _
    (Wt (Wr.mp Wg z bp)).1 with ⟨w, bh, bi⟩
   rw [XP] at bi; exact bh.2.2 (Mg ((Wt (Wr.mp Wg z bp)).2 bi))
  exact ⟨hzQ, hzell, hzP⟩
 have ar : ∀ z ∈ closure S.U, (3 / 5 : ℝ) < px z ∧ (100 : ℝ) / 143 ≤ ‖z‖ := by
  intro z hz; have ⟨hzQ, hzell, _⟩ := aj z hz; have ⟨_, _, hy0, hyub⟩ := av z hzQ; have bg := Q2
  have aX : (7 / 10 : ℝ) < S.t₀ := by simpa [ZQ] using S.ht₀_lo
  have bf : (3 / 5 : ℝ) < px z := by simp only [Q0] at hzell; nlinarith
  exact ⟨bf, vd S.ht₀_lo.le hzell⟩
 have ad : ∀ j : Fin S.Ks, (S.sl j).length = S.Lc := fun j => (S.vJ j).1
 have ae : ∀ (j : Fin S.Ks) (l : ℝ × ℝ), l ∈ S.sl j ↔ l ∈ S.vu := fun j => (S.vJ j).2.1
 have af : ∀ (j : Fin S.Ks) {k₁ k₂ : ℕ} (hk1 : k₁ < (S.sl j).length)
  (hk2 : k₂ < (S.sl j).length), k₁ < k₂ →
   (∀ x ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)),
    ((S.sl j)[k₁]).1 * x + ((S.sl j)[k₁]).2 < ((S.sl j)[k₂]).1 * x + ((S.sl j)[k₂]).2) ∧
   (∀ x ∈ Icc (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)),
    ((S.sl j)[k₁]).1 * x + ((S.sl j)[k₁]).2 ≤ ((S.sl j)[k₂]).1 * x + ((S.sl j)[k₂]).2) := by
  intro j k₁ k₂ hk1 hk2 hlt; let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
  have aG : (S.sl j).Pairwise (vH xm) := (S.vJ j).2.2.1
  have hnd : (S.sl j).Nodup := (S.vJ j).2.2.2
  have aW : vH xm (S.sl j)[k₁] (S.sl j)[k₂] := M0.mp aG k₁ k₂ hk1 hk2 hlt
  have hne : (S.sl j)[k₁] ≠ (S.sl j)[k₂] := fun h =>
   (by omega : k₁ ≠ k₂) ((List.Nodup.getElem_inj_iff hnd).mp h)
  have bb := (ae j _).mp (UY hk1); have bc := (ae j _).mp (UY hk2)
  rcases S.vG j.val (by omega) _ _ bb bc hne with ⟨hm, h⟩ | ⟨hm, _⟩
  · exact h
  · exfalso
    have be : ((S.sl j)[k₂]).1 * xm + ((S.sl j)[k₂]).2 <
     ((S.sl j)[k₁]).1 * xm + ((S.sl j)[k₁]).2 := hm
    rcases aW with hr | ⟨hr, _⟩ <;> linarith
 have ah : 2 ≤ S.Lc := by
  have h1 : ((0 : ℝ), (-1 : ℝ)) ∈ S.vu := by simp [vp.vu]
  have h2 : ((0 : ℝ), (1 : ℝ)) ∈ S.vu := by simp [vp.vu]
  have hS0 : ({(0, -1), (0, 1)} : Finset (ℝ × ℝ)) ⊆ S.vu := by
   intro x hx; simp only [Xh, Xg] at hx
   rcases hx with rfl | rfl <;> assumption
  have hc : ({((0 : ℝ), (-1 : ℝ)), (0, 1)} : Finset (ℝ × ℝ)).card = 2 :=
   Finset.card_pair (by intro h; have := XR Prod.snd h; norm_num at this)
  exact hc ▸ card_le_card hS0
 have am : ∀ (j : Fin S.Ks) (k : ℕ) (hk : k < S.Lc),
  S.gL j k = (S.sl j)[k]'(by rw [ad]; exact hk) :=
  fun j k hk => Zs (S.sl j) (0, 0) (by rw [ad]; exact hk)
 have d : ∀ j k, S.vL j k ∈ S.vK j k := by
  intro j k
  have bk : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
   M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
  let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
  have bl : xm ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by simp [xm]; linarith, by simp [xm]; linarith⟩
  have aT := (af j (by rw [ad]; omega)
   (by rw [ad]; omega) (show k.val < k.val + 1 by omega)).1 xm bl
  have hk1 : k.val < (S.sl j).length := by rw [ad]; omega
  have hk2 : k.val + 1 < (S.sl j).length := by rw [ad]; omega
  have aF : (S.gL j k.val).1 * xm + (S.gL j k.val).2 <
   (S.gL j (k.val + 1)).1 * xm + (S.gL j (k.val + 1)).2 := by
   rw [am j k.val (by omega), am j (k.val + 1) (by omega)]
   exact (af j hk1 hk2 (by omega)).1 xm bl
  have a6 : px (S.vL j k) = xm := rfl
  have a7 : py (S.vL j k) = ((S.gL j k.val).1 * xm + (S.gL j k.val).2 +
   ((S.gL j (k.val + 1)).1 * xm + (S.gL j (k.val + 1)).2)) / 2 := rfl
  exact ⟨a6 ▸ bl.1, a6 ▸ bl.2, by rw [a6, a7]; linarith, by rw [a6, a7]; linarith⟩
 have ab : ∀ (r : Fin (5 + S.m)) {z : PL}, z ∈ segment ℝ (S.vq r) (S.vr r) →
  px (S.vq r) = px (S.vr r) ∧ px z = px (S.vq r) ∨
   ∃ l ∈ S.vu, S.vs r = some l ∧ py z = l.1 * px z + l.2 := by
  intro r z hz
  by_cases hv : px (S.vq r) = px (S.vr r)
  · left; refine ⟨hv, ?_⟩
    rcases Zw.mp hz with ⟨s, _, rfl⟩
    simp only [ze, zk, ← hv]; ring
  · right; let a := (py (S.vr r) - py (S.vq r)) / (px (S.vr r) - px (S.vq r))
    let l : ℝ × ℝ := (a, py (S.vq r) - a * px (S.vq r))
    have bd : S.vs r = some l := by simp [vp.vs, hv, a, l]
    have aS : l ∈ S.vu := MB _ (mem_biUnion.mpr ⟨r, My r, by simp [bd]⟩)
    refine ⟨l, aS, bd, ?_⟩
    rcases Zw.mp hz with ⟨s, _, rfl⟩
    have aP : px (S.vr r) - px (S.vq r) ≠ 0 := WL.mpr (Ne.symm hv)
    simp only [l, a, ze, zf, zk, zl]; field_simp; ring
 have c : ∀ j k r, Disjoint (S.vK j k) (segment ℝ (S.vq r) (S.vr r)) := by
  intro j k r; rw [M3]; intro z hz bq
  have aI : px z ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) := ⟨hz.1, hz.2.1⟩
  have aJ := ((S.vA (S.xs[j.val]'(by omega))).mp (UY (by omega))).2
  have az := ((S.vA (S.xs[j.val + 1]'(by omega))).mp (UY (by omega))).2
  rcases ab r bq with ⟨_, br⟩ | ⟨l, hl, _, bs⟩
  · have aV : px z ∈ S.vv := by
     rw [br]; exact MA _ (MA _ (MB _ (Mi0 _ (My r))))
    have aS : px z ∈ S.xs := (S.vA _).mpr ⟨aV, by linarith [aI.1], by linarith [aI.2]⟩
    rcases M1.mp aS with ⟨idx, aQ, heq⟩
    by_cases hle : idx ≤ j.val
    · rcases W3 hle with rfl | hlt
      · linarith [aI.1]
      · have := M0.mp S.vz idx j.val aQ (by omega) hlt; linarith [aI.1]
    · have hge : j.val + 1 ≤ idx := by omega
      rcases W3 hge with rfl | hlt
      · linarith [aI.2]
      · have := M0.mp S.vz (j.val + 1) idx (by omega) aQ hlt; linarith [aI.2]
  · rcases M1.mp ((ae j l).mpr hl) with ⟨idx, aQ, rfl⟩
    have h1 := hz.2.2.1; have h2 := hz.2.2.2; rw [am j k.val (by omega)] at h1
    rw [am j (k.val + 1) (by omega)] at h2
    by_cases hle : idx ≤ k.val
    · rcases W3 hle with rfl | hlt
      · linarith
      · have := (af j aQ (by rw [ad]; omega) hlt).1 (px z) aI; linarith
    · have hge : k.val + 1 ≤ idx := by omega
      rcases W3 hge with rfl | hlt
      · linarith
      · have := (af j (by rw [ad]; omega) aQ hlt).1 (px z) aI; linarith
 have g : ∀ z ∈ frontier S.Q, ∃ r : Fin (5 + S.m),
  r.val < 4 ∧ z ∈ segment ℝ (S.vq r) (S.vr r) := by
  intro z hz; have a8 : frontier S.Q = ⋃ i, segment ℝ (S.C.vt i) (S.C.vt (z5 i)) := S.C.cW.fE
  rw [a8] at hz
  rcases M2.mp hz with ⟨i, hi⟩
  fin_cases i
  · exact ⟨⟨0, by omega⟩, show (0 : ℕ) < 4 by omega, hi⟩
  · exact ⟨⟨1, by omega⟩, show (1 : ℕ) < 4 by omega, hi⟩
  · exact ⟨⟨2, by omega⟩, show (2 : ℕ) < 4 by omega, hi⟩
  · exact ⟨⟨3, by omega⟩, show (3 : ℕ) < 4 by omega, hi⟩
 have e : ∀ z ∈ frontier S.P, ∃ r : Fin (5 + S.m),
  5 ≤ r.val ∧ z ∈ segment ℝ (S.vq r) (S.vr r) := by
  intro z hz; rw [S.pF0] at hz
  rcases M2.mp hz with ⟨i, hi⟩
  have a9 : 5 + i.val < (5 + S.m) := by have := i.isLt; omega
  have ba : (⟨5 + i.val - 5, by have := i.isLt; omega⟩ : Fin S.m) = i :=
   Fin.ext (by dsimp; omega)
  refine ⟨⟨5 + i.val, a9⟩, Nat.le_add_right 5 i.val, ?_⟩
  have hu : S.vq ⟨5 + i.val, a9⟩ = S.pS i := by
   simp only [vp.vq, show 5 + i.val ≠ 0 by omega, show 5 + i.val ≠ 1 by omega,
    show 5 + i.val ≠ 2 by omega, show 5 + i.val ≠ 3 by omega, show ¬ (5 + i.val < 5) by omega,
     ↓reduceIte, ↓reduceDIte, ba]
  have hv : S.vr ⟨5 + i.val, a9⟩ = S.qS i := by
   simp only [vp.vr, show 5 + i.val ≠ 0 by omega, show 5 + i.val ≠ 1 by omega,
    show 5 + i.val ≠ 2 by omega, show 5 + i.val ≠ 3 by omega, show ¬ (5 + i.val < 5) by omega,
     ↓reduceIte, ↓reduceDIte, ba]
  rwa [hu, hv]
 have ag : S.Q ∩ {z | Q0 z = S.t₀} = Q6 S.t₀ := S.vZ aA aw
 have al : ∀ z ∈ frontier S.U, ∃ r : Fin (5 + S.m), z ∈ segment ℝ (S.vq r) (S.vr r) := by
  intro z ⟨aZ, hznU⟩; have ⟨hzQ, hzell, _⟩ := aj z aZ
  by_cases a0 : z ∈ interior S.Q
  · rcases W3 hzell with hzeq | a1
    · refine ⟨⟨4, by omega⟩, ?_⟩
      have : z ∈ Q6 S.t₀ := ag ▸ ⟨hzQ, hzeq.symm⟩; simpa [vp.vq, vp.vr, Q6] using this
    · have hzP : z ∈ S.P := by
       by_contra h; exact hznU (mem_interior_iff_mem_nhds.mpr (aq.mem_nhds ⟨a0, a1, h⟩))
      have hzfP : z ∈ frontier S.P := ⟨Mi hzP, (aj z aZ).2.2⟩
      rcases e z hzfP with ⟨r, _, hr⟩
      exact ⟨r, hr⟩
  · rcases g z ⟨Mi hzQ, a0⟩ with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
 have p : ∀ j k, IsPreconnected (S.vK j k) := fun j k => by
  refine (?_ : Convex ℝ (S.vK j k)).isPreconnected
  intro u hu w hw a b ha hb a3
  rcases W3 ha with rfl | a2
  · simp only [XE] at a3; subst a3; simpa using hw
  · rcases W3 hb with rfl | a4
    · simp only [XD] at a3; subst a3; simpa using hu
    · dsimp only [vp.vK] at hu hw ⊢; simp only [Set.mem_ofPred_eq, ze, zf, zk, zl] at hu hw ⊢
      have aK : a * S.xs[j.val] + b * S.xs[j.val] = S.xs[j.val] := by rw [← add_mul, a3, XC]
      have aL : a * S.xs[j.val + 1] + b * S.xs[j.val + 1] = S.xs[j.val + 1] := by
       rw [← add_mul, a3, XC]
      refine ⟨by nlinarith [hu.1, hw.1], by nlinarith [hu.2.1, hw.2.1], ?_, ?_⟩
      · have : (S.gL j k.val).1 * (a * px u + b * px w) + (S.gL j k.val).2 =
         a * ((S.gL j k.val).1 * px u + (S.gL j k.val).2) +
          b * ((S.gL j k.val).1 * px w + (S.gL j k.val).2) := by
         linear_combination (S.gL j k.val).2 * a3.symm
        nlinarith [hu.2.2.1, hw.2.2.1]
      · have : (S.gL j (k.val + 1)).1 * (a * px u + b * px w) + (S.gL j (k.val + 1)).2 =
         a * ((S.gL j (k.val + 1)).1 * px u + (S.gL j (k.val + 1)).2) +
          b * ((S.gL j (k.val + 1)).1 * px w + (S.gL j (k.val + 1)).2) := by
         linear_combination (S.gL j (k.val + 1)).2 * a3.symm
        nlinarith [hu.2.2.2, hw.2.2.2]
 have q : ∀ j k, (S.ac j k → S.vK j k ⊆ S.U) ∧ (¬ S.ac j k → Disjoint (S.vK j k) S.U) := by
  intro j k
  have ay : Disjoint (S.vK j k) (frontier S.U) := M3.mpr fun z hz bo => by
   rcases al z bo with ⟨r, hr⟩
   exact M3.mp (c j k r) hz hr
  have aO : S.vK j k ⊆ S.U ∪ (closure S.U)ᶜ := fun z hz => by
   by_cases bn : z ∈ S.U
   · exact Or.inl bn
   · right; intro aZ
     exact M3.mp ay hz ⟨aZ, fun hi => bn (Mg hi)⟩
  have aB := isPreconnected_iff_subset_of_disjoint.mp (p j k) S.U (closure S.U)ᶜ
   aq isClosed_closure.isOpen_compl aO
   (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, bn, hnc⟩ => hnc (Mi bn))
  refine ⟨fun ha => aB.resolve_right fun h => h (d j k) (Mi ha),
   fun hna => M3.mpr fun z hz bn =>
    hna ((aB.resolve_right fun h => h hz (Mi bn)) (d j k))⟩
 have ax : ∀ j k, S.ac j k →
  let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
  (0 : ℝ) ≤ (S.gL j k.val).1 * xm + (S.gL j k.val).2 ∧
   (S.gL j (k.val + 1)).1 * xm + (S.gL j (k.val + 1)).2 ≤ 1 / 2 := by
  intro j k ha; have hS0 := (q j k).1 ha
  let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
  have bk : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
   M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
  have bl : xm ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by simp [xm]; linarith, by simp [xm]; linarith⟩
  set y1 := (S.gL j k.val).1 * xm + (S.gL j k.val).2
  set y2 := (S.gL j (k.val + 1)).1 * xm + (S.gL j (k.val + 1)).2
  have aY : y1 < y2 := by
   simpa [y1, y2, am j k.val (by omega), am j (k.val + 1) (by omega)] using
    (af j (by rw [ad]; omega) (by rw [ad]; omega)
     (show k.val < k.val + 1 by omega)).1 xm bl
  have aM : pt xm y1 ∈ closure S.U := by
   rw [Ws]; intro ε hε; let δ := min ((y2 - y1) / 2) (ε / 2)
   have hδ : 0 < δ := lt_min (Hp0 (Wf.mpr aY)) (Hp0 hε)
   refine ⟨pt xm (y1 + δ), hS0 ⟨bl.1, bl.2, by dsimp [y1]; linarith,
    by have : δ ≤ (y2 - y1) / 2 := min_le_left _ _; dsimp [y1, y2] at this ⊢; linarith⟩, ?_⟩
   have hd : dist (pt xm y1) (pt xm (y1 + δ)) = δ := by refine (UB XQ hδ.le).mp ?_; rw [zr]; simp
   rw [hd]; exact Ma (min_le_right _ _) (half_lt_self hε)
  have aN : pt xm y2 ∈ closure S.U := by
   rw [Ws]; intro ε hε; let δ := min ((y2 - y1) / 2) (ε / 2)
   have hδ : 0 < δ := lt_min (Hp0 (Wf.mpr aY)) (Hp0 hε)
   refine ⟨pt xm (y2 - δ), hS0 ⟨bl.1, bl.2,
    by have : δ ≤ (y2 - y1) / 2 := min_le_left _ _; dsimp [y1, y2] at this ⊢; linarith,
    by dsimp [y2]; linarith⟩, ?_⟩
   have hd : dist (pt xm y2) (pt xm (y2 - δ)) = δ := by refine (UB XQ hδ.le).mp ?_; rw [zr]; simp
   rw [hd]; exact Ma (min_le_right _ _) (half_lt_self hε)
  exact ⟨(av _ (aj _ aM).1).2.2.1, (av _ (aj _ aN).1).2.2.2.le⟩
 have an : ∀ j : Fin S.Ks, ¬ S.ac j ⟨0, by omega⟩ := by
  intro j ha
  rcases M1.mp ((ae j (0, -1)).mpr (by simp [vp.vu])) with
   ⟨idx, aQ, heq⟩
  have bk : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
   M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
  let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
  have bl : xm ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by simp [xm]; linarith, by simp [xm]; linarith⟩
  have hy0 : 0 ≤ (S.gL j 0).1 * xm + (S.gL j 0).2 := (ax j ⟨0, by omega⟩ ha).1
  rw [am j 0 (by omega)] at hy0
  rcases Nat.eq_zero_or_pos idx with rfl | aU
  · rw [heq] at hy0; norm_num at hy0
  · have := (af j (by rw [ad]; omega) aQ aU).1 xm bl; rw [heq] at this; linarith
 have ao : ∀ j : Fin S.Ks, ¬ S.ac j ⟨S.Lc - 2, by omega⟩ := by
  intro j ha
  rcases M1.mp ((ae j (0, 1)).mpr (by simp [vp.vu])) with
   ⟨idx, aQ, heq⟩
  have bk : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
   M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
  let xm := (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2
  have bl : xm ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by simp [xm]; linarith, by simp [xm]; linarith⟩
  have hy1 : (S.gL j (S.Lc - 2 + 1)).1 * xm + (S.gL j (S.Lc - 2 + 1)).2 ≤ 1 / 2 :=
   (ax j ⟨S.Lc - 2, by omega⟩ ha).2
  have aH : S.Lc - 2 + 1 = S.Lc - 1 := by omega
  rw [aH, am j (S.Lc - 1) (by omega)] at hy1
  have au : idx < S.Lc := by rw [← ad j]; exact aQ
  by_cases he : idx = S.Lc - 1
  · subst he; rw [heq] at hy1; norm_num at hy1
  · have := (af j aQ (by rw [ad]; omega) (show idx <
     S.Lc - 1 by omega)).1 xm bl
    rw [heq] at this; linarith
 have ak : ∀ (j : Fin S.Ks) (k : Fin (S.Lc - 1)), S.ac j k → _ := fun j k ha =>
  S.v1 ad af am (d j k) ((q j k).1 ha)
 have aa : ∀ k, ¬ S.ac ⟨0, by omega⟩ k := by
  intro k ha
  let z := pt (S.xs[0]'(by omega))
   ((S.gL ⟨0, by omega⟩ k.val).1 * S.xs[0]'(by omega) + (S.gL ⟨0, by omega⟩ k.val).2)
  have a5 := ak ⟨0, by omega⟩ k ha z (Or.inl (Or.inl (Or.inl (Mk _ _)))); have bf := (ar z a5).1
  simp only [z, Z, S.vE] at bf; norm_num at bf
 have o : ∀ k, ¬ S.ac ⟨S.Ks - 1, by omega⟩ k := by
  intro k ha
  have aE : S.Ks - 1 + 1 = S.xs.length - 1 := by omega
  let z := pt (S.xs[S.Ks - 1 + 1]'(by omega))
   ((S.gL ⟨S.Ks - 1, by omega⟩ k.val).1 * S.xs[S.Ks - 1 + 1]'(by omega) +
    (S.gL ⟨S.Ks - 1, by omega⟩ k.val).2)
  have a5 := ak ⟨S.Ks - 1, by omega⟩ k ha z (Or.inl (Or.inl (Or.inl (Ml _ _))))
  have bf := (av z (aj z a5).1).2.1; simp only [z, Z, aE, S.vF] at bf; norm_num at bf
 exact ⟨v, aq, aA, aw, av, aj, ar, ad, ae, af, ah, am, d, ab, c, g, e, ag, al,
  (fun j k => (Classical.em (S.ac j k)).imp
   (fun h => ⟨h, (q j k).1 h⟩) (fun h => ⟨h, (q j k).2 h⟩)), an, ao, ak, aa, o⟩
private lemma vp.v3 (S : vp) (hp : vV S) : (∀ (j : Fin S.Ks) (i : Fin S.Lc) (r : Fin (5 + S.m)),
 S.nS j i ⊆ segment ℝ (S.vq r) (S.vr r) ∨ Disjoint (S.nS j i) (segment ℝ (S.vq r) (S.vr r))) ∧
 (∀ (j : Fin S.Ks) (i : Fin S.Lc) (r : Fin (5 + S.m)), S.nS j i ⊆ segment ℝ (S.vq r) (S.vr r) →
  S.nS j i ⊆ openSegment ℝ (S.vq r) (S.vr r)) := by
 classical
 have ae := S.xN; have q := S.kA; have u := S.kP; have ab := hp.lG
 have c : ∀ (j : Fin S.Ks) (i : Fin S.Lc) (r : Fin (5 + S.m)),
  S.nS j i ⊆ segment ℝ (S.vq r) (S.vr r) ∨
   Disjoint (S.nS j i) (segment ℝ (S.vq r) (S.vr r)) := by
  intro j i r
  have aw : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
   M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
  have aa := ((S.vA (S.xs[j.val]'(by omega))).mp (UY (by omega))).2
  have p := ((S.vA (S.xs[j.val + 1]'(by omega))).mp (UY (by omega))).2
  have o : ∀ z ∈ S.nS j i,
   S.xs[j.val]'(by omega) < px z ∧ px z < S.xs[j.val + 1]'(by omega) := fun z hz => by
   rcases Zv.mp hz with ⟨s, ⟨au, av⟩, rfl⟩
   simp only [vp.pA, ze, zk, Z, false_eq_true, ↓reduceIte]
   exact ⟨by nlinarith, by nlinarith⟩
  have b : ∀ x : ℝ, S.xs[j.val]'(by omega) < x → x < S.xs[j.val + 1]'(by omega) → x ∉ S.vv := by
   intro x hx1 hx2 ah; have aq : x ∈ S.xs := (S.vA x).mpr ⟨ah, by linarith, by linarith⟩
   rcases M1.mp aq with ⟨idx, ad, rfl⟩
   by_cases hle : idx ≤ j.val
   · rcases W3 hle with rfl | hlt
     · exact K30 _ hx1
     · exact UG.mpr hx1.le
        (M0.mp S.vz idx j.val ad (by omega) hlt)
   · have hge : j.val + 1 ≤ idx := by omega
     rcases W3 hge with rfl | hlt
     · exact K30 _ hx2
     · exact UG.mpr hx2.le
        (M0.mp S.vz (j.val + 1) idx (by omega) ad hlt)
  by_cases v : S.vq r = S.vr r
  · right; rw [v, segment_same, Set.disjoint_singleton_right]; intro h
    exact b _ (o _ h).1 (o _ h).2 (S.vY r)
  · apply ZI
     (fun h => aw.ne (by simpa [vp.pA] using XR px h)) v
    · refine ⟨fun h => b _ (o _ h).1 (o _ h).2 (S.vW r), fun h => b _ (o _ h).1 (o _ h).2
       (S.vY r)⟩
    · intro z al ax
      rcases hp.seg_line r ax with ⟨_, az⟩ | ⟨l, hl, ao, aA⟩
      · exfalso
        exact b (px z) (o z al).1 (o z al).2 (az ▸ MA _ (MA _
         (MB _ (Mi0 _ (My r)))))
      · have e : S.gL j i.val ∈ S.vu := by
         rw [hp.getL_eq j i.val i.isLt]
         exact (hp.slab_mem j _).mp (UY (by rw [hp.slab_len]; exact i.isLt))
        have am : py z = (S.gL j i.val).1 * px z + (S.gL j i.val).2 := by
         rcases Zv.mp al with ⟨s, _, rfl⟩
         simp only [vp.pA, ze, zf, zk, zl, Z, J, false_eq_true, ↓reduceIte]; ring
        have af : l = S.gL j i.val := by
         by_contra hne
         rcases S.vG j.val (by omega) l (S.gL j i.val) hl e hne with
          ⟨_, h1, _⟩ | ⟨_, h1, _⟩
         · linarith [h1 (px z) (o z al)]
         · linarith [h1 (px z) (o z al)]
        have an : py (S.vr r) - py (S.vq r) = l.1 * (px (S.vr r) - px (S.vq r)) := by
         by_cases hv : px (S.vq r) = px (S.vr r)
         · simp [vp.vs, hv] at ao
         · simp only [vp.vs, if_neg hv, Option.some.injEq] at ao
           rw [← ao]; exact (W8 _ (WL.mpr (Ne.symm hv))).symm
        rw [af] at an
        simp only [zy, vp.pA, zg, zh, Z, J, false_eq_true, ↓reduceIte, an]; ring
 have d : ∀ (j : Fin S.Ks) (i : Fin S.Lc) (r : Fin (5 + S.m)),
  S.nS j i ⊆ segment ℝ (S.vq r) (S.vr r) →
  S.nS j i ⊆ openSegment ℝ (S.vq r) (S.vr r) := by
  intro j i r hS0 z hz
  have aw : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
   M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
  have aa := ((S.vA (S.xs[j.val]'(by omega))).mp (UY (by omega))).2
  have p := ((S.vA (S.xs[j.val + 1]'(by omega))).mp (UY (by omega))).2
  have az : S.xs[j.val]'(by omega) < px z ∧ px z < S.xs[j.val + 1]'(by omega) := by
   rcases Zv.mp hz with ⟨s, ⟨au, av⟩, rfl⟩
   simp only [vp.pA, ze, zk, Z, false_eq_true, ↓reduceIte]
   exact ⟨by nlinarith, by nlinarith⟩
  have g : ∀ w : PL, px w ∈ S.vv → z ≠ w := fun w hw ay => by
   rw [← ay] at hw; have aq : px z ∈ S.xs := (S.vA _).mpr ⟨hw, by linarith, by linarith⟩
   rcases M1.mp aq with ⟨idx, ad, heq⟩
   by_cases hle : idx ≤ j.val
   · rcases W3 hle with rfl | hlt
     · linarith
     · linarith [M0.mp S.vz idx j.val ad (by omega) hlt]
   · have hge : j.val + 1 ≤ idx := by omega
     rcases W3 hge with rfl | hlt
     · linarith
     · linarith [M0.mp S.vz (j.val + 1) idx (by omega) ad hlt]
  have ar : z ≠ S.vq r := g _ (S.vW r); have ag : z ≠ S.vr r := g _ (S.vY r)
  rcases Zw.mp (hS0 hz) with ⟨t, ⟨ht0, ht1⟩, hzeq⟩
  have aj : 0 < t := UD ht0 fun h => ar (by rw [← hzeq, ← h]; simp)
  have ak : t < 1 := UD ht1 fun h => ag (by rw [← hzeq, h]; simp)
  exact Zv.mpr ⟨t, ⟨aj, ak⟩, hzeq⟩
 exact ⟨c, d⟩
private lemma vp.v4 (S : vp) (hp : vV S) (idx : Fin 4) : IsOpen {z : PL |
 (∀ r : Fin 4, r ≠ idx → 0 < zy (S.C.vt (z5 r) - S.C.vt r) (z - S.C.vt r)) ∧
 S.t₀ < Q0 z} :=
 IsOpen.inter (by
  refine Wr.mpr fun z0 hz0 => ?_
  have hop : IsOpen (⋂ r : Fin 4, if r = idx then Set.univ else
   {z : PL | 0 < zy (S.C.vt (z5 r) - S.C.vt r)
    (z - S.C.vt r)}) := isOpen_iInter_of_finite fun r => by
   by_cases hr : r = idx
   · simp only [if_pos hr]; exact isOpen_univ
   · simp only [if_neg hr]; exact isOpen_lt W2 (zz W2 (WH.sub W2))
  rcases Wr.mp hop z0 (Set.mem_iInter.mpr fun r => by
   by_cases hr : r = idx <;> simp [hr, hz0 r]) with ⟨ε, hε, hS0⟩
  exact ⟨ε, hε, fun w hw r hr => by simpa [hr] using Set.mem_iInter.mp (hS0 hw) r⟩)
  (isOpen_lt W2 hp.cont_ell)
private lemma vp.v5 (S : vp) (hp : vV S) (j : Fin S.Ks) (i : Fin S.Lc) :
 let ah : Prop := if h : 0 < i.val ∧ i.val - 1 < S.Lc - 1
  then S.ac j ⟨i.val - 1, h.2⟩ else False
 let ag : Prop := if h : i.val < S.Lc - 1 then S.ac j ⟨i.val, h⟩ else False
 let aY : ℝ := @ite ℝ (ag ∧ ¬ ah) (K04 _) (vf (S.pA j i.val false) (S.pA j i.val true))
  (@ite ℝ (ah ∧ ¬ ag) (K04 _) (vf (S.pA j i.val true) (S.pA j i.val false)) 0)
 S.oN j i → ¬ S.iN0 j i ∧
  (24 / 25 : ℝ) * dist (S.pA j i.val false) (S.pA j i.val true) ≤ aY := by
 classical
 have aM := S.xN; have aA := S.kA; have aB := S.kP; have aG := hp.lG; intro ah ag aY
 have be : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
  M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
 let pL := S.pA j i.val false; let pR := S.pA j i.val true
 let bg : PL := (1 / 2 : ℝ) • pL + (1 / 2 : ℝ) • pR
 have ad : bg ∈ S.nS j i := Zv.mpr ⟨1 / 2, by norm_num, by simp [bg, pL, pR]; norm_num⟩
 have am : px bg = (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2 := by
  simp [bg, pL, pR, vp.pA]; ring
 have an : py bg = (S.gL j i.val).1 * px bg + (S.gL j i.val).2 := by simp [bg, pL, pR, vp.pA]; ring
 rintro ⟨aZ, a3⟩
 have aE : ¬ S.iN0 j i := fun h => M3.mp a3 ad (h ad).1
 refine ⟨aE, ?_⟩
 have al : bg ∈ S.Q := by
  rcases aZ with hB | hA
  · exact (Zg S.C.vt).segment_subset
     (S.C.cW.vM2 1) (S.C.cW.vM2 2) (M9 _ _ (hB ad))
  · exact (Zg S.C.vt).segment_subset
     (S.C.cW.vM2 2) (S.C.cW.vM2 3) (M9 _ _ (hA ad))
 have ak : 0 < i.val := by
  by_contra h0
  have a4 : i.val = 0 := by omega
  rcases M1.mp ((hp.slab_mem j (0, -1)).mpr (by simp [vp.vu])) with
   ⟨idx, aL, heq⟩
  have aS := (hp.Q_box bg al).2.2.1; rw [an, a4, hp.getL_eq j 0 (by omega)] at aS
  have bf : px bg ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by rw [am]; linarith, by rw [am]; linarith⟩
  rcases Nat.eq_zero_or_pos idx with rfl | aR
  · rw [heq] at aS; norm_num at aS
  · have := (hp.slab_ord j (by rw [hp.slab_len]; omega) aL aR).1 (px bg) bf
    rw [heq] at this; linarith
 have ay : i.val < S.Lc - 1 := by
  by_contra hge
  have az : i.val = S.Lc - 1 := by omega
  rcases M1.mp ((hp.slab_mem j (0, 1)).mpr (by simp [vp.vu])) with
   ⟨idx, aL, heq⟩
  have aT := (hp.Q_box bg al).2.2.2; rw [an, az, hp.getL_eq j (S.Lc - 1) (by omega)] at aT
  have bf : px bg ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by rw [am]; linarith, by rw [am]; linarith⟩
  have : idx < S.Lc := by rw [← hp.slab_len j]; exact aL
  by_cases he : idx = S.Lc - 1
  · subst he; rw [heq] at aT; norm_num at aT
  · have := (hp.slab_ord j aL (by rw [hp.slab_len]; omega)
     (show idx < S.Lc - 1 by omega)).1 (px bg) bf
    rw [heq] at this; linarith
 have b : ∀ (idx : Fin 4) (E F : PL), E = S.C.vt idx → F = S.C.vt (z5 idx) → px E ≠ px F →
  ZP ≤ Q0 E → ZP ≤ Q0 F →
  (24 / 25 : ℝ) * dist E F * max (‖E‖ ^ 2) (‖F‖ ^ 2) ≤ zy E F →
  S.nS j i ⊆ openSegment ℝ E F →
  (24 / 25 : ℝ) * dist pL pR ≤ aY := by
  intro idx E F hE hF aF av aw w ao
  have au : segment ℝ pL pR ⊆ segment ℝ E F := by
   have hne : pL ≠ pR := fun h => be.ne (by simpa [pL, pR, vp.pA] using XR px h)
   rw [← Zy hne]; exact Cm0 (ao.trans (M9 E F)) (Zr E F).isClosed
  have aj : ∀ z ∈ segment ℝ E F, 0 < px z := by
   intro z hz
   rcases Zw.mp hz with ⟨s, ⟨ba, bb⟩, rfl⟩
   have hzQ : (1 - s) • E + s • F ∈ S.Q := (Zg S.C.vt).segment_subset
    (hE ▸ S.C.cW.vM2 idx) (hF ▸ S.C.cW.vM2 (z5 idx)) hz
   have hzell : ZP ≤ Q0 ((1 - s) • E + s • F) := by rw [Q5]; nlinarith
   have hy0 := (hp.Q_box _ hzQ).2.2.1; have hyub := (hp.Q_box _ hzQ).2.2.2; have aX := Q1
   have bd := Q2
   have hb : (99 / 100 : ℝ) < ZP := by norm_num [ZP]
   simp only [Q0] at hzell; nlinarith
  have v : zy (F - E) (bg - E) = 0 := by
   rcases Zv.mp (ao ad) with ⟨s, _, aN⟩
   rw [← aN]
   have : (1 - s) • E + s • F - E = s • (F - E) := by rw [Xn, Xp, Xm]; abel
   rw [this, zE, zA, Xz]
  have c : ∀ r : Fin 4, r ≠ idx → 0 < zy (S.C.vt (z5 r) - S.C.vt r) (bg - S.C.vt r) := by
   intro r hr
   rcases Zv.mp (ao ad) with ⟨s, ⟨ba, bb⟩, aN⟩
   rw [← aN, hE, hF]
   have hS0 : (1 - s) • S.C.vt idx + s • S.C.vt (z5 idx) - S.C.vt r =
    (1 - s) • (S.C.vt idx - S.C.vt r) + s • (S.C.vt (z5 idx) - S.C.vt r) := by
    simp only [Xm, Xn, Xp]; abel
   rw [hS0, zC, zE, zE]; have h1 := S.C.cW.vM2 idx r; have h2 := S.C.cW.vM2 (z5 idx) r
   by_cases a9 : idx = z5 r
   · have a6 : z5 idx ≠ r := by
      rw [a9]; intro h; have := XR Fin.val h; have aU := r.isLt; simp [z5] at this; omega
     have a7 : z5 idx ≠ z5 r := a9 ▸ Zb idx
     exact add_pos_of_nonneg_of_pos (W9 (Wb.mpr bb.le) h1) (Wc ba (S.C.cW r (z5 idx) a6 a7))
   · exact add_pos_of_pos_of_nonneg
      (Wc (Wf.mpr bb) (S.C.cW r idx hr.symm a9)) (W9 ba.le h2)
  have p : S.t₀ < Q0 bg := by
   rcases Zv.mp (ao ad) with ⟨s, ⟨ba, bb⟩, aN⟩
   rw [← aN, Q5]
   have : ZP ≤ (1 - s) * Q0 E + s * Q0 F := by nlinarith
   exact XN S.ht₀_hi this
  have o : ∀ δ : ℝ, zy (F - E) (pt (px bg) (py bg + δ) - E) = (px F - px E) * δ := by
   intro δ
   have : pt (px bg) (py bg + δ) - E = (bg - E) + pt 0 δ := za (by simp) (by simp; ring)
   rw [this, zC, v, XE]; simp [zy]
  have aK : 0 < i.val ∧ i.val - 1 < S.Lc - 1 := ⟨ak, by omega⟩; have e := S.v4 hp idx
  rcases Wr.mp e bg ⟨c, p⟩ with ⟨ε1, hε1, hε1_sub⟩
  have bf : px bg ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
   ⟨by rw [am]; linarith, by rw [am]; linarith⟩
  have ab : py bg < (S.gL j (i.val + 1)).1 * px bg + (S.gL j (i.val + 1)).2 := by
   rw [an, hp.getL_eq j i.val i.isLt, hp.getL_eq j (i.val + 1) (by omega)]
   exact (hp.slab_ord j (by rw [hp.slab_len]; exact i.isLt) (by rw [hp.slab_len]; omega)
    (by omega)).1 (px bg) bf
  have aa : (S.gL j (i.val - 1)).1 * px bg + (S.gL j (i.val - 1)).2 < py bg := by
   rw [an, hp.getL_eq j (i.val - 1) (by omega), hp.getL_eq j i.val i.isLt]
   exact (hp.slab_ord j (by rw [hp.slab_len]; omega) (by rw [hp.slab_len]; exact i.isLt)
    (by omega)).1 (px bg) bf
  by_cases aD : bg ∈ S.P
  · exfalso
    have d : bg ∈ interior S.P := by by_contra hni; exact M3.mp a3 ad ⟨Mi aD, hni⟩
    have q : bg ∈ openSegment ℝ S.C.vB S.C.vM ∪ openSegment ℝ S.C.vM S.C.vT := by
     rcases aZ with hB | hA
     · exact Or.inl (hB ad)
     · exact Or.inr (hA ad)
    exact M3.mp S.dO d q
  · rcases Wr.mp S.pC.isOpen_compl bg aD with ⟨ε2, hε2, hε2_sub⟩
    let δ := min (min (ε1 / 2) (ε2 / 2))
     (min ((py bg - ((S.gL j (i.val - 1)).1 * px bg + (S.gL j (i.val - 1)).2)) / 2)
      ((((S.gL j (i.val + 1)).1 * px bg + (S.gL j (i.val + 1)).2) - py bg) / 2))
    have hδ : 0 < δ := lt_min (lt_min (Hp0 hε1) (Hp0 hε2))
     (lt_min (Hp0 (Wf.mpr aa)) (Hp0 (Wf.mpr ab)))
    let bi := pt (px bg) (py bg + δ); let bh := pt (px bg) (py bg - δ)
    have aJ : dist bi bg = δ := by refine (UB XQ hδ.le).mp ?_; rw [zr]; simp [bi]
    have aI : dist bh bg = δ := by refine (UB XQ hδ.le).mp ?_; rw [zr]; simp [bh]
    have hδ_e1 : δ < ε1 := Ma ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε1)
    have hδ_e2 : δ < ε2 := Ma ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hε2)
    have hδ_dn : δ < py bg - ((S.gL j (i.val - 1)).1 * px bg + (S.gL j (i.val - 1)).2) :=
     Ma ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self (by linarith))
    have hδ_up : δ < ((S.gL j (i.val + 1)).1 * px bg + (S.gL j (i.val + 1)).2) - py bg :=
     Ma ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self (by linarith))
    have l : bi ∈ S.vK j ⟨i.val, ay⟩ :=
     ⟨bf.1, bf.2, by simp [bi, ← an, hδ], by simp [bi]; linarith⟩
    have g : bh ∈ S.vK j ⟨i.val - 1, aK.2⟩ := ⟨bf.1, bf.2, by simp [bh]; linarith,
     by simp [bh, show i.val - 1 + 1 = i.val by omega, ← an, hδ]⟩
    rcases lt_or_gt_of_ne aF with aC | ax
    · have ar : bi ∈ S.U := by
       have aH := hε1_sub (show bi ∈ ball bg ε1 by
        rw [Wq, aJ]; exact hδ_e1)
       refine ⟨?_, aH.2, hε2_sub (by rw [Wq, aJ]; exact hδ_e2)⟩
       have a5 : interior S.Q = {z | ∀ r, 0 < zy (S.C.vt (z5 r) - S.C.vt r)
        (z - S.C.vt r)} := S.C.cW.iE
       rw [a5]; intro r
       by_cases hr : r = idx
       · subst hr; rw [← hE, ← hF]; change 0 < zy (F - E) (pt (px bg) (py bg + δ) - E)
         rw [o]; nlinarith
       · exact aH.1 r hr
      have ae : bh ∉ S.U := fun h => by
       have hq : 0 ≤ zy (F - E) (bh - E) := by rw [hE, hF]; exact (Mg h.1) idx
       have a2 := o (-δ)
       have a8 : 0 ≤ zy (F - E) (pt (px bg) (py bg + -δ) - E) := by
        simpa only [bh, sub_eq_add_neg] using hq
       rw [a2] at a8; nlinarith
      have a0 : ag := by
       simp only [ag, dif_pos ay]
       by_contra hna
       exact M3.mp (((hp.trap_dich j _).resolve_left fun _h => hna _h.1).2) l ar
      have aP : ¬ ah := by
       simp only [ah, dif_pos aK]
       intro ha; exact ae (((hp.trap_dich j _).resolve_right fun _h => _h.1 ha).2 g)
      have u : aY = vf pL pR := by simp [aY, a0, aP, pL, pR]
      rw [u]; refine vj aj w (au (Mk _ _)) (au (Ml _ _)) ?_
      refine ⟨(px pR - px pL) / (px F - px E), Wa
       (by simp [pL, pR, vp.pA]; linarith) (by linarith), ?_⟩
      rcases Zw.mp (au (Mk _ _)) with ⟨s1, _, bb⟩
      rcases Zw.mp (au (Ml _ _)) with ⟨s2, _, bc⟩
      have hS0 : pR - pL = (s2 - s1) • (F - E) := by rw [← bb, ← bc]; simp [Xn, Xm]; abel
      have aW : s2 - s1 = (px pR - px pL) / (px F - px E) := by
       have := XR px hS0; simp only [zg, zk] at this; rw [eq_div_iff (by linarith)]; linarith
      rw [hS0, aW]
    · have aq : bh ∈ S.U := by
       have aH := hε1_sub (show bh ∈ ball bg ε1 by
        rw [Wq, aI]; exact hδ_e1)
       refine ⟨?_, aH.2, hε2_sub (by rw [Wq, aI]; exact hδ_e2)⟩
       have a5 : interior S.Q = {z | ∀ r, 0 < zy (S.C.vt (z5 r) - S.C.vt r)
        (z - S.C.vt r)} := S.C.cW.iE
       rw [a5]; intro r
       by_cases hr : r = idx
       · subst hr; rw [← hE, ← hF]; change 0 < zy (F - E) (pt (px bg) (py bg + -δ) - E)
         rw [o]; exact mul_pos_of_neg_of_neg (by linarith) (neg_lt_zero.mpr hδ)
       · exact aH.1 r hr
      have af : bi ∉ S.U := fun h => by
       have hq : 0 ≤ zy (F - E) (bi - E) := by rw [hE, hF]; exact (Mg h.1) idx
       simp only [bi] at hq; rw [o] at hq
       have aQ : px F - px E < 0 := by linarith
       linarith [mul_neg_of_neg_of_pos aQ hδ]
      have a1 : ah := by
       simp only [ah, dif_pos aK]
       by_contra hna
       exact M3.mp (((hp.trap_dich j _).resolve_left fun _h => hna _h.1).2) g aq
      have aO : ¬ ag := by
       simp only [ag, dif_pos ay]
       intro ha; exact af (((hp.trap_dich j _).resolve_right fun _h => _h.1 ha).2 l)
      have u : aY = vf pR pL := by simp [aY, a1, aO, pL, pR]
      rw [u, XP pL pR]; refine vj aj w (au (Ml _ _)) (au (Mk _ _)) ?_
      refine ⟨(px pL - px pR) / (px F - px E),
       div_nonneg_of_nonpos (by simp [pL, pR, vp.pA]; linarith) (by linarith), ?_⟩
      rcases Zw.mp (au (Mk _ _)) with ⟨s1, _, bb⟩
      rcases Zw.mp (au (Ml _ _)) with ⟨s2, _, bc⟩
      have hS0 : pL - pR = (s1 - s2) • (F - E) := by rw [← bb, ← bc]; simp [Xn, Xm]; abel
      have aV : s1 - s2 = (px pL - px pR) / (px F - px E) := by
       have := XR px hS0; simp only [zg, zk] at this; rw [eq_div_iff (by linarith)]; linarith
      rw [hS0, aV]
 rcases aZ with hB | hA
 · exact b 1 S.C.vB S.C.vM rfl rfl S.C.m6.symm
    (by simpa [vn.vB, Q0] using S.C.xL) S.C.hMid_ell.le S.C.fB hB
 · exact b 2 S.C.vM S.C.vT rfl rfl S.C.m7
    S.C.hMid_ell.le (by simpa [vn.vT, Q4] using S.C.yL)
    S.C.fA hA
private lemma vp.v6 (S : vp) (hp : vV S) (j : Fin S.Ks) (i : Fin S.Lc) :
 let ah : Prop := if h : 0 < i.val ∧ i.val - 1 < S.Lc - 1
  then S.ac j ⟨i.val - 1, h.2⟩ else False
 let ag : Prop := if h : i.val < S.Lc - 1 then S.ac j ⟨i.val, h⟩ else False
 let aW : ℝ := @ite ℝ (ag ∧ ¬ ah) (K04 _) (vf (S.pA j i.val false) (S.pA j i.val true))
  (@ite ℝ (ah ∧ ¬ ag) (K04 _) (vf (S.pA j i.val true) (S.pA j i.val false)) 0)
 @ite ℝ (S.oN j i) (K04 _) ((24 / 25 : ℝ) * dist (S.pA j i.val false) (S.pA j i.val true)) 0 -
  @ite ℝ (S.iN0 j i) (K04 _) ((143 / 100 : ℝ) * dist (S.pA j i.val false) (S.pA j i.val true)) 0 ≤
   aW := by
 classical
 have aJ := S.xN; have aq := S.kA; have ar := S.kP; have aB := hp.lG
 rcases S.v3 hp with ⟨e, l⟩
 intro ah ag aW
 have bl : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
  M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
 let pL := S.pA j i.val false; let pR := S.pA j i.val true
 let br : PL := (1 / 2 : ℝ) • pL + (1 / 2 : ℝ) • pR
 have ab : br ∈ S.nS j i := Zv.mpr ⟨1 / 2, by norm_num, by simp [br, pL, pR]; norm_num⟩
 have ak : px br = (S.xs[j.val]'(by omega) + S.xs[j.val + 1]'(by omega)) / 2 := by
  simp [br, pL, pR, vp.pA]; ring
 have al : py br = (S.gL j i.val).1 * px br + (S.gL j i.val).2 := by simp [br, pL, pR, vp.pA]; ring
 have b := S.v5 hp j i
 by_cases aL : S.oN j i
 · have ⟨hnI, hge⟩ := b aL; simp only [if_pos aL, if_neg hnI, XF]; exact hge
 · simp only [if_neg aL, zero_sub]
   by_cases au : (ag ∧ ¬ ah) ∨ (ah ∧ ¬ ag)
   · have af : segment ℝ pL pR ⊆ closure S.U := by
      rcases au with ⟨ha, _⟩ | ⟨hb, _⟩
      · by_cases h2 : i.val < S.Lc - 1
        · simp only [ag, dif_pos h2] at ha
          exact fun z hz => hp.corn_cl j ⟨i.val, h2⟩ ha z (Or.inl (Or.inl (Or.inl hz)))
        · simp [ag, h2] at ha
      · by_cases h1 : 0 < i.val ∧ i.val - 1 < S.Lc - 1
        · simp only [ah, dif_pos h1] at hb
          have hs : i.val - 1 + 1 = i.val := by omega
          exact fun z hz => hp.corn_cl j ⟨i.val - 1, h1.2⟩ hb z
           (Or.inl (Or.inl (Or.inr (by simpa [pL, pR, vp.pA, hs] using hz))))
        · simp [ah, h1] at hb
     have u : br ∈ closure S.U := af (M9 pL pR ab)
     have aa : br ∉ S.U := by
      intro a8
      rcases Wr.mp hp.U_open br a8 with ⟨ε, hε, hεU⟩
      have bm : px br ∈ Ioo (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) :=
       ⟨by rw [ak]; linarith, by rw [ak]; linarith⟩
      have a6 : 0 < i.val := by
       by_contra h0; have he : i.val = 0 := by omega
       rcases au with ⟨ha, _⟩ | ⟨hb, _⟩
       · simp only [ag, he, dif_pos (show 0 < S.Lc - 1 by omega)] at ha; exact hp.not_bot j ha
       · simp [ah, he] at hb
      have aH : i.val < S.Lc - 1 := by
       by_contra hge; have he : i.val = S.Lc - 1 := by omega
       rcases au with ⟨ha, _⟩ | ⟨hb, _⟩
       · simp [ag, he] at ha
       · have hh : 0 < S.Lc - 1 ∧ S.Lc - 1 - 1 < S.Lc - 1 := ⟨by omega, by omega⟩
         simp only [ah, he, dif_pos hh] at hb; exact hp.not_top j hb
      rcases au with ⟨_, bc⟩ | ⟨_, hna⟩
      · have hh : 0 < i.val ∧ i.val - 1 < S.Lc - 1 := ⟨a6, by omega⟩
        simp only [ah, dif_pos hh] at bc
        have aG : (S.gL j (i.val - 1)).1 * px br + (S.gL j (i.val - 1)).2 < py br := by
         rw [al, hp.getL_eq j (i.val - 1) (by omega), hp.getL_eq j i.val i.isLt]
         exact (hp.slab_ord j (by rw [hp.slab_len]; omega) (by rw [hp.slab_len]; exact i.isLt)
          (by omega)).1 (px br) bm
        let δ := min (ε / 2)
         ((py br - ((S.gL j (i.val - 1)).1 * px br + (S.gL j (i.val - 1)).2)) / 2)
        have hδ : 0 < δ := lt_min (Hp0 hε) (Hp0 (Wf.mpr aG))
        let z := pt (px br) (py br - δ)
        have bq : z ∈ S.vK j ⟨i.val - 1, hh.2⟩ := ⟨bm.1, bm.2, by
         simp only [z, Z, J]
         have := min_le_right (ε / 2)
          ((py br - ((S.gL j (i.val - 1)).1 * px br + (S.gL j (i.val - 1)).2)) / 2)
         linarith,
         by simp [z, show i.val - 1 + 1 = i.val by omega, ← al, hδ]⟩
        have bn : z ∈ S.U := hεU (by
         rw [Wq]; have hd : dist z br = δ := (UB XQ hδ.le).mp (by rw [zr]; simp [z])
         rw [hd]; exact Ma (min_le_left _ _) (half_lt_self hε))
        exact M3.mp (((hp.trap_dich j _).resolve_left fun _h => bc _h.1).2) bq bn
      · simp only [ag, dif_pos aH] at hna
        have aG : py br < (S.gL j (i.val + 1)).1 * px br + (S.gL j (i.val + 1)).2 := by
         rw [al, hp.getL_eq j i.val i.isLt, hp.getL_eq j (i.val + 1) (by omega)]
         exact (hp.slab_ord j (by rw [hp.slab_len]; exact i.isLt) (by rw [hp.slab_len]; omega)
          (by omega)).1 (px br) bm
        let δ := min (ε / 2)
         ((((S.gL j (i.val + 1)).1 * px br + (S.gL j (i.val + 1)).2) - py br) / 2)
        have hδ : 0 < δ := lt_min (Hp0 hε) (Hp0 (Wf.mpr aG))
        let z := pt (px br) (py br + δ)
        have bq : z ∈ S.vK j ⟨i.val, aH⟩ := ⟨bm.1, bm.2, by simp [z, ← al, hδ],
         by
          simp only [z, Z, J]
          have := min_le_right (ε / 2)
           ((((S.gL j (i.val + 1)).1 * px br + (S.gL j (i.val + 1)).2) - py br) / 2)
          linarith⟩
        have bn : z ∈ S.U := hεU (by
         rw [Wq]; have hd : dist z br = δ := (UB XQ hδ.le).mp (by rw [zr]; simp [z])
         rw [hd]; exact Ma (min_le_left _ _) (half_lt_self hε))
        exact M3.mp (((hp.trap_dich j _).resolve_left fun _h => hna _h.1).2) bq bn
     have v : br ∈ frontier S.U := ⟨u, fun h => aa (Mg h)⟩
     by_cases aY : S.nS j i ⊆ segment ℝ (S.vq ⟨0, by omega⟩) (S.vr ⟨0, by omega⟩)
     · have aM : ∃ s : ℝ, 0 < s ∧ pL = s • qc := by
        have ax := (hp.cX pL (af (Mk _ _))).1
        have aO : py pL = 0 := by
         have a0 : segment ℝ pL pR ⊆ segment ℝ qb S.C.vB := by
          have hne : pL ≠ pR := fun h => bl.ne (by
           simpa [pL, pR, vp.pA] using XR px h)
          rw [← Zy hne]; exact Cm0 aY (Zr _ _).isClosed
         rcases Zw.mp (a0 (Mk _ _)) with ⟨s, _, hs⟩
         rw [← hs]; simp [qb, vn.vB]
        exact ⟨px pL, by linarith, za (by simp [qc]) (by simp [qc, aO])⟩
       have aN : ∃ s : ℝ, 0 < s ∧ pR = s • qc := by
        have ax := (hp.cX pR (af (Ml _ _))).1
        have aO : py pR = 0 := by
         have a0 : segment ℝ pL pR ⊆ segment ℝ qb S.C.vB := by
          have hne : pL ≠ pR := fun h => bl.ne (by
           simpa [pL, pR, vp.pA] using XR px h)
          rw [← Zy hne]; exact Cm0 aY (Zr _ _).isClosed
         rcases Zw.mp (a0 (Ml _ _)) with ⟨s, _, hs⟩
         rw [← hs]; simp [qb, vn.vB]
        exact ⟨px pR, by linarith, za (by simp [qc]) (by simp [qc, aO])⟩
       have a1 : vf pL pR = 0 := vk aM aN (by simp [qc])
       have aF : vf pR pL = 0 := by simp [vf] at a1 ⊢; linarith
       have an : aW = 0 := by
        rcases au with h | h
        · simp [aW, h, pL, pR, a1]
        · have hn : ¬(ag ∧ ¬ ah) := fun h' => h'.2 h.1
          simp [aW, h, pL, pR, aF]
       rw [an]; split_ifs <;> linarith [XQ (x := pL) (y := pR)]
     · by_cases aZ : S.nS j i ⊆ segment ℝ (S.vq ⟨3, by omega⟩) (S.vr ⟨3, by omega⟩)
       · have a0 : segment ℝ pL pR ⊆ segment ℝ S.C.vT qb := by
          have hne : pL ≠ pR := fun h => bl.ne (by
           simpa [pL, pR, vp.pA] using XR px h)
          rw [← Zy hne]; exact Cm0 aZ (Zr _ _).isClosed
         have ae : ∀ w ∈ segment ℝ pL pR, ∃ s : ℝ, 0 < s ∧ w = s • qa := by
          intro w hw; have ax := (hp.cX w (af hw)).1
          rcases Zw.mp (a0 hw) with ⟨t, _, bk⟩
          have aT : w = ((1 - t) * S.C.yT) • qa := by rw [← bk]; apply za <;> simp [vn.vT, qb, Xl]
          have bi : 0 < (1 - t) * S.C.yT := by
           rw [aT] at ax; simp only [qa, zk, Z] at ax
           have : 0 < Z0 := by norm_num [Z0]
           nlinarith
          exact ⟨(1 - t) * S.C.yT, bi, aT⟩
         have a1 : vf pL pR = 0 := vk (ae pL (Mk _ _)) (ae pR (Ml _ _)) (by norm_num [qa, Z0])
         have aF : vf pR pL = 0 := by simp [vf] at a1 ⊢; linarith
         have an : aW = 0 := by
          rcases au with h | h
          · simp [aW, h, pL, pR, a1]
          · have hn : ¬(ag ∧ ¬ ah) := fun h' => h'.2 h.1
            simp [aW, h, pL, pR, aF]
         rw [an]; split_ifs <;> linarith [XQ (x := pL) (y := pR)]
       · by_cases aC : S.nS j i ⊆ segment ℝ (S.vq ⟨1, by omega⟩) (S.vr ⟨1, by omega⟩) ∨
          S.nS j i ⊆ segment ℝ (S.vq ⟨2, by omega⟩) (S.vr ⟨2, by omega⟩)
         · have aX : S.nS j i ⊆ S.vQ ∨ S.nS j i ⊆ S.vR := by
            rcases aC with h1 | h2
            · exact Or.inl (l j i ⟨1, by omega⟩ h1)
            · exact Or.inr (l j i ⟨2, by omega⟩ h2)
           have o : 0 ≤ aW := by
            have q : ∀ (idx : Fin 4), (idx = 1 ∨ idx = 2) → ∀ (E F : PL),
             E = S.C.vt idx → F = S.C.vt (z5 idx) → px E ≠ px F →
             (24 / 25 : ℝ) * dist E F * max (‖E‖ ^ 2) (‖F‖ ^ 2) ≤ zy E F →
             S.nS j i ⊆ openSegment ℝ E F → 0 ≤ aW := by
             intro idx c E F hE hF aA a4 hS0
             have ao : segment ℝ pL pR ⊆ segment ℝ E F := by
              have hne : pL ≠ pR := fun h => bl.ne (by simpa [pL, pR, vp.pA] using XR px h)
              rw [← Zy hne]; exact Cm0 (hS0.trans (M9 E F)) (Zr E F).isClosed
             have ad : ∀ z ∈ segment ℝ pL pR, 0 < px z :=
              fun z hz => XL (by norm_num) (hp.cX z (af hz)).1
             have aE : zy (F - E) (br - E) = 0 := by
              rcases Zv.mp (hS0 ab) with ⟨s, _, aK⟩
              rw [← aK]
              have : (1 - s) • E + s • F - E = s • (F - E) := by rw [Xn, Xp, Xm]; abel
              rw [this, zE, zA, Xz]
             have aj : ∀ z ∈ segment ℝ E F, 0 < px z := by
              intro z hz
              have hzQ : z ∈ S.Q := (Zg S.C.vt).segment_subset
               (hE ▸ S.C.cW.vM2 idx) (hF ▸ S.C.cW.vM2 (z5 idx)) hz
              have h1 : ZP ≤ Q0 E ∧ ZP ≤ Q0 F := by
               fin_cases idx
               · exfalso; rcases c with h | h <;> cases h
               · simp only [hE, hF, vn.vt, z5, Fin.reduceFinMk, Matrix.cons_val_one,
                  Matrix.cons_val]
                 exact ⟨by simpa [Q0] using S.C.xL, S.C.hMid_ell.le⟩
               · simp only [hE, hF, vn.vt, z5, Fin.reduceFinMk, Matrix.cons_val]
                 exact ⟨S.C.hMid_ell.le, by simpa [Q4] using S.C.yL⟩
               · exfalso; rcases c with h | h <;> cases h
              rcases Zw.mp hz with ⟨s, ⟨bf, bg⟩, rfl⟩
              have hzell : ZP ≤ Q0 ((1 - s) • E + s • F) := by rw [Q5]; nlinarith
              have hy0 := (hp.Q_box _ hzQ).2.2.1; have hyub := (hp.Q_box _ hzQ).2.2.2; have aS := Q1
              have bj := Q2
              have hb : (99 / 100 : ℝ) < ZP := by norm_num [ZP]
              simp only [Q0] at hzell; nlinarith
             let _ := ad
             rcases lt_or_gt_of_ne aA with a7 | a5
             · have bc : ¬ ah := by
                intro hb
                by_cases h1 : 0 < i.val ∧ i.val - 1 < S.Lc - 1
                · simp only [ah, dif_pos h1] at hb; let zc := S.vL j ⟨i.val - 1, h1.2⟩
                  have ay : px zc = px br := by simp [zc, vp.vL, ak]
                  have az : py zc < py br := by
                   have := (hp.center_mem j ⟨i.val - 1, h1.2⟩).2.2.2
                   have hs : i.val - 1 + 1 = i.val := by omega
                   rw [hs, ay, ← al] at this; exact this
                  have aw : zc - E = (br - E) + pt 0 (py zc - py br) := by apply za <;> simp [ay]
                  have hq : 0 ≤ zy (F - E) (zc - E) := by rw [hE, hF]; exact (Mg hb.1) idx
                  rw [aw, zC, aE, XE] at hq; simp only [zy, zg, Z, J, Xz, XF] at hq; nlinarith
                · simp [ah, h1] at hb
               have ha : ag := au.elim (fun h => h.1) (fun h => (bc h.1).elim)
               have aR : aW = vf pL pR := by simp [aW, ha, bc, pL, pR]
               rw [aR]
               refine XM (by positivity) (vj aj a4
                (ao (Mk _ _)) (ao (Ml _ _)) ?_)
               rcases Zw.mp (ao (Mk _ _)) with ⟨s1, _, bg⟩
               rcases Zw.mp (ao (Ml _ _)) with ⟨s2, _, bh⟩
               have av : pR - pL = (s2 - s1) • (F - E) := by rw [← bg, ← bh]; simp [Xn, Xm]; abel
               have aQ : 0 ≤ s2 - s1 := by
                have := XR px av; simp only [zg, zk] at this
                have : px pL < px pR := by simp [pL, pR, vp.pA, bl]
                nlinarith
               exact ⟨s2 - s1, aQ, av⟩
             · have hna : ¬ ag := by
                intro ha
                by_cases h2 : i.val < S.Lc - 1
                · simp only [ag, dif_pos h2] at ha; let zc := S.vL j ⟨i.val, h2⟩
                  have ay : px zc = px br := by simp [zc, vp.vL, ak]
                  have az : py br < py zc := by
                   have := (hp.center_mem j ⟨i.val, h2⟩).2.2.1; rw [ay, ← al] at this; exact this
                  have aw : zc - E = (br - E) + pt 0 (py zc - py br) := by apply za <;> simp [ay]
                  have hq : 0 ≤ zy (F - E) (zc - E) := by rw [hE, hF]; exact (Mg ha.1) idx
                  rw [aw, zC, aE, XE] at hq; simp only [zy, zg, Z, J, Xz, XF] at hq; nlinarith
                · simp [ag, h2] at ha
               have hb : ah := au.elim (fun h => (hna h.1).elim) (fun h => h.1)
               have aR : aW = vf pR pL := by simp [aW, hb, hna, pL, pR]
               rw [aR]
               refine XM (by positivity) (vj aj a4
                (ao (Ml _ _)) (ao (Mk _ _)) ?_)
               rcases Zw.mp (ao (Mk _ _)) with ⟨s1, _, bg⟩
               rcases Zw.mp (ao (Ml _ _)) with ⟨s2, _, bh⟩
               have av : pL - pR = (s1 - s2) • (F - E) := by rw [← bg, ← bh]; simp [Xn, Xm]; abel
               have aP : 0 ≤ s1 - s2 := by
                have := XR px av; simp only [zg, zk] at this
                have : px pL < px pR := by simp [pL, pR, vp.pA, bl]
                nlinarith
               exact ⟨s1 - s2, aP, av⟩
            rcases aX with hB | hA
            · exact q 1 (Or.inl rfl) S.C.vB S.C.vM rfl rfl S.C.m6.symm
               S.C.fB hB
            · exact q 2 (Or.inr rfl) S.C.vM S.C.vT rfl rfl S.C.m7 S.C.fA
               hA
           refine XM ?_ o
           rw [neg_nonpos]; split_ifs <;> positivity
         · have a2 : Disjoint (S.nS j i) (frontier S.Q) := by
            rw [M3]; intro z hz hzQ
            rcases hp.Q_fr_segs z hzQ with ⟨r, bd, bo⟩
            have hS0 : S.nS j i ⊆ segment ℝ (S.vq r) (S.vr r) :=
             (e j i r).resolve_right (Wz.mpr ⟨z, hz, bo⟩)
            have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
            rcases this with h | h | h | h
            · exact aY (by convert hS0 using 2 <;> exact XR _ (Fin.ext h.symm))
            · exact aC (Or.inl (by convert hS0 using 2 <;> exact XR _ (Fin.ext h.symm)))
            · exact aC (Or.inr (by convert hS0 using 2 <;> exact XR _ (Fin.ext h.symm)))
            · exact aZ (by convert hS0 using 2 <;> exact XR _ (Fin.ext h.symm))
           have a3 : Disjoint (S.nS j i) (segment ℝ (S.vq ⟨4, by omega⟩) (S.vr ⟨4, by omega⟩)) :=
            (e j i ⟨4, by omega⟩).resolve_left fun hS0 => by
             have hop := l j i ⟨4, by omega⟩ hS0 ab
             have aI : br ∈ interior S.P := S.hslice (by simpa [Q7, vp.vq, vp.vr] using hop)
             exact (hp.clU_sub br u).2.2 aI
           have g : S.iN0 j i := by
            rcases hp.frU_sub br v with ⟨r, a9⟩
            have am : S.nS j i ⊆ segment ℝ (S.vq r) (S.vr r) :=
             (e j i r).resolve_right (Wz.mpr ⟨br, ab, a9⟩)
            have be : 5 ≤ r.val := by
             by_contra hlt
             have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
             rcases this with h | h | h | h | h
             · exact aY ((Fin.ext h : r = ⟨0, by omega⟩) ▸ am)
             · exact aC (Or.inl ((Fin.ext h : r = ⟨1, by omega⟩) ▸ am))
             · exact aC (Or.inr ((Fin.ext h : r = ⟨2, by omega⟩) ▸ am))
             · exact aZ ((Fin.ext h : r = ⟨3, by omega⟩) ▸ am)
             · exact M3.mp a3 ab ((Fin.ext h : r = ⟨4, by omega⟩) ▸ a9)
            have d : S.nS j i ⊆ frontier S.P := fun z hz => by
             rw [S.pF0]; refine M2.mpr ⟨⟨r.val - 5, by omega⟩, ?_⟩
             have := am hz
             simp only [vp.vq, vp.vr, show r.val ≠ 0 by omega, show r.val ≠ 1 by omega,
              show r.val ≠ 2 by omega, show r.val ≠ 3 by omega, show ¬ (r.val < 5) by omega,
               ↓reduceIte, ↓reduceDIte] at this
             exact this
            intro z hz; have aU := af (M9 pL pR hz); have ⟨hzQ, hzell, _⟩ := hp.clU_sub z aU
            have aV : z ∈ interior S.Q := by
             by_contra hni
             exact M3.mp a2 hz ⟨Mi hzQ, hni⟩
            have p : S.t₀ < Q0 z := UD hzell fun heq => by
             have bp : z ∈ Q6 S.t₀ := hp.slice_eq ▸ ⟨hzQ, heq.symm⟩
             exact M3.mp a3 hz (by simpa [vp.vq, vp.vr,
              Q6] using bp)
            exact ⟨d hz, aV, p⟩
           rw [if_pos g]
           have aD : |vf pL pR| ≤ (143 / 100 : ℝ) * dist pL pR :=
            vi (fun z hz => XL (by norm_num) (hp.cX z (af hz)).1)
             (fun z hz => (hp.cX z (af hz)).2)
           rcases au with h | h
           · simp only [aW, if_pos h]; exact (neg_le_of_abs_le aD)
           · have hn : ¬(ag ∧ ¬ ah) := fun h' => h'.2 h.1
             simp only [aW, if_neg hn, if_pos h]
             have : vf pR pL = -vf pL pR := by simp [vf]
             change -(143 / 100 * dist pL pR) ≤ vf pR pL; rw [this]; linarith [(abs_le.mp aD).2]
   · have ba : ¬(ag ∧ ¬ ah) := fun h => au (Or.inl h)
     have bb : ¬(ah ∧ ¬ ag) := fun h => au (Or.inr h)
     simp only [aW, if_neg ba, if_neg bb, neg_nonpos]
     split_ifs <;> positivity
private lemma v7 {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) (b : f ⟨M - 1, by omega⟩ = 0) :
 (∑ i : Fin M, f i) = ∑ g : Fin (M - 1), f ⟨g.val, by omega⟩ := by
 rcases Nat.exists_eq_succ_of_ne_zero hM.ne' with ⟨n, rfl⟩
 rw [Fin.sum_univ_castSucc]; have hl : f (Fin.last n) = 0 := b; rw [hl, XD]; rfl
private lemma v8 {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) (b : f ⟨0, hM⟩ = 0) :
 (∑ i : Fin M, f i) = ∑ g : Fin (M - 1), f ⟨g.val + 1, by omega⟩ := by
 rcases Nat.exists_eq_succ_of_ne_zero hM.ne' with ⟨n, rfl⟩
 rw [Fin.sum_univ_succ]; have hf : f 0 = 0 := b; rw [hf, XE]; rfl
private lemma vp.v9 (S : vp) (s : Fin (5 + S.m)) (hs : 5 ≤ s.val) :
 segment ℝ (S.vq s) (S.vr s) =
  segment ℝ (S.pS ⟨s.val - 5, by omega⟩) (S.qS ⟨s.val - 5, by omega⟩) := by
 have h0 : s.val ≠ 0 := by omega
 have h1 : s.val ≠ 1 := by omega
 have h2 : s.val ≠ 2 := by omega
 have h3 : s.val ≠ 3 := by omega
 have h4 : ¬ s.val < 5 := by omega
 simp only [vp.vq, vp.vr, if_neg h0, if_neg h1, if_neg h2, if_neg h3, dif_neg h4]
private lemma vp.Va (S : vp) (s : Fin (5 + S.m)) (hs : s.val < 5) :
 px (S.vq s) ≠ px (S.vr s) := by
 have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨ s.val = 4 := by omega
 rcases this with h | h | h | h | h <;>
  (simp only [vp.vq, vp.vr, h, ↓reduceIte]
   try simp only [show (4 : ℕ) < 5 by omega, ↓reduceDIte])
 · change 0 ≠ S.C.x2; linarith [XN (by norm_num [ZP] : (0 : ℝ) < ZP) S.C.xL]
 · exact S.C.m6.symm
 · exact S.C.m7
 · change S.C.yT * Z0 ≠ 0
   exact (Wc (XN (by norm_num [ZP]) S.C.yL)
    (by norm_num [Z0])).ne'
 · change S.t₀ * 1 ≠ S.t₀ * Z0; rw [XB]
   exact (mul_lt_of_lt_one_right (XL (by norm_num [ZQ]) S.ht₀_lo)
    (by norm_num [Z0])).ne.symm
private lemma vp.Vb (S : vp) (hp : vV S) [∀ j k, Decidable (S.ac j k)]
 (j : Fin S.Ks) (right : Bool) (xg : ℝ)
 (ak : xg = if right then S.xs[j.val + 1]'(by have := S.kA; omega)
  else S.xs[j.val]'(by have := S.kA; omega))
 (ys : List ℝ) (c : ys.Pairwise (· < ·)) (ab : Fin S.Lc → ℕ) (e : ∀ a, ab a < ys.length)
 (d : ∀ a : Fin S.Lc, ys[ab a]'(e a) = (S.gL j a.val).1 * xg + (S.gL j a.val).2) :
 (∑ k : Fin (S.Lc - 1), if S.ac j k then
  (if right then vf (S.pA j k.val true) (S.pA j (k.val + 1) true)
   else vf (S.pA j (k.val + 1) false) (S.pA j k.val false)) else 0) =
  ∑ r : Fin (ys.length - 1), if (∃ k : Fin (S.Lc - 1), S.ac j k ∧
   ab ⟨k.val, by have := hp.lG; omega⟩ ≤ r.val ∧
   r.val < ab ⟨k.val + 1, by have := hp.lG; omega⟩) then
   (if right then vf (pt xg (ys.getD r.val 0)) (pt xg (ys.getD (r.val + 1) 0))
    else vf (pt xg (ys.getD (r.val + 1) 0)) (pt xg (ys.getD r.val 0)))
   else 0 := by
 classical
 have l := S.kA; have q := hp.lG
 have al : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
  M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
 have g : xg ∈ Icc (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) := by
  rw [ak]; cases right <;> simp [al.le]
 have o : ∀ a b : Fin S.Lc, a.val ≤ b.val → ab a ≤ ab b := fun a b ad => by
  rcases W3 ad with he | hlt
  · rw [show a = b from Fin.ext he]
  · have hle : ys[ab a]'(e a) ≤ ys[ab b]'(e b) := by
     rw [d a, d b, hp.getL_eq j a.val a.isLt, hp.getL_eq j b.val b.isLt]
     exact (hp.slab_ord j (by rw [hp.slab_len]; exact a.isLt)
      (by rw [hp.slab_len]; exact b.isLt) hlt).2 xg g
    by_contra ae
    linarith [M0.mp c _ _ (e b) (e a) (by omega)]
 have p : ∀ k : Fin (S.Lc - 1), (if right then vf (S.pA j k.val true) (S.pA j (k.val + 1) true)
  else vf (S.pA j (k.val + 1) false) (S.pA j k.val false)) =
  ∑ r : Fin (ys.length - 1),
   if ab ⟨k.val, by omega⟩ ≤ r.val ∧ r.val < ab ⟨k.val + 1, by omega⟩ then
    (if right then vf (pt xg (ys.getD r.val 0)) (pt xg (ys.getD (r.val + 1) 0))
     else vf (pt xg (ys.getD (r.val + 1) 0)) (pt xg (ys.getD r.val 0)))
   else 0 := fun k => by
  have aa := vl (fun y => ve (pt xg y)) ys
   (o ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ k.val)) (e ⟨k.val + 1, by omega⟩)
  have hp1 : S.pA j k.val right = pt xg (ys[ab ⟨k.val, by omega⟩]'(e _)) := by
   simp only [vp.pA, ← ak, d ⟨k.val, by omega⟩]
  have ah : S.pA j (k.val + 1) right = pt xg (ys[ab ⟨k.val + 1, by omega⟩]'(e _)) := by
   simp only [vp.pA, ← ak, d ⟨k.val + 1, by omega⟩]
  have u : (∑ r ∈ Finset.Ico (ab ⟨k.val, by omega⟩) (ab ⟨k.val + 1, by omega⟩),
   (ve (pt xg (ys.getD (r + 1) 0)) - ve (pt xg (ys.getD r 0)))) =
   ∑ r : Fin (ys.length - 1),
    if ab ⟨k.val, by omega⟩ ≤ r.val ∧ r.val < ab ⟨k.val + 1, by omega⟩ then
     vf (pt xg (ys.getD r.val 0)) (pt xg (ys.getD (r.val + 1) 0)) else 0 := by
   symm; rw [← Finset.sum_filter]
   refine Finset.sum_nbij (fun r : Fin (ys.length - 1) => r.val)
    (fun r hr => mem_Ico.mpr (Mz.mp hr).2) (fun a _ b _ h => Fin.ext h) (fun rv aj => by
     simp only [Finset.mem_coe, mem_Ico] at aj; have := e ⟨k.val + 1, by omega⟩
     exact ⟨⟨rv, by omega⟩, Mz.mpr ⟨My _, aj⟩, rfl⟩)
    (fun _ _ => rfl)
  cases right
  · simp only [false_eq_true, ↓reduceIte]
    have v : vf (S.pA j (k.val + 1) false) (S.pA j k.val false) =
     -(ve (pt xg (ys[ab ⟨k.val + 1, by omega⟩]'(e _))) -
      ve (pt xg (ys[ab ⟨k.val, by omega⟩]'(e _)))) := by
     simp only [vf, hp1, ah]; ring
    rw [v, aa, u, ← Finset.sum_neg_distrib]
    refine MF rfl fun r _ => ?_
    split_ifs <;> simp only [vf, neg_zero, neg_sub]
  · simp only [↓reduceIte]; rw [vf, hp1, ah, aa, u]
 have i : ∀ k : Fin (S.Lc - 1), (if S.ac j k then
  (if right then vf (S.pA j k.val true) (S.pA j (k.val + 1) true)
   else vf (S.pA j (k.val + 1) false) (S.pA j k.val false)) else 0) =
  ∑ r : Fin (ys.length - 1), if S.ac j k ∧ ab ⟨k.val, by omega⟩ ≤ r.val ∧
   r.val < ab ⟨k.val + 1, by omega⟩ then
   (if right then vf (pt xg (ys.getD r.val 0)) (pt xg (ys.getD (r.val + 1) 0))
    else vf (pt xg (ys.getD (r.val + 1) 0)) (pt xg (ys.getD r.val 0)))
   else 0 := fun k => by
  by_cases h : S.ac j k
  · rw [if_pos h, p k]
    exact MF rfl fun r _ => by
     by_cases hr : ab ⟨k.val, by omega⟩ ≤ r.val ∧ r.val < ab ⟨k.val + 1, by omega⟩ <;>
      simp [h, hr]
  · rw [if_neg h]; symm; exact UM fun r _ => if_neg fun hc => h hc.1
 simp_rw [i]; rw [Finset.sum_comm]
 refine MF rfl fun r _ => ?_
 by_cases ag : ∃ k : Fin (S.Lc - 1), S.ac j k ∧
  ab ⟨k.val, by omega⟩ ≤ r.val ∧ r.val < ab ⟨k.val + 1, by omega⟩
 · have w := ag
   rcases ag with ⟨k0, af⟩
   rw [if_pos w, Finset.sum_eq_single k0]
   · rw [if_pos af]
   · intro k _ hne; rw [if_neg]; rintro ⟨_, ha, hb⟩; have := k.isLt; have := k0.isLt
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | ae
     · have := o ⟨k.val + 1, by omega⟩ ⟨k0.val, by omega⟩
        (show k.val + 1 ≤ k0.val by omega); omega
     · have := o ⟨k0.val + 1, by omega⟩ ⟨k.val, by omega⟩
        (show k0.val + 1 ≤ k.val by omega); omega
   · intro h; exact absurd (My k0) h
 · rw [if_neg ag]; exact UM fun k _ => if_neg fun hk => ag ⟨k, hk⟩
private lemma vp.Vc (S : vp) (hp : vV S) [∀ j k, Decidable (S.ac j k)] (g : Fin (S.Ks - 1)) :
 ∃ Lg : ℝ, 0 ≤ Lg ∧ -(143 / 100 : ℝ) * Lg ≤ ((∑ k : Fin (S.Lc - 1),
  if S.ac ⟨g.val, by have := S.kA; omega⟩ k then
   vf (S.pA ⟨g.val, by have := S.kA; omega⟩ k.val true)
    (S.pA ⟨g.val, by have := S.kA; omega⟩ (k.val + 1) true) else 0) +
  (∑ k : Fin (S.Lc - 1), if S.ac ⟨g.val + 1, by have := S.kA; omega⟩ k then
   vf (S.pA ⟨g.val + 1, by have := S.kA; omega⟩ (k.val + 1) false)
    (S.pA ⟨g.val + 1, by have := S.kA; omega⟩ k.val false) else 0)) ∧
  ofReal Lg ≤ H1 (S.vU ∩ {z | px z = S.xs[g.val + 1]'(by have := S.kA; omega)}) := by
 classical
 have aO := S.xN; have ax := S.kA; have az := S.kP; have aI := hp.lG
 let aG : Fin (S.Ks - 1) → Finset ℝ := fun g =>
  let xg := S.xs[g.val + 1]'(by omega)
  (S.vu.image fun l => l.1 * xg + l.2) ∪
   (univ.image fun r : Fin (5 + S.m) => py (S.vq r)) ∪
   (univ.image fun r : Fin (5 + S.m) => py (S.vr r))
 let av : Fin (S.Ks - 1) → List ℝ := fun g => (aG g).sort (· ≤ ·)
 let jL : Fin S.Ks := ⟨g.val, by omega⟩; let jR : Fin S.Ks := ⟨g.val + 1, by omega⟩
 let xg : ℝ := S.xs[g.val + 1]'(by omega); let ys := av g
 have q : ys.Pairwise (· < ·) := Zz (aG g); let M := ys.length - 1
 let bo : ℕ → ℝ := fun r => ys.getD r 0
 have e : ∀ (j : Fin S.Ks) (k : ℕ) (hk : k < S.Lc),
  ∃ (idx : ℕ) (h : idx < ys.length), ys[idx] = (S.gL j k).1 * xg + (S.gL j k).2 := by
  intro j k hk
  have hl : S.gL j k ∈ S.vu := by
   rw [hp.getL_eq j k hk]; exact (hp.slab_mem j _).mp (UY (by rw [hp.slab_len]; exact hk))
  have hy : (S.gL j k).1 * xg + (S.gL j k).2 ∈ ys := ((aG g).mem_sort (· ≤ ·)).mpr
   (MA _ (MA _ (Mi0 _ hl)))
  exact M1.mp hy
 choose j1 hidxL_lt hidxL_eq using fun k : Fin S.Lc => e jL k.val k.isLt
 choose j2 i3 i4 using fun k : Fin S.Lc => e jR k.val k.isLt
 let bm : Fin M → Prop := fun r =>
  ∃ k : Fin (S.Lc - 1), S.ac jL k ∧
   j1 ⟨k.val, by omega⟩ ≤ r.val ∧ r.val < j1 ⟨k.val + 1, by omega⟩
 let bn : Fin M → Prop := fun r =>
  ∃ k : Fin (S.Lc - 1), S.ac jR k ∧
   j2 ⟨k.val, by omega⟩ ≤ r.val ∧ r.val < j2 ⟨k.val + 1, by omega⟩
 let aF : Fin M → Prop := fun r => (bm r ∧ ¬ bn r) ∨ (bn r ∧ ¬ bm r)
 let vS : Fin M → Set PL := fun r => openSegment ℝ (pt xg (bo r.val)) (pt xg (bo (r.val + 1)))
 have aB : (∑ k : Fin (S.Lc - 1), if S.ac jL k
  then vf (S.pA jL k.val true) (S.pA jL (k.val + 1) true) else 0) =
  ∑ r : Fin M, if bm r then vf (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) else 0 := by
  simpa only [↓reduceIte] using S.Vb hp jL true xg rfl ys q j1 hidxL_lt hidxL_eq
 have aC : (∑ k : Fin (S.Lc - 1), if S.ac jR k
  then vf (S.pA jR (k.val + 1) false) (S.pA jR k.val false) else 0) =
  ∑ r : Fin M, if bn r then vf (pt xg (bo (r.val + 1))) (pt xg (bo r.val)) else 0 := by
  simpa only [false_eq_true, ↓reduceIte] using S.Vb hp jR false xg rfl ys q j2 i3 i4
 have i : ∀ r : Fin M, aF r →
  segment ℝ (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) ⊆ closure S.U ∧
   vS r ⊆ S.vU ∩ {z | px z = xg} := by
  intro r bd
  have a6 : r.val < ys.length := by omega
  have a7 : r.val + 1 < ys.length := by omega
  have aD : bo r.val < bo (r.val + 1) := by
   simp only [bo, Zs ys 0 a6, Zs ys 0 a7]; exact M0.mp q r.val (r.val + 1) a6 a7 (by omega)
  have aq : ∀ y : ℝ, bo r.val < y → y < bo (r.val + 1) → y ∉ aG g := by
   intro y hy1 bf aQ
   rcases M1.mp (((aG g).mem_sort (· ≤ ·)).mpr aQ) with
    ⟨idx, aK, rfl⟩
   simp only [bo, Zs ys 0 a6, Zs ys 0 a7] at hy1 bf
   by_cases hle : idx ≤ r.val
   · rcases W3 hle with rfl | hlt
     · exact K30 _ hy1
     · linarith [M0.mp q idx r.val aK a6 hlt]
   · have hge : r.val + 1 ≤ idx := by omega
     rcases W3 hge with rfl | hlt
     · exact K30 _ bf
     · linarith [M0.mp q (r.val + 1) idx a7 aK hlt]
  have v : segment ℝ (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) ⊆ closure S.U := by
   have ah : ∀ (k : Fin (S.Lc - 1)) (j : Fin S.Ks)
    (hsub_y : (S.gL j k.val).1 * xg + (S.gL j k.val).2 ≤ bo r.val ∧
     bo (r.val + 1) ≤ (S.gL j (k.val + 1)).1 * xg + (S.gL j (k.val + 1)).2),
    segment ℝ (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) ⊆
     segment ℝ (pt xg ((S.gL j k.val).1 * xg + (S.gL j k.val).2))
      (pt xg ((S.gL j (k.val + 1)).1 * xg + (S.gL j (k.val + 1)).2)) := by
    intro k j ⟨h1, h2⟩
    refine Zx ⟨?_, ?_⟩
    · let d := (S.gL j (k.val + 1)).1 * xg + (S.gL j (k.val + 1)).2 -
       ((S.gL j k.val).1 * xg + (S.gL j k.val).2)
      have hd : 0 < d := by simp only [d]; linarith
      let t := (bo r.val - ((S.gL j k.val).1 * xg + (S.gL j k.val).2)) / d
      refine Zw.mpr ⟨t, ⟨Wa (by linarith) hd.le,
       (WW hd).mpr (by simp only [d]; linarith)⟩, ?_⟩
      apply za
      · simp; ring
      · simp only [zf, zl, J, t]; have := hd.ne'; field_simp; simp [d]; ring
    · let d := (S.gL j (k.val + 1)).1 * xg + (S.gL j (k.val + 1)).2 -
       ((S.gL j k.val).1 * xg + (S.gL j k.val).2)
      have hd : 0 < d := by simp only [d]; linarith
      let t := (bo (r.val + 1) - ((S.gL j k.val).1 * xg + (S.gL j k.val).2)) / d
      refine Zw.mpr ⟨t, ⟨Wa (by linarith) hd.le,
       (WW hd).mpr (by simp only [d]; linarith)⟩, ?_⟩
      apply za
      · simp; ring
      · simp only [zf, zl, J, t]; have := hd.ne'; field_simp; simp [d]; ring
   rcases bd with ⟨⟨k, aW, hk1, hk2⟩, _⟩ | ⟨⟨k, aW, hk1, hk2⟩, _⟩
   · have h1 : ys[j1 ⟨k.val, by omega⟩]'(hidxL_lt _) ≤ bo r.val := by
      rw [show bo r.val = ys[r.val] from Zs ys 0 a6]
      rcases W3 hk1 with he | hlt
      · simp [he]
      · exact (M0.mp q _ _ (hidxL_lt _) a6 hlt).le
     have h2 : bo (r.val + 1) ≤ ys[j1 ⟨k.val + 1, by omega⟩]'(hidxL_lt _) := by
      rw [show bo (r.val + 1) = ys[r.val + 1] from Zs ys 0 a7]
      have hle : r.val + 1 ≤ j1 ⟨k.val + 1, by omega⟩ := by omega
      rcases W3 hle with he | hlt
      · simp [he]
      · exact (M0.mp q _ _ a7 (hidxL_lt _) hlt).le
     rw [hidxL_eq] at h1 h2
     exact fun z hz => hp.corn_cl jL k aW z
      (Or.inr (by simpa [jL, xg] using ah k jL ⟨h1, h2⟩ hz))
   · have h1 : ys[j2 ⟨k.val, by omega⟩]'(i3 _) ≤ bo r.val := by
      rw [show bo r.val = ys[r.val] from Zs ys 0 a6]
      rcases W3 hk1 with he | hlt
      · simp [he]
      · exact (M0.mp q _ _ (i3 _) a6 hlt).le
     have h2 : bo (r.val + 1) ≤ ys[j2 ⟨k.val + 1, by omega⟩]'(i3 _) := by
      rw [show bo (r.val + 1) = ys[r.val + 1] from Zs ys 0 a7]
      have hle : r.val + 1 ≤ j2 ⟨k.val + 1, by omega⟩ := by omega
      rcases W3 hle with he | hlt
      · simp [he]
      · exact (M0.mp q _ _ a7 (i3 _) hlt).le
     rw [i4] at h1 h2
     exact fun z hz => hp.corn_cl jR k aW z
      (Or.inl (Or.inr (by simpa [jR, xg] using ah k jR ⟨h1, h2⟩ hz)))
  refine ⟨v, fun z hz => ?_⟩
  have bj : px z = xg := by rcases Zv.mp hz with ⟨s, _, rfl⟩; simp; ring
  have bk : bo r.val < py z ∧ py z < bo (r.val + 1) := by
   rcases Zv.mp hz with ⟨s, ⟨a9, ba⟩, rfl⟩
   simp only [zf, zl, J]; exact ⟨by nlinarith, by nlinarith⟩
  have aS : z ∈ closure S.U := v (M9 _ _ hz)
  have hznU : z ∉ S.U := by
   intro bg
   rcases Wr.mp hp.U_open z bg with ⟨ε, hε, hεU⟩
   have ay : ∀ (j : Fin S.Ks) (dirSign : ℝ), (dirSign = -1 ∧ j = jL ∨ dirSign = 1 ∧ j = jR) →
    (∀ k : Fin (S.Lc - 1), (S.gL j k.val).1 * xg + (S.gL j k.val).2 < py z →
     py z < (S.gL j (k.val + 1)).1 * xg + (S.gL j (k.val + 1)).2 →
     ¬ S.ac j k) → False := by
    intro j ds aY ae; have aj := (hp.Q_box z (hp.clU_sub z aS).1).2.2
    have af : ∀ a : Fin S.Lc, (S.gL j a.val).1 * xg + (S.gL j a.val).2 ≠ py z := by
     intro a heq
     have hl : S.gL j a.val ∈ S.vu := by
      rw [hp.getL_eq j a.val a.isLt]
      exact (hp.slab_mem j _).mp (UY (by rw [hp.slab_len]; exact a.isLt))
     exact aq (py z) bk.1 bk.2 (heq ▸ MA _ (MA _ (Mi0 _ hl)))
    let bl : Finset (Fin S.Lc) :=
     univ.filter fun a => (S.gL j a.val).1 * xg + (S.gL j a.val).2 < py z
    have ad : bl.Nonempty := by
     rcases M1.mp ((hp.slab_mem j (0, -1)).mpr (by simp [vp.vu])) with
      ⟨idx, aK, heq⟩
     refine ⟨⟨idx, by rw [← hp.slab_len j]; exact aK⟩, Mz.mpr ⟨My _, ?_⟩⟩
     rw [hp.getL_eq j idx (by rw [← hp.slab_len j]; exact aK), heq]; linarith
    let a0 := bl.max' ad
    have am : (S.gL j a0.val).1 * xg + (S.gL j a0.val).2 < py z := (Mz.mp (bl.max'_mem ad)).2
    have u : a0.val < S.Lc - 1 := by
     rcases M1.mp ((hp.slab_mem j (0, 1)).mpr (by simp [vp.vu])) with
      ⟨idx, aK, heq⟩
     have ab : idx < S.Lc := by rw [← hp.slab_len j]; exact aK
     by_contra hge
     have al : a0.val = S.Lc - 1 := by omega
     have hle : (1 : ℝ) ≤ (S.gL j a0.val).1 * xg + (S.gL j a0.val).2 := by
      have h1 : ((0 : ℝ), (1 : ℝ)).1 * xg + ((0 : ℝ), (1 : ℝ)).2 = 1 := by norm_num
      rw [← h1, ← heq, al, hp.getL_eq j (S.Lc - 1) (by omega)]
      by_cases he : idx = S.Lc - 1
      · subst he; exact le_rfl
      · have ar : xg ∈ Icc (S.xs[j.val]'(by omega)) (S.xs[j.val + 1]'(by omega)) := by
         rcases aY with ⟨_, rfl⟩ | ⟨_, rfl⟩
         · exact ⟨(M0.mp S.vz g.val (g.val + 1) (by omega) (by omega) (by omega)).le, le_rfl⟩
         · exact ⟨le_rfl, (M0.mp S.vz (g.val + 1)
            (g.val + 2) (by omega) (by omega) (by omega)).le⟩
        exact (hp.slab_ord j aK (by rw [hp.slab_len]; omega) (by omega)).2 xg ar
     linarith
    have an : py z < (S.gL j (a0.val + 1)).1 * xg + (S.gL j (a0.val + 1)).2 := by
     by_contra hle
     have aP : (S.gL j (a0.val + 1)).1 * xg + (S.gL j (a0.val + 1)).2 < py z :=
      UD (UG.mp hle) (af ⟨a0.val + 1, by omega⟩)
     have : (⟨a0.val + 1, by omega⟩ : Fin S.Lc) ≤ a0 := bl.le_max' _ (Mz.mpr ⟨My _, aP⟩)
     exact (by omega : ¬ a0.val + 1 ≤ a0.val) this
    let k0 : Fin (S.Lc - 1) := ⟨a0.val, u⟩; have aR : ¬ S.ac j k0 := ae k0 am an
    have ag : IsOpen {x : ℝ | S.xs[j.val]'(by omega) < x ∧ x < S.xs[j.val + 1]'(by omega) ∧
     (S.gL j k0.val).1 * x + (S.gL j k0.val).2 < py z ∧
     py z < (S.gL j (k0.val + 1)).1 * x + (S.gL j (k0.val + 1)).2} :=
     (isOpen_lt W2 WH).inter <| (isOpen_lt WH W2).inter <| (isOpen_lt ((W2.mul WH).add W2)
      W2).inter
      (isOpen_lt W2 ((W2.mul WH).add W2))
    let _ := ag
    have o : ContinuousAt (fun x => (S.gL j k0.val).1 * x + (S.gL j k0.val).2) xg :=
     ((W2.mul WH).add W2).continuousAt
    have p : ContinuousAt (fun x => (S.gL j (k0.val + 1)).1 * x + (S.gL j (k0.val + 1)).2) xg :=
     ((W2.mul WH).add W2).continuousAt
    rcases continuousAt_iff.mp o _ (Wf.mpr am) with ⟨δ1, hδ1, h1⟩
    rcases continuousAt_iff.mp p _ (Wf.mpr an) with ⟨δ2, hδ2, h2⟩
    have ao : 0 < if ds = -1 then xg - S.xs[j.val]'(by omega)
     else S.xs[j.val + 1]'(by omega) - xg := by
     rcases aY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
     · simp only [↓reduceIte, jL, xg, Wf]
       exact M0.mp S.vz g.val (g.val + 1) (by omega) (by omega) (by omega)
     · simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte, jR, xg, Wf]
       exact M0.mp S.vz (g.val + 1) (g.val + 2) (by omega) (by omega) (by omega)
    let δ := min (min (ε / 2) (min (δ1 / 2) (δ2 / 2)))
     ((if ds = -1 then xg - S.xs[j.val]'(by omega) else S.xs[j.val + 1]'(by omega) - xg) / 2)
    have hδ : 0 < δ := lt_min (lt_min (Hp0 hε) (lt_min (Hp0 hδ1) (Hp0 hδ2)))
     (Hp0 ao)
    let x' := xg + ds * δ
    have aa : |ds| = 1 := by rcases aY with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    have a1 : dist x' xg = δ := by simp [x', aa, XH hδ]
    have aL := h1 (show dist x' xg < δ1 by
     rw [a1]; exact Ma ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (half_lt_self hδ1))
    have aM := h2 (show dist x' xg < δ2 by
     rw [a1]; exact Ma ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (half_lt_self hδ2))
    rw [WD] at aL aM; let w := pt x' (py z)
    have hwt : w ∈ S.vK j k0 := by
     refine ⟨?_, ?_, ?_, ?_⟩
     · rcases aY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · have hδle : δ ≤ (xg - S.xs[jL.val]) / 2 := by
          have h : δ ≤ (if (-1 : ℝ) = -1 then xg - S.xs[jL.val]
           else S.xs[jL.val + 1] - xg) / 2 := min_le_right _ _
          rwa [if_pos rfl] at h
         simp only [w, x', Z]; linarith
       · simp only [w, x', Z, jR, xg]; linarith
     · rcases aY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · simp only [w, x', Z, jL, xg]; linarith
       · have hδle : δ ≤ (S.xs[jR.val + 1] - xg) / 2 := by
          have h : δ ≤ (if (1 : ℝ) = -1 then xg - S.xs[jR.val]
           else S.xs[jR.val + 1] - xg) / 2 := min_le_right _ _
          rwa [if_neg (show (1 : ℝ) ≠ -1 by norm_num)] at h
         simp only [w, x', Z]; linarith
     · simp only [w, Z, J]; linarith [(abs_lt.mp aL).2]
     · simp only [w, Z, J]; linarith [(abs_lt.mp aM).1]
    have be : w ∈ S.U := hεU (by
     rw [Wq]
     have aZ : dist w z = δ := by
      refine (UB XQ hδ.le).mp ?_
      rw [zr]; simp [w, bj, x', mul_pow, show ds ^ 2 = 1 by
       rcases aY with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num]
     rw [aZ]; exact Ma ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε))
    exact M3.mp (((hp.trap_dich j k0).resolve_left fun _h => aR _h.1).2) hwt be
   rcases bd with ⟨_, a5⟩ | ⟨_, a4⟩
   · refine ay jR 1 (Or.inr ⟨rfl, rfl⟩) fun k hk1 hk2 aW => a5 ⟨k, aW, ?_, ?_⟩
     · rw [← i4 ⟨k.val, by omega⟩] at hk1
       by_contra a2
       have hle : r.val + 1 ≤ j2 ⟨k.val, by omega⟩ := by omega
       have : bo (r.val + 1) ≤ ys[j2 ⟨k.val, by omega⟩]'(i3 _) := by
        rw [show bo (r.val + 1) = ys[r.val + 1] from Zs ys 0 a7]
        rcases W3 hle with he | hlt
        · simp [he]
        · exact (M0.mp q _ _ a7 (i3 _) hlt).le
       linarith
     · rw [← i4 ⟨k.val + 1, by omega⟩] at hk2
       by_contra hle
       have aN : j2 ⟨k.val + 1, by omega⟩ ≤ r.val := by omega
       have : ys[j2 ⟨k.val + 1, by omega⟩]'(i3 _) ≤ bo r.val := by
        rw [show bo r.val = ys[r.val] from Zs ys 0 a6]
        rcases W3 aN with he | hlt
        · simp [he]
        · exact (M0.mp q _ _ (i3 _) a6 hlt).le
       linarith
   · refine ay jL (-1) (Or.inl ⟨rfl, rfl⟩) fun k hk1 hk2 aW => a4 ⟨k, aW, ?_, ?_⟩
     · rw [← hidxL_eq ⟨k.val, by omega⟩] at hk1
       by_contra a2
       have hle : r.val + 1 ≤ j1 ⟨k.val, by omega⟩ := by omega
       have : bo (r.val + 1) ≤ ys[j1 ⟨k.val, by omega⟩]'(hidxL_lt _) := by
        rw [show bo (r.val + 1) = ys[r.val + 1] from Zs ys 0 a7]
        rcases W3 hle with he | hlt
        · simp [he]
        · exact (M0.mp q _ _ a7 (hidxL_lt _) hlt).le
       linarith
     · rw [← hidxL_eq ⟨k.val + 1, by omega⟩] at hk2
       by_contra hle
       have aN : j1 ⟨k.val + 1, by omega⟩ ≤ r.val := by omega
       have : ys[j1 ⟨k.val + 1, by omega⟩]'(hidxL_lt _) ≤ bo r.val := by
        rw [show bo r.val = ys[r.val] from Zs ys 0 a6]
        rcases W3 aN with he | hlt
        · simp [he]
        · exact (M0.mp q _ _ (hidxL_lt _) a6 hlt).le
       linarith
  have c : ∀ s : Fin (5 + S.m), px (S.vq s) ≠ px (S.vr s) →
   z ∉ segment ℝ (S.vq s) (S.vr s) := by
   intro s hne bi
   rcases hp.seg_line s bi with ⟨h, _⟩ | ⟨l, hl, _, a3⟩
   · exact hne h
   · rw [bj] at a3; exact aq (py z) bk.1 bk.2 (a3 ▸ MA _ (MA _ (Mi0 _ hl)))
  have ak := S.Va
  rcases hp.frU_sub z ⟨aS, fun hi => hznU (Mg hi)⟩ with ⟨s, bi⟩
  have bb : 5 ≤ s.val := by by_contra hlt; exact c s (ak s (by omega)) bi
  have hzfP : z ∈ frontier S.P := S.pF0 ▸ M2.mpr ⟨⟨s.val - 5, by omega⟩, S.v9 s bb ▸ bi⟩
  have ⟨hzQ, hzell, _⟩ := hp.clU_sub z aS
  have aT : z ∈ interior S.Q := by
   by_contra hni
   rcases hp.Q_fr_segs z ⟨Mi hzQ, hni⟩ with ⟨sq, bc, aU⟩
   exact c sq (ak sq (by omega)) aU
  have au : S.t₀ < Q0 z := UD hzell fun heq => by
   have : z ∈ Q6 S.t₀ := hp.slice_eq ▸ ⟨hzQ, heq.symm⟩
   have aH : 4 < (5 + S.m) := by omega
   exact c ⟨4, aH⟩ (ak ⟨4, aH⟩ (show (4 : ℕ) < 5 by omega))
    (by simpa [vp.vq, vp.vr, Q6] using this)
  exact ⟨⟨hzfP, aT, au⟩, bj⟩
 let Lg : ℝ := ∑ r : Fin M, if aF r then dist (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) else 0
 have hLg_nn : 0 ≤ Lg := MG fun r _ => by
  by_cases h : aF r
  · rw [if_pos h]; exact XQ
  · rw [if_neg h]
 refine ⟨Lg, hLg_nn, ?_, ?_⟩
 · have aw : ((∑ k : Fin (S.Lc - 1), if S.ac ⟨g.val, by omega⟩ k then
    vf (S.pA ⟨g.val, by omega⟩ k.val true)
     (S.pA ⟨g.val, by omega⟩ (k.val + 1) true) else 0) +
    (∑ k : Fin (S.Lc - 1), if S.ac ⟨g.val + 1, by omega⟩ k then
     vf (S.pA ⟨g.val + 1, by omega⟩ (k.val + 1) false)
      (S.pA ⟨g.val + 1, by omega⟩ k.val false) else 0)) =
    ((∑ k : Fin (S.Lc - 1), if S.ac jL k then
     vf (S.pA jL k.val true) (S.pA jL (k.val + 1) true) else 0) +
     (∑ k : Fin (S.Lc - 1), if S.ac jR k then
      vf (S.pA jR (k.val + 1) false) (S.pA jR k.val false) else 0)) := by
    rfl
   rw [aw, aB, aC, ← MI]; simp only [Lg, MH]
   refine ME fun r _ => ?_
   by_cases hL : bm r <;> by_cases hR : bn r
   · have hnd : ¬ aF r := by simp [aF, hL, hR]
     simp [hL, hR, hnd, vf]
   · have bd : aF r := Or.inl ⟨hL, hR⟩; have aX := (i r bd).1
     have aJ := vi (fun z hz => XL (by norm_num) (hp.cX z (aX hz)).1)
      (fun z hz => (hp.cX z (aX hz)).2)
     simp only [if_pos hL, if_neg hR, if_pos bd, XD, neg_mul]; exact neg_le_of_abs_le aJ
   · have bd : aF r := Or.inr ⟨hR, hL⟩; have aX := (i r bd).1
     have aJ := vi (fun z hz => XL (by norm_num) (hp.cX z (aX hz)).1)
      (fun z hz => (hp.cX z (aX hz)).2)
     simp only [if_neg hL, if_pos hR, if_pos bd, XE, neg_mul]
     have : vf (pt xg (bo (r.val + 1))) (pt xg (bo r.val)) =
      -vf (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) := by simp [vf]
     rw [this]; linarith [(abs_le.mp aJ).2]
   · have hnd : ¬ aF r := by simp [aF, hL, hR]
     simp [hL, hR, hnd]
 · rw [K05 fun r _ => by split_ifs <;> positivity]
   have aw : (∑ r : Fin M, ofReal
    (if aF r then dist (pt xg (bo r.val)) (pt xg (bo (r.val + 1))) else 0)) =
    H1 (⋃ r : Fin M, if aF r then vS r else ∅) := by
    rw [measure_iUnion, tsum_fintype]
    · refine MF rfl fun r _ => ?_
      by_cases h : aF r
      · simp [h, vS, ZD]
      · simp [h]
    · intro r₁ r₂ hne; change Disjoint (if aF r₁ then vS r₁ else ∅) (if aF r₂ then vS r₂ else ∅)
      by_cases h1 : aF r₁ <;> by_cases h2 : aF r₂ <;> simp only [h1, h2, ↓reduceIte]
      any_goals simp
      rw [M3]; intro z hz1 hz2
      have aE : ∀ (r : Fin (ys.length - 1)), z ∈ vS r →
       bo r.val < py z ∧ py z < bo (r.val + 1) := fun r bh => by
       have a7 : r.val + 1 < ys.length := by have := r.isLt; omega
       have a6 : r.val < ys.length := by omega
       rcases Zv.mp bh with ⟨s, ⟨a9, ba⟩, rfl⟩
       have hlt : bo r.val < bo (r.val + 1) := by
        simp only [bo, Zs ys 0 a6, Zs ys 0 a7]; exact M0.mp q _ _ a6 a7 (Nat.lt_succ_self _)
       simp only [zf, zl, J]
       exact ⟨by linarith [Wc a9 (Wf.mpr hlt)],
        by linarith [Wc (Wf.mpr ba) (Wf.mpr hlt)]⟩
      have hy1 := aE r₁ hz1; have bf := aE r₂ hz2
      have aA : ∀ a b : ℕ, a ≤ b → b < ys.length → bo a ≤ bo b := fun a b aV hb => by
       have ha : a < ys.length := Nat.lt_of_le_of_lt aV hb
       rw [show bo a = ys[a]'ha from Zs ys 0 ha, show bo b = ys[b]'hb from Zs ys 0 hb]
       rcases W3 aV with rfl | hl
       · exact le_rfl
       · exact (M0.mp q a b ha hb hl).le
      have a7 : r₁.val + 1 < ys.length := by have := r₁.isLt; omega
      have a8 : r₂.val + 1 < ys.length := by have := r₂.isLt; omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | a2
      · linarith [aA (r₁.val + 1) r₂.val hlt (by omega)]
      · linarith [aA (r₂.val + 1) r₁.val a2 (by omega)]
    · intro r; by_cases h : aF r
      · rw [if_pos h]; exact ZE _ _
      · simp [h]
   rw [aw]
   refine Mc (Set.iUnion_subset fun r => ?_)
   by_cases h : aF r
   · rw [if_pos h]; exact (i r h).2
   · simp [h]
private lemma vp.Vd (S : vp) (hp : vV S) : ∃ vIntLen : ℝ, 0 ≤ vIntLen ∧
 -(143 / 100 : ℝ) * vIntLen ≤ S.vO ∧
 ofReal vIntLen ≤ H1 (S.vU ∩ {z | ∃ g : Fin (S.Ks - 1),
  px z = S.xs[g.val + 1]'(by have := S.kA; omega)}) := by
 classical
 have q := S.xN; have h := S.kA; have i := S.kP; have p := hp.lG
 have b : S.vO = ∑ g : Fin (S.Ks - 1), ((∑ k : Fin (S.Lc - 1), if S.ac ⟨g.val, by omega⟩ k
  then vf (S.pA ⟨g.val, by omega⟩ k.val true)
   (S.pA ⟨g.val, by omega⟩ (k.val + 1) true) else 0) +
  (∑ k : Fin (S.Lc - 1), if S.ac ⟨g.val + 1, by omega⟩ k
   then vf (S.pA ⟨g.val + 1, by omega⟩ (k.val + 1) false)
    (S.pA ⟨g.val + 1, by omega⟩ k.val false) else 0)) := by
  simp only [vp.vO]
  have d : ∀ j : Fin S.Ks, (∑ k : Fin (S.Lc - 1), if S.ac j k then
   vf (S.pA j k.val true) (S.pA j (k.val + 1) true) +
    vf (S.pA j (k.val + 1) false) (S.pA j k.val false) else 0) =
   (∑ k : Fin (S.Lc - 1), if S.ac j k then
    vf (S.pA j k.val true) (S.pA j (k.val + 1) true) else 0) +
   (∑ k : Fin (S.Lc - 1), if S.ac j k then
    vf (S.pA j (k.val + 1) false) (S.pA j k.val false) else 0) := fun j => by
   rw [← MI]
   refine MF rfl fun k _ => ?_; split_ifs <;> simp
  simp_rw [d, MI]; congr 1
  · exact v7 i _ (by simp [hp.not_right])
  · exact v8 i _ (by simp [hp.not_left])
 let o : Fin (S.Ks - 1) → Finset ℝ := fun g =>
  let xg := S.xs[g.val + 1]'(by omega)
  (S.vu.image fun l => l.1 * xg + l.2) ∪
   (univ.image fun r : Fin (5 + S.m) => py (S.vq r)) ∪
   (univ.image fun r : Fin (5 + S.m) => py (S.vr r))
 let e : Fin (S.Ks - 1) → List ℝ := fun g => (o g).sort (· ≤ ·)
 choose Lg hLg_nn hLg_le hLg_H1 using fun g => S.Vc hp g
 refine ⟨∑ g, Lg g, MG fun g _ => hLg_nn g, ?_, ?_⟩
 · rw [b, MH]; exact ME fun g _ => hLg_le g
 · rw [K05 fun g _ => hLg_nn g]
   calc (∑ g : Fin (S.Ks - 1), ofReal (Lg g))
       ≤ ∑ g : Fin (S.Ks - 1), H1 (S.vU ∩ {z | px z = S.xs[g.val + 1]'(by omega)}) :=
         ME fun g _ => hLg_H1 g
     _ = H1 (⋃ g : Fin (S.Ks - 1), S.vU ∩ {z | px z = S.xs[g.val + 1]'(by omega)}) := by
         symm
         refine (measure_iUnion ?_ ?_).trans (tsum_fintype _)
         · intro g₁ g₂ hne
           refine M3.mpr fun z hz1 hz2 => ?_
           have v : S.xs[g₁.val + 1]'(by omega) = S.xs[g₂.val + 1]'(by omega) :=
             hz1.2.symm.trans hz2.2
           rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | u
           · linarith [M0.mp S.vz (g₁.val + 1) (g₂.val + 1) (by omega) (by omega) (by omega)]
           · linarith [M0.mp S.vz (g₂.val + 1) (g₁.val + 1) (by omega) (by omega) (by omega)]
         · intro g
           have c : MeasurableSet S.vU := fM.inter (Wg.measurableSet.inter
                 (isOpen_lt W2 hp.cont_ell).measurableSet)
           exact c.inter (isClosed_eq zm W2).measurableSet
     _ ≤ H1 (S.vU ∩ {z | ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)}) :=
         Mc (Set.iUnion_subset fun g z hz => ⟨hz.1, g, hz.2⟩)
private lemma harmonic_quad_calibration (C : vn) {t₀ : ℝ} (ht₀_lo : ZQ < t₀) (ht₀_hi : t₀ < ZP)
 {P : Set PL} (pC : IsClosed P)
 {m : ℕ} (pS qS : Fin m → PL) (pF0 : frontier P = ⋃ i, segment ℝ (pS i) (qS i))
 (hslice : Q7 t₀ ⊆ interior P) (dO : Disjoint (interior P)
  (openSegment ℝ C.vB C.vM ∪ openSegment ℝ C.vM C.vT))
 (aR : H1 (frontier P ∩ (interior C.rg ∩ {z | t₀ < Q0 z})) < ⊤) :
 (H1 (openSegment ℝ C.vB C.vM \ frontier P)).toReal +
  (H1 (openSegment ℝ C.vM C.vT \ frontier P)).toReal ≤ (3 / 2 : ℝ) *
   (H1 (frontier P ∩ (interior C.rg ∩ {z | t₀ < Q0 z}))).toReal := by
 classical
 let S : vp := ⟨C, t₀, ht₀_lo, ht₀_hi, P, pC, m, pS, qS, pF0, hslice, dO⟩
 have hp : vV S := S.v2; have aV := S.xN; have aH := S.kA; have aI := S.kP; have aP := hp.lG
 change (H1 (S.vQ \ frontier S.P)).toReal + (H1 (S.vR \ frontier S.P)).toReal ≤
  (3 / 2 : ℝ) * (H1 S.vU).toReal
 change H1 S.vU < ⊤ at aR
 rcases S.v3 hp with ⟨ab, ae⟩
 have c : S.vN + S.vO = 0 := by
  have aB : S.vN = ∑ j : Fin S.Ks, ∑ k : Fin (S.Lc - 1), if S.ac j k then
   vf (S.pA j k.val false) (S.pA j k.val true) +
    vf (S.pA j (k.val + 1) true) (S.pA j (k.val + 1) false)
   else 0 := by
   simp only [vp.vN]
   refine MF rfl fun j _ => ?_
   have aJ : ∀ i : Fin S.Lc, (
    let au : Prop := if h : 0 < i.val ∧ i.val - 1 < S.Lc - 1
     then S.ac j ⟨i.val - 1, h.2⟩ else False
    let ar : Prop := if h : i.val < S.Lc - 1 then S.ac j ⟨i.val, h⟩ else False
    if ar ∧ ¬ au then vf (S.pA j i.val false) (S.pA j i.val true)
    else if au ∧ ¬ ar then vf (S.pA j i.val true) (S.pA j i.val false)
    else 0) =
    (if h : i.val < S.Lc - 1 then
     if S.ac j ⟨i.val, h⟩ then vf (S.pA j i.val false) (S.pA j i.val true) else 0
     else 0) +
    (if h : 0 < i.val ∧ i.val - 1 < S.Lc - 1 then
     if S.ac j ⟨i.val - 1, h.2⟩ then vf (S.pA j i.val true) (S.pA j i.val false) else 0
     else 0) := by
    intro i
    by_cases h1 : 0 < i.val ∧ i.val - 1 < S.Lc - 1 <;>
     by_cases h2 : i.val < S.Lc - 1 <;>
      simp only [dif_pos, dif_neg, h1, h2, not_false_eq_true]
    · by_cases ha : S.ac j ⟨i.val, h2⟩ <;> by_cases hb : S.ac j ⟨i.val - 1, h1.2⟩ <;>
       simp [ha, hb, vf]
    · by_cases hb : S.ac j ⟨i.val - 1, h1.2⟩ <;> simp [hb]
    · by_cases ha : S.ac j ⟨i.val, h2⟩ <;> simp [ha]
    · simp
   simp_rw [aJ, MI]
   have ba : (∑ i : Fin S.Lc, if h : i.val < S.Lc - 1 then
    if S.ac j ⟨i.val, h⟩ then vf (S.pA j i.val false) (S.pA j i.val true) else 0
    else 0) =
    ∑ k : Fin (S.Lc - 1),
     if S.ac j k then vf (S.pA j k.val false) (S.pA j k.val true) else 0 := by
    rw [v7 (by omega) _ (by simp)]
    exact MF rfl fun k _ => by simp [k.isLt]
   have bb : (∑ i : Fin S.Lc, if h : 0 < i.val ∧ i.val - 1 < S.Lc - 1 then
    if S.ac j ⟨i.val - 1, h.2⟩ then vf (S.pA j i.val true) (S.pA j i.val false) else 0
    else 0) =
    ∑ k : Fin (S.Lc - 1),
     if S.ac j k then vf (S.pA j (k.val + 1) true) (S.pA j (k.val + 1) false)
     else 0 := by
    rw [v8 (by omega) _ (by simp)]
    refine MF rfl fun k _ => ?_
    have hk : 0 < k.val + 1 ∧ k.val < S.Lc - 1 := ⟨by omega, k.isLt⟩; simp [hk]
   rw [ba, bb, ← MI]
   refine MF rfl fun k _ => ?_
   by_cases h : S.ac j k <;> simp [h]
  simp only [vp.vO]; rw [aB, ← MI]
  refine UM fun j _ => ?_
  rw [← MI]
  refine UM fun k _ => ?_
  by_cases h : S.ac j k <;> simp only [h, ↓reduceIte, XD, vf]
  ring
 rcases S.Vd hp with ⟨vIntLen, aM, aL, aK⟩
 let ah : ℝ := ∑ j : Fin S.Ks, ∑ i : Fin S.Lc,
  if S.oN j i then dist (S.pA j i.val false) (S.pA j i.val true) else 0
 let ag : ℝ := ∑ j : Fin S.Ks, ∑ i : Fin S.Lc,
  if S.iN0 j i then dist (S.pA j i.val false) (S.pA j i.val true) else 0
 have aC : (24 / 25 : ℝ) * ah - (143 / 100 : ℝ) * ag ≤ S.vN := by
  simp only [ah, ag, MH, ← UO, vp.vN]
  refine ME fun j _ => ME fun i _ => ?_
  have h := S.v6 hp j i; simp only [mul_ite, mul_zero]
  rwa [← ite_congr rfl (fun _ => rfl) (fun _ => rfl),
   ← ite_congr rfl (fun _ => rfl) (fun _ => rfl),
   ← ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))]
 have d : (24 / 25 : ℝ) * ah ≤ (143 / 100 : ℝ) * (ag + vIntLen) := by linarith [c, aC, aL]
 have ad : Pairwise fun p₁ p₂ : Fin S.Ks × Fin S.Lc =>
  Disjoint (S.nS p₁.1 p₁.2) (S.nS p₂.1 p₂.2) := by
  intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ hne; rw [M3]; intro z hz1 hz2
  have aN : ∀ (j : Fin S.Ks) (i : Fin S.Lc), z ∈ S.nS j i →
   S.xs[j.val]'(by omega) < px z ∧ px z < S.xs[j.val + 1]'(by omega) ∧
    py z = (S.gL j i.val).1 * px z + (S.gL j i.val).2 := fun j i hz => by
   have bf : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
    M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
   rcases Zv.mp hz with ⟨s, ⟨a9, ba⟩, rfl⟩
   simp only [vp.pA, ze, zf, zk, zl, Z, J, false_eq_true, ↓reduceIte]
   exact ⟨by nlinarith, by nlinarith, by ring⟩
  have h1 := aN j₁ i₁ hz1; have h2 := aN j₂ i₂ hz2
  by_cases hj : j₁ = j₂
  · subst hj
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | a4
    · have := (hp.slab_ord j₁ (by rw [hp.slab_len]; exact i₁.isLt)
       (by rw [hp.slab_len]; exact i₂.isLt) hlt).1 (px z) ⟨h1.1, h1.2.1⟩
      have e1 := h1.2.2; have e2 := h2.2.2
      rw [hp.getL_eq j₁ i₁.val i₁.isLt] at e1; rw [hp.getL_eq j₁ i₂.val i₂.isLt] at e2; linarith
    · have := (hp.slab_ord j₁ (by rw [hp.slab_len]; exact i₂.isLt)
       (by rw [hp.slab_len]; exact i₁.isLt) a4).1 (px z) ⟨h1.1, h1.2.1⟩
      have e1 := h1.2.2; have e2 := h2.2.2
      rw [hp.getL_eq j₁ i₁.val i₁.isLt] at e1; rw [hp.getL_eq j₁ i₂.val i₂.isLt] at e2; linarith
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | a4
    · have hle : S.xs[j₁.val + 1]'(by omega) ≤ S.xs[j₂.val]'(by omega) := by
       rcases W3 (show j₁.val + 1 ≤ j₂.val by omega) with he | hl
       · simp [he]
       · exact (M0.mp S.vz _ _ (by omega) (by omega) hl).le
      linarith
    · have hle : S.xs[j₂.val + 1]'(by omega) ≤ S.xs[j₁.val]'(by omega) := by
       rcases W3 (show j₂.val + 1 ≤ j₁.val by omega) with he | hl
       · simp [he]
       · exact (M0.mp S.vz _ _ (by omega) (by omega) hl).le
      linarith
 have q : 0 ≤ ag := MG fun _ _ => MG fun _ _ => by split_ifs <;> positivity
 have o : ofReal ag ≤
  H1 (S.vU ∩ {z | ∀ g : Fin (S.Ks - 1), px z ≠ S.xs[g.val + 1]'(by omega)}) := by
  simp only [ag]
  rw [← Fintype.sum_prod_type', K05 fun _ _ => by split_ifs <;>
   positivity]
  have heq : (∑ p : Fin S.Ks × Fin S.Lc, ofReal
   (if S.iN0 p.1 p.2 then dist (S.pA p.1 p.2.val false) (S.pA p.1 p.2.val true) else
    0)) =
   H1 (⋃ p : Fin S.Ks × Fin S.Lc, if S.iN0 p.1 p.2 then S.nS p.1 p.2 else ∅) := by
   rw [measure_iUnion, tsum_fintype]
   · refine MF rfl fun p _ => ?_
     by_cases h : S.iN0 p.1 p.2 <;> simp [h, vp.nS, ZD]
   · intro p₁ p₂ hne
     change Disjoint (if S.iN0 p₁.1 p₁.2 then S.nS p₁.1 p₁.2 else ∅)
      (if S.iN0 p₂.1 p₂.2 then S.nS p₂.1 p₂.2 else ∅)
     by_cases h1 : S.iN0 p₁.1 p₁.2 <;> by_cases h2 : S.iN0 p₂.1 p₂.2 <;>
      simp [h1, h2, ad hne]
   · intro p; by_cases h : S.iN0 p.1 p.2
     · rw [if_pos h]; exact ZE _ _
     · simp [h]
  rw [heq]
  refine Mc (Set.iUnion_subset fun ⟨j, i⟩ => ?_)
  by_cases h : S.iN0 j i
  · rw [if_pos h]; intro z hz
    refine ⟨h hz, fun g be => ?_⟩
    have bf : S.xs[j.val]'(by omega) < S.xs[j.val + 1]'(by omega) :=
     M0.mp S.vz j.val (j.val + 1) (by omega) (by omega) (by omega)
    have bh : S.xs[j.val]'(by omega) < px z ∧ px z < S.xs[j.val + 1]'(by omega) := by
     rcases Zv.mp hz with ⟨s, ⟨a9, ba⟩, rfl⟩
     simp only [vp.pA, ze, zk, Z, false_eq_true, ↓reduceIte]
     exact ⟨by nlinarith, by nlinarith⟩
    by_cases hle : g.val + 1 ≤ j.val
    · rcases W3 hle with he | hl
      · simp [he] at be; linarith
      · linarith [M0.mp S.vz (g.val + 1) j.val (by omega) (by omega) hl]
    · rcases W3 (show j.val + 1 ≤ g.val + 1 by omega) with he | hl
      · simp [← he] at be; linarith
      · linarith [M0.mp S.vz (j.val + 1) (g.val + 1) (by omega) (by omega) hl]
  · simp [h]
 have e : ag + vIntLen ≤ (H1 S.vU).toReal := by
  have aj : MeasurableSet {z : PL |
   ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)} := by
   have : {z : PL | ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)} =
    ⋃ g : Fin (S.Ks - 1), {z | px z = S.xs[g.val + 1]'(by omega)} := by ext z; simp
   rw [this]
   exact MeasurableSet.iUnion fun _ => isClosed_eq zm W2 |>.measurableSet
  have an : ofReal (ag + vIntLen) ≤ H1 S.vU := by
   rw [ofReal_add q aM]
   calc ofReal ag + ofReal vIntLen
       ≤ H1 (S.vU ∩ {z | ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)}ᶜ) +
           H1 (S.vU ∩ {z | ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)}) := by
         refine add_le_add ?_ aK
         refine XM o (Mc fun z ⟨h1, h2⟩ =>
           ⟨h1, fun ⟨g, hg⟩ => h2 g hg⟩)
     _ = H1 ((S.vU ∩ {z | ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)}ᶜ) ∪
           (S.vU ∩ {z | ∃ g : Fin (S.Ks - 1), px z = S.xs[g.val + 1]'(by omega)})) :=
         (measure_union (M3.mpr fun z h1 h2 => h1.2 h2.2) ((fM.inter (Wg.measurableSet.inter
               (isOpen_lt W2 hp.cont_ell).measurableSet)).inter aj)).symm
     _ ≤ H1 S.vU := Mc (union_subset M4 M4)
  exact (X8 aR.ne).mp an
 have b : ((S.vQ \ frontier S.P) ∪ (S.vR \ frontier S.P)) ⊆
  (⋃ p : Fin S.Ks × Fin S.Lc, if S.oN p.1 p.2 then S.nS p.1 p.2 else ∅) ∪
   ((S.vQ ∪ S.vR) ∩ {z | px z ∈ (S.vw : Set ℝ)}) := by
  intro z hz
  by_cases bh : px z ∈ (S.vw : Set ℝ)
  · refine Or.inr ⟨?_, bh⟩
    exact hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  · left
    have ⟨r0, hzr0, hne_x, hBA_r0, hz_nfrP⟩ :
     ∃ r0 : Fin (5 + S.m), z ∈ openSegment ℝ (S.vq r0) (S.vr r0) ∧ px (S.vq r0) ≠ px (S.vr r0) ∧
      (openSegment ℝ (S.vq r0) (S.vr r0) = S.vQ ∨
       openSegment ℝ (S.vq r0) (S.vr r0) = S.vR) ∧ z ∉ frontier S.P := by
     rcases hz with ⟨h, hn⟩ | ⟨h, hn⟩
     · exact ⟨⟨1, by omega⟩, h, S.C.m6.symm, Or.inl rfl, hn⟩
     · exact ⟨⟨2, by omega⟩, h, S.C.m7, Or.inr rfl, hn⟩
    have hzQ : z ∈ S.Q := by
     rcases hBA_r0 with he | he
     · have : z ∈ S.vQ := he ▸ hzr0
       exact (Zg S.C.vt).segment_subset (S.C.cW.vM2 1) (S.C.cW.vM2 2) (M9 _ _ this)
     · have : z ∈ S.vR := he ▸ hzr0
       exact (Zg S.C.vt).segment_subset (S.C.cW.vM2 2) (S.C.cW.vM2 3) (M9 _ _ this)
    have a2 := hp.Q_box z hzQ
    have ao : 0 < px z := UD a2.1 fun h => bh ((S.vw.mem_sort (· ≤ ·)).mp (h ▸ S.vC))
    have aq : px z < 2 := by linarith [a2.2.1]
    let a3 := S.vw.filter (· < px z)
    have af : a3.Nonempty := ⟨0, Mz.mpr ⟨(S.vw.mem_sort (· ≤ ·)).mp S.vC, ao⟩⟩
    rcases M1.mp
     ((S.vw.mem_sort (· ≤ ·)).mpr (Mz.mp (a3.max'_mem af)).1) with
     ⟨jv, a6, ay⟩
    have aA : S.xs[jv] < px z := ay ▸ (Mz.mp (a3.max'_mem af)).2
    have aT : jv + 1 < S.xs.length := by
     by_contra hge
     have aU : jv = S.xs.length - 1 :=
      Nat.le_antisymm (Nat.le_sub_one_of_lt a6) (Nat.sub_le_of_le_add (UG.mp hge))
     have hlast := S.vF
     have hlast_lt : S.xs.length - 1 < S.xs.length := by have := S.xN; omega
     have ax : S.xs[jv] = S.xs[S.xs.length - 1]'hlast_lt := by
      have h := XR (fun t => S.xs.getD t 0) aU; rwa [Zs S.xs 0 a6, Zs S.xs 0 hlast_lt] at h
     linarith
    have az : px z < S.xs[jv + 1] := by
     by_contra hle
     have aY : S.xs[jv + 1] ∈ S.vw := (S.vw.mem_sort (· ≤ ·)).mp (UY aT)
     have aW : S.xs[jv + 1] < px z := UD (UG.mp hle) fun h => bh (h ▸ aY)
     have aX : S.xs[jv + 1] ≤ S.xs[jv] := ay ▸ a3.le_max' _ (Mz.mpr ⟨aY, aW⟩)
     linarith [M0.mp S.vz jv (jv + 1) a6 aT (by omega)]
    let j : Fin S.Ks := ⟨jv, by omega⟩
    rcases hp.seg_line r0 (M9 _ _ hzr0) with ⟨h, _⟩ | ⟨l, hl, _, bi⟩
    · exact absurd h hne_x
    · rcases M1.mp ((hp.slab_mem j l).mpr hl) with ⟨iv, a5, a7⟩
      let i : Fin S.Lc := ⟨iv, by rw [← hp.slab_len j]; exact a5⟩
      have a1 : z ∈ S.nS j i := by
       let s := (px z - S.xs[jv]) / (S.xs[jv + 1] - S.xs[jv])
       have hd : 0 < S.xs[jv + 1] - S.xs[jv] := by linarith
       refine Zv.mpr ⟨s, ⟨Wd (by linarith) hd,
        (WV hd).mpr (by linarith)⟩, ?_⟩
       have aO : (1 - s) * S.xs[jv] + s * S.xs[jv + 1] = px z := by
        simp only [s]; have := hd.ne'; field_simp; ring
       have aS : S.gL j i.val = l := (hp.getL_eq j i.val i.isLt).trans a7
       apply za
       · dsimp only [vp.pA, j]; simp only [ze, zk, Z, false_eq_true, ↓reduceIte]; exact aO
       · change (1 - s) * ((S.gL j i.val).1 * S.xs[jv] + (S.gL j i.val).2) +
          s * ((S.gL j i.val).1 * S.xs[jv + 1] + (S.gL j i.val).2) = py z
         rw [aS]
         calc (1 - s) * (l.1 * S.xs[jv] + l.2) + s * (l.1 * S.xs[jv + 1] + l.2)
             = l.1 * ((1 - s) * S.xs[jv] + s * S.xs[jv + 1]) + l.2 := by ring
           _ = py z := by rw [aO, bi]
      have am : S.nS j i ⊆ openSegment ℝ (S.vq r0) (S.vr r0) :=
       ae j i r0 ((ab j i r0).resolve_right (Wz.mpr ⟨z, a1, M9 _ _ hzr0⟩))
      have aw : Disjoint (S.nS j i) (frontier S.P) := by
       rw [M3]; intro w hw bd
       rcases hp.P_fr_segs w bd with ⟨rp, _, a0⟩
       have aE := (ab j i rp).resolve_right (Wz.mpr ⟨w, hw, a0⟩)
       have bg : z ∈ frontier S.P := by
        have := aE a1; rw [S.pF0]; refine M2.mpr ⟨⟨rp.val - 5, by omega⟩, ?_⟩
        simpa [vp.vq, vp.vr, show rp.val ≠ 0 by omega, show rp.val ≠ 1 by omega,
         show rp.val ≠ 2 by omega, show rp.val ≠ 3 by omega,
         show ¬ (rp.val < 5) by omega] using this
       exact hz_nfrP bg
      have ak : S.oN j i := ⟨hBA_r0.elim (fun he => Or.inl (he ▸ am)) (fun he => Or.inr (he ▸ am)),
       aw⟩
      exact M2.mpr ⟨(j, i), by rw [if_pos ak]; exact a1⟩
 have v : ((S.vQ ∪ S.vR) ∩ {z | px z ∈ (S.vw : Set ℝ)}).Finite := by
  have aa : ∀ E F : PL, px E ≠ px F →
   (openSegment ℝ E F ∩ {z | px z ∈ (S.vw : Set ℝ)}).Finite := by
   intro E F hne
   let f : ℝ → PL := fun x =>
    let t := (x - px E) / (px F - px E)
    (1 - t) • E + t • F
   refine (S.vw.finite_toSet.image f).subset fun z ⟨hz, bh⟩ => ⟨px z, bh, ?_⟩
   rcases Zv.mp hz with ⟨t, _, rfl⟩
   have ht : (px ((1 - t) • E + t • F) - px E) / (px F - px E) = t := by
    have hd : px F - px E ≠ 0 := WL.mpr hne.symm; simp only [ze, zk]; field_simp; ring
   simp only [f, ht]
  exact ((aa S.C.vB S.C.vM S.C.m6.symm).union
   (aa S.C.vM S.C.vT S.C.m7)).subset fun z ⟨h1, h2⟩ => by
   exact h1.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h, h2⟩)
 have u : Disjoint (S.vQ \ frontier S.P) (S.vR \ frontier S.P) := by
  refine M3.mpr fun z ⟨hzB, _⟩ ⟨hzA, _⟩ => ?_
  rcases Zv.mp hzB with ⟨s, ⟨a9, ba⟩, rfl⟩
  rcases Zv.mp hzA with ⟨t, ⟨ht0, ht1⟩, heq⟩
  have aQ : zy (S.C.vM - S.C.vB) (((1 - t) • S.C.vM + t • S.C.vT) - S.C.vB) = 0 := by
   rw [heq]
   have : (1 - s) • S.C.vB + s • S.C.vM - S.C.vB = s • (S.C.vM - S.C.vB) := by
    simp only [Xn, Xp, Xm]; abel
   rw [this, zE, zA, Xz]
  have aD : (1 - t) • S.C.vM + t • S.C.vT - S.C.vB =
   (1 - t) • (S.C.vM - S.C.vB) + t • (S.C.vT - S.C.vB) := by
   simp only [Xm, Xn, Xp]; abel
  rw [aD, zC, zE, zA, Xz, XE, zE] at aQ
  have aZ : 0 < zy (S.C.vM - S.C.vB) (S.C.vT - S.C.vB) :=
   S.C.cW 1 3 (by intro h; cases h) (by intro h; cases h)
  linarith [Wc ht0 aZ]
 have r : (H1 (S.vQ \ frontier S.P)).toReal + (H1 (S.vR \ frontier S.P)).toReal ≤ ah := by
  have aG : H1 (S.vQ \ frontier S.P) < ⊤ := Ma (Mc M8) (by
   dsimp only [vp.vQ,vp.vR]; rw [ZD]; exact eT)
  have aF : H1 (S.vR \ frontier S.P) < ⊤ := Ma (Mc M8) (by
   dsimp only [vp.vQ,vp.vR]; rw [ZD]; exact eT)
  have av : H1 (S.vQ \ frontier S.P) + H1 (S.vR \ frontier S.P) ≤ ofReal ah := by
   rw [← measure_union u ((ZE _ _).diff fM)]
   calc H1 ((S.vQ \ frontier S.P) ∪ (S.vR \ frontier S.P))
       ≤ H1 ((⋃ p : Fin S.Ks × Fin S.Lc, if S.oN p.1 p.2 then S.nS p.1 p.2 else ∅) ∪
           ((S.vQ ∪ S.vR) ∩ {z | px z ∈ (S.vw : Set ℝ)})) := Mc b
     _ ≤ H1 (⋃ p : Fin S.Ks × Fin S.Lc, if S.oN p.1 p.2 then S.nS p.1 p.2 else ∅) +
           H1 ((S.vQ ∪ S.vR) ∩ {z | px z ∈ (S.vw : Set ℝ)}) := Md _ _
     _ = ofReal ah := by
         rw [ZC v, XD, measure_iUnion, tsum_fintype]
         · simp only [ah]
           rw [← Fintype.sum_prod_type', K05 fun _ _ => by split_ifs <;> positivity]
           refine MF rfl fun p _ => ?_
           by_cases h : S.oN p.1 p.2 <;> simp [h, vp.nS, ZD]
         · intro p₁ p₂ hne
           change Disjoint (if S.oN p₁.1 p₁.2 then S.nS p₁.1 p₁.2 else ∅)
             (if S.oN p₂.1 p₂.2 then S.nS p₂.1 p₂.2 else ∅)
           by_cases h1 : S.oN p₁.1 p₁.2 <;> by_cases h2 : S.oN p₂.1 p₂.2 <;>
             simp [h1, h2, ad hne]
         · intro p; by_cases h : S.oN p.1 p.2
           · rw [if_pos h]; exact ZE _ _
           · simp [h]
  have al : 0 ≤ ah := MG fun _ _ => MG fun _ _ => by split_ifs <;> positivity
  have bc := Mq ofReal_ne_top av; rwa [Mn aG.ne aF.ne, Mp al] at bc
 have h1 : (24 / 25 : ℝ) *
  ((H1 (S.vQ \ frontier S.P)).toReal + (H1 (S.vR \ frontier S.P)).toReal) ≤
  (143 / 100 : ℝ) * (H1 S.vU).toReal :=
  calc (24 / 25 : ℝ) * ((H1 (S.vQ \ frontier S.P)).toReal +
    (H1 (S.vR \ frontier S.P)).toReal) ≤ (24 / 25 : ℝ) * ah := by linarith
    _ ≤ (143 / 100 : ℝ) * (ag + vIntLen) := d
    _ ≤ (143 / 100 : ℝ) * (H1 S.vU).toReal := by linarith
 have a8 : 0 ≤ (H1 S.vU).toReal := Ms; linarith
private noncomputable def Ve : vn where
 x2 := 1
 yT := ZS
 vM := qh
 xL := by norm_num [ZP]
 xU := by norm_num
 yL := by simp [ZP, ZS]
 yU := by norm_num [ZS]
 hMid_ell := by
  simp only [Q0, qh, qc, qd, qa, qg, ZN, ZP, ZV, ZS, ZT, Z0, ze, zf, zk, zl, Z, J]
  have h1 := Q1; have h2 := Z4; have : 0 < QZ * Z1 := Wc h1 h2; nlinarith
 m6 := by simp only [qh, qc, qd, qa, qg, ZN, ZV, ZS, ZT, Z0, ze, zk, Z]; norm_num
 m7 := by simp only [qh, qc, qd, qa, qg, ZN, ZV, ZS, ZT, Z0, ze, zk, Z]; norm_num
 m8 := by
  simp only [qh, qc, qd, qa, qg, ZN, ZV, ZS, ZT, Z0, ze, zf, zk, zl, Z, J]; have hs := Z3
  exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
 cW := qU
 fB := by
  have b : dist (pt 1 0) qh = ZN * ZP := by rw [XP]; exact qs
  have e : ‖pt 1 0‖ ^ 2 = 1 := by rw [zp]; simp
  have hnI : ‖qh‖ ^ 2 ≤ 1 := by
   rw [zp]; simp only [qh, qc, qd, qa, ze, zf, zk, zl, Z, J]; have hcs := Z2
   simp only [qg, ZN, ZV, ZS, ZT, Z0] at hcs ⊢; nlinarith
  have d : zy (pt 1 0) qh = qg * ZV * Z1 := by
   simp only [zy, qh, qc, qd, qa, ze, zf, zk, zl, Z, J]; ring
  rw [b, e, max_eq_left hnI, d]; have hs := Z3.1; simp only [ZN, ZP, qg, ZV, ZS, ZT]; linarith
 fA := by
  have b : dist qh (ZS • qa) = ZN := qr
  have g : ‖ZS • qa‖ ^ 2 = ZS ^ 2 := by
   rw [zp]; simp only [qa, zk, zl, Z, J]; linear_combination ZS ^ 2 * Z2
  have hnI : ‖qh‖ ^ 2 ≤ 1 := by
   rw [zp]; simp only [qh, qc, qd, qa, ze, zf, zk, zl, Z, J]; have hcs := Z2
   simp only [qg, ZN, ZV, ZS, ZT, Z0] at hcs ⊢; nlinarith
  have c : max (‖qh‖ ^ 2) (‖ZS • qa‖ ^ 2) ≤ 1 := max_le hnI (by rw [g]; norm_num [ZS])
  have d : zy qh (ZS • qa) = (1 - qg) * ZS * Z1 := by
   simp only [zy, qh, qc, qd, qa, ze, zf, zk, zl, Z, J]; ring
  rw [b, d]; have hs := Z3.1
  have hq : 0 < (24 / 25 : ℝ) * ZN := by norm_num [ZN]
  calc (24 / 25 : ℝ) * ZN * max (‖qh‖ ^ 2) (‖ZS • qa‖ ^ 2)
      ≤ (24 / 25 : ℝ) * ZN * 1 := WQ c hq.le
    _ ≤ (1 - qg) * ZS * Z1 := by simp only [ZN, qg, ZS]; linarith
private noncomputable def Vf : PL ≃ₗᵢ[ℝ] PL := zI Z0 Z1 (-1) Z2 (by norm_num)
private lemma Vg : Vf qb = qb := by apply za <;> simp [Vf, zI, qb]
private lemma Vh : ZT • qc = qe := by apply za <;> simp [qc, qe]
private lemma Vi : Vf qc = qa := by apply za <;> simp [Vf, zI, qc, qa]
private lemma Vj : Vf qa = qc := by
 apply za <;>
  simp only [Vf, zI, MW, MX, MY, MZ, qa, qc, Z, J]
 · linear_combination Z2
 · ring
private lemma Vk (z : PL) : Vf (Vf z) = z := by
 apply za <;>
  simp only [Vf, zI, MW, MX, MY, MZ, Z, J]
 · linear_combination px z * Z2
 · linear_combination py z * Z2
private lemma Vl (t : ℝ) : Vf '' Q7 t = Q7 t := by
 have h1 : Vf (t • qc) = t • qa := by rw [Xq, Vi]
 have h2 : Vf (t • qa) = t • qc := by rw [Xq, Vj]
 let Φ : zQ := ⟨0, 1, one_pos, Vf⟩
 have heq : Vf '' Q7 t = Φ.ap '' Q7 t := by ext w; simp [Φ, zQ.ap]
 rw [heq, Q7, Φ.iO]; simp only [Φ, zQ.ap, XE, Xp, h1, h2, openSegment_symm]
private noncomputable def Vm : PL := pt ZP 0
private noncomputable def Vn : ℝ := 1 / (1 + ZP)
private noncomputable def Vo : PL := (1 - Vn) • qc + Vn • qd
private lemma Vp : Vo = (1 - ZP * Vn) • Vm + (ZP * Vn) • (ZT • qa) := by
 apply za <;>
  simp only [Vo, qc, qd, Vm, qa, Vn, ZP, ZV, ZS, ZT, ze, zf, zk, zl, Z, J] <;> ring
private noncomputable def Vq : ℝ := ZN * (1 - ZO) / (1 - ZN ^ 2)
private noncomputable def Vr : ℝ := ZP * Vq
private lemma Vs : Vf Vm = qf := by
 rw [show Vm = ZS • qc by apply za <;> simp [Vm, qc, ZP, ZS], Xq, Vi]; rfl
private lemma Vt : dist Vm Vo = Vq := by
 rw [Vp, W1]
 have hS0 : Vm - ((1 - ZP * Vn) • Vm + (ZP * Vn) • (ZT • qa)) =
  -(ZP * Vn) • (ZT • qa - Vm) := by
  simp only [Xn, Xp, Xm, neg_smul]; abel
 have hd : ‖ZT • qa - Vm‖ = ZU := by
  have : Vf (ZT • qa - Vm) = qe - qf := by
   rw [map_sub, Xq, Vj]
   have hw : Vm = ZS • qc := by apply za <;> simp [Vm, qc, ZP, ZS]
   rw [hw, Xq, Vi]; apply za <;> simp [qe, qc, qf]
  rw [← Vf.norm_map, this, ← W1, qq]
 rw [hS0, X5, hd, norm_neg, Mb (by norm_num [ZP, Vn])]
 simp only [ZP, Vn, ZU, Vq, ZN, ZO]; norm_num
private lemma Vu : dist Vo qc = Vq := by
 rw [W1]
 have hS0 : Vo - qc = Vn • (qd - qc) := by simp only [Vo, Xn, Xp, Xm]; abel
 rw [hS0, X5, ← W1, XP, qn, Mb (by norm_num [Vn, ZP])]
 simp only [Vn, ZP, ZW, ZS, ZU, Vq, ZN, ZO]; norm_num
private lemma Vv : dist Vo qd = Vr := by
 rw [W1]
 have hS0 : Vo - qd = (1 - Vn) • (qc - qd) := by simp only [Vo, Xn, Xp, Xm]; abel
 rw [hS0, X5, show ‖qc - qd‖ = dist qc qd from (W1 _ _).symm, qn, Mb (by norm_num [Vn, ZP])]
 simp only [Vn, ZP, ZW, ZS, ZU, Vr, Vq, ZN, ZO]; norm_num
private lemma Vw : Ze ![qb, Vm, Vo, qd] := by
 have heq : (![qb, Vm, Vo, qd] : Fin 4 → PL) = fun i =>
  qv (![0, ZP, 1 - Vn, 0] i) (![0, 0, Vn * ZV, ZV] i) := by
  ext i : 1; fin_cases i
  · exact qz
  · apply za <;> simp [Vm, qv]
  · apply za <;> simp [Vo, qc, qd, qa, qv, Xt]
  · exact qB
 rw [heq]; apply qy
 intro i j h1 h2
 fin_cases i <;> fin_cases j <;>
  simp_all [z5, ZP, Vn, ZV, ZS, ZT] <;> norm_num
private noncomputable def Vx : vn where
 x2 := ZP
 yT := ZV
 vM := Vo
 xL := le_rfl
 xU := by norm_num [ZP]
 yL := by norm_num [ZP, ZV, ZS, ZT]
 yU := by norm_num [ZV, ZS, ZT]
 hMid_ell := by
  simp only [Q0, Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, Z0, ze, zf, zk, zl, Z, J]
  have : 0 < QZ * Z1 := Wc Q1 Z4; nlinarith
 m6 := by simp only [Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, Z0, ze, zk, Z]; norm_num
 m7 := by simp only [Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, Z0, ze, zk, Z]; norm_num
 m8 := by
  simp only [Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, Z0, ze, zf, zk, zl, Z, J]; have hs := Z3
  exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
 cW := Vw
 fB := by
  have b : dist (pt ZP 0) Vo = Vq := Vt
  have e : ‖pt ZP 0‖ ^ 2 = ZP ^ 2 := by rw [zp]; simp
  have hnI : ‖Vo‖ ^ 2 ≤ 1 := by
   rw [zp]; simp only [Vo, qc, qd, qa, ze, zf, zk, zl, Z, J]; have hcs := Z2
   simp only [Vn, ZP, ZV, ZS, ZT, Z0] at hcs ⊢; nlinarith
  have c : max (‖pt ZP 0‖ ^ 2) (‖Vo‖ ^ 2) ≤ 1 := max_le (by rw [e]; norm_num [ZP]) hnI
  have d : zy (pt ZP 0) Vo = ZP * Vn * ZV * Z1 := by
   simp only [zy, Vo, qc, qd, qa, ze, zf, zk, zl, Z, J]; ring
  rw [b, d]; have hs := Z3.1
  have hc : 0 < (24 / 25 : ℝ) * Vq := by norm_num [Vq, ZN, ZO]
  calc (24 / 25 : ℝ) * Vq * max (‖pt ZP 0‖ ^ 2) (‖Vo‖ ^ 2)
      ≤ (24 / 25 : ℝ) * Vq * 1 := WQ c hc.le
    _ ≤ ZP * Vn * ZV * Z1 := by simp only [Vq, ZN, ZO, ZP, Vn, ZV, ZS, ZT]; linarith
 fA := by
  have b : dist Vo (ZV • qa) = Vr := Vv
  have g : ‖ZV • qa‖ ^ 2 = ZV ^ 2 := by
   rw [zp]; simp only [qa, zk, zl, Z, J]; linear_combination ZV ^ 2 * Z2
  have hnI : ‖Vo‖ ^ 2 ≤ 1 := by
   rw [zp]; simp only [Vo, qc, qd, qa, ze, zf, zk, zl, Z, J]; have hcs := Z2
   simp only [Vn, ZP, ZV, ZS, ZT, Z0] at hcs ⊢; nlinarith
  have c : max (‖Vo‖ ^ 2) (‖ZV • qa‖ ^ 2) ≤ 1 := max_le hnI (by rw [g]; norm_num [ZV, ZS, ZT])
  have d : zy Vo (ZV • qa) = (1 - Vn) * ZV * Z1 := by
   simp only [zy, Vo, qc, qd, qa, ze, zf, zk, zl, Z, J]; ring
  rw [b, d]; have hs := Z3.1
  have hc : 0 < (24 / 25 : ℝ) * Vr := by norm_num [Vr, Vq, ZP, ZN, ZO]
  calc (24 / 25 : ℝ) * Vr * max (‖Vo‖ ^ 2) (‖ZV • qa‖ ^ 2)
      ≤ (24 / 25 : ℝ) * Vr * 1 := WQ c hc.le
    _ ≤ (1 - Vn) * ZV * Z1 := by
        simp only [Vr, Vq, ZN, ZO, ZP, Vn, ZV, ZS, ZT]; linarith
private noncomputable def Vy (m : ℕ) : zQ := q9.zU m
private noncomputable def Vz (m : ℕ) : zQ := Qc.zU m
private lemma VA (m : ℕ) : (Vy m).sc = ZN ^ m := q9.zV m
private lemma VB (m : ℕ) : (Vz m).sc = ZN ^ m := Qc.zV m
private lemma VC (m : ℕ) : (Vy m).sc = (Vz m).sc := by rw [VA, VB]
private noncomputable def VD (m : ℕ) : Set PL := (Vy m).ap '' qM
private noncomputable def VE (m : ℕ) : Set PL := (Vz m).ap '' qN
private noncomputable def VF (m : ℕ) : Set PL := (Vy m).ap '' qO
private noncomputable def VG (m : ℕ) : Set PL := (Vz m).ap '' qO
private noncomputable def VH (m : ℕ) : PL ≃ᵢ PL :=
 zY (Vy m) (Vz m) (VC m) (Ir0 PL)
private noncomputable def VI (m : ℕ) : PL ≃ᵢ PL := zY (Vy m) (Vz m) (VC m) Vf.toIsometryEquiv
private lemma VJ (m : ℕ) (z : PL) : VH m ((Vy m).ap z) = (Vz m).ap z := zZ _ _ _ _ z
private lemma VK (m : ℕ) (z : PL) : VI m ((Vy m).ap z) = (Vz m).ap (Vf z) := zZ _ _ _ _ z
private lemma VL : VD 0 = qM := by ext z; simp [VD, Vy, zQ.zW]
private lemma VM : VE 0 = qN := by ext z; simp [VE, Vz, zQ.zW]
private lemma VN (m : ℕ) : VF m ∪ VD (m + 1) = VD m ∧
 Disjoint (interior (VF m)) (interior (VD (m + 1))) ∧
 interior (VD (m + 1)) ⊆ interior (VD m) := by
 have heq : VD (m + 1) = (Vy m).ap '' qP := by
  rw [← Qk, ← Set.image_image]; ext w; simp [VD, Vy, zQ.zX]
 have hu : VF m ∪ VD (m + 1) = VD m := by rw [heq, VF, ← image_union, q2, VD]
 refine ⟨hu, ?_, Mh (hu ▸ M7)⟩
 rw [heq, VF]
 change Disjoint (interior ((Vy m).toHomeomorph '' qO)) (interior ((Vy m).toHomeomorph '' qP))
 rw [← (Vy m).toHomeomorph.image_interior, ← (Vy m).toHomeomorph.image_interior]
 exact Set.disjoint_image_of_injective (Vy m).toHomeomorph.injective q5
private lemma VO (m : ℕ) : VG m ∪ VE (m + 1) = VE m ∧
 Disjoint (interior (VG m)) (interior (VE (m + 1))) ∧
 interior (VE (m + 1)) ⊆ interior (VE m) := by
 have heq : VE (m + 1) = (Vz m).ap '' qQ := by
  rw [← Ql, ← Set.image_image]; ext w; simp [VE, Vz, zQ.zX]
 have hu : VG m ∪ VE (m + 1) = VE m := by rw [heq, VG, ← image_union, q3, VE]
 refine ⟨hu, ?_, Mh (hu ▸ M7)⟩
 rw [heq, VG]
 change Disjoint (interior ((Vz m).toHomeomorph '' qO)) (interior ((Vz m).toHomeomorph '' qQ))
 rw [← (Vz m).toHomeomorph.image_interior, ← (Vz m).toHomeomorph.image_interior]
 exact Set.disjoint_image_of_injective (Vz m).toHomeomorph.injective q6
private lemma VP (m : ℕ) : VD m ⊆ qM := by
 induction m with
 | zero => rw [VL]
 | succ m ih => exact (M7.trans (VN m).1.le).trans ih
private lemma VQ (m : ℕ) : VE m ⊆ qN := by
 induction m with
 | zero => rw [VM]
 | succ m ih => exact (M7.trans (VO m).1.le).trans ih
private lemma VR (m : ℕ) : (Vy m).ap '' segment ℝ qb qd ⊆ frontier qM ∧
 (Vy m).ap '' segment ℝ qc qd ⊆ frontier qM := by
 have d : segment ℝ qb qd ⊆ frontier qM ∧ segment ℝ qc qd ⊆ frontier qM := by
  rw [qM, qR.fE]
  exact ⟨fun z hz => M2.mpr ⟨2, by rw [Mm]; exact hz⟩, fun z hz => M2.mpr ⟨1, hz⟩⟩
 have b : q9.ap '' segment ℝ qb qd ⊆ segment ℝ qc qd := by
  rw [q9.iS, Qd, Qf]; exact Zx ⟨Zw.mpr ⟨qg, by norm_num [qg, ZN], rfl⟩, Ml qc qd⟩
 have c : q9.ap '' segment ℝ qc qd ⊆ segment ℝ qb qd := by
  rw [q9.iS, Qe, Qf]; refine Zx ⟨?_, Ml qb qd⟩
  refine Zw.mpr ⟨ZS / ZV, by norm_num [ZS, ZV, ZT], ?_⟩
  apply za <;> simp [qb, qd, qf, qa] <;>
   norm_num [ZV, ZS, ZT] <;> ring
 have hS0 : ∀ m : ℕ, ((Vy m).ap '' segment ℝ qb qd ⊆ segment ℝ qb qd ∧
  (Vy m).ap '' segment ℝ qc qd ⊆ segment ℝ qc qd) ∨
  ((Vy m).ap '' segment ℝ qb qd ⊆ segment ℝ qc qd ∧
   (Vy m).ap '' segment ℝ qc qd ⊆ segment ℝ qb qd) := by
  intro m; induction m with
  | zero =>
    left; constructor <;> (rintro _ ⟨w, hw, rfl⟩; simpa [Vy, zQ.zW] using hw)
  | succ m ih =>
    have e : ∀ S, (Vy (m + 1)).ap '' S = (Vy m).ap '' (q9.ap '' S) := by
     intro S; ext w; simp [Vy, zQ.zX, mem_image]
    rw [e, e]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨(MQ b).trans h2, (MQ c).trans h1⟩
    · exact Or.inl ⟨(MQ b).trans h2, (MQ c).trans h1⟩
 rcases hS0 m with ⟨h1, h2⟩ | ⟨h1, h2⟩
 · exact ⟨h1.trans d.1, h2.trans d.2⟩
 · exact ⟨h1.trans d.2, h2.trans d.1⟩
private lemma VS (m : ℕ) : (Even m → (Vz m).ap '' segment ℝ qb qe ⊆ segment ℝ qb qe ∧
 (Vz m).ap '' segment ℝ qe qf ⊆ segment ℝ qe qf) ∧
 (Odd m → (Vz m).ap '' segment ℝ qb qe ⊆ segment ℝ qe qf ∧
  (Vz m).ap '' segment ℝ qe qf ⊆ segment ℝ qb qe) := by
 have b : Qc.ap '' segment ℝ qb qe ⊆ segment ℝ qe qf := by
  rw [Qc.iS, Qg, Qh, Mm]
  exact Zx ⟨Mk qe qf, Zw.mpr ⟨1 - qg, by norm_num [qg, ZN], by
   rw [qi, Ss0]⟩⟩
 have c : Qc.ap '' segment ℝ qe qf ⊆ segment ℝ qb qe := by
  rw [Qc.iS, Qh, Qi, Mm]; refine Zx ⟨?_, Ml qb qe⟩
  refine Zw.mpr ⟨1 / ZT, by norm_num [ZT], ?_⟩
  apply za <;> norm_num [qb, qc, qe, ZT]
 induction m with
 | zero =>
   refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h (by simp)⟩ <;>
    (rintro _ ⟨w, hw, rfl⟩; simpa [Vz, zQ.zW] using hw)
 | succ m ih =>
   have d : ∀ S, (Vz (m + 1)).ap '' S = (Vz m).ap '' (Qc.ap '' S) := by
    intro S; ext w; simp [Vz, zQ.zX, mem_image]
   rw [d, d]
   refine ⟨fun he => ?_, fun ho => ?_⟩
   · have hm : Odd m := by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
     have ⟨h1, h2⟩ := ih.2 hm; exact ⟨(MQ b).trans h2, (MQ c).trans h1⟩
   · have hm : Even m := by rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩
     have ⟨h1, h2⟩ := ih.1 hm; exact ⟨(MQ b).trans h2, (MQ c).trans h1⟩
private lemma VT (m : ℕ) : (Vz m).ap '' segment ℝ qb qe ⊆ frontier qN ∧
 (Vz m).ap '' segment ℝ qe qf ⊆ frontier qN := by
 have h1 : segment ℝ qb qe ⊆ frontier qN := fun z hz => by rw [qN, qT.fE]; exact M2.mpr ⟨0, hz⟩
 have h2 : segment ℝ qe qf ⊆ frontier qN := fun z hz => by rw [qN, qT.fE]; exact M2.mpr ⟨1, hz⟩
 rcases even_or_odd m with he | ho
 · exact ⟨((VS m).1 he).1.trans h1, ((VS m).1 he).2.trans h2⟩
 · exact ⟨((VS m).2 ho).1.trans h2, ((VS m).2 ho).2.trans h1⟩
private lemma VU (z : PL) : Qc.ap (Qc.ap z) = qe + (ZN ^ 2) • (z - qe) := by
 have e : px Qa ^ 2 + py Qa ^ 2 = 1 := Qb; have c := Qh
 have d : ∀ w : PL, Qc.ap w - qe = ZN • Qc.ot (w - qe) := fun w => by
  conv_lhs => rw [← c]
  simp [Qc, zQ.ap, Xm]
 have b : ∀ u : PL, Qc.ot (Qc.ot u) = u := fun u => by
  apply za <;>
   simp only [Qc, zI, MW, MX, MY, MZ, Z, J]
  · linear_combination px u * e
  · linear_combination py u * e
 have h1 := d (Qc.ap z); rw [d z, Xq, b, Xl, ← sq] at h1; exact eq_add_of_sub_eq' h1
private lemma VV (m : ℕ) : (Even m → ∀ u, (Vz m).ot u = u) ∧
 (Odd m → ∀ u, (Vz m).ot u = Qc.ot u) := by
 have b : ∀ u : PL, Qc.ot (Qc.ot u) = u := fun u => by
  apply za <;>
   simp only [Qc, zI, MW, MX, MY, MZ, Z, J]
  · linear_combination px u * Qb
  · linear_combination py u * Qb
 induction m with
 | zero => exact ⟨fun _ _ => rfl, fun h => absurd h (by simp)⟩
 | succ m ih =>
   refine ⟨fun he u => ?_, fun ho u => ?_⟩
   · have hm : Odd m := by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
     change (Vz m).ot (Qc.ot u) = u; rw [ih.2 hm, b]
   · have hm : Even m := by rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩
     change (Vz m).ot (Qc.ot u) = Qc.ot u; rw [ih.1 hm]
private lemma VW (m : ℕ) {z : PL} (hz : py z < 0) : (Vz m).ap z ∉ qN := by
 have d : ∀ k : ℕ, ∀ w : PL, (Vz (2 * k)).ap w = qe + (ZN ^ (2 * k)) • (w - qe) := by
  intro k; induction k with
  | zero => intro w; simp [Vz, zQ.zW]
  | succ k ih =>
    intro w
    have g : (Vz (2 * (k + 1))).ap w = (Vz (2 * k)).ap (Qc.ap (Qc.ap w)) := by
     rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp [Vz, zQ.zX]
    rw [g, VU, ih, K03, Xl, ← pow_add]; rw [show 2 * k + 2 = 2 * (k + 1) by omega]
 rcases even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
 · intro h; have h1 : (Vz (2 * k)).ap z = qe + (ZN ^ (2 * k)) • (z - qe) := d k z
   rw [show k + k = 2 * k by omega, h1] at h; have h0 := h 0
   change 0 ≤ zy (qe - qb) (qe + ZN ^ (2 * k) • (z - qe) - qb) at h0
   simp only [zy, qb, qe, zg, zh, ze, zf, zk, zl, Z, J, XF, XA, XE] at h0
   have i : 0 < ZT * ZN ^ (2 * k) := by norm_num [ZT, ZN]
   nlinarith
 · intro h
   have g : (Vz (2 * k + 1)).ap z = (Vz (2 * k)).ap (Qc.ap z) := by simp [Vz, zQ.zX]
   rw [g, d k] at h; have h1 := h 1
   change 0 ≤ zy (qf - qe) (qe + ZN ^ (2 * k) • (Qc.ap z - qe) - qe) at h1; rw [K03, zE] at h1
   have e : 0 < ZN ^ (2 * k) := K14 (by norm_num [ZN]) _
   have l : 0 ≤ zy (qf - qe) (Qc.ap z - qe) := nonneg_of_mul_nonneg_right h1 e
   have hS0 : Qc.ap z - qe = ZN • Qc.ot (z - qe) := by
    have : Qc.ap z - Qc.ap qe = ZN • Qc.ot (z - qe) := by simp only [zQ.ap, Qc, Uq, ← Xm, ← map_sub]
    rwa [Qh] at this
   have hw : qf - qe = (-ZU) • (Qc.ot qc) := by
    have ho : Qc.ot qc = Qa := by apply za <;> simp [Qc, zI, qc]
    have j : qe - qh = (-(1 - qg)) • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
    rw [ho, Qa, j, Xl, Xl]
    have c : -ZU * (ZN * ZT)⁻¹ * -(1 - qg) = 1 := by norm_num [ZT, ZU, ZN, qg]
    rw [c, Xp]
   rw [hS0, hw, zF, zE, Qc, zJ] at l
   have o : zy qc (z - qe) = py z := by simp [zy, qc, qe]
   rw [o] at l
   have b : 0 < (-ZU) * (ZN * (-1)) := by norm_num [ZU, ZN, ZT]
   nlinarith
private lemma VX (D : Ge qM qN) (Φ : zQ) {U : Set PL} (aR : Φ.ap '' U ⊆ qM)
 {tLo tHi : ℝ} (_ht : tLo < tHi) (p₀ p₁ : ℝ → PL) (af : ∀ t ∈ Ioo tLo tHi, p₀ t ≠ p₁ t)
 (ar : ∀ t ∈ Ioo tLo tHi, openSegment ℝ (p₀ t) (p₁ t) ⊆ U)
 {L : NNReal} (a4 : PL → ℝ) (bm : LipschitzWith L a4)
 (ag : ∀ t ∈ Ioo tLo tHi, ∀ z ∈ openSegment ℝ (p₀ t) (p₁ t), a4 z = t)
 {wMin : ℝ} (_hwMin : 0 < wMin) (aO : ℝ → ℝ → ℝ → ℝ → PL)
 (e : ∀ t₁ t₂ y, Continuous (aO t₁ t₂ y))
 (ad : ∀ t₁ t₂, tLo < t₁ → t₁ < t₂ → t₂ < tHi → ∀ y ∈ Ioo 0 wMin,
  aO t₁ t₂ y 0 ∈ openSegment ℝ (p₀ t₁) (p₁ t₁))
 (ae : ∀ t₁ t₂, tLo < t₁ → t₁ < t₂ → t₂ < tHi → ∀ y ∈ Ioo 0 wMin,
  aO t₁ t₂ y 1 ∈ openSegment ℝ (p₀ t₂) (p₁ t₂))
 (p : ∀ t₁ t₂, tLo < t₁ → t₁ < t₂ → t₂ < tHi → ∀ y ∈ Ioo 0 wMin, ∀ s ∈ Ioo (0 : ℝ) 1,
  aO t₁ t₂ y s ∈ U ∧ t₁ < a4 (aO t₁ t₂ y s) ∧ a4 (aO t₁ t₂ y s) < t₂)
 (trans : PL → ℝ) (aa : LipschitzWith 1 trans) (d : ∀ t₁ t₂ y s, trans (aO t₁ t₂ y s) = y)
 {B : ℝ} (a6 : 0 ≤ B)
 (br : (H1 (((⋃ i, frontier (D.piece i)) \ frontier qM) ∩ (Φ.ap '' U))).toReal ≤ Φ.sc * B)
 (au : H1 (((⋃ i, frontier (D.piece i)) \ frontier qM) ∩ (Φ.ap '' U)) < ⊤)
 (aQ : Φ.ap '' U ⊆ interior qM) (bD : ℕ) (a8 : B < (bD + 1 : ℝ) * wMin)
 (ak : (L : ℝ) * B < tHi - tLo) :
 ∃ (idx : Fin D.n) (T : Set ℝ), T ⊆ Ioo tLo tHi ∧ T.Nonempty ∧
  (∀ t ∈ T, Φ.ap '' openSegment ℝ (p₀ t) (p₁ t) ⊆ interior (D.piece idx)) ∧
  (tHi - tLo - (L : ℝ) * B) / (bD + 1 : ℝ) ≤ (volume T).toReal ∧
  (bD = 0 → ∀ bF bE, tLo ≤ bF → bF < bE → bE ≤ tHi →
   (L : ℝ) * B < bE - bF → ∃ bi ∈ T, bF < bi ∧ bi < bE) := by
 classical
 let _ := aR; let bh : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
 let an : Set PL := Φ.inv '' (bh ∩ (Φ.ap '' U))
 have ab : H1 an ≤ ofReal B := by
  have bt : Φ.ap '' an = bh ∩ (Φ.ap '' U) := by
   ext w; constructor
   · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [Φ.right_inv]
   · intro hw; exact ⟨Φ.inv w, ⟨w, hw, rfl⟩, Φ.right_inv w⟩
  have b1 := z2 Φ an; rw [bt] at b1
  have aT : H1 an < ⊤ := by
   by_contra hT0
   have bf : H1 an = ⊤ := eq_top_iff.mpr (UG.mp hT0)
   rw [bf, ENNReal.mul_top (ofReal_pos.mpr Φ.scale_pos).ne'] at b1; exact au.ne b1
  have b3 := XR toReal b1; rw [Mo, Mp Φ.scale_pos.le] at b3
  have hle : (H1 an).toReal ≤ B := by nlinarith [Φ.scale_pos]
  rw [← X6 aT.ne]; exact ofReal_le_ofReal hle
 have q : ∀ {z : PL} {i : Fin D.n}, z ∈ U → Φ.ap z ∈ frontier (D.piece i) → z ∈ an := by
  intro z i hz bL
  have bw : Φ.ap z ∉ frontier qM := fun h => h.2 (aQ ⟨z, hz, rfl⟩)
  exact ⟨Φ.ap z, ⟨⟨M2.mpr ⟨_, bL⟩, bw⟩, ⟨z, hz, rfl⟩⟩, Φ.left_inv z⟩
 let bH : Set ℝ := Ioo tLo tHi ∩ (a4 '' an); let bl : Set ℝ := Ioo tLo tHi \ (a4 '' an)
 have aD : volume bH ≤ ofReal ((L : ℝ) * B) := by
  calc volume bH ≤ volume (a4 '' an) := Mc M5
    _ ≤ (L : ℝ≥0∞) * H1 an := ZF bm an
    _ ≤ (L : ℝ≥0∞) * ofReal B := by gcongr
    _ = ofReal ((L : ℝ) * B) := by rw [ofReal_mul (NNReal.coe_nonneg L), ofReal_coe_nnreal]
 have g : ∀ t ∈ bl,
  ∃! i : Fin D.n, Φ.ap '' openSegment ℝ (p₀ t) (p₁ t) ⊆ interior (D.piece i) := by
  intro t ⟨be, ht_nb⟩; let S := Φ.ap '' openSegment ℝ (p₀ t) (p₁ t)
  have a7 : S.Nonempty := by
   let _ := af; exact ⟨_, _, Zv.mpr ⟨1 / 2, by norm_num, rfl⟩, rfl⟩
  have aB : IsPreconnected S := (convex_openSegment (p₀ t) (p₁ t)).isPreconnected.image Φ.ap
   Φ.toHomeomorph.continuous.continuousOn
  have ao : ∀ i : Fin D.n, Disjoint S (frontier (D.piece i)) := fun i =>
   M3.mpr fun _ ⟨z, hz, hzeq⟩ bL => ht_nb ⟨z, @q z i (ar t be hz) (hzeq ▸ bL), ag t be z hz⟩
  rcases a7 with ⟨w0, b4⟩
  have bB : w0 ∈ qM := Mg (by
   rcases b4 with ⟨z0, hz0, rfl⟩; exact aQ ⟨z0, ar t be hz0, rfl⟩)
  rcases M2.mp (D.cover ▸ bB) with ⟨i0, bC⟩
  have aG : S ⊆ interior (D.piece i0) := by
   have bq : S ⊆ interior (D.piece i0) ∪ (D.piece i0)ᶜ := fun w hw => by
    by_cases b5 : w ∈ D.piece i0
    · left; by_contra hni; exact M3.mp (ao i0) hw ⟨Mi b5, hni⟩
    · exact Or.inr b5
   exact (isPreconnected_iff_subset_of_disjoint.mp aB _ _ Wg
    (D.polygonal i0).1.isClosed.isOpen_compl bq
    (Set.subset_empty_iff.mp fun _ ⟨_, h1, h2⟩ => h2 (Mg h1))).resolve_right
    fun h => h b4 bC
  refine ⟨i0, aG, fun i hi => ?_⟩
  by_contra hne
  exact M3.mp (D.disjointPieces hne) (hi b4) (aG b4)
 have j : ∀ {t₁ t₂ : ℝ} (ht1 : t₁ ∈ bl) (ht2 : t₂ ∈ bl), t₁ < t₂ →
  (g t₁ ht1).choose ≠ (g t₂ ht2).choose →
  ofReal wMin ≤ H1 (an ∩ {z | t₁ < a4 z ∧ a4 z < t₂}) := by
  intro t₁ t₂ ht1 ht2 h12 hne; let i1 := (g t₁ ht1).choose; let i2 := (g t₂ ht2).choose
  have bO : Φ.ap '' openSegment ℝ (p₀ t₁) (p₁ t₁) ⊆ interior (D.piece i1) :=
   (g t₁ ht1).choose_spec.1
  have bP : Φ.ap '' openSegment ℝ (p₀ t₂) (p₁ t₂) ⊆ interior (D.piece i2) :=
   (g t₂ ht2).choose_spec.1
  have bd : Ioo 0 wMin ⊆ trans '' (an ∩ {z | t₁ < a4 z ∧ a4 z < t₂}) := by
   intro y hy
   let γ : ℝ → PL := fun s => Φ.ap (aO t₁ t₂ y s)
   have gC : Continuous γ := Φ.toHomeomorph.continuous.comp (e t₁ t₂ y)
   let bj : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ interior (D.piece i1)}
   have bI : (0 : ℝ) ∈ bj := ⟨⟨le_rfl, zero_le_one⟩,
    bO ⟨_, ad t₁ t₂ ht1.1.1 h12 ht2.1.2 y hy, rfl⟩⟩
   let bg : ℝ := sSup bj
   have bo : BddAbove bj := ⟨1, fun s hs => hs.1.2⟩
   have bY : 0 ≤ bg := le_csSup bo bI
   have bZ : bg ≤ 1 := csSup_le ⟨0, bI⟩ fun s hs => hs.1.2
   have aY : 0 < bg := by
    rcases Wr.mp (Wg.preimage gC) 0 bI.2 with ⟨δ, hδ, hδs⟩
    let s' := min (1 / 2) (δ / 2); have bX : 0 < s' := lt_min (by norm_num) (Hp0 hδ)
    refine XN bX (le_csSup bo ⟨⟨bX.le, by
     exact XM (min_le_left _ _) (by norm_num)⟩, hδs ?_⟩)
    rw [Wq, WD, XF, XH bX]; exact Ma (min_le_right _ _) (half_lt_self hδ)
   have aX : bg < 1 := by
    have a5 : γ 1 ∈ interior (D.piece i2) := bP ⟨_, ae t₁ t₂ ht1.1.1 h12 ht2.1.2 y hy, rfl⟩
    rcases Wr.mp (Wg.preimage gC) 1 a5 with ⟨δ, hδ, hδs⟩
    let r := max (1 / 2) (1 - δ / 2); have a9 : r < 1 := max_lt (by norm_num) (by linarith)
    refine Ma (csSup_le ⟨0, bI⟩ fun s hs => ?_) a9
    by_contra bM
    have bJ : dist s 1 < δ := by
     rw [WD, abs_of_nonpos (by linarith [hs.1.2])]; have : 1 - δ / 2 ≤ r := K24 _ _; linarith
    exact M3.mp (D.disjointPieces hne) hs.2 (hδs bJ)
   have gR : γ bg ∈ frontier (D.piece i1) := by
    refine ⟨?_, fun bV => ?_⟩
    · rw [Ws]; intro ε hε
      rcases continuousAt_iff.mp gC.continuousAt ε hε with ⟨δ, hδ, hδc⟩
      rcases exists_lt_of_lt_csSup ⟨0, bI⟩ (sub_lt_self bg (lt_min hδ aY)) with
       ⟨s, b0, bz⟩
      refine ⟨γ s, Mg b0.2, ?_⟩
      rw [XP]; apply hδc
      rw [WD, abs_of_nonpos (sub_nonpos.mpr (le_csSup bo b0))]
      have : min δ bg ≤ δ := min_le_left _ _; linarith
    · rcases Wr.mp (Wg.preimage gC) bg bV with
       ⟨δ, hδ, hδs⟩
      let s' := min 1 (bg + δ / 2); have aW : bg < s' := lt_min aX (by linarith)
      have ba : s' ∈ bj := ⟨⟨by linarith, min_le_left _ _⟩, hδs (by
       rw [Wq, WD, XH (Wf.mpr aW)]; have : s' ≤ bg + δ / 2 := min_le_right _ _
       linarith)⟩
      exact UF.mpr aW (le_csSup bo ba)
   have bp := p t₁ t₂ ht1.1.1 h12 ht2.1.2 y hy bg ⟨aY, aX⟩
   exact ⟨aO t₁ t₂ y bg, ⟨q bp.1 gR, bp.2⟩, d t₁ t₂ y bg⟩
  calc ofReal wMin = volume (Ioo 0 wMin) := by rw [WB, XF]
    _ ≤ volume (trans '' (an ∩ {z | t₁ < a4 z ∧ a4 z < t₂})) := Mc bd
    _ ≤ 1 * H1 (an ∩ {z | t₁ < a4 z ∧ a4 z < t₂}) := ZF aa _
    _ = H1 (an ∩ {z | t₁ < a4 z ∧ a4 z < t₂}) := XC _
 let a3 : Finset (Fin D.n) :=
  univ.filter fun i => ∃ t : {t // t ∈ bl}, (g t.1 t.2).choose = i
 have aj : ofReal (tHi - tLo - (L : ℝ) * B) ≤ volume bl := by
  have bq : Ioo tLo tHi ⊆ bl ∪ bH := fun t ht => by
   by_cases h : t ∈ a4 '' an
   · exact Or.inr ⟨ht, h⟩
   · exact Or.inl ⟨ht, h⟩
  have h1 : ofReal (tHi - tLo) ≤ volume bl + ofReal ((L : ℝ) * B) := by
   calc ofReal (tHi - tLo) = volume (Ioo tLo tHi) := (WB).symm
     _ ≤ volume (bl ∪ bH) := Mc bq
     _ ≤ volume bl + volume bH := Md _ _
     _ ≤ volume bl + ofReal ((L : ℝ) * B) := by gcongr
  rw [ofReal_sub (tHi - tLo) (W9 (NNReal.coe_nonneg L) a6)]; exact tsub_le_iff_right.mpr h1
 have av : bl.Nonempty := by
  by_contra hem
  rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty] at aj
  have bx : (0 : ℝ≥0∞) < ofReal (tHi - tLo - (L : ℝ) * B) := ofReal_pos.mpr (by linarith)
  exact UG.mpr aj bx
 have aq : a3.card ≤ bD + 1 := by
  by_contra bM
  have hge : bD + 2 ≤ a3.card := by omega
  rcases Finset.exists_subset_card_eq hge with ⟨sub, hS0, aZ⟩
  choose wt hwt using fun i : {i // i ∈ sub} => (Mz.mp (hS0 i.2)).2
  have aN : Function.Injective (fun i : {i // i ∈ sub} => (wt i).1) := by
   intro a b bK; have heq : wt a = wt b := Subtype.ext bK
   exact Subtype.ext ((hwt a).symm.trans (by rw [heq, hwt b]))
  let bG : Finset ℝ := univ.image fun i : {i // i ∈ sub} => (wt i).1
  have a2 : bG.card = bD + 2 := by
   rw [Finset.card_image_of_injective _ aN, Finset.card_univ, Fintype.card_coe, aZ]
  let tL : List ℝ := bG.sort (· ≤ ·)
  have aM : tL.length = bD + 2 := (bG.length_sort (· ≤ ·)).trans a2
  have aA : tL.Pairwise (· < ·) := (Zz bG)
  have az : ∀ r : Fin (bD + 2), tL[r.val]'(by omega) ∈ bl := fun r => by
   have hr : r.val < tL.length := by omega
   have hm : tL[r.val]'hr ∈ bG := (bG.mem_sort (· ≤ ·)).mp (UY hr)
   rcases Xe.mp hm with ⟨i, _, hi⟩
   rw [← hi]; exact (wt i).2
  have a1 : ∀ r : Fin (bD + 1), (g _ (az ⟨r.val, by omega⟩)).choose ≠
   (g _ (az ⟨r.val + 1, by omega⟩)).choose := by
   intro r heq
   have hr0 : r.val < tL.length := by omega
   have hr1 : r.val + 1 < tL.length := by omega
   have bT : tL[r.val]'hr0 ∈ bG := (bG.mem_sort (· ≤ ·)).mp (UY hr0)
   have bU : tL[r.val + 1]'hr1 ∈ bG := (bG.mem_sort (· ≤ ·)).mp (UY hr1)
   rcases Xe.mp bT with ⟨i0, _, bN⟩
   rcases Xe.mp bU with ⟨i1, _, bO⟩
   have h0 : (g _ (az ⟨r.val, by omega⟩)).choose = i0.1 := by
    have bb : wt i0 = ⟨tL[r.val], az ⟨r.val, by omega⟩⟩ := Subtype.ext bN
    simpa [bb] using hwt i0
   have h1 : (g _ (az ⟨r.val + 1, by omega⟩)).choose = i1.1 := by
    have bc : wt i1 = ⟨tL[r.val + 1], az ⟨r.val + 1, by omega⟩⟩ := Subtype.ext bO
    simpa [bc] using hwt i1
   have bQ : i0 = i1 := Subtype.ext (h0.symm.trans (heq.trans h1))
   have bA : tL[r.val]'(by omega) = tL[r.val + 1]'(by omega) :=
    bN.symm.trans ((XR (fun x => (wt x).1) bQ).trans bO)
   exact (M0.mp aA r.val (r.val + 1) (by omega) (by omega) (by omega)).ne bA
  let bk : Fin (bD + 1) → Set ℝ := fun r =>
   Ioo (tL[r.val]'(by omega)) (tL[r.val + 1]'(by omega))
  have l : Pairwise fun r₁ r₂ : Fin (bD + 1) =>
   Disjoint (a4 ⁻¹' bk r₁) (a4 ⁻¹' bk r₂) := by
   intro r₁ r₂ hne
   refine M3.mpr fun z hz1 hz2 => ?_
   rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | bM
   · have hle : tL[r₁.val + 1]'(by omega) ≤ tL[r₂.val]'(by omega) := by
      rcases W3 (show r₁.val + 1 ≤ r₂.val by omega) with he | hl
      · simp [he]
      · exact (M0.mp aA _ _ (by omega) (by omega) hl).le
     linarith [hz1.2, hz2.1]
   · have hle : tL[r₂.val + 1]'(by omega) ≤ tL[r₁.val]'(by omega) := by
      rcases W3 (show r₂.val + 1 ≤ r₁.val by omega) with he | hl
      · simp [he]
      · exact (M0.mp aA _ _ (by omega) (by omega) hl).le
     linarith [hz2.2, hz1.1]
  have o : ∀ r : Fin (bD + 1), MeasurableSet (a4 ⁻¹' bk r) := fun r =>
   isOpen_Ioo.measurableSet.preimage bm.continuous.measurable
  have aL : (∑ r : Fin (bD + 1), H1 (an ∩ a4 ⁻¹' bk r)) ≤ H1 an := by
   have bn : ∀ s : Finset (Fin (bD + 1)), (∑ r ∈ s, H1 (an ∩ a4 ⁻¹' bk r)) =
    H1 (an ∩ ⋃ r ∈ s, a4 ⁻¹' bk r) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]; have aI : MeasurableSet (a4 ⁻¹' bk a) := o a
      have a0 := Me (μ := H1) (an ∩ (a4 ⁻¹' bk a ∪ ⋃ r ∈ s, a4 ⁻¹' bk r)) aI
      have h1 : an ∩ (a4 ⁻¹' bk a ∪ ⋃ r ∈ s, a4 ⁻¹' bk r) ∩ a4 ⁻¹' bk a = an ∩ a4 ⁻¹' bk a := by
       ext z; simp only [WA, UU]; tauto
      have h2 : (an ∩ (a4 ⁻¹' bk a ∪ ⋃ r ∈ s, a4 ⁻¹' bk r)) \ a4 ⁻¹' bk a =
       an ∩ ⋃ r ∈ s, a4 ⁻¹' bk r := by
       ext z; simp only [Set.mem_sdiff, WA, UU, M2]; constructor
       · rintro ⟨⟨hz, b6 | ⟨r, bW, b7⟩⟩, hna⟩
         · exact absurd b6 hna
         · exact ⟨hz, r, bW, b7⟩
       · rintro ⟨hz, r, bW, b7⟩
         have hne : a ≠ r := fun h => ha (h ▸ bW)
         exact ⟨⟨hz, Or.inr ⟨r, bW, b7⟩⟩, fun b6 => M3.mp (l hne) b6 b7⟩
      rw [h1, h2] at a0; simpa [Finset.set_biUnion_insert] using a0
   rw [bn univ]; exact Mc M4
  have bS : ofReal ((bD + 1 : ℝ) * wMin) ≤ ofReal B := by
   calc ofReal ((bD + 1 : ℝ) * wMin)
       = ∑ _r : Fin (bD + 1), ofReal wMin := by
         rw [ofReal_mul (by positivity : (0 : ℝ) ≤ (bD + 1 : ℝ)),
           sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
           ← ofReal_natCast]; push_cast; rfl
     _ ≤ ∑ r : Fin (bD + 1), H1 (an ∩ a4 ⁻¹' bk r) := ME fun r _ => j (az ⟨r.val, by omega⟩)
           (az ⟨r.val + 1, by omega⟩) (M0.mp aA r.val (r.val + 1)
             (by omega) (by omega) (by omega)) (a1 r)
     _ ≤ H1 an := aL
     _ ≤ ofReal B := ab
  have := (ofReal_le_ofReal_iff a6).mp bS; linarith
 let Ti : Fin D.n → Set ℝ := fun i => {t : ℝ | ∃ ht : t ∈ bl, (g t ht).choose = i}
 have ah : bl ⊆ ⋃ i ∈ a3, Ti i := fun t ht =>
  Set.mem_iUnion₂.mpr ⟨(g t ht).choose, Mz.mpr ⟨My _, ⟨t, ht⟩, rfl⟩, ht, rfl⟩
 have v : a3.Nonempty := by
  rcases av with ⟨t0, ht0⟩
  exact ⟨(g t0 ht0).choose, Mz.mpr ⟨My _, ⟨t0, ht0⟩, rfl⟩⟩
 have aK : ofReal (tHi - tLo - (L : ℝ) * B) ≤ ∑ i ∈ a3, volume (Ti i) :=
  aj.trans ((Mc ah).trans (measure_biUnion_finset_le a3 Ti))
 have aC : ∀ i, volume (Ti i) < ⊤ := fun i =>
  Ma (Mc fun _ ⟨ht, _⟩ => ht.1)
   (by rw [WB]; exact eT)
 have aF : ∃ idx ∈ a3, ofReal ((tHi - tLo - (L : ℝ) * B) / (bD + 1 : ℝ)) ≤ volume (Ti idx) := by
  by_contra hA1
  have aH : (∑ i ∈ a3, volume (Ti i)) < ofReal (tHi - tLo - (L : ℝ) * B) := by
   calc (∑ i ∈ a3, volume (Ti i))
       < ∑ _i ∈ a3, ofReal ((tHi - tLo - (L : ℝ) * B) / (bD + 1 : ℝ)) :=
         ENNReal.sum_lt_sum_of_nonempty v fun i hi => UF.mp fun h => hA1 ⟨i, hi, h⟩
     _ = (a3.card : ℝ≥0∞) * ofReal ((tHi - tLo - (L : ℝ) * B) / (bD + 1 : ℝ)) := by
         rw [sum_const, nsmul_eq_mul]
     _ ≤ ((bD + 1 : ℕ) : ℝ≥0∞) * ofReal ((tHi - tLo - (L : ℝ) * B) / (bD + 1 : ℝ)) := by gcongr
     _ = ofReal (tHi - tLo - (L : ℝ) * B) := by
         rw [show ((bD + 1 : ℕ) : ℝ≥0∞) = ofReal (bD + 1 : ℝ) by
           rw [← ofReal_natCast]; push_cast; rfl,
           ← ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
  exact UG.mpr aK aH
 rcases aF with ⟨idx, aw, ax⟩
 have aP : (Ti idx).Nonempty := by
  rcases (Mz.mp aw).2 with ⟨t, ht⟩
  exact ⟨t.1, t.2, ht⟩
 refine ⟨idx, Ti idx, fun _ ⟨ht, _⟩ => ht.1, aP,
  fun t ⟨ht, heq⟩ => heq ▸ (g t ht).choose_spec.1,
  (X8 (aC idx).ne).mp ax, ?_⟩
 intro bR bF bE bu bv bs aU; subst bR
 have aS : a3.card = 1 := le_antisymm aq (Finset.one_le_card.mpr v)
 have aJ : (Ioo bF bE \ (a4 '' an)).Nonempty := by
  by_contra hem
  have ay : Ioo bF bE ⊆ bH := fun t ht =>
   ⟨⟨Ma bu ht.1, XN ht.2 bs⟩, by by_contra h; exact hem ⟨t, ht, h⟩⟩
  have hle := (Mc ay).trans aD; rw [WB] at hle
  exact UF.mpr (ofReal_lt_ofReal_iff (Wf.mpr bv) |>.mpr aU) hle
 rcases aJ with ⟨bi, al, am⟩
 have b2 : bi ∈ bl := ⟨⟨Ma bu al.1, XN al.2 bs⟩, am⟩
 have aV : (g bi b2).choose ∈ a3 := Mz.mpr ⟨My _, ⟨bi, b2⟩, rfl⟩
 have aE : (g bi b2).choose = idx := Finset.card_le_one_iff.mp aS.le aV aw
 exact ⟨bi, ⟨b2, aE⟩, al.1, al.2⟩
private lemma VY (g : PL ≃ᵢ PL) (p e : PL) (he : ‖e‖ = 1)
 {T : Set ℝ} {an : Set PL} (j : (H1 an).toReal < (volume T).toReal)
 (d : H1 an < ⊤) (q : volume T < ⊤) {M : ℕ} (sU sV : Fin M → PL)
 (aj : ∀ t ∈ T, g (p + t • e) ∈ an ∪ ⋃ r : Fin M, segment ℝ (sU r) (sV r)) :
 ∃ r : Fin M, sU r ≠ sV r ∧ zy (sV r - sU r) (g p - sU r) = 0 ∧
  zy (sV r - sU r) (g (p + e) - g p) = 0 := by
 have ad : Isometry (fun t : ℝ => g (p + t • e)) :=
  g.isometry.comp (Isometry.of_dist_eq fun t₁ t₂ => by
   rw [W1, Uq, ← Xn, X5, he, XB, norm_eq_abs, WD])
 let aw := (fun t : ℝ => g (p + t • e)) '' T
 have o : H1 aw = volume T := by
  rw [ad.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
 have i : ¬ H1 (aw \ an) = 0 := by
  intro h0
  have hle : H1 aw ≤ H1 an :=
   calc H1 aw ≤ H1 ((aw \ an) ∪ an) := Mc fun z hz => by
         exact (Classical.em (z ∈ an)).symm.imp (fun h => ⟨hz, h⟩) id
     _ ≤ H1 (aw \ an) + H1 an := Md _ _
     _ = H1 an := by rw [h0, XE]
  rw [o] at hle; exact UF.mpr j (Mq d.ne hle)
 have b : aw \ an ⊆ ⋃ r : Fin M, aw ∩ segment ℝ (sU r) (sV r) := by
  rintro _ ⟨⟨t, ht, rfl⟩, ar⟩
  rcases (aj t ht).resolve_left ar with hU
  rcases M2.mp hU with ⟨r, hr⟩
  exact M2.mpr ⟨r, ⟨t, ht, rfl⟩, hr⟩
 have ab : ∃ r : Fin M, H1 (aw ∩ segment ℝ (sU r) (sV r)) ≠ 0 := by
  by_contra hA1
  have v : ∀ r, H1 (aw ∩ segment ℝ (sU r) (sV r)) = 0 :=
   fun r => Classical.not_not.mp fun h => hA1 ⟨r, h⟩
  have h0 : H1 (aw \ an) ≤ 0 :=
   calc H1 (aw \ an) ≤ H1 (⋃ r : Fin M, aw ∩ segment ℝ (sU r) (sV r)) :=
         Mc b
     _ ≤ ∑ r : Fin M, H1 (aw ∩ segment ℝ (sU r) (sV r)) := Mf H1 _
     _ = 0 := by simp [v]
  have hle : H1 aw ≤ H1 an := by
   calc H1 aw ≤ H1 (aw ∩ an ∪ aw \ an) :=
         Mc fun z hz => (Classical.em (z ∈ an)).imp (fun hb => ⟨hz, hb⟩) (fun hb => ⟨hz, hb⟩)
     _ ≤ H1 (aw ∩ an) + H1 (aw \ an) := Md _ _
     _ ≤ H1 an + 0 := add_le_add (Mc M5) h0
     _ = H1 an := XD _
  rw [o] at hle; exact UF.mpr j (Mq d.ne hle)
 let _ := q
 rcases ab with ⟨r, ae⟩
 have am : ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ g (p + t₁ • e) ∈ segment ℝ (sU r) (sV r) ∧
  g (p + t₂ • e) ∈ segment ℝ (sU r) (sV r) := by
  by_contra hno
  have af : (aw ∩ segment ℝ (sU r) (sV r)).Subsingleton := by
   rintro _ ⟨⟨t₁, _, rfl⟩, au⟩ _ ⟨⟨t₂, _, rfl⟩, av⟩
   by_cases heq : t₁ = t₂
   · rw [heq]
   · exact (hno ⟨t₁, t₂, heq, au, av⟩).elim
  rcases (aw ∩ segment ℝ (sU r) (sV r)).eq_empty_or_nonempty with hem | ⟨w, hw⟩
  · simp [hem] at ae
  · rw [(Set.subsingleton_iff_singleton hw).mp af, ZB] at ae; exact ae rfl
 rcases am with ⟨t₁, t₂, al, au, av⟩
 have u : sU r ≠ sV r := fun heq => by
  rw [heq, segment_same, UT] at au av; have := ad.injective (au.trans av.symm); exact al this
 rcases zP g with ⟨c, s, ε, hcs, hε, _, hg⟩
 let R := zI c s ε hcs hε
 have ah : ∀ t : ℝ, g (p + t • e) = g p + t • R e := fun t => by
  rw [hg (p + t • e), hg p, Xr, Xq]; abel
 have l : ∀ {w : PL}, w ∈ segment ℝ (sU r) (sV r) →
  zy (sV r - sU r) (w - sU r) = 0 := fun hw => by
  rcases Zw.mp hw with ⟨τ, _, rfl⟩
  have : (1 - τ) • sU r + τ • sV r - sU r = τ • (sV r - sU r) := by rw [Xn, Xp, Xm]; abel
  rw [this, zE, zA, Xz]
 have ao := l au; rw [ah t₁] at ao; have aq := l av; rw [ah t₂] at aq
 have aa : (t₁ - t₂) * zy (sV r - sU r) (R e) = 0 := by
  have h1 : g p + t₁ • R e - sU r = (g p - sU r) + t₁ • R e := by abel
  have h2 : g p + t₂ • R e - sU r = (g p - sU r) + t₂ • R e := by abel
  rw [h1, zC, zE] at ao; rw [h2, zC, zE] at aq; linarith
 have ag : zy (sV r - sU r) (R e) = 0 := (X3.mp aa).resolve_left (WL.mpr al)
 have ak : zy (sV r - sU r) (g p - sU r) = 0 := by
  have h1 : g p + t₁ • R e - sU r = (g p - sU r) + t₁ • R e := by abel
  rw [h1, zC, zE, ag, Xz, XD] at ao; exact ao
 have hge : g (p + e) - g p = R e := by simpa using sub_eq_of_eq_add' (ah 1)
 exact ⟨r, u, ak, hge ▸ ag⟩
private lemma VZ (g : PL ≃ᵢ PL) (p e₀ e₁ w₀ w₁ : PL)
 (ag : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (aj : w₀ ≠ 0) (ak : w₁ ≠ 0)
 (h0 : zy w₀ (g (p + e₀) - g p) = 0) (h1 : zy w₁ (g (p + e₁) - g p) = 0) :
 zy w₀ w₁ ^ 2 = zy e₀ e₁ ^ 2 * (‖w₀‖ ^ 2 * ‖w₁‖ ^ 2) := by
 rcases zP g with ⟨c, s, ε, hcs, hε, _, hg⟩
 let R := zI c s ε hcs hε
 have aa : g (p + e₀) - g p = R e₀ := by rw [hg (p + e₀), hg p, Xr]; abel
 have ab : g (p + e₁) - g p = R e₁ := by rw [hg (p + e₁), hg p, Xr]; abel
 rw [aa] at h0; rw [ab] at h1; let f₀ := ‖w₀‖⁻¹ • w₀; let f₁ := ‖w₁‖⁻¹ • w₁
 have l : 0 < ‖w₀‖ := Uu.mpr aj; have o : 0 < ‖w₁‖ := Uu.mpr ak
 have e : ∀ {w u : PL}, 0 < ‖w‖ → ‖u‖ = 1 → zy w u = 0 → u = ‖w‖⁻¹ • w ∨ u = -(‖w‖⁻¹ • w) := by
  intro w u ah hu af; let f := ‖w‖⁻¹ • w
  have hf : ‖f‖ = 1 := by simp [f, X5, W5 ah.ne']
  have i : zy f u = 0 := by simp [f, zF, af]
  have j := zG f u; rw [i, hf, hu] at j
  rcases sq_eq_one_iff.mp (show (@inner ℝ PL _ f u) ^ 2 = 1 by linarith) with hd | hd
  · left; refine X2.mp (Uw.mp (Uz.mp ?_))
    rw [Us, hu, hf, show @inner ℝ PL _ u f = 1 by rw [Wk, hd]]; ring
  · right; refine eq_neg_of_add_eq_zero_left (Uw.mp (Uz.mp ?_))
    rw [norm_add_sq_real, hu, hf, show @inner ℝ PL _ u f = -1 by rw [Wk, hd]]; ring
 have ad := e l (by rw [R.norm_map, ag]) h0; have ae := e o (by rw [R.norm_map, he1]) h1
 have b : zy (R e₀) (R e₁) ^ 2 = zy e₀ e₁ ^ 2 := by rw [zJ, mul_pow, hε, XC]
 have d : zy (R e₀) (R e₁) ^ 2 = (‖w₀‖⁻¹ ^ 2 * ‖w₁‖⁻¹ ^ 2) * zy w₀ w₁ ^ 2 := by
  rcases ad with r | r <;> rcases ae with v | v <;>
   rw [r, v] <;>
   simp only [zy, zi, zj, zk, zl] <;> ring
 rw [b] at d
 have q : ‖w₀‖ ^ 2 * ‖w₁‖ ^ 2 ≠ 0 := by positivity
 calc zy w₀ w₁ ^ 2
     = (‖w₀‖ ^ 2 * ‖w₁‖ ^ 2) * ((‖w₀‖⁻¹ ^ 2 * ‖w₁‖⁻¹ ^ 2) * zy w₀ w₁ ^ 2) := by field_simp
   _ = zy e₀ e₁ ^ 2 * (‖w₀‖ ^ 2 * ‖w₁‖ ^ 2) := by rw [← d]; ring
private noncomputable def V2 : ℕ → PL
 | 0 => qb
 | 1 => qb
 | 2 => qe
 | r + 3 => (Vz r).ap qh
private noncomputable def V3 : ℕ → PL
 | 0 => qe
 | 1 => qf
 | 2 => qf
 | r + 3 => (Vz r).ap qc
private lemma V4 {m : ℕ} {α β : Fin (m + 3)}
 (aa : zy (V3 α.val - V2 α.val) (V3 β.val - V2 β.val) ^ 2 =
  Z1 ^ 2 * (‖V3 α.val - V2 α.val‖ ^ 2 * ‖V3 β.val - V2 β.val‖ ^ 2)) :
 ∃ k ≤ m,
  let o := (Vz k).ap qb; let f₁ := (Vz k).ot qc; let f₀ := (Vz k).ot qa
  zy (V3 α.val - V2 α.val) (o - V2 α.val) = 0 ∧
  zy (V3 β.val - V2 β.val) (o - V2 β.val) = 0 ∧
  ((zy f₁ (V3 α.val - V2 α.val) = 0 ∧ zy f₀ (V3 β.val - V2 β.val) = 0) ∨
   (zy f₀ (V3 α.val - V2 α.val) = 0 ∧ zy f₁ (V3 β.val - V2 β.val) = 0)) := by
 let d0 : PL := qc; let d1 : PL := qa; let d2 : PL := Qc.ot qc; let d3 : PL := Qc.ot qa
 have hdir_class : ∀ r : ℕ, r < m + 3 → (r = 0 ∧ ∃ lam ≠ (0 : ℝ), V3 r - V2 r = lam • d0) ∨
  ((∃ k ≤ m, Even k ∧ V2 r = (Vz k).ap qb ∧ ∃ lam ≠ (0 : ℝ), V3 r - V2 r = lam • d1)) ∨
  (r = 2 ∧ ∃ lam ≠ (0 : ℝ), V3 r - V2 r = lam • d2) ∨ ((∃ k ≤ m, Odd k ∧ V2 r = (Vz k).ap qb ∧
   ∃ lam ≠ (0 : ℝ), V3 r - V2 r = lam • d3)) := by
  intro r hr
  match r with
  | 0 =>
    left; refine ⟨rfl, ZT, by norm_num [ZT], ?_⟩
    apply za <;> simp [V2, V3, qb, qe, d0, qc]
  | 1 =>
    right; left; refine ⟨0, Nat.zero_le m, Even.zero, ?_, ZS, by norm_num [ZS], ?_⟩
    · simp [V2, Vz, zQ.zW]
    · apply za <;> simp [V2, V3, qb, qf, d1]
  | 2 =>
    right; right; left; refine ⟨rfl, (-ZU), by norm_num [ZU, ZN, ZT], ?_⟩
    have ho : d2 = Qa := by apply za <;> simp [d2, Qc, zI, qc]
    have h1 : qe - qh = (1 - qg) • (qe - qf) := by rw [qi]; simp [Xn, Xm]; abel
    change qf - qe = (-ZU) • d2
    rw [ho, Qa, h1, Xl, Xl, show -ZU * (ZN * ZT)⁻¹ * (1 - qg) = -1
     by norm_num [ZU, ZN, ZT, qg], neg_one_smul, neg_sub]
  | r' + 3 =>
    have af : r' + 1 ≤ m := by omega
    have aC : V2 (r' + 3) = (Vz (r' + 1)).ap qb := by simp [V2, Vz, zQ.zX, Qg]
    have aD : V3 (r' + 3) = (Vz (r' + 1)).ap qf := by simp [V3, Vz, zQ.zX, Qi]
    have ae : V3 (r' + 3) - V2 (r' + 3) = ((ZN ^ (r' + 1)) * ZS) • (Vz (r' + 1)).ot qa := by
     rw [aC, aD]
     have aG : qf - qb = ZS • qa := by apply za <;> simp [qf, qb, qa]
     simp only [zQ.ap, Uq, VB]; rw [← Xm, ← map_sub, aG, Xq, Xl]
    have g : ZN ^ (r' + 1) * ZS ≠ 0 := by simp only [ZN, ZS]; positivity
    rcases even_or_odd (r' + 1) with he | ho
    · right; left; refine ⟨r' + 1, af, he, aC, ZN ^ (r' + 1) * ZS, g, ?_⟩
      rw [ae, (VV (r' + 1)).1 he]
    · right; right; right; refine ⟨r' + 1, af, ho, aC, ZN ^ (r' + 1) * ZS, g, ?_⟩
      rw [ae, (VV (r' + 1)).2 ho]
 have aq : ‖d0‖ = 1 ∧ ‖d1‖ = 1 ∧ ‖d2‖ = 1 ∧ ‖d3‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zq]; simp [d0, qc]
  · rw [zq]; simp [d1, qa, Z2]
  · simp only [d2, W0]; rw [zq]; simp [qc]
  · simp only [d3, W0]; rw [zq]; simp [qa, Z2]
 have d : ∀ {u v : PL} {lam₁ lam₂ : ℝ}, lam₁ ≠ 0 → lam₂ ≠ 0 → ‖u‖ = 1 → ‖v‖ = 1 →
  V3 α.val - V2 α.val = lam₁ • u → V3 β.val - V2 β.val = lam₂ • v →
  zy u v ^ 2 = Z1 ^ 2 := by
  intro u v lam₁ lam₂ h1 h2 hu hv he1 he2
  rw [he1, he2, zF, zE, X5, X5, hu, hv, XB, XB, norm_eq_abs, norm_eq_abs] at aa
  have aj : lam₁ ^ 2 * lam₂ ^ 2 ≠ 0 := by positivity
  have : (lam₁ ^ 2 * lam₂ ^ 2) * zy u v ^ 2 = (lam₁ ^ 2 * lam₂ ^ 2) * Z1 ^ 2 := by
   rw [sq_abs, sq_abs] at aa; linarith
  exact mul_left_cancel₀ aj this
 have e : Z1 ^ 2 ≠ 0 := (WP Z4).ne'
 have w : Z1 ^ 2 < 1 / 100 := by have := Z2; simp only [Z0] at this; linarith
 have ab : (1 / 2 : ℝ) < py Qa ^ 2 := by
  simp only [Qa, qe, qh, qc, qd, qa, zl, zh, zf, J]; have hcs := Z2
  simp only [ZN, qg, ZV, ZS, ZT, Z0] at hcs ⊢; nlinarith
 have i : zy d0 d2 ^ 2 ≠ Z1 ^ 2 := by
  have h : zy d0 d2 = py Qa := by simp [zy, d0, qc, d2, Qc, zI]
  rw [h]; linarith
 have j : zy d0 d3 ^ 2 ≠ Z1 ^ 2 := by
  have h : zy d0 d3 = py Qa * Z0 - px Qa * Z1 := by simp [zy, d0, qc, d3, qa, Qc, zI]; ring
  have aA : |px Qa| ≤ 1 := by have := Qb; nlinarith [sq_abs (px Qa), UC (py Qa)]
  have aB : (7 / 10 : ℝ) < py Qa ∨ py Qa < -(7 / 10 : ℝ) := by
   by_contra hc
   have h1 : -(7 / 10 : ℝ) ≤ py Qa := UG.mp fun h => hc (Or.inr h)
   have h2 : py Qa ≤ 7 / 10 := UG.mp fun h => hc (Or.inl h)
   nlinarith
  have hs := Z3
  have aw : (99 / 100 : ℝ) < Z0 := by norm_num [Z0]
  have ax : (1 / 2 : ℝ) < |zy d0 d3| := by
   rw [h]
   rcases abs_le.mp aA with ⟨hx1, hx2⟩
   rcases aB with hp | hn
   · exact XN (by nlinarith) (le_abs_self _)
   · exact XN (by nlinarith) (neg_le_abs _)
  have : (1 / 4 : ℝ) < zy d0 d3 ^ 2 := by rw [← sq_abs]; nlinarith
  linarith
 have l : zy d1 d2 ^ 2 ≠ Z1 ^ 2 := by
  have h : zy d1 d2 = Z0 * py Qa - Z1 * px Qa := by simp [zy, d1, qa, d2, qc, Qc, zI]
  have h2 : zy d0 d3 = py Qa * Z0 - px Qa * Z1 := by simp [zy, d0, qc, d3, qa, Qc, zI]; ring
  have heq : zy d1 d2 = zy d0 d3 := by rw [h, h2]; ring
  rw [heq]; exact j
 have p : zy d1 d3 ^ 2 ≠ Z1 ^ 2 := by
  have h : zy d1 d3 = (Z0 ^ 2 - Z1 ^ 2) * py Qa - 2 * Z1 * Z0 * px Qa := by
   simp [zy, d1, qa, d3, Qc, zI]; ring
  have aA := abs_le.mp (show |px Qa| ≤ 1 by
   have := Qb; nlinarith [sq_abs (px Qa), UC (py Qa)])
  have hs := Z3
  have aw : (99 / 100 : ℝ) < Z0 ∧ Z0 < 1 := by norm_num [Z0]
  have am : (9 / 10 : ℝ) < Z0 ^ 2 - Z1 ^ 2 := by nlinarith
  have ax : (1 / 4 : ℝ) < zy d1 d3 ^ 2 := by
   rw [h]
   have au : (7 / 10 : ℝ) < |py Qa| := by
    have ad : py Qa = -((ZN * ZT)⁻¹ * (qg * ZV)) * Z1 := by
     simp only [Qa, qe, qh, qc, qd, qa, zl, zh, zf, J]; ring
    have q : py Qa < -(7 / 10 : ℝ) := by
     rw [ad]; have hs := Z3.1
     have hc : (49 : ℝ) < (ZN * ZT)⁻¹ * (qg * ZV) := by norm_num [ZN, ZT, qg, ZV, ZS]
     nlinarith only [hs, hc, Z4]
    exact XN (by linarith) (neg_le_abs _)
   have h1 : (63 / 100 : ℝ) < (Z0 ^ 2 - Z1 ^ 2) * |py Qa| := by nlinarith only [am, au]
   have h2 : |2 * Z1 * Z0 * px Qa| ≤ 2 * Z1 := by
    rw [abs_mul, abs_mul, XH (Wc (by norm_num) Z4),
     XH (by linarith only [aw.1])]
    have ar : |px Qa| ≤ 1 := abs_le.mpr aA
    have al : Z0 * |px Qa| ≤ 1 := by nlinarith only [aw.1, aw.2, ar, abs_nonneg (px Qa)]
    nlinarith only [al, hs.1]
   have ak : (1 / 2 : ℝ) < |(Z0 ^ 2 - Z1 ^ 2) * py Qa - 2 * Z1 * Z0 * px Qa| := by
    have h3 := abs_sub_abs_le_abs_sub ((Z0 ^ 2 - Z1 ^ 2) * py Qa) (2 * Z1 * Z0 * px Qa)
    rw [abs_mul, XH (by linarith only [am])] at h3; linarith only [h1, h2, h3, hs.2]
   nlinarith only [ak, sq_abs ((Z0 ^ 2 - Z1 ^ 2) * py Qa - 2 * Z1 * Z0 * px Qa)]
  linarith
 have b : ∀ k : ℕ, Even k → zy (V3 0 - V2 0) ((Vz k).ap qb - V2 0) = 0 := by
  intro k hk; have ao : (Vz k).ap qb ∈ segment ℝ qb qe := ((VS k).1 hk).1 ⟨qb, Mk _ _, rfl⟩
  rcases Zw.mp ao with ⟨s, _, av⟩
  rw [← av]; simp only [V2, V3]
  have : (1 - s) • qb + s • qe - qb = s • (qe - qb) := by rw [Xn, Xp, Xm]; abel
  rw [this, zE, zA, Xz]
 have c : ∀ k : ℕ, Odd k → zy (V3 2 - V2 2) ((Vz k).ap qb - V2 2) = 0 := by
  intro k hk; have ao : (Vz k).ap qb ∈ segment ℝ qe qf := ((VS k).2 hk).1 ⟨qb, Mk _ _, rfl⟩
  rcases Zw.mp ao with ⟨s, _, av⟩
  rw [← av]; simp only [V2, V3]
  have : (1 - s) • qe + s • qf - qe = s • (qf - qe) := by rw [Xn, Xp, Xm]; abel
  rw [this, zE, zA, Xz]
 rcases hdir_class α.val α.isLt with
  ⟨hα0, lam₁, ag, he1⟩ | ⟨k, hk, az, aE, lam₁, ag, he1⟩ |
  ⟨hα2, lam₁, ag, he1⟩ | ⟨k, hk, hko, aE, lam₁, ag, he1⟩ <;>
  rcases hdir_class β.val β.isLt with
   ⟨hβ0, lam₂, ah, he2⟩ | ⟨k', ay, an, aF, lam₂, ah, he2⟩ |
   ⟨hβ2, lam₂, ah, he2⟩ | ⟨k', ay, hko', aF, lam₂, ah, he2⟩
 · exfalso; have := d ag ah aq.1 aq.1 he1 he2; rw [zA] at this; exact e (by linarith)
 · refine ⟨k', ay, hα0 ▸ b k' an, by rw [aF, XG]; simp [zy], Or.inl ?_⟩
   rw [(VV k').1 an, (VV k').1 an, he1, he2]; simp [d0, d1, zE, zA]
 · exact absurd (d ag ah aq.1 aq.2.2.1 he1 he2) i
 · exact absurd (d ag ah aq.1 aq.2.2.2 he1 he2) j
 · refine ⟨k, hk, by rw [aE, XG]; simp [zy], hβ0 ▸ b k az, Or.inr ?_⟩
   rw [(VV k).1 az, (VV k).1 az, he1, he2]; simp [d0, d1, zE, zA]
 · exfalso; have := d ag ah aq.2.1 aq.2.1 he1 he2; rw [zA] at this; exact e (by linarith)
 · exact absurd (d ag ah aq.2.1 aq.2.2.1 he1 he2) l
 · exact absurd (d ag ah aq.2.1 aq.2.2.2 he1 he2) p
 · exfalso; have := d ag ah aq.2.2.1 aq.1 he1 he2; rw [zB, neg_sq] at this; exact i this
 · exfalso; have := d ag ah aq.2.2.1 aq.2.1 he1 he2; rw [zB, neg_sq] at this; exact l this
 · exfalso; have := d ag ah aq.2.2.1 aq.2.2.1 he1 he2; rw [zA] at this; exact e (by linarith)
 · refine ⟨k', ay, by rw [hα2]; exact c k' hko', by rw [aF, XG]; simp [zy], Or.inl ?_⟩
   rw [(VV k').2 hko', (VV k').2 hko', he1, he2]; simp [d2, d3, zE, zA]
 · exfalso; have := d ag ah aq.2.2.2 aq.1 he1 he2; rw [zB, neg_sq] at this; exact j this
 · exfalso; have := d ag ah aq.2.2.2 aq.2.1 he1 he2; rw [zB, neg_sq] at this; exact p this
 · refine ⟨k, hk, by rw [aE, XG]; simp [zy], by rw [hβ2]; exact c k hko, Or.inr ?_⟩
   rw [(VV k).2 hko, (VV k).2 hko, he1, he2]; simp [d2, d3, zE, zA]
 · exfalso; have := d ag ah aq.2.2.2 aq.2.2.2 he1 he2; rw [zA] at this; exact e (by linarith)
private lemma V5 (D : Ge qM qN) (m : ℕ) {j : Fin D.n}
 {z : PL} (hz : z ∈ frontier (D.move j '' D.piece j)) :
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 z ∈ (seamB ∩ interior (VE m)) ∪ (⋃ k : Fin m, seamB ∩ interior (VG k.val)) ∪
  ⋃ α : Fin (m + 3), segment ℝ (V2 α.val) (V3 α.val) := by
 intro seamB
 have hzB : z ∈ qN := by
  have g : IsClosed (D.move j '' D.piece j) := (z4 (D.move j) (D.polygonal j)).1.isClosed
  exact D.coverMoved ▸ M2.mpr ⟨j, g.closure_eq ▸ hz.1⟩
 by_cases c : z ∈ frontier qN
 · right; rw [qN, qT.fE] at c
   rcases M2.mp c with ⟨i, hi⟩
   fin_cases i
   · exact M2.mpr ⟨⟨0, by omega⟩, hi⟩
   · exact M2.mpr ⟨⟨2, by omega⟩, hi⟩
   · exact M2.mpr ⟨⟨1, by omega⟩, by rw [Mm]; exact hi⟩
 · have hzSeam : z ∈ seamB := ⟨M2.mpr ⟨j, hz⟩, c⟩
   have b : ∀ M : ℕ, z ∈ qN → z ∈ VE M ∨ ∃ k < M, z ∈ VG k := by
    intro M; induction M with
    | zero => intro h; exact Or.inl (VM.symm ▸ h)
    | succ M ih =>
      intro h
      rcases ih h with hM | ⟨k, hk, u⟩
      · rw [← (VO M).1] at hM
        rcases hM with hQ | e
        · exact Or.inr ⟨M, by omega, hQ⟩
        · exact Or.inl e
      · exact Or.inr ⟨k, by omega, u⟩
   rcases b m hzB with v | ⟨k, hk, u⟩
   · by_cases r : z ∈ interior (VE m)
     · exact Or.inl (Or.inl ⟨hzSeam, r⟩)
     · have d : z ∈ frontier (VE m) := ⟨Mi v, r⟩
       change z ∈ frontier ((Vz m).toHomeomorph '' qN) at d
       rw [← (Vz m).toHomeomorph.image_frontier, qN, qT.fE] at d
       rcases d with ⟨w, hw, rfl⟩
       rcases M2.mp hw with ⟨i, hi⟩
       fin_cases i
       · exact absurd ((VT m).1 ⟨w, hi, rfl⟩) c
       · exact absurd ((VT m).2 ⟨w, hi, rfl⟩) c
       · rcases Nat.eq_zero_or_pos m with rfl | p
         · exfalso; apply c
           rw [qN, qT.fE]
           exact M2.mpr ⟨2, by
            change w ∈ segment ℝ qf qb at hi; change (Vz 0).ap w ∈ segment ℝ qf qb
            simpa [Vz, zQ.zW] using hi⟩
         · right; refine M2.mpr ⟨⟨(m - 1) + 3, by omega⟩, ?_⟩
           have o : m = (m - 1) + 1 := by omega
           change (Vz m).ap w ∈ segment ℝ (V2 ((m - 1) + 3)) (V3 ((m - 1) + 3))
           have heq : (Vz m).ap w = (Vz (m - 1)).ap (Qc.ap w) := by
            simp only [Vz]; rw [o]; exact zQ.zX Qc (m - 1) w
           rw [heq]
           have q : Qc.ap w ∈ segment ℝ qh qc := by
            change w ∈ segment ℝ qf qb at hi; have := Qc.iS qf qb ▸ MK Qc.ap hi
            rwa [Qi, Qg, Mm] at this
           have hu : V2 ((m - 1) + 3) = (Vz (m - 1)).ap qh := by simp [V2]
           have hv : V3 ((m - 1) + 3) = (Vz (m - 1)).ap qc := by simp [V3]
           rw [hu, hv, ← (Vz (m - 1)).iS]; exact MK (Vz (m - 1)).ap q
   · by_cases r : z ∈ interior (VG k)
     · exact Or.inl (Or.inr (M2.mpr ⟨⟨k, hk⟩, hzSeam, r⟩))
     · have d : z ∈ frontier (VG k) := ⟨Mi u, r⟩
       change z ∈ frontier ((Vz k).toHomeomorph '' qO) at d
       rw [← (Vz k).toHomeomorph.image_frontier, qO, qU.fE] at d
       rcases d with ⟨w, hw, rfl⟩
       rcases M2.mp hw with ⟨i, hi⟩
       fin_cases i
       · exfalso; apply c; apply (VT k).1
         change w ∈ segment ℝ qb qc at hi; refine ⟨w, Zx ⟨Mk _ _, ?_⟩ hi, rfl⟩
         refine Zw.mpr ⟨1 / ZT, by norm_num [ZT], ?_⟩
         apply za <;> norm_num [qb, qc, qe, ZT]
       · right; refine M2.mpr ⟨⟨k + 3, by omega⟩, ?_⟩
         change w ∈ segment ℝ qc qh at hi; rw [Mm] at hi
         change (Vz k).ap w ∈ segment ℝ (V2 (k + 3)) (V3 (k + 3))
         have hu : V2 (k + 3) = (Vz k).ap qh := by simp [V2]
         have hv : V3 (k + 3) = (Vz k).ap qc := by simp [V3]
         rw [hu, hv, ← (Vz k).iS]; exact MK (Vz k).ap hi
       · exfalso; apply c; apply (VT k).2
         change w ∈ segment ℝ qh qf at hi; refine ⟨w, Zx ⟨?_, Ml _ _⟩ hi, rfl⟩
         exact Zw.mpr ⟨1 - qg, by norm_num [qg, ZN], by rw [qi, Ss0]⟩
       · rcases Nat.eq_zero_or_pos k with rfl | l
         · exfalso; apply c; rw [qN, qT.fE]
           exact M2.mpr ⟨2, by
            change w ∈ segment ℝ qf qb at hi; change (Vz 0).ap w ∈ segment ℝ qf qb
            simpa [Vz, zQ.zW] using hi⟩
         · right; refine M2.mpr ⟨⟨(k - 1) + 3, by omega⟩, ?_⟩
           have hk1 : k = (k - 1) + 1 := by omega
           change (Vz k).ap w ∈ segment ℝ (V2 ((k - 1) + 3)) (V3 ((k - 1) + 3))
           have heq : (Vz k).ap w = (Vz (k - 1)).ap (Qc.ap w) := by
            simp only [Vz]; rw [hk1]; exact zQ.zX Qc (k - 1) w
           rw [heq]
           have q : Qc.ap w ∈ segment ℝ qh qc := by
            change w ∈ segment ℝ qf qb at hi; have := Qc.iS qf qb ▸ MK Qc.ap hi
            rwa [Qi, Qg, Mm] at this
           have hu : V2 ((k - 1) + 3) = (Vz (k - 1)).ap qh := by simp [V2]
           have hv : V3 ((k - 1) + 3) = (Vz (k - 1)).ap qc := by simp [V3]
           rw [hu, hv, ← (Vz (k - 1)).iS]; exact MK (Vz (k - 1)).ap q
private lemma V6 {t : ℝ} (ht0 : 0 < t) (ht1 : t < ZS) : Q7 t ⊆ interior qO := by
 have g : ZS ≠ 0 := by norm_num [ZS]
 have c : 0 < ZS := by norm_num [ZS]
 have b : t < 1 := XL ht1 (by norm_num [ZS]); intro z hz
 rcases Zv.mp hz with ⟨s, ⟨i, j⟩, rfl⟩
 rw [qO, qU.iE]; intro idx
 have o : ∀ p : PL, (1 - s) • (t • qc) + s • (t • qa) - p =
  (1 - s) • (t • qc - p) + s • (t • qa - p) := fun p => by
  simp only [Xm, Xn, Xp]; abel
 have l := Z4; fin_cases idx
 · change 0 < zy (qc - qb) (_ - qb)
   simp only [zy, qb, qc, qa, zg, zh, ze, zf, zk, zl, Z, J, XF, Xz, XE, XB, XA]; positivity
 · change 0 < zy (qh - qc) (_ - qc)
   have h1 := qU 1 0 (by intro h; cases h) (by intro h; cases h)
   have h2 := qU 1 3 (by intro h; cases h) (by intro h; cases h)
   have hv : t • qc - qc = (1 - t) • (qb - qc) := za (by simp only [qb, qc, zg, zk, Z]; ring)
    (by simp [qb, qc])
   have hu : t • qa - qc = (1 - t / ZS) • (qb - qc) + (t / ZS) • (qf - qc) := by
    apply za
    · simp only [qb, qc, qf, qa, zg, ze, zk, Z]; field_simp; ring
    · simp only [qb, qc, qf, qa, zh, zf, zl, J]; field_simp; ring
   rw [o, hv, hu, zC, zE, zE, zE, zC, zE, zE]
   exact add_pos_of_nonneg_of_pos (W9 (by linarith) (W9 (by linarith) h1.le))
    (Wc i (add_pos_of_pos_of_nonneg (Wc (Wf.mpr ((WV c).mpr ht1)) h1)
     (W9 (Wa ht0.le c.le) h2.le)))
 · change 0 < zy (qf - qh) (_ - qh)
   have d := qU 2 0 (by intro h; cases h) (by intro h; cases h)
   have e := qU 2 1 (by intro h; cases h) (by intro h; cases h)
   have hv : t • qc - qh = (1 - t) • (qb - qh) + t • (qc - qh) := by
    apply za <;> simp [qb, qc] <;> ring
   have hu : t • qa - qh = (1 - t / ZS) • (qb - qh) + (t / ZS) • (qf - qh) := by
    apply za <;> (simp [qb, qf, qa]; field_simp; ring)
   rw [o, hv, hu, zC, zE, zE, zC, zC, zE, zE, zE, zE, zA, Xz, XD]
   exact add_pos (Wc (by linarith) (add_pos (Wc (by linarith) d) (Wc ht0 e)))
    (Wc i (Wc (Wf.mpr ((WV c).mpr ht1)) d))
 · change 0 < zy (qb - qf) (_ - qf)
   simp only [zy, qb, qf, qc, qa, zg, zh, ze, zf, zk, zl, Z, J, zero_sub]
   have : 0 < (1 - s) * t * ZS * Z1 := Wc (Wc (Wc (by linarith) ht0) c) l; linarith
private lemma V7 {P : Set PL} (pC : IsClosed P)
 (d : H1 (frontier P) < ⊤) {τ tk : ℝ} (hτ0 : 0 < τ) (uH : τ ≤ ZQ) (v : ZQ < tk) (r : tk < ZP)
 (sP : Q7 tk ⊆ interior P) (c : Disjoint (Q7 τ) P) :
 τ * Z1 ≤ (H1 (frontier P ∩ (interior qO ∩ {z | Q0 z < tk}))).toReal := by
 let b : Set PL := frontier P ∩ (interior qO ∩ {z | Q0 z < tk})
 have aa : Ioo 0 (τ * Z1) ⊆ py '' b := by
  intro y ⟨hy0, hy1⟩; have al := Z4; have q : τ < tk := Ma uH v; let x0 := τ - QZ * y
  let x1 := tk - QZ * y
  have i : ∀ {u : ℝ}, 0 < u → y < u * Z1 → pt (u - QZ * y) y ∈ Q7 u := fun {u} hu hyu => by
   have am : 0 < u * Z1 := Wc hu al
   refine Zv.mpr ⟨y / (u * Z1), ⟨Wd hy0 am, (WV am).mpr hyu⟩, za ?_ ?_⟩
   · simp only [QZ, qc, qa, ze, zk, Z, XB]
     have h1 : 1 + Z0 ≠ 0 := by norm_num [Z0]
     have h2 : u * Z1 ≠ 0 := am.ne'; field_simp; linear_combination y * Z2
   · simp only [qc, qa, zf, zl, J, Xz, XE, W8 _ am.ne']
  have e : pt x0 y ∈ Q7 τ := i hτ0 hy1
  have g : pt x1 y ∈ Q7 tk := i (XL hτ0 q) (XL hy1 (by nlinarith))
  let γ : ℝ → PL := fun s => pt ((1 - s) * x0 + s * x1) y
  have gC : Continuous γ := zo (((W2.sub WH).mul W2).add (WH.mul W2)) W2
  let ad : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ P}
  have ah : (1 : ℝ) ∈ ad := ⟨⟨zero_le_one, le_rfl⟩, Mg (sP (by simpa [γ] using g))⟩
  let ab := sInf ad
  have ag : BddBelow ad := ⟨0, fun s hs => hs.1.1⟩
  have o : ab ∈ ad := (isClosed_Icc.inter (pC.preimage gC)).csInf_mem ⟨1, ah⟩ ag
  have p : 0 < ab := UD o.1.1 fun he => M3.mp c e (by simpa [γ, ← he] using o.2)
  have l : ab < 1 := by
   have aj : γ 1 ∈ interior P := sP (by simpa [γ] using g)
   rcases Wr.mp (Wg.preimage gC) 1 aj with ⟨δ, hδ, hδs⟩
   let s' := max (1 / 2) (1 - δ / 2); have j : s' < 1 := max_lt (by norm_num) (by linarith)
   refine Ma (csInf_le ag ⟨⟨XM (by norm_num) (le_max_left _ _), j.le⟩,
    Mg (hδs ?_)⟩) j
   rw [Wq, WD, abs_of_neg (sub_neg.mpr j)]; have : 1 - δ / 2 ≤ s' := K24 _ _; linarith
  have gR : γ ab ∈ frontier P := ⟨Mi o.2, fun ak => by
   rcases Wr.mp (Wg.preimage gC) ab ak with ⟨δ, hδ, hδs⟩
   let s' := max 0 (ab - δ / 2); have j : s' < ab := max_lt p (by linarith)
   exact UF.mpr j (csInf_le ag ⟨⟨le_max_left _ _, by linarith⟩, Mg (hδs (by
    rw [Wq, WD, abs_of_neg (sub_neg.mpr j)]; have : ab - δ / 2 ≤ s' := K24 _ _
    linarith))⟩)⟩
  have gL0 : Q0 (γ ab) < tk := by
   have : Q0 (γ ab) = (1 - ab) * τ + ab * tk := by simp [Q0, γ, x0, x1]; ring
   rw [this]; nlinarith
  have gQ : γ ab ∈ interior qO := by
   have ae : pt x0 y ∈ interior qO := V6 hτ0 (Ma uH (by norm_num [ZQ, ZS])) e
   have af : pt x1 y ∈ interior qO := V6 (XL hτ0 q) (by dsimp only [ZP] at r; exact r) g
   have w : γ ab = (1 - ab) • pt x0 y + ab • pt x1 y := za (by simp [γ]) (by simp [γ]; ring)
   rw [w]; exact (Zg qH).interior ae af (Wb.mpr l.le) p.le (XS 1 ab)
  exact ⟨γ ab, ⟨gR, gQ, gL0⟩, rfl⟩
 have hle : ofReal (τ * Z1) ≤ H1 b :=
  calc ofReal (τ * Z1) = volume (Ioo 0 (τ * Z1)) :=
        (WB.trans (by simp)).symm
    _ ≤ volume (py '' b) := Mc aa
    _ ≤ 1 * H1 b := ZF zw _
    _ = H1 b := XC _
 exact (X8 (Ma (Mc M4) d).ne).mp hle
private lemma level_excess_bounds (D : Ge qM qN) (k : ℕ) (ik : Fin D.n)
 (bf : D.move ik = VH k) {tk : ℝ} (aB : ZQ < tk) (aA : tk < ZP)
 (q : (Vy k).ap '' Q7 tk ⊆ interior (D.piece ik)) :
 let aR : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 let qk : ℝ := ZN ^ k
 let sA : ℝ := qk⁻¹ * (H1 (aR ∩ (interior (VD k) \ interior (VD (k + 1))))).toReal
 let sB : ℝ := qk⁻¹ * (H1 (seamB ∩ (interior (VE k) \ interior (VE (k + 1))))).toReal
 let Ek : ℝ := sA + sB - ZN * (1 + ZP)
 let aD : Set PL := (Vy k).ap '' openSegment ℝ qh qf \ frontier (D.piece ik)
 0 ≤ Ek ∧ (H1 (seamB ∩ interior (VG k))).toReal ≤ 2 * (qk * Ek) ∧
  (H1 (seamB ∩ interior (VG k))).toReal + (H1 aD).toReal ≤ 5 * (qk * Ek) ∧
  (∀ τ : ℝ, 0 < τ → τ ≤ ZQ → Disjoint ((Vz k).ap '' Q7 τ) (D.move ik '' D.piece ik) →
   2 * τ * Z1 ≤ Ek) := by
 intro aR seamB qk sA sB Ek aD; have aj : 0 < qk := K14 (by norm_num [ZN]) k
 have ⟨hS1, hS2, _⟩ := dissection_seam_balance qX.1 qY.1 D; let hA := (Vy k).toHomeomorph
 let hB := (Vz k).toHomeomorph; let P : Set PL := hA.symm '' D.piece ik
 have pC : IsClosed P := (hA.symm.isClosed_image).mpr (D.polygonal ik).1.isClosed
 rcases (D.polygonal ik).2.2.2 with ⟨mP, uP, vP, av⟩
 have pF0 : frontier P = ⋃ r : Fin mP, segment ℝ ((Vy k).inv (uP r)) ((Vy k).inv (vP r)) := by
  rw [← hA.symm.image_frontier, av, MR]
  refine Set.iUnion_congr fun r => ?_
  let Ψ : zQ := ⟨-(Vy k).sc⁻¹ • (Vy k).ot.symm (Vy k).sh,
   (Vy k).sc⁻¹, inv_pos.mpr (Vy k).scale_pos, (Vy k).ot.symm⟩
  have heq : ∀ w, Ψ.ap w = (Vy k).inv w := fun w => by
   simp only [Ψ, zQ.ap, zQ.inv]
   rw [Xq, (Vy k).ot.symm.map_sub, Xm, neg_smul, sub_eq_add_neg, add_comm]
  have bd : (hA.symm : PL → PL) = Ψ.ap := funext fun w => (heq w).symm
  rw [bd, Ψ.iS, heq, heq]
 have sP : Q7 tk ⊆ interior P := by
  rw [← hA.symm.image_interior]; intro z hz
  exact ⟨(Vy k).ap z, q ⟨z, hz, rfl⟩, (Vy k).left_inv z⟩
 have dO : Disjoint (interior P) (openSegment ℝ Ve.vB Ve.vM ∪ openSegment ℝ Ve.vM Ve.vT) := by
  rw [M3]; intro z hzP aY; rw [← hA.symm.image_interior] at hzP
  rcases hzP with ⟨w, hw, rfl⟩
  have aO : (Vy k).ap (hA.symm w) = w := (Vy k).right_inv w
  rcases aY with a7 | a6
  · have a0 : hA.symm w ∈ segment ℝ qc qd := Zx ⟨Mk _ _, Zw.mpr ⟨qg, by norm_num [qg, ZN], rfl⟩⟩
     (M9 _ _ a7)
    have a2 : w ∈ frontier qM := (VR k).2 ⟨hA.symm w, a0, aO⟩
    have aP : w ∈ interior qM := Mh (fun z hz => D.cover ▸ M2.mpr ⟨ik, hz⟩) hw; exact a2.2 aP
  · have a0 : hA.symm w ∈ segment ℝ qe qf := Zx ⟨Zw.mpr ⟨1 - qg, by norm_num [qg, ZN], by
     change _ = qh; rw [qi, Ss0]⟩,
     Ml _ _⟩ (M9 _ _ a6)
    have aw : D.move ik w ∈ frontier qN := by
     rw [bf, ← aO, VJ]; exact (VT k).2 ⟨hA.symm w, a0, rfl⟩
    have ah : D.move ik w ∈ interior qN :=
     Mh (D.coverMoved ▸ ML (fun i => D.move i '' D.piece i) ik)
      ((D.move ik).toHomeomorph.image_interior (D.piece ik) ▸ ⟨w, hw, rfl⟩)
    exact aw.2 ah
 let g := frontier P ∩ (interior qO ∩ {z | tk < Q0 z})
 let d := frontier P ∩ (interior qO ∩ {z | Q0 z < tk})
 have am : H1 (frontier P) < ⊤ := by
  rw [pF0]; refine Ma (Mf H1 _) ?_
  simp_rw [ZA]
  exact Mw.mpr fun _ _ => eT
 have aU := harmonic_quad_calibration Ve aB aA pC _ _ pF0 sP dO (Ma (Mc M4) am)
 set ηB : ℝ := (H1 (openSegment ℝ qc qh \ frontier P)).toReal
 set ηA : ℝ := (H1 (openSegment ℝ qh qf \ frontier P)).toReal; set γp : ℝ := (H1 g).toReal
 set γm : ℝ := (H1 d).toReal; have aI : ηB + ηA ≤ (3 / 2 : ℝ) * γp := aU
 have c : frontier P ∩ interior qO = g ∪ d := by
  ext z
  refine ⟨fun ⟨bs, bt⟩ => ?_, fun h => by rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> exact ⟨a, b⟩⟩
  rcases lt_trichotomy tk (Q0 z) with hlt | heq | bg
  · exact Or.inl ⟨bs, bt, hlt⟩
  · exfalso; have hzQ : z ∈ qO := Mg bt; rw [qO, qU.iE] at bt
    have aC : 0 < py z := by
     have h0 := bt 0; change 0 < zy (qc - qb) (z - qb) at h0; simpa [zy, qc, qb] using h0
    have ak : py z * Z0 < px z * Z1 := by
     have h3 := bt 3; change 0 < zy (qb - qf) (z - qf) at h3
     simp only [zy, qb, qf, qa, zg, zh, zk, zl, Z, J, zero_sub] at h3
     have aT : 0 < ZS := by norm_num [ZS]
     nlinarith
    have aN : 0 < tk := XL (by norm_num [ZQ]) aB; have bn := Z4; let s := py z / (tk * Z1)
    have bl : 0 < s := Wd aC (Wc aN bn)
    have bk : py z = s * (tk * Z1) := (W8 _ (Wc aN bn).ne').symm
    have bj : px z = (1 - s) * tk + s * (tk * Z0) := by
     simp only [Q0, QZ] at heq
     have h1 : 1 + Z0 ≠ 0 := by norm_num [Z0]
     have hcs := Z2; rw [bk] at heq
     have : s * (tk * Z1) * (Z1 / (1 + Z0)) = s * tk * (1 - Z0) := by
      have aM : Z1 ^ 2 = (1 - Z0) * (1 + Z0) := by linear_combination Z2
      rw [mul_div_assoc', show s * (tk * Z1) * Z1 = s * tk * Z1 ^ 2 by ring,
       aM, show s * tk * ((1 - Z0) * (1 + Z0)) =
        (s * tk * (1 - Z0)) * (1 + Z0) by ring, mul_div_cancel_right₀ _ h1]
     linarith
    have bm : s < 1 := by
     rw [bk, bj] at ak; have aZ : 0 < tk * Z1 := Wc aN bn; nlinarith
    have aQ : z ∈ Q7 tk := Zv.mpr ⟨s, ⟨bl, bm⟩, za (by simp [qc, qa, bj]) (by simp [qc, qa, bk])⟩
    exact bs.2 (sP aQ)
  · exact Or.inr ⟨bs, bt, bg⟩
 have e : Continuous Q0 := zm.add (W2.mul zn)
 have gS : (H1 (frontier P ∩ interior qO)).toReal = γp + γm := by
  have a9 : Disjoint g d := M3.mpr fun z ⟨_, _, h1⟩ ⟨_, _, h2⟩ =>
   lt_asymm (show tk < Q0 z from h1) (show Q0 z < tk from h2)
  have bi : MeasurableSet d := fM.inter (Wg.measurableSet.inter (isOpen_lt e W2).measurableSet)
  rw [c, measure_union a9 bi, Mn (Ma (Mc M4) am).ne (Ma (Mc M4) am).ne]
 have ao : openSegment ℝ qh qf ⊆ interior qM \ interior qP := by
  intro z hz
  rcases Zv.mp hz with ⟨s, ⟨bl, bm⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [qM, qR.iE]; intro i; have hI := qR.vM2 1
    have aE : qh ∈ qM := (Zg qF).segment_subset (qR.vM2 1) (qR.vM2 2)
     (Zw.mpr ⟨qg, by norm_num [qg, ZN], rfl⟩)
    have aH : qf ∈ qM := q2 ▸ Or.inl (qU.vM2 3); let _ := hI
    have hS0 : (1 - s) • qh + s • qf - qF i = (1 - s) • (qh - qF i) + s • (qf - qF i) := by
     simp only [Xm, Xn, Xp]; abel
    rw [hS0, zC, zE, zE]; fin_cases i
    · have aZ : 0 < zy (qc - qb) (qf - qb) := by
       simp [zy, qc, qb, qf, qa, ZS, Z4]
      exact add_pos_of_nonneg_of_pos (W9 (by linarith) (aE 0)) (Wc bl aZ)
    · have aZ : 0 < zy (qd - qc) (qf - qc) := by
       rw [qB, qA, qD, qx, qx, qw]; refine Wc ?_ Z4
       norm_num [ZV, ZS, ZT]
      exact add_pos_of_nonneg_of_pos (W9 (by linarith) (aE 1)) (Wc bl aZ)
    · have aZ : 0 < zy (qb - qd) (qh - qd) := by
       rw [qz, qB, qE, qx, qx, qw]; refine Wc ?_ Z4
       norm_num [qg, ZN, ZV, ZS, ZT]
      exact add_pos_of_pos_of_nonneg (Wc (by linarith) aZ) (W9 bl.le (aH 2))
  · rw [qP, qV.iE]; intro hA1; have h2 := hA1 2
    change 0 < zy (qh - qf) ((1 - s) • qh + s • qf - qf) at h2
    have : (1 - s) • qh + s • qf - qf = (1 - s) • (qh - qf) := by simp only [Xm, Xn, Xp]; abel
    rw [this, zE, zA, Xz] at h2; exact K30 0 h2
 have aq : openSegment ℝ qc qh ⊆ interior qN \ interior qQ := by
  intro z hz
  rcases Zv.mp hz with ⟨s, ⟨bl, bm⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [qN, qT.iE]; have aG : qc ∈ qN := q3 ▸ Or.inl (qU.vM2 1)
    have aE : qh ∈ qN := q3 ▸ Or.inl (qU.vM2 2); intro i
    have hS0 : (1 - s) • qc + s • qh - qG i = (1 - s) • (qc - qG i) + s • (qh - qG i) := by
     simp only [Xm, Xn, Xp]; abel
    rw [hS0, zC, zE, zE]; fin_cases i
    · have aZ : 0 < zy (qe - qb) (qh - qb) := by
       rw [qC, qz, qE, qx, qx, qw]; refine Wc ?_ Z4
       norm_num [qg, ZN, ZV, ZS, ZT]
      exact add_pos_of_nonneg_of_pos (W9 (by linarith) (aG 0)) (Wc bl aZ)
    · have aZ : 0 < zy (qf - qe) (qc - qe) := by
       rw [qD, qC, qA, qx, qx, qw]; refine Wc ?_ Z4
       norm_num [ZS, ZT]
      exact add_pos_of_pos_of_nonneg (Wc (by linarith) aZ) (W9 bl.le (aE 1))
    · have aZ : 0 < zy (qb - qf) (qc - qf) := by
       rw [qz, qD, qA, qx, qx, qw]; refine Wc ?_ Z4
       norm_num [ZS]
      exact add_pos_of_pos_of_nonneg (Wc (by linarith) aZ) (W9 bl.le (aE 2))
  · rw [qQ, qW.iE]; intro hA1; have h0 := hA1 0
    change 0 < zy (qc - qh) ((1 - s) • qc + s • qh - qh) at h0
    have : (1 - s) • qc + s • qh - qh = (1 - s) • (qc - qh) := by simp only [Xm, Xn, Xp]; abel
    rw [this, zE, zA, Xz] at h0; exact K30 0 h0
 have ay : ZN - ηA + γp + γm ≤ sA := by
  let S1 := openSegment ℝ qh qf ∩ frontier P; let S2 := frontier P ∩ interior qO
  have af : Disjoint S1 S2 := M3.mpr fun z hz1 hz2 => by
   have : z ∈ frontier qO := by
    rw [qO, qU.fE]; exact M2.mpr ⟨2, M9 _ _ hz1.1⟩
   exact this.2 hz2.2
  have l : (Vy k).ap '' (S1 ∪ S2) ⊆ aR ∩ (interior (VD k) \ interior (VD (k + 1))) := by
   rintro _ ⟨z, hz, rfl⟩
   have bs : (Vy k).ap z ∈ frontier (D.piece ik) := by
    have hzfP : z ∈ frontier P := by rcases hz with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h
    rw [← hA.symm.image_frontier] at hzfP
    rcases hzfP with ⟨w, hw, a1⟩
    have : (Vy k).ap z = w := by rw [← a1]; exact (Vy k).right_inv w
    rwa [this]
   have a4 : z ∈ interior qM \ interior qP := by
    rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ao h1
    · exact ⟨Mh (q2 ▸ M6) h2, M3.mp q5 h2⟩
   have bh : (Vy k).ap z ∈ interior (VD k) := hA.image_interior qM ▸ ⟨z, a4.1, rfl⟩
   have aL : (Vy k).ap z ∉ interior (VD (k + 1)) := by
    have aV : VD (k + 1) = hA '' qP := by
     rw [← Qk, ← Set.image_image]; ext w; simp [hA, zQ.toHomeomorph, VD, Vy, zQ.zX]
    rw [aV, ← hA.image_interior]; rintro ⟨w, hw, a1⟩; exact a4.2 (hA.injective a1 ▸ hw)
   have aX : (Vy k).ap z ∉ frontier qM := fun hf => hf.2 (Mh (VP k) bh)
   exact ⟨⟨M2.mpr ⟨ik, bs⟩, aX⟩, bh, aL⟩
  have an : (H1 S1).toReal = ZN - ηA := by
   have aS := Me (μ := H1) (openSegment ℝ qh qf) (Wh (s := P)).measurableSet; rw [ZD, qr] at aS
   have ba : H1 S1 < ⊤ := Ma (Mc M5) am
   have bb : H1 (openSegment ℝ qh qf \ frontier P) < ⊤ := Ma (Mc M8) (by rw [ZD]; exact eT)
   have bo := XR toReal aS; rw [Mn ba.ne bb.ne, Mp (by norm_num [ZN])] at bo; linarith
  have aK := Mc (μ := H1) l; rw [z2, VA, measure_union af (fM.inter Wg.measurableSet)] at aK
  have au : H1 (aR ∩ (interior (VD k) \ interior (VD (k + 1)))) < ⊤ := Ma (Mc (μ := H1) M4) hS1
  have bo := Mq au.ne aK
  rw [Mo, Mp aj.le, Mn (Ma (Mc M5) am).ne (Ma (Mc M4) am).ne, an, gS] at bo; simp only [sA]
  have := WQ bo (WN.mpr aj.le); rw [W7 aj.ne'] at this; linarith
 let a5 := D.move ik '' D.piece ik
 have aa : hB.symm '' a5 = P := by
  ext z; simp only [a5, P, mem_image, bf]; constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨w, hw, ?_⟩
    change (Vy k).inv w = (Vz k).inv (VH k w)
    conv_rhs => rw [← (Vy k).right_inv w, VJ, (Vz k).left_inv]
  · rintro ⟨w, hw, rfl⟩; refine ⟨VH k w, ⟨w, hw, rfl⟩, ?_⟩
    change (Vz k).inv (VH k w) = (Vy k).inv w
    conv_lhs => rw [← (Vy k).right_inv w, VJ, (Vz k).left_inv]
 let ξB : ℝ := qk⁻¹ * (H1 ((seamB ∩ interior (VG k)) \ frontier a5)).toReal
 have hξB_nn : 0 ≤ ξB := W9 (WN.mpr aj.le) Ms
 have j : (H1 (seamB ∩ interior (VG k))).toReal = qk * (γp + γm + ξB) := by
  have aS := Me (μ := H1) (seamB ∩ interior (VG k)) (Wh (s := a5)).measurableSet
  have ax : seamB ∩ interior (VG k) ∩ frontier a5 =
   (Vz k).ap '' (frontier P ∩ interior qO) := by
   have aW : (Vz k).ap '' frontier P = frontier a5 := by
    rw [← aa, ← hB.symm.image_frontier]
    change hB '' (hB.symm '' _) = _; exact hB.image_symm_image _
   have aJ : (Vz k).ap '' interior qO = interior (VG k) := hB.image_interior qO
   rw [image_inter (Function.LeftInverse.injective (Vz k).left_inv), aW, aJ]; ext w
   refine ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨⟨M2.mpr ⟨ik, h1⟩, ?_⟩, h2⟩, h1⟩⟩
   intro bc; have : interior (VG k) ⊆ interior qN := Mh ((M6.trans (VO k).1.le).trans (VQ k))
   exact bc.2 (this h2)
  rw [ax, z2, VB] at aS; have ar : H1 (seamB ∩ interior (VG k)) < ⊤ := Ma (Mc (μ := H1) M4) hS2
  have ba : ofReal (ZN ^ k) * H1 (frontier P ∩ interior qO) < ⊤ := Mu eT (Ma (Mc M4) am)
  have bb : H1 ((seamB ∩ interior (VG k)) \ frontier a5) < ⊤ := Ma (Mc M8) ar
  have bo := (XR toReal aS).symm; rw [Mn ba.ne bb.ne, Mo, Mp aj.le, gS] at bo
  rw [bo]; simp only [ξB, qk]; rw [mul_add, mul_add, W6 aj.ne']; ring
 have az : ZN * ZP - ηB + γp + γm + ξB ≤ sB := by
  let T1 := (Vz k).ap '' (openSegment ℝ qc qh ∩ frontier P); let T2 := seamB ∩ interior (VG k)
  have af : Disjoint T1 T2 := M3.mpr fun _ h1 ⟨_, bt⟩ => by
   rcases h1 with ⟨z, hz, br⟩; rw [← br] at bt
   rw [show interior (VG k) = hB '' interior qO from (hB.image_interior qO).symm] at bt
   rcases bt with ⟨z', bq, heq⟩
   have bv : z = z' := (hB.injective heq).symm; rw [bv] at hz
   have bs : z' ∈ frontier qO := by
    rw [qO, qU.fE]; exact M2.mpr ⟨1, M9 _ _ hz.1⟩
   exact bs.2 bq
  have ab : T1 ⊆ seamB ∩ (interior (VE k) \ interior (VE (k + 1))) := by
   rintro _ ⟨z, ⟨hz1, hzfP⟩, rfl⟩
   have a3 : (Vz k).ap z ∈ frontier a5 := by
    rw [← aa, ← hB.symm.image_frontier] at hzfP
    rcases hzfP with ⟨w, hw, a1⟩
    have : (Vz k).ap z = w := by rw [← a1]; exact (Vz k).right_inv w
    rwa [this]
   have a4 := aq hz1
   have bh : (Vz k).ap z ∈ interior (VE k) := hB.image_interior qN ▸ ⟨z, a4.1, rfl⟩
   have aL : (Vz k).ap z ∉ interior (VE (k + 1)) := by
    have aV : VE (k + 1) = hB '' qQ := by
     rw [← Ql, ← Set.image_image]; ext w; simp [hB, zQ.toHomeomorph, VE, Vz, zQ.zX]
    rw [aV, ← hB.image_interior]; rintro ⟨w, hw, a1⟩; exact a4.2 (hB.injective a1 ▸ hw)
   exact ⟨⟨M2.mpr ⟨ik, a3⟩, fun hf => hf.2 (Mh (VQ k) bh)⟩, bh, aL⟩
  have ae : T2 ⊆ seamB ∩ (interior (VE k) \ interior (VE (k + 1))) :=
   fun z ⟨hzSeam, bt⟩ => ⟨hzSeam, Mh ((VO k).1 ▸ M6) bt, M3.mp (VO k).2.1 bt⟩
  have ad : (H1 T1).toReal = qk * (ZN * ZP - ηB) := by
   rw [z2, VB, Mo, Mp aj.le]; congr 1
   have aS := Me (μ := H1) (openSegment ℝ qc qh) (Wh (s := P)).measurableSet
   rw [ZD, XP, qs] at aS; have ba : H1 (openSegment ℝ qc qh ∩ frontier P) < ⊤ := Ma (Mc M5) am
   have bb : H1 (openSegment ℝ qc qh \ frontier P) < ⊤ := Ma (Mc M8) (by rw [ZD]; exact eT)
   have bo := XR toReal aS; rw [Mn ba.ne bb.ne, Mp (by norm_num [ZN, ZP])] at bo
   linarith
  have aF : MeasurableSet T1 := by
   have : T1 = hB '' (openSegment ℝ qc qh ∩ frontier P) := rfl
   rw [this, hB.measurableEmbedding.measurableSet_image]; exact (ZE _ _).inter fM
  have aK := Mc (μ := H1) (union_subset ab ae); rw [mD af aF] at aK
  have au : H1 (seamB ∩ (interior (VE k) \ interior (VE (k + 1)))) < ⊤ :=
   Ma (Mc (μ := H1) M4) hS2
  have bo := Mq au.ne aK; rw [Mn (Ma (Mc ab) au).ne (Ma (Mc ae) au).ne, ad, j] at bo
  simp only [sB]; have := WQ bo (WN.mpr aj.le); rw [← mul_add, W7 aj.ne'] at this; linarith
 have al : (1 / 2 : ℝ) * γp + 2 * γm + ξB ≤ Ek := by simp only [Ek]; linarith [ay, az, aI]
 have hγp_nn : 0 ≤ γp := Ms; have hγm_nn : 0 ≤ γm := Ms; have hηB_nn : 0 ≤ ηB := Ms
 have o : (H1 aD).toReal = qk * ηA := by
  have heq : aD = (Vy k).ap '' (openSegment ℝ qh qf \ frontier P) := by
   have be : frontier (D.piece ik) = (Vy k).ap '' frontier P := by
    have a8 : hA '' P = D.piece ik := by
     ext w; exact ⟨by rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩; simpa [hA, zQ.toHomeomorph,
      (Vy k).right_inv] using hv,
      fun hw => ⟨hA.symm w, ⟨w, hw, rfl⟩, (Vy k).right_inv w⟩⟩
    exact (hA.image_frontier P).trans (XR frontier a8) |>.symm
   simp only [aD, be]; exact (Set.image_sdiff hA.injective _ _).symm
  rw [heq, z2, VA, Mo, Mp aj.le]
 refine ⟨by linarith, ?_, ?_, ?_⟩
 · rw [j]
   have : γp + γm + ξB ≤ 2 * Ek := by linarith
   nlinarith
 · rw [j, o]
   have : (γp + γm + ξB) + ηA ≤ 5 * Ek := by linarith
   nlinarith
 · intro τ hτ0 uH dT
   suffices hγm_ge : τ * Z1 ≤ γm by linarith
   have ag : Disjoint (Q7 τ) P := by
    rw [M3]; intro z hz hzP; rw [← aa] at hzP
    rcases hzP with ⟨w, hw, bp⟩
    have bu : (Vz k).ap z = w := by rw [← bp]; exact (Vz k).right_inv w
    exact M3.mp dT ⟨z, hz, bu⟩ hw
   exact V7 pC am hτ0 uH aB aA sP ag
private noncomputable def V8 : Set PL := Zd ![Vo, Vm, qc]
private noncomputable def V9 : Set PL := Vx.rg
private noncomputable def wa : Set PL := Zd ![Vf Vo, Vf qd, qe]
private lemma wb : Ze ![Vo, Vm, qc] := by
 have heq : (![Vo, Vm, qc] : Fin 3 → PL) = fun i =>
  qv (![1 - Vn, ZP, 1] i) (![Vn * ZV, 0, 0] i) := by
  ext i : 1; fin_cases i
  · apply za <;> simp [Vo, qc, qd, qa, qv, Xt]
  · apply za <;> simp [Vm, qv]
  · exact qA
 rw [heq]; apply qy
 intro i j h1 h2; fin_cases i <;> fin_cases j <;>
  norm_num [z5, Vn, ZP, ZV, ZS, ZT] at *
private lemma wc : Ze ![Vf Vo, Vf qd, qe] := by
 have hr : ∀ x y : ℝ, Vf (qv x y) = qv y x := fun x y => by
  have : qv x y = x • qc + y • qa := by apply za <;> simp [qv, qc, qa]
  rw [this, Xr, Xq, Xq, Vi, Vj]
  apply za <;> simp [qv, qc, qa, add_comm]
 have heq : (![Vf Vo, Vf qd, qe] : Fin 3 → PL) = fun i =>
  qv (![Vn * ZV, ZV, ZT] i) (![1 - Vn, 0, 0] i) := by
  ext i : 1; fin_cases i
  · change Vf Vo = qv (Vn * ZV) (1 - Vn)
    rw [show Vo = qv (1 - Vn) (Vn * ZV) by
     apply za <;> simp [Vo, qc, qd, qa, qv] <;> ring, hr]
  · change Vf qd = qv ZV 0; rw [qB, hr]
  · exact qC
 rw [heq]; apply qy
 intro i j h1 h2; fin_cases i <;> fin_cases j <;>
  norm_num [z5, Vn, ZP, ZV, ZS, ZT] at *
private lemma wd : Disjoint (interior V9) (interior V8) := by
 refine Zq Vw 1 fun z hz => ?_
 have h := hz 0; change 0 ≤ zy (Vm - Vo) (z - Vo) at h; change zy (Vo - Vm) (z - Vm) ≤ 0
 have : zy (Vo - Vm) (z - Vm) = -zy (Vm - Vo) (z - Vo) := by simp only [zy, zg, zh]; ring
 linarith
private lemma wf : V9 ⊆ qM ∧ V8 ⊆ qM := by
 have c : ∀ j : Fin 4, Vx.vt j ∈ qM := fun j => by
  fin_cases j
  · exact qR.vM2 0
  · refine (Zg qF).segment_subset (qR.vM2 0)
     (qR.vM2 1) (Zw.mpr ⟨ZP, by norm_num [ZP], ?_⟩)
    apply za <;> simp [vn.vt, Vx, qF, qb, qc]
  · exact (Zg qF).segment_subset (qR.vM2 1)
     (qR.vM2 2) (Zw.mpr ⟨Vn, by norm_num [Vn, ZP], rfl⟩)
  · exact qR.vM2 2
 have d := Z4
 have b : ∀ z : PL, z = qv (px z - py z * Z0 / Z1) (py z / Z1) :=
  fun z => za (by simp [qv]; have := d.ne'; field_simp; ring)
   (by simp [qv]; have := d.ne'; field_simp)
 let _ := c
 refine ⟨fun z hz => ?_, fun z hz => ?_⟩
 · rw [b z] at hz ⊢; set x := px z - py z * Z0 / Z1; set y := py z / Z1
   simp only [V9, vn.rg, Zd, Set.mem_ofPred_eq, Zu, Zt, z5, vn.vt, qM, qF] at hz ⊢
   change 0 ≤ zy (pt ZP 0 - qb) (qv x y - qb) ∧ 0 ≤ zy (Vo - pt ZP 0) (qv x y - pt ZP 0) ∧
    0 ≤ zy (ZV • qa - Vo) (qv x y - Vo) ∧
    0 ≤ zy (qb - ZV • qa) (qv x y - ZV • qa) at hz
   change 0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qd - qc) (qv x y - qc) ∧
    0 ≤ zy (qb - qd) (qv x y - qd)
   have hw : pt ZP 0 = qv ZP 0 := by apply za <;> simp [qv]
   have hi : Vo = qv (1 - Vn) (Vn * ZV) := by apply za <;> simp [Vo, qc, qd, qa, qv] <;> ring
   rw [qz, hw, hi, show ZV • qa = qd from rfl, qB] at hz; rw [qz, qA, qB]
   simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos d] at hz ⊢
   norm_num [ZP, Vn, ZV, ZS, ZT] at hz ⊢; exact ⟨by linarith, by linarith, by linarith⟩
 · rw [b z] at hz ⊢; set x := px z - py z * Z0 / Z1; set y := py z / Z1
   simp only [V8, Zd, Set.mem_ofPred_eq, Zt, z5, qM, qF] at hz ⊢
   change 0 ≤ zy (Vm - Vo) (qv x y - Vo) ∧ 0 ≤ zy (qc - Vm) (qv x y - Vm) ∧
    0 ≤ zy (Vo - qc) (qv x y - qc) at hz
   change 0 ≤ zy (qc - qb) (qv x y - qb) ∧ 0 ≤ zy (qd - qc) (qv x y - qc) ∧
    0 ≤ zy (qb - qd) (qv x y - qd)
   have hw : Vm = qv ZP 0 := by apply za <;> simp [Vm, qv]
   have hi : Vo = qv (1 - Vn) (Vn * ZV) := by apply za <;> simp [Vo, qc, qd, qa, qv] <;> ring
   rw [qA, hw, hi] at hz; rw [qz, qA, qB]
   simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos d] at hz ⊢
   norm_num [ZP, Vn, ZV, ZS, ZT] at hz ⊢; exact ⟨by linarith, by linarith, by linarith⟩
private lemma wg : (Vf '' V9) ∪ wa = qN ∧ Disjoint (interior (Vf '' V9)) (interior wa) := by
 have hr : ∀ x y : ℝ, Vf (qv x y) = qv y x := fun x y => by
  have : qv x y = x • qc + y • qa := by apply za <;> simp [qv, qc, qa]
  rw [this, Xr, Xq, Xq, Vi, Vj]
  apply za <;> simp [qv, qc, qa, add_comm]
 have d : ∀ u v : PL, zy (Vf u) (Vf v) = -zy u v := fun u v => by
  simpa [Vf] using zJ Z0 Z1 (-1) Z2 (by norm_num) u v
 let c : Fin 4 → PL := ![qb, Vf qd, Vf Vo, qf]; let _ := c
 have o : Vf '' V9 = Zd ![qb, Vf qd, Vf Vo, qf] := by
  have hO := Vg
  have hW : Vf (pt ZP 0) = qf := by
   have : pt ZP 0 = qv ZP 0 := by apply za <;> simp [qv]
   rw [this, hr]; apply za <;> simp [qv, qf, qa, ZP, ZS]
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; intro i
    have hS0 : ∀ a b : PL, zy (Vf a - Vf b) (Vf z - Vf b) = zy (b - a) (z - b) := fun a b => by
     rw [← map_sub, ← map_sub, d]; simp only [zy, zg, zh]; ring
    have r : ∀ a b : PL, zy (b - a) (z - b) = zy (b - a) (z - a) := fun a b => by
     simp only [zy, zg, zh]; ring
    fin_cases i
    · change 0 ≤ zy (Vf qd - qb) (Vf z - qb); rw [← hO, hS0, r]; exact hz 3
    · change 0 ≤ zy (Vf Vo - Vf qd) (Vf z - Vf qd); rw [hS0, r]; exact hz 2
    · change 0 ≤ zy (qf - Vf Vo) (Vf z - Vf Vo); rw [← hW, hS0, r]; exact hz 1
    · change 0 ≤ zy (qb - qf) (Vf z - qf); rw [← hO, ← hW, hS0, r]; exact hz 0
  · intro hw
    refine ⟨Vf w, fun i => ?_, Vk w⟩
    have hS0 : ∀ a b : PL, zy (a - b) (Vf w - b) = zy (Vf b - Vf a) (w - Vf a) := fun a b => by
     have e1 : a - b = Vf (Vf a - Vf b) := by rw [map_sub, Vk, Vk]
     have e2 : Vf w - b = Vf (w - Vf b) := by rw [map_sub, Vk]
     rw [e1, e2, d]; simp only [zy, zg, zh]; ring
    fin_cases i
    · change 0 ≤ zy (pt ZP 0 - qb) (Vf w - qb); rw [hS0, hO, hW]; exact hw 3
    · change 0 ≤ zy (Vo - pt ZP 0) (Vf w - pt ZP 0); rw [hS0, hW]; exact hw 2
    · change 0 ≤ zy (qd - Vo) (Vf w - Vo); rw [hS0]; exact hw 1
    · change 0 ≤ zy (qb - qd) (Vf w - qd); rw [hS0, hO]; exact hw 0
 have q := Z4
 have g : ∀ z : PL, z = qv (px z - py z * Z0 / Z1) (py z / Z1) :=
  fun z => za (by simp [qv]; have := q.ne'; field_simp; ring)
   (by simp [qv]; have := q.ne'; field_simp)
 have l : Vf qd = qv ZV 0 := by rw [qB, hr]
 have p : Vf Vo = qv (Vn * ZV) (1 - Vn) := by
  rw [show Vo = qv (1 - Vn) (Vn * ZV) by
   apply za <;> simp [Vo, qc, qd, qa, qv] <;> ring, hr]
 have e : Ze ![qb, Vf qd, Vf Vo, qf] := by
  have heq : (![qb, Vf qd, Vf Vo, qf] : Fin 4 → PL) = fun i =>
   qv (![0, ZV, Vn * ZV, 0] i) (![0, 0, 1 - Vn, ZS] i) := by
   ext i : 1; fin_cases i
   · exact qz
   · exact l
   · exact p
   · exact qD
  rw [heq]; apply qy
  intro i j h1 h2; fin_cases i <;> fin_cases j <;>
   norm_num [z5, Vn, ZP, ZV, ZS, ZT] at *
 rw [o]
 refine ⟨?_, ?_⟩
 · ext z; rw [g z]; set x := px z - py z * Z0 / Z1; set y := py z / Z1
   simp only [UU, wa, qN, Zd, Set.mem_ofPred_eq, Zu, Zt, z5, qG]
   change ((0 ≤ zy (Vf qd - qb) (qv x y - qb) ∧ 0 ≤ zy (Vf Vo - Vf qd) (qv x y - Vf qd) ∧
    0 ≤ zy (qf - Vf Vo) (qv x y - Vf Vo) ∧
    0 ≤ zy (qb - qf) (qv x y - qf)) ∨
    (0 ≤ zy (Vf qd - Vf Vo) (qv x y - Vf Vo) ∧ 0 ≤ zy (qe - Vf qd) (qv x y - Vf qd) ∧
     0 ≤ zy (Vf Vo - qe) (qv x y - qe))) ↔
    (0 ≤ zy (qe - qb) (qv x y - qb) ∧ 0 ≤ zy (qf - qe) (qv x y - qe) ∧
     0 ≤ zy (qb - qf) (qv x y - qf))
   rw [qz, l, p, qD, qC]; simp only [qx, qw, mul_nonneg_iff_left_nonneg_of_pos q]
   norm_num [Vn, ZP, ZV, ZS, ZT]; constructor
   · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, by linarith⟩
   · rintro ⟨h1, h2, h3⟩
     by_cases hc : 0 ≤ (401 / 800 * (1330133 / 1336533) - 1330133 / 1336533 : ℝ) * y -
      (399 / 800) * (x - 1330133 / 1336533)
     · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
     · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
 · refine Zq e 1 fun z hz => ?_
   have h := hz 0; change 0 ≤ zy (Vf qd - Vf Vo) (z - Vf Vo) at h
   change zy (Vf Vo - Vf qd) (z - Vf qd) ≤ 0
   have : zy (Vf Vo - Vf qd) (z - Vf qd) = -zy (Vf qd - Vf Vo) (z - Vf Vo) := by
    simp only [zy, zg, zh]; ring
   linarith
private lemma zQ.sb (Φ : zQ) (x y : PL) : Φ.ap x - Φ.ap y = Φ.sc • Φ.ot (x - y) := by
 simp [zQ.ap, ← Xm, ← map_sub]
private lemma wh (r : ℝ) (S : Set ℝ) :
 (volume ((fun x : ℝ => r * x) '' S)).toReal = |r| * (volume S).toReal := by
 have b : (fun x : ℝ => r * x) = AffineMap.homothety (0 : ℝ) r := by
  ext x; simp [AffineMap.homothety_apply]
 rw [b, Measure.addHaar_image_homothety, Module.finrank_self, pow_one, Mo, Mp (abs_nonneg r)]
private lemma wi (m : ℕ) {u : PL} (h : (Vz m).ap u ∈ qN) : 0 ≤ zy (qf - qe) (u - qe) := by
 have b : ∀ k : ℕ, ∀ v : PL, (Vz (2 * k)).ap v = qe + (ZN ^ (2 * k)) • (v - qe) := by
  intro k; induction k with
  | zero => intro v; simp [Vz, zQ.zW]
  | succ k ih =>
    intro v; rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp only [Vz, zQ.zX]; rw [VU]
    change (Vz (2 * k)).ap _ = _
    rw [ih, K03, Xl, ← pow_add, show 2 * k + 2 = 2 * k + 1 + 1 by omega]
 rcases even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
 · rw [show k + k = 2 * k by omega, b k u] at h; have h1 := h 1
   change 0 ≤ zy (qf - qe) (qe + ZN ^ (2 * k) • (u - qe) - qe) at h1; rw [K03, zE] at h1
   exact nonneg_of_mul_nonneg_right h1 (by norm_num [ZN])
 · have i : (Vz (2 * k + 1)).ap u = (Vz (2 * k)).ap (Qc.ap u) := by
    simp [Vz, zQ.zX]
   rw [i, b k] at h; have e := h 0
   change 0 ≤ zy (qe - qb) (qe + ZN ^ (2 * k) • (Qc.ap u - qe) - qb) at e
   have g : qe + ZN ^ (2 * k) • (Qc.ap u - qe) - qb =
    (qe - qb) + ZN ^ (2 * k) • (Qc.ap u - qe) := by abel
   rw [g, zC, zA, XE, zE] at e
   have h1 : 0 ≤ zy (qe - qb) (Qc.ap u - qe) := nonneg_of_mul_nonneg_right e (by norm_num [ZN])
   have hS0 : Qc.ap u - qe = ZN • Qc.ot (u - qe) := by
    conv_lhs => rw [← Qh]
    simp only [zQ.ap, Qc, Uq, ← Xm, ← map_sub]
   have j : qe - qb = ZT • Qc.ot Qa := by
    have : Qc.ot Qa = qc := by
     apply za <;> simp only [Qc, zI, MW, MX, MY, MZ, qc, Z, J]
     · linear_combination Qb
     · ring
    rw [this]; apply za <;> simp [qe, qb, qc]
   rw [hS0, j, zF, zE, Qc, zJ] at h1
   have d : Qa = -((1 - qg) / (ZN * ZT)) • (qf - qe) := by
    have l : qe - qh = (-(1 - qg)) • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
    rw [Qa, l, Xl, show (ZN * ZT)⁻¹ * -(1 - qg) = -((1 - qg) / (ZN * ZT)) by ring]
   rw [d, zF] at h1
   have c : 0 < ZT * (ZN * ((-1) * -((1 - qg) / (ZN * ZT)))) := by norm_num [ZT, ZN, qg]
   nlinarith
private lemma wj (m : ℕ) (aa ab : ℕ → PL) (ad : ∀ r < m + 3, ab r - aa r = V3 r - V2 r)
 (o : ab (m + 3) - aa (m + 3) = (ZN ^ m) • (Vz m).ot (Vf qd - Vf Vo))
 {s2 : ℝ} (aX : (23 / 100 : ℝ) < s2 ∧ s2 < 24 / 100) (α β : Fin (m + 4))
 (az : zy (ab α.val - aa α.val) (ab β.val - aa β.val) ^ 2 =
  s2 * (‖ab α.val - aa α.val‖ ^ 2 * ‖ab β.val - aa β.val‖ ^ 2)) :
 (Even m ∧ ((α.val = 2 ∧ β.val = m + 3) ∨ (α.val = m + 3 ∧ β.val = 2))) ∨
 (Odd m ∧ ((α.val = 0 ∧ β.val = m + 3) ∨ (α.val = m + 3 ∧ β.val = 0))) := by
 let d0 : PL := qc; let d1 : PL := qa; let d2 : PL := Qa; let d3 : PL := Qc.ot qa
 let d4 : PL := Vr⁻¹ • (Vf qd - Vf Vo)
 have q : ∀ r : ℕ, r < m + 4 → ∃ (tag : Fin 5) (lam : ℝ), lam ≠ 0 ∧ ab r - aa r = lam •
  (match tag with
   | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => (Vz m).ot d4) ∧
  (tag = 0 → r = 0) ∧ (tag = 2 → r = 2) ∧ (tag = 4 → r = m + 3) := by
  intro r hr
  by_cases hlt : r < m + 3
  · rw [ad r hlt]
    match r with
    | 0 =>
      refine ⟨0, ZT, by norm_num [ZT], ?_, fun _ => rfl, by simp, by simp⟩
      apply za <;> simp [V2, V3, qb, qe, d0, qc]
    | 1 =>
      refine ⟨1, ZS, by norm_num [ZS], ?_, by simp, by simp, by simp⟩
      apply za <;> simp [V2, V3, qb, qf, d1]
    | 2 =>
      refine ⟨2, -ZU, by norm_num [ZU], ?_, by simp, fun _ => rfl, by simp⟩
      have h1 : qf - qe = (-ZU) • Qa := by
       have : qe - qh = (-(1 - qg)) • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
       rw [Qa, this, Xl, Xl]
       have hc : -ZU * (ZN * ZT)⁻¹ * -(1 - qg) = 1 := by norm_num [ZU, ZN, ZT, qg]
       rw [hc, Xp]
      simpa [V2, V3, d2] using h1
    | k + 3 =>
      rcases even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · refine ⟨3, ZN ^ (2 * n + 1) * ZS,
         mul_ne_zero (pow_ne_zero _ (by norm_num [ZN])) (by norm_num [ZS]),
         ?_, by simp, by simp, by simp⟩
        have aZ : qc - qh = (ZN * ZS) • d3 := by
         rw [← Qi, ← Qg, zQ.sb Qc, show qf - qb = ZS • qa by
          apply za <;> simp [qf, qb, qa]]
         simp [Qc, d3, Xl]
        change (Vz (n + n)).ap qc - (Vz (n + n)).ap qh = (ZN ^ (2 * n + 1) * ZS) • d3
        rw [show n + n = 2 * n by omega, zQ.sb (Vz (2 * n)),
         VB, (VV (2 * n)).1 ⟨n, by omega⟩, aZ, Xl]
        congr 1; rw [pow_succ]; ring
      · have p : Qc.ot d3 = d1 := by
         apply za <;> simp only [d3, d1, Qc, zI, MW, MX, MY, MZ, Z, J]
         · linear_combination px qa * Qb
         · linear_combination py qa * Qb
        have aZ : qc - qh = (ZN * ZS) • d3 := by
         rw [← Qi, ← Qg, zQ.sb Qc, show qf - qb = ZS • qa by
          apply za <;> simp [qf, qb, qa]]
         simp [Qc, d3, Xl]
        refine ⟨1, ZN ^ (2 * n + 2) * ZS,
         mul_ne_zero (pow_ne_zero _ (by norm_num [ZN])) (by norm_num [ZS]),
         ?_, by simp, by simp, by simp⟩
        change (Vz (2 * n + 1)).ap qc - (Vz (2 * n + 1)).ap qh = (ZN ^ (2 * n + 2) * ZS) • d1
        rw [zQ.sb (Vz (2 * n + 1)), VB, (VV (2 * n + 1)).2 ⟨n, rfl⟩, aZ, Xq, p, Xl]
        congr 1; rw [pow_succ, pow_succ]; ring
  · have aW : r = m + 3 := by omega
    subst aW
    have aP : 0 < Vr := by norm_num [Vr, ZP, Vq, ZN, ZO]
    refine ⟨4, ZN ^ m * Vr, mul_ne_zero (pow_ne_zero m (by norm_num [ZN])) aP.ne',
     ?_, by simp, by simp, fun _ => rfl⟩
    rw [o]; simp only [d4, Xq, Xl, Xt, W4 aP.ne', XB]
 let w : Fin 5 → PL := fun t =>
  match t with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => (Vz m).ot d4
 have j : ∀ t : Fin 5, ‖w t‖ = 1 := fun t => by
  fin_cases t
  · change ‖qc‖ = 1; rw [zq]; simp [qc]
  · change ‖qa‖ = 1; rw [zq]; simp [qa, Z2]
  · change ‖Qa‖ = 1; rw [zq]; simp [Qb]
  · change ‖Qc.ot qa‖ = 1; rw [W0, zq]; simp [qa, Z2]
  · change ‖(Vz m).ot d4‖ = 1; rw [W0]
    have aP : 0 < Vr := by norm_num [Vr, ZP, Vq, ZN, ZO]
    rw [X5, Mb (WN.mpr aP.le), ← W1, LinearIsometryEquiv.dist_map, XP qd Vo, Vv, W5 aP.ne']
 rcases q α.val α.isLt with ⟨tα, lα, hlα, heα, hα0, hα2, hα4⟩
 rcases q β.val β.isLt with ⟨tβ, lβ, hlβ, heβ, hβ0, hβ2, hβ4⟩
 have al : zy (w tα) (w tβ) ^ 2 = s2 := by
  change ab α.val - aa α.val = lα • w tα at heα; change ab β.val - aa β.val = lβ • w tβ at heβ
  rw [heα, heβ, zF, zE, X5, X5, j tα, j tβ, XB, XB, norm_eq_abs, sq_abs,
   norm_eq_abs, sq_abs] at az
  have hne : lα ^ 2 * lβ ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (by linear_combination az)
 have e : (-2312 / 10000 : ℝ) < px d4 ∧ px d4 < -2311 / 10000 ∧
  (-9733 / 10000 : ℝ) < py d4 ∧ py d4 < -9727 / 10000 := by
  have aN : Vf qd = pt ZV 0 := by
   rw [show qd = ZV • qa from rfl, Xq, Vj]
   apply za <;> simp [qc]
  have ay : Vf Vo = (1 - Vn) • qa + (Vn * ZV) • qc := by
   rw [show Vo = (1 - Vn) • qc + (Vn * ZV) • qa by
    simp [Vo, qd, Xl], Xr, Xq, Xq,
    Vi, Vj]
  have aU : px d4 = Vr⁻¹ * (ZV - ((1 - Vn) * Z0 + Vn * ZV)) := by
   simp only [d4, aN, ay, qa, qc, zk, zg, ze, Z]; ring
  have aV : py d4 = -(Vr⁻¹ * (1 - Vn)) * Z1 := by
   simp only [d4, aN, ay, qa, qc, zl, zh, zf, J]; ring
  have hs := Z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aU]; norm_num [Vr, Vq, ZP, ZN, ZO, Vn, ZV, ZS, ZT, Z0]
  · rw [aU]; norm_num [Vr, Vq, ZP, ZN, ZO, Vn, ZV, ZS, ZT, Z0]
  · rw [aV]; norm_num [Vr, Vq, ZP, ZN, ZO, Vn]; linarith [hs.2]
  · rw [aV]; norm_num [Vr, Vq, ZP, ZN, ZO, Vn]; linarith [hs.1]
 have c : px d2 = 432080204 / 1608170801 ∧
  (-9636 / 10000 : ℝ) < py d2 ∧ py d2 < -9630 / 10000 := by
  have aU : px d2 = 432080204 / 1608170801 := by
   simp only [d2, Qa, qe, qh, qc, qd, qa, zk, zg, ze, Z]; norm_num [Z0, qg, ZV, ZS, ZT, ZN]
  have aV : py d2 = -((ZN * ZT)⁻¹ * (qg * ZV)) * Z1 := by
   simp only [d2, Qa, qe, qh, qc, qd, qa, zl, zh, zf, J]; ring
  have hs := Z3
  refine ⟨aU, ?_, ?_⟩
  · rw [aV]; norm_num [ZN, ZT, qg, ZV, ZS]; linarith [hs.2]
  · rw [aV]; norm_num [ZN, ZT, qg, ZV, ZS]; linarith [hs.1]
 have d : (2499 / 10000 : ℝ) < px d3 ∧ px d3 < 2500 / 10000 ∧
  (-9687 / 10000 : ℝ) < py d3 ∧ py d3 < -9680 / 10000 := by
  have aU : px d3 = px d2 * Z0 + py d2 * Z1 := by
   simp only [d3, d2, Qc, zI, qa, MW, MX, MY, MZ, Z, J]; ring
  have aK : py d3 = py d2 * Z0 - px d2 * Z1 := by
   simp only [d3, d2, Qc, zI, qa, MW, MX, MY, MZ, Z, J]; ring
  have hs := Z3
  have h1 : (-1867 / 100000 : ℝ) < py d2 * Z1 ∧ py d2 * Z1 < -1864 / 100000 := by
   have hy1 := c.2.1; have a0 := c.2.2
   exact ⟨by nlinarith only [hy1, a0, hs.1, hs.2], by nlinarith only [hy1, a0, hs.1, hs.2]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aU, c.1]; norm_num [Z0]; linarith [h1.1]
  · rw [aU, c.1]; norm_num [Z0]; linarith [h1.2]
  · rw [aK, c.1]; norm_num [Z0]; linarith [c.2.1, hs.2]
  · rw [aK, c.1]; norm_num [Z0]; linarith [c.2.2, hs.1]
 have g : ∀ {x : ℝ}, x ^ 2 ≤ 22 / 100 ∨ (25 / 100 : ℝ) ≤ x ^ 2 → x ^ 2 ≠ s2 := by
  rintro x (h | h) <;> linarith [aX.1, aX.2]
 have i : ∀ a b : Fin 5, zy (w a) (w b) ^ 2 = s2 →
  (Even m ∧ ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2))) ∨
  (Odd m ∧ ((a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0))) := by
  have hs := Z3
  have aA : zy d0 d1 ^ 2 ≤ 22 / 100 := by
   have : zy d0 d1 = Z1 := by simp [zy, d0, d1, qc, qa]
   rw [this]; nlinarith only [hs.1, hs.2]
  have aB : (25 / 100 : ℝ) ≤ zy d0 d2 ^ 2 := by
   have : zy d0 d2 = py d2 := by simp [zy, d0, qc]
   rw [this]; have h := c.2.2; nlinarith only [h]
  have aC : (25 / 100 : ℝ) ≤ zy d0 d3 ^ 2 := by
   have : zy d0 d3 = py d3 := by simp [zy, d0, qc]
   rw [this]; have h := d.2.2.2; nlinarith only [h]
  have aD : (25 / 100 : ℝ) ≤ zy d1 d2 ^ 2 := by
   have h : zy d1 d2 < -9 / 10 := by
    change Z0 * py d2 - Z1 * px d2 < -9 / 10; rw [c.1]; norm_num [Z0]; linarith [c.2.2, hs.1]
   nlinarith only [h]
  have aE : (25 / 100 : ℝ) ≤ zy d1 d3 ^ 2 := by
   have h : zy d1 d3 < -9 / 10 := by
    change Z0 * py d3 - Z1 * px d3 < -9 / 10; have : 0 < Z1 * px d3 := Wc Z4 (by linarith [d.1])
    norm_num [Z0]; linarith [d.2.2.2]
   nlinarith only [h]
  have aF : zy d2 d3 ^ 2 ≤ 22 / 100 := by
   have : zy d2 d3 = -Z1 := by
    have h1 : d2 = Qc.ot d0 := by apply za <;> simp [d2, d0, Qc, zI, qc]
    rw [h1]; change zy (Qc.ot d0) (Qc.ot d1) = -Z1; rw [Qc, zJ]; simp [zy, d0, d1, qc, qa]
   rw [this]; nlinarith only [hs.1, hs.2]
  have ae : (25 / 100 : ℝ) ≤ zy d0 d4 ^ 2 := by
   have : zy d0 d4 = py d4 := by simp [zy, d0, qc]
   rw [this]; have h := e.2.2.2; nlinarith only [h]
  have af : (25 / 100 : ℝ) ≤ zy d1 d4 ^ 2 := by
   have h : zy d1 d4 < -9 / 10 := by
    change Z0 * py d4 - Z1 * px d4 < -9 / 10
    have : -Z1 * px d4 < 1 / 100 := by
     have hx1 := e.1; have hx2 := e.2.1; nlinarith only [hx1, hx2, hs.1, hs.2]
    norm_num [Z0]; linarith [e.2.2.2]
   nlinarith only [h]
  have aj : zy d3 d4 ^ 2 ≤ 22 / 100 := by
   change (px d3 * py d4 - py d3 * px d4) ^ 2 ≤ 22 / 100; have am := d.1; have an := d.2.1
   have ao := d.2.2.1; have aq := d.2.2.2; have ar := e.1; have au := e.2.1
   have av := e.2.2.1; have aw := e.2.2.2
   have hp1 : (-2434 / 10000 : ℝ) < px d3 * py d4 := by
    calc (-2434 / 10000 : ℝ) < (2500 / 10000) * (-9733 / 10000) := by norm_num
      _ < px d3 * (-9733 / 10000) := by linarith
      _ < px d3 * py d4 := mul_lt_mul_of_pos_left av (by linarith)
   have aI : px d3 * py d4 < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
   have aT : (0 : ℝ) < py d3 * px d4 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
   have aJ : py d3 * px d4 < 2241 / 10000 := by
    calc py d3 * px d4 < py d3 * (-2312 / 10000) :=
          mul_lt_mul_of_neg_left ar (by linarith)
      _ < (-9687 / 10000) * (-2312 / 10000) := by linarith
      _ < 2241 / 10000 := by norm_num
   have aS : (-4675 / 10000 : ℝ) < px d3 * py d4 - py d3 * px d4 := by linarith
   have aR : px d3 * py d4 - py d3 * px d4 < 0 := by linarith
   nlinarith only [aS, aR]
  have ag : zy d1 (Qc.ot d4) ^ 2 ≤ 22 / 100 := by
   have : zy d1 (Qc.ot d4) = -zy d3 d4 := by
    have h1 : d1 = Qc.ot d3 := (za (by
     simp only [d3, d1, Qc, zI, MW, MX, MY, MZ, Z, J]; linear_combination px qa * Qb)
     (by
      simp only [d3, d1, Qc, zI, MW, MX, MY, MZ, Z, J]; linear_combination py qa * Qb)).symm
    conv_lhs => rw [h1]
    rw [Qc, zJ]; ring
   rw [this, neg_sq]; exact aj
  have ah : (25 / 100 : ℝ) ≤ zy d2 (Qc.ot d4) ^ 2 := by
   have : zy d2 (Qc.ot d4) = -zy d0 d4 := by
    have h1 : d2 = Qc.ot d0 := by apply za <;> simp [d2, d0, Qc, zI, qc]
    rw [h1, Qc, zJ]; ring
   rw [this, neg_sq]; exact ae
  have ak : (25 / 100 : ℝ) ≤ zy d3 (Qc.ot d4) ^ 2 := by
   have : zy d3 (Qc.ot d4) = -zy d1 d4 := by
    change zy (Qc.ot d1) (Qc.ot d4) = -zy d1 d4; rw [Qc, zJ]; ring
   rw [this, neg_sq]; exact af
  intro a b aO
  have ax : ∀ x : PL, zy x x ^ 2 ≤ 22 / 100 := fun x => by rw [zA]; norm_num
  have aL : ∀ x y : PL, zy y x ^ 2 = zy x y ^ 2 := fun x y => by rw [zB, neg_sq]
  have aH : ∀ u v : Fin 5, u < v → zy (w u) (w v) ^ 2 = s2 →
   (Even m ∧ u = 2 ∧ v = 4) ∨ (Odd m ∧ u = 0 ∧ v = 4) := by
   intro u v aY h
   rcases even_or_odd m with he | ho
   · have aG : (Vz m).ot d4 = d4 := by simp [(VV m).1 he]
     have aM : u.val < v.val := aY
     rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
     match u, v with
     | 0, 1 => exact absurd h (g (Or.inl aA))
     | 0, 2 => exact absurd h (g (Or.inr aB))
     | 0, 3 => exact absurd h (g (Or.inr aC))
     | 0, 4 => dsimp [w] at h; rw [aG] at h; exact absurd h (g (Or.inr ae))
     | 1, 2 => exact absurd h (g (Or.inr aD))
     | 1, 3 => exact absurd h (g (Or.inr aE))
     | 1, 4 => dsimp [w] at h; rw [aG] at h; exact absurd h (g (Or.inr af))
     | 2, 3 => exact absurd h (g (Or.inl aF))
     | 2, 4 => exact Or.inl ⟨he, rfl, rfl⟩
     | 3, 4 => dsimp [w] at h; rw [aG] at h; exact absurd h (g (Or.inl aj))
     | a + 5, _ => omega
     | _, b + 5 => omega
     | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
     | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => change _ < _ at aM; dsimp only at aM; omega
   · have aG : (Vz m).ot d4 = Qc.ot d4 := by
      simp [(VV m).2 ho]
     have aM : u.val < v.val := aY
     rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
     match u, v with
     | 0, 1 => exact absurd h (g (Or.inl aA))
     | 0, 2 => exact absurd h (g (Or.inr aB))
     | 0, 3 => exact absurd h (g (Or.inr aC))
     | 0, 4 => exact Or.inr ⟨ho, rfl, rfl⟩
     | 1, 2 => exact absurd h (g (Or.inr aD))
     | 1, 3 => exact absurd h (g (Or.inr aE))
     | 1, 4 => dsimp [w] at h; rw [aG] at h; exact absurd h (g (Or.inl ag))
     | 2, 3 => exact absurd h (g (Or.inl aF))
     | 2, 4 => dsimp [w] at h; rw [aG] at h; exact absurd h (g (Or.inr ah))
     | 3, 4 => dsimp [w] at h; rw [aG] at h; exact absurd h (g (Or.inr ak))
     | a + 5, _ => omega
     | _, b + 5 => omega
     | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
     | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => change _ < _ at aM; dsimp only at aM; omega
  rcases lt_trichotomy a b with hlt | rfl | aQ
  · rcases aH a b hlt aO with ⟨he, rfl, rfl⟩ | ⟨ho, rfl, rfl⟩
    · exact Or.inl ⟨he, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨ho, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd aO (g (Or.inl (ax _)))
  · rw [aL] at aO
    rcases aH b a aQ aO with ⟨he, rfl, rfl⟩ | ⟨ho, rfl, rfl⟩
    · exact Or.inl ⟨he, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨ho, Or.inr ⟨rfl, rfl⟩⟩
 rcases i tα tβ al with
  ⟨he, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨ho, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
 · exact Or.inl ⟨he, Or.inl ⟨hα2 ha, hβ4 hb⟩⟩
 · exact Or.inl ⟨he, Or.inr ⟨hα4 ha, hβ2 hb⟩⟩
 · exact Or.inr ⟨ho, Or.inl ⟨hα0 ha, hβ4 hb⟩⟩
 · exact Or.inr ⟨ho, Or.inr ⟨hα4 ha, hβ0 hb⟩⟩
private lemma wk (D : Ge qM qN) (m : ℕ) (j : Fin D.n) (aV : PL ≃ₗᵢ[ℝ] PL) (al : ∀ u : PL,
 D.move j ((Vy m).ap (Vo + u)) = (Vz m).ap (Vf Vo + aV u))
 (d :
  let aM : PL := Vq⁻¹ • (Vm - Vo); let aN : PL := Vq⁻¹ • (qc - Vo); let bb : PL := -(Vf aM)
  let aY : PL := -(Vf aN)
  (aV aM = bb ∧ aV aN = aY) ∨ (aV aM = aY ∧ aV aN = bb))
 {aT : ℝ} (q : 0 < aT) (ab : aT < (1 / 10 : ℝ) * py Vo) (b :
  let be := py Vo; let p0 := (1 - aT / be) • Vm + (aT / be) • Vo
  let p1 := (1 - aT / be) • qc + (aT / be) • Vo
  (Vy m).ap '' openSegment ℝ p0 p1 ⊆ interior (D.piece j))
 (hS1 : H1 ((⋃ i, frontier (D.piece i)) \ frontier qM) < ⊤) (ag : (ZN ^ m)⁻¹ *
  (H1 (((⋃ i, frontier (D.piece i)) \ frontier qM) ∩
   interior ((Vy m).ap '' V8))).toReal < 1 / 4000) : False := by
 let aR : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM; let qm : ℝ := ZN ^ m
 have ao : 0 < qm := K14 (by norm_num [ZN]) m; let hA := (Vy m).toHomeomorph
 let aL : Set PL := (Vy m).ap '' V8; let aX : ℝ := qm⁻¹ * (H1 (aR ∩ interior aL)).toReal
 let be : ℝ := py Vo
 have o : (96577 / 10000000 : ℝ) < be ∧ be < 96628 / 10000000 := by
  simp only [be, Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, zf, zl, J]; have hs := Z3
  exact ⟨by linarith, by linarith⟩
 have aj : 0 < be := XL (by norm_num) o.1
 let a9 : ℝ → PL := fun y => (1 - y / be) • Vm + (y / be) • Vo
 let ba : ℝ → PL := fun y => (1 - y / be) • qc + (y / be) • Vo
 let aS : ℝ := 1 - ZP; let aM : PL := Vq⁻¹ • (Vm - Vo); let aN : PL := Vq⁻¹ • (qc - Vo)
 have g : ‖aM‖ = 1 := by
  simp only [aM, X5, ← W1, Vt, Mb (by norm_num [Vq, ZN, ZO] : (0 : ℝ) ≤ Vq⁻¹),
   W5 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0)]
 have l : ‖aN‖ = 1 := by
  simp only [aN, X5, ← W1, XP qc Vo, Vu, Mb (by norm_num [Vq, ZN, ZO] : (0 : ℝ) ≤ Vq⁻¹),
   W5 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0)]
 let bb : PL := -(Vf aM); let aY : PL := -(Vf aN)
 have ah : aY = Vr⁻¹ • (Vf qd - Vf Vo) := by
  have h1 : -(qc - Vo) = (Vq / Vr) • (qd - Vo) := by
   have hc : Vq ≠ 0 := by norm_num [Vq, ZN, ZO]
   have bp : Vq / Vr = (399 / 401 : ℝ)⁻¹ := by simp only [Vr, ZP]; field_simp
   rw [bp]; simp only [Vo, Vn, ZP]; norm_num; module
  change -(Vf (Vq⁻¹ • (qc - Vo))) = _; rw [Xq, ← smul_neg, ← map_neg, h1, Xq, map_sub, Xl]
  congr 1; exact W7 (by norm_num [Vq, ZN, ZO]) _
 have az : @inner ℝ PL _ bb aY = @inner ℝ PL _ aM aN := by simp [bb, aY, Vf.inner_map_map]
 have r : @inner ℝ PL _ aM aN < 1 := by
  have a1 := zG aM aN; rw [g, l] at a1
  have bh : 0 < zy aM aN := by
   have : zy aM aN = Vq⁻¹ ^ 2 * (aS * be) := by
    rw [show aM = Vq⁻¹ • (Vm - Vo) from rfl, show aN = Vq⁻¹ • (qc - Vo) from rfl, zF, zE]
    simp only [zy, Vm, qc, zg, zh, Z, J, aS, be]; ring
   rw [this]; have : 0 < aS := by norm_num [aS, ZP]
   have : 0 < Vq := by norm_num [Vq, ZN, ZO]
   positivity
  nlinarith [WP bh]
 have c : ∀ t ∈ Icc (0 : ℝ) (1 / 2), py (Vf Vo + Vq • ((1 - t) • aY + t • bb)) < 0 := by
  intro t ⟨ht0, ht1⟩
  have hy1 : py (Vf Vo + Vq • aY) = -((Vq - Vr) / Vr) * py (Vf Vo) := by
   have : py (Vf qd) = 0 := by
    rw [show qd = ZV • qa from rfl, Xq, Vj]; simp [qc]
   rw [ah]; simp only [zf, zl, zh, this, zero_sub]
   have : Vr ≠ 0 := by norm_num [Vr, ZP, Vq, ZN, ZO]
   field_simp; ring
  have hy0 : py (Vf Vo + Vq • bb) = 2 * py (Vf Vo) - ZS * Z1 := by
   have : bb = Vq⁻¹ • (Vf Vo - qf) := by
    have hW := Vs; simp only [bb, aM, Xq, map_sub, hW, ← smul_neg, neg_sub]
   rw [this, Xl, W4 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0),
    Xp]
   simp [qf, qa]; ring
  have bt : py (Vf Vo) = (1 - Vn) * Z1 := by
   rw [show Vo = (1 - Vn) • qc + (Vn * ZV) • qa by
    simp [Vo, qd, Xl]]
   rw [Xr, Xq, Xq, Vi, Vj]; simp [qc, qa]
  have aO : Vf Vo + Vq • ((1 - t) • aY + t • bb) = (1 - t) • (Vf Vo + Vq • aY) +
   t • (Vf Vo + Vq • bb) := by
   simp only [Xk, Xl]
   have : (1 - t) • Vf Vo + t • Vf Vo = Vf Vo := by rw [← Xo, XS, Xp]
   module
  rw [aO, zf, zl, zl, hy1, hy0, bt]; have bq := Z4
  have a3 : (1 - t) * (-((Vq - Vr) / Vr) * (1 - Vn)) + t * (2 * (1 - Vn) - ZS) < 0 := by
   simp only [Vr, ZP, Vq, ZN, ZO, Vn, ZS]; nlinarith
  nlinarith
 let bv : ℝ := if aV aM = aY then ZP + (1 / 20 : ℝ) * aS
  else ZP + (11 / 20 : ℝ) * aS
 let bu : ℝ := bv + (2 / 5 : ℝ) * aS
 have aH : ∀ x ∈ Ioo bv bu, ∃ z ∈ hA.symm '' (aR ∩ interior aL), px z = x := by
  intro x ⟨hx1, hx2⟩
  have aI : bv ≥ ZP + (1 / 20 : ℝ) * aS ∧ bu ≤ ZP + (19 / 20 : ℝ) * aS := by
   by_cases hc : aV aM = aY <;>
    simp only [bu, bv, hc, ↓reduceIte, aS, ZP] <;> constructor <;> norm_num
  have aJ : aT / be < 1 / 10 := (div_lt_iff₀ aj).mpr ab; have ax : 0 < aT / be := Wd q aj
  have au : (Vy m).ap (pt x aT) ∈ interior (D.piece j) := by
   have a4 : px (a9 aT) < ZP + (1 / 20 : ℝ) * aS := by
    have hI : px Vo = ZP + (1 / 2 : ℝ) * aS := by
     simp only [Vo, qc, qd, qa, ze, zk, Z]; norm_num [Vn, ZP, ZV, ZS, ZT, aS, Z0]
    have : px (a9 aT) = (1 - aT / be) * ZP + (aT / be) * px Vo := by simp [a9, Vm]
    rw [this, hI]; norm_num [aS, ZP]; linarith
   have a5 : ZP + (19 / 20 : ℝ) * aS < px (ba aT) := by
    have hI : px Vo = ZP + (1 / 2 : ℝ) * aS := by
     simp only [Vo, qc, qd, qa, ze, zk, Z]; norm_num [Vn, ZP, ZV, ZS, ZT, aS, Z0]
    have : px (ba aT) = (1 - aT / be) * 1 + (aT / be) * px Vo := by simp [ba, qc]
    rw [this, hI]; norm_num [aS, ZP]; linarith
   have a2 : 0 < px (ba aT) - px (a9 aT) := by linarith
   let s := (x - px (a9 aT)) / (px (ba aT) - px (a9 aT))
   have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨Wd (by linarith) a2, (WV a2).mpr (by linarith)⟩
   refine b ⟨pt x aT, Zv.mpr ⟨s, hs, ?_⟩, rfl⟩
   apply za
   · have hne : px (ba aT) - px (a9 aT) ≠ 0 := a2.ne'
     change (1 - s) * px (a9 aT) + s * px (ba aT) = x; simp only [s]; field_simp; ring
   · change (1 - s) * py (a9 aT) + s * py (ba aT) = aT
     have bl : py (a9 aT) = aT := by simp [a9, Vm, be, W8 _ aj.ne']
     have hp1 : py (ba aT) = aT := by simp [ba, qc, be, W8 _ aj.ne']
     rw [bl, hp1]; ring
  have ae : (Vy m).ap (pt x 0) ∉ D.piece j := by
   intro bk
   have bj : D.move j ((Vy m).ap (pt x 0)) ∈ qN := by
    exact D.coverMoved.subset <| M2.mpr ⟨j, MK _ bk⟩
   have bg : Vq ≠ 0 := by norm_num [Vq, ZN, ZO]
   rcases d with ⟨h0, h1⟩ | ⟨h0, h1⟩
   · have hne : aV aM ≠ aY := by
      rw [h0]; intro heq
      have : @inner ℝ PL _ bb aY = 1 := by rw [← heq, Wn, show ‖bb‖ = 1 by simp [bb, g], K16]
      linarith [az, r]
     simp only [bu, bv, if_neg hne] at hx1 hx2; let t := (1 - x) / aS
     have ht : t ∈ Icc (0 : ℝ) (1 / 2) := by
      dsimp only [t]; norm_num [aS, ZP] at hx1 hx2 ⊢; constructor <;> linarith
     have bm : pt x 0 = Vo + Vq • ((1 - t) • aN + t • aM) := by
      have : pt x 0 = (1 - t) • qc + t • Vm := za (by
       simp only [t, qc, Vm, ze, zk, Z]; norm_num [aS, ZP]; ring)
       (by simp [qc, Vm])
      rw [this]; simp only [aM, aN, Xk, Xl]
      rw [Xu Vq ((1 - t) * Vq⁻¹), Xt, W5 bg, XB, Xu Vq (t * Vq⁻¹), Xt, W5 bg, XB]; module
     have bi : aV (Vq • ((1 - t) • aN + t • aM)) = Vq • ((1 - t) • aY + t • bb) := by
      rw [Xq, Xr, aV.map_smul (1 - t), aV.map_smul t, h1, h0]
     rw [bm, al, bi] at bj; exact VW m (c t ht) bj
   · have bc : aV aM = aY := h0
     have a7 : ZP + (1 / 20 : ℝ) * aS < x := by dsimp only [bv] at hx1; rwa [if_pos bc] at hx1
     have a8 : x < ZP + (1 / 20 : ℝ) * aS + (2 / 5 : ℝ) * aS := by
      dsimp only [bu, bv] at hx2; rwa [if_pos bc] at hx2
     let t := (x - ZP) / aS
     have ht : t ∈ Icc (0 : ℝ) (1 / 2) := by
      have hu : 0 < aS := by norm_num [aS, ZP]
      exact ⟨Wa (by linarith) hu.le, (div_le_iff₀ hu).mpr (by linarith)⟩
     have bm : pt x 0 = Vo + Vq • ((1 - t) • aM + t • aN) := by
      have : pt x 0 = (1 - t) • Vm + t • qc := za (by
       simp only [t, qc, Vm, ze, zk, Z]; norm_num [aS, ZP]; ring)
       (by simp [qc, Vm])
      rw [this]; simp only [aM, aN, Xk, Xl]
      rw [Xu Vq ((1 - t) * Vq⁻¹), Xt, W5 bg, XB, Xu Vq (t * Vq⁻¹), Xt, W5 bg, XB]; module
     have bi : aV (Vq • ((1 - t) • aM + t • aN)) = Vq • ((1 - t) • aY + t • bb) := by
      rw [Xq, Xr, aV.map_smul (1 - t), aV.map_smul t, h0, h1]
     rw [bm, al, bi] at bj; exact VW m (c t ht) bj
  let aW : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | (Vy m).ap (pt x ((1 - s) * aT)) ∈ D.piece j}
  have bd : (0 : ℝ) ∈ aW := ⟨by norm_num, by simpa using Mg au⟩; let aQ : ℝ := sSup aW
  have aZ : BddAbove aW := ⟨1, fun _ h => h.1.2⟩
  have bn : 0 ≤ aQ := le_csSup aZ bd
  have bo : aQ ≤ 1 := csSup_le ⟨0, bd⟩ fun _ h => h.1.2
  have hcont_γ : Continuous (fun s : ℝ => (Vy m).ap (pt x ((1 - s) * aT))) :=
   hA.continuous.comp (zo W2 (by fun_prop))
  have e : IsClosed {s : ℝ | (Vy m).ap (pt x ((1 - s) * aT)) ∈ D.piece j} :=
   (D.polygonal j).1.isClosed.preimage hcont_γ
  have aD : (Vy m).ap (pt x ((1 - aQ) * aT)) ∈ D.piece j :=
   (IsClosed.csSup_mem (isClosed_Icc.inter e) ⟨0, bd⟩ aZ).2
  have aC : aQ < 1 := UD bo fun heq => by rw [heq] at aD; simp only [XG, XA] at aD; exact ae aD
  have aE : 0 < aQ := UD bn fun heq => by
   have w : IsOpen {s : ℝ | (Vy m).ap (pt x ((1 - s) * aT)) ∈ interior (D.piece j)} :=
    Wg.preimage hcont_γ
   rcases Wr.mp w 0 (by simpa using au) with ⟨δ, hδ, hδs⟩
   let s1 := min (δ / 2) (1 / 2); have ar : 0 < s1 := lt_min (Hp0 hδ) (by norm_num)
   have aq : s1 ∈ aW := ⟨⟨ar.le, XM (min_le_right _ _) (by norm_num)⟩,
    Mg (hδs (by
     rw [Wq, WD, XF, XH ar]
     exact Ma (min_le_left _ _) (half_lt_self hδ)))⟩
   linarith [le_csSup aZ aq]
  have p : (Vy m).ap (pt x ((1 - aQ) * aT)) ∉ interior (D.piece j) := by
   intro a0
   rcases Wr.mp (Wg.preimage hcont_γ) aQ a0 with ⟨δ, hδ, hδs⟩
   let s1 := aQ + min (δ / 2) ((1 - aQ) / 2)
   have aB : aQ < s1 := lt_add_of_pos_right _ (lt_min (Hp0 hδ) (by linarith))
   have aq : s1 ∈ aW := ⟨⟨by linarith, by
    have := min_le_right (δ / 2) ((1 - aQ) / 2); linarith⟩,
    Mg (hδs (by
     rw [Wq, WD, show s1 - aQ = min (δ / 2) ((1 - aQ) / 2) by simp [s1],
      XH (lt_min (Hp0 hδ) (by linarith))]
     exact Ma (min_le_left _ _) (half_lt_self hδ)))⟩
   linarith [le_csSup aZ aq]
  let aU : PL := pt x ((1 - aQ) * aT)
  have ad : aU ∈ interior V8 := by
   have ay : 0 < (1 - aQ) * aT := Wc (by linarith) q
   have aK : (1 - aQ) * aT < aT := mul_lt_of_lt_one_left q (by linarith)
   have hτ : (1 - aQ) * aT / be < 1 / 10 := XL ((div_lt_div_iff_of_pos_right aj).mpr aK) aJ
   have hτ0 : 0 < (1 - aQ) * aT / be := Wd ay aj; let y' := (1 - aQ) * aT
   have a4 : px (a9 y') < ZP + (1 / 20 : ℝ) * aS := by
    have hI : px Vo = ZP + (1 / 2 : ℝ) * aS := by
     simp only [Vo, qc, qd, qa, ze, zk, Z]; norm_num [Vn, ZP, ZV, ZS, ZT, aS, Z0]
    have : px (a9 y') = (1 - y' / be) * ZP + (y' / be) * px Vo := by simp [a9, Vm]
    rw [this, hI]; norm_num [aS, ZP]; linarith
   have a5 : ZP + (19 / 20 : ℝ) * aS < px (ba y') := by
    have hI : px Vo = ZP + (1 / 2 : ℝ) * aS := by
     simp only [Vo, qc, qd, qa, ze, zk, Z]; norm_num [Vn, ZP, ZV, ZS, ZT, aS, Z0]
    have : px (ba y') = (1 - y' / be) * 1 + (y' / be) * px Vo := by simp [ba, qc]
    rw [this, hI]; norm_num [aS, ZP]; linarith
   have hl : 0 < px (ba y') - px (a9 y') := by linarith
   let sv := (x - px (a9 y')) / (px (ba y') - px (a9 y'))
   have bs : sv ∈ Ioo (0 : ℝ) 1 := ⟨Wd (by linarith) hl, (WV hl).mpr (by linarith)⟩
   have aP : aU = (1 - sv) • a9 y' + sv • ba y' := by
    apply za
    · have hne : px (ba y') - px (a9 y') ≠ 0 := hl.ne'
      change x = (1 - sv) * px (a9 y') + sv * px (ba y'); simp only [sv]; field_simp; ring
    · change y' = (1 - sv) * py (a9 y') + sv * py (ba y')
      have bl : py (a9 y') = y' := by simp [a9, Vm, be, W8 _ aj.ne']
      have hp1 : py (ba y') = y' := by simp [ba, qc, be, W8 _ aj.ne']
      rw [bl, hp1]; ring
   have aA : (1 - sv / 2) • a9 y' + (sv / 2) • ba y' ∈ interior V8 := by
    rw [V8, wb.iE]; have ha : 0 < y' / be := hτ0
    have hb : 0 < (1 - sv / 2) * (1 - y' / be) := Wc (by linarith [bs.2]) (by linarith)
    have hc : 0 < (sv / 2) * (1 - y' / be) := Wc (Hp0 bs.1) (by linarith)
    have hU0 : y' / be + (1 - sv / 2) * (1 - y' / be) + (sv / 2) * (1 - y' / be) = 1 := by ring
    have bf : (1 - sv / 2) • a9 y' + (sv / 2) • ba y' =
     (y' / be) • Vo + ((1 - sv / 2) * (1 - y' / be)) • Vm +
      ((sv / 2) * (1 - y' / be)) • qc := by
     simp only [a9, ba, Xk, Xl]; module
    rw [bf]; intro idx
    have br : (y' / be) • Vo + ((1 - sv / 2) * (1 - y' / be)) • Vm +
     ((sv / 2) * (1 - y' / be)) • qc - ![Vo, Vm, qc] idx =
     (y' / be) • (Vo - ![Vo, Vm, qc] idx) +
     ((1 - sv / 2) * (1 - y' / be)) • (Vm - ![Vo, Vm, qc] idx) +
     ((sv / 2) * (1 - y' / be)) • (qc - ![Vo, Vm, qc] idx) := by
     have h1 : ![Vo, Vm, qc] idx = (y' / be) • ![Vo, Vm, qc] idx +
      ((1 - sv / 2) * (1 - y' / be)) • ![Vo, Vm, qc] idx +
      ((sv / 2) * (1 - y' / be)) • ![Vo, Vm, qc] idx := by
      rw [← Xo, ← Xo, hU0, Xp]
     conv_lhs => rw [sub_eq_add_neg, h1]
     simp only [Xm, neg_add_rev]; abel
    rw [br, zC, zC, zE, zE, zE]; fin_cases idx
    · have h0 : 0 < zy (Vm - Vo) (qc - Vo) := wb 0 2 (by intro h; cases h) (by intro h; cases h)
      change 0 < (y' / be) * zy (Vm - Vo) (Vo - Vo) + ((1 - sv / 2) * (1 - y' / be)) *
       zy (Vm - Vo) (Vm - Vo) +
       ((sv / 2) * (1 - y' / be)) * zy (Vm - Vo) (qc - Vo)
      have cz : ∀ u, zy u 0 = 0 := fun u => by simp [zy]
      simp only [XG, zA, cz, Xz]; linarith [Wc hc h0]
    · have h0 : 0 < zy (qc - Vm) (Vo - Vm) := wb 1 0 (by intro h; cases h) (by intro h; cases h)
      change 0 < (y' / be) * zy (qc - Vm) (Vo - Vm) + ((1 - sv / 2) * (1 - y' / be)) *
       zy (qc - Vm) (Vm - Vm) +
       ((sv / 2) * (1 - y' / be)) * zy (qc - Vm) (qc - Vm)
      have cz : ∀ u, zy u 0 = 0 := fun u => by simp [zy]
      simp only [XG, zA, cz, Xz]; linarith [Wc ha h0]
    · have h0 : 0 < zy (Vo - qc) (Vm - qc) := wb 2 1 (by intro h; cases h) (by intro h; cases h)
      change 0 < (y' / be) * zy (Vo - qc) (Vo - qc) + ((1 - sv / 2) * (1 - y' / be)) *
       zy (Vo - qc) (Vm - qc) +
       ((sv / 2) * (1 - y' / be)) * zy (Vo - qc) (qc - qc)
      have cz : ∀ u, zy u 0 = 0 := fun u => by simp [zy]
      simp only [XG, zA, cz, Xz]; linarith [Wc hb h0]
   have an : ba y' ∈ V8 := (Zg _).segment_subset (wb.vM2 2) (wb.vM2 0)
    (Zw.mpr ⟨y' / be, ⟨hτ0.le, by linarith⟩, rfl⟩)
   rw [aP]
   refine (Zg ![Vo, Vm, qc]).openSegment_interior_self_subset_interior
    aA an (Zv.mpr ⟨(sv / 2) / (1 - sv / 2), ⟨Wd (Hp0 bs.1) (by linarith [bs.2]),
     (WV (by linarith [bs.2])).mpr (by linarith [bs.2])⟩, ?_⟩)
   have hne : 1 - sv / 2 ≠ 0 := by linarith [bs.2]
   have h1 : (1 - sv / 2 / (1 - sv / 2)) * (1 - sv / 2) = 1 - sv := by
    rw [sub_mul, XC, W8 _ hne]; ring
   have h2 : (1 - sv / 2 / (1 - sv / 2)) * (sv / 2) + sv / 2 / (1 - sv / 2) = sv := by
    rw [one_sub_div hne, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
   rw [Xk, Xl, Xl, h1, Xv, ← Xo, h2]
  have aG : (Vy m).ap aU ∈ interior aL := hA.image_interior V8 ▸ ⟨aU, ad, rfl⟩
  have a6 : (Vy m).ap aU ∈ interior qM := Mh (VP m)
   (hA.image_interior qM ▸ ⟨aU, Mh wf.2 ad, rfl⟩)
  have aw : (Vy m).ap aU ∈ aR ∩ interior aL := ⟨⟨M2.mpr ⟨j, Mi aD, p⟩, fun hf => hf.2 a6⟩, aG⟩
  exact ⟨aU, ⟨_, aw, (Vy m).left_inv aU⟩, by simp [aU]⟩
 have aa : Ioo bv bu ⊆ px '' (hA.symm '' (aR ∩ interior aL)) := fun x hx => aH x hx
 have av : ofReal ((2 / 5 : ℝ) * aS) ≤ H1 (hA.symm '' (aR ∩ interior aL)) := by
  calc ofReal ((2 / 5 : ℝ) * aS)
      = ofReal (bu - bv) := by simp [bu]
    _ = volume (Ioo bv bu) := (WB).symm
    _ ≤ volume (px '' (hA.symm '' (aR ∩ interior aL))) := Mc aa
    _ = Measure.hausdorffMeasure 1 (px '' (hA.symm '' (aR ∩ interior aL))) := by
          rw [← hausdorffMeasure_real]
    _ ≤ (1 : NNReal) ^ (1 : ℝ) * H1 (hA.symm '' (aR ∩ interior aL)) :=
        zv.hausdorffMeasure_image_le zero_le_one (hA.symm '' (aR ∩ interior aL))
    _ = H1 (hA.symm '' (aR ∩ interior aL)) := by simp [H1]
 have ak := z2 (Vy m) (hA.symm '' (aR ∩ interior aL))
 have v : (Vy m).ap '' (hA.symm '' (aR ∩ interior aL)) = aR ∩ interior aL := by
  change hA '' (hA.symm '' _) = _; exact hA.image_symm_image _
 rw [v, VA] at ak; change H1 (aR ∩ interior aL) = ofReal qm * H1 _ at ak
 have am : ofReal (qm * ((2 / 5 : ℝ) * aS)) ≤ H1 (aR ∩ interior aL) := by
  rw [ofReal_mul ao.le, ak]; gcongr
 have aF := (X8 (Ma (Mc (μ := H1) M4) hS1).ne).mp am
 have af : (2 / 5 : ℝ) * aS ≤ aX := by
  simp only [aX]; have := WQ aF (WN.mpr ao.le); rwa [W7 ao.ne'] at this
 simp only [aS, ZP] at af; linarith [ag]
private lemma wl (D : Ge qM qN) (m : ℕ)
 (hS1 : H1 ((⋃ i, frontier (D.piece i)) \ frontier qM) < ⊤) (j : Fin D.n) (aC : ℝ)
 (aa : 0 < aC) (v : aC < (1 / 10 : ℝ) * py Vo) (o : (Vy m).ap '' openSegment ℝ
  ((1 - aC / py Vo) • Vm + (aC / py Vo) • Vo) ((1 - aC / py Vo) • qc + (aC / py Vo) • Vo) ⊆
   interior (D.piece j))
 (ab : (ZN ^ m)⁻¹ * (H1 (((⋃ i, frontier (D.piece i)) \ frontier qM) ∩
  interior ((Vy m).ap '' V8))).toReal < 1 / 4000)
 (l :
  let az := (Vy m).ap Vo; let f0 := (Vy m).ot (Vq⁻¹ • (Vm - Vo))
  let f1 := (Vy m).ot (Vq⁻¹ • (qc - Vo)); let aO := (Vz m).ot (Vq⁻¹ • (Vf Vm - Vf Vo))
  let aB := (Vz m).ot (Vr⁻¹ • (Vf qd - Vf Vo))
  D.move j az = (Vz m).ap (Vf Vo) ∧ (zy aO (D.move j (az + f0) - D.move j az) = 0 ∨
   zy aB (D.move j (az + f0) - D.move j az) = 0) ∧
   (zy aO (D.move j (az + f1) - D.move j az) = 0 ∨
    zy aB (D.move j (az + f1) - D.move j az) = 0)) : False := by
 let qm : ℝ := ZN ^ m; let aR : ℝ := py Vo
 have g : (96577 / 10000000 : ℝ) < aR ∧ aR < 96628 / 10000000 := by
  simp only [aR, Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, zf, zl, J]
  exact ⟨by linarith [Z3.1], by linarith [Z3.2]⟩
 have af : 0 < aR := XL (by norm_num) g.1; let aA : ℝ := 1 - ZP
 let aM : ℝ → PL := fun y => (1 - y / aR) • Vm + (y / aR) • Vo
 let aN : ℝ → PL := fun y => (1 - y / aR) • qc + (y / aR) • Vo
 let aw : PL := Vq⁻¹ • (Vm - Vo); let ax : PL := Vq⁻¹ • (qc - Vo)
 have c : ‖aw‖ = 1 := by
  simp only [aw, X5, ← W1, Vt, Mb (by norm_num [Vq, ZN, ZO] : (0 : ℝ) ≤ Vq⁻¹),
   W5 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0)]
 have d : ‖ax‖ = 1 := by
  simp only [ax, X5, ← W1, XP qc Vo, Vu, Mb (by norm_num [Vq, ZN, ZO] : (0 : ℝ) ≤ Vq⁻¹),
   W5 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0)]
 have q : (23 / 100 : ℝ) < zy aw ax ^ 2 := by
  have aX : zy aw ax = Vq⁻¹ ^ 2 * (aA * aR) := by
   rw [show aw = Vq⁻¹ • (Vm - Vo) from rfl, show ax = Vq⁻¹ • (qc - Vo) from rfl, zF, zE]
   simp only [zy, Vm, qc, zg, zh, Z, J, aA, aR]; ring
  rw [aX]
  have a2 : (484 / 1000 : ℝ) < Vq⁻¹ ^ 2 * (aA * aR) := by
   norm_num [Vq, ZN, ZO, aA, ZP]; linarith [g.1]
  nlinarith only [a2]
 let az := (Vy m).ap Vo; let aO : PL := (Vz m).ot (Vq⁻¹ • (Vf Vm - Vf Vo))
 let aB : PL := (Vz m).ot (Vr⁻¹ • (Vf qd - Vf Vo)); let aE : PL := Vr⁻¹ • (Vf qd - Vf Vo)
 let aQ : PL := -(Vf aw); let aF : PL := -(Vf ax)
 have ae : aF = aE := by
  have h1 : -(qc - Vo) = (Vq / Vr) • (qd - Vo) := by
   have a6 : Vq / Vr = (399 / 401 : ℝ)⁻¹ := by norm_num [Vr, ZP, Vq, ZN, ZO]
   rw [a6]; simp only [Vo, Vn, ZP]; norm_num; module
  change -(Vf (Vq⁻¹ • (qc - Vo))) = aE; rw [Xq, ← smul_neg, ← map_neg, h1, Xq, map_sub, Xl]
  change _ = Vr⁻¹ • _; congr 1; exact W7 (by norm_num [Vq, ZN, ZO]) _
 have au : (Vz m).ot aQ = -aO := by simp [aQ, aw, aO, map_neg, map_sub]
 have an : (Vz m).ot aF = aB := by rw [ae]
 rcases zP (D.move j) with ⟨cj, sj, εj, aH, hεj, _, aZ⟩
 let Rj := zI cj sj εj aH hεj
 let aD : PL ≃ₗᵢ[ℝ] PL := ((Vy m).ot.trans Rj).trans (Vz m).ot.symm
 have al : ∀ u : PL, D.move j ((Vy m).ap (Vo + u)) = (Vz m).ap (Vf Vo + aD u) := by
  intro u
  have h1 : (Vy m).ap (Vo + u) = az + qm • (Vy m).ot u := by simp [az, zQ.ap, VA, qm, Xv]
  have h2 : D.move j (az + qm • (Vy m).ot u) = D.move j az + qm • Rj ((Vy m).ot u) := by
   conv_lhs => rw [aZ]
   rw [aZ az, Xr, Xq]; dsimp only [Rj]; abel
  rw [h1, h2, l.1]; simp [zQ.ap, VB, qm, aD, Xv]
 have b : (aD aw = aQ ∧ aD ax = aF) ∨ (aD aw = aF ∧ aD ax = aQ) := by
  have r : ∀ {f u : PL}, ‖f‖ = 1 → ‖u‖ = 1 → zy f u = 0 → u = f ∨ u = -f := by
   intro f u hf hu aX; have aJ := zG f u; rw [aX, hf, hu] at aJ
   rcases sq_eq_one_iff.mp (show (@inner ℝ PL _ f u) ^ 2 = 1 by linarith) with hd | hd
   · left; refine X2.mp (Uw.mp (Uz.mp ?_))
     rw [Us, hu, hf, show @inner ℝ PL _ u f = 1 by rw [Wk, hd]]; ring
   · right; refine eq_neg_of_add_eq_zero_left (Uw.mp (Uz.mp ?_))
     rw [norm_add_sq_real, hu, hf, show @inner ℝ PL _ u f = -1 by rw [Wk, hd]]; ring
  have ar : ‖aQ‖ = 1 := by simp [aQ, c]
  have am : ‖aF‖ = 1 := by simp [aF, d]
  have p : ∀ e : PL, ‖e‖ = 1 → (zy aO (Rj ((Vy m).ot e)) = 0 ∨ zy aB (Rj ((Vy m).ot e)) = 0) →
   aD e = aQ ∨ aD e = -aQ ∨ aD e = aF ∨ aD e = -aF := by
   intro e he aI
   have aS : Rj ((Vy m).ot e) = (Vz m).ot (aD e) := by simp [aD]
   rw [aS] at aI
   rcases aI with h1 | h2
   · have : zy ((Vz m).ot aQ) ((Vz m).ot (aD e)) = 0 := by
      rw [au, ← neg_one_smul ℝ aO, zF, h1, Xz]
     have h0 : zy aQ (aD e) = 0 := by
      have a0 := zG ((Vz m).ot aQ) ((Vz m).ot (aD e)); have a1 := zG aQ (aD e)
      rw [this, (Vz m).ot.inner_map_map, W0, W0] at a0; exact Uz.mp (by linarith)
     rcases r ar (by rw [aD.norm_map, he]) h0 with h | h
     · exact Or.inl h
     · exact Or.inr (Or.inl h)
   · have : zy ((Vz m).ot aF) ((Vz m).ot (aD e)) = 0 := by
      rw [an]; exact h2
     have h0 : zy aF (aD e) = 0 := by
      have a0 := zG ((Vz m).ot aF) ((Vz m).ot (aD e)); have a1 := zG aF (aD e)
      rw [this, (Vz m).ot.inner_map_map, W0, W0] at a0; exact Uz.mp (by linarith)
     rcases r am (by rw [aD.norm_map, he]) h0 with h | h
     · exact Or.inr (Or.inr (Or.inl h))
     · exact Or.inr (Or.inr (Or.inr h))
  have aj : ∀ f, D.move j (az + f) - D.move j az = Rj f := fun f => by
   rw [aZ (az + f), aZ az, Xr]; dsimp only [Rj]; abel
  have a3 := l.2.1; rw [aj] at a3; have hp1 := l.2.2; rw [aj] at hp1; have aU := p aw c a3
  have aV := p ax d hp1
  have ad : 0 < @inner ℝ PL _ aw ax := by
   have h1 : @inner ℝ PL _ (Vm - Vo) (qc - Vo) =
    (dist Vm Vo ^ 2 + dist Vo qc ^ 2 - dist Vm qc ^ 2) / 2 := by
    rw [zr, zr, zr, zx]; simp; ring
   simp only [aw, ax, real_inner_smul_left, Wm, h1, Vt, Vu]
   have aY : dist Vm qc = 1 - ZP := by
    refine (UB XQ (by norm_num [ZP])).mp ?_
    rw [zr]; simp [Vm, qc]; ring
   rw [aY]; norm_num [Vq, ZN, ZO, ZP]
  have aq : @inner ℝ PL _ aQ aF = @inner ℝ PL _ aw ax := by simp [aQ, aF, Vf.inner_map_map]
  have ao : @inner ℝ PL _ (aD aw) (aD ax) = @inner ℝ PL _ aw ax := aD.inner_map_map _ _
  have av : @inner ℝ PL _ aw ax < 1 := by
   have hl := zG aw ax; rw [c, d] at hl; nlinarith [q]
  have ag : ¬(aD aw + aD ax = -(aQ + aF)) := by
   intro aK; let τ : ℝ := Vq * (1 - aC / aR)
   have hτ : 0 < τ := Wc (by norm_num [Vq, ZN, ZO]) (Wf.mpr ((WV af).mpr (by linarith [v])))
   let aP : PL := Vo + (τ / 2) • (aw + ax)
   have ah : aP ∈ openSegment ℝ (aM aC) (aN aC) := by
    refine Zv.mpr ⟨1 / 2, by norm_num, ?_⟩
    have aW : Vq ≠ 0 := by norm_num [Vq, ZN, ZO]
    apply za <;>
     simp only [aP, aM, aN, aw, ax, τ, ze, zf, zg, zh, zk, zl] <;>
     field_simp <;> ring
   have ay : D.move j ((Vy m).ap aP) ∈ qN := D.coverMoved.subset <| M2.mpr ⟨j, MK _
    (Mg (o ⟨aP, ah, rfl⟩))⟩
   rw [show aP = Vo + (τ / 2) • (aw + ax) from rfl, al, Xq, Xr, aK] at ay
   set w := Vf Vo + (τ / 2) • -(aQ + aF)
   have ak : zy (qf - qe) (w - qe) < 0 := by
    have a5 : zy (qf - qe) (Vf Vo - qe) = 0 := by
     rw [Vp, Xr, Xq, Xq, Xq, Vj]; have hW := Vs; have aT := Vh; rw [hW, aT]
     have : (1 - ZP * Vn) • qf + (ZP * Vn) • qe - qe = (1 - ZP * Vn) • (qf - qe) := by module
     rw [this, zE, zA, Xz]
    have a8 : w - qe = (Vf Vo - qe) + (τ / 2) • (Vf aw + Vf ax) := by simp [w, aQ, aF]; abel
    rw [a8, zC, a5, XE, zE, zC]
    have h0 : zy (qf - qe) (Vf aw) = 0 := by
     have : Vf aw = (Vq⁻¹ * (ZP * Vn)) • (qf - qe) := by
      simp only [aw, Xq, map_sub]; rw [Vp, Xr, Xq, Xq, Xq, Vj]; have hW := Vs; have aT := Vh
      rw [hW, aT]; simp [Xn, Xm, Xl]; module
     rw [this, zE, zA, Xz]
    have h1 : zy (qf - qe) (Vf ax) < 0 := by
     have : Vf ax = -aF := by simp [aF]
     rw [this, ae]; simp only [aE, ← neg_smul, zE]
     have aL : 0 < zy (qf - qe) (Vf qd - Vf Vo) := by
      have := wc 2 1 (by intro h; cases h) (by intro h; cases h)
      change 0 < zy (Vf Vo - qe) (Vf qd - qe) at this
      have aG : Vf Vo - qe = (1 - ZP * Vn) • (qf - qe) := by
       rw [Vp, Xr, Xq, Xq, Xq, Vj]; have hW := Vs; have aT := Vh
       rw [hW, aT]; simp [Xn, Xm]; abel
      have a7 : zy (qf - qe) (Vf qd - qe) = zy (qf - qe) (Vf qd - Vf Vo) := by
       have : Vf qd - qe = (Vf qd - Vf Vo) + (Vf Vo - qe) := by abel
       rw [this, zC, a5, XD]
      rw [aG, zF, a7] at this
      have a4 : 0 < 1 - ZP * Vn := by norm_num [ZP, Vn]
      nlinarith
     have hc : 0 < Vr⁻¹ := by norm_num [Vr, Vq, ZP, ZN, ZO]
     nlinarith
    rw [h0, XE]; nlinarith
   linarith [wi m ay]
  rcases aU with h0 | h0 | h0 | h0 <;> rcases aV with h1 | h1 | h1 | h1
  · exfalso; rw [h0, h1, Wn, ar, K16] at ao; linarith
  · exfalso; rw [h0, h1, Ux, Wn, ar, K16] at ao; linarith
  · exact Or.inl ⟨h0, h1⟩
  · exfalso; rw [h0, h1, Ux, aq] at ao; linarith
  · exfalso; rw [h0, h1, Uy, Wn, ar, K16] at ao; linarith
  · exfalso; rw [h0, h1, Uy, Ux, Wn, ar, K16] at ao; linarith
  · exfalso; rw [h0, h1, Uy, aq] at ao; linarith
  · exfalso; exact ag (by rw [h0, h1]; abel)
  · exact Or.inr ⟨h0, h1⟩
  · exfalso; rw [h0, h1, Ux, Wk aQ aF, aq] at ao; linarith
  · exfalso; rw [h0, h1, Wn, am, K16] at ao; linarith
  · exfalso; rw [h0, h1, Ux, Wn, am, K16] at ao; linarith
  · exfalso; rw [h0, h1, Uy, Wk aQ aF, aq] at ao; linarith
  · exfalso; exact ag (by rw [h0, h1]; abel)
  · exfalso; rw [h0, h1, Uy, Wn, am, K16] at ao; linarith
  · exfalso; rw [h0, h1, Uy, Ux, Wn, am, K16] at ao; linarith
 exact wk D m j aD al b aa v o hS1 ab
private lemma wm (D : Ge qM qN) (m : ℕ) (j : Fin D.n) (l : Set PL) :
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 let g : Set PL := (Vz m).ap '' (Vf '' V9); let e : Set PL := (Vz m).ap '' wa
 let badLeg0 : Set PL := ((seamB ∩ interior e) ∪ (seamB ∩ interior g) ∪
  (⋃ k : Fin m, seamB ∩ interior (VG k.val))) ∪ l
 let b : ℕ → PL := fun r => if r < m + 3 then V2 r else (Vz m).ap (Vf Vo)
 let c : ℕ → PL := fun r => if r < m + 3 then V3 r else (Vz m).ap (Vf qd)
 ∀ z ∈ frontier (D.move j '' D.piece j),
  z ∈ badLeg0 ∪ ⋃ α : Fin (m + 4), segment ℝ (b α.val) (c α.val) := by
 dsimp only; let hB := (Vz m).toHomeomorph; let g : Set PL := (Vz m).ap '' (Vf '' V9)
 let e : Set PL := (Vz m).ap '' wa
 let b : ℕ → PL := fun r => if r < m + 3 then V2 r else (Vz m).ap (Vf Vo)
 let c : ℕ → PL := fun r => if r < m + 3 then V3 r else (Vz m).ap (Vf qd)
 intro z hz
 rcases V5 D m hz with (ad | hk) | v
 · have p : z ∈ VE m := Mg ad.2; rw [VE, ← wg.1, image_union] at p
   rcases p with hQ | hBf
   · by_cases ae : z ∈ interior g
     · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ad.1, ae⟩)))
     · have aa : z ∈ frontier g := ⟨Mi hQ, ae⟩
       change z ∈ frontier (hB '' (Vf.toHomeomorph '' V9)) at aa
       have ag : frontier V9 = _ := Vw.fE
       rw [← hB.image_frontier, ← Vf.toHomeomorph.image_frontier, ag] at aa
       rcases aa with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
       have d : Vf w ∈ interior qN := by
        have := ad.2; change _ ∈ interior (hB '' qN) at this; rw [← hB.image_interior] at this
        rcases this with ⟨u, hu, heq⟩; exact hB.injective heq ▸ hu
       rcases M2.mp hw with ⟨idx, q⟩
       fin_cases idx
       · exfalso; have ah : Vf w ∈ frontier qN := by
          rw [qN, qT.fE]; refine M2.mpr ⟨2, ?_⟩
          have o : w ∈ segment ℝ qb Vm := by simpa [z5] using q
          rcases Zw.mp o with ⟨s, hs, rfl⟩
          rw [Xr, Xq, Xq, Mm]; have hO := Vg; have hW := Vs; rw [hO, hW]; exact Zw.mpr ⟨s, hs, rfl⟩
         exact ah.2 d
       · exfalso; have ah : Vf w ∈ frontier qN := by
          rw [qN, qT.fE]; refine M2.mpr ⟨1, ?_⟩
          have h1 : w ∈ segment ℝ Vm (ZT • qa) := Zx ⟨Mk _ _,
           Vp ▸ (Zw.mpr ⟨ZP * Vn, by norm_num [ZP, Vn], rfl⟩)⟩ q
          rcases Zw.mp h1 with ⟨s, hs, rfl⟩
          rw [Xr, Xq, Xq, Xq, Vj, Mm]; have hW := Vs; have af := Vh
          rw [hW, af]; exact Zw.mpr ⟨s, hs, rfl⟩
         exact ah.2 d
       · right; refine M2.mpr ⟨⟨m + 3, by omega⟩, ?_⟩
         dsimp only [b, c]; rw [if_neg (by omega), if_neg (by omega)]; rw [← (Vz m).iS]
         refine ⟨Vf w, ?_, rfl⟩
         rcases Zw.mp q with ⟨s, hs, rfl⟩
         rw [Xr, Xq, Xq]; exact Zw.mpr ⟨s, hs, rfl⟩
       · exfalso; have ah : Vf w ∈ frontier qN := by
          rw [qN, qT.fE]; refine M2.mpr ⟨0, ?_⟩
          have o : w ∈ segment ℝ qd qb := by simpa [z5] using q
          rcases Zw.mp o with ⟨s, ⟨aj, ak⟩, rfl⟩
          rw [Xr, Xq, Xq, qd, Xq, Vj]; have hO := Vg; rw [hO]
          refine Zw.mpr ⟨(1 - s) * (ZV / ZT), ⟨W9 (by linarith)
           (by norm_num [ZV, ZS, ZT]),
           by simp only [ZV, ZS, ZT]; nlinarith⟩, ?_⟩
          exact za (by
           change (1 - (1 - s) * (ZV / ZT)) * 0 +
           (1 - s) * (ZV / ZT) * ZT = (1 - s) * (ZV * 1) + s * 0
           rw [Xt, W8 _ (by norm_num [ZT] : ZT ≠ 0)]; ring)
           (by simp [qG, z5, qb, qc, qe])
         exact ah.2 d
   · by_cases ab : z ∈ interior e
     · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ad.1, ab⟩)))
     · have aa : z ∈ frontier e := ⟨Mi hBf, ab⟩; change z ∈ frontier (hB '' wa) at aa
       rw [← hB.image_frontier, wa, wc.fE] at aa
       rcases aa with ⟨w, hw, rfl⟩
       have d : w ∈ interior qN := by
        have := ad.2; change _ ∈ interior (hB '' qN) at this; rw [← hB.image_interior] at this
        rcases this with ⟨u, hu, heq⟩; exact hB.injective heq ▸ hu
       rcases M2.mp hw with ⟨idx, q⟩
       fin_cases idx
       · right; refine M2.mpr ⟨⟨m + 3, by omega⟩, ?_⟩
         dsimp only [b, c]; rw [if_neg (by omega), if_neg (by omega)]
         rw [← (Vz m).iS]; exact ⟨w, q, rfl⟩
       · exfalso; have ah : w ∈ frontier qN := by
          rw [qN, qT.fE]; refine M2.mpr ⟨0, ?_⟩
          refine Zx ⟨?_, Ml _ _⟩ q
          rw [qd, Xq, Vj]; refine Zw.mpr ⟨ZV / ZT, by norm_num [ZV, ZS, ZT], ?_⟩
          exact za (by
            change (1 - ZV / ZT) * 0 + ZV / ZT * ZT = ZV * 1
            rw [W8 _ (by norm_num [ZT] : ZT ≠ 0)]; ring)
            (by simp [qG, z5, qb, qc, qe])
         exact ah.2 d
       · exfalso; have ah : w ∈ frontier qN := by
          rw [qN, qT.fE]; refine M2.mpr ⟨1, ?_⟩
          have o : w ∈ segment ℝ qe (Vf Vo) := by simpa [z5] using q
          refine Zx ⟨Mk _ _, ?_⟩ o
          rw [Vp, Xr, Xq, Xq, Xq, Vj, Mm]; have hW := Vs; have af := Vh; rw [hW, af]
          exact Zw.mpr ⟨ZP * Vn, by norm_num [ZP, Vn], rfl⟩
         exact ah.2 d
 · exact Or.inl (Or.inl (Or.inr hk))
 · right; rcases M2.mp v with ⟨α, hα⟩
   exact M2.mpr ⟨⟨α.val, by omega⟩, by dsimp only [b, c]; rwa [if_pos α.isLt, if_pos α.isLt]⟩
private lemma wn (m : ℕ) (g : PL ≃ᵢ PL)
 (aa f0 f1 : PL) (s2 : ℝ) (al : (23 / 100 : ℝ) < s2 ∧ s2 < 24 / 100) (α β : Fin (m + 4))
 (p q : ℕ → PL) (ad : ∀ r, p r = if r < m + 3 then V2 r else (Vz m).ap (Vf Vo))
 (ae : ∀ r, q r = if r < m + 3 then V3 r else (Vz m).ap (Vf qd))
 (hα_ne : p α.val ≠ q α.val) (hβ_ne : p β.val ≠ q β.val)
 (hα_pt : zy (q α.val - p α.val) (g aa - p α.val) = 0)
 (hβ_pt : zy (q β.val - p β.val) (g aa - p β.val) = 0)
 (hα_dir : zy (q α.val - p α.val) (g (aa + f0) - g aa) = 0)
 (hβ_dir : zy (q β.val - p β.val) (g (aa + f1) - g aa) = 0)
 (j : zy (q α.val - p α.val) (q β.val - p β.val) ^ 2 =
  s2 * (‖q α.val - p α.val‖ ^ 2 * ‖q β.val - p β.val‖ ^ 2)) :
 let aj := (Vz m).ot (Vq⁻¹ • (Vf Vm - Vf Vo)); let ab := (Vz m).ot (Vr⁻¹ • (Vf qd - Vf Vo))
 g aa = (Vz m).ap (Vf Vo) ∧ (zy aj (g (aa + f0) - g aa) = 0 ∨ zy ab (g (aa + f0) - g aa) = 0) ∧
  (zy aj (g (aa + f1) - g aa) = 0 ∨ zy ab (g (aa + f1) - g aa) = 0) := by
 dsimp only; let qm : ℝ := ZN ^ m; have o : 0 < qm := K14 (by norm_num [ZN]) m
 let aj : PL := (Vz m).ot (Vq⁻¹ • (Vf Vm - Vf Vo))
 let ab : PL := (Vz m).ot (Vr⁻¹ • (Vf qd - Vf Vo))
 have cA0 := wj m p q (fun r hr => by simp [ad, ae, hr])
  (by simp only [ad, ae, show ¬(m + 3 < m + 3) by omega, ↓reduceIte,
   zQ.sb, VB])
  al α β j
 have b : Vf Vo ∈ segment ℝ qe qf := by
  rw [Vp, Xr, Xq, Xq, Xq, Vj, Mm]; have hW := Vs; have ak := Vh; rw [hW, ak]
  exact Zw.mpr ⟨ZP * Vn, by norm_num [ZP, Vn], rfl⟩
 have v : ∀ r : ℕ, (Even m ∧ r = 2) ∨ (Odd m ∧ r = 0) ∨ r = m + 3 →
  zy (q r - p r) ((Vz m).ap (Vf Vo) - p r) = 0 := by
  rintro r (⟨he, rfl⟩ | ⟨ho, rfl⟩ | rfl)
  · have af : (Vz m).ap (Vf Vo) ∈ segment ℝ qe qf := ((VS m).1 he).2 ⟨_, b, rfl⟩
    simp only [ad, ae, show 2 < m + 3 by omega, ↓reduceIte, V2, V3]
    rcases Zw.mp af with ⟨s, _, ah⟩
    rw [← ah]
    have : (1 - s) • qe + s • qf - qe = s • (qf - qe) := by rw [Xn, Xp, Xm]; abel
    rw [this, zE, zA, Xz]
  · have af : (Vz m).ap (Vf Vo) ∈ segment ℝ qb qe := ((VS m).2 ho).2 ⟨_, b, rfl⟩
    simp only [ad, ae, show 0 < m + 3 by omega, ↓reduceIte, V2, V3]
    rcases Zw.mp af with ⟨s, _, ah⟩
    rw [← ah]
    have : (1 - s) • qb + s • qe - qb = s • (qe - qb) := by rw [Xn, Xp, Xm]; abel
    rw [this, zE, zA, Xz]
  · simp [ad, ae, zy]
 have nP : zy (q α.val - p α.val) (q β.val - p β.val) ≠ 0 := by
  intro h0; rw [h0, zero_pow (by norm_num)] at j
  have ag : 0 < s2 * (‖q α.val - p α.val‖ ^ 2 * ‖q β.val - p β.val‖ ^ 2) :=
   Wc (XL (by norm_num) al.1)
    (Wc (WP (Uu.mpr (WL.mpr hα_ne.symm))) (WP (Uu.mpr (WL.mpr hβ_ne.symm))))
  linarith
 have i : ∀ r : ℕ, (Even m ∧ r = 2) ∨ (Odd m ∧ r = 0) → ∃ μ ≠ (0 : ℝ), q r - p r = μ • aj := by
  have w : Vf Vm - Vf Vo = (ZP * Vn) • (qf - qe) := by
   rw [Vp, Xr, Xq, Xq, Xq, Vj]; have hW := Vs; have ak := Vh; rw [hW, ak]; simp [Xn, Xm]; abel
  rintro r (⟨he, rfl⟩ | ⟨ho, rfl⟩)
  · simp only [ad, ae, show 2 < m + 3 by omega, ↓reduceIte, V2, V3, aj, (VV m).1 he, w, Xl]
    refine ⟨(Vq⁻¹ * (ZP * Vn))⁻¹, inv_ne_zero (by norm_num [Vq, ZP, Vn, ZN, ZO]), ?_⟩
    rw [W5 (by norm_num [Vq, ZP, Vn, ZN, ZO]), Xp]
  · simp only [ad, ae, show 0 < m + 3 by omega, ↓reduceIte, V2, V3, aj, (VV m).2 ho, w, Xl, Xq]
    have u : Qc.ot (qf - qe) = -(ZU / ZT) • (qe - qb) := by
     have h1 : qf - qe = (-ZU) • Qa := by
      have : qe - qh = -(1 - qg) • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
      simp only [Qa, this, Xl]
      have hc : (-ZU) * ((ZN * ZT)⁻¹ * -(1 - qg)) = 1 := by norm_num [ZU, ZN, ZT, qg]
      rw [hc, Xp]
     have h2 : Qc.ot Qa = qc := by
      apply za <;> simp only [Qc, zI, MW, MX, MY, MZ, qc, Z, J]
      · linear_combination Qb
      · ring
     rw [h1, Xq, h2]
     apply za <;> simp [qc, qe, qb, W8 _ (by norm_num [ZT] : ZT ≠ 0)]
    rw [u]; let c0 : ℝ := Vq⁻¹ * (ZP * Vn) * -(ZU / ZT)
    have hc : c0 ≠ 0 := by norm_num [c0, Vq, ZP, Vn, ZN, ZO, ZU, ZT]
    exact ⟨c0⁻¹, inv_ne_zero hc, by
     rw [Xl, Xt, W5 hc, Xp]⟩
 have d : ∃ μ ≠ (0 : ℝ), q (m + 3) - p (m + 3) = μ • ab := by
  refine ⟨qm * Vr, mul_ne_zero o.ne' (by norm_num [Vr, Vq, ZP, ZN, ZO]), ?_⟩
  simp only [ad, ae, show ¬(m + 3 < m + 3) by omega, ↓reduceIte, ab, zQ.sb, VB, qm, Xq, Xl, Xt,
   W4 (by norm_num [Vr, Vq, ZP, ZN, ZO] : Vr ≠ 0),
   XB]
 have l : ∀ (hαc : (Even m ∧ α.val = 2) ∨ (Odd m ∧ α.val = 0) ∨ α.val = m + 3)
  (hβc : (Even m ∧ β.val = 2) ∨ (Odd m ∧ β.val = 0) ∨ β.val = m + 3),
  g aa = (Vz m).ap (Vf Vo) ∧ (zy aj (g (aa + f0) - g aa) = 0 ∨
   zy ab (g (aa + f0) - g aa) = 0) ∧
   (zy aj (g (aa + f1) - g aa) = 0 ∨ zy ab (g (aa + f1) - g aa) = 0) := by
  intro hαc hβc
  refine ⟨(ZK nP hα_pt hβ_pt).trans (ZK nP (v α.val hαc) (v β.val hβc)).symm, ?_, ?_⟩
  · rcases hαc with h | h | h
    · rcases i α.val (Or.inl h) with ⟨μ, hμ, hμe⟩
      rw [hμe, zF] at hα_dir; exact Or.inl ((X3.mp hα_dir).resolve_left hμ)
    · rcases i α.val (Or.inr h) with ⟨μ, hμ, hμe⟩
      rw [hμe, zF] at hα_dir; exact Or.inl ((X3.mp hα_dir).resolve_left hμ)
    · rcases d with ⟨μ, hμ, hμe⟩
      rw [h, hμe, zF] at hα_dir; exact Or.inr ((X3.mp hα_dir).resolve_left hμ)
  · rcases hβc with h | h | h
    · rcases i β.val (Or.inl h) with ⟨μ, hμ, hμe⟩
      rw [hμe, zF] at hβ_dir; exact Or.inl ((X3.mp hβ_dir).resolve_left hμ)
    · rcases i β.val (Or.inr h) with ⟨μ, hμ, hμe⟩
      rw [hμe, zF] at hβ_dir; exact Or.inl ((X3.mp hβ_dir).resolve_left hμ)
    · rcases d with ⟨μ, hμ, hμe⟩
      rw [h, hμe, zF] at hβ_dir; exact Or.inr ((X3.mp hβ_dir).resolve_left hμ)
 rcases cA0 with
  ⟨he, ⟨hαe, hβe⟩ | ⟨hαe, hβe⟩⟩ | ⟨ho, ⟨hαe, hβe⟩ | ⟨hαe, hβe⟩⟩
 · exact l (Or.inl ⟨he, hαe⟩) (Or.inr (Or.inr (hβe)))
 · exact l (Or.inr (Or.inr (hαe))) (Or.inl ⟨he, hβe⟩)
 · exact l (Or.inr (Or.inl ⟨ho, hαe⟩)) (Or.inr (Or.inr (hβe)))
 · exact l (Or.inr (Or.inr (hαe))) (Or.inr (Or.inl ⟨ho, hβe⟩))
private lemma wo (m : ℕ) {seamB j l missImg : Set PL}
 {quadQ : ℕ → Set PL} (hS2 : H1 seamB < ⊤) (b : H1 missImg < ⊤)
 {qm gF xB dB nA eS rF : ℝ} (h : 0 < qm) (c : (H1 missImg).toReal = qm * nA)
 (g : (H1 (seamB ∩ interior l)).toReal = qm * (gF + xB))
 (d : (H1 (seamB ∩ interior j)).toReal = qm * dB)
 (i : (∑ k : Fin m, (H1 (seamB ∩ interior (quadQ k.val))).toReal) ≤ qm * (2 * eS))
 (h5 : dB + (gF + xB) + 2 * eS + nA ≤ 5 * rF) :
 let p := ((seamB ∩ interior j) ∪ (seamB ∩ interior l) ∪
  (⋃ k : Fin m, seamB ∩ interior (quadQ k.val))) ∪ missImg
 H1 p < ⊤ ∧ (H1 p).toReal ≤ qm * (5 * rF) := by
 intro p; have q : H1 (seamB ∩ interior j) < ⊤ := Ma (Mc M4) hS2
 have r : H1 (seamB ∩ interior l) < ⊤ := Ma (Mc M4) hS2
 have v : ∀ k : Fin m, H1 (seamB ∩ interior (quadQ k.val)) < ⊤ := fun _ => Ma (Mc M4) hS2
 have u : (∑ k : Fin m, H1 (seamB ∩ interior (quadQ k.val))) < ⊤ := Mw.mpr fun k _ => v k
 have o : H1 p ≤ H1 (seamB ∩ interior j) + H1 (seamB ∩ interior l) +
  (∑ k : Fin m, H1 (seamB ∩ interior (quadQ k.val))) + H1 missImg :=
  calc H1 p ≤ H1 ((seamB ∩ interior j) ∪ (seamB ∩ interior l) ∪
          (⋃ k : Fin m, seamB ∩ interior (quadQ k.val))) + H1 missImg := Md _ _
    _ ≤ (H1 ((seamB ∩ interior j) ∪ (seamB ∩ interior l)) +
          H1 (⋃ k : Fin m, seamB ∩ interior (quadQ k.val))) + H1 missImg := by
        gcongr; exact Md _ _
    _ ≤ (H1 (seamB ∩ interior j) + H1 (seamB ∩ interior l) +
          ∑ k : Fin m, H1 (seamB ∩ interior (quadQ k.val))) + H1 missImg := by
        gcongr
        · exact Md _ _
        · exact Mf H1 _
    _ = _ := by abel
 have e : H1 (seamB ∩ interior j) + H1 (seamB ∩ interior l) +
  (∑ k : Fin m, H1 (seamB ∩ interior (quadQ k.val))) + H1 missImg < ⊤ :=
  Mt.mpr ⟨Mt.mpr ⟨Mt.mpr ⟨q, r⟩, u⟩, b⟩
 refine ⟨Ma o e, ?_⟩
 have w := Mq e.ne o
 rw [Mn (Ma le_self_add e).ne b.ne, Mn (add_ne_top.mpr ⟨q.ne, r.ne⟩) u.ne, Mn q.ne r.ne,
  toReal_sum fun k _ => (v k).ne, d, g, c] at w
 nlinarith
private lemma wp (D : Ge qM qN) (m : ℕ)
 (hS1 : H1 ((⋃ i, frontier (D.piece i)) \ frontier qM) < ⊤)
 (hS2 : H1 ((⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN) < ⊤)
 (im j : Fin D.n) (ay : j ≠ im)
 (Tj : Set ℝ) (aB : Tj ⊆ Ioo ((1 / 20 : ℝ) * py Vo) ((1 / 2 : ℝ) * py Vo)) (aA : ∀ y ∈ Tj,
  let bc := py Vo
  (Vy m).ap '' openSegment ℝ ((1 - y / bc) • Vm + (y / bc) • Vo)
   ((1 - y / bc) • qc + (y / bc) • Vo) ⊆ interior (D.piece j))
 (aM : (38 / 10000 : ℝ) < (volume Tj).toReal)
 (a0 : ℝ) (az : a0 ∈ Tj) (am : a0 < (1 / 10 : ℝ) * py Vo)
 (gF xB dB : ℝ) (g0 : 0 ≤ gF) (hξBfl_nn : 0 ≤ xB) (ar : 0 ≤ dB)
 (nA : ℝ) (nL : nA ≤ (3 / 2 : ℝ) * gF) (nD : nA = (H1 (openSegment ℝ Vm Vo \
  frontier ((Vy m).toHomeomorph.symm '' D.piece im))).toReal)
 (aD : (H1 (((⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN) ∩
  interior ((Vz m).ap '' (Vf '' V9)))).toReal = ZN ^ m * (gF + xB))
 (ag : dB = (ZN ^ m)⁻¹ * (H1 (((⋃ i, frontier (D.move i '' D.piece i)) \
  frontier qN) ∩ interior ((Vz m).ap '' wa))).toReal)
 (a1 : ℝ) (ao : 0 ≤ a1) (ab : a1 = (ZN ^ m)⁻¹ *
  (H1 (((⋃ i, frontier (D.piece i)) \ frontier qM) ∩ interior ((Vy m).ap '' V8))).toReal)
 (eS : ℝ) (ah : 0 ≤ eS)
 (al : (∑ k : Fin m, (H1 (((⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN) ∩
  interior (VG k.val))).toReal) ≤ ZN ^ m * (2 * eS))
 (aH : a1 + dB + ((1 / 2 : ℝ) * gF + xB) + eS ≤ ZZ - (Vq + Vr)) : False := by
 let aY : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 let qm : ℝ := ZN ^ m; have aG : 0 < qm := K14 (by norm_num [ZN]) m
 let hA := (Vy m).toHomeomorph; let hB := (Vz m).toHomeomorph
 let P : Set PL := hA.symm '' D.piece im; let aQ : Set PL := (Vz m).ap '' (Vf '' V9)
 let aO : Set PL := (Vy m).ap '' V8; let aP : Set PL := (Vz m).ap '' wa
 let rF : ℝ := ZZ - (Vq + Vr)
 have aj : rF < 1 / 4000 := by norm_num [rF, ZZ, Vq, Vr, ZP, ZN, ZO]
 let ba : ℝ := (1 / 2 : ℝ) * gF + xB; let bc : ℝ := py Vo
 have q : (96577 / 10000000 : ℝ) < bc ∧ bc < 96628 / 10000000 := by
  simp only [bc, Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, zf, zl, J]; have hs := Z3
  exact ⟨by linarith, by linarith⟩
 have ax : 0 < bc := XL (by norm_num) q.1; let aZ : ℝ := 1 - ZP
 let a7 : ℝ → PL := fun y => (1 - y / bc) • Vm + (y / bc) • Vo
 let a8 : ℝ → PL := fun y => (1 - y / bc) • qc + (y / bc) • Vo
 have aF : ∀ y : ℝ, px (a8 y) - px (a7 y) = (1 - y / bc) * aZ := fun y => by
  simp [a7, a8, Vm, qc, aZ]; ring
 have hηAfl_rw : (H1 (openSegment ℝ Vm Vo \ frontier P)).toReal = nA := nD.symm
 have au : (H1 (seamB ∩ interior aP)).toReal = qm * dB := by rw [ag, W6 aG.ne']
 have _ : a1 + dB + ba + eS ≤ rF := aH; let aR : PL := Vq⁻¹ • (Vm - Vo)
 let aS : PL := Vq⁻¹ • (qc - Vo)
 have o : ‖aR‖ = 1 := by
  simp only [aR, X5, ← W1, Vt, Mb (by norm_num [Vq, ZN, ZO] : (0 : ℝ) ≤ Vq⁻¹),
   W5 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0)]
 have p : ‖aS‖ = 1 := by
  simp only [aS, X5, ← W1, XP qc Vo, Vu, Mb (by norm_num [Vq, ZN, ZO] : (0 : ℝ) ≤ Vq⁻¹),
   W5 (by norm_num [Vq, ZN, ZO] : Vq ≠ 0)]
 let a9 : ℝ → ℝ := fun y => qm * Vq * (1 - y / bc)
 let aJ : Set ℝ := a9 '' Tj
 have g : qm * (38 / 10000 : ℝ) < (volume aJ).toReal := by
  have a2 : aJ = (fun s => s + -(qm * Vq)) ⁻¹' ((fun y => -(qm * Vq / bc) * y) '' Tj) := by
   ext s; simp only [aJ, a9, mem_image, mem_preimage]
   exact ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, by rw [← he]; ring⟩, fun ⟨y, hy, he⟩ => ⟨y, hy, by
    dsimp only [qm] at he; have : bc ≠ 0 := ax.ne'
    field_simp at he ⊢; linarith⟩⟩
  rw [a2, measure_preimage_add_right]
  have ad : 0 < qm * Vq / bc := by
   have : 0 < Vq := by norm_num [Vq, ZN, ZO]
   positivity
  rw [wh, abs_neg, XH ad]
  have bd : bc < Vq := by have := q.2; simp only [Vq, ZN, ZO] at this ⊢; linarith
  have h1 : qm < qm * Vq / bc := by rw [lt_div_iff₀ ax]; nlinarith
  have h2 : (38 / 10000 : ℝ) < (volume Tj).toReal := aM; nlinarith
 have e : volume aJ < ⊤ := by
  refine Ma (Mc (s := aJ) (t := Icc 0 (qm * Vq)) ?_) (by rw [volume_Icc]; exact eT)
  rintro _ ⟨y, hy, rfl⟩; have bp := aB hy; have h0 : 0 < y := XL (Wc (by norm_num) ax) bp.1
  have h1 : y < bc := XL bp.2 (by linarith [ax])
  have hc : 0 < qm * Vq := Wc aG (by norm_num [Vq, ZN, ZO])
  exact ⟨W9 hc.le (Wb.mpr ((WW ax).mpr h1.le)),
   mul_le_of_le_one_right hc.le (sub_le_self 1 (Wa h0.le ax.le))⟩
 let aK : ℕ → PL := fun r => if r < m + 3 then V2 r else (Vz m).ap (Vf Vo)
 let aL : ℕ → PL := fun r => if r < m + 3 then V3 r else (Vz m).ap (Vf qd)
 let aI : Set PL := (Vy m).ap '' (openSegment ℝ Vm Vo \ frontier P)
 let an : Set PL := (seamB ∩ interior aP) ∪ (seamB ∩ interior aQ) ∪
  (⋃ k : Fin m, seamB ∩ interior (VG k.val))
 let badLeg0 : Set PL := an ∪ (D.move j '' aI)
 have b := wo m (missImg := D.move j '' aI) (quadQ := VG) hS2 (by
  rw [MV, z2]; exact Mu eT (Ma (Mc M8) (by rw [ZD]; exact eT)))
  aG
  (by rw [MV, z2, VA,
   Mo, Mp aG.le, hηAfl_rw])
  aD au al (rF := rF)
  (by
   change _ ≤ 5 * (ZZ - (Vq + Vr)); linarith only [aH, nL, ao, ar, g0, hξBfl_nn, ah])
 have d : H1 badLeg0 < ⊤ := b.1; have l : (H1 badLeg0).toReal ≤ qm * (5 * rF) := b.2
 have aa : (H1 badLeg0).toReal < (volume aJ).toReal := by
  have : 5 * rF < 38 / 10000 := by linarith
  nlinarith
 have c := wm D m j (D.move j '' aI); let aX := (Vy m).ap Vo; let f0 := (Vy m).ot aR
 let f1 := (Vy m).ot aS
 have aE : ∀ y : ℝ, y < (1 / 2 : ℝ) * bc → a7 y ≠ a8 y := fun y hy h => by
  have hp : px (a8 y) - px (a7 y) = 0 := X2.mpr (XR px h.symm); rw [aF y] at hp
  have h1 : y / bc < 1 / 2 := (div_lt_iff₀ ax).mpr (by linarith)
  have h2 : 0 < aZ := by norm_num [aZ, ZP]
  nlinarith
 have ae : ∀ s ∈ aJ, D.move j (aX + s • f0) ∈
  badLeg0 ∪ ⋃ α : Fin (m + 4), segment ℝ (aK α.val) (aL α.val) := by
  have bd : Vq ≠ 0 := by norm_num [Vq, ZN, ZO]
  have bb : (0 : ℝ) < 1 / 20 := by norm_num
  rintro _ ⟨y, bo, rfl⟩
  have aN : aX + a9 y • f0 = (Vy m).ap (a7 y) := by
   have h1 : a7 y = Vo + (Vq * (1 - y / bc)) • aR := by
    simp only [a7, aR, Xl]; rw [Xt, Xu (1 - y / bc), ← Xt, W4 bd, XC]; module
   rw [h1]; simp only [aX, f0, a9, zQ.ap, VA, qm, Xr, Xq, Xk, Xl, Xt, Xv]
  rw [aN]; have a5 : (1 / 20 : ℝ) * bc < y := (aB bo).1
  have a6 : y < (1 / 2 : ℝ) * bc := (aB bo).2; have hy0 : 0 < y := XL (Wc bb ax) a5
  have hy1 : y < bc := XL a6 (by linarith [ax])
  have aW : (Vy m).ap (a7 y) ∈ D.piece j := (D.polygonal j).1.isClosed.closure_eq ▸
   Mj ((aA y bo).trans Mg)
    (hA.image_closure _ ▸ ⟨a7 y, (Zy (aE y a6)).symm ▸ Mk _ _, rfl⟩)
  have aT : a7 y ∈ openSegment ℝ Vm Vo := Zv.mpr ⟨y / bc, ⟨Wd hy0 ax, (WV ax).mpr hy1⟩, rfl⟩
  by_cases bg : a7 y ∈ frontier P
  · have a3 : (Vy m).ap (a7 y) ∈ frontier (D.piece im) := by
     rw [← hA.symm.image_frontier] at bg
     rcases bg with ⟨w, hw, a4⟩
     have : (Vy m).ap (a7 y) = w := by rw [← a4]; exact (Vy m).right_inv w
     rwa [this]
    have bh : (Vy m).ap (a7 y) ∈ frontier (D.piece j) := ⟨Mi aW, fun bj => by
     rcases Ws.mp
      (show (Vy m).ap (a7 y) ∈ closure (interior (D.piece im)) by
       rw [(D.polygonal im).2.2.1]; exact (D.polygonal im).1.isClosed.closure_eq ▸ a3.1) _
      (Wt (Wr.mp Wg _ bj)).1 with
      ⟨u, bn, bm⟩
     rw [XP] at bm
     exact M3.mp (D.disjointPieces ay) ((Wt (Wr.mp Wg _ bj)).2 bm) bn⟩
    exact c _ (by
     change _ ∈ frontier ((D.move j).toHomeomorph '' _)
     rw [← (D.move j).toHomeomorph.image_frontier]; exact ⟨_, bh, rfl⟩)
  · exact Or.inl (Or.inr ⟨_, ⟨a7 y, ⟨aT, bg⟩, rfl⟩, rfl⟩)
 have af : ∀ s ∈ aJ, D.move j (aX + s • f1) ∈
  badLeg0 ∪ ⋃ α : Fin (m + 4), segment ℝ (aK α.val) (aL α.val) := by
  rintro _ ⟨y, bo, rfl⟩
  have aN : aX + a9 y • f1 = (Vy m).ap (a8 y) := by
   have h1 : a8 y = Vo + (Vq * (1 - y / bc)) • aS := by
    have bd : Vq ≠ 0 := by norm_num [Vq, ZN, ZO]
    simp only [a8, aS, Xl]; rw [Xt, Xu (1 - y / bc), ← Xt, W4 bd, XC]; module
   rw [h1]; simp only [aX, f1, a9, zQ.ap, VA, qm, Xr, Xq, Xk, Xl, Xt, Xv]
  rw [aN]; have a5 : (1 / 20 : ℝ) * bc < y := (aB bo).1
  have a6 : y < (1 / 2 : ℝ) * bc := (aB bo).2; have hy0 : 0 < y := XL (Wc (by norm_num) ax) a5
  have hy1 : y < bc := XL a6 (by linarith [ax])
  have aW : (Vy m).ap (a8 y) ∈ D.piece j := (D.polygonal j).1.isClosed.closure_eq ▸
   Mj ((aA y bo).trans Mg)
    (hA.image_closure _ ▸ ⟨a8 y, (Zy (aE y a6)).symm ▸ Ml _ _, rfl⟩)
  have bf : (Vy m).ap (a8 y) ∈ frontier qM := by
   apply (VR m).2
   refine ⟨a8 y, Zx ⟨Mk _ _, Zw.mpr ⟨Vn, by norm_num [Vn, ZP], rfl⟩⟩ ?_, rfl⟩
   exact Zw.mpr ⟨y / bc, ⟨Wa hy0.le ax.le, (WW ax).mpr hy1.le⟩, rfl⟩
  have bh : (Vy m).ap (a8 y) ∈ frontier (D.piece j) := ⟨Mi aW,
   fun bj => bf.2 (Mh ((ML D.piece j).trans D.cover.subset) bj)⟩
  exact c _ (by
   change _ ∈ frontier ((D.move j).toHomeomorph '' _)
   rw [← (D.move j).toHomeomorph.image_frontier]; exact ⟨_, bh, rfl⟩)
 have av : ‖f0‖ = 1 := ((Vy m).ot.norm_map _).trans o
 have aw : ‖f1‖ = 1 := ((Vy m).ot.norm_map _).trans p
 rcases VY (D.move j) aX f0 av aa d
  e (fun α : Fin (m + 4) => aK α.val) (fun α => aL α.val)
  ae with ⟨α, hα_ne, hα_pt, hα_dir⟩
 rcases VY (D.move j) aX f1 aw aa d
  e (fun α : Fin (m + 4) => aK α.val) (fun α => aL α.val)
  af with ⟨β, hβ_ne, hβ_pt, hβ_dir⟩
 have aq : zy f0 f1 ^ 2 = zy aR aS ^ 2 := by
  have h1 := zG f0 f1; have h2 := zG aR aS; rw [av, aw, (Vy m).ot.inner_map_map] at h1
  rw [o, p] at h2; linarith
 have aC := VZ (D.move j) aX f0 f1 (aL α.val - aK α.val) (aL β.val - aK β.val)
  av aw (WL.mpr hα_ne.symm) (WL.mpr hβ_ne.symm) hα_dir hβ_dir
 rw [aq] at aC
 have ak : (23 / 100 : ℝ) < zy aR aS ^ 2 ∧ zy aR aS ^ 2 < 24 / 100 := by
  have be : zy aR aS = Vq⁻¹ ^ 2 * (aZ * bc) := by
   rw [show aR = Vq⁻¹ • (Vm - Vo) from rfl, show aS = Vq⁻¹ • (qc - Vo) from rfl, zF, zE]
   simp only [zy, Vm, qc, zg, zh, Z, J, aZ, bc]; ring
  rw [be]
  have bk : (484 / 1000 : ℝ) < Vq⁻¹ ^ 2 * (aZ * bc) := by
   norm_num [Vq, ZN, ZO, aZ, ZP]; linarith only [q.1]
  have bi : Vq⁻¹ ^ 2 * (aZ * bc) < 489 / 1000 := by
   norm_num [Vq, ZN, ZO, aZ, ZP]; linarith only [q.2]
  refine ⟨XL (by norm_num) (pow_lt_pow_left₀ bk (by norm_num) (by norm_num)),
   XL (pow_lt_pow_left₀ bi (XM (by norm_num) bk.le) (by norm_num)) (by norm_num)⟩
 have v := wn m (D.move j) aX f0 f1 (zy aR aS ^ 2) ak α β aK aL (fun _ => rfl) (fun _ => rfl)
  hα_ne hβ_ne hα_pt hβ_pt hα_dir hβ_dir aC
 have hy0 : 0 < a0 := XL (Wc (by norm_num) ax) (aB az).1
 have aU : a1 ≤ rF := by
  have bl : 0 ≤ dB + (((1 / 2 : ℝ) * gF + xB) + eS) :=
   add_nonneg ar (add_nonneg (add_nonneg (W9 (by norm_num) g0) hξBfl_nn)
    ah)
  exact XM (le_add_of_nonneg_right bl) (by simpa only [Xv] using aH)
 have aV : (ZN ^ m)⁻¹ * (H1 (aY ∩ interior aO)).toReal < 1 / 4000 := ab ▸ Ma aU aj
 exact wl D m hS1 j a0 hy0 am (aA a0 az) aV v
private lemma wq (D : Ge qM qN) (m : ℕ)
 (hS1 : H1 ((⋃ i, frontier (D.piece i)) \ frontier qM) < ⊤)
 (l : (ZN ^ m)⁻¹ * (H1 (((⋃ i, frontier (D.piece i)) \ frontier qM) ∩
  interior ((Vy m).ap '' V8))).toReal ≤ ZZ - (Vq + Vr)) :
 let aw := py Vo
 let au : ℝ → PL := fun y => (1 - y / aw) • Vm + (y / aw) • Vo
 let av : ℝ → PL := fun y => (1 - y / aw) • qc + (y / aw) • Vo
 ∃ (j : Fin D.n) (Tj : Set ℝ) (an : ℝ), Tj ⊆ Ioo ((1 / 20 : ℝ) * aw) ((1 / 2 : ℝ) * aw) ∧
  (∀ y ∈ Tj, (Vy m).ap '' openSegment ℝ (au y) (av y) ⊆ interior (D.piece j)) ∧
  (38 / 10000 : ℝ) < (volume Tj).toReal ∧
  an ∈ Tj ∧ an < (1 / 10 : ℝ) * aw ∧
  openSegment ℝ (au an) (av an) ⊆ interior V8 := by
 let al : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM; let qm : ℝ := ZN ^ m
 have af : 0 < qm := K14 (by norm_num [ZN]) m; let hA := (Vy m).toHomeomorph
 let aj : Set PL := (Vy m).ap '' V8; let ao : ℝ := qm⁻¹ * (H1 (al ∩ interior aj)).toReal
 let rF : ℝ := ZZ - (Vq + Vr)
 have e : rF < 1 / 4000 := by norm_num [rF, ZZ, Vq, Vr, ZP, ZN, ZO]
 have d : 0 < rF := by norm_num [rF, ZZ, Vq, Vr, ZP, ZN, ZO]
 let aw : ℝ := py Vo
 have c : (96577 / 10000000 : ℝ) < aw ∧ aw < 96628 / 10000000 := by
  simp only [aw, Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, zf, zl, J]; have hs := Z3
  exact ⟨by linarith, by linarith⟩
 have o : 0 < aw := XL (by norm_num) c.1
 let au : ℝ → PL := fun y => (1 - y / aw) • Vm + (y / aw) • Vo
 let av : ℝ → PL := fun y => (1 - y / aw) • qc + (y / aw) • Vo
 let aG : ℝ := (1 / 20 : ℝ) * aw; let aF : ℝ := (1 / 2 : ℝ) * aw; let am : ℝ := 1 - ZP
 have b : ∀ y ∈ Ioo aG aF, openSegment ℝ (au y) (av y) ⊆ interior V8 := by
  intro y ⟨hy1, aE⟩ z hz; have hτ0 : 0 < y / aw := Wd (by simp [aG] at hy1; linarith) o
  have hτ1 : y / aw < 1 := (WV o).mpr (by simp [aF] at aE; linarith)
  rcases Zv.mp hz with ⟨s, ⟨aB, aC⟩, rfl⟩
  rw [V8, wb.iE]
  have hc : (1 - s) • au y + s • av y = (y / aw) • Vo + ((1 - s) * (1 - y / aw)) • Vm +
   (s * (1 - y / aw)) • qc := by
   simp only [au, av, Xk, Xl]; module
  rw [hc]; have ha : 0 < y / aw := hτ0
  have ax : 0 < (1 - s) * (1 - y / aw) := Wc (by linarith) (by linarith)
  have ay : 0 < s * (1 - y / aw) := Wc aB (by linarith)
  have hU0 : y / aw + (1 - s) * (1 - y / aw) + s * (1 - y / aw) = 1 := by ring
  intro idx
  have aD : (y / aw) • Vo + ((1 - s) * (1 - y / aw)) • Vm +
   (s * (1 - y / aw)) • qc - (![Vo, Vm, qc] idx) = (y / aw) • (Vo - ![Vo, Vm, qc] idx) +
   ((1 - s) * (1 - y / aw)) • (Vm - ![Vo, Vm, qc] idx) +
   (s * (1 - y / aw)) • (qc - ![Vo, Vm, qc] idx) := by
   simp only [Xm]
   have h1 : ![Vo, Vm, qc] idx = (y / aw) • ![Vo, Vm, qc] idx +
    ((1 - s) * (1 - y / aw)) • ![Vo, Vm, qc] idx + (s * (1 - y / aw)) • ![Vo, Vm, qc] idx := by
    rw [← Xo, ← Xo, hU0, Xp]
   conv_lhs => rw [sub_eq_add_neg, h1]
   simp only [neg_add_rev, sub_eq_add_neg]; abel
  rw [aD, zC, zC, zE, zE, zE]; fin_cases idx
  · have h0 : 0 < zy (Vm - Vo) (qc - Vo) := wb 0 2 (by intro h; cases h) (by intro h; cases h)
    change 0 < (y / aw) * zy (Vm - Vo) (Vo - Vo) +
     ((1 - s) * (1 - y / aw)) * zy (Vm - Vo) (Vm - Vo) +
     (s * (1 - y / aw)) * zy (Vm - Vo) (qc - Vo)
    have cz : ∀ u, zy u 0 = 0 := fun u => by simp [zy]
    simp only [XG, zA, cz, Xz]; linarith [Wc ay h0]
  · have h0 : 0 < zy (qc - Vm) (Vo - Vm) := wb 1 0 (by intro h; cases h) (by intro h; cases h)
    change 0 < (y / aw) * zy (qc - Vm) (Vo - Vm) +
     ((1 - s) * (1 - y / aw)) * zy (qc - Vm) (Vm - Vm) +
     (s * (1 - y / aw)) * zy (qc - Vm) (qc - Vm)
    have cz : ∀ u, zy u 0 = 0 := fun u => by simp [zy]
    simp only [XG, zA, cz, Xz]; linarith [Wc ha h0]
  · have h0 : 0 < zy (Vo - qc) (Vm - qc) := wb 2 1 (by intro h; cases h) (by intro h; cases h)
    change 0 < (y / aw) * zy (Vo - qc) (Vo - qc) +
     ((1 - s) * (1 - y / aw)) * zy (Vo - qc) (Vm - qc) +
     (s * (1 - y / aw)) * zy (Vo - qc) (qc - qc)
    have cz : ∀ u, zy u 0 = 0 := fun u => by simp [zy]
    simp only [XG, zA, cz, Xz]; linarith [Wc ax h0]
 have ad : ∀ y : ℝ, px (av y) - px (au y) = (1 - y / aw) * am := fun y => by
  simp [au, av, Vm, qc, am]; ring
 have ae : ∀ y : ℝ, py (au y) = y ∧ py (av y) = y := fun y => by
  simp [au, av, Vm, qc, aw, W8 _ o.ne']
 let ah : ℝ := (1 / 2 : ℝ) * am
 have p : ∀ y : ℝ, y < aF → ∀ x ∈ Ioo (0 : ℝ) ah,
  pt (px (au aF) + x) y ∈ openSegment ℝ (au y) (av y) := by
  intro y hy x ⟨hx0, hx1⟩; have hτ : y / aw < aF / aw := (div_lt_div_iff_of_pos_right o).mpr hy
  have aA : px (au y) < px (au aF) := by
   have : px (au aF) - px (au y) = (aF / aw - y / aw) * (px Vo - px Vm) := by
    simp only [au, ze, zk]; ring
   have ar : 0 < px Vo - px Vm := by
    simp only [Vo, qc, qd, Vm, qa, Vn, ZP, ZV, ZS, ZT, Z0, ze, zk, Z]; norm_num
   linarith [Wc (Wf.mpr hτ) ar]
  have az : px (av aF) < px (av y) := by
   have : px (av y) - px (av aF) = (aF / aw - y / aw) * (px qc - px Vo) := by
    simp only [av, ze, zk]; ring
   have ar : 0 < px qc - px Vo := by
    simp only [Vo, qc, qd, qa, Vn, ZP, ZV, ZS, ZT, Z0, ze, zk, Z]; norm_num
   linarith [Wc (Wf.mpr hτ) ar]
  have aq : px (av aF) - px (au aF) = ah := by
   rw [ad]; simp only [aF, ah, mul_div_cancel_right₀ _ o.ne']; ring
  let s := (px (au aF) + x - px (au y)) / (px (av y) - px (au y))
  have hd : 0 < px (av y) - px (au y) := by linarith
  refine Zv.mpr ⟨s, ⟨Wd (by linarith) hd,
   (WV hd).mpr (by linarith)⟩, za ?_ ?_⟩
  · simp only [ze, zk, Z, s]; have := hd.ne'; field_simp; ring
  · simp [(ae y).1, (ae y).2]; ring
 have ak := VX D (Vy m) (U := interior V8) ((MQ (Mg.trans wf.2)).trans (VP m))
  (tLo := aG) (tHi := aF) (by simp only [aG, aF]; linarith)
  au av
  (fun y hy h => by
   have h1 := ad y; rw [h, XG] at h1
   have : y / aw < 1 / 2 := (div_lt_iff₀ o).mpr (by simpa [aF] using hy.2)
   have : 0 < am := by norm_num [am, ZP]
   nlinarith)
  b
  (L := 1) py zw (fun y _ z hz => by
   rcases Zv.mp hz with ⟨s, _, rfl⟩
   simp [(ae y).1, (ae y).2]; ring)
  (wMin := ah) (by norm_num [ah, am, ZP])
  (fun y1 y2 x s => pt (px (au aF) + x) ((1 - s) * y1 + s * y2))
  (fun _ _ _ => zo W2 (by fun_prop)) (fun y1 y2 _ h12 aE x hx => by
   simpa using p y1 (XL h12 aE) x hx)
  (fun _ y2 _ _ aE x hx => by simpa using p y2 aE x hx)
  (fun y1 y2 hy1 h12 aE x hx s ⟨aB, aC⟩ => by
   have aA : y1 < (1 - s) * y1 + s * y2 := by
    have : 0 < s * (y2 - y1) := Wc aB (Wf.mpr h12); linarith
   have az : (1 - s) * y1 + s * y2 < y2 := by
    have : 0 < (1 - s) * (y2 - y1) := Wc (Wf.mpr aC) (Wf.mpr h12); linarith
   exact ⟨b _ ⟨XL hy1 aA, XL az aE⟩ (p _ (XL az aE) x hx), aA, az⟩)
  (fun z => px z - px (au aF)) (LipschitzWith.of_dist_le_mul fun u v => by
   simpa [WD, sub_sub_sub_cancel_right] using zv.dist_le_mul u v)
  (fun _ _ _ _ => by simp) (B := rF) d.le (by
   rw [VA]
   have : H1 (al ∩ ((Vy m).ap '' interior V8)) = H1 (al ∩ interior aj) := by
    congr 2; exact hA.image_interior V8
   rw [this]; have : ao ≤ rF := l; have := WQ this af.le
   rwa [W6 af.ne'] at this)
  (Ma (Mc (μ := H1) M4) hS1) (by
   rintro _ ⟨z, hz, rfl⟩
   exact Mh (VP m) (hA.image_interior qM ▸ ⟨z, Mh wf.2 hz, rfl⟩))
  0 (by simp only [Nat.cast_zero, XE, XC, ah, am, ZP]; linarith)
  (by simp only [NNReal.coe_one, XC, aF, aG]; linarith [c.1])
 rcases ak with ⟨j, Tj, aa, _, r, ab, w⟩
 rcases w rfl ((1 / 20 : ℝ) * aw) ((1 / 10 : ℝ) * aw) le_rfl (by linarith)
  (by dsimp [aF]; linarith) (by simp only [NNReal.coe_one, XC]; linarith [c.1, e]) with
  ⟨an, q, _, g⟩
 have ag : (38 / 10000 : ℝ) < (volume Tj).toReal := by
  simp only [NNReal.coe_one, XC, Nat.cast_zero, XE, div_one, aF, aG] at ab; linarith [c.1, e]
 exact ⟨j, Tj, an, aa, r, ag, q, g, b an (aa q)⟩
private lemma not_flipped_branch (D : Ge qM qN) (m : ℕ) (ik : Fin m → Fin D.n) (tk : Fin m → ℝ)
 (bv : ∀ k : Fin m, D.move (ik k) = VH k.val) (bI : ∀ k : Fin m, ZQ < tk k ∧ tk k < ZP ∧
  (Vy k.val).ap '' Q7 (tk k) ⊆ interior (D.piece (ik k)))
 (im : Fin D.n) (bw : D.move im = VI m) {tm : ℝ} (aD : ZQ < tm) (aC : tm < ZP)
 (ae : (Vy m).ap '' Q7 tm ⊆ interior (D.piece im)) (an :
  let aO : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
  let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
  let cm : ℝ := (ZN ^ m)⁻¹ * (H1 (aO ∩ interior (VD m))).toReal
  let dm : ℝ := (ZN ^ m)⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal
  let Ek : Fin m → ℝ := fun k =>
   (ZN ^ k.val)⁻¹ * (H1 (aO ∩ (interior (VD k.val) \ interior (VD (k.val + 1))))).toReal +
   (ZN ^ k.val)⁻¹ * (H1 (seamB ∩ (interior (VE k.val) \ interior (VE (k.val + 1))))).toReal -
   ZN * (1 + ZP)
  cm + dm + (∑ k : Fin m, (ZN ^ m)⁻¹ * (ZN ^ k.val * Ek k)) ≤ ZZ) : False := by
 let aO : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 let qm : ℝ := ZN ^ m; have aq : 0 < qm := K14 (by norm_num [ZN]) m
 have ⟨hS1, hS2, _⟩ := dissection_seam_balance qX.1 qY.1 D; let hA := (Vy m).toHomeomorph
 let hB := (Vz m).toHomeomorph; let P : Set PL := hA.symm '' D.piece im
 have pC : IsClosed P := hA.symm.isClosed_image.mpr (D.polygonal im).1.isClosed
 rcases (D.polygonal im).2.2.2 with ⟨mP, uP, vP, az⟩
 have pF0 : frontier P = ⋃ r : Fin mP, segment ℝ ((Vy m).inv (uP r)) ((Vy m).inv (vP r)) := by
  rw [← hA.symm.image_frontier, az, MR]
  refine Set.iUnion_congr fun r => ?_
  let Ψ : zQ := ⟨-(Vy m).sc⁻¹ • (Vy m).ot.symm (Vy m).sh,
   (Vy m).sc⁻¹, inv_pos.mpr (Vy m).scale_pos, (Vy m).ot.symm⟩
  have heq : ∀ w, Ψ.ap w = (Vy m).inv w := fun w => by
   simp only [Ψ, zQ.ap, zQ.inv]
   rw [Xq, (Vy m).ot.symm.map_sub, Xm, neg_smul, sub_eq_add_neg, add_comm]
  have bs : (hA.symm : PL → PL) = Ψ.ap := funext fun w => (heq w).symm
  rw [bs, Ψ.iS, heq, heq]
 have sP : Q7 tm ⊆ interior P := by
  rw [← hA.symm.image_interior]
  intro z hz; exact ⟨(Vy m).ap z, ae ⟨z, hz, rfl⟩, (Vy m).left_inv z⟩
 have dO : Disjoint (interior P) (openSegment ℝ Vx.vB Vx.vM ∪ openSegment ℝ Vx.vM Vx.vT) := by
  rw [M3]; intro z hzP a5; rw [← hA.symm.image_interior] at hzP
  rcases hzP with ⟨w, hw, rfl⟩
  have aM : (Vy m).ap (hA.symm w) = w := (Vy m).right_inv w
  rcases a5 with bh | bg
  · have a8 : Vf (hA.symm w) ∈ segment ℝ qe qf := by
     have h1 : hA.symm w ∈ segment ℝ Vm (ZT • qa) := Zx ⟨Mk _ _,
      Zw.mpr ⟨ZP * Vn, by norm_num [ZP, Vn], by
       change _ = Vo; rw [Vp]⟩⟩
      (M9 _ _ bh)
     rcases Zw.mp h1 with ⟨s, hs, a9⟩
     rw [← a9, Xr, Xq, Xq, Xq, Vj]
     have a6 : Vf Vm = qf := by
      have : Vm = ZS • qc := by apply za <;> simp [Vm, qc, ZP, ZS]
      rw [this, Xq, Vi]; rfl
     have bn : ZT • qc = qe := by apply za <;> simp [qc, qe]
     rw [a6, bn, Mm]; exact Zw.mpr ⟨s, hs, rfl⟩
    have aA : D.move im w ∈ frontier qN := by
     rw [bw, ← aM, VK]; exact (VT m).2 ⟨_, a8, rfl⟩
    have ao : D.move im w ∈ interior qN :=
     Mh (D.coverMoved ▸ ML (fun i => D.move i '' D.piece i) im)
      ((D.move im).toHomeomorph.image_interior (D.piece im) ▸ ⟨w, hw, rfl⟩)
    exact aA.2 ao
  · have a8 : hA.symm w ∈ segment ℝ qc qd := Zx ⟨Zw.mpr ⟨Vn, by norm_num [Vn, ZP], rfl⟩,
     Ml _ _⟩ (M9 _ _ bg)
    exact ((VR m).2 ⟨_, a8, aM⟩).2 (Mh (fun z hz => D.cover ▸ M2.mpr ⟨im, hz⟩) hw)
 have av : H1 (frontier P) < ⊤ := by
  rw [pF0]; refine Ma (Mf H1 _) ?_
  simp_rw [ZA]
  exact Mw.mpr fun _ _ => eT
 have aS := harmonic_quad_calibration Vx aD aC pC _ _ pF0 sP dO (Ma (Mc M4) av)
 set nA : ℝ := (H1 (openSegment ℝ Vm Vo \ frontier P)).toReal
 set nB : ℝ := (H1 (openSegment ℝ Vo qd \ frontier P)).toReal
 set gF : ℝ := (H1 (frontier P ∩ interior V9)).toReal
 have hγfl_ge : (H1 (frontier P ∩ (interior V9 ∩ {z | tm < Q0 z}))).toReal ≤ gF :=
  Mq (Ma (Mc M4) av).ne
   (Mc fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
 have aH : nA + nB ≤ (3 / 2 : ℝ) * gF := aS.trans (WQ hγfl_ge (by norm_num))
 let aE := (Vy m).ap '' V8; let aF := (Vz m).ap '' wa; let aG := (Vz m).ap '' (Vf '' V9)
 let bf := D.move im '' D.piece im; set aQ : ℝ := qm⁻¹ * (H1 (aO ∩ interior aE)).toReal
 set dB : ℝ := qm⁻¹ * (H1 (seamB ∩ interior aF)).toReal
 set xB : ℝ := qm⁻¹ * (H1 ((seamB ∩ interior aG) \ frontier bf)).toReal
 have aa : openSegment ℝ Vm Vo ⊆ interior qM \ interior V8 := by
  intro z hz
  rcases Zv.mp hz with ⟨s, ⟨bD, bE⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [qM, qR.iE]; have hW : Vm ∈ qM := wf.1 (Vw.vM2 1); have bi : Vo ∈ qM := wf.1 (Vw.vM2 2)
    intro i
    have bH : (1 - s) • Vm + s • Vo - qF i = (1 - s) • (Vm - qF i) + s • (Vo - qF i) := by
     simp only [Xm, Xn, Xp]; abel
    rw [bH, zC, zE, zE]; fin_cases i
    · have hp : 0 < zy (qc - qb) (Vo - qb) := by
       simp only [zy, qc, qb, Vo, qd, qa, zg, zh, ze, zf, zk, zl, Z, J]
       linarith [Wc (by norm_num [Vn, ZP, ZV, ZS, ZT] :
        (0 : ℝ) < Vn * ZV) Z4]
      exact add_pos_of_nonneg_of_pos (W9 (by linarith) (hW 0)) (Wc bD hp)
    · have hp : 0 < zy (qd - qc) (Vm - qc) := by
       have : Vm = qv ZP 0 := by apply za <;> simp [Vm, qv]
       rw [qB, qA, this, qx, qx, qw]; exact Wc (by norm_num [ZP, ZV, ZS, ZT]) Z4
      exact add_pos_of_pos_of_nonneg (Wc (by linarith) hp) (W9 bD.le (bi 1))
    · have hp : 0 < zy (qb - qd) (Vm - qd) := by
       have : Vm = qv ZP 0 := by apply za <;> simp [Vm, qv]
       rw [qz, qB, this, qx, qx, qw]; exact Wc (by norm_num [ZP, ZV, ZS, ZT]) Z4
      exact add_pos_of_pos_of_nonneg (Wc (by linarith) hp) (W9 bD.le (bi 2))
  · rw [V8, wb.iE]; intro hA1; have h0 := hA1 0
    change 0 < zy (Vm - Vo) ((1 - s) • Vm + s • Vo - Vo) at h0
    have : (1 - s) • Vm + s • Vo - Vo = (1 - s) • (Vm - Vo) := by simp only [Xm, Xn, Xp]; abel
    rw [this, zE, zA, Xz] at h0; exact K30 0 h0
 have ax : Vq - nA + gF + aQ ≤ qm⁻¹ * (H1 (aO ∩ interior (VD m))).toReal := by
  let S1 := (Vy m).ap '' (openSegment ℝ Vm Vo ∩ frontier P)
  let S2 := (Vy m).ap '' (frontier P ∩ interior V9); let S3 := aO ∩ interior aE
  have a0 : (Vy m).ap '' frontier P = frontier (D.piece im) := by
   have bj : hA '' P = D.piece im := by
    ext w; exact ⟨by
     rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
     simpa [hA, zQ.toHomeomorph, (Vy m).right_inv] using hv,
     fun hw => ⟨hA.symm w, ⟨w, hw, rfl⟩, (Vy m).right_inv w⟩⟩
   exact (hA.image_frontier P).trans (XR frontier bj)
  have aU : Disjoint S1 S2 := Set.disjoint_image_of_injective hA.injective
   (M3.mpr fun z hz1 hz2 => by
    have bO : z ∈ frontier V9 := Vw.fE ▸ M2.mpr ⟨1, M9 _ _ hz1.1⟩
    exact bO.2 hz2.2)
  have aV : Disjoint S1 S3 := M3.mpr fun _ h1 ⟨_, bP⟩ => by
   rcases h1 with ⟨z, hz, bN⟩; rw [← bN] at bP
   rw [show interior aE = hA '' interior V8 from (hA.image_interior V8).symm] at bP
   rcases bP with ⟨z', bM, heq⟩
   exact (aa hz.1).2 (hA.injective heq ▸ bM)
  have aW : Disjoint S2 S3 := M3.mpr fun _ h1 ⟨_, bP⟩ => by
   rcases h1 with ⟨z, hz, bN⟩; rw [← bN] at bP
   rw [show interior aE = hA '' interior V8 from (hA.image_interior V8).symm] at bP
   rcases bP with ⟨z', bM, heq⟩
   exact M3.mp wd hz.2 (hA.injective heq ▸ bM)
  have hS0 : S1 ∪ S2 ∪ S3 ⊆ aO ∩ interior (VD m) := by
   rintro w ((⟨z, ⟨h1, hf⟩, rfl⟩ | ⟨z, ⟨hf, h2⟩, rfl⟩) | ⟨hSeam, h3⟩)
   · have bA : (Vy m).ap z ∈ interior (VD m) := hA.image_interior qM ▸ ⟨z, (aa h1).1, rfl⟩
     exact ⟨⟨M2.mpr ⟨im, a0 ▸ ⟨z, hf, rfl⟩⟩, fun h => h.2 (Mh (VP m) bA)⟩, bA⟩
   · have bA : (Vy m).ap z ∈ interior (VD m) := hA.image_interior qM ▸ ⟨z, Mh wf.1 h2, rfl⟩
     exact ⟨⟨M2.mpr ⟨im, a0 ▸ ⟨z, hf, rfl⟩⟩, fun h => h.2 (Mh (VP m) bA)⟩, bA⟩
   · exact ⟨hSeam, Mh (MQ wf.2) h3⟩
  have bx : MeasurableSet S1 := (hA.measurableEmbedding.measurableSet_image).mpr
   ((ZE _ _).inter fM)
  have bz : MeasurableSet S2 := (hA.measurableEmbedding.measurableSet_image).mpr
   (fM.inter Wg.measurableSet)
  have hle := Mc (μ := H1) hS0; rw [mD (aV.union_left aW) (bx.union bz), mD aU bx] at hle
  have aZ : H1 (aO ∩ interior (VD m)) < ⊤ := Ma (Mc M4) hS1; have bJ := Mq aZ.ne hle
  have bk : (H1 S1).toReal = qm * (Vq - nA) := by
   rw [z2, VA, Mo, Mp aq.le]; congr 1
   have aR := Me (μ := H1) (openSegment ℝ Vm Vo) (Wh (s := P)).measurableSet; rw [ZD, Vt] at aR
   have ba := XR toReal aR
   rw [Mn (Ma (Mc M5) av).ne (Ma (Mc M8) (by rw [ZD]; exact eT)).ne,
    Mp (by norm_num [Vq, ZN, ZO])] at ba
   linarith
  have bl : (H1 S2).toReal = qm * gF := by rw [z2, VA, Mo, Mp aq.le]
  have aX : H1 S1 + H1 S2 < ⊤ := Mt.mpr ⟨Ma (Mc (M6.trans (M6.trans hS0))) aZ,
   Ma (Mc (M7.trans (M6.trans hS0))) aZ⟩
  rw [Mn aX.ne (Ma (Mc (M7.trans hS0)) aZ).ne, Mn (XN (by exact Ma le_self_add aX) le_rfl).ne
   (Ma le_add_self aX).ne, bk, bl] at bJ
  have bo : (H1 S3).toReal = qm * aQ := by simp [aQ, S3, W6 aq.ne']
  rw [bo] at bJ; have := WQ bJ (WN.mpr aq.le)
  have a4 : qm * (Vq - nA) + qm * gF + qm * aQ = qm * (Vq - nA + gF + aQ) := by ring
  rw [a4, W7 aq.ne'] at this; exact this
 have aj : hB.symm '' bf = Vf '' P := by
  ext z; simp only [bf, P, mem_image, bw]; constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨(Vy m).inv w, ⟨w, hw, rfl⟩, ?_⟩
    change Vf ((Vy m).inv w) = (Vz m).inv (VI m w)
    conv_rhs => rw [← (Vy m).right_inv w, VK, (Vz m).left_inv]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨VI m w, ⟨w, hw, rfl⟩, ?_⟩
    change (Vz m).inv (VI m w) = Vf ((Vy m).inv w)
    conv_lhs => rw [← (Vy m).right_inv w, VK, (Vz m).left_inv]
 have am : (H1 (seamB ∩ interior aG)).toReal = qm * (gF + xB) := by
  have aR := Me (μ := H1) (seamB ∩ interior aG) (Wh (s := bf)).measurableSet
  have aB : seamB ∩ interior aG ∩ frontier bf =
   (Vz m).ap '' (Vf.toIsometryEquiv '' (frontier P ∩ interior V9)) := by
   have a1 : frontier bf = (Vz m).ap '' (Vf '' frontier P) := by
    have : frontier (hB.symm '' bf) = frontier (Vf.toHomeomorph '' P) := XR frontier aj
    rw [← hB.symm.image_frontier, ← Vf.toHomeomorph.image_frontier] at this; ext w; constructor
    · intro hw; have : hB.symm w ∈ Vf.toHomeomorph '' frontier P := this ▸ ⟨w, hw, rfl⟩
      rcases this with ⟨z, hz, hzeq⟩
      exact ⟨Vf z, ⟨z, hz, rfl⟩, by
       have : (Vz m).ap (hB.symm w) = w := (Vz m).right_inv w
       rw [← this, ← hzeq]; rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have : hB.symm ((Vz m).ap (Vf z)) ∈ hB.symm '' frontier bf := by
       rw [this]; exact ⟨z, hz, ((Vz m).left_inv _).symm⟩
      rcases this with ⟨w, hw, bc⟩
      have : w = (Vz m).ap (Vf z) := hB.symm.injective bc; rwa [← this]
   have aJ : interior aG = (Vz m).ap '' (Vf '' interior V9) := by
    change interior (hB '' (Vf.toHomeomorph '' V9)) = _
    rw [← hB.image_interior, ← Vf.toHomeomorph.image_interior]; rfl
   change _ = (Vz m).ap '' (Vf '' (frontier P ∩ interior V9))
   rw [image_inter Vf.injective,
    image_inter (Function.LeftInverse.injective (Vz m).left_inv), ← a1, ← aJ]
   ext w
   refine ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨⟨M2.mpr ⟨im, h1⟩, ?_⟩, h2⟩, h1⟩⟩
   intro br; have aL : interior aG ⊆ interior qN := Mh ((MQ (wg.1 ▸ M6)).trans (VQ m))
   exact br.2 (aL h2)
  rw [aB, z2, VB, MV] at aR; have bu : H1 (seamB ∩ interior aG) < ⊤ := Ma (Mc M4) hS2
  have bJ := (XR toReal aR).symm
  rw [Mn (Mu eT (Ma (Mc M4) av)).ne (Ma (Mc M8) bu).ne, Mo, Mp aq.le] at bJ
  rw [bJ]; simp [gF, xB, qm, mul_add, W6 aq.ne']
 have ay : Vr - nB + gF + xB + dB ≤ qm⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal := by
  let T1 := (Vz m).ap '' (Vf.toIsometryEquiv '' (openSegment ℝ Vo qd ∩ frontier P))
  let T2 := seamB ∩ interior aG; let T3 := seamB ∩ interior aF
  have ab : ∀ z ∈ openSegment ℝ Vo qd, Vf z ∈ interior qN ∧ Vf z ∉ interior wa ∧
   Vf z ∉ interior (Vf '' V9) := by
   intro z hz
   have hr : ∀ x y : ℝ, Vf (qv x y) = qv y x := fun x y => by
    have : qv x y = x • qc + y • qa := by apply za <;> simp [qv, qc, qa]
    rw [this, Xr, Xq, Xq, Vi, Vj]; exact za (by simp [qv, qc, qa]; ring) (by simp [qv, qc, qa])
   rcases Zv.mp hz with ⟨s, ⟨bD, bE⟩, rfl⟩
   have bG : Vf ((1 - s) • Vo + s • qd) =
    qv (((1 - s) * Vn + s) * ZV) ((1 - s) * (1 - Vn)) := by
    rw [Xr, Xq, Xq, show Vo = qv (1 - Vn) (Vn * ZV) by
     apply za <;> simp [Vo, qc, qd, qa, qv] <;> ring,
     qB, hr, hr]
    apply za <;> simp [qv] <;> ring
   refine ⟨?_, ?_, ?_⟩
   · rw [bG, qN, qT.iE]; intro i; fin_cases i
     · change 0 < zy (qe - qb) (_ - qb); rw [qC, qz, qx, qx, qw]; refine Wc ?_ Z4
       simp only [Vn, ZP, ZT] at bD bE ⊢; nlinarith
     · change 0 < zy (qf - qe) (_ - qe); rw [qD, qC, qx, qx, qw]; refine Wc ?_ Z4
       simp only [Vn, ZP, ZV, ZS, ZT] at bD bE ⊢; norm_num; nlinarith
     · change 0 < zy (qb - qf) (_ - qf); rw [qz, qD, qx, qx, qw]; refine Wc ?_ Z4
       simp only [Vn, ZP, ZV, ZS, ZT] at bD bE ⊢; norm_num; nlinarith
   · rw [wa, wc.iE]; intro hA1; have h0 := hA1 0; rw [Xr, Xq, Xq] at h0
     change 0 < zy (Vf qd - Vf Vo) ((1 - s) • Vf Vo + s • Vf qd - Vf Vo) at h0
     have : (1 - s) • Vf Vo + s • Vf qd - Vf Vo = s • (Vf qd - Vf Vo) := by rw [Xn, Xp, Xm]; abel
     rw [this, zE, zA, Xz] at h0; exact K30 0 h0
   · change Vf _ ∉ interior (Vf.toHomeomorph '' V9); rw [← Vf.toHomeomorph.image_interior]
     rintro ⟨w, hw, bc⟩
     have bO : (1 - s) • Vo + s • qd ∈ frontier V9 := by
      have bt : frontier V9 = _ := Vw.fE; rw [bt]
      exact M2.mpr ⟨2, M9 _ _ (Zv.mpr ⟨s, ⟨bD, bE⟩, rfl⟩)⟩
     exact bO.2 (Vf.injective bc ▸ hw)
  have aU : Disjoint T1 T2 := M3.mpr fun _ h1 ⟨_, bP⟩ => by
   rcases h1 with ⟨_, ⟨z, hz, rfl⟩, bN⟩; rw [← bN] at bP
   change _ ∈ interior (hB '' (Vf '' V9)) at bP; rw [← hB.image_interior] at bP
   rcases bP with ⟨w, hw, bc⟩
   exact (ab z hz.1).2.2 (hB.injective bc ▸ hw)
  have aV : Disjoint T1 T3 := M3.mpr fun _ h1 ⟨_, bP⟩ => by
   rcases h1 with ⟨_, ⟨z, hz, rfl⟩, bN⟩; rw [← bN] at bP
   change _ ∈ interior (hB '' wa) at bP; rw [← hB.image_interior] at bP
   rcases bP with ⟨w, hw, bc⟩
   exact (ab z hz.1).2.1 (hB.injective bc ▸ hw)
  have aW : Disjoint T2 T3 := M3.mpr fun _ ⟨_, h2⟩ ⟨_, h3⟩ => by
   change _ ∈ interior (hB '' _) at h2 h3; rw [← hB.image_interior] at h2 h3
   rcases h2 with ⟨w2, bK, he2⟩; rcases h3 with ⟨w3, bL, bq⟩
   exact M3.mp wg.2 bK (hB.injective (he2.trans bq.symm) ▸ bL)
  have hS0 : T1 ∪ T2 ∪ T3 ⊆ seamB ∩ interior (VE m) := by
   rintro w ((⟨_, ⟨z, ⟨hz1, hzfP⟩, rfl⟩, rfl⟩ | ⟨hSeam, h2⟩) | ⟨hSeam, h3⟩)
   · have bA : (Vz m).ap (Vf z) ∈ interior (VE m) :=
      hB.image_interior qN ▸ ⟨Vf z, (ab z hz1).1, rfl⟩
     have bd : (Vz m).ap (Vf z) ∈ frontier bf := by
      have : Vf z ∈ hB.symm '' frontier bf := by
       rw [hB.symm.image_frontier, show hB.symm '' bf = Vf '' P from aj]
       change Vf z ∈ frontier (Vf.toHomeomorph '' P); rw [← Vf.toHomeomorph.image_frontier]
       exact ⟨z, hzfP, rfl⟩
      rcases this with ⟨u, hu, bb⟩
      have : (Vz m).ap (Vf z) = u := by rw [← bb]; exact (Vz m).right_inv u
      rwa [this]
     exact ⟨⟨M2.mpr ⟨im, bd⟩, fun hf => hf.2 (Mh (VQ m) bA)⟩, bA⟩
   · exact ⟨hSeam, Mh (MQ (wg.1 ▸ M6)) h2⟩
   · exact ⟨hSeam, Mh (MQ (wg.1 ▸ M7)) h3⟩
  have bx : MeasurableSet T1 := (hB.measurableEmbedding.measurableSet_image).mpr
   (Vf.toHomeomorph.measurableEmbedding.measurableSet_image.mpr ((ZE _ _).inter fM))
  have bz : MeasurableSet T2 := ((MeasurableSet.iUnion fun _ => fM).diff
   fM).inter Wg.measurableSet
  have hle := Mc (μ := H1) hS0; rw [mD (aV.union_left aW) (bx.union bz), mD aU bx] at hle
  have aZ : H1 (seamB ∩ interior (VE m)) < ⊤ := Ma (Mc M4) hS2; have bJ := Mq aZ.ne hle
  have bm : (H1 T1).toReal = qm * (Vr - nB) := by
   rw [z2, VB, MV, Mo, Mp aq.le]; congr 1
   have aR := Me (μ := H1) (openSegment ℝ Vo qd) (Wh (s := P)).measurableSet; rw [ZD, Vv] at aR
   have ba := XR toReal aR
   rw [Mn (Ma (Mc M5) av).ne (Ma (Mc M8) (by rw [ZD]; exact eT)).ne,
    Mp (by norm_num [Vr, Vq, ZP, ZN, ZO])] at ba
   linarith
  have aX : H1 T1 + H1 T2 < ⊤ := Mt.mpr ⟨Ma (Mc (M6.trans (M6.trans hS0))) aZ,
   Ma (Mc (M7.trans (M6.trans hS0))) aZ⟩
  rw [Mn aX.ne (Ma (Mc (M7.trans hS0)) aZ).ne, Mn (Ma le_self_add aX).ne
   (Ma le_add_self aX).ne, bm, am] at bJ
  have bp : (H1 T3).toReal = qm * dB := by simp [dB, T3, W6 aq.ne']
  rw [bp] at bJ; have := WQ bJ (WN.mpr aq.le)
  have a4 : qm * (Vr - nB) + qm * (gF + xB) + qm * dB = qm * (Vr - nB + gF + xB + dB) := by ring
  rw [a4, W7 aq.ne'] at this; exact this
 let rF : ℝ := ZZ - (Vq + Vr)
 have g : rF < 1 / 4000 := by simp only [rF, ZZ, Vq, Vr, ZP, ZN, ZO]; norm_num
 have e : 0 < rF := by simp only [rF, ZZ, Vq, Vr, ZP, ZN, ZO]; norm_num
 let be : ℝ := (1 / 2 : ℝ) * gF + xB
 let Ek : Fin m → ℝ := fun k =>
  (ZN ^ k.val)⁻¹ * (H1 (aO ∩ (interior (VD k.val) \ interior (VD (k.val + 1))))).toReal +
  (ZN ^ k.val)⁻¹ * (H1 (seamB ∩ (interior (VE k.val) \ interior (VE (k.val + 1))))).toReal -
  ZN * (1 + ZP)
 have ah := fun k : Fin m =>
  level_excess_bounds D k.val (ik k) (bv k) (bI k).1 (bI k).2.1 (bI k).2.2
 have d : 0 ≤ ∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k) := MG fun k _ => W9 (WN.mpr aq.le)
  (W9 (WO (by norm_num [ZN]) _) (ah k).1)
 have ar : aQ + dB + be + (∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k)) ≤ rF := by
  simp only [rF, be]; linarith [an, ax, ay, aH]
 have p : 0 ≤ aQ := W9 (WN.mpr aq.le) Ms; have q : 0 ≤ dB := W9 (WN.mpr aq.le) Ms
 have g0 : 0 ≤ gF := Ms; have hξBfl_nn : 0 ≤ xB := W9 (WN.mpr aq.le) Ms
 have ag : 0 ≤ be := by simp only [be]; positivity
 rcases wq D m hS1 (by linarith) with
  ⟨j, Tj, aP, al, ak, aw, af, o, c⟩
 have ad : j ≠ im := by
  intro heq; subst heq
  have aK : (openSegment ℝ ((1 - aP / py Vo) • Vm + (aP / py Vo) • Vo)
   ((1 - aP / py Vo) • qc + (aP / py Vo) • Vo)).Nonempty :=
   ⟨_, Zv.mpr ⟨1 / 2, by norm_num, rfl⟩⟩
  rcases aK with ⟨z0, hz0⟩
  have au : z0 ∈ interior V8 := c hz0
  have aN : z0 ∈ interior P := by
   rw [← hA.symm.image_interior]
   exact ⟨(Vy m).ap z0, ak aP af ⟨z0, hz0, rfl⟩, (Vy m).left_inv z0⟩
  have a3 : 0 ≤ zy (qf - qe) (Vf z0 - qe) := by
   have : z0 ∈ P := Mg aN
   rcases this with ⟨w, hw, rfl⟩
   have bB : VI m w ∈ qN := by exact D.coverMoved.subset <| M2.mpr ⟨j, bw ▸ MK _ hw⟩
   have aY : VI m w = (Vz m).ap (Vf (hA.symm w)) := by
    conv_lhs => rw [← (Vy m).right_inv w, VK]
    rfl
   rw [aY] at bB; exact wi m bB
  have a2 := a3; have h0 : 0 < zy (Vm - Vo) (z0 - Vo) := (wb.iE ▸ au) 0
  have aI : ∀ a b : PL, zy (Vf a) (Vf b) = -zy a b := fun a b => by
   simpa [Vf] using zJ Z0 Z1 (-1) Z2 (by norm_num) a b
  have a7 : qe = Vf (ZT • qa) := by rw [Xq, Vj]; apply za <;> simp [qe, qc]
  have a6 : qf = Vf Vm := by
   have : Vm = ZS • qc := by apply za <;> simp [Vm, qc, ZP, ZS]
   rw [this, Xq, Vi]; rfl
  rw [a7, a6, ← map_sub, ← map_sub, aI] at a2
  have aT : Vm - Vo = (ZP * Vn) • (Vm - ZT • qa) := by rw [Vp]; simp [Xn, Xm]; abel
  have bF : zy (Vm - ZT • qa) (z0 - ZT • qa) = zy (Vm - ZT • qa) (z0 - Vo) := by
   rw [Vp]; simp only [zy, zg, zh, ze, zf, zk, zl]; ring
  rw [aT, zF, ← bF] at h0
  have bC : 0 < ZP * Vn := by norm_num [ZP, Vn]
  nlinarith
 have l : (∑ k : Fin m, (H1 (seamB ∩ interior (VG k.val))).toReal) ≤
  qm * (2 * ∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k)) := by
  calc (∑ k : Fin m, (H1 (seamB ∩ interior (VG k.val))).toReal)
      ≤ ∑ k : Fin m, 2 * (ZN ^ k.val * Ek k) := ME fun k _ => (ah k).2.1
    _ = qm * (2 * ∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k)) := by
        rw [MH, MH]
        exact MF rfl fun k _ => by rw [← Xt qm, Xu qm 2, Xt 2 qm, W6 aq.ne']
 exact wp D m hS1 hS2 im j ad Tj al ak aw aP af o gF xB dB g0 hξBfl_nn q nA
  (by linarith [show 0 ≤ nB from Ms]) rfl am rfl
  aQ p rfl (∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k)) d l ar
private lemma wr {ι : Type*} [Fintype ι]
 {X A C : Set PL} {B : ι → Set PL} (hS0 : X ⊆ (A ∪ ⋃ i, B i) ∪ C)
 (hA : H1 A < ⊤) (hB : ∀ i, H1 (B i) < ⊤) (hC : H1 C < ⊤) :
 H1 X < ⊤ ∧ (H1 X).toReal ≤ (H1 A).toReal + (∑ i, (H1 (B i)).toReal) + (H1 C).toReal := by
 have c : (∑ i, H1 (B i)) < ⊤ := Mw.mpr fun i _ => hB i
 have h1 : H1 X ≤ H1 ((A ∪ ⋃ i, B i) ∪ C) := Mc hS0
 have h2 : H1 ((A ∪ ⋃ i, B i) ∪ C) ≤ H1 (A ∪ ⋃ i, B i) + H1 C := Md _ _
 have h3 : H1 (A ∪ ⋃ i, B i) ≤ H1 A + H1 (⋃ i, B i) := Md _ _
 have h4 : H1 (⋃ i, B i) ≤ ∑ i, H1 (B i) := Mf H1 B
 have hle : H1 X ≤ H1 A + (∑ i, H1 (B i)) + H1 C :=
  h1.trans (h2.trans (add_le_add (h3.trans (add_le_add le_rfl h4)) le_rfl))
 have b : H1 A + (∑ i, H1 (B i)) + H1 C < ⊤ := Mt.mpr ⟨Mt.mpr ⟨hA, c⟩, hC⟩
 refine ⟨Ma hle b, ?_⟩
 have d := Mq b.ne hle
 rwa [Mn (Mt.mpr ⟨hA, c⟩).ne hC.ne, Mn hA.ne c.ne, toReal_sum fun i _ => (hB i).ne] at d
private lemma ws (D : Ge qM qN) (m : ℕ)
 (hS2 : H1 ((⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN) < ⊤)
 (ik : Fin m → Fin D.n) (tk : Fin m → ℝ) (bk : ∀ k : Fin m, D.move (ik k) = VH k.val)
 (bE : ∀ k : Fin m, ZQ < tk k ∧ tk k < ZP ∧
  (Vy k.val).ap '' Q7 (tk k) ⊆ interior (D.piece (ik k)))
 (a1 :
  let aZ : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
  let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
  let Ek : Fin m → ℝ := fun k =>
   (ZN ^ k.val)⁻¹ * (H1 (aZ ∩ (interior (VD k.val) \ interior (VD (k.val + 1))))).toReal +
   (ZN ^ k.val)⁻¹ * (H1 (seamB ∩ (interior (VE k.val) \ interior (VE (k.val + 1))))).toReal -
   ZN * (1 + ZP)
  (ZN ^ m)⁻¹ * (H1 (aZ ∩ interior (VD m))).toReal +
   (ZN ^ m)⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal +
   (∑ k : Fin m, (ZN ^ m)⁻¹ * (ZN ^ k.val * Ek k)) ≤ ZZ)
 (im : Fin D.n) (aE : ∀ k : Fin m, im ≠ ik k) (Tm : Set ℝ) (af : Tm ⊆ Ioo ZQ ZP)
 (ae : ∀ t ∈ Tm, (Vy m).ap '' Q7 t ⊆ interior (D.piece im))
 (av : (13 / 100 : ℝ) < (volume Tm).toReal) (tm : ℝ) (aX : tm ∈ Tm) :
 D.move im = VH m := by
 let aZ : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 let qm : ℝ := ZN ^ m; have ao : 0 < qm := K14 (by norm_num [ZN]) m
 let Ek : Fin m → ℝ := fun k =>
  (ZN ^ k.val)⁻¹ * (H1 (aZ ∩ (interior (VD k.val) \ interior (VD (k.val + 1))))).toReal +
  (ZN ^ k.val)⁻¹ * (H1 (seamB ∩ (interior (VE k.val) \ interior (VE (k.val + 1))))).toReal -
  ZN * (1 + ZP)
 have ad := fun k : Fin m =>
  level_excess_bounds D k.val (ik k) (bk k) (bE k).1 (bE k).2.1 (bE k).2.2
 set cm : ℝ := qm⁻¹ * (H1 (aZ ∩ interior (VD m))).toReal
 set dm : ℝ := qm⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal
 have ax : 0 ≤ cm := W9 (WN.mpr ao.le) Ms; have aG : tm ∈ Ioo ZQ ZP := af aX
 let ab : Set PL := if hm : 0 < m then
  (Vy (m - 1)).ap '' openSegment ℝ qh qf \ frontier (D.piece (ik ⟨m - 1, by omega⟩))
  else ∅
 let aJ : Set PL := (seamB ∩ interior (VE m)) ∪ (⋃ k : Fin m, seamB ∩ interior (VG k.val)) ∪
  (D.move im '' ab)
 have q : H1 (D.move im '' ab) < ⊤ := by
  rw [MV]
  by_cases hm : 0 < m
  · simp only [ab, dif_pos hm]; refine Ma (Mc M8) ?_
    rw [z2, ZD]; exact Mu eT eT
  · simp [ab, hm]
 have ⟨hbadBm_fin, hbadBm_sum⟩ := wr (X := aJ) (A := seamB ∩ interior (VE m))
  (B := fun k : Fin m => seamB ∩ interior (VG k.val)) (C := D.move im '' ab)
  Set.Subset.rfl
  (Ma (Mc (μ := H1) M4) hS2) (fun _ => Ma (Mc (μ := H1) M4) hS2) q
 have o : (H1 aJ).toReal ≤ qm * (5 * ZZ) := by
  rw [MV] at hbadBm_sum
  have hd1 : (H1 (seamB ∩ interior (VE m))).toReal = qm * dm := by simp [dm, W6 ao.ne']
  have aN : (∑ k : Fin m, (H1 (seamB ∩ interior (VG k.val))).toReal) +
   (H1 ab).toReal ≤ 5 * ∑ k : Fin m, ZN ^ k.val * Ek k := by
   by_cases hm : 0 < m
   · let kl : Fin m := ⟨m - 1, by omega⟩; simp only [ab, dif_pos hm]
     rw [← Finset.add_sum_erase _ _ (My kl),
      ← Finset.add_sum_erase _ (fun k : Fin m => ZN ^ k.val * Ek k) (My kl),
      mul_add]
     have bl := (ad kl).2.2.1
     have aV : (∑ k ∈ univ.erase kl, (H1 (seamB ∩ interior (VG k.val))).toReal) ≤
      5 * ∑ k ∈ univ.erase kl, ZN ^ k.val * Ek k := by
      rw [MH]
      refine ME fun k _ => ?_
      have bt : 0 ≤ ZN ^ k.val * Ek k := W9 (WO (by norm_num [ZN]) _) (ad k).1
      linarith [(ad k).2.1]
     linarith
   · have bo : m = 0 := by omega
     subst bo; simp [ab]
  have aU : ∑ k : Fin m, ZN ^ k.val * Ek k = qm * ∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k) := by
   rw [MH]
   exact MF rfl fun k _ => (W6 ao.ne' _).symm
  rw [aU] at aN; have aA : 0 ≤ dm := W9 (WN.mpr ao.le) Ms
  have aK : cm + dm + ∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k) ≤ ZZ := a1
  nlinarith [hbadBm_sum, hd1, aN, aK, ax, aA, ao]
 let aI : Set ℝ := (fun t => qm * t) '' Tm
 have d : (volume aI).toReal = qm * (volume Tm).toReal := by
  rw [show aI = (fun t => qm * t) '' Tm from rfl, wh, XH ao]
 have c : volume aI < ⊤ := by
  refine Ma (Mc (t := Icc 0 qm) ?_) (by rw [volume_Icc]; exact eT)
  rintro _ ⟨t, ht, rfl⟩; have hb := af ht
  exact ⟨W9 ao.le (XL (by norm_num [ZQ]) hb.1).le,
   mul_le_of_le_one_right ao.le (XL hb.2 (by norm_num [ZP])).le⟩
 have b : (H1 aJ).toReal < (volume aI).toReal := by
  rw [d]
  have : 5 * ZZ < 13 / 100 := by norm_num [ZZ]
  nlinarith
 let bK := (Vy m).ap qb; let ba := (Vy m).ot qc; let bb := (Vy m).ot qa
 have aB : ‖ba‖ = 1 := by rw [W0, zq]; simp [qc]
 have aC : ‖bb‖ = 1 := by rw [W0, zq]; simp [qa, Z2]
 have ag : ∀ s ∈ aI, D.move im (bK + s • ba) ∈
  aJ ∪ ⋃ α : Fin (m + 3), segment ℝ (V2 α.val) (V3 α.val) := by
  rintro _ ⟨t, bC, rfl⟩
  have bx : bK + (qm * t) • ba = (Vy m).ap (t • qc) := by
   simp [bK, ba, zQ.ap, VA, qm, qb, show pt 0 0 = (0 : PL) by apply za <;> simp, Xl]
  rw [bx]; have bD := af bC; have bF : 0 < t := XL (by norm_num [ZQ]) bD.1
  have hne : t • qc ≠ t • qa := fun h => by
   have := XR py h; simp only [qc, qa, zl, J, Xz] at this; linarith [Wc bF Z4]
  have aw : (Vy m).ap (t • qc) ∈ D.piece im := (D.polygonal im).1.isClosed.closure_eq ▸
   Mj ((ae t bC).trans Mg)
    ((Vy m).toHomeomorph.image_closure _ ▸ ⟨t • qc, (Zy hne).symm ▸ Mk _ _, rfl⟩)
  by_cases hm : 0 < m
  · have aW : (Vy m).ap (t • qc) = (Vy (m - 1)).ap (q9.ap (t • qc)) := by
     conv_lhs => rw [show m = (m - 1) + 1 by omega]
     exact zQ.zX q9 (m - 1) _
    have an : q9.ap (t • qc) ∈ openSegment ℝ qh qf := by
     have : t • qc = (1 - t) • qb + t • qc := by apply za <;> simp [qb, qc]
     rw [this, q9.zS (1 - t) t (XS 1 t), Qd, Qe]
     exact Zv.mpr ⟨t, ⟨bF, XL bD.2 (by norm_num [ZP])⟩, rfl⟩
    let kl : Fin m := ⟨m - 1, by omega⟩
    by_cases bi : (Vy m).ap (t • qc) ∈ frontier (D.piece (ik kl))
    · have a2 : (Vy m).ap (t • qc) ∈ frontier (D.piece im) := ⟨Mi aw, fun bp => by
       rcases Ws.mp
        (show (Vy m).ap (t • qc) ∈ closure (interior (D.piece (ik kl))) by
         rw [(D.polygonal (ik kl)).2.2.1]
         exact (D.polygonal (ik kl)).1.isClosed.closure_eq ▸ bi.1) _
        (Wt (Wr.mp Wg _ bp)).1 with
        ⟨u, bH, bG⟩
       rw [XP] at bG
       exact M3.mp (D.disjointPieces (aE kl)) ((Wt (Wr.mp Wg _ bp)).2 bG) bH⟩
      have bj : D.move im ((Vy m).ap (t • qc)) ∈ frontier (D.move im '' D.piece im) := by
       change _ ∈ frontier ((D.move im).toHomeomorph '' _)
       rw [← (D.move im).toHomeomorph.image_frontier]; exact ⟨_, a2, rfl⟩
      rcases V5 D m bj with hL | hR
      · exact Or.inl (Or.inl hL)
      · exact Or.inr hR
    · exact Or.inl (Or.inr ⟨_, by
       simp only [ab, dif_pos hm]
       exact ⟨aW ▸ MK _ an, bi⟩, rfl⟩)
  · have bo : m = 0 := by omega
    subst bo
    have bh : (Vy 0).ap (t • qc) ∈ frontier qM := by
     simp only [Vy, zQ.zW]; rw [qM, qR.fE]; refine M2.mpr ⟨0, ?_⟩
     exact Zw.mpr ⟨t, ⟨bF.le, (XL bD.2 (by norm_num [ZP])).le⟩, by
      apply za <;> simp [qF, z5, qb, qc]⟩
    have a2 : (Vy 0).ap (t • qc) ∈ frontier (D.piece im) := ⟨Mi aw, fun bp =>
     bh.2 (Mh ((ML D.piece im).trans D.cover.subset) bp)⟩
    have bj : D.move im ((Vy 0).ap (t • qc)) ∈ frontier (D.move im '' D.piece im) := by
     change _ ∈ frontier ((D.move im).toHomeomorph '' _)
     rw [← (D.move im).toHomeomorph.image_frontier]; exact ⟨_, a2, rfl⟩
    rcases V5 D 0 bj with hL | hR
    · exact Or.inl (Or.inl hL)
    · exact Or.inr hR
 have ah : ∀ s ∈ aI, D.move im (bK + s • bb) ∈
  aJ ∪ ⋃ α : Fin (m + 3), segment ℝ (V2 α.val) (V3 α.val) := by
  rintro _ ⟨t, bC, rfl⟩
  have bx : bK + (qm * t) • bb = (Vy m).ap (t • qa) := by
   simp [bK, bb, zQ.ap, VA, qm, qb, show pt 0 0 = (0 : PL) by apply za <;> simp, Xl]
  rw [bx]; have bD := af bC; have bF : 0 < t := XL (by norm_num [ZQ]) bD.1
  have hne : t • qc ≠ t • qa := fun h => by
   have := XR py h; simp only [qc, qa, zl, J, Xz] at this; linarith [Wc bF Z4]
  have aw : (Vy m).ap (t • qa) ∈ D.piece im := (D.polygonal im).1.isClosed.closure_eq ▸
   Mj ((ae t bC).trans Mg)
    ((Vy m).toHomeomorph.image_closure _ ▸ ⟨t • qa, (Zy hne).symm ▸ Ml _ _, rfl⟩)
  have bh : (Vy m).ap (t • qa) ∈ frontier qM := (VR m).1 ⟨t • qa, Zw.mpr
   ⟨t / ZV, ⟨Wa bF.le (by norm_num [ZV, ZS, ZT]),
    (WW (by norm_num [ZV, ZS, ZT])).mpr (XL bD.2 (by norm_num [ZP, ZV, ZS, ZT])).le⟩, by
    apply za <;> simp [qb, qd, Xl, W8 _ (by norm_num [ZV, ZS, ZT] : ZV ≠ 0)]⟩, rfl⟩
  have a2 : (Vy m).ap (t • qa) ∈ frontier (D.piece im) := ⟨Mi aw, fun bp =>
   bh.2 (Mh ((ML D.piece im).trans D.cover.subset) bp)⟩
  have bj : D.move im ((Vy m).ap (t • qa)) ∈ frontier (D.move im '' D.piece im) := by
   change _ ∈ frontier ((D.move im).toHomeomorph '' _)
   rw [← (D.move im).toHomeomorph.image_frontier]; exact ⟨_, a2, rfl⟩
  rcases V5 D m bj with hL | hR
  · exact Or.inl (Or.inl hL)
  · exact Or.inr hR
 rcases VY (D.move im) bK ba aB b hbadBm_fin c
  (fun α : Fin (m + 3) => V2 α.val) (fun α => V3 α.val) ag with
  ⟨α, hα_ne, hα_pt, hα_dir⟩
 rcases VY (D.move im) bK bb aC b hbadBm_fin c
  (fun α : Fin (m + 3) => V2 α.val) (fun α => V3 α.val) ah with
  ⟨β, hβ_ne, hβ_pt, hβ_dir⟩
 have aj : zy ba bb ^ 2 = Z1 ^ 2 := by
  have bm := zG ba bb; have bn := zG qc qa; rw [aB, aC, (Vy m).ot.inner_map_map] at bm
  have bg : zy qc qa = Z1 := by simp [zy, qc, qa]
  have bq : ‖qc‖ = 1 := by rw [zq]; simp [qc]
  have br : ‖qa‖ = 1 := by rw [zq]; simp [qa, Z2]
  rw [bg, bq, br] at bn; linarith
 have a0 := VZ (D.move im) bK ba bb (V3 α.val - V2 α.val) (V3 β.val - V2 β.val)
  aB aC (WL.mpr hα_ne.symm) (WL.mpr hβ_ne.symm) hα_dir hβ_dir
 rw [aj] at a0
 rcases V4 a0 with ⟨k, aR, bwα, bwβ, aF⟩
 have bu : zy (V3 α.val - V2 α.val) (V3 β.val - V2 β.val) ≠ 0 := fun h0 => by
  rw [h0, zero_pow (by norm_num)] at a0
  have : 0 < Z1 ^ 2 * (‖V3 α.val - V2 α.val‖ ^ 2 * ‖V3 β.val - V2 β.val‖ ^ 2) := Wc (WP Z4)
   (Wc (WP (Uu.mpr (WL.mpr hα_ne.symm))) (WP (Uu.mpr (WL.mpr hβ_ne.symm))))
  linarith
 have aP : D.move im bK = (Vz k).ap qb := (ZK bu hα_pt hβ_pt).trans (ZK bu bwα bwβ).symm
 rcases zP (D.move im) with ⟨a9, bL, εm', aO, hεm', _, a3⟩
 let Rm := zI a9 bL εm' aO hεm'
 let Lk : PL ≃ₗᵢ[ℝ] PL := ((Vy m).ot.trans Rm).trans (Vz k).ot.symm
 have az : ∀ u : PL, D.move im ((Vy m).ap u) = (Vz k).ap ((ZN ^ (m - k)) • Lk u) := by
  intro u
  have hu : (Vy m).ap u = bK + qm • (Vy m).ot u := by
   simp [bK, zQ.ap, VA, qm, qb, show pt 0 0 = (0 : PL) by apply za <;> simp]
  rw [hu, a3, Xr, Xq, ← Xv, ← a3 bK, aP]
  simp only [zQ.ap, VB, qb,
   show pt 0 0 = (0 : PL) by apply za <;> simp, map_zero, smul_zero, XD,
   Xq, Lk, Lt0, La0,
   Xl, qm]
  congr 2; rw [← pow_add, show k + (m - k) = m by omega]
 have l : (Lk qc = qc ∧ Lk qa = qa) ∨ (Lk qc = qa ∧ Lk qa = qc) := by
  have ay : ∀ {f u : PL}, ‖f‖ = 1 → ‖u‖ = 1 → zy f u = 0 → u = f ∨ u = -f := by
   intro f u hf hu bg; have hl := zG f u; rw [bg, hf, hu] at hl
   rcases sq_eq_one_iff.mp (show (@inner ℝ PL _ f u) ^ 2 = 1 by linarith) with hd | hd
   · left; refine X2.mp (Uw.mp (Uz.mp ?_))
     rw [Us, hu, hf, show @inner ℝ PL _ u f = 1 by rw [Wk, hd]]; ring
   · right; refine eq_neg_of_add_eq_zero_left (Uw.mp (Uz.mp ?_))
     rw [norm_add_sq_real, hu, hf, show @inner ℝ PL _ u f = -1 by rw [Wk, hd]]; ring
  have g : ∀ {f w u : PL}, w ≠ 0 → zy f w = 0 → zy w u = 0 → zy f u = 0 := by
   intro f w u hw h1 h2; have bv : 0 < ‖w‖ ^ 2 := WP (Uu.mpr hw)
   have bc : px f * py w = py f * px w := X2.mp h1
   have bd : px w * py u = py w * px u := X2.mp h2
   have : zy f u * (px w ^ 2 + py w ^ 2) = 0 := by
    simp only [zy]
    linear_combination (px w * px u + py w * py u) * bc + (px f * px w + py f * py w) * bd
   exact (X3.mp this).resolve_right (by rw [← zp]; exact bv.ne')
  have e : ∀ f u : PL, zy ((Vz k).ot f) ((Vz k).ot u) = 0 → zy f u = 0 := fun f u h => by
   have bm := zG ((Vz k).ot f) ((Vz k).ot u); have bn := zG f u
   rw [h, (Vz k).ot.inner_map_map, W0, W0] at bm; exact Uz.mp (by linarith)
  have be : D.move im (bK + ba) - D.move im bK = (Vz k).ot (Lk qc) := by
   rw [a3 (bK + _), a3 bK, Xr, Uq, K03]
   simp only [Lk, Rm, ba, Lt0, La0]
  have bf : D.move im (bK + bb) - D.move im bK = (Vz k).ot (Lk qa) := by
   rw [a3 (bK + _), a3 bK, Xr, Uq, K03]
   simp only [Lk, Rm, bb, Lt0, La0]
  rw [be] at hα_dir; rw [bf] at hβ_dir
  have a4 : ‖qc‖ = 1 := by rw [zq]; simp [qc]
  have bs : ‖qa‖ = 1 := by rw [zq]; simp [qa, Z2]
  have al : @inner ℝ PL _ qc qa = Z0 := by rw [zx]; simp [qc, qa]
  have aM : 0 < Z0 ∧ Z0 < 1 := by norm_num [Z0]
  have r : ¬(Lk qc + Lk qa = -(qc + qa)) := by
   intro a5; let a8 := (tm / 2) • (qc + qa)
   have aY : a8 ∈ Q7 tm := Zv.mpr ⟨1 / 2, by norm_num, by simp [a8]; module⟩
   have aT : D.move im ((Vy m).ap a8) ∈ qN := by
    exact D.coverMoved.subset <| M2.mpr ⟨im, MK _ (Mg (ae tm aX ⟨a8, aY, rfl⟩))⟩
   rw [az, Xq, Xr, a5] at aT; refine VW k ?_ aT
   simp only [qc, qa, zl, zj, zf, J, XE]
   have h1 : 0 < ZN ^ (m - k) * (tm / 2) * Z1 := by
    have : 0 < tm := XL (by norm_num [ZQ]) aG.1
    have : 0 < ZN ^ (m - k) := K14 (by norm_num [ZN]) _; exact Wc (Wc ‹_› (Hp0 ‹_›)) Z4
   linarith
  have ak : @inner ℝ PL _ (Lk qc) (Lk qa) = Z0 := by rw [Lk.inner_map_map, al]
  rcases aF with ⟨hpα, hpβ⟩ | ⟨hpα, hpβ⟩
  · have h0 := ay a4 (by rw [Lk.norm_map, a4])
     (e _ _ (g (WL.mpr hα_ne.symm) hpα hα_dir))
    have h1 := ay bs (by rw [Lk.norm_map, bs]) (e _ _ (g (WL.mpr hβ_ne.symm) hpβ hβ_dir)); left
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact ⟨h0, h1⟩
    · rw [h0, h1, Ux, al] at ak; linarith
    · rw [h0, h1, Uy, al] at ak; linarith
    · exfalso; exact r (by rw [h0, h1]; abel)
  · have h0 := ay bs (by rw [Lk.norm_map, a4])
     (e _ _ (g (WL.mpr hα_ne.symm) hpα hα_dir))
    have h1 := ay a4 (by rw [Lk.norm_map, bs]) (e _ _ (g (WL.mpr hβ_ne.symm) hpβ hβ_dir)); right
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact ⟨h0, h1⟩
    · rw [h0, h1, Ux, Wk qc qa, al] at ak; linarith
    · rw [h0, h1, Uy, Wk qc qa, al] at ak; linarith
    · exfalso; exact r (by rw [h0, h1]; abel)
 have am : k = m := by
  by_contra hne
  have aS : k < m := by omega
  let τ : ℝ := ZN ^ (m - k) * tm; have bA : 0 < ZN ^ (m - k) := K14 (by norm_num [ZN]) _
  have hτ_pos : 0 < τ := Wc bA (XL (by norm_num [ZQ]) aG.1)
  have hτ_le : τ ≤ ZQ := by
   have bz : ZN ^ (m - k) ≤ ZN :=
    pow_le_of_le_one (by norm_num [ZN]) (by norm_num [ZN]) (by omega)
   have a7 : tm < 1 := XL aG.2 (by norm_num [ZP])
   have a6 : 0 < tm := XL (by norm_num [ZQ]) aG.1
   calc τ = ZN ^ (m - k) * tm := rfl
     _ ≤ ZN * 1 := mul_le_mul (by simpa using bz) a7.le a6.le (by norm_num [ZN])
     _ ≤ ZQ := by norm_num [ZN, ZQ]
  have hτ_in_Qim : (Vz k).ap '' Q7 τ ⊆ interior (D.move im '' D.piece im) := by
   change _ ⊆ interior ((D.move im).toHomeomorph '' _)
   rw [← (D.move im).toHomeomorph.image_interior]; rintro _ ⟨w, hw, rfl⟩
   rcases Zv.mp hw with ⟨s, hs, rfl⟩
   rcases l with ⟨h0, h1⟩ | ⟨h0, h1⟩
   · let z := (1 - s) • (tm • qc) + s • (tm • qa); have aY : z ∈ Q7 tm := Zv.mpr ⟨s, hs, rfl⟩
     refine ⟨(Vy m).ap z, ae tm aX ⟨z, aY, rfl⟩, ?_⟩
     change D.move im ((Vy m).ap z) = _; rw [az]; congr 1
     simp [z, τ, h0, h1, Xl, Xu (1 - s), Xu s, Xt]
   · let z := s • (tm • qc) + (1 - s) • (tm • qa)
     have aY : z ∈ Q7 tm := Zv.mpr ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [z]⟩
     refine ⟨(Vy m).ap z, ae tm aX ⟨z, aY, rfl⟩, ?_⟩
     change D.move im ((Vy m).ap z) = _; rw [az]; congr 1
     simp only [z, τ, h0, h1, Xr, Xq, Xk, Xl]
     rw [add_comm]; congr 2 <;> ring
  let kf : Fin m := ⟨k, aS⟩
  have dT : Disjoint ((Vz k).ap '' Q7 τ) (D.move (ik kf) '' D.piece (ik kf)) := by
   rw [M3]; intro w hw bJ; have bI : w ∈ interior (D.move im '' D.piece im) := hτ_in_Qim hw
   have aH : w ∈ closure (interior (D.move (ik kf) '' D.piece (ik kf))) := by
    rw [(z4 (D.move (ik kf)) (D.polygonal (ik kf))).2.2.1]; exact bJ
   rcases Ws.mp aH _
    (Wt (Wr.mp Wg w bI)).1 with ⟨u, bH, bG⟩
   rw [XP] at bG; exact M3.mp (D.disjointMoved (aE kf)) ((Wt (Wr.mp Wg w bI)).2 bG) bH
  have aq : 2 * τ * Z1 ≤ Ek kf := (ad kf).2.2.2 τ hτ_pos hτ_le dT
  have v : 2 * ZQ * Z1 < qm⁻¹ * (ZN ^ k * Ek kf) := by
   have h1 : qm⁻¹ * (ZN ^ k * (2 * τ * Z1)) = 2 * tm * Z1 := by
    simp only [τ, qm]
    have : ZN ^ k * (ZN ^ (m - k)) = ZN ^ m := by rw [← pow_add, show k + (m - k) = m by omega]
    calc (ZN ^ m)⁻¹ * (ZN ^ k * (2 * (ZN ^ (m - k) * tm) * Z1))
        = (ZN ^ m)⁻¹ * ((ZN ^ k * ZN ^ (m - k)) * (2 * tm * Z1)) := by ring
      _ = (ZN ^ m)⁻¹ * (ZN ^ m * (2 * tm * Z1)) := by rw [this]
      _ = 2 * tm * Z1 := W7 ao.ne' _
   have h2 : 2 * ZQ * Z1 < 2 * tm * Z1 := by nlinarith [aG.1, Z4]
   have h3 : qm⁻¹ * (ZN ^ k * (2 * τ * Z1)) ≤ qm⁻¹ * (ZN ^ k * Ek kf) := WQ
    (WQ aq (WO (by norm_num [ZN]) k)) (WN.mpr ao.le)
   linarith
  have aa : qm⁻¹ * (ZN ^ k * Ek kf) ≤ ∑ j : Fin m, qm⁻¹ * (ZN ^ j.val * Ek j) :=
   single_le_sum (f := fun j : Fin m => qm⁻¹ * (ZN ^ j.val * Ek j))
    (fun j _ => W9 (WN.mpr ao.le) (W9 (WO (by norm_num [ZN]) j.val) (ad j).1)) (My kf)
  have aQ : ZZ < 2 * ZQ * Z1 := by have hs := Z3.1; norm_num [ZZ, ZQ]; linarith
  have aA : 0 ≤ dm := W9 (WN.mpr ao.le) Ms
  have aL : cm + dm + ∑ j : Fin m, qm⁻¹ * (ZN ^ j.val * Ek j) ≤ ZZ := a1; linarith
 subst k
 have p : ∀ (L₁ L₂ : PL ≃ₗᵢ[ℝ] PL), L₁ qc = L₂ qc → L₁ qa = L₂ qa → ∀ z, L₁ z = L₂ z := by
  intro L₁ L₂ h1 h2 z; have bB := Z4.ne'
  have hz : z = (px z - py z * Z0 / Z1) • qc + (py z / Z1) • qa := by
   apply za <;> simp [qc, qa]
   · field_simp; ring
   · field_simp
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [Xr, Xq, Xq, Xr, Xq, Xq, h1, h2]
 rcases l with ⟨h0, h1⟩ | ⟨h0, h1⟩
 · have au : ∀ u, Lk u = u := p Lk (LinearIsometryEquiv.refl ℝ PL) h0 h1
   ext1 w
   conv_lhs => rw [← (Vy m).right_inv w]
   conv_rhs => rw [← (Vy m).right_inv w]
   rw [az, Nat.sub_self, pow_zero, Xp, au, VJ]
 · exfalso; have ar : ∀ u, Lk u = Vf u := p Lk Vf (h0.trans Vi.symm) (h1.trans Vj.symm)
   have aD : D.move im = VI m := by
    ext1 w
    conv_lhs => rw [← (Vy m).right_inv w]
    conv_rhs => rw [← (Vy m).right_inv w]
    rw [az, Nat.sub_self, pow_zero, Xp, ar, VK]
   exact not_flipped_branch D m ik tk bk bE im aD aG.1 aG.2 (ae tm aX) a1
private lemma scale_descent (D : Ge qM qN) (az : cost D ≤ ofReal ZX) :
 let aF : Set PL := (⋃ i, frontier (D.piece i)) \ frontier qM
 let seamB : Set PL := (⋃ i, frontier (D.move i '' D.piece i)) \ frontier qN
 ∀ m : ℕ, ∃ (ik : Fin m → Fin D.n) (tk : Fin m → ℝ), Function.Injective ik ∧
  (∀ k : Fin m, D.move (ik k) = VH k.val) ∧ (∀ k : Fin m, ZQ < tk k ∧ tk k < ZP ∧
   (Vy k.val).ap '' Q7 (tk k) ⊆ interior (D.piece (ik k))) ∧
  ((ZN ^ m)⁻¹ * (H1 (aF ∩ interior (VD m))).toReal +
   (ZN ^ m)⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal +
   (∑ k : Fin m, (ZN ^ m)⁻¹ * (ZN ^ k.val * ((ZN ^ k.val)⁻¹ *
    (H1 (aF ∩ (interior (VD k.val) \ interior (VD (k.val + 1))))).toReal +
    (ZN ^ k.val)⁻¹ * (H1 (seamB ∩ (interior (VE k.val) \ interior (VE (k.val + 1))))).toReal -
    ZN * (1 + ZP)))) ≤ ZZ) := by
 intro aF seamB; have ⟨hS1, hS2, hbal⟩ := dissection_seam_balance qX.1 qY.1 D
 rw [q0, q1] at hbal
 have aS : (H1 aF).toReal ≤ ZX := by
  have a3 := Mq ofReal_ne_top az; rwa [Mp (by norm_num [ZX])] at a3
 have aT : (H1 seamB).toReal ≤ ZY := by linarith [Z7]
 intro m
 induction m with
 | zero =>
   refine ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
   simp only [pow_zero, inv_one, XC, Finset.univ_eq_empty, Finset.sum_empty, XD]
   have h1 : (H1 (aF ∩ interior (VD 0))).toReal ≤ (H1 aF).toReal := Mq hS1.ne (Mc M4)
   have h2 : (H1 (seamB ∩ interior (VE 0))).toReal ≤ (H1 seamB).toReal := Mq hS2.ne (Mc M4)
   linarith [Z8]
 | succ m ih =>
   rcases ih with ⟨ik, tk, af, aU, a1, aH⟩
   let qm : ℝ := ZN ^ m; have ah : 0 < qm := K14 (by norm_num [ZN]) m
   let Ek : Fin m → ℝ := fun k =>
    (ZN ^ k.val)⁻¹ * (H1 (aF ∩ (interior (VD k.val) \ interior (VD (k.val + 1))))).toReal +
    (ZN ^ k.val)⁻¹ * (H1 (seamB ∩ (interior (VE k.val) \ interior (VE (k.val + 1))))).toReal -
    ZN * (1 + ZP)
   have q := fun k : Fin m =>
    level_excess_bounds D k.val (ik k) (aU k) (a1 k).1 (a1 k).2.1 (a1 k).2.2
   have l : 0 ≤ ∑ k : Fin m, qm⁻¹ * (ZN ^ k.val * Ek k) := MG fun k _ => W9 (WN.mpr ah.le)
    (W9 (WO (by norm_num [ZN]) _) (q k).1)
   set cm : ℝ := qm⁻¹ * (H1 (aF ∩ interior (VD m))).toReal
   set dm : ℝ := qm⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal
   have an : 0 ≤ cm := W9 (WN.mpr ah.le) Ms; have ao : 0 ≤ dm := W9 (WN.mpr ah.le) Ms
   have am : cm ≤ ZZ := by linarith
   have g : ∀ t ∈ Ioo ZQ ZP, Q7 t ⊆ interior qM := by
    intro t ⟨ht1, ht2⟩ z hz; have a2 : 0 < t := XL (by norm_num [ZQ]) ht1
    rcases Zv.mp hz with ⟨s, ⟨aV, aW⟩, rfl⟩
    rw [qM, qR.iE]; intro idx; fin_cases idx
    · change 0 < zy (qc - qb) (_ - qb); have aX := Z4
      simp only [zy, qc, qb, qa, zg, zh, ze, zf, zk, zl, Z, J, XF, Xz, XE, XB, XA]; positivity
    · change 0 < zy (qd - qc) (_ - qc)
      have h1 : t • qc = qv t 0 := by apply za <;> simp [qc, qv]
      have h2 : t • qa = qv 0 t := by apply za <;> simp [qa, qv]
      have h3 : (1 - s) • qv t 0 + s • qv 0 t = qv ((1 - s) * t) (s * t) := by
       apply za <;> simp [qv] <;> ring
      rw [h1, h2, h3, qB, qA, qx, qx, qw]; refine Wc ?_ Z4
      simp only [ZP, ZV, ZS, ZT] at ht2 ⊢
      have : (1 - s) * t + s * t = t := by ring
      nlinarith
    · change 0 < zy (qb - qd) (_ - qd)
      simp only [zy, qb, qd, qc, qa, zg, zh, ze, zf, zk, zl, Z, J, zero_sub]
      have : 0 < (1 - s) * t * ZV * Z1 := by
       have : 0 < ZV := by norm_num [ZV, ZS, ZT]
       have : 0 < 1 - s := by linarith
       have := Z4; positivity
      linarith
   have p : ∀ (t y : ℝ), 0 < t → y ∈ Ioo 0 (ZQ * Z1) →
    t ≤ ZQ → False ∨ True := fun _ _ _ _ _ => Or.inr trivial
   let _ := p
   have e : ∀ {t y : ℝ}, ZQ < t → y ∈ Ioo 0 (ZQ * Z1) → pt (t - QZ * y) y ∈ Q7 t := by
    intro t y ht ⟨hy0, hy1⟩; have a2 : 0 < t := XL (by norm_num [ZQ]) ht; have aX := Z4
    let s := y / (t * Z1)
    refine Zv.mpr ⟨s, ⟨Wd hy0 (by positivity),
     (WV (by positivity)).mpr (XL hy1 (by nlinarith))⟩, za ?_ ?_⟩
    · simp only [s, QZ, qc, qa, ze, zk, Z, XB]
      have h1 : 1 + Z0 ≠ 0 := by norm_num [Z0]
      have h2 : t * Z1 ≠ 0 := by positivity
      field_simp; linear_combination y * Z2
    · simp [s, qc, qa, W8 _ (by positivity : t * Z1 ≠ 0)]
   have aC := VX D (Vy m) (U := interior qM) ((MQ Mg).trans (VP m))
    (tLo := ZQ) (tHi := ZP) (by norm_num [ZQ, ZP]) (fun t => t • qc) (fun t => t • qa)
    (fun t ht h => by
     have := XR py h; simp only [qc, qa, zl, J, Xz] at this
     have a2 : 0 < t := XL (by norm_num [ZQ]) ht.1
     linarith [Wc a2 Z4])
    g
    Q0 vc
    (fun t _ _ hz => Q8 (M9 _ _ hz)) (wMin := ZQ * Z1) (Wc (by norm_num [ZQ]) Z4)
    (fun t₁ t₂ y s =>
     let t := (1 - s) * t₁ + s * t₂
     pt (t - QZ * y) y)
    (fun _ _ _ => zo (by fun_prop) W2) (fun t₁ _ ht1 _ _ y hy => by
     dsimp only; rw [XF, XC, XA, XD]
     exact e ht1 hy)
    (fun _ t₂ ht1 h12 _ y hy => by
     dsimp only; rw [XG, XA, XC, XE]
     exact e (XL ht1 h12) hy)
    (fun t₁ t₂ ht1 h12 ht2 y hy s ⟨aV, aW⟩ => by
     let t := (1 - s) * t₁ + s * t₂
     have aO : t ∈ Ioo ZQ ZP := ⟨by simp [t]; nlinarith, by simp [t]; nlinarith⟩
     have aL := e aO.1 hy
     have aJ : Q0 (pt (t - QZ * y) y) = t := by simp [Q0]
     exact ⟨g t aO aL, by rw [aJ]; simp [t]; nlinarith, by rw [aJ]; simp [t]; nlinarith⟩)
    py zw
    (fun _ _ y _ => rfl) (B := ZZ) (by norm_num [ZZ]) (by
     rw [VA, show (Vy m).ap '' interior qM = interior (VD m) from
      (Vy m).toHomeomorph.image_interior qM]
     have := WQ am ah.le
     rwa [W6 ah.ne'] at this)
    (Ma (Mc (μ := H1) M4) hS1) (by
     rintro _ ⟨z, hz, rfl⟩
     exact Mh (VP m) ((Vy m).toHomeomorph.image_interior qM ▸ ⟨z, hz, rfl⟩))
    1 (by
     have hs := Z3.1
     simp only [Nat.cast_one, ZQ, ZZ]; linarith)
    (by
     have hl := vb.2
     simp only [ZP, ZQ, ZZ]; linarith)
   rcases aC with ⟨im, Tm, w, ⟨tm, aD⟩, r, aa, _⟩
   have av : tm ∈ Ioo ZQ ZP := w aD
   have al : (13 / 100 : ℝ) < (volume Tm).toReal := by
    have hl := vb.2; simp only [ZP, ZQ, ZZ, Nat.cast_one] at aa; linarith
   have aq : ∀ k : Fin m, im ≠ ik k := by
    intro k heq; have ar : (Q7 tm).Nonempty := ⟨_, Zv.mpr ⟨1 / 2, by norm_num, rfl⟩⟩
    rcases ar with ⟨z0, hz0⟩
    have aE : (Vy m).ap z0 ∈ interior (D.piece (ik k)) := by
     rw [← heq]; exact r tm aD ⟨z0, hz0, rfl⟩
    have ax : (Vy m).ap z0 ∈ interior (VD (k.val + 1)) := by
     have aB : ∀ a b : ℕ, a ≤ b → interior (VD b) ⊆ interior (VD a) := by
      intro a b aR; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le aR
      induction d with
      | zero => exact fun _ h => h
      | succ d ihd =>
        exact (Mh ((VN (a + d)).1 ▸ M7)).trans (ihd (Nat.le_add_right a d))
     exact aB (k.val + 1) m (by omega)
      ((Vy m).toHomeomorph.image_interior qM ▸ ⟨z0, g tm av hz0, rfl⟩)
    have aK : VD (k.val + 1) = (Vy k.val).toHomeomorph '' qP := by
     rw [← Qk, ← Set.image_image]; ext u; simp [zQ.toHomeomorph, VD, Vy, zQ.zX]
    rw [aK, ← (Vy k.val).toHomeomorph.image_interior] at ax
    rcases ax with ⟨w1, a5, aw⟩
    change (Vy k.val).ap w1 = _ at aw
    have ae : VH k.val ((Vy k.val).ap w1) ∈ qN := by
     rw [← aU k, aw]
     have aL : D.move (ik k) ((Vy m).ap z0) ∈ ⋃ i, D.move i '' D.piece i :=
      M2.mpr ⟨ik k, MK _ (Mg aE)⟩
     rwa [D.coverMoved] at aL
    rw [VJ] at ae
    have ad : zy (qf - qe) (w1 - qe) < 0 := by
     have h2 := (qV.iE ▸ a5) 2; change 0 < zy (qh - qf) (w1 - qf) at h2
     have aI : qh - qf = -qg • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
     have aY : zy (qf - qe) (w1 - qf) = zy (qf - qe) (w1 - qe) := by simp only [zy, zg, zh]; ring
     rw [aI, zF, aY] at h2
     have hs : 0 < qg := by norm_num [qg, ZN]
     nlinarith
    have aA : ∀ j : ℕ, ∀ v : PL, (Vz (2 * j)).ap v = qe + (ZN ^ (2 * j)) • (v - qe) := by
     intro j; induction j with
     | zero => intro v; simp [Vz, zQ.zW]
     | succ j ihj =>
       intro v; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; simp only [Vz, zQ.zX]
       change (Vz (2 * j)).ap (Qc.ap (Qc.ap v)) = _
       rw [VU, ihj, K03, Xl, ← pow_add, show 2 * j + 2 = 2 * j + 1 + 1 by omega]
    rcases even_or_odd k.val with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [show k.val = 2 * j by omega, aA j] at ae; have h1 := ae 1
      change 0 ≤ zy (qf - qe) (qe + ZN ^ (2 * j) • (w1 - qe) - qe) at h1; rw [K03, zE] at h1
      linarith [nonneg_of_mul_nonneg_right h1 (by norm_num [ZN] : (0 : ℝ) < ZN ^ (2 * j))]
    · rw [hj] at ae
      have a0 : (Vz (2 * j + 1)).ap w1 = (Vz (2 * j)).ap (Qc.ap w1) := by simp [Vz, zQ.zX]
      rw [a0, aA j] at ae; have aQ := ae 0
      change 0 ≤ zy (qe - qb) (qe + ZN ^ (2 * j) • (Qc.ap w1 - qe) - qb) at aQ
      have aZ : qe + ZN ^ (2 * j) • (Qc.ap w1 - qe) - qb =
       (qe - qb) + ZN ^ (2 * j) • (Qc.ap w1 - qe) := by abel
      rw [aZ, zC, zA, XE, zE] at aQ
      have h1 : 0 ≤ zy (qe - qb) (Qc.ap w1 - qe) :=
       nonneg_of_mul_nonneg_right aQ (by norm_num [ZN])
      have hS0 : Qc.ap w1 - qe = ZN • Qc.ot (w1 - qe) := by
       have : Qc.ap w1 - Qc.ap qe = ZN • Qc.ot (w1 - qe) := by
        simp only [zQ.ap, Qc, Uq, ← Xm, ← map_sub]
       rwa [Qh] at this
      have a4 : qe - qb = ZT • Qc.ot Qa := by
       have : Qc.ot Qa = qc := by
        apply za <;> simp only [Qc, zI, MW, MX, MY, MZ, qc, Z, J]
        · linear_combination Qb
        · ring
       rw [this]; apply za <;> simp [qe, qb, qc]
      rw [hS0, a4, zF, zE, Qc, zJ] at h1
      have aP : Qa = -((1 - qg) / (ZN * ZT)) • (qf - qe) := by
       have a6 : qe - qh = (-(1 - qg)) • (qf - qe) := by rw [qi]; simp [Xn, Xm]; abel
       rw [Qa, a6, Xl, show (ZN * ZT)⁻¹ * -(1 - qg) = -((1 - qg) / (ZN * ZT)) by ring]
      rw [aP, zF] at h1
      have aM : 0 < ZT * (ZN * ((-1) * -((1 - qg) / (ZN * ZT)))) := by norm_num [ZT, ZN, qg]
      nlinarith
   have o : D.move im = VH m := ws D m hS2 ik tk aU a1 aH im aq Tm w r al tm aD
   let a7 : Fin (m + 1) → Fin D.n := Fin.snoc ik im; let a8 : Fin (m + 1) → ℝ := Fin.snoc tk tm
   refine ⟨a7, a8, ?_, ?_, ?_, ?_⟩
   · intro a b aR
     induction a using Fin.lastCases <;> induction b using Fin.lastCases
     · rfl
     · rename_i b'; simp only [a7, Fin.snoc_last, Fin.snoc_castSucc] at aR
       exact absurd aR (aq b')
     · rename_i a'; simp only [a7, Fin.snoc_last, Fin.snoc_castSucc] at aR
       exact absurd aR.symm (aq a')
     · rename_i a' b'; simp only [a7, Fin.snoc_castSucc] at aR
       exact XR Fin.castSucc (af aR)
   · intro a; induction a using Fin.lastCases
     · simp only [a7, Fin.snoc_last, Fin.val_last]; exact o
     · rename_i a'; simp only [a7, Fin.snoc_castSucc, Fin.val_castSucc]; exact aU a'
   · intro a; induction a using Fin.lastCases
     · simp only [a7, a8, Fin.snoc_last, Fin.val_last]; exact ⟨av.1, av.2, r tm aD⟩
     · rename_i a'; simp only [a7, a8, Fin.snoc_castSucc, Fin.val_castSucc]; exact a1 a'
   · have aj : (H1 (aF ∩ interior (VD m))).toReal =
      (H1 (aF ∩ (interior (VD m) \ interior (VD (m + 1))))).toReal +
       (H1 (aF ∩ interior (VD (m + 1)))).toReal := by
      have aG := (Me (μ := H1) (aF ∩ interior (VD m)) (Wg (s := VD (m + 1))).measurableSet).symm
      have h1 : aF ∩ interior (VD m) ∩ interior (VD (m + 1)) = aF ∩ interior (VD (m + 1)) := by
       ext z; simp only [WA]
       exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, (VN m).2.2 c⟩, c⟩⟩
      have h2 : (aF ∩ interior (VD m)) \ interior (VD (m + 1)) =
       aF ∩ (interior (VD m) \ interior (VD (m + 1))) := by ext z; simp; tauto
      rw [h1, h2] at aG; have a3 := XR toReal aG
      rw [Mn (Ma (Mc (μ := H1) M4) hS1).ne (Ma (Mc (μ := H1) M4) hS1).ne] at a3; linarith
     have ak : (H1 (seamB ∩ interior (VE m))).toReal =
      (H1 (seamB ∩ (interior (VE m) \ interior (VE (m + 1))))).toReal +
       (H1 (seamB ∩ interior (VE (m + 1)))).toReal := by
      have aG := (Me (μ := H1) (seamB ∩ interior (VE m))
       (Wg (s := VE (m + 1))).measurableSet).symm
      have h1 : seamB ∩ interior (VE m) ∩ interior (VE (m + 1)) =
       seamB ∩ interior (VE (m + 1)) := by
       ext z; simp only [WA]
       exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, (VO m).2.2 c⟩, c⟩⟩
      have h2 : (seamB ∩ interior (VE m)) \ interior (VE (m + 1)) =
       seamB ∩ (interior (VE m) \ interior (VE (m + 1))) := by ext z; simp; tauto
      rw [h1, h2] at aG; have a3 := XR toReal aG
      rw [Mn (Ma (Mc (μ := H1) M4) hS2).ne (Ma (Mc (μ := H1) M4) hS2).ne] at a3; linarith
     rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
     have au : 0 < ZN := by norm_num [ZN]
     have ag : ∀ x : ℝ, (qm * ZN)⁻¹ * x = ZN⁻¹ * (qm⁻¹ * x) := fun x => by rw [mul_inv, Xu qm⁻¹, Xt]
     simp_rw [show ZN ^ m = qm from rfl, ag, ← MH]; have aN := Z9
     change ZN⁻¹ * (qm⁻¹ * (H1 (aF ∩ interior (VD (m + 1)))).toReal) +
      ZN⁻¹ * (qm⁻¹ * (H1 (seamB ∩ interior (VE (m + 1)))).toReal) +
      (ZN⁻¹ * (qm⁻¹ * ∑ x : Fin m, ZN ^ x.val * Ek x) + ZN⁻¹ * (qm⁻¹ * (qm *
       (qm⁻¹ * (H1 (aF ∩ (interior (VD m) \ interior (VD (m + 1))))).toReal +
        qm⁻¹ * (H1 (seamB ∩ (interior (VE m) \ interior (VE (m + 1))))).toReal -
        ZN * (1 + ZP))))) ≤ ZZ
     refine le_of_mul_le_mul_left ?_ au
     have ay : qm⁻¹ * (H1 (aF ∩ interior (VD m))).toReal +
      qm⁻¹ * (H1 (seamB ∩ interior (VE m))).toReal +
      qm⁻¹ * ∑ x : Fin m, ZN ^ x.val * Ek x ≤ ZZ := by
      rw [MH]; exact aH
     rw [aj, ak, mul_add, mul_add] at ay
     have ab : qm⁻¹ * (qm * (qm⁻¹ * (H1 (aF ∩ (interior (VD m) \ interior (VD (m + 1))))).toReal +
      qm⁻¹ * (H1 (seamB ∩ (interior (VE m) \ interior (VE (m + 1))))).toReal -
      ZN * (1 + ZP))) =
      qm⁻¹ * (H1 (aF ∩ (interior (VD m) \ interior (VD (m + 1))))).toReal +
      qm⁻¹ * (H1 (seamB ∩ (interior (VE m) \ interior (VE (m + 1))))).toReal -
      ZN * (1 + ZP) := W7 ah.ne' _
     rw [ab]; simp only [mul_add, W6 au.ne']; linarith [ay, aN]
private lemma strict_lower_bound (D : Ge qM qN) : ofReal ZX < cost D := by
 by_contra hle
 rcases scale_descent D (UG.mp hle) (D.n + 1) with ⟨ik, _, b, _, _, _⟩
 have c := Fintype.card_le_of_injective ik b; simp only [Fintype.card_fin] at c; omega
private lemma wu : IsGLB (range (cost : Ge qM qN → ℝ≥0∞)) (ofReal (1 / 99)) := by
 change IsGLB (range (cost : Ge qM qN → ℝ≥0∞)) (ofReal ZX)
 refine ⟨?_, ?_⟩
 · rintro _ ⟨D, rfl⟩; exact (strict_lower_bound D).le
 · intro x hx
   refine le_of_forall_pos_le_add fun δ hδ => ?_
   have b : min δ 1 ≠ ⊤ := (Ma (min_le_right _ _) ENNReal.one_lt_top).ne
   have hε : 0 < (min δ 1).toReal := toReal_pos (lt_min hδ one_pos).ne' b
   rcases exists_dissection_cost_lt (min δ 1).toReal hε with ⟨D, _, hD⟩
   calc x ≤ cost D := hx ⟨D, rfl⟩
     _ ≤ ofReal (ZX + (min δ 1).toReal) := hD.le
     _ = ofReal ZX + ofReal (min δ 1).toReal := ofReal_add (by norm_num [ZX]) hε.le
     _ = ofReal ZX + min δ 1 := by rw [X6 b]
     _ ≤ ofReal ZX + δ := by gcongr; exact min_le_left δ 1

theorem mathoverflow_437719 :
    ¬ (∀ (A B : Set Plane), Polygon A → Polygon B → volume A = volume B →
      ∃ D : Dissection A B, ∀ E : Dissection A B, cost D ≤ cost E) := by
  intro h
  rcases h qM qN qX qY qZ with ⟨D, hD⟩
  have hgt : ENNReal.ofReal ZX < cost D := strict_lower_bound D
  have hfin : cost D < ⊤ := (dissection_seam_balance qX.1 qY.1 D).1
  have htr : ZX < (cost D).toReal := by
    have := ENNReal.toReal_strict_mono hfin.ne hgt
    rwa [ENNReal.toReal_ofReal (by norm_num [ZX])] at this
  let ε : ℝ := ((cost D).toReal - ZX) / 2
  rcases exists_dissection_cost_lt ε (by simp [ε]; linarith) with ⟨E, _, hE⟩
  refine not_le.mpr (lt_of_lt_of_le hE ?_) (hD E)
  rw [← ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.ofReal_le_ofReal (by simp [ε]; linarith)

end Mathoverflow437719

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437719.main) := by
  intro hall
  exact Mathoverflow437719.mathoverflow_437719 fun A B hA hB hvol => by
    rcases hall A B hA hB hvol with ⟨D, hD⟩
    exact ⟨⟨D.n, D.piece, D.move, D.polygonal, D.cover, D.coverMoved,
      D.disjointPieces, D.disjointMoved⟩, fun E =>
      hD ⟨E.n, E.piece, E.move, E.polygonal, E.cover, E.coverMoved,
        E.disjointPieces, E.disjointMoved⟩⟩
