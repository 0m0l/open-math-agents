import OMAStatements.S_mo_346231
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace MO346231Disproof

open Set Finset OMA.S_mo_346231

/-! ### 1. Integer vertices and exact orientation determinants -/

abbrev Z3 := ℤ × ℤ × ℤ

def vertZ : Fin 18 → Z3 :=
  ![(20, 0, -20), (-10, 17, -20), (-10, -17, -20),
    (14, 14, 20), (-19, 5, 20), (5, -19, 20),
    (5, 13, -400), (-1, 13, -400), (2, 17, 400), (2, 13, 400),
    (-13, -2, -400), (-11, -8, -400), (-16, -9, 400), (-12, -5, 400),
    (8, -10, -400), (12, -6, -400), (14, -12, 400), (10, -8, 400)]

def qZ : Fin 3 → Z3 := ![(0, 3, 0), (-3, -1, 0), (2, -2, 0)]

def ctrZ : Fin 3 → Z3 := ![(2, 14, 0), (-13, -6, 0), (11, -9, 0)]

def subZ (u v : Z3) : Z3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

def dotZ (a b : Z3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def detZ (a b c : Z3) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

def orientZ (a b c d : Z3) : ℤ := detZ (subZ b a) (subZ c a) (subZ d a)

def inClosedTetZ (p a b c d : Z3) : Bool :=
  let t := orientZ a b c d
  let s : ℤ := if 0 < t then 1 else -1
  decide (t ≠ 0 ∧ 0 ≤ s * orientZ p b c d ∧ 0 ≤ s * orientZ a p c d ∧
    0 ≤ s * orientZ a b p d ∧ 0 ≤ s * orientZ a b c p)

def inOpenTetZ (p a b c d : Z3) : Bool :=
  let t := orientZ a b c d
  let s : ℤ := if 0 < t then 1 else -1
  decide (t ≠ 0 ∧ 0 < s * orientZ p b c d ∧ 0 < s * orientZ a p c d ∧
    0 < s * orientZ a b p d ∧ 0 < s * orientZ a b c p)

noncomputable def mkE3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]
noncomputable def toE3 (p : Z3) : E3 := mkE3 p.1 p.2.1 p.2.2
noncomputable def vE (i : Fin 18) : E3 := toE3 (vertZ i)

@[simp] theorem mkE3_0 (x y z : ℝ) : (mkE3 x y z).ofLp 0 = x := rfl
@[simp] theorem mkE3_1 (x y z : ℝ) : (mkE3 x y z).ofLp 1 = y := rfl
@[simp] theorem mkE3_2 (x y z : ℝ) : (mkE3 x y z).ofLp 2 = z := rfl

theorem mkE3_zero : mkE3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

theorem vE_injective : Function.Injective vE := by
  have hZ : ∀ i j : Fin 18, vertZ i = vertZ j → i = j := by decide
  intro i j h
  refine hZ i j (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact Int.cast_injective (α := ℝ) (congrArg (fun x : E3 => x.ofLp 0) h)
  · exact Int.cast_injective (α := ℝ) (congrArg (fun x : E3 => x.ofLp 1) h)
  · exact Int.cast_injective (α := ℝ) (congrArg (fun x : E3 => x.ofLp 2) h)

def detR (a b c : E3) : ℝ :=
  a.ofLp 0 * (b.ofLp 1 * c.ofLp 2 - b.ofLp 2 * c.ofLp 1) -
  a.ofLp 1 * (b.ofLp 0 * c.ofLp 2 - b.ofLp 2 * c.ofLp 0) +
  a.ofLp 2 * (b.ofLp 0 * c.ofLp 1 - b.ofLp 1 * c.ofLp 0)

def orientR (a b c d : E3) : ℝ := detR (b - a) (c - a) (d - a)

theorem orientR_toE3 (a b c d : Z3) :
    orientR (toE3 a) (toE3 b) (toE3 c) (toE3 d) = (orientZ a b c d : ℝ) := by
  simp [orientR, detR, orientZ, detZ, subZ, toE3]

theorem cramer_orient (p a b c d : E3) :
    orientR p b c d + orientR a p c d + orientR a b p d + orientR a b c p =
      orientR a b c d ∧
    ∀ k : Fin 3,
      orientR p b c d * a.ofLp k + orientR a p c d * b.ofLp k +
      orientR a b p d * c.ofLp k + orientR a b c p * d.ofLp k =
        orientR a b c d * p.ofLp k := by
  refine ⟨by unfold orientR detR; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring, fun k => ?_⟩
  fin_cases k <;> (unfold orientR detR; simp only [WithLp.ofLp_sub, Pi.sub_apply]; dsimp; ring)

theorem mem_conv4_of_bary {p a b c d : E3} {w0 w1 w2 w3 : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hs : w0 + w1 + w2 + w3 = 1)
    (hp : p = w0 • a + w1 • b + w2 • c + w3 • d) :
    p ∈ convexHull ℝ ({a, b, c, d} : Set E3) := by
  let f : Fin 4 → E3 := ![a, b, c, d]
  let w : Fin 4 → ℝ := ![w0, w1, w2, w3]
  have hmem : (univ : Finset (Fin 4)).centerMass w f ∈ convexHull ℝ ({a, b, c, d} : Set E3) :=
    (convex_convexHull ℝ _).centerMass_mem (fun i _ => by fin_cases i <;> assumption)
      (by simp [w, Fin.sum_univ_four]; linarith)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [f]))
  have hs' : w0 + (w1 + (w2 + w3)) = 1 := by linarith
  convert hmem using 1
  simp [Finset.centerMass, w, f, Fin.sum_univ_four, hs', hp, add_assoc]

theorem orientR_of_mem_conv4 {p a b c d : E3}
    (hp : p ∈ convexHull ℝ ({a, b, c, d} : Set E3)) :
    ∃ w0 w1 w2 w3 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧
      w0 + w1 + w2 + w3 = 1 ∧ p = w0 • a + w1 • b + w2 • c + w3 • d := by
  have hsub : ({a, b, c, d} : Set E3) = Set.range (![a, b, c, d] : Fin 4 → E3) := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩,
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  rw [hsub, convexHull_range_eq_exists_affineCombination] at hp
  rcases hp with ⟨s, w, hw, hsum, rfl⟩
  let w' : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
  have hnn : ∀ i : Fin 4, 0 ≤ w' i := fun i => by
    dsimp [w']; split_ifs with h; exact hw i h; exact le_rfl
  have hsum' : ∑ i : Fin 4, w' i = 1 := by
    simp only [w', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hsum]
  refine ⟨w' 0, w' 1, w' 2, w' 3, hnn 0, hnn 1, hnn 2, hnn 3,
    by simpa [Fin.sum_univ_four, add_assoc] using hsum', ?_⟩
  rw [Finset.affineCombination_eq_linear_combination s _ w hsum]
  have : ∑ i ∈ s, w i • (![a, b, c, d] : Fin 4 → E3) i =
      ∑ i : Fin 4, w' i • (![a, b, c, d] : Fin 4 → E3) i := by
    calc ∑ i ∈ s, w i • (![a, b, c, d] : Fin 4 → E3) i
        = ∑ i ∈ s, w' i • (![a, b, c, d] : Fin 4 → E3) i :=
          Finset.sum_congr rfl fun i hi => by simp [w', hi]
      _ = ∑ i : Fin 4, w' i • (![a, b, c, d] : Fin 4 → E3) i :=
          Fintype.sum_subset fun i hi => by by_contra h; simp [w', h] at hi
  rw [this, Fin.sum_univ_four]; simp [add_assoc]

theorem mem_interior_conv4_of_orient {p a b c d : E3} {s : ℝ}
    (h0 : 0 < s * orientR p b c d) (h1 : 0 < s * orientR a p c d)
    (h2 : 0 < s * orientR a b p d) (h3 : 0 < s * orientR a b c p) :
    p ∈ interior (convexHull ℝ ({a, b, c, d} : Set E3)) := by
  have hst : 0 < s * orientR a b c d := by
    have he := (cramer_orient p a b c d).1
    have : s * orientR a b c d = s * orientR p b c d + s * orientR a p c d +
        s * orientR a b p d + s * orientR a b c p := by rw [← he]; ring
    linarith
  have hs0 : s ≠ 0 := fun h => by simp [h] at hst
  have ht : orientR a b c d ≠ 0 := fun h => by simp [h] at hst
  let U : Set E3 := {x | 0 < s * orientR x b c d ∧ 0 < s * orientR a x c d ∧
    0 < s * orientR a b x d ∧ 0 < s * orientR a b c x}
  have hUopen : IsOpen U :=
    IsOpen.inter (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun x => s * orientR x b c d) continuous_const (by unfold orientR detR; fun_prop)) <|
    IsOpen.inter (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun x => s * orientR a x c d) continuous_const (by unfold orientR detR; fun_prop)) <|
    IsOpen.inter (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun x => s * orientR a b x d) continuous_const (by unfold orientR detR; fun_prop))
      (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun x => s * orientR a b c x) continuous_const (by unfold orientR detR; fun_prop))
  refine mem_interior.mpr ⟨U, fun x ⟨g0, g1, g2, g3⟩ => ?_, hUopen, h0, h1, h2, h3⟩
  set T := orientR a b c d
  obtain ⟨hsum, hcoord⟩ := cramer_orient x a b c d
  have div_nn : ∀ r : ℝ, 0 < s * r → 0 ≤ r / T := fun r hr => by
    have : r / T = (s * r) / (s * T) := by field_simp
    rw [this]; exact (div_pos hr hst).le
  refine mem_conv4_of_bary (div_nn _ g0) (div_nn _ g1) (div_nn _ g2) (div_nn _ g3)
    (by field_simp; exact hsum) ?_
  ext k
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hk := hcoord k; field_simp; linarith

theorem mem_interior_conv4_of_inOpenTetZ {p a b c d : Z3}
    (h : inOpenTetZ p a b c d = true) :
    toE3 p ∈ interior (convexHull ℝ ({toE3 a, toE3 b, toE3 c, toE3 d} : Set E3)) := by
  simp only [inOpenTetZ, decide_eq_true_eq] at h
  rcases h with ⟨_, h0, h1, h2, h3⟩
  set sz : ℤ := if 0 < orientZ a b c d then 1 else -1
  have cast_pos : ∀ z : ℤ, 0 < sz * z → (0 : ℝ) < (sz : ℝ) * (z : ℝ) := fun z hz => by
    exact_mod_cast hz
  refine mem_interior_conv4_of_orient (s := (sz : ℝ)) ?_ ?_ ?_ ?_
  · rw [orientR_toE3]; exact cast_pos _ h0
  · rw [orientR_toE3]; exact cast_pos _ h1
  · rw [orientR_toE3]; exact cast_pos _ h2
  · rw [orientR_toE3]; exact cast_pos _ h3

theorem orientR_ne_zero_of_affIndep {a b c d : E3}
    (haff : AffineIndependent ℝ (![a, b, c, d] : Fin 4 → E3)) :
    orientR a b c d ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)] at haff
  intro h0
  let f : Fin 3 → {x : Fin 4 // x ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have hfinj : Function.Injective f := fun i j h =>
    Fin.succ_injective _ (congrArg Subtype.val h)
  have hli := haff.comp f hfinj
  let u : Fin 3 → E3 := ![b - a, c - a, d - a]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (u i).ofLp j
  have hdet : M.det = 0 := by
    have : M.det = orientR a b c d := by
      rw [Matrix.det_fin_three]; simp only [M, Matrix.of_apply, u, orientR, detR]; dsimp; ring
    rw [this, h0]
  obtain ⟨v, hv0, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hcomb : ∑ i : Fin 3, v i • ((![a, b, c, d] : Fin 4 → E3) (f i).1 -ᵥ a) = 0 := by
    ext j
    have hj := congrFun hvM j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Fin.sum_univ_three,
      Pi.zero_apply, u] at hj
    simp only [Fin.sum_univ_three, vsub_eq_sub, f, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    dsimp at hj ⊢; linarith
  exact hv0 (funext fun i => linearIndependent_iff'.mp hli univ v hcomb i (Finset.mem_univ i))

theorem inClosedTetZ_of_mem_conv4 {p a b c d : Z3}
    (haff : AffineIndependent ℝ (![toE3 a, toE3 b, toE3 c, toE3 d] : Fin 4 → E3))
    (hp : toE3 p ∈ convexHull ℝ ({toE3 a, toE3 b, toE3 c, toE3 d} : Set E3)) :
    inClosedTetZ p a b c d = true := by
  have htR := orientR_ne_zero_of_affIndep haff
  have ht : orientZ a b c d ≠ 0 := by rw [orientR_toE3] at htR; exact_mod_cast htR
  obtain ⟨w0, w1, w2, w3, g0, g1, g2, g3, gs, gp⟩ := orientR_of_mem_conv4 hp
  have e0 : orientR (toE3 p) (toE3 b) (toE3 c) (toE3 d) =
      w0 * orientR (toE3 a) (toE3 b) (toE3 c) (toE3 d) := by
    have hw : w0 = 1 - w1 - w2 - w3 := by linarith
    rw [gp, hw]; unfold orientR detR
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e1 : orientR (toE3 a) (toE3 p) (toE3 c) (toE3 d) =
      w1 * orientR (toE3 a) (toE3 b) (toE3 c) (toE3 d) := by
    have hw : w1 = 1 - w0 - w2 - w3 := by linarith
    rw [gp, hw]; unfold orientR detR
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : orientR (toE3 a) (toE3 b) (toE3 p) (toE3 d) =
      w2 * orientR (toE3 a) (toE3 b) (toE3 c) (toE3 d) := by
    have hw : w2 = 1 - w0 - w1 - w3 := by linarith
    rw [gp, hw]; unfold orientR detR
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e3 : orientR (toE3 a) (toE3 b) (toE3 c) (toE3 p) =
      w3 * orientR (toE3 a) (toE3 b) (toE3 c) (toE3 d) := by
    have hw : w3 = 1 - w0 - w1 - w2 := by linarith
    rw [gp, hw]; unfold orientR detR
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [orientR_toE3] at e0 e1 e2 e3
  simp only [inClosedTetZ, decide_eq_true_eq]
  set s : ℤ := if 0 < orientZ a b c d then 1 else -1
  have hst : (0 : ℝ) ≤ (s : ℝ) * (orientZ a b c d : ℝ) := by
    dsimp [s]; split_ifs with h
    · simp; exact_mod_cast h.le
    · have : (orientZ a b c d : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
      simp; linarith
  have mk_nn : ∀ (z : ℤ) (w : ℝ), 0 ≤ w → (z : ℝ) = w * (orientZ a b c d : ℝ) → 0 ≤ s * z := by
    intro z w hw hz
    have : (0 : ℝ) ≤ (s : ℝ) * (z : ℝ) := by
      rw [hz, show (s : ℝ) * (w * orientZ a b c d) = w * (s * orientZ a b c d) by ring]
      exact mul_nonneg hw hst
    exact_mod_cast this
  exact ⟨ht, mk_nn _ w0 g0 e0, mk_nn _ w1 g1 e1, mk_nn _ w2 g2 e2, mk_nn _ w3 g3 e3⟩

/-! ### 2. Combinatorial kernel checks for positive and negative obstructions -/

theorem fact1_dec :
    ∀ i0 : Fin 18, ∀ i1 : Fin 18, i0 < i1 → ∀ i2 : Fin 18, i1 < i2 →
      ∀ i3 : Fin 18, i2 < i3 →
      inClosedTetZ (0, 0, 0) (vertZ i0) (vertZ i1) (vertZ i2) (vertZ i3) = true →
      ∃ k : Fin 3, inOpenTetZ (qZ k) (vertZ i0) (vertZ i1) (vertZ i2) (vertZ i3) = true := by
  decide

theorem fact3b_dec :
    ∀ k : Fin 3, ∀ i0 : Fin 6, ∀ i1 : Fin 6, i0 < i1 → ∀ i2 : Fin 6, i1 < i2 →
      ∀ i3 : Fin 6, i2 < i3 →
      inClosedTetZ (qZ k) (vertZ (i0.castAdd 12)) (vertZ (i1.castAdd 12))
        (vertZ (i2.castAdd 12)) (vertZ (i3.castAdd 12)) = true →
      inOpenTetZ (0, 0, 0) (vertZ (i0.castAdd 12)) (vertZ (i1.castAdd 12))
        (vertZ (i2.castAdd 12)) (vertZ (i3.castAdd 12)) = true ∨
      inOpenTetZ (ctrZ k) (vertZ (i0.castAdd 12)) (vertZ (i1.castAdd 12))
        (vertZ (i2.castAdd 12)) (vertZ (i3.castAdd 12)) = true := by
  decide

/-! ### 3. Star-shaped gauge lemma -/

structure StarGauge (φ : E3 → ℝ) : Prop where
  cont : Continuous φ
  hom : ∀ (t : ℝ) (x : E3), 0 ≤ t → φ (t • x) = t * φ x
  lb : ∃ c : ℝ, 0 < c ∧ ∀ x : E3, c * ‖x‖ ≤ φ x

namespace StarGauge

variable {φ : E3 → ℝ}

theorem zero_val (h : StarGauge φ) : φ 0 = 0 := by simpa using h.hom 0 0 le_rfl

theorem pos_of_ne_zero (h : StarGauge φ) {x : E3} (hx : x ≠ 0) : 0 < φ x := by
  obtain ⟨c, hc, hlb⟩ := h.lb
  exact (mul_pos hc (norm_pos_iff.mpr hx)).trans_le (hlb x)

theorem isClosed_body (h : StarGauge φ) (c : E3) : IsClosed {x : E3 | φ (x - c) ≤ 1} :=
  isClosed_le (h.cont.comp (continuous_id.sub continuous_const)) continuous_const

theorem isCompact_body (h : StarGauge φ) (c : E3) : IsCompact {x : E3 | φ (x - c) ≤ 1} := by
  obtain ⟨m, hm, hlb⟩ := h.lb
  refine Metric.isCompact_of_isClosed_isBounded (h.isClosed_body c)
    (isBounded_iff_forall_norm_le.mpr ⟨1 / m + ‖c‖, fun x hx => ?_⟩)
  have h1 : ‖x - c‖ ≤ 1 / m := by
    rw [le_div_iff₀ hm, mul_comm]; exact (hlb (x - c)).trans hx
  calc ‖x‖ = ‖(x - c) + c‖ := by simp
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ 1 / m + ‖c‖ := by linarith

theorem interior_body (h : StarGauge φ) (c : E3) :
    interior {x : E3 | φ (x - c) ≤ 1} = {x : E3 | φ (x - c) < 1} := by
  have hopen : IsOpen {x : E3 | φ (x - c) < 1} :=
    isOpen_lt (h.cont.comp (continuous_id.sub continuous_const)) continuous_const
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (fun x (hx : φ (x - c) < 1) => hx.le) hopen)
  have hle : φ (x - c) ≤ 1 := show x ∈ {y : E3 | φ (y - c) ≤ 1} from interior_subset hx
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hne : x - c ≠ 0 := fun h0 => by rw [h0, h.zero_val] at heq; norm_num at heq
  let δ : ℝ := ε / (2 * ‖x - c‖)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hne))
  let y : E3 := c + (1 + δ) • (x - c)
  have hy : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : y - x = δ • (x - c) := by simp [y, add_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg hδ.le]
    dsimp [δ]; field_simp; linarith
  have hyle : φ (y - c) ≤ 1 := hsub hy
  have hyeq : φ (y - c) = 1 + δ := by
    simp [y, h.hom (1 + δ) (x - c) (by linarith), heq]
  linarith

theorem closure_interior_body (h : StarGauge φ) (c : E3) :
    closure (interior {x : E3 | φ (x - c) ≤ 1}) = {x : E3 | φ (x - c) ≤ 1} := by
  refine Subset.antisymm ((h.isClosed_body c).closure_subset_iff.mpr interior_subset) fun x hx => ?_
  rw [h.interior_body c, Metric.mem_closure_iff]
  intro ε hε
  by_cases hxc : x - c = 0
  · exact ⟨x, by show φ (x - c) < 1; rw [hxc, h.zero_val]; norm_num, by simp [hε]⟩
  · have hn : 0 < ‖x - c‖ := norm_pos_iff.mpr hxc
    let δ : ℝ := min (1 / 2) (ε / (2 * ‖x - c‖))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hn))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y : E3 := c + (1 - δ) • (x - c)
    refine ⟨y, ?_, ?_⟩
    · show φ (y - c) < 1
      have hxle : φ (x - c) ≤ 1 := hx
      rw [show y - c = (1 - δ) • (x - c) by simp [y], h.hom (1 - δ) (x - c) (by linarith)]
      calc (1 - δ) * φ (x - c) ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left hxle (by linarith)
        _ < 1 := by linarith
    · rw [dist_eq_norm, show x - y = δ • (x - c) by simp [y, sub_smul]; abel]
      rw [norm_smul, Real.norm_of_nonneg hδ0.le]
      calc δ * ‖x - c‖ ≤ ε / (2 * ‖x - c‖) * ‖x - c‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le
        _ = ε / 2 := by field_simp
        _ < ε := by linarith

theorem frontier_body (h : StarGauge φ) (c : E3) :
    frontier {x : E3 | φ (x - c) ≤ 1} = {x : E3 | φ (x - c) = 1} := by
  rw [frontier, (h.isClosed_body c).closure_eq, h.interior_body c]
  ext x
  exact ⟨fun ⟨a, b⟩ => le_antisymm a (le_of_not_gt b), fun e => ⟨le_of_eq e, not_lt_of_ge (ge_of_eq e)⟩⟩

noncomputable def frontierHomeoSphere (h : StarGauge φ) (c : E3) :
    ({x : E3 | φ (x - c) = 1} : Set E3) ≃ₜ Metric.sphere (0 : E3) 1 := by
  have xne : ∀ x : ({x : E3 | φ (x - c) = 1} : Set E3), x.1 - c ≠ 0 := fun x h0 => by
    have hx : φ (x.1 - c) = 1 := x.2; rw [h0, h.zero_val] at hx; norm_num at hx
  have une : ∀ u : Metric.sphere (0 : E3) 1, u.1 ≠ 0 := fun u h0 => by
    have hu : ‖u.1‖ = 1 := by simpa using u.2
    rw [h0, norm_zero] at hu; norm_num at hu
  exact {
    toFun := fun x => ⟨‖x.1 - c‖⁻¹ • (x.1 - c), by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (xne x))]⟩
    invFun := fun u => ⟨c + (φ u.1)⁻¹ • u.1, by
      have hp := h.pos_of_ne_zero (une u)
      show φ ((c + (φ u.1)⁻¹ • u.1) - c) = 1
      rw [add_sub_cancel_left, h.hom _ _ (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']⟩
    left_inv := fun x => by
      ext1; dsimp
      have hn : 0 < ‖x.1 - c‖ := norm_pos_iff.mpr (xne x)
      have hx : φ (x.1 - c) = 1 := x.2
      rw [h.hom _ _ (inv_nonneg.mpr hn.le), hx, mul_one, inv_inv, smul_smul,
        mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel]
    right_inv := fun u => by
      ext1; dsimp
      have hu : ‖u.1‖ = 1 := by simpa using u.2
      have hp := h.pos_of_ne_zero (une u)
      rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_inv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ fun x => by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (xne x))]
      exact ((continuous_subtype_val.sub continuous_const).norm.inv₀
        fun x => norm_ne_zero_iff.mpr (xne x)).smul (continuous_subtype_val.sub continuous_const)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ fun u => by
        have hp := h.pos_of_ne_zero (une u)
        show φ ((c + (φ u.1)⁻¹ • u.1) - c) = 1
        rw [add_sub_cancel_left, h.hom _ _ (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
      exact continuous_const.add (((h.cont.comp continuous_subtype_val).inv₀
        fun u => (h.pos_of_ne_zero (une u)).ne').smul continuous_subtype_val)
  }

end StarGauge

/-! ### 4. Schönhardt solid `S0` -/

def fNum : Fin 8 → Z3 :=
  ![(0, 0, -1), (0, 0, 1), (680, 1200, 513), (-8, 0, 3),
    (340, -600, 261), (-30, 110, -43), (-40, -40, -21), (440, -120, -171)]

def fDen : Fin 8 → ℤ := ![20, 20, 3340, 20, 1580, 260, 140, 1060]

noncomputable def fL (i : Fin 8) (x : E3) : ℝ :=
  ((fNum i).1 * x.ofLp 0 + (fNum i).2.1 * x.ofLp 1 + (fNum i).2.2 * x.ofLp 2) / (fDen i : ℝ)

theorem fL_toE3 (i : Fin 8) (p : Z3) :
    fL i (toE3 p) = (dotZ (fNum i) p : ℝ) / (fDen i : ℝ) := by
  simp [fL, dotZ, toE3]

theorem fL_linear (i : Fin 8) (a b : ℝ) (x y : E3) :
    fL i (a • x + b • y) = a * fL i x + b * fL i y := by
  simp [fL, smul_eq_mul]; ring

noncomputable def phi0 (x : E3) : ℝ :=
  max (max (fL 0 x) (fL 1 x))
    (max (min (fL 2 x) (fL 5 x)) (max (min (fL 3 x) (fL 6 x)) (min (fL 4 x) (fL 7 x))))

theorem starGauge_phi0 : StarGauge phi0 where
  cont := by unfold phi0 fL; fun_prop
  hom t x ht := by
    have hL : ∀ i : Fin 8, fL i (t • x) = t * fL i x := fun i => by
      simpa using fL_linear i t 0 x 0
    simp only [phi0, hL, ← mul_min_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht]
  lb := by
    refine ⟨1 / 50, by norm_num, fun x => ?_⟩
    set x0 := x.ofLp 0; set x1 := x.ofLp 1; set x2 := x.ofLp 2
    have hnorm : ‖x‖ ≤ |x0| + |x1| + |x2| := by
      have hsq : ‖x‖ ^ 2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, x0, x1, x2, add_assoc]
      nlinarith [sq_abs x0, sq_abs x1, sq_abs x2, abs_nonneg x0, abs_nonneg x1, abs_nonneg x2,
        norm_nonneg x]
    suffices h : (|x0| + |x1| + |x2|) / 50 ≤ phi0 x by linarith
    by_contra hlt
    replace hlt : phi0 x < (|x0| + |x1| + |x2|) / 50 := lt_of_not_ge hlt
    have h0 : fL 0 x < (|x0| + |x1| + |x2|) / 50 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hlt
    have h1 : fL 1 x < (|x0| + |x1| + |x2|) / 50 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hlt
    have ha : min (fL 2 x) (fL 5 x) < (|x0| + |x1| + |x2|) / 50 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt
    have hb : min (fL 3 x) (fL 6 x) < (|x0| + |x1| + |x2|) / 50 :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hlt
    have hc : min (fL 4 x) (fL 7 x) < (|x0| + |x1| + |x2|) / 50 :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hlt
    simp only [fL, fNum, fDen, min_lt_iff] at h0 h1 ha hb hc
    dsimp at h0 h1 ha hb hc
    norm_num at h0 h1 ha hb hc
    rcases abs_cases x0 with ⟨_, _⟩ <;> rcases abs_cases x1 with ⟨_, _⟩ <;>
      rcases abs_cases x2 with ⟨_, _⟩ <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      linarith

def schTri : Fin 8 → Fin 18 × Fin 18 × Fin 18 :=
  ![(0, 2, 1), (3, 4, 5), (0, 1, 4), (1, 2, 5), (2, 0, 3), (0, 4, 3), (1, 5, 4), (2, 3, 5)]

def triSet (t : Fin 18 × Fin 18 × Fin 18) : Finset (Fin 18) := {t.1, t.2.1, t.2.2}

noncomputable def triE3 (t : Fin 18 × Fin 18 × Fin 18) : Finset E3 := (triSet t).image vE

theorem mem_conv3_of_bary {x a b c : E3} {w0 w1 w2 : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w0 + w1 + w2 = 1)
    (hx : x = w0 • a + w1 • b + w2 • c) :
    x ∈ convexHull ℝ ({a, b, c} : Set E3) := by
  let f : Fin 3 → E3 := ![a, b, c]
  let w : Fin 3 → ℝ := ![w0, w1, w2]
  have hm : (univ : Finset (Fin 3)).centerMass w f ∈ convexHull ℝ ({a, b, c} : Set E3) :=
    (convex_convexHull ℝ _).centerMass_mem (fun i _ => by fin_cases i <;> assumption)
      (by simp [w, Fin.sum_univ_three]; linarith)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [f]))
  have hs' : w0 + (w1 + w2) = 1 := by linarith
  convert hm using 1
  simp [Finset.centerMass, w, f, Fin.sum_univ_three, hs', hx, add_assoc]

theorem schTri_fL_checks :
    (∀ i : Fin 8, 0 < fDen i) ∧
    (∀ i : Fin 8,
      (∀ u ∈ triSet (schTri i), dotZ (fNum 0) (vertZ u) ≤ fDen 0) ∧
      (∀ u ∈ triSet (schTri i), dotZ (fNum 1) (vertZ u) ≤ fDen 1) ∧
      ((∀ u ∈ triSet (schTri i), dotZ (fNum 2) (vertZ u) ≤ fDen 2) ∨
       (∀ u ∈ triSet (schTri i), dotZ (fNum 5) (vertZ u) ≤ fDen 5)) ∧
      ((∀ u ∈ triSet (schTri i), dotZ (fNum 3) (vertZ u) ≤ fDen 3) ∨
       (∀ u ∈ triSet (schTri i), dotZ (fNum 6) (vertZ u) ≤ fDen 6)) ∧
      ((∀ u ∈ triSet (schTri i), dotZ (fNum 4) (vertZ u) ≤ fDen 4) ∨
       (∀ u ∈ triSet (schTri i), dotZ (fNum 7) (vertZ u) ≤ fDen 7))) ∧
    (∀ i : Fin 8,
      (∀ u ∈ triSet (schTri i), fDen 0 ≤ dotZ (fNum 0) (vertZ u)) ∨
      (∀ u ∈ triSet (schTri i), fDen 1 ≤ dotZ (fNum 1) (vertZ u)) ∨
      (∀ u ∈ triSet (schTri i), fDen 2 ≤ dotZ (fNum 2) (vertZ u) ∧ fDen 5 ≤ dotZ (fNum 5) (vertZ u)) ∨
      (∀ u ∈ triSet (schTri i), fDen 3 ≤ dotZ (fNum 3) (vertZ u) ∧ fDen 6 ≤ dotZ (fNum 6) (vertZ u)) ∨
      (∀ u ∈ triSet (schTri i), fDen 4 ≤ dotZ (fNum 4) (vertZ u) ∧ fDen 7 ≤ dotZ (fNum 7) (vertZ u))) := by
  decide

theorem mem_schTri_of_bary (i : Fin 8) (x : E3)
    (hD : detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) ≠ 0)
    (g0 : 0 ≤ detR x (vE (schTri i).2.1) (vE (schTri i).2.2) /
      detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2))
    (g1 : 0 ≤ detR (vE (schTri i).1) x (vE (schTri i).2.2) /
      detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2))
    (g2 : 0 ≤ detR (vE (schTri i).1) (vE (schTri i).2.1) x /
      detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2))
    (gs : (detR x (vE (schTri i).2.1) (vE (schTri i).2.2) +
      detR (vE (schTri i).1) x (vE (schTri i).2.2) +
      detR (vE (schTri i).1) (vE (schTri i).2.1) x) /
      detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) = 1) :
    x ∈ convexHull ℝ (triE3 (schTri i) : Set E3) := by
  have hset : (triE3 (schTri i) : Set E3) =
      {vE (schTri i).1, vE (schTri i).2.1, vE (schTri i).2.2} := by
    ext y; simp [triE3, triSet]
  rw [hset]
  refine mem_conv3_of_bary g0 g1 g2 (by rw [← add_div, ← add_div]; exact gs) ?_
  set P := vE (schTri i).1; set Q := vE (schTri i).2.1; set R := vE (schTri i).2.2
  have hcr : ∀ k : Fin 3,
      detR x Q R * P.ofLp k + detR P x R * Q.ofLp k + detR P Q x * R.ofLp k =
        detR P Q R * x.ofLp k := fun k => by
    fin_cases k <;> (unfold detR; dsimp; ring)
  ext k
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hk := hcr k; field_simp; linarith

theorem phi0_eq_one_on_schTri (i : Fin 8) {x : E3}
    (hx : x ∈ convexHull ℝ (triE3 (schTri i) : Set E3)) : phi0 x = 1 := by
  obtain ⟨hden, hle_all, hge_all⟩ := schTri_fL_checks
  have fL_le : ∀ k : Fin 8, (∀ u ∈ triSet (schTri i), dotZ (fNum k) (vertZ u) ≤ fDen k) →
      fL k x ≤ 1 := fun k hk => by
    refine convexHull_min (s := (triE3 (schTri i) : Set E3)) (t := {y | fL k y ≤ 1}) ?_ ?_ hx
    · intro y hy; simp only [triE3, coe_image, Set.mem_image, mem_coe] at hy
      rcases hy with ⟨u, hu, rfl⟩
      have hd : (0 : ℝ) < fDen k := by exact_mod_cast hden k
      show fL k (vE u) ≤ 1; rw [vE, fL_toE3, div_le_one hd]; exact_mod_cast hk u hu
    · intro y hy z hz a b ha hb hab
      show fL k (a • y + b • z) ≤ 1; rw [fL_linear]; nlinarith [show fL k y ≤ 1 from hy, show fL k z ≤ 1 from hz]
  have fL_ge : ∀ k : Fin 8, (∀ u ∈ triSet (schTri i), fDen k ≤ dotZ (fNum k) (vertZ u)) →
      1 ≤ fL k x := fun k hk => by
    refine convexHull_min (s := (triE3 (schTri i) : Set E3)) (t := {y | 1 ≤ fL k y}) ?_ ?_ hx
    · intro y hy; simp only [triE3, coe_image, Set.mem_image, mem_coe] at hy
      rcases hy with ⟨u, hu, rfl⟩
      have hd : (0 : ℝ) < fDen k := by exact_mod_cast hden k
      show 1 ≤ fL k (vE u); rw [vE, fL_toE3, one_le_div hd]; exact_mod_cast hk u hu
    · intro y hy z hz a b ha hb hab
      show 1 ≤ fL k (a • y + b • z); rw [fL_linear]; nlinarith [show 1 ≤ fL k y from hy, show 1 ≤ fL k z from hz]
  obtain ⟨c0, c1, c25, c36, c47⟩ := hle_all i
  have hle : phi0 x ≤ 1 := max_le (max_le (fL_le 0 c0) (fL_le 1 c1))
    (max_le (c25.elim (fun h => (min_le_left _ _).trans (fL_le 2 h)) (fun h => (min_le_right _ _).trans (fL_le 5 h)))
      (max_le (c36.elim (fun h => (min_le_left _ _).trans (fL_le 3 h)) (fun h => (min_le_right _ _).trans (fL_le 6 h)))
        (c47.elim (fun h => (min_le_left _ _).trans (fL_le 4 h)) (fun h => (min_le_right _ _).trans (fL_le 7 h)))))
  have hge : 1 ≤ phi0 x := by
    unfold phi0
    rcases hge_all i with g | g | g | g | g
    · exact (fL_ge 0 g).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (fL_ge 1 g).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (le_min (fL_ge 2 fun u hu => (g u hu).1) (fL_ge 5 fun u hu => (g u hu).2)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_min (fL_ge 3 fun u hu => (g u hu).1) (fL_ge 6 fun u hu => (g u hu).2)).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (le_min (fL_ge 4 fun u hu => (g u hu).1) (fL_ge 7 fun u hu => (g u hu).2)).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  exact le_antisymm hle hge

theorem phi0_eq_one_iff (x : E3) :
    phi0 x = 1 ↔ ∃ i : Fin 8, x ∈ convexHull ℝ (triE3 (schTri i) : Set E3) := by
  refine ⟨fun h => ?_, fun ⟨i, hx⟩ => phi0_eq_one_on_schTri i hx⟩
  have hle : phi0 x ≤ 1 := h.le
  have h0 : fL 0 x ≤ 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hle
  have h1 : fL 1 x ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hle
  have ha : min (fL 2 x) (fL 5 x) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hle
  have hb : min (fL 3 x) (fL 6 x) ≤ 1 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle
  have hc : min (fL 4 x) (fL 7 x) ≤ 1 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle
  have hn : ∀ u v : ℝ, min u v = 1 → (u = 1 ∧ u ≤ v) ∨ (v = 1 ∧ v ≤ u) := fun u v e => by
    rcases min_choice u v with h' | h'
    · exact Or.inl ⟨by linarith, h' ▸ min_le_right u v⟩
    · exact Or.inr ⟨by linarith, h' ▸ min_le_left u v⟩
  have hcases : fL 0 x = 1 ∨ fL 1 x = 1 ∨
      (fL 2 x = 1 ∧ fL 2 x ≤ fL 5 x) ∨ (fL 5 x = 1 ∧ fL 5 x ≤ fL 2 x) ∨
      (fL 3 x = 1 ∧ fL 3 x ≤ fL 6 x) ∨ (fL 6 x = 1 ∧ fL 6 x ≤ fL 3 x) ∨
      (fL 4 x = 1 ∧ fL 4 x ≤ fL 7 x) ∨ (fL 7 x = 1 ∧ fL 7 x ≤ fL 4 x) := by
    unfold phi0 at h
    rcases max_choice (max (fL 0 x) (fL 1 x)) _ with e1 | e1
    · rw [e1] at h
      rcases max_choice (fL 0 x) (fL 1 x) with e2 | e2
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · rw [e1] at h
      rcases max_choice (min (fL 2 x) (fL 5 x)) _ with e2 | e2
      · rw [e2] at h; exact (hn _ _ h).elim (fun r => Or.inr (Or.inr (Or.inl r)))
          (fun r => Or.inr (Or.inr (Or.inr (Or.inl r))))
      · rw [e2] at h
        rcases max_choice (min (fL 3 x) (fL 6 x)) (min (fL 4 x) (fL 7 x)) with e3 | e3
        · rw [e3] at h; exact (hn _ _ h).elim
            (fun r => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r)))))
            (fun r => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r))))))
        · rw [e3] at h; exact (hn _ _ h).elim
            (fun r => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r)))))))
            (fun r => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr r)))))))
  simp only [fL, fNum, fDen, min_le_iff] at h0 h1 ha hb hc hcases
  dsimp at h0 h1 ha hb hc hcases
  norm_num at h0 h1 ha hb hc hcases
  have solve_tri : ∀ i : Fin 8,
      detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) ≠ 0 →
      0 ≤ detR x (vE (schTri i).2.1) (vE (schTri i).2.2) /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) →
      0 ≤ detR (vE (schTri i).1) x (vE (schTri i).2.2) /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) →
      0 ≤ detR (vE (schTri i).1) (vE (schTri i).2.1) x /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) →
      (detR x (vE (schTri i).2.1) (vE (schTri i).2.2) +
        detR (vE (schTri i).1) x (vE (schTri i).2.2) +
        detR (vE (schTri i).1) (vE (schTri i).2.1) x) /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) = 1 →
      ∃ j : Fin 8, x ∈ convexHull ℝ (triE3 (schTri j) : Set E3) :=
    fun i a b c d e => ⟨i, mem_schTri_of_bary i x a b c d e⟩
  have go (i : Fin 8)
      (h1' : 0 ≤ detR x (vE (schTri i).2.1) (vE (schTri i).2.2) /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2))
      (h2' : 0 ≤ detR (vE (schTri i).1) x (vE (schTri i).2.2) /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2))
      (h3' : 0 ≤ detR (vE (schTri i).1) (vE (schTri i).2.1) x /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2))
      (hs' : (detR x (vE (schTri i).2.1) (vE (schTri i).2.2) +
        detR (vE (schTri i).1) x (vE (schTri i).2.2) +
        detR (vE (schTri i).1) (vE (schTri i).2.1) x) /
        detR (vE (schTri i).1) (vE (schTri i).2.1) (vE (schTri i).2.2) = 1) :
      ∃ j : Fin 8, x ∈ convexHull ℝ (triE3 (schTri j) : Set E3) :=
    solve_tri i (by fin_cases i <;> (simp only [schTri, vE, vertZ, toE3, detR]; dsimp; norm_num)) h1' h2' h3' hs'
  rcases hcases with he | he | ⟨he, hle'⟩ | ⟨he, hle'⟩ | ⟨he, hle'⟩ | ⟨he, hle'⟩ |
    ⟨he, hle'⟩ | ⟨he, hle'⟩
  · exact go 0 (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 1 (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 2 (by simp [schTri, vE, vertZ, toE3, detR]; rcases hb with hb | hb <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 5 (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 3 (by simp [schTri, vE, vertZ, toE3, detR]; rcases hc with hc | hc <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 6 (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 4 (by simp [schTri, vE, vertZ, toE3, detR]; rcases ha with ha | ha <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
  · exact go 7 (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; rcases hb with hb | hb <;> linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)
      (by simp [schTri, vE, vertZ, toE3, detR]; linarith)

/-! ### 5. Pillar tetrahedra via a generic 4-simplex gauge -/

def pilVert (k : Fin 3) (r : Fin 4) : Fin 18 := ⟨6 + 4 * k.1 + r.1, by omega⟩

noncomputable def bary4 (b : Fin 4 → E3) (r : Fin 4) (x : E3) : ℝ :=
  (if r = 0 then orientR x (b 1) (b 2) (b 3)
   else if r = 1 then orientR (b 0) x (b 2) (b 3)
   else if r = 2 then orientR (b 0) (b 1) x (b 3)
   else orientR (b 0) (b 1) (b 2) x) / orientR (b 0) (b 1) (b 2) (b 3)

noncomputable def simplexGauge (b : Fin 4 → E3) (c y : E3) : ℝ :=
  max (max (1 - 4 * bary4 b 0 (c + y)) (1 - 4 * bary4 b 1 (c + y)))
      (max (1 - 4 * bary4 b 2 (c + y)) (1 - 4 * bary4 b 3 (c + y)))

theorem simplexGauge_props {b : Fin 4 → E3} {c : E3}
    (hT : orientR (b 0) (b 1) (b 2) (b 3) ≠ 0)
    (hc : c = (1 / 4 : ℝ) • (b 0 + b 1 + b 2 + b 3)) :
    StarGauge (simplexGauge b c) ∧
    {x : E3 | simplexGauge b c (x - c) ≤ 1} = convexHull ℝ (Set.range b) ∧
    {x : E3 | simplexGauge b c (x - c) = 1} =
      ⋃ r : Fin 4, convexHull ℝ (b '' ({r}ᶜ : Set (Fin 4))) := by
  have hbary_c : ∀ r : Fin 4, bary4 b r c = 1 / 4 := fun r => by
    rw [hc]
    fin_cases r <;> (dsimp [bary4];       field_simp; unfold orientR detR;       simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have hhom_r : ∀ (r : Fin 4) (t : ℝ) (y : E3),
      1 - 4 * bary4 b r (c + t • y) = t * (1 - 4 * bary4 b r (c + y)) := fun r t y => by
    have h1 : 4 * bary4 b r c = 1 := by rw [hbary_c r]; ring
    rw [← h1]
    fin_cases r <;> (dsimp [bary4];       field_simp; unfold orientR detR;       simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have hsum : ∀ x : E3, ∑ r : Fin 4, bary4 b r x = 1 := fun x => by
    simp only [Fin.sum_univ_four, bary4]; dsimp
    have := (cramer_orient x (b 0) (b 1) (b 2) (b 3)).1; field_simp; linarith
  have hrec : ∀ x : E3, ∑ r : Fin 4, bary4 b r x • b r = x := fun x => by
    ext k
    simp only [Fin.sum_univ_four, bary4, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp
    have := (cramer_orient x (b 0) (b 1) (b 2) (b 3)).2 k; field_simp; linarith
  have hpos : ∀ y : E3, y ≠ 0 → 0 < simplexGauge b c y := fun y hy => by
    by_contra hle; replace hle := le_of_not_gt hle
    simp only [simplexGauge, max_le_iff] at hle
    rcases hle with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
    have hsum' := hsum (c + y); simp only [Fin.sum_univ_four] at hsum'
    have hb0 : bary4 b 0 (c + y) = 1 / 4 := by linarith
    have hb1 : bary4 b 1 (c + y) = 1 / 4 := by linarith
    have hb2 : bary4 b 2 (c + y) = 1 / 4 := by linarith
    have hb3 : bary4 b 3 (c + y) = 1 / 4 := by linarith
    have heq : ∀ r : Fin 4, bary4 b r (c + y) = bary4 b r c := fun r => by
      rw [hbary_c r]; fin_cases r <;> assumption
    have hcy : ∑ r : Fin 4, bary4 b r (c + y) • b r = ∑ r : Fin 4, bary4 b r c • b r :=
      Finset.sum_congr rfl fun r _ => by rw [heq r]
    rw [hrec (c + y), hrec c] at hcy
    exact hy (add_left_cancel (hcy.trans (add_zero c).symm))
  have hcont : Continuous (simplexGauge b c) := by
    unfold simplexGauge bary4; simp only [if_true, if_false, Fin.reduceEq]
    unfold orientR detR; fun_prop
  have hsg : StarGauge (simplexGauge b c) := by
    refine ⟨hcont, fun t y ht => by simp only [simplexGauge, hhom_r, ← mul_max_of_nonneg _ _ ht], ?_⟩
    have hne : (Metric.sphere (0 : E3) 1).Nonempty :=
      ⟨mkE3 1 0 0, by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
    obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn hne hcont.continuousOn
    have hu0_ne : u0 ≠ 0 := fun h0 => by simp [h0] at hu0
    refine ⟨simplexGauge b c u0, hpos u0 hu0_ne, fun y => ?_⟩
    by_cases hy : y = 0
    · have h0 : simplexGauge b c 0 = 0 := by simpa using
        (show simplexGauge b c ((0 : ℝ) • 0) = 0 * simplexGauge b c 0 by
          simp only [simplexGauge, hhom_r, ← mul_max_of_nonneg _ _ (le_refl (0 : ℝ))])
      simp [hy, h0]
    · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hle : simplexGauge b c u0 ≤ simplexGauge b c (‖y‖⁻¹ • y) :=
        hmin (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
      have hsc : simplexGauge b c (‖y‖⁻¹ • y) = ‖y‖⁻¹ * simplexGauge b c y := by
        simp only [simplexGauge, hhom_r, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hn.le)]
      rw [hsc, le_inv_mul_iff₀ hn, mul_comm] at hle; exact hle
  have hle_iff : ∀ x : E3, simplexGauge b c (x - c) ≤ 1 ↔ ∀ r : Fin 4, 0 ≤ bary4 b r x := fun x => by
    simp only [simplexGauge, add_sub_cancel, max_le_iff]
    refine ⟨fun ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ r => ?_,
      fun h => ⟨⟨by linarith [h 0], by linarith [h 1]⟩, ⟨by linarith [h 2], by linarith [h 3]⟩⟩⟩
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with rfl | rfl | rfl | rfl <;> linarith
  have hbody : {x : E3 | simplexGauge b c (x - c) ≤ 1} = convexHull ℝ (Set.range b) := by
    have hrng : Set.range b = {b 0, b 1, b 2, b 3} := by
      ext x; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
        by rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
    ext x; change simplexGauge b c (x - c) ≤ 1 ↔ _; rw [hle_iff, hrng]
    refine ⟨fun h => mem_conv4_of_bary (h 0) (h 1) (h 2) (h 3)
      (by simpa [Fin.sum_univ_four, add_assoc] using hsum x)
      (by simpa [Fin.sum_univ_four, add_assoc] using (hrec x).symm), fun hx => ?_⟩
    obtain ⟨w0, w1, w2, w3, g0, g1, g2, g3, gs, gx⟩ := orientR_of_mem_conv4 hx
    have hw0 : w0 = 1 - w1 - w2 - w3 := by linarith
    intro r
    have : bary4 b r x = if r = 0 then w0 else if r = 1 then w1 else if r = 2 then w2 else w3 := by
      rw [gx, hw0]
      fin_cases r <;> (dsimp [bary4];         field_simp; unfold orientR detR;         simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    rw [this]; fin_cases r <;> simp [g0, g1, g2, g3]
  have hfr : {x : E3 | simplexGauge b c (x - c) = 1} =
      ⋃ r : Fin 4, convexHull ℝ (b '' ({r}ᶜ : Set (Fin 4))) := by
    ext x; simp only [mem_iUnion]; change simplexGauge b c (x - c) = 1 ↔ _
    constructor
    · intro he
      have hall : ∀ r : Fin 4, 0 ≤ bary4 b r x := (hle_iff x).mp he.le
      have hex : ∃ r : Fin 4, bary4 b r x = 0 := by
        by_contra hne; push Not at hne
        have hlt : ∀ r : Fin 4, 1 - 4 * bary4 b r x < 1 := fun r => by
          have := lt_of_le_of_ne (hall r) (hne r).symm; linarith
        have : simplexGauge b c (x - c) < 1 := by
          simp [simplexGauge, add_sub_cancel, max_lt_iff, hlt 0, hlt 1, hlt 2, hlt 3]
        linarith
      rcases hex with ⟨r, hr0⟩
      let s : Finset (Fin 4) := univ.erase r
      have hs1 : ∑ i ∈ s, bary4 b i x = 1 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ r), hsum x, hr0, sub_zero]
      refine ⟨r, ?_⟩
      have hm := (convex_convexHull ℝ (b '' ({r}ᶜ : Set (Fin 4)))).centerMass_mem
        (t := s) (w := fun i => bary4 b i x) (z := b) (fun i _ => hall i) (by linarith)
        (fun i hi => subset_convexHull ℝ _ ⟨i, Finset.ne_of_mem_erase hi, rfl⟩)
      convert hm using 1
      simp only [Finset.centerMass, hs1, inv_one, one_smul]
      conv_lhs => rw [← hrec x, ← Finset.add_sum_erase univ _ (Finset.mem_univ r), hr0, zero_smul, zero_add]
    · rintro ⟨r, hxr⟩
      have hsub : convexHull ℝ (b '' ({r}ᶜ : Set (Fin 4))) ⊆
          {y : E3 | simplexGauge b c (y - c) ≤ 1 ∧ bary4 b r y = 0} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨i, hi, rfl⟩
          refine ⟨by
            have hm : b i ∈ {y : E3 | simplexGauge b c (y - c) ≤ 1} :=
              hbody.symm ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
            exact hm, ?_⟩
          have hne : i ≠ r := hi
          have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases hr4 with rfl | rfl | rfl | rfl
          · simp only [bary4, if_true]
            rcases hi4 with rfl | rfl | rfl | rfl; exact (hne rfl).elim
            all_goals (apply div_eq_zero_iff.mpr; left; unfold orientR detR; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring)
          · simp only [bary4, if_true, if_false, Fin.reduceEq]
            rcases hi4 with rfl | rfl | rfl | rfl
            any_goals (try exact (hne rfl).elim)
            all_goals (apply div_eq_zero_iff.mpr; left; unfold orientR detR; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring)
          · simp only [bary4, if_true, if_false, Fin.reduceEq]
            rcases hi4 with rfl | rfl | rfl | rfl
            any_goals (try exact (hne rfl).elim)
            all_goals (apply div_eq_zero_iff.mpr; left; unfold orientR detR; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring)
          · simp only [bary4, if_true, if_false, Fin.reduceEq]
            rcases hi4 with rfl | rfl | rfl | rfl
            any_goals (try exact (hne rfl).elim)
            all_goals (apply div_eq_zero_iff.mpr; left; unfold orientR detR; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring)
        · refine convex_iff_forall_pos.mpr fun y hy z hz a' b' ha' hb' hab' => ⟨?_, ?_⟩
          · have hy' : y ∈ convexHull ℝ (Set.range b) := hbody ▸ hy.1
            have hz' : z ∈ convexHull ℝ (Set.range b) := hbody ▸ hz.1
            have : a' • y + b' • z ∈ {w | simplexGauge b c (w - c) ≤ 1} :=
              hbody.symm ▸ (convex_convexHull ℝ (Set.range b)) hy' hz' ha'.le hb'.le hab'
            exact this
          · have hb' : b' = 1 - a' := by linarith
            have haff : bary4 b r (a' • y + b' • z) = a' * bary4 b r y + b' * bary4 b r z := by
              rw [hb']
              fin_cases r <;> (dsimp [bary4];                 field_simp; unfold orientR detR;                 simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
                  Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
            rw [haff, hy.2, hz.2]; ring
      obtain ⟨hle, hr0⟩ := hsub hxr
      refine le_antisymm hle ?_
      have h1 : (1 : ℝ) ≤ 1 - 4 * bary4 b r x := by rw [hr0]; norm_num
      simp only [simplexGauge, add_sub_cancel]
      fin_cases r
      · exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨hsg, hbody, hfr⟩

/-! ### 6. The 4-component compact polyhedron `S` -/

noncomputable def compGauge : Fin 4 → E3 → ℝ :=
  ![phi0,
    simplexGauge (fun r => vE (pilVert 0 r)) (toE3 (ctrZ 0)),
    simplexGauge (fun r => vE (pilVert 1 r)) (toE3 (ctrZ 1)),
    simplexGauge (fun r => vE (pilVert 2 r)) (toE3 (ctrZ 2))]

noncomputable def compCtr : Fin 4 → E3 :=
  ![0, toE3 (ctrZ 0), toE3 (ctrZ 1), toE3 (ctrZ 2)]

theorem pil_orient_ne (k : Fin 3) :
    orientR (vE (pilVert k 0)) (vE (pilVert k 1)) (vE (pilVert k 2)) (vE (pilVert k 3)) ≠ 0 := by
  simp only [vE, orientR_toE3]
  have : orientZ (vertZ (pilVert k 0)) (vertZ (pilVert k 1))
      (vertZ (pilVert k 2)) (vertZ (pilVert k 3)) ≠ 0 := by fin_cases k <;> decide
  exact_mod_cast this

theorem pil_ctr_eq (k : Fin 3) :
    toE3 (ctrZ k) = (1 / 4 : ℝ) •
      (vE (pilVert k 0) + vE (pilVert k 1) + vE (pilVert k 2) + vE (pilVert k 3)) := by
  ext m
  fin_cases k <;> fin_cases m <;>
    (simp only [ctrZ, vE, pilVert, vertZ, toE3, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp; norm_num)

theorem pil_props (k : Fin 3) :
    StarGauge (simplexGauge (fun r => vE (pilVert k r)) (toE3 (ctrZ k))) ∧
    {x : E3 | simplexGauge (fun r => vE (pilVert k r)) (toE3 (ctrZ k)) (x - toE3 (ctrZ k)) ≤ 1} =
      convexHull ℝ (Set.range fun r => vE (pilVert k r)) ∧
    {x : E3 | simplexGauge (fun r => vE (pilVert k r)) (toE3 (ctrZ k)) (x - toE3 (ctrZ k)) = 1} =
      ⋃ r : Fin 4, convexHull ℝ ((fun r => vE (pilVert k r)) '' ({r}ᶜ : Set (Fin 4))) :=
  simplexGauge_props (pil_orient_ne k) (pil_ctr_eq k)

theorem starGauge_comp (c : Fin 4) : StarGauge (compGauge c) := by
  fin_cases c
  · exact starGauge_phi0
  · exact (pil_props 0).1
  · exact (pil_props 1).1
  · exact (pil_props 2).1

def compBody (c : Fin 4) : Set E3 := {x | compGauge c (x - compCtr c) ≤ 1}
def compFront (c : Fin 4) : Set E3 := {x | compGauge c (x - compCtr c) = 1}

theorem compBody_pil (k : Fin 3) :
    compBody k.succ = convexHull ℝ (Set.range fun r => vE (pilVert k r)) := by
  fin_cases k
  · exact (pil_props 0).2.1
  · exact (pil_props 1).2.1
  · exact (pil_props 2).2.1

theorem compFront_pil (k : Fin 3) :
    compFront k.succ =
      ⋃ r : Fin 4, convexHull ℝ ((fun m => vE (pilVert k m)) '' ({r}ᶜ : Set (Fin 4))) := by
  fin_cases k
  · exact (pil_props 0).2.2
  · exact (pil_props 1).2.2
  · exact (pil_props 2).2.2

theorem s0_pil_disjoint (k : Fin 3) : Disjoint (compBody 0) (compBody k.succ) := by
  rw [Set.disjoint_left]
  intro x hs0 hpk
  change phi0 (x - 0) ≤ 1 at hs0; rw [sub_zero] at hs0
  rw [compBody_pil k] at hpk
  have hrng : (Set.range fun r => vE (pilVert k r)) =
      {vE (pilVert k 0), vE (pilVert k 1), vE (pilVert k 2), vE (pilVert k 3)} := by
    ext y; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
      by rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
  rw [hrng] at hpk
  obtain ⟨w0, w1, w2, w3, g0, g1, g2, g3, gs, gx⟩ := orientR_of_mem_conv4 hpk
  have hz0 : fL 0 x ≤ 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hs0
  have hz1 : fL 1 x ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hs0
  have c_eq : ∀ m : Fin 3, x.ofLp m = w0 * (vE (pilVert k 0)).ofLp m +
      w1 * (vE (pilVert k 1)).ofLp m + w2 * (vE (pilVert k 2)).ofLp m +
      w3 * (vE (pilVert k 3)).ofLp m := fun m => by rw [gx]; simp [smul_eq_mul]
  have e0 := c_eq 0; have e1 := c_eq 1; have e2 := c_eq 2
  fin_cases k
  · have hm : min (fL 2 x) (fL 5 x) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hs0
    simp only [fL, fNum, fDen, min_le_iff] at hz0 hz1 hm; dsimp at hz0 hz1 hm
    simp only [vE, pilVert, vertZ, toE3] at e0 e1 e2; dsimp at e0 e1 e2
    norm_num at hz0 hz1 hm e0 e1 e2; rcases hm with hm | hm <;> linarith
  · have hm : min (fL 3 x) (fL 6 x) ≤ 1 :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs0
    simp only [fL, fNum, fDen, min_le_iff] at hz0 hz1 hm; dsimp at hz0 hz1 hm
    simp only [vE, pilVert, vertZ, toE3] at e0 e1 e2; dsimp at e0 e1 e2
    norm_num at hz0 hz1 hm e0 e1 e2; rcases hm with hm | hm <;> linarith
  · have hm : min (fL 4 x) (fL 7 x) ≤ 1 :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs0
    simp only [fL, fNum, fDen, min_le_iff] at hz0 hz1 hm; dsimp at hz0 hz1 hm
    simp only [vE, pilVert, vertZ, toE3] at e0 e1 e2; dsimp at e0 e1 e2
    norm_num at hz0 hz1 hm e0 e1 e2; rcases hm with hm | hm <;> linarith

theorem pil_pil_disjoint {k1 k2 : Fin 3} (hk : k1 ≠ k2) :
    Disjoint (compBody k1.succ) (compBody k2.succ) := by
  rw [Set.disjoint_left]
  intro x hp1 hp2
  rw [compBody_pil k1] at hp1; rw [compBody_pil k2] at hp2
  let L : E3 → ℝ := fun y => (qZ k1).1 * y.ofLp 0 + (qZ k1).2.1 * y.ofLp 1
  have hpos : 1 ≤ L x := by
    refine convexHull_min (t := {y | 1 ≤ L y}) ?_ ?_ hp1
    · rintro _ ⟨r, rfl⟩
      fin_cases k1 <;> fin_cases r <;>
        (simp only [L, qZ, vE, pilVert, vertZ, toE3]; dsimp; norm_num)
    · intro y hy z hz a b ha hb hab
      show 1 ≤ L (a • y + b • z)
      have : L (a • y + b • z) = a * L y + b * L z := by simp [L, smul_eq_mul]; ring
      rw [this]; nlinarith [show 1 ≤ L y from hy, show 1 ≤ L z from hz]
  have hneg : L x ≤ -1 := by
    refine convexHull_min (t := {y | L y ≤ -1}) ?_ ?_ hp2
    · rintro _ ⟨r, rfl⟩
      fin_cases k1 <;> fin_cases k2 <;> first | contradiction |
        (fin_cases r <;> (simp only [L, qZ, vE, pilVert, vertZ, toE3]; dsimp; norm_num))
    · intro y hy z hz a b ha hb hab
      show L (a • y + b • z) ≤ -1
      have : L (a • y + b • z) = a * L y + b * L z := by simp [L, smul_eq_mul]; ring
      rw [this]; nlinarith [show L y ≤ -1 from hy, show L z ≤ -1 from hz]
  linarith

theorem compBody_disjoint {c1 c2 : Fin 4} (hne : c1 ≠ c2) :
    Disjoint (compBody c1) (compBody c2) := by
  by_cases h1 : c1 = 0
  · subst h1; obtain ⟨k2, rfl⟩ := Fin.eq_succ_of_ne_zero hne.symm; exact s0_pil_disjoint k2
  · obtain ⟨k1, rfl⟩ := Fin.eq_succ_of_ne_zero h1
    by_cases h2 : c2 = 0
    · subst h2; exact (s0_pil_disjoint k1).symm
    · obtain ⟨k2, rfl⟩ := Fin.eq_succ_of_ne_zero h2
      exact pil_pil_disjoint fun e => hne (e ▸ rfl)

def polyS : Set E3 := ⋃ c : Fin 4, compBody c

theorem isClosed_comp (c : Fin 4) : IsClosed (compBody c) :=
  (starGauge_comp c).isClosed_body (compCtr c)

theorem isCompact_polyS : IsCompact polyS :=
  isCompact_iUnion fun c => (starGauge_comp c).isCompact_body (compCtr c)

theorem interior_polyS : interior polyS = ⋃ c : Fin 4, interior (compBody c) := by
  refine Subset.antisymm (fun x hx => ?_)
    (iUnion_subset fun c => interior_mono (subset_iUnion compBody c))
  obtain ⟨c, hxc⟩ := mem_iUnion.mp (interior_subset hx)
  refine mem_iUnion.mpr ⟨c, ?_⟩
  let O : Set E3 := interior polyS ∩ (⋃ d ∈ (univ.erase c : Finset (Fin 4)), compBody d)ᶜ
  have hOopen : IsOpen O := isOpen_interior.inter
    (isClosed_biUnion_finset fun d _ => isClosed_comp d).isOpen_compl
  have hxO : x ∈ O := ⟨hx, fun hmem => by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hmem
    exact Set.disjoint_left.mp (compBody_disjoint (Finset.ne_of_mem_erase hd).symm) hxc hxd⟩
  refine mem_interior.mpr ⟨O, fun y ⟨hy1, hy2⟩ => ?_, hOopen, hxO⟩
  obtain ⟨d, hyd⟩ := mem_iUnion.mp (interior_subset hy1)
  by_cases hdc : d = c
  · exact hdc ▸ hyd
  · exact (hy2 (mem_iUnion₂.mpr ⟨d, mem_erase.mpr ⟨hdc, Finset.mem_univ d⟩, hyd⟩)).elim

theorem zero_mem_interior_S0 : (0 : E3) ∈ interior (compBody 0) := by
  rw [compBody, (starGauge_comp 0).interior_body]
  show phi0 (0 - 0) < 1; rw [sub_zero, starGauge_phi0.zero_val]; norm_num

theorem interior_polyS_nonempty : (interior polyS).Nonempty :=
  ⟨0, interior_polyS ▸ mem_iUnion.mpr ⟨0, zero_mem_interior_S0⟩⟩

theorem polyS_eq_closure_interior : polyS = closure (interior polyS) := by
  rw [interior_polyS, closure_iUnion_of_finite]
  simp only [polyS, compBody, (starGauge_comp _).closure_interior_body]

theorem frontier_polyS : frontier polyS = ⋃ c : Fin 4, compFront c := by
  rw [frontier, isCompact_polyS.isClosed.closure_eq, interior_polyS]
  ext x; change x ∈ polyS ∧ x ∉ ⋃ c, interior (compBody c) ↔ x ∈ ⋃ c, compFront c
  simp only [polyS, mem_iUnion]
  constructor
  · rintro ⟨⟨c, hxc⟩, hni⟩
    have hfr : x ∈ frontier (compBody c) := ⟨subset_closure hxc, fun h => hni ⟨c, h⟩⟩
    rw [compBody, (starGauge_comp c).frontier_body] at hfr
    exact ⟨c, hfr⟩
  · rintro ⟨c, hxc⟩
    have hfr : x ∈ frontier (compBody c) := by
      rwa [compBody, (starGauge_comp c).frontier_body]
    have hcb : x ∈ compBody c := (isClosed_comp c).closure_eq ▸ hfr.1
    refine ⟨⟨c, hcb⟩, ?_⟩
    rintro ⟨d, hxd⟩
    by_cases hdc : d = c
    · exact hfr.2 (hdc ▸ hxd)
    · exact Set.disjoint_left.mp (compBody_disjoint hdc) (interior_subset hxd) hcb

/-! ### 7. Simplicial complex `K` and 2-manifold chart structure -/

def allTri : Fin 20 → Fin 18 × Fin 18 × Fin 18 :=
  ![(0, 2, 1), (3, 4, 5), (0, 1, 4), (1, 2, 5), (2, 0, 3), (0, 4, 3), (1, 5, 4), (2, 3, 5),
    (7, 8, 9), (6, 8, 9), (6, 7, 9), (6, 7, 8),
    (11, 12, 13), (10, 12, 13), (10, 11, 13), (10, 11, 12),
    (15, 16, 17), (14, 16, 17), (14, 15, 17), (14, 15, 16)]

def triComp (i : Fin 20) : Fin 4 :=
  if i.1 < 8 then 0 else if i.1 < 12 then 1 else if i.1 < 16 then 2 else 3

def facetIdx (i : Fin 20) : Finset (Fin 18) := triSet (allTri i)

def faceIdxSet : Finset (Finset (Fin 18)) :=
  (univ : Finset (Fin 20)).biUnion fun i => (facetIdx i).powerset.filter (·.Nonempty)

noncomputable def faceFinset : Finset (Finset E3) := faceIdxSet.image fun s => s.image vE

def sepZ (i j : Fin 8) : Z3 :=
  match i.1, j.1 with
  | 0, 1 => (-4, -5, -5)   | 0, 2 => (-17, -30, -17) | 0, 3 => (2, 0, -1)
  | 0, 4 => (-17, 30, -17) | 0, 5 => (-1, 0, -1)     | 0, 6 => (15, -10, -16)
  | 0, 7 => (-3, 10, -7)   | 1, 2 => (5, -13, 8)     | 1, 3 => (-1, 5, 5)
  | 1, 4 => (-5, -5, 7)    | 1, 5 => (15, -55, 28)   | 1, 6 => (10, 10, 7)
  | 1, 7 => (-55, 15, 28)  | 2, 3 => (88, 140, 75)   | 2, 4 => (-1, 2, -1)
  | 2, 5 => (-5, 1, -5)    | 2, 6 => (440, 580, 273) | 2, 7 => (-2, 5, -3)
  | 3, 4 => (-83, 10, 33)  | 3, 5 => (-4, -5, -3)    | 3, 6 => (8, -20, -21)
  | 3, 7 => (-144, 20, 55) | 4, 5 => (7, -17, 7)     | 4, 6 => (4, -1, -2)
  | 4, 7 => (30, 40, -49)  | 5, 6 => (45, 55, 29)    | 5, 7 => (-5, 15, -7)
  | 6, 7 => (-21, 5, 10)   | _, _ => (0, 0, 0)

theorem sepZ_valid :
    ∀ i j : Fin 8, i < j →
      (∀ u ∈ triSet (schTri i) ∩ triSet (schTri j), dotZ (sepZ i j) (vertZ u) = 0) ∧
      (∀ u ∈ triSet (schTri i) \ triSet (schTri j), 0 < dotZ (sepZ i j) (vertZ u)) ∧
      (∀ u ∈ triSet (schTri j) \ triSet (schTri i), dotZ (sepZ i j) (vertZ u) < 0) := by
  decide

noncomputable def dotLin (n : Z3) : E3 →ₗ[ℝ] ℝ where
  toFun x := n.1 * x.ofLp 0 + n.2.1 * x.ofLp 1 + n.2.2 * x.ofLp 2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp [smul_eq_mul]; ring

theorem conv_inter_of_lin_sep {s1 s2 : Finset E3} (L : E3 →ₗ[ℝ] ℝ)
    (h0 : ∀ x ∈ s1 ∩ s2, L x = 0)
    (h1 : ∀ x ∈ s1 \ s2, 0 < L x)
    (h2 : ∀ x ∈ s2 \ s1, L x < 0) :
    convexHull ℝ (s1 : Set E3) ∩ convexHull ℝ (s2 : Set E3) ⊆
      convexHull ℝ ((s1 ∩ s2 : Finset E3) : Set E3) := by
  rintro x ⟨hx1, hx2⟩
  have hs1 : ∀ y ∈ s1, 0 ≤ L y := fun y hy =>
    if h : y ∈ s2 then (h0 y (mem_inter.mpr ⟨hy, h⟩)).ge else (h1 y (mem_sdiff.mpr ⟨hy, h⟩)).le
  have hs2 : ∀ y ∈ s2, L y ≤ 0 := fun y hy =>
    if h : y ∈ s1 then (h0 y (mem_inter.mpr ⟨h, hy⟩)).le else (h2 y (mem_sdiff.mpr ⟨hy, h⟩)).le
  have hLx_le : L x ≤ 0 :=
    convexHull_min (t := {y | L y ≤ 0}) (fun y hy => hs2 y hy)
      (fun y hy z hz a b ha hb _ => by
        show L (a • y + b • z) ≤ 0; rw [map_add, map_smul, map_smul]
        simp only [smul_eq_mul]; nlinarith [show L y ≤ 0 from hy, show L z ≤ 0 from hz]) hx2
  rw [Finset.convexHull_eq] at hx1
  rcases hx1 with ⟨w, hw0, hw1, hcm⟩
  have hsumL : ∑ y ∈ s1, w y * L y = L x := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]; simp [map_smul, smul_eq_mul]
  have hnn : ∀ y ∈ s1, 0 ≤ w y * L y := fun y hy => mul_nonneg (hw0 y hy) (hs1 y hy)
  have hall0 : ∀ y ∈ s1, w y * L y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm (hsumL ▸ hLx_le) (Finset.sum_nonneg hnn))
  have hw_out : ∀ y ∈ s1, y ∉ s2 → w y = 0 := fun y hy1 hy2 =>
    (mul_eq_zero.mp (hall0 y hy1)).resolve_right (h1 y (mem_sdiff.mpr ⟨hy1, hy2⟩)).ne'
  rw [Finset.coe_inter, ← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]
  have hsub_sum : ∑ y ∈ s1 ∩ s2, w y = 1 := by
    rw [← hw1]; exact Finset.sum_subset Finset.inter_subset_left fun y hy hni =>
      hw_out y hy fun hy2 => hni (Finset.mem_inter.mpr ⟨hy, hy2⟩)
  rw [← Finset.sum_subset Finset.inter_subset_left fun y hy hni => by
    rw [hw_out y hy fun hy2 => hni (Finset.mem_inter.mpr ⟨hy, hy2⟩), zero_smul]]
  have hm := (convex_convexHull ℝ ((s1 : Set E3) ∩ s2)).centerMass_mem
    (t := s1 ∩ s2) (w := w) (z := id) (fun y hy => hw0 y (mem_of_mem_inter_left hy))
    (by linarith) (fun y hy => subset_convexHull ℝ _ (by simpa using hy))
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsub_sum] at hm

theorem pil_facet_mem :
    ∀ (i : Fin 20) (k : Fin 3), triComp i = k.succ →
      ∀ u ∈ facetIdx i, ∃ r : Fin 4, u = pilVert k r := by
  decide

theorem facetIdx_lt8 (i : Fin 20) (h : i.1 < 8) : facetIdx i = triSet (schTri ⟨i.1, h⟩) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem facet_subset_compBody (i : Fin 20) :
    convexHull ℝ (((facetIdx i).image vE : Finset E3) : Set E3) ⊆ compBody (triComp i) := by
  by_cases h8 : i.1 < 8
  · have hc : triComp i = 0 := by simp [triComp, h8]
    let j : Fin 8 := ⟨i.1, h8⟩
    have he : facetIdx i = triSet (schTri j) := facetIdx_lt8 i h8
    rw [hc, he]
    intro x hx; show phi0 (x - 0) ≤ 1; rw [sub_zero, phi0_eq_one_on_schTri j hx]
  · have hne : triComp i ≠ 0 := by simp [triComp, h8]; split_ifs <;> decide
    obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne
    rw [hk, compBody_pil k]
    refine convexHull_mono fun y hy => ?_
    simp only [coe_image, Set.mem_image, mem_coe] at hy
    rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨r, rfl⟩ := pil_facet_mem i k hk u hu
    exact ⟨r, rfl⟩

theorem affIndep4_of_orient_ne {b : Fin 4 → E3}
    (hT : orientR (b 0) (b 1) (b 2) (b 3) ≠ 0) : AffineIndependent ℝ b := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4), linearIndependent_iff']
  intro s g hg i hi
  let w : Fin 3 → ℝ := fun m =>
    let jm : {x : Fin 4 // x ≠ 0} := ⟨m.succ, Fin.succ_ne_zero m⟩
    if jm ∈ s then g jm else 0
  have hsum : w 0 • (b 1 - b 0) + w 1 • (b 2 - b 0) + w 2 • (b 3 - b 0) = 0 := by
    have h4 : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff]; omega
    have : ∑ x ∈ s, g x • (b x.1 - b 0) =
        ∑ x : {x : Fin 4 // x ≠ 0}, (if x ∈ s then g x else 0) • (b x.1 - b 0) := by
      calc ∑ x ∈ s, g x • (b x.1 - b 0)
          = ∑ x ∈ s, (if x ∈ s then g x else 0) • (b x.1 - b 0) :=
            Finset.sum_congr rfl fun x hx => by simp [hx]
        _ = ∑ x : {x : Fin 4 // x ≠ 0}, (if x ∈ s then g x else 0) • (b x.1 - b 0) :=
            Fintype.sum_subset fun x hx => by by_contra hxs; simp [hxs] at hx
    change ∑ x ∈ s, g x • (b x.1 - b 0) = 0 at hg
    rw [← hg, this, h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, w, add_assoc]
    rfl
  let u : Fin 3 → E3 := ![b 1 - b 0, b 2 - b 0, b 3 - b 0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun m j => (u m).ofLp j
  have hdet : M.det ≠ 0 := by
    have : M.det = orientR (b 0) (b 1) (b 2) (b 3) := by
      rw [Matrix.det_fin_three]; simp only [M, Matrix.of_apply, u, orientR, detR]; dsimp; ring
    rwa [this]
  have hvec : Matrix.vecMul w M = 0 := by
    ext j
    have hj := congrArg (fun x : E3 => x.ofLp j) hsum
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Fin.sum_univ_three,
      Pi.zero_apply, u]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
    fin_cases j <;> (dsimp at hj ⊢; linarith)
  have hw0 : w = 0 := by
    by_contra hne; exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hne, hvec⟩)
  rcases i with ⟨iv, hiv⟩
  have hm : ∃ m : Fin 3, m.succ = iv := Fin.exists_succ_eq.mpr hiv
  rcases hm with ⟨m, rfl⟩
  have := congrFun hw0 m
  simpa [w, hi] using this

theorem affIndep_range {ι : Type*} {f : ι → E3} (hf : AffineIndependent ℝ f) :
    AffineIndependent ℝ (fun x : Set.range f => (x : E3)) := by
  classical
  let g : Set.range f → ι := fun x => x.2.choose
  have hg : ∀ x : Set.range f, f (g x) = x.1 := fun x => x.2.choose_spec
  have hginj : Function.Injective g := fun x y h => Subtype.ext (by rw [← hg x, ← hg y, h])
  have : (fun x : Set.range f => (x : E3)) = f ∘ g := funext fun x => (hg x).symm
  rw [this]; exact hf.comp_embedding ⟨g, hginj⟩

theorem pil_affIndep (k : Fin 3) :
    AffineIndependent ℝ (fun r : Fin 4 => vE (pilVert k r)) :=
  affIndep4_of_orient_ne (pil_orient_ne k)

theorem s0_tri_affIndep (j : Fin 8) :
    AffineIndependent ℝ (fun x : (triE3 (schTri j) : Set E3) => (x : E3)) := by
  let t := schTri j
  have hT : orientR (toE3 (0, 0, 0)) (vE t.1) (vE t.2.1) (vE t.2.2) ≠ 0 := by
    simp only [vE, orientR_toE3]
    have : orientZ (0, 0, 0) (vertZ (schTri j).1) (vertZ (schTri j).2.1)
        (vertZ (schTri j).2.2) ≠ 0 := by fin_cases j <;> decide
    exact_mod_cast this
  have h4 := affIndep4_of_orient_ne (b := ![toE3 (0, 0, 0), vE t.1, vE t.2.1, vE t.2.2]) hT
  refine (affIndep_range h4).mono ?_
  intro y hy; simp only [triE3, coe_image, Set.mem_image, mem_coe] at hy
  rcases hy with ⟨u, hu, rfl⟩
  simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem affIndep_conv_inter {T : Set E3} {A B : Finset E3}
    (hT : AffineIndependent ℝ (fun x : T => (x : E3))) (hA : (A : Set E3) ⊆ T) (hB : (B : Set E3) ⊆ T) :
    convexHull ℝ (A : Set E3) ∩ convexHull ℝ (B : Set E3) ⊆ convexHull ℝ ((A : Set E3) ∩ B) := by
  classical
  have hU : AffineIndependent ℝ (fun x : ((A ∪ B : Finset E3) : Set E3) => (x : E3)) :=
    hT.mono (by rw [Finset.coe_union]; exact Set.union_subset hA hB)
  exact (hU.convexHull_inter Finset.subset_union_left Finset.subset_union_right).superset

theorem mem_faceFinset_iff {f : Finset E3} :
    f ∈ (faceFinset : Set (Finset E3)) ↔
      ∃ (s : Finset (Fin 18)) (i : Fin 20), s ⊆ facetIdx i ∧ s.Nonempty ∧ s.image vE = f := by
  simp only [Finset.mem_coe, faceFinset, Finset.mem_image, faceIdxSet, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨s, ⟨i, h1, h2⟩, h3⟩ => ⟨s, i, h1, h2, h3⟩,
    fun ⟨s, i, h1, h2, h3⟩ => ⟨s, ⟨i, h1, h2⟩, h3⟩⟩

noncomputable def polyK : Geometry.SimplicialComplex ℝ E3 where
  faces := (faceFinset : Set (Finset E3))
  isRelLowerSet_faces := fun {f} hf => by
    classical
    obtain ⟨s, i, hsub, hne, rfl⟩ := mem_faceFinset_iff.mp hf
    refine ⟨hne.image vE, fun {g} hgf hgne => mem_faceFinset_iff.mpr ?_⟩
    refine ⟨s.filter fun u => vE u ∈ g, i, (filter_subset _ s).trans hsub, ?_, ?_⟩
    · obtain ⟨y, hyg⟩ := hgne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hgf hyg)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hyg⟩⟩
    · ext y; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨u, ⟨_, hy⟩, e⟩ => e ▸ hy,
        fun hy => let ⟨u, hu, e⟩ := Finset.mem_image.mp (hgf hy); ⟨u, ⟨hu, e ▸ hy⟩, e⟩⟩
  indep := fun {f} hf => by
    classical
    obtain ⟨s, i, hsub, _, rfl⟩ := mem_faceFinset_iff.mp hf
    by_cases h8 : i.1 < 8
    · let j : Fin 8 := ⟨i.1, h8⟩
      have he : facetIdx i = triSet (schTri j) := facetIdx_lt8 i h8
      exact (s0_tri_affIndep j).mono (by rw [triE3, ← he]; exact Finset.coe_subset.mpr (Finset.image_subset_image hsub))
    · have hne : triComp i ≠ 0 := by simp [triComp, h8]; split_ifs <;> decide
      obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne
      refine (affIndep_range (pil_affIndep k)).mono ?_
      intro y hy; simp only [coe_image, Set.mem_image, mem_coe] at hy
      rcases hy with ⟨u, hu, rfl⟩
      obtain ⟨r, rfl⟩ := pil_facet_mem i k hk u (hsub hu)
      exact ⟨r, rfl⟩
  inter_subset_convexHull := fun {f1 f2} hf1 hf2 => by
    classical
    obtain ⟨s1, i1, hs1, _, rfl⟩ := mem_faceFinset_iff.mp hf1
    obtain ⟨s2, i2, hs2, _, rfl⟩ := mem_faceFinset_iff.mp hf2
    by_cases hc : triComp i1 = triComp i2
    · by_cases h0 : triComp i1 = 0
      · have h8_1 : i1.1 < 8 := by simp [triComp] at h0; split_ifs at h0 <;> omega
        have h8_2 : i2.1 < 8 := by rw [hc] at h0; simp [triComp] at h0; split_ifs at h0 <;> omega
        let j1 : Fin 8 := ⟨i1.1, h8_1⟩; let j2 : Fin 8 := ⟨i2.1, h8_2⟩
        have e1 : facetIdx i1 = triSet (schTri j1) := facetIdx_lt8 i1 h8_1
        have e2 : facetIdx i2 = triSet (schTri j2) := facetIdx_lt8 i2 h8_2
        have sep_lt : ∀ a b : Fin 8, a < b →
            convexHull ℝ (triE3 (schTri a) : Set E3) ∩
              convexHull ℝ (triE3 (schTri b) : Set E3) ⊆
              convexHull ℝ ((triE3 (schTri a) ∩ triE3 (schTri b) : Finset E3) : Set E3) := by
          intro a b hab
          obtain ⟨g0, g1, g2⟩ := sepZ_valid a b hab
          refine conv_inter_of_lin_sep (dotLin (sepZ a b)) ?_ ?_ ?_
          · intro x hx; rw [triE3, triE3, ← Finset.image_inter _ _ vE_injective] at hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have : (dotZ (sepZ a b) (vertZ u) : ℝ) = 0 := by exact_mod_cast g0 u hu
            simpa [dotLin, dotZ, vE, toE3] using this
          · intro x hx; rw [triE3, triE3, ← Finset.image_sdiff _ _ vE_injective] at hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have : (0 : ℝ) < dotZ (sepZ a b) (vertZ u) := by exact_mod_cast g1 u hu
            simpa [dotLin, dotZ, vE, toE3] using this
          · intro x hx; rw [triE3, triE3, ← Finset.image_sdiff _ _ vE_injective] at hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have : (dotZ (sepZ a b) (vertZ u) : ℝ) < 0 := by exact_mod_cast g2 u hu
            simpa [dotLin, dotZ, vE, toE3] using this
        have hfac : convexHull ℝ (triE3 (schTri j1) : Set E3) ∩
            convexHull ℝ (triE3 (schTri j2) : Set E3) ⊆
            convexHull ℝ ((triE3 (schTri j1) : Set E3) ∩ triE3 (schTri j2)) := by
          rcases lt_trichotomy j1 j2 with hlt | heq | hgt
          · simpa [Finset.coe_inter] using sep_lt j1 j2 hlt
          · rw [heq, Set.inter_self, Set.inter_self]
          · intro x ⟨a, b⟩
            simpa [Finset.coe_inter, Set.inter_comm] using sep_lt j2 j1 hgt ⟨b, a⟩
        have hsub1 : ((s1.image vE : Finset E3) : Set E3) ⊆ triE3 (schTri j1) := by
          rw [triE3, ← e1]; exact Finset.coe_subset.mpr (Finset.image_subset_image hs1)
        have hsub2 : ((s2.image vE : Finset E3) : Set E3) ⊆ triE3 (schTri j2) := by
          rw [triE3, ← e2]; exact Finset.coe_subset.mpr (Finset.image_subset_image hs2)
        intro x ⟨hx1, hx2⟩
        have hx12 := hfac ⟨convexHull_mono hsub1 hx1, convexHull_mono hsub2 hx2⟩
        have hxs1 : x ∈ convexHull ℝ (((s1.image vE ∩ triE3 (schTri j2) : Finset E3) : Set E3)) := by
          rw [← Finset.coe_inter] at hx12
          have := affIndep_conv_inter (A := s1.image vE) (B := triE3 (schTri j1) ∩ triE3 (schTri j2))
            (s0_tri_affIndep j1) hsub1 (by rw [Finset.coe_inter]; exact Set.inter_subset_left) ⟨hx1, hx12⟩
          rw [Finset.coe_inter, ← Set.inter_assoc, Set.inter_eq_self_of_subset_left hsub1,
            ← Finset.coe_inter] at this
          exact this
        have := affIndep_conv_inter (A := s1.image vE ∩ triE3 (schTri j2)) (B := s2.image vE)
          (s0_tri_affIndep j2) (by rw [Finset.coe_inter]; exact Set.inter_subset_right) hsub2 ⟨hxs1, hx2⟩
        rwa [Finset.coe_inter, Set.inter_assoc, Set.inter_eq_right.mpr hsub2] at this
      · obtain ⟨k, hk1⟩ := Fin.eq_succ_of_ne_zero h0
        have hk2 : triComp i2 = k.succ := hc ▸ hk1
        have hsub1 : ((s1.image vE : Finset E3) : Set E3) ⊆ Set.range fun r => vE (pilVert k r) := by
          intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (show y ∈ Finset.image vE _ from hy)
          obtain ⟨r, rfl⟩ := pil_facet_mem i1 k hk1 u (hs1 hu); exact ⟨r, rfl⟩
        have hsub2 : ((s2.image vE : Finset E3) : Set E3) ⊆ Set.range fun r => vE (pilVert k r) := by
          intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (show y ∈ Finset.image vE _ from hy)
          obtain ⟨r, rfl⟩ := pil_facet_mem i2 k hk2 u (hs2 hu); exact ⟨r, rfl⟩
        exact affIndep_conv_inter (A := s1.image vE) (B := s2.image vE)
          (affIndep_range (pil_affIndep k)) hsub1 hsub2
    · intro x ⟨hx1, hx2⟩
      exact (Set.disjoint_left.mp (compBody_disjoint hc)
        (facet_subset_compBody i1 (convexHull_mono (Finset.image_subset_image hs1) hx1))
        (facet_subset_compBody i2 (convexHull_mono (Finset.image_subset_image hs2) hx2))).elim

theorem polyK_faces_finite : polyK.faces.Finite := Finset.finite_toSet faceFinset

theorem polyK_facets :
    polyK.facets = Set.range fun i : Fin 20 => (facetIdx i).image vE := by
  have hmax : ∀ i j : Fin 20, facetIdx i ⊆ facetIdx j → i = j := by decide
  have hne : ∀ i : Fin 20, (facetIdx i).Nonempty := by decide
  ext f; simp only [Geometry.SimplicialComplex.mem_facets, show polyK.faces = (faceFinset : Set _) from rfl,
    mem_faceFinset_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨s, i, hsi, _, rfl⟩, htop⟩
    exact ⟨i, (@htop ((facetIdx i).image vE) ⟨facetIdx i, i, Finset.Subset.refl _, hne i, rfl⟩ (Finset.image_subset_image hsi)).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨facetIdx i, i, Finset.Subset.refl _, hne i, rfl⟩, ?_⟩
    rintro _ ⟨t, j, htj, _, rfl⟩ hsub
    rw [← hmax i j (((Finset.image_subset_image_iff vE_injective).mp hsub).trans htj)] at htj
    exact Subset.antisymm hsub (Finset.image_subset_image htj)

theorem polyK_facets_card : ∀ s ∈ polyK.facets, s.card = 3 := by
  have hc : ∀ i : Fin 20, (facetIdx i).card = 3 := by decide
  rw [polyK_facets]; rintro _ ⟨i, rfl⟩
  rw [Finset.card_image_of_injective _ vE_injective, hc i]

theorem polyK_edges_ncard :
    ∀ e ∈ polyK.faces, e.card = 2 → {s ∈ polyK.facets | e ⊆ s}.ncard = 2 := by
  have hedge : ∀ (j : Fin 20) (a b : Fin 18), a < b → a ∈ facetIdx j → b ∈ facetIdx j →
      ((Finset.univ : Finset (Fin 20)).filter fun i => a ∈ facetIdx i ∧ b ∈ facetIdx i).card = 2 := by
    decide
  have hfinj : ∀ i1 i2 : Fin 20, facetIdx i1 = facetIdx i2 → i1 = i2 := by decide
  intro e he hcard
  obtain ⟨s, j, hsj, _, rfl⟩ := mem_faceFinset_iff.mp he
  rw [Finset.card_image_of_injective _ vE_injective] at hcard
  have hset : {f ∈ polyK.facets | s.image vE ⊆ f} =
      (((univ : Finset (Fin 20)).filter fun i => s ⊆ facetIdx i).image
        fun i => (facetIdx i).image vE : Finset (Finset E3)) := by
    ext f; simp only [polyK_facets, Set.mem_range, mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨⟨i, e⟩, hsub⟩ => ⟨i, (Finset.image_subset_image_iff vE_injective).mp (e ▸ hsub), e⟩,
      fun ⟨i, hsub, e⟩ => ⟨⟨i, e⟩, e ▸ Finset.image_subset_image hsub⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have hlt_or : a < b ∨ b < a := lt_or_gt_of_ne hab
    have hpair : ∀ u v : Fin 18, u < v → ({u, v} : Finset (Fin 18)) ⊆ facetIdx j →
        ((Finset.univ : Finset (Fin 20)).filter fun i => ({u, v} : Finset (Fin 18)) ⊆ facetIdx i).card = 2 := by
      intro u v huv hsub
      have heq : (Finset.univ.filter fun i : Fin 20 => ({u, v} : Finset (Fin 18)) ⊆ facetIdx i) =
          (Finset.univ.filter fun i : Fin 20 => u ∈ facetIdx i ∧ v ∈ facetIdx i) := by
        ext i; simp [Finset.insert_subset_iff]
      rw [heq]
      exact hedge j u v huv (hsub (by simp)) (hsub (by simp))
    rcases hlt_or with h | h
    · exact hpair a b h hsj
    · rw [Finset.pair_comm] at hsj ⊢; exact hpair b a h hsj
  · exact fun _ _ h => hfinj _ _ (Finset.image_injective vE_injective h)

theorem polyK_vertices_subset : polyK.vertices ⊆ Set.range vE := by
  intro x hx
  rw [Geometry.SimplicialComplex.mem_vertices] at hx
  simp only [polyK, mem_coe, faceFinset, Finset.mem_image] at hx
  rcases hx with ⟨s, _, he⟩
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (he ▸ mem_singleton_self x)
  exact ⟨u, rfl⟩

theorem frontier_eq_space : frontier polyS = polyK.space := by
  have hpil_set : ∀ (k : Fin 3) (r : Fin 4),
      ((fun m => vE (pilVert k m)) '' ({r}ᶜ : Set (Fin 4))) =
        (((facetIdx ⟨8 + 4 * k.1 + r.1, by omega⟩).image vE : Finset E3) : Set E3) := by
    intro k r
    have hidx : (univ.erase r).image (pilVert k) = facetIdx ⟨8 + 4 * k.1 + r.1, by omega⟩ := by
      fin_cases k <;> fin_cases r <;> decide
    rw [← hidx, Finset.image_image, coe_image]
    ext y; simp [mem_compl_iff]
  have hfr : frontier polyS =
      ⋃ i : Fin 20, convexHull ℝ (((facetIdx i).image vE : Finset E3) : Set E3) := by
    rw [frontier_polyS]
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨c, hxc⟩
      refine Fin.cases ?_ ?_ c hxc
      · intro h0
        change phi0 (x - 0) = 1 at h0; rw [sub_zero, phi0_eq_one_iff] at h0
        rcases h0 with ⟨j, hxj⟩
        exact ⟨⟨j.1, by omega⟩, by fin_cases j <;> exact hxj⟩
      · intro k hk
        rw [compFront_pil k, mem_iUnion] at hk
        rcases hk with ⟨r, hxr⟩
        rw [hpil_set k r] at hxr
        exact ⟨⟨8 + 4 * k.1 + r.1, by omega⟩, hxr⟩
    · rintro ⟨i, hxi⟩
      by_cases h8 : i.1 < 8
      · refine ⟨0, ?_⟩
        change phi0 (x - 0) = 1; rw [sub_zero, phi0_eq_one_iff]
        exact ⟨⟨i.1, h8⟩, by simpa [triE3, facetIdx_lt8 i h8] using hxi⟩
      · let k : Fin 3 := ⟨(i.1 - 8) / 4, by omega⟩
        let r : Fin 4 := ⟨(i.1 - 8) % 4, by omega⟩
        refine ⟨k.succ, ?_⟩
        rw [compFront_pil k, mem_iUnion]
        refine ⟨r, ?_⟩
        rw [hpil_set k r]
        have hi : (⟨8 + 4 * k.1 + r.1, by omega⟩ : Fin 20) = i := by ext; dsimp [k, r]; omega
        rwa [hi]
  have hne : ∀ i : Fin 20, (facetIdx i).Nonempty := by decide
  rw [hfr, Geometry.SimplicialComplex.space]
  refine Subset.antisymm ?_ ?_
  · refine Set.iUnion_subset fun i => Set.subset_biUnion_of_mem
      (u := fun s : Finset E3 => convexHull ℝ (s : Set E3))
      (mem_faceFinset_iff.mpr ⟨facetIdx i, i, Finset.Subset.refl _, hne i, rfl⟩)
  · refine Set.iUnion₂_subset fun f hf => ?_
    obtain ⟨s, i, hsi, _, rfl⟩ := mem_faceFinset_iff.mp hf
    exact (convexHull_mono (Finset.image_subset_image hsi)).trans
      (Set.subset_iUnion (fun k : Fin 20 => convexHull ℝ (((facetIdx k).image vE : Finset E3) : Set E3)) i)

noncomputable def prodFinCharted {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] (n : ℕ) : ChartedSpace H (Fin n × X) :=
  let lift (c : Fin n) (e : OpenPartialHomeomorph X H) : OpenPartialHomeomorph (Fin n × X) H := {
    toFun := fun p => e p.2
    invFun := fun y => (c, e.symm y)
    source := {c} ×ˢ e.source
    target := e.target
    map_source' := fun _ hp => e.map_source hp.2
    map_target' := fun _ hy => ⟨mem_singleton c, e.map_target hy⟩
    left_inv' := fun ⟨c', x⟩ hp => by
      have hc : c' = c := hp.1; subst hc; exact Prod.ext rfl (e.left_inv hp.2)
    right_inv' := fun _ hy => e.right_inv hy
    open_source := (isOpen_discrete {c}).prod e.open_source
    open_target := e.open_target
    continuousOn_toFun := e.continuousOn.comp continuous_snd.continuousOn fun _ hp => hp.2
    continuousOn_invFun := (Continuous.prodMk_right c).continuousOn.comp e.continuousOn_symm
      fun _ _ => Set.mem_univ _
  }
  { atlas := {f | ∃ (c : Fin n) (e : OpenPartialHomeomorph X H), e ∈ atlas H X ∧ f = lift c e}
    chartAt := fun p => lift p.1 (chartAt H p.2)
    mem_chart_source := fun p => ⟨mem_singleton p.1, mem_chart_source H p.2⟩
    chart_mem_atlas := fun p => ⟨p.1, chartAt H p.2, chart_mem_atlas H p.2, rfl⟩ }

theorem polyK_charted : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) polyK.space) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  let Sph := Metric.sphere (0 : E3) 1
  let hSph : ∀ c : Fin 4, compFront c ≃ₜ Sph :=
    fun c => (starGauge_comp c).frontierHomeoSphere (compCtr c)
  have hsub : ∀ c : Fin 4, compFront c ⊆ polyK.space := fun c => by
    rw [← frontier_eq_space, frontier_polyS]; exact subset_iUnion compFront c
  have hdisj : ∀ {c1 c2 : Fin 4}, c1 ≠ c2 → Disjoint (compFront c1) (compFront c2) :=
    fun hne => (compBody_disjoint hne).mono (fun _ hx => le_of_eq hx) (fun _ hx => le_of_eq hx)
  let g : Fin 4 × Sph → polyK.space := fun p =>
    ⟨((hSph p.1).symm p.2).1, hsub p.1 ((hSph p.1).symm p.2).2⟩
  have hcont : Continuous g := continuous_prod_of_discrete_left.mpr fun c =>
    Continuous.subtype_mk (continuous_subtype_val.comp (hSph c).symm.continuous) _
  have hbij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c1, u1⟩ ⟨c2, u2⟩ heq
      have hval : ((hSph c1).symm u1).1 = ((hSph c2).symm u2).1 := congrArg Subtype.val heq
      have hc : c1 = c2 := by_contra fun hne =>
        Set.disjoint_left.mp (hdisj hne) ((hSph c1).symm u1).2 (hval ▸ ((hSph c2).symm u2).2)
      subst hc
      exact Prod.ext rfl ((hSph c1).symm.injective (Subtype.ext hval))
    · rintro ⟨x, hx⟩
      rw [← frontier_eq_space, frontier_polyS, mem_iUnion] at hx
      rcases hx with ⟨c, hxc⟩
      refine ⟨(c, hSph c ⟨x, hxc⟩), Subtype.ext ?_⟩
      change ((hSph c).symm (hSph c ⟨x, hxc⟩)).1 = x
      rw [(hSph c).symm_apply_apply]
  let homeo : (Fin 4 × Sph) ≃ₜ polyK.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hcont
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Fin 4 × Sph) := prodFinCharted 4
  exact ⟨homeo.chartedSpace⟩

/-! ### 8. Proof that `polyS` admits no signed tetrahedral decomposition on `polyK.vertices` -/

theorem q_not_mem_polyS (k : Fin 3) : toE3 (qZ k) ∉ polyS := by
  simp only [polyS, mem_iUnion, not_exists]
  refine Fin.cases ?_ ?_
  · show ¬ phi0 (toE3 (qZ k) - 0) ≤ 1
    rw [sub_zero]; apply not_le_of_gt
    fin_cases k
    · exact lt_of_lt_of_le (by simp [fL, fNum, fDen, qZ, toE3]; norm_num :
        (1 : ℝ) < min (fL 2 (toE3 (qZ 0))) (fL 5 (toE3 (qZ 0))))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact lt_of_lt_of_le (by simp [fL, fNum, fDen, qZ, toE3]; norm_num :
        (1 : ℝ) < min (fL 3 (toE3 (qZ 1))) (fL 6 (toE3 (qZ 1))))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact lt_of_lt_of_le (by simp [fL, fNum, fDen, qZ, toE3]; norm_num :
        (1 : ℝ) < min (fL 4 (toE3 (qZ 2))) (fL 7 (toE3 (qZ 2))))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · intro j h
    rw [compBody_pil j] at h
    have hrng : (Set.range fun r => vE (pilVert j r)) =
        {toE3 (vertZ (pilVert j 0)), toE3 (vertZ (pilVert j 1)),
         toE3 (vertZ (pilVert j 2)), toE3 (vertZ (pilVert j 3))} := by
      ext y; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff, vE]
      exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
        by rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
    rw [hrng] at h
    have haff : AffineIndependent ℝ
        ![toE3 (vertZ (pilVert j 0)), toE3 (vertZ (pilVert j 1)),
          toE3 (vertZ (pilVert j 2)), toE3 (vertZ (pilVert j 3))] := by
      convert pil_affIndep j using 1; ext r; fin_cases r <;> rfl
    have hc := inClosedTetZ_of_mem_conv4 haff h
    have hfalse : inClosedTetZ (qZ k) (vertZ (pilVert j 0)) (vertZ (pilVert j 1))
        (vertZ (pilVert j 2)) (vertZ (pilVert j 3)) = false := by
      fin_cases k <;> fin_cases j <;> decide
    rw [hfalse] at hc; cases hc

theorem ctr_mem_interior_polyS (k : Fin 3) : toE3 (ctrZ k) ∈ interior polyS := by
  rw [interior_polyS]; refine mem_iUnion.mpr ⟨k.succ, ?_⟩
  rw [compBody, (starGauge_comp k.succ).interior_body]
  have hc : compCtr k.succ = toE3 (ctrZ k) := by fin_cases k <;> rfl
  show compGauge k.succ (toE3 (ctrZ k) - compCtr k.succ) < 1
  rw [hc, sub_self, (starGauge_comp k.succ).zero_val]; norm_num

theorem extract_sorted4 {s : Finset E3} (hc : s.card = 4) (hV : (s : Set E3) ⊆ Set.range vE)
    (haff : AffineIndependent ℝ (fun x : s => (x : E3))) :
    ∃ i0 i1 i2 i3 : Fin 18, i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧
      (s : Set E3) = {vE i0, vE i1, vE i2, vE i3} ∧
      AffineIndependent ℝ ![toE3 (vertZ i0), toE3 (vertZ i1), toE3 (vertZ i2), toE3 (vertZ i3)] := by
  let idx : Finset (Fin 18) := univ.filter fun i => vE i ∈ s
  have himg : idx.image vE = s := by
    ext y; simp only [idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => let ⟨i, e⟩ := hV hy; ⟨i, e ▸ hy, e⟩⟩
  have hci : idx.card = 4 := by
    rw [← Finset.card_image_of_injective idx vE_injective, himg, hc]
  let e := idx.orderIsoOfFin hci
  refine ⟨(e 0).1, (e 1).1, (e 2).1, (e 3).1,
    e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide), ?_, ?_⟩
  · rw [← himg]; ext y
    simp only [coe_image, Set.mem_image, mem_coe, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨i, hi, hy⟩ => ?_, ?_⟩
    · subst hy
      let m : Fin 4 := e.symm ⟨i, hi⟩
      have hm : (e m).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rw [← hm]; rcases this with h' | h' | h' | h' <;> simp [h']
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(e 0).1, (e 0).2, rfl⟩
      · exact ⟨(e 1).1, (e 1).2, rfl⟩
      · exact ⟨(e 2).1, (e 2).2, rfl⟩
      · exact ⟨(e 3).1, (e 3).2, rfl⟩
  · let f : Fin 4 → s := fun m => ⟨vE (e m).1, himg ▸ Finset.mem_image_of_mem vE (e m).2⟩
    have hfinj : Function.Injective f := fun _ _ hm =>
      e.injective (Subtype.ext (vE_injective (congrArg Subtype.val hm)))
    convert haff.comp_embedding ⟨f, hfinj⟩ using 1
    ext m; fin_cases m <;> rfl

theorem fact3a_dec :
    ∀ (k : Fin 3) (i : Fin 18), 6 ≤ i.1 →
      let r : Z3 := (381 * (qZ k).1 + 19 * (vertZ i).1,
                     381 * (qZ k).2.1 + 19 * (vertZ i).2.1,
                     381 * (qZ k).2.2 + 19 * (vertZ i).2.2)
      dotZ (fNum 0) r < 400 * fDen 0 ∧
      dotZ (fNum 1) r < 400 * fDen 1 ∧
      (dotZ (fNum 2) r < 400 * fDen 2 ∨ dotZ (fNum 5) r < 400 * fDen 5) ∧
      (dotZ (fNum 3) r < 400 * fDen 3 ∨ dotZ (fNum 6) r < 400 * fDen 6) ∧
      (dotZ (fNum 4) r < 400 * fDen 4 ∨ dotZ (fNum 7) r < 400 * fDen 7) := by
  decide

theorem fact3a_point (k : Fin 3) (i : Fin 18) (hi : 6 ≤ i.1) :
    ((381 / 400 : ℝ) • toE3 (qZ k) + (19 / 400 : ℝ) • vE i) ∈ interior polyS := by
  rw [interior_polyS]; refine mem_iUnion.mpr ⟨0, ?_⟩
  rw [compBody, (starGauge_comp 0).interior_body]
  let rZ : Z3 := (381 * (qZ k).1 + 19 * (vertZ i).1,
                  381 * (qZ k).2.1 + 19 * (vertZ i).2.1,
                  381 * (qZ k).2.2 + 19 * (vertZ i).2.2)
  have hlt : ∀ m : Fin 8, dotZ (fNum m) rZ < 400 * fDen m →
      fL m ((381 / 400 : ℝ) • toE3 (qZ k) + (19 / 400 : ℝ) • vE i) < 1 := fun m hm => by
    have hd : (0 : ℝ) < fDen m := by exact_mod_cast schTri_fL_checks.1 m
    have hmR : (dotZ (fNum m) rZ : ℝ) < 400 * (fDen m : ℝ) := by exact_mod_cast hm
    rw [fL_linear, vE, fL_toE3, fL_toE3]
    have hdot : (381 / 400 : ℝ) * dotZ (fNum m) (qZ k) + (19 / 400 : ℝ) * dotZ (fNum m) (vertZ i) =
        (dotZ (fNum m) rZ : ℝ) / 400 := by simp [rZ, dotZ]; ring
    rw [div_lt_iff₀ hd |> Iff.symm] at hmR
    calc (381 / 400 : ℝ) * ((dotZ (fNum m) (qZ k) : ℝ) / fDen m) +
          (19 / 400 : ℝ) * ((dotZ (fNum m) (vertZ i) : ℝ) / fDen m)
        = ((381 / 400 : ℝ) * dotZ (fNum m) (qZ k) + (19 / 400 : ℝ) * dotZ (fNum m) (vertZ i)) / fDen m := by ring
      _ = (dotZ (fNum m) rZ : ℝ) / (400 * fDen m) := by rw [hdot]; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hm
  obtain ⟨c0, c1, c25, c36, c47⟩ := fact3a_dec k i hi
  show phi0 (_ - 0) < 1; rw [sub_zero]
  exact max_lt (max_lt (hlt 0 c0) (hlt 1 c1))
    (max_lt (c25.elim (fun h => (min_le_left _ _).trans_lt (hlt 2 h)) (fun h => (min_le_right _ _).trans_lt (hlt 5 h)))
      (max_lt (c36.elim (fun h => (min_le_left _ _).trans_lt (hlt 3 h)) (fun h => (min_le_right _ _).trans_lt (hlt 6 h)))
        (c47.elim (fun h => (min_le_left _ _).trans_lt (hlt 4 h)) (fun h => (min_le_right _ _).trans_lt (hlt 7 h)))))

theorem closure_interior_conv4 {a b c d : E3}
    (haff : AffineIndependent ℝ (![a, b, c, d] : Fin 4 → E3)) :
    convexHull ℝ ({a, b, c, d} : Set E3) ⊆
      closure (interior (convexHull ℝ ({a, b, c, d} : Set E3))) := by
  have htR := orientR_ne_zero_of_affIndep haff
  let m : E3 := (1 / 4 : ℝ) • (a + b + c + d)
  let s : ℝ := if 0 < orientR a b c d then 1 else -1
  have hst : 0 < s * orientR a b c d := by
    dsimp [s]; split_ifs with h
    · simp [h]
    · have : orientR a b c d < 0 := lt_of_le_of_ne (le_of_not_gt h) htR
      simp; linarith
  have eq4 : ∀ x : ℝ, x = (1 / 4) * orientR a b c d → 0 < s * x := fun x hx => by rw [hx]; linarith
  have hm : m ∈ interior (convexHull ℝ ({a, b, c, d} : Set E3)) :=
    mem_interior_conv4_of_orient (s := s)
      (eq4 _ (by dsimp [m]; unfold orientR detR; simp [smul_eq_mul]; ring))
      (eq4 _ (by dsimp [m]; unfold orientR detR; simp [smul_eq_mul]; ring))
      (eq4 _ (by dsimp [m]; unfold orientR detR; simp [smul_eq_mul]; ring))
      (eq4 _ (by dsimp [m]; unfold orientR detR; simp [smul_eq_mul]; ring))
  intro x hx
  rw [Convex.closure_interior_eq_closure_of_nonempty_interior (convex_convexHull ℝ _) ⟨m, hm⟩]
  exact subset_closure hx

end MO346231Disproof

open Set Finset OMA.S_mo_346231 MO346231Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346231.main) := by
  intro hmain
  obtain ⟨pos, neg, hpos, hneg, hSeq⟩ := hmain polyS polyK isCompact_polyS
    interior_polyS_nonempty polyS_eq_closure_interior polyK_faces_finite
    frontier_eq_space polyK_charted polyK_facets_card polyK_edges_ncard
  have isClosed_tu : ∀ F : Finset (Finset E3), IsClosed (tetrahedralUnion F) := fun F =>
    isClosed_biUnion_finset fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have h0S : (0 : E3) ∈ polyS :=
    interior_subset (interior_polyS ▸ mem_iUnion.mpr ⟨0, zero_mem_interior_S0⟩)
  have h0pos : (0 : E3) ∈ tetrahedralUnion pos :=
    ((isClosed_tu pos).closure_subset_iff.mpr Set.sdiff_subset) (hSeq ▸ h0S)
  obtain ⟨s, hs_mem, h0s⟩ := mem_iUnion₂.mp h0pos
  obtain ⟨hsc, hsV, hsaff⟩ := hpos s hs_mem
  obtain ⟨i0, i1, i2, i3, hi01, hi12, hi23, hseq, hiaff⟩ :=
    extract_sorted4 hsc (hsV.trans polyK_vertices_subset) hsaff
  have h0z : toE3 (0, 0, 0) ∈ convexHull ℝ ({toE3 (vertZ i0), toE3 (vertZ i1),
      toE3 (vertZ i2), toE3 (vertZ i3)} : Set E3) := by
    simpa [toE3, mkE3_zero, vE, hseq] using h0s
  obtain ⟨k, hqk_open⟩ := fact1_dec i0 i1 hi01 i2 hi12 i3 hi23
    (inClosedTetZ_of_mem_conv4 hiaff h0z)
  have hqk_int : toE3 (qZ k) ∈ interior (convexHull ℝ (s : Set E3)) := by
    rw [hseq]; exact mem_interior_conv4_of_inOpenTetZ hqk_open
  have hqk_neg : toE3 (qZ k) ∈ tetrahedralUnion neg := by_contra fun hnot =>
    q_not_mem_polyS k (hSeq ▸ subset_closure
      ⟨mem_iUnion₂.mpr ⟨s, hs_mem, interior_subset hqk_int⟩, hnot⟩)
  obtain ⟨t, ht_mem, hqkt⟩ := mem_iUnion₂.mp hqk_neg
  obtain ⟨htc, htV, htaff⟩ := hneg t ht_mem
  obtain ⟨j0, j1, j2, j3, hj01, hj12, hj23, hteq, hjaff⟩ :=
    extract_sorted4 htc (htV.trans polyK_vertices_subset) htaff
  have hmeet : (interior (convexHull ℝ (t : Set E3)) ∩ interior polyS).Nonempty := by
    by_cases hj3 : 6 ≤ j3.1
    · let r0 : E3 := (381 / 400 : ℝ) • toE3 (qZ k) + (19 / 400 : ℝ) • vE j3
      have hr0_S : r0 ∈ interior polyS := fact3a_point k j3 hj3
      have hj3_t : vE j3 ∈ convexHull ℝ (t : Set E3) :=
        subset_convexHull ℝ _ (by rw [hteq]; simp)
      have hr0_t : r0 ∈ convexHull ℝ (t : Set E3) :=
        (convex_convexHull ℝ (t : Set E3)) hqkt hj3_t (by norm_num) (by norm_num) (by norm_num)
      have hr0_cl : r0 ∈ closure (interior (convexHull ℝ (t : Set E3))) := by
        rw [hteq] at hr0_t ⊢; exact closure_interior_conv4 hjaff hr0_t
      obtain ⟨r, hrS, hrt⟩ := mem_closure_iff.mp hr0_cl (interior polyS) isOpen_interior hr0_S
      exact ⟨r, hrt, hrS⟩
    · let a0 : Fin 6 := ⟨j0.1, by omega⟩; let a1 : Fin 6 := ⟨j1.1, by omega⟩
      let a2 : Fin 6 := ⟨j2.1, by omega⟩; let a3 : Fin 6 := ⟨j3.1, by omega⟩
      have hc0 : a0.castAdd 12 = j0 := Fin.ext rfl
      have hc1 : a1.castAdd 12 = j1 := Fin.ext rfl
      have hc2 : a2.castAdd 12 = j2 := Fin.ext rfl
      have hc3 : a3.castAdd 12 = j3 := Fin.ext rfl
      have hcl : inClosedTetZ (qZ k) (vertZ (a0.castAdd 12)) (vertZ (a1.castAdd 12))
          (vertZ (a2.castAdd 12)) (vertZ (a3.castAdd 12)) = true := by
        rw [hc0, hc1, hc2, hc3]
        exact inClosedTetZ_of_mem_conv4 hjaff (by simpa [vE, hteq] using hqkt)
      rcases fact3b_dec k a0 a1 (show a0 < a1 from hj01) a2 (show a1 < a2 from hj12)
          a3 (show a2 < a3 from hj23) hcl with h0open | hcopen
      · rw [hc0, hc1, hc2, hc3] at h0open
        refine ⟨0, ?_, interior_polyS ▸ mem_iUnion.mpr ⟨0, zero_mem_interior_S0⟩⟩
        rw [hteq]; simpa [toE3, mkE3_zero, vE] using mem_interior_conv4_of_inOpenTetZ h0open
      · rw [hc0, hc1, hc2, hc3] at hcopen
        exact ⟨toE3 (ctrZ k), hteq ▸ mem_interior_conv4_of_inOpenTetZ hcopen,
          ctr_mem_interior_polyS k⟩
  obtain ⟨r, hrt, hrS⟩ := hmeet
  obtain ⟨y, hy_t, hy_diff⟩ := mem_closure_iff.mp (hSeq ▸ interior_subset hrS)
    (interior (convexHull ℝ (t : Set E3))) isOpen_interior hrt
  exact hy_diff.2 (mem_iUnion₂.mpr ⟨t, ht_mem, interior_subset hy_t⟩)
