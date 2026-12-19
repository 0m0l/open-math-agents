import OMAStatements.S_mo_26834

/-
Crux: grid_markov_geometry. Let n be the cardinality of Grid, let R be
gridCells : Fin n → Set Torus, let T be torusDiffeo and let μ be flat volume.
There exist ε δ : ℝ≥0∞ with 0 < δ, δ ≤ ε and ε < ⊤ such that, writing
S x = plaque T ε x and U x = plaque T.symm ε x, all of the following hold.
For every x y : Torus, if y belongs to plaque T (ε + ε) x and to
plaque T.symm (ε + ε) x, then x = y.
For every x y : Torus with edist x y < δ there is exactly one z : Torus
in S x ∩ U y.
The union of R j over j : Fin n is univ.
For every j : Fin n, R j is nonempty and closure (interior (R j)) = R j.
For every j : Fin n and every x y : Torus in R j, edist x y < δ and
S x ∩ U y ⊆ R j.
For every i j : Fin n with i ≠ j, the interiors of R i and R j are
disjoint and μ (R i ∩ R j) = 0.
For every i j : Fin n and x : Torus with x ∈ interior (R i) and
T x ∈ interior (R j), the two Markov inclusions hold:
T '' (S x ∩ R i) ⊆ S (T x) ∩ R j and
T.symm '' (U (T x) ∩ R j) ⊆ U x ∩ R i.
-/

namespace OMA.Mo26834

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

def golden : ℝ := (1 + Real.sqrt 5) / 2

lemma golden_sq : golden ^ 2 = golden + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

lemma golden_gt : 1 < golden := by
  have hn := Real.sqrt_nonneg 5
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

lemma golden_lt : golden < 2 := by
  have hn := Real.sqrt_nonneg 5
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

def lattice (m n : ℤ) : ℝ × ℝ :=
  (golden * m + n, m - golden * n)

def Rect (l r b t : ℝ) : Set (ℝ × ℝ) :=
  Icc l r ×ˢ Icc b t

def OpenRect (l r b t : ℝ) : Set (ℝ × ℝ) :=
  Ioo l r ×ˢ Ioo b t

def left (i : Bool) : ℝ := if i then golden else 0
def right (i : Bool) : ℝ := if i then golden + 1 else golden
def top (i : Bool) : ℝ := if i then 1 else golden

def tile (i : Bool) : Set (ℝ × ℝ) := Rect (left i) (right i) 0 (top i)

def tileInterior (i : Bool) : Set (ℝ × ℝ) :=
  OpenRect (left i) (right i) 0 (top i)

lemma tileInterior_eq (i : Bool) : interior (tile i) = tileInterior i := by
  unfold tile tileInterior Rect OpenRect
  rw [interior_prod_eq, interior_Icc, interior_Icc]

lemma tile_closed (i : Bool) : IsClosed (tile i) :=
  isClosed_Icc.prod isClosed_Icc

lemma tile_proper (i : Bool) : closure (tileInterior i) = tile i := by
  have h := golden_gt
  unfold tile tileInterior Rect OpenRect
  rw [closure_prod_eq, closure_Ioo, closure_Ioo]
  · cases i <;> simp [top, show 0 < golden by linarith, show (0 : ℝ) ≠ golden by linarith]
  · cases i <;> simp [left, right, show 0 < golden by linarith, show (0 : ℝ) ≠ golden by linarith]

def linear (z : ℝ × ℝ) : ℝ × ℝ :=
  (golden * z.1, (1 - golden) * z.2)

lemma linear_lattice (m n : ℤ) :
    linear (lattice m n) = lattice (m + n) m := by
  have h := golden_sq
  dsimp [linear, lattice]
  push_cast
  apply Prod.ext
  · dsimp
    linear_combination (m : ℝ) * h
  · dsimp
    linear_combination (n : ℝ) * h

lemma undo_lattice (m n : ℤ) (u v : ℝ)
    (hu : u = (lattice m n).1) (hv : v = (lattice m n).2) :
    (golden + 2) * m = golden * u + v ∧
    (golden + 2) * n = u - golden * v := by
  rw [hu, hv]
  have h := golden_sq
  constructor <;> dsimp [lattice]
  · linear_combination -(m : ℝ) * h
  · linear_combination -(n : ℝ) * h

lemma tile_box (i : Bool) {z : ℝ × ℝ} (hz : z ∈ tileInterior i) :
    0 < z.1 ∧ z.1 < golden + 1 ∧ 0 < z.2 ∧ z.2 < golden := by
  have h := golden_gt
  cases i <;>
    simp only [tileInterior, OpenRect, left, right, top, Bool.false_eq_true,
      if_false, if_true, mem_prod, mem_Ioo] at hz <;>
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2],
      hz.2.1, by linarith [hz.2.2]⟩

lemma square_cover (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) (golden + 1))
    (hy : y ∈ Icc (0 : ℝ) (golden + 1)) :
    ∃ (i : Bool) (m n : ℤ), (x,y) - lattice m n ∈ tile i := by
  have h := golden_gt
  rcases hx with ⟨hx₀,hx₁⟩
  rcases hy with ⟨hy₀,hy₁⟩
  by_cases hx : x ≤ golden
  · by_cases hy : y ≤ golden
    · exact ⟨false, 0, 0, by
        simpa only [lattice, tile, Rect, left, right, top, Bool.false_eq_true,
          if_false, Int.cast_zero, mul_zero, add_zero, sub_zero, Prod.mk_sub_mk,
          mem_prod, mem_Icc] using And.intro (And.intro hx₀ hx) (And.intro hy₀ hy)⟩
    · by_cases hx' : x + 1 ≤ golden
      · refine ⟨false, 0, -1, ?_⟩
        change (0 ≤ x - (golden * (0 : ℤ) + (-1 : ℤ)) ∧
          x - (golden * (0 : ℤ) + (-1 : ℤ)) ≤ golden) ∧
          0 ≤ y - ((0 : ℤ) - golden * (-1 : ℤ)) ∧
          y - ((0 : ℤ) - golden * (-1 : ℤ)) ≤ golden
        norm_num
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · refine ⟨true, 0, -1, ?_⟩
        simp only [lattice, tile, Rect, left, right, top, if_true, Prod.mk_sub_mk,
          mem_prod, mem_Icc]
        norm_num
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · by_cases hy : y ≤ 1
    · refine ⟨true, 0, 0, ?_⟩
      simp only [lattice, tile, Rect, left, right, top, if_true, Prod.mk_sub_mk,
        mem_prod, mem_Icc]
      norm_num
      exact ⟨⟨by linarith, hx₁⟩, hy₀, hy⟩
    · refine ⟨false, 1, 0, ?_⟩
      simp only [lattice, tile, Rect, left, right, top, Bool.false_eq_true,
        if_false, Prod.mk_sub_mk, mem_prod, mem_Icc]
      norm_num
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma lattice_add (m n p q : ℤ) :
    lattice (m + p) (n + q) = lattice m n + lattice p q := by
  simp only [lattice, Int.cast_add, Prod.mk_add_mk]
  congr 1 <;> ring

lemma tiles_cover (z : ℝ × ℝ) :
    ∃ (i : Bool) (m n : ℤ), z - lattice m n ∈ tile i := by
  let s : ℝ := (golden * z.1 + (z.2 - golden)) / (golden + 2)
  let t : ℝ := (z.1 - golden * (z.2 - golden)) / (golden + 2)
  have hg := golden_gt
  have hD : golden + 2 ≠ 0 := by linarith
  have hsq := golden_sq
  have hx : z.1 = golden * s + t := by
    dsimp [s, t]
    field_simp
    linear_combination -z.1 * hsq
  have hy : z.2 = s - golden * t + golden := by
    dsimp [s, t]
    field_simp
    linear_combination (golden - z.2) * hsq
  let p : ℤ := ⌊s⌋
  let q : ℤ := ⌊t⌋
  have hp : 0 ≤ s - p ∧ s - p ≤ 1 := by
    unfold p
    exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
  have hq : 0 ≤ t - q ∧ t - q ≤ 1 := by
    unfold q
    exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  have hg' : 0 ≤ golden := by linarith
  have hb₁ : 0 ≤ golden * (s - p) ∧ golden * (s - p) ≤ golden := by
    simpa using And.intro (mul_nonneg hg' hp.1) (mul_le_mul_of_nonneg_left hp.2 hg')
  have hb₂ : 0 ≤ golden * (t - q) ∧ golden * (t - q) ≤ golden := by
    simpa using And.intro (mul_nonneg hg' hq.1) (mul_le_mul_of_nonneg_left hq.2 hg')
  have hx' : (z - lattice p q).1 ∈ Icc (0 : ℝ) (golden + 1) := by
    change 0 ≤ z.1 - (golden * p + q) ∧ z.1 - (golden * p + q) ≤ golden + 1
    rw [hx]
    constructor <;> linarith only [hb₁.1, hb₁.2, hq.1, hq.2]
  have hy' : (z - lattice p q).2 ∈ Icc (0 : ℝ) (golden + 1) := by
    change 0 ≤ z.2 - (p - golden * q) ∧ z.2 - (p - golden * q) ≤ golden + 1
    rw [hy]
    constructor <;> linarith only [hb₂.1, hb₂.2, hp.1, hp.2]
  obtain ⟨i, m, n, hi⟩ := square_cover _ _ hx' hy'
  refine ⟨i, p + m, q + n, ?_⟩
  rw [lattice_add, ← sub_sub]
  simpa only [Prod.mk.eta] using hi

lemma tileInterior_unique (i j : Bool) (m n : ℤ) (z : ℝ × ℝ)
    (hi : z ∈ tileInterior i) (hj : z - lattice m n ∈ tileInterior j) :
    i = j ∧ m = 0 ∧ n = 0 := by
  have hg := golden_gt
  have hg₂ := golden_lt
  have hg₀ : 0 < golden := by linarith
  have hs := golden_sq
  have hD : 0 < golden + 2 := by linarith
  let u := (lattice m n).1
  let v := (lattice m n).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_box i hi
  obtain ⟨h₅,h₆,h₇,h₈⟩ := tile_box j hj
  change 0 < z.1 - u at h₅
  change z.1 - u < golden + 1 at h₆
  change 0 < z.2 - v at h₇
  change z.2 - v < golden at h₈
  have hu₁ : -(golden + 1) < u := by linarith
  have hu₂ : u < golden + 1 := by linarith
  have hv₁ : -golden < v := by linarith
  have hv₂ : v < golden := by linarith
  obtain ⟨hm, hn⟩ := undo_lattice m n u v rfl rfl
  have hm₁ : (-2 : ℝ) < m := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hm, hs, hv₁, hg₂, mul_lt_mul_of_pos_left hu₁ hg₀]
  have hm₂ : (m : ℝ) < 2 := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hm, hs, hv₂, hg₂, mul_lt_mul_of_pos_left hu₂ hg₀]
  have hn₁ : (-2 : ℝ) < n := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hn, hs, hu₁, mul_lt_mul_of_pos_left hv₂ hg₀]
  have hn₂ : (n : ℝ) < 2 := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hn, hs, hu₂, mul_lt_mul_of_pos_left hv₁ hg₀]
  have hm₁' : (-2 : ℤ) < m := by exact_mod_cast hm₁
  have hm₂' : m < (2 : ℤ) := by exact_mod_cast hm₂
  have hn₁' : (-2 : ℤ) < n := by exact_mod_cast hn₁
  have hn₂' : n < (2 : ℤ) := by exact_mod_cast hn₂
  clear hm₁ hm₂ hn₁ hn₂ hm hn
  interval_cases m <;> interval_cases n <;>
    cases i <;> cases j <;>
    simp [tileInterior, OpenRect, left, right, top, lattice] at hi hj ⊢ <;>
    exfalso <;>
    linarith only [hg,hg₂,hi.1.1,hi.1.2,hi.2.1,hi.2.2,hj.1.1,hj.1.2,hj.2.1,hj.2.2]

set_option maxHeartbeats 1000000 in
lemma linear_tile_crosses (i j : Bool) (m n : ℤ) (z : ℝ × ℝ)
    (hi : z ∈ tileInterior i)
    (hj : linear z - lattice m n ∈ tileInterior j) :
    (golden * left i ≤ left j + (lattice m n).1 ∧
     right j + (lattice m n).1 ≤ golden * right i) ∧
    ((lattice m n).2 ≤ (1 - golden) * top i ∧
     0 ≤ top j + (lattice m n).2) := by
  have hg := golden_gt
  have hg₂ := golden_lt
  have hg₀ : 0 < golden := by linarith
  have hr : 0 < golden - 1 := by linarith
  have hs := golden_sq
  have hD : 0 < golden + 2 := by linarith
  let u := (lattice m n).1
  let v := (lattice m n).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_box i hi
  obtain ⟨h₅,h₆,h₇,h₈⟩ := tile_box j hj
  change 0 < golden * z.1 - u at h₅
  change golden * z.1 - u < golden + 1 at h₆
  change 0 < (1 - golden) * z.2 - v at h₇
  change (1 - golden) * z.2 - v < golden at h₈
  have hu₁ : -(golden + 1) < u := by linarith [mul_pos hg₀ h₁]
  have hu₂ : u < 2 * golden + 1 := by
    nlinarith only [h₅, hs, mul_lt_mul_of_pos_left h₂ hg₀]
  have hv₁ : -(golden + 1) < v := by
    nlinarith only [h₈, hs, mul_lt_mul_of_pos_left h₄ hr]
  have hv₂ : v < 0 := by
    nlinarith only [h₇, mul_pos hr h₃]
  obtain ⟨hm, hn⟩ := undo_lattice m n u v rfl rfl
  have hm₁ : (-2 : ℝ) < m := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hm, hs, hv₁, hg₂, mul_lt_mul_of_pos_left hu₁ hg₀]
  have hm₂ : (m : ℝ) < 2 := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hm, hs, hv₂, hg₂, mul_lt_mul_of_pos_left hu₂ hg₀]
  have hn₁ : (-1 : ℝ) < n := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hn, hu₁, mul_lt_mul_of_pos_left hv₂ hg₀]
  have hn₂ : (n : ℝ) < 3 := by
    apply lt_of_mul_lt_mul_left _ hD.le
    nlinarith only [hn, hs, hu₂, hg₂, mul_lt_mul_of_pos_left hv₁ hg₀]
  have hm₁' : (-2 : ℤ) < m := by exact_mod_cast hm₁
  have hm₂' : m < (2 : ℤ) := by exact_mod_cast hm₂
  have hn₁' : (-1 : ℤ) < n := by exact_mod_cast hn₁
  have hn₂' : n < (3 : ℤ) := by exact_mod_cast hn₂
  clear hm₁ hm₂ hn₁ hn₂ hm hn
  have hx₁ (i : Bool) (h : z ∈ tileInterior i) :
      golden * left i < (linear z).1 ∧ (linear z).1 < golden * right i :=
    ⟨mul_lt_mul_of_pos_left h.1.1 hg₀, mul_lt_mul_of_pos_left h.1.2 hg₀⟩
  have hy₁ (i : Bool) (h : z ∈ tileInterior i) :
      (1 - golden) * top i < (linear z).2 ∧ (linear z).2 < 0 := by
    exact ⟨mul_lt_mul_of_neg_left h.2.2 (by linarith),
      mul_neg_of_neg_of_pos (by linarith) h.2.1⟩
  have hX := hx₁ i hi
  have hY := hy₁ i hi
  clear hx₁ hy₁ hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hu₁ hu₂ hv₁ hv₂
  interval_cases m <;> interval_cases n <;>
    cases i <;> cases j <;>
    simp [tileInterior, OpenRect, left, right, top, lattice, linear] at hj hX hY ⊢ <;>
    first
    | exfalso
      linarith only [hg, hg₂, hs, hX.1, hX.2, hY.1, hY.2, hj.1.1, hj.1.2, hj.2.1, hj.2.2]
    | repeat' first | constructor | linarith only [hg, hg₂, hs]

end

end OMA.Mo26834

namespace OMA.Mo26834

open Set Function MeasureTheory OMA.S_mo_26834
open scoped Manifold ContDiff Topology ENNReal BigOperators

noncomputable section

section Conformal

variable {M : Type} [EMetricSpace M] [ChartedSpace (E 2) M]
  [IsManifold 𝓘(ℝ, E 2) ∞ M]

def scaleMetric (g : SmoothMetric (d := 2) (M := M)) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f) (h1 : ∀ x, 1 ≤ f x) :
    SmoothMetric (d := 2) (M := M) where
  inner x := f x • g.inner x
  symm x v w := by
    change f x * g.inner x v w = f x * g.inner x w v
    rw [g.symm]
  pos x v hv := mul_pos (zero_lt_one.trans_le (h1 x)) (g.pos x v hv)
  isVonNBounded x := by
    apply (g.isVonNBounded x).subset
    intro v hv
    change f x * g.inner x v v < 1 at hv
    change g.inner x v v < 1
    by_cases h : v = 0
    · simp [h]
    · exact (le_mul_of_one_le_left (g.pos x v h).le (h1 x)).trans_lt hv
  contMDiff := hf.smul_section g.contMDiff

lemma scaled_norm (g : SmoothMetric (d := 2) (M := M)) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f) (h1 : ∀ x, 1 ≤ f x)
    (x : M) (v : TangentSpace 𝓘(ℝ, E 2) x) :
    tangentNorm (scaleMetric g f hf h1) x v = Real.sqrt (f x) * tangentNorm g x v := by
  exact Real.sqrt_mul (zero_le_one.trans (h1 x)) _

lemma anosov_scale [CompactSpace M] (g : SmoothMetric (d := 2) (M := M))
    (T : Diffeomorphism (d := 2) (M := M)) (hT : IsAnosov g T)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f) (h1 : ∀ x, 1 ≤ f x) :
    IsAnosov (scaleMetric g f hf h1) T := by
  obtain ⟨P, hP, hIdem, hComm, C, ρ, hC, hρ, hρ', hs, hu⟩ := hT
  obtain ⟨B, hB⟩ := (isCompact_univ.image hf.continuous).bddAbove
  let K := max 1 (Real.sqrt B)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have upper (x : M) (v : TangentSpace 𝓘(ℝ, E 2) x) :
      tangentNorm (scaleMetric g f hf h1) x v ≤ K * tangentNorm g x v := by
    rw [scaled_norm]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt (hB (mem_image_of_mem _ (mem_univ x)))).trans (le_max_right _ _))
      (Real.sqrt_nonneg _)
  have lower (x : M) (v : TangentSpace 𝓘(ℝ, E 2) x) :
      tangentNorm g x v ≤ tangentNorm (scaleMetric g f hf h1) x v := by
    rw [scaled_norm]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt (h1 x))
  have estimate (k : ℕ) (x y : M) (v : TangentSpace 𝓘(ℝ, E 2) x)
      (w : TangentSpace 𝓘(ℝ, E 2) y)
      (hw : tangentNorm g y w ≤ C * ρ ^ k * tangentNorm g x v) :
      tangentNorm (scaleMetric g f hf h1) y w ≤
        (K * C) * ρ ^ k * tangentNorm (scaleMetric g f hf h1) x v := by
    calc
      _ ≤ K * tangentNorm g y w := upper y w
      _ ≤ K * (C * ρ ^ k * tangentNorm g x v) := mul_le_mul_of_nonneg_left hw hK.le
      _ = (K * C) * ρ ^ k * tangentNorm g x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower x v) (by positivity)
  exact ⟨P, hP, hIdem, hComm, K * C, ρ, mul_pos hK hC, hρ, hρ',
    fun k x v hv ↦ estimate k x _ v _ (hs k x v hv),
    fun k x v hv ↦ estimate k x _ v _ (hu k x v hv)⟩

lemma scaled_density (g : SmoothMetric (d := 2) (M := M)) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f) (h1 : ∀ x, 1 ≤ f x)
    (x : M) (u : E 2) :
    chartDensity (scaleMetric g f hf h1) x u =
      ENNReal.ofReal (f ((chartAt (E 2) x).symm u)) * chartDensity g x u := by
  let c := ((chartAt (E 2) x).symm : E 2 → M)
  let D := mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) c u
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let G : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ g.inner (c u) (D (b i)) (D (b j))
  change ENNReal.ofReal (Real.sqrt ((f (c u)) • G).det) = _
  have hn : 0 ≤ f (c u) := zero_le_one.trans (h1 _)
  rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hn, ENNReal.ofReal_mul hn]
  rfl

end Conformal

section Equalization

variable {M : Type} [EMetricSpace M] [ChartedSpace (E 2) M]
  [IsManifold 𝓘(ℝ, E 2) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

lemma chart_withDensity (μ : Measure M) (f : M → ℝ≥0∞) (hf : Measurable f)
    (e : OpenPartialHomeomorph M (E 2)) (ν : Measure (E 2))
    (hν : ∀ A : Set M, MeasurableSet A → A ⊆ e.source → μ A = ν (e '' A))
    (A : Set M) (hA : MeasurableSet A) (hAS : A ⊆ e.source) (G : E 2 → ℝ≥0∞)
    (hG : ∀ u ∈ e '' A, G u = f (e.symm u)) :
    (μ.withDensity f) A =
      ∫⁻ u in e '' A, G u ∂ν := by
  classical
  have hE : e '' A ⊆ e.target := fun _ ⟨y, hy, h⟩ ↦ h ▸ e.map_source (hAS hy)
  let a : M := e.symm 0
  let inv : E 2 → M := e.target.piecewise e.symm (fun _ ↦ a)
  have hi : ∀ u ∈ e.target, inv u = e.symm u := fun u hu ↦ piecewise_eq_of_mem _ _ _ hu
  have hmi : Measurable inv :=
    e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have hImg : ∀ B : Set M, MeasurableSet B → B ⊆ e.source → MeasurableSet (e '' B) := by
    intro B hB hBS
    have h : e '' B = e.target ∩ inv ⁻¹' B := by
      rw [e.image_eq_target_inter_inv_preimage hBS]
      ext u
      constructor <;> rintro ⟨hu, hu'⟩ <;> exact ⟨hu, by simpa only [mem_preimage, hi u hu] using hu'⟩
    rw [h]
    exact e.open_target.measurableSet.inter (hmi hB)
  have hmap : Measure.map inv (ν.restrict (e '' A)) = μ.restrict A := by
    ext B hB
    rw [Measure.map_apply hmi hB, Measure.restrict_apply (hmi hB), Measure.restrict_apply hB,
      hν _ (hB.inter hA) (inter_subset_right.trans hAS)]
    congr 1
    ext u
    constructor
    · rintro ⟨hBu, y, hy, rfl⟩
      have hInv := hi (e y) (e.map_source (hAS hy))
      rw [e.left_inv (hAS hy)] at hInv
      change inv (e y) ∈ B at hBu
      rw [hInv] at hBu
      exact ⟨y, ⟨hBu, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hyB,hyA⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem _ hyA⟩
      change inv (e y) ∈ B
      rw [hi (e y) (e.map_source (hAS hyA)), e.left_inv (hAS hyA)]
      exact hyB
  rw [withDensity_apply _ hA, ← hmap, lintegral_map hf hmi]
  exact setLIntegral_congr_fun (hImg A hA hAS) (fun u hu ↦ by rw [hG u hu, hi u (hE hu)])

lemma scaled_volume (g : SmoothMetric (d := 2) (M := M)) (μ : Measure M)
    (hμ : IsRiemannianVolume g μ) (hMeas : ∀ x, Measurable (chartDensity g x)) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f) (h1 : ∀ x, 1 ≤ f x) :
    IsRiemannianVolume (scaleMetric g f hf h1) (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  intro x A hA hAS
  classical
  let e := chartAt (E 2) x
  let inv : E 2 → M := e.target.piecewise e.symm (fun _ ↦ x)
  have hmi : Measurable inv :=
    e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
  let h : E 2 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (f (inv u))
  have hh : Measurable h := hf.continuous.measurable.ennreal_ofReal.comp hmi
  have hImg : MeasurableSet (e '' A) := by
    have hEq : e '' A = e.target ∩ inv ⁻¹' A := by
      rw [e.image_eq_target_inter_inv_preimage hAS]
      ext u
      by_cases hu : u ∈ e.target <;> simp [inv, hu]
    rw [hEq]
    exact e.open_target.measurableSet.inter (hmi hA)
  calc
    _ = ∫⁻ u in e '' A, h u ∂(volume.withDensity (chartDensity g x)) :=
      chart_withDensity μ _ hf.continuous.measurable.ennreal_ofReal e _ (hμ x)
        A hA hAS h (fun u ⟨y, hy, hEq⟩ ↦ by
          rw [← hEq]
          simp [h, inv, e.map_source (hAS hy)])
    _ = ∫⁻ u in e '' A, h u * chartDensity g x u := by
      simp only [setLIntegral_withDensity_eq_setLIntegral_mul _ (hMeas x) hh hImg,
        Pi.mul_apply, mul_comm]
    _ = _ := by
      rw [withDensity_apply _ hImg]
      apply setLIntegral_congr_fun hImg
      rintro u ⟨y, hy, rfl⟩
      rw [scaled_density]
      simp [h, inv, e.map_source (hAS hy), e]

lemma equalize_cells (μ : Measure M) (hμ₀ : 0 < μ univ) (hμfin : μ univ < ⊤)
    {n : ℕ} (hn : 0 < n) (R : Fin n → Set M)
    (hCover : ⋃ i, R i = univ) (hProper : ∀ i, closure (interior (R i)) = R i)
    (hDisj : ∀ i j, i ≠ j → Disjoint (interior (R i)) (interior (R j)))
    (hNull : ∀ i j, i ≠ j → μ (R i ∩ R j) = 0)
    (hPos : ∀ i, 0 < μ (interior (R i))) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f ∧ (∀ x, 1 ≤ f x) ∧
      let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
      0 < ν univ ∧ ν univ < ⊤ ∧ ∀ i, ν (R i) / ν univ = (n : ℝ≥0∞)⁻¹ := by
  classical
  have hR (i : Fin n) : MeasurableSet (R i) := by rw [← hProper i]; exact isClosed_closure.measurableSet
  choose b hSupport hb hbPos using
    (fun i : Fin n ↦ (isOpen_interior (s := R i)).exists_contMDiff_support_eq
      (I := 𝓘(ℝ, E 2)) (n := (⊤ : ℕ∞)))
  let B (i : Fin n) : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (b i x)
  let mass (i : Fin n) := ∫⁻ x in R i, B i x ∂μ
  have hB (i : Fin n) : Measurable (B i) := (hb i).continuous.measurable.ennreal_ofReal
  have hMassPos (i : Fin n) : 0 < mass i := by
    have heq : Function.support (B i) = interior (R i) := by
      rw [← hSupport i]
      ext x
      simp [B, Function.mem_support, ENNReal.ofReal_eq_zero, (hbPos i x).lt_iff_ne']
    dsimp only [mass]
    rw [lintegral_pos_iff_support (hB i), heq,
      Measure.restrict_apply isOpen_interior.measurableSet,
      inter_eq_left.mpr interior_subset]
    exact hPos i
  have hMassFin (i : Fin n) : mass i < ⊤ := by
    obtain ⟨a, ha⟩ := (isCompact_univ.image (hb i).continuous).bddAbove
    calc
      _ ≤ ∫⁻ _ in R i, ENNReal.ofReal a ∂μ :=
        lintegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal (ha (mem_image_of_mem _ (mem_univ x))))
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (subset_univ _)).trans_lt hμfin)
  let c (i : Fin n) : ℝ≥0∞ := (μ univ - μ (R i)) / mass i
  have hc (i : Fin n) : c i ≠ ⊤ :=
    (ENNReal.div_lt_top ((tsub_le_self.trans_lt hμfin).ne) (hMassPos i).ne').ne
  let f : M → ℝ := fun x ↦ 1 + ∑ i, (c i).toReal * b i x
  have hSmooth : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ) ∞ f :=
    contMDiff_const.add (contMDiff_finsetSum (fun i _ ↦ contMDiff_const.mul (hb i)))
  have hnonneg (i : Fin n) (x : M) : 0 ≤ (c i).toReal * b i x :=
    mul_nonneg ENNReal.toReal_nonneg (hbPos i x)
  have hOne (x : M) : 1 ≤ f x := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ hnonneg i x))
  refine ⟨f, hSmooth, hOne, ?_⟩
  dsimp only
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hF (x : M) : ENNReal.ofReal (f x) = 1 + ∑ i, c i * B i x := by
    dsimp only [f]
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg (fun i _ ↦ hnonneg i x)),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i x)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hc i)]
  have hCell (i : Fin n) : ν (R i) = μ univ := by
    have hZ (j : Fin n) (hji : j ≠ i) (x : M) (hx : x ∈ R i) : b j x = 0 := by
      apply notMem_support.mp
      rw [hSupport j]
      apply disjoint_right.mp ((hDisj j i hji).closure_right isOpen_interior)
      rwa [hProper i]
    have hLocal (x : M) (hx : x ∈ R i) :
        ENNReal.ofReal (f x) = 1 + c i * B i x := by
      rw [hF, Finset.sum_eq_single i]
      · intro j _ hji
        simp [B, hZ j hji x hx]
      · simp
    dsimp only [ν]
    rw [withDensity_apply _ (hR i), setLIntegral_congr_fun (hR i) hLocal,
      lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      one_mul, lintegral_const_mul _ (hB i)]
    change μ (R i) + c i * mass i = μ univ
    dsimp only [c]
    rw [ENNReal.div_mul_cancel (hMassPos i).ne' (hMassFin i).ne]
    exact add_tsub_cancel_of_le (measure_mono (subset_univ _))
  have hTotal : ν univ = (n : ℝ≥0∞) * μ univ := by
    have hAE : Pairwise (AEDisjoint ν on R) :=
      fun i j hij ↦ withDensity_absolutelyContinuous _ _ (hNull i j hij)
    calc
      ν univ = ν (⋃ i, R i) := congrArg ν hCover.symm
      _ = ∑ i, ν (R i) := by
        rw [measure_iUnion₀ hAE (fun i ↦ (hR i).nullMeasurableSet), tsum_fintype]
      _ = _ := by simp [hCell, Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · change 0 < ν univ
    rw [hTotal]
    exact ENNReal.mul_pos (by exact_mod_cast hn.ne') hμ₀.ne'
  · change ν univ < ⊤
    rw [hTotal]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hμfin
  · intro i
    change ν (R i) / ν univ = _
    rw [hCell, hTotal, mul_comm (n : ℝ≥0∞)]
    calc
      μ univ / (μ univ * (n : ℝ≥0∞)) = (μ univ * 1) / (μ univ * (n : ℝ≥0∞)) := by rw [mul_one]
      _ = _ := by rw [ENNReal.mul_div_mul_left 1 _ hμ₀.ne' hμfin.ne, one_div]

lemma equalize_markov (g : SmoothMetric (d := 2) (M := M))
    (T : Diffeomorphism (d := 2) (M := M)) (μ : Measure M)
    (ha : IsAnosov g T) (hv : IsRiemannianVolume g μ)
    (hd : ∀ x, Measurable (chartDensity g x))
    (hμ₀ : 0 < μ univ) (hμfin : μ univ < ⊤)
    {n : ℕ} (hn : 1 < n) (R : Fin n → Set M) (hm : IsMarkovPartition T R)
    (hNull : ∀ i j, i ≠ j → μ (R i ∩ R j) = 0)
    (hPos : ∀ i, 0 < μ (interior (R i))) :
    ∃ (g' : SmoothMetric (d := 2) (M := M)) (ν : Measure M),
      IsAnosov g' T ∧ IsRiemannianVolume g' ν ∧ 0 < ν univ ∧ ν univ < ⊤ ∧
      ∀ i, ν (R i) / ν univ = (n : ℝ≥0∞)⁻¹ := by
  have hCover : ⋃ i, R i = univ := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hm
    exact h
  have hProper : ∀ i, closure (interior (R i)) = R i := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hm
    exact fun i ↦ (h i).2.1
  have hDisj : ∀ i j, i ≠ j → Disjoint (interior (R i)) (interior (R j)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hm
    exact h
  obtain ⟨f, hf, h1, hν₀, hνfin, hEq⟩ :=
    equalize_cells μ hμ₀ hμfin (zero_lt_one.trans hn) R hCover hProper hDisj hNull hPos
  exact ⟨scaleMetric g f hf h1, μ.withDensity (fun x ↦ ENNReal.ofReal (f x)),
    anosov_scale g T ha f hf h1, scaled_volume g μ hv hd f hf h1, hν₀, hνfin, hEq⟩

end Equalization

end

end OMA.Mo26834

namespace OMA.Mo26834

open Set Function MeasureTheory OMA.S_mo_26834
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

abbrev Torus := UnitAddCircle × UnitAddCircle

def planeEquiv : E 2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

def qPlane (p : ℝ × ℝ) : Torus := (p.1, p.2)

def q (u : E 2) : Torus := qPlane (planeEquiv u)

lemma qPlane_add (p r : ℝ × ℝ) : qPlane (p + r) = qPlane p + qPlane r := by
  apply Prod.ext <;> exact QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) _ _

lemma q_add (u v : E 2) : q (u + v) = q u + q v := by
  rw [q, map_add, qPlane_add]
  rfl

lemma qPlane_surj : Surjective qPlane := by
  rintro ⟨u, v⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective v
  exact ⟨(a,b), rfl⟩

lemma q_surj : Surjective q := qPlane_surj.comp planeEquiv.surjective

lemma qPlane_cont : Continuous qPlane :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

def liftChart (p : ℝ × ℝ) : OpenPartialHomeomorph (ℝ × ℝ) Torus :=
  (AddCircle.openPartialHomeomorphCoe (p := (1 : ℝ)) (p.1 - 1 / 2)).prod
    (AddCircle.openPartialHomeomorphCoe (p := (1 : ℝ)) (p.2 - 1 / 2))

lemma liftChart_apply (p z : ℝ × ℝ) : liftChart p z = qPlane z := rfl

lemma mem_liftChart (p : ℝ × ℝ) : p ∈ (liftChart p).source := by
  change (p.1 - 1 / 2 < p.1 ∧ p.1 < p.1 - 1 / 2 + 1) ∧
         (p.2 - 1 / 2 < p.2 ∧ p.2 < p.2 - 1 / 2 + 1)
  constructor <;> constructor <;> linarith

def liftChartE (u : E 2) : OpenPartialHomeomorph (E 2) Torus :=
  planeEquiv.toHomeomorph.toOpenPartialHomeomorph.trans (liftChart (planeEquiv u))

lemma liftChartE_apply (u v : E 2) : liftChartE u v = q v := rfl

lemma mem_liftChartE (u : E 2) : u ∈ (liftChartE u).source := by
  simp [liftChartE, mem_liftChart]

lemma qPlane_open : IsOpenMap qPlane := by
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨u, hu, rfl⟩
  apply Filter.mem_of_superset ((liftChart u).image_mem_nhds (mem_liftChart u) (hs.mem_nhds hu))
  exact Subset.rfl

def torusChart (x : Torus) : OpenPartialHomeomorph Torus (E 2) :=
  (liftChartE (q_surj x).choose).symm

lemma mem_torusChart (x : Torus) : x ∈ (torusChart x).source := by
  have h := (liftChartE (q_surj x).choose).map_source (mem_liftChartE (q_surj x).choose)
  change q (q_surj x).choose ∈ (torusChart x).source at h
  rwa [(q_surj x).choose_spec] at h

instance torusCharted : ChartedSpace (E 2) Torus where
  atlas := range torusChart
  chartAt := torusChart
  mem_chart_source := mem_torusChart
  chart_mem_atlas := fun x ↦ mem_range_self x

lemma torusChart_inv (x : Torus) (u : E 2) : (torusChart x).symm u = q u := rfl

lemma q_locally_eq_add {X : Type} [TopologicalSpace X]
    {f g : X → E 2} {s : Set X} {x : X} (hx : x ∈ s)
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x)
    (hfg : ∀ y ∈ s, q (f y) = q (g y)) :
    f =ᶠ[𝓝[s] x] fun y ↦ g y + (f x - g x) := by
  let c := f x - g x
  let e := liftChartE (f x)
  have hqc : q c = 0 := by
    have h := q_add (g x) c
    rw [show g x + c = f x by dsimp [c]; abel, hfg x hx] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hgc : ContinuousWithinAt (fun y ↦ g y + c) s x := hg.add continuousWithinAt_const
  have hne : e.source ∈ 𝓝 (f x) := e.open_source.mem_nhds (mem_liftChartE _)
  have hfx : ∀ᶠ y in 𝓝[s] x, f y ∈ e.source := hf hne
  have hgx : ∀ᶠ y in 𝓝[s] x, g y + c ∈ e.source := by
    apply hgc
    convert hne using 1
    dsimp [c]
    abel
  filter_upwards [hfx, hgx, self_mem_nhdsWithin] with y hy hy' hys
  apply e.injOn hy hy'
  change q (f y) = q (g y + c)
  rw [q_add, hqc, add_zero, hfg y hys]

instance torusManifold : IsManifold 𝓘(ℝ, E 2) ∞ Torus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let e := (torusChart x).symm.trans (torusChart y)
  change ContDiffOn ℝ ∞ e (id ⁻¹' e.source ∩ range id)
  simp only [preimage_id_eq, range_id, inter_univ]
  intro u hu
  have hqe (v : E 2) (hv : v ∈ e.source) : q (e v) = q v := by
    have hh := (torusChart y).left_inv hv.2
    exact hh
  have he := q_locally_eq_add hu (e.continuousOn u hu) continuousWithinAt_id hqe
  have hAffine : ContDiff ℝ ∞ (fun v : E 2 ↦ v + (e u - u)) := contDiff_id.add contDiff_const
  exact hAffine.contDiffWithinAt.congr_of_eventuallyEq he (by abel)

def torusMap : Torus ≃ Torus where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def planeMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)

def planeInv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ)

def modelMap : E 2 →L[ℝ] E 2 :=
  planeEquiv.symm.toContinuousLinearMap.comp (planeMap.comp planeEquiv.toContinuousLinearMap)

def modelInv : E 2 →L[ℝ] E 2 :=
  planeEquiv.symm.toContinuousLinearMap.comp (planeInv.comp planeEquiv.toContinuousLinearMap)

lemma modelMap_lift (u : E 2) : q (modelMap u) = torusMap (q u) := by
  simp only [modelMap, q, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · exact QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) _ _
  · rfl

lemma modelInv_lift (u : E 2) : q (modelInv u) = torusMap.symm (q u) := by
  simp only [modelInv, q, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · exact QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) _ _

lemma q_cont : Continuous q := qPlane_cont.comp planeEquiv.continuous

lemma torus_lift_germ_in_chart {F : E 2 → Torus} {A : E 2 →L[ℝ] E 2}
    (hF : Continuous F) (hA : ∀ u, q (A u) = F u) (u : E 2)
    (x : Torus) (hx : F u ∈ (torusChart x).source) :
    torusChart x ∘ F =ᶠ[𝓝 u]
      fun v ↦ A v + (torusChart x (F u) - A u) := by
  let e := torusChart x
  let s := F ⁻¹' e.source
  have hs : IsOpen s := e.open_source.preimage hF
  have hu : u ∈ s := hx
  have hcont : ContinuousWithinAt (e ∘ F) s u :=
    (e.continuousOn _ hu).comp hF.continuousWithinAt (mapsTo_preimage _ _)
  have he (v : E 2) (hv : v ∈ s) : q (e (F v)) = q (A v) :=
    (e.left_inv hv).trans (hA v).symm
  have h := q_locally_eq_add hu hcont A.continuous.continuousWithinAt he
  rwa [hs.nhdsWithin_eq hu] at h

lemma torus_lift_germ {F : E 2 → Torus} {A : E 2 →L[ℝ] E 2}
    (hF : Continuous F) (hA : ∀ u, q (A u) = F u) (u : E 2) :
    torusChart (F u) ∘ F =ᶠ[𝓝 u]
      fun v ↦ A v + (torusChart (F u) (F u) - A u) :=
  torus_lift_germ_in_chart hF hA u (F u) (mem_torusChart (F u))

lemma torus_map_germ {F : Torus → Torus} {A : E 2 →L[ℝ] E 2}
    (hF : Continuous F) (hA : ∀ u, q (A u) = F (q u)) (x : Torus) :
    writtenInExtChartAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) x F =ᶠ[𝓝 (torusChart x x)]
      fun v ↦ A v + (torusChart (F x) (F x) - A (torusChart x x)) := by
  have hqx : q (torusChart x x) = x := (torusChart x).left_inv (mem_torusChart x)
  have h := torus_lift_germ (hF.comp q_cont) hA (torusChart x x)
  change torusChart (F (q (torusChart x x))) ∘ F ∘ q =ᶠ[𝓝 (torusChart x x)]
    (fun v ↦ A v + (torusChart (F (q (torusChart x x))) (F (q (torusChart x x))) -
      A (torusChart x x))) at h
  rwa [hqx] at h

lemma torus_contMDiff_of_lift {F : Torus → Torus} {A : E 2 →L[ℝ] E 2}
    (hF : Continuous F) (hA : ∀ u, q (A u) = F (q u)) :
    ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ F := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hF.continuousAt, ?_⟩
  have hAff : ContDiff ℝ ∞
      (fun v : E 2 ↦ A v + (torusChart (F x) (F x) - A (torusChart x x))) :=
    A.contDiff.add contDiff_const
  exact (hAff.contDiffAt.congr_of_eventuallyEq (torus_map_germ hF hA x)).contDiffWithinAt

lemma torus_hasMFDeriv_of_lift {F : Torus → Torus} {A : E 2 →L[ℝ] E 2}
    (hF : Continuous F) (hA : ∀ u, q (A u) = F (q u)) (x : Torus) :
    HasMFDerivAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) F x A := by
  refine ⟨hF.continuousAt, ?_⟩
  exact ((A.hasFDerivAt.add_const _).congr_of_eventuallyEq
    (torus_map_germ hF hA x)).hasFDerivWithinAt

lemma q_hasMFDeriv (u : E 2) :
    HasMFDerivAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) q u (ContinuousLinearMap.id ℝ (E 2)) := by
  refine ⟨q_cont.continuousAt, ?_⟩
  have h := torus_lift_germ (A := ContinuousLinearMap.id ℝ (E 2)) q_cont (fun _ ↦ rfl) u
  exact (((ContinuousLinearMap.id ℝ (E 2)).hasFDerivAt.add_const _).congr_of_eventuallyEq
    h).hasFDerivWithinAt

lemma torusMap_cont : Continuous torusMap :=
  (continuous_fst.add continuous_snd).prodMk continuous_fst

lemma torusInv_cont : Continuous torusMap.symm :=
  continuous_snd.prodMk (continuous_fst.sub continuous_snd)

def torusDiffeo : Diffeomorphism (d := 2) (M := Torus) where
  toEquiv := torusMap
  contMDiff_toFun := (torus_contMDiff_of_lift torusMap_cont modelMap_lift).of_le (by simp)
  contMDiff_invFun := (torus_contMDiff_of_lift torusInv_cont modelInv_lift).of_le (by simp)

lemma torusMap_hasMFDeriv (x : Torus) :
    HasMFDerivAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) torusMap x modelMap :=
  torus_hasMFDeriv_of_lift torusMap_cont modelMap_lift x

lemma torusInv_hasMFDeriv (x : Torus) :
    HasMFDerivAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) torusMap.symm x modelInv :=
  torus_hasMFDeriv_of_lift torusInv_cont modelInv_lift x

open Bundle Bornology

lemma torus_change_deriv (x : Torus) (u : E 2) (hu : q u ∈ (torusChart x).source) :
    HasFDerivAt (torusChart x ∘ q) (ContinuousLinearMap.id ℝ (E 2)) u := by
  have h := torus_lift_germ_in_chart (A := ContinuousLinearMap.id ℝ (E 2))
    q_cont (fun _ ↦ rfl) u x hu
  exact ((ContinuousLinearMap.id ℝ (E 2)).hasFDerivAt.add_const _).congr_of_eventuallyEq h

lemma torus_trivialization (x : Torus) (z : TangentBundle 𝓘(ℝ, E 2) Torus)
    (hz : z.1 ∈ (torusChart x).source) :
    trivializationAt (E 2) (TangentSpace 𝓘(ℝ, E 2)) x z = (z.1, z.2) := by
  rw [TangentBundle.trivializationAt_apply]
  have hq : q (torusChart z.1 z.1) = z.1 := (torusChart z.1).left_inv (mem_torusChart z.1)
  have hd := (torus_change_deriv x (torusChart z.1 z.1) (by rwa [hq])).fderiv
  have hh : fderivWithin ℝ (torusChart x ∘ q) (range (id : E 2 → E 2)) (torusChart z.1 z.1) =
      ContinuousLinearMap.id ℝ (E 2) := by simpa using hd
  exact congrArg (fun D : E 2 →L[ℝ] E 2 ↦ (z.1, D z.2)) hh

lemma torus_tangent_snd :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E 2) Torus ↦ (z.2 : E 2)) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have hproj : Continuous (π (E 2) (TangentSpace 𝓘(ℝ, E 2) (M := Torus))) :=
    FiberBundle.continuous_proj (E 2) (TangentSpace 𝓘(ℝ, E 2))
  let e := trivializationAt (E 2) (TangentSpace 𝓘(ℝ, E 2)) z.1
  have hz : z ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  apply (continuous_snd.continuousAt.comp (e.continuousAt hz)).congr
  filter_upwards [hproj.continuousAt ( (torusChart z.1).open_source.mem_nhds
    (mem_torusChart z.1))] with w hw
  exact congrArg Prod.snd (torus_trivialization z.1 w hw)

lemma torus_tangent_map_cont (B : E 2 →L[ℝ] E 2) :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E 2) Torus ↦
      TotalSpace.mk' (E 2) (E := TangentSpace 𝓘(ℝ, E 2)) z.1 (B z.2)) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj (E 2) (TangentSpace 𝓘(ℝ, E 2))).continuousAt, ?_⟩
  apply (B.continuous.comp torus_tangent_snd).continuousAt.congr
  have hproj : Continuous (π (E 2) (TangentSpace 𝓘(ℝ, E 2) (M := Torus))) :=
    FiberBundle.continuous_proj (E 2) (TangentSpace 𝓘(ℝ, E 2))
  filter_upwards [hproj.continuousAt ((torusChart z.1).open_source.mem_nhds
    (mem_torusChart z.1))] with w hw
  exact (congrArg Prod.snd (torus_trivialization z.1
    (TotalSpace.mk' (E 2) (E := TangentSpace 𝓘(ℝ, E 2)) w.1 (B w.2)) hw)).symm

lemma torus_tangent_symm (x y : Torus) (hy : y ∈ (torusChart x).source) (v : E 2) :
    (trivializationAt (E 2) (TangentSpace 𝓘(ℝ, E 2)) x).symm y v = v := by
  let e := trivializationAt (E 2) (TangentSpace 𝓘(ℝ, E 2)) x
  have h := e.symm_apply_apply_mk hy (v : TangentSpace 𝓘(ℝ, E 2) y)
  rwa [torus_trivialization x (TotalSpace.mk' (E 2) (E := TangentSpace 𝓘(ℝ, E 2)) y v) hy] at h

def flatInner : E 2 →L[ℝ] E 2 →L[ℝ] ℝ := innerSL ℝ

set_option maxHeartbeats 600000 in
def flatMetric : SmoothMetric (d := 2) (M := Torus) where
  inner _ := flatInner
  symm _ v w := by
    change E 2 at v w
    exact real_inner_comm (w : E 2) (v : E 2)
  pos _ v hv := by
    change E 2 at v
    exact real_inner_self_pos.2 (show (v : E 2) ≠ 0 from hv)
  isVonNBounded _ := by
    change IsVonNBounded ℝ {v : E 2 | flatInner v v < 1}
    have h : Metric.ball (0 : E 2) 1 = {v : E 2 | flatInner v v < 1} := by
      ext v
      rw [Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
      change ‖v‖ < 1 ↔ inner ℝ v v < 1
      rw [real_inner_self_eq_norm_sq]
      constructor <;> intro hv <;> nlinarith [norm_nonneg v]
    rw [← h]
    exact NormedSpace.isVonNBounded_ball ℝ (E 2) 1
  contMDiff := by
    intro x
    refine (contMDiffAt_section (IB := 𝓘(ℝ, E 2)) (F := E 2 →L[ℝ] E 2 →L[ℝ] ℝ)
      (E := fun b : Torus ↦ TangentSpace 𝓘(ℝ, E 2) b →L[ℝ]
        TangentSpace 𝓘(ℝ, E 2) b →L[ℝ] ℝ)
      (n := ∞) (s := fun _ ↦ flatInner) x).2 ?_
    apply (contMDiffAt_const (c := flatInner)).congr_of_eventuallyEq
    filter_upwards [(torusChart x).open_source.mem_nhds (mem_torusChart x)] with y hy
    rw [hom_trivializationAt_apply]
    ext v w
    have hb : y ∈ (trivializationAt (E 2) (TangentSpace 𝓘(ℝ, E 2)) x).baseSet := hy
    have hc : y ∈ (trivializationAt ℝ (Bundle.Trivial Torus ℝ) x).baseSet := mem_univ _
    have hCoord := inCoordinates_apply_eq₂ (𝕜 := ℝ)
      (ϕ := (flatInner : TangentSpace 𝓘(ℝ, E 2) y →L[ℝ]
        TangentSpace 𝓘(ℝ, E 2) y →L[ℝ] Bundle.Trivial Torus ℝ y)) (v := v) (w := w)
      hb hb hc
    rw [torus_tangent_symm x y hy, torus_tangent_symm x y hy] at hCoord
    exact hCoord.trans (show (Bundle.Trivial.trivialization Torus ℝ).linearMapAt ℝ y
      (flatInner v w) = _ by simp)

lemma flat_norm (x : Torus) (v : E 2) :
    tangentNorm flatMetric x v = ‖v‖ := by
  change Real.sqrt (flatInner v v) = ‖v‖
  rw [flatInner, innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma flat_density (x : Torus) (u : E 2) : chartDensity flatMetric x u = 1 := by
  change ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin 2 ↦
    flatInner (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) q u (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) q u (EuclideanSpace.basisFun (Fin 2) ℝ j))))) = 1
  have hd := (q_hasMFDeriv u).mfderiv
  change mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) q u = _ at hd
  rw [hd]
  change ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin 2 ↦
    inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)))) = 1
  have hGram : (fun i j : Fin 2 ↦ inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ j)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal]
    simp [Matrix.one_apply]
  rw [hGram, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]

lemma planeEquiv_volume : MeasurePreserving planeEquiv := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma qPlane_fundamental (a b : ℝ) :
    MeasurePreserving qPlane
      ((volume : Measure (ℝ × ℝ)).restrict (Ioc a (a + 1) ×ˢ Ioc b (b + 1))) volume := by
  have h₁ := AddCircle.measurePreserving_mk (1 : ℝ) a
  have h₂ := AddCircle.measurePreserving_mk (1 : ℝ) b
  refine ⟨qPlane_cont.measurable, ?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    Measure.volume_eq_prod UnitAddCircle UnitAddCircle]
  calc
    _ = (Measure.map (fun z : ℝ ↦ (z : UnitAddCircle)) (volume.restrict (Ioc a (a + 1)))).prod
        (Measure.map (fun z : ℝ ↦ (z : UnitAddCircle)) (volume.restrict (Ioc b (b + 1)))) :=
      (Measure.map_prod_map _ _ h₁.measurable h₂.measurable).symm
    _ = _ := congrArg₂ Measure.prod h₁.map_eq h₂.map_eq

lemma qPlane_fundamental_inj (a b : ℝ) :
    InjOn qPlane (Ioc a (a + 1) ×ˢ Ioc b (b + 1)) := by
  intro u hu v hv h
  apply Prod.ext
  · have H := congrArg (fun t : Torus ↦ AddCircle.equivIoc (1 : ℝ) a t.1) h
    have H' := congrArg Subtype.val H
    simpa only [qPlane, AddCircle.equivIoc_coe_eq hu.1, AddCircle.equivIoc_coe_eq hv.1] using H'
  · have H := congrArg (fun t : Torus ↦ AddCircle.equivIoc (1 : ℝ) b t.2) h
    have H' := congrArg Subtype.val H
    simpa only [qPlane, AddCircle.equivIoc_coe_eq hu.2, AddCircle.equivIoc_coe_eq hv.2] using H'

lemma liftChart_source_subset (p : ℝ × ℝ) :
    (liftChart p).source ⊆
      Ioc (p.1 - 1 / 2) (p.1 - 1 / 2 + 1) ×ˢ Ioc (p.2 - 1 / 2) (p.2 - 1 / 2 + 1) :=
  prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self

lemma measurable_chart_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) {A : Set X} (hA : MeasurableSet A) (hAs : A ⊆ e.source) :
    MeasurableSet (e '' A) := by
  classical
  by_cases hY : Nonempty Y
  · let inv : Y → X := e.target.piecewise e.symm fun _ ↦ e.symm hY.some
    have hmi : Measurable inv :=
      e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
    have hEq : e '' A = e.target ∩ inv ⁻¹' A := by
      rw [e.image_eq_target_inter_inv_preimage hAs]
      ext u
      by_cases hu : u ∈ e.target <;> simp [inv, hu]
    rw [hEq]
    exact e.open_target.measurableSet.inter (hmi hA)
  · have h : e '' A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun y _ ↦ hY ⟨y⟩
    rw [h]
    exact MeasurableSet.empty

lemma qPlane_volume_image (p : ℝ × ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSub : S ⊆ (liftChart p).source) : volume (qPlane '' S) = volume S := by
  let a := p.1 - 1 / 2
  let b := p.2 - 1 / 2
  let I := Ioc a (a + 1) ×ˢ Ioc b (b + 1)
  have hSI : S ⊆ I := hSub.trans (liftChart_source_subset p)
  have hQ : MeasurableSet (qPlane '' S) := measurable_chart_image (liftChart p) hS hSub
  rw [← (qPlane_fundamental a b).map_eq, Measure.map_apply qPlane_cont.measurable hQ,
    Measure.restrict_apply (qPlane_cont.measurable hQ)]
  congr 1
  ext u
  constructor
  · rintro ⟨⟨v, hv, h⟩, hu⟩
    simpa only [qPlane_fundamental_inj a b (hSI hv) hu h] using hv
  · exact fun hu ↦ ⟨mem_image_of_mem _ hu, hSI hu⟩

lemma flat_volume : IsRiemannianVolume flatMetric (volume : Measure Torus) := by
  intro x A hA hAs
  let p := planeEquiv (q_surj x).choose
  let S := (liftChart p).symm '' A
  let e := torusChart x
  have hAs' : A ⊆ (liftChart p).target := by
    change A ⊆ (liftChartE (q_surj x).choose).target at hAs
    simpa [liftChartE, p, OpenPartialHomeomorph.trans_target] using hAs
  have hS : MeasurableSet S := measurable_chart_image (liftChart p).symm hA hAs'
  have hSub : S ⊆ (liftChart p).source := (liftChart p).symm.mapsTo.mono hAs' Subset.rfl |>.image_subset
  have him : qPlane '' S = A := by
    rw [image_image]
    exact image_congr (fun y hy ↦ (liftChart p).right_inv (hAs' hy)) |>.trans (image_id A)
  have hEq : e '' A = planeEquiv ⁻¹' S := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (planeEquiv.apply_symm_apply _).symm⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, planeEquiv.injective ((planeEquiv.apply_symm_apply _).trans he)⟩
  rw [show chartDensity flatMetric x = 1 from funext (flat_density x), withDensity_one]
  change volume A = volume (e '' A)
  rw [hEq, planeEquiv_volume.measure_preimage hS.nullMeasurableSet,
    ← qPlane_volume_image p hS hSub, him]

lemma torus_volume_univ : volume (univ : Set Torus) = 1 := by
  rw [← univ_prod_univ, Measure.volume_eq_prod UnitAddCircle UnitAddCircle, Measure.prod_prod,
    UnitAddCircle.measure_univ, one_mul]

def diagonalChange : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (golden • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ - golden • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma diagonalChange_apply (p : ℝ × ℝ) :
    diagonalChange p = (golden * p.1 + p.2, p.1 - golden * p.2) := rfl

lemma diagonalChange_sq (p : ℝ × ℝ) :
    diagonalChange (diagonalChange p) = (golden ^ 2 + 1) • p := by
  apply Prod.ext
  · change golden * (golden * p.1 + p.2) + (p.1 - golden * p.2) = (golden ^ 2 + 1) * p.1
    ring
  · change (golden * p.1 + p.2) - golden * (p.1 - golden * p.2) = (golden ^ 2 + 1) * p.2
    ring

lemma diagonalChange_inj : Injective diagonalChange := by
  intro p r h
  have h' := congrArg diagonalChange h
  rw [diagonalChange_sq, diagonalChange_sq] at h'
  exact (smul_right_injective _ (by positivity : golden ^ 2 + 1 ≠ 0)) h'

def diagonalModel : E 2 →L[ℝ] (ℝ × ℝ) :=
  diagonalChange.comp planeEquiv.toContinuousLinearMap

lemma diagonalModel_inj : Injective diagonalModel :=
  diagonalChange_inj.comp planeEquiv.injective

def stablePart : E 2 →L[ℝ] E 2 :=
  ((golden ^ 2 + 1)⁻¹ : ℝ) •
    (planeEquiv.symm.toContinuousLinearMap.comp
      (diagonalChange.comp (((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp diagonalModel)))

lemma diagonalModel_stablePart (v : E 2) :
    diagonalModel (stablePart v) = (0, (diagonalModel v).2) := by
  unfold stablePart
  rw [ContinuousLinearMap.smul_apply, map_smul]
  change (golden ^ 2 + 1)⁻¹ •
    diagonalChange (planeEquiv (planeEquiv.symm (diagonalChange (0, (diagonalModel v).2)))) = _
  rw [planeEquiv.apply_symm_apply, diagonalChange_sq, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

lemma diagonal_planeMap (p : ℝ × ℝ) :
    diagonalChange (planeMap p) = linear (diagonalChange p) := by
  apply Prod.ext
  · change golden * (p.1 + p.2) + p.1 = golden * (golden * p.1 + p.2)
    linear_combination -p.1 * golden_sq
  · change p.1 + p.2 - golden * p.1 = (1 - golden) * (p.1 - golden * p.2)
    linear_combination -p.2 * golden_sq

lemma diagonal_planeInv (p : ℝ × ℝ) :
    diagonalChange (planeInv p) =
      ((golden - 1) * (diagonalChange p).1, -golden * (diagonalChange p).2) := by
  apply Prod.ext
  · change golden * p.2 + (p.1 - p.2) = (golden - 1) * (golden * p.1 + p.2)
    linear_combination -p.1 * golden_sq
  · change p.2 - golden * (p.1 - p.2) = -golden * (p.1 - golden * p.2)
    linear_combination -p.2 * golden_sq

lemma diagonalModel_modelMap (v : E 2) :
    diagonalModel (modelMap v) = linear (diagonalModel v) := by
  simpa only [diagonalModel, modelMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    using diagonal_planeMap (planeEquiv v)

lemma diagonalModel_modelInv (v : E 2) :
    diagonalModel (modelInv v) =
      ((golden - 1) * (diagonalModel v).1, -golden * (diagonalModel v).2) := by
  simpa only [diagonalModel, modelInv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    using diagonal_planeInv (planeEquiv v)

lemma modelMap_stable {v : E 2} (h : stablePart v = v) :
    modelMap v = (1 - golden) • v := by
  have hz := congrArg Prod.fst ((diagonalModel_stablePart v).symm.trans (congrArg diagonalModel h))
  apply diagonalModel_inj
  rw [diagonalModel_modelMap, map_smul]
  apply Prod.ext
  · change golden * (diagonalModel v).1 = (1 - golden) * (diagonalModel v).1
    change 0 = (diagonalModel v).1 at hz
    rw [← hz, mul_zero, mul_zero]
  · rfl

lemma modelInv_unstable {v : E 2} (h : stablePart v = 0) :
    modelInv v = (golden - 1) • v := by
  have hz := congrArg Prod.snd ((diagonalModel_stablePart v).symm.trans (congrArg diagonalModel h))
  rw [map_zero] at hz
  change (diagonalModel v).2 = 0 at hz
  apply diagonalModel_inj
  rw [diagonalModel_modelInv, map_smul]
  apply Prod.ext
  · rfl
  · change -golden * (diagonalModel v).2 = (golden - 1) * (diagonalModel v).2
    rw [hz, mul_zero, mul_zero]

lemma lift_iterate {F : Torus → Torus} {A : E 2 →L[ℝ] E 2}
    (hA : ∀ u, q (A u) = F (q u)) (k : ℕ) (u : E 2) :
    q ((A ^ k) u) = F^[k] (q u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change q (A ((A ^ k) u)) = _
    rw [hA, ih]

lemma pow_apply_eigen (A : E 2 →L[ℝ] E 2) (v : E 2) (r : ℝ) (hr : A v = r • v) (k : ℕ) :
    (A ^ k) v = (r ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ]
    change A ((A ^ k) v) = _
    rw [ih, map_smul, hr, smul_smul]

set_option maxHeartbeats 600000 in
lemma flat_anosov : IsAnosov flatMetric torusDiffeo := by
  refine ⟨fun _ ↦ stablePart, torus_tangent_map_cont stablePart, ?_, ?_,
    1, golden - 1, zero_lt_one, by linarith [golden_gt], by linarith [golden_lt], ?_, ?_⟩
  · intro x v
    change E 2 at v
    change stablePart (stablePart v) = stablePart v
    apply diagonalModel_inj
    rw [diagonalModel_stablePart, diagonalModel_stablePart]
  · intro x v
    change E 2 at v
    change stablePart (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) torusMap x v) =
      mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) torusMap x (stablePart v)
    rw [(torusMap_hasMFDeriv x).mfderiv]
    change stablePart (modelMap v) = modelMap (stablePart v)
    apply diagonalModel_inj
    rw [diagonalModel_stablePart, diagonalModel_modelMap, diagonalModel_modelMap, diagonalModel_stablePart]
    simp [linear]
  · intro k x v hv
    change E 2 at v
    change tangentNorm flatMetric _ (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ((torusMap : Torus → Torus)^[k]) x v)
      ≤ _
    rw [(torus_hasMFDeriv_of_lift (torusMap_cont.iterate k) (lift_iterate modelMap_lift k) x).mfderiv]
    change tangentNorm flatMetric _ ((_ ^ k : E 2 →L[ℝ] E 2) v) ≤ _
    rw [pow_apply_eigen _ _ _ (modelMap_stable hv), flat_norm, flat_norm, norm_smul, Real.norm_eq_abs,
      abs_pow, abs_of_neg (sub_neg.mpr golden_gt), neg_sub, one_mul]
  · intro k x v hv
    change E 2 at v
    change tangentNorm flatMetric _
      (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ((torusMap.symm : Torus → Torus)^[k]) x v) ≤ _
    rw [(torus_hasMFDeriv_of_lift (torusInv_cont.iterate k) (lift_iterate modelInv_lift k) x).mfderiv]
    change tangentNorm flatMetric _ ((_ ^ k : E 2 →L[ℝ] E 2) v) ≤ _
    rw [pow_apply_eigen _ _ _ (modelInv_unstable hv), flat_norm, flat_norm, norm_smul, Real.norm_eq_abs,
      abs_pow, abs_of_pos (sub_pos.mpr golden_gt), one_mul]

abbrev gridSize : ℕ := 4096
abbrev Grid := Bool × Fin gridSize × Fin gridSize

def gridLift (i : Grid) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((gridSize : ℝ)⁻¹) •
    (((golden ^ 2 + 1)⁻¹ : ℝ) • diagonalChange p + ((i.2.1.val : ℝ), (i.2.2.val : ℝ)))

def gridCell (i : Grid) : Set Torus := qPlane '' (gridLift i '' tile i.1)

def gridIndex : Grid ≃ Fin (Fintype.card Grid) := Fintype.equivFin Grid

def gridCells (i : Fin (Fintype.card Grid)) : Set Torus := gridCell (gridIndex.symm i)

lemma grid_card : 1 < Fintype.card Grid := by
  have h : Fintype.card Bool ≤ Fintype.card Grid :=
    Fintype.card_le_of_injective (f := fun b : Bool ↦ (b, 0, 0)) (fun _ _ he ↦ congrArg Prod.fst he)
  exact (show 1 < Fintype.card Bool by decide).trans_le h

lemma qPlane_sub (u v : ℝ × ℝ) : qPlane (u - v) = qPlane u - qPlane v := by
  apply Prod.ext <;> exact QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) _ _

lemma qPlane_zero : qPlane 0 = 0 := rfl

lemma qPlane_int (m n : ℤ) : qPlane ((m : ℝ), (n : ℝ)) = 0 := by
  have h (j : ℤ) : ((j : ℝ) : UnitAddCircle) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff (j : ℝ)).mpr
    exact ⟨j, by simp⟩
  exact Prod.ext (h m) (h n)

lemma qPlane_kernel (p : ℝ × ℝ) :
    qPlane p = 0 ↔ ∃ m n : ℤ, p = ((m : ℝ), (n : ℝ)) := by
  constructor
  · intro h
    have hm : p.1 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_zero_iff p.1).mp (congrArg Prod.fst h)
    have hn : p.2 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_zero_iff p.2).mp (congrArg Prod.snd h)
    obtain ⟨m, hm⟩ := hm
    obtain ⟨n, hn⟩ := hn
    exact ⟨m, n, Prod.ext (by simpa using hm.symm) (by simpa using hn.symm)⟩
  · rintro ⟨m,n,rfl⟩
    exact qPlane_int m n

lemma diagonal_lattice (m n : ℤ) :
    diagonalChange ((m : ℝ), (n : ℝ)) = lattice m n := rfl

lemma gridLift_affine (i : Grid) (p : ℝ × ℝ) :
    diagonalChange (gridLift i p) = (gridSize : ℝ)⁻¹ • (p + lattice i.2.1.val i.2.2.val) := by
  simp only [gridLift, map_smul, map_add, diagonalChange_sq, smul_smul,
    inv_mul_cancel₀ (by positivity : golden ^ 2 + 1 ≠ 0), one_smul]
  rfl

lemma gridLift_translate (i : Grid) (p r : ℝ × ℝ) :
    gridLift i p - gridLift i r =
      (((gridSize : ℝ) * (golden ^ 2 + 1))⁻¹ : ℝ) • diagonalChange (p - r) := by
  simp only [gridLift, map_sub, mul_inv_rev, ← smul_sub, add_sub_add_right_eq_sub, smul_smul]
  rw [mul_comm]

def gridMod (i : Bool) (m n : ℤ) : Grid :=
  (i, ⟨(m % gridSize).toNat, by change (m % 4096).toNat < 4096; omega⟩,
    ⟨(n % gridSize).toNat, by change (n % 4096).toNat < 4096; omega⟩)

lemma gridMod_spec (i : Bool) (m n : ℤ) :
    (m : ℝ) = (gridMod i m n).2.1.val + (gridSize : ℝ) * (m / gridSize : ℤ) ∧
    (n : ℝ) = (gridMod i m n).2.2.val + (gridSize : ℝ) * (n / gridSize : ℤ) := by
  constructor
  · exact_mod_cast (show m = ((gridMod i m n).2.1.val : ℤ) +
        (gridSize : ℤ) * (m / gridSize) by
      change m = ((m % gridSize).toNat : ℤ) + gridSize * (m / gridSize)
      change m = ((m % 4096).toNat : ℤ) + 4096 * (m / 4096)
      omega)
  · exact_mod_cast (show n = ((gridMod i m n).2.2.val : ℤ) +
        (gridSize : ℤ) * (n / gridSize) by
      change n = ((n % gridSize).toNat : ℤ) + gridSize * (n / gridSize)
      change n = ((n % 4096).toNat : ℤ) + 4096 * (n / 4096)
      omega)

lemma grid_cover : ⋃ j, gridCells j = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨v, rfl⟩ := qPlane_surj x
  obtain ⟨i, m, n, ht⟩ := tiles_cover ((gridSize : ℝ) • diagonalChange v)
  let p := (gridSize : ℝ) • diagonalChange v - lattice m n
  let j := gridMod i m n
  have hp : p ∈ tile j.1 := ht
  have hLin : ((golden ^ 2 + 1)⁻¹ : ℝ) • diagonalChange p =
      (gridSize : ℝ) • v - ((m : ℝ), (n : ℝ)) := by
    dsimp [p]
    rw [map_sub, map_smul, diagonalChange_sq, ← diagonal_lattice, diagonalChange_sq, smul_sub]
    simp only [smul_smul]
    rw [mul_left_comm, inv_mul_cancel₀ (by positivity : golden ^ 2 + 1 ≠ 0), mul_one, one_smul]
  obtain ⟨hm, hn⟩ := gridMod_spec i m n
  have hShift : gridLift j p = v - (((m / gridSize : ℤ) : ℝ), ((n / gridSize : ℤ) : ℝ)) := by
    unfold gridLift
    rw [hLin]
    apply Prod.ext
    · change (gridSize : ℝ)⁻¹ * ((gridSize : ℝ) * v.1 - (m : ℝ) + j.2.1.val) = _
      rw [hm]
      norm_num [gridSize]
      ring
    · change (gridSize : ℝ)⁻¹ * ((gridSize : ℝ) * v.2 - (n : ℝ) + j.2.2.val) = _
      rw [hn]
      norm_num [gridSize]
      ring
  exact mem_iUnion.mpr ⟨gridIndex j, by
    change qPlane v ∈ gridCell (gridIndex.symm (gridIndex j))
    rw [Equiv.symm_apply_apply]
    refine ⟨gridLift j p, ⟨p, hp, rfl⟩, ?_⟩
    rw [hShift, qPlane_sub, qPlane_int, sub_zero]⟩

def gridUnlift (i : Grid) (z : ℝ × ℝ) : ℝ × ℝ :=
  (gridSize : ℝ) • diagonalChange z - lattice i.2.1.val i.2.2.val

lemma gridUnlift_lift (i : Grid) (z : ℝ × ℝ) : gridUnlift i (gridLift i z) = z := by
  unfold gridUnlift
  rw [gridLift_affine, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel_right]

def gridLiftHomeo (i : Grid) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := gridLift i
  invFun := gridUnlift i
  left_inv := gridUnlift_lift i
  right_inv z := by
    apply diagonalChange_inj
    rw [gridLift_affine]
    unfold gridUnlift
    rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  continuous_toFun := by
    unfold gridLift
    exact ((diagonalChange.continuous.const_smul ((golden ^ 2 + 1)⁻¹ : ℝ)).add
      (continuous_const (y := ((i.2.1.val : ℝ), (i.2.2.val : ℝ))))).const_smul
      ((gridSize : ℝ)⁻¹)
  continuous_invFun := by
    unfold gridUnlift
    exact (diagonalChange.continuous.const_smul (gridSize : ℝ)).sub continuous_const

lemma tile_in_box (i : Bool) {p : ℝ × ℝ} (hp : p ∈ tile i) :
    (0 ≤ p.1 ∧ p.1 ≤ 3) ∧ (0 ≤ p.2 ∧ p.2 ≤ 3) := by
  have h := golden_lt
  have h' := golden_gt
  cases i <;> simp only [tile, Rect, left, right, top, Bool.false_eq_true, if_false, if_true,
    mem_prod, mem_Icc] at hp <;>
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩

lemma diagonalChange_norm (p : ℝ × ℝ) : ‖diagonalChange p‖ ≤ 3 * ‖p‖ := by
  have h₁ : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have h₂ : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  have hg : |golden| ≤ 2 := by rw [abs_of_pos (by linarith [golden_gt])]; exact golden_lt.le
  rw [diagonalChange_apply, Prod.norm_def]
  apply max_le
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs golden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (norm_nonneg p.1)]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs golden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (norm_nonneg p.2)]

lemma gridLift_close (i : Grid) {p r : ℝ × ℝ} (hpr : ‖p - r‖ ≤ 3) :
    ‖gridLift i p - gridLift i r‖ < 1 / 256 := by
  have hBase : (1 : ℝ) ≤ golden ^ 2 + 1 := by linarith [sq_nonneg golden]
  have hPos : 0 < (gridSize : ℝ) * (golden ^ 2 + 1) := by positivity
  rw [gridLift_translate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos)]
  apply (inv_mul_lt_iff₀ hPos).mpr
  have hD := diagonalChange_norm (p - r)
  rw [map_sub] at hD
  norm_num [gridSize]
  nlinarith [sq_nonneg golden]

lemma gridLift_chartSource (i : Grid) : gridLift i '' tile i.1 ⊆ (liftChart (gridLift i 0)).source := by
  rintro p ⟨z, hz, rfl⟩
  have h := tile_in_box i.1 hz
  have ht : ‖z - 0‖ ≤ 3 := by
    rw [sub_zero, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨abs_le.mpr ⟨by linarith [h.1.1], h.1.2⟩, abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩
  have hq := gridLift_close i ht
  simp only [Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_lt] at hq
  let a := gridLift i 0
  let b := gridLift i z
  change (a.1 - 1 / 2 < b.1 ∧ b.1 < a.1 - 1 / 2 + 1) ∧
    (a.2 - 1 / 2 < b.2 ∧ b.2 < a.2 - 1 / 2 + 1)
  exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

lemma gridCell_interior (i : Grid) :
    interior (gridCell i) = qPlane '' (gridLift i '' tileInterior i.1) := by
  let e := liftChart (gridLift i 0)
  let S := gridLift i '' tile i.1
  have hs : S ⊆ e.source := gridLift_chartSource i
  have hT : gridCell i ⊆ e.target := (e.mapsTo.mono hs Subset.rfl).image_subset
  have hImg : e.IsImage S (gridCell i) := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_right.mpr hs, inter_eq_right.mpr hT]
    rfl
  have h := hImg.interior.image_eq
  rw [inter_eq_right.mpr (interior_subset.trans hs),
    inter_eq_right.mpr (interior_subset.trans hT)] at h
  change qPlane '' interior ((gridLiftHomeo i) '' tile i.1) = _ at h
  rw [← (gridLiftHomeo i).image_interior, tileInterior_eq] at h
  exact h.symm

lemma gridCell_proper (i : Grid) : closure (interior (gridCell i)) = gridCell i := by
  have h : IsCompact (tile i.1) := isCompact_Icc.prod isCompact_Icc
  have hc : IsClosed (gridCell i) :=
    ((h.image (gridLiftHomeo i).continuous).image qPlane_cont).isClosed
  apply (closure_minimal interior_subset hc).antisymm
  rw [gridCell_interior, gridCell, ← tile_proper]
  exact (image_mono (image_closure_subset_closure_image (gridLiftHomeo i).continuous)).trans
    (image_closure_subset_closure_image qPlane_cont)

lemma circle_short_lift (x : UnitAddCircle) :
    ∃ u : ℝ, (u : UnitAddCircle) = x ∧ ‖u‖ = ‖x‖ := by
  let u := AddCircle.equivIoc (1 : ℝ) (-1 / 2) x
  have hu : ((u : ℝ) : UnitAddCircle) = x :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2)).symm_apply_apply x
  have hBound : |(u : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    have h := u.property
    change -(1 : ℝ) / 2 < (u : ℝ) ∧ (u : ℝ) ≤ -(1 : ℝ) / 2 + 1 at h
    simp only [abs_one]
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  exact ⟨u, hu, by rw [← hu, Real.norm_eq_abs, (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr hBound]⟩

lemma qPlane_short_lift (x : Torus) :
    ∃ u : ℝ × ℝ, qPlane u = x ∧ ‖u‖ = ‖x‖ := by
  obtain ⟨u, hu, hun⟩ := circle_short_lift x.1
  obtain ⟨v, hv, hvn⟩ := circle_short_lift x.2
  exact ⟨(u,v), Prod.ext hu hv, by simp only [Prod.norm_def, hun, hvn]⟩

lemma qPlane_small_inj {u v : ℝ × ℝ} (hu : ‖u‖ < 1 / 2) (hv : ‖v‖ < 1 / 2)
    (h : qPlane u = qPlane v) : u = v := by
  apply qPlane_fundamental_inj (-1 / 2) (-1 / 2) _ _ h
  · simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hu
    exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
      ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  · simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hv
    exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
      ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩

lemma qPlane_norm_le (u : ℝ × ℝ) : ‖qPlane u‖ ≤ ‖u‖ := by
  change max ‖(u.1 : UnitAddCircle)‖ ‖(u.2 : UnitAddCircle)‖ ≤ max ‖u.1‖ ‖u.2‖
  apply max_le_max <;> rw [UnitAddCircle.norm_eq, Real.norm_eq_abs] <;> simpa using round_le _ 0

lemma planeMap_norm (u : ℝ × ℝ) : ‖planeMap u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.1 + u.2‖ ‖u.1‖ ≤ 2 * ‖u‖
  have h₁ : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
  exact max_le (le_trans (norm_add_le _ _) (by linarith)) (by linarith [norm_nonneg u])

lemma planeInv_norm (u : ℝ × ℝ) : ‖planeInv u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.2‖ ‖u.1 - u.2‖ ≤ 2 * ‖u‖
  have h₁ : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
  exact max_le (by linarith [norm_nonneg u]) (le_trans (norm_sub_le _ _) (by linarith))

lemma planeMap_lift (p : ℝ × ℝ) : qPlane (planeMap p) = torusMap (qPlane p) := by
  apply Prod.ext
  · exact QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) _ _
  · rfl

lemma planeInv_lift (p : ℝ × ℝ) : qPlane (planeInv p) = torusMap.symm (qPlane p) := by
  apply Prod.ext
  · rfl
  · exact QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) _ _

lemma torus_lift_sub {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {F : Torus → Torus}
    (hA : ∀ u, qPlane (A u) = F (qPlane u)) (x y : Torus) : F (x - y) = F x - F y := by
  obtain ⟨u, rfl⟩ := qPlane_surj x
  obtain ⟨v, rfl⟩ := qPlane_surj y
  rw [← qPlane_sub, ← hA, map_sub, qPlane_sub, hA, hA]

lemma plaque_short_lift {F : Torus → Torus} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u, qPlane (A u) = F (qPlane u)) (hNorm : ∀ u, ‖A u‖ ≤ 2 * ‖u‖)
    {e : ℝ} (he : 0 ≤ e) (he' : 2 * e < 1 / 2)
    {x y : Torus} (hy : y ∈ plaque F (ENNReal.ofReal e) x) :
    ∃ p : ℝ × ℝ, qPlane p = y - x ∧ ∀ k : ℕ, ‖(A ^ k) p‖ ≤ e := by
  have hDist (k : ℕ) : ‖F^[k] y - F^[k] x‖ ≤ e := by
    rw [← dist_eq_norm_sub', ← edist_le_ofReal he]
    exact hy k
  choose p hp hpn using fun k : ℕ ↦ qPlane_short_lift (F^[k] y - F^[k] x)
  have hBound (k : ℕ) : ‖p k‖ ≤ e := (hpn k).trans_le (hDist k)
  have hStep (k : ℕ) : p (k + 1) = A (p k) := by
    apply qPlane_small_inj ((hBound _).trans_lt (by linarith))
      ((hNorm _).trans_lt (by linarith [hBound k]))
    rw [hp, hA, hp, Function.iterate_succ_apply', Function.iterate_succ_apply',
      torus_lift_sub hA]
  refine ⟨p 0, hp 0, fun k ↦ ?_⟩
  have hEq : (A ^ k) (p 0) = p k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change A ((A ^ k) (p 0)) = _
      rw [ih, hStep]
  rw [hEq]
  exact hBound _

lemma plaque_of_lift {F : Torus → Torus} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u, qPlane (A u) = F (qPlane u)) {e : ℝ} (he : 0 ≤ e)
    {x y : Torus} {p : ℝ × ℝ} (hp : qPlane p = y - x)
    (hNorm : ∀ k : ℕ, ‖(A ^ k) p‖ ≤ e) :
    y ∈ plaque F (ENNReal.ofReal e) x := by
  intro k
  rw [edist_le_ofReal he, dist_eq_norm_sub']
  have hEq : qPlane ((A ^ k) p) = F^[k] y - F^[k] x := by
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [pow_succ']
      change qPlane (A ((A ^ k) p)) = _
      rw [hA, ih, torus_lift_sub hA, Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [← hEq]
  exact (qPlane_norm_le _).trans (hNorm k)
lemma gridLift_diff_lattice {i j : Grid} {p r : ℝ × ℝ}
    (h : qPlane (gridLift i p) = qPlane (gridLift j r)) :
    ∃ m n : ℤ, p - lattice ((gridSize : ℤ) * m + j.2.1.val - i.2.1.val)
      ((gridSize : ℤ) * n + j.2.2.val - i.2.2.val) = r := by
  obtain ⟨m, n, hmn⟩ := (qPlane_kernel _).mp (by rw [qPlane_sub, h, sub_self] :
    qPlane (gridLift i p - gridLift j r) = 0)
  have hK := congrArg (fun z : ℝ × ℝ ↦ (gridSize : ℝ) • diagonalChange z) hmn
  change (gridSize : ℝ) • diagonalChange (gridLift i p - gridLift j r) =
    (gridSize : ℝ) • diagonalChange ((m : ℝ), (n : ℝ)) at hK
  rw [map_sub, smul_sub, gridLift_affine, gridLift_affine, diagonal_lattice] at hK
  simp only [smul_smul, mul_inv_cancel₀ (by positivity : (gridSize : ℝ) ≠ 0), one_smul] at hK
  refine ⟨m, n, Prod.ext ?_ ?_⟩
  · have hx := congrArg Prod.fst hK
    change _ = (gridSize : ℝ) * (lattice m n).1 at hx
    simp only [lattice, Prod.fst_add, Prod.fst_sub] at hx ⊢
    push_cast at hx ⊢
    norm_num [gridSize] at hx
    linear_combination hx
  · have hy := congrArg Prod.snd hK
    change _ = (gridSize : ℝ) * (lattice m n).2 at hy
    simp only [lattice, Prod.snd_add, Prod.snd_sub] at hy ⊢
    push_cast at hy ⊢
    norm_num [gridSize] at hy
    linear_combination hy

lemma gridInterior_unique {i j : Grid} {x : Torus}
    (hi : x ∈ interior (gridCell i)) (hj : x ∈ interior (gridCell j)) : i = j := by
  rw [gridCell_interior] at hi hj
  obtain ⟨_, ⟨p, hp, rfl⟩, hpi⟩ := hi
  obtain ⟨_, ⟨r, hr, rfl⟩, hrj⟩ := hj
  obtain ⟨m, n, heq⟩ := gridLift_diff_lattice (hpi.trans hrj.symm)
  have h := tileInterior_unique i.1 j.1 _ _ p hp (heq ▸ hr)
  have hi₁ := i.2.1.isLt
  have hi₂ := i.2.2.isLt
  have hj₁ := j.2.1.isLt
  have hj₂ := j.2.2.isLt
  change i.2.1.val < 4096 at hi₁
  change i.2.2.val < 4096 at hi₂
  change j.2.1.val < 4096 at hj₁
  change j.2.2.val < 4096 at hj₂
  have hm : (4096 : ℤ) * m + j.2.1.val - i.2.1.val = 0 := h.2.1
  have hn : (4096 : ℤ) * n + j.2.2.val - i.2.2.val = 0 := h.2.2
  exact Prod.ext h.1 (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

lemma grid_disjoint {i j : Fin (Fintype.card Grid)} (h : i ≠ j) :
    Disjoint (interior (gridCells i)) (interior (gridCells j)) := by
  exact Set.disjoint_left.mpr fun _ hi hj ↦ h (gridIndex.symm.injective (gridInterior_unique hi hj))

lemma grid_interior_nonempty (i : Grid) : (interior (gridCell i)).Nonempty := by
  have ht : (tileInterior i.1).Nonempty := by
    apply Set.Nonempty.prod <;> apply nonempty_Ioo.mpr
    · cases i.1 <;> simp [left, right] <;> linarith [golden_gt]
    · cases i.1 <;> simp [top] <;> linarith [golden_gt]
  rw [gridCell_interior]
  exact (ht.image _).image _

lemma grid_positive (i : Fin (Fintype.card Grid)) :
    0 < (volume : Measure Torus) (interior (gridCells i)) :=
  isOpen_interior.measure_pos volume (grid_interior_nonempty (gridIndex.symm i))

lemma tileBoundary_null (i : Bool) :
    (volume : Measure (ℝ × ℝ)) (tile i \ tileInterior i) = 0 := by
  have hSub : tileInterior i ⊆ tile i := by rw [← tileInterior_eq]; exact interior_subset
  have hMeas : MeasurableSet (tileInterior i) := by rw [← tileInterior_eq]; exact isOpen_interior.measurableSet
  have hMass : (volume : Measure (ℝ × ℝ)) (tile i) = volume (tileInterior i) := by
    simp only [tile, Rect, tileInterior, OpenRect, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Ioo, sub_zero]
  have hFin : (volume : Measure (ℝ × ℝ)) (tileInterior i) ≠ ⊤ := by
    simp only [tileInterior, OpenRect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [measure_sdiff hSub hMeas.nullMeasurableSet hFin, hMass, tsub_self]

lemma gridLift_diff_null (i : Grid) :
    (volume : Measure (ℝ × ℝ)) (gridLift i '' (tile i.1 \ tileInterior i.1)) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
  · have hf : Differentiable ℝ (gridLift i) := by
      unfold gridLift
      fun_prop
    exact hf.differentiableOn
  · exact tileBoundary_null i.1

lemma grid_boundary_null (i : Grid) :
    (volume : Measure Torus) (gridCell i \ interior (gridCell i)) = 0 := by
  have h : MeasurableSet (tile i.1 \ tileInterior i.1) :=
    (isClosed_Icc.prod isClosed_Icc).measurableSet.diff (by
      rw [← tileInterior_eq]; exact isOpen_interior.measurableSet)
  have hs : MeasurableSet (gridLift i '' (tile i.1 \ tileInterior i.1)) :=
    (gridLiftHomeo i).toMeasurableEquiv.measurableSet_image.mpr h
  have ht : gridLift i '' (tile i.1 \ tileInterior i.1) ⊆ (liftChart (gridLift i 0)).source :=
    (image_mono sdiff_subset).trans (gridLift_chartSource i)
  have hvol := qPlane_volume_image (gridLift i 0) hs ht
  rw [gridLift_diff_null] at hvol
  apply measure_mono_null _ hvol
  rw [gridCell_interior, gridCell]
  rintro x ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hx⟩
  exact ⟨gridLift i p, ⟨p, ⟨hp, fun h ↦ hx ⟨gridLift i p, ⟨p, h, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩

lemma grid_overlap_null (i j : Fin (Fintype.card Grid)) (h : i ≠ j) :
    (volume : Measure Torus) (gridCells i ∩ gridCells j) = 0 := by
  apply measure_mono_null _ (measure_union_null (grid_boundary_null (gridIndex.symm i))
    (grid_boundary_null (gridIndex.symm j)))
  intro x hx
  by_cases hi : x ∈ interior (gridCells i)
  · exact Or.inr ⟨hx.2, fun hj ↦ Set.disjoint_left.mp (grid_disjoint h) hi hj⟩
  · exact Or.inl ⟨hx.1, hi⟩


lemma bounded_expanding_axis {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (coord : (ℝ × ℝ) → ℝ) (hcoord : ∀ p, ‖coord p‖ ≤ ‖diagonalChange p‖)
    {r : ℝ} (hr : 1 < |r|) (hA : ∀ p, coord (A p) = r * coord p)
    {p : ℝ × ℝ} {e : ℝ} (hb : ∀ k : ℕ, ‖(A ^ k) p‖ ≤ e) :
    coord p = 0 := by
  by_contra hn
  have hc : 0 < |coord p| := abs_pos.mpr hn
  have hPow (k : ℕ) : coord ((A ^ k) p) = r ^ k * coord p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change coord (A ((A ^ k) p)) = _
      rw [hA, ih, pow_succ']
      ring
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop
    (3 * e / |coord p|)).exists
  have hBound := (hcoord ((A ^ k) p)).trans ((diagonalChange_norm _).trans
    (mul_le_mul_of_nonneg_left (hb k) (by norm_num)))
  rw [Real.norm_eq_abs, hPow, abs_mul, abs_pow] at hBound
  exact (not_lt_of_ge hBound) ((div_lt_iff₀ hc).mp hk)

lemma forward_axis {p : ℝ × ℝ} {e : ℝ} (h : ∀ k : ℕ, ‖(planeMap ^ k) p‖ ≤ e) :
    (diagonalChange p).1 = 0 := by
  apply bounded_expanding_axis (fun z ↦ (diagonalChange z).1) (fun z ↦ le_max_left _ _)
    (r := golden) (by simpa [abs_of_pos (zero_lt_one.trans golden_gt)] using golden_gt)
    (fun z ↦ congrArg Prod.fst (diagonal_planeMap z)) h

lemma backward_axis {p : ℝ × ℝ} {e : ℝ} (h : ∀ k : ℕ, ‖(planeInv ^ k) p‖ ≤ e) :
    (diagonalChange p).2 = 0 := by
  apply bounded_expanding_axis (fun z ↦ (diagonalChange z).2) (fun z ↦ le_max_right _ _)
    (r := -golden) (by simpa [abs_of_pos (zero_lt_one.trans golden_gt)] using golden_gt)
    (fun z ↦ congrArg Prod.snd (diagonal_planeInv z)) h

lemma axis_contraction {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {p : ℝ × ℝ} {r : ℝ}
    (hA : A p = r • p) (hr : |r| ≤ 1) (k : ℕ) : ‖(A ^ k) p‖ ≤ ‖p‖ := by
  have hPow : (A ^ k) p = (r ^ k) • p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change A ((A ^ k) p) = _
      rw [ih, map_smul, hA, smul_smul, mul_comm]
  rw [hPow, norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)

lemma forward_axis_contract {p : ℝ × ℝ} (hp : (diagonalChange p).1 = 0) (k : ℕ) :
    ‖(planeMap ^ k) p‖ ≤ ‖p‖ := by
  apply axis_contraction (r := 1 - golden) _ _ k
  · apply diagonalChange_inj
    rw [diagonal_planeMap, map_smul]
    exact Prod.ext (by simp [linear, hp]) rfl
  · exact abs_le.mpr ⟨by linarith [golden_lt], by linarith [golden_gt]⟩

lemma backward_axis_contract {p : ℝ × ℝ} (hp : (diagonalChange p).2 = 0) (k : ℕ) :
    ‖(planeInv ^ k) p‖ ≤ ‖p‖ := by
  apply axis_contraction (r := golden - 1) _ _ k
  · apply diagonalChange_inj
    rw [diagonal_planeInv, map_smul]
    exact Prod.ext rfl (by simp [hp])
  · exact abs_le.mpr ⟨by linarith [golden_gt], by linarith [golden_lt]⟩


abbrev plaqueRadius : ℝ := 1 / 16

abbrev gridRadius : ℝ := 1 / 256

abbrev stablePlaque (x : Torus) : Set Torus :=
  plaque torusMap (ENNReal.ofReal plaqueRadius) x

abbrev unstablePlaque (x : Torus) : Set Torus :=
  plaque torusMap.symm (ENNReal.ofReal plaqueRadius) x

lemma torus_expansive (x y : Torus)
    (hs : y ∈ plaque torusMap (ENNReal.ofReal plaqueRadius + ENNReal.ofReal plaqueRadius) x)
    (hu : y ∈ plaque torusMap.symm (ENNReal.ofReal plaqueRadius + ENNReal.ofReal plaqueRadius) x) :
    x = y := by
  rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ plaqueRadius) (by norm_num : 0 ≤ plaqueRadius)] at hs hu
  obtain ⟨p, hqp, hp⟩ := plaque_short_lift planeMap_lift planeMap_norm (by norm_num)
    (by norm_num) hs
  obtain ⟨r, hqr, hr⟩ := plaque_short_lift planeInv_lift planeInv_norm (by norm_num)
    (by norm_num) hu
  have hp₀ : ‖p‖ ≤ plaqueRadius + plaqueRadius := by simpa using hp 0
  have hr₀ : ‖r‖ ≤ plaqueRadius + plaqueRadius := by simpa using hr 0
  have hpr : p = r := qPlane_small_inj (hp₀.trans_lt (by norm_num)) (hr₀.trans_lt (by norm_num))
    (hqp.trans hqr.symm)
  have hpZero : p = 0 := by
    apply diagonalChange_inj
    rw [map_zero]
    exact Prod.ext (forward_axis hp) (hpr ▸ backward_axis hr)
  rw [hpZero, qPlane_zero, eq_comm, sub_eq_zero] at hqp
  exact hqp.symm

lemma plaque_pair {F : Torus → Torus} {ε : ℝ≥0∞} {x y z : Torus}
    (hy : y ∈ plaque F ε x) (hz : z ∈ plaque F ε x) :
    z ∈ plaque F (ε + ε) y := by
  intro k
  apply (edist_triangle (F^[k] y) (F^[k] x) (F^[k] z)).trans
  exact add_le_add ((edist_comm _ _).trans_le (hy k)) (hz k)

lemma torus_bracket_unique {x y z w : Torus}
    (hz : z ∈ stablePlaque x ∩ unstablePlaque y) (hw : w ∈ stablePlaque x ∩ unstablePlaque y) :
    z = w :=
  torus_expansive z w (plaque_pair hz.1 hw.1) (plaque_pair hz.2 hw.2)

def diagonalUnchange (z : ℝ × ℝ) : ℝ × ℝ :=
  (golden ^ 2 + 1)⁻¹ • diagonalChange z

lemma diagonal_unchange (z : ℝ × ℝ) : diagonalChange (diagonalUnchange z) = z := by
  rw [diagonalUnchange, map_smul, diagonalChange_sq, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

lemma diagonalUnchange_norm (z : ℝ × ℝ) : ‖diagonalUnchange z‖ ≤ 3 * ‖z‖ := by
  have hBase : (1 : ℝ) ≤ golden ^ 2 + 1 := by linarith [sq_nonneg golden]
  rw [diagonalUnchange, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hBase)).trans
    (diagonalChange_norm z)

lemma torus_bracket (x y : Torus) (hxy : edist x y < ENNReal.ofReal gridRadius) :
    ∃! z, z ∈ stablePlaque x ∩ unstablePlaque y := by
  obtain ⟨p, hp, hpn⟩ := qPlane_short_lift (y - x)
  have hpLt : ‖p‖ < gridRadius := by
    rw [hpn, ← dist_eq_norm_sub']
    exact edist_lt_ofReal.mp hxy
  let v := diagonalUnchange (0, (diagonalChange p).2)
  let w := diagonalUnchange (-(diagonalChange p).1, 0)
  have hv : diagonalChange v = (0, (diagonalChange p).2) := diagonal_unchange _
  have hw : diagonalChange w = (-(diagonalChange p).1, 0) := diagonal_unchange _
  have hDiff : v - w = p := by
    apply diagonalChange_inj
    rw [map_sub, hv, hw]
    exact Prod.ext (by simp) (by simp)
  have hSmall (q : ℝ × ℝ) (hq : ‖q‖ ≤ ‖diagonalChange p‖) :
      ‖diagonalUnchange q‖ ≤ plaqueRadius :=
    (diagonalUnchange_norm q).trans (by
      have h := diagonalChange_norm p
      norm_num [plaqueRadius, gridRadius] at hpLt ⊢
      linarith)
  have hvSmall : ‖v‖ ≤ plaqueRadius := hSmall _ (by simp [Prod.norm_def])
  have hwSmall : ‖w‖ ≤ plaqueRadius := hSmall _ (by simp [Prod.norm_def])
  let z := qPlane v + x
  have hz₁ : qPlane v = z - x := (add_sub_cancel_right ..).symm
  have hz₂ : qPlane w = z - y := by
    have h := congrArg qPlane hDiff
    rw [qPlane_sub, hp] at h
    dsimp [z]
    rw [sub_eq_sub_iff_add_eq_add] at h
    exact eq_sub_of_add_eq ((add_comm _ _).trans h.symm)
  have hz : z ∈ stablePlaque x ∩ unstablePlaque y := by
    exact ⟨plaque_of_lift planeMap_lift (by norm_num) hz₁ fun k ↦
      (forward_axis_contract (congrArg Prod.fst hv) k).trans hvSmall,
      plaque_of_lift planeInv_lift (by norm_num) hz₂ fun k ↦
        (backward_axis_contract (congrArg Prod.snd hw) k).trans hwSmall⟩
  exact ⟨z, hz, fun u hu ↦ torus_bracket_unique hu hz⟩

lemma gridLift_tile_close {i : Grid} {p r : ℝ × ℝ}
    (hp : p ∈ tile i.1) (hr : r ∈ tile i.1) :
    ‖gridLift i p - gridLift i r‖ < gridRadius := by
  apply gridLift_close
  have hp' := tile_in_box i.1 hp
  have hr' := tile_in_box i.1 hr
  rw [norm_prod_le_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le]
  exact ⟨⟨by linarith [hp'.1.1, hr'.1.2], by linarith [hp'.1.2, hr'.1.1]⟩,
    ⟨by linarith [hp'.2.1, hr'.2.2], by linarith [hp'.2.2, hr'.2.1]⟩⟩

lemma gridLift_axis_diff (i : Grid) (p r : ℝ × ℝ) :
    diagonalChange (gridLift i r - gridLift i p) = (gridSize : ℝ)⁻¹ • (r - p) := by
  rw [map_sub, gridLift_affine, gridLift_affine, ← smul_sub, add_sub_add_right_eq_sub]

lemma plaque_iff_axis {F : Torus → Torus} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u, qPlane (A u) = F (qPlane u)) (hNorm : ∀ u, ‖A u‖ ≤ 2 * ‖u‖)
    (coord : (ℝ × ℝ) → ℝ) {p : ℝ × ℝ} {x y : Torus}
    (hp : qPlane p = y - x) (hpSmall : ‖p‖ ≤ plaqueRadius)
    (hAxis : (∀ k : ℕ, ‖(A ^ k) p‖ ≤ plaqueRadius) → coord p = 0)
    (hContract : coord p = 0 → ∀ k : ℕ, ‖(A ^ k) p‖ ≤ ‖p‖) :
    y ∈ plaque F (ENNReal.ofReal plaqueRadius) x ↔ coord p = 0 := by
  constructor
  · intro hy
    obtain ⟨q, hq, hb⟩ := plaque_short_lift hA hNorm (by norm_num) (by norm_num) hy
    have hqSmall : ‖q‖ ≤ plaqueRadius := by simpa using hb 0
    have heq := qPlane_small_inj (hpSmall.trans_lt (by norm_num)) (hqSmall.trans_lt (by norm_num))
      (hp.trans hq.symm)
    exact hAxis (heq ▸ hb)
  · intro h
    exact plaque_of_lift hA (by norm_num) hp fun k ↦ (hContract h k).trans hpSmall

lemma grid_stable_iff {i : Grid} {p r : ℝ × ℝ} (hp : p ∈ tile i.1) (hr : r ∈ tile i.1) :
    qPlane (gridLift i r) ∈ stablePlaque (qPlane (gridLift i p)) ↔ r.1 = p.1 := by
  rw [plaque_iff_axis planeMap_lift planeMap_norm (fun u ↦ (diagonalChange u).1)
    (qPlane_sub _ _) ((gridLift_tile_close hr hp).le.trans (by norm_num))
    forward_axis forward_axis_contract]
  rw [gridLift_axis_diff]
  change (gridSize : ℝ)⁻¹ * (r.1 - p.1) = 0 ↔ r.1 = p.1
  rw [mul_eq_zero, sub_eq_zero]
  simp [gridSize]

lemma grid_unstable_iff {i : Grid} {p r : ℝ × ℝ} (hp : p ∈ tile i.1) (hr : r ∈ tile i.1) :
    qPlane (gridLift i r) ∈ unstablePlaque (qPlane (gridLift i p)) ↔ r.2 = p.2 := by
  rw [plaque_iff_axis planeInv_lift planeInv_norm (fun u ↦ (diagonalChange u).2)
    (qPlane_sub _ _) ((gridLift_tile_close hr hp).le.trans (by norm_num))
    backward_axis backward_axis_contract]
  rw [gridLift_axis_diff]
  change (gridSize : ℝ)⁻¹ * (r.2 - p.2) = 0 ↔ r.2 = p.2
  rw [mul_eq_zero, sub_eq_zero]
  simp [gridSize]

lemma grid_rectangle (i : Grid) {x y : Torus} (hx : x ∈ gridCell i) (hy : y ∈ gridCell i) :
    edist x y < ENNReal.ofReal gridRadius ∧ stablePlaque x ∩ unstablePlaque y ⊆ gridCell i := by
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hy
  have hxy : edist (qPlane (gridLift i p)) (qPlane (gridLift i r)) < ENNReal.ofReal gridRadius := by
    rw [edist_lt_ofReal, dist_eq_norm_sub, ← qPlane_sub]
    exact (qPlane_norm_le _).trans_lt (gridLift_tile_close hp hr)
  refine ⟨hxy, fun z hz ↦ ?_⟩
  let s := (p.1, r.2)
  have hs : s ∈ tile i.1 := ⟨hp.1, hr.2⟩
  have hBracket : qPlane (gridLift i s) ∈ stablePlaque (qPlane (gridLift i p)) ∩
      unstablePlaque (qPlane (gridLift i r)) :=
    ⟨(grid_stable_iff hp hs).mpr rfl, (grid_unstable_iff hr hs).mpr rfl⟩
  rw [torus_bracket_unique hz hBracket]
  exact ⟨gridLift i s, ⟨s, hs, rfl⟩, rfl⟩

lemma grid_transition_lift (i j : Grid) (m n : ℤ) (p r : ℝ × ℝ) :
    let m' : ℤ := gridSize * m + j.2.1.val - (i.2.1.val + i.2.2.val : ℤ)
    let n' : ℤ := gridSize * n + j.2.2.val - i.2.1.val
    planeMap (gridLift i p) - gridLift j r = ((m : ℝ), (n : ℝ)) ↔
      linear p - lattice m' n' = r := by
  let m' : ℤ := gridSize * m + j.2.1.val - (i.2.1.val + i.2.2.val : ℤ)
  let n' : ℤ := gridSize * n + j.2.2.val - i.2.1.val
  change _ ↔ linear p - lattice m' n' = r
  let a := lattice (i.2.1.val + i.2.2.val) i.2.1.val
  let b := lattice j.2.1.val j.2.2.val
  let t := (gridSize : ℝ) • lattice m n
  let D := fun z : ℝ × ℝ ↦ (gridSize : ℝ) • diagonalChange z
  have hScale : (gridSize : ℝ) ≠ 0 := by positivity
  have hD : Injective D := (smul_right_injective _ hScale).comp diagonalChange_inj
  have hLeft : D (planeMap (gridLift i p) - gridLift j r) = linear p + a - (r + b) := by
    unfold D
    rw [map_sub, diagonal_planeMap, gridLift_affine, gridLift_affine]
    have hLin (z : ℝ × ℝ) (c : ℝ) :
        linear (c • (p + z)) = c • (linear p + linear z) := by
      apply Prod.ext <;> simp [linear] <;> ring
    rw [hLin, linear_lattice, ← smul_sub, smul_smul, mul_inv_cancel₀ hScale, one_smul]
  have hRight : D ((m : ℝ), (n : ℝ)) = t := rfl
  have hLat : lattice m' n' = t + b - a := by
    apply Prod.ext <;>
      simp only [m', n', t, a, b, lattice, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      push_cast <;> ring
  rw [← hD.eq_iff, hLeft, hRight, hLat]
  constructor
  · intro h
    calc
      linear p - (t + b - a) = (linear p + a - (r + b)) - t + r := by abel
      _ = r := by rw [h, sub_self, zero_add]
  · intro h
    calc
      linear p + a - (r + b) = (linear p - (t + b - a)) - r + t := by abel
      _ = t := by rw [h, sub_self, zero_add]

lemma grid_transition {i j : Grid} {p r : ℝ × ℝ}
    (h : torusMap (qPlane (gridLift i p)) = qPlane (gridLift j r)) :
    ∃ m n : ℤ, linear p - lattice m n = r ∧
      ∀ v, torusMap (qPlane (gridLift i v)) = qPlane (gridLift j (linear v - lattice m n)) := by
  have hKer : qPlane (planeMap (gridLift i p) - gridLift j r) = 0 := by
    rw [qPlane_sub, planeMap_lift, h, sub_self]
  obtain ⟨m, n, hmn⟩ := (qPlane_kernel _).mp hKer
  refine ⟨_, _, (grid_transition_lift i j m n p r).mp hmn, fun v ↦ ?_⟩
  rw [← planeMap_lift]
  apply sub_eq_zero.mp
  rw [← qPlane_sub, (grid_transition_lift i j m n v _).mpr rfl, qPlane_int]

lemma grid_markov_step (i j : Grid) (x : Torus) (hx : x ∈ interior (gridCell i))
    (hy : torusMap x ∈ interior (gridCell j)) :
    torusMap '' (stablePlaque x ∩ gridCell i) ⊆ stablePlaque (torusMap x) ∩ gridCell j ∧
    torusMap.symm '' (unstablePlaque (torusMap x) ∩ gridCell j) ⊆
      unstablePlaque x ∩ gridCell i := by
  rw [gridCell_interior] at hx hy
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨r, hr, rfl⟩, hrp⟩ := hy
  obtain ⟨m, n, hEq, hMap⟩ := grid_transition hrp.symm
  have hCross := linear_tile_crosses i.1 j.1 m n p hp (hEq ▸ hr)
  have hpC : p ∈ tile i.1 := interior_subset (tileInterior_eq i.1 ▸ hp)
  have hrC : r ∈ tile j.1 := interior_subset (tileInterior_eq j.1 ▸ hr)
  have hg : 0 < golden := zero_lt_one.trans golden_gt
  have hc : 1 - golden ≤ 0 := sub_nonpos.mpr golden_gt.le
  constructor
  · rintro _ ⟨y, ⟨hyS, hyR⟩, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hyR
    have hvx := (grid_stable_iff hpC hv).mp hyS
    let s := linear v - lattice m n
    have hsx : s.1 = r.1 := by
      rw [← hEq]
      change golden * v.1 - (lattice m n).1 = golden * p.1 - (lattice m n).1
      rw [hvx]
    have hs : s ∈ tile j.1 := by
      refine ⟨?_, ?_⟩
      · change s.1 ∈ Icc (left j.1) (right j.1)
        rw [hsx]
        exact hrC.1
      · change 0 ≤ (1 - golden) * v.2 - (lattice m n).2 ∧
          (1 - golden) * v.2 - (lattice m n).2 ≤ top j.1
        have hv₀ : 0 ≤ v.2 := hv.2.1
        have hvT : v.2 ≤ top i.1 := hv.2.2
        exact ⟨by linarith [mul_le_mul_of_nonpos_left hvT hc, hCross.2.1],
          by linarith [mul_nonpos_of_nonpos_of_nonneg hc hv₀, hCross.2.2]⟩
    rw [hMap v, ← hrp]
    exact ⟨(grid_stable_iff hrC hs).mpr hsx, gridLift j s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨y, ⟨hyU, hyR⟩, rfl⟩
    rw [← hrp] at hyU
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hyR
    have hvy := (grid_unstable_iff hrC hv).mp hyU
    let s := ((v.1 + (lattice m n).1) / golden, p.2)
    have hs : s ∈ tile i.1 := by
      refine ⟨?_, hpC.2⟩
      change left i.1 ≤ (v.1 + (lattice m n).1) / golden ∧
        (v.1 + (lattice m n).1) / golden ≤ right i.1
      have hvL : left j.1 ≤ v.1 := hv.1.1
      have hvR : v.1 ≤ right j.1 := hv.1.2
      exact ⟨(le_div_iff₀ hg).mpr (by linarith [hCross.1.1]),
        (div_le_iff₀ hg).mpr (by linarith [hCross.1.2])⟩
    have hsEq : linear s - lattice m n = v := by
      apply Prod.ext
      · change golden * ((v.1 + (lattice m n).1) / golden) - (lattice m n).1 = v.1
        rw [mul_div_cancel₀ (v.1 + (lattice m n).1) hg.ne', add_sub_cancel_right]
      · exact (congrArg Prod.snd hEq).trans hvy.symm
    have hsInv : torusMap.symm (qPlane (gridLift j v)) = qPlane (gridLift i s) := by
      apply torusMap.injective
      rw [Equiv.apply_symm_apply, hMap s, hsEq]
    rw [hsInv]
    exact ⟨(grid_unstable_iff hpC hs).mpr rfl, gridLift i s, ⟨s, hs, rfl⟩, rfl⟩

lemma grid_markov_geometry :
    IsMarkovPartition torusDiffeo gridCells ∧
    (∀ i j, i ≠ j → (volume : Measure Torus) (gridCells i ∩ gridCells j) = 0) := by
  refine ⟨?_, grid_overlap_null⟩
  refine ⟨ENNReal.ofReal plaqueRadius, ENNReal.ofReal gridRadius, by norm_num,
    ENNReal.ofReal_le_ofReal (by norm_num), ENNReal.ofReal_lt_top, ?_⟩
  refine ⟨torus_expansive, torus_bracket, grid_cover, ?_, fun _ _ h ↦ grid_disjoint h, ?_⟩
  · intro j
    exact ⟨(grid_interior_nonempty (gridIndex.symm j)).mono interior_subset,
      gridCell_proper (gridIndex.symm j), fun _ hx _ hy ↦ grid_rectangle _ hx hy⟩
  · intro i j x hx hy
    exact grid_markov_step (gridIndex.symm i) (gridIndex.symm j) x hx hy

end

end OMA.Mo26834

open Set MeasureTheory OMA.Mo26834 OMA.S_mo_26834
open scoped Manifold ContDiff Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_26834.main := by
  refine ⟨2, by decide, Torus, inferInstance, torusCharted, inferInstance, torusManifold, ?_⟩
  have hms : borel Torus = (inferInstance : MeasurableSpace Torus) := BorelSpace.measurable_eq.symm
  try rw [hms]
  obtain ⟨hm, hNull⟩ := grid_markov_geometry
  have hBase₀ : 0 < (volume : Measure Torus) univ := by rw [torus_volume_univ]; exact zero_lt_one
  have hBaseFin : (volume : Measure Torus) univ < ⊤ := by rw [torus_volume_univ]; exact ENNReal.one_lt_top
  have hMeas (x : Torus) : Measurable (chartDensity flatMetric x) := by
    rw [show chartDensity flatMetric x = 1 from funext (flat_density x)]
    exact measurable_const
  obtain ⟨g, ν, ha, hv, h₀, hFin, hEq⟩ := equalize_markov flatMetric torusDiffeo volume
    flat_anosov flat_volume hMeas hBase₀ hBaseFin grid_card gridCells hm hNull grid_positive
  exact ⟨g, torusDiffeo, ν, Fintype.card Grid, gridCells, ha, hv, h₀, hFin, grid_card, hm, hEq⟩
