import OMAStatements.S_mo_377447
import Mathlib

namespace OMA.S_mo_377447
noncomputable section
def xy (x y : ℝ) : Pt := !₂[x, y]
def seed : Fin 4 → Pt := ![xy 0 0, xy 1 (1/100), xy 3 (-1/100), xy 4 0]
def flat : Fin 4 → Pt := ![xy 0 0, xy 1 0, xy 3 0, xy 4 0]
variable {n : ℕ}

namespace Contact

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-416423.lean#L169-L169 (via LTS Wiki)
lemma segP (u v : Pt) : IsPreconnected (segment ℝ u v) := (convex_segment u v).isPreconnected

/-- A covered edge leaves the first closed disk through a point shared
with another disk. Use the two closed sets argument of the following lemma. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-140413.lean#L317-L330 (via LTS Wiki)
theorem crossing {q : Fin n → Pt} {r : Fin n → ℝ} {i j : Fin n}
    (hp : Packing q r) (hij : i ≠ j) (hc : Covered q r i j) :
    ∃ x ∈ segment ℝ (q i) (q j), dist x (q i) ≤ r i ∧
      ∃ k, k ≠ i ∧ dist x (q k) ≤ r k := by
  let D := fun k => Metric.closedBall (q k) (r k)
  let U := ⋃ k : {k : Fin n // k ≠ i}, D k.val
  have hU : IsClosed U := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have hs : segment ℝ (q i) (q j) ⊆ D i ∪ U := by
    intro x hx
    obtain ⟨k,hk⟩ := hc x hx
    by_cases hki : k = i
    · subst k
      exact Or.inl (Metric.mem_closedBall.mpr hk)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hki⟩, Metric.mem_closedBall.mpr hk⟩)
  have hd (k) : q k ∈ D k := Metric.mem_closedBall_self (hp.1 k).le
  obtain ⟨x,hx,hi,hu⟩ := isPreconnected_closed_iff.mp (segP (q i) (q j)) (D i) U
    Metric.isClosed_closedBall hU hs ⟨q i, left_mem_segment ℝ _ _, hd i⟩
    ⟨q j, right_mem_segment ℝ _ _, Set.mem_iUnion.mpr ⟨⟨j,hij.symm⟩, hd j⟩⟩
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hu
  exact ⟨x, hx, Metric.mem_closedBall.mp hi, k.val, k.property, Metric.mem_closedBall.mp hk⟩

end Contact

theorem contact {q : Fin n → Pt} {r : Fin n → ℝ} {i j : Fin n}
    (hp : Packing q r) (he : Clear q i j) :
    Covered q r i j ↔ r i + r j = dist (q i) (q j) := by
  constructor
  · intro hc
    obtain ⟨x,hx,hi,k,hki,hk⟩ := Contact.crossing hp he.1 hc
    rw [dist_comm x (q i)] at hi
    have ht := dist_triangle (q i) x (q k)
    have hb := hp.2 i k hki.symm
    have hdist : r i + r k = dist (q i) (q k) := by linarith
    have hxk : Wbtw ℝ (q i) x (q k) := dist_add_dist_eq_iff.mp (by linarith)
    have hxj : Wbtw ℝ (q i) x (q j) := mem_segment_iff_wbtw.mp hx
    have hne : x ≠ q i := by
      rintro rfl
      linarith [hp.1 i]
    have hray := hxk.sameRay_vsub_left.symm.trans hxj.sameRay_vsub_left
      (fun h0 => (hne (vsub_eq_zero_iff_eq.mp h0)).elim)
    have hkj : k = j := by
      by_contra h
      rcases wbtw_total_of_sameRay_vsub_left hray with hbetween | hbetween
      · exact (he.2 k hki h).ne hbetween.dist_add_dist.symm
      · linarith [hbetween.dist_add_dist, hp.1 j, hp.2 i j he.1, hp.2 j k (Ne.symm h)]
    exact hkj ▸ hdist
  · intro h x hx
    by_cases hi : dist x (q i) ≤ r i
    · exact ⟨i,hi⟩
    · refine ⟨j, ?_⟩
      rw [dist_comm x (q i)] at hi
      linarith [dist_add_dist_of_mem_segment hx]

namespace Fitting

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos89.erdos_89.R1.H2.R3.H2.R1.H1.lean#L32-L35 (via LTS Wiki)
theorem dist_sq_coord (x y : Pt) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-512731.lean#L70-L77 (via LTS Wiki)
theorem one_le_abs_add_abs {s c : ℝ} (hu : s^2 + c^2 = 1) :
    1 ≤ |s| + |c| := by
  have hsq : (|s| + |c|) ^ 2 ≥ 1 := by
    have h1 : |s| ^ 2 = s ^ 2 := sq_abs _
    have h2 : |c| ^ 2 = c ^ 2 := sq_abs _
    nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg c)]
  nlinarith [abs_nonneg s, abs_nonneg c]

/-- Projection onto the unit normal gives a lower bound for any displacement
taking a point to the line. -/
theorem normal_le {s c b : ℝ} (p q : Pt) (hu : s^2 + c^2 = 1)
    (hq : s * q 0 + c * q 1 + b = 0) :
    |s * p 0 + c * p 1 + b| ≤ dist p q := by
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_sq_coord]
  rw [show s * p 0 + c * p 1 + b = s * (p 0 - q 0) + c * (p 1 - q 1) by linarith]
  calc
    _ ≤ (s * (p 0 - q 0) + c * (p 1 - q 1)) ^ 2 +
        (c * (p 0 - q 0) - s * (p 1 - q 1)) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = (s^2 + c^2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    _ = _ := by rw [hu, one_mul]

/-- The two outside displacements pay at least four times the horizontal
normal component, whereas the middle two can save at most twice that. -/
theorem budget {s c b d₀ d₁ d₂ d₃ : ℝ}
    (hu : s^2 + c^2 = 1) (ha : d₀ + (d₁ + (d₂ + d₃)) ≤ 1/50)
    (h₀ : |b| ≤ d₀) (h₁ : |s + c * (1/100) + b| ≤ d₁)
    (h₂ : |s * 3 + c * (-1/100) + b| ≤ d₂) (h₃ : |s * 4 + b| ≤ d₃) :
    s = 0 ∧ c ≠ 0 ∧ b = 0 ∧ d₀ = 0 ∧ d₁ = 1/100 ∧ d₂ = 1/100 ∧ d₃ = 0 := by
  have ho : 4 * |s| ≤ d₀ + d₃ := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
    rw [abs_le] at h₀ h₃ ⊢
    constructor <;> linarith only [h₀, h₃]
  have hi : (1/50) * |c| ≤ d₁ + d₂ + 2 * |s| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1/50), ← abs_mul]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁, h₂, le_abs_self s, neg_le_abs s]
  have hs : s = 0 := abs_eq_zero.mp (by
    linarith only [one_le_abs_add_abs hu, ho, hi, ha, abs_nonneg s])
  subst s
  have hc : |c| = 1 := by
    nlinarith [sq_abs c, abs_nonneg c]
  have hcn : c ≠ 0 := by intro e; simp [e] at hc
  have h₃' : |b| ≤ d₃ := by simpa using h₃
  rw [abs_zero, hc] at hi
  have hb : b = 0 := abs_eq_zero.mp (by linarith only [ha, hi, h₀, h₃', abs_nonneg b])
  subst b
  norm_num [abs_mul, hc] at h₀ h₁ h₂ h₃
  exact ⟨rfl, hcn, rfl, by linarith, by linarith, by linarith, by linarith⟩

end Fitting

theorem line_fit {q : Fin 4 → Pt} (hl : OnLine q) (hs : cost seed q ≤ 1/50) :
    q = flat := by
  obtain ⟨s, c, b, hu, hq⟩ := hl
  have h (i : Fin 4) := Fitting.normal_le (seed i) (q i) hu (hq i)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  change |s * 0 + c * 0 + b| ≤ _ at h₀
  change |s * 1 + c * (1/100) + b| ≤ _ at h₁
  change |s * 3 + c * (-1/100) + b| ≤ _ at h₂
  change |s * 4 + c * 0 + b| ≤ _ at h₃
  simp only [mul_zero, zero_add, add_zero, mul_one] at h₀ h₁ h₃
  simp only [cost, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  obtain ⟨es, hc, eb, e₀, e₁, e₂, e₃⟩ := Fitting.budget hu hs h₀ h₁ h₂ h₃
  subst s b
  have hv (i : Fin 4) : q i 1 = 0 := by simpa [hc] using hq i
  have hd (i : Fin 4) : dist (seed i) (q i) = |seed i 1| := by
    fin_cases i
    · exact e₀.trans (show (0:ℝ) = |0| from abs_zero.symm)
    · exact e₁.trans (show (1:ℝ)/100 = |1/100| by norm_num)
    · exact e₂.trans (show (1:ℝ)/100 = |-1/100| by norm_num)
    · exact e₃.trans (show (0:ℝ) = |0| from abs_zero.symm)
  funext i
  have hx : q i 0 = seed i 0 := by
    have he := Fitting.dist_sq_coord (seed i) (q i)
    rw [hd, sq_abs, hv, sub_zero] at he
    nlinarith [sq_nonneg (seed i 0 - q i 0)]
  ext j
  fin_cases j
  · change q i 0 = flat i 0
    rw [hx]
    fin_cases i <;> rfl
  · change q i 1 = flat i 1
    rw [hv]
    fin_cases i <;> rfl

namespace Tri

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-231062.lean#L23-L26 (via LTS Wiki)
private lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem seed_edges :
    dist (seed 0) (seed 1) ≤ 11/10 ∧ dist (seed 2) (seed 3) ≤ 11/10 ∧
    3 ≤ dist (seed 0) (seed 2) ∧ 3 ≤ dist (seed 1) (seed 3) := by
  rw [show seed 2 = xy 3 (-1/100) from rfl, show seed 3 = xy 4 0 from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_sq_eq]
    norm_num [seed, xy]
  · apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_sq_eq]
    norm_num [seed, xy]
  · apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    rw [dist_sq_eq]
    norm_num [seed, xy]
  · apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    rw [dist_sq_eq]
    norm_num [seed, xy]

theorem perturb {q : Fin 4 → Pt} (hs : cost seed q ≤ 1/50) (u v : Fin 4) :
    dist (q u) (q v) ≤ dist (seed u) (seed v) + 1/25 ∧
    dist (seed u) (seed v) ≤ dist (q u) (q v) + 1/25 := by
  have he (t : Fin 4) : dist (seed t) (q t) ≤ 1/50 := by
    refine le_trans ?_ hs
    exact Finset.single_le_sum (f := fun j => dist (seed j) (q j))
      (fun _ _ => dist_nonneg) (Finset.mem_univ t)
  constructor
  · have h := dist_triangle4 (q u) (seed u) (seed v) (q v)
    rw [dist_comm (q u) (seed u)] at h
    linarith [he u, he v]
  · have h := dist_triangle4 (seed u) (q u) (q v) (seed v)
    rw [dist_comm (q v) (seed v)] at h
    linarith [he u, he v]

end Tri

theorem no_triangle {q : Fin 4 → Pt} {r : Fin 4 → ℝ} (hp : Packing q r)
    (hs : cost seed q ≤ 1/50) {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (a : r i + r j = dist (q i) (q j)) (b : r j + r k = dist (q j) (q k))
    (c : r k + r i = dist (q k) (q i)) : False := by
  obtain ⟨d01, d23, d02, d13⟩ := Tri.seed_edges
  have hsum : r 0 + r 1 + r 2 + r 3 ≤ 23/10 := by
    linarith only [hp.2 0 1 (by decide), hp.2 2 3 (by decide), d01, d23,
      (Tri.perturb hs 0 1).1, (Tri.perturb hs 2 3).1]
  have h02 : r 0 + r 2 ≠ dist (q 0) (q 2) := by
    linarith only [hsum, hp.1 1, hp.1 3, d02, (Tri.perturb hs 0 2).2]
  have h13 : r 1 + r 3 ≠ dist (q 1) (q 3) := by
    linarith only [hsum, hp.1 0, hp.1 2, d13, (Tri.perturb hs 1 3).2]
  have parity (u v : Fin 4) (hne : u ≠ v) (h : r u + r v = dist (q u) (q v)) :
      u.val % 2 ≠ v.val % 2 := by
    intro he
    have cases' : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by omega
    rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h02 h
    · rw [add_comm, dist_comm] at h
      exact h02 h
    · exact h13 h
    · rw [add_comm, dist_comm] at h
      exact h13 h
  have ab := parity i j hij a
  have bc := parity j k hjk b
  have ca := parity k i hki c
  omega
namespace Approx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-269677.lean#L5-L9 (via LTS Wiki)
private lemma dist_fin2_eq (a₁ b₁ a₂ b₂ : ℝ) :
    dist (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) !₂[a₂, b₂] =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem horizon (x y : ℝ) : dist (xy x 0) (xy y 0) = |x-y| := by
  simp [xy, dist_fin2_eq, Real.sqrt_sq_eq_abs]

private theorem vertical (x y : ℝ) : dist (xy x y) (xy x 0) = |y| := by
  simp [xy, dist_fin2_eq, Real.sqrt_sq_eq_abs]

private def centers (e : ℝ) : Fin 4 → Pt := ![xy (-e) 0, xy 1 0, xy 3 0, xy (4+e) 0]
private def radii (e : ℝ) : Fin 4 → ℝ := ![e, 1, 1, e]

private theorem pack {e : ℝ} (he : 0 < e) : Packing (centers e) (radii e) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [radii, he]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [centers, radii, horizon]
    all_goals rw [le_abs]; first | left; linarith | right; linarith

/-- A nonconsecutive pair has one of the two middle centers between
its endpoints. Every remaining pair is tangent. -/
private theorem tangent {e : ℝ} (he : 0 < e) (i j : Fin 4) (h : Clear (centers e) i j) :
    radii e i + radii e j = dist (centers e i) (centers e j) := by
  have h₁ := h.2 1
  have h₂ := h.2 2
  have h₀ := h.1
  fin_cases i <;> fin_cases j <;>
    first | exact (h₀ rfl).elim |
      norm_num [centers, radii, horizon, Matrix.cons_val_two] at h₁ h₂ ⊢
  all_goals simp only [abs_eq_max_neg, max_def] at *; grind

end Approx

open Approx in
theorem approx_line (e : ℝ) (he : 0 < e) :
    ∃ (q : Fin 4 → Pt) (r : Fin 4 → ℝ), Packing q r ∧ OnLine q ∧
      (∀ i j, Clear q i j → r i + r j = dist (q i) (q j)) ∧ cost seed q = 1/50 + 2*e := by
  refine ⟨centers e, radii e, pack he, ?_, tangent he, ?_⟩
  · refine ⟨0, 1, 0, by norm_num, ?_⟩
    intro i
    fin_cases i <;> simp [centers, xy]
  · norm_num [cost, Fin.sum_univ_four, seed, centers, horizon, vertical, abs_of_pos he,
      Matrix.cons_val_two, Matrix.cons_val_three]
    ring

open Approx in
theorem flat_bad {r : Fin 4 → ℝ} (hp : Packing flat r) :
    ¬ (∀ i j, Clear flat i j → r i + r j = dist (flat i) (flat j)) := by
  intro h
  have h₁ : Clear flat 0 1 := by
    refine ⟨by decide, ?_⟩
    intro k hi hj
    fin_cases k <;> first | exact (hi rfl).elim | exact (hj rfl).elim |
      norm_num [flat, horizon, Matrix.cons_val_two, Matrix.cons_val_three]
  have h₂ : Clear flat 1 2 := by
    refine ⟨by decide, ?_⟩
    intro k hi hj
    fin_cases k <;> first | exact (hi rfl).elim | exact (hj rfl).elim |
      norm_num [flat, horizon, Matrix.cons_val_two, Matrix.cons_val_three]
  have h₃ : Clear flat 2 3 := by
    refine ⟨by decide, ?_⟩
    intro k hi hj
    fin_cases k <;> first | exact (hi rfl).elim | exact (hj rfl).elim |
      norm_num [flat, horizon, Matrix.cons_val_two, Matrix.cons_val_three]
  have ha := h 0 1 h₁
  have hb := h 1 2 h₂
  have hc := h 2 3 h₃
  norm_num [flat, horizon, Matrix.cons_val_two, Matrix.cons_val_three] at ha hb hc
  linarith only [ha, hb, hc, hp.1 0, hp.1 3]


/-- The admissible costs form an open ray. Every value strictly above
one fiftieth occurs even with collinear output centers. -/
theorem costs (t : ℝ) :
    (∃ q, Feasible q ∧ cost seed q = t) ↔ 1/50 < t := by
  constructor
  · rintro ⟨q,⟨r,hp,hq⟩,rfl⟩
    by_contra! hs
    rcases hq with ⟨hl,he⟩ | ⟨_,T,hT,he⟩
    · obtain rfl := line_fit hl hs
      exact flat_bad hp fun i j h => (contact hp h).mp (he i j h)
    · obtain ⟨t,ht⟩ := hT.1
      obtain ⟨h₁,h₂,h₃,_⟩ := hT.2.1 t ht
      obtain ⟨a,b,c⟩ := he t ht
      exact no_triangle hp hs h₁.1 h₂.1 h₃.1
        ((contact hp h₁).mp a) ((contact hp h₂).mp b) ((contact hp h₃).mp c)
  · intro ht
    obtain ⟨q,r,hp,hl,he,hc⟩ := approx_line ((t - 1/50)/2) (by linarith)
    exact ⟨q, ⟨r,hp,Or.inl ⟨hl,fun i j h => (contact hp h).mpr (he i j h)⟩⟩, by linarith⟩

theorem seed_injective : Function.Injective seed := by
  intro i j hij
  have he := congrArg (fun x : Pt => x 0) hij
  fin_cases i <;> fin_cases j <;> first | rfl |
    norm_num [seed, xy, Matrix.cons_val_two, Matrix.cons_val_three] at he

end
end OMA.S_mo_377447

open OMA.S_mo_377447 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377447.main) := by
  intro h
  obtain ⟨q,hq,hmin⟩ := h 4 seed seed_injective
  have ht := (costs _).mp ⟨q,hq,rfl⟩
  obtain ⟨u,hu,he⟩ := (costs ((1/50 + cost seed q)/2)).mpr (by linarith)
  linarith [hmin u hu]
