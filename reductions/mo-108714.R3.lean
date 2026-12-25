import OMAStatements.S_mo_108714
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_108714 Set Filter Topology Metric

-- Reduction mo-108714.R3 of Embeddings of hyperbolic n-manifolds
-- Credit: @Norm90732

/-!
The geometric input is a folded map p. Its rank may drop and its sheets
may coincide. Remember a signed auxiliary coordinate h in ONE extra
dimension. A field transverse to the short secants of the folded image
lets us eliminate that extra dimension by a small normal displacement.

For instance, on a smooth double, fold both copies onto an embedded
manifold with boundary, smoothing the fold in a collar, and take h to
be signed and regular across the seam. The normal field is needed on
the image of the half, with no prescribed positions for its faces.

The second input is independent C1 approximation on compact sets.
We prove stability quantitatively on the cover, including near translated
copies of the diagonal. No analytic partition of unity is assumed.
-/

namespace OMA.R_mo_108714_R3

/-- Geometric data in one higher dimension. The scalar coordinate need
only separate points over the same base point and restore the lost rank.
The last inequality asks for transversality along short base chords. -/
def H1 : Prop :=
  ∃ (n : ℕ) (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)) (K : Set (Euclidean n))
    (p v : Euclidean n → Euclidean (n + 2)) (h : Euclidean n → ℝ) (r L : ℝ),
    10000 < n ∧ IsHyperbolicAction Γ ∧ IsCompact K ∧
    (∀ x, ∃ y ∈ K, ∃ g : Γ, g.val y = x) ∧
    ContDiff ℝ 1 p ∧ ContDiff ℝ 1 h ∧ ContDiff ℝ 1 v ∧
    (∀ (g : Γ) x, p (g.val x) = p x ∧ h (g.val x) = h x) ∧
    (∀ x y, p x = p y → h x = h y → ∃ g : Γ, g.val x = y) ∧
    (∀ x, Function.Injective (fderiv ℝ (fun y => (p y, h y)) x)) ∧
    (∀ x, ‖h x‖ ≤ 1) ∧ (∀ x, ‖v x‖ = 1) ∧ 0 < r ∧ 0 < L ∧
    (∀ x y, ‖v x - v y‖ ≤ L * ‖p x - p y‖) ∧
    ∀ x y, ‖p x - p y‖ < r → ∀ s : ℝ,
      ‖p x - p y‖ + ‖s‖ ≤ 2 * ‖p x - p y + s • v x‖

/-- Approximation in value and first derivative on a prescribed compact
set, for invariant maps to any finite dimensional Euclidean space. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)),
    IsHyperbolicAction Γ → (∀ g : Γ, ContDiff ℝ ⊤ g.val) →
    (∃ K : Set (Euclidean n), IsCompact K ∧ ∀ x, ∃ y ∈ K, ∃ g : Γ, g.val y = x) →
    ∀ f : Euclidean n → Euclidean m, ContDiff ℝ 1 f → (∀ (g : Γ) x, f (g.val x) = f x) →
    ∀ C : Set (Euclidean n), IsCompact C → ∀ ε : ℝ, 0 < ε →
    ∃ a : Euclidean n → Euclidean m, ContDiff ℝ ⊤ a ∧ (∀ (g : Γ) x, a (g.val x) = a x) ∧
      ∀ x ∈ C, ‖a x - f x‖ ≤ ε ∧ ‖fderiv ℝ a x - fderiv ℝ f x‖ ≤ ε

variable {n m : ℕ} {Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)}

/-- Quantitative local injectivity, by applying a left inverse of the
differential to the strict differentiability estimate. -/
theorem compact_secants {f : Euclidean n → Euclidean m} {x : Euclidean n}
    (hf : ContDiff ℝ 1 f) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, c * dist y z ≤ dist (f y) (f z) := by
  obtain ⟨A, hA⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hs := A.hasStrictFDerivAt.comp x (hf.hasStrictFDerivAt (by simp))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp
    (hs.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨U, hU, ho, hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hv)
  refine ⟨(1/2) / (‖A‖ + 1), by positivity, U, ho, hx, ?_⟩
  intro y hy z hz
  have b := huv (show (y, z) ∈ u ×ˢ v from ⟨(hU hy).1, (hU hz).2⟩)
  change ‖A (f y) - A (f z) - A (fderiv ℝ f x (y-z))‖ ≤ 1 / 2 * ‖y-z‖ at b
  rw [hA, ← map_sub] at b
  have b' := norm_sub_norm_le (y-z) (A (f y - f z))
  rw [norm_sub_rev (y-z) (A (f y - f z))] at b'
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [A.le_opNorm (f y - f z), norm_nonneg (f y - f z)]

/-- A global lower bound on chords passes to all tangent vectors. -/
theorem rank_of_chords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Euclidean n → E} {f : Euclidean n → Euclidean m} {c : ℝ}
    (hq : Differentiable ℝ q) (hf : Differentiable ℝ f)
    (hi : ∀ x, Function.Injective (fderiv ℝ q x)) (hc : 0 < c)
    (h : ∀ x y, c * dist (q x) (q y) ≤ dist (f x) (f y)) (x : Euclidean n) :
    Function.Injective (fderiv ℝ f x) := by
  intro a b hab
  have hu := (hq x).hasFDerivAt.lim (a-b) (c := fun t : ℝ => t) tendsto_norm_atTop_atTop
  have hv := (hf x).hasFDerivAt.lim (a-b) (c := fun t : ℝ => t) tendsto_norm_atTop_atTop
  have ht : c * ‖fderiv ℝ q x (a-b)‖ ≤ ‖fderiv ℝ f x (a-b)‖ := by
    refine le_of_tendsto_of_tendsto' (hu.norm.const_mul c) hv.norm ?_
    intro t
    simp only [norm_smul]
    rw [mul_left_comm]
    have hb := h (x + t⁻¹ • (a-b)) x
    simp only [dist_eq_norm] at hb
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg t)
  rw [map_sub, map_sub, hab, sub_self, norm_zero] at ht
  exact hi x (sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ht hc)))

/-- An invariant perturbation with small C1 norm changes each chord by at
most half its length. It suffices to bound its norm on a single ball. -/
theorem stable_chords {K : Set (Euclidean n)}
    (hK : IsCompact K) (hc : ∀ x, ∃ y ∈ K, ∃ g : Γ, g.val y = x)
    {f : Euclidean n → Euclidean m} (hf : ContDiff ℝ 1 f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x))
    (ho : ∀ x y, f x = f y ↔ ∃ g : Γ, g.val x = y) :
    ∃ C : Set (Euclidean n), IsCompact C ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ d : Euclidean n → Euclidean m, Differentiable ℝ d →
      (∀ (g : Γ) x, d (g.val x) = d x) →
      (∀ x ∈ C, ‖d x‖ ≤ ε ∧ ‖fderiv ℝ d x‖ ≤ ε) →
      ∀ x y, 2 * dist (d x) (d y) ≤ dist (f x) (f y) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let C := closedBall (0 : Euclidean n) (R + 1)
  have hKC : K ⊆ C := hR.trans (closedBall_subset_closedBall (by linarith))
  let Small := fun (ε : ℝ) (d : Euclidean n → Euclidean m) =>
    ∀ x ∈ C, ‖d x‖ ≤ ε ∧ ‖fderiv ℝ d x‖ ≤ ε
  have mono {a b : ℝ} {d : Euclidean n → Euclidean m} (hab : a ≤ b)
      (h : Small a d) : Small b d :=
    fun x hx => ⟨(h x hx).1.trans hab, (h x hx).2.trans hab⟩
  have inv (g : Γ) (x : Euclidean n) : f (g.val x) = f x :=
    ((ho _ _).mpr ⟨g, rfl⟩).symm
  let Good := fun (S : Set (Euclidean n × Euclidean n)) =>
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Euclidean n → Euclidean m, Differentiable ℝ d →
      (∀ (g : Γ) x, d (g.val x) = d x) → Small ε d →
      ∀ p ∈ S, 2 * dist (d p.1) (d p.2) ≤ dist (f p.1) (f p.2)
  have aux : Good (K ×ˢ K) := by
    apply (hK.prod hK).induction_on (p := Good)
    · exact ⟨1, one_pos, fun _ _ _ _ _ hp => hp.elim⟩
    · intro S T hst ht
      obtain ⟨a, ha, h⟩ := ht
      exact ⟨a, ha, fun d hd hv he p hp => h d hd hv he p (hst hp)⟩
    · intro S T hs ht
      obtain ⟨a, ha, h⟩ := hs
      obtain ⟨b, hb, k⟩ := ht
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro d hd hv he p hp
      rcases hp with hp | hp
      · exact h d hd hv (mono (min_le_left _ _) he) p hp
      · exact k d hd hv (mono (min_le_right _ _) he) p hp
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases eq : f x = f y
    · obtain ⟨g, rfl⟩ := (ho x y).mp eq
      obtain ⟨c, hpos, U, hU, hxU, low⟩ := compact_secants hf (hi x)
      let B := U ∩ ball x 1
      have op : IsOpen B := hU.inter isOpen_ball
      have xb : x ∈ B := ⟨hxU, mem_ball_self one_pos⟩
      have sub : B ⊆ C := by
        intro w hw
        exact mem_closedBall.mpr (by
          linarith [dist_triangle w x 0, mem_ball.mp hw.2, mem_closedBall.mp (hR hx)])
      refine ⟨B ×ˢ (g.val.symm ⁻¹' B), mem_nhdsWithin_of_mem_nhds
        ((op.prod (op.preimage g.val.symm.continuous)).mem_nhds
          ⟨xb, by simpa only [mem_preimage, Homeomorph.symm_apply_apply] using xb⟩),
        c / 2, by positivity, ?_⟩
      rintro d hd hv he ⟨a, b⟩ ⟨ha, hb⟩
      let t := g.val.symm b
      change t ∈ B at hb
      have hdt : d t = d b := by simpa [t] using (hv g t).symm
      have hft : f t = f b := by simpa [t] using (inv g t).symm
      have est : ‖d a - d t‖ ≤ c / 2 * ‖a - t‖ :=
        (convex_closedBall (0 : Euclidean n) (R+1)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hd z) (fun z hz => (he z hz).2) (sub hb) (sub ha)
      change 2 * dist (d a) (d b) ≤ dist (f a) (f b)
      rw [← hdt, ← hft, dist_eq_norm]
      have hlow := low a ha.1 t hb.1
      rw [dist_eq_norm] at hlow
      linarith
    · let r := dist (f x) (f y)
      have hr : 0 < r := dist_pos.mpr eq
      let W := {p : Euclidean n × Euclidean n | r / 2 < dist (f p.1) (f p.2)}
      have op : IsOpen W := isOpen_lt continuous_const
        ((hf.continuous.comp continuous_fst).dist (hf.continuous.comp continuous_snd))
      have hw : (x, y) ∈ W := show r / 2 < r by linarith
      refine ⟨W ∩ (K ×ˢ K), by rw [inter_comm]; exact inter_mem_nhdsWithin _ (op.mem_nhds hw), r / 8, by positivity, ?_⟩
      rintro d _ _ he ⟨a,b⟩ ⟨hab, ha, hb⟩
      change r / 2 < dist (f a) (f b) at hab
      change 2 * dist (d a) (d b) ≤ dist (f a) (f b)
      rw [dist_eq_norm]
      linarith [norm_sub_le (d a) (d b), (he a (hKC ha)).1, (he b (hKC hb)).1]
  obtain ⟨ε, hε, h⟩ := aux
  refine ⟨C, isCompact_closedBall _ _, ε, hε, ?_⟩
  intro d hd hv he x y
  obtain ⟨a, ha, i, rfl⟩ := hc x
  obtain ⟨b, hb, j, rfl⟩ := hc y
  rw [hv, hv, inv, inv]
  exact h d hd hv he (a,b) ⟨ha,hb⟩
/-- Recover the time coordinate by pairing with the origin and each spatial
coordinate by pairing with its basis vector. Invariance moves each test point
back by the inverse homeomorphism, so the pairs are analytic in the input. -/
lemma analytic_action {n : ℕ} {Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)}
    (ha : IsHyperbolicAction Γ) (g : Γ) : ContDiff ℝ ⊤ g.val := by
  have ht : ContDiff ℝ ⊤ (fun x : Euclidean n => Real.sqrt (1 + ‖x‖ ^ 2)) :=
    (contDiff_const.add (ContDiff.norm_sq ℝ contDiff_id)).sqrt (fun x => by positivity)
  have hp (y : Euclidean n) : ContDiff ℝ ⊤ (fun x => coshDistance y (g.val x)) := by
    have he : (fun x => coshDistance y (g.val x)) = coshDistance (g.val.symm y) := by
      funext x
      simpa only [Homeomorph.apply_symm_apply] using ha.1 g (g.val.symm y) x
    rw [he]
    exact (contDiff_const.mul ht).sub (ContDiff.inner ℝ contDiff_const contDiff_id)
  have htime : ContDiff ℝ ⊤ (fun x => Real.sqrt (1 + ‖g.val x‖ ^ 2)) := by
    simpa [coshDistance] using hp 0
  apply contDiff_euclidean.mpr
  intro i
  let e : Euclidean n := EuclideanSpace.single i 1
  have h := ((contDiff_const (c := Real.sqrt (1 + ‖e‖ ^ 2))).mul htime).sub (hp e)
  simpa only [coshDistance, e, sub_sub_cancel, EuclideanSpace.inner_single_left,
    map_one, one_mul] using h

/-- A small displacement along the field controls both base and height
differences, including when the base points coincide. -/
lemma push_chords {n m : ℕ} (p v : Euclidean n → Euclidean m) (h : Euclidean n → ℝ)
    {r L : ℝ} (hb : ∀ x, ‖h x‖ ≤ 1) (hv : ∀ x, ‖v x‖ = 1) (hr : 0 < r)
    (hL : 0 < L) (hl : ∀ x y, ‖v x - v y‖ ≤ L * ‖p x - p y‖)
    (ht : ∀ x y, ‖p x - p y‖ < r → ∀ s : ℝ,
      ‖p x - p y‖ + ‖s‖ ≤ 2 * ‖p x - p y + s • v x‖) :
    ∃ t c : ℝ, 0 < t ∧ 0 < c ∧ ∀ x y,
      c * dist (p x, h x) (p y, h y) ≤
        dist (p x + (t * h x) • v x) (p y + (t * h y) • v y) := by
  let t := min 1 (min (r / 4) ((1 / 4) / L))
  have hpos : 0 < t := by unfold t; positivity
  have hone : t ≤ 1 := min_le_left _ _
  have hrad : t ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : t * L ≤ 1 / 4 :=
    (le_div_iff₀ hL).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hscale (z : Euclidean n) : ‖t * h z‖ ≤ t := by
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    exact mul_le_of_le_one_right hpos.le (hb z)
  refine ⟨t, t / 4, hpos, by positivity, ?_⟩
  intro x y
  let D := p x - p y
  let P := (p x + (t * h x) • v x) - (p y + (t * h y) • v y)
  have hD := norm_nonneg D
  have hh := mul_nonneg hpos.le (norm_nonneg (h x - h y))
  have bounds : ‖D‖ ≤ 4 * ‖P‖ ∧ t * ‖h x - h y‖ ≤ 4 * ‖P‖ := by
    by_cases near : ‖D‖ < r
    · have htrans := ht x y near (t * (h x - h y))
      rw [norm_mul, Real.norm_of_nonneg hpos.le] at htrans
      have htri := norm_le_norm_add_norm_sub P (D + (t * (h x - h y)) • v x)
      have he : P - (D + (t * (h x - h y)) • v x) = (t * h y) • (v x - v y) := by
        unfold P D
        rw [mul_sub, sub_smul, smul_sub]
        abel
      rw [he, norm_smul] at htri
      have herr : ‖t * h y‖ * ‖v x - v y‖ ≤ (1 / 4) * ‖D‖ := by
        calc
          _ ≤ t * (L * ‖D‖) := mul_le_mul (hscale y) (hl x y) (norm_nonneg _) hpos.le
          _ = (t * L) * ‖D‖ := (mul_assoc _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hD
      change ‖D‖ + t * ‖h x - h y‖ ≤ 2 * ‖D + (t * (h x - h y)) • v x‖ at htrans
      constructor <;> linarith only [htrans, htri, herr, hD, hh]
    · have htri := norm_le_norm_add_norm_sub P D
      have he : P - D = (t * h x) • v x - (t * h y) • v y := by
        unfold P D
        abel
      rw [he] at htri
      have hsum := norm_sub_le ((t * h x) • v x) ((t * h y) • v y)
      rw [norm_smul, norm_smul, hv, hv, mul_one, mul_one] at hsum
      have hdiff : ‖h x - h y‖ ≤ 2 := by
        linarith only [norm_sub_le (h x) (h y), hb x, hb y]
      have hheight := mul_le_mul_of_nonneg_left hdiff hpos.le
      constructor <;> linarith only [htri, hsum, hscale x, hscale y, hrad, near,
        hheight, norm_nonneg P]
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  change t / 4 * max ‖D‖ ‖h x - h y‖ ≤ ‖P‖
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (by linarith only [mul_le_of_le_one_left hD hone, bounds.1])
    (by linarith only [bounds.2])


/-- Transfer a C1 embedding on the quotient to an analytic one. -/
theorem analytic_transfer (ha : IsHyperbolicAction Γ) (approx : H2)
    {K : Set (Euclidean n)}
    (hK : IsCompact K) (hc : ∀ x, ∃ y ∈ K, ∃ g : Γ, g.val y = x)
    {f : Euclidean n → Euclidean m} (hf : ContDiff ℝ 1 f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x))
    (ho : ∀ x y, f x = f y ↔ ∃ g : Γ, g.val x = y) :
    ∃ a : Euclidean n → Euclidean m, ContDiff ℝ ⊤ a ∧
      (∀ x, Function.Injective (fderiv ℝ a x)) ∧
      ∀ x y, a x = a y ↔ ∃ g : Γ, g.val x = y := by
  have inv (g : Γ) (x : Euclidean n) : f (g.val x) = f x :=
    ((ho _ _).mpr ⟨g, rfl⟩).symm
  obtain ⟨C, hC, ε, he, hstab⟩ := stable_chords hK hc hf hi ho
  obtain ⟨a, had, hai, hab⟩ :=
    approx n m Γ ha (analytic_action ha) ⟨K, hK, hc⟩ f hf inv C hC ε he
  have da := had.differentiable (by simp)
  have df := hf.differentiable (by simp)
  let d := fun x => a x - f x
  have hdiff := hstab d (da.sub df) (by intro g x; simp only [d, hai, inv]) (by
    intro x hx
    have hd : fderiv ℝ d x = fderiv ℝ a x - fderiv ℝ f x :=
      ((da x).hasFDerivAt.sub (df x).hasFDerivAt).fderiv
    rw [hd]
    exact hab x hx)
  have hlow (x y) : 1 / 2 * dist (f x) (f y) ≤ dist (a x) (a y) := by
    have b := hdiff x y
    have k := norm_le_norm_add_norm_sub (a x - a y) (f x - f y)
    have e : a x - a y - (f x - f y) = d x - d y := by unfold d; abel
    rw [e] at k
    simp only [dist_eq_norm] at b ⊢
    linarith
  refine ⟨a, had, rank_of_chords df da hi (by norm_num : (0 : ℝ) < 1 / 2) hlow, ?_⟩
  intro x y
  constructor
  · intro heq
    apply (ho x y).mp
    have b := hlow x y
    rw [heq, dist_self] at b
    exact dist_le_zero.mp (by linarith)
  · rintro ⟨g, rfl⟩
    exact (hai g x).symm

/-- Unfold along the transverse field, then approximate the resulting
embedding in the same dimension. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_108714.main := by
  rintro ⟨k, G, K, p, v, h, r, L, hk, hG, hK, hc, hp, hh, hv, inv, sep, hi,
    hb, hu, hr, hL, hl, ht⟩ approx
  obtain ⟨t, c, _, hpos, hlow⟩ := push_chords p v h hb hu hr hL hl ht
  let f := fun x => p x + (t * h x) • v x
  have hf : ContDiff ℝ 1 f :=
    hp.add ((contDiff_const (c := t) |>.mul hh).smul hv)
  have inj : ∀ x, Function.Injective (fderiv ℝ f x) :=
    rank_of_chords ((hp.prodMk hh).differentiable (by simp))
      (hf.differentiable (by simp)) hi hpos hlow
  have orb (x y) : f x = f y ↔ ∃ g : G, g.val x = y := by
    constructor
    · intro heq
      have b : c * dist (p x, h x) (p y, h y) ≤ dist (f x) (f y) := hlow x y
      rw [heq, dist_self] at b
      have e := dist_le_zero.mp (nonpos_of_mul_nonpos_right b hpos)
      exact sep x y (congrArg Prod.fst e) (congrArg Prod.snd e)
    · rintro ⟨g, rfl⟩
      obtain ⟨ep, eh⟩ := inv g x
      have b := hl (g.val x) x
      rw [ep, sub_self, norm_zero, mul_zero] at b
      have ev := sub_eq_zero.mp (norm_le_zero_iff.mp b)
      simp only [f, ep, eh, ev]
  obtain ⟨a, had, hai, hao⟩ := analytic_transfer hG approx hK hc hf inj orb
  exact ⟨k, G, a, hk, hG, had, hai, hao, K, hK, hc⟩

end OMA.R_mo_108714_R3
