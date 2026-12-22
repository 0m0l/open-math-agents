import OMAReductions.R_mo_307165_R1
import Mathlib

/-
MathOverflow 307165, regular polygons. Reduction by @bigdegenenergy.
Proof by Astra 6.3 Medium. The exposed chord calculation uses reflection
and a squared support inequality, without ordering angles around the circle.
-/
open OMA.S_mo_307165
open Set Complex
open scoped ComplexConjugate
noncomputable section
namespace RegularChords

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev J : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
def pts (n : ℕ) : Set Plane := J '' {z : ℂ | z ^ n = 1}
def ζ (n : ℕ) := Complex.exp (2 * Real.pi * I / n)

variable {n : ℕ}

lemma pts_range (hn : n ≠ 0) :
    pts n = range (fun j : Fin n => J (ζ n ^ j.val)) := by
  have : NeZero n := ⟨hn⟩
  have h : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp n hn
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨j,hj,he⟩ := h.eq_pow_of_pow_eq_one hz
    exact ⟨⟨j,hj⟩,congrArg J he⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,show (ζ n ^ j.val) ^ n = 1 by rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow],rfl⟩

lemma coords (n j : ℕ) :
    J (ζ n ^ j) = WithLp.toLp 2 (![Real.cos (2 * Real.pi * j / n),
      Real.sin (2 * Real.pi * j / n)] : Fin 2 → ℝ) := by
  have h : ζ n ^ j = Complex.exp (((2 * Real.pi * j / n : ℝ) : ℂ) * I) := by
    unfold ζ
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [h]
  apply WithLp.ofLp_injective
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

lemma count (hn : n ≠ 0) : (pts n).ncard = n := by
  rw [pts_range hn,ncard_range_of_injective, Nat.card_fin]
  intro i j he
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n hn).pow_inj i.isLt j.isLt (J.injective he))

lemma extreme (hn : n ≠ 0) (V : Finset Plane) (hV : (V : Set Plane) = pts n) :
    vertices V = pts n := by
  unfold vertices polytope
  rw [hV]
  have h : pts n ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right,J.norm_map]
    exact Complex.norm_eq_one_of_pow_eq_one hz hn
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  have hb := convexHull_min (h.trans Metric.sphere_subset_closedBall)
    (convex_closedBall (0 : Plane) 1)
  exact fun x hx => inter_extremePoints_subset_extremePoints_of_subset hb
    ⟨subset_convexHull ℝ _ hx,StrictConvexSpace.sphere_subset_extremePoints_closedBall
      0 one_ne_zero (h hx)⟩

lemma unit_sq {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have he := Complex.sq_norm_sub_sq_re z
  rw [h] at he
  linarith

lemma strict {z : ℂ} (h : ‖z‖ = 1) (hz : z ≠ 1) : z.re < 1 := by
  have h' := unit_sq h
  by_contra! he
  apply hz
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (z.re - 1)]


lemma square_identity (a b : ℝ) (w : ℂ) (hw : ‖w‖ = 1) :
    (1 - w.re) * ((a ^ 2 - b ^ 2) - (a ^ 2 + b ^ 2) * w.re) =
    (a * (1 - w.re) - b * w.im) * (a * (1 - w.re) + b * w.im) := by
  linear_combination b ^ 2 * unit_sq hw

lemma score (L : ℂ →ₗ[ℝ] ℝ) (w : ℂ) :
    L w = L 1 * w.re + L I * w.im := by
  conv => lhs; rw [show w = w.re • (1 : ℂ) + w.im • I by apply Complex.ext <;> simp]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

lemma score_max (hn : n ≠ 0) (L : ℂ →ₗ[ℝ] ℝ) (hne : ∃ w, L w ≠ L 1)
    (hb : ∀ w : ℂ, w ^ n = 1 → L w ≤ L 1)
    {z : ℂ} (hz : z ^ n = 1) (hz1 : z ≠ 1) (he : L z = L 1)
    {w : ℂ} (hw : w ^ n = 1) (hw1 : w ≠ 1) : w.re ≤ z.re := by
  have hz' := Complex.norm_eq_one_of_pow_eq_one hz hn
  have hw' := Complex.norm_eq_one_of_pow_eq_one hw hn
  have hp : 0 < L 1 ^ 2 + L I ^ 2 := by
    by_contra! bad
    obtain ⟨t,ht⟩ := hne
    have h1 : L 1 = 0 := by nlinarith [sq_nonneg (L I)]
    have hi : L I = 0 := by nlinarith [sq_nonneg (L 1)]
    exact ht (by rw [score L t,h1,hi];ring)
  have eq : (L 1 ^ 2 - L I ^ 2) - (L 1 ^ 2 + L I ^ 2) * z.re = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (strict hz' hz1).ne')
    rw [square_identity _ _ _ hz']
    have h : L 1 * (1 - z.re) - L I * z.im = 0 := by linarith [score L z]
    rw [h,zero_mul]
  have h := hb w hw
  have hc := hb (conj w) (by rw [← map_pow,hw,map_one])
  rw [score L w] at h
  rw [score L (conj w),conj_re,conj_im] at hc
  have hle : 0 ≤ (L 1 ^ 2 - L I ^ 2) - (L 1 ^ 2 + L I ^ 2) * w.re := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (strict hw' hw1))
    rw [square_identity _ _ _ hw']
    exact mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma root_nonreal (hn : 3 ≤ n) : (ζ n).im ≠ 0 := by
  have h : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp n (by omega)
  intro he
  have hc : conj (ζ n) = ζ n := by apply Complex.ext <;> simp [he]
  have hnorm := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by omega)
  have h2 : ζ n ^ 2 = ζ n ^ 0 := by
    rw [pow_two]
    calc
      _ = ζ n * conj (ζ n) := by rw [hc]
      _ = _ := by rw [Complex.mul_conj, ← Complex.sq_norm, hnorm];simp
  have := h.pow_inj (show 2 < n by omega) (show 0 < n by omega) h2
  omega

lemma full (hn : 3 ≤ n) : affineSpan ℝ (pts n) = ⊤ := by
  let z := ζ n
  have hz : z ^ n = 1 := (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one
  have hi : z.im ≠ 0 := root_nonreal hn
  have hr : z.re - 1 ≠ 0 := sub_ne_zero.mpr
    (strict (Complex.norm_eq_one_of_pow_eq_one hz (by omega)) (by intro he;simp [he] at hi)).ne
  let A := affineSpan ℝ (pts n)
  have h1 : J 1 ∈ A := subset_affineSpan ℝ _ ⟨1,one_pow n,rfl⟩
  have h2 : J z ∈ A := subset_affineSpan ℝ _ ⟨z,hz,rfl⟩
  have h3 : J (conj z) ∈ A := subset_affineSpan ℝ _ ⟨conj z,
    show conj z ^ n = 1 by rw [← map_pow,hz,map_one],rfl⟩
  have dx : J (z - 1) ∈ A.direction := by
    rw [map_sub];exact AffineSubspace.vsub_mem_direction h2 h1
  have dy : J (conj z - 1) ∈ A.direction := by
    rw [map_sub];exact AffineSubspace.vsub_mem_direction h3 h1
  have dg (w : ℂ) : J w ∈ A.direction := by
    let a := w.re / (2 * (z.re - 1))
    let b := w.im / (2 * z.im)
    have e : w = (a + b) • (z - 1) + (a - b) • (conj z - 1) := by
      apply Complex.ext <;> simp only [add_re,add_im,smul_re,smul_im,sub_re,sub_im,one_re,one_im,conj_re,conj_im,smul_eq_mul,a,b] <;> field_simp <;> ring
    rw [e,map_add,map_smul,map_smul]
    exact A.direction.add_mem (A.direction.smul_mem _ dx) (A.direction.smul_mem _ dy)
  apply top_unique
  intro x _
  obtain ⟨w,rfl⟩ := J.surjective x
  have h := dg (w - 1)
  rw [map_sub] at h
  simpa using AffineSubspace.vadd_mem_of_mem_direction h h1

def rot (a : ℂ) (ha : ‖a‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  let f : ℂ →ₗᵢ[ℝ] ℂ := {
    toLinearMap := LinearMap.mul ℝ ℂ a
    norm_map' := fun z => by change ‖a * z‖ = _; rw [norm_mul,ha,one_mul] }
  have hs : Function.Surjective f := by
    have ha' : a ≠ 0 := by intro h;simp [h] at ha
    exact fun z => ⟨z / a, show a * (z / a) = z by field_simp⟩
  J.symm.trans ((LinearIsometryEquiv.ofSurjective f hs).trans J)

lemma rot_apply (a : ℂ) (ha : ‖a‖ = 1) (z : ℂ) :
    rot a ha (J z) = J (a * z) := by
  change J (a * J.symm (J z)) = _
  rw [J.symm_apply_apply]

lemma rotation (hn : n ≠ 0) (V : Finset Plane) (hV : (V : Set Plane) = pts n)
    (a : ℂ) (ha : a ^ n = 1) :
    ∃ g : Plane ≃ᵢ Plane, g '' polytope V = polytope V ∧ ∀ z, g (J z) = J (a * z) := by
  have norm := Complex.norm_eq_one_of_pow_eq_one ha hn
  let f := rot a norm
  have him : f '' pts n = pts n := by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      change z ^ n = 1 at hz
      exact ⟨a * z, show (a * z) ^ n = 1 by rw [mul_pow,ha,hz,one_mul],(rot_apply _ _ _).symm⟩
    · rintro ⟨z,hz,rfl⟩
      change z ^ n = 1 at hz
      have ha' : a ≠ 0 := by intro h;simp [h] at norm
      exact ⟨J (z / a),⟨z / a, show (z / a) ^ n = 1 by rw [div_pow,ha,hz,div_one],rfl⟩,
        by rw [show f (J (z / a)) = _ from rot_apply _ _ _,mul_div_cancel₀ _ ha']⟩
  refine ⟨f.toIsometryEquiv,?_,rot_apply a norm⟩
  change f.toLinearEquiv.toLinearMap '' convexHull ℝ (V : Set Plane) = convexHull ℝ (V : Set Plane)
  rw [LinearMap.image_convexHull,hV]
  exact congrArg (convexHull ℝ) him

lemma chord (hn : 3 ≤ n) (V : Finset Plane) (hV : (V : Set Plane) = pts n)
    {a b : ℂ} (ha : a ^ n = 1) (hb : b ^ n = 1) (edge : IsEdge V (J a) (J b)) :
    (b / a) ^ n = 1 ∧ b / a ≠ 1 ∧
    ∀ w : ℂ, w ^ n = 1 → w ≠ 1 → w.re ≤ (b / a).re := by
  have hn0 : n ≠ 0 := by omega
  have ha0 : a ≠ 0 := by intro h;simp [h,hn0] at ha
  have hq : (b / a) ^ n = 1 := by rw [div_pow,ha,hb,div_one]
  obtain ⟨hne,hu,hv,ℓ,c,hle,he⟩ := edge
  have hq1 : b / a ≠ 1 := fun e => hne (congrArg J ((div_eq_one_iff_eq ha0).mp e).symm)
  refine ⟨hq,hq1,?_⟩
  have hu' := (show J a ∈ {x ∈ polytope V | ℓ x = c} by rw [he];exact left_mem_segment _ _ _)
  have hv' := (show J b ∈ {x ∈ polytope V | ℓ x = c} by rw [he];exact right_mem_segment _ _ _)
  let L := ℓ.comp (J.toLinearEquiv.toLinearMap.comp (LinearMap.mul ℝ ℂ a))
  have ev (x : ℂ) : L x = ℓ (J (a * x)) := rfl
  have one : L 1 = c := by rw [ev,mul_one];exact hu'.2
  have hnz : ∃ w, L w ≠ L 1 := by
    by_contra! h
    have sub : pts n ⊆ {J a,J b} := by
      rintro x hx
      have hmem : x ∈ vertices V := (extreme hn0 V hV).symm ▸ hx
      have hx' := mem_extremePoints_iff_forall_segment.mp hmem
      have hl : ℓ x = c := by
        obtain ⟨z,_,rfl⟩ := hx
        simpa only [ev,mul_div_cancel₀ _ ha0] using (h (z / a)).trans one
      have hs : x ∈ segment ℝ (J a) (J b) := he ▸
        (show x ∈ {x ∈ polytope V | ℓ x = c} from ⟨hx'.1,hl⟩)
      rcases hx'.2 _ hu'.1 _ hv'.1 hs with rfl|rfl <;> simp
    have hcard := ncard_le_ncard sub (by simp)
    rw [count hn0,ncard_pair hne] at hcard
    omega
  have hmax (w : ℂ) (hw : w ^ n = 1) : L w ≤ L 1 := by
    rw [one,ev]
    apply hle
    apply subset_convexHull
    rw [hV]
    exact ⟨a * w, show (a * w) ^ n = 1 by rw [mul_pow,ha,hw,one_mul],rfl⟩
  have ht : L (b / a) = L 1 := by rw [one,ev,mul_div_cancel₀ _ ha0];exact hv'.2
  exact fun _ hw hw1 => score_max hn0 L hnz hmax hq hq1 ht hw hw1

lemma alternatives {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (e : u.re = v.re) :
    u = v ∨ u * v = 1 := by
  have hs : u.im ^ 2 = v.im ^ 2 := by
    have hu' := unit_sq hu
    rw [e] at hu'
    linarith [unit_sq hv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact Or.inl (Complex.ext e h)
  · have he : v = conj u := Complex.ext (by simp [e]) (by simp [h])
    right
    rw [he,mul_conj,← Complex.sq_norm,hu]
    simp

lemma trans_edges (hn : 3 ≤ n) (V : Finset Plane) (hV : (V : Set Plane) = pts n) :
    IsEdgeTransitive V := by
  have hn0 : n ≠ 0 := by omega
  intro x y u v e f
  have h := extreme hn0 V hV
  obtain ⟨a,ha,rfl⟩ := (show x ∈ pts n from h ▸ e.2.1)
  obtain ⟨b,hb,rfl⟩ := (show y ∈ pts n from h ▸ e.2.2.1)
  obtain ⟨c,hc,rfl⟩ := (show u ∈ pts n from h ▸ f.2.1)
  obtain ⟨d,hd,rfl⟩ := (show v ∈ pts n from h ▸ f.2.2.1)
  change a ^ n = 1 at ha
  change b ^ n = 1 at hb
  change c ^ n = 1 at hc
  change d ^ n = 1 at hd
  obtain ⟨hp,hp1,hpmax⟩ := chord hn V hV ha hb e
  obtain ⟨hq,hq1,hqmax⟩ := chord hn V hV hc hd f
  have he := le_antisymm (hqmax _ hp hp1) (hpmax _ hq hq1)
  have ha0 : a ≠ 0 := by intro h;simp [h,hn0] at ha
  have hc0 : c ≠ 0 := by intro h;simp [h,hn0] at hc
  rcases alternatives (Complex.norm_eq_one_of_pow_eq_one hp hn0)
      (Complex.norm_eq_one_of_pow_eq_one hq hn0) he with eq|eq
  · obtain ⟨g,hg,app⟩ := rotation hn0 V hV (c / a) (by rw [div_pow,hc,ha,div_one])
    refine ⟨g,hg,?_⟩
    have hit : c / a * b = d := by field_simp at eq ⊢;linear_combination eq
    rw [app,app,div_mul_cancel₀ _ ha0,hit]
  · obtain ⟨g,hg,app⟩ := rotation hn0 V hV (d / a) (by rw [div_pow,hd,ha,div_one])
    refine ⟨g,hg,?_⟩
    have hit : d / a * b = c := by field_simp at eq ⊢;linear_combination eq
    rw [app,app,div_mul_cancel₀ _ ha0,hit,Set.pair_comm]

end RegularChords
open RegularChords

theorem OMA.solution : OMA.R_mo_307165_R1.H2 := by
  classical
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hfin : (pts n).Finite := by rw [pts_range hn0];exact Set.finite_range _
  let V := hfin.toFinset
  have hV : (V : Set Plane) = pts n := hfin.coe_toFinset
  have hv := extreme hn0 V hV
  refine ⟨V,?_,?_,?_,trans_edges hn V hV,by rw [hv,count hn0]⟩
  · rw [hv,pts_range hn0]
    exact congrArg Set.range (funext fun j : Fin n => coords n j.val)
  · unfold IsFullDim
    rw [hV]
    exact full hn
  · intro x hx y hy
    rw [hv] at hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    change a ^ n = 1 at ha
    change b ^ n = 1 at hb
    have ha0 : a ≠ 0 := by intro h;simp [h,hn0] at ha
    obtain ⟨g,hg,app⟩ := rotation hn0 V hV (b / a) (by rw [div_pow,hb,ha,div_one])
    exact ⟨g,hg,by rw [app,div_mul_cancel₀ _ ha0]⟩
end
