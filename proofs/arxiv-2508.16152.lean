import OMAStatements.S_arxiv_2508_16152
import Mathlib

-- Credit: @ywb10150011
/-!
# The magnetic Dirichlet eigenvalue of a rectangle

Conjecture 1 of David Krejčiřík, arXiv 2508.16152, equation (6).

We use real functions with prescribed boundary values to compare the magnetic
Rayleigh quotients. The key object is a pair of positive functions f, h, both
equal to 1 on the boundary. Put T = f + h and let L and H be the Laplacian
and gradient pairing in the physical rectangle, pulled back to the unit square.
For p = l + B and q = l - B the system is

    -L f + H(df, df) / T = p T
    -L h + H(dh, dh) / T = q T.

The proof can be read from the end, starting at MR.rectangle.

* MR.magLower shows that solvability implies the spectral lower bound l.
  A weighted sum of two squares controls both real components of any test.
* MR.square proves solvability on the square below its spectral threshold,
  starting at l = |B|. A phase recovered by radial integration and a truncation
  of the square root of T give the required bound along this continuation.
* MR.shape transports solvability from the square to rectangles of any aspect
  ratio when both parameters are positive. We compare the stationary values
  of the integral of H(df, dh) / T - p h - q f. A stress identity and reflection
  comparisons control the sign of the variation along a change of shape.
* Both continuations use MR.walk, with compactness from a bound for the mean
  of the square root of T. For the linear theory we construct the Dirichlet
  inverse on the square from trigonometric polynomials. Smooth approximations
  retain control of the function, gradient and Laplacian up to the sides.

The argument works directly with the infimum over smooth complex tests.
It requires no choice of a magnetic ground state.
-/

open MeasureTheory Set Filter Topology OMA.S_arxiv_2508_16152
open scoped ContDiff
noncomputable section
namespace MR

/-! ## The closed and open squares, continuous data and first derivatives -/

section
abbrev V := Plane → ℝ

abbrev I := Icc (-(1:ℝ)/2) (1/2)

def K : Set Plane := I ×ˢ I

lemma kcp : IsCompact K := isCompact_Icc.prod isCompact_Icc

instance : CompactSpace (↥K) := isCompact_iff_compactSpace.mp kcp

abbrev Q := unitSquare

lemma qo : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo

lemma qk : Q ⊆ K := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma kc : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)

lemma qc : Convex ℝ Q := (convex_Ioo _ _).prod (convex_Ioo _ _)

lemma q0 : (0:Plane) ∈ Q := by norm_num [Q, unitSquare]

lemma k0 : (0:Plane) ∈ K := qk q0

lemma qcl : closure Q = K := by
  unfold Q unitSquare K I
  rw [closure_prod_eq, closure_Ioo (by norm_num : -(1:ℝ)/2 ≠ 1/2)]

lemma kin : interior K = Q := by
  unfold K I Q unitSquare
  rw [interior_prod_eq, interior_Icc]

lemma qi (x : Plane) : x ∈ Q ↔ -(1:ℝ)/2 < x.1 ∧ x.1 < 1/2 ∧ -(1:ℝ)/2 < x.2 ∧ x.2 < 1/2 := by
  simp [Q, unitSquare, and_assoc]

lemma ki (x : Plane) : x ∈ K ↔ -(1:ℝ)/2 ≤ x.1 ∧ x.1 ≤ 1/2 ∧ -(1:ℝ)/2 ≤ x.2 ∧ x.2 ≤ 1/2 := by
  simp only [K, I, Set.mem_prod, mem_Icc, and_assoc]

lemma qnh {x : Plane} (hx : x ∈ Q) : K ∈ 𝓝 x := mem_of_superset (qo.mem_nhds hx) qk

abbrev R := C(↥K, ℝ)

abbrev G := R × R

abbrev J := R × G

abbrev State := J × J

def clamp (t : ℝ) : ℝ := max (-(1:ℝ)/2) (min t (1/2))

def ck (z : Plane) : ↥K :=
  ⟨(clamp z.1, clamp z.2), by
    rw [ki]
    dsimp [clamp]
    exact ⟨le_max_left .., max_le (by norm_num) (min_le_right ..),
      le_max_left .., max_le (by norm_num) (min_le_right ..)⟩⟩

lemma ckc : Continuous ck := by unfold ck clamp; fun_prop

lemma cke {z : Plane} (h : z ∈ K) : (ck z).val = z := by
  have h' := (ki z).mp h
  simp only [ck, clamp, min_eq_left h'.2.1, max_eq_right h'.1,
    min_eq_left h'.2.2.2, max_eq_right h'.2.2.1, Prod.mk.eta]

def ev (f : R) (z : Plane) := f (ck z)

lemma evc (f : R) : Continuous (ev f) := f.continuous.comp ckc

lemma ek (f : R) (z : ↥K) : ev f z = f z := congrArg f (Subtype.ext (cke z.property))

lemma evn (f : R) (z : Plane) : |ev f z| ≤ ‖f‖ := f.norm_coe_le_norm (ck z)

lemma ed (f g : R) (z : Plane) : |ev f z - ev g z| ≤ ‖f-g‖ := evn (f-g) z

def onK (f : V) (hf : ContinuousOn f K) : R := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩

lemma onKe {f : V} {hf : ContinuousOn f K} {x : Plane} (hx : x ∈ K) :
    ev (onK f hf) x = f x := congrArg f (cke hx)

lemma ext {f g : R} (h : ∀ z ∈ K, ev f z = ev g z) : f = g := by
  apply ContinuousMap.ext
  intro z
  rw [← ek, ← ek]
  exact h _ z.property

lemma normb {f : R} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ z ∈ K, |ev f z| ≤ c) : ‖f‖ ≤ c := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro z
  rw [Real.norm_eq_abs, ← ek]
  exact hf _ z.property
end

section
abbrev Sm (f : V) := ContDiff ℝ ∞ f

abbrev ax : Plane := (1, 0)

abbrev ay : Plane := (0, 1)

def dp (e : Plane) (f : V) (z : Plane) := fderiv ℝ f z e

abbrev dx := dp ax

abbrev dy := dp ay

def L (a : ℝ) (f : V) (z : Plane) :=
  (a⁻¹)^2 * dx (dx f) z + a^2 * dy (dy f) z

def H (a : ℝ) (x y : Plane) := (a⁻¹)^2 * x.1*y.1 + a^2*x.2*y.2

def gg (f : V) (z : Plane) : Plane := (dx f z, dy f z)

def jv (f : J) := ev f.1

def jg (f : J) (z : Plane) : Plane := (ev f.2.1 z, ev f.2.2 z)

lemma sdp {f : V} (hf : Sm f) (e : Plane) : Sm (dp e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma cdp {f : V} (hf : Sm f) (e : Plane) : Continuous (dp e f) := (sdp hf e).continuous

lemma smd {f : V} (hf : Sm f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma cv (f : J) : Continuous (jv f) := evc _

lemma cg (f : J) : Continuous (jg f) := (evc _).prodMk (evc _)

lemma cgg {f : V} (hf : Sm f) : Continuous (gg f) := (cdp hf _).prodMk (cdp hf _)

lemma cL {f : V} (hf : Sm f) (a : ℝ) : Continuous (L a f) :=
  (continuous_const.mul (cdp (sdp hf _) _)).add (continuous_const.mul (cdp (sdp hf _) _))

def jet (f : V) (hf : Sm f) : J :=
  (onK f hf.continuous.continuousOn, onK (dx f) (cdp hf _).continuousOn,
   onK (dy f) (cdp hf _).continuousOn)

lemma jetv {f : V} {hf : Sm f} {z : Plane} (hz : z ∈ K) : jv (jet f hf) z = f z := onKe (hf := hf.continuous.continuousOn) hz

lemma jetg {f : V} {hf : Sm f} {z : Plane} (hz : z ∈ K) : jg (jet f hf) z = gg f z :=
  Prod.ext (onKe (hf := (cdp hf ax).continuousOn) hz) (onKe (hf := (cdp hf ay).continuousOn) hz)

lemma decom (z : Plane) : z = z.1 • ax + z.2 • ay := by ext <;> simp [ax, ay]

lemma dp_eq (f : V) (z e : Plane) :
    dp e f z = e.1 * dx f z + e.2 * dy f z := by
  unfold dx dy dp
  conv => lhs; arg 2; rw [decom e]
  simp only [map_add, map_smul, smul_eq_mul]

lemma hb (a : ℝ) (u : Plane) : 0 ≤ H a u u := by
  unfold H
  rw [mul_assoc, mul_assoc (a^2), ← sq, ← sq]
  positivity

def jo (b : ℝ) : J := (ContinuousMap.const _ b, 0, 0)

lemma jov (b : ℝ) (x : Plane) : jv (jo b) x = b := rfl

lemma nev {f : J} (p : Plane) : |jv f p| ≤ ‖f‖ :=
  (evn _ _).trans (norm_fst_le _)
end

/-! ## Directional differentiation and contact at a local maximum -/

section
lemma lineD {f : V} (hf : Sm f) (p e : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (p + r • e)) (dp e f (p + t • e)) t :=
  (smd hf _).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => p + r • e) t
    (by simpa using ((hasDerivAt_id' t).smul_const e).const_add p)

lemma dp2 {f : V} (hf : Sm f) (e d : Plane) (z : Plane) :
    dp e (dp d f) z = dp d (dp e f) z := by
  have h' := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have b (i j : Plane) : dp i (dp j f) z =
      fderiv ℝ (fderiv ℝ f) z i j := by
    have hd := (h' z).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) j z)
    unfold dp
    rw [hd.fderiv]
    simp
  rw [b, b]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eq _ _

lemma mxDD {f : V} {x : Plane} (hf : Sm f) (h : IsLocalMax f x) (e : Plane) :
    dp e (dp e f) x ≤ 0 := by
  by_contra! hn
  let g := fun t : ℝ => x + t • e
  have h0 : g 0 = x := by simp [g]
  have c : Continuous g := by unfold g; fun_prop
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < dp e (dp e f) (g t) :=
    ((cdp (sdp hf e) e).comp c).continuousAt.eventually
      (lt_mem_nhds (by simpa only [Function.comp_apply, h0] using hn))
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), f (g t) ≤ f x :=
    (show Tendsto g (𝓝 0) (𝓝 x) by rw [← h0]; exact c.continuousAt).eventually h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (fun t => f (g t))
    (fun t => dp e f (g t)) (show 0 < δ/2 by positivity)
    (hf.continuous.comp c).continuousOn (fun t _ => lineD hf x e t)
  obtain ⟨s, hs, hc⟩ := exists_hasDerivAt_eq_slope (fun t => dp e f (g t))
    (fun t => dp e (dp e f) (g t)) hr.1 ((cdp hf e).comp c).continuousOn
    (fun t _ => lineD (sdp hf e) x e t)
  have H := (hb (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2, hr.2])).1
  have J' := (hb (y := δ/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).2
  have zero : dp e f x = 0 := by rw [dp, h.fderiv_eq_zero]; rfl
  rw [hc, sub_zero, h0, zero, sub_zero, he, h0] at H
  exact H.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr J') (by linarith)) hr.1.le)

lemma mxL {f : V} {z : Plane} (hf : Sm f) (h : IsLocalMax f z) (a : ℝ) :
    L a f z ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mxDD hf h _))
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mxDD hf h _))
end

section
variable {u v : V}

lemma dAdd (hu : Sm u) (hv : Sm v) (e : Plane) :
    dp e (fun z => u z + v z) = fun z => dp e u z + dp e v z := by
  ext z
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l e)
    (((smd hu z).hasFDerivAt.add (smd hv z).hasFDerivAt).fderiv)

lemma dSub (hu : Sm u) (hv : Sm v) (e : Plane) :
    dp e (fun z => u z - v z) = fun z => dp e u z - dp e v z := by
  ext z
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l e)
    (((smd hu z).hasFDerivAt.sub (smd hv z).hasFDerivAt).fderiv)

lemma dMul (hu : Sm u) (hv : Sm v) (e : Plane) :
    dp e (fun z => u z * v z) = fun z => dp e u z * v z + u z * dp e v z := by
  ext z
  unfold dp
  erw [((smd hu z).hasFDerivAt.mul (smd hv z).hasFDerivAt).fderiv]
  simp; ring

lemma dC (b : ℝ) (e : Plane) : dp e (fun _ => b) = fun _ => 0 := by
  ext z
  simp [dp]

lemma dSc (b : ℝ) (hu : Sm u) (e : Plane) :
    dp e (fun z => b * u z) = fun z => b * dp e u z := by
  rw [dMul contDiff_const hu, dC]; simp

lemma dNeg (hu : Sm u) (e : Plane) :
    dp e (fun z => -u z) = fun z => -dp e u z := by
  simpa using dSc (-1) hu e

lemma dSq (hu : Sm u) (e : Plane) :
    dp e (fun z => u z ^ 2) = fun z => 2*u z*dp e u z := by
  simp only [sq, dMul hu hu]
  ext; ring

lemma dX (e : Plane) : dp e (fun z => z.1) = fun _ => e.1 := by
  ext z
  unfold dp
  rw [fderiv_fst]; rfl

lemma dY (e : Plane) : dp e (fun z => z.2) = fun _ => e.2 := by
  ext z
  unfold dp
  rw [fderiv_snd]; rfl

lemma lAdd (hu : Sm u) (hv : Sm v) (a : ℝ) :
    L a (fun z => u z + v z) = fun z => L a u z + L a v z := by
  ext z
  simp only [L, dx, dy, dAdd hu hv, dAdd (sdp hu _) (sdp hv _)]
  ring

lemma lSub (hu : Sm u) (hv : Sm v) (a : ℝ) :
    L a (fun z => u z - v z) = fun z => L a u z - L a v z := by
  ext z
  simp only [L, dx, dy, dSub hu hv, dSub (sdp hu _) (sdp hv _)]
  ring

lemma lSc (b : ℝ) (hu : Sm u) (a : ℝ) :
    L a (fun z => b*u z) = fun z => b*L a u z := by
  ext z
  simp only [L, dx, dy, dSc b hu, dSc b (sdp hu _)]
  ring

lemma lC (b a : ℝ) : L a (fun _ => b) = fun _ => 0 := by
  simp [L, dx, dy, dC, funext_iff]

def Along (F : Plane → Plane) (e d : Plane) :=
  ∀ (z : Plane) (t : ℝ), F (z + t • e) = F z + t • d

lemma acD (hu : Sm u) {F : Plane → Plane} (hc : ContDiff ℝ ∞ F)
    {e d : Plane} (h : Along F e d) :
    dp e (u ∘ F) = dp d u ∘ F := by
  ext z
  have h1 := lineD (hu.comp hc) z e 0
  have h2 := lineD hu (F z) d 0
  simp only [Function.comp_apply, h _ _, zero_smul, add_zero] at h1 h2
  exact h1.unique h2

lemma acDs (hu : Sm u) {F : Plane → Plane} (hc : ContDiff ℝ ∞ F)
    {e d : Plane} {b : ℝ} (h : Along F e (b • d)) :
    dp e (u ∘ F) = fun z => b*dp d u (F z) := by
  rw [acD hu hc h]
  ext z
  simp [dp]

lemma acDD (hu : Sm u) {F : Plane → Plane} (hc : ContDiff ℝ ∞ F)
    {e d : Plane} {b : ℝ} (h : Along F e (b • d)) :
    dp e (dp e (u ∘ F)) = fun z => b^2*dp d (dp d u) (F z) := by
  erw [acDs hu hc h, dSc b ((sdp hu d).comp hc)]
  rw [acDs (sdp hu d) hc h]
  ext; ring
end

/-! ## Periodic extensions and odd reflection -/

section
abbrev Cell := Icc (-(1:ℝ)/2) (3/2)

abbrev Box : Set Plane := Cell ×ˢ Cell

def Per (u : V) := ∀ (z : Plane) (i j : ℤ), u (z.1+2*i, z.2+2*j) = u z

lemma fold1 (x : ℝ) : ∃ i : ℤ, x+2*i ∈ Cell := by
  refine ⟨-⌊(x+1/2)/2⌋, ?_⟩
  rw [Int.cast_neg]
  constructor
  · linarith [Int.floor_le ((x+1/2)/2)]
  · linarith [Int.lt_floor_add_one ((x+1/2)/2)]

lemma fold2 (z : Plane) : ∃ i j : ℤ, (z.1+2*i, z.2+2*j) ∈ Box := by
  obtain ⟨i, hi⟩ := fold1 z.1
  obtain ⟨j, hj⟩ := fold1 z.2
  exact ⟨i, j, hi, hj⟩

lemma perShift {u : V} (h : Per u) (p : Plane) : Per (fun z => u (p+z)) := by
  intro z i j
  convert h (p+z) i j using 2
  ext <;> simp <;> ring

lemma perSub {u v : V} (h : Per u) (g : Per v) : Per (fun z => u z - v z) :=
  fun z i j => congrArg₂ (· - ·) (h z i j) (g z i j)

lemma perMax {u : Plane → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hp : ∀ t, Per (fun z => u z t)) {r : ℝ} (hr : 0 < r) :
    ∃ z : Plane, ∃ t ∈ Icc 0 r, ∀ p : Plane, ∀ s ∈ Icc 0 r, u p s ≤ u z t := by
  obtain ⟨i, j, h⟩ := fold2 0
  have hc : IsCompact (Box ×ˢ Icc 0 r) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hm⟩ := hc.exists_isMaxOn ⟨(_, 0), h, left_mem_Icc.mpr hr.le⟩ hu.continuousOn
  refine ⟨z, t, ht, fun p s hs => ?_⟩
  obtain ⟨i, j, hp'⟩ := fold2 p
  apply (hp s p i j).ge.trans
  exact hm (show (_, s) ∈ Box ×ˢ Icc 0 r from ⟨hp', hs⟩)

def OddP (u : V) := Per u ∧ (∀ x y, u (1-x, y) = -u (x, y)) ∧ (∀ x y, u (x, 1-y) = -u (x, y))

lemma oddB {u : V} (h : OddP u) {C : ℝ} (b : ∀ p ∈ K, |u p| ≤ C) (p : Plane) :
    |u p| ≤ C := by
  obtain ⟨i, j, hp⟩ := fold2 p
  rw [← h.1 p i j]
  have h1 (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ Cell) : |u (x, y)| ≤ C := by
    by_cases hc : y ≤ 1/2
    · exact b _ ⟨hx, hy.1, hc⟩
    rw [← abs_neg, ← h.2.2]
    exact b _ ⟨hx, by constructor <;> linarith [hy.2]⟩
  generalize (p.1 + 2*(i:ℝ)) = x, (p.2 + 2*(j:ℝ)) = y at *
  obtain ⟨hx, hy⟩ := hp
  change x ∈ Cell at hx
  by_cases hc : x ≤ 1/2
  · exact h1 _ ⟨hx.1, hc⟩ _ hy
  rw [← abs_neg, ← h.2.1]
  exact h1 _ (by constructor <;> linarith [hx.2]) _ hy
end

section
def Axis (e : Plane) := e = ax ∨ e = ay

def pr (e z : Plane) := e.1*z.1 + e.2*z.2

def refl (e z : Plane) := z - (2 * pr e z) • e

lemma rs (e : Plane) : ContDiff ℝ ∞ (refl e) := by unfold refl pr; fun_prop

lemma r0 (e : Plane) : refl e 0 = 0 := by simp [refl, pr]

lemma refL {u : V} (hu : Sm u) (a : ℝ) (p : Plane) {e : Plane} (he : Axis e) (z : Plane) :
    L a (u ∘ (fun s => p + refl e s)) z = L a u (p + refl e z) := by
  let F := fun s => p + refl e s
  have hc : ContDiff ℝ ∞ F := contDiff_const.add (rs e)
  have h (d : Plane) (hd : Axis d) : ∃ b : ℝ, b^2 = 1 ∧ Along F d (b • d) := by
    refine ⟨1 - 2*pr e d, ?_⟩
    rcases he with rfl|rfl <;> rcases hd with rfl|rfl <;> constructor
    all_goals first | (norm_num [pr, ax, ay]; done) | (intro w t; ext <;> simp [F, refl, pr, ax, ay]; ring)
  obtain ⟨b, hb, hx⟩ := h ax (.inl rfl)
  obtain ⟨c, hc', hy⟩ := h ay (.inr rfl)
  unfold L dx dy
  simp only [acDD hu hc hx, acDD hu hc hy, hb, hc', one_mul, F]

lemma transL {u : V} (hu : Sm u) (a : ℝ) (p z : Plane) :
    L a (u ∘ (fun s => p + s)) z = L a u (p + z) := by
  have h : ContDiff ℝ ∞ (fun s : Plane => p + s) := contDiff_const.add contDiff_id
  have k (d : Plane) : Along (fun s => p+s) d d := fun w t => (add_assoc ..).symm
  simp only [L, dx, dy, acD hu h (k _), acD (sdp hu _) h (k _), Function.comp_apply]

def quad (e : Plane) (t A b : ℝ) (z : Plane) := A*(t + 2*pr e z) - b*(t + 2*pr e z)^2

lemma qsm (e : Plane) (t A b : ℝ) : Sm (quad e t A b) := by unfold Sm quad pr; fun_prop

lemma prD (e d : Plane) : dp d (pr e) = fun _ => pr e d := by
  have hx : Sm (fun z => z.1) := contDiff_fst
  have hy : Sm (fun z => z.2) := contDiff_snd
  unfold pr
  rw [dAdd (contDiff_const.mul hx) (contDiff_const.mul hy), dSc _ hx, dSc _ hy, dX, dY]

lemma qL (a : ℝ) (e : Plane) (t A b : ℝ) (z : Plane) : L a (quad e t A b) z = -8*b*H a e e := by
  let u := fun w : Plane => t + 2*pr e w
  have sp : Sm (pr e) := by unfold Sm pr; fun_prop
  have su : Sm u := contDiff_const.add (contDiff_const.mul sp)
  have du (d : Plane) : dp d u = fun _ => 2*pr e d := by
    unfold u; rw [dAdd contDiff_const (contDiff_const.mul sp), dC, dSc 2 sp, prD]; simp
  have h (d : Plane) : dp d (dp d (quad e t A b)) = fun _ => -8*b*(pr e d)^2 := by
    change dp d (dp d (fun w => A*u w - b*u w^2)) = _
    rw [dSub (contDiff_const.mul su) (contDiff_const.mul (su.pow 2)), dSc _ su, dSc _ (su.pow 2),
      dSq su, du, dSub contDiff_const (contDiff_const.mul ((contDiff_const.mul su).mul contDiff_const)),
      dC, dSc _ ((contDiff_const.mul su).mul contDiff_const), dMul (contDiff_const.mul su) contDiff_const,
      dC, dSc 2 su, du]
    ext; ring
  simp only [L, dx, dy, h, H, pr, ax, ay]
  ring
end

/-! ## A gradient estimate by doubling the variables -/

section
/- Reflect the displacement of the second point in the selected axis direction.
At an interior maximum the separation then changes at twice the speed, so
the concave quadratic penalty dominates both Laplacian errors. Applying the
same estimate to differences of translates gives compactness of gradients. -/
lemma double1 {u : V} {a r b M : ℝ} {e : Plane} (he : Axis e)
    (hu : Sm u) (hp : Per u) (hr : 0 < r) (hb : 0 < b)
    (hm : ∀ z, |u z| ≤ M) (hl : ∀ z, |L a u z| < b*H a e e)
    (p : Plane) (s : ℝ) (hs : s ∈ Icc 0 r) :
    u (p+s • e) - u p ≤ (2*M/r+b*r)*s := by
  let A := 2*M/r+b*r
  let W := fun z : Plane => fun t : ℝ => u (z+t • e) - u z - (A*t-b*t^2)
  have wc : Continuous (Function.uncurry W) := by
    unfold W Function.uncurry
    apply Continuous.sub
    · exact (hu.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
        (hu.continuous.comp continuous_fst)
    · fun_prop
  have wp (t : ℝ) : Per (fun z => W z t) := by
    intro z i j
    have h' := perShift hp (t • e) z i j
    dsimp only [W] at *
    rw [hp z i j, add_comm _ (t • e), h', add_comm (t • e) _]
  obtain ⟨z, t, ht, hz⟩ := perMax wc wp hr
  suffices W z t ≤ 0 by
    have h' := (hz p s hs).trans this
    unfold W at h'
    change _ ≤ A*s
    linarith [show 0 ≤ b*s^2 by positivity]
  by_cases h0 : t = 0
  · simp [h0, W]
  by_cases h1 : t = r
  · subst t
    have heq : A*r-b*r^2=2*M := by unfold A; field_simp; ring
    unfold W
    rw [heq]
    linarith [(abs_le.mp (hm (z+r • e))).2, (abs_le.mp (hm z)).1]
  let x := z+t • e
  let F := u ∘ (fun w => x+w)
  let G' := u ∘ (fun w => z+refl e w)
  have cf : Sm F := hu.comp (contDiff_const.add contDiff_id)
  have ck' : Sm G' := hu.comp (contDiff_const.add (rs e))
  have hh : IsLocalMax (fun w => F w - G' w - quad e t A b w) 0 := by
    have c : Continuous (fun w => t + 2*pr e w) := by unfold pr; fun_prop
    have hi : t + 2*pr e 0 ∈ Ioo 0 r := by
      simpa [pr] using (show t ∈ Ioo 0 r from ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩)
    filter_upwards [c.continuousAt.eventually (isOpen_Ioo.mem_nhds hi)] with w hw
    have eqn : z + refl e w + (t + 2*pr e w) • e = x+w := by
      unfold x refl
      rw [add_smul]
      abel
    have mi := hz (z+refl e w) _ (Ioo_subset_Icc_self hw)
    unfold W at mi
    rw [eqn] at mi
    simpa [F, G', quad, pr, r0, x] using mi
  have h := mxL ((cf.sub ck').sub (qsm ..)) hh a
  simp only [lSub (cf.sub ck') (qsm ..), lSub cf ck', qL] at h
  unfold F G' at h
  rw [refL hu a z he, transL hu, r0, add_zero, add_zero] at h
  linarith only [h, (abs_nonneg _).trans_lt (hl z), (abs_lt.mp (hl x)).1, (abs_lt.mp (hl z)).2]

lemma double2 {u : V} {a r b M : ℝ} {e : Plane} (he : Axis e)
    (hu : Sm u) (hp : Per u) (hr : 0 < r) (hb : 0 < b)
    (hm : ∀ z, |u z| ≤ M) (hl : ∀ z, |L a u z| < b*H a e e)
    (p : Plane) : |dp e u p| ≤ 2*M/r+b*r := by
  have up (f : V) (hf : Sm f) (pf : Per f) (mf : ∀ z, |f z| ≤ M)
      (lf : ∀ z, |L a f z| < b*H a e e) : dp e f p ≤ 2*M/r+b*r := by
    have hd := (lineD hf p e 0).hasDerivWithinAt (s := Ioi 0)
    rw [zero_smul, add_zero] at hd
    apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0) |>.mp hd)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs' hr'
    simp only [slope_def_field, sub_zero, zero_smul, add_zero]
    exact (div_le_iff₀ hs').mpr (double1 he hf pf hr hb mf lf p s ⟨le_of_lt hs', le_of_lt hr'⟩)
  refine abs_le.mpr ⟨neg_le.mp ?_, up u hu hp hm hl⟩
  have h := up (fun z => -1*u z) (contDiff_const.mul hu)
    (fun z i j => congrArg (fun x : ℝ => -1*x) (hp z i j))
    (by simpa using hm) (by simp only [lSc (-1) hu]; simpa using hl)
  rw [dSc (-1) hu] at h; simpa using h
end

section
def Scale (a C : ℝ) := 0 < a ∧ a ≤ C ∧ a⁻¹ ≤ C ∧ 1 ≤ C

lemma Scale.one {a C : ℝ} (h : Scale a C) {e : Plane} (he : Axis e) :
    1 ≤ C^2 * H a e e := by
  obtain ⟨ha, hb, hc, _⟩ := h
  rcases he with rfl|rfl <;> simp only [H, mul_zero, mul_one, zero_add, add_zero, ← mul_pow]
  · exact one_le_pow₀ ((le_mul_inv_iff₀ ha).mpr (by simpa using hb))
  · exact one_le_pow₀ ((div_le_iff₀ ha).mp (by simpa using hc))

def cap (C : ℝ) := (2*C+1)*C^2

def lip (C : ℝ) := 2*C+cap C

def Pool (a C : ℝ) (u : V) := Scale a C ∧ Sm u ∧ Per u ∧
    (∀ z, |u z| ≤ C) ∧ ∀ z, |L a u z| ≤ C

lemma tcap {a C : ℝ} (ha : Scale a C) {e : Plane} (he : Axis e) :
    2*C < cap C * H a e e := by
  have h := ha.2.2.2
  unfold cap
  rw [mul_assoc]
  nlinarith [ha.one he]

lemma pdB {u : V} {a C : ℝ} (h : Pool a C u) {e : Plane} (he : Axis e) (z : Plane) :
    |dp e u z| ≤ lip C := by
  obtain ⟨ha, hs, hp, hm, hl⟩ := h
  have hC : 0 < C := ha.1.trans_le ha.2.1
  have hh := double2 he hs hp zero_lt_one (show 0 < cap C by unfold cap; positivity)
    hm (a := a) (fun p => (hl p).trans_lt <| by linarith [tcap ha he]) z
  simpa [lip] using hh

lemma plip {u : V} {a C : ℝ} (h : Pool a C u) (p q : Plane) :
    |u p - u q| ≤ 2*lip C * dist p q := by
  let e := p-q
  have ht := h.2.1
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope (fun t => u (q + t • e))
    (fun t => dp e u (q+t • e)) zero_lt_one
    (ht.continuous.comp (by fun_prop : Continuous (fun t : ℝ => q + t • e))).continuousOn
    (fun t _ => lineD ht q e t)
  simp [e] at hs
  rw [← hs, dp_eq]
  have hx := abs_nonneg (dx u (q+s • (p-q)))
  have h1 : |(p-q).1| ≤ dist p q := by rw [dist_eq_norm]; exact norm_fst_le (p-q)
  have h2 : |(p-q).2| ≤ dist p q := by rw [dist_eq_norm]; exact norm_snd_le (p-q)
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add (mul_le_mul h1 (pdB h (.inl rfl) _) (abs_nonneg _) dist_nonneg)
    (mul_le_mul h2 (pdB h (.inr rfl) _) (abs_nonneg _) dist_nonneg)).trans
  exact le_of_eq (by ring)

lemma pdLip {a C : ℝ} {u : V} (h : Pool a C u) {e : Plane} (he : Axis e)
    (p q : Plane) (r : ℝ) (hr : 0 < r) :
    |dp e u p - dp e u q| ≤ 2*(2*lip C * dist p q)/r + cap C*r := by
  obtain ⟨ha, hs, hp, hm, hl⟩ := show Pool a C u from h
  have hC : 0 < C := ha.1.trans_le ha.2.1
  let F := fun x : Plane => u ∘ (fun z => x + z)
  have c (x) : Sm (F x) := hs.comp (contDiff_const.add contDiff_id)
  have ll (z : Plane) : |L a (fun w => F p w - F q w) z| < cap C * H a e e := by
    simp only [lSub (c p) (c q)]
    unfold F
    rw [transL hs, transL hs]
    exact ((abs_sub ..).trans (add_le_add (hl _) (hl _))).trans_lt (by linarith [tcap ha he])
  have h1 := double2 he ((c p).sub (c q)) (perSub (perShift hp p) (perShift hp q)) hr
    (show 0 < cap C by unfold cap; positivity) (M := 2*lip C*dist p q)
    (fun z => by simpa [F] using plip h (p+z) (q+z)) ll 0
  have eqn (x) : dp e (F x) 0 = dp e u x := by
    have hx : Along (fun s => x+s) e e := fun w t => (add_assoc ..).symm
    unfold F
    rw [acD hs (F := fun z => x+z) (contDiff_const.add contDiff_id) hx]
    simp
  simp only [dSub (c p) (c q), eqn] at h1
  exact h1
end

/-! ## Compactness in the space of first jets -/

section
def ballR (C : ℝ) : Set R := {f | (∀ z, |f z| ≤ lip C) ∧
  ∀ p q r, 0 < r → dist (f p) (f q) ≤ (2*lip C+4*lip C/r)*dist p q + cap C*r}

lemma ballcp {C : ℝ} (hC : 0 < C) : IsCompact (closure (ballR C)) := by
  let E := ContinuousMap.isometryEquivBoundedOfCompact (↥K) ℝ
  let A := E '' ballR C
  have h1 : ∀ f : BoundedContinuousFunction (↥K) ℝ, ∀ z, f ∈ A → f z ∈ Icc (-(lip C)) (lip C) := by
    rintro _ z ⟨f, hf, rfl⟩
    exact abs_le.mp (hf.1 z)
  have h2 : Equicontinuous ((↑) : A → (↥K) → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hb : 0 < cap C := by unfold cap; positivity
    have hl : 0 < lip C := by unfold lip; positivity
    let r := ε/(2*cap C)
    have hr : 0 < r := by unfold r; positivity
    let d := 2*lip C+4*lip C/r
    have hd : 0 < d := by unfold d; positivity
    refine ⟨ε/(2*d), by positivity, ?_⟩
    rintro y hy ⟨_, f, hf, rfl⟩
    have he : cap C*r=ε/2 := by unfold r; field_simp
    rw [dist_comm] at hy
    have H := (lt_div_iff₀' (show 0 < 2*d by positivity)).mp hy
    refine (hf.2 x y r hr).trans_lt ?_
    rw [he]
    change d * _ + ε/2 < ε
    linarith
  have hh := (BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc A h1 h2).image E.symm.continuous
  refine hh.of_isClosed_subset isClosed_closure (closure_minimal ?_ hh.isClosed)
  exact fun f hf => ⟨E f, subset_closure (mem_image_of_mem _ hf), E.symm_apply_apply f⟩

def ballJ (C : ℝ) : Set J := closure (ballR C) ×ˢ (closure (ballR C) ×ˢ closure (ballR C))

lemma ballJcp {C : ℝ} (hC : 0 < C) : IsCompact (ballJ C) :=
  (ballcp hC).prod ((ballcp hC).prod (ballcp hC))

lemma poolmem {u : V} {a C : ℝ} (h : Pool a C u) : jet u h.2.1 ∈ ballJ C := by
  have hC : 0 < C := h.1.1.trans_le h.1.2.1
  have hb : 0 < cap C := by unfold cap; positivity
  have hl : 0 < lip C := by unfold lip; positivity
  have hd {e : Plane} (he : Axis e) : onK (dp e u) (cdp h.2.1 e).continuousOn ∈ closure (ballR C) := by
    refine subset_closure ⟨fun z => pdB h he z, ?_⟩
    intro p q r hr
    rw [Real.dist_eq]
    refine (pdLip h he p q r hr).trans ?_
    change _ ≤ _ * dist p.val q.val + _
    apply add_le_add_left
    have hd := dist_nonneg (x := p.val) (y := q.val)
    field_simp
    nlinarith
  refine ⟨subset_closure ⟨fun z => (h.2.2.2.1 z).trans (show C ≤ lip C by unfold lip; linarith), ?_⟩,
    hd (.inl rfl), hd (.inr rfl)⟩
  intro p q r hr
  rw [Real.dist_eq]
  refine (plip h p q).trans ?_
  change _ ≤ _ * dist p.val q.val + _
  rw [add_mul]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
end

/-! ## Trigonometric modes and inversion on their span -/

section
open Real

variable {a : ℝ}

lemma oddAdd {u v : V} (h : OddP u) (g : OddP v) : OddP (fun z => u z + v z) := by
  refine ⟨fun z i j => congrArg₂ (· + ·) (h.1 z i j) (g.1 z i j), ?_, ?_⟩
  · intro x y; simp only [h.2.1, g.2.1]; ring
  · intro x y; simp only [h.2.2, g.2.2]; ring

lemma oddSc {u : V} (b : ℝ) (h : OddP u) : OddP (fun z => b*u z) := by
  refine ⟨fun z i j => congrArg (b*·) (h.1 z i j), ?_, ?_⟩
  · intro x y; simp only [h.2.1]; ring
  · intro x y; simp only [h.2.2]; ring

lemma odd0 : OddP (fun _ => 0) := ⟨fun _ _ _ => rfl, by simp, by simp⟩

lemma oddbd {u : V} (h : OddP u) {z : Plane} (hz : z ∈ K \ Q) : u z = 0 := by
  obtain ⟨x, y⟩ := z
  have h1 (t : ℝ) : u (1/2, t) = 0 := by
    have := h.2.1 (1/2) t
    norm_num at this
    linarith
  have h2 (t : ℝ) : u (t, 1/2) = 0 := by
    have := h.2.2 t (1/2)
    norm_num at this
    linarith
  have h3 (t : ℝ) : u (-1/2, t) = 0 := by
    have := h.2.1 (-1/2) t
    rw [show u (1- -1/2, t)=u (-1/2, t) by convert h.1 (-1/2, t) 1 0 using 2; norm_num] at this
    linarith
  have h4 (t : ℝ) : u (t, -1/2) = 0 := by
    have := h.2.2 t (-1/2)
    rw [show u (t, 1- -1/2)=u (t, -1/2) by convert h.1 (t, -1/2) 0 1 using 2; norm_num] at this
    linarith
  rcases hz with ⟨hk, hq⟩
  apply (ki _).mp at hk
  rw [qi] at hq
  dsimp at hk hq
  rcases hk.1.eq_or_lt with rfl|hx
  · exact h3 _
  rcases hk.2.1.eq_or_lt with rfl|hx'
  · exact h1 _
  rcases hk.2.2.1.eq_or_lt with rfl|hy
  · exact h4 _
  rcases hk.2.2.2.eq_or_lt with rfl|hy'
  · exact h2 _
  exact (hq ⟨hx, hx', hy, hy'⟩).elim

def ang (x : ℝ) := (x + 1/2)*π

def sn (i : ℤ) (x : ℝ) := sin (i * ang x)

def mode (i j : ℤ) (p : Plane) := sn i p.1 * sn j p.2

lemma ms (i j : ℤ) : Sm (mode i j) := by unfold Sm mode sn ang; fun_prop

def wave (i j : ℤ) := onK _ (ms i j).continuous.continuousOn

lemma mo (i j : ℤ) : OddP (mode i j) := by
  have k (i d : ℤ) (x : ℝ) : sn i (x+2*d) = sn i x := by
    unfold sn ang
    convert sin_add_int_mul_two_pi ((i:ℝ)*((x+1/2)*π)) (i*d) using 2
    push_cast; ring
  have h (i : ℤ) (x : ℝ) : sn i (1-x) = -sn i x := by
    unfold sn ang
    convert sin_int_mul_two_pi_sub ((i:ℝ)*((x+1/2)*π)) i using 2
    ring
  exact ⟨by intro z d e; simp [mode, k], by simp [mode, h], by simp [mode, h]⟩

lemma dSin {u : V} (hu : Sm u) (e : Plane) :
    dp e (fun z => sin (u z)) = fun z => cos (u z) * dp e u z := by
  ext z
  unfold dp
  rw [((smd hu z).hasFDerivAt.sin).fderiv]
  simp

lemma dCos {u : V} (hu : Sm u) (e : Plane) :
    dp e (fun z => cos (u z)) = fun z => -sin (u z) * dp e u z := by
  ext z
  unfold dp
  rw [((smd hu z).hasFDerivAt.cos).fderiv]
  simp

def freq (a : ℝ) (i j : ℤ) := a⁻¹^2*((i:ℝ)*π)^2+a^2*((j:ℝ)*π)^2

lemma mlap (a : ℝ) (i j : ℤ) : L a (mode i j) = fun z => -freq a i j * mode i j z := by
  let f := fun z : Plane => (i:ℝ)*ang z.1
  let g := fun z : Plane => (j:ℝ)*ang z.2
  have sf : Sm f := by unfold Sm f ang; fun_prop
  have sg : Sm g := by unfold Sm g ang; fun_prop
  have df (e : Plane) : dp e f = fun _ => (i:ℝ)*e.1*π := by
    unfold f ang
    have h : Sm (fun p => p.1 + 1/2) := contDiff_fst.add contDiff_const
    rw [dSc _ (h.mul contDiff_const), dMul h contDiff_const, dAdd contDiff_fst contDiff_const, dX, dC, dC]
    ext; ring
  have dg (e : Plane) : dp e g = fun _ => (j:ℝ)*e.2*π := by
    unfold g ang
    have h : Sm (fun p => p.2 + 1/2) := contDiff_snd.add contDiff_const
    rw [dSc _ (h.mul contDiff_const), dMul h contDiff_const, dAdd contDiff_snd contDiff_const, dY, dC, dC]
    ext; ring
  have h (e : Plane) : dp e (dp e (mode i j)) = fun z =>
      -(((i:ℝ)*e.1*π)^2+((j:ℝ)*e.2*π)^2)*mode i j z +
       2*(i:ℝ)*e.1*π*(j:ℝ)*e.2*π*cos (f z)*cos (g z) := by
    change dp e (dp e (fun z => sin (f z)*sin (g z))) =
      fun z => _*(sin (f z)*sin (g z)) + _
    simp only [dMul sf.sin sg.sin, dSin sf, dSin sg, df, dg]
    simp only [dAdd ((sf.cos.mul contDiff_const).mul sg.sin) (sf.sin.mul (sg.cos.mul contDiff_const)),
      dMul (sf.cos.mul contDiff_const) sg.sin, dMul sf.sin (sg.cos.mul contDiff_const),
      dMul sf.cos contDiff_const, dMul sg.cos contDiff_const, dCos sf, dCos sg, dSin sf, dSin sg, dC, df, dg]
    ext; ring
  ext z
  simp only [L, dx, dy, h, ax, ay, freq]
  ring
end

section
open Real

def good (a : ℝ) : Submodule ℝ R where
  carrier := {g | ∃ u : V, Sm u ∧ OddP u ∧ OddP (L a u) ∧ ∀ z ∈ K, -L a u z = ev g z}
  zero_mem' := ⟨fun _ => 0, contDiff_const, odd0, by rw [lC]; exact odd0,
    fun z _ => by rw [lC, neg_zero]; rfl⟩
  add_mem' := by
    rintro g h ⟨u, hs, ho, hl, he⟩ ⟨v, ht, hp, hm, hf⟩
    refine ⟨_, hs.add ht, oddAdd ho hp, by rw [lAdd hs ht]; exact oddAdd hl hm, ?_⟩
    intro z hz
    change -(L a (fun x => u x + v x) z) = ev g z + ev h z
    rw [lAdd hs ht, ← he z hz, ← hf z hz]
    ring
  smul_mem' := by
    rintro b g ⟨u, hs, ho, hl, he⟩
    refine ⟨_, contDiff_const.mul hs, oddSc b ho, by rw [lSc b hs]; exact oddSc b hl, ?_⟩
    intro z hz
    change -(L a (fun x => b*u x) z) = b * ev g z
    rw [lSc b hs, ← he z hz]
    ring

lemma mGood {a : ℝ} (ha : 0 < a) (i j : ℤ) : wave i j ∈ good a := by
  by_cases hi : i = 0
  · rw [show wave i j = 0 by apply ext; intro z hz; rw [wave, onKe hz, hi]; simp [ev, mode, sn]]
    exact (good a).zero_mem
  have hc : 0 < freq a i j := by
    unfold freq
    have : (i:ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  let b := (freq a i j)⁻¹
  refine ⟨fun p => b*mode i j p, contDiff_const.mul (ms i j), oddSc b (mo i j), ?_, ?_⟩
  · rw [lSc b (ms ..), mlap]
    exact oddSc _ (oddSc _ (mo ..))
  intro z hz
  rw [wave, onKe hz, lSc b (ms ..), mlap]
  unfold b
  field_simp

def waves := Submodule.span ℝ (Set.range fun ij : ℤ × ℤ => wave ij.1 ij.2)

lemma wavemem (i j : ℤ) : wave i j ∈ waves := Submodule.subset_span ⟨(i, j), rfl⟩

lemma wgood {a : ℝ} (ha : 0 < a) : waves ≤ good a :=
  Submodule.span_le.mpr (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact mGood ha i j)

def alg : Subalgebra ℝ R where
  carrier := {f | ∀ g ∈ waves, f * g ∈ waves}
  algebraMap_mem' := by
    intro b g h
    rw [← Algebra.smul_def]
    exact waves.smul_mem b h
  mul_mem' := by
    intro u v hu hv w hw
    rw [mul_assoc]
    exact hu _ (hv w hw)
  add_mem' := by
    intro u v hu hv w hw
    rw [add_mul]
    exact waves.add_mem (hu w hw) (hv w hw)
  one_mem' := fun g h => by rwa [one_mul]
  zero_mem' := fun g _ => by rw [zero_mul]; exact waves.zero_mem

lemma aMem {f : R} (hf : ∀ i j, f * wave i j ∈ waves) : f ∈ alg := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨i, j⟩, rfl⟩ := hx; exact hf i j
  | zero => rw [mul_zero]; exact waves.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact waves.add_mem hx hy
  | smul t x _ hx => rw [mul_smul_comm]; exact waves.smul_mem t hx

def cx : R := ⟨fun z => cos (ang z.val.1), by unfold ang; fun_prop⟩

def cy : R := ⟨fun z => cos (ang z.val.2), by unfold ang; fun_prop⟩

lemma sncos (i : ℤ) (x : ℝ) : cos (ang x) * sn i x = (sn (i+1) x + sn (i-1) x)/2 := by
  unfold sn
  push_cast
  rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
  ring

lemma cxm : cx ∈ alg := by
  apply aMem
  intro i j
  rw [show cx*wave i j = (1/2:ℝ) • (wave (i+1) j + wave (i-1) j) by
    apply ContinuousMap.ext; intro z
    change cos _ * mode i j z = (1/2:ℝ)*(mode (i+1) j z + mode (i-1) j z)
    unfold mode; rw [← mul_assoc, sncos]; ring]
  exact waves.smul_mem _ (waves.add_mem (wavemem _ _) (wavemem _ _))

lemma cym : cy ∈ alg := by
  apply aMem
  intro i j
  rw [show cy*wave i j = (1/2:ℝ) • (wave i (j+1) + wave i (j-1)) by
    apply ContinuousMap.ext; intro z
    change cos _ * mode i j z = (1/2:ℝ)*(mode i (j+1) z + mode i (j-1) z)
    unfold mode; rw [mul_left_comm, sncos]; ring]
  exact waves.smul_mem _ (waves.add_mem (wavemem _ _) (wavemem _ _))
end

/-! ## Approximation of continuous right hand sides in the interior -/

section
open Real

lemma angle {x : ℝ} (hx : x ∈ I) : ang x ∈ Icc 0 π := by
  unfold ang
  constructor <;> nlinarith [hx.1, hx.2, pi_pos]

lemma sep : alg.SeparatesPoints := by
  have h {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (he : cos (ang x) = cos (ang y)) : x = y := by
    have h1 := strictAntiOn_cos.injOn (angle hx) (angle hy) he
    exact add_right_cancel (mul_right_cancel₀ pi_ne_zero h1)
  intro x y hxy
  by_cases he : cx x = cx y
  · refine ⟨_, ⟨cy, cym, rfl⟩, fun h' => hxy ?_⟩
    exact Subtype.ext (Prod.ext (h x.property.1 y.property.1 he) (h x.property.2 y.property.2 h'))
  exact ⟨_, ⟨cx, cxm, rfl⟩, he⟩

abbrev weight := wave 1 1

lemma wm (x : ↥K) : 0 ≤ weight x ∧ weight x ≤ 1 := by
  have h {a : ℝ} (ha : a ∈ I) : 0 ≤ sn 1 a ∧ sn 1 a ≤ 1 := by
    simp only [sn, Int.cast_one, one_mul]
    exact ⟨sin_nonneg_of_nonneg_of_le_pi (angle ha).1 (angle ha).2, sin_le_one _⟩
  have hx := h x.property.1
  have hy := h x.property.2
  exact ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩

lemma wp {z : Plane} (hz : z ∈ Q) : 0 < ev weight z := by
  have h {a : ℝ} (ha : a ∈ Ioo (-(1:ℝ)/2) (1/2)) : 0 < sn 1 a := by
    simp only [sn, Int.cast_one, one_mul, ang]
    apply sin_pos_of_pos_of_lt_pi <;> nlinarith [ha.1, ha.2, pi_pos]
  rw [weight, wave, onKe (qk hz)]
  exact mul_pos (h hz.1) (h hz.2)

def Loc (U : Set Plane) (u : ℕ → V) (v : V) :=
  ∀ x ∈ U, ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ z : ℕ → Plane, Tendsto z atTop (𝓝 x) →
    Tendsto (fun n => u (k n) (z n)) atTop (𝓝 (v x))

def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)

lemma ep (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma et : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma appr (g : R) : ∃ v : ℕ → R, (∀ n, v n ∈ waves) ∧
    (∀ n z, |ev (v n) z| ≤ ‖g‖+1) ∧ Loc Q (fun n => ev (v n)) (ev g) := by
  let f := fun n => (⟨fun z => g z / (weight z + eps n),
    g.continuous.div (weight.continuous.add continuous_const)
      (fun z => (add_pos_of_nonneg_of_pos (wm z).1 (ep n)).ne')⟩ : R)
  choose v hv using fun n => ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    alg sep (f n) (eps n) (ep n)
  let b := fun n => (v n).val*weight
  let w := fun n z => ev g z * (ev weight z/(ev weight z + eps n))
  have er (n z) : |ev (b n) z - w n z| ≤ eps n := by
    have hw := wm (ck z)
    have h := (ed _ _ z).trans (hv n).le
    have he : ev (b n) z - w n z = (ev (v n).val z - ev (f n) z)*ev weight z := by
      change ev (v n).val z * ev weight z - ev g z * _ =
        (ev (v n).val z - ev g z / (ev weight z + eps n))*ev weight z
      ring
    rw [he, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [ev, abs_of_nonneg hw.1]; exact hw.2) |>.trans h
  refine ⟨b, fun n => (v n).property _ (wavemem _ _), ?_, ?_⟩
  · intro n z
    have hw : 0 ≤ ev weight z := (wm (ck z)).1
    have hd := add_pos_of_nonneg_of_pos hw (ep n)
    have h : |w n z| ≤ ‖g‖ := by
      unfold w
      rw [abs_mul, abs_of_nonneg (div_nonneg hw hd.le)]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hd).mpr
        (le_add_of_nonneg_right (ep n).le))).trans (evn g z)
    have hn : eps n ≤ 1 := by unfold eps; exact (div_le_one (by positivity)).mpr (by simp)
    linarith [abs_sub_abs_le_abs_sub (ev (b n) z) (w n z), er n z]
  intro x hx k hk z hz
  have t := (evc weight).continuousAt.tendsto.comp hz
  have hr := ((evc g).continuousAt.tendsto.comp hz).mul
    (t.div (t.add (et.comp hk)) (by simpa using (wp hx).ne'))
  have hw : Tendsto (fun n => w (k n) (z n)) atTop (𝓝 (ev g x)) := by
    simpa [w, Function.comp_def, div_self (wp hx).ne'] using hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hw.sub (et.comp hk)) (by simpa using hw.add (et.comp hk))
    (fun n => by linarith [(abs_le.mp (er (k n) (z n))).1])
    (fun n => by linarith [(abs_le.mp (er (k n) (z n))).2])
end

/-! ## Barriers, the maximum principle and the solution class -/

section
def wall (e : Plane) (z : Plane) := 1/4 - (pr e z)^2

lemma wallS (e : Plane) : Sm (wall e) := by unfold Sm wall pr; fun_prop

lemma wallL (a : ℝ) (e : Plane) : L a (wall e) = fun _ => -2*H a e e := by
  rw [show wall e = fun z => 1/4+quad e 0 0 (1/4) z by ext; unfold wall quad; ring,
    lAdd contDiff_const (qsm ..), lC]
  ext; rw [qL]; ring

lemma wallB {e z : Plane} (he : Axis e) (hz : z ∈ K) :
    0 ≤ wall e z ∧ wall e z ≤ 1 := by
  have h : pr e z ∈ I := by
    rcases he with rfl|rfl
    · simpa [pr, ax] using hz.1
    · simpa [pr, ay] using hz.2
  unfold wall
  constructor <;> nlinarith [h.1, h.2]

lemma positiveH {a : ℝ} (ha : 0 < a) {e : Plane} (he : Axis e) : 0 < H a e e := by
  rcases he with rfl | rfl <;> simp [H] <;> positivity

lemma smx {u : V} {a : ℝ} (hu : Sm u) (hl : ∀ z ∈ Q, 0 < L a u z)
    (hb : ∀ z ∈ K \ Q, u z ≤ 0) (p : Plane) (hp : p ∈ K) : u p ≤ 0 := by
  obtain ⟨z, hz, hm⟩ := kcp.exists_isMaxOn ⟨p, hp⟩ hu.continuous.continuousOn
  apply (hm hp).trans
  by_cases h : z ∈ Q
  · exact ((hl z h).not_ge (mxL hu (hm.isLocalMax (qnh h)) a)).elim
  exact hb z ⟨hz, h⟩

lemma sBound {u : V} {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hu : Sm u) (hb : ∀ z ∈ K \ Q, u z = 0) (hl : ∀ z ∈ K, |L a u z| ≤ D)
    (p : Plane) (hp : p ∈ K) : |u p| ≤ D*a^2 := by
  have h (v : V) (hv : Sm v) (h₁ : ∀ z ∈ K \ Q, v z = 0)
      (h₂ : ∀ z ∈ K, -D ≤ L a v z) : v p ≤ D*a^2 := by
    have h3 : ∀ z ∈ Q, 0 < L a (fun z => v z - D*a^2*wall ax z) z := by
      intro z hz
      simp only [lSub hv (contDiff_const.mul (wallS ax)), lSc _ (wallS _), wallL]
      have h' : D*a^2*(-2*H a ax ax) = -2*D := by simp [H]; field_simp
      rw [h']
      linarith [h₂ z (qk hz)]
    have h4 := smx (hv.sub (contDiff_const.mul (wallS ax))) h3
      (fun z hz => sub_nonpos.mpr ((h₁ z hz).le.trans (mul_nonneg (by positivity)
        (wallB (.inl rfl) hz.1).1))) p hp
    exact (sub_nonpos.mp h4).trans (mul_le_of_le_one_right (by positivity) (wallB (.inl rfl) hp).2)
  refine abs_le.mpr ⟨?_, h u hu hb (fun z hz => (abs_le.mp (hl z hz)).1)⟩
  have h' := h (fun z => -1*u z) (contDiff_const.mul hu) (fun z hz => by rw [hb z hz, mul_zero])
    (fun z hz => by rw [lSc (-1) hu]; linarith [(abs_le.mp (hl z hz)).2])
  linarith
end

section
/- The solution of -L u = g has trace b. Its approximants converge with both
first derivatives on the closed square. The Laplacians are bounded there
and converge locally in the open square. This permits boundary integrals
without assuming that second derivatives extend continuously to corners. -/
structure Series (a b : ℝ) (f : J) (g : R) where
  u : ℕ → V
  sm : ∀ n, Sm (u n)
  bd : ∀ n z, z ∈ K \ Q → u n z = b
  lim : Tendsto (fun n => jet (u n) (sm n)) atTop (𝓝 f)
  bnd : ∃ D : ℝ, ∀ n z, z ∈ K → |L a (u n) z| ≤ D
  lap : Loc Q (fun n z => L a (u n) z) (fun z => -ev g z)

def Sol (a b : ℝ) (f : J) (g : R) := Nonempty (Series a b f g)

def container (C D : ℝ) := C+D+D*C^2

lemma solve0 {a C D : ℝ} (ha : Scale a C) (hD : 0 < D) {g : R} (hg : ‖g‖+1 ≤ D) :
    ∃ f ∈ ballJ (container C D), Sol a 0 f g := by
  obtain ⟨v, hv, hb, ht⟩ := appr g
  have h (n) := wgood ha.1 (hv n)
  change ∀ n, ∃ u : V, Sm u ∧ OddP u ∧ OddP (L a u) ∧ ∀ z ∈ K, -L a u z = ev (v n) z at h
  choose u hs ho hl he using h
  have hh (n z) : |L a (u n) z| ≤ D := by
    apply oddB (hl n) _ z
    intro p hp
    rw [← abs_neg, he n p hp]
    exact (hb n p).trans hg
  have hc := ha.1.trans_le ha.2.1
  have h1 : C ≤ container C D := by unfold container; nlinarith [show 0 ≤ D*C^2 by positivity]
  have h2 : D ≤ container C D := by unfold container; linarith [show 0 ≤ D*C^2 by positivity]
  have h3 : D*a^2 ≤ container C D := by
    have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1.le ha.2.1 2) hD.le
    unfold container; linarith
  have h4 (n : ℕ) : Pool a (container C D) (u n) :=
    ⟨⟨ha.1, ha.2.1.trans h1, ha.2.2.1.trans h1, ha.2.2.2.trans h1⟩, hs n, (ho n).1,
      oddB (ho n) (fun p hp => (sBound ha.1 hD (hs n) (fun _ => oddbd (ho n))
        (fun z _ => hh n z) p hp).trans h3), fun z => (hh n z).trans h2⟩
  obtain ⟨f, hf, k, hk, ht'⟩ := (ballJcp (hc.trans_le h1)).tendsto_subseq
    (x := fun n => jet (u n) (hs n)) (fun n => poolmem (h4 n))
  refine ⟨f, hf, ⟨⟨u ∘ k, fun n => hs _, fun n _ => oddbd (ho _), ht',
    ⟨D, fun n z _ => hh _ _⟩, ?_⟩⟩⟩
  intro x hx d hd z hz
  apply (ht x hx (k ∘ d) (hk.tendsto_atTop.comp hd) z hz).neg.congr'
  filter_upwards [hz.eventually (qnh hx)] with n hn
  simp only [Function.comp_apply, ← he _ _ hn, neg_neg]
end

/-! ## Contact inequalities for limits of smooth functions -/

section
def Near {E : Type} [TopologicalSpace E] (x : Plane) (u : ℕ → Plane → E) (v : E) :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ z : ℕ → Plane, Tendsto z atTop (𝓝 x) →
    Tendsto (fun n => u (k n) (z n)) atTop (𝓝 v)

def Touch (a : ℝ) (x : Plane) (f : V) (g : Plane) (d : ℝ) :=
  ∃ u : ℕ → V, (∀ n, Sm (u n)) ∧ (∃ U ∈ 𝓝 x, Loc U u f) ∧
    Near x (fun n => gg (u n)) g ∧ Near x (fun n => L a (u n)) d

variable {a b d l : ℝ} {x : Plane} {f u : V} {g h : Plane}

lemma touchS (a : ℝ) (x : Plane) (hf : Sm f) : Touch a x f (gg f x) (L a f x) :=
  ⟨fun _ => f, fun _ => hf, ⟨univ, univ_mem, fun _ _ _ _ _ hz => hf.continuous.continuousAt.tendsto.comp hz⟩,
    fun _ _ _ hz => (cgg hf).continuousAt.tendsto.comp hz,
    fun _ _ _ hz => (cL hf a).continuousAt.tendsto.comp hz⟩

lemma gadd (hf : Sm f) (hu : Sm u) :
    gg (fun z => f z + u z) = fun z => gg f z + gg u z := by
  funext z; simp only [gg, dx, dy, dAdd hf hu]; rfl

lemma gsc (c : ℝ) (hf : Sm f) : gg (fun z => c*f z) = fun z => c • gg f z := by
  funext z; simp only [gg, dx, dy, dSc c hf]; rfl

lemma Touch.add (p : Touch a x f g d) (q : Touch a x u h l) :
    Touch a x (fun z => f z + u z) (g+h) (d+l) := by
  obtain ⟨v, hv, ⟨U, hU, tv⟩, gv, lv⟩ := p
  obtain ⟨w, hw, ⟨W, hW, tw⟩, gw, lw⟩ := q
  refine ⟨fun n z => v n z + w n z, fun n => (hv n).add (hw n), ⟨U ∩ W, inter_mem hU hW, ?_⟩, ?_, ?_⟩
  · exact fun y hy k hk z hz => (tv y hy.1 k hk z hz).add (tw y hy.2 k hk z hz)
  · intro k hk z hz
    simpa only [gadd (hv _) (hw _)] using (gv k hk z hz).add (gw k hk z hz)
  · intro k hk z hz
    simpa only [lAdd (hv _) (hw _)] using (lv k hk z hz).add (lw k hk z hz)

lemma Touch.sc (c : ℝ) (p : Touch a x f g d) :
    Touch a x (fun z => c*f z) (c • g) (c*d) := by
  obtain ⟨v, hv, ⟨U, hU, tv⟩, gv, lv⟩ := p
  refine ⟨fun n z => c*v n z, fun n => contDiff_const.mul (hv n), ⟨U, hU, ?_⟩, ?_, ?_⟩
  · exact fun y hy k hk z hz => tendsto_const_nhds.mul (tv y hy k hk z hz)
  · intro k hk z hz
    simpa only [gsc c (hv _)] using (gv k hk z hz).const_smul c
  · intro k hk z hz
    simpa only [lSc c (hv _)] using (lv k hk z hz).const_mul c

lemma Touch.sub (p : Touch a x f g d) (q : Touch a x u h l) :
    Touch a x (fun z => f z - u z) (g-h) (d-l) := by
  simpa [sub_eq_add_neg] using p.add (q.sc (-1))

lemma gmul (hf : Sm f) (hu : Sm u) :
    gg (fun z => f z * u z) = fun z => u z • gg f z + f z • gg u z := by
  ext z <;> simp [gg, dx, dy, dMul hf hu] <;> ring

lemma lMul (hf : Sm f) (hu : Sm u) (a : ℝ) :
    L a (fun z => f z * u z) = fun z => u z * L a f z + f z * L a u z + 2*H a (gg f z) (gg u z) := by
  ext z
  simp only [L, H, gg, dx, dy, dMul hf hu, dAdd ((sdp hf _).mul hu) (hf.mul (sdp hu _)),
    dMul (sdp hf _) hu, dMul hf (sdp hu _)]
  ring

lemma Touch.mul (p : Touch a x f g d) (q : Touch a x u h l) :
    Touch a x (fun z => f z * u z) (u x • g + f x • h) (u x*d+f x*l+2*H a g h) := by
  obtain ⟨v, hv, ⟨U, hU, tv⟩, gv, lv⟩ := p
  obtain ⟨w, hw, ⟨W, hW, tw⟩, gw, lw⟩ := q
  refine ⟨fun n z => v n z * w n z, fun n => (hv n).mul (hw n), ⟨U ∩ W, inter_mem hU hW, ?_⟩, ?_, ?_⟩
  · exact fun y hy k hk z hz => (tv y hy.1 k hk z hz).mul (tw y hy.2 k hk z hz)
  · intro k hk z hz
    simpa only [gmul (hv _) (hw _)] using ((tw x (mem_of_mem_nhds hW) k hk z hz).smul
      (gv k hk z hz)).add ((tv x (mem_of_mem_nhds hU) k hk z hz).smul (gw k hk z hz))
  · intro k hk z hz
    simp only [lMul (hv _) (hw _)]
    refine (((tw x (mem_of_mem_nhds hW) k hk z hz).mul (lv k hk z hz)).add
      ((tv x (mem_of_mem_nhds hU) k hk z hz).mul (lw k hk z hz))).add (tendsto_const_nhds.mul ?_)
    have cg' : Continuous (fun p : Plane × Plane => H a p.1 p.2) := by unfold H; fun_prop
    exact cg'.continuousAt.tendsto.comp ((gv k hk z hz).prodMk_nhds (gw k hk z hz))
end

section
variable {a b d l : ℝ} {x : Plane} {f u : V} {g h : Plane}

lemma Touch.strict (p : Touch a x f g d)
    (hp : ∀ᶠ z in 𝓝 x, f x ≤ f z → z = x) : g = 0 ∧ d ≤ 0 := by
  obtain ⟨v, hv, ⟨U, hU, tv⟩, gv, lv⟩ := p
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hp)
  let D := Metric.closedBall x (r/2)
  have hb : D ⊆ U ∩ {z | f x ≤ f z → z = x} :=
    (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hr'
  have hx : x ∈ D := Metric.mem_closedBall_self (by positivity)
  have hc : IsCompact D := isCompact_closedBall ..
  choose z hz hm using fun n => hc.exists_isMaxOn ⟨x, hx⟩ (hv n).continuous.continuousOn
  obtain ⟨y, hy, k, hk, ht⟩ := hc.tendsto_subseq hz
  have h1 := hk.tendsto_atTop
  have he : f x ≤ f y := le_of_tendsto_of_tendsto
    (tv x (hb hx).1 k h1 (fun _ => x) tendsto_const_nhds)
    (tv y (hb hy).1 k h1 (z ∘ k) ht) (Eventually.of_forall (fun n => hm (k n) hx))
  have eq : y = x := (hb hy).2 he
  subst y
  have h2 : ∀ᶠ n in atTop, IsLocalMax (v (k n)) (z (k n)) := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds x (by positivity : 0 < r/2))] with n hn
    exact (hm (k n)).isLocalMax (Metric.closedBall_mem_nhds_of_mem hn)
  refine ⟨tendsto_nhds_unique (gv k h1 _ ht) (tendsto_const_nhds.congr' ?_),
    le_of_tendsto (lv k h1 _ ht) (h2.mono fun n hn => mxL (hv _) hn a)⟩
  filter_upwards [h2] with n hn
  simp [gg, dx, dy, dp, hn.fderiv_eq_zero]; rfl

lemma Touch.max (p : Touch a x f g d) (hp : IsLocalMax f x) : g = 0 ∧ d ≤ 0 := by
  let v : V := fun z => (z.1-x.1)^2+(z.2-x.2)^2
  have s : Sm v := by unfold Sm v; fun_prop
  have v0 : v x = 0 := by simp [v]
  have m : IsLocalMin v x := by
    apply Filter.Eventually.of_forall
    intro z
    change v x ≤ v z
    rw [v0]
    unfold v; positivity
  have g0 : gg v x = 0 := by rw [gg, dx, dy, dp, dp, m.fderiv_eq_zero]; rfl
  have q := p.sub ((touchS a x s).mul (touchS a x s))
  have hq := q.strict (by
    filter_upwards [hp] with z hz
    intro h
    change f z ≤ f x at hz
    rw [v0] at h
    have h1 : v z = 0 := by nlinarith [sq_nonneg (v z)]
    unfold v at h1
    ext <;> nlinarith [sq_nonneg (z.1-x.1), sq_nonneg (z.2-x.2)])
  simpa [v0, g0, H] using hq

lemma max0 {f : V} {a : ℝ} (hc : Continuous f)
    (hd : ∀ z ∈ Q, ∃ g d, Touch a z f g d ∧ 0 < d)
    (hb : ∀ z ∈ K \ Q, f z ≤ 0) (p : Plane) (hp : p ∈ K) : f p ≤ 0 := by
  obtain ⟨z, hz, h⟩ := kcp.exists_isMaxOn ⟨p, hp⟩ hc.continuousOn
  apply (h hp).trans
  by_cases hq : z ∈ Q
  · obtain ⟨g, d, t, h'⟩ := hd z hq
    exact (h'.not_ge (t.max (h.isLocalMax (qnh hq))).2).elim
  exact hb z ⟨hz, hq⟩

lemma maxP {f : V} {a : ℝ} (ha : 0 < a) (hc : Continuous f)
    (hd : ∀ z ∈ Q, ∃ g d, Touch a z f g d ∧ 0 ≤ d)
    (hb : ∀ z ∈ K \ Q, f z ≤ 0) (p : Plane) (hp : p ∈ K) : f p ≤ 0 := by
  have H (r : ℝ) (hr : 0 < r) : f p - r*wall ax p ≤ 0 := by
    apply max0 (a := a) (hc.sub (continuous_const.mul (wallS ax).continuous)) _ _ p hp
    · intro z hz
      obtain ⟨g, d, t, hd⟩ := hd z hz
      refine ⟨_, _, t.sub ((touchS a z (wallS ax)).sc r), ?_⟩
      rw [wallL]
      have hh := positiveH ha (e := ax) (.inl rfl)
      nlinarith
    exact fun z hz => sub_nonpos.mpr ((hb z hz).trans
      (mul_nonneg hr.le (wallB (.inl rfl) hz.1).1))
  have r := le_of_tendsto (tendsto_const_nhds.sub (et.mul tendsto_const_nhds))
    (Eventually.of_forall fun n => H _ (ep n))
  simpa using r
end

/-! ## Traces, uniqueness and linearity -/

section
lemma cev : Continuous (fun p : R × Plane => ev p.1 p.2) :=
  continuous_eval.comp (continuous_fst.prodMk (ckc.comp continuous_snd))

lemma cjv : Continuous (fun p : J × Plane => jv p.1 p.2) :=
  cev.comp ((continuous_fst.fst).prodMk continuous_snd)

lemma cjg : Continuous (fun p : J × Plane => jg p.1 p.2) :=
  (cev.comp ((continuous_fst.snd.fst).prodMk continuous_snd)).prodMk
    (cev.comp ((continuous_fst.snd.snd).prodMk continuous_snd))

variable {a b : ℝ} {f : J} {g : R}

lemma Series.vt (s : Series a b f g) {x : Plane} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 x)) (h : ∀ᶠ n in atTop, z n ∈ K) :
    Tendsto (fun n => s.u (k n) (z n)) atTop (𝓝 (jv f x)) := by
  apply (cjv.continuousAt.tendsto.comp ((s.lim.comp hk).prodMk_nhds hz)).congr'
  exact h.mono fun _ hn => jetv (hf := s.sm _) hn

lemma Series.gt (s : Series a b f g) {x : Plane} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 x)) (h : ∀ᶠ n in atTop, z n ∈ K) :
    Tendsto (fun n => gg (s.u (k n)) (z n)) atTop (𝓝 (jg f x)) := by
  apply (cjg.continuousAt.tendsto.comp ((s.lim.comp hk).prodMk_nhds hz)).congr'
  exact h.mono fun _ hn => jetg (hf := s.sm _) hn

lemma Series.v (s : Series a b f g) {x : Plane} (hx : x ∈ K) :
    Tendsto (fun n => s.u n x) atTop (𝓝 (jv f x)) :=
  s.vt tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => hx)

lemma Sol.bd (h : Sol a b f g) {x : Plane} (hx : x ∈ K \ Q) : jv f x = b := by
  obtain ⟨s⟩ := h
  exact tendsto_nhds_unique (s.v hx.1) (tendsto_const_nhds.congr fun n => (s.bd n x hx).symm)

lemma Sol.touch (h : Sol a b f g) {x : Plane} (hx : x ∈ Q) :
    Touch a x (jv f) (jg f x) (-ev g x) := by
  obtain ⟨s⟩ := h
  exact ⟨s.u, s.sm, ⟨Q, qo.mem_nhds hx, fun y hy _ hk _ hz => s.vt hk hz (hz.eventually (qnh hy))⟩,
    fun _ hk _ hz => s.gt hk hz (hz.eventually (qnh hx)), s.lap x hx⟩

lemma extQ {f g : R} (h : ∀ z ∈ Q, ev f z = ev g z) : f = g := by
  apply ext
  rw [← qcl]
  exact (show EqOn (ev f) (ev g) Q from h).closure (evc f) (evc g)

lemma solUnique {u : J} (ha : 0 < a) (p : Sol a b f g) (q : Sol a b u g) : f = u := by
  have h {r s : J} (r' : Sol a b r g) (s' : Sol a b s g) (z : Plane) (hz : z ∈ K) :
      jv r z ≤ jv s z := sub_nonpos.mp <| maxP ha ((cv r).sub (cv s))
    (fun x hx => ⟨_, _, (r'.touch hx).sub (s'.touch hx), by simp⟩)
    (fun x hx => by rw [Pi.sub_apply, r'.bd hx, s'.bd hx]; simp) z hz
  have a1 : f.1 = u.1 := ext (fun z hz => le_antisymm (h p q z hz) (h q p z hz))
  have a2 (z : Plane) (hz : z ∈ Q) : jg f z = jg u z := by
    have hh : IsLocalMax (fun y => jv f y - jv u y) z := by
      simp [jv, a1, IsLocalMax, IsMaxFilter]
    exact sub_eq_zero.mp (((p.touch hz).sub (q.touch hz)).max hh).1
  exact Prod.ext a1 (Prod.ext (extQ (fun z hz => congrArg Prod.fst (a2 z hz)))
    (extQ (fun z hz => congrArg Prod.snd (a2 z hz))))
end

section
variable {a b c : ℝ} {f h : J} {g k : R}

lemma jetadd {u v : V} (hu : Sm u) (hv : Sm v) :
    jet (fun z => u z + v z) (hu.add hv) = jet u hu + jet v hv := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply ContinuousMap.ext; intro z
    change dx (fun x => u x+v x) z = dx u z + dx v z
    exact congrFun (dAdd hu hv ax) z
  · apply ContinuousMap.ext; intro z
    exact congrFun (dAdd hu hv ay) z

lemma jetsc {u : V} (b : ℝ) (hu : Sm u) :
    jet (fun z => b*u z) (contDiff_const.mul hu) = b • jet u hu := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact ContinuousMap.ext (fun z => congrFun (dSc b hu ax) z)
  · exact ContinuousMap.ext (fun z => congrFun (dSc b hu ay) z)

lemma Sol.add (p : Sol a b f g) (q : Sol a c h k) : Sol a (b+c) (f+h) (g+k) := by
  obtain ⟨s⟩ := p
  obtain ⟨t⟩ := q
  refine ⟨⟨fun n z => s.u n z + t.u n z, fun n => (s.sm n).add (t.sm n),
    fun n z hz => congrArg₂ (· + ·) (s.bd n z hz) (t.bd n z hz), ?_, ?_, ?_⟩⟩
  · exact (s.lim.add t.lim).congr fun n => (jetadd (s.sm n) (t.sm n)).symm
  · obtain ⟨M, hM⟩ := s.bnd
    obtain ⟨N, hN⟩ := t.bnd
    refine ⟨M+N, fun n z hz => ?_⟩
    rw [lAdd (s.sm n) (t.sm n)]
    exact (abs_add_le ..).trans (add_le_add (hM n z hz) (hN n z hz))
  intro x hx r hr z hz
  change Tendsto _ _ (𝓝 (-(ev g x + ev k x)))
  simp only [lAdd (s.sm _) (t.sm _), neg_add]
  exact (s.lap x hx r hr z hz).add (t.lap x hx r hr z hz)

lemma Sol.sc (c : ℝ) (p : Sol a b f g) : Sol a (c*b) (c • f) (c • g) := by
  obtain ⟨s⟩ := p
  refine ⟨⟨fun n z => c*s.u n z, fun n => contDiff_const.mul (s.sm n),
    fun n z hz => congrArg (c * ·) (s.bd n z hz), ?_, ?_, ?_⟩⟩
  · exact (s.lim.const_smul c).congr fun n => (jetsc c (s.sm n)).symm
  · obtain ⟨M, hM⟩ := s.bnd
    refine ⟨|c| * M, fun n z hz => ?_⟩
    simp only [lSc c (s.sm _), abs_mul]
    exact mul_le_mul_of_nonneg_left (hM n z hz) (abs_nonneg _)
  intro x hx r hr z hz
  change Tendsto _ _ (𝓝 (-(c * ev g x)))
  simp only [lSc c (s.sm _), ← mul_neg]
  exact (s.lap x hx r hr z hz).const_mul c

lemma Sol.const (a b : ℝ) : Sol a b (jo b) 0 := by
  refine ⟨⟨fun _ _ => b, fun _ => contDiff_const, fun _ _ _ => rfl, ?_, ⟨0, ?_⟩, ?_⟩⟩
  · have he : jet (fun _ => b) contDiff_const = jo b := by
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> apply ContinuousMap.ext <;> intro z
      · exact congrFun (dC b ax) z
      · exact congrFun (dC b ay) z
    simp only [he]; exact tendsto_const_nhds
  · simp [lC]
  · intro x hx r hr z hz
    simp [lC, ev]
end

/-! ## The compact Dirichlet inverse -/

section
variable {a C D : ℝ}

def rad (a : ℝ) := max 1 (max a a⁻¹)

lemma rn (ha : 0 < a) : Scale a (rad a) :=
  ⟨ha, (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..), le_max_left ..⟩

lemma existP (ha : 0 < a) (g : R) : ∃ f, Sol a 0 f g :=
  let ⟨f, _, h⟩ := solve0 (rn ha) (by positivity) (le_refl (‖g‖+1)); ⟨f, h⟩

def pLin (ha : 0 < a) : R →ₗ[ℝ] J where
  toFun g := (existP ha g).choose
  map_add' g k := solUnique ha (existP ha _).choose_spec (by
    simpa only [add_zero] using (existP ha g).choose_spec.add (existP ha k).choose_spec)
  map_smul' b g := solUnique ha (existP ha _).choose_spec (by
    simpa using (existP ha g).choose_spec.sc b)

lemma pin {g : R} (ha : Scale a C) (hD : 0 < D) (hg : ‖g‖+1 ≤ D) :
    pLin ha.1 g ∈ ballJ (container C D) := by
  obtain ⟨f, hf, h⟩ := solve0 ha hD hg
  have he : pLin ha.1 g = f := solUnique ha.1 (existP ha.1 g).choose_spec h
  rwa [he]

lemma plc (ha : 0 < a) : IsCompactOperator (pLin ha) := by
  have hc : 0 < rad a := ha.trans_le (rn ha).2.1
  refine ⟨_, ballJcp (C := container (rad a) 2) (by unfold container; positivity), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:R) zero_lt_one] with g hg
  rw [Metric.mem_closedBall, dist_zero_right] at hg
  exact pin (rn ha) (by norm_num) (by linarith)

abbrev Op := R →L[ℝ] J

def P (a : ℝ) : Op := if ha : 0 < a then ⟨pLin ha, (plc ha).continuous⟩ else 0

lemma ps (ha : 0 < a) (g : R) : Sol a 0 (P a g) g := by
  rw [P, dif_pos ha]; exact (existP ha _).choose_spec

lemma pc (ha : 0 < a) : IsCompactOperator (P a) := by rw [P, dif_pos ha]; exact plc ha

lemma pk {g : R} (ha : Scale a C) (hD : 0 < D) (hg : ‖g‖+1 ≤ D) :
    P a g ∈ ballJ (container C D) := by rw [P, dif_pos ha.1]; exact pin ha hD hg

lemma pn {g : R} (ha : 0 < a) (hg : ∀ z ∈ Q, 0 ≤ ev g z) (z : Plane) (hz : z ∈ K) :
    0 ≤ jv (P a g) z := by
  have h := ps ha g
  have h1 := maxP ha (f := fun x => -1 * jv (P a g) x) (continuous_const.mul (cv _))
    (fun x hx => ⟨_, _, (h.touch hx).sc (-1), by linarith [hg x hx]⟩)
    (fun x hx => by rw [h.bd hx]; simp) z hz
  linarith
end

/-! ## Slopes at the sides of the square -/

section
variable {a b : ℝ} {f : J} {g : R}

lemma jmvt (h : Sol a b f g) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ t ∈ Icc (0:ℝ) 1, pr (y-x) (jg f (x+t • (y-x))) = jv f y - jv f x := by
  obtain ⟨s⟩ := h
  let z := fun t : ℝ => x+t • (y-x)
  have hc : Continuous z := by unfold z; fun_prop
  have hz (t) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ K := by
    rw [show z t = (1-t) • x+t • y by unfold z; rw [smul_sub, sub_smul, one_smul]; abel]
    exact kc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
  choose r hr hd using fun n => exists_hasDerivAt_eq_slope (fun t => s.u n (z t))
    (fun t => dp (y-x) (s.u n) (z t)) zero_lt_one
    ((s.sm n).continuous.comp hc).continuousOn (fun t _ => lineD (s.sm n) x (y-x) t)
  obtain ⟨t, ht, k, hk, ht'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq
    (x := r) (fun n => Ioo_subset_Icc_self (hr n))
  have hg := s.gt hk.tendsto_atTop (hc.continuousAt.tendsto.comp ht')
    (Eventually.of_forall fun n => hz _ (Ioo_subset_Icc_self (hr (k n))))
  have hpr : Continuous (pr (y-x)) := by unfold pr; fun_prop
  refine ⟨t, ht, tendsto_nhds_unique (hpr.continuousAt.tendsto.comp hg)
    ((((s.v hy).sub (s.v hx)).comp hk.tendsto_atTop).congr ?_)⟩
  intro n
  have H := hd (k n)
  rw [dp_eq] at H
  simp [z] at H
  exact H.symm

lemma jslope (h : Sol a b f g) {x : Plane} (hx : x ∈ K) (e : Plane)
    {l : Filter ℝ} (ht : Tendsto id l (𝓝 (0:ℝ)))
    (ht' : ∀ᶠ t in l, t ≠ 0 ∧ x+t • e ∈ K) :
    Tendsto (fun t : ℝ => (jv f (x+t • e)-jv f x)/t) l (𝓝 (pr e (jg f x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : Continuous (fun z => pr e (jg f z)) :=
    (show Continuous (pr e) by unfold pr; fun_prop).comp (cg f)
  obtain ⟨δ, hδ, hm⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  have h1 : Tendsto (fun t : ℝ => t • e) l (𝓝 0) := by
    simpa using ht.smul (tendsto_const_nhds (x := e))
  filter_upwards [ht', h1.eventually (Metric.ball_mem_nhds _ hδ)] with t h' ht
  obtain ⟨r, hr, he⟩ := jmvt h hx h'.2
  rw [add_sub_cancel_left] at he
  rw [← he, show pr (t • e) (jg f (x+r • t • e)) / t = pr e (jg f (x+r • t • e)) by
    simp only [pr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [h'.1]]
  apply hm
  rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (by simpa [Metric.mem_ball] using ht)

lemma jline (h : Sol a b f g) {x : Plane} (hx : x ∈ Q) (e : Plane) :
    HasDerivAt (fun t : ℝ => jv f (x+t • e)) (pr e (jg f x)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have c : Continuous (fun t : ℝ => x+t • e) := by fun_prop
  have he := c.continuousAt.eventually (qnh (by simpa using hx : x+(0:ℝ) • e ∈ Q))
  apply (jslope h (qk hx) e (l := 𝓝[≠] (0:ℝ)) nhdsWithin_le_nhds
    ((show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds he))).congr
  intro t
  simp [slope_def_field]
end

/-! ## Area and side integrals -/

section
abbrev o := Ioo (-(1:ℝ)/2) (1/2)

abbrev μ : Measure Plane := volume.restrict Q

abbrev μ₁ : Measure ℝ := volume.restrict o

def avg (f : V) := ∫ z, f z ∂μ

def edge (f : ℝ → ℝ) := ∫ t, f t ∂μ₁

lemma mv : volume Q = 1 := by
  rw [Measure.volume_eq_prod]
  norm_num [Q, unitSquare, Measure.prod_prod, Real.volume_Ioo]

instance : IsFiniteMeasure μ := ⟨by rw [μ, Measure.restrict_apply_univ, mv]; simp⟩

lemma aconst (r : ℝ) : avg (fun _ => r) = r := by
  rw [avg, μ, setIntegral_const, measureReal_def, mv]; simp

variable {f g : V}

lemma ai (h : ContinuousOn f K) : Integrable f μ :=
  (h.integrableOn_compact kcp).mono_set qk

lemma ac (h : Continuous f) : Integrable f μ := ai h.continuousOn

lemma ei {f : ℝ → ℝ} (h : ContinuousOn f I) : Integrable f μ₁ :=
  (h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma aequal (h : ∀ z ∈ Q, f z = g z) : avg f = avg g := setIntegral_congr_fun qo.measurableSet h

lemma aadd (hf : Integrable f μ) (hg : Integrable g μ) :
    avg (fun z => f z + g z) = avg f + avg g := integral_add hf hg

lemma asub (hf : Integrable f μ) (hg : Integrable g μ) :
    avg (fun z => f z - g z) = avg f - avg g := integral_sub hf hg

lemma asc (c : ℝ) (f : V) : avg (fun z => c*f z) = c*avg f := integral_const_mul c f

lemma ann (h : ∀ z ∈ Q, 0 ≤ f z) : 0 ≤ avg f := setIntegral_nonneg qo.measurableSet h

lemma amono (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ z ∈ Q, f z ≤ g z) : avg f ≤ avg g := setIntegral_mono_on hf hg qo.measurableSet h

lemma azero (hf : Continuous f) (h : ∀ z ∈ Q, 0 ≤ f z) (hz : avg f = 0) :
    ∀ z ∈ Q, f z = 0 := by
  have h1 : f =ᵐ[μ] 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem qo.measurableSet).mono (fun z h' => h z h')) (ac hf)).mp hz
  exact fun _ h' => Measure.eqOn_open_of_ae_eq h1 qo hf.continuousOn continuousOn_const h'

lemma cH (a : ℝ) {u v : Plane → Plane} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => H a (u z) (v z)) :=
  ((continuous_const.mul hu.fst).mul hv.fst).add ((continuous_const.mul hu.snd).mul hv.snd)
end

section
def fx (f : V) := edge (fun t => f (1/2, t)-f (-1/2, t))

def fy (f : V) := edge (fun t => f (t, 1/2)-f (t, -1/2))

abbrev Dx (f : V) (p : Plane) (d : ℝ) := HasDerivAt (fun t => f (t, p.2)) d p.1

abbrev Dy (f : V) (p : Plane) (d : ℝ) := HasDerivAt (fun t => f (p.1, t)) d p.2

lemma ldx {f : V} {p : Plane} {d : ℝ} (h : HasDerivAt (fun t : ℝ => f (p+t • ax)) d 0) : Dx f p d := by
  have hh := h.comp_of_eq p.1 ((hasDerivAt_id' p.1).sub_const p.1) (sub_self _).symm
  obtain ⟨a, b⟩ := p
  simpa [Dx, Dy, Function.comp_def, ax, Prod.mk_add_mk, add_sub_cancel] using hh

lemma ldy {f : V} {p : Plane} {d : ℝ} (h : HasDerivAt (fun t : ℝ => f (p+t • ay)) d 0) : Dy f p d := by
  have hh := h.comp_of_eq p.2 ((hasDerivAt_id' p.2).sub_const p.2) (sub_self _).symm
  obtain ⟨a, b⟩ := p
  simpa [Dx, Dy, Function.comp_def, ay, Prod.mk_add_mk, add_sub_cancel] using hh

lemma sdx {f : V} (h : Sm f) (p : Plane) : Dx f p (dx f p) :=
  ldx (by simpa [dx] using lineD h p ax 0)

lemma sdy {f : V} (h : Sm f) (p : Plane) : Dy f p (dy f p) :=
  ldy (by simpa [dy] using lineD h p ay 0)

lemma efund {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (h : ∀ t ∈ o, HasDerivAt f (g t) t) : edge g = f (1/2) - f (-1/2) := by
  have le : -(1:ℝ)/2 ≤ 1/2 := by norm_num
  rw [edge, μ₁, o, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le hf h
    ((intervalIntegrable_iff_integrableOn_Icc_of_le le).mpr (hg.integrableOn_compact isCompact_Icc))

lemma prodμ : μ = μ₁.prod μ₁ := by
  rw [μ, μ₁, Measure.volume_eq_prod, Measure.prod_restrict]; rfl

variable {f g : V}

lemma ix (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ p ∈ Q, Dx f p (g p)) : avg g = fx f := by
  have hh := ai hg
  rw [prodμ] at hh
  rw [avg, prodμ, integral_prod_symm g hh, fx, edge]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact efund (hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hy => ⟨hy, Ioo_subset_Icc_self ht⟩)) (hg.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hy => ⟨hy, Ioo_subset_Icc_self ht⟩)) (fun y hy => h (y, t) ⟨hy, ht⟩)

lemma iy (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ p ∈ Q, Dy f p (g p)) : avg g = fy f := by
  have hh := ai hg
  rw [prodμ] at hh
  rw [avg, prodμ, integral_prod g hh, fy, edge]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact efund (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hy => ⟨Ioo_subset_Icc_self ht, hy⟩)) (hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hy => ⟨Ioo_subset_Icc_self ht, hy⟩)) (fun y hy => h (t, y) ⟨ht, hy⟩)
end

/-! ## First derivatives in the interior with continuous traces -/

section
structure Gr (f : V) (G : Plane → Plane) : Prop where
  c : Continuous f
  cg : Continuous G
  x : ∀ p ∈ Q, Dx f p (G p).1
  y : ∀ p ∈ Q, Dy f p (G p).2

variable {a b : ℝ} {f : J} {g : R} {u v : V} {G W : Plane → Plane}

lemma Sol.gr (h : Sol a b f g) : Gr (jv f) (jg f) := by
  refine ⟨cv _, cg _, fun p hp => ldx ?_, fun p hp => ldy ?_⟩
  · simpa [pr, ax] using jline h hp ax
  · simpa [pr, ay] using jline h hp ay

lemma smgr (hu : Sm u) : Gr u (gg u) :=
  ⟨hu.continuous, cgg hu, fun p _ => sdx hu p, fun p _ => sdy hu p⟩

lemma grC (b : ℝ) : Gr (fun _ => b) (fun _ => 0) :=
  ⟨continuous_const, continuous_const, fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _⟩

lemma Gr.add (h : Gr u G) (k : Gr v W) : Gr (fun z => u z+v z) (fun z => G z+W z) :=
  ⟨h.c.add k.c, h.cg.add k.cg, fun p hp => (h.x p hp).add (k.x p hp),
    fun p hp => (h.y p hp).add (k.y p hp)⟩

lemma Gr.sub (h : Gr u G) (k : Gr v W) : Gr (fun z => u z-v z) (fun z => G z-W z) :=
  ⟨h.c.sub k.c, h.cg.sub k.cg, fun p hp => (h.x p hp).sub (k.x p hp),
    fun p hp => (h.y p hp).sub (k.y p hp)⟩

lemma Gr.sc (c : ℝ) (h : Gr u G) : Gr (fun z => c*u z) (fun z => c • G z) :=
  ⟨continuous_const.mul h.c, (continuous_const (y := c)).smul h.cg, fun p hp => (h.x p hp).const_mul c,
    fun p hp => (h.y p hp).const_mul c⟩

lemma Gr.mul (h : Gr u G) (k : Gr v W) :
    Gr (fun z => u z*v z) (fun z => v z • G z + u z • W z) := by
  refine ⟨h.c.mul k.c, (k.c.smul h.cg).add (h.c.smul k.cg), ?_, ?_⟩
  · intro p hp
    convert (h.x p hp).fun_mul (k.x p hp) using 1
    all_goals first | rfl | (simp; ring)
  · intro p hp
    convert (h.y p hp).fun_mul (k.y p hp) using 1
    all_goals first | rfl | (simp; ring)

lemma Gr.inv (h : Gr u G) (hn : ∀ z, u z ≠ 0) :
    Gr (fun z => (u z)⁻¹) (fun z => (-(u z)⁻¹^2) • G z) := by
  refine ⟨h.c.inv₀ hn, ((h.c.inv₀ hn).pow 2).neg.smul h.cg, ?_, ?_⟩
  · intro p hp
    convert (h.x p hp).inv (hn p) using 1
    all_goals first | rfl | (simp; ring)
  · intro p hp
    convert (h.y p hp).inv (hn p) using 1
    all_goals first | rfl | (simp; ring)

lemma Gr.comp {F F' : ℝ → ℝ} (h : Gr u G)
    (h1 : ∀ z, HasDerivAt F (F' (u z)) (u z)) (h2 : Continuous (fun z => F' (u z))) :
    Gr (fun z => F (u z)) (fun z => F' (u z) • G z) :=
  ⟨continuous_iff_continuousAt.mpr (fun z => (h1 z).continuousAt.comp h.c.continuousAt),
    h2.smul h.cg, fun p hp => (h1 p).comp p.1 (h.x p hp), fun p hp => (h1 p).comp p.2 (h.y p hp)⟩
end

/-! ## Bounded convergence in the area and boundary integrals -/

section
structure Run (S : Set Plane) (u : ℕ → V) (v : V) : Prop where
  c : ∀ n, ContinuousOn (u n) K
  b : ∃ C : ℝ, ∀ n z, z ∈ K → |u n z| ≤ C
  t : ∀ z ∈ S, Tendsto (fun n => u n z) atTop (𝓝 (v z))

variable {S : Set Plane} {u w : ℕ → V} {v y : V}

lemma Run.q (h : Run K u v) : Run Q u v := ⟨h.c, h.b, fun z hz => h.t z (qk hz)⟩

lemma Run.avg (h : Run Q u v) : Tendsto (fun n => MR.avg (u n)) atTop (𝓝 (MR.avg v)) := by
  obtain ⟨C, hC⟩ := h.b
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (ai (h.c n)).aestronglyMeasurable) (integrable_const _)
    (fun n => (ae_restrict_mem qo.measurableSet).mono fun z hz => hC n z (qk hz))
    ((ae_restrict_mem qo.measurableSet).mono h.t)

lemma Run.edge {p q : ℝ → Plane} (h : Run K u v) (cp : Continuous p) (cq : Continuous q)
    (hp : MapsTo p I K) (hq : MapsTo q I K) :
    Tendsto (fun n => MR.edge (fun t => u n (p t) - u n (q t))) atTop
      (𝓝 (MR.edge (fun t => v (p t) - v (q t)))) := by
  obtain ⟨C, hC⟩ := h.b
  apply tendsto_integral_of_dominated_convergence (fun _ => C+C)
  · exact fun n => (ei (((h.c n).comp cp.continuousOn hp).sub ((h.c n).comp cq.continuousOn hq))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := Ioo_subset_Icc_self ht
    exact (abs_sub ..).trans (add_le_add (hC n _ (hp h1)) (hC n _ (hq h1)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 := Ioo_subset_Icc_self ht
  exact (h.t _ (hp h1)).sub (h.t _ (hq h1))

lemma ib : (1:ℝ)/2 ∈ I := by norm_num [I]

lemma ia : -(1:ℝ)/2 ∈ I := by norm_num [I]

lemma Run.fx (h : Run K u v) : Tendsto (fun n => MR.fx (u n)) atTop (𝓝 (MR.fx v)) :=
  h.edge (continuous_const.prodMk continuous_id) (continuous_const.prodMk continuous_id)
    (fun _ ht => ⟨ib, ht⟩) (fun _ ht => ⟨ia, ht⟩)

lemma Run.fy (h : Run K u v) : Tendsto (fun n => MR.fy (u n)) atTop (𝓝 (MR.fy v)) :=
  h.edge (continuous_id.prodMk continuous_const) (continuous_id.prodMk continuous_const)
    (fun _ ht => ⟨ht, ib⟩) (fun _ ht => ⟨ht, ia⟩)

lemma fixed (S : Set Plane) (h : Continuous v) : Run S (fun _ => v) v := by
  obtain ⟨C, hC⟩ := kcp.exists_bound_of_continuousOn h.continuousOn
  exact ⟨fun _ => h.continuousOn, ⟨C, fun _ => hC⟩, fun _ _ => tendsto_const_nhds⟩

lemma runC (S : Set Plane) (c : ℝ) : Run S (fun _ _ => c) (fun _ => c) := fixed S continuous_const

lemma Run.add (h : Run S u v) (g : Run S w y) : Run S (fun n z => u n z + w n z) (fun z => v z+y z) := by
  obtain ⟨C, hC⟩ := h.b
  obtain ⟨D, hD⟩ := g.b
  exact ⟨fun n => (h.c n).add (g.c n), ⟨C+D, fun n z hz =>
    (abs_add_le ..).trans (add_le_add (hC n z hz) (hD n z hz))⟩,
    fun z hz => (h.t z hz).add (g.t z hz)⟩

lemma Run.sub (h : Run S u v) (g : Run S w y) : Run S (fun n z => u n z - w n z) (fun z => v z-y z) := by
  obtain ⟨C, hC⟩ := h.b
  obtain ⟨D, hD⟩ := g.b
  exact ⟨fun n => (h.c n).sub (g.c n), ⟨C+D, fun n z hz =>
    (abs_sub ..).trans (add_le_add (hC n z hz) (hD n z hz))⟩,
    fun z hz => (h.t z hz).sub (g.t z hz)⟩

lemma Run.mul (h : Run S u v) (g : Run S w y) : Run S (fun n z => u n z * w n z) (fun z => v z*y z) := by
  obtain ⟨C, hC⟩ := h.b
  obtain ⟨D, hD⟩ := g.b
  refine ⟨fun n => (h.c n).mul (g.c n), ⟨C*D, ?_⟩, fun z hz => (h.t z hz).mul (g.t z hz)⟩
  intro n z hz
  rw [abs_mul]
  exact mul_le_mul (hC n z hz) (hD n z hz) (abs_nonneg _) ((abs_nonneg _).trans (hC n z hz))

lemma Run.sc (b : ℝ) (h : Run S u v) : Run S (fun n z => b*u n z) (fun z => b*v z) :=
  (runC S b).mul h
end

section
lemma runR {f : ℕ → R} {g : R} (h : Tendsto f atTop (𝓝 g)) :
    Run K (fun n => ev (f n)) (ev g) := by
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  exact ⟨fun _ => (evc _).continuousOn, ⟨C, fun n z _ => (evn _ _).trans (hC (mem_range_self n))⟩,
    fun z _ => cev.continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)⟩

lemma runJ {f : ℕ → J} {g : J} (h : Tendsto f atTop (𝓝 g)) :
    Run K (fun n => jv (f n)) (jv g) ∧
    Run K (fun n z => (jg (f n) z).1) (fun z => (jg g z).1) ∧
    Run K (fun n z => (jg (f n) z).2) (fun z => (jg g z).2) :=
  ⟨runR h.fst_nhds, runR h.snd_nhds.fst_nhds, runR h.snd_nhds.snd_nhds⟩

lemma Run.eqK {u w : ℕ → V} {v : V} (h : Run K u v) (he : ∀ n z, z ∈ K → u n z = w n z) :
    Run K w v := by
  obtain ⟨C, hC⟩ := h.b
  exact ⟨fun n => (h.c n).congr (fun z hz => (he n z hz).symm), ⟨C, fun n z hz => he n z hz ▸ hC n z hz⟩,
    fun z hz => (h.t z hz).congr fun n => he n z hz⟩

variable {a b : ℝ} {f : J} {g : R}

lemma Series.rv (s : Series a b f g) : Run K s.u (jv f) :=
  (runJ s.lim).1.eqK (fun n _ hz => jetv (hf := s.sm n) hz)

lemma Series.rx (s : Series a b f g) :
    Run K (fun n => dx (s.u n)) (fun z => (jg f z).1) :=
  (runJ s.lim).2.1.eqK (fun n _ hz => congrArg Prod.fst (jetg (hf := s.sm n) hz))

lemma Series.ry (s : Series a b f g) :
    Run K (fun n => dy (s.u n)) (fun z => (jg f z).2) :=
  (runJ s.lim).2.2.eqK (fun n _ hz => congrArg Prod.snd (jetg (hf := s.sm n) hz))

lemma Series.rl (s : Series a b f g) :
    Run Q (fun n => L a (s.u n)) (fun z => -ev g z) :=
  ⟨fun n => (cL (s.sm n) a).continuousOn, s.bnd,
   fun z hz => s.lap z hz id tendsto_id (fun _ => z) tendsto_const_nhds⟩
end

/-! ## Green identities for the approximating sequences -/

section
def flux (a : ℝ) (G : Plane → Plane) (u : V) :=
  fx (fun z => a⁻¹^2*((G z).1*u z)) + fy (fun z => a^2*((G z).2*u z))

variable {u v : V} {G : Plane → Plane} {a b : ℝ} {f : J} {g : R}

lemma greens (a : ℝ) (hv : Sm v) (hu : Gr u G) :
    avg (fun z => H a (gg v z) (G z) + L a v z*u z) = flux a (gg v) u := by
  have hx := ix (continuous_const.mul ((cdp hv ax).mul hu.c)).continuousOn
    (continuous_const.mul (((cdp (sdp hv ax) ax).mul hu.c).add ((cdp hv ax).mul hu.cg.fst))).continuousOn
    (fun p hp => (((sdx (sdp hv ax) p).fun_mul (hu.x p hp)).const_mul (a⁻¹^2)))
  have hy := iy (continuous_const.mul ((cdp hv ay).mul hu.c)).continuousOn
    (continuous_const.mul (((cdp (sdp hv ay) ay).mul hu.c).add ((cdp hv ay).mul hu.cg.snd))).continuousOn
    (fun p hp => (((sdy (sdp hv ay) p).fun_mul (hu.y p hp)).const_mul (a^2)))
  rw [flux, show (fun z => a⁻¹^2*((gg v z).1*u z)) = _ from rfl]
  change _ = fx (fun z => a⁻¹^2*(dx v z*u z)) + fy (fun z => a^2*(dy v z*u z))
  erw [← hx, ← hy]
  rw [← aadd (ac <| continuous_const.mul (((cdp (sdp hv ax) ax).mul hu.c).add ((cdp hv ax).mul hu.cg.fst)))
    (ac <| continuous_const.mul (((cdp (sdp hv ay) ay).mul hu.c).add ((cdp hv ay).mul hu.cg.snd)))]
  apply aequal
  intro z _
  simp only [H, gg, L, dx, dy, Pi.mul_apply, Pi.add_apply]
  ring

lemma Sol.green (p : Sol a b f g) (h : Gr u G) :
    avg (fun z => H a (jg f z) (G z) - ev g z*u z) = flux a (jg f) u := by
  obtain ⟨s⟩ := p
  have t := (((s.rx.sc (a⁻¹^2)).mul (fixed K h.cg.fst)).add
    ((s.ry.sc (a^2)).mul (fixed K h.cg.snd)))
  have A := (t.q.add (s.rl.mul (fixed Q h.c))).avg
  have B := (((s.rx.mul (fixed K h.c)).sc (a⁻¹^2)).fx).add (((s.ry.mul (fixed K h.c)).sc (a^2)).fy)
  have hh : avg (fun z => H a (jg f z) (G z) + (-ev g z)*u z) = flux a (jg f) u :=
    tendsto_nhds_unique (A.congr (fun n => greens a (s.sm n) h)) B
  simpa [sub_eq_add_neg] using hh
end

section
abbrev Bd (f : V) (c : ℝ) := ∀ z ∈ K \ Q, f z = c

lemma xR {t : ℝ} (ht : t ∈ I) : (1/2, t) ∈ K \ Q :=
  ⟨⟨ib, ht⟩, fun h => lt_irrefl _ h.1.2⟩

lemma xL {t : ℝ} (ht : t ∈ I) : (-1/2, t) ∈ K \ Q :=
  ⟨⟨ia, ht⟩, fun h => lt_irrefl _ h.1.1⟩

lemma yR {t : ℝ} (ht : t ∈ I) : (t, 1/2) ∈ K \ Q :=
  ⟨⟨ht, ib⟩, fun h => lt_irrefl _ h.2.2⟩

lemma yL {t : ℝ} (ht : t ∈ I) : (t, -1/2) ∈ K \ Q :=
  ⟨⟨ht, ia⟩, fun h => lt_irrefl _ h.2.1⟩

lemma ezero {f : ℝ → ℝ} (h : ∀ t ∈ o, f t = 0) : edge f = 0 := by
  rw [edge, μ₁, setIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) h]
  simp

lemma fx0 {f : V} {b : ℝ} (h : Bd f b) : fx f = 0 :=
  ezero (fun _ ht => sub_eq_zero.mpr ((h _ (xR (Ioo_subset_Icc_self ht))).trans
    (h _ (xL (Ioo_subset_Icc_self ht))).symm))

lemma fy0 {f : V} {b : ℝ} (h : Bd f b) : fy f = 0 :=
  ezero (fun _ ht => sub_eq_zero.mpr ((h _ (yR (Ioo_subset_Icc_self ht))).trans
    (h _ (yL (Ioo_subset_Icc_self ht))).symm))

lemma flux0 {u : V} (a : ℝ) (G : Plane → Plane) (h : Bd u 0) : flux a G u = 0 := by
  unfold flux
  rw [fx0 (b := 0) (by intro z hz; simp only [h z hz, mul_zero]),
    fy0 (b := 0) (by intro z hz; simp only [h z hz, mul_zero]), add_zero]

variable {u : V} {G : Plane → Plane} {a b : ℝ} {f : J} {g : R}

lemma Sol.test (p : Sol a b f g) (h : Gr u G) (hb : Bd u 0) :
    avg (fun z => H a (jg f z) (G z)) = avg (fun z => ev g z*u z) := by
  erw [← sub_eq_zero, ← asub (ac <| cH _ (cg _) h.cg) (ac <| (evc _).mul h.c),
    p.green h, flux0 a _ hb]

lemma recP {k : R} (ha : 0 < a) :
    avg (fun z => ev g z * jv (P a k) z) = avg (fun z => ev k z * jv (P a g) z) := by
  rw [← (ps ha g).test (ps ha k).gr (fun z hz => (ps ha k).bd hz),
      ← (ps ha k).test (ps ha g).gr (fun z hz => (ps ha g).bd hz)]
  apply aequal; intro z _; unfold H; ring
end

/-! ## Dependence of the Dirichlet inverse on the side length -/

section
def pair (a : ℝ) (f h : J) := avg (fun z => H a (jg f z) (jg h z))

lemma pSym (a : ℝ) (f h : J) : pair a f h = pair a h f := by
  apply aequal; intro z _; unfold H; ring

lemma pSub (a : ℝ) (f h w : J) : pair a (f-h) w = pair a f w - pair a h w := by
  unfold pair
  rw [← asub (ac (cH _ (cg _) (cg _))) (ac (cH _ (cg _) (cg _)))]
  apply aequal; intro z _
  change H a (jg f z-jg h z) _ = _
  simp only [H, Prod.fst_sub, Prod.snd_sub]; ring

lemma rseq {x : ℕ → ℝ} {y : ℝ} (h : Tendsto x atTop (𝓝 y)) :
    Run K (fun n _ => x n) (fun _ => y) := by
  obtain ⟨M, hM⟩ := h.norm.bddAbove_range
  exact ⟨fun _ => continuousOn_const, ⟨M, fun n _ _ => hM (mem_range_self n)⟩, fun _ _ => h⟩

lemma pairT {a : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (ha : Tendsto a atTop (𝓝 b))
    {u w : ℕ → J} {f h : J} (hu : Tendsto u atTop (𝓝 f)) (hw : Tendsto w atTop (𝓝 h)) :
    Tendsto (fun n => pair (a n) (u n) (w n)) atTop (𝓝 (pair b f h)) :=
  ((((rseq ((ha.inv₀ hb.ne').pow 2)).mul (runJ hu).2.1).mul (runJ hw).2.1).add
    (((rseq (ha.pow 2)).mul (runJ hu).2.2).mul (runJ hw).2.2)).q.avg

lemma testP {a : ℝ} (ha : 0 < a) (g : R) {c : ℝ} {h : J} {k : R} (q : Sol c 0 h k) :
    pair a (P a g) h = avg (fun z => ev g z * jv h z) :=
  (ps ha g).test q.gr (fun _ hz => q.bd hz)

lemma pZero {a : ℝ} (ha : 0 < a) {f : J} (h : pair a f f = 0) : ∀ z ∈ Q, jg f z = 0 := by
  intro z hz
  have hh := azero (cH a (cg f) (cg f)) (fun _ _ => hb _ _) h z hz
  unfold H at hh
  rw [mul_assoc, mul_assoc (a^2), ← sq, ← sq] at hh
  have hc := (add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ a⁻¹^2*(jg f z).1^2)
    (by positivity : 0 ≤ a^2*(jg f z).2^2)).mp hh
  simpa [ha.ne', Prod.ext_iff] using hc
end

section
lemma pSubR (a : ℝ) (f h k : J) : pair a f (h-k) = pair a f h - pair a f k := by
  rw [pSym, pSub, pSym _ h, pSym _ k]

lemma pLimit {a : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (ha : Tendsto a atTop (𝓝 b))
    (hp : ∀ᶠ n in atTop, 0 < a n) {g : ℕ → R} {f h : J}
    (hu : Tendsto (fun n => P (a n) (g n)) atTop (𝓝 f))
    (hw : Tendsto (fun n => P b (g n)) atTop (𝓝 h)) : f = h := by
  have h1 : pair b f (f-h) = pair b h (f-h) := by
    apply tendsto_nhds_unique (pairT hb ha hu (hu.sub hw))
    apply (pairT hb tendsto_const_nhds hw (hu.sub hw)).congr'
    filter_upwards [hp] with n hn
    have eq {z : J} {c : ℝ} {k : R} (p : Sol c 0 z k) :
        pair b (P b (g n)) z = pair (a n) (P (a n) (g n)) z :=
      (testP hb _ p).trans (testP hn _ p).symm
    simp only [pSubR, eq (ps hn _), eq (ps hb _)]
  have h2 := pZero hb (show pair b (f-h) (f-h) = 0 by rw [pSub, h1, sub_self])
  have h3 (z) (hz : z ∈ Q) : jg f z = jg h z := sub_eq_zero.mp (h2 z hz)
  suffices f.1 = h.1 from Prod.ext this
    (Prod.ext (extQ fun _ hz => congrArg Prod.fst (h3 _ hz)) (extQ fun _ hz => congrArg Prod.snd (h3 _ hz)))
  let v := f.1-h.1
  have h4 := pairT hb tendsto_const_nhds (u := fun _ => P b v) tendsto_const_nhds (hu.sub hw)
  have h5 : pair b (P b v) (f-h) = 0 := by
    exact (aequal (f := fun z => H b (jg (P b v) z) (jg (f-h) z)) (g := fun _ => 0)
      (fun z hz => by rw [h2 z hz]; simp [H])).trans (aconst 0)
  rw [h5] at h4
  have ht := ((fixed K (evc v)).mul (runJ (hu.sub hw)).1).q.avg
  have e : avg (fun z => ev v z*ev v z) = 0 := by
    apply tendsto_nhds_unique ht (h4.congr' ?_)
    filter_upwards [hp] with n hn
    rw [pSubR, testP hb _ (ps hn _), testP hb _ (ps hb _)]
    erw [← asub (ac ((evc _).mul (cv _))) (ac ((evc _).mul (cv _)))]
    apply aequal; intro z _
    exact (mul_sub _ _ _).symm
  have hz := azero ((evc v).mul (evc v)) (fun _ _ => mul_self_nonneg _) e
  exact extQ fun z h' => sub_eq_zero.mp (mul_self_eq_zero.mp (hz z h'))
end

section
lemma opNear {T : Op} {ε : ℝ} (hε : 0 < ε) (ht : ε ≤ ‖T‖) :
    ∃ g : R, ‖g‖ ≤ 1 ∧ ε/2 < ‖T g‖ := by
  by_contra! h
  apply (show ε/2 < ε by linarith).not_ge
  apply ht.trans (T.opNorm_le_bound (by positivity) _)
  intro g
  by_cases e : g = 0
  · simp [e]
  have hp := norm_pos_iff.mpr e
  have h1 := h (‖g‖⁻¹ • g) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne'])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ hp] at h1
  rwa [mul_comm] at h1

lemma scNear {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, Scale a C ∧ ∀ᶠ b in 𝓝 a, Scale b C := by
  let C := rad a + 1
  have h := rn ha
  have h1 : a < C := by unfold C; linarith [h.2.1]
  have h2 : a⁻¹ < C := by unfold C; linarith [h.2.2.1]
  have h3 : 1 ≤ C := by unfold C; linarith [h.2.2.2]
  refine ⟨C, ⟨ha, h1.le, h2.le, h3⟩, ?_⟩
  filter_upwards [lt_mem_nhds ha, gt_mem_nhds h1,
    (tendsto_id.inv₀ ha.ne').eventually (gt_mem_nhds h2)] with b h₁ h₂ h₃
  exact ⟨h₁, le_of_lt h₂, le_of_lt h₃, h3⟩

lemma pcont {b : ℝ} (hb : 0 < b) : ContinuousAt P b := by
  refine (Metric.continuousAt_iff (f := P) (a := b)).mpr ?_
  by_contra! h
  obtain ⟨ε, hε, h⟩ := h
  choose a ha h' using fun n => h (eps n) (ep n)
  have ht : Tendsto a atTop (𝓝 b) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (ha n).le) et)
  choose g hg hg' using fun n => opNear hε ((h' n).trans_eq (dist_eq_norm (P (a n)) (P b)))
  obtain ⟨C, hC, hc⟩ := scNear hb
  have cp := ballJcp (C := container C 2) (by
    have : 0 < C := hb.trans_le hC.2.1
    unfold container; positivity)
  let p := fun n => (P (a n) (g n), P b (g n))
  have hk : ∀ᶠ n in atTop, p n ∈ ballJ (container C 2) ×ˢ ballJ (container C 2) := by
    filter_upwards [ht.eventually hc] with n hn
    exact ⟨pk hn (by norm_num) (by linarith [hg n]), pk hC (by norm_num) (by linarith [hg n])⟩
  obtain ⟨⟨f, y⟩, _, k, hs, hm⟩ := (cp.prod cp).tendsto_subseq' hk.frequently
  have h1 := ht.comp hs.tendsto_atTop
  have he : f = y := pLimit hb h1 (h1.eventually (lt_mem_nhds hb)) (g := g ∘ k) hm.fst_nhds hm.snd_nhds
  have h2 : ε/2 ≤ ‖f-y‖ := ge_of_tendsto (hm.fst_nhds.sub hm.snd_nhds).norm
    (Eventually.of_forall fun n => (hg' (k n)).le)
  rw [he, sub_self, norm_zero] at h2
  linarith
end

/-! ## The coupled real system -/

section
def T (f h : J) (z : Plane) := jv f z+jv h z

def dotR (a : ℝ) (g k : G) : R := a⁻¹^2 • (g.1*k.1) + a^2 • (g.2*k.2)

def rhs (a p : ℝ) (f h : J) : R := p • (f.1+h.1)-dotR a f.2 f.2 * Ring.inverse (f.1+h.1)

def Pos (f : J) := ∀ z, 0 < jv f z

structure Half (a p : ℝ) (f h : J) : Prop where
  par : 0 ≤ p
  pos : Pos f
  s : Sol a 1 f (rhs a p f h)

structure Eqn (a p q : ℝ) (f h : J) : Prop where
  ha : 0 < a
  l : Half a p f h
  r : Half a q h f

variable {a p q : ℝ} {f h : J}

lemma Eqn.flip (e : Eqn a p q f h) : Eqn a q p h f := ⟨e.ha, e.r, e.l⟩

lemma tp (e : Eqn a p q f h) (z) : 0 < T f h z := add_pos (e.l.pos z) (e.r.pos z)

lemma ct (f h : J) : Continuous (T f h) := (cv f).add (cv h)

lemma ts (f h : J) : T h f = T f h := by ext z; exact add_comm ..

lemma unitT (hf : Pos f) (hh : Pos h) : IsUnit (f.1+h.1) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro z
  change f.1 z + h.1 z ≠ 0
  rw [← ek, ← ek]
  exact (add_pos (hf z) (hh z)).ne'

lemma evInv {r : R} (h : IsUnit r) (z : Plane) : ev (Ring.inverse r) z = (ev r z)⁻¹ := by
  obtain ⟨s, rfl⟩ := h
  rw [Ring.inverse_unit]
  have he : ev s.val z * ev s.inv z = 1 := congrArg (fun u : R => ev u z) s.val_inv
  exact eq_inv_of_mul_eq_one_right he

lemma rhsE (hf : Pos f) (hh : Pos h) (a p : ℝ) (z : Plane) :
    ev (rhs a p f h) z = p*T f h z - H a (jg f z) (jg f z)/T f h z := by
  change p*T f h z - (a⁻¹^2*((jg f z).1*(jg f z).1) + a^2*((jg f z).2*(jg f z).2)) *
    ev (Ring.inverse (f.1+h.1)) z = _
  rw [evInv (unitT hf hh)]
  change _ - _ * (T f h z)⁻¹ = _
  unfold H; ring

lemma Eqn.touch (e : Eqn a p q f h) {z : Plane} (hz : z ∈ Q) :
    Touch a z (jv f) (jg f z) (H a (jg f z) (jg f z)/T f h z-p*T f h z) := by
  simpa only [rhsE e.l.pos e.r.pos, neg_sub] using e.l.s.touch hz

lemma Eqn.bd (e : Eqn a p q f h) : Bd (jv f) 1 := fun _ hz => e.l.s.bd hz

lemma Eqn.gr (e : Eqn a p q f h) : Gr (jv f) (jg f) := e.l.s.gr
end

/-! ## The cooperative linearization and a strict perturbation -/

section
def rate (a p : ℝ) (f h : J) (z : Plane) := p+H a (jg f z) (jg f z)/(T f h z)^2

def Lin (a p : ℝ) (f h : J) (u v : V) (z : Plane) :=
  ∃ g d, Touch a z u g d ∧
    -d + 2*H a (jg f z) g/T f h z ≤ rate a p f h z * (u z+v z)

def Sub (a p : ℝ) (u v : V) (z : Plane) :=
  0 < u z+v z ∧ ∃ g d, Touch a z u g d ∧
    -d + H a g g/(u z+v z) ≤ p*(u z+v z)

variable {a p q : ℝ} {f h : J} {u v : V} {z : Plane}

lemma rpos (e : Eqn a p q f h) (z) : 0 ≤ rate a p f h z :=
  add_nonneg e.l.par (div_nonneg (hb ..) (sq_nonneg _))

lemma convexH (a : ℝ) (g k : Plane) {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    2*H a k g/t ≤ H a g g/w + H a k k/t^2*w := by
  have hp := div_nonneg (hb a (g-(w/t) • k)) hw.le
  apply sub_nonneg.mp
  convert hp using 1 <;> try rfl
  simp only [H, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp; ring

lemma Sub.lin (e : Eqn a p q f h) (H' : Sub a p u v z) : Lin a p f h u v z := by
  obtain ⟨hw, g, d, t, k⟩ := H'
  exact ⟨g, d, t, by unfold rate; linarith [convexH a g (jg f z) hw (tp e z)]⟩

lemma sub1 (ha : 0 ≤ p) (a : ℝ) (z : Plane) : Sub a p (fun _ => 1) (fun _ => 1) z := by
  refine ⟨by norm_num, _, _, touchS a z contDiff_const, ?_⟩
  simp [gg, H, dx, dy, dC, L]; linarith

lemma Eqn.sub (e : Eqn a p q f h) (hz : z ∈ Q) : Sub a p (jv f) (jv h) z :=
  ⟨tp e z, _, _, e.touch hz, by unfold T; linarith⟩

def drift (f h : J) (z : Plane) :=
  2*(jg f z).1/T f h z - 2*(jg f z).1/jv f z

lemma driftB (e : Eqn a p q f h) : ∃ c, ∀ z ∈ K, drift f h z ≤ c := by
  have hc : Continuous (drift f h) :=
    ((continuous_const.mul (cg f).fst).div (ct f h) (fun z => (tp e z).ne')).sub
    ((continuous_const.mul (cg f).fst).div (cv f) fun z => (e.l.pos z).ne')
  obtain ⟨c, hc'⟩ := kcp.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨c, fun z hz => (le_abs_self _).trans (hc' z hz)⟩
end

section
def phi (c : ℝ) (z : Plane) := Real.exp (c*z.1)

lemma phiS (c : ℝ) : Sm (phi c) := (contDiff_const.mul contDiff_fst).exp

lemma phip (c : ℝ) (z : Plane) : 0 < phi c z := Real.exp_pos _

lemma dExp {u : V} (h : Sm u) (e : Plane) :
    dp e (fun z => Real.exp (u z)) = fun z => Real.exp (u z)*dp e u z := by
  ext z
  unfold dp
  rw [((smd h z).hasFDerivAt.exp).fderiv]
  simp

lemma phiD (c : ℝ) (e : Plane) : dp e (phi c) = fun z => c*e.1*phi c z := by
  have H : Sm (fun z => z.1) := contDiff_fst
  unfold phi
  rw [dExp (contDiff_const.mul H), dSc c H, dX]
  ext; ring

lemma phiL (c a : ℝ) (z : Plane) : L a (phi c) z = a⁻¹^2*c^2*phi c z := by
  simp only [L, dx, dy, phiD, dSc _ (phiS c), ax, ay]
  ring

def fac (m t c : ℝ) (z : Plane) := m - t*phi c z

lemma facT (m t c a : ℝ) (z : Plane) :
    Touch a z (fac m t c) (-(t*c*phi c z), 0) (-(t*a⁻¹^2*c^2*phi c z)) := by
  have h := (touchS a z (f := fun _ => m) contDiff_const).sub ((touchS a z (phiS c)).sc t)
  convert h using 1 <;> try rfl
  · ext <;> simp [gg, dx, dy, dC, ax, ay, phiD]; ring
  · rw [lC, phiL]; ring

lemma strictAlg {c a r X w T : ℝ} (ha : 0 < a) (hr : 0 < r) (hw : 0 < w)
    (ht : 0 < T) (hc : 0 < c) (h : 2*X/T-2*X/w < c) :
    0 < a⁻¹^2*r*c*(w*c+2*X) - 2*a⁻¹^2*r*c*w*X/T := by
  have k := mul_pos (show 0 < a⁻¹^2*r*c*w by positivity) (sub_pos.mpr h)
  convert k using 1 <;> try rfl
  field_simp; ring
end

/-! ## The comparison principle by a maximum of two ratios -/

section
variable {a p q c t m : ℝ} {f h : J} {u v : V} {z : Plane}

lemma noMax (e : Eqn a p q f h) (hz : z ∈ Q) (l : Lin a p f h u v z)
    (ht : 0 < t) (hc : 0 < c) (hd : drift f h z < c)
    (hu : u z = fac m t c z * jv f z) (hv : v z ≤ fac m t c z * jv h z)
    (hm : IsLocalMax (fun y => u y - fac m t c y * jv f y) z) : False := by
  obtain ⟨g, d, hu', hL⟩ := l
  obtain ⟨hg, hl⟩ := (hu'.sub ((facT m t c a z).mul (e.touch hz))).max hm
  have h1 := hL.trans (mul_le_mul_of_nonneg_left (add_le_add hu.le hv) (rpos e z))
  rw [sub_eq_zero.mp hg, ← mul_add] at h1
  change -d+_ ≤ rate a p f h z * (fac m t c z * T f h z) at h1
  have he : rate a p f h z * (fac m t c z * T f h z) =
      fac m t c z*(p*T f h z + H a (jg f z) (jg f z)/T f h z) := by
    have H' := tp e z
    unfold rate; field_simp
  rw [he] at h1
  have h2 := strictAlg e.ha (mul_pos ht (phip c z)) (e.l.pos z) (tp e z) hc hd
  simp only [H, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 hl
  simp only [div_eq_mul_inv] at h1 hl h2
  linarith only [h1, hl, h2]
end

section
variable {a p q b c t m : ℝ} {f h : J} {u v : V} {D : Set Plane}

lemma reject (e : Eqn a p q f h) {z : Plane} (hz : z ∈ Q) (l : Lin a p f h u v z)
    (ht : 0 < t) (hc : 0 < c) (hd : drift f h z < c)
    (hu : u z/jv f z + t*phi c z = m) (hv : v z/jv h z + t*phi c z ≤ m)
    (hm : ∀ᶠ y in 𝓝 z, u y/jv f y+t*phi c y ≤ m) : False := by
  have he := (div_eq_iff (e.l.pos z).ne').mp (eq_sub_iff_add_eq.mpr hu)
  have he' : u z = fac m t c z*jv f z := he
  apply noMax e hz l ht hc hd he' ((div_le_iff₀ (e.r.pos z)).mp (le_sub_iff_add_le.mpr hv))
  filter_upwards [hm] with y hy
  change u y-fac m t c y*jv f y ≤ u z-fac m t c z*jv f z
  rw [he', sub_self]
  exact sub_nonpos.mpr ((div_le_iff₀ (e.l.pos y)).mp (le_sub_iff_add_le.mpr hy))

/- Bound both ratios u/f and v/h by a common boundary bound. The strict
exponential perturbation rules out an interior maximum even in a tie.
The same argument will apply to the kernel of the linearized equation. -/
lemma compare (e : Eqn a p q f h) (hu : Continuous u) (hv : Continuous v)
    (hd : IsCompact D) (hk : D ⊆ K)
    (hl : ∀ z ∈ D, (u z ≤ b*jv f z ∧ v z ≤ b*jv h z) ∨
      (D ∈ 𝓝 z ∧ Lin a p f h u v z ∧ Lin a q h f v u z))
    (x : Plane) (hx : x ∈ D) : u x ≤ b*jv f x ∧ v x ≤ b*jv h x := by
  obtain ⟨C, hC⟩ := driftB e
  obtain ⟨E, hE⟩ := driftB e.flip
  let c := max (max C E) 0 + 1
  have hc : 0 < c := by unfold c; linarith [le_max_right (max C E) 0]
  have hC' : C < c := by unfold c; linarith [le_max_left C E, le_max_left (max C E) 0]
  have hE' : E < c := by unfold c; linarith [le_max_right C E, le_max_left (max C E) 0]
  let W := fun z => max (u z/jv f z) (v z/jv h z)
  have hw : Continuous W :=
    (hu.div (cv f) fun _ => (e.l.pos _).ne').max (hv.div (cv h) fun _ => (e.r.pos _).ne')
  have h1 (t : ℝ) (ht : 0 < t) : W x ≤ b+t*Real.exp (c/2) := by
    obtain ⟨z, hz, hm⟩ := hd.exists_isMaxOn ⟨x, hx⟩
      (hw.add ((phiS c).continuous.const_mul t)).continuousOn
    have hm' (y) (hy : y ∈ D) : W y + t*phi c y ≤ W z + t*phi c z := hm hy
    have hz' := hk hz
    rcases hl z hz with ⟨h₂, h₃⟩ | ⟨hn, l, k⟩
    · have h₂' : W z ≤ b := max_le ((div_le_iff₀ (e.l.pos z)).mpr h₂) ((div_le_iff₀ (e.r.pos z)).mpr h₃)
      have h₃' : phi c z ≤ Real.exp (c/2) :=
        Real.exp_le_exp.mpr (by nlinarith [(ki _).mp hz' |>.2.1])
      exact (le_add_of_nonneg_right (mul_pos ht (phip c x)).le).trans
        ((hm' x hx).trans (add_le_add h₂' (mul_le_mul_of_nonneg_left h₃' ht.le)))
    have iq : z ∈ Q := kin ▸ (show z ∈ interior K from mem_interior_iff_mem_nhds.mpr (mem_of_superset hn hk))
    have hu' (y) (hy : y ∈ D) := (add_le_add_left (le_max_left (u y/jv f y) (v y/jv h y))
      (t*phi c y)).trans (hm' y hy)
    have hv' (y) (hy : y ∈ D) := (add_le_add_left (le_max_right (u y/jv f y) (v y/jv h y))
      (t*phi c y)).trans (hm' y hy)
    rcases max_choice (u z/jv f z) (v z/jv h z) with he | he
    · exact (reject e iq l ht hc ((hC z hz').trans_lt hC') (congrArg (· + t*phi c z) he.symm)
        (hv' z hz) (Eventually.mono hn hu')).elim
    · exact (reject e.flip iq k ht hc ((hE z hz').trans_lt hE') (congrArg (· + t*phi c z) he.symm)
        (hu' z hz) (Eventually.mono hn hv')).elim
  have h2 := ge_of_tendsto (tendsto_const_nhds.add (et.mul tendsto_const_nhds))
    (Eventually.of_forall fun n => h1 _ (ep n))
  have h3 : W x ≤ b := by simpa using h2
  exact ⟨(div_le_iff₀ (e.l.pos x)).mp ((le_max_left ..).trans h3),
    (div_le_iff₀ (e.r.pos x)).mp ((le_max_right ..).trans h3)⟩
end

/-! ## Lower bounds, uniqueness and barriers for the pair -/

section
variable {a p q : ℝ} {f h : J}

lemma onall {f : J} {r : ℝ} (h : ∀ x ∈ K, r ≤ jv f x) (z : Plane) : r ≤ jv f z := by
  have t := h _ (ck z).property
  unfold jv at t
  rwa [ek] at t

lemma Eqn.one (e : Eqn a p q f h) (z) : 1 ≤ jv f z := by
  apply onall _ z
  intro x hx
  have h1 := compare (u := fun _ => 1) (v := fun _ => 1) (b := 1) e continuous_const continuous_const kcp
    Subset.rfl (by
      intro y hy
      by_cases hq : y ∈ Q
      · exact .inr ⟨qnh hq, (sub1 e.l.par a y).lin e, (sub1 e.r.par a y).lin e.flip⟩
      · exact .inl (by rw [e.bd _ ⟨hy, hq⟩, e.flip.bd _ ⟨hy, hq⟩]; simp)) x hx
  simpa using h1.1

lemma leSol (e : Eqn a p q f h) {f' h' : J} (d : Eqn a p q f' h') (x) (hx : x ∈ K) :
    jv f' x ≤ jv f x := by
  have c := compare e (cv f') (cv h') (b := 1) kcp Subset.rfl (by
    intro z hz
    by_cases i : z ∈ Q
    · exact .inr ⟨qnh i, (d.sub i).lin e, (d.flip.sub i).lin e.flip⟩
    have t : z ∈ K \ Q := ⟨hz, i⟩
    exact .inl (by rw [e.bd _ t, e.flip.bd _ t, d.bd _ t, d.flip.bd _ t]; simp)) x hx
  simpa using c.1

lemma Eqn.eq (e : Eqn a p q f h) {f' h' : J} (d : Eqn a p q f' h') : f = f' := by
  have hv : f.1 = f'.1 := ext fun z hz => le_antisymm (leSol d e z hz) (leSol e d z hz)
  have hg (z : Plane) (hz : z ∈ Q) : jg f z = jg f' z := by
    have hx : IsLocalMax (fun y => jv f y - jv f' y) z := by simp [jv, hv, IsLocalMax, IsMaxFilter]
    exact sub_eq_zero.mp (((e.touch hz).sub (d.touch hz)).max hx).1
  exact Prod.ext hv (Prod.ext (extQ fun _ hz => congrArg Prod.fst (hg _ hz))
    (extQ fun _ hz => congrArg Prod.snd (hg _ hz)))

lemma Eqn.order (e : Eqn a p q f h) (hqp : q < p) (z) (hz : z ∈ K) :
    jv h z ≤ jv f z := by
  obtain ⟨x, hx, hm⟩ := kcp.exists_isMaxOn ⟨z, hz⟩ ((cv h).sub (cv f)).continuousOn
  apply sub_nonpos.mp
  apply (hm hz).trans
  by_cases hi : x ∈ Q
  · obtain ⟨hg, hl⟩ := ((e.flip.touch hi).sub (e.touch hi)).max (hm.isLocalMax (qnh hi))
    rw [sub_eq_zero.mp hg, ts f h] at hl
    linarith only [hl, mul_lt_mul_of_pos_right hqp (tp e x)]
  rw [Pi.sub_apply, e.bd _ ⟨hx, hi⟩, e.flip.bd _ ⟨hx, hi⟩]; simp
end

section
variable {a p q : ℝ} {f h : J}

lemma Eqn.le (e : Eqn a p q f h) (hqp : q ≤ p) (z) (hz : z ∈ K) :
    jv h z ≤ jv f z := by
  rcases hqp.eq_or_lt with rfl|ht
  · exact leSol e e.flip z hz
  exact e.order ht z hz

lemma Eqn.wall (e : Eqn a p q f h) {C D : ℝ} (hc : Scale a C) (hd : 0 < D)
    (ht : ∀ z ∈ Q, p*T f h z ≤ D) {i : Plane} (hi : Axis i) (x : Plane) (hx : x ∈ K) :
    jv f x - 1 ≤ D*C^2*MR.wall i x := by
  have H : 0 < C := e.ha.trans_le hc.2.1
  have hk := hc.one hi
  apply sub_nonpos.mp
  refine max0 (a := a) (f := fun z => jv f z-1-D*C^2*MR.wall i z)
    (((cv f).sub continuous_const).sub (continuous_const.mul (wallS i).continuous)) ?_ ?_ x hx
  · intro z hz
    refine ⟨_, _, ((e.touch hz).sub (touchS a z (f := fun _ => 1) contDiff_const)).sub
      ((touchS a z (wallS i)).sc (D*C^2)), ?_⟩
    rw [wallL, lC]
    linarith only [hd, ht z hz, div_nonneg (hb a (jg f z)) (tp e z).le,
      mul_le_mul_of_nonneg_left hk hd.le]
  · intro z hz
    rw [e.bd z hz, sub_self]
    exact sub_nonpos.mpr (mul_nonneg (by positivity) (wallB hi hz.1).1)
end

/-! ## Comparison with translates and the gradient bound -/

section
structure Move (a b : ℝ) (F M : Plane → Plane) : Prop where
  sm : ContDiff ℝ ∞ F
  c : Continuous M
  g : ∀ {u}, Sm u → ∀ z, gg (u ∘ F) z = M (gg u (F z))
  l : ∀ {u}, Sm u → ∀ z, L a (u ∘ F) z = L b u (F z)
  n : ∀ v, H a (M v) (M v) = H b v v

variable {a b p q : ℝ} {F M : Plane → Plane} {f h : J} {z : Plane}

lemma Move.touch (m : Move a b F M) {u : V} {g : Plane} {d : ℝ}
    (t : Touch b (F z) u g d) : Touch a z (u ∘ F) (M g) d := by
  obtain ⟨v, hv, ⟨U, hU, tv⟩, gv, lv⟩ := t
  refine ⟨fun n => v n ∘ F, fun n => (hv n).comp m.sm,
    ⟨F ⁻¹' U, m.sm.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩, ?_, ?_⟩
  · exact fun x hx k hk w hw => tv (F x) hx k hk (F ∘ w) (m.sm.continuous.continuousAt.tendsto.comp hw)
  · intro k hk w hw
    exact (m.c.continuousAt.tendsto.comp (gv k hk (F ∘ w)
      (m.sm.continuous.continuousAt.tendsto.comp hw))).congr fun n => (m.g (hv (k n)) (w n)).symm
  · intro k hk w hw
    exact (lv k hk (F ∘ w) (m.sm.continuous.continuousAt.tendsto.comp hw)).congr
      fun n => (m.l (hv (k n)) (w n)).symm

lemma Move.sub (m : Move a b F M) (e : Eqn b p q f h) (hz : F z ∈ Q) :
    Sub a p (jv f ∘ F) (jv h ∘ F) z := by
  refine ⟨tp e _, _, _, m.touch (e.touch hz), ?_⟩
  rw [m.n]
  simp only [Function.comp_apply, T]; linarith

lemma Move.lin (m : Move a a F M) (e : Eqn a p q f h) (hz : F z ∈ Q) :
    Lin a p f h (jv f ∘ F) (jv h ∘ F) z := (m.sub e hz).lin e

lemma moveD {s t : ℝ} (hs : s^2=1) (ht : t^2=1)
    (hc : ContDiff ℝ ∞ F) (hx : Along F ax (s • ax)) (hy : Along F ay (t • ay)) :
    Move a a F (fun v => (s*v.1, t*v.2)) := by
  refine ⟨hc, by fun_prop, ?_, ?_, ?_⟩
  · intro u hu z
    simp only [gg, dx, dy, acDs hu hc hx, acDs hu hc hy]
  · intro u hu z
    simp only [L, dx, dy, acDD hu hc hx, acDD hu hc hy, hs, ht, one_mul]
  intro v
  simp only [H]
  linear_combination (a⁻¹^2*v.1^2)*hs + (a^2*v.2^2)*ht

lemma moveS {s t : ℝ} (hs : a⁻¹^2*s^2=b^2) (ht : a^2*t^2=b⁻¹^2)
    (hc : ContDiff ℝ ∞ F) (hx : Along F ax (s • ay)) (hy : Along F ay (t • ax)) :
    Move a b F (fun v => (s*v.2, t*v.1)) := by
  refine ⟨hc, by fun_prop, ?_, ?_, ?_⟩
  · intro u hu z
    simp only [gg, dx, dy, acDs hu hc hx, acDs hu hc hy]
  · intro u hu z
    simp only [L, dx, dy, acDD hu hc hx, acDD hu hc hy, ← mul_assoc, hs, ht]
    rw [add_comm]
  intro v
  simp only [H]
  linear_combination (v.2^2)*hs + (v.1^2)*ht
end

section
lemma distx (x y : Plane) : |x.1-y.1| ≤ dist x y := by
  rw [dist_eq_norm]; exact norm_fst_le (x-y)

lemma disty (x y : Plane) : |x.2-y.2| ≤ dist x y := by
  rw [dist_eq_norm]; exact norm_snd_le (x-y)

lemma wallAB {x y : ℝ} (hx : x ∈ I) (hb : ¬x ∈ o) :
    1/4-y^2 ≤ |x-y| := by
  rcases hx.1.eq_or_lt with h|h
  · nlinarith [neg_le_abs (x-y), sq_nonneg (y+1/2)]
  rcases hx.2.eq_or_lt with h'|h'
  · nlinarith [le_abs_self (x-y), sq_nonneg (y-1/2)]
  exact (hb ⟨h, h'⟩).elim

lemma smallWall {x y : Plane} (hx : x ∈ K \ Q) :
    ∃ i : Plane, Axis i ∧ wall i y ≤ dist x y := by
  by_cases h : x.1 ∈ o
  · refine ⟨ay, .inr rfl, ?_⟩
    simpa only [wall, pr, ay, zero_mul, one_mul, zero_add] using
      (wallAB (y := y.2) hx.1.2 (fun h' => hx.2 ⟨h, h'⟩)).trans (disty x y)
  refine ⟨ax, .inl rfl, ?_⟩
  simpa only [wall, pr, ax, zero_mul, one_mul, add_zero] using
    (wallAB (y := y.1) hx.1.1 h).trans (distx x y)

variable {a p q C D : ℝ} {f h : J}

lemma Eqn.near (e : Eqn a p q f h) (hc : Scale a C) (hd : 0 < D)
    (ht : ∀ z ∈ Q, p*T f h z ≤ D) {x y : Plane} (hx : x ∈ K \ Q) (hy : y ∈ K) :
    jv f y ≤ (1+D*C^2*dist x y)*jv f x := by
  obtain ⟨i, hi, hb⟩ := smallWall (y := y) hx
  rw [e.bd _ hx, mul_one]
  linarith [e.wall hc hd ht hi y hy, mul_le_mul_of_nonneg_left hb (show 0 ≤ D*C^2 by positivity)]

lemma shiftM (a : ℝ) (d : Plane) : Move a a (fun z => z+d) (fun v => (1*v.1, 1*v.2)) := by
  apply moveD (by norm_num) (by norm_num) (by fun_prop)
  all_goals intro z t; rw [one_smul, add_right_comm]

lemma shiftB (e : Eqn a p q f h) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K)
    (hc : Scale a C) (hd : 0 < D)
    (hp : ∀ z ∈ Q, p*T f h z ≤ D) (hq : ∀ z ∈ Q, q*T h f z ≤ D) :
    jv f y ≤ (1+D*C^2*dist x y)*jv f x := by
  let F := fun z : Plane => z+(y-x)
  let Z := K ∩ F ⁻¹' K
  have m : Move a a F _ := shiftM a (y-x)
  have eq : F x = y := by simp [F]
  have hc' : IsCompact Z := kcp.inter_right (kcp.isClosed.preimage m.sm.continuous)
  have hz : x ∈ Z := ⟨hx, show F x ∈ K by rwa [eq]⟩
  have h1 := compare e ((cv f).comp m.sm.continuous) ((cv h).comp m.sm.continuous)
    (b := 1+D*C^2*dist x y) hc' inter_subset_left (by
      intro z h
      by_cases u : z ∈ Q
      · by_cases v : F z ∈ Q
        · exact .inr ⟨inter_mem (qnh u) (m.sm.continuous.continuousAt.preimage_mem_nhds (qnh v)),
            m.lin e v, m.lin e.flip v⟩
        have h' : F z ∈ K \ Q := ⟨h.2, v⟩
        have hu : 1 ≤ 1+D*C^2*dist x y := le_add_of_nonneg_right (by positivity)
        left
        simp only [Function.comp_apply, e.bd _ h', e.flip.bd _ h']
        exact ⟨one_le_mul_of_one_le_of_one_le hu (e.one z), one_le_mul_of_one_le_of_one_le hu (e.flip.one z)⟩
      have h' : z ∈ K \ Q := ⟨h.1, u⟩
      have he : dist z (F z) = dist x y := by rw [show F z=z+(y-x) from rfl, dist_comm z, dist_self_add_left, ← dist_eq_norm, dist_comm]
      left
      rw [← he]
      exact ⟨e.near hc hd hp h' h.2, e.flip.near hc hd hq h' h.2⟩) x hz
  simpa only [Function.comp_apply, eq] using h1.1
end

section
variable {a p q W : ℝ} {f h : J}

def bound (W : ℝ) := W+W^2*W^2*W

lemma shiftLip (e : Eqn a p q f h) (ha : Scale a W) (hp : p ≤ W) (hq : q ≤ W)
    (ht : ∀ z ∈ K, T f h z ≤ W) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    |jv f y-jv f x| ≤ bound W * dist x y := by
  have hw := e.ha.trans_le ha.2.1
  have a1 (z) (hz : z ∈ Q) : p*T f h z ≤ W^2 := by
    rw [sq]; exact mul_le_mul hp (ht z (qk hz)) (tp e _).le hw.le
  have a2 (z) (hz : z ∈ Q) : q*T h f z ≤ W^2 := by
    rw [ts f h, sq]; exact mul_le_mul hq (ht z (qk hz)) (tp e _).le hw.le
  have a3 {z w} (hz : z ∈ K) (hh : w ∈ K) : jv f w-jv f z ≤ bound W*dist z w := by
    have hb : jv f z ≤ W := (le_add_of_nonneg_right (e.r.pos z).le).trans (ht _ hz)
    unfold bound
    linarith [shiftB e hz hh ha (show 0 < W^2 by positivity) a1 a2,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ W^2*W^2*dist z w by positivity),
      mul_nonneg hw.le (dist_nonneg (x := z) (y := w))]
  have h := a3 hy hx
  rw [dist_comm] at h
  exact abs_le.mpr ⟨by linarith, a3 hx hy⟩

lemma partialB (e : Eqn a p q f h) (ha : Scale a W) (hp : p ≤ W) (hq : q ≤ W)
    (ht : ∀ z ∈ K, T f h z ≤ W) {i : Plane} (hi : Axis i) (x : Plane) (hx : x ∈ K) :
    |pr i (jg f x)| ≤ bound W := by
  have hx' : x ∈ closure Q := by rwa [qcl]
  refine closure_minimal (s := Q) (t := {z | |pr i (jg f z)| ≤ bound W}) ?_
    (isClosed_le (((show Continuous (pr i) by unfold pr; fun_prop).comp (cg f)).abs) continuous_const) hx'
  intro z hz
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≠ 0 ∧ z+t • i ∈ K := by
    have hc : Continuous (fun t : ℝ => z+t • i) := by fun_prop
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually
      (qnh (show z+(0:ℝ) • i ∈ Q by simpa using hz)))] with t ht ht'
    exact ⟨(ne_of_gt ht), ht'⟩
  apply le_of_tendsto (jslope e.l.s (qk hz) i (l := 𝓝[>] (0:ℝ)) nhdsWithin_le_nhds h1).abs
  filter_upwards [h1] with t h'
  rw [abs_div, div_le_iff₀ (abs_pos.mpr h'.1)]
  have h2 := shiftLip e ha hp hq ht (qk hz) h'.2
  have hi' : ‖i‖ = 1 := by rcases hi with rfl|rfl <;> simp [ax, ay, Prod.norm_def]
  rwa [dist_comm, dist_self_add_left, norm_smul, hi', mul_one, Real.norm_eq_abs] at h2

lemma jetBound (e : Eqn a p q f h) (ha : Scale a W) (hp : p ≤ W) (hq : q ≤ W)
    (ht : ∀ z ∈ K, T f h z ≤ W) : ‖f‖ ≤ bound W := by
  have hw := e.ha.trans_le ha.2.1
  have bw : 0 ≤ bound W := by unfold bound; positivity
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨normb bw ?_, normb bw ?_, normb bw ?_⟩
  · intro z hz
    change |jv f z| ≤ _
    rw [abs_of_pos (e.l.pos z)]
    exact (le_add_of_nonneg_right (e.r.pos z).le).trans ((ht z hz).trans
      (le_add_of_nonneg_right (by positivity)))
  · intro z hz
    simpa [pr, ax, jg] using partialB e ha hp hq ht (.inl rfl) z hz
  · intro z hz
    simpa [pr, ay, jg] using partialB e ha hp hq ht (.inr rfl) z hz
end

/-! ## Control of the maximum by the average of the square root -/

section
instance : Nonempty (↥K) := ⟨⟨0, k0⟩⟩

/- The inverse sends nonnegative, uniformly bounded sources of small mean
to uniformly small solutions. By reciprocity any subsequential limit has
zero mean, and by positivity it vanishes. Use this with T divided by its
maximum to convert the mean bound into a height bound. -/
lemma smallAvg {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (g : R), Scale a C → ‖g‖ ≤ 1 → (∀ z ∈ Q, 0 ≤ ev g z) →
      avg (ev g) ≤ r → ∀ z ∈ K, jv (P a g) z ≤ δ := by
  have cp := ballJcp (C := container C 2) (by unfold container; positivity)
  obtain ⟨B, hB⟩ := cp.exists_bound_of_continuousOn (f := id) continuousOn_id
  by_contra! h
  choose a g ha hg hp hv z hz ht using fun n => h (eps n) (ep n)
  let u := fun n => P (a n) (g n)
  have h1 : ∀ n, u n ∈ ballJ (container C 2) :=
    fun n => pk (ha n) (by norm_num) (by linarith [hg n])
  obtain ⟨j, hj, k, hk, he⟩ := cp.tendsto_subseq h1
  have h2 (n) (x) (hx : x ∈ K) : 0 ≤ jv (u n) x := pn (ha n).1 (hp n) x hx
  have h3 : 0 ≤ B := (norm_nonneg _).trans (hB _ hj)
  have h4 (n) : avg (jv (u n)) ≤ B * eps n := by
    have heq : avg (jv (u n)) = avg (fun x => ev (g n) x * jv (P (a n) 1) x) := by
      rw [← recP (g := 1) (k := g n) (ha n).1]
      apply aequal; intro x _; change _ = 1 * _; rw [one_mul]
    have h5 := pk (g := 1) (ha n) (show (0:ℝ)<2 by norm_num) (by rw [norm_one]; norm_num)
    rw [heq]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hv n) h3)
    rw [← asc]
    apply amono (ac ((evc _).mul (cv _))) (ac (continuous_const.mul (evc _)))
    intro x hx
    have hb : jv (P (a n) 1) x ≤ B := ((le_abs_self _).trans (nev x)).trans (hB _ h5)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb (hp n x hx)
  have h5 : ∀ x ∈ Q, 0 ≤ jv j x := fun x hx =>
    ge_of_tendsto ((runJ he).1.t x (qk hx)) (Eventually.of_forall fun _ => h2 _ _ (qk hx))
  have h6 : avg (jv j) ≤ B*0 := le_of_tendsto_of_tendsto ((runJ he).1.q.avg)
    ((et.comp hk.tendsto_atTop).const_mul B) (Eventually.of_forall fun n => h4 (k n))
  rw [mul_zero] at h6
  have hj0 : j.1 = 0 := extQ fun _ hx => azero (cv j) h5 (le_antisymm h6 (ann h5)) _ hx
  have ht' : δ ≤ ‖j.1‖ := ge_of_tendsto he.fst_nhds.norm (Eventually.of_forall fun n =>
    ((ht (k n)).le.trans (le_abs_self _)).trans (evn _ _))
  rw [hj0, norm_zero] at ht'
  exact hd.not_ge ht'
end

section
def rootT (f h : J) (z : Plane) := Real.sqrt (T f h z)

lemma cr (f h : J) : Continuous (rootT f h) := (ct f h).sqrt

variable {a p q C M : ℝ} {f h : J}

lemma tBarrier (e : Eqn a p q f h) (x) (hx : x ∈ K) :
    T f h x ≤ 2+(p+q)*jv (P a (f.1+h.1)) x := by
  let w := P a (f.1+h.1)
  have s : Sol a 0 w (f.1+h.1) := ps e.ha _
  have hm := maxP e.ha (f := fun z => T f h z-(2+(p+q)*jv w z))
    ((ct f h).sub (continuous_const.add (continuous_const.mul (cv w)))) (by
      intro z hz
      refine ⟨_, _, ((e.touch hz).add (e.flip.touch hz)).sub
        ((touchS a z (f := fun _ => 2) contDiff_const).add ((s.touch hz).sc (p+q))), ?_⟩
      rw [lC, ts f h, show ev (f.1+h.1) z=T f h z from rfl]
      linarith only [div_nonneg (hb a (jg f z)) (tp e z).le, div_nonneg (hb a (jg h z)) (tp e z).le])
    (fun z hz => by unfold T; rw [e.bd z hz, e.flip.bd z hz, s.bd hz]; norm_num) x hx
  exact sub_nonpos.mp hm

lemma smRoot (e : Eqn a p q f h) {r : ℝ} (hr : 0 < r) {x : Plane}
    (hm : ∀ y ∈ K, T f h y ≤ T f h x)
    (hs : avg (rootT f h) ≤ M) (_hM : 0 ≤ M) (hbig : (M/r)^2 < T f h x) :
    avg (ev ((T f h x)⁻¹ • (f.1+h.1))) ≤ r := by
  have hp := tp e x
  have h1 (z) (hz : z ∈ Q) : T f h z ≤ rootT f h x*rootT f h z := by
    have h2 : rootT f h z ≤ rootT f h x := Real.sqrt_le_sqrt (hm z (qk hz))
    exact (Real.mul_self_sqrt (tp e z).le).symm.le.trans
      (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hh := amono (ac (ct f h)) (ac (continuous_const.mul (cr f h))) h1
  have h2 : M ≤ r*rootT f h x := by
    rw [mul_comm, ← div_le_iff₀ hr]
    exact Real.le_sqrt_of_sq_le hbig.le
  change avg (fun z => (T f h x)⁻¹*T f h z) ≤ r
  erw [asc, inv_mul_le_iff₀ hp]
  erw [asc] at hh
  have he : rootT f h x * rootT f h x = T f h x := Real.mul_self_sqrt hp.le
  apply hh.trans
  have hk := mul_le_mul_of_nonneg_left (hs.trans h2) (show 0 ≤ rootT f h x from Real.sqrt_nonneg _)
  linarith only [hk, congrArg (fun s : ℝ => s*r) he]

lemma height {C M : ℝ} (hc : 0 < C) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a p q : ℝ} {f h : J}, Eqn a p q f h → Scale a C → p+q ≤ C →
      avg (rootT f h) ≤ M → ∀ z ∈ K, T f h z ≤ A := by
  obtain ⟨r, hr, h⟩ := smallAvg hc (show 0 < 1/(2*C) by positivity)
  refine ⟨max 4 ((M/r)^2), by positivity, ?_⟩
  intro a p q f h' e ha hp hs z hz
  obtain ⟨x, hx, hm⟩ := kcp.exists_isMaxOn ⟨z, hz⟩ (ct f h').continuousOn
  apply (hm hz).trans
  by_contra! hx'
  obtain ⟨h4, h5⟩ := max_lt_iff.mp hx'
  let g := (T f h' x)⁻¹ • (f.1+h'.1)
  have ht := tp e x
  have hv (y) : ev g y = (T f h' x)⁻¹*T f h' y := rfl
  have hn (y) : 0 ≤ ev g y := by rw [hv]; exact mul_nonneg (by positivity) (tp e y).le
  have hb : ‖g‖ ≤ 1 := normb zero_le_one fun y hy => by
    rw [abs_of_nonneg (hn y), hv, inv_mul_le_iff₀ ht, mul_one]; exact hm hy
  have hh := h a g ha hb (fun y _ => hn y) (smRoot e hr (x := x) (fun _ hy => hm hy) hs hM h5) x hx
  unfold g at hh
  rw [map_smul] at hh
  change (T f h' x)⁻¹*jv (P a (f.1+h'.1)) x ≤ _ at hh
  rw [inv_mul_le_iff₀ ht] at hh
  have H := mul_le_mul_of_nonneg_left hh (add_nonneg e.l.par e.r.par)
  have h6 : (p+q)*(T f h' x*(1/(2*C))) ≤ T f h' x/2 := by
    field_simp
    exact hp
  linarith [tBarrier e x hx]
end

/-! ## Differentiating the right hand side on the space of jets -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma strictInv {f : E → R} {A : E →L[ℝ] R} (h : HasStrictFDerivAt f A x) (u : IsUnit (f x)) :
    ∃ B : E →L[ℝ] R, HasStrictFDerivAt (fun y => Ring.inverse (f y)) B x ∧
      ∀ y, B y = -(Ring.inverse (f x) * A y * Ring.inverse (f x)) := by
  have h2 : HasStrictFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f x)) (Ring.inverse (f x)))) (f x) := by
    obtain ⟨s, hs⟩ := u
    rw [← hs, Ring.inverse_unit]
    exact hasStrictFDerivAt_ringInverse _
  exact ⟨_, h2.comp x h, fun y => by simp [ContinuousLinearMap.mulLeftRight_apply]⟩

lemma strictCo {a : E → ℝ} {A : E →L[ℝ] ℝ} (ha : HasStrictFDerivAt a A x) (h : 0 < a x) :
    ∃ B : E →L[ℝ] ℝ, HasStrictFDerivAt (fun y => (a y)⁻¹^2) B x ∧
      ∀ y, A y = 0 → B y = 0 := by
  refine ⟨_, (((hasStrictDerivAt_inv h.ne').hasStrictFDerivAt.comp x ha).pow 2), ?_⟩
  intro y hy
  simp [hy]
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a : E → ℝ} {g : E → G} {A : E →L[ℝ] ℝ} {B : E →L[ℝ] G}

lemma strictDot (ha : HasStrictFDerivAt a A x) (hp : 0 < a x) (hg : HasStrictFDerivAt g B x) :
    ∃ D : E →L[ℝ] R, HasStrictFDerivAt (fun y => dotR (a y) (g y) (g y)) D x ∧
      ∀ y, A y = 0 → D y = 2 • dotR (a x) (g x) (B y) := by
  obtain ⟨U, hu, he⟩ := strictCo ha hp
  have d := (hu.smul (hg.fst.mul hg.fst)).add ((ha.pow 2).smul (hg.snd.mul hg.snd))
  refine ⟨_, d, ?_⟩
  intro y hy
  simp [dotR, he y hy, hy, two_smul, smul_add]
end

section
lemma evDot (a : ℝ) (f h : J) (z : Plane) :
    ev (dotR a f.2 h.2) z = H a (jg f z) (jg h z) := by
  change (a⁻¹^2*((jg f z).1*(jg h z).1)+a^2*((jg f z).2*(jg h z).2)) = _
  unfold H; ring

def drhs (a p : ℝ) (f h u v : J) (z : Plane) :=
  rate a p f h z * (jv u z+jv v z) - 2*H a (jg f z) (jg u z)/T f h z

lemma drhsE {f h : J} (hf : Pos f) (hh : Pos h) (a p : ℝ) (u v : J) (z : Plane) :
    ev (p • (u.1+v.1) - (2 • dotR a f.2 u.2 * Ring.inverse (f.1+h.1) +
      dotR a f.2 f.2 * -(Ring.inverse (f.1+h.1) * (u.1+v.1) * Ring.inverse (f.1+h.1)))) z =
      drhs a p f h u v z := by
  rw [two_smul]
  change p * (jv u z+jv v z) -
    ((ev (dotR a f.2 u.2) z + ev (dotR a f.2 u.2) z) * ev (Ring.inverse (f.1+h.1)) z +
    ev (dotR a f.2 f.2) z * -(ev (Ring.inverse (f.1+h.1)) z * (jv u z+jv v z) *
    ev (Ring.inverse (f.1+h.1)) z)) = _
  rw [evDot, evDot, evInv (unitT hf hh), show ev (f.1+h.1) z = T f h z from rfl]
  unfold drhs rate
  ring

lemma strictRhs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a p : E → ℝ} {f h : E → J} {A B : E →L[ℝ] ℝ} {F H' : E →L[ℝ] J}
    (ha : HasStrictFDerivAt a A x) (hp : HasStrictFDerivAt p B x)
    (hf : HasStrictFDerivAt f F x) (hh : HasStrictFDerivAt h H' x)
    (h0 : 0 < a x) (h1 : Pos (f x)) (h2 : Pos (h x)) :
    ∃ D : E →L[ℝ] R, HasStrictFDerivAt (fun y => rhs (a y) (p y) (f y) (h y)) D x ∧
      ∀ y, A y = 0 → B y = 0 → ∀ z, ev (D y) z = drhs (a x) (p x) (f x) (h x) (F y) (H' y) z := by
  have ht := hf.fst.add hh.fst
  obtain ⟨L, hl, hL⟩ := strictInv ht (unitT h1 h2)
  obtain ⟨U, hu, hU⟩ := strictDot ha h0 hf.snd
  refine ⟨_, (hp.smul ht).sub (hu.mul hl), ?_⟩
  intro y hy hy' z
  change ev (p x • ((F y).1+(H' y).1) + B y • ((f x).1+(h x).1) -
    (dotR (a x) (f x).2 (f x).2 * L y + Ring.inverse ((f x).1+(h x).1) * U y)) z = _
  rw [hy', zero_smul, add_zero, hU y hy, hL, add_comm (dotR _ _ _ * _),
    mul_comm (Ring.inverse _)]
  exact drhsE h1 h2 (a x) (p x) (F y) (H' y) z
end

/-! ## Injectivity of the linearization and the Fredholm alternative -/

section
def Jac (a p : ℝ) (f h u v : J) : Prop :=
  ∃ g : R, Sol a 0 u g ∧ ∀ z, ev g z = drhs a p f h u v z

variable {a p q : ℝ} {f h u v : J}

lemma Jac.lin (s : Jac a p f h u v) {z} (hz : z ∈ Q) : Lin a p f h (jv u) (jv v) z := by
  obtain ⟨g, t, e⟩ := s
  exact ⟨_, _, t.touch hz, by rw [e, drhs]; linarith⟩

lemma Jac.bd (s : Jac a p f h u v) : Bd (jv u) 0 :=
  let ⟨_, t, _⟩ := s; fun _ hz => t.bd hz

lemma Jac.neg (s : Jac a p f h u v) : Jac a p f h (-u) (-v) := by
  obtain ⟨g, t, e⟩ := s
  refine ⟨-g, by simpa using t.sc (-1), ?_⟩
  intro z
  change -ev g z = rate a p f h z*(-jv u z + -jv v z)-2*H a (jg f z) (-jg u z)/T f h z
  rw [e, drhs]
  simp only [H, Prod.fst_neg, Prod.snd_neg]; ring

lemma jnonpos (e : Eqn a p q f h) (s : Jac a p f h u v) (t : Jac a q h f v u) (z) (hz : z ∈ K) :
    jv u z ≤ 0 := by
  have r := compare e (cv u) (cv v) (b := 0) kcp Subset.rfl (by
    intro x hx
    by_cases i : x ∈ Q
    · exact .inr ⟨qnh i, s.lin i, t.lin i⟩
    exact .inl (by rw [s.bd _ ⟨hx, i⟩, t.bd _ ⟨hx, i⟩]; simp)) z hz
  simpa using r.1

lemma jzero (e : Eqn a p q f h) (s : Jac a p f h u v) (t : Jac a q h f v u) : u = 0 := by
  have hh (z) (hz : z ∈ K) : jv u z = 0 := le_antisymm (jnonpos e s t z hz)
    (neg_nonpos.mp (show -jv u z ≤ 0 from jnonpos e s.neg t.neg z hz))
  have h1 : u.1 = 0 := ext hh
  have hg (z) (hz : z ∈ Q) : jg u z = 0 := by
    obtain ⟨g, b, _⟩ := s
    exact ((b.touch hz).max (by simp [jv, h1, IsLocalMax, IsMaxFilter, ev])).1
  exact Prod.ext h1 (Prod.ext (extQ fun _ hz => congrArg Prod.fst (hg _ hz))
    (extQ fun _ hz => congrArg Prod.snd (hg _ hz)))
end

section
lemma fred {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E →L[ℝ] E) (hf : IsCompactOperator F) (hk : ∀ x, F x = x → x = 0) :
    ∀ y, ∃ x, x-F x=y := by
  rcases hf.hasEigenvalue_or_mem_resolventSet (show (1:ℝ) ≠ 0 from one_ne_zero) with h|h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact (hx.2 (hk x (by simpa using hx.apply_eq_smul))).elim
  rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at h
  exact h.2

lemma cprod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B D : E →L[ℝ] J}
    (hb : IsCompactOperator B) (hd : IsCompactOperator D) : IsCompactOperator (B.prod D) := by
  obtain ⟨u, hu, h⟩ := hb
  obtain ⟨v, hv, k⟩ := hd
  exact ⟨_, hu.prod hv, inter_mem h k⟩

abbrev Param := ℝ × ℝ × ℝ × Op

abbrev X := Param × State

lemma surj {a p q : ℝ} {f h : J} (e : Eqn a p q f h)
    (A : X →L[ℝ] X) (B D : X →L[ℝ] R) (hf : ∀ x, (A x).1 = x.1)
    (hb : ∀ x : State, ∀ z, ev (B (0, x)) z = drhs a p f h x.1 x.2 z)
    (hd : ∀ x : State, ∀ z, ev (D (0, x)) z = drhs a q h f x.2 x.1 z)
    (he : ∀ x : State, (A (0, x)).2 = x-(P a (B (0, x)), P a (D (0, x)))) :
    A.toLinearMap.range = ⊤ := by
  let i := ContinuousLinearMap.inr ℝ Param State
  let W := ((P a).comp (B.comp i)).prod ((P a).comp (D.comp i))
  have hw : IsCompactOperator W := cprod ((pc e.ha).comp_clm (B.comp i)) ((pc e.ha).comp_clm (D.comp i))
  have inj (x : State) (hx : W x = x) : x=0 := by
    have h1 : Jac a p f h x.1 x.2 := ⟨B (0, x), by
      rw [← show P a (B (0, x)) = x.1 from congrArg Prod.fst hx]
      exact ps e.ha _, hb x⟩
    have h2 : Jac a q h f x.2 x.1 := ⟨D (0, x), by
      rw [← show P a (D (0, x)) = x.2 from congrArg Prod.snd hx]
      exact ps e.ha _, hd x⟩
    exact Prod.ext (jzero e h1 h2) (jzero e.flip h2 h1)
  apply LinearMap.range_eq_top.mpr
  rintro ⟨u, y⟩
  obtain ⟨x, hx⟩ := fred W hw inj (y-(A (u, 0)).2)
  refine ⟨(u, 0)+(0, x), ?_⟩
  change A _ = _
  rw [map_add]
  apply Prod.ext
  · simp [hf]
  · rw [Prod.snd_add, he]
    exact add_eq_of_eq_sub' hx
end

/-! ## Local continuation with the inverse operator as a parameter -/

section
def param (a p q : ℝ) : Param := (a, p, q, P a)

def mapping (x : X) : X :=
  (x.1, x.2.1-jo 1-x.1.2.2.2 (rhs x.1.1 x.1.2.1 x.2.1 x.2.2),
    x.2.2-jo 1-x.1.2.2.2 (rhs x.1.1 x.1.2.2.1 x.2.2 x.2.1))

variable {a p q : ℝ} {f h : J}

lemma Eqn.form (e : Eqn a p q f h) : f = jo 1 + P a (rhs a p f h) := by
  apply solUnique e.ha e.l.s
  simpa using (Sol.const a 1).add (ps e.ha (rhs a p f h))

lemma Eqn.mp (e : Eqn a p q f h) : mapping (param a p q, f, h) = (param a p q, 0) := by
  have h1 := e.form
  have h2 := e.flip.form
  dsimp only [mapping, param]
  simp only [← sub_add_eq_sub_sub, sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl

open ContinuousLinearMap in
def πa : X →L[ℝ] ℝ := (fst ℝ ℝ (ℝ × ℝ × Op)).comp (fst ℝ Param State)

open ContinuousLinearMap in
def πp : X →L[ℝ] ℝ := (fst ℝ ℝ (ℝ × Op)).comp ((snd ℝ ℝ _).comp (fst ℝ Param State))

open ContinuousLinearMap in
def πr : X →L[ℝ] ℝ × Op := (snd ℝ ℝ (ℝ × Op)).comp ((snd ℝ ℝ _).comp (fst ℝ Param State))

open ContinuousLinearMap in
def πq : X →L[ℝ] ℝ := (fst ℝ ℝ Op).comp πr

open ContinuousLinearMap in
def πk : X →L[ℝ] Op := (snd ℝ ℝ Op).comp πr

open ContinuousLinearMap in
def πf : X →L[ℝ] J := (fst ℝ J J).comp (snd ℝ Param State)

open ContinuousLinearMap in
def πh : X →L[ℝ] J := (snd ℝ J J).comp (snd ℝ Param State)
end

section
lemma derBlock {x : X} (U : X →L[ℝ] J) {b : X → R} {B : X →L[ℝ] R}
    (hb : HasStrictFDerivAt b B x) :
    ∃ D : X →L[ℝ] J, HasStrictFDerivAt (fun y => U y - jo 1 - πk y (b y)) D x ∧
      ∀ w : State, D (0, w) = U (0, w) - πk x (B (0, w)) := by
  have z := hasStrictFDerivAt_const (𝕜 := ℝ) (jo 1) x
  have t := (πk.hasStrictFDerivAt (x := x)).clm_apply (E := X) (𝕜 := ℝ) hb
  refine ⟨_, ((U.hasStrictFDerivAt (x := x)).sub z).sub t, ?_⟩
  intro w
  change U (0, w) - 0 - (πk x (B (0, w)) + (0:Op) (b x)) = _
  simp
end

section
variable {a p q : ℝ} {f h : J}

lemma implicit (e : Eqn a p q f h) :
    map mapping (𝓝 (param a p q, f, h)) = 𝓝 (param a p q, (0:State)) := by
  let x : X := (param a p q, f, h)
  obtain ⟨B, hB, tB⟩ := strictRhs (E := X) (x := x) πa.hasStrictFDerivAt πp.hasStrictFDerivAt
    πf.hasStrictFDerivAt πh.hasStrictFDerivAt e.ha e.l.pos e.r.pos
  obtain ⟨D, hD, tD⟩ := strictRhs (E := X) (x := x) πa.hasStrictFDerivAt πq.hasStrictFDerivAt
    πh.hasStrictFDerivAt πf.hasStrictFDerivAt e.ha e.r.pos e.l.pos
  obtain ⟨U, hu, eu⟩ := derBlock πf hB
  obtain ⟨V, hv, ev'⟩ := derBlock πh hD
  let j := ContinuousLinearMap.fst ℝ Param State
  have hm : HasStrictFDerivAt mapping (j.prod (U.prod V)) x :=
    (j.hasStrictFDerivAt (x := x)).prodMk (E := X) (𝕜 := ℝ) (F := Param) (G := State)
      (hu.prodMk (E := X) (𝕜 := ℝ) (F := J) (G := J) hv)
  have : CompleteSpace X := CompleteSpace.prod (α := Param) (β := State)
  rw [← e.mp]
  refine hm.map_nhds_eq_of_surj (𝕜 := ℝ) (E := X) (F := X) <| surj e (j.prod (U.prod V)) B D (fun _ => rfl)
    (fun w => tB (0, w) rfl rfl) (fun w => tD (0, w) rfl rfl) ?_
  intro w
  exact Prod.ext (eu w) (ev' w)
end

/-! ## Selection of solutions and continuity along a branch -/

section
def Hit (a p q : ℝ) := ∃ s : State, Eqn a p q s.1 s.2

def pick (a p q : ℝ) : State := Classical.epsilon fun s : State => Eqn a p q s.1 s.2

variable {a p q : ℝ} {f h : J}

lemma Hit.eqn (r : Hit a p q) : Eqn a p q (pick a p q).1 (pick a p q).2 := Classical.epsilon_spec r

lemma Eqn.hit (e : Eqn a p q f h) : Hit a p q := ⟨(f, h), e⟩

lemma Eqn.pick (e : Eqn a p q f h) : MR.pick a p q = (f, h) :=
  Prod.ext (e.hit.eqn.eq e) (e.hit.eqn.flip.eq e.flip)

lemma posNear (h : ∀ z, 1 ≤ jv f z) : ∀ᶠ u in 𝓝 f, Pos u := by
  filter_upwards [Metric.ball_mem_nhds f zero_lt_one] with u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  intro z
  have h1 : |jv u z - jv f z| < 1 := (nev (f := u-f) z).trans_lt hu
  linarith [h z, (abs_lt.mp h1).1]

lemma formHalf (ha : 0 < a) (hp : 0 ≤ p) (hf : Pos f)
    (he : f-jo 1-P a (rhs a p f h)=0) : Half a p f h := by
  refine ⟨hp, hf, ?_⟩
  have h1 : Sol a 1 (jo 1 + P a (rhs a p f h)) (rhs a p f h) := by
    simpa using (Sol.const a 1).add (ps ha (rhs a p f h))
  rw [← sub_add_eq_sub_sub] at he
  rwa [← sub_eq_zero.mp he] at h1

lemma fromMap {y : X} (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : Pos y.2.1) (hh : Pos y.2.2) (he : mapping y = (param a p q, 0)) :
    Eqn a p q y.2.1 y.2.2 := by
  obtain ⟨s, u, v⟩ := y
  have hs : s = param a p q := congrArg Prod.fst he
  subst s
  exact ⟨ha, formHalf ha hp hf (congrArg (fun z : X => z.2.1) he),
    formHalf ha hq hh (congrArg (fun z : X => z.2.2) he)⟩
end

section
lemma deform {a p q : ℝ} {f h : J} (e : Eqn a p q f h)
    {ι : Type} {l : Filter ι} {A B C : ι → ℝ}
    (ha : Tendsto A l (𝓝 a)) (hp : Tendsto B l (𝓝 p)) (hq : Tendsto C l (𝓝 q))
    (hbc : ∀ᶠ i in l, 0 ≤ B i ∧ 0 ≤ C i) :
    (∀ᶠ i in l, Hit (A i) (B i) (C i)) ∧
      Tendsto (fun i => pick (A i) (B i) (C i)) l (𝓝 (f, h)) := by
  let Y := fun i => (param (A i) (B i) (C i), (0:State))
  have ht : Tendsto Y l (𝓝 (param a p q, (0:State))) :=
    (ha.prodMk_nhds (hp.prodMk_nhds (hq.prodMk_nhds ((pcont e.ha).tendsto.comp ha)))).prodMk_nhds
      tendsto_const_nhds
  rw [← implicit e] at ht
  have hu (U : Set State) (hU : U ∈ 𝓝 (f, h)) :
      ∀ᶠ i in l, Hit (A i) (B i) (C i) ∧ pick (A i) (B i) (C i) ∈ U := by
    have h₁ : ∀ᶠ s in 𝓝 (f, h), Pos s.1 ∧ Pos s.2 :=
      (continuous_fst.continuousAt.eventually (posNear e.one)).and
        (continuous_snd.continuousAt.eventually (posNear e.flip.one))
    have hb : {x : X | (Pos x.2.1 ∧ Pos x.2.2) ∧ x.2 ∈ U} ∈ 𝓝 (param a p q, f, h) :=
      (show Tendsto Prod.snd (𝓝 (param a p q, f, h)) (𝓝 (f, h)) from continuous_snd.continuousAt).eventually
        (h₁.and (show ∀ᶠ s in 𝓝 (f, h), s ∈ U from hU))
    filter_upwards [ht (image_mem_map (m := mapping) hb), hbc, ha.eventually (lt_mem_nhds e.ha)] with i hi hbc' ha'
    obtain ⟨x, ⟨⟨h₃, h₄⟩, h₅⟩, hh⟩ := hi
    have he := fromMap ha' hbc'.1 hbc'.2 h₃ h₄ hh
    exact ⟨he.hit, he.pick.symm ▸ h₅⟩
  exact ⟨(hu univ univ_mem).mono fun _ h' => h'.1, tendsto_iff_forall_eventually_mem.mpr
    fun U hU => (hu U hU).mono fun _ h' => h'.2⟩
end

/-! ## Closure along bounded sequences -/

section
variable {a p q : ℝ} {f h : J}

lemma cInv {r : R} (hr : IsUnit r) : ContinuousAt Ring.inverse r := by
  obtain ⟨s, rfl⟩ := hr
  exact (hasFDerivAt_ringInverse (𝕜 := ℝ) s).continuousAt

lemma rhsT (ha : 0 < a) (hf : Pos f) (hh : Pos h) {ι : Type} {l : Filter ι}
    {A B : ι → ℝ} {F W : ι → J} (ta : Tendsto A l (𝓝 a)) (tb : Tendsto B l (𝓝 p))
    (tf : Tendsto F l (𝓝 f)) (tw : Tendsto W l (𝓝 h)) :
    Tendsto (fun n => rhs (A n) (B n) (F n) (W n)) l (𝓝 (rhs a p f h)) := by
  have tt := tf.fst_nhds.add tw.fst_nhds
  have tx := tf.snd_nhds.fst_nhds
  have ty := tf.snd_nhds.snd_nhds
  exact (tb.smul tt).sub (((((ta.inv₀ ha.ne').pow 2).smul (tx.mul tx)).add
    ((ta.pow 2).smul (ty.mul ty))).mul ((cInv (unitT hf hh)).tendsto.comp tt))

variable {A B C : ℕ → ℝ} {F W : ℕ → J}

lemma tHalf (ha : 0 < a) (hf : Pos f) (hh : Pos h) (ta : Tendsto A atTop (𝓝 a))
    (tb : Tendsto B atTop (𝓝 p)) (tf : Tendsto F atTop (𝓝 f)) (tw : Tendsto W atTop (𝓝 h))
    (he : ∀ᶠ n in atTop, Eqn (A n) (B n) (C n) (F n) (W n)) : Half a p f h := by
  have hc : Continuous (fun s : Op × R => s.1 s.2) := continuous_fst.clm_apply continuous_snd
  have ht := hc.continuousAt.tendsto.comp (((pcont ha).tendsto.comp ta).prodMk_nhds (rhsT ha hf hh ta tb tf tw))
  have form : f = jo 1 + P a (rhs a p f h) := tendsto_nhds_unique tf
    ((tendsto_const_nhds.add ht).congr' (he.mono (fun n en => en.form.symm)))
  exact formHalf ha (ge_of_tendsto tb (he.mono fun _ en => en.l.par)) hf
    (by rw [← sub_add_eq_sub_sub, form.symm, sub_self])

lemma tEqn (ha : 0 < a) (ta : Tendsto A atTop (𝓝 a))
    (tb : Tendsto B atTop (𝓝 p)) (tc : Tendsto C atTop (𝓝 q))
    (tf : Tendsto F atTop (𝓝 f)) (tw : Tendsto W atTop (𝓝 h))
    (he : ∀ᶠ n in atTop, Eqn (A n) (B n) (C n) (F n) (W n)) : Eqn a p q f h := by
  have hf : Pos f := fun z => zero_lt_one.trans_le <| ge_of_tendsto
    (cjv.continuousAt.tendsto.comp (tf.prodMk_nhds (tendsto_const_nhds (x := z))))
    (he.mono fun _ en => en.one z)
  have hh : Pos h := fun z => zero_lt_one.trans_le <| ge_of_tendsto
    (cjv.continuousAt.tendsto.comp (tw.prodMk_nhds (tendsto_const_nhds (x := z))))
    (he.mono fun _ en => en.flip.one z)
  exact ⟨ha, tHalf ha hf hh ta tb tf tw he, tHalf ha hh hf ta tc tw tf (he.mono fun _ en => en.flip)⟩
end

section
def boundR (C : ℝ) := C*C+(C^2*(bound C*bound C)+C^2*(bound C*bound C))+1

lemma brpos {C : ℝ} (hc : 0 < C) : 0 < boundR C := by unfold boundR bound; positivity

variable {a p q W : ℝ} {f h : J}

lemma rhsB (e : Eqn a p q f h) (ha : Scale a W) (hp : p ≤ W) (hq : q ≤ W)
    (ht : ∀ z ∈ K, T f h z ≤ W) : ‖rhs a p f h‖ + 1 ≤ boundR W := by
  have hw := e.ha.trans_le ha.2.1
  have hw' : 0 < bound W := by unfold bound; positivity
  have h1 : ‖f.1+h.1‖ ≤ W := normb hw.le fun z hz => by
    change |T f h z| ≤ _
    rw [abs_of_pos (tp e z)]
    exact ht z hz
  have h2 : ‖Ring.inverse (f.1+h.1)‖ ≤ 1 := normb zero_le_one fun z _ => by
    rw [evInv (unitT e.l.pos e.r.pos), show ev (f.1+h.1) z = T f h z from rfl,
      abs_of_pos (inv_pos.mpr (tp e z))]
    exact inv_le_one_of_one_le₀ ((e.one z).trans (le_add_of_nonneg_right (e.r.pos z).le))
  have h3 {b : ℝ} (hb : 0 < b) (hb' : b ≤ W) {v : R} (hv : ‖v‖ ≤ bound W) :
      ‖b^2 • (v*v)‖ ≤ W^2*(bound W*bound W) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ hb.le hb' 2) ((norm_mul_le ..).trans
      (mul_le_mul hv hv (norm_nonneg _) hw'.le)) (norm_nonneg _) (sq_nonneg _)
  have hg := (norm_snd_le f).trans (jetBound e ha hp hq ht)
  have h4 := (norm_add_le ..).trans (add_le_add
    (h3 (inv_pos.mpr e.ha) ha.2.2.1 ((norm_fst_le f.2).trans hg))
    (h3 e.ha ha.2.1 ((norm_snd_le f.2).trans hg)))
  unfold rhs boundR
  apply add_le_add_left
  apply (norm_sub_le ..).trans
  refine add_le_add ?_ ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans h4))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg e.l.par]
  exact mul_le_mul hp h1 (norm_nonneg _) hw.le
end

section
lemma closeEq {a p q M : ℝ} {A B C : ℕ → ℝ} {F U : ℕ → J}
    (ha : 0 < a) (ta : Tendsto A atTop (𝓝 a))
    (tb : Tendsto B atTop (𝓝 p)) (tc : Tendsto C atTop (𝓝 q)) (hM : 0 ≤ M)
    (he : ∀ᶠ n in atTop, Eqn (A n) (B n) (C n) (F n) (U n) ∧ avg (rootT (F n) (U n)) ≤ M) :
    Hit a p q := by
  obtain ⟨b, hb, hc⟩ := scNear ha
  let L := max b (p+q+1)
  have hl := le_max_left b (p+q+1)
  have hL : 0 < L := (ha.trans_le hb.2.1).trans_le hl
  obtain ⟨D, hD, H⟩ := height hL hM
  let W := max L D
  have hw : 0 < W := hL.trans_le (le_max_left ..)
  let Z := ballJ (container W (boundR W))
  have cp : IsCompact Z := ballJcp (by have := brpos hw; unfold container; positivity)
  let S := (fun x : J => jo 1+x) '' Z
  have cs : IsCompact S := cp.image (continuous_const.add continuous_id)
  have h1 : ∀ᶠ n in atTop, (F n, U n) ∈ S ×ˢ S := by
    filter_upwards [he, ta.eventually hc, (tb.add tc).eventually
      (gt_mem_nhds (show p+q < p+q+1 by linarith))] with n hn hn' hbc
    have l : Scale (A n) L := ⟨hn'.1, hn'.2.1.trans hl,
      hn'.2.2.1.trans hl, hn'.2.2.2.trans hl⟩
    have bc : B n+C n ≤ L := (le_of_lt hbc).trans (le_max_right ..)
    have lw : L ≤ W := le_max_left ..
    have w : Scale (A n) W := ⟨l.1, l.2.1.trans lw, l.2.2.1.trans lw, l.2.2.2.trans lw⟩
    have ht (z) (hz : z ∈ K) : T (F n) (U n) z ≤ W :=
      (H hn.1 l bc hn.2 z hz).trans (le_max_right ..)
    have h2 : B n ≤ W := (le_add_of_nonneg_right hn.1.r.par).trans (bc.trans lw)
    have h3 : C n ≤ W := (le_add_of_nonneg_left hn.1.l.par).trans (bc.trans lw)
    exact ⟨⟨_, pk w (brpos hw) (rhsB hn.1 w h2 h3 ht), hn.1.form.symm⟩,
      ⟨_, pk w (brpos hw) (rhsB hn.1.flip w h3 h2 (by rw [ts]; exact ht)), hn.1.flip.form.symm⟩⟩
  obtain ⟨s, _, k, hk, ht⟩ := (cs.prod cs).tendsto_subseq' h1.frequently
  exact ⟨s, tEqn ha (ta.comp hk.tendsto_atTop) (tb.comp hk.tendsto_atTop) (tc.comp hk.tendsto_atTop)
    ht.fst_nhds ht.snd_nhds ((hk.tendsto_atTop.eventually he).mono fun _ hn => hn.1)⟩
end

/-! ## Continuation on an interval -/

section
/- Take the infimum of the set of missing parameters. The a priori bound
and compactness give a solution at this point. Local deformation then
excludes an approaching sequence of missing parameters. -/
lemma walk {l r M : ℝ} {A B C : ℝ → ℝ} (hl : l ≤ r)
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (hp : ∀ t ∈ Icc l r, 0 < A t ∧ 0 ≤ B t ∧ 0 ≤ C t)
    (hs : Hit (A l) (B l) (C l)) (hM : 0 ≤ M)
    (bound' : ∀ t ∈ Icc l r, (∀ y ∈ Icc l t, Hit (A y) (B y) (C y)) →
      ∀ {f h : J}, Eqn (A t) (B t) (C t) f h → avg (rootT f h) ≤ M) :
    Hit (A r) (B r) (C r) := by
  by_contra h
  let S := {x ∈ Icc l r | ¬ Hit (A x) (B x) (C x)}
  have h1 : S.Nonempty := ⟨r, ⟨hl, le_rfl⟩, h⟩
  have h2 : BddBelow S := ⟨l, fun _ h' => h'.1.1⟩
  let t := sInf S
  have ht : t ∈ closure S := csInf_mem_closure h1 h2
  have hi : t ∈ Icc l r := closure_minimal (fun _ hx => hx.1) isClosed_Icc ht
  have h3 : Hit (A t) (B t) (C t) := by
    rcases hi.1.eq_or_lt with ht'|ht'
    · rwa [← ht']
    obtain ⟨y, hy, ty⟩ := mem_closure_iff_seq_limit.mp
      (show t ∈ closure (Ico l t) by rw [closure_Ico ht'.ne]; exact ⟨ht'.le, le_rfl⟩)
    let w := fun n => pick (A (y n)) (B (y n)) (C (y n))
    apply closeEq (F := fun n => (w n).1) (U := fun n => (w n).2) (hp t hi).1
      (ca.continuousAt.tendsto.comp ty) (cb.continuousAt.tendsto.comp ty)
      (cc.continuousAt.tendsto.comp ty) hM
    refine Eventually.of_forall fun n => ?_
    have h4 (x) (hx : x ∈ Icc l (y n)) : Hit (A x) (B x) (C x) := by
      by_contra hk
      have hh := hx.2.trans_lt (hy n).2
      exact hh.not_ge (csInf_le h2 (show x ∈ S from ⟨⟨hx.1, hh.le.trans hi.2⟩, hk⟩))
    have ee := (h4 _ ⟨(hy n).1, le_rfl⟩).eqn
    exact ⟨ee, bound' _ ⟨(hy n).1, (hy n).2.le.trans hi.2⟩ h4 ee⟩
  obtain ⟨y, hy, ty⟩ := mem_closure_iff_seq_limit.mp ht
  have ee := deform h3.eqn (ca.continuousAt.tendsto.comp ty)
    (cb.continuousAt.tendsto.comp ty) (cc.continuousAt.tendsto.comp ty)
    (Eventually.of_forall fun n => (hp _ (hy n).1).2)
  obtain ⟨n, hn⟩ := ee.1.exists
  exact (hy n).2 hn
end

/-! ## Recovering the solution class from interior contacts -/

section
def liftJ (u : V) (G : Plane → Plane) (cu : Continuous u) (cg' : Continuous G) : J :=
  (onK u cu.continuousOn, onK _ cg'.fst.continuousOn, onK _ cg'.snd.continuousOn)

lemma liftV {u : V} {G : Plane → Plane} {cu : Continuous u} {cg' : Continuous G}
    {z} (hz : z ∈ K) : jv (liftJ u G cu cg') z = u z := congrArg u (cke hz)

lemma liftG {u : V} {G : Plane → Plane} {cu : Continuous u} {cg' : Continuous G}
    {z} (hz : z ∈ K) : jg (liftJ u G cu cg') z = G z := congrArg G (cke hz)

lemma Touch.congr {a : ℝ} {z : Plane} {u v : V} {g : Plane} {d : ℝ}
    (t : Touch a z u g d) (h : u =ᶠ[𝓝 z] v) : Touch a z v g d := by
  obtain ⟨s, hs, ⟨U, hU, H⟩, hg, hd⟩ := t
  exact ⟨s, hs, ⟨U ∩ {x | u x=v x}, inter_mem hU h, fun x hx => by rw [← hx.2]; exact H x hx.1⟩, hg, hd⟩

variable {a b p q : ℝ} {f h : J} {g : R}

lemma recover (ha : 0 < a) (hb : Bd (jv f) b)
    (t : ∀ z ∈ Q, Touch a z (jv f) (jg f z) (-ev g z)) : Sol a b f g := by
  let F := jo b+P a g
  have s : Sol a b F g := by simpa [F] using (Sol.const a b).add (ps ha g)
  have hv : f.1 = F.1 := by
    apply ext
    intro z hz
    exact le_antisymm
      (sub_nonpos.mp (maxP ha ((cv f).sub (cv F))
        (fun y hy => ⟨_, _, (t y hy).sub (s.touch hy), by simp⟩)
        (fun y hy => by rw [Pi.sub_apply, hb _ hy, s.bd hy]; simp) z hz))
      (sub_nonpos.mp (maxP ha ((cv F).sub (cv f))
        (fun y hy => ⟨_, _, (s.touch hy).sub (t y hy), by simp⟩)
        (fun y hy => by rw [Pi.sub_apply, s.bd hy, hb _ hy]; simp) z hz))
  have hg (z) (hz : z ∈ Q) : jg f z = jg F z := by
    have hm : IsLocalMax (fun x => jv f x-jv F x) z := by simp [jv, hv, IsLocalMax, IsMaxFilter]
    exact sub_eq_zero.mp (((t z hz).sub (s.touch hz)).max hm).1
  have he : f = F := Prod.ext hv (Prod.ext (extQ fun _ hz => congrArg Prod.fst (hg _ hz))
    (extQ fun _ hz => congrArg Prod.snd (hg _ hz)))
  rwa [he]

lemma readHalf (ha : 0 < a) (hp : 0 ≤ p) (hf : ∀ z ∈ K, 1 ≤ jv f z) (hh : ∀ z ∈ K, 1 ≤ jv h z)
    (hb : Bd (jv f) 1)
    (t : ∀ z ∈ Q, Touch a z (jv f) (jg f z) (H a (jg f z) (jg f z)/T f h z-p*T f h z)) :
    Half a p f h := by
  have h1 : Pos f := fun z => zero_lt_one.trans_le (onall hf z)
  have h2 : Pos h := fun z => zero_lt_one.trans_le (onall hh z)
  refine ⟨hp, h1, recover ha hb ?_⟩
  intro z hz
  rw [rhsE h1 h2, neg_sub]
  exact t z hz
end

section
lemma expL {u : V} (h : Sm u) (a : ℝ) (z : Plane) :
    L a (fun x => Real.exp (u x)) z = Real.exp (u z)*(L a u z+H a (gg u z) (gg u z)) := by
  simp only [L, H, gg, dx, dy, dExp h, dMul h.exp (sdp h _)]
  ring

lemma Touch.exp {a d : ℝ} {u : V} {z g : Plane} (t : Touch a z u g d) :
    Touch a z (fun x => Real.exp (u x)) (Real.exp (u z) • g) (Real.exp (u z)*(d+H a g g)) := by
  obtain ⟨v, hv, ⟨U, hU, tv⟩, gv, lv⟩ := t
  refine ⟨fun n x => Real.exp (v n x), fun n => (hv n).exp, ⟨U, hU, ?_⟩, ?_, ?_⟩
  · exact fun x hx _ hk _ hw => (tv x hx _ hk _ hw).rexp
  · intro k hk w hw
    apply (((tv z (mem_of_mem_nhds hU) k hk w hw).rexp).smul (gv k hk w hw)).congr
    intro n
    simp only [gg, dx, dy, dExp (hv _)]
    rfl
  intro k hk w hw
  simp only [expL (hv _)]
  have hc : Continuous (fun y => H a y y) := by unfold H; fun_prop
  exact ((tv z (mem_of_mem_nhds hU) k hk w hw).rexp).mul
    ((lv k hk w hw).add (hc.continuousAt.tendsto.comp (gv k hk w hw)))

lemma touchC (a c : ℝ) (z : Plane) : Touch a z (fun _ => c) 0 0 := by
  have h := touchS a z (f := fun _ => c) contDiff_const
  simp only [lC, gg, dx, dy, dC] at h; exact h

lemma solC {a : ℝ} {f : J} : Half a 0 (jo 1) f := by
  have h : rhs a 0 (jo 1) f = 0 := by simp [rhs, jo, dotR]
  exact ⟨le_rfl, fun _ => zero_lt_one, by rw [h]; exact Sol.const _ _⟩
end

/-! ## A solution when one parameter vanishes -/

section
lemma base {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) : Hit a p 0 := by
  let w := P a 1
  let r := fun z => Real.exp (p*jv w z)
  let u := fun z => 2*r z-1
  let G := fun z => (2:ℝ) • (r z • (p • jg w z)) - (0:Plane)
  have cr' : Continuous r := (continuous_const.mul (cv w)).rexp
  have cu : Continuous u := (continuous_const.mul cr').sub continuous_const
  have cg' : Continuous G :=
    ((cr'.smul ((cg w).const_smul p)).const_smul (2:ℝ)).sub (continuous_const (y := (0:Plane)))
  let f := liftJ u G cu cg'
  have fv (z) (hz : z ∈ K) : jv f z = u z := liftV (cu := cu) (cg' := cg') hz
  have one (z) (hz : z ∈ K) : 1 ≤ jv f z := by
    have h1 : 0 ≤ jv w z := pn ha (fun _ _ => zero_le_one) z hz
    have h2 := Real.one_le_exp (mul_nonneg hp h1)
    rw [fv z hz]; unfold u r; linarith
  refine ⟨(f, jo 1), ha, readHalf ha hp one (fun _ _ => le_refl _) ?_ ?_, solC⟩
  · intro z hz
    rw [fv z hz.1]
    unfold u r w
    rw [(ps ha 1).bd hz]; norm_num
  intro z hz
  have t := ((((ps ha 1).touch hz).sc p).exp.sc 2).sub (touchC a 1 z)
  have tc : u =ᶠ[𝓝 z] jv f := (show ∀ᶠ y in 𝓝 z, y ∈ K from qnh hz).mono (fun y hy => (fv y hy).symm)
  have hg : jg f z = G z := liftG (cu := cu) (cg' := cg') (qk hz)
  rw [hg, T, fv z (qk hz), jov, sub_add_cancel]
  convert t.congr tc using 1
  change H a (G z) (G z)/(2*r z)-p*(2*r z) =
    2*(r z*(p*(-1)+H a (p • jg w z) (p • jg w z)))-0
  have hr : 0 < r z := Real.exp_pos _
  simp only [G, sub_zero, H, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp; ring
end

/-! ## Exchange of the two coordinate directions -/

section
def sw (f : J) := liftJ (jv f ∘ Prod.swap) (Prod.swap ∘ jg f ∘ Prod.swap)
  ((cv f).comp continuous_swap) (continuous_swap.comp ((cg f).comp continuous_swap))

lemma swv (f : J) {z} (hz : z ∈ K) : jv (sw f) z = jv f z.swap := by
  unfold sw jv liftJ
  exact congrArg (ev f.1 ∘ Prod.swap) (cke hz)

lemma swg (f : J) {z} (hz : z ∈ K) : jg (sw f) z = (jg f z.swap).swap := by
  exact congrArg (Prod.swap ∘ jg f ∘ Prod.swap) (cke hz)

lemma moveSwap (a : ℝ) : Move a⁻¹ a Prod.swap Prod.swap := by
  have h : Move a⁻¹ a Prod.swap (fun z => (1*z.2, 1*z.1)) :=
    moveS (by simp) (by simp) (contDiff_snd.prodMk contDiff_fst)
      (fun z t => by ext <;> simp [ax, ay]) (fun z t => by ext <;> simp [ax, ay])
  simp only [one_mul] at h; exact h

lemma swHalf {a p q : ℝ} {f h : J} (e : Eqn a p q f h) :
    Half a⁻¹ p (sw f) (sw h) := by
  refine readHalf (inv_pos.mpr e.ha) e.l.par (fun z hz => (swv f hz).symm ▸ e.one _)
    (fun z hz => (swv h hz).symm ▸ e.flip.one _) ?_ ?_
  · intro z hz
    rw [swv f hz.1]
    exact e.bd _ ⟨⟨hz.1.2, hz.1.1⟩, fun k => hz.2 ⟨k.2, k.1⟩⟩
  intro z hz
  have h1 := (moveSwap a).touch (z := z) (e.touch (show z.swap ∈ Q from ⟨hz.2, hz.1⟩))
  rw [swg f (qk hz), (moveSwap a).n, T, swv f (qk hz), swv h (qk hz)]
  apply h1.congr
  filter_upwards [qnh hz] with y hy using (swv f hy).symm

lemma Hit.inv {a p q : ℝ} (h : Hit a p q) : Hit a⁻¹ p q :=
  Eqn.hit ⟨inv_pos.mpr h.eqn.ha, swHalf h.eqn, swHalf h.eqn.flip⟩
end

/-! ## Reflections and derivatives at the sides -/

section
variable {a p q : ℝ} {f h : J} {F M : Plane → Plane}

lemma mirror (e : Eqn a p q f h) (m : Move a a F M)
    {w : V} (cw : Continuous w) (fix : ∀ z, w z = 0 → F z = z)
    (hi : ∀ z, F z ∈ Q → 0 < w z → z ∈ Q)
    (z) (hz : z ∈ K) (hf : F z ∈ K) (hw : 0 ≤ w z) :
    jv f (F z) ≤ jv f z := by
  let D := (K ∩ F ⁻¹' K) ∩ {z | 0 ≤ w z}
  have c := m.sm.continuous
  have hd : IsCompact D := (kcp.inter_right (kcp.isClosed.preimage c)).inter_right
    (isClosed_le continuous_const cw)
  have hh := compare e ((cv f).comp c) ((cv h).comp c) (b := 1) hd
    (fun _ hz' => hz'.1.1) (by
      rintro x ⟨⟨hx, hx'⟩, h'⟩
      change 0 ≤ w x at h'
      rcases h'.eq_or_lt with he|he
      · exact .inl (by simp only [Function.comp_apply, fix x he.symm, one_mul, le_refl, and_self])
      by_cases hq : F x ∈ Q
      · have hd' : D ∈ 𝓝 x :=
          inter_mem (inter_mem (qnh (hi x hq he)) (c.continuousAt.preimage_mem_nhds (qnh hq)))
            (cw.continuousAt.eventually (le_mem_nhds he))
        exact .inr ⟨hd', m.lin e hq, m.lin e.flip hq⟩
      exact .inl (by
        simp only [Function.comp_apply, e.bd _ ⟨hx', hq⟩, e.flip.bd _ ⟨hx', hq⟩, one_mul]
        exact ⟨e.one _, e.flip.one _⟩)) z ⟨⟨hz, hf⟩, hw⟩
  simpa only [one_mul, Function.comp_apply] using hh.1

lemma symmetry (e : Eqn a p q f h) (m : Move a a F M)
    (hk : MapsTo F K K) (hi : MapsTo F Q Q) (inv : Function.Involutive F)
    (z) (hz : z ∈ K) : jg f z = M (jg f (F z)) := by
  have le (y) (hy : y ∈ K) : jv f (F y) ≤ jv f y := mirror e m
    (w := fun _ => 1) continuous_const (by intro p hp; norm_num at hp)
    (fun p h _ => inv p ▸ hi h) y hy (hk hy) zero_le_one
  have eq (y) (hy : y ∈ K) : jv f y = jv f (F y) :=
    le_antisymm (by simpa only [inv y] using le (F y) (hk hy)) (le y hy)
  have hc : Continuous (fun p => M (jg f (F p))) := m.c.comp ((cg f).comp m.sm.continuous)
  have h1 : EqOn (jg f) (fun p => M (jg f (F p))) Q := by
    intro x hx
    have hm : IsLocalMax (fun y => jv f y-(jv f ∘ F) y) x := by
      filter_upwards [qnh hx] with y hy
      simp only [Function.comp_apply, eq y hy, eq x (qk hx), sub_self, le_refl]
    exact sub_eq_zero.mp (((e.touch hx).sub (m.touch (z := x) (e.touch (hi hx)))).max hm).1
  exact h1.closure (cg f) hc (show z ∈ closure Q by rwa [qcl])
end

section
variable {a p q : ℝ} {f h : J}

lemma Eqn.rx (e : Eqn a p q f h) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    jg f (x, y) = (-(jg f (-x, y)).1, (jg f (-x, y)).2) := by
  let F := fun z : Plane => (-z.1, z.2)
  have m : Move a a F (fun v => (-1*v.1, 1*v.2)) :=
    moveD (by norm_num) (by norm_num) (by unfold F; fun_prop)
      (fun z t => by ext <;> simp [F, ax]; ring) (fun z t => by ext <;> simp [F, ay])
  have h1 : MapsTo F K K := fun z hz => ⟨by
    change -z.1 ∈ I; constructor <;> linarith [hz.1.1, hz.1.2], hz.2⟩
  have h2 : MapsTo F Q Q := fun z hz => ⟨by
    change -z.1 ∈ o; constructor <;> linarith [hz.1.1, hz.1.2], hz.2⟩
  simpa [F] using symmetry e m h1 h2 (fun z => by simp [F]) (x, y) ⟨hx, hy⟩

lemma Eqn.ry (e : Eqn a p q f h) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    jg f (x, y) = ((jg f (x, -y)).1, -(jg f (x, -y)).2) := by
  let F := fun z : Plane => (z.1, -z.2)
  have m : Move a a F (fun v => (1*v.1, -1*v.2)) :=
    moveD (by norm_num) (by norm_num) (by unfold F; fun_prop)
      (fun z t => by ext <;> simp [F, ax]) (fun z t => by ext <;> simp [F, ay]; ring)
  have h1 : MapsTo F K K := fun z hz => ⟨hz.1, by
    change -z.2 ∈ I; constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have h2 : MapsTo F Q Q := fun z hz => ⟨hz.1, by
    change -z.2 ∈ o; constructor <;> linarith [hz.2.1, hz.2.2]⟩
  simpa [F] using symmetry e m h1 h2 (fun z => by simp [F]) (x, y) ⟨hx, hy⟩

def gx (f : J) (t : ℝ) := (jg f (-1/2, t)).1

def gy (f : J) (t : ℝ) := (jg f (t, -1/2)).2

lemma Eqn.slope (e : Eqn a p q f h) {z} (hz : z ∈ K) (d : Plane)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), z+t • d ∈ K) :
    Tendsto (fun t : ℝ => (jv f (z+t • d)-jv f z)/t) (𝓝[>] (0:ℝ)) (𝓝 (pr d (jg f z))) := by
  apply jslope e.l.s hz d (l := 𝓝[>] (0:ℝ)) nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h] with t ht h' using ⟨ne_of_gt ht, h'⟩

lemma posI : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
end

section
variable {a p q t : ℝ} {f h : J}

lemma xIn (ht : t ∈ I) {s : ℝ} (hs : 0 < s ∧ s < 1) : (-1/2, t)+s • ax ∈ K := by
  simp only [ki, ax, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> [linarith [hs.1]; exact ⟨by linarith [hs.2], by simpa [I] using ht⟩]

lemma yIn (ht : t ∈ I) {s : ℝ} (hs : 0 < s ∧ s < 1) : (t, -1/2)+s • ay ∈ K := by
  simp only [ki, ay, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
  exact ⟨ht.1, ht.2, by linarith [hs.1], by linarith [hs.2]⟩

lemma Eqn.gx0 (e : Eqn a p q f h) (ht : t ∈ I) : 0 ≤ gx f t := by
  have h := e.slope (xL ht).1 ax (posI.mono fun _ => xIn ht)
  have he : 0 ≤ pr ax (jg f (-1/2, t)) := by
    apply ge_of_tendsto h
    filter_upwards [posI] with s hs
    rw [e.bd _ (xL ht)]
    exact div_nonneg (sub_nonneg.mpr (e.one _)) hs.1.le
  simpa [pr, gx, ax] using he

lemma Eqn.gy0 (e : Eqn a p q f h) (ht : t ∈ I) : 0 ≤ gy f t := by
  have h := e.slope (yL ht).1 ay (posI.mono fun _ => yIn ht)
  have he : 0 ≤ pr ay (jg f (t, -1/2)) := by
    apply ge_of_tendsto h
    filter_upwards [posI] with s hs
    rw [e.bd _ (yL ht)]
    exact div_nonneg (sub_nonneg.mpr (e.one _)) hs.1.le
  simpa [pr, gy, ay] using he

lemma Eqn.tangent (e : Eqn a p q f h) {z} (hz : z ∈ K \ Q) {d : Plane}
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), z+s • d ∈ K \ Q) : pr d (jg f z) = 0 := by
  apply tendsto_nhds_unique (e.slope hz.1 d (h.mono fun _ hs => hs.1))
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with s hs
  rw [e.bd _ hz, e.bd _ hs, sub_self, zero_div]

lemma incI (ht : t ∈ o) : ∀ᶠ s in 𝓝[>] (0:ℝ), t+s ∈ I := by
  have c : Continuous (fun s => t+s) := continuous_const.add continuous_id
  exact mem_nhdsWithin_of_mem_nhds <| c.continuousAt.eventually
    (Icc_mem_nhds (by simpa using ht.1 : -(1:ℝ)/2 < t+0) (by simpa using ht.2 : t+0 < 1/2))

lemma Eqn.xside (e : Eqn a p q f h) (ht : t ∈ o) :
    jg f (-1/2, t) = (gx f t, 0) ∧ jg f (1/2, t) = (-gx f t, 0) := by
  have ht' := Ioo_subset_Icc_self ht
  have h := e.tangent (xL ht') (d := ay) (by
    filter_upwards [incI ht] with s hs; simpa [ay] using xL hs)
  simp [pr] at h
  have he : jg f (-1/2, t) = (gx f t, 0) := Prod.ext rfl h
  exact ⟨he, by rw [e.rx ib ht', ← neg_div, he]⟩

lemma Eqn.yside (e : Eqn a p q f h) (ht : t ∈ o) :
    jg f (t, -1/2) = (0, gy f t) ∧ jg f (t, 1/2) = (0, -gy f t) := by
  have ht' := Ioo_subset_Icc_self ht
  have h := e.tangent (yL ht') (d := ax) (by
    filter_upwards [incI ht] with s hs; simpa [ax] using yL hs)
  simp [pr] at h
  have he : jg f (t, -1/2) = (0, gy f t) := Prod.ext h rfl
  exact ⟨he, by rw [e.ry ht' ib, ← neg_div, he]⟩
end

/-! ## Monotonicity by moving planes -/

section
variable {a p q : ℝ} {f h : J}

lemma horizontal (e : Eqn a p q f h) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hle : s ≤ t) (ht0 : t ≤ 0) {y : ℝ} (hy : y ∈ I) : jv f (s, y) ≤ jv f (t, y) := by
  let F := fun z : Plane => (s+t-z.1, z.2)
  let w := fun z : Plane => 2*z.1-s-t
  have m : Move a a F (fun v => (-1*v.1, 1*v.2)) :=
    moveD (by norm_num) (by norm_num) (by unfold F; fun_prop)
      (fun z u => by ext <;> simp [F, ax]; ring) (fun z u => by ext <;> simp [F, ay])
  have eq : F (t, y)=(s, y) := by simp [F]
  have hm := mirror e m (w := w) (by unfold w; fun_prop) (by
    intro z hz
    unfold F; unfold w at hz
    exact Prod.ext (by dsimp; linarith) rfl) (by
    intro z hz hw
    rw [qi] at hz ⊢
    simp only [F] at hz
    unfold w at hw
    exact ⟨by linarith [hz.1], by linarith [hz.1], hz.2.2⟩)
    (t, y) ⟨ht, hy⟩ (by rw [eq]; exact ⟨hs, hy⟩) (by dsimp [w]; linarith)
  rwa [eq] at hm

lemma gyMono (e : Eqn a p q f h) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hle : s ≤ t) (ht0 : t ≤ 0) : gy f s ≤ gy f t := by
  have hh : pr ay (jg f (s, -1/2)) ≤ pr ay (jg f (t, -1/2)) := by
    apply le_of_tendsto_of_tendsto (e.slope (yL hs).1 ay (posI.mono fun _ => yIn hs))
      (e.slope (yL ht).1 ay (posI.mono fun _ => yIn ht))
    filter_upwards [posI] with r hr
    rw [e.bd _ (yL hs), e.bd _ (yL ht)]
    apply div_le_div_of_nonneg_right _ hr.1.le
    apply sub_le_sub_right
    simpa [ay] using horizontal e hs ht hle ht0 (yIn ht hr).2
  simpa [pr, ay, gy] using hh
end

/-! ## Reflection across the diagonal of a corner square -/

section
def twist (k : ℝ) (z : Plane) := ((z.2+1/2)/k-1/2, k*(z.1+1/2)-1/2)

def cut (k : ℝ) (z : Plane) := k*(z.1+1/2)-(z.2+1/2)

lemma moveT {a : ℝ} (ha : 0 < a) :
    Move a a (twist (a^2)) (fun z => (a^2*z.2, (a^2)⁻¹*z.1)) := by
  apply moveS (by field_simp) (by field_simp) (by unfold twist; fun_prop)
  · intro z s; ext <;> simp [twist, ax, ay]; ring
  · intro z s; ext <;> simp [twist, ax, ay]; ring

lemma diagIn {k : ℝ} (hk : 1 ≤ k) (z : Plane) (h : twist k z ∈ Q) (hc : 0 < cut k z) :
    z ∈ Q := by
  have hp : 0 < k := by linarith
  rw [qi] at h ⊢
  simp only [twist] at h
  unfold cut at hc
  have hy : -1/2 < z.2 := by
    have hh : 0 < (z.2+1/2)/k := by linarith [h.1]
    rw [lt_div_iff₀ hp] at hh
    linarith
  exact ⟨by nlinarith [h.2.2.1], by nlinarith [h.2.2.2], hy, by linarith [h.2.2.2]⟩

lemma diagFix {k : ℝ} (hk : 0 < k) (z : Plane) (h : cut k z = 0) : twist k z = z := by
  unfold cut at h
  ext <;> simp only [twist]
  · rw [sub_eq_iff_eq_add, div_eq_iff hk.ne']; linarith
  · linarith

variable {a p q t : ℝ} {f h : J}

lemma diagonal (e : Eqn a p q f h) (ha : 1 ≤ a) (ht : t ∈ o)
    {s : ℝ} (hs : s ∈ I) (he : a^2*(s+1/2)=t+1/2) : (a^2)⁻¹*gx f t ≤ gy f s := by
  have hk : 1 ≤ a^2 := one_le_pow₀ ha
  have hp := e.ha
  let d : Plane := ((a^2)⁻¹, 0)
  let x : Plane := (-1/2, t)
  let y : Plane := (s, -1/2)
  have ht' := Ioo_subset_Icc_self ht
  have heq (r : ℝ) : twist (a^2) (y+r • ay) = x+r • d := by
    ext <;> simp [twist, y, x, d, ay] <;> first | (ring; done) | linarith
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • d ∈ K := by
    filter_upwards [posI] with r hr
    have h2 : r*(a^2)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith [hr.2]
    have h0 := hr.1
    simp only [ki, x, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith, ht'.1, ht'.2⟩
  have h2 : pr d (jg f x) ≤ pr ay (jg f y) := by
    apply le_of_tendsto_of_tendsto (e.slope (xL ht').1 d h1) (e.slope (yL hs).1 ay (posI.mono fun _ => yIn hs))
    filter_upwards [posI, h1, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < t+1/2 by linarith [ht.1]))] with r hr hx h'
    rw [e.bd _ (xL ht'), e.bd _ (yL hs)]
    apply div_le_div_of_nonneg_right _ hr.1.le
    apply sub_le_sub_right
    rw [← heq r]
    apply mirror e (moveT hp) (w := cut (a^2)) (by unfold cut; fun_prop) (diagFix (by positivity))
      (diagIn hk) _ (yIn hs hr) (by rwa [heq])
    change r < t+1/2 at h'
    simp [cut, ay]; linarith
  simpa [d, x, y, gx, gy, pr, ay] using h2
end

/-! ## Comparison of inward derivatives on the two kinds of sides -/

section
variable {a p q t : ℝ} {f h : J}

/- The matched points have the same fractional distance along their sides.
First compare the derivatives at equal physical distance from the corner
by diagonal reflection. Then move along the long side by reflection about
a vertical line. In square coordinates these two steps pass through s. -/
lemma sideHalf (e : Eqn a p q f h) (ha : 1 ≤ a) (ht : t ∈ o) (ht0 : t ≤ 0) :
    a⁻¹*gx f t ≤ a*gy f t := by
  let s := (t+1/2)/a^2-1/2
  have h1 : 0 < t+1/2 := by linarith [ht.1]
  have h2 : 1 ≤ a^2 := one_le_pow₀ ha
  have hp := e.ha
  have h3 : s ≤ t := by
    unfold s
    rw [sub_le_iff_le_add]
    exact div_le_self h1.le h2
  have hs : s ∈ I := ⟨by unfold s; linarith [show 0 < (t+1/2)/a^2 by positivity],
    h3.trans ht.2.le⟩
  have he : a^2*(s+1/2)=t+1/2 := by unfold s; rw [sub_add_cancel]; field_simp
  have h4 := (diagonal e ha ht hs he).trans (gyMono e hs (Ioo_subset_Icc_self ht) h3 ht0)
  rw [inv_mul_le_iff₀ (by positivity : 0 < a^2)] at h4
  rw [inv_mul_le_iff₀ hp, ← mul_assoc, ← sq]; exact h4

lemma sideOrder (e : Eqn a p q f h) (ha : 1 ≤ a) (ht : t ∈ o) :
    a⁻¹*gx f t ≤ a*gy f t := by
  rcases le_total t 0 with h'|h'
  · exact sideHalf e ha ht h'
  have hi := Ioo_subset_Icc_self ht
  have he : -t ∈ o := by constructor <;> linarith [ht.1, ht.2]
  have hx : gx f t = gx f (-t) := by have v := congrArg Prod.fst (e.ry ia hi); exact v
  have hy : gy f t = gy f (-t) := by have v := congrArg Prod.snd (e.rx hi ia); exact v
  rw [hx, hy]
  exact sideHalf e ha he (neg_nonpos.mpr h')

lemma sideProd (e : Eqn a p q f h) (ha : 1 ≤ a) (ht : t ∈ o) :
    a⁻¹^2*gx f t*gx h t ≤ a^2*gy f t*gy h t := by
  have hi := Ioo_subset_Icc_self ht
  have H := mul_le_mul (sideOrder e ha ht) (sideOrder e.flip ha ht)
    (mul_nonneg (inv_nonneg.mpr e.ha.le) (e.flip.gx0 hi)) (mul_nonneg e.ha.le (e.gy0 hi))
  linarith
end

/-! ## Divergence and the two components of the stress -/

section
abbrev VV := Plane → Plane

variable {u v w t : V} {U V' W Y : VV}

lemma divInt (hu : Gr u U) (hv : Gr v V') {f : V}
    (he : ∀ z ∈ Q, f z=(U z).1+(V' z).2) : avg f = fx u + fy v := by
  rw [aequal he, aadd (ac hu.cg.fst) (ac hv.cg.snd), ix hu.c.continuousOn hu.cg.fst.continuousOn hu.x,
    iy hv.c.continuousOn hv.cg.snd.continuousOn hv.y]

lemma gxGr : Gr Prod.fst (fun _ => ax) := by
  refine ⟨continuous_fst, continuous_const, ?_, ?_⟩
  · exact fun p _ => hasDerivAt_id' p.1
  · exact fun p _ => hasDerivAt_const _ _

lemma gyGr : Gr Prod.snd (fun _ => ay) :=
  ⟨continuous_snd, continuous_const, fun _ _ => hasDerivAt_const _ _, fun p _ => hasDerivAt_id' p.2⟩

lemma pot0 (h : Gr u U) {b : ℝ} (hb : Bd u b) :
    avg (fun z => z.1*(U z).1 - z.2*(U z).2) = 0 := by
  have hh := gxGr.mul (h.sub (grC b))
  have hv := (gyGr.mul (h.sub (grC b))).sc (-1)
  rw [divInt hh hv (by intro z _; simp [ax, ay]; ring), fx0 (b := 0) (by intro z hz; simp [hb z hz]),
    fy0 (b := 0) (by intro z hz; simp [hb z hz]), add_zero]

def diagR (a : ℝ) (u v : Plane) := a⁻¹^2*(u.1*v.1)-a^2*(u.2*v.2)

def cross (u v : Plane) := u.2*v.1+u.1*v.2

def StX (a : ℝ) (r s u v : ℝ) := u*r - a⁻¹^2*(v*s)

def StY (a : ℝ) (r s u v : ℝ) := a^2*(u*s)+v*r

def divR (a r s x y : ℝ) (G K' : Plane) (u v : ℝ) (U V' : Plane) :=
  (U.1+V'.2)*r + (a^2*U.2-a⁻¹^2*V'.1)*s +
   u*(x*K'.1+y*G.1) - v*(x*K'.2+y*G.2)
end

/-! ## Stress identities by smooth approximation -/

section
variable {u v f h : V} {U V' : VV}

def R0 (a : ℝ) (G H' : VV) := fun z => diagR a (G z) (H' z)

def S0 (G H' : VV) := fun z => cross (G z) (H' z)

def BX (a : ℝ) (G H' : VV) (u v : V) :=
  fun z => StX a (R0 a G H' z) (S0 G H' z) (u z) (v z)

def BY (a : ℝ) (G H' : VV) (u v : V) :=
  fun z => StY a (R0 a G H' z) (S0 G H' z) (u z) (v z)

def DR (a : ℝ) (G H' : VV) (x y u v : V) (U V' : VV) :=
  fun z => divR a (R0 a G H' z) (S0 G H' z) (x z) (y z) (G z) (H' z) (u z) (v z) (U z) (V' z)

lemma stress (a : ℝ) (hf : Sm f) (hh : Sm h) (hu : Gr u U) (hv : Gr v V') :
    avg (DR a (gg f) (gg h) (L a f) (L a h) u v U V') =
    fx (BX a (gg f) (gg h) u v) + fy (BY a (gg f) (gg h) u v) := by
  have f₁ := smgr (sdp hf ax)
  have f₂ := smgr (sdp hf ay)
  have h₁ := smgr (sdp hh ax)
  have h₂ := smgr (sdp hh ay)
  have r := ((f₁.mul h₁).sc (a⁻¹^2)).sub ((f₂.mul h₂).sc (a^2))
  have s := (f₂.mul h₁).add (f₁.mul h₂)
  refine divInt ((hu.mul r).sub ((hv.mul s).sc (a⁻¹^2))) (((hu.mul s).sc (a^2)).add (hv.mul r)) ?_
  intro z _
  simp only [DR, divR, R0, S0, diagR, cross, L, gg, dx, dy, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    dp2 hf ax ay, dp2 hh ax ay]
  ring
end

section
variable {u v : V} {U W : VV} {a b c : ℝ} {f h : J} {g k : R}

lemma pstress (s : Sol a b f g) (t : Sol a c h k) (hu : Gr u U) (hv : Gr v W) :
    avg (DR a (jg f) (jg h) (fun z => -ev g z) (fun z => -ev k z) u v U W) =
    fx (BX a (jg f) (jg h) u v) + fy (BY a (jg f) (jg h) u v) := by
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  have r := ((s.rx.mul t.rx).sc (a⁻¹^2)).sub ((s.ry.mul t.ry).sc (a^2))
  have d := (s.ry.mul t.rx).add (s.rx.mul t.ry)
  have x := ((fixed K hu.c).mul r).sub (((fixed K hv.c).mul d).sc (a⁻¹^2))
  have y := (((fixed K hu.c).mul d).sc (a^2)).add ((fixed K hv.c).mul r)
  have a₁ := ((fixed Q hu.cg.fst).add (fixed Q hv.cg.snd)).mul r.q
  have a₂ := (((fixed Q hu.cg.snd).sc (a^2)).sub ((fixed Q hv.cg.fst).sc (a⁻¹^2))).mul d.q
  have b₁ := (fixed Q hu.c).mul ((s.rl.mul t.rx.q).add (t.rl.mul s.rx.q))
  have b₂ := (fixed Q hv.c).mul ((s.rl.mul t.ry.q).add (t.rl.mul s.ry.q))
  exact tendsto_nhds_unique (((((a₁.add a₂).add b₁).sub b₂).avg).congr
    (fun n => stress a (s.sm n) (t.sm n) hu hv)) (x.fx.add y.fy)
end

/-! ## The sign of the shape derivative from the boundary integrals -/

section
lemma divAlg (a p q t : ℝ) (ht : 0 < t) (x G W : Plane) :
    divR a (diagR a G W) (cross G W)
      (-(p*t-H a G G/t)) (-(q*t-H a W W/t)) G W (x.1*t⁻¹) (x.2*t⁻¹)
      (t⁻¹ • ax+x.1 • ((-t⁻¹^2) • (G+W))) (t⁻¹ • ay+x.2 • ((-t⁻¹^2) • (G+W))) =
      2*(diagR a G W/t)-(x.1*(p • W+q • G).1-x.2*(p • W+q • G).2) := by
  simp only [divR, H, diagR, cross, ax, ay, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp; ring

variable {a p q : ℝ} {f h : J}

def signA (a : ℝ) (f h : J) (z) := diagR a (jg f z) (jg h z)/T f h z

def vert (f h : J) := fun z => z.1*(T f h z)⁻¹

def horiz (f h : J) := fun z => z.2*(T f h z)⁻¹

lemma ctSign (e : Eqn a p q f h) : Continuous (signA a f h) := by
  have c1 := (cg f).fst.mul (cg h).fst
  have c2 := (cg f).snd.mul (cg h).snd
  exact ((continuous_const.mul c1).sub (continuous_const.mul c2)).div (ct f h) fun z => (tp e z).ne'

lemma grT (e : Eqn a p q f h) : Gr (T f h) (fun z => jg f z+jg h z) := e.gr.add e.flip.gr

/- Contract the trace-free stress with the area-preserving dilation (x, -y).
The potential p h + q f has constant trace, so its contribution integrates
to zero. On each open side the tangential derivatives vanish. -/
lemma stressId (e : Eqn a p q f h) :
    2*avg (signA a f h) = fx (BX a (jg f) (jg h) (vert f h) (horiz f h)) +
    fy (BY a (jg f) (jg h) (vert f h) (horiz f h)) := by
  have h1 := (grT e).inv (fun z => (tp e z).ne')
  have H' := pstress e.l.s e.r.s (gxGr.mul h1) (gyGr.mul h1)
  have hg := (e.flip.gr.sc p).add (e.gr.sc q)
  have h2 := pot0 hg (b := p+q) (by intro z hz; simp only [e.bd _ hz, e.flip.bd _ hz]; ring)
  let W := fun z => p • jg h z+q • jg f z
  let w := fun z : Plane => z.1*(W z).1-z.2*(W z).2
  have cw : Continuous w := (continuous_fst.mul hg.cg.fst).sub (continuous_snd.mul hg.cg.snd)
  have hi : avg w = 0 := h2
  refine Eq.trans ?_ H'
  erw [← sub_zero (2*avg _), ← hi, ← asc, ← asub (ac (continuous_const.mul (ctSign e))) (ac cw)]
  apply aequal
  intro z _
  unfold DR
  simp only [rhsE e.l.pos e.r.pos, rhsE e.r.pos e.l.pos, ts f h]
  exact (divAlg a p q _ (tp e z) z (jg f z) (jg h z)).symm
end

section
lemma edgeLe {u v : V} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t ∈ o, u (1/2, t)-u (-1/2, t) + (v (t, 1/2)-v (t, -1/2)) ≤ 0) :
    fx u+fy v ≤ 0 := by
  have cu : Continuous (fun t => u (1/2, t)-u (-1/2, t)) :=
    (hu.comp (continuous_const.prodMk continuous_id)).sub (hu.comp (continuous_const.prodMk continuous_id))
  have cv : Continuous (fun t => v (t, 1/2)-v (t, -1/2)) :=
    (hv.comp (continuous_id.prodMk continuous_const)).sub (hv.comp (continuous_id.prodMk continuous_const))
  unfold fx fy edge
  rw [← integral_add (ei cu.continuousOn) (ei cv.continuousOn)]
  exact integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioo).mono h)

variable {a p q : ℝ} {f h : J}

lemma tbd (e : Eqn a p q f h) : Bd (T f h) 2 := by
  intro z hz
  rw [T, e.bd _ hz, e.flip.bd _ hz]; norm_num

lemma stressSign (e : Eqn a p q f h) (ha : 1 ≤ a) : avg (signA a f h) ≤ 0 := by
  have r : Continuous (R0 a (jg f) (jg h)) :=
    (continuous_const.mul ((cg f).fst.mul (cg h).fst)).sub (continuous_const.mul ((cg f).snd.mul (cg h).snd))
  have s : Continuous (S0 (jg f) (jg h)) :=
    ((cg f).snd.mul (cg h).fst).add ((cg f).fst.mul (cg h).snd)
  have i := (ct f h).inv₀ (fun z => (tp e z).ne')
  have u : Continuous (vert f h) := continuous_fst.mul i
  have v : Continuous (horiz f h) := continuous_snd.mul i
  have h0 : 2*avg (signA a f h) ≤ 0 := by
    rw [stressId e]
    apply edgeLe ((u.mul r).sub (continuous_const.mul (v.mul s))) ((continuous_const.mul (u.mul s)).add (v.mul r))
    intro t ht
    have h' := Ioo_subset_Icc_self ht
    have H := sideProd e ha ht
    change StX a _ _ _ _ - StX a _ _ _ _ + (StY a _ _ _ _ - StY a _ _ _ _) ≤ 0
    simp only [StX, StY, R0, S0, diagR, cross, vert, horiz, e.xside ht, e.yside ht, e.flip.xside ht, e.flip.yside ht,
      tbd e _ (xR h'), tbd e _ (xL h'), tbd e _ (yR h'), tbd e _ (yL h')]
    linarith
  linarith

lemma fluxSign (e : Eqn a p q f h) : flux a (jg f) (fun _ => 1) ≤ 0 := by
  apply edgeLe (continuous_const.mul ((cg f).fst.mul continuous_const))
    (continuous_const.mul ((cg f).snd.mul continuous_const))
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  simp only [Pi.mul_apply, e.xside ht, e.yside ht]
  linarith [mul_nonneg (sq_nonneg a⁻¹) (e.gx0 ht'), mul_nonneg (sq_nonneg a) (e.gy0 ht')]
end

/-! ## The stationary functional and the boundary flux -/

section
def lag (a p q : ℝ) (f h : V) (G W : VV) (z : Plane) :=
  H a (G z) (W z)/(f z+h z) - p*h z - q*f z

def act (a p q : ℝ) (f h : J) := avg (lag a p q (jv f) (jv h) (jg f) (jg h))

def F0 (a : ℝ) (f : J) := flux a (jg f) (fun _ => 1)

def EL (a p : ℝ) (f h : J) (v : V) (W : VV) (z : Plane) :=
  H a (jg f z) (W z)/T f h z - H a (jg f z) (jg h z)*v z/(T f h z)^2-p*v z

lemma clag {u v : V} {U W : VV} (a p q : ℝ) (hu : Gr u U) (hv : Gr v W)
    (h : ∀ z, 0 < u z+v z) : Continuous (lag a p q u v U W) :=
  (((cH a hu.cg hv.cg).div (hu.c.add hv.c) (fun z => (h z).ne')).sub
    (continuous_const.mul hv.c)).sub (continuous_const.mul hu.c)

lemma fluxEq {u : V} {b : ℝ} (a : ℝ) (G : VV) (h : Bd u b) :
    flux a G u = b*flux a G (fun _ => 1) := by
  unfold flux fx fy edge
  rw [mul_add, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [h _ (xR (Ioo_subset_Icc_self ht)), h _ (xL (Ioo_subset_Icc_self ht))]; ring
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [h _ (yR (Ioo_subset_Icc_self ht)), h _ (yL (Ioo_subset_Icc_self ht))]; ring

variable {a p q : ℝ} {f h : J} {u v : V} {U W : VV}

lemma cel (e : Eqn a p q f h) (g : Gr v W) : Continuous (EL a p f h v W) := by
  have n := fun z => (tp e z).ne'
  exact (((cH a (cg f) g.cg).div (ct f h) n).sub
    (((cH a (cg f) (cg h)).mul g.c).div ((ct f h).pow 2) (fun z => pow_ne_zero _ (n z)))).sub
    (continuous_const.mul g.c)

lemma euler (e : Eqn a p q f h) (g : Gr v W) (b : Bd v 1) :
    avg (EL a p f h v W) = (1/2)*F0 a f := by
  have k := g.mul ((grT e).inv (fun z => (tp e z).ne'))
  have h1 := e.l.s.green k
  rw [fluxEq _ _ (b := 1/2) (by intro z hz; simp only [b _ hz, tbd e _ hz]; norm_num)] at h1
  refine Eq.trans (aequal ?_) h1
  intro z _
  simp only [EL, rhsE e.l.pos e.r.pos, H, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have ht := tp e z
  field_simp; ring
end

/-! ## Two comparisons for the stationary value -/

section
variable {a p q : ℝ} {f h : J} {u v : V} {U W : VV}

lemma euler2 (e : Eqn a p q f h) (gu : Gr u U) (gv : Gr v W) (bu : Bd u 1) (bv : Bd v 1) :
    avg (fun z => EL a p f h v W z + EL a q h f u U z) = (1/2)*F0 a f+(1/2)*F0 a h := by
  rw [aadd (ac (cel e gv)) (ac (cel e.flip gu)), euler e gv bv, euler e.flip gu bu]

lemma actFlux (e : Eqn a p q f h) : act a p q f h = (1/2)*F0 a f+(1/2)*F0 a h := by
  rw [← euler2 e e.gr e.flip.gr e.bd e.flip.bd]
  apply aequal
  intro z _
  simp only [lag, EL, ts f h, show jv f z+jv h z=T f h z from rfl]
  have ht := tp e z
  have h0 : H a (jg h z) (jg f z) = H a (jg f z) (jg h z) := by unfold H; ring
  rw [h0]
  field_simp; unfold T; ring

/- This remainder has opposite signs for the two comparisons. For a fixed
sum the gradient errors are negatives of each other. For a common scaling
they are positive multiples of the gradient of the scaling function. -/
lemma remAlg (e : Eqn a p q f h) (u v : V) (U W : VV) (z : Plane)
    {c : ℝ} (hc : u z+v z = c*T f h z) (hz : 0 < u z+v z) :
    lag a p q u v U W z - (EL a p f h v W z + EL a q h f u U z) =
      H a (U z-c • jg f z) (W z-c • jg h z)/(u z+v z) := by
  have ht := tp e z
  have he : 0 < c := pos_of_mul_pos_left (hc ▸ hz) ht.le
  simp only [lag, EL, ts f h, hc, H, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  rw [show u z = c*T f h z-v z by linarith]
  ring

lemma saddle (e : Eqn a p q f h) (gu : Gr u U) (gv : Gr v W) (bu : Bd u 1) (bv : Bd v 1)
    (h0 : ∀ z, 0 < u z+v z) (ht : ∀ z, u z+v z = T f h z)
    (hg : ∀ z, U z+W z = jg f z+jg h z) : avg (lag a p q u v U W) ≤ act a p q f h := by
  rw [actFlux e, ← euler2 e gu gv bu bv]
  refine amono (ac (clag _ _ _ gu gv h0)) (ac ((cel e gv).add (cel e.flip gu))) ?_
  intro z _
  apply sub_nonpos.mp
  change lag _ _ _ _ _ _ _ z - (EL _ _ _ _ _ _ z + EL _ _ _ _ _ _ z) ≤ 0
  rw [remAlg e u v U W z (c := 1) (by rw [one_mul, ht]) (h0 z), one_smul, one_smul]
  have he : W z - jg h z = -(U z - jg f z) := by
    rw [show W z = jg f z+jg h z-U z by rw [← hg]; abel]; abel
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg _ (h0 z).le
  have h' := hb a (U z-jg f z)
  simp only [H, Prod.fst_neg, Prod.snd_neg] at h' ⊢
  linarith
end

/-! ## Rescaling a pair to a prescribed sum -/

section
def ratio (f h r s : J) (z : Plane) := T r s z*(T f h z)⁻¹

def rg (f h r s : J) (z : Plane) :=
  (T f h z)⁻¹ • (jg r z+jg s z) + T r s z • ((-(T f h z)⁻¹^2) • (jg f z+jg h z))

def uf (c : V) (f : J) (z) := c z*jv f z

def ug (c : V) (G : VV) (f : J) (z) := jv f z • G z + c z • jg f z

variable {a b p q : ℝ} {f h r s : J} {c : V} {G : VV}

lemma Eqn.scaled (e : Eqn a p q f h) (g : Gr c G) : Gr (uf c f) (ug c G f) := g.mul e.gr

lemma Eqn.sbd (e : Eqn a p q f h) (t : Bd c 1) : Bd (uf c f) 1 := by
  intro z hz; rw [uf, t _ hz, e.bd _ hz, one_mul]

lemma sclsum (f h : J) (c : V) (z) : uf c f z+uf c h z=c z*T f h z := (mul_add ..).symm

lemma rescale (e : Eqn a p q f h) (g : Gr c G) (t : Bd c 1) (hp : ∀ z, 0 < c z) :
    act a p q f h ≤ avg (lag a p q (uf c f) (uf c h) (ug c G f) (ug c G h)) := by
  have hu := e.scaled g
  have hv := e.flip.scaled g
  have h1 (z) : 0 < uf c f z+uf c h z := by rw [sclsum]; exact mul_pos (hp z) (tp e z)
  rw [actFlux e, ← euler2 e hu hv (e.sbd t) (e.flip.sbd t)]
  refine amono (ac ((cel e hv).add (cel e.flip hu))) (ac (clag _ _ _ hu hv h1)) ?_
  intro z _
  apply sub_nonneg.mp
  simp only [remAlg e _ _ _ _ z (sclsum f h c z) (h1 z)]
  apply div_nonneg _ (h1 z).le
  simp only [ug, add_sub_cancel_right]
  convert mul_nonneg (mul_pos (e.l.pos z) (e.r.pos z)).le (hb a (G z)) using 1
  simp only [H, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma ratProps (e : Eqn a p q f h) (d : Eqn b p q r s) :
    Gr (ratio f h r s) (rg f h r s) ∧ Bd (ratio f h r s) 1 ∧
    (∀ z, 0 < ratio f h r s z) ∧ (∀ z, uf (ratio f h r s) f z+uf (ratio f h r s) h z = T r s z) ∧
    (∀ z, ug (ratio f h r s) (rg f h r s) f z + ug (ratio f h r s) (rg f h r s) h z = jg r z+jg s z) := by
  refine ⟨(grT d).mul ((grT e).inv (fun z => (tp e z).ne')), ?_, fun z => mul_pos (tp d z) (inv_pos.mpr (tp e z)), ?_, ?_⟩
  · intro z hz; rw [ratio, tbd d z hz, tbd e z hz]; norm_num
  · intro z; rw [sclsum, ratio, mul_assoc, inv_mul_cancel₀ (tp e z).ne', mul_one]
  intro z
  have ht := tp e z
  unfold ug
  rw [add_add_add_comm, ← add_smul, show jv f z+jv h z = T f h z from rfl]
  ext <;> simp only [rg, ratio, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> ring
end

/-! ## The variation under a change of side length -/

section
def DL (a b : ℝ) (u v : Plane) := (a+b)*(u.2*v.2 - (a*b)⁻¹^2*(u.1*v.1))

def rateL (a b : ℝ) (f h r s : J) (z) :=
  DL a b (ug (ratio f h r s) (rg f h r s) f z) (ug (ratio f h r s) (rg f h r s) h z)/T r s z

def speed (a b : ℝ) (f h r s : J) := avg (rateL a b f h r s)

variable {a b p q : ℝ} {f h r s : J}

/- Scale the first pair by the ratio of the two sums. The resulting pair has
the sum of the second one. The two signs of the remainder give a one-sided
secant bound using only the explicit change of coefficients in H. -/
lemma ratePlus (e : Eqn a p q f h) (d : Eqn b p q r s) :
    (b-a)*speed a b f h r s ≤ act b p q r s-act a p q f h := by
  let c := ratio f h r s
  let G := rg f h r s
  obtain ⟨g, t, k, u, w⟩ := ratProps e d
  have h0 (z) : 0 < uf c f z+uf c h z := by rw [u]; exact tp d z
  have hu := e.scaled g
  have hv := e.flip.scaled g
  have h₁ := saddle d hu hv (e.sbd t) (e.flip.sbd t) h0 u w
  have h₂ := rescale e g t k
  apply le_trans _ (sub_le_sub h₁ h₂)
  rw [speed, ← asc, ← asub (ac (clag b p q hu hv h0)) (ac (clag a p q hu hv h0))]
  apply le_of_eq
  apply aequal
  intro z _
  have ha := e.ha
  have hb := d.ha
  have hz := tp d z
  simp only [rateL, lag, u, DL, H]
  field_simp
  ring

lemma speedSelf (e : Eqn a p q f h) (ha : 1 ≤ a) : 0 ≤ speed a a f h f h := by
  have hh : speed a a f h f h = -(2/a) * avg (signA a f h) := by
    rw [speed, ← asc]
    apply aequal
    intro z _
    have ht := tp e z
    have hr : rg f h f h z = 0 := by
      ext <;> simp [rg, smul_eq_mul] <;> field_simp <;> ring
    have hp := e.ha
    simp only [rateL, ug, hr, ratio, mul_inv_cancel₀ ht.ne', smul_zero, one_smul, zero_add, DL, signA, diagR]
    field_simp; ring
  rw [hh]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg (by norm_num) e.ha.le)) (stressSign e ha)
end

section
lemma Run.inv {u : ℕ → V} {v : V} (h : Run K u v)
    (hn : ∀ n z, z ∈ K → 1 ≤ u n z) (hp : ∀ z, 0 < v z) :
    Run K (fun n z => (u n z)⁻¹) (fun z => (v z)⁻¹) := by
  refine ⟨fun n => (h.c n).inv₀ (fun z hz => (zero_lt_one.trans_le (hn n z hz)).ne'), ⟨1, ?_⟩,
    fun z hz => (h.t z hz).inv₀ (hp z).ne'⟩
  intro n z hz
  have h1 := hn n z hz
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
  exact inv_le_one_of_one_le₀ h1

variable {a p q : ℝ} {f h : J} {b : ℕ → ℝ} {r s : ℕ → J}

lemma actT (e : Eqn a p q f h) (d : ∀ n, Eqn (b n) p q (r n) (s n))
    (ta : Tendsto b atTop (𝓝 a)) (tr : Tendsto r atTop (𝓝 f)) (ts' : Tendsto s atTop (𝓝 h)) :
    Tendsto (fun n => act (b n) p q (r n) (s n)) atTop (𝓝 (act a p q f h)) := by
  obtain ⟨v, x, y⟩ := runJ tr
  obtain ⟨w, j, k⟩ := runJ ts'
  have i := (v.add w).inv
    (fun n z _ => ((d n).one z).trans (le_add_of_nonneg_right ((d n).r.pos z).le)) (tp e)
  have l := (((rseq ((ta.inv₀ e.ha.ne').pow 2)).mul x).mul j).add
    (((rseq (ta.pow 2)).mul y).mul k)
  unfold act
  exact (((l.mul i).sub (w.sc p)).sub (v.sc q)).q.avg

lemma speedT (e : Eqn a p q f h) (d : ∀ n, Eqn (b n) p q (r n) (s n))
    (ta : Tendsto b atTop (𝓝 a)) (tr : Tendsto r atTop (𝓝 f)) (ts' : Tendsto s atTop (𝓝 h)) :
    Tendsto (fun n => speed a (b n) f h (r n) (s n)) atTop (𝓝 (speed a a f h f h)) := by
  obtain ⟨v, x, y⟩ := runJ tr
  obtain ⟨w, j, k⟩ := runJ ts'
  have i := (v.add w).inv
    (fun n z _ => ((d n).one z).trans (le_add_of_nonneg_right ((d n).r.pos z).le)) (tp e)
  have it := (ct f h).inv₀ (fun z => (tp e z).ne')
  have ratioT := (v.add w).mul (fixed K it)
  have xT := ((fixed K it).mul (x.add j)).add ((v.add w).mul
    (fixed K (((it.pow 2).neg).mul ((cg f).fst.add (cg h).fst))))
  have yT := ((fixed K it).mul (y.add k)).add ((v.add w).mul
    (fixed K (((it.pow 2).neg).mul ((cg f).snd.add (cg h).snd))))
  have X (l : J) := ((fixed K (cv l)).mul xT).add (ratioT.mul (fixed K (cg l).fst))
  have Y (l : J) := ((fixed K (cv l)).mul yT).add (ratioT.mul (fixed K (cg l).snd))
  have at' := rseq (((ta.const_mul a).inv₀ (mul_pos e.ha e.ha).ne').pow 2)
  have aa := rseq (ta.const_add a)
  unfold speed
  exact ((aa.mul (((Y f).mul (Y h)).sub (at'.mul ((X f).mul (X h))))).mul i).q.avg
end

/-! ## Continuity and monotonicity along a branch -/

section
def value (p q a : ℝ) := act a p q (pick a p q).1 (pick a p q).2

variable {p q b : ℝ}

lemma actCont (h : ∀ x ∈ Icc 1 b, Hit x p q) : ContinuousOn (value p q) (Icc 1 b) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  have hx := (h x x.property).eqn
  have ht : Tendsto (fun n => (y n).val) atTop (𝓝 x.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hy
  have hh := (deform hx ht tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨hx.l.par, hx.r.par⟩)).2
  exact actT hx (fun n => (h _ (y n).property).eqn) ht hh.fst_nhds hh.snd_nhds

lemma grow (h : ∀ x ∈ Icc 1 b, Hit x p q) {ε : ℝ} (he : 0 < ε)
    {x : ℝ} (hx : x ∈ Ico 1 b) : ∃ y ∈ Icc 1 b, value p q x + ε*x < value p q y + ε*y := by
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (Ioc x b) by rw [closure_Ioc hx.2.ne]; exact ⟨le_rfl, hx.2.le⟩)
  have hi := (h x ⟨hx.1, hx.2.le⟩).eqn
  have h1 (n) : y n ∈ Icc 1 b := ⟨hx.1.trans (hy n).1.le, (hy n).2⟩
  have hh := (deform hi ht tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨hi.l.par, hi.r.par⟩)).2
  have h2 := speedT hi (fun n => (h _ (h1 n)).eqn) ht hh.fst_nhds hh.snd_nhds
  obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds ((neg_neg_of_pos he).trans_le (speedSelf hi hx.1)))).exists
  refine ⟨y n, h1 n, ?_⟩
  have h3 := mul_lt_mul_of_pos_left hn (sub_pos.mpr (hy n).1)
  have h4 := h3.trans_le (ratePlus hi (h _ (h1 n)).eqn)
  unfold value; linarith
end

section
lemma valueMon {p q b : ℝ} (hb : 1 ≤ b) (h : ∀ x ∈ Icc 1 b, Hit x p q) :
    value p q 1 ≤ value p q b := by
  have h1 (ε : ℝ) (he : 0 < ε) : value p q 1 + ε*1 ≤ value p q b + ε*b := by
    have hc : ContinuousOn (fun x => value p q x + ε*x) (Icc 1 b) :=
      (actCont h).add (continuous_const.mul continuous_id).continuousOn
    obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, hb⟩ hc
    rcases hx.2.eq_or_lt with hx'|hx'
    · rw [← hx']; exact hm ⟨le_refl _, hb⟩
    obtain ⟨y, hy, hh⟩ := grow h he (x := x) ⟨hx.1, hx'⟩
    exact (hh.not_ge (hm hy)).elim
  have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds.add (et.mul_const 1))
    (tendsto_const_nhds.add (et.mul_const b)) (Eventually.of_forall fun n => h1 _ (ep n))
  simpa using hh
end

/-! ## Bounding the average by the flux of the smaller component -/

section
open Real

lemma Gr.sqrt {u : V} {U : VV} (h : Gr u U) (hu : ∀ z, 0 < u z) :
    Gr (fun z => √(u z)) (fun z => (1/(2*√(u z))) • U z) := by
  refine h.comp (F := Real.sqrt) (F' := fun x => 1/(2*√x)) (fun z => hasDerivAt_sqrt (hu z).ne') ?_
  exact continuous_const.div (continuous_const.mul h.c.sqrt)
    (fun z => (mul_pos zero_lt_two (sqrt_pos.mpr (hu z))).ne')

lemma sqrtCalc {a p t x : ℝ} (g : Plane) (hx : 0 < x) (ht : 2*x ≤ t) (hp : 0 ≤ p) :
    H a g ((-(√x)⁻¹^2) • ((1/(2*√x)) • g)) -
      (p*t - H a g g/t)*(√x)⁻¹ ≤ -p*√t := by
  have t0 : 0 < t := by linarith
  have x0 := sqrt_pos.mpr hx
  have t1 := sqrt_pos.mpr t0
  have hv : H a g ((-(√x)⁻¹^2) • ((1/(2*√x)) • g)) = -H a g g / (2*√x^3) := by
    simp only [H, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h1 : H a g g/t*(√x)⁻¹ ≤ H a g g/(2*√x^3) := by
    rw [← div_eq_mul_inv, div_div]
    apply div_le_div_of_nonneg_left (hb ..) (by positivity)
    rw [pow_succ, Real.sq_sqrt hx.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht x0.le
  have h2 : √t ≤ t*(√x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ x0]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : x ≤ t)) t1.le).trans_eq
      (mul_self_sqrt t0.le)
  rw [hv, neg_div]
  linarith [mul_le_mul_of_nonneg_left h2 hp]

variable {a p q : ℝ} {f h : J}

lemma smallFlux (e : Eqn a p q f h) (hle : p ≤ q) :
    F0 a f ≤ -p*avg (rootT f h) := by
  have g := (e.gr.sqrt e.l.pos).inv (fun z => (sqrt_pos.mpr (e.l.pos z)).ne')
  have H' := e.l.s.green g
  rw [fluxEq _ _ (b := 1) (by intro z hz; simp [e.bd _ hz]), one_mul] at H'
  unfold F0
  rw [← H', ← asc]
  refine amono (ac ((cH _ (cg _) g.cg).sub ((evc _).mul g.c)))
    (ac (continuous_const.mul (cr f h))) ?_
  intro z hz
  simp only [rhsE e.l.pos e.r.pos]
  apply sqrtCalc (a := a) _ (e.l.pos z) _ e.l.par
  unfold T; linarith [e.flip.le hle z (qk hz)]
end

/-! ## Continuation from the square to an arbitrary rectangle -/

section
lemma massLimit {a p q : ℝ} {f h : J} (e : Eqn a p q f h) (hp : 0 < p) (hq : 0 < q) :
    avg (rootT f h) ≤ -2*act a p q f h / min p q := by
  rw [le_div_iff₀ (lt_min hp hq), actFlux e]
  rcases le_total p q with hle|hle
  · rw [min_eq_left hle]
    have h' : F0 a h ≤ 0 := fluxSign e.flip
    linarith [smallFlux e hle]
  rw [min_eq_right hle]
  have h' : F0 a f ≤ 0 := fluxSign e
  have hh := smallFlux e.flip hle
  rw [show rootT h f = rootT f h by unfold rootT; rw [ts f h]] at hh
  linarith

lemma shapeWide {a p q : ℝ} (ha : 1 ≤ a) (hp : 0 < p) (hq : 0 < q) (hs : Hit 1 p q) :
    Hit a p q := by
  let M := -2*value p q 1/min p q
  refine walk (A := id) (B := fun _ => p) (C := fun _ => q) (M := |M|) ha
    continuous_id continuous_const continuous_const
    (fun t ht => ⟨zero_lt_one.trans_le ht.1, hp.le, hq.le⟩) hs (abs_nonneg _) ?_
  intro t ht hh f h e
  change Eqn t p q f h at e
  have h1 : value p q t = act t p q f h := by unfold value; rw [e.pick]
  have h2 := valueMon ht.1 hh
  rw [h1] at h2
  exact (massLimit e hp hq).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left h2 (by norm_num : (-2:ℝ) ≤ 0))
    (lt_min hp hq).le).trans (le_abs_self M))

lemma shape {a p q : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hs : Hit 1 p q) :
    Hit a p q := by
  rcases le_total 1 a with h|h
  · exact shapeWide h hp hq hs
  simpa using (shapeWide ((one_le_inv₀ ha).mpr h) hp hq hs).inv
end

/-! ## Complex test functions and the Rayleigh quotient -/

section
abbrev Z := Plane → ℂ

abbrev Zs (u : Z) := ContDiff ℝ ∞ u

def Spect (a B : ℝ) := {r | ∃ u : Z, Zs u ∧ HasCompactSupport u ∧ tsupport u ⊆ Q ∧
  0 < mass u ∧ r = quadraticForm a B u / mass u}

lemma liftC {u : V} (hu : Sm u) : Zs (fun z => (u z : ℂ)) := Complex.ofRealCLM.contDiff.comp hu

lemma massPos {u : Z} (hu : Zs u) {z} (hz : z ∈ Q) (h : u z ≠ 0) : 0 < mass u := by
  have hc := hu.continuous.norm.pow 2
  have hp : ∀ x ∈ Q, 0 ≤ ‖u x‖^2 := fun _ _ => sq_nonneg _
  exact lt_of_le_of_ne (ann hp) fun he => (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))
    (azero hc hp he.symm z hz)

lemma existsTest (a B : ℝ) : (Spect a B).Nonempty := by
  obtain ⟨f, hf, hc, hs, _, h0⟩ := exists_contDiff_tsupport_subset (n := ⊤) (qo.mem_nhds q0)
  let u : Z := fun x => f x
  have h : Zs u := liftC hs
  refine ⟨_, u, h, hc.comp_left (g := Complex.ofReal) (by simp),
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) f).trans hf, massPos h q0 ?_, rfl⟩
  simp [u, h0]

lemma qpos (a B : ℝ) (u : Z) : 0 ≤ quadraticForm a B u :=
  setIntegral_nonneg qo.measurableSet (fun _ _ => by positivity)

lemma sBdd (a B : ℝ) : BddBelow (Spect a B) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, _, _, h, rfl⟩
  exact div_nonneg (qpos a B _) h.le

def ur (u : Z) (z : Plane) := (u z).re

def ui (u : Z) (z : Plane) := (u z).im

lemma urS {u : Z} (h : Zs u) : Sm (ur u) := Complex.reCLM.contDiff.comp h

lemma uiS {u : Z} (h : Zs u) : Sm (ui u) := Complex.imCLM.contDiff.comp h

lemma zD {u : Z} (h : Zs u) (e z : Plane) :
    (fderiv ℝ u z e).re = dp e (ur u) z ∧ (fderiv ℝ u z e).im = dp e (ui u) z := by
  have hu := (h.differentiable (by simp) z).hasFDerivAt
  have h1 : fderiv ℝ (ur u) z = Complex.reCLM.comp (fderiv ℝ u z) :=
    (Complex.reCLM.hasFDerivAt.comp z hu).fderiv
  have h2 : fderiv ℝ (ui u) z = Complex.imCLM.comp (fderiv ℝ u z) :=
    (Complex.imCLM.hasFDerivAt.comp z hu).fderiv
  unfold dp; rw [h1, h2]; exact ⟨rfl, rfl⟩

lemma zb {u : Z} (h : tsupport u ⊆ Q) {z} (hz : z ∈ K \ Q) : u z = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h' => hz.2 (h h')) |>.eq_of_nhds
end

/-! ## Real components of the magnetic derivatives -/

section
def mag (z : Plane) := z.1^2+z.2^2

def det (x y : Plane) := x.1*y.2-x.2*y.1

def cvec (u v : V) (z : Plane) : Plane := (u z, v z)

def dm (u v : V) (z : Plane) := u z^2+v z^2

def mx (B : ℝ) (u v : V) (z : Plane) : Plane :=
  (dx u z-B*z.2/2*v z, dx v z+B*z.2/2*u z)

def my (B : ℝ) (u v : V) (z : Plane) : Plane :=
  (dy u z+B*z.1/2*v z, dy v z-B*z.1/2*u z)

def jx (B : ℝ) (u v : V) (z : Plane) := det (cvec u v z) (mx B u v z)

def jy (B : ℝ) (u v : V) (z : Plane) := det (cvec u v z) (my B u v z)

def kinE (a B : ℝ) (u v : V) (z : Plane) := a⁻¹^2*mag (mx B u v z)+a^2*mag (my B u v z)

def curl (B : ℝ) (u v : V) (z : Plane) := dx (jy B u v) z - dy (jx B u v) z

lemma massE (u : Z) : mass u = avg (dm (ur u) (ui u)) := by
  apply aequal
  intro z _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [dm, ur, ui, sq]

lemma energyE {u : Z} (h : Zs u) (a B : ℝ) : quadraticForm a B u = avg (kinE a B (ur u) (ui u)) := by
  apply aequal
  intro z _
  simp only [kinE, mag, mx, my, magneticX, magneticY, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, (zD h (1, 0) z).1, (zD h (1, 0) z).2,
    (zD h (0, 1) z).1, (zD h (0, 1) z).2, dx, dy, ax, ay]
  unfold ur ui; ring

variable {u v : V}

lemma dmS (hu : Sm u) (hv : Sm v) : Sm (dm u v) := (hu.pow 2).add (hv.pow 2)

lemma mxS (hu : Sm u) (hv : Sm v) (B : ℝ) : ContDiff ℝ ∞ (mx B u v) :=
  ((sdp hu ax).sub (((contDiff_const.mul contDiff_snd).div_const _).mul hv)).prodMk
  ((sdp hv ax).add (((contDiff_const.mul contDiff_snd).div_const _).mul hu))

lemma myS (hu : Sm u) (hv : Sm v) (B : ℝ) : ContDiff ℝ ∞ (my B u v) :=
  ((sdp hu ay).add (((contDiff_const.mul contDiff_fst).div_const _).mul hv)).prodMk
  ((sdp hv ay).sub (((contDiff_const.mul contDiff_fst).div_const _).mul hu))

lemma jxS (hu : Sm u) (hv : Sm v) (B : ℝ) : Sm (jx B u v) :=
  (hu.mul (mxS hu hv B).snd).sub (hv.mul (mxS hu hv B).fst)

lemma jyS (hu : Sm u) (hv : Sm v) (B : ℝ) : Sm (jy B u v) :=
  (hu.mul (myS hu hv B).snd).sub (hv.mul (myS hu hv B).fst)

lemma sk (hu : Sm u) (hv : Sm v) (a B : ℝ) : Sm (kinE a B u v) := by
  have hx := mxS hu hv B
  have hy := myS hu hv B
  exact (contDiff_const.mul ((hx.fst.pow 2).add (hx.snd.pow 2))).add
    (contDiff_const.mul ((hy.fst.pow 2).add (hy.snd.pow 2)))
end

/-! ## Current and its curl -/

section
variable {u v : V}

lemma dMass (hu : Sm u) (hv : Sm v) (e : Plane) :
    dp e (dm u v) = fun z => 2*u z*dp e u z + 2*v z*dp e v z := by
  unfold dm; rw [dAdd (hu.pow 2) (hv.pow 2), dSq hu, dSq hv]

lemma curlE (hu : Sm u) (hv : Sm v) (B : ℝ) (z) :
    curl B u v z = 2*det (mx B u v z) (my B u v z) - B*dm u v z := by
  let w := fun i z => u z*dp i v z-v z*dp i u z
  have hw (i) : Sm (w i) := (hu.mul (sdp hv i)).sub (hv.mul (sdp hu i))
  have x : jx B u v = fun z => w ax z+B/2*(z.2*dm u v z) := by
    ext z; simp only [jx, cvec, det, mx, w, dm, dx]; ring
  have y : jy B u v = fun z => w ay z-B/2*(z.1*dm u v z) := by
    ext z; simp only [jy, cvec, det, my, w, dm, dy]; ring
  have hs := dmS hu hv
  have dw (e i : Plane) : dp e (w i) =
      fun p => dp e u p*dp i v p+u p*dp e (dp i v) p-
        (dp e v p*dp i u p+v p*dp e (dp i u) p) := by
    unfold w
    rw [dSub (hu.mul (sdp hv _)) (hv.mul (sdp hu _)), dMul hu (sdp hv _), dMul hv (sdp hu _)]
  simp only [curl, x, y, dx, dy, dSub (hw ay) (contDiff_const.mul (contDiff_fst.mul hs)),
    dAdd (hw ax) (contDiff_const.mul (contDiff_snd.mul hs)), dSc _ (contDiff_fst.mul hs),
    dSc _ (contDiff_snd.mul hs), dMul contDiff_fst hs, dMul contDiff_snd hs, dX, dY, dMass hu hv,
    dw, dp2 hu ax ay, dp2 hv ax ay]
  simp only [det, mx, my, dm, dx, dy, ax, ay]; ring

lemma ccurl (hu : Sm u) (hv : Sm v) (B : ℝ) : Continuous (curl B u v) :=
  (cdp (jyS hu hv B) ax).sub (cdp (jxS hu hv B) ay)

def signed (B : ℝ) (u v : V) (w : V) (G : VV) (z : Plane) :=
  w z * curl B u v z + det (G z) (jx B u v z, jy B u v z)

lemma curDiv (hu : Sm u) (hv : Sm v) (b : Bd u 0) (c : Bd v 0)
    (B : ℝ) {w : V} {G : VV} (g : Gr w G) : avg (signed B u v w G) = 0 := by
  have h₁ := g.mul (smgr (jyS hu hv B))
  have h₂ := (g.mul (smgr (jxS hu hv B))).sc (-1)
  rw [divInt h₁ h₂, fx0 (b := 0), fy0 (b := 0), add_zero]
  · intro z hz; simp [jx, det, cvec, b _ hz, c _ hz]
  · intro z hz; simp [jy, det, cvec, b _ hz, c _ hz]
  · intro z _; simp [signed, curl, det, gg]; ring

lemma cSigned (hu : Sm u) (hv : Sm v) (B : ℝ) {w : V} {G : VV} (g : Gr w G) :
    Continuous (signed B u v w G) :=
  (g.c.mul (ccurl hu hv B)).add ((g.cg.fst.mul (jyS hu hv B).continuous).sub
    (g.cg.snd.mul (jxS hu hv B).continuous))
end

/-! ## Two squares and the absolute magnetic field bound -/

section
def chord (a b : ℝ) (m r : ℝ) (M C G : Plane) :=
  b*r+H a G M-2*b*det G C-m*H a G G

def meanG (Z X Y : Plane) : Plane :=
  (2*Z.1*X.1+2*Z.2*X.2, 2*Z.1*Y.1+2*Z.2*Y.2)

/- Identify a complex number with its real and imaginary parts. Subtract
the real multiples of the test value and combine the two magnetic
derivatives with a quarter turn of sign b. The residual is a sum of squares. -/
lemma chiral {a b : ℝ} (ha : 0 < a) (hb : b = 1 ∨ b = -1) (z x y g : Plane) :
    chord a b (mag z) (2*det x y) (meanG z x y) (det z x, det z y) g ≤ a⁻¹^2*mag x+a^2*mag y := by
  have e : 0 ≤ (a⁻¹*(x.1-g.1*z.1)-b*a*(y.2-g.2*z.2))^2+
      (a⁻¹*(x.2-g.1*z.2)+b*a*(y.1-g.2*z.1))^2 := by positivity
  apply sub_nonneg.mp
  convert e using 1
  rcases hb with rfl|rfl <;> simp only [chord, mag, meanG, H, det] <;> field_simp <;> ring

variable {a b : ℝ} {u v : V}

lemma chordBound (ha : 0 < a) (hb : b = 1 ∨ b = -1) (hu : Sm u) (hv : Sm v)
    (B : ℝ) (z g : Plane) :
    chord a b (dm u v z) (curl B u v z+B*dm u v z) (gg (dm u v) z)
      (jx B u v z, jy B u v z) g ≤ kinE a B u v z := by
  have he : gg (dm u v) z = meanG (cvec u v z) (mx B u v z) (my B u v z) := by
    ext <;> simp only [gg, meanG, cvec, mx, my, dx, dy, dMass hu hv] <;> ring
  rw [he, curlE hu hv, sub_add_cancel]
  exact chiral ha hb (cvec u v z) _ _ _

lemma baseBound (ha : 0 < a) (hu : Sm u) (hv : Sm v) (bu : Bd u 0) (bv : Bd v 0) (B : ℝ) :
    |B| * avg (dm u v) ≤ avg (kinE a B u v) := by
  suffices h : ∀ b : ℝ, b=1 ∨ b= -1 → (b*B)*avg (dm u v) ≤ avg (kinE a B u v) by
    rcases le_total 0 B with h'|h'
    · rw [abs_of_nonneg h']; simpa using h _ (.inl rfl)
    rw [abs_of_nonpos h']; simpa using h _ (.inr rfl)
  intro b hb
  have h := grC b
  rw [← zero_add ((b*B)*_), ← curDiv hu hv bu bv B h, ← asc]
  erw [← aadd (ac (cSigned hu hv B h)) (ac (continuous_const.mul (dmS hu hv).continuous))]
  refine amono (ac ((cSigned hu hv B h).add (continuous_const.mul (dmS hu hv).continuous)))
    (ac (sk hu hv a B).continuous) ?_
  intro z _
  have hh := chordBound ha hb hu hv B z 0
  simp only [chord, H, det, Prod.fst_zero, Prod.snd_zero] at hh
  simp only [signed, det, Prod.fst_zero, Prod.snd_zero, Pi.mul_apply]
  linarith
end

/-! ## Weights from the positive pair -/

section
def wf (f h : J) (z : Plane) := jv f z*(T f h z)⁻¹

def nf (f h : J) (z : Plane) := (T f h z)⁻¹ • jg f z

def dwf (f h : J) (z : Plane) :=
  wf h f z • nf f h z - wf f h z • nf h f z

variable {a p q : ℝ} {f h : J} {u : V} {U : VV}

lemma Eqn.wp (e : Eqn a p q f h) (z) : 0 < wf f h z := mul_pos (e.l.pos z) (inv_pos.mpr (tp e z))

lemma Eqn.ws (e : Eqn a p q f h) (z) : wf f h z + wf h f z = 1 := by
  rw [wf, wf, ts f h, ← add_mul]
  exact mul_inv_cancel₀ (tp e z).ne'

lemma Eqn.wg (e : Eqn a p q f h) : Gr (wf f h) (dwf f h) := by
  have hg := e.gr.mul ((grT e).inv (fun z => (tp e z).ne'))
  convert hg using 1 <;> try rfl
  funext z
  have ht := tp e z
  ext <;> simp only [dwf, wf, nf, ts f h, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> unfold T <;> ring

lemma euler0 (e : Eqn a p q f h) (g : Gr u U) (b : Bd u 0) : avg (EL a p f h u U) = 0 := by
  have k := g.mul ((grT e).inv (fun z => (tp e z).ne'))
  have h1 := e.l.s.green k
  rw [flux0 _ _ (by intro z hz; simp only [b _ hz, zero_mul])] at h1
  refine Eq.trans (aequal ?_) h1
  intro z _
  simp only [EL, rhsE e.l.pos e.r.pos, H, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have ht := tp e z
  field_simp; ring

def EL0 (a p : ℝ) (G W : Plane) (u : ℝ) (U : Plane) :=
  H a G U - H a G W*u - p*u

lemma EL_E (a p : ℝ) (f h : J) (u : V) (U : VV) (z : Plane) :
    EL a p f h u U z = EL0 a p (nf f h z) (nf h f z) (u z) (U z) := by
  simp only [EL, EL0, H, nf, ts f h, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
end

/-! ## Combining the two squares with the weak equations -/

section
def wd (u v : ℝ) (F G : Plane) := v • F-u • G

/- Use weights f/T and h/T, with the opposite component in the shift of
each square. The current terms give a divergence. The remaining terms
are the two weak equations tested against weighted squared moduli. -/
lemma balance (a l B m r : ℝ) (u v : ℝ) (F G M C : Plane) (h : u+v=1) :
    l*m + ((u-v)*r+det (wd u v F G-wd v u G F) C) +
      (EL0 a (l+B) F G (m*v) (v • M + m • wd v u G F) +
       EL0 a (l-B) G F (m*u) (u • M + m • wd u v F G)) =
    u * chord a 1 m (r+B*m) M C G + v * chord a (-1) m (r+B*m) M C F := by
  rw [show v = 1-u by linarith]
  simp only [wd, EL0, H, chord, det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

variable {a l B : ℝ} {f h : J} {u v : V}

def term (a p : ℝ) (f h : J) (m : V) := EL a p f h
  (fun z => m z*wf h f z) (fun z => wf h f z • gg m z + m z • dwf h f z)

def gdiv (B : ℝ) (u v : V) (f h : J) := signed B u v (fun z => wf f h z-wf h f z)
  (fun z => dwf f h z-dwf h f z)

lemma magLe (e : Eqn a (l+B) (l-B) f h) (hu : Sm u) (hv : Sm v) (z) :
    l*dm u v z+gdiv B u v f h z +
      (term a (l+B) f h (dm u v) z+term a (l-B) h f (dm u v) z) ≤ kinE a B u v z := by
  have h1 := mul_le_mul_of_nonneg_left (chordBound e.ha (.inl rfl) hu hv B z (nf h f z)) (e.wp z).le
  have h2 := mul_le_mul_of_nonneg_left (chordBound e.ha (.inr rfl) hu hv B z (nf f h z)) (e.flip.wp z).le
  have h3 := add_le_add h1 h2
  rw [← add_mul, e.ws z, one_mul, ← balance a l B _ _ _ _ _ _ _ _ (e.ws z)] at h3
  rw [term, term, EL_E, EL_E]
  exact h3
end

/-! ## Spectral lower bounds -/

section
variable {a p q l B : ℝ} {f h : J} {u v : V}

lemma tZero (e : Eqn a p q f h) (hu : Sm u) (bu : Bd u 0) :
    Continuous (term a p f h u) ∧ avg (term a p f h u) = 0 := by
  have g := (smgr hu).mul e.flip.wg
  exact ⟨cel e g, euler0 e g (fun z hz => by simp [bu _ hz])⟩

lemma coercive (e : Eqn a (l+B) (l-B) f h) (hu : Sm u) (hv : Sm v) (bu : Bd u 0) (bv : Bd v 0) :
    l*avg (dm u v) ≤ avg (kinE a B u v) := by
  have b : Bd (dm u v) 0 := fun z hz => by simp [dm, bu z hz, bv z hz]
  have g := e.wg.sub e.flip.wg
  have c := dmS hu hv
  obtain ⟨c1, h1⟩ := tZero e c b
  obtain ⟨c2, h2⟩ := tZero e.flip c b
  have h3 : avg (gdiv B u v f h) = 0 := curDiv hu hv bu bv B g
  have hl : Continuous (fun z => l*dm u v z) := continuous_const.mul c.continuous
  have hd : Continuous (gdiv B u v f h) := cSigned hu hv B g
  have h' := amono (ac ((hl.add hd).add (c1.add c2))) (ac (sk hu hv a B).continuous)
    (fun z _ => magLe e hu hv z)
  erw [aadd (ac (hl.add hd)) (ac (c1.add c2)), aadd (ac hl) (ac hd), aadd (ac c1) (ac c2),
    h1, h2, h3, asc] at h'
  simpa using h'

lemma qlower (h : ∀ {u v : V}, Sm u → Sm v → Bd u 0 → Bd v 0 →
    l*avg (dm u v) ≤ avg (kinE a B u v)) : l ≤ lowestEigenvalue a B := by
  apply le_csInf (existsTest a B)
  rintro _ ⟨u, hu, _, hs, hm, rfl⟩
  rw [le_div_iff₀ hm, massE, energyE hu]
  exact h (urS hu) (uiS hu) (fun _ hz => by rw [ur, zb hs hz]; rfl)
    (fun _ hz => by rw [ui, zb hs hz]; rfl)

lemma basicLower (ha : 0 < a) (B : ℝ) : |B| ≤ lowestEigenvalue a B :=
  qlower (fun hu hv bu bv => baseBound ha hu hv bu bv B)

lemma magLower (h : Hit a (l+B) (l-B)) : l ≤ lowestEigenvalue a B :=
  qlower (fun hu hv bu bv => coercive h.eqn hu hv bu bv)
end

/-! ## Smooth dependence of integrals over a compact segment -/

section
abbrev seg := Icc (0:ℝ) 1

abbrev ν : Measure ℝ := volume.restrict seg

abbrev Sp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Plane × ℝ → E) :=
  ContDiff ℝ ∞ F

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def parInt (F : Plane × ℝ → E) (x : Plane) := ∫ t : ℝ, F (x, t) ∂ν

def parD (F : Plane × ℝ → E) (y : Plane × ℝ) : Plane →L[ℝ] E :=
  (fderiv ℝ F y).comp (ContinuousLinearMap.inl ℝ Plane ℝ)

variable {F : Plane × ℝ → E}

lemma parDS (h : Sp F) : Sp (parD F) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

lemma parDer (h : Sp F) (x : Plane) (t : ℝ) :
    HasFDerivAt (fun z => F (z, t)) (parD F (x, t)) x := by
  have hh : HasFDerivAt (fun z => (z, t)) (ContinuousLinearMap.inl ℝ Plane ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_const _ _)
  exact ((h.differentiable (by simp) _).hasFDerivAt.comp x hh)

lemma parI (h : Sp F) (x : Plane) : Integrable (fun t => F (x, t)) ν :=
  (h.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc

lemma parH (h : Sp F) (x : Plane) : HasFDerivAt (parInt F) (parInt (parD F) x) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (parDS h).continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := ν)
    (F := fun z t => F (z, t)) (F' := fun z t => parD F (z, t)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (parI h z).aestronglyMeasurable)
    (parI h x) (parI (parDS h) x).aestronglyMeasurable ?_ (integrable_const _)
    (Eventually.of_forall fun t z _ => parDer h z t)
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht z hz => hC (z, t) ⟨hz, ht⟩

lemma parSn (n : ℕ) (h : Sp F) : ContDiff ℝ n (parInt F) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (parH h x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (parH h x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (parInt F) = parInt (parD F) from funext fun x => (parH h x).fderiv]
    exact ih (parDS h)

lemma parS (h : Sp F) : ContDiff ℝ ∞ (parInt F) := contDiff_infty.mpr (fun n => parSn n h)
end

/-! ## A radial primitive with an explicit curl error -/

section
def ray (u : V) (z : Plane × ℝ) := u (z.2 • z.1)

def line (u v : V) (z : Plane × ℝ) := z.1.1*ray u z + z.1.2*ray v z

def theta (u v : V) := parInt (line u v)

def rot (u v : V) (z : Plane) := dx v z - dy u z

def mom (w : V) := parInt (fun z => z.2*ray w z)

variable {u v : V}

lemma rayS (h : Sm u) : Sp (ray u) := h.comp (contDiff_snd.smul contDiff_fst)

lemma lineS (h : Sm u) (k : Sm v) : Sp (line u v) :=
  (contDiff_fst.fst.mul (rayS h)).add (contDiff_fst.snd.mul (rayS k))

lemma thetaS (h : Sm u) (k : Sm v) : Sm (theta u v) := parS (lineS h k)

lemma parDp {F : Plane × ℝ → ℝ} (h : Sp F) (e z : Plane) :
    dp e (parInt F) z = ∫ t : ℝ, dp e (fun x => F (x, t)) z ∂ν := by
  rw [dp, (parH h z).fderiv, parInt, ContinuousLinearMap.integral_apply (parI (parDS h) z)]
  simp only [dp, (parDer h z _).fderiv]

lemma rayD (h : Sm u) (e : Plane) (t : ℝ) :
    dp e (fun z => u (t • z)) = fun z => t*dp e u (t • z) := by
  have c : ContDiff ℝ ∞ (fun z : Plane => t • z) := by fun_prop
  have a : Along (fun z => t • z) e (t • e) :=
    fun z r => by dsimp; rw [smul_add, smul_comm t r]
  exact acDs h c a

lemma thD (h : Sm u) (k : Sm v) (z e : Plane) :
    dp e (theta u v) z =
    ∫ t : ℝ, (e.1*u (t • z)+z.1*(t*dp e u (t • z))+(e.2*v (t • z)+z.2*(t*dp e v (t • z)))) ∂ν := by
  have c (t : ℝ) : ContDiff ℝ ∞ (fun z : Plane => t • z) := by fun_prop
  rw [theta, parDp (lineS h k)]
  congr 1
  ext t
  have u' : Sm (fun z => u (t • z)) := h.comp (c t)
  have v' : Sm (fun z => v (t • z)) := k.comp (c t)
  simp only [line, ray, dAdd (contDiff_fst.mul u') (contDiff_snd.mul v'), dMul contDiff_fst u',
    dMul contDiff_snd v', dX, dY, rayD h, rayD k]

lemma intRay (h : Sm u) (z : Plane) :
    (∫ t : ℝ, u (t • z)+t*dp z u (t • z) ∂ν) = u z := by
  let w := fun t : ℝ => t*u (t • z)
  have hd (t : ℝ) : HasDerivAt w (u (t • z)+t*dp z u (t • z)) t := by
    have hv : HasDerivAt (fun r : ℝ => u (r • z)) (dp z u (t • z)) t := by
      simpa using lineD h 0 z t
    simpa [w] using (hasDerivAt_id' t).fun_mul hv
  have c : Continuous (fun t : ℝ => t • z) := by fun_prop
  have ci : Continuous (fun t : ℝ => u (t • z)+t*dp z u (t • z)) :=
    (h.continuous.comp c).add (continuous_id.mul ((cdp h z).comp c))
  rw [ν, seg, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (ci.intervalIntegrable 0 1)]
  simp [w]
end

section
variable {u v w : V}

lemma rotS (h : Sm u) (k : Sm v) : Sm (rot u v) :=
  (sdp k ax).sub (sdp h ay)

lemma momS (h : Sm w) : Sm (mom w) := parS (contDiff_snd.mul (rayS h))

lemma intR (h : Sm u) (z : Plane) :
    Integrable (fun t : ℝ => u (t • z)+t*dp z u (t • z)) ν := by
  have c : Continuous (fun t : ℝ => t • z) := by fun_prop
  exact ((h.continuous.comp c).add (continuous_id.mul ((cdp h z).comp c))).integrableOn_Icc

lemma momI (h : Sm w) (z : Plane) : Integrable (fun t : ℝ => t*w (t • z)) ν :=
  parI (contDiff_snd.mul (rayS h)) z

lemma thetaX (h : Sm u) (k : Sm v) (z : Plane) :
    dx (theta u v) z = u z + z.2*mom (rot u v) z := by
  rw [dx, thD h k, mom, parInt, ← intRay h z, ← integral_const_mul]
  dsimp only [ray]
  rw [← integral_add (intR h z) ((momI (rotS h k) z).const_mul _)]
  congr 1
  ext t
  rw [dp_eq u _ z]
  dsimp [ray, rot, dx, dy, ax]
  ring

lemma thetaY (h : Sm u) (k : Sm v) (z : Plane) :
    dy (theta u v) z = v z - z.1*mom (rot u v) z := by
  rw [dy, thD h k, mom, parInt, ← intRay k z, ← integral_const_mul]
  dsimp only [ray]
  rw [← integral_sub (intR k z) ((momI (rotS h k) z).const_mul _)]
  congr 1
  ext t
  rw [dp_eq v _ z]
  dsimp [ray, rot, dx, dy, ay]
  ring

lemma momT {w : ℕ → V} (h : ∀ n, Sm (w n)) (r : Run Q w (fun _ => 0)) :
    Run Q (fun n => mom (w n)) (fun _ => 0) := by
  obtain ⟨C, hC⟩ := r.b
  have bd (n : ℕ) (z : Plane) (hz : z ∈ K) :
      ∀ᵐ t : ℝ ∂ν, ‖t*w n (t • z)‖ ≤ C := by
    apply (ae_restrict_mem measurableSet_Icc).mono
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      (hC n _ (kc.smul_mem_of_zero_mem k0 hz ht))
  refine ⟨fun n => (momS (h n)).continuous.continuousOn, ⟨C, fun n z hz => ?_⟩, fun z hz => ?_⟩
  · have mv' : ν.real univ = 1 := by simp [ν, seg, Measure.real, Real.volume_Icc]
    simpa [mv', Real.norm_eq_abs, mom, parInt, ray] using norm_integral_le_of_norm_le_const (bd n z hz)
  · have ht : ∀ᵐ t : ℝ ∂ν, Tendsto (fun n => t*w n (t • z)) atTop (𝓝 0) := by
      apply (ae_restrict_mem measurableSet_Icc).mono
      intro t ht
      simpa using (r.t _ (qc.smul_mem_of_zero_mem q0 hz ht)).const_mul t
    have lim := tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (momI (h n) z).aestronglyMeasurable) (integrable_const _)
      (fun n => bd n z (qk hz)) ht
    simpa [mom, parInt, ray] using lim
end

/-! ## A smooth truncation of slope between zero and one -/

section
open Real

def step (x : ℝ) := smoothTransition (x-2)

def χ (t : ℝ) := ∫ x in (2:ℝ)..t, step x

lemma stepS : ContDiff ℝ ∞ step := smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma stepC : Continuous step := stepS.continuous

lemma dχ (t : ℝ) : HasDerivAt χ (step t) t :=
  intervalIntegral.integral_hasDerivAt_right (stepC.intervalIntegrable 2 t)
    (stepC.stronglyMeasurableAtFilter _ _) stepC.continuousAt

lemma χS : ContDiff ℝ ∞ χ := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (dχ t).differentiableAt, ?_⟩
  rw [show deriv χ = step from funext fun t => (dχ t).deriv]
  exact stepS

lemma stepP (x : ℝ) : 0 ≤ step x := smoothTransition.nonneg _

lemma stepL (x : ℝ) : step x ≤ 1 := smoothTransition.le_one _

lemma χZ {t : ℝ} (ht : t ≤ 2) : χ t = 0 := by
  have a : EqOn step (fun _ => 0) (uIcc 2 t) := by
    rw [uIcc_of_ge ht]
    exact fun x hx => smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.2)
  rw [χ, intervalIntegral.integral_congr a]
  simp

lemma χP (t : ℝ) : 0 ≤ χ t := by
  rcases le_total t 2 with h|h
  · rw [χZ h]
  · exact intervalIntegral.integral_nonneg h fun x _ => stepP x

lemma χL {t : ℝ} (ht : 0 ≤ t) : χ t ≤ t := by
  rcases le_total t 2 with h|h
  · exact (χZ h).trans_le ht
  have g := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => 1) h
    (stepC.intervalIntegrable 2 t) intervalIntegrable_const (fun x _ => stepL x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at g
  unfold χ
  linarith

lemma χH (t : ℝ) : t ≤ χ t + 3 := by
  rcases le_total t 3 with h|h
  · linarith [χP t]
  have a : EqOn step (fun _ => 1) (uIcc 3 t) := by
    rw [uIcc_of_le h]
    exact fun x hx => smoothTransition.one_of_one_le (by linarith [hx.1])
  have g := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (stepC.intervalIntegrable 2 3) (stepC.intervalIntegrable 3 t)
  rw [intervalIntegral.integral_congr a, intervalIntegral.integral_const, smul_eq_mul] at g
  change χ 3 + _ = χ t at g
  linarith [χP 3]
end

/-! ## Smooth extensions of the square root and reciprocal -/

section
open Real

def reg (t : ℝ) := 1/2 + (t-1/2)*smoothTransition (2*t-1)

def radS (t : ℝ) := √(reg t)

def invS (t : ℝ) := 1/(2*reg t)

lemma regP (t : ℝ) : 0 < reg t := by
  by_cases a : 2*t-1 ≤ 0
  · norm_num [reg, smoothTransition.zero_of_nonpos a]
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by linarith) (smoothTransition.nonneg _))

lemma regE {t : ℝ} (ht : 1 ≤ t) : reg t = t := by
  rw [reg, smoothTransition.one_of_one_le (by linarith)]
  ring

lemma regS : ContDiff ℝ ∞ reg := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => smoothTransition (2*t-1)) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul h)

lemma srad : ContDiff ℝ ∞ radS := regS.sqrt fun t => (regP t).ne'

lemma sinv : ContDiff ℝ ∞ invS := contDiff_const.div (contDiff_const.mul regS)
  fun t => (mul_pos zero_lt_two (regP t)).ne'

lemma radE {t : ℝ} (ht : 1 ≤ t) : radS t = √t := by rw [radS, regE ht]

lemma invE {t : ℝ} (ht : 1 ≤ t) : invS t = 1/(2*t) := by rw [invS, regE ht]

lemma dradE {t : ℝ} (ht : 1 < t) : deriv radS t = 1/(2*√t) := by
  exact ((hasDerivAt_sqrt (show t ≠ 0 by linarith)).congr_of_eventuallyEq
    (show radS =ᶠ[𝓝 t] Real.sqrt from (lt_mem_nhds ht).mono fun _ h => radE h.le)).deriv

lemma dinvE {t : ℝ} (ht : 1 < t) : deriv invS t = -1/(2*t^2) := by
  have a : HasDerivAt (fun x : ℝ => 1/(2*x)) (-1/(2*t^2)) t := by
    convert (hasDerivAt_const t (1:ℝ)).fun_div ((hasDerivAt_id' t).const_mul 2)
      (show 2*t ≠ 0 by linarith) using 1
    all_goals try rfl
    all_goals try ring
  exact (a.congr_of_eventuallyEq (show invS =ᶠ[𝓝 t] (fun x => 1/(2*x)) from
    (lt_mem_nhds ht).mono fun _ h => invE h.le)).deriv

lemma dComp {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) {u : V} (k : Sm u) (e : Plane) :
    dp e (fun z => F (u z)) = fun z => deriv F (u z)*dp e u z := by
  ext z
  have du : HasDerivAt (fun t : ℝ => u (z + t • e)) (dp e u z) 0 := by
    simpa using lineD k z e 0
  have dv : HasDerivAt (fun t : ℝ => F (u (z + t • e))) (dp e (fun y => F (u y)) z) 0 := by
    simpa [Function.comp_def] using lineD (h.comp k) z e 0
  exact dv.unique (((h.differentiable (by simp) (u z)).hasDerivAt).comp_of_eq 0 du (by simp))

lemma overOne {a p q : ℝ} {f h : J} (e : Eqn a p q f h) (z) : 1 < T f h z := by
  unfold T
  linarith [e.one z, e.flip.one z]
end

section
variable {S : Set Plane} {u w : ℕ → V} {v y : V}

lemma Run.comp {F : ℝ → ℝ} (h : Run S u v) (c : Continuous F) :
    Run S (fun n z => F (u n z)) (fun z => F (v z)) := by
  obtain ⟨C, hC⟩ := h.b
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨fun n => c.comp_continuousOn (h.c n),
    ⟨D, fun n z hz => hD _ (abs_le.mp (hC n z hz))⟩,
    fun z hz => c.continuousAt.tendsto.comp (h.t z hz)⟩

lemma Run.congr (h : Run S u v) (e : ∀ n, u n = w n) (f : ∀ z, v z = y z) :
    Run S w y := (funext e : u = w) ▸ (funext f : v = y) ▸ h

lemma Run.lim (h : Run S u v) (f : ∀ z, v z = y z) : Run S u y := h.congr (fun _ => rfl) f

lemma Run.sq (h : Run S u v) : Run S (fun n z => (u n z)^2) (fun z => (v z)^2) :=
  h.comp (continuous_id.pow 2)

lemma Run.scD {F : ℝ → ℝ} (h : Run S u v) (k : ∀ n, Sm (u n)) (c : ContDiff ℝ ∞ F)
    {e : Plane} (d : Run S (fun n => dp e (u n)) y) :
    Run S (fun n => dp e (fun z => F (u n z))) (fun z => deriv F (v z)*y z) :=
  ((h.comp (c.continuous_deriv (by simp))).mul d).congr
    (fun n => (dComp c (k n) e).symm) (fun _ => rfl)
end

/-! ## A phase for smooth approximations to the pair -/

section
def fieldX (B : ℝ) (w t : V) (z : Plane) := -(dy w z * invS (t z)) - (B / 2)*z.2

def fieldY (B : ℝ) (w t : V) (z : Plane) := dx w z * invS (t z) + (B / 2)*z.1

def phase (B : ℝ) (w t : V) := theta (fieldX B w t) (fieldY B w t)

def errorF (B : ℝ) (w t : V) := rot (fieldX B w t) (fieldY B w t)

variable (B : ℝ) {w t : V}

lemma fieldXS (h : Sm w) (k : Sm t) : Sm (fieldX B w t) :=
  ((sdp h ay).mul (sinv.comp k)).neg.sub (contDiff_const.mul contDiff_snd)

lemma fieldYS (h : Sm w) (k : Sm t) : Sm (fieldY B w t) :=
  ((sdp h ax).mul (sinv.comp k)).add (contDiff_const.mul contDiff_fst)

lemma phaseS (h : Sm w) (k : Sm t) : Sm (phase B w t) :=
  thetaS (fieldXS B h k) (fieldYS B h k)

lemma errS (h : Sm w) (k : Sm t) : Sm (errorF B w t) :=
  rotS (fieldXS B h k) (fieldYS B h k)

lemma errE (h : Sm w) (k : Sm t) :
    errorF B w t = fun z => L 1 w z * invS (t z) +
      (dx w z * dx t z + dy w z * dy t z) * deriv invS (t z) + B := by
  have c : Sm (fun z => invS (t z)) := sinv.comp k
  have hx : Sm (fun z : Plane => B/2*z.1) := contDiff_const.mul contDiff_fst
  have hy : Sm (fun z : Plane => B/2*z.2) := contDiff_const.mul contDiff_snd
  ext z
  unfold errorF rot fieldX fieldY
  simp only [L, dx, dy,
    dAdd ((sdp h ax).mul c) hx, dSub ((sdp h ay).mul c).neg hy, dNeg ((sdp h ay).mul c),
    dMul (sdp h _) c, dComp sinv k, dSc (B/2) contDiff_fst, dSc (B/2) contDiff_snd, dX, dY]
  simp [ax, ay]
  ring

def phaseX (B : ℝ) (v : V) (z : Plane) := dx v z + B*z.2/2

def phaseY (B : ℝ) (v : V) (z : Plane) := dy v z - B*z.1/2

lemma phaseXE (h : Sm w) (k : Sm t) :
    phaseX B (phase B w t) = fun z => -(dy w z * invS (t z)) + z.2*mom (errorF B w t) z := by
  ext z
  rw [phaseX, phase, thetaX (fieldXS B h k) (fieldYS B h k), errorF]
  unfold fieldX
  ring

lemma phaseYE (h : Sm w) (k : Sm t) :
    phaseY B (phase B w t) = fun z => dx w z * invS (t z) - z.1*mom (errorF B w t) z := by
  ext z
  rw [phaseY, phase, thetaY (fieldXS B h k) (fieldYS B h k), errorF]
  unfold fieldY
  ring
end

/-! ## Vanishing of the curl error in the limit -/

section
variable {f h : J} {g k : R} (s : Series 1 1 f g) (t : Series 1 1 h k)

def tau (n : ℕ) (z : Plane) := s.u n z + t.u n z

def difV (n : ℕ) (z : Plane) := s.u n z - t.u n z

lemma tauS (n : ℕ) : Sm (tau s t n) := (s.sm n).add (t.sm n)

lemma difS (n : ℕ) : Sm (difV s t n) := (s.sm n).sub (t.sm n)

lemma tauR : Run K (tau s t) (T f h) := s.rv.add t.rv

lemma tauX : Run K (fun n => dx (tau s t n)) (fun z => (jg f z).1 + (jg h z).1) :=
  (s.rx.add t.rx).congr (fun n => (dAdd (s.sm n) (t.sm n) ax).symm) (fun _ => rfl)

lemma tauY : Run K (fun n => dy (tau s t n)) (fun z => (jg f z).2 + (jg h z).2) :=
  (s.ry.add t.ry).congr (fun n => (dAdd (s.sm n) (t.sm n) ay).symm) (fun _ => rfl)

lemma difX : Run K (fun n => dx (difV s t n)) (fun z => (jg f z).1 - (jg h z).1) :=
  (s.rx.sub t.rx).congr (fun n => (dSub (s.sm n) (t.sm n) ax).symm) (fun _ => rfl)

lemma difY : Run K (fun n => dy (difV s t n)) (fun z => (jg f z).2 - (jg h z).2) :=
  (s.ry.sub t.ry).congr (fun n => (dSub (s.sm n) (t.sm n) ay).symm) (fun _ => rfl)

lemma difL : Run Q (fun n => L 1 (difV s t n)) (fun z => -ev g z - -ev k z) :=
  (s.rl.sub t.rl).congr (fun n => (lSub (s.sm n) (t.sm n) 1).symm) (fun _ => rfl)

variable {l B : ℝ}
  (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f))

/- The difference of the equations implies that the curl of the phase field
tends to zero. Only the Laplacian of the difference occurs, which allows
the bounded convergence argument even near a corner. -/
lemma errR (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run Q (fun n => errorF B (difV u v n) (tau u v n)) (fun _ => 0) := by
  have a := (tauR u v).comp sinv.continuous
  have b := (tauR u v).comp (sinv.continuous_deriv (by simp))
  have r := (((difL u v).mul a.q).add
    (((((difX u v).mul (tauX u v)).add ((difY u v).mul (tauY u v))).mul b).q)).add (runC Q B)
  refine r.congr (fun n => (errE B (difS u v n) (tauS u v n)).symm) ?_
  intro z
  rw [rhsE e.l.pos e.r.pos, rhsE e.r.pos e.l.pos, ts f h, invE (overOne e z).le, dinvE (overOne e z)]
  have ht := tp e z
  simp only [H, inv_one, one_pow, one_mul]
  field_simp
  ring
end

/-! ## Limits of the adjusted phase derivatives and the amplitude -/

section
def velo (f h : J) (z : Plane) : Plane :=
  (-(((jg f z).2 - (jg h z).2)/(2*T f h z)), ((jg f z).1 - (jg h z).1)/(2*T f h z))

def gRoot (f h : J) (z : Plane) : Plane :=
  (1/(2*rootT f h z)) • (jg f z + jg h z)

def amp (f h : J) (z : Plane) := χ (rootT f h z)

def ga (f h : J) (z : Plane) : Plane := step (rootT f h z) • gRoot f h z

def ampN (t : V) (z : Plane) := χ (radS (t z))

lemma ampS {t : V} (h : Sm t) : Sm (ampN t) := χS.comp (srad.comp h)

variable {f h : J} {l B : ℝ}
  (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f))

def argN (n : ℕ) := phase B (difV u v n) (tau u v n)

lemma argS (n : ℕ) : Sm (argN u v n) := phaseS B (difS u v n) (tauS u v n)

lemma remT (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run Q (fun n => mom (errorF B (difV u v n) (tau u v n))) (fun _ => 0) :=
  momT (fun n => errS B (difS u v n) (tauS u v n)) (errR e u v)

lemma argX (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run Q (fun n => phaseX B (argN u v n)) (fun z => (velo f h z).1) := by
  have b := (remT e u v)
  have c := ((difY u v).mul ((tauR u v).comp sinv.continuous)).q
  refine ((c.sc (-1)).add ((fixed Q continuous_snd).mul b)).congr ?_ ?_
  · intro n
    rw [argN, phaseXE B (difS u v n) (tauS u v n)]
    simp
  · intro z
    simp only [velo, invE (overOne e z).le]
    ring

lemma argY (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run Q (fun n => phaseY B (argN u v n)) (fun z => (velo f h z).2) := by
  have c := ((difX u v).mul ((tauR u v).comp sinv.continuous)).q
  refine (c.sub ((fixed Q continuous_fst).mul (remT e u v))).congr
    (fun n => (phaseYE B (difS u v n) (tauS u v n)).symm) ?_
  intro z
  simp only [velo, invE (overOne e z).le]
  ring

lemma radR (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run K (fun n z => radS (tau u v n z)) (rootT f h) :=
  ((tauR u v).comp srad.continuous).lim fun z => radE (overOne e z).le

lemma ampR (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run K (fun n => ampN (tau u v n)) (amp f h) :=
  (radR e u v).comp χS.continuous

lemma ampX (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run K (fun n => dx (ampN (tau u v n))) (fun z => (ga f h z).1) := by
  have c := (tauR u v).scD (tauS u v) srad (tauX u v)
  refine ((radR e u v).scD (fun n => srad.comp (tauS u v n)) χS c).lim ?_
  intro z
  rw [(dχ _).deriv, dradE (overOne e z)]
  rfl

lemma ampY (e : Eqn 1 (l+B) (l-B) f h)
    (u : Series 1 1 f (rhs 1 (l+B) f h)) (v : Series 1 1 h (rhs 1 (l-B) h f)) : Run K (fun n => dy (ampN (tau u v n))) (fun z => (ga f h z).2) := by
  have c := (tauR u v).scD (tauS u v) srad (tauY u v)
  refine ((radR e u v).scD (fun n => srad.comp (tauS u v n)) χS c).lim ?_
  intro z
  rw [(dχ _).deriv, dradE (overOne e z)]
  rfl
end

/-! ## Extension of the truncated test by zero -/

section
open Real

def trial (u v : V) (z : Plane) : ℂ :=
  ((u z * cos (v z) : ℝ) : ℂ) + ((u z * sin (v z) : ℝ) : ℂ) * Complex.I

def cutTrial (u v : V) := Q.indicator (trial u v)

variable {u v : V}

lemma trialS (hu : Sm u) (hv : Sm v) : Zs (trial u v) :=
  (liftC (hu.mul hv.cos)).add ((liftC (hu.mul hv.sin)).mul contDiff_const)

lemma trialRe (u v : V) : ur (trial u v) = fun z => u z*cos (v z) := by
  ext z; simp only [ur, trial, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re]; ring

lemma trialIm (u v : V) : ui (trial u v) = fun z => u z*sin (v z) := by
  ext z; simp only [ui, trial, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]; ring

lemma cutIn (u v : V) {z : Plane} (hz : z ∈ Q) : cutTrial u v =ᶠ[𝓝 z] trial u v :=
  (show ∀ᶠ y in 𝓝 z, y ∈ Q from qo.mem_nhds hz).mono fun _ h => indicator_of_mem h _

lemma cutOut {t : V} (ht : Sm t) (hb : Bd t 2) (v : V) {z : Plane} (hz : z ∉ Q) :
    cutTrial (ampN t) v =ᶠ[𝓝 z] 0 := by
  by_cases hk : z ∈ K
  · have h : radS (t z) < 2 := by
      rw [hb _ ⟨hk, hz⟩, radE (by norm_num), Real.sqrt_lt' (by norm_num)]
      norm_num
    filter_upwards [((srad.comp ht).continuous.continuousAt.eventually (gt_mem_nhds h))] with y hy
    by_cases a : y ∈ Q
    · simp [cutTrial, a, trial, ampN, χZ (show radS (t y) ≤ 2 from le_of_lt hy)]
    · simp [cutTrial, a]
  · filter_upwards [kcp.isClosed.isOpen_compl.mem_nhds hk] with y hy
    exact indicator_of_notMem (fun h => hy (qk h)) _

lemma cutS {t : V} (ht : Sm t) (hb : Bd t 2) (hv : Sm v) : Zs (cutTrial (ampN t) v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ Q
  · exact (trialS (ampS ht) hv).contDiffAt.congr_of_eventuallyEq (cutIn _ _ hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (cutOut ht hb _ hz)

lemma cutSupp {t : V} (ht : Sm t) (hb : Bd t 2) (v : V) : tsupport (cutTrial (ampN t) v) ⊆ Q := by
  intro z hz
  exact by_contra fun h => notMem_tsupport_iff_eventuallyEq.mpr (cutOut ht hb v h) hz

lemma cutMass (u v : V) : mass (cutTrial u v) = mass (trial u v) := by
  apply aequal
  intro z hz
  rw [(cutIn u v hz).eq_of_nhds]

lemma cutEnergy (u v : V) (B : ℝ) :
    quadraticForm 1 B (cutTrial u v) = quadraticForm 1 B (trial u v) := by
  apply aequal
  intro z hz
  rw [magneticX, magneticY, (cutIn u v hz).fderiv_eq, (cutIn u v hz).eq_of_nhds]
  rfl
end

/-! ## Rayleigh quotients of the complex trial functions -/

section
open Real

def cost (B : ℝ) (u v : V) (z : Plane) :=
  (dx u z)^2 + (dy u z)^2 + (u z)^2 * ((phaseX B v z)^2 + (phaseY B v z)^2)

lemma trialMass (u v : V) : mass (trial u v) = avg (fun z => (u z)^2) := by
  rw [massE, trialRe, trialIm]
  apply aequal
  intro z _
  simp only [dm, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

lemma pairSq (a b c s : ℝ) (h : c^2 + s^2 = 1) :
    (a*c - b*s)^2 + (a*s + b*c)^2 = a^2 + b^2 := by
  calc
    _ = (a^2+b^2)*(c^2+s^2) := by ring
    _ = _ := by rw [h, mul_one]

lemma trialEnergy {u v : V} (hu : Sm u) (hv : Sm v) (B : ℝ) :
    quadraticForm 1 B (trial u v) = avg (cost B u v) := by
  rw [energyE (trialS hu hv), trialRe, trialIm]
  apply aequal
  intro z _
  have h1 := pairSq (dx u z) (u z * phaseX B v z) _ _ (cos_sq_add_sin_sq (v z))
  have h2 := pairSq (dy u z) (u z * phaseY B v z) _ _ (cos_sq_add_sin_sq (v z))
  simp only [kinE, mag, mx, my, dx, dy, inv_one, one_pow, one_mul, dMul hu hv.cos, dMul hu hv.sin,
    dCos hv, dSin hv, cost]
  unfold phaseX phaseY dx dy at *
  linear_combination h1+h2

lemma upperRay {w : Z} (hw : Zs w) (hs : tsupport w ⊆ Q) (B : ℝ) :
    lowestEigenvalue 1 B * mass w ≤ quadraticForm 1 B w := by
  by_cases hm : 0 < mass w
  · have hp : HasCompactSupport w := kcp.of_isClosed_subset (isClosed_tsupport _) (hs.trans qk)
    exact (le_div_iff₀ hm).mp (csInf_le (sBdd 1 B) ⟨w, hw, hp, hs, hm, rfl⟩)
  have h0 : 0 ≤ mass w := ann (fun z _ => sq_nonneg _)
  rw [le_antisymm (not_lt.mp hm) h0, mul_zero]
  exact qpos _ _ _

lemma trialRay {t v : V} (ht : Sm t) (hb : Bd t 2) (hv : Sm v) (B : ℝ) :
    lowestEigenvalue 1 B * avg (fun z => (ampN t z)^2) ≤ avg (cost B (ampN t) v) := by
  have h := upperRay (cutS ht hb hv) (cutSupp ht hb v) B
  rw [cutMass, cutEnergy, trialMass, trialEnergy (ampS ht) hv] at h
  exact h
end

/-! ## The limiting upper estimate on the square -/

section
def costI (f h : J) (z : Plane) := mag (ga f h z) + (amp f h z)^2 * mag (velo f h z)

variable {l B : ℝ} {f h : J}

lemma limitRay (e : Eqn 1 (l+B) (l-B) f h) :
    lowestEigenvalue 1 B * avg (fun z => (amp f h z)^2) ≤ avg (costI f h) := by
  obtain ⟨u⟩ := e.l.s
  obtain ⟨v⟩ := e.r.s
  have rm := (ampR e u v).q.sq
  have re : Run Q (fun n => cost B (ampN (tau u v n)) (argN u v n)) (costI f h) :=
    ((ampX e u v).q.sq.add (ampY e u v).q.sq).add
      (rm.mul ((argX e u v).sq.add (argY e u v).sq))
  refine le_of_tendsto_of_tendsto' (rm.avg.const_mul (lowestEigenvalue 1 B)) re.avg ?_
  intro n
  apply trialRay (tauS u v n) _ (argS u v n)
  intro z hz
  rw [tau, u.bd n z hz, v.bd n z hz]
  norm_num

lemma velC (e : Eqn 1 (l+B) (l-B) f h) : Continuous (velo f h) := by
  have d : Continuous (fun z => 2*T f h z) := continuous_const.mul (ct _ _)
  have p (z : Plane) : 2*T f h z ≠ 0 := (mul_pos zero_lt_two (tp e z)).ne'
  exact ((((cg f).snd.sub (cg h).snd).div d p).neg).prodMk (((cg f).fst.sub (cg h).fst).div d p)

lemma grRoot (e : Eqn 1 (l+B) (l-B) f h) : Gr (rootT f h) (gRoot f h) := (grT e).sqrt (tp e)

lemma grAmp (e : Eqn 1 (l+B) (l-B) f h) : Gr (amp f h) (ga f h) :=
  (grRoot e).comp (F := χ) (F' := step) (fun _ => dχ _) (stepC.comp (cr _ _))

lemma ampB (e : Eqn 1 (l+B) (l-B) f h) : Bd (amp f h) 0 := by
  intro z hz
  apply χZ
  rw [rootT, tbd e z hz]
  exact ((Real.sqrt_lt' (by norm_num : (0:ℝ)<2)).mpr (by norm_num)).le

lemma costIC (e : Eqn 1 (l+B) (l-B) f h) : Continuous (costI f h) := by
  have g := grAmp e
  have v := velC e
  exact ((g.cg.fst.pow 2).add (g.cg.snd.pow 2)).add
    ((g.c.pow 2).mul ((v.fst.pow 2).add (v.snd.pow 2)))
end

/-! ## Testing the coupled equations with the truncated square root -/

section
def mult (f h : J) (z : Plane) := (1/2) * (amp f h z * rootT f h z)

def gMult (f h : J) (z : Plane) :=
  ((1/2:ℝ) • (rootT f h z • ga f h z + amp f h z • gRoot f h z))

variable {l B : ℝ} {f h : J}

lemma grMult (e : Eqn 1 (l+B) (l-B) f h) : Gr (mult f h) (gMult f h) :=
  ((grAmp e).mul (grRoot e)).sc (1/2)

lemma mBd (e : Eqn 1 (l+B) (l-B) f h) : Bd (mult f h) 0 := by
  intro z hz
  rw [mult, ampB e z hz, zero_mul, mul_zero]

/- Write r for the square root of T. The sum of the weak equations with
multiplier r χ(r) / 2 yields the amplitude identity. In the trial energy
we may replace the slope by its square and r χ(r) by χ(r) squared,
since both changes decrease the nonnegative terms. -/
lemma upperId (e : Eqn 1 (l+B) (l-B) f h) (z : Plane) :
    step (rootT f h z) * mag (gRoot f h z) +
      amp f h z * rootT f h z * mag (velo f h z) =
    l * (amp f h z * rootT f h z) +
      (EL 1 (l+B) f h (mult f h) (gMult f h) z + EL 1 (l-B) h f (mult f h) (gMult f h) z) := by
  have r : 0 < rootT f h z := Real.sqrt_pos.mpr (tp e z)
  have s : (rootT f h z)^2 = T f h z := Real.sq_sqrt (tp e z).le
  simp only [EL, ts f h, mult, gMult, ga, gRoot, velo, mag, H, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_add, Prod.snd_add, inv_one, one_pow, one_mul]
  rw [← s]
  field_simp
  ring

lemma upperPoint (e : Eqn 1 (l+B) (l-B) f h) (z : Plane) :
    costI f h z ≤ l * (amp f h z * rootT f h z) +
      (EL 1 (l+B) f h (mult f h) (gMult f h) z + EL 1 (l-B) h f (mult f h) (gMult f h) z) := by
  rw [← upperId e z, costI]
  apply add_le_add
  · have s := stepP (rootT f h z)
    have m : 0 ≤ mag (gRoot f h z) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have a : mag (ga f h z) = step (rootT f h z)^2 * mag (gRoot f h z) := by
      simp only [ga, mag, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]
    rw [a, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s (stepL _)) m
  · rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (χL (Real.sqrt_nonneg _)) (χP _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
end

/-! ## A bound below the spectral threshold of the square -/

section
lemma meanSq {u : V} (h : Continuous u) : avg u ^ 2 ≤ avg (fun z => (u z)^2) := by
  have a : Continuous (fun z => 2*avg u*u z) := continuous_const.mul h
  have b : Continuous (fun _ : Plane => (avg u)^2) := continuous_const
  have t : 0 ≤ avg (fun z => ((u z)^2 - 2*avg u*u z) + (avg u)^2) := by
    apply ann
    intro z _
    nlinarith [sq_nonneg (u z - avg u)]
  erw [aadd (ac ((h.pow 2).sub a)) (ac b), asub (ac (h.pow 2)) (ac a), asc, aconst] at t
  change avg u ^ 2 ≤ avg (u^2)
  linarith

lemma scalarAvg {E l M x y : ℝ} (hl : 0 ≤ l) (hm : l ≤ M) (he : M < E)
    (hx : 0 ≤ x) (h : x^2 ≤ y) (k : E*y ≤ l*(y+3*x)) :
    x ≤ 3*M/(E-M) := by
  have p : 0 < E-M := sub_pos.mpr he
  rw [le_div_iff₀ p]
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0, zero_mul]; linarith
  apply le_of_mul_le_mul_right _ h0
  have b : 0 ≤ y+3*x := by nlinarith
  have a := k.trans (mul_le_mul_of_nonneg_right hm b)
  nlinarith only [a, mul_le_mul_of_nonneg_left h p.le]

variable {l B M : ℝ} {f h : J}

lemma upperMag (e : Eqn 1 (l+B) (l-B) f h) : lowestEigenvalue 1 B * avg (fun z => (amp f h z)^2) ≤
    l * avg (fun z => amp f h z * rootT f h z) := by
  have g := grMult e
  have a := cel e g
  have b := cel e.flip g
  have c : Continuous (fun z => l * (amp f h z * rootT f h z)) :=
    continuous_const.mul ((grAmp e).c.mul (cr f h))
  have k := amono (ac (costIC e)) (ac (c.add (a.add b))) (fun z _ => upperPoint e z)
  erw [aadd (ac c) (ac (a.add b)), aadd (ac a) (ac b), euler0 e g (mBd e),
    euler0 e.flip g (mBd e), asc] at k
  simpa using (limitRay e).trans k

lemma upperBound (e : Eqn 1 (l+B) (l-B) f h) (hm : l ≤ M) (he : M < lowestEigenvalue 1 B) :
    avg (rootT f h) ≤ 3*M/(lowestEigenvalue 1 B-M)+3 := by
  have c := (grAmp e).c
  have r := cr f h
  have hl : 0 ≤ l := by linarith [e.l.par, e.r.par]
  have ha : 0 ≤ avg (amp f h) := ann fun _ _ => χP _
  have k := amono (ac (c.mul r)) (ac ((c.pow 2).add (continuous_const (y := (3:ℝ)) |>.mul c)))
    (fun z _ => show amp f h z * rootT f h z ≤ (amp f h z)^2 + 3*amp f h z by
      have g : rootT f h z ≤ amp f h z + 3 := χH _
      nlinarith [mul_le_mul_of_nonneg_left g (show 0 ≤ amp f h z from χP _)])
  erw [aadd (ac (c.pow 2)) (ac (continuous_const.mul c)), asc] at k
  have a := scalarAvg hl hm he ha (meanSq c)
    ((upperMag e).trans (mul_le_mul_of_nonneg_left k hl))
  have b := amono (ac r) (ac (c.add (continuous_const (y := (3:ℝ))))) (fun z _ => χH _)
  erw [aadd (ac c) (ac continuous_const), aconst] at b
  exact b.trans (add_le_add_left a _)
end

/-! ## Continuation in the spectral parameter and the rectangle comparison -/

section
lemma startSquare (B : ℝ) : Hit 1 (|B|+B) (|B|-B) := by
  rcases le_total 0 B with h|h
  · rw [abs_of_nonneg h, sub_self]
    exact base zero_lt_one (by linarith)
  rw [abs_of_nonpos h, neg_add_cancel]
  exact (base (p := -B-B) zero_lt_one (by linarith)).eqn.flip.hit

lemma square {B l : ℝ} (hl : |B| ≤ l) (hu : l < lowestEigenvalue 1 B) :
    Hit 1 (l+B) (l-B) := by
  have p : 0 ≤ l := (abs_nonneg _).trans hl
  have d := sub_pos.mpr hu
  refine walk (A := fun _ => 1) (B := fun t => t+B) (C := fun t => t-B)
    (M := 3*l/(lowestEigenvalue 1 B-l)+3) hl continuous_const
    (continuous_id.add continuous_const) (continuous_id.sub continuous_const)
    ?_ (startSquare B) (by positivity) ?_
  · intro t ht
    obtain ⟨a, b⟩ := abs_le.mp ht.1
    exact ⟨zero_lt_one, by linarith, by linarith⟩
  · exact fun _ ht _ _ _ e => upperBound e ht.2 hu

theorem rectangle (a B : ℝ) (ha : 0 < a) :
    lowestEigenvalue 1 B ≤ lowestEigenvalue a B := by
  by_contra! h
  obtain ⟨l, h1, h2⟩ := exists_between h
  have hl := (basicLower ha B).trans_lt h1
  have hp : 0 < l+B := by linarith [(neg_le_abs B).trans_lt hl]
  have hq : 0 < l-B := sub_pos.mpr ((le_abs_self _).trans_lt hl)
  exact h1.not_ge (magLower (shape ha hp hq (square hl.le h2)))
end

end MR
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_16152.main := by
  exact MR.rectangle
