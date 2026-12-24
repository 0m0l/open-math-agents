import OMAStatements.S_mo_217723
import Mathlib

/-!
# A smooth invariant Hilbert metric with no nonconstant geodesics

Source: https://mathoverflow.net/questions/217723/equivariant-exponential-map-on-hilbert-manifolds
Credit: @Cameron-Lyons

Take D diagonal with dₙ = 2⁻ⁿ and B(u,v) = ⟪Du,Dv⟫. Let b be
the continuous functional with coefficients (0, d₁, d₂, …).
It does not have a B-gradient. Testing B(u,−) = b against the
coordinate vectors forces Du to be 1 in every positive coordinate.
Put g(x) = exp(b(x)) B. Reflection of coordinate zero is an
isometry fixing the origin. For a geodesic with nonzero velocity
v, testing the first variation against constant coordinate fields
would give

  B(2 (a + b(v) v) / B(v,v), −) = b

where a is its acceleration. This is impossible anywhere.

For the alternative convention that a Riemannian metric has to
be strong, there is no such failure. In a chart the metric map
to the dual then has a smooth inverse by openness and smoothness
of inversion of bounded isomorphisms. The very same equation now
solves smoothly for a. The Banach space ODE theorem gives a smooth
local flow for the geodesic spray. At zero velocity the linearized
equations are δx' = δv and δv' = 0, so the differential of the
time-one endpoint map in the velocity variable is the identity.
The inverse function theorem applies. Isometries preserve the
energy equation and hence carry these unique geodesics into one
another. Restricting at a fixed point to a small metric ball in
the tangent space gives an invariant neighborhood. For moving
basepoints one uses exp_{h p}(d h v) = h exp_p(v).
-/

namespace OMA.S_mo_217723

open Set Filter Function
open scoped Classical Topology ContDiff RealInnerProductSpace

noncomputable section

/-! ## A bounded injective diagonal operator -/

def diag (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) : H →L[ℝ] H :=
  lp.mapCLM 2 (E := fun _ : ℕ => ℝ) (F := fun _ => ℝ)
    (fun n => a n • ContinuousLinearMap.id ℝ ℝ) (K := 1) zero_le_one
    (by intro n; simpa [norm_smul, Real.norm_eq_abs] using ha n)

lemma diag_at (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (u : H) (i : ℕ) :
    diag a ha u i = a i * u i := rfl

def d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

def D := diag d <| by
  intro n
  rw [abs_of_pos (d_pos n)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma D_at (u : H) (n : ℕ) : D u n = d n * u n := rfl

lemma D_ne {v : H} (hv : v ≠ 0) : D v ≠ 0 := by
  intro h
  apply hv
  ext i
  have h' : d i * v i = 0 := by rw [← D_at, h]; rfl
  exact (mul_eq_zero.mp h').resolve_left (ne_of_gt (d_pos i))

def e (n : ℕ) : H := lp.single 2 n (1 : ℝ)

lemma D_e (n : ℕ) : D (e n) = d n • e n := by
  ext i
  change d i * e n i = d n * e n i
  by_cases h : i = n
  · rw [h]
  · simp [e, lp.single_apply, Pi.single_eq_of_ne h]

/-! ## A positive definite form and a covector -/

def B : Form := (innerSL ℝ (E := H)).bilinearComp D D

lemma B_at (u v : H) : B u v = ⟪D u, D v⟫ := rfl

lemma B_pos {v : H} (hv : v ≠ 0) : 0 < B v v :=
  real_inner_self_pos.mpr (D_ne hv)

lemma B_e (u : H) (n : ℕ) : B u (e n) = d n * D u n := by
  rw [B_at, D_e, real_inner_smul_right]
  simp [e, lp.inner_single_right]

def weights : H := ⟨d, by
  change Memℓp (E := fun _ : ℕ => ℝ) d 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (d_pos _), Real.rpow_ofNat]
  unfold d
  simp_rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

def b : H →L[ℝ] ℝ := innerSL ℝ (weights - e 0)

lemma b_e {n : ℕ} (hn : n ≠ 0) : b (e n) = d n := by
  change ⟪weights - e 0, e n⟫ = d n
  rw [inner_sub_left]
  simp [e, lp.inner_single_right, lp.single_apply, Pi.single_eq_of_ne hn, weights]

/-! ## The missing gradient and the weak metric -/

theorem not_represented (u : H) (h : ∀ w, B u w = b w) : False := by
  have hh : ∀ n : ℕ, n ≠ 0 → D u n = 1 := by
    intro n hn
    apply mul_left_cancel₀ (d_pos n).ne'
    rw [← B_e, h, b_e hn, mul_one]
  have ht := (lp.summable_inner (𝕜 := ℝ) (D u) (D u)).tendsto_atTop_zero
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).exists
  simp [hh n hn.ne'] at hlt

theorem mult_exp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : V) :
    ContDiff ℝ ∞ (fun x : H => Real.exp (b x) • T) ∧
    ∀ x u : H, fderiv ℝ (fun y : H => Real.exp (b y) • T) x u =
      (Real.exp (b x) * b u) • T := by
  refine ⟨b.contDiff.exp.smul_const T, ?_⟩
  intro x u
  rw [((b.hasFDerivAt (x := x)).exp.smul_const T).fderiv]
  rfl

def g (x : H) : Form := Real.exp (b x) • B

lemma g_at (x u v : H) : g x u v = Real.exp (b x) * B u v := rfl

theorem g_metric : metric g := by
  refine ⟨?_, ?_, fun x v hv => mul_pos (Real.exp_pos _) (B_pos hv)⟩
  · exact (mult_exp B).1
  · intro x v w
    rw [g_at, g_at, B_at, B_at, real_inner_comm]

theorem g_weak (x : H) : weakAt g x := by
  intro h
  obtain ⟨u, hu⟩ := h b
  apply not_represented (Real.exp (b x) • u)
  intro w
  rw [map_smul]
  change g x u w = b w
  rw [hu]

/-! ## An effective isometric action of the two-element group -/

def s (i : ℕ) : ℝ := if i = 0 then -1 else 1

def S := diag s (by intro i; by_cases h : i = 0 <;> simp [s, h])

lemma S_at (u : H) (i : ℕ) : S u i = s i * u i := rfl

lemma S_inv : Involutive S := by
  intro x
  ext i
  rw [S_at, S_at]
  by_cases h : i = 0 <;> simp [s, h]

lemma S_not_id : ∃ x, S x ≠ x := by
  refine ⟨e 0, fun h => ?_⟩
  have hh := congrArg (fun u : H => u 0) h
  change S (e 0) 0 = e 0 0 at hh
  rw [S_at] at hh
  norm_num [s, e, lp.single_apply] at hh

lemma S_B (u v : H) : B (S u) (S v) = B u v := by
  rw [B_at, B_at, lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [D_at, D_at, S_at, S_at, D_at, D_at]
  by_cases h : i = 0 <;> simp [s, h]

lemma S_b (u : H) : b (S u) = b u := by
  change ⟪weights - e 0, S u⟫ = ⟪weights - e 0, u⟫
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [S_at]
  by_cases h : i = 0
  · subst i
    have hz : (weights - e 0 : H) 0 = 0 := by
      change d 0 - e 0 0 = 0
      simp [d, e, lp.single_apply]
    rw [hz, inner_zero_left, inner_zero_left]
  · simp [s, h]

theorem S_isometric : isometricInvolution g S := by
  refine ⟨S_inv, S_not_id, ?_⟩
  intro x u v
  rw [g_at, S_b, S_B, g_at]

/-! ## Failure of the geodesic initial value problem -/

lemma dg (x u v w : H) :
    fderiv ℝ g x u v w = Real.exp (b x) * b u * B v w := by
  have heq : fderiv ℝ g x u = (Real.exp (b x) * b u) • B :=
    (mult_exp B).2 x u
  rw [heq]
  rfl

theorem impossible (x v : H) (hv : v ≠ 0) (a : H) :
    ¬ geodesicEquation g x v a := by
  intro he
  apply not_represented ((2 / B v v) • (a + b v • v))
  intro w
  have h := he w
  rw [g_at, dg, dg] at h
  have h' : 2 * (B a w + b v * B v w) = b w * B v v := by
    apply mul_left_cancel₀ (Real.exp_pos (b x)).ne'
    linear_combination h
  simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, h', mul_div_cancel_right₀ _ (B_pos hv).ne']

theorem no_exp (x : H) : ¬ ∃ E, localExponential g x E := by
  rintro ⟨E, h⟩
  obtain ⟨u, hu⟩ := S_not_id
  let : Nontrivial H := ⟨S u, u, hu⟩
  have hs : ∀ᶠ v in 𝓝[≠] (0 : H), ∃ γ, geodesicSegment g x v γ ∧ γ 1 = E v :=
    h.filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ v in 𝓝[≠] (0 : H), v ≠ 0 := self_mem_nhdsWithin
  obtain ⟨v, hv, γ, hγ, _⟩ := (hne.and hs).exists
  have he := (hγ.2.2 0 ⟨le_rfl, zero_le_one⟩).2
  rw [hγ.1, hγ.2.1] at he
  exact impossible x v hv _ he

end

end OMA.S_mo_217723

open OMA.S_mo_217723

theorem OMA.solution : type_of% @OMA.S_mo_217723.main := by
  exact ⟨g, S, g_metric, S_isometric, g_weak, impossible, no_exp⟩
