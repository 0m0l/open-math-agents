import OMAStatements.S_mo_303312
import Mathlib

-- Credit: @pankajarm

open Filter Topology

namespace OMA.X303312

/-- A type synonym carrying the twisted norm. -/
def Tw (p : ℕ) (A : Type) : Type := A

section
variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [NormedCommRing A] [IsUltrametricDist A]

instance twAddCommGroup : AddCommGroup (Tw p A) := inferInstanceAs (AddCommGroup A)

def ofT {p : ℕ} {A : Type} (x : Tw p A) : A := x
def toT (p : ℕ) {A : Type} (a : A) : Tw p A := a

lemma pinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by
  have := hp.out.pos
  positivity

noncomputable def twNorm : AddGroupNorm (Tw p A) where
  toFun x := ‖ofT x‖ ^ ((p : ℝ)⁻¹)
  map_zero' := by
    show ‖(0 : A)‖ ^ ((p : ℝ)⁻¹) = 0
    rw [norm_zero, Real.zero_rpow (pinv_pos p).ne']
  add_le' x y := by
    show ‖ofT x + ofT y‖ ^ ((p : ℝ)⁻¹) ≤ ‖ofT x‖ ^ ((p : ℝ)⁻¹) + ‖ofT y‖ ^ ((p : ℝ)⁻¹)
    have h := IsUltrametricDist.norm_add_le_max (ofT x) (ofT y)
    have h1 : 0 ≤ ‖ofT x‖ ^ ((p : ℝ)⁻¹) := by positivity
    have h2 : 0 ≤ ‖ofT y‖ ^ ((p : ℝ)⁻¹) := by positivity
    rcases le_total ‖ofT x‖ ‖ofT y‖ with hxy | hxy
    · rw [max_eq_right hxy] at h
      have := Real.rpow_le_rpow (norm_nonneg _) h (pinv_pos p).le
      linarith
    · rw [max_eq_left hxy] at h
      have := Real.rpow_le_rpow (norm_nonneg _) h (pinv_pos p).le
      linarith
  neg' x := by
    show ‖-ofT x‖ ^ ((p : ℝ)⁻¹) = ‖ofT x‖ ^ ((p : ℝ)⁻¹)
    rw [norm_neg]
  eq_zero_of_map_eq_zero' x hx := by
    have hx' : ‖ofT x‖ ^ ((p : ℝ)⁻¹) = 0 := hx
    rw [Real.rpow_eq_zero (norm_nonneg _) (pinv_pos p).ne'] at hx'
    exact norm_eq_zero.1 hx'

noncomputable instance twNormed : NormedAddCommGroup (Tw p A) := (twNorm p A).toNormedAddCommGroup

lemma tw_norm (x : Tw p A) : ‖x‖ = ‖ofT x‖ ^ ((p : ℝ)⁻¹) := rfl

lemma ofT_sub (x y : Tw p A) : ofT (x - y) = ofT x - ofT y := rfl

instance twComplete [CompleteSpace A] : CompleteSpace (Tw p A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hv : CauchySeq (fun n => ofT (u n)) := by
    rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ ((p : ℝ)⁻¹)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [dist_eq_norm, tw_norm, ofT_sub] at h
    rw [dist_eq_norm]
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le (pinv_pos p)).1 h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨toT p a, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 ha).rpow_const
    (p := (p : ℝ)⁻¹) (Or.inr (pinv_pos p).le)
  rw [Real.zero_rpow (pinv_pos p).ne'] at h0
  exact h0

variable (K : Type) [NontriviallyNormedField K] [NormedAlgebra K A] [CharP K p]

instance twModule : Module K (Tw p A) where
  smul c x := toT p ((c ^ p) • ofT x)
  one_smul x := by
    show (1 : K) ^ p • ofT x = ofT x
    simp
  mul_smul c d x := by
    show (c * d) ^ p • ofT x = c ^ p • d ^ p • ofT x
    rw [mul_pow, mul_smul]
  smul_zero c := by
    show c ^ p • (0 : A) = 0
    simp
  smul_add c x y := by
    show c ^ p • (ofT x + ofT y) = c ^ p • ofT x + c ^ p • ofT y
    rw [smul_add]
  add_smul c d x := by
    show (c + d) ^ p • ofT x = c ^ p • ofT x + d ^ p • ofT x
    rw [add_pow_char, add_smul]
  zero_smul x := by
    show (0 : K) ^ p • ofT x = 0
    rw [zero_pow hp.out.ne_zero, zero_smul]

lemma tw_smul (c : K) (x : Tw p A) : ofT (c • x) = c ^ p • ofT x := rfl

noncomputable instance twNormedSpace : NormedSpace K (Tw p A) where
  norm_smul_le c x := by
    rw [tw_norm, tw_norm, tw_smul, norm_smul, norm_pow,
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.pow_rpow_inv_natCast (norm_nonneg _) hp.out.ne_zero]

end

section
variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [NormedCommRing A]
  [IsUltrametricDist A] [CompleteSpace A] [CharP A p] [PerfectRing A p]

lemma key_bound_of_charP (K : Type) [NontriviallyNormedField K] [NormedAlgebra K A] [CharP K p] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a : A, ‖a‖ ≤ D * ‖a ^ p‖ ^ ((p : ℝ)⁻¹) := by
  let φl : A →ₗ[K] Tw p A :=
    { toFun := fun a => toT p (a ^ p)
      map_add' := fun a b => by
        show (a + b) ^ p = a ^ p + b ^ p
        rw [add_pow_char]
      map_smul' := fun c a => by
        show (c • a) ^ p = c ^ p • a ^ p
        exact smul_pow c a p }
  let φ : A →L[K] Tw p A := φl.mkContinuous 1 (fun a => by
    show ‖a ^ p‖ ^ ((p : ℝ)⁻¹) ≤ 1 * ‖a‖
    rw [one_mul]
    calc ‖a ^ p‖ ^ ((p : ℝ)⁻¹) ≤ (‖a‖ ^ p) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' a hp.out.pos) (pinv_pos p).le
      _ = ‖a‖ := Real.pow_rpow_inv_natCast (norm_nonneg _) hp.out.ne_zero)
  have hbij : Function.Bijective (fun a : A => a ^ p) := PerfectRing.bijective_frobenius
  have hker : LinearMap.ker (φ : A →ₗ[K] Tw p A) = ⊥ :=
    LinearMap.ker_eq_bot.2 hbij.1
  have hrange : LinearMap.range (φ : A →ₗ[K] Tw p A) = ⊤ :=
    LinearMap.range_eq_top.2 hbij.2
  let e := ContinuousLinearEquiv.ofBijective φ hker hrange
  refine ⟨max ‖(e.symm : Tw p A →L[K] A)‖ 1, le_max_right _ _, fun a => ?_⟩
  have h1 : e.symm (toT p (a ^ p)) = a := by
    have : e a = toT p (a ^ p) := rfl
    rw [← this, e.symm_apply_apply]
  have h2 := (e.symm : Tw p A →L[K] A).le_opNorm (toT p (a ^ p))
  have h3 : ‖toT p (a ^ p)‖ = ‖a ^ p‖ ^ ((p : ℝ)⁻¹) := rfl
  rw [ContinuousLinearEquiv.coe_coe, h1, h3] at h2
  calc ‖a‖ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma key_bound (K : Type) [NontriviallyNormedField K] [NormedAlgebra K A] : ∃ D : ℝ, 1 ≤ D ∧ ∀ a : A, ‖a‖ ≤ D * ‖a ^ p‖ ^ ((p : ℝ)⁻¹) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨1, le_rfl, fun a => ?_⟩
    rw [Subsingleton.elim a 0, norm_zero]
    positivity
  · haveI : CharP K p := ((algebraMap K A).charP_iff_charP p).2 inferInstance
    exact key_bound_of_charP K

lemma iter_bound (D : ℝ) (hD : 1 ≤ D) (hb : ∀ a : A, ‖a‖ ≤ D * ‖a ^ p‖ ^ ((p : ℝ)⁻¹)) :
    ∀ m : ℕ, ∀ a : A, ‖a‖ ≤ D ^ 2 * ‖a ^ (p ^ m)‖ ^ (((p : ℝ)⁻¹) ^ m) := by
  have hp0 := pinv_pos p
  intro m
  induction m with
  | zero =>
    intro a
    simp only [pow_zero, pow_one, Real.rpow_one]
    nlinarith [norm_nonneg a, one_le_pow₀ (n := 2) hD]
  | succ m ih =>
    intro a
    have h1 := hb a
    have h2 := ih (a ^ p)
    rw [← pow_mul, ← pow_succ'] at h2
    have h3 : ‖a ^ p‖ ^ ((p : ℝ)⁻¹) ≤
        (D ^ 2) ^ ((p : ℝ)⁻¹) * ‖a ^ p ^ (m + 1)‖ ^ (((p : ℝ)⁻¹) ^ (m + 1)) := by
      calc ‖a ^ p‖ ^ ((p : ℝ)⁻¹) ≤ (D ^ 2 * ‖a ^ p ^ (m + 1)‖ ^ (((p : ℝ)⁻¹) ^ m)) ^ ((p : ℝ)⁻¹) :=
            Real.rpow_le_rpow (norm_nonneg _) h2 hp0.le
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
            ← pow_succ]
    have h4 : (D ^ 2) ^ ((p : ℝ)⁻¹) ≤ D := by
      have : (D ^ 2) ^ ((p : ℝ)⁻¹) = D ^ (2 * (p : ℝ)⁻¹) := by
        rw [Real.rpow_mul (by linarith), Real.rpow_two]
      rw [this]
      calc D ^ (2 * (p : ℝ)⁻¹) ≤ D ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le hD
            have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
            rw [← div_eq_mul_inv, div_le_one (by linarith)]
            exact h2p
        _ = D := Real.rpow_one D
    have h5 : 0 ≤ ‖a ^ p ^ (m + 1)‖ ^ (((p : ℝ)⁻¹) ^ (m + 1)) := by positivity
    calc ‖a‖ ≤ D * ‖a ^ p‖ ^ ((p : ℝ)⁻¹) := h1
      _ ≤ D * ((D ^ 2) ^ ((p : ℝ)⁻¹) * ‖a ^ p ^ (m + 1)‖ ^ (((p : ℝ)⁻¹) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ D * (D * ‖a ^ p ^ (m + 1)‖ ^ (((p : ℝ)⁻¹) ^ (m + 1))) := by gcongr
      _ = D ^ 2 * ‖a ^ p ^ (m + 1)‖ ^ (((p : ℝ)⁻¹) ^ (m + 1)) := by ring

end

end OMA.X303312

open OMA.X303312 in
theorem OMA.solution : type_of% @OMA.S_mo_303312.main := by
  intro p _ K A _ _ _ _ _ _ _
  obtain ⟨D, hD, hb⟩ := key_bound (p := p) (A := A) K
  refine ⟨D ^ 2, fun a ⟨M, hM⟩ => ?_⟩
  have hp0 := pinv_pos p
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hbound : ∀ m : ℕ, ‖a‖ ≤ D ^ 2 * M' ^ (((p : ℝ)⁻¹) ^ m) := by
    intro m
    calc ‖a‖ ≤ D ^ 2 * ‖a ^ (p ^ m)‖ ^ (((p : ℝ)⁻¹) ^ m) := iter_bound D hD hb m a
      _ ≤ D ^ 2 * M' ^ (((p : ℝ)⁻¹) ^ m) := by
          gcongr
          exact (hM _).trans (le_max_left _ _)
  have hlt : (p : ℝ)⁻¹ < 1 := by
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hexp : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hlt
  have hlim : Tendsto (fun m : ℕ => D ^ 2 * M' ^ (((p : ℝ)⁻¹) ^ m)) atTop (𝓝 (D ^ 2 * 1)) := by
    have := ((Real.continuousAt_const_rpow (a := M') (b := 0) (by linarith)).tendsto).comp hexp
    rw [Real.rpow_zero] at this
    exact tendsto_const_nhds.mul this
  rw [mul_one] at hlim
  exact ge_of_tendsto' hlim hbound
