import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R2
import Mathlib

-- Reduction DirichletCharacter.distinct_prop_lt.R2.H2.R1
-- Credit: @TexanJimBo
-- uses note #1854056
-- uses note #1854073

/-!
Separate the Fourier certificate from the arithmetic of one character.
The test in Prüzelius, doi:10.5281/zenodo.24665041, Propositions 2.1
and 3.1, suggests scaling the sign radius to one and normalizing the
full cosine transform at zero. Truncation then leaves a positive
semidefinite remainder, since the omitted frequencies have nonpositive
density. The second input is an upper estimate for the in-band pair
measure on the actual half-open window. The kernel argument below
keeps the Cauchy weight, requires no assumption of distinct ordinates,
and does not identify negative ordinates with positive ones.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R2_H2_R1

open ZetaZeros Finset

/-- A character-independent test. G can be the normalized full cosine
transform. The truncated transform minus G is positive semidefinite. -/
def H1 : Prop :=
  ∃ F G : ℝ → ℝ, Continuous F ∧ (∀ t, 0 ≤ G t) ∧ G 0 = 1 ∧
    F 0 + (∫ a in Set.Icc (-1:ℝ) 1, |a| * F a) ≤ 1321/1000 ∧
    let K := fun t : ℝ => ∫ a in Set.Icc (-1:ℝ) 1, F a * Real.cos (a*t)
    ∀ (x : ℂ → ℝ) (s : Finset ℂ) (c : ℂ → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (K (x i-x j) - G (x i-x j))

/-- Weak upper pair correlation, only on the unit band. The limiting
measure has unit mass at zero and density |a|. A fixed tolerance of
one thousandth per zero suffices for each continuous test. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ F : ℝ → ℝ, Continuous F →
  ∃ T₀ : ℝ, ∀ T ≥ T₀,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
    let m := fun z : ℂ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)
    let x := fun z : ℂ => Real.log T * z.im
    let K := fun t : ℝ => ∫ a in Set.Icc (-1:ℝ) 1, F a * Real.cos (a*t)
    ∑ i ∈ Z, ∑ j ∈ Z, m i * m j * K (x i-x j) / (1 + (i.im/2-j.im/2)^2) ≤
      (F 0 + (∫ a in Set.Icc (-1:ℝ) 1, |a| * F a) + 1/1000) *
        (N (DirichletCharacter.LFunction χ) T (2*T) : ℝ)

/-- Multiplication by the Cauchy weight preserves nonnegative quadratic
forms. Eliminate one index, then use two smaller forms. The proof does
not assume that the ordinates are distinct. -/
lemma cauchy_factor (x y : ℝ) :
    (1+x^2)*(1+y^2) = 1+(x-y)^2+2*x*y+x^2*y^2 := by ring

lemma weighted_entry (a b r x y : ℝ) :
    let u := a / (1+x^2)
    let v := b / (1+y^2)
    a * b * r / (1+(x-y)^2) =
      u * v * r + 2 * (u*x * (v*y) * r / (1+(x-y)^2)) +
      u*x^2 * (v*y^2) * r / (1+(x-y)^2) := by
  dsimp only
  have hx : 0 < 1+x^2 := by positivity
  have hy : 0 < 1+y^2 := by positivity
  have hxy : 0 < 1+(x-y)^2 := by positivity
  field_simp
  ring

lemma weighted_nonneg (s : Finset ℂ) (R : ℂ → ℂ → ℝ) (u : ℂ → ℝ)
    (h : ∀ (t : Finset ℂ) (a : ℂ → ℝ),
      0 ≤ ∑ i ∈ t, ∑ j ∈ t, a i * a j * R i j) (c : ℂ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * R i j / (1 + (u i-u j)^2) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert z s hz ih =>
    let x (i : ℂ) := u i - u z
    let b (i : ℂ) := c i / (1 + x i ^ 2)
    let p (i : ℂ) := b i * x i
    let q (i : ℂ) := b i * x i ^ 2
    let W (a : ℂ → ℝ) (i j : ℂ) := a i * a j * R i j / (1 + (u i-u j)^2)
    have shrink (a : ℂ → ℝ) (ha : a z = 0) :
        0 ≤ ∑ i ∈ insert z s, ∑ j ∈ insert z s, W a i j := by
      simpa only [W, sum_insert hz, ha, zero_mul, mul_zero, zero_div, sum_const_zero,
        zero_add] using (show 0 ≤ ∑ i ∈ s, ∑ j ∈ s, W a i j from ih a)
    have hp := shrink p (by simp [p,x])
    have hq := shrink q (by simp [q,x])
    have hw (i j : ℂ) : W c i j = b i * b j * R i j + 2 * W p i j + W q i j := by
      have he := weighted_entry (c i) (c j) (R i j) (x i) (x j)
      dsimp only at he
      rw [show x i - x j = u i - u j by dsimp [x]; ring] at he
      exact he
    change 0 ≤ ∑ i ∈ insert z s, ∑ j ∈ insert z s, W c i j
    simp only [hw, sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (add_nonneg (h _ b) (mul_nonneg (by norm_num) hp)) hq

lemma diagonal_budget (s : Finset ℂ) (m u x : ℂ → ℝ) (K G : ℝ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hg : ∀ t, 0 ≤ G t) (hg0 : G 0 = 1)
    (hr : ∀ (t : Finset ℂ) (a : ℂ → ℝ), 0 ≤ ∑ i ∈ t, ∑ j ∈ t,
      a i * a j * (K (x i-x j) - G (x i-x j))) :
    ∑ i ∈ s, (m i)^2 ≤ ∑ i ∈ s, ∑ j ∈ s,
      m i * m j * K (x i-x j) / (1 + (u i-u j)^2) := by
  classical
  have hR := weighted_nonneg s (fun i j => K (x i-x j) - G (x i-x j)) u hr m
  simp only [mul_sub, sub_div, sum_sub_distrib] at hR
  refine le_trans ?_ (sub_nonneg.mp hR)
  refine sum_le_sum ?_
  intro i hi
  have hnn (j : ℂ) (_ : j ∈ s) :
      0 ≤ m i * m j * G (x i-x j) / (1 + (u i-u j)^2) :=
    div_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (hg _)) (by positivity)
  simpa [hg0,pow_two] using (single_le_sum hnn hi)

lemma multiplicity_step (m : ℕ) : 3*m ≤ m^2+2 := by
  by_cases hm : m < 2
  · interval_cases m <;> decide
  have h : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  exact_mod_cast (show 3*(m:ℝ) ≤ (m:ℝ)^2 + 2 by nlinarith)

-- uses note #1854084
lemma mt_threshold_lt : (3 - montgomeryTaylorConst⁻¹) / 2 < (839 : ℝ) / 1000 := by
  let u := Real.sqrt 2
  let x := 1 / u
  have hu : 0 < u := by dsimp [u]; positivity
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx2 : x ^ 2 = 1 / 2 := by dsimp [x]; rw [div_pow, hu2]; norm_num
  have hx1 : x ≤ 1 := by nlinarith
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_le_one hx hx1
  have habs : |x| ≤ 1 := by rwa [abs_of_pos hx]
  have hc : 0 < Real.cos x := Real.cos_pos_of_le_one habs
  have hs_upper : Real.sin x ≤ (23 / 25) * x := by
    have h := (abs_le.mp (Real.sin_bound habs)).2
    rw [abs_of_pos hx,
      show x ^ 5 = x * (x ^ 2) ^ 2 by ring, show x ^ 3 = x * x ^ 2 by ring, hx2] at h
    linarith
  have hs_sq : Real.sin x ^ 2 ≤ ((23 / 25 : ℝ) * x) ^ 2 :=
    pow_le_pow_left₀ hs.le hs_upper _
  have hc_lower : (759 / 1000 : ℝ) < Real.cos x := by
    have hps := Real.sin_sq_add_cos_sq x
    rw [mul_pow, hx2] at hs_sq
    by_contra! h
    have hc_sq : Real.cos x ^ 2 ≤ (759 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hc.le h _
    linarith
  have hcot : (411 / 500 : ℝ) < x * (Real.cos x / Real.sin x) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hs).mpr
    have hle := mul_le_mul_of_nonneg_left hs_upper (by norm_num : (0 : ℝ) ≤ 411 / 500)
    have hlt := mul_lt_mul_of_pos_left hc_lower hx
    nlinarith
  have heq : montgomeryTaylorConst⁻¹ = 1 / 2 + x * (Real.cos x / Real.sin x) := by
    change (u * Real.tan x / (1 + Real.tan x / u))⁻¹ =
      1 / 2 + x * (Real.cos x / Real.sin x)
    rw [inv_div]
    have htan : Real.tan x ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_ne_zero hs.ne' hc.ne'
    calc
      (1 + Real.tan x / u) / (u * Real.tan x) =
          (u * Real.tan x)⁻¹ + (u ^ 2)⁻¹ := by
            field_simp [hu.ne', htan]
      _ = 1 / 2 + x * (Real.cos x / Real.sin x) := by
          simp [hu2, Real.tan_eq_sin_div_cos, inv_div, x, one_div,
            mul_comm, add_comm]
  rw [heq]
  linarith

section
open Filter Classical Set
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/DirichletCharacter.distinct_prop_lt.R1.lean#L59-L103 (via LTS Wiki)
lemma finite_window_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite := by
  by_cases h1 : χ = 1
  · have hM1 : M = 1 := by
      have hc := hχ
      rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hM1
    have hEq : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    rw [hEq]
    apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
    intro z ⟨hz0, hr0, hr1, hi0, hi1⟩
    refine ⟨?_, hz0⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
    linarith
  · have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction h1
    have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have h2ne : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by norm_num)
    have hloc : ∀ z : ℂ, ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0}).Finite := by
      intro z
      rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hcod
      · exact absurd (hzero (mem_univ (2 : ℂ))) h2ne
      · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
        obtain ⟨t, ht, hfin⟩ := hcod z (mem_univ z)
        refine ⟨t, ht, hfin.subset ?_⟩
        rintro s ⟨hst, hs0⟩
        exact ⟨hst, mem_univ s, by simpa using hs0⟩
    set Kbox : Set ℂ := (Icc (0 : ℝ) 1) ×ℂ (Icc T (2 * T))
    have hKc : IsCompact Kbox := isCompact_Icc.reProdIm isCompact_Icc
    choose t ht hfin using hloc
    obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
    have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0})).Finite :=
      I.finite_toSet.biUnion fun z _ => hfin z
    refine hfinU.subset ?_
    rintro ρ ⟨hρ0, hr0, hr1, hi0, hi1⟩
    have hρK : ρ ∈ Kbox := ⟨⟨hr0.le, hr1.le⟩, ⟨hi0.le, hi1⟩⟩
    obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
    exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ0⟩

end

lemma window_ratio (Z : Finset ℂ) (m : ℂ → ℕ)
    (h : (∑ i ∈ Z, (m i : ℝ)^2) ≤ 1322/1000 * (∑ i ∈ Z, (m i : ℝ))) :
    839 * (∑ i ∈ Z, m i) ≤ 1000 * Z.card := by
  have hp (i : ℂ) (_ : i ∈ Z) : 3*(m i:ℝ) ≤ (m i:ℝ)^2+2 := by
    exact_mod_cast multiplicity_step (m i)
  have hsum := sum_le_sum hp
  simp only [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hr : (839:ℝ) * (∑ i ∈ Z, (m i : ℝ)) ≤ 1000 * (Z.card:ℝ) := by
    linarith only [hsum,h]
  exact_mod_cast hr

theorem main : H1 → H2 → OMA.R_DirichletCharacter_distinct_prop_lt_R2.H2 := by
  classical
  rintro ⟨F,G,hF,hG,hG0,hcost,hrem⟩ hp M _ χ hχ
  refine ⟨839,1000,by decide,mt_threshold_lt,?_⟩
  intro j _
  obtain ⟨T₀,hT₀⟩ := hp M χ hχ F hF
  refine ⟨max T₀ 1, ?_⟩
  intro T hT
  have ht : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _ |>.trans hT)
  let Z := (finite_window_LFunction χ hχ ht).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) :=
    Set.Finite.coe_toFinset _
  let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  let x (z : ℂ) := Real.log T * z.im
  let u (z : ℂ) := z.im / 2
  let K := fun t : ℝ => ∫ a in Set.Icc (-1:ℝ) 1, F a * Real.cos (a*t)
  have hN : N (DirichletCharacter.LFunction χ) T (2*T) = ∑ z ∈ Z, m z := by
    dsimp only [N, Complex.zeroCountOn, m]
    rw [← hZ, finsum_mem_coe_finset]
  have hD : Nd (DirichletCharacter.LFunction χ) T (2*T) = Z.card := by simp [Nd, ← hZ]
  have hl := diagonal_budget Z (fun z => (m z:ℝ)) u x K G
    (fun z => Nat.cast_nonneg _) hG hG0 (hrem x)
  have hu := hT₀ T ((le_max_left _ _).trans hT) Z hZ
  have hcost' : F 0 + (∫ a in Set.Icc (-1:ℝ) 1, |a| * F a) + 1/1000 ≤ 1322/1000 := by
    linarith only [hcost]
  have hb := (hl.trans hu).trans (mul_le_mul_of_nonneg_right hcost' (Nat.cast_nonneg _))
  rw [hN, Nat.cast_sum] at hb
  have hr := window_ratio Z m hb
  rw [hN,hD]
  simpa only [Nat.mul_assoc] using
    (Nat.mul_le_mul_left j hr).trans (Nat.le_add_right _ (1000 * ∑ z ∈ Z, m z))

end OMA.R_DirichletCharacter_distinct_prop_lt_R2_H2_R1
