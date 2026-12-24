import OMAStatements.S_arxiv_1910_04486
import Mathlib

open OMA.S_arxiv_1910_04486

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04486.main := by
  intro c θ a hc hθ ha haδ
  have hθ1 : 0 < θ - 1 := by linarith
  have hθ0 : 0 < θ := by linarith
  set B : ℝ := (θ - 1) / (c * θ) with hBdef
  have hB : 0 < B := by positivity
  set K : ℝ := B ^ (θ - 1) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hB _
  have hδ : delta0 c θ = K / (c * θ) := by
    simp only [delta0]; ring
  have hδ0 : 0 < delta0 c θ := by rw [hδ]; positivity
  set q : ℝ := 1 / (θ - 1) with hqdef
  have hq : 0 < q := by positivity
  have hp : θ / (θ - 1) = 1 + q := by
    rw [hqdef]; field_simp; ring
  have hKq : K ^ q = B := by
    rw [hKdef, ← Real.rpow_mul hB.le, hqdef, mul_one_div_cancel hθ1.ne', Real.rpow_one]
  have hys : 0 < θ * delta0 c θ - a := by nlinarith
  have hcK : c * (θ * delta0 c θ - a) + c * a = K := by
    rw [hδ]; field_simp; ring
  have hcB : c * (1 + q) * B = 1 := by
    rw [hqdef, hBdef]; field_simp; ring
  have hg0 : 0 < g c θ a 0 := by
    simp only [g, mul_zero, zero_add, sub_zero]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hgs : g c θ a (θ * delta0 c θ - a) = a - delta0 c θ := by
    simp only [g]
    rw [hcK, hp, Real.rpow_add hK, Real.rpow_one, hKq]
    have : K * B = (θ - 1) * delta0 c θ := by
      rw [hδ, hBdef]; field_simp
    rw [this]; ring
  have hcont : ContinuousOn (g c θ a) (Set.Icc 0 (θ * delta0 c θ - a)) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have hpos : 0 < c * y + c * a := by
      have := hy.1; positivity
    show ContinuousAt (fun y => (c * y + c * a) ^ (θ / (θ - 1)) - y) y
    apply ContinuousAt.sub _ continuousAt_id
    apply ContinuousAt.rpow_const (by fun_prop)
    exact Or.inl hpos.ne'
  have hanti : StrictAntiOn (g c θ a) (Set.Icc 0 (θ * delta0 c θ - a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hpos : 0 < c * x + c * a := by
      have := hx.1; positivity
    have hd : HasDerivAt (g c θ a)
        (c * (θ / (θ - 1)) * (c * x + c * a) ^ (θ / (θ - 1) - 1) - 1) x := by
      have h1 : HasDerivAt (fun y => c * y + c * a) c x := by
        simpa using ((hasDerivAt_id x).const_mul c).add_const (c * a)
      have h2 := (h1.rpow_const (p := θ / (θ - 1)) (Or.inl hpos.ne')).sub (hasDerivAt_id x)
      exact h2
    rw [hd.deriv, hp, add_sub_cancel_left]
    have hlt : c * x + c * a < K := by rw [← hcK]; nlinarith [hx.2]
    have : (c * x + c * a) ^ q < K ^ q := Real.rpow_lt_rpow hpos.le hlt hq
    rw [hKq] at this
    have hc1 : 0 < c * (1 + q) := by positivity
    have := mul_lt_mul_of_pos_left this hc1
    linarith
  refine ⟨hg0, hys, hgs, hanti, ?_⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (g c θ a (θ * delta0 c θ - a)) (g c θ a 0) := by
    rw [hgs]; constructor <;> linarith
  obtain ⟨y₀, hy₀, hgy₀⟩ := intermediate_value_Icc' hys.le hcont hmem
  have hy0ne : y₀ ≠ 0 := by
    rintro rfl; linarith
  refine ⟨y₀, ⟨⟨lt_of_le_of_ne hy₀.1 (Ne.symm hy0ne), hy₀.2⟩, hgy₀⟩, ?_⟩
  rintro z ⟨hz, hgz⟩
  have hz' : z ∈ Set.Icc 0 (θ * delta0 c θ - a) := ⟨hz.1.le, hz.2⟩
  exact hanti.injOn hz' hy₀ (by rw [hgz, hgy₀])
