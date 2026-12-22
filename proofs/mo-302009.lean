import OMAStatements.S_mo_302009

open OMA.S_mo_302009
open scoped Topology

namespace OMA.P_mo_302009

private def P : Quadratic := ⟨0, 0, 0, 1, 1, Or.inr (Or.inl one_ne_zero)⟩
private def Q : Quadratic := ⟨0, 0, -1, -1, 0, Or.inl (neg_ne_zero.mpr one_ne_zero)⟩

private def turn (z : Plane) : Plane := (z.2, -z.1)
private def sumCoord (z : Plane) : ℝ := z.1 + z.2
private def radiusSq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

private lemma denominator_eq (z : Plane) :
    denominator P Q z = sumCoord z * radiusSq z := by
  simp [denominator, P, Q, Quadratic.eval, sumCoord, radiusSq]
  ring

private lemma mem_domain_iff (z : Plane) : z ∈ domain P Q ↔ sumCoord z ≠ 0 := by
  change denominator P Q z ≠ 0 ↔ _
  rw [denominator_eq, mul_ne_zero_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro hr
  have hx : z.1 = 0 := by unfold radiusSq at hr; nlinarith [sq_nonneg z.2]
  have hy : z.2 = 0 := by unfold radiusSq at hr; nlinarith [sq_nonneg z.1]
  exact h (by simp [sumCoord, hx, hy])

private lemma field_eq (z : Plane) (hz : z ∈ domain P Q) :
    leafField P Q z = turn z := by
  have hs := (mem_domain_iff z).mp hz
  have hd : denominator P Q z ≠ 0 := hz
  have hr : radiusSq z ≠ 0 := by
    intro h
    exact hd (by rw [denominator_eq, h, mul_zero])
  have hscale : radiusSq z / denominator P Q z = (sumCoord z)⁻¹ := by
    rw [denominator_eq]
    field_simp
  have hv : (P.eval z, Q.eval z) = sumCoord z • turn z := by
    apply Prod.ext <;> simp [P, Q, Quadratic.eval, sumCoord, turn] <;> ring
  change (radiusSq z / denominator P Q z) • (P.eval z, Q.eval z) = turn z
  rw [hscale, hv, smul_smul, inv_mul_cancel₀ hs, one_smul]

private lemma domain_open : IsOpen (domain P Q) := by
  have he : domain P Q = {z | sumCoord z ≠ 0} := Set.ext mem_domain_iff
  rw [he]
  exact isOpen_ne_fun (continuous_fst.add continuous_snd) continuous_const

private lemma ray_deriv (z v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

private lemma turn_ray_deriv (z v : Plane) :
    HasDerivAt (fun t : ℝ => turn (z + t • v)) (turn v) 0 := by
  have he : (fun t : ℝ => turn (z + t • v)) = fun t : ℝ => turn z + t • turn v := by
    funext t
    apply Prod.ext <;> simp [turn] <;> ring
  rw [he]
  exact ray_deriv _ _ _

private lemma bracket_eq (z : Plane) (hz : z ∈ domain P Q) (w : Plane → ℝ) (k : ℝ)
    (hw : HasDerivAt (fun t : ℝ => w (z + t • turn z)) k 0) :
    bracket (leafField P Q) (radialField w) z = k • z := by
  let W := radialField w z
  have hpath : Continuous (fun t : ℝ => z + t • W) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝 0, leafField P Q (z + t • W) = turn (z + t • W) := by
    have hz' : z + (0 : ℝ) • W ∈ domain P Q := by simpa using hz
    filter_upwards [(domain_open.preimage hpath).mem_nhds hz'] with t ht
    exact field_eq _ ht
  have hdE : deriv (fun t : ℝ => leafField P Q (z + t • W)) 0 = turn W :=
    ((turn_ray_deriv z W).congr_of_eventuallyEq he).deriv
  have hdW : deriv (fun t : ℝ => radialField w (z + t • turn z)) 0 =
      w z • turn z + k • z := by
    have hd := hw.smul (ray_deriv z (turn z) 0)
    change HasDerivAt (fun t : ℝ => radialField w (z + t • turn z))
      (w (z + (0 : ℝ) • turn z) • turn z + k • (z + (0 : ℝ) • turn z)) 0 at hd
    simpa only [zero_smul, add_zero] using hd.deriv
  unfold bracket
  rw [field_eq z hz, hdW, hdE]
  have hturn : turn W = w z • turn z := by
    apply Prod.ext <;> simp [W, radialField, turn] <;> ring
  rw [hturn]
  abel

private lemma connection_eq (z : Plane) (hz : z ∈ domain P Q) (w : Plane → ℝ)
    (hwn : w z ≠ 0) (k : ℝ) (hw : HasDerivAt (fun t : ℝ => w (z + t • turn z)) k 0)
    (a b : ℝ) :
    connection (leafField P Q) (radialField w) z a b = b * k / w z := by
  have hd : denominator P Q z ≠ 0 := hz
  have hr : radiusSq z ≠ 0 := by
    intro h
    exact hd (by rw [denominator_eq, h, mul_zero])
  unfold connection
  rw [bracket_eq z hz w k hw, field_eq z hz]
  have h1 : determinant (k • z) (radialField w z) = 0 := by
    simp [determinant, radialField]
    ring
  have h2 (c : ℝ) : determinant (turn z) (c • z) = c * radiusSq z := by
    simp [determinant, turn, radiusSq]
    ring
  rw [h1, h2]
  change (a * 0 + b * (k * radiusSq z)) / determinant (turn z) (w z • z) = _
  rw [h2]
  field_simp
  <;> ring

private lemma good_isocline (z : Plane) (hz : z ∈ domain P Q) :
    IsoclineThrough P Q (fun _ => 1) z := by
  refine ⟨1, fun t => Real.exp t • z, 0, 1, zero_lt_one, ?_, one_ne_zero, ?_⟩
  · simp
  · intro t _
    have hmem : Real.exp t • z ∈ domain P Q := by
      rw [mem_domain_iff]
      have he : sumCoord (Real.exp t • z) = Real.exp t * sumCoord z := by
        simp [sumCoord, mul_add]
      exact he ▸ mul_ne_zero (Real.exp_ne_zero t) ((mem_domain_iff z).mp hz)
    refine ⟨hmem, ?_, ?_⟩
    · simpa [radialField] using (Real.hasDerivAt_exp t).smul_const z
    · rw [connection_eq _ hmem (fun _ => 1) one_ne_zero 0 (hasDerivAt_const 0 (1 : ℝ))]
      norm_num

private noncomputable def badScale (z : Plane) : ℝ := Real.exp (z.1 - z.2)

private lemma bad_deriv (z : Plane) :
    HasDerivAt (fun t : ℝ => badScale (z + t • turn z)) (badScale z * sumCoord z) 0 := by
  have he : (fun t : ℝ => badScale (z + t • turn z)) =
      fun t : ℝ => Real.exp ((z.1 - z.2) + t * sumCoord z) := by
    funext t
    simp [badScale, turn, sumCoord]
    ring
  rw [he]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (sumCoord z)).const_add
    (z.1 - z.2)).exp
  simpa [badScale] using h

private lemma bad_no_isocline (z : Plane) (hz : z ∈ domain P Q) :
    ¬ IsoclineThrough P Q badScale z := by
  rintro ⟨ε, γ, a, b, hε, hγ, hb, h⟩
  obtain ⟨_, _, hc⟩ := h 0 ⟨by linarith, hε⟩
  rw [hγ, connection_eq z hz badScale (Real.exp_ne_zero _) _ (bad_deriv z)] at hc
  have hn : badScale z ≠ 0 := Real.exp_ne_zero _
  exact (div_ne_zero (mul_ne_zero hb (mul_ne_zero hn ((mem_domain_iff z).mp hz))) hn) hc

lemma bothExamples : type_of% @OMA.S_mo_302009.main := by
  refine ⟨P, Q, ⟨(1, 0), (mem_domain_iff _).mpr (by norm_num [sumCoord])⟩, ?_, ?_⟩
  · exact ⟨fun _ => 1, ⟨contDiff_const.contDiffOn, fun _ _ => one_ne_zero⟩, good_isocline⟩
  · refine ⟨badScale, ⟨?_, fun z _ => Real.exp_ne_zero _⟩, bad_no_isocline⟩
    exact (Real.contDiff_exp.comp (contDiff_fst.sub contDiff_snd)).contDiffOn

end OMA.P_mo_302009

theorem OMA.solution : type_of% @OMA.S_mo_302009.main :=
  OMA.P_mo_302009.bothExamples
