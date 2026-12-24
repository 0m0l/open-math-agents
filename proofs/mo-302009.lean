import OMAStatements.S_mo_302009

open OMA.S_mo_302009
open scoped Topology

namespace OMA.P_mo_302009

private def P : Quadratic := ⟨0, 0, 0, 1, 1, by norm_num⟩
private def Q : Quadratic := ⟨0, 0, -1, -1, 0, by norm_num⟩
private def turn (z : Plane) : Plane := (z.2, -z.1)

private lemma den (z : Plane) : denominator P Q z = (z.1 + z.2) * (z.1 ^ 2 + z.2 ^ 2) := by
  simp [denominator, P, Q, Quadratic.eval]
  ring

private lemma mem (z : Plane) : z ∈ domain P Q ↔ z.1 + z.2 ≠ 0 := by
  change denominator _ _ z ≠ 0 ↔ _
  rw [den, mul_ne_zero_iff, and_iff_left_of_imp]
  exact fun h hr => h (pow_eq_zero_iff two_ne_zero |>.1
    (by nlinarith [sq_nonneg (z.1 - z.2), sq_nonneg (z.1 + z.2)]))

private lemma field_eq (z : Plane) (hz : z ∈ domain P Q) : leafField P Q z = turn z := by
  have hd : denominator P Q z ≠ 0 := hz
  rw [den, mul_ne_zero_iff] at hd
  obtain ⟨h1, h2⟩ := hd
  unfold leafField turn
  rw [den]
  apply Prod.ext <;> simp [P, Q, Quadratic.eval] <;> field_simp <;> ring

private lemma ray {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (z v : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

private lemma conn (z : Plane) (hz : z ∈ domain P Q) (w : Plane → ℝ)
    (hwn : w z ≠ 0) (k : ℝ) (hw : HasDerivAt (fun t : ℝ => w (z + t • turn z)) k 0)
    (a b : ℝ) : connection (leafField P Q) (radialField w) z a b = b * k / w z := by
  have hE : (fun t : ℝ => leafField P Q (z + t • radialField w z)) =ᶠ[𝓝 0]
      fun t => turn (z + t • radialField w z) := by
    have ho : IsOpen (domain P Q) := by
      rw [show domain P Q = {z | z.1 + z.2 ≠ 0} from Set.ext mem]
      exact isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [(ho.preimage (f := fun t : ℝ => z + t • radialField w z) (by fun_prop)).mem_nhds
      (by simpa using hz)] with t ht
    exact field_eq _ ht
  have hB : bracket (leafField P Q) (radialField w) z = k • z := by
    unfold bracket
    rw [hE.deriv_eq, field_eq z hz]
    have h1 : HasDerivAt (fun t : ℝ => turn (z + t • radialField w z)) (turn (radialField w z)) 0 :=
      (ray z.2 _ 0).prodMk (ray z.1 _ 0).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => radialField w (z + t • turn z)) _ 0 :=
      hw.fun_smul (ray z _ 0)
    rw [h1.deriv, h2.deriv]
    apply Prod.ext <;> simp [radialField, turn]
  have hr : z.2 * z.2 + z.1 * z.1 ≠ 0 := fun h =>
    (mem z).1 hz (by rw [show z.1 = 0 by nlinarith, show z.2 = 0 by nlinarith, add_zero])
  unfold connection
  rw [hB, field_eq z hz]
  simp only [determinant, radialField, turn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [div_eq_div_iff (by convert mul_ne_zero hwn hr using 1; ring) hwn]
  ring

lemma bothExamples : type_of% @OMA.S_mo_302009.main := by
  refine ⟨P, Q, ⟨(1, 0), (mem _).2 (by norm_num)⟩,
    ⟨fun _ => 1, ⟨contDiffOn_const, fun _ _ => one_ne_zero⟩, fun z hz => ?_⟩,
    ⟨fun z => Real.exp (z.1 - z.2), ⟨by fun_prop, fun z _ => Real.exp_ne_zero _⟩, ?_⟩⟩
  · refine ⟨1, fun t => Real.exp t • z, 0, 1, one_pos, by simp, one_ne_zero, fun t _ => ?_⟩
    have hm : Real.exp t • z ∈ domain P Q := by
      rw [mem] at hz ⊢
      simpa [← mul_add] using hz
    refine ⟨hm, by simpa [radialField] using (Real.hasDerivAt_exp t).smul_const z, ?_⟩
    exact (conn _ hm (fun _ => 1) one_ne_zero 0 (hasDerivAt_const _ _) _ _).trans (by simp)
  · rintro z hz ⟨ε, γ, a, b, hε, hγ, hb, h⟩
    obtain ⟨_, _, hc⟩ := h 0 ⟨neg_lt_zero.2 hε, hε⟩
    rw [hγ, conn z hz (fun z => Real.exp (z.1 - z.2)) (Real.exp_ne_zero _) _
      ((ray z.1 (turn z).1 0).fun_sub (ray z.2 (turn z).2 0)).exp] at hc
    rw [mem] at hz
    simp [turn, hb, Real.exp_ne_zero, add_comm z.2, hz] at hc

end OMA.P_mo_302009

theorem OMA.solution : type_of% @OMA.S_mo_302009.main :=
  OMA.P_mo_302009.bothExamples
