import OMAStatements.S_mo_249151
import Mathlib

open OMA.S_mo_249151.Collar

private lemma quad (a b c : ℝ) : deriv (fun t : ℝ => a + t * b + t * t * c) 0 = b := by
  simpa using (((hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)).fun_add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c)).deriv

private lemma localDeriv {n : ℕ} {U : Set (V n)} (ho : IsOpen U) {x : V n} (hx : x ∈ U)
    (v : V n) {f g : V n → ℝ} (h : ∀ y ∈ U, f y = g y) : D f x v = D g x v :=
  Filter.EventuallyEq.deriv_eq
    ((((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ))).eventually_mem (ho.mem_nhds (by simpa using hx))).mono fun _ ht => h _ ht)

private lemma eqMean {n : ℕ} {U : Set (V n)} (ho : IsOpen U) {b : Field n}
    (hb : gaussian U b) {x : V n} (hx : x ∈ U) : rate b x = mean b x := by
  have hz (i j : Fin n) : D (fun y => b y (E i) N) x (E j) = 0 := by
    rw [localDeriv ho hx (E j) (g := fun _ => 0) (fun y hy => (hb y hy).2 i)]; simp [D]
  simp [rate, mean, hz]

theorem OMA.solution : type_of% @OMA.S_mo_249151.main := by
  intro n _
  refine ⟨fun F x => rate (osc F) x, fun U ho F => ⟨fun _ hb x hx => ⟨rfl, eqMean ho hb hx⟩, ?_⟩⟩
  intro g hg hf
  have h (x : V n) (hx : x ∈ U) (v u w : V n) : fundamental F x v u w = g x u w := by
    have hp (z : V n) : 0 ≤ g x z z := by
      by_cases hz : z = 0
      · simp [hz]
      · exact ((hg.2 x hx).2 z hz).le
    have inner (z : V n) : deriv (fun r : ℝ => F x (z + r • w) ^ 2 / 2) 0 = g x z w := by
      rw [show (fun r : ℝ => F x (z + r • w) ^ 2 / 2) =
          (fun r : ℝ => g x z z / 2 + r * g x z w + r * r * (g x w w / 2)) by
        funext r; rw [hf x hx, Real.sq_sqrt (hp _)]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [(hg.2 x hx).1 w z]; ring]
      exact quad _ _ _
    unfold fundamental
    simp only [inner, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    simp [quad (g x v w) (g x u w) 0]
  have hb (x : V n) (hx : x ∈ U) (u w : V n) : osc F x u w = g x u w := h x hx N u w
  refine ⟨h, ⟨fun hh x hx => by simpa only [hb x hx] using hh x hx,
    fun hh x hx => by simpa only [hb x hx] using hh x hx⟩, fun hgb x hx => ?_⟩
  rw [← eqMean ho hgb hx]
  have hd (i j : Fin n) :
      D (fun y => osc F y (E i) (E j)) x N = D (fun y => g y (E i) (E j)) x N :=
    localDeriv ho hx N (fun y hy => hb y hy _ _)
  simp only [rate, meanTrace, gram, hb x hx, hd]
