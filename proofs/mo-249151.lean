import OMAStatements.S_mo_249151
import Mathlib

namespace OMA_H_C
open OMA.S_mo_249151.Collar

lemma quad (a b c : ℝ) : deriv (fun t : ℝ => a + t * b + t * t * c) 0 = b := by
  have h := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c)
  have hh : deriv (fun t : ℝ => a + t * b + t * t * c) 0 = _ := h.deriv
  simpa using hh

lemma localDeriv {n : ℕ} {U : Set (V n)} (ho : IsOpen U) {x : V n} (hx : x ∈ U)
    (v : V n) {f g : V n → ℝ} (h : ∀ y ∈ U, f y = g y) :
    D f x v = D g x v := by
  have hc : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ U :=
    (hc.continuousAt (x := (0 : ℝ))).eventually_mem (ho.mem_nhds (by simpa using hx))
  exact Filter.EventuallyEq.deriv_eq (he.mono fun t ht => h _ ht)

lemma eqMean {n : ℕ} {U : Set (V n)} (ho : IsOpen U) {b : Field n}
    (hb : gaussian U b) {x : V n} (hx : x ∈ U) : rate b x = mean b x := by
  have hz (i j : Fin n) : D (fun y => b y (E i) N) x (E j) = 0 := by
    rw [localDeriv ho hx (E j) (g := fun _ => 0) (fun y hy => (hb y hy).2 i)]
    simp [D]
  simp [rate, mean, hz]

lemma fund {n : ℕ} {F : V n → V n → ℝ} {x : V n}
    (g : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ)
    (hs : ∀ u w, g u w = g w u) (hp : ∀ v, 0 ≤ g v v)
    (hf : ∀ v, F x v = Real.sqrt (g v v)) (v u w : V n) :
    fundamental F x v u w = g u w := by
  have inner (z : V n) : deriv (fun r : ℝ => F x (z + r • w) ^ 2 / 2) 0 = g z w := by
    rw [show (fun r : ℝ => F x (z + r • w) ^ 2 / 2) =
        (fun r : ℝ => g z z / 2 + r * g z w + r * r * (g w w / 2)) by
      funext r
      rw [hf, Real.sq_sqrt (hp _)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hs w z]
      ring]
    exact quad _ _ _
  unfold fundamental
  simp only [inner, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simpa using quad (g v w) (g u w) 0
end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_249151.main := by
  intro n hn
  refine ⟨fun F x => OMA.S_mo_249151.Collar.rate (OMA.S_mo_249151.Collar.osc F) x, ?_⟩
  intro U ho F
  constructor
  · intro hF hb x hx
    exact ⟨rfl, OMA_H_C.eqMean ho hb hx⟩
  · intro g hg hf
    dsimp only
    have h (x : OMA.S_mo_249151.Collar.V n) (hx : x ∈ U) (v u w : OMA.S_mo_249151.Collar.V n) :
        OMA.S_mo_249151.Collar.fundamental F x v u w = g x u w := by
      refine OMA_H_C.fund (g x) (hg.2 x hx).1 (fun z => ?_) (hf x hx) v u w
      by_cases hz : z = 0
      · simp [hz]
      · exact le_of_lt ((hg.2 x hx).2 z hz)
    have hb (x : OMA.S_mo_249151.Collar.V n) (hx : x ∈ U) (u w : OMA.S_mo_249151.Collar.V n) : OMA.S_mo_249151.Collar.osc F x u w = g x u w :=
      h x hx OMA.S_mo_249151.Collar.N u w
    have hgau : OMA.S_mo_249151.Collar.gaussian U (OMA.S_mo_249151.Collar.osc F) ↔ OMA.S_mo_249151.Collar.gaussian U (fun x u w => g x u w) := by
      unfold OMA.S_mo_249151.Collar.gaussian
      constructor <;> intro hh x hx <;> simpa only [hb x hx] using hh x hx
    refine ⟨h, hgau, ?_⟩
    intro hgb x hx
    rw [← OMA_H_C.eqMean ho hgb hx]
    have hd (i j : Fin n) :
        OMA.S_mo_249151.Collar.D (fun y => OMA.S_mo_249151.Collar.osc F y (OMA.S_mo_249151.Collar.E i) (OMA.S_mo_249151.Collar.E j)) x OMA.S_mo_249151.Collar.N =
        OMA.S_mo_249151.Collar.D (fun y => g y (OMA.S_mo_249151.Collar.E i) (OMA.S_mo_249151.Collar.E j)) x OMA.S_mo_249151.Collar.N :=
      OMA_H_C.localDeriv ho hx OMA.S_mo_249151.Collar.N (fun y hy => hb y hy _ _)
    simp only [OMA.S_mo_249151.Collar.rate, OMA.S_mo_249151.Collar.meanTrace, OMA.S_mo_249151.Collar.gram, hb x hx, hd]
