import OMAStatements.S_mo_486994
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.WithDensity

open OMA.S_mo_486994
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_486994

lemma disk_bound {p : Plane} (hp : p ∈ disk) : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  constructor <;> nlinarith [sq_nonneg p.2]

lemma hull_half {r A B C : ℝ} (hd : ∀ p ∈ disk, A * p.1 + B * p.2 ≤ C)
    (hr : A * r ≤ C) : hull r ⊆ {p | A * p.1 + B * p.2 ≤ C} := by
  apply convexHull_min
  · intro p hp
    rcases hp with h | h
    · subst p
      simpa using hr
    · exact hd p h
  · intro x hx y hy s t hs ht hst
    change A * x.1 + B * x.2 ≤ C at hx
    change A * y.1 + B * y.2 ≤ C at hy
    change A * (s * x.1 + t * y.1) + B * (s * x.2 + t * y.2) ≤ C
    calc
      _ = s*(A*x.1+B*x.2)+t*(A*y.1+B*y.2) := by ring
      _ ≤ s*C+t*C := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
      _ = C := by rw [← add_mul,hst,one_mul]

lemma disk_sub (r : ℝ) : disk ⊆ hull r :=
  fun _ hp => subset_convexHull ℝ _ (Or.inr hp)

lemma tangent {r k : ℝ} (hr : 1 < r) (hk : k^2 = r^2-1) :
    hull r ⊆ {p | p.1 + k * p.2 ≤ r} := by
  have h := hull_half (r := r) (A := 1) (B := k) (C := r) (by
    intro p hp
    change p.1^2+p.2^2 ≤ 1 at hp
    have h1 := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hp)
    have h2 := sq_nonneg (p.2 - k * p.1)
    have h3 : (p.1 + k*p.2)^2 ≤ r^2 := by
      calc
        _ ≤ (1+k^2)*(p.1^2+p.2^2) := by nlinarith
        _ = r^2*(p.1^2+p.2^2) := by rw [hk]; ring
        _ ≤ r^2 := by nlinarith
    nlinarith) (by simp)
  simpa using h

set_option maxHeartbeats 2000000 in
lemma contain (r a b : ℝ) (hr : 1 < r) (ha : 1 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) :
    deform a b '' disk ⊆ hull r ↔ 2*(a-1) ≤ (r-1)*(1-b^2) := by
  let k := Real.sqrt (r^2-1)
  have hk : 0 < k := Real.sqrt_pos.2 (by nlinarith)
  have hk2 : k^2 = r^2-1 := Real.sq_sqrt (by nlinarith)
  have ha0 : 0 < a := by linarith
  constructor
  · intro h
    let L := Real.sqrt (a^2+(k*b)^2)
    have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
    have hL2 : L^2 = a^2+(k*b)^2 := Real.sq_sqrt (by positivity)
    have hp : (a/L,k*b/L) ∈ disk := by
      change (a/L)^2+(k*b/L)^2 ≤ 1
      field_simp
      linarith
    have hT := tangent hr hk2 (h (mem_image_of_mem (deform a b) hp))
    change -1+a*(1+a/L)+k*(b*(k*b/L)) ≤ r at hT
    have hT' : L ≤ r+1-a := by
      have he : a*(a/L)+k*(b*(k*b/L)) = L := by
        field_simp
        nlinarith
      linarith
    have hsq : L^2 ≤ (r+1-a)^2 := by nlinarith
    have hprod : (r+1)*(2*(a-1)-(r-1)*(1-b^2)) ≤ 0 := by
      calc
        _ = a^2+(r^2-1)*b^2-(r+1-a)^2 := by ring
        _ = L^2-(r+1-a)^2 := by rw [hL2, ← hk2]; ring
        _ ≤ 0 := sub_nonpos.mpr hsq
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod (by linarith))
  · intro h
    have hL : 0 ≤ r+1-a := by nlinarith [sq_nonneg b, mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg b)]
    have hh : a^2+(k*b)^2 ≤ (r+1-a)^2 := by
      have H := mul_nonneg (show 0 ≤ r+1 by linarith) (sub_nonneg.mpr h)
      calc
        _ = a^2+(r^2-1)*b^2 := by rw [mul_pow, hk2]
        _ ≤ _ := by nlinarith
    rintro _ ⟨p,hp,rfl⟩
    change p.1^2+p.2^2 ≤ 1 at hp
    have hu := disk_bound (p := p) hp
    let x := -1+a*(1+p.1)
    let y := b*p.2
    have hxy : x+k*|y| ≤ r := by
      have H : (a*p.1+k*b*|p.2|)^2 ≤ (r+1-a)^2 := by
        calc
          _ ≤ (a^2+(k*b)^2)*(p.1^2+p.2^2) := by
            rw [← sq_abs p.2]
            nlinarith [sq_nonneg (a*|p.2|-k*b*p.1)]
          _ ≤ a^2+(k*b)^2 := by nlinarith [mul_nonneg (show 0 ≤ a^2+(k*b)^2 by positivity) (sub_nonneg.mpr hp)]
          _ ≤ _ := hh
      dsimp [x,y]
      rw [abs_mul, abs_of_pos hb]
      nlinarith
    change (x,y) ∈ hull r
    by_cases hx : x ≤ 1/r
    · apply disk_sub r
      change x^2+y^2 ≤ 1
      have hpos : 0 ≤ (r-1)*a^2 := by positivity
      have hcoef : 0 ≤ a^2-b^2 := by nlinarith
      have hbound : r*a*(1+p.1) ≤ r+1 := by
        have H := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ r)
        dsimp [x] at H
        have hdiv : r*(1/r) = 1 := by field_simp
        rw [hdiv] at H
        nlinarith
      have hK : 0 ≤ 2*r*a-r-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ r by linarith)]
      have hB : b^2*(2*r*a-r-1) ≤ a^2*(r-1) := by
        have H := mul_nonneg hK (sub_nonneg.mpr h)
        have H2 := sq_nonneg ((r+1)*(a-1))
        have H3 : 0 ≤ (r-1)*(a^2*(r-1)-b^2*(2*r*a-r-1)) := by nlinarith
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H3 (by linarith))
      have hD : (a^2-b^2)*(1+p.1)-2*a+2*b^2 ≤ 0 := by
        have H := mul_nonneg hcoef (sub_nonneg.mpr hbound)
        have H2 : r*a*((a^2-b^2)*(1+p.1)-2*a+2*b^2) ≤ 0 := by nlinarith
        exact nonpos_of_mul_nonpos_right H2 (by positivity)
      have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+p.1 by linarith [hu.1]) hD
      have H2 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hp)
      dsimp [x,y]
      nlinarith
    · have hx' : 1/r < x := lt_of_not_ge hx
      have hxr : x ≤ r := by nlinarith [mul_nonneg hk.le (abs_nonneg y)]
      rcases eq_or_lt_of_le hxr with he | he
      · have hy : y=0 := by
          have : |y| = 0 := by nlinarith [mul_nonneg hk.le (abs_nonneg y)]
          exact abs_eq_zero.mp this
        rw [he,hy]
        exact subset_convexHull ℝ _ (Or.inl rfl)
      · let q : Plane := (1/r, y*(r-1/r)/(r-x))
        have hq : q ∈ disk := by
          have hr0 : 0 < r := by linarith
          have hR : 0 < r-x := sub_pos.mpr he
          have hK : r-1/r = k^2/r := by field_simp; nlinarith
          have hqy : |q.2| ≤ k/r := by
            dsimp [q]
            rw [hK, abs_div, abs_mul, abs_of_pos hR, abs_of_nonneg (by positivity : 0 ≤ k^2/r)]
            apply (div_le_iff₀ hR).2
            have H := mul_nonneg hk.le (show 0 ≤ r-x-k*|y| by linarith)
            field_simp [hr0.ne']
            nlinarith
          have hqs : q.2^2 ≤ (k/r)^2 := by
            rw [← sq_abs q.2]
            nlinarith [abs_nonneg q.2]
          change (1/r)^2+q.2^2 ≤ 1
          have H : (1/r)^2+(k/r)^2 = 1 := by field_simp; nlinarith
          linarith
        have hqHull := disk_sub r hq
        have hrHull : (r,0) ∈ hull r := subset_convexHull ℝ _ (Or.inl rfl)
        have hR : 0 < r-1/r := by
          have : 1/r < 1 := (div_lt_iff₀ (by linarith : 0 < r)).2 (by linarith)
          linarith
        have H := convex_convexHull ℝ (insert (r,0) disk) hqHull hrHull
          (div_nonneg (sub_nonneg.mpr he.le) hR.le)
          (div_nonneg (sub_nonneg.mpr hx'.le) hR.le)
          (show (r-x)/(r-1/r)+(x-1/r)/(r-1/r)=1 by rw [← add_div, show r-x+(x-1/r)=r-1/r by ring, div_self hR.ne'])
        have He : ((r-x)/(r-1/r)) • q + ((x-1/r)/(r-1/r)) • (r,0) = (x,y) := by
          apply Prod.ext
          · change (r-x)/(r-1/r)*(1/r)+(x-1/r)/(r-1/r)*r=x
            calc
              _ = ((r-x)*(1/r)+(x-1/r)*r)/(r-1/r) := by ring
              _ = x := (div_eq_iff hR.ne').2 (by ring)
          · change (r-x)/(r-1/r)*(y*(r-1/r)/(r-x))+(x-1/r)/(r-1/r)*0=y
            have hn : r-x ≠ 0 := sub_ne_zero.mpr (ne_of_gt he)
            calc
              _ = y*((r-x)/(r-x))*((r-1/r)/(r-1/r)) := by ring
              _ = y := by rw [div_self hn,div_self hR.ne',mul_one,mul_one]
        rw [He] at H
        exact H

lemma flow_deriv (r l : ℝ) (hr : 1 < r) (hl : 0 < l) :
    ((∀ᶠ t in 𝓝[>] (0 : ℝ), flow l t '' disk ⊆ hull r) ↔ 1 < (r-1)*l) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have heq : ∀ t : ℝ, 0 < t →
      (flow l t '' disk ⊆ hull r ↔ 2*(Real.exp t-1) ≤ (r-1)*(1-Real.exp (-l*t)^2)) := by
    intro t ht
    exact contain r _ _ hr (Real.one_le_exp_iff.mpr ht.le) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by nlinarith))
  constructor
  · intro h
    obtain ⟨t, h1, h2⟩ := (h.and ht).exists
    have H := (heq t h2).mp h1
    have H1 := Real.add_one_lt_exp (ne_of_gt h2)
    have H2 := Real.add_one_lt_exp (show -l*t + -l*t ≠ 0 by nlinarith)
    rw [Real.exp_add, ← sq] at H2
    by_contra! hc
    have H3 := mul_nonneg (sub_nonneg.mpr hr.le) (show 0 ≤ Real.exp (-l*t)^2 - (-l*t + -l*t + 1) by linarith)
    have H4 := mul_nonneg h2.le (sub_nonneg.mpr hc)
    nlinarith
  · intro h
    let f := fun t : ℝ => (r-1)*(1-Real.exp (-l*t)^2)-2*(Real.exp t-1)
    have hd : HasDerivAt f (2*((r-1)*l-1)) 0 := by
      have H := (((((hasDerivAt_id (0:ℝ)).const_mul (-l)).exp.pow 2).const_sub 1).const_mul (r-1)).sub
        (((Real.hasDerivAt_exp 0).sub_const 1).const_mul 2)
      have H' : HasDerivAt f ((r-1)* -(2*Real.exp (-l*0)^(2-1)*(Real.exp (-l*0)*(-l*1)))-2*Real.exp 0) 0 := by
        exact H
      have he : (r-1)* -(2*Real.exp (-l*0)^(2-1)*(Real.exp (-l*0)*(-l*1)))-2*Real.exp 0 = 2*((r-1)*l-1) := by simp; ring
      rw [he] at H'
      exact H' 
    have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := f) (x₀ := 0)
      (by rw [hd.deriv]; linarith) (by simp [f])
    filter_upwards [nhdsWithin_le_nhds hs, ht] with t hsign ht
    apply (heq t ht).mpr
    have H : 0 < f t := sign_eq_one_iff.mp (hsign.trans (sign_pos (by linarith)))
    dsimp [f] at H
    linarith

lemma disk_meas : MeasurableSet disk := by
  apply measurableSet_le
  · fun_prop
  · fun_prop

lemma disk_vol : 0 < volume disk ∧ volume disk < ⊤ := by
  have h1 : Icc (-(1/2):ℝ) (1/2) ×ˢ Icc (-(1/2):ℝ) (1/2) ⊆ disk := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x^2+y^2 ≤ 1
    rcases hx with ⟨hx1,hx2⟩
    rcases hy with ⟨hy1,hy2⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hx1),
      mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hy1)]
  have h2 : disk ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    intro p hp
    have H := disk_bound hp
    change p.1^2+p.2^2 ≤ 1 at hp
    exact ⟨H, by constructor <;> nlinarith [sq_nonneg p.1]⟩
  have H1 := measure_mono (μ := volume) h1
  have H2 := measure_mono (μ := volume) h2
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc] at H1 H2
  constructor
  · norm_num at H1
    exact zero_lt_one.trans_le H1
  · exact H2.trans_lt (by simp [ENNReal.mul_lt_top])

lemma area (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    volume (deform a b '' disk) = ENNReal.ofReal (a*b) * volume disk := by
  let f : Plane → Plane := Prod.map (fun x => a⁻¹*x+(a⁻¹-1)) (fun y => b⁻¹*y)
  have hF : deform a b '' disk = f ⁻¹' disk := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change f (deform a b q) ∈ disk
      have H : f (deform a b q) = q := by
        ext <;> dsimp [f,deform] <;> field_simp <;> ring
      rwa [H]
    · intro hp
      refine ⟨f p,hp,?_⟩
      ext <;> dsimp [f,deform] <;> field_simp <;> ring
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hmap : Measure.map f volume = ENNReal.ofReal (a*b) • volume := by
    change Measure.map (Prod.map (fun x : ℝ => a⁻¹*x+(a⁻¹-1)) (fun y : ℝ => b⁻¹*y))
      ((volume : Measure ℝ).prod volume) = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    have H : Measure.map (fun x : ℝ => a⁻¹*x+(a⁻¹-1)) volume = ENNReal.ofReal a • volume := by
      rw [show (fun x : ℝ => a⁻¹*x+(a⁻¹-1)) = (fun x : ℝ => x+(a⁻¹-1)) ∘ (fun x => a⁻¹*x) by rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left (inv_ne_zero ha.ne'),
        inv_inv, abs_of_pos ha, Measure.map_smul,
        (measurePreserving_add_right volume (a⁻¹-1)).map_eq]
    rw [H, Real.map_volume_mul_left (inv_ne_zero hb.ne'), inv_inv, abs_of_pos hb,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul ha.le]
    rfl
  rw [hF, ← Measure.map_apply hm disk_meas, hmap, Measure.smul_apply]
  rfl

end OMA.P_mo_486994

open OMA.P_mo_486994

theorem OMA.solution : type_of% @OMA.S_mo_486994.main := by
  refine ⟨?_,?_,contain,flow_deriv,?_,?_⟩
  · intro l t s p
    refine ⟨?_,?_,?_,?_,?_⟩
    · ext <;> simp [flow,deform]
    · ext <;> simp [flow,deform,Real.exp_add,show -l*(t+s) = -l*t + -l*s by ring] <;> ring
    · simp [flow,deform]
    · change HasDerivAt (fun u => -1 + Real.exp u*(1+p.1)) (1+(-1+Real.exp t*(1+p.1))) t
      rw [show 1+(-1+Real.exp t*(1+p.1))=Real.exp t*(1+p.1) by ring]
      exact ((Real.hasDerivAt_exp t).mul_const (1+p.1)).const_add (-1)
    · change HasDerivAt (fun u => Real.exp (-l*u)*p.2) (-l*(Real.exp (-l*t)*p.2)) t
      rw [show -l*(Real.exp (-l*t)*p.2)=(Real.exp (-l*t)*(-l*1))*p.2 by ring]
      exact (((hasDerivAt_id t).const_mul (-l)).exp.mul_const p.2)
  · intro r a b c hr h
    have H := hull_half (r := r) (A := -1) (B := 0) (C := 1)
      (fun p hp => by have := (disk_bound hp).1; simp; linarith) (by linarith)
    have hp : (-1,0) ∈ disk := by norm_num [disk]
    have H2 := H (h (mem_image_of_mem _ hp))
    change -1*(c+a*(-1))+0*(b*0) ≤ 1 at H2
    linarith
  · intro l t
    unfold flow
    rw [area _ _ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add]
    congr 2
    ring
  · intro r hr
    let l := (1+1/(r-1))/2
    have hl1 : 1/(r-1) < 1 := (div_lt_iff₀ (by linarith : 0 < r-1)).2 (by linarith)
    have hl0 : 0 < 1/(r-1) := div_pos one_pos (by linarith)
    have hl : 0 < l := by dsimp [l]; linarith
    have hl' : l < 1 := by dsimp [l]; linarith
    have hh : 1 < (r-1)*l := by
      have H : 1/(r-1) < l := by dsimp [l]; linarith
      have := (div_lt_iff₀ (by linarith : 0 < r-1)).mp H
      nlinarith
    refine ⟨l, hl, ?_⟩
    filter_upwards [(flow_deriv r l (by linarith) hl).2 hh,
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t)] with t ht ht0
    refine ⟨ht,?_⟩
    unfold flow
    rw [area _ _ (Real.exp_pos _) (Real.exp_pos _)]
    change 0 < t at ht0
    have H : 1 < ENNReal.ofReal (Real.exp t * Real.exp (-l*t)) := by
      rw [← Real.exp_add, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
      apply Real.one_lt_exp_iff.mpr
      nlinarith [mul_pos (sub_pos.mpr hl') ht0]
    simpa [mul_comm] using ENNReal.mul_lt_mul_right (ne_of_gt disk_vol.1) (ne_of_lt disk_vol.2) H
