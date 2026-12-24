import OMAReductions.R_mo_506044_R1

/- SPDX-License-Identifier: Apache-2.0
Credit: @snowmanonice

A balanced extremal candidate in McKay's fourth moment problem.
We solve the attainment side at the central eight-vertex slice. Its remaining
inequality is a single explicit homogeneous bound without a symmetry conclusion
or stationarity conditions. The other two steps retain the parent tests.
The counting argument uses the definitions from @SantaDemolisher and the
stationary formulation in @holoiii's first reduction.
-/

namespace OMA.R_mo_506044_R1_H3_R1
open Finset
open OMA.S_mo_506044
open scoped BigOperators

private theorem count_inside (A T : Finset (Fin 8)) :
    (T.powersetCard 2).filter (fun e => e ⊆ A) = (T ∩ A).powersetCard 2 := by
  ext e
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

private theorem count_outside (A T : Finset (Fin 8)) :
    (T.powersetCard 2).filter (fun e => Disjoint e A) = (T ∩ Aᶜ).powersetCard 2 := by
  simp_rw [← subset_compl_iff_disjoint_right]
  exact count_inside Aᶜ T

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem balanced_moment (p : ℕ) (α β : ℝ) :
    moment 4 p (twoClass ({0,1,2,3} : Finset (Fin 8)) α β) =
      (6*β)^p + 16*(3*β+3*α)^p + 36*(1+β+4*α)^p + 16*(3+3*α)^p + (6:ℝ)^p := by
  let A : Finset (Fin 8) := {0,1,2,3}
  let S := (univ : Finset (Fin 8)).powersetCard 4
  let L (r : ℕ) : ℝ := 6*α + (r.choose 2 : ℝ)*(1-α) + ((4-r).choose 2 : ℝ)*(β-α)
  let F (r : ℕ) : ℕ := if r = 2 then 36 else if r = 1 ∨ r = 3 then 16 else 1
  have hcount : ∀ r ∈ range 5, (S.filter (fun T => (T ∩ A).card = r)).card = F r := by
    dsimp only [S,A,F]
    decide +kernel
  have hm (T : Finset (Fin 8)) (hT : T ∈ S) : (T ∩ A).card ∈ range 5 := by
    have hcard : T.card = 4 := (mem_powersetCard.mp hT).2
    have hlay : (T ∩ A).card ≤ T.card := card_le_card inter_subset_left
    exact mem_range.mpr (by omega)
  have hlevel (T : Finset (Fin 8)) (hT : T ∈ S) :
      (∑ e ∈ T.powersetCard 2, twoClass A α β e) = L (T ∩ A).card := by
    have hexpand (e : Finset (Fin 8)) (he : e ∈ T.powersetCard 2) :
        twoClass A α β e =
          α + (if e ⊆ A then 1-α else 0) + (if Disjoint e A then β-α else 0) := by
      have hc : e.card = 2 := (mem_powersetCard.mp he).2
      by_cases hs : e ⊆ A
      · have hn : ¬ Disjoint e A := by
          intro hd
          obtain ⟨x, hx⟩ := card_pos.mp (show 0 < e.card by simp [hc])
          exact disjoint_left.mp hd hx (hs hx)
        simp [twoClass, hs, hn]
      · by_cases hd : Disjoint e A <;> simp [twoClass, hs, hd]
    have hcard : T.card = 4 := (mem_powersetCard.mp hT).2
    have hcomm : T ∩ Aᶜ = T \ A := by ext x; simp
    have hout : (T ∩ Aᶜ).card = 4 - (T ∩ A).card := by
      rw [hcomm]
      have h := card_sdiff_add_card_inter T A
      omega
    rw [sum_congr rfl hexpand, sum_add_distrib, sum_add_distrib,
      ← sum_filter, ← sum_filter, count_inside A T, count_outside A T]
    simp [nsmul_eq_mul, card_powersetCard, hcard, hout, L, Nat.choose]
    ring
  calc
    _ = ∑ T ∈ S, (L (T ∩ A).card)^p := by
      unfold moment
      exact sum_congr rfl (fun T hT => congrArg (fun v : ℝ => v^p) (hlevel T hT))
    _ = ∑ r ∈ range 5, ∑ T ∈ S with (T ∩ A).card = r, (L r)^p :=
      (sum_fiberwise_of_maps_to' hm (fun r => (L r)^p)).symm
    _ = ∑ r ∈ range 5, (F r : ℝ)*(L r)^p := by
      exact sum_congr rfl (fun r hr => by simp [nsmul_eq_mul, hcount r hr])
    _ = _ := by
      norm_num [sum_range_succ, L, F, Nat.choose]
      ring

private theorem algebraic_parameter :
    ∃ r : ℝ, 1/6 ≤ r ∧ r ≤ 7/40 ∧
      112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10 = 0 := by
  let f (r : ℝ) := 112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10
  have hcont : Continuous f := by unfold f; fun_prop
  have h := intermediate_value_Icc (show (1/6 : ℝ) ≤ 7/40 by norm_num) hcont.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (f (1/6)) (f (7/40)) := by constructor <;> norm_num [f]
  obtain ⟨r, hr, hroot⟩ := h hmem
  exact ⟨r,hr.1,hr.2,hroot⟩

/- At each parameter r in the isolating interval, optimize the squared
antisymmetric amplitude. Its optimum is p/q. The radical enters only
when constructing the actual pair weights. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem balanced_attainment (r : ℝ) (hr : 1/6 ≤ r) (hr' : r ≤ 7/40) :
    ∃ α β : ℝ,
      let w := twoClass ({0,1,2,3} : Finset (Fin 8)) α β
      0 < moment 4 2 w ∧ moment 4 4 w / (moment 4 2 w)^2 =
        (16*r^4-1024*r^3-264*r^2-64*r-59) /
          (2*(6032*r^4-23168*r^3-1608*r^2+1792*r-373)) := by
  let V := 6 - 32*r + 96*r^2
  let W := 48 + 192*r^2
  let U := 2 + 32*r^4 + 4/9*(4*r-1)^4
  let p := W*V - 80*U
  let q := 40*W - 128*V
  let N := 16*r^4-1024*r^3-264*r^2-64*r-59
  let D := 6032*r^4-23168*r^3-1608*r^2+1792*r-373
  have h0 : 0 ≤ r := by linarith only [hr]
  have hlo := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/6 by norm_num) hr 2
  have hhi := pow_le_pow_left₀ h0 hr' 2
  have h4 := pow_le_pow_left₀ h0 hr' 4
  have hV : 10/3 ≤ V := by dsimp [V]; nlinarith only [sq_nonneg (6*r-1)]
  have hV' : V ≤ 4 := by dsimp [V]; linarith only [hr,hhi]
  have hW : 53 ≤ W := by dsimp [W]; linarith only [hlo]
  have hU : U ≤ 21/10 := by
    have ht := pow_le_pow_left₀ (show 0 ≤ 1-4*r by linarith only [hr'])
      (show 1-4*r ≤ 1/3 by linarith only [hr]) 4
    dsimp [U]
    nlinarith only [ht,h4]
  have hp : 0 < p := by
    dsimp only [p]
    nlinarith only [hV,hW,hU,mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hV)]
  have hq : 0 < q := by dsimp only [q]; linarith only [hV',hW]
  have hd : 2*D ≠ 0 := by
    have hd' : D < 0 := by
      dsimp only [D]
      linarith only [h4,hr',pow_nonneg h0 3,sq_nonneg r]
    exact (mul_neg_of_pos_of_neg (by norm_num) hd').ne
  let u := p/q
  have hu : 0 < u := div_pos hp hq
  have hopt : (U+W*u+64*u^2)*(2*D) = N*(V+40*u)^2 := by
    have hq0 := hq.ne'
    dsimp only [u]
    field_simp
    dsimp only [p,q,V,W,U,D,N]
    ring
  let z := Real.sqrt u
  let α := (2*r-1)/(1+2*z)
  let β := (1-2*z)/(1+2*z)
  let c := 6/(1+2*z)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = u := Real.sq_sqrt hu.le
  have hden : 0 < 1+2*z := by linarith only [hz]
  have hden0 := hden.ne'
  have hcp : 0 < c := div_pos (by norm_num) hden
  let w := twoClass ({0,1,2,3} : Finset (Fin 8)) α β
  have h2 : moment 4 2 w = c^2*(V+40*u) := by
    dsimp only [w]
    rw [balanced_moment, ← hz2]
    dsimp only [α,β,c,V]
    field_simp
    ring
  have h4w : moment 4 4 w = c^4*(U+W*u+64*u^2) := by
    dsimp only [w]
    rw [balanced_moment, ← hz2]
    dsimp only [α,β,c,U,W]
    field_simp
    ring
  have he : 0 < moment 4 2 w := by
    rw [h2]
    exact mul_pos (sq_pos_of_pos hcp) (by linarith only [hu,hV])
  refine ⟨α,β,he,?_⟩
  change moment 4 4 w / (moment 4 2 w)^2 = N / (2*D)
  apply (div_eq_div_iff (sq_pos_of_pos he).ne' hd).mpr
  rw [h2,h4w]
  calc
    _ = c^4*((U+W*u+64*u^2)*(2*D)) := by ring
    _ = _ := by rw [hopt]; ring

/-- The scalar upper bound for all real pair weights on eight vertices. -/
def H1 : Prop := ∀ r : ℝ, 1/6 ≤ r → r ≤ 7/40 →
    112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10 = 0 →
    ∀ w : Finset (Fin 8) → ℝ, moment 4 4 w ≤
      ((16*r^4-1024*r^3-264*r^2-64*r-59) /
        (2*(6032*r^4-23168*r^3-1608*r^2+1792*r-373))) * (moment 4 2 w)^2

/-- The remaining interior slices on at most eight vertices. -/
def H2 : Prop := ∀ v k : ℕ, v ≤ 8 → (v, k) ≠ (8, 4) → 3 ≤ k → k + 3 ≤ v → (v, k) ≠ (6, 3) →
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  ∀ w : Finset (Fin v) → ℝ, moment k 2 w = 1 → moment k 4 w ≤ 13/25 →
    (∀ e : Finset (Fin v), e.card = 2 →
      (∑ W : S, if e ⊆ W.val then (F w W)^3 else 0) =
        moment k 4 w * ∑ W : S, if e ⊆ W.val then F w W else 0) →
    (∀ z : Finset (Fin v) → ℝ,
      (∑ W : S, F w W * F z W) = 0 →
      3 * (∑ W : S, (F w W)^2 * (F z W)^2) ≤
        moment k 4 w * moment k 2 z) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 w ≤ moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2

/-- The remaining interior slices on at least nine vertices. -/
def H3 : Prop := ∀ v k : ℕ, 9 ≤ v → 3 ≤ k → k + 3 ≤ v → (v, k) ≠ (6, 3) →
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  ∀ w : Finset (Fin v) → ℝ, moment k 2 w = 1 → moment k 4 w ≤ 13/25 →
    (∀ e : Finset (Fin v), e.card = 2 →
      (∑ W : S, if e ⊆ W.val then (F w W)^3 else 0) =
        moment k 4 w * ∑ W : S, if e ⊆ W.val then F w W else 0) →
    (∀ z : Finset (Fin v) → ℝ,
      (∑ W : S, F w W * F z W) = 0 →
      3 * (∑ W : S, (F w W)^2 * (F z W)^2) ≤
        moment k 4 w * moment k 2 z) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 w ≤ moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2

section
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R1.H3 := by
  intro hCentral hSmall hLarge v k hk hv hne
  by_cases hvs : v ≤ 8
  · by_cases hcentral : (v, k) = (8, 4)
    · have hv8 : v = 8 := congrArg Prod.fst hcentral
      have hk4 : k = 4 := congrArg Prod.snd hcentral
      subst v
      subst k
      intro _S _F w hw _ _ _
      obtain ⟨r,hr,hr',hpoly⟩ := algebraic_parameter
      obtain ⟨α,β,hpos,hatt⟩ := balanced_attainment r hr hr'
      refine ⟨{0,1,2,3},α,β,hpos,?_⟩
      have hu := hCentral r hr hr' hpoly w
      rw [hw,one_pow,mul_one] at hu
      exact hu.trans_eq hatt.symm
    · exact hSmall v k hvs hcentral hk hv hne
  · exact hLarge v k (Nat.succ_le_of_lt (lt_of_not_ge hvs)) hk hv hne

end

end OMA.R_mo_506044_R1_H3_R1
