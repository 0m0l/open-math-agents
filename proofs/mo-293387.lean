import OMAStatements.S_mo_293387

open Filter Set ValuativeRel
open scoped Classical Topology

namespace OMA.S_mo_293387

variable {R : Type*} [CommRing R]

/-- The comparisons picked out by the ultrafilter again form a valuative relation. -/
private abbrev limitRel [TopologicalSpace R] {P : Subring R} (F : Ultrafilter (Spa P)) : ValuativeRel R := by
  let lim : R → R → Prop := fun x y =>
    {q : Spa P | @ValuativeRel.vle R _ q.val x y} ∈ (F : Filter (Spa P))
  refine ⟨lim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact Ultrafilter.eventually_or.mp (.of_forall fun (q : Spa P) => q.val.vle_total a b)
  · intro z y x h₁ h₂
    filter_upwards [h₁, h₂] with q h₁ h₂ using q.val.vle_trans h₁ h₂
  · intro x y z h₁ h₂
    filter_upwards [h₁, h₂] with q h₁ h₂ using q.val.vle_add h₁ h₂
  · intro x y h z
    filter_upwards [h] with q h using q.val.mul_vle_mul_left h z
  · intro x y z hz h
    filter_upwards [Ultrafilter.eventually_not.mpr hz, h] with q hz h
    exact q.val.vle_mul_cancel hz h
  · exact Ultrafilter.eventually_not.mp (.of_forall fun (q : Spa P) => q.val.not_vle_one_zero)
  · intro x y
    exact Filter.Eventually.of_forall fun (q : Spa P) => q.val.vle_mul_comm

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

private def Small (v : Valuation R Γ) (u x : R) : Prop :=
  ∀ n : ℕ, v x ≤ v u ^ n

private theorem small_zero (v : Valuation R Γ) (u : R) : Small v u 0 := by
  intro n
  simp

private theorem small_mul (v : Valuation R Γ) (u : R)
    (hbound : ∀ y : R, ∃ m : ℕ, v (u ^ m * y) ≤ 1) {x : R}
    (hx : Small v u x) (y : R) : Small v u (x * y) := by
  intro n
  by_cases h : v u = 0
  · have hx0 : v x = 0 := le_antisymm (by simpa [h] using hx 1) zero_le
    simp [hx0]
  obtain ⟨m, hm⟩ := hbound y
  simp only [map_mul, map_pow] at hm
  have hp : 0 < v u ^ m := pow_pos (pos_iff_ne_zero.mpr h) _
  rw [map_mul, ← mul_le_mul_iff_left₀ hp]
  calc
    (v x * v y) * v u ^ m = v x * (v u ^ m * v y) := by ac_rfl
    _ ≤ v x := by simpa only [mul_one] using (mul_le_mul' (le_refl (v x)) hm)
    _ ≤ v u ^ (n + m) := hx _
    _ = v u ^ n * v u ^ m := pow_add _ _ _

private theorem not_small_mul (v : Valuation R Γ) (u : R) {x y : R}
    (hx : ¬ Small v u x) (hy : ¬ Small v u y) : ¬ Small v u (x * y) := by
  obtain ⟨m, hm⟩ := not_forall.mp hx
  obtain ⟨n, hn⟩ := not_forall.mp hy
  have hxpos : 0 < v x := zero_le.trans_lt (lt_of_not_ge hm)
  intro h
  have hh := h (m + n)
  rw [map_mul, pow_add] at hh
  exact (not_lt_of_ge hh) (lt_of_le_of_lt
    (mul_le_mul' (le_of_not_ge hm) le_rfl)
    (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hxpos))

/-- Collapse the values below every power of the chosen generator. -/
private noncomputable def truncate (v : Valuation R Γ) (u : R) (hu : v u < 1)
    (hbound : ∀ y : R, ∃ m : ℕ, v (u ^ m * y) ≤ 1) : Valuation R Γ := by
  classical
  have h₁ : ¬ Small v u 1 := by intro h; exact (not_le_of_gt hu) (by simpa using h 1)
  have hdown : ∀ {x y}, v x ≤ v y → Small v u y → Small v u x :=
    fun h hy n => h.trans (hy n)
  refine
    { toFun := fun x => if Small v u x then 0 else v x
      map_zero' := by simp [small_zero]
      map_one' := by simp [h₁]
      map_mul' := ?_
      map_add_le_max' := ?_ }
  · intro x y
    by_cases hx : Small v u x
    · simp [hx, small_mul v u hbound hx y]
    by_cases hy : Small v u y
    · have hxy : Small v u (x * y) := by simpa [mul_comm] using small_mul v u hbound hy x
      simp [hx, hy, hxy]
    · simp [hx, hy, not_small_mul v u hx hy]
  · intro x y
    by_cases hxy : Small v u (x + y)
    · simp [hxy]
    rw [if_neg hxy]
    rcases le_total (v x) (v y) with h | h
    · have hh := (v.map_add x y).trans (max_eq_right h).le
      have hy : ¬ Small v u y := fun h => hxy (hdown hh h)
      exact hh.trans (by rw [if_neg hy]; exact le_max_right _ _)
    · have hh := (v.map_add x y).trans (max_eq_left h).le
      have hx : ¬ Small v u x := fun h => hxy (hdown hh h)
      exact hh.trans (by rw [if_neg hx]; exact le_max_left _ _)

private theorem truncate_eq (v : Valuation R Γ) (u : R) (hu : v u < 1) (hbound)
    (x : R) :
    truncate v u hu hbound x = if Small v u x then 0 else v x := by
  classical
  rfl

/-- Powers of the ideal of definition admit uniform bounds under a valuation
bounded by one on a fixed power of that ideal. -/
private theorem bound_pow (v : Valuation R Γ) (A₀ : Subring R) (G : Finset A₀)
    (s : Γ) (hG : ∀ z ∈ G, v (z : R) ≤ s) (N : ℕ)
    (hN : ∀ z ∈ (Ideal.span (G : Set A₀)) ^ N, v (z : R) ≤ 1) :
    ∀ n (z : A₀), z ∈ (Ideal.span (G : Set A₀)) ^ (n + N) → v (z : R) ≤ s ^ n := by
  let I : Ideal A₀ := Ideal.span (G : Set A₀)
  intro n
  induction n with
  | zero =>
    intro z hz
    simpa [I] using hN z (by simpa [I] using hz)
  | succ n ih =>
    intro z hz
    change z ∈ I ^ (n + 1 + N) at hz
    rw [show n + 1 + N = (n + N) + 1 by omega, pow_succ'] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      revert b hb
      change a ∈ Ideal.span (G : Set A₀) at ha
      refine Submodule.span_induction (p := fun a _ =>
        ∀ b ∈ I ^ (n + N), v ((a * b : A₀) : R) ≤ s ^ (n + 1)) ?_ ?_ ?_ ?_ ha
      · intro a ha b hb
        simp only [Subring.coe_mul, map_mul, pow_succ]
        calc
          v (a : R) * v (b : R) ≤ s * s ^ n := mul_le_mul' (hG a ha) (ih b hb)
          _ = s ^ n * s := mul_comm _ _
      · simp
      · intro a₁ a₂ _ _ h₁ h₂ b hb
        rw [add_mul, Subring.coe_add]
        exact (v.map_add _ _).trans (max_le (h₁ b hb) (h₂ b hb))
      · intro c a _ h b hb
        rw [smul_eq_mul]
        have he : (c * a) * b = a * (c * b) := by ac_rfl
        rw [he]
        exact h (c * b) (Ideal.mul_mem_left _ _ hb)
    · intro a b ha hb
      rw [Subring.coe_add]
      exact (v.map_add _ _).trans (max_le ha hb)

end OMA.S_mo_293387

open OMA.S_mo_293387 in
/-- Take ultrafilter limits of the valuation comparisons and collapse the
infinitesimal values. The resulting continuous valuation is a limit in the
rational topology. -/
theorem OMA.solution : type_of% @OMA.S_mo_293387.main := by
  intro R _ _ _ A₀ P G hP hA
  classical
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro F _
  letI : ValuativeRel R := limitRel F
  let v := ValuativeRel.valuation R
  have hvle (a b : R) :
      (∀ᶠ q : Spa P in (F : Filter (Spa P)), q.val.vle a b) ↔ v a ≤ v b :=
    Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation R) a b
  let I : Ideal A₀ := Ideal.span (G : Set A₀)
  have hpv (x : R) (hx : x ∈ P) : v x ≤ 1 := by
    rw [← map_one v, ← hvle]
    exact .of_forall fun q => q.prop.2 x hx
  obtain ⟨u, huG, huMax⟩ := Finset.exists_max_image (insert 0 G)
    (fun x : A₀ => v (x : R)) (by simp)
  have huI : u ∈ I := by
    rcases Finset.mem_insert.mp huG with h | h
    · rw [h]; exact I.zero_mem
    · exact Ideal.subset_span h
  have huPow (n : ℕ) :
      ((u : R) ^ n) ∈ Subtype.val '' ((I ^ n : Ideal A₀) : Set A₀) :=
    ⟨u ^ n, Ideal.pow_mem_pow huI n, by simp⟩
  have huNeg : v (u : R) < 1 := by
    rw [← map_one v, lt_iff_not_ge, ← hvle]
    refine Ultrafilter.eventually_not.mp (.of_forall fun (q : Spa P) => ?_)
    letI : ValuativeRel R := q.val
    let z := ValuativeRel.valuation R
    have hh := q.prop.1 1 1 q.val.not_vle_one_zero q.val.not_vle_one_zero
    simp only [mul_one] at hh
    obtain ⟨n, -, hn⟩ := hA.mem_iff.mp hh
    have hlt : z (u : R) ^ n < 1 := by
      simpa only [map_pow, map_one] using z.vlt_iff_lt.mp (hn (huPow n))
    intro h
    have hge : 1 ≤ z (u : R) := by simpa only [map_one] using z.vle_iff_le.mp h
    exact (not_lt_of_ge (one_le_pow₀ hge)) hlt
  have hbound (x : R) : ∃ m : ℕ, v ((u : R) ^ m * x) ≤ 1 := by
    have hc : ContinuousAt (fun z : R => z * x) 0 :=
      (continuous_id.mul continuous_const).continuousAt
    have h : {z : R | z * x ∈ P} ∈ 𝓝 (0 : R) :=
      hc.eventually (by
        change ∀ᶠ y : R in 𝓝 ((0 : R) * x), y ∈ P
        rw [zero_mul]
        exact hP)
    obtain ⟨m, -, hm⟩ := hA.mem_iff.mp h
    exact ⟨m, hpv _ (hm (huPow m))⟩
  let w := truncate v (u : R) huNeg hbound
  have hw (x : R) : w x = if Small v (u : R) x then 0 else v x :=
    truncate_eq v (u : R) huNeg hbound x
  let r := ValuativeRel.ofValuation w
  obtain ⟨N, -, hN⟩ := hA.mem_iff.mp hP
  have hpow := bound_pow v A₀ G (v (u : R))
    (fun z hz => huMax z (Finset.mem_insert_of_mem hz)) N
    (fun z hz => hpv _ (hN ⟨z, hz, rfl⟩))
  have hrC : IsContinuous r := by
    intro a b ha _
    change ¬ w a ≤ w 0 at ha
    rw [map_zero, hw] at ha
    have has : ¬ Small v (u : R) a := by
      intro h
      exact ha (by simp [h])
    obtain ⟨n, hn⟩ := not_forall.mp has
    obtain ⟨m, hm⟩ := hbound b
    simp only [map_mul, map_pow] at hm
    apply hA.mem_iff.mpr
    refine ⟨m + n + N, trivial, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    change ¬ w a ≤ w ((y : R) * b)
    rw [hw, if_neg has, hw]
    have hpos : 0 < v a := zero_le.trans_lt (lt_of_not_ge hn)
    have hxy : v ((y : R) * b) ≤ v (u : R) ^ n := by
      rw [map_mul]
      calc
        v (y : R) * v b ≤ v (u : R) ^ (m + n) * v b :=
          mul_le_mul' (hpow (m + n) y hy) le_rfl
        _ = (v (u : R) ^ m * v b) * v (u : R) ^ n := by
          rw [pow_add]; ac_rfl
        _ ≤ v (u : R) ^ n := by simpa only [one_mul] using (mul_le_mul' hm (le_refl (v (u : R) ^ n)))
    split
    · exact not_le_of_gt hpos
    · exact not_le_of_gt (hxy.trans_lt (lt_of_not_ge hn))
  let q : Spa P := ⟨r, hrC, fun x hx => by
    change w x ≤ w 1
    rw [map_one, hw]
    split
    · exact zero_le_one
    · exact hpv x hx⟩
  refine ⟨q, trivial, ?_⟩
  change Tendsto id (F : Filter (Spa P)) _
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro U ⟨T, s, _, rfl⟩ hU
  change (¬ w s ≤ w 0) ∧ (∀ x ∈ T, w x ≤ w s) at hU
  have hss : ¬ Small v (u : R) s := by
    intro h
    exact hU.1 (by simp [hw s, h])
  have hs : ¬ v s ≤ v 0 := by simpa only [hw s, if_neg hss, map_zero] using hU.1
  change ∀ᶠ p in (F : Filter (Spa P)), ¬ p.val.vle s 0 ∧ ∀ x ∈ T, p.val.vle x s
  have hsF : ∀ᶠ p in (F : Filter (Spa P)), ¬ p.val.vle s 0 :=
    Ultrafilter.eventually_not.mpr (fun h => hs ((hvle s 0).mp h))
  have hxF (x : R) (hx : x ∈ T) : ∀ᶠ p in (F : Filter (Spa P)), p.val.vle x s := by
    apply (hvle x s).mpr
    by_cases h : Small v (u : R) x
    · obtain ⟨n, hn⟩ := not_forall.mp hss
      exact (h n).trans (le_of_not_ge hn)
    · simpa only [hw x, hw s, if_neg h, if_neg hss] using hU.2 x hx
  exact hsF.and ((Filter.eventually_all_finset T).mpr hxF)
