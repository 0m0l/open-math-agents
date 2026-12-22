import OMAStatements.S_mo_293387

open OMA.S_mo_293387
open Filter Set
open scoped Topology

namespace OMA.P_mo_293387

variable {R : Type*} [CommRing R] [TopologicalSpace R]

def limitRel (P : Subring R) (u : Ultrafilter (Spa P)) : ValuativeRel R where
  vle x y := ∀ᶠ q : Spa P in u, q.val.vle x y
  vle_total x y := Ultrafilter.eventually_or.mp (Eventually.of_forall fun q => q.val.vle_total x y)
  vle_trans h k := (h.and k).mono fun q hq => q.val.vle_trans hq.1 hq.2
  vle_add h k := (h.and k).mono fun q hq => q.val.vle_add hq.1 hq.2
  mul_vle_mul_left h z := h.mono fun q hq => q.val.mul_vle_mul_left hq z
  vle_mul_cancel h k :=
    ((Ultrafilter.eventually_not.mpr h).and k).mono fun q hq => q.val.vle_mul_cancel hq.1 hq.2
  not_vle_one_zero := Ultrafilter.eventually_not.mp (Eventually.of_forall fun (q : Spa P) => q.val.not_vle_one_zero)
  vle_mul_comm := Eventually.of_forall fun (q : Spa P) => q.val.vle_mul_comm

end OMA.P_mo_293387

open OMA.P_mo_293387

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_293387.main := by
  classical
  intro R _ _ _ A₀ P G hP hB
  let I : Ideal A₀ := Ideal.span (G : Set A₀)
  change (𝓝 (0 : R)).HasBasis (fun _ : ℕ => True)
    (fun n => Subtype.val '' (↑(I ^ n) : Set A₀)) at hB
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u _
  let r := limitRel P u
  letI : ValuativeRel R := r
  let v := ValuativeRel.valuation R
  have hv (x y : R) : v x ≤ v y ↔ ∀ᶠ q : Spa P in u, q.val.vle x y :=
    (Valuation.Compatible.vle_iff_le (v := v) x y).symm
  have hPv (x : R) (hx : x ∈ P) : v x ≤ 1 := by
    rw [← map_one v, hv]
    exact Eventually.of_forall fun q => q.prop.2 x hx
  have hg (g : A₀) (hm : g ∈ G) : v (g : R) < 1 := by
    rw [← map_one v, lt_iff_not_ge, hv, ← Ultrafilter.eventually_not]
    apply Eventually.of_forall
    intro q
    letI : ValuativeRel R := q.val
    let z := ValuativeRel.valuation R
    have hrel (a b : R) : q.val.vle a b ↔ z a ≤ z b :=
      Valuation.Compatible.vle_iff_le (v := z) a b
    have hc := q.prop.1 1 1 q.val.not_vle_one_zero q.val.not_vle_one_zero
    obtain ⟨n, -, hn⟩ := hB.mem_iff.mp hc
    have hgn := hn (show (g : R)^n ∈ Subtype.val '' (↑(I ^ n) : Set A₀) from
      ⟨g^n, Ideal.pow_mem_pow (Ideal.subset_span hm) n, rfl⟩)
    change ¬ q.val.vle 1 ((g : R)^n * 1) at hgn
    rw [mul_one, hrel, map_one, map_pow] at hgn
    intro h
    rw [hrel, map_one] at h
    exact hgn (one_le_pow₀ h)
  let good (a : R) : Prop := ∀ᶠ x in 𝓝 (0 : R), v x < v a
  have goodPos (a : R) (ha : good a) : 0 < v a := by
    have h := mem_of_mem_nhds ha
    change v 0 < v a at h
    simpa using h
  have goodMono {a b : R} (h : v a ≤ v b) (ha : good a) : good b :=
    ha.mono fun x hx => hx.trans_le h
  have goodOne : good 1 := by
    obtain ⟨k, -, hk⟩ := hB.mem_iff.mp hP
    apply hB.mem_iff.mpr
    refine ⟨k+1, trivial, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change v (x : R) < v 1
    have hx' : x ∈ I ^ k • Submodule.span A₀ (Set.range (fun g : (G : Set A₀) => (g : A₀))) := by
      rw [Subtype.range_coe]
      change x ∈ I ^ k • I
      rw [Ideal.smul_eq_mul]
      change x ∈ I ^ (k+1) at hx
      simpa only [pow_succ] using hx
    obtain ⟨a, ha, hax⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (I ^ k) _ x).mp hx'
    rw [← hax, map_one]
    change v (↑(a.sum fun i c => c * (i : A₀)) : R) < 1
    change v (A₀.subtype (∑ i ∈ a.support, a i * (i : A₀))) < 1
    rw [map_sum]
    simp only [map_mul, Subring.subtype_apply]
    apply v.map_sum_lt' zero_lt_one
    intro i _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (hPv _ (hk ⟨a i, ha i, rfl⟩)) zero_le).trans_lt (by simpa using hg i i.prop)
  have mulGoodLeft (a b : R) (h : good (a*b)) : good a := by
    have hb : 0 < v b := by
      have hp := goodPos _ h
      rw [map_mul] at hp
      exact pos_of_mul_pos_right hp zero_le
    have ht : Tendsto (fun x : R => x*b) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const b).tendsto (0 : R)
    filter_upwards [ht.eventually h] with x hx
    change v (x*b) < v (a*b) at hx
    simpa only [map_mul, mul_lt_mul_iff_of_pos_right hb] using hx
  have goodMul (a b : R) : good (a*b) ↔ good a ∧ good b := by
    constructor
    · intro h
      exact ⟨mulGoodLeft a b h, mulGoodLeft b a (mul_comm a b ▸ h)⟩
    · rintro ⟨ha,hb⟩
      obtain ⟨m, -, hm⟩ := hB.mem_iff.mp ha
      obtain ⟨n, -, hn⟩ := hB.mem_iff.mp hb
      apply hB.mem_iff.mpr
      refine ⟨m+n, trivial, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      change v (x : R) < v (a*b)
      change x ∈ I ^ (m+n) at hx
      rw [pow_add] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have h1 := hm ⟨y, hy, rfl⟩
        have h2 := hn ⟨z, hz, rfl⟩
        change v (y : R) < v a at h1
        change v (z : R) < v b at h2
        rw [Subring.coe_mul, map_mul, map_mul]
        exact (mul_le_mul_of_nonneg_right h1.le zero_le).trans_lt (mul_lt_mul_of_pos_left h2 (goodPos _ ha))
      · intro y z hy hz
        rw [Subring.coe_add]
        exact (v.map_add _ _).trans_lt (max_lt hy hz)
  let wfun (a : R) := if good a then v a else 0
  have hwle (a : R) : wfun a ≤ v a := by
    dsimp [wfun]; split_ifs <;> simp
  have hcmp (a b : R) (hb : good b) (h : wfun a ≤ wfun b) : v a ≤ v b := by
    by_contra! h'
    have ha := goodMono h'.le hb
    exact h.not_gt (by simpa [wfun, ha, hb] using h')
  let w : Valuation R (ValuativeRel.ValueGroupWithZero R) :=
    { toFun := wfun
      map_zero' := by simp [wfun]
      map_one' := by simp [wfun, goodOne]
      map_mul' := by
        intro a b
        by_cases ha : good a <;> by_cases hb : good b <;>
          simp [wfun, goodMul, ha, hb]
      map_add_le_max' := by
        intro a b
        by_cases hab : good (a+b)
        · rcases le_total (v a) (v b) with h | h
          · have h' := (v.map_add a b).trans (max_eq_right h).le
            have hb := goodMono h' hab
            exact (hwle _).trans (h'.trans (by simpa [wfun, hb] using le_max_right (wfun a) (v b)))
          · have h' := (v.map_add a b).trans (max_eq_left h).le
            have ha := goodMono h' hab
            exact (hwle _).trans (h'.trans (by simpa [wfun, ha] using le_max_left (v a) (wfun b)))
        · simp [wfun, hab] }
  have hw1 (a : R) : w a = wfun a := rfl
  have hpos {a : R} (h : ¬ w a ≤ w 0) : good a := by
    rw [map_zero, hw1] at h
    by_contra hn
    simp [wfun, hn] at h
  let q : Spa P := ⟨ValuativeRel.ofValuation w, by
    constructor
    · intro a b ha hb
      change ¬ w a ≤ w 0 at ha
      have hga := hpos ha
      have ht : Tendsto (fun x : R => x*b) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_mul_const b).tendsto (0 : R)
      filter_upwards [ht.eventually hga] with x hx
      change ¬ w a ≤ w (x*b)
      exact not_le_of_gt ((hwle _).trans_lt (by simpa [hw1, wfun, hga] using hx))
    · intro x hx
      change w x ≤ w 1
      rw [map_one]
      exact (hwle _).trans (hPv x hx)⟩
  refine ⟨q, mem_univ _, ?_⟩
  change (↑u : Filter (Spa P)) ≤ @nhds _ (TopologicalSpace.generateFrom _) q
  rw [TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun U hU => ?_
  obtain ⟨hq, T, s, _, rfl⟩ := hU
  change (¬ w s ≤ w 0) ∧ (∀ t ∈ T, w t ≤ w s) at hq
  have hs := hpos hq.1
  have hvs : ∀ᶠ p : Spa P in u, ¬ p.val.vle s 0 := by
    rw [Ultrafilter.eventually_not, ← hv]
    simpa using not_le_of_gt (goodPos _ hs)
  have ht : ∀ t ∈ T, ∀ᶠ p : Spa P in u, p.val.vle t s := fun t ht =>
    (hv _ _).mp (hcmp _ _ hs (hq.2 t ht))
  rw [le_principal_iff]
  exact hvs.and ((Filter.eventually_all_finset T).mpr ht)
