import OMAStatements.S_mo_461217
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open OMA.S_mo_461217
open scoped RestrictedProduct

namespace OMA.P_mo_461217

lemma makeMap (p : ℕ) [Fact p.Prime] {D : Type*} [AddCommGroup D] (b : D)
    (hb : b ≠ 0) (hp : p • b = 0) (a : Target p) (ha : p • a = 0) :
    ∃ g : D →+ Target p, g b = a := by
  let f : ℤ →+ D := zmultiplesHom D b
  let k : ℤ →+ Target p := zmultiplesHom (Target p) a
  have hf : f p = 0 := by simpa [f] using hp
  have hk : k p = 0 := by simpa [k] using ha
  let F := ZMod.lift p ⟨f, hf⟩
  let K := ZMod.lift p ⟨k, hk⟩
  have hi : Function.Injective F := by
    apply (ZMod.lift_injective p).mpr
    intro m hm
    change m • b = 0 at hm
    have horder : addOrderOf b = p := addOrderOf_eq_prime hp hb
    have hd : (p : ℤ) ∣ m := by rwa [← horder, addOrderOf_dvd_iff_zsmul_eq_zero]
    obtain ⟨l, rfl⟩ := hd
    push_cast
    simp
  letI : DivisibleBy (Target p) ℤ :=
    (QuotientAddGroup.mk'_surjective (unitBall p)).divisibleBy _ (fun _ _ => map_zsmul _ _ _)
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Target p)).extension_property_addMonoidHom F hi K
  refine ⟨g, ?_⟩
  have h := DFunLike.congr_fun hg (1 : ZMod p)
  change g (F 1) = K 1 at h
  have hF : F 1 = b := by simpa [F, f] using ZMod.lift_coe p ⟨f, hf⟩ (1 : ℤ)
  have hK : K 1 = a := by simpa [K, k] using ZMod.lift_coe p ⟨k, hk⟩ (1 : ℤ)
  simpa only [hF, hK] using h

lemma phase_single (p : ℕ) [Fact p.Prime] {I : Type} [DecidableEq I]
    (v : RProduct p I) (i : I) (x : ℂ_[p]) :
    phase p v (RestrictedProduct.single (fun _ : I => unitBall p) i x) =
      QuotientAddGroup.mk' (unitBall p) (v i * x) := by
  unfold phase
  rw [finsum_eq_single _ i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

end OMA.P_mo_461217

open OMA.P_mo_461217

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_461217.main := by
  classical
  intro p hp I hI H
  let i : I := Classical.choice hI
  let Q := QuotientAddGroup.mk' (unitBall p)
  have hQ (x : ℂ_[p]) : Q x = 0 ↔ ‖x‖ ≤ 1 := QuotientAddGroup.eq_zero_iff x
  have hpn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans Padic.norm_p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hne : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let x : ℂ_[p] := (p : ℂ_[p])⁻¹
  have hx : ‖x‖ = p := by simp [x, hpn]
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by decide)
  have hy2 : ‖y‖ ^ 2 = p := by rw [← norm_pow, hy, hx]
  have hy1 : 1 < ‖y‖ := by nlinarith [norm_nonneg y]
  have hyx : ‖y‖ < p := by nlinarith
  have hxzero : p • Q x = 0 := by
    rw [← map_nsmul, hQ, nsmul_eq_mul]
    change ‖(p : ℂ_[p]) * (p : ℂ_[p])⁻¹‖ ≤ 1
    rw [mul_inv_cancel₀ hne, norm_one]
  have hyzero : p • Q y = 0 := by
    rw [← map_nsmul, hQ, nsmul_eq_mul, norm_mul, hpn]
    exact le_of_lt (by rwa [inv_mul_lt_one₀ hp0])
  have hxne : Q x ≠ 0 := by rw [ne_eq, hQ, hx]; exact not_le.mpr hp1
  let S := AddSubgroup.zmultiples (Q x)
  have hnot : Q y ∉ S := by
    intro h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    rw [← map_zsmul, zsmul_eq_mul] at hn
    have hz : ‖(n : ℂ_[p]) * x - y‖ ≤ 1 := by
      apply (hQ _).mp
      rw [map_sub, hn, sub_self]
    have hnorm : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
      have hh := PadicComplex.norm_extends' p (n : ℚ_[p])
      change ‖algebraMap ℚ_[p] ℂ_[p] (n : ℚ_[p])‖ = _ at hh
      rwa [map_intCast] at hh
    by_cases hd : (p : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : ‖(m : ℂ_[p])‖ ≤ 1 := by
        have hh := PadicComplex.norm_extends' p (m : ℚ_[p])
        change ‖algebraMap ℚ_[p] ℂ_[p] (m : ℚ_[p])‖ = _ at hh
        rw [map_intCast] at hh
        exact hh.trans_le (Padic.norm_int_le_one m)
      have hsmall : ‖(((p : ℤ) * m : ℤ) : ℂ_[p]) * x‖ ≤ 1 := by
        push_cast
        rw [norm_mul, norm_mul, hpn, hx, mul_right_comm, inv_mul_cancel₀ hp0.ne', one_mul]
        exact hm
      have hh := PadicComplex.isNonarchimedean p ((↑((p : ℤ) * m) : ℂ_[p]) * x)
        (y - ((↑((p : ℤ) * m) : ℂ_[p]) * x))
      rw [add_comm _ (y - _), sub_add_cancel] at hh
      rw [← norm_sub_rev] at hz
      exact hy1.not_ge (hh.trans (max_le hsmall hz))
    · have hn1 : ‖(n : ℂ_[p])‖ = 1 := by
        rw [hnorm]
        apply le_antisymm (Padic.norm_int_le_one n)
        exact le_of_not_gt (fun hh => hd (Padic.norm_intCast_lt_one_iff.mp hh))
      have hlarge : ‖(n : ℂ_[p]) * x‖ = p := by rw [norm_mul, hn1, one_mul, hx]
      have hh := PadicComplex.isNonarchimedean p ((n : ℂ_[p]) * x - y) y
      rw [sub_add_cancel, hlarge] at hh
      exact (not_le.mpr (max_lt_iff.mpr ⟨hp1, hyx⟩)) (hh.trans (max_le_max hz le_rfl))
  let J := QuotientAddGroup.mk' S
  have hb : J (Q y) ≠ 0 := by
    intro h
    exact hnot ((QuotientAddGroup.eq_zero_iff _).mp h)
  have hbp : p • J (Q y) = 0 := by rw [← map_nsmul, hyzero, map_zero]
  obtain ⟨g, hg⟩ := makeMap p (J (Q y)) hb hbp (Q x) hxzero
  let f := g.comp J
  let ev : RProduct p I →+ ℂ_[p] :=
    { toFun := fun w => w i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let F := f.comp (Q.comp ev)
  have hopen : IsOpen (unitBall p : Set ℂ_[p]) := by
    convert IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) (r := 1) one_ne_zero using 1
    ext z
    simp [unitBall, Metric.mem_closedBall, dist_zero_right]
  letI : DiscreteTopology (Target p) := QuotientAddGroup.discreteTopology_iff.mpr hopen
  have hfc : Continuous (f : Target p → Target p) := continuous_of_discreteTopology
  have hmc : Continuous (Q : ℂ_[p] → Target p) := QuotientAddGroup.continuous_mk
  have hec : Continuous (ev : RProduct p I → ℂ_[p]) := RestrictedProduct.continuous_eval i
  have hc : Continuous F := hfc.comp (hmc.comp hec)
  obtain ⟨v, hv⟩ := H F hc
  have hfx : F (RestrictedProduct.single (fun _ : I => unitBall p) i x) = 0 := by
    change g (J (Q (RestrictedProduct.single (fun _ : I => unitBall p) i x i))) = 0
    rw [RestrictedProduct.single_eq_same]
    have hj : J (Q x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
    rw [hj, map_zero]
  have hfy : F (RestrictedProduct.single (fun _ : I => unitBall p) i y) = Q x := by
    change g (J (Q (RestrictedProduct.single (fun _ : I => unitBall p) i y i))) = Q x
    rw [RestrictedProduct.single_eq_same, hg]
  rw [hv, phase_single, hQ, norm_mul, hx] at hfx
  rw [hv, phase_single] at hfy
  have hzero : Q (v i * y) = 0 := by
    apply (hQ _).mpr
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hyx.le (norm_nonneg _)).trans hfx
  exact hxne (hfy.symm.trans hzero)
