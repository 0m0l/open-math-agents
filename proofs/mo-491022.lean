import OMAStatements.S_mo_491022
import Mathlib

open Set Filter Metric TopologicalSpace Polynomial
open scoped Cardinal Topology

namespace CountableAffineOrbit

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable abbrev P := ℚ_[2]
private noncomputable abbrev K := PadicAlgCl 2

private theorem algebraic_dense : Dense {x : K | IsAlgebraic ℚ x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  let f := minpoly P x
  have hi : IsIntegral P x := Algebra.IsIntegral.isIntegral x
  have hf : f.Monic := minpoly.monic hi
  have hroot : f.aeval x = 0 := minpoly.aeval P x
  have hdeg : 0 < f.natDegree := minpoly.natDegree_pos hi
  let M := max ‖x‖ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let δ := (ε / M) ^ f.natDegree / (f.natDegree + 1 : ℝ)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hden : DenseRange (algebraMap ℚ P) := Padic.denseRange_ratCast 2
  obtain ⟨q, hq, hd, hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hden hf hδ
  let g := q.map (algebraMap ℚ P)
  have hgd : g.natDegree = f.natDegree := by
    simpa [g] using hd.symm
  have hs : (g.map (algebraMap P K)).Splits := IsAlgClosed.splits _
  obtain ⟨z, hz, hclose⟩ :=
    exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hδ hroot hf (hq.map _) hgd hc hs
  have hza : IsAlgebraic ℚ z := by
    refine ⟨q, hq.ne_zero, ?_⟩
    have hz' : g.aeval z = 0 := (mem_aroots.mp hz).2
    simpa [g] using hz'
  have hdiv : 0 < ε / M := div_pos hε hM
  have hcast : (f.natDegree : ℝ) ≠ 0 := by positivity
  have hscale : (f.natDegree + 1 : ℝ) * δ = (ε / M) ^ f.natDegree := by
    dsimp [δ]
    rw [← mul_div_assoc, mul_comm (f.natDegree + 1 : ℝ),
      mul_div_cancel_right₀ _ (by positivity : (f.natDegree + 1 : ℝ) ≠ 0)]
  change ‖x - z‖ < ((f.natDegree + 1 : ℝ) * δ) ^ (f.natDegree : ℝ)⁻¹ * M at hclose
  rw [hscale, ← Real.rpow_natCast, ← Real.rpow_mul hdiv.le,
    mul_inv_cancel₀ hcast, Real.rpow_one, div_mul_cancel₀ _ hM.ne'] at hclose
  refine ⟨z, ?_, hza⟩
  change dist z x < ε
  rwa [dist_comm, dist_eq_norm]

private theorem K_separable : SeparableSpace K :=
  ⟨⟨_, Algebraic.countable ℚ K, algebraic_dense⟩⟩

private theorem K_card : Cardinal.mk K = 𝔠 := by
  haveI : SeparableSpace K := K_separable
  obtain ⟨s, hs⟩ := exists_dense_seq K
  apply le_antisymm
  · have hInj : Function.Injective (fun x : K => fun n : ℕ => dist x (s n)) := by
      intro x y heq
      by_contra hne
      have hp : 0 < dist x y := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := (Metric.denseRange_iff.mp hs) x (dist x y / 3) (by positivity)
      have hh := dist_triangle x (s n) y
      have he : dist x (s n) = dist y (s n) := congrFun heq n
      rw [dist_comm (s n) y, ← he] at hh
      linarith
    calc
      Cardinal.mk K ≤ Cardinal.mk (ℕ → ℝ) := Cardinal.mk_le_of_injective hInj
      _ = 𝔠 := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
            Cardinal.mk_real, Cardinal.mk_nat, Cardinal.continuum_power_aleph0]
  · have hp : Perfect (Set.univ : Set P) := by
      haveI : PerfectSpace P := perfectSpace_iff_forall_not_isolated.mpr fun _ => inferInstance
      exact PerfectSpace.univ_perfect P
    obtain ⟨u, _, _, hu⟩ := hp.exists_nat_bool_injection Set.univ_nonempty
    have hu' := (algebraMap P K).injective.comp hu
    calc
      𝔠 = Cardinal.mk (ℕ → Bool) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool,
          Cardinal.mk_nat, Cardinal.two_power_aleph0]
      _ ≤ Cardinal.mk K := Cardinal.mk_le_of_injective hu'

private theorem real_embedding : Nonempty (ℝ →+* K) := by
  have hcard : Cardinal.mk ℂ = Cardinal.mk K := Cardinal.mk_complex.trans K_card.symm
  have hlarge : ℵ₀ < Cardinal.mk ℂ := Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hlarge (Cardinal.eq.mp hcard)
  exact ⟨e.toRingHom.comp Complex.ofRealHom⟩

private theorem orbit (φ : ℝ →+* K) :
    ∃ A : Set ℝ, A.Nonempty ∧ A ≠ Set.univ ∧
      {S : Set ℝ | ∃ x y : ℝ, y ≠ 0 ∧ S = (fun t : ℝ => x + y * t) '' A}.Countable := by
  let A : Set ℝ := {x | ‖φ x‖ < 1}
  refine ⟨A, ⟨0, by simp [A]⟩, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℝ) ∈ A := by rw [h]; exact Set.mem_univ _
    simpa [A] using h1
  haveI : SeparableSpace K := K_separable
  obtain ⟨s, hs⟩ := exists_dense_seq K
  let family (ij : ℕ × ℕ) : Set ℝ := φ ⁻¹' ball (s ij.1) ‖s ij.2‖
  refine (Set.countable_range family).mono ?_
  rintro _ ⟨x, y, hy, rfl⟩
  have hp : 0 < ‖φ y‖ := norm_pos_iff.mpr fun h => hy (φ.injective (h.trans φ.map_zero.symm))
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hs (φ x) ‖φ y‖ hp
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hs (φ y) ‖φ y‖ hp
  have hj' : dist (s j) (φ y) < dist (φ y) 0 := by
    simpa only [dist_comm (s j) (φ y), dist_zero_right] using hj
  have hr := IsUltrametricDist.dist_eq_max_of_dist_ne_dist (s j) (φ y) 0 hj'.ne
  rw [max_eq_right hj'.le, dist_zero_right, dist_zero_right] at hr
  have hb : ball (φ x) ‖φ y‖ = ball (s i) ‖φ y‖ :=
    IsUltrametricDist.ball_eq_of_mem (by simpa only [Metric.mem_ball, dist_comm (s i) (φ x)] using hi)
  have hoff (v : ℝ) : (v - x) / y ∈ A ↔ dist (φ v) (φ x) < ‖φ y‖ := by
    change ‖φ ((v - x) / y)‖ < 1 ↔ _
    rw [map_div₀, map_sub, norm_div, div_lt_iff₀ hp, one_mul, dist_eq_norm]
  refine ⟨(i, j), ?_⟩
  change (φ ⁻¹' ball (s i) ‖s j‖) = _
  rw [hr, ← hb]
  ext v
  change dist (φ v) (φ x) < ‖φ y‖ ↔ v ∈ (fun t : ℝ => x + y * t) '' A
  constructor
  · intro hv
    refine ⟨(v - x) / y, (hoff v).2 hv, ?_⟩
    field_simp [hy] <;> ring
  · rintro ⟨u, hu, rfl⟩
    apply (hoff _).1
    have he : (x + y * u - x) / y = u := by field_simp [hy] <;> ring
    rw [he]
    exact hu

private theorem solved : type_of% @OMA.S_mo_491022.main := by
  obtain ⟨φ⟩ := real_embedding
  exact orbit φ

end CountableAffineOrbit

theorem OMA.solution : type_of% @OMA.S_mo_491022.main := CountableAffineOrbit.solved
