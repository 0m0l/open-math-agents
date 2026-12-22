import OMAStatements.S_mo_201331
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A counterexample to full-sequence convergence on the upper half-space

Source: https://mathoverflow.net/questions/201331
Credit: @Midvoy

Take two horizontal coordinates and weight exponent α = 1. At scale t a
translated smooth bump has squared gradient integral proportional to 1/t.
A finite collection of its translates takes the value one throughout an expanding
ball, with a zero function after each block. The sequence therefore has no
pointwise limit anywhere, although it converges to zero in the energy seminorm.
-/

open OMA.S_mo_201331 Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace MO201331

private abbrev E := Space 2

private def bump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def pulse (t : ℝ) (c x : E) : ℝ := bump (t • (x - c))

private lemma pulse_test {t : ℝ} (ht : 0 < t) (c : E) : test (pulse t c) := by
  have hs : ContDiff ℝ ∞ (fun x : E => x - c) := contDiff_id.sub contDiff_const
  refine ⟨bump.contDiff.comp (hs.const_smul t), ?_⟩
  exact (bump.hasCompactSupport.comp_smul ht.ne').comp_homeomorph (Homeomorph.subRight c)

private noncomputable def energy (f : E → ℝ) : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2

private lemma energy_pulse {t : ℝ} (ht : 0 < t) (c : E) :
    energy (pulse t c) = energy bump / t := by
  have deriv (x : E) : fderiv ℝ (pulse t c) x = t • fderiv ℝ (⇑bump) (t • (x-c)) := by
    change fderiv ℝ (fun x => (fun z => bump (t • z)) (x - c)) x = _
    rw [fderiv_comp_sub (f := fun z : E => bump (t • z)) c,
      fderiv_comp_smul (f := ⇑bump) t]
  unfold energy
  simp_rw [deriv, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun z : E => ‖fderiv ℝ (⇑bump) (t • z)‖ ^ 2) c,
    Measure.integral_comp_smul_of_nonneg volume (fun z : E => ‖fderiv ℝ (⇑bump) z‖ ^ 2) t
      (hR := ht.le)]
  rw [finrank_euclideanSpace_fin, smul_eq_mul]
  norm_num
  field_simp

private lemma sq_integrable {F : E → (E →L[ℝ] ℝ)} (hc : Continuous F) (hs : HasCompactSupport F) :
    Integrable (fun x => ‖F x‖ ^ 2) := by
  have hq : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ (fun x => ‖F x‖)) :=
    hs.norm.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport hq

private lemma pair_energy_le {f g : E → ℝ} (hf : test f) (hg : test g) :
    (∫ x in halfSpace 2, ‖fderiv ℝ f x - fderiv ℝ g x‖ ^ 2) ≤ 2 * (energy f + energy g) := by
  have cf := hf.1.continuous_fderiv (by simp)
  have cg := hg.1.continuous_fderiv (by simp)
  have sf := hf.2.fderiv (𝕜 := ℝ)
  have sg := hg.2.fderiv (𝕜 := ℝ)
  have iF := sq_integrable cf sf
  have iG := sq_integrable cg sg
  have iD := sq_integrable (cf.sub cg) (sf.sub sg)
  calc
    _ ≤ ∫ x, ‖fderiv ℝ f x - fderiv ℝ g x‖ ^ 2 :=
      setIntegral_le_integral iD (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ ∫ x, 2 * (‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2) := by
      apply integral_mono iD ((iF.add iG).const_mul 2)
      intro x
      let a := fderiv ℝ f x
      let b := fderiv ℝ g x
      change ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)
      have hs := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    _ = _ := by
      rw [integral_const_mul, integral_add iF iG]
      rfl

private lemma exists_centers (k : ℕ) : ∃ L : List E, ∀ x : E, ‖x‖ ≤ k →
    ∃ c ∈ L, dist x c < 1 / ((k : ℝ) + 1) := by
  classical
  obtain ⟨S, _, hS, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : E) (k : ℝ)) (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  refine ⟨hS.toFinset.toList, ?_⟩
  intro x hx
  have hx' : x ∈ closedBall (0 : E) k := by simpa using hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hcov hx')
  obtain ⟨hcS, hxc⟩ := mem_iUnion.mp hc
  exact ⟨c, by simpa using hcS, hxc⟩

private noncomputable def centers (k : ℕ) : List E := (exists_centers k).choose

/-- Cantor pairing places every finite cover in a single sequence. Indices
past the last centre at each scale give the zero function. -/
private noncomputable def entry (k j : ℕ) : E → ℝ :=
  match (centers k)[j]? with
  | some c => pulse ((k : ℝ) + 1) c
  | none => 0

private noncomputable def seq (n : ℕ) : E → ℝ := entry n.unpair.1 n.unpair.2

private lemma entry_test (k j : ℕ) : test (entry k j) := by
  unfold entry
  split
  · exact pulse_test (by positivity) _
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

private lemma energy_small (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n ≥ M, energy (seq n) < ε := by
  classical
  have ht : Tendsto (fun k : ℕ => energy bump / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (energy bump)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  let bound := (Finset.range K).sup (fun k => Nat.pair k (centers k).length)
  refine ⟨bound + 1, ?_⟩
  intro n hn
  obtain ⟨⟨k, j⟩, rfl⟩ := Nat.pairEquiv.surjective n
  change bound + 1 ≤ Nat.pair k j at hn
  change energy (seq (Nat.pair k j)) < ε
  simp only [seq, Nat.unpair_pair, entry]
  split
  next c he =>
    rw [energy_pulse (by positivity)]
    apply hK
    by_contra! hk
    have hj := (List.getElem?_eq_some_iff.mp he).choose
    have hb : Nat.pair k (centers k).length ≤ bound :=
      Finset.le_sup (f := fun k => Nat.pair k (centers k).length) (Finset.mem_range.mpr hk)
    have := Nat.pair_lt_pair_right k hj
    omega
  next => simpa [energy] using hε

private lemma seq_cauchy : energyCauchy 1 seq := by
  intro ε hε
  obtain ⟨M, hM⟩ := energy_small (ε / 4) (by positivity)
  refine ⟨M, ?_⟩
  intro i hi j hj
  have hweight : weight 2 1 = volume.restrict (halfSpace 2) := by
    simp [weight]
  rw [hweight]
  have hb := pair_energy_le (entry_test i.unpair.1 i.unpair.2) (entry_test j.unpair.1 j.unpair.2)
  change (∫ x in halfSpace 2, ‖fderiv ℝ (seq i) x - fderiv ℝ (seq j) x‖ ^ 2) ≤
    2 * (energy (seq i) + energy (seq j)) at hb
  linarith [hM i hi, hM j hj]

private lemma no_limit (x : E) (v : ℝ) : ¬ Tendsto (fun n => seq n x) atTop (𝓝 v) := by
  intro hv
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hv (1/2) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖x‖
  let k := max M k₀
  have hMk : M ≤ k := le_max_left _ _
  have hx : ‖x‖ ≤ k := hk₀.trans (Nat.cast_le.mpr (le_max_right _ _))
  have cover : ∃ c ∈ centers k, dist x c < 1 / ((k : ℝ) + 1) :=
    (exists_centers k).choose_spec x hx
  obtain ⟨c, hc, hxc⟩ := cover
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
  have h1 : seq (Nat.pair k j) x = 1 := by
    simp only [seq, Nat.unpair_pair, entry, List.getElem?_eq_getElem hj, he, pulse]
    apply bump.one_of_mem_closedBall
    have ht : 0 < (k : ℝ) + 1 := by positivity
    change dist (((k : ℝ) + 1) • (x - c)) 0 ≤ 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
    rw [mul_comm]
    exact ((lt_div_iff₀ ht).mp hxc).le
  have h0 : seq (Nat.pair k (centers k).length) x = 0 := by
    simp [seq, entry]
  have ha := hM (Nat.pair k j) (hMk.trans (Nat.left_le_pair _ _))
  have hb := hM (Nat.pair k (centers k).length) (hMk.trans (Nat.left_le_pair _ _))
  rw [h1, Real.dist_eq] at ha
  rw [h0, Real.dist_eq] at hb
  linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).1]

end MO201331

open MO201331 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201331.main) := by
  intro hall
  obtain ⟨f, hf, _⟩ := hall 2 (by decide) 1 (by norm_num) (by norm_num) seq
    (fun n => entry_test n.unpair.1 n.unpair.2) seq_cauchy
  have ho : IsOpen (halfSpace 2) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 2)).continuous
  have hn : (halfSpace 2).Nonempty :=
    ⟨EuclideanSpace.single (Fin.last 2) 1, by simp [halfSpace]⟩
  have hfalse : ∀ᵐ x ∂volume.restrict (halfSpace 2), False :=
    hf.mono fun x h => no_limit x (f x) h
  simp [ae_iff, (ho.measure_pos volume hn).ne'] at hfalse
