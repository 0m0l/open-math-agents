import OMAStatements.S_mo_152447
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

open OMA.S_mo_152447
open Topology Filter

namespace OMA.P_mo_152447

lemma boundedCompatible {G : Type} [MetricSpace G] :
    Compatible (fun x y : G => min (dist x y) 1) := by
  refine ⟨fun x y => le_min dist_nonneg zero_le_one, ?_, fun x y => by simp only [dist_comm x y], ?_, ?_⟩
  · intro x y
    simp [min_eq_iff, dist_eq_zero]
    rintro rfl
    simp
  · intro x y z
    dsimp only
    by_cases h₁ : dist x y ≤ 1 <;> by_cases h₂ : dist y z ≤ 1
    · rw [min_eq_left h₁, min_eq_left h₂]
      exact (min_le_left _ _).trans (dist_triangle _ _ _)
    · rw [min_eq_left h₁, min_eq_right (le_of_not_ge h₂)]
      linarith [min_le_right (dist x z) (1 : ℝ), dist_nonneg (x := x) (y := y)]
    · rw [min_eq_right (le_of_not_ge h₁), min_eq_left h₂]
      linarith [min_le_right (dist x z) (1 : ℝ), dist_nonneg (x := y) (y := z)]
    · rw [min_eq_right (le_of_not_ge h₁), min_eq_right (le_of_not_ge h₂)]
      linarith [min_le_right (dist x z) (1 : ℝ)]
  · intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨r, hr, hs⟩ := h x hx
      refine ⟨min r 1, lt_min hr zero_lt_one, fun y hy => hs ?_⟩
      rw [Metric.mem_ball, dist_comm]
      exact (min_lt_iff.mp hy).elim (fun h => h.trans_le (min_le_left _ _))
        (fun h => (not_lt_of_ge (min_le_right _ _) h).elim)
    · intro h x hx
      obtain ⟨r, hr, hs⟩ := h x hx
      exact ⟨r, hr, fun y hy => hs y ((min_le_left _ _).trans_lt (by
        simpa [Metric.mem_ball, dist_comm] using hy))⟩

lemma sumCompatible {G : Type} [MetricSpace G] (f : C(G, ℝ)) :
    Compatible (fun x y : G => dist x y + dist (f x) (f y)) := by
  refine ⟨fun _ _ => add_nonneg dist_nonneg dist_nonneg, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero]
    aesop
  · intro x y
    dsimp only
    rw [dist_comm x y, dist_comm (f x) (f y)]
  · intro x y z
    linarith [dist_triangle x y z, dist_triangle (f x) (f y) (f z)]
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
      exact ⟨r, hr, fun y hy => hball (by
        rw [Metric.mem_ball, dist_comm]
        linarith [dist_nonneg (x := f x) (y := f y)])⟩
    · intro hs
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨r, hr, hball⟩ := hs x hx
      have hc : Continuous (fun y => dist x y + dist (f x) (f y)) :=
        (continuous_const.dist continuous_id).add (continuous_const.dist f.continuous)
      exact Filter.mem_of_superset
        ((isOpen_lt hc continuous_const).mem_nhds (by simpa using hr)) (fun y hy => hball y hy)

lemma closeRoot {p : ℕ} [Fact p.Prime] {z : PadicComplex p} {k : ℕ}
    (hk : p.Coprime k) (hz : z ^ k = 1) (hc : ‖z - 1‖ < 1) : z = 1 := by
  have hu := PadicComplex.isNonarchimedean p
  have hn : ‖z‖ ≤ 1 := by
    have h := hu (z - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_eq_right hc.le).le
  have hpw (n : ℕ) : ‖z ^ n - 1‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show z ^ (n + 1) - 1 = (z ^ n - 1) * z + (z - 1) by rw [pow_succ]; ring]
      refine (hu _ _).trans_lt (max_lt ?_ hc)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans_lt ih
  have hs (n : ℕ) : ‖(∑ j ∈ Finset.range n, z ^ j) - (n : PadicComplex p)‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (hu _ _).trans_lt (max_lt ih (hpw n))
  by_contra h
  have hm := geom_sum_mul z k
  rw [hz, sub_self, mul_eq_zero] at hm
  have hc' := hs k
  have hnorm := PadicComplex.norm_extends' p (k : ℚ_[p])
  change ‖algebraMap (PadicAlgCl p) (PadicComplex p)
    (algebraMap ℚ_[p] (PadicAlgCl p) (k : ℚ_[p]))‖ = _ at hnorm
  rw [map_natCast, map_natCast, Padic.norm_natCast_eq_one_iff.mpr hk] at hnorm
  rw [hm.resolve_right (sub_ne_zero.mpr h), zero_sub, norm_neg, hnorm] at hc' 
  exact (lt_irrefl _ hc')

end OMA.P_mo_152447

open OMA.P_mo_152447

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_152447.main := by
  classical
  constructor
  · intro p hp G _ _ i hi
    refine ⟨⟨_, boundedCompatible, fun _ => min_le_right _ _⟩, ?_⟩
    let k (n : ℕ) := p * n + 1
    have hk (n : ℕ) : 0 < k n := Nat.zero_lt_succ _
    have cop (n : ℕ) : p.Coprime (k n) := by simp [k, Nat.coprime_mul_left_add_right]
    obtain ⟨z, hz⟩ : ∃ z : ℕ → PadicComplex p, ∀ n, IsPrimitiveRoot (z n) (k n) := by
      have h (n : ℕ) : ∃ z : PadicComplex p, IsPrimitiveRoot z (k n) := by
        letI : NeZero (k n) := ⟨(hk n).ne'⟩
        exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _
      choose z hz using h
      exact ⟨z, hz⟩
    let u (n : ℕ) := Units.mk0 (z n) ((hz n).ne_zero (hk n).ne')
    letI : TopologicalSpace ℕ := ⊥
    letI : DiscreteTopology ℕ := ⟨rfl⟩
    have he : IsClosedEmbedding z := isClosedEmbedding_of_spaced_out (Metric.dist_mem_uniformity zero_lt_one) (by
      intro m n hmn hd
      change dist (z m) (z n) < 1 at hd
      have hnorm : ‖z n‖ = 1 :=
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hk n, (hz n).pow_eq_one⟩).norm_eq_one
      have heq : z m / z n = 1 := closeRoot (Nat.Coprime.mul_right (cop m) (cop n)) (by
        rw [div_pow, pow_mul, (hz m).pow_eq_one, one_pow, mul_comm (k m), pow_mul,
          (hz n).pow_eq_one, one_pow, div_one]) (by
        rw [show z m / z n - 1 = (z m - z n) / z n by
          rw [sub_div, div_self ((hz n).ne_zero (hk n).ne')], norm_div, hnorm, div_one]
        simpa [dist_eq_norm] using hd)
      have hzero := (hz n).ne_zero (hk n).ne'
      have hzmn : z m = z n := (div_eq_iff hzero).mp heq |>.trans (one_mul _)
      have hkmn : k m = k n :=
        (hz m).eq_orderOf.trans ((congrArg orderOf hzmn).trans (hz n).eq_orderOf.symm)
      exact hmn (Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel hkmn)))
    have hu : IsClosedEmbedding u := IsClosedEmbedding.of_comp Units.isEmbedding_val₀ he
    obtain ⟨f, hf⟩ := ContinuousMap.exists_extension' (hi.comp hu)
      (⟨fun n : ℕ => (n : ℝ), continuous_of_discreteTopology⟩ : C(ℕ, ℝ))
    refine ⟨_, sumCompatible f, fun B => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (B + f 1)
    refine ⟨i (u n), ⟨k n, hk n, ?_⟩, ?_⟩
    · rw [← map_pow, ← map_one i]
      congr 1
      apply Units.ext
      change z n ^ k n = 1
      exact (hz n).pow_eq_one
    · have hfn : f (i (u n)) = (n : ℝ) := congrFun hf n
      rw [Real.dist_eq, hfn]
      linarith [le_abs_self ((n : ℝ) - f 1), dist_nonneg (x := i (u n)) (y := 1)]
  · intro X _ _ u h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have he (z : X) : ∀ᶠ n in atTop, u n = z := by
      simpa using h ({z} : Set X)ᶜ isClosed_singleton.isOpen_compl (by simp)
    obtain ⟨n, hx, hy⟩ := ((he x).and (he y)).exists
    exact hxy (hx.symm.trans hy)
