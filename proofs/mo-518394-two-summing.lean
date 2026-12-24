import OMAStatements.S_mo_518394_two_summing
import Mathlib

open OMA.S_mo_518394_two_summing
open scoped ENNReal NNReal
open Filter Topology

namespace TwoSumming

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {F : ℕ → Submodule ℂ X} {G : ℕ → Submodule ℂ Y}
  {m : ℕ}

private theorem dual_le (x : Fin m → X) (φ : X →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    familyL2 (fun i => φ (x i)) ≤ weakL2 x := by
  unfold weakL2
  refine le_ciSup (f := fun ψ : {ψ : X →L[ℂ] ℂ // ‖ψ‖ ≤ 1} =>
    familyL2 (fun i => ψ.val (x i))) ?_ (⟨φ, hφ⟩ : {ψ : X →L[ℂ] ℂ // ‖ψ‖ ≤ 1})
  refine ⟨familyL2 x, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact (ψ.val.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ψ.property)

private theorem dual_sq (x : Fin m → X) (φ : X →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    (∑ i, ‖φ (x i)‖ ^ 2) ≤ weakL2 x ^ 2 := by
  have h := dual_le x φ hφ
  simpa [familyL2, Real.sq_sqrt, Finset.sum_nonneg, sq_nonneg] using
    pow_le_pow_left₀ (show 0 ≤ familyL2 (fun i => φ (x i)) from Real.sqrt_nonneg _) h 2

private theorem pi_estimate {J : Type} [Fintype J] (T : X →L[ℂ] Y)
    (d : ℝ≥0) (hd : piTwo T ≤ d) (x : J → X) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ φ : X →L[ℂ] ℂ, ‖φ‖ ≤ 1 → (∑ i, ‖φ (x i)‖ ^ 2) ≤ B) :
    (∑ i, ‖T (x i)‖ ^ 2) ≤ (d : ℝ) ^ 2 * B := by
  classical
  let e := (Fintype.equivFin J).symm
  have hw : weakL2 (x ∘ e) ≤ Real.sqrt B := by
    let : Nonempty {φ : X →L[ℂ] ℂ // ‖φ‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    apply ciSup_le
    intro φ
    apply Real.sqrt_le_sqrt
    rw [show (∑ i, ‖φ.val ((x ∘ e) i)‖ ^ 2) = ∑ i, ‖φ.val (x i)‖ ^ 2 from
      e.sum_comp (fun j => ‖φ.val (x j)‖ ^ 2)]
    exact hx _ φ.property
  have ht : Tendsto (fun r : ℝ => r ^ 2 * B) (𝓝[>] (d : ℝ)) (𝓝 ((d : ℝ) ^ 2 * B)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.pow 2)).mul_const B
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (d : ℝ) < r at hr
  let c : ℝ≥0 := ⟨r, d.coe_nonneg.trans hr.le⟩
  have hlt : piTwo T < (c : ℝ≥0∞) := hd.trans_lt (ENNReal.coe_lt_coe.mpr hr)
  unfold piTwo at hlt
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hlt
  obtain ⟨h, hac⟩ := iInf_lt_iff.mp ha
  have har : (a : ℝ) ≤ r := (ENNReal.coe_lt_coe.mp hac).le
  have hle : familyL2 (fun i => T ((x ∘ e) i)) ≤ r * Real.sqrt B :=
    (h _ _).trans ((mul_le_mul_of_nonneg_left hw a.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right har (Real.sqrt_nonneg _)))
  have hs := pow_le_pow_left₀ (show 0 ≤ familyL2 (fun i => T ((x ∘ e) i)) from
    Real.sqrt_nonneg _) hle 2
  rw [familyL2, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hB] at hs
  rwa [← e.sum_comp (fun j => ‖T (x j)‖ ^ 2)]

private theorem coordinates (h : IsOneUnconditionalFDD F) :
    ∃ f : X → ℕ → X, (∀ x n, f x n ∈ F n) ∧ (∀ x, HasSum (f x) x) ∧
      ∀ (s : Finset ℕ) (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) →
        ∃ L : X →L[ℂ] X, ‖L‖ ≤ 1 ∧ ∀ x, L x = ∑ n ∈ s, a n • f x n := by
  classical
  choose f hf using fun x => (h.2.1 x).exists
  refine ⟨f, fun x => (hf x).1, fun x => (hf x).2, ?_⟩
  intro s a ha
  have hadd (x y : X) : f (x + y) = fun n => f x n + f y n :=
    (h.2.1 _).unique (hf _) ⟨fun n => (F n).add_mem ((hf x).1 n) ((hf y).1 n),
      (hf x).2.add (hf y).2⟩
  have hsm (c : ℂ) (x : X) : f (c • x) = fun n => c • f x n :=
    (h.2.1 _).unique (hf _) ⟨fun n => (F n).smul_mem c ((hf x).1 n),
      (hf x).2.const_smul c⟩
  let L : X →ₗ[ℂ] X :=
    { toFun := fun x => ∑ n ∈ s, a n • f x n
      map_add' := by intros; simp [hadd, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [hsm, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _ }
  have hb (x : X) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    have ht : Tendsto (fun t : Finset ℕ => ∑ n ∈ t, f x n) atTop (𝓝 x) := (hf x).2
    apply ge_of_tendsto ht.norm
    filter_upwards [eventually_ge_atTop s] with t hst
    let b := fun n => if n ∈ s then a n else (0 : ℂ)
    have he : L x = ∑ n ∈ t, b n • f x n := by
      change ∑ n ∈ s, a n • f x n = _
      rw [← Finset.sum_subset hst (f := fun n => b n • f x n)
        (by intros; simp [b, *])]
      exact Finset.sum_congr rfl fun n hn => by simp [b, hn]
    rw [he]
    exact h.2.2 t _ b (fun n _ => (hf x).1 n) fun n _ => by
      dsimp [b]
      split
      · exact ha n
      · simp
  exact ⟨L.mkContinuous 1 hb, L.mkContinuous_norm_le zero_le_one hb, fun _ => rfl⟩

private def sign (t : Finset ℕ) (n : ℕ) : ℂ := if n ∈ t then -1 else 1

private theorem sign_le (t : Finset ℕ) (n : ℕ) : ‖sign t n‖ ≤ 1 := by
  unfold sign
  split <;> simp

private theorem sign_norm (h : IsOneUnconditionalFDD G) (s t : Finset ℕ)
    (y : ℕ → Y) (hy : ∀ n, y n ∈ G n) :
    ‖∑ n ∈ s, sign t n • y n‖ = ‖∑ n ∈ s, y n‖ := by
  refine le_antisymm (h.2.2 s y _ (fun n _ => hy n) (fun n _ => sign_le t n)) ?_
  have hi (n : ℕ) : sign t n * sign t n = 1 := by
    unfold sign
    split <;> simp
  simpa only [smul_smul, hi, one_smul] using
    h.2.2 s (fun n => sign t n • y n) (sign t)
      (fun n _ => (G n).smul_mem _ (hy n)) (fun n _ => sign_le t n)

private theorem signs_sq (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ s.powerset, ‖∑ n ∈ s, sign t n * f n‖ ^ 2) =
      (s.powerset.card : ℝ) * ∑ n ∈ s, ‖f n‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_powerset_insert hk, ← Finset.sum_add_distrib]
    have step (t : Finset ℕ) (ht : t ∈ s.powerset) :
        ‖∑ n ∈ insert k s, sign t n * f n‖ ^ 2 +
        ‖∑ n ∈ insert k s, sign (insert k t) n * f n‖ ^ 2 =
        2 * (‖∑ n ∈ s, sign t n * f n‖ ^ 2 + ‖f k‖ ^ 2) := by
      have hkt : k ∉ t := fun h => hk (Finset.mem_powerset.mp ht h)
      have hs : ∑ n ∈ s, sign (insert k t) n * f n = ∑ n ∈ s, sign t n * f n :=
        Finset.sum_congr rfl fun n hn => by
          have hnk : n ≠ k := fun h => hk (h ▸ hn)
          simp [sign, hnk]
      rw [Finset.sum_insert hk, Finset.sum_insert hk, hs,
        show sign t k = 1 by simp [sign, hkt],
        show sign (insert k t) k = -1 by simp [sign], one_mul, neg_one_mul,
        add_comm (f k), add_comm (-f k), ← sub_eq_add_neg]
      exact parallelogram_law_with_norm ℂ _ _
    rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Finset.sum_add_distrib, ih,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_insert hk, Finset.card_powerset,
      Finset.card_powerset, Finset.card_insert_of_notMem hk, pow_succ]
    push_cast
    ring

private theorem energy (s : Finset ℕ) (f : ℕ → Fin m → X) (φ : X →L[ℂ] ℂ) :
    (∑ p : ↥s.powerset × Fin m, ‖φ (∑ n ∈ s, sign p.1 n • f n p.2)‖ ^ 2) =
      (s.powerset.card : ℝ) * ∑ n ∈ s, ∑ i, ‖φ (f n i)‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := s), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_coe_sort s.powerset (fun t => ‖∑ n ∈ s, sign t n * φ (f n i)‖ ^ 2)]
  exact signs_sq s (fun n => φ (f n i))

private theorem block_energy (hF : IsOneUnconditionalFDD F)
    (x : Fin m → X) :
    ∃ f : ℕ → Fin m → X, (∀ n i, f n i ∈ F n) ∧
      (∀ i, HasSum (fun n => f n i) (x i)) ∧
      ∀ (s : Finset ℕ) (φ : X →L[ℂ] ℂ), ‖φ‖ ≤ 1 →
        (∑ n ∈ s, ∑ i, ‖φ (f n i)‖ ^ 2) ≤ weakL2 x ^ 2 := by
  obtain ⟨g, hg, hsum, hL⟩ := coordinates hF
  let f := fun n i => g (x i) n
  refine ⟨f, fun n i => hg _ _, fun i => hsum _, ?_⟩
  intro s φ hφ
  have hc : 0 < (s.powerset.card : ℝ) := by
    rw [Finset.card_powerset]
    positivity
  apply le_of_mul_le_mul_left _ hc
  rw [← energy s f φ, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _t : ↥s.powerset, weakL2 x ^ 2 := by
      refine Finset.sum_le_sum fun t _ => ?_
      obtain ⟨L, hl, he⟩ := hL s (sign t) (sign_le t)
      have hcomp : ‖φ.comp L‖ ≤ 1 :=
        (φ.opNorm_comp_le L).trans (mul_le_one₀ hφ (norm_nonneg _) hl)
      simpa only [ContinuousLinearMap.comp_apply, he, f] using dual_sq x _ hcomp
    _ = _ := by simp

private theorem splitBlock (E : Submodule ℂ X) [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (f : Fin m → X) (hf : ∀ i, f i ∈ E) :
    ∃ (z w : X) (a b : Fin m → ℂ),
      (z ∈ E ∧ z ≠ 0) ∧ (w ∈ E ∧ w ≠ 0) ∧
      (∀ i, f i = a i • z + b i • w) ∧
      ∀ φ : X →L[ℂ] ℂ,
        (∑ i, ‖φ (a i • z)‖ ^ 2) ≤ ∑ i, ‖φ (f i)‖ ^ 2 ∧
        (∑ i, ‖φ (b i • w)‖ ^ 2) ≤ ∑ i, ‖φ (f i)‖ ^ 2 := by
  let e := Module.finBasisOfFinrankEq ℂ E hd
  let u : X := e 0
  let w : X := e 1
  let a : Fin m → ℂ := fun i => e.repr ⟨f i, hf i⟩ 0
  let b : Fin m → ℂ := fun i => e.repr ⟨f i, hf i⟩ 1
  have he (i) : f i = a i • u + b i • w := by
    have h := e.sum_repr ⟨f i, hf i⟩
    rw [Fin.sum_univ_two] at h
    exact congrArg (fun x : E => (x : X)) h.symm
  let A : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 a
  let B : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 b
  let K := Submodule.span ℂ {A}
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (K.starProjection_apply_mem B)
  have ha : K.starProjection A = A :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (by simp))
  let z := u + c • w
  have hz : z ≠ 0 := by
    intro h
    have h' : e 0 + c • e 1 = 0 := Subtype.ext h
    have := congrArg (fun x => e.repr x 0) h'
    simp at this
  refine ⟨z, w, a, fun i => b i - c * a i,
    ⟨E.add_mem (e 0).property (E.smul_mem c (e 1).property), hz⟩,
    ⟨(e 1).property, fun h => e.ne_zero 1 (Subtype.ext h)⟩, ?_, ?_⟩
  · intro i
    rw [he]
    dsimp [z]
    module
  intro φ
  let V : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i => φ (f i))
  have hv : V = φ u • A + φ w • B := by
    ext i
    simp [V, A, B, he, mul_comm]
  have hp : K.starProjection V = WithLp.toLp 2 (fun i => φ (a i • z)) := by
    rw [hv, map_add, map_smul, map_smul, ha, ← hc]
    ext i
    simp [A, z]
    ring
  have hq : Kᗮ.starProjection V =
      WithLp.toLp 2 (fun i => φ ((b i - c * a i) • w)) := by
    rw [Submodule.starProjection_orthogonal_val, hp]
    ext i
    simp [V, he, z]
    ring
  have p := K.norm_starProjection_apply_le V
  have q := Kᗮ.norm_starProjection_apply_le V
  rw [hp] at p
  rw [hq] at q
  simpa [EuclideanSpace.norm_eq, V, Real.sq_sqrt, Finset.sum_nonneg,
    sq_nonneg] using And.intro (pow_le_pow_left₀ (norm_nonneg _) p 2)
      (pow_le_pow_left₀ (norm_nonneg _) q 2)

private theorem diagonal_estimate (hG : IsOneUnconditionalFDD G) (T : X →L[ℂ] Y)
    (hT : IsBlockDiagonal F G T) (d : ℝ≥0) (hd : diagonalBound F T ≤ d)
    (s : Finset ℕ) (z : ℕ → X) (hz : ∀ n, z n ∈ F n ∧ z n ≠ 0)
    (a : ℕ → Fin m → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ φ : X →L[ℂ] ℂ, ‖φ‖ ≤ 1 →
      (∑ n ∈ s, ∑ i, ‖φ (a n i • z n)‖ ^ 2) ≤ B) :
    (∑ i, ‖T (∑ n ∈ s, a n i • z n)‖ ^ 2) ≤ (d : ℝ) ^ 2 * B := by
  let f := fun n i => a n i • z n
  have hf (n i) : f n i ∈ diagonal z :=
    (diagonal z).smul_mem _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n)))
  let y : ↥s.powerset × Fin m → diagonal z := fun p =>
    ⟨∑ n ∈ s, sign p.1 n • f n p.2,
      (diagonal z).sum_mem fun n _ => (diagonal z).smul_mem _ (hf n _)⟩
  have hpi : piTwo (T.domRestrict (diagonal z)) ≤ d :=
    (le_iSup₂_of_le z hz le_rfl).trans hd
  have hc : 0 < (s.powerset.card : ℝ) := by
    rw [Finset.card_powerset]
    positivity
  have hy (ψ : diagonal z →L[ℂ] ℂ) (hψ : ‖ψ‖ ≤ 1) :
      (∑ p, ‖ψ (y p)‖ ^ 2) ≤ (s.powerset.card : ℝ) * B := by
    obtain ⟨φ, he, hn⟩ := exists_extension_norm_eq (diagonal z) ψ
    simp only [← he, y]
    rw [energy s f φ]
    exact mul_le_mul_of_nonneg_left (ha φ (hn.le.trans hψ)) hc.le
  have H := pi_estimate _ d hpi y _ (mul_nonneg hc.le hB) hy
  have he (t : ↥s.powerset) (i : Fin m) :
      ‖T.domRestrict (diagonal z) (y (t, i))‖ = ‖T (∑ n ∈ s, f n i)‖ := by
    change ‖T (∑ n ∈ s, sign t n • f n i)‖ = _
    simp only [map_sum, map_smul]
    exact sign_norm hG s t (fun n => T (f n i))
      (fun n => hT n _ ((F n).smul_mem _ (hz n).1))
  rw [Fintype.sum_prod_type] at H
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at H
  rw [mul_left_comm ((d : ℝ) ^ 2)] at H
  exact le_of_mul_le_mul_left H hc

private theorem estimate (hF : IsOneUnconditionalFDD F) (hG : IsOneUnconditionalFDD G)
    (hr : ∀ n, Module.finrank ℂ (F n) = 2) (T : X →L[ℂ] Y)
    (hT : IsBlockDiagonal F G T) (d : ℝ≥0) (hd : diagonalBound F T ≤ d)
    (x : Fin m → X) :
    familyL2 (fun i => T (x i)) ≤ ((2 * d : ℝ≥0) : ℝ) * weakL2 x := by
  obtain ⟨f, hf, hs, hb⟩ := block_energy hF x
  let (n : ℕ) : FiniteDimensional ℂ (F n) := hF.1 n
  choose z w a b hz hw he hp using fun n => splitBlock (F n) (hr n) (f n) (hf n)
  have hn : 0 ≤ weakL2 x :=
    (Real.sqrt_nonneg _).trans (dual_le x 0 (by simp))
  unfold familyL2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have ht : Tendsto (fun s : Finset ℕ => ∑ i, ‖T (∑ n ∈ s, f n i)‖ ^ 2)
      atTop (𝓝 (∑ i, ‖T (x i)‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hi : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, f n i) atTop (𝓝 (x i)) := hs i
    exact (T.continuous.continuousAt.tendsto.comp hi).norm.pow 2
  apply le_of_tendsto ht
  refine Eventually.of_forall fun s => ?_
  have h₁ := diagonal_estimate hG T hT d hd s z hz a _ (sq_nonneg (weakL2 x))
    (fun φ hφ => (Finset.sum_le_sum fun n _ => (hp n φ).1).trans (hb s φ hφ))
  have h₂ := diagonal_estimate hG T hT d hd s w hw b _ (sq_nonneg (weakL2 x))
    (fun φ hφ => (Finset.sum_le_sum fun n _ => (hp n φ).2).trans (hb s φ hφ))
  have hadd (u v : Y) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  simp only [he, Finset.sum_add_distrib, map_add]
  refine (Finset.sum_le_sum fun i _ => hadd _ _).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith

end TwoSumming

open TwoSumming

theorem OMA.solution : type_of% @OMA.S_mo_518394_two_summing.main := by
  refine ⟨2, ?_⟩
  intro X Y _ _ _ _ _ _ F G T hF hG hr hT D hD
  let d := D.toNNReal
  have hd : (d : ℝ≥0∞) = D := ENNReal.coe_toNNReal hD.ne
  have h : piTwo T ≤ ((2 * d : ℝ≥0) : ℝ≥0∞) :=
    iInf₂_le (2 * d) (fun _ x => estimate hF hG hr T hT d hd.ge x)
  refine ⟨h.trans_lt ENNReal.coe_lt_top, ?_⟩
  rwa [ENNReal.coe_mul, hd] at h
