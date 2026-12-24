import OMAReductions.R_arxiv_2611_05154_R1

/-!
# Finite tests for the endpoint maximal estimate

The open endpoint in the survey arXiv:2611.05154, Section 10, has
p > 2n/(n−1) and α = −(n−1)/p. Work at times in (0,1] as in the
parent reduction by @pmaster.

H1 tests a measurable choice of finitely many dyadic times. H2 tests
only the difference between the selected mean and the mean at the upper
end of its dyadic interval. In the multiplier this subtracts the constant
term of the two normalized Bessel series. In both tests the number and
location of the times, and the measurable partition choosing among them,
are arbitrary. Neither test takes a pointwise supremum.

These two estimates are jointly equivalent to the endpoint assertion.
The constants are explicit for integrals of pth powers. From constants
A and B we get 2^p (A+B). In reverse a constant C gives C and 2^p (C+C).

The finite selection principle works even without regularity in time.
Take the open strict subgraphs of the continuous functions of x in the
product of space with the extended nonnegative reals. Their union has
a countable subcover. Measurably select a maximizer on finite subfamilies
and apply directed monotone convergence. We use the parent's continuity
lemma without assuming an integrability estimate on the multiplier.

The two uniform analytic bounds are left open.
-/

namespace OMA.R_arxiv_2611_05154_R1_H4_R1

open OMA.S_arxiv_2611_05154 OMA.R_arxiv_2611_05154_R1
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal FourierTransform

/-- A finite choice of dyadic radii. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 2 ≤ n → criticalExponent n < p →
    ∃ C : ℝ≥0, ∀ (f : SchwartzMap (Space n) ℂ) (j : Space n → ℕ),
      Measurable j → (range j).Finite →
      (∫⁻ x, (ENNReal.ofReal ‖sphericalMean (-((n : ℝ) - 1) / p)
        ((1/2 : ℝ) ^ j x) f x‖) ^ p) ≤ (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

/-- A finite choice of differences within a dyadic interval. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 2 ≤ n → criticalExponent n < p →
    ∃ C : ℝ≥0, ∀ (f : SchwartzMap (Space n) ℂ) (j : Space n → ℕ) (t : Space n → ℝ),
      Measurable j → (range j).Finite → Measurable t → (range t).Finite →
      (∀ x, (1/2 : ℝ) ^ (j x + 1) < t x ∧ t x ≤ (1/2 : ℝ) ^ j x) →
      (∫⁻ x, (ENNReal.ofReal ‖sphericalMean (-((n : ℝ) - 1) / p) (t x) f x -
        sphericalMean (-((n : ℝ) - 1) / p) ((1/2 : ℝ) ^ j x) f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

theorem subfamily {X I : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (F : I → X → ℝ≥0∞) (hc : ∀ i, Continuous (F i)) :
    ∃ T : Set I, T.Countable ∧ ∀ x, (⨆ i, F i x) = ⨆ i : T, F i.val x := by
  let U := fun i => {z : X × ℝ≥0∞ | z.2 < F i z.1}
  have hU : ∀ i, IsOpen (U i) :=
    fun i => isOpen_lt continuous_snd ((hc i).comp continuous_fst)
  obtain ⟨T,hT,h⟩ := isOpen_iUnion_countable U hU
  refine ⟨T,hT,fun x => le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => le_iSup (fun j => F j x) i.val)⟩
  let b := ⨆ j : T, F j.val x
  by_contra! hlt
  have mem : (x,b) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i,hlt⟩
  rw [← h] at mem
  obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp mem
  exact (not_lt_of_ge (le_iSup (fun j : T => F j.val x) ⟨j,hj⟩)) hm

theorem choose_max {X I : Type} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I]
    (F : I → X → ℝ≥0∞) (hm : ∀ i, Measurable (F i)) (s : Finset I) (hs : s.Nonempty) :
    ∃ σ : X → I, Measurable σ ∧ (∀ x, σ x ∈ s) ∧
      ∀ x, ∀ i ∈ s, F i x ≤ F (σ x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨σ,mσ,rσ,bσ⟩ := ih h
      let U := {x | F (σ x) x ≤ F i x}
      have aux : Measurable (fun p : X × I => F p.2 p.1) :=
        measurable_from_prod_countable_left hm
      have mu : MeasurableSet U := measurableSet_le
        (aux.comp (measurable_id.prodMk mσ)) (hm i)
      refine ⟨U.piecewise (fun _ => i) σ, Measurable.piecewise mu measurable_const mσ, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ U <;> simp [Set.piecewise, hx, rσ x]
      · intro x j hj
        rcases Finset.mem_insert.mp hj with rfl|hj'
        · by_cases hx : x ∈ U
          · rw [piecewise_eq_of_mem _ _ _ hx]
          · rw [piecewise_eq_of_notMem _ _ _ hx]
            exact le_of_not_ge hx
        · by_cases hx : x ∈ U
          · rw [piecewise_eq_of_mem _ _ _ hx]
            exact (bσ x j hj').trans hx
          · rw [piecewise_eq_of_notMem _ _ _ hx]
            exact bσ x j hj'
    · have e := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      exact ⟨fun _ => i, measurable_const, by simp, by simp⟩

theorem finite_testing {X I : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure X) (F : I → X → ℝ≥0∞)
    (hc : ∀ i, Continuous (F i)) (B : ℝ≥0∞)
    (test : ∀ σ : X → I, Measurable σ → (range σ).Finite → (∫⁻ x, F (σ x) x ∂μ) ≤ B) :
    (∫⁻ x, ⨆ i, F i x ∂μ) ≤ B := by
  classical
  obtain ⟨T,hT,e⟩ := subfamily F hc
  have := hT.to_subtype
  let G := fun (s : Finset T) x => ⨆ i : s, F i.val.val x
  have mg : ∀ s, Measurable (G s) :=
    fun s => Measurable.iSup fun i => (hc i.val.val).measurable
  have mono : Monotone G := by
    intro s t h x
    exact iSup_le fun i => le_iSup (fun j : t => F j.val.val x) ⟨i.val,h i.property⟩
  have bound : ∀ x, (⨆ i, F i x) ≤ ⨆ s, G s x := by
    intro x
    rw [e]
    refine iSup_le fun i => le_iSup_of_le {i} ?_
    exact le_iSup (fun j : ({i} : Finset T) => F j.val.val x) ⟨i,by simp⟩
  refine (lintegral_mono (μ := μ) (f := fun x => ⨆ i, F i x)
    (g := fun x => ⨆ s, G s x) bound).trans ?_
  rw [lintegral_iSup_directed_of_measurable mg mono.directed_le]
  refine iSup_le fun s => ?_
  by_cases h : s.Nonempty
  · obtain ⟨σ,hσ,hmem,hmax⟩ :=
      choose_max (fun i : T => F i.val) (fun i => (hc i.val).measurable) s h
    have hr : (range σ).Finite := s.finite_toSet.subset (range_subset_iff.mpr hmem)
    have ht := test (fun x => (σ x).val) (measurable_subtype_coe.comp hσ)
      (by rw [show (fun x => (σ x).val) = Subtype.val ∘ σ from rfl,range_comp]
          exact hr.image _)
    exact (lintegral_mono (fun x => iSup_le fun i : s => hmax x i.val i.property)).trans ht
  · have e' := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    simp [G]

theorem power_control (p : ℝ) (hp : 0 < p) (a b c : ℂ) (h : ‖a‖ ≤ ‖b‖ + ‖c‖) :
    (ENNReal.ofReal ‖a‖) ^ p ≤ (↑((2:ℝ≥0)^p) : ℝ≥0∞) *
      ((ENNReal.ofReal ‖b‖) ^ p + (ENNReal.ofReal ‖c‖) ^ p) := by
  have hu : ENNReal.ofReal ‖a‖ ≤ 2 * max (ENNReal.ofReal ‖b‖) (ENNReal.ofReal ‖c‖) := by
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow hu hp.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.coe_rpow_of_nonneg _ hp.le, ENNReal.coe_ofNat]
  gcongr
  rcases le_total (ENNReal.ofReal ‖b‖) (ENNReal.ofReal ‖c‖) with e|e
  · rw [max_eq_right e]; exact le_add_self
  · rw [max_eq_left e]; exact le_self_add

theorem pos_exp {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : criticalExponent n < p) : 0 < p := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact lt_trans (div_pos (by positivity) (by linarith) : 0 < 2*(n:ℝ)/(n-1)) hp

theorem dyadic (t : {u : ℝ // 0 < u ∧ u ≤ 1}) :
    ∃ j : ℕ, (1/2:ℝ) ^ (j+1) < t.val ∧ t.val ≤ (1/2:ℝ) ^ j := by
  classical
  have h := exists_pow_lt_of_lt_one t.property.1 (by norm_num : (1/2:ℝ) < 1)
  have a := Nat.find_spec h
  generalize he : Nat.find h = k at a
  cases k with
  | zero => rw [pow_zero] at a; exact (not_lt_of_ge t.property.2 a).elim
  | succ k => exact ⟨k,a,le_of_not_gt (Nat.find_min h (by omega : k < Nat.find h))⟩

theorem necessary (S : OMA.R_arxiv_2611_05154_R1.H4) : H1 ∧ H2 := by
  constructor
  · intro n p hn hp
    have hpos := pos_exp hn hp
    obtain ⟨C,hC⟩ := S n p hn hp
    refine ⟨C,fun f j _ _ => le_trans (lintegral_mono fun x => ?_) (hC f)⟩
    refine ENNReal.rpow_le_rpow ?_ hpos.le
    exact le_iSup (fun t : {t : ℝ // 0 < t ∧ t ≤ 1} =>
      ENNReal.ofReal ‖sphericalMean (-((n : ℝ) - 1) / p) t.val f x‖)
      ⟨(1/2:ℝ)^j x,by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  · intro n p hn hp
    have pos := pos_exp hn hp
    obtain ⟨C,hC⟩ := S n p hn hp
    let K := (2:ℝ≥0)^p
    refine ⟨K*(C+C),fun f j t _ _ _ _ h => ?_⟩
    let α := -((n:ℝ)-1)/p
    let M := fun x => (⨆ r : {u : ℝ // 0 < u ∧ u ≤ 1},
      ENNReal.ofReal ‖sphericalMean α r.val f x‖)^p
    have mM : Measurable M := measurable_localMax α 1 p f
    have sub (x : Space n) (r : ℝ) (hr : 0 < r ∧ r ≤ 1) :
        (ENNReal.ofReal ‖sphericalMean α r f x‖)^p ≤ M x :=
      ENNReal.rpow_le_rpow (le_iSup (fun s : {u : ℝ // 0 < u ∧ u ≤ 1} =>
        ENNReal.ofReal ‖sphericalMean α s.val f x‖) ⟨r,hr⟩) pos.le
    let I := ∫⁻ x, (ENNReal.ofReal ‖f x‖)^p
    have bound : (∫⁻ x, M x) ≤ C * I := hC f
    calc
      _ ≤ ∫⁻ x, (K:ℝ≥0∞) * (M x + M x) := by
        apply lintegral_mono
        intro x
        have h1 : (1/2:ℝ) ^ j x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 < t x := lt_trans (by positivity) (h x).1
        exact (power_control p pos _ _ _ (norm_sub_le (sphericalMean α (t x) f x)
          (sphericalMean α ((1/2:ℝ) ^ j x) f x))).trans
            (mul_le_mul_right (add_le_add (sub x _ ⟨h2,(h x).2.trans h1⟩)
              (sub x _ ⟨by positivity,h1⟩)) _)
      _ = (K:ℝ≥0∞) * ((∫⁻ x, M x) + ∫⁻ x, M x) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left mM]
      _ ≤ (K:ℝ≥0∞) * (C * I + C * I) := by gcongr
      _ = (↑(K*(C+C)) : ℝ≥0∞) * I := by
        rw [ENNReal.coe_mul, ENNReal.coe_add, ← add_mul, mul_assoc]

theorem postprocess {X I J : Type} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace J]
    (σ : X → I) (hm : Measurable σ) (hr : (range σ).Finite) (g : I → J) :
    Measurable (g ∘ σ) ∧ (range (g ∘ σ)).Finite := by
  refine ⟨?_, by rw [range_comp]; exact hr.image g⟩
  intro U _
  have e : (g ∘ σ) ⁻¹' U = σ ⁻¹' (range σ ∩ (g ⁻¹' U)) := by
    ext x
    simp only [mem_preimage,mem_inter_iff, mem_range_self, true_and, Function.comp_apply]
  rw [e]
  exact hm (hr.inter_of_left _).measurableSet

theorem switch_meas {X : Type} [MeasurableSpace X] (F : ℕ → X → ℝ≥0∞)
    (hF : ∀ k, Measurable (F k)) (j : X → ℕ) (hj : Measurable j) :
    Measurable (fun x => F (j x) x) := by
  have h : Measurable (fun p : X × ℕ => F p.2 p.1) :=
    measurable_from_prod_countable_left hF
  exact h.comp (measurable_id.prodMk hj)

theorem main : H1 → H2 → OMA.R_arxiv_2611_05154_R1.H4 := by
  intro lac osc n p hn hp
  have pos := pos_exp hn hp
  obtain ⟨A,hA⟩ := lac n p hn hp
  obtain ⟨B,hB⟩ := osc n p hn hp
  let K := (2:ℝ≥0)^p
  refine ⟨K*(A+B), fun f => ?_⟩
  let α := -((n : ℝ)-1)/p
  let F := fun (t : {u : ℝ // 0 < u ∧ u ≤ 1}) (x : Space n) =>
    ENNReal.ofReal ‖sphericalMean α t.val f x‖
  let I := ∫⁻ x, (ENNReal.ofReal ‖f x‖)^p
  change (∫⁻ x, (⨆ t, F t x)^p) ≤ (↑(K*(A+B)) : ℝ≥0∞) * I
  have e : ∀ x, (⨆ t, F t x)^p = ⨆ t, (F t x)^p :=
    fun x => (ENNReal.orderIsoRpow p pos).map_iSup (fun t => F t x)
  simp_rw [e]
  refine finite_testing volume (fun t x => (F t x)^p) (fun t =>
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
      (continuous_sphericalMean α t.val f).norm)) _ ?_
  intro σ mσ rσ
  choose J hJ using dyadic
  obtain ⟨mj,rj⟩ := postprocess σ mσ rσ J
  obtain ⟨mt,rt⟩ := postprocess σ mσ rσ Subtype.val
  let j := J ∘ σ
  let t := Subtype.val ∘ σ
  let U := fun x => sphericalMean α ((1/2:ℝ)^j x) f x
  let V := fun x => sphericalMean α (t x) f x - U x
  let u := fun x => (ENNReal.ofReal ‖U x‖)^p
  let v := fun x => (ENNReal.ofReal ‖V x‖)^p
  have hu : (∫⁻ x, u x) ≤ A * I := hA f j mj rj
  have hv : (∫⁻ x, v x) ≤ B * I := hB f j t mj rj mt rt (fun x => hJ (σ x))
  have mu : Measurable u := switch_meas
    (fun k x => (ENNReal.ofReal ‖sphericalMean α ((1/2:ℝ)^k) f x‖)^p)
    (fun k => (continuous_sphericalMean α ((1/2:ℝ)^k) f).measurable.norm.ennreal_ofReal.pow_const p) j mj
  calc
    (∫⁻ x, (F (σ x) x)^p) ≤ ∫⁻ x, (K:ℝ≥0∞) * (u x + v x) := by
      apply lintegral_mono
      intro x
      refine power_control p pos (sphericalMean α (t x) f x) (U x) (V x) ?_
      have h := norm_add_le (U x) (sphericalMean α (t x) f x - U x)
      rwa [add_sub_cancel] at h
    _ = (K:ℝ≥0∞) * ((∫⁻ x, u x) + ∫⁻ x, v x) := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left mu]
    _ ≤ (K:ℝ≥0∞) * (A * I + B * I) := by gcongr
    _ = (↑(K*(A+B)) : ℝ≥0∞) * I := by
      rw [ENNReal.coe_mul, ENNReal.coe_add, ← add_mul, mul_assoc]

end OMA.R_arxiv_2611_05154_R1_H4_R1
