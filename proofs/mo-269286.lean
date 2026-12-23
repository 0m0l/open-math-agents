import OMAStatements.S_mo_269286
import Mathlib

-- Problem: mo-269286
-- Upstream: https://mathoverflow.net/questions/269286
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_269286
open OMA.S_mo_269286 Filter TopologicalSpace
open scoped Topology CStarAlgebra

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

abbrev Pairs (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  {z : A × A // test z.1 ∧ test z.2 ∧ z.1 * z.2 = 0}

omit [StarOrderedRing A] in
lemma small {a : A} (h : test a) : ‖a‖ ≤ 1 := by
  rcases h.2 with rfl | e <;> simp_all

lemma normalize (a : A) (ha : 0 ≤ a) :
    ∃ x : A, test x ∧ x = (↑(‖a‖⁻¹) : ℂ) • a ∧ (‖a‖ : ℂ) • x = a := by
  by_cases h : a = 0
  · subst a
    exact ⟨0, by simp [test]⟩
  refine ⟨_, ⟨?_, Or.inr ?_⟩, rfl, ?_⟩
  · rw [Complex.coe_smul]
    exact smul_nonneg (by positivity) ha
  · rw [Complex.ofReal_inv]
    exact norm_smul_inv_norm (𝕜 := ℂ) h
  · rw [Complex.ofReal_inv, smul_inv_smul₀]
    exact_mod_cast norm_ne_zero_iff.mpr h

variable {I : Type} [Preorder I]

lemma extendTests (p : I → Pieces A n)
    (h : ∀ z : Pairs A, Tendsto (fun i => rebuild (p i) z.val.1) atTop (𝓝 z.val.1) ∧
      ∀ j, Tendsto (fun i => ‖(p i j).down z.val.1 * (p i j).down z.val.2‖) atTop (𝓝 0)) :
    system p := by
  constructor
  · intro a
    have mem : a ∈ Submodule.span ℂ {x : A | 0 ≤ x} := by
      rw [CStarAlgebra.span_nonneg]
      trivial
    induction mem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, _, e⟩ := normalize x hx
      have t := (h ⟨(y, 0), hy, by simp [test]⟩).1
      rw [← e]
      simp only [map_smul]
      exact tendsto_const_nhds.smul t
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact tendsto_const_nhds.smul hx
  · intro a b ha hb hab j
    obtain ⟨x, hx, ex, ea⟩ := normalize a ha
    obtain ⟨y, hy, ey, eb⟩ := normalize b hb
    have xy : x * y = 0 := by rw [ex, ey, smul_mul_assoc, mul_smul_comm, hab, smul_zero, smul_zero]
    have t : Tendsto (fun i => ‖(p i j).down x * (p i j).down y‖) atTop (𝓝 0) :=
      (h ⟨(x,y), hx, hy, xy⟩).2 j
    rw [← ea, ← eb]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, norm_smul]
    simpa using (t.const_mul ‖(‖a‖ : ℂ)‖).const_mul ‖(‖b‖ : ℂ)‖

lemma extendDense {X Y D : Type} [MetricSpace X] [MetricSpace Y] {d : D → X}
    (hd : DenseRange d) (F : I → X → Y) (f : X → Y) (hf : Continuous f)
    (C : ℝ) (hc : 0 < C)
    (bound : ∀ i x y, dist (F i x) (F i y) ≤ C * dist x y)
    (lim : ∀ k, Tendsto (fun i => F i (d k)) atTop (𝓝 (f (d k)))) (x : X) :
    Tendsto (fun i => F i x) atTop (𝓝 (f x)) := by
  have eqc : Equicontinuous F := by
    intro y
    apply Metric.equicontinuousAt_iff.mpr
    intro ε he
    refine ⟨ε / C, by positivity, fun z hz i => (bound i y z).trans_lt ?_⟩
    rw [dist_comm, mul_comm]
    exact (lt_div_iff₀ hc).mp hz
  exact hd.induction_on x (eqc.isClosed_setOfPred_tendsto hf) lim

lemma prodBound (q : Colour A) (x y : Pairs A) :
    dist ‖q.down x.val.1 * q.down x.val.2‖ ‖q.down y.val.1 * q.down y.val.2‖ ≤
      2 * dist x y := by
  have h₁ : ‖q.down x.val.1 - q.down y.val.1‖ ≤ dist x y := by
    rw [← map_sub]
    apply (q.down_bound _).trans
    rw [← dist_eq_norm]
    exact le_max_left _ (dist x.val.2 y.val.2)
  have h₂ : ‖q.down x.val.2 - q.down y.val.2‖ ≤ dist x y := by
    rw [← map_sub]
    apply (q.down_bound _).trans
    rw [← dist_eq_norm]
    exact le_max_right (dist x.val.1 y.val.1) _
  apply (dist_norm_norm_le _ _).trans
  rw [two_mul, show q.down x.val.1 * q.down x.val.2 -
    q.down y.val.1 * q.down y.val.2 = (q.down x.val.1 - q.down y.val.1) * q.down x.val.2 +
    q.down y.val.1 * (q.down x.val.2 - q.down y.val.2) by rw [sub_mul, mul_sub]; abel]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((q.down_bound _).trans (small x.property.2.1)) |>.trans h₁))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((q.down_bound _).trans (small y.property.1)) |>.trans h₂))

lemma rebuildBound (q : Pieces A n) (x y : Pairs A) :
    dist (rebuild q x.val.1) (rebuild q y.val.1) ≤ (↑n + 1 : ℝ) * dist x y := by
  rw [dist_eq_norm, ← map_sub, rebuild, LinearMap.sum_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin (n+1), dist x y := by
      apply Finset.sum_le_sum
      intro j _
      apply ((q j).up_bound ((q j).down (x.val.1 - y.val.1))).trans
      apply ((q j).down_bound _).trans
      rw [← dist_eq_norm]
      exact le_max_left _ (dist x.val.2 y.val.2)
    _ = _ := by simp

lemma buildSystem (h : exactTests A n) {D : Type} {d : D → Pairs A} (hd : DenseRange d)
    (s : I → Finset A) (m : I → ℕ) (hm : Tendsto m atTop atTop)
    (hs : ∀ k, ∀ᶠ i in atTop, (d k).val.1 ∈ s i ∧ (d k).val.2 ∈ s i) :
    ∃ p : I → Pieces A n, system p := by
  let δ : I → ℝ := fun i => 1 / ((m i : ℝ) + 1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  choose p hp hq using fun i => h (s i) (δ i) (by unfold δ; positivity)
  refine ⟨p, extendTests p fun z => ⟨?_, fun j => ?_⟩⟩
  · refine extendDense hd (fun i x => rebuild (p i) x.val.1) (fun x => x.val.1)
      continuous_subtype_val.fst (↑n + 1) (by positivity) (fun i => rebuildBound (p i)) ?_ z
    intro k
    apply tendsto_sub_nhds_zero_iff.mp
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hs k] with i hi
    exact (hp i _ hi.1 (d k).property.1).le
  · refine extendDense hd (fun i x => ‖(p i j).down x.val.1 * (p i j).down x.val.2‖)
      (fun _ => 0) continuous_const 2 (by norm_num) (fun i => prodBound (p i j)) ?_ z
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hs k] with i hi
    exact (hq i _ hi.1 _ hi.2 (d k).property.1 (d k).property.2.1 (d k).property.2.2 j).le

lemma necessary (p : ℕ → Pieces A n) (hp : system p) : SeparableSpace A := by
  let f (i : ℕ) (x : ∀ j, (p i j).F) : A := ∑ j, (p i j).up (x j)
  have hc (i : ℕ) : Continuous (f i) := by
    unfold f
    apply continuous_finsetSum
    intro j _
    exact (p i j).up.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply j)
  apply isSeparable_univ_iff.mp
  apply (TopologicalSpace.IsSeparable.iUnion (fun i => isSeparable_range (hc i))).closure.mono
  intro a _
  apply isClosed_closure.mem_of_tendsto (hp.1 a)
  filter_upwards with i
  apply subset_closure
  apply Set.mem_iUnion.mpr
  refine ⟨i, fun j => (p i j).down a, ?_⟩
  rw [rebuild, LinearMap.sum_apply]
  rfl

end OMA.Aux_mo_269286

open OMA.Aux_mo_269286 OMA.S_mo_269286 Filter TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_269286.main := by
  classical
  intro A _ _ _ n h
  refine ⟨?_, ?_, fun ⟨p,hp⟩ => necessary p hp⟩
  · apply buildSystem h (d := id) denseRange_id Prod.fst Prod.snd
    · rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    · intro k
      filter_upwards [eventually_ge_atTop (({k.val.1, k.val.2} : Finset A), 0)] with i hi
      exact ⟨hi.1 (by simp), hi.1 (by simp)⟩
  · intro hs
    let : Nonempty (Pairs A) := ⟨⟨(0,0), by simp [test]⟩⟩
    let d := denseSeq (Pairs A)
    let s (i : ℕ) := (Finset.range i).biUnion fun k => {(d k).val.1, (d k).val.2}
    apply buildSystem h (denseRange_denseSeq (Pairs A)) s id tendsto_id
    intro k
    filter_upwards [eventually_gt_atTop k] with i hi
    exact ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hi, by simp [d]⟩,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hi, by simp [d]⟩⟩
