import OMAStatements.S_mo_378822
import Mathlib
-- Credit: @pankajarm
-- Loeb measure, nonstandard hull completeness, Ross lifting (cf. D. Ross, Lifting theorems in nonstandard measure theory, 1990), standard hulls.
open Filter MeasureTheory ArchimedeanClass Topology

namespace OMA.S_mo_378822

instance xNG (V : InternalNormedSpace) (n : ℕ) : NormedAddCommGroup (V.carrier n) := V.normedGroup n
instance xNS (V : InternalNormedSpace) (n : ℕ) : NormedSpace ℝ (V.carrier n) := V.normedSpace n

theorem x_ulim_exists {E : Type*} [PseudoMetricSpace E] [ProperSpace E] (a : ℕ → E) (c : E)
    (C : ℝ) (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), dist (a n) c ≤ C) :
    ∃ x, Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall c C).ultrafilter_le_nhds
    (Ultrafilter.map a (hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact h)
  exact ⟨x, by rw [Ultrafilter.coe_map] at hx; exact hx⟩

theorem x_finite_iff (a : ℕ → ℝ) : 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq a) ↔
    ∃ C : ℝ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), |a n| ≤ C := by
  constructor
  · intro h
    refine ⟨|stdPart (Hyperreal.ofSeq a)| + 1, ?_⟩
    have h1 := lt_of_stdPart_lt Hyperreal.coeRingHom h
      (lt_add_one (stdPart (Hyperreal.ofSeq a)))
    have h2 := lt_of_lt_stdPart Hyperreal.coeRingHom h
      (sub_one_lt (stdPart (Hyperreal.ofSeq a)))
    have e1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n < stdPart (Hyperreal.ofSeq a) + 1 :=
      Hyperreal.ofSeq_lt_ofSeq.mp h1
    have e2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), stdPart (Hyperreal.ofSeq a) - 1 < a n :=
      Hyperreal.ofSeq_lt_ofSeq.mp h2
    filter_upwards [e1, e2] with n h1 h2
    rw [abs_le]
    constructor
    · have := neg_abs_le (stdPart (Hyperreal.ofSeq a)); linarith
    · have := le_abs_self (stdPart (Hyperreal.ofSeq a)); linarith
  · rintro ⟨C, hC⟩
    refine mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom (r := -C) (s := C) ?_ ?_
    · exact Hyperreal.ofSeq_le_ofSeq.mpr (hC.mono fun n hn => (abs_le.mp hn).1)
    · exact Hyperreal.ofSeq_le_ofSeq.mpr (hC.mono fun n hn => (abs_le.mp hn).2)

theorem x_stdPart_of_tendsto (a : ℕ → ℝ) (r : ℝ)
    (h : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 r)) : stdPart (Hyperreal.ofSeq a) = r :=
  Hyperreal.stdPart_of_tendsto (Hyperreal.tendsto_ofSeq.mpr h)

theorem x_finite_of_tendsto (a : ℕ → ℝ) (r : ℝ)
    (h : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 r)) :
    0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq a) :=
  Hyperreal.archimedeanClassMk_nonneg_of_tendsto (Hyperreal.tendsto_ofSeq.mpr h)

theorem x_tendsto_stdPart (a : ℕ → ℝ) (h : 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq a)) :
    Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 (stdPart (Hyperreal.ofSeq a))) := by
  obtain ⟨C, hC⟩ := (x_finite_iff a).mp h
  obtain ⟨x, hx⟩ := x_ulim_exists a 0 C (hC.mono fun n hn => by
    rw [Real.dist_eq, sub_zero]; exact hn)
  rw [x_stdPart_of_tendsto a x hx]
  exact hx

theorem x_infinitesimal_iff (a : ℕ → ℝ) : 0 < ArchimedeanClass.mk (Hyperreal.ofSeq a) ↔
    Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
  constructor
  · intro h
    have := x_tendsto_stdPart a h.le
    rwa [stdPart_eq_zero.mpr h.ne'] at this
  · intro h
    exact Hyperreal.archimedeanClassMk_pos_of_tendsto (Hyperreal.tendsto_ofSeq.mpr h)

namespace InternalNormedSpace

theorem x_isFinite_iff (V : InternalNormedSpace) (f : ∀ n, V.carrier n) :
    V.IsFinite (UltraProd.mk f) ↔
      ∃ C : ℝ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖f n‖ ≤ C := by
  change 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq fun n => ‖f n‖) ↔ _
  rw [x_finite_iff]
  simp only [abs_norm]

theorem x_norm_mk (V : InternalNormedSpace) (f : ∀ n, V.carrier n)
    (hf : V.IsFinite (UltraProd.mk f)) :
    ‖V.hullMk ⟨UltraProd.mk f, hf⟩‖ = stdPart (Hyperreal.ofSeq fun n => ‖f n‖) := rfl

theorem x_dist_mk (V : InternalNormedSpace) (f g : ∀ n, V.carrier n)
    (hf : V.IsFinite (UltraProd.mk f)) (hg : V.IsFinite (UltraProd.mk g)) :
    dist (V.hullMk ⟨UltraProd.mk f, hf⟩) (V.hullMk ⟨UltraProd.mk g, hg⟩) =
      stdPart (Hyperreal.ofSeq fun n => ‖f n - g n‖) := by
  change stdPart (Hyperreal.ofSeq fun n => ‖f n + -g n‖) = _
  simp only [sub_eq_add_neg]

theorem x_tendsto_dist_mk (V : InternalNormedSpace) (f g : ∀ n, V.carrier n)
    (hf : V.IsFinite (UltraProd.mk f)) (hg : V.IsFinite (UltraProd.mk g)) :
    Tendsto (fun n => ‖f n - g n‖) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (dist (V.hullMk ⟨UltraProd.mk f, hf⟩) (V.hullMk ⟨UltraProd.mk g, hg⟩))) := by
  rw [x_dist_mk]
  apply x_tendsto_stdPart
  obtain ⟨C, hC⟩ := (V.x_isFinite_iff f).mp hf
  obtain ⟨D, hD⟩ := (V.x_isFinite_iff g).mp hg
  rw [x_finite_iff]
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with n h1 h2
  rw [abs_norm]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem x_hullMk_eq_iff (V : InternalNormedSpace) (f g : ∀ n, V.carrier n)
    (hf : V.IsFinite (UltraProd.mk f)) (hg : V.IsFinite (UltraProd.mk g)) :
    V.hullMk ⟨UltraProd.mk f, hf⟩ = V.hullMk ⟨UltraProd.mk g, hg⟩ ↔
      Tendsto (fun n => ‖f n - g n‖) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
  rw [← dist_eq_zero]
  constructor
  · intro h
    have := V.x_tendsto_dist_mk f g hf hg
    rwa [h] at this
  · intro h
    rw [← tendsto_nhds_unique (V.x_tendsto_dist_mk f g hf hg) h]

theorem x_isFinite_of_tendsto (V : InternalNormedSpace) (f : ∀ n, V.carrier n) (r : ℝ)
    (h : Tendsto (fun n => ‖f n‖) (hyperfilter ℕ : Filter ℕ) (𝓝 r)) :
    V.IsFinite (UltraProd.mk f) :=
  x_finite_of_tendsto _ r h

theorem x_part4 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ x : E, ‖InternalNormedSpace.standardToHull E x‖ = ‖x‖) ∧
      (Function.Surjective (InternalNormedSpace.standardToHull E) ↔ FiniteDimensional ℝ E) := by
  refine ⟨fun x => ?_, ⟨fun hs => ?_, fun hfd => ?_⟩⟩
  · change stdPart (Hyperreal.ofSeq fun _ => ‖x‖) = ‖x‖
    exact x_stdPart_of_tendsto _ _ tendsto_const_nhds
  · by_contra hfd
    obtain ⟨R, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hfd
    have hf : (ofStandard E).IsFinite (UltraProd.mk (F := (ofStandard E).carrier) f) :=
      ((ofStandard E).x_isFinite_iff _).mpr ⟨R, Eventually.of_forall hfR⟩
    obtain ⟨y, hy⟩ := hs ((ofStandard E).hullMk ⟨UltraProd.mk (F := (ofStandard E).carrier) f, hf⟩)
    have hy' := ((ofStandard E).x_hullMk_eq_iff (fun _ => y) f _ hf).mp hy
    have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖y - f n‖ < 1 / 2 :=
      hy'.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨m, hm⟩ := hev.exists
    have hev2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), n ≠ m ∧ ‖y - f n‖ < 1 / 2 :=
      (Filter.Eventually.filter_mono (hyperfilter_le_cofinite (α := ℕ))
        ((Set.finite_singleton m).eventually_cofinite_notMem)).and hev
    obtain ⟨n, hnm, hn⟩ := hev2.exists
    have h1 := hsep hnm
    have h2 : ‖f n - f m‖ ≤ ‖y - f n‖ + ‖y - f m‖ := by
      calc ‖f n - f m‖ = ‖(y - f m) - (y - f n)‖ := by congr 1; abel
        _ ≤ ‖y - f m‖ + ‖y - f n‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    change ‖y - f n‖ < 1 / 2 at hn
    change ‖y - f m‖ < 1 / 2 at hm
    linarith
  · intro a
    obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep a
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    have : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨C, hC⟩ := ((ofStandard E).x_isFinite_iff f).mp hx
    let g : ℕ → E := f
    obtain ⟨y, hy⟩ := x_ulim_exists (E := E) g 0 C (hC.mono fun n hn => by
      rw [dist_zero_right]; exact hn)
    refine ⟨y, ?_⟩
    refine ((ofStandard E).x_hullMk_eq_iff (fun _ => y) f _ hx).mpr ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hy)
    refine this.congr fun n => ?_
    rw [← norm_neg, neg_sub]
    rfl

end InternalNormedSpace

end OMA.S_mo_378822

namespace OMA.S_mo_378822
namespace InternalNormedSpace

theorem x_part2 (V : InternalNormedSpace) : CompleteSpace V.Hull := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun N => 1 / ((N:ℝ) + 1))
    (fun N => by positivity) ?_
  intro u hu
  have hrep : ∀ k, ∃ f : ∀ n, V.carrier n, ∃ hf : V.IsFinite (UltraProd.mk f),
      V.hullMk ⟨UltraProd.mk f, hf⟩ = u k := by
    intro k
    obtain ⟨⟨x, hx⟩, hxu⟩ := Quotient.exists_rep (u k)
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    exact ⟨f, hx, hxu⟩
  choose F hF hFu using hrep
  set B : ℕ → ℝ := fun N => 1 / ((N:ℝ) + 1) with hBdef
  have hpair : ∀ i j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖F i n - F j n‖ < B (min i j) := by
    intro i j
    have h1 := V.x_tendsto_dist_mk (F i) (F j) (hF i) (hF j)
    rw [hFu, hFu] at h1
    exact h1.eventually (gt_mem_nhds (hu (min i j) i j (min_le_left _ _) (min_le_right _ _)))
  let D : ℕ → Set ℕ := fun k => {n | ∀ i ≤ k, ∀ j ≤ k, ‖F i n - F j n‖ < B (min i j)}
  have hD : ∀ k, D k ∈ (hyperfilter ℕ : Filter ℕ) := fun k => by
    have : D k = ⋂ i ∈ Finset.range (k+1), ⋂ j ∈ Finset.range (k+1),
        {n | ‖F i n - F j n‖ < B (min i j)} := by
      ext n; simp [D]
    rw [this]
    exact (Filter.biInter_finset_mem _).mpr fun i _ =>
      (Filter.biInter_finset_mem _).mpr fun j _ => hpair i j
  have hD0 : ∀ n, n ∈ D 0 := by
    intro n i hi j hj
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp [B]
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n ∈ D k) n
  have hK : ∀ n, n ∈ D (K n) := fun n =>
    Nat.findGreatest_spec (P := fun k => n ∈ D k) (Nat.zero_le n) (hD0 n)
  let g : ∀ n, V.carrier n := fun n => F (K n) n
  have key : ∀ j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖g n - F j n‖ < B j := by
    intro j
    have hge : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ n :=
      (Filter.eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hD j, hge] with n hn hjn
    have hjK : j ≤ K n := Nat.le_findGreatest hjn hn
    have := hK n (K n) le_rfl j hjK
    rw [min_eq_right hjK] at this
    exact this
  have hg : V.IsFinite (UltraProd.mk g) := by
    obtain ⟨C, hC⟩ := (V.x_isFinite_iff (F 0)).mp (hF 0)
    refine (V.x_isFinite_iff g).mpr ⟨C + B 0, ?_⟩
    filter_upwards [hC, key 0] with n h1 h2
    calc ‖g n‖ = ‖(g n - F 0 n) + F 0 n‖ := by rw [sub_add_cancel]
      _ ≤ ‖g n - F 0 n‖ + ‖F 0 n‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  refine ⟨V.hullMk ⟨UltraProd.mk g, hg⟩, ?_⟩
  have hdist : ∀ j, dist (u j) (V.hullMk ⟨UltraProd.mk g, hg⟩) ≤ B j := by
    intro j
    rw [← hFu j, dist_comm]
    exact le_of_tendsto (V.x_tendsto_dist_mk g (F j) hg (hF j)) ((key j).mono fun n hn => hn.le)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun j => dist_nonneg) hdist ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end InternalNormedSpace
end OMA.S_mo_378822

namespace OMA.S_mo_378822

theorem x_diag (D : ℕ → Set ℕ) (hD : ∀ k, D k ∈ (hyperfilter ℕ : Filter ℕ)) :
    ∃ K : ℕ → ℕ, ∀ j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ K n ∧ n ∈ D (K n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun k => n ∈ D k) n, fun j => ?_⟩
  have hge : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ n :=
    (Filter.eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [hD j, hge] with n hn hjn
  exact ⟨Nat.le_findGreatest hjn hn, Nat.findGreatest_spec (P := fun k => n ∈ D k) hjn hn⟩

theorem x_diag2 (q : ℕ → ℕ → ℕ → Prop) (h : ∀ i j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), q i j n) :
    ∃ K : ℕ → ℕ, ∀ j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ K n ∧ q (K n) j n := by
  obtain ⟨K, hK⟩ := x_diag (fun m => {n | ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
    q i j n}) (fun m => by
      change ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), _
      rw [Filter.eventually_all_finset]
      intro i _
      rw [Filter.eventually_all_finset]
      intro j _
      exact h i j)
  refine ⟨K, fun j => (hK j).mono fun n ⟨hj, hn⟩ => ⟨hj, ?_⟩⟩
  exact hn (K n) (Finset.mem_range.mpr (Nat.lt_succ_self _)) j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

namespace InternalProbSpace

instance xMS (P : InternalProbSpace) (n : ℕ) : MeasurableSpace (P.carrier n) := P.measSpace n
instance xIP (P : InternalProbSpace) (n : ℕ) : IsProbabilityMeasure (P.measure n) := P.isProb n

instance xNE (P : InternalProbSpace) (n : ℕ) : Nonempty (P.carrier n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := (P.xIP n).measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

theorem x_mem_iset (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) (x : ∀ n, P.carrier n) :
    (UltraProd.mk x : P.Omega) ∈ P.internalSet A ↔
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n := Iff.rfl

theorem x_exists_mk (P : InternalProbSpace) (ω : P.Omega) :
    ∃ x : ∀ n, P.carrier n, (UltraProd.mk x : P.Omega) = ω := Quotient.exists_rep ω

theorem x_iset_inter (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => A n ∩ B n) = P.internalSet A ∩ P.internalSet B := by
  ext ω
  obtain ⟨x, rfl⟩ := P.x_exists_mk ω
  exact (Filter.eventually_and : (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n ∧ x n ∈ B n) ↔ _)

theorem x_iset_compl (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => (A n)ᶜ) = (P.internalSet A)ᶜ := by
  ext ω
  obtain ⟨x, rfl⟩ := P.x_exists_mk ω
  exact Ultrafilter.eventually_not (f := hyperfilter ℕ) (p := fun n => x n ∈ A n)

theorem x_iset_union (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => A n ∪ B n) = P.internalSet A ∪ P.internalSet B := by
  have h := P.x_iset_inter (fun n => (A n)ᶜ) (fun n => (B n)ᶜ)
  rw [P.x_iset_compl, P.x_iset_compl] at h
  have h2 : P.internalSet (fun n => A n ∪ B n) =
      (P.internalSet (fun n => (A n)ᶜ ∩ (B n)ᶜ))ᶜ := by
    rw [← P.x_iset_compl]
    congr 1
    funext n
    rw [Set.compl_inter, compl_compl, compl_compl]
  rw [h2, h, Set.compl_inter, compl_compl, compl_compl]

theorem x_iset_diff (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => A n \ B n) = P.internalSet A \ P.internalSet B := by
  rw [Set.sdiff_eq, ← P.x_iset_compl, ← P.x_iset_inter]
  rfl

theorem x_iset_symmDiff (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => symmDiff (A n) (B n)) = symmDiff (P.internalSet A) (P.internalSet B) := by
  rw [Set.symmDiff_def, ← P.x_iset_diff, ← P.x_iset_diff, ← P.x_iset_union]
  rfl

theorem x_iset_univ (P : InternalProbSpace) :
    P.internalSet (fun _ => Set.univ) = Set.univ := by
  ext ω
  obtain ⟨x, rfl⟩ := P.x_exists_mk ω
  exact iff_of_true (Eventually.of_forall fun _ => trivial) trivial

theorem x_iset_range (P : InternalProbSpace) (B : ℕ → ∀ n, Set (P.carrier n)) (k : ℕ) :
    P.internalSet (fun n => ⋃ i ∈ Finset.range k, B i n) = ⋃ i ∈ Finset.range k, P.internalSet (B i) := by
  induction k with
  | zero =>
    have e : (fun n => ⋃ i ∈ Finset.range 0, B i n) = fun _ => ∅ := by funext n; simp
    rw [e]
    ext ω
    obtain ⟨x, rfl⟩ := P.x_exists_mk ω
    refine iff_of_false (fun h => ?_) (fun h => by simp at h; exact h)
    obtain ⟨n, hn⟩ := (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ (∅ : Set _)).exists
    exact hn
  | succ k ih =>
    have e1 : (fun n => ⋃ i ∈ Finset.range (k + 1), B i n) =
        fun n => (⋃ i ∈ Finset.range k, B i n) ∪ B k n := by
      funext n
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
    rw [e1, P.x_iset_union, ih, Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]

theorem x_mono_ev (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n))
    (h : P.internalSet A ⊆ P.internalSet B) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), A n ⊆ B n := by
  classical
  by_contra hne
  have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ A n ⊆ B n :=
    (Ultrafilter.eventually_not (f := hyperfilter ℕ)).mpr hne
  let x : ∀ n, P.carrier n := fun n =>
    if hn : ¬ A n ⊆ B n then (Set.not_subset.mp hn).choose else Classical.arbitrary _
  have hxA : (UltraProd.mk x : P.Omega) ∈ P.internalSet A := by
    show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n
    filter_upwards [hev] with n hn
    simp only [x, dif_pos hn]
    exact (Set.not_subset.mp hn).choose_spec.1
  have hxB : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ B n := h hxA
  obtain ⟨n, hn, hB⟩ := (hev.and hxB).exists
  simp only [x, dif_pos hn] at hB
  exact (Set.not_subset.mp hn).choose_spec.2 hB

theorem x_sat (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (B : ℕ → ∀ n, Set (P.carrier n)) (h : P.internalSet A ⊆ ⋃ i, P.internalSet (B i)) :
    ∃ k, P.internalSet A ⊆ P.internalSet (fun n => ⋃ i ∈ Finset.range k, B i n) := by
  classical
  by_contra hcon
  push Not at hcon
  have hE : ∀ k, {n | ¬ A n ⊆ ⋃ i ∈ Finset.range k, B i n} ∈ (hyperfilter ℕ : Filter ℕ) := by
    intro k
    by_contra hk
    have hk' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), A n ⊆ ⋃ i ∈ Finset.range k, B i n := by
      have := (Ultrafilter.eventually_not (f := hyperfilter ℕ)
        (p := fun n => ¬ A n ⊆ ⋃ i ∈ Finset.range k, B i n)).mpr hk
      exact this.mono fun n hn => not_not.mp hn
    apply hcon k
    intro ω hω
    obtain ⟨x, rfl⟩ := P.x_exists_mk ω
    have hω' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n := hω
    show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ ⋃ i ∈ Finset.range k, B i n
    filter_upwards [hω', hk'] with n h1 h2
    exact h2 h1
  obtain ⟨K, hK⟩ := x_diag _ hE
  let x : ∀ n, P.carrier n := fun n =>
    if hn : ¬ A n ⊆ ⋃ i ∈ Finset.range (K n), B i n then (Set.not_subset.mp hn).choose
    else Classical.arbitrary _
  have hspec : ∀ n, n ∈ {n | ¬ A n ⊆ ⋃ i ∈ Finset.range (K n), B i n} →
      x n ∈ A n ∧ x n ∉ ⋃ i ∈ Finset.range (K n), B i n := by
    intro n hn
    have hn' : ¬ A n ⊆ ⋃ i ∈ Finset.range (K n), B i n := hn
    simp only [x, dif_pos hn']
    exact (Set.not_subset.mp hn').choose_spec
  have hxA : (UltraProd.mk x : P.Omega) ∈ P.internalSet A := by
    show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n
    filter_upwards [hK 0] with n hn
    exact (hspec n hn.2).1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hxA)
  have hi' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ B i n := hi
  obtain ⟨n, ⟨hle, hn⟩, hB⟩ := ((hK (i + 1)).and hi').exists
  apply (hspec n hn).2
  exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_succ_le hle)) hB

/-- standard part of the internal probability, as a real number -/
noncomputable def xp (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) : ℝ :=
  stdPart (P.internalProb A)

theorem x_tendsto_p (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) :
    Tendsto (fun n => (P.measure n (A n)).toReal) (hyperfilter ℕ : Filter ℕ) (𝓝 (P.xp A)) := by
  apply x_tendsto_stdPart
  rw [x_finite_iff]
  refine ⟨1, Eventually.of_forall fun n => ?_⟩
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem x_p_nonneg (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) : 0 ≤ P.xp A :=
  ge_of_tendsto (P.x_tendsto_p A) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)

theorem x_p_mono (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n))
    (h : P.internalSet A ⊆ P.internalSet B) : P.xp A ≤ P.xp B :=
  le_of_tendsto_of_tendsto (P.x_tendsto_p A) (P.x_tendsto_p B)
    ((P.x_mono_ev A B h).mono fun _ hn =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hn))

theorem x_pre_le (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (hA : ∀ n, MeasurableSet (A n)) :
    P.loebPreMeasure (P.internalSet A) ≤ ENNReal.ofReal (P.xp A) :=
  iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le rfl le_rfl))

theorem x_pre_eq (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (hA : ∀ n, MeasurableSet (A n)) :
    P.loebPreMeasure (P.internalSet A) = ENNReal.ofReal (P.xp A) := by
  refine le_antisymm (P.x_pre_le A hA) ?_
  refine le_iInf fun A' => le_iInf fun _ => le_iInf fun heq => ?_
  exact ENNReal.ofReal_le_ofReal (P.x_p_mono A A' heq.le)

theorem x_pre_top (P : InternalProbSpace) (S : Set P.Omega) (h : ¬ P.IsInternalMeasSet S) :
    P.loebPreMeasure S = ⊤ :=
  le_antisymm le_top (le_iInf fun A => le_iInf fun hA => le_iInf fun heq =>
    absurd ⟨A, hA, heq⟩ h)

theorem x_p_add (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n))
    (hA : ∀ n, MeasurableSet (A n)) :
    P.xp (fun n => B n ∩ A n) + P.xp (fun n => B n \ A n) = P.xp B := by
  have h := (P.x_tendsto_p (fun n => B n ∩ A n)).add (P.x_tendsto_p (fun n => B n \ A n))
  refine tendsto_nhds_unique (h.congr fun n => ?_) (P.x_tendsto_p B)
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_inter_add_sdiff _ (hA n)]

theorem x_carath (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (hA : ∀ n, MeasurableSet (A n)) :
    MeasurableSet[P.loebMeasSpace] (P.internalSet A) := by
  apply OuterMeasure.ofFunction_caratheodory
  intro t
  by_cases ht : P.IsInternalMeasSet t
  · obtain ⟨B, hB, rfl⟩ := ht
    rw [P.x_pre_eq B hB, ← P.x_iset_inter, ← P.x_iset_diff]
    calc P.loebPreMeasure (P.internalSet fun n => B n ∩ A n) +
          P.loebPreMeasure (P.internalSet fun n => B n \ A n)
        ≤ ENNReal.ofReal (P.xp (fun n => B n ∩ A n)) +
          ENNReal.ofReal (P.xp (fun n => B n \ A n)) :=
          add_le_add (P.x_pre_le _ fun n => (hB n).inter (hA n))
            (P.x_pre_le _ fun n => (hB n).diff (hA n))
      _ = ENNReal.ofReal (P.xp B) := by
          rw [← ENNReal.ofReal_add (P.x_p_nonneg _) (P.x_p_nonneg _), P.x_p_add A B hA]
  · rw [P.x_pre_top t ht]
    exact le_top

theorem x_outer_iset (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (hA : ∀ n, MeasurableSet (A n)) :
    P.loebOuterMeasure (P.internalSet A) = ENNReal.ofReal (P.xp A) := by
  refine le_antisymm ((OuterMeasure.ofFunction_le _).trans (P.x_pre_le A hA)) ?_
  change ENNReal.ofReal (P.xp A) ≤ OuterMeasure.ofFunction P.loebPreMeasure _ _
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t => le_iInf fun ht => ?_
  by_cases hall : ∀ i, P.IsInternalMeasSet (t i)
  · choose B hB hBt using hall
    have ht' : P.internalSet A ⊆ ⋃ i, P.internalSet (B i) := by
      intro ω hω
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hω)
      exact Set.mem_iUnion.mpr ⟨i, hBt i ▸ hi⟩
    obtain ⟨k, hk⟩ := P.x_sat A B ht'
    have h1 := P.x_p_mono _ _ hk
    have h2 : P.xp (fun n => ⋃ i ∈ Finset.range k, B i n) ≤ ∑ i ∈ Finset.range k, P.xp (B i) := by
      refine le_of_tendsto_of_tendsto (P.x_tendsto_p _)
        (tendsto_finsetSum _ fun i _ => P.x_tendsto_p (B i)) (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _)
        (measure_biUnion_finset_le _ _)
    calc ENNReal.ofReal (P.xp A) ≤ ENNReal.ofReal (∑ i ∈ Finset.range k, P.xp (B i)) :=
          ENNReal.ofReal_le_ofReal (h1.trans h2)
      _ = ∑ i ∈ Finset.range k, ENNReal.ofReal (P.xp (B i)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => P.x_p_nonneg _
      _ = ∑ i ∈ Finset.range k, P.loebPreMeasure (t i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hBt i, P.x_pre_eq _ (hB i)]
      _ ≤ ∑' i, P.loebPreMeasure (t i) := ENNReal.sum_le_tsum _
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    calc ENNReal.ofReal (P.xp A) ≤ ⊤ := le_top
      _ = P.loebPreMeasure (t i) := (P.x_pre_top _ hi).symm
      _ ≤ ∑' i, P.loebPreMeasure (t i) := ENNReal.le_tsum i

theorem x_loeb_iset (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (hA : ∀ n, MeasurableSet (A n)) :
    P.loebMeasure (P.internalSet A) = ENNReal.ofReal (P.xp A) := by
  rw [← P.x_outer_iset A hA]
  exact MeasureTheory.toMeasure_apply _ _ (P.x_carath A hA)

theorem x_loeb_apply (P : InternalProbSpace) (E : Set P.Omega) (hE : MeasurableSet E) :
    P.loebMeasure E = P.loebOuterMeasure E :=
  MeasureTheory.toMeasure_apply _ _ hE

instance x_isProb (P : InternalProbSpace) : IsProbabilityMeasure P.loebMeasure := by
  constructor
  rw [← P.x_iset_univ, P.x_loeb_iset _ fun n => MeasurableSet.univ]
  have : P.xp (fun _ => Set.univ) = 1 := by
    refine tendsto_nhds_unique (P.x_tendsto_p _) ?_
    simp only [measure_univ, ENNReal.toReal_one]
    exact tendsto_const_nhds
  rw [this, ENNReal.ofReal_one]

end InternalProbSpace
end OMA.S_mo_378822

namespace OMA.S_mo_378822
namespace InternalProbSpace

theorem x_iset_meas (P : InternalProbSpace) (S : Set P.Omega) (hS : P.IsInternalMeasSet S) :
    MeasurableSet S := by
  obtain ⟨A, hA, rfl⟩ := hS
  exact P.x_carath A hA

theorem x_approx_eps (P : InternalProbSpace) (E : Set P.Omega) (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ) : ∃ A : ∀ n, Set (P.carrier n), (∀ n, MeasurableSet (A n)) ∧
      P.loebMeasure (symmDiff E (P.internalSet A)) ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
  classical
  set ε := ENNReal.ofReal δ with hεdef
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr hδ
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμE := P.x_loeb_apply E hE
  have hfin : P.loebMeasure E ≠ ⊤ := measure_ne_top _ _
  have h : (⨅ (t : ℕ → Set P.Omega) (_ : E ⊆ Set.iUnion t), ∑' n, P.loebPreMeasure (t n)) <
      P.loebMeasure E + ε := by
    have h0 : (⨅ (t : ℕ → Set P.Omega) (_ : E ⊆ Set.iUnion t), ∑' n, P.loebPreMeasure (t n)) =
        P.loebMeasure E := hμE.symm
    rw [h0]
    exact ENNReal.lt_add_right hfin hε.ne'
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp h
  obtain ⟨hEt, hsum⟩ := iInf_lt_iff.mp ht
  have hsumtop : ∑' n, P.loebPreMeasure (t n) ≠ ⊤ :=
    ne_top_of_lt hsum
  have hall : ∀ i, P.IsInternalMeasSet (t i) := by
    intro i
    by_contra hi
    apply hsumtop
    rw [eq_top_iff, ← P.x_pre_top _ hi]
    exact ENNReal.le_tsum i
  choose B hB hBt using hall
  have hμt : ∀ i, P.loebMeasure (t i) = P.loebPreMeasure (t i) := by
    intro i
    rw [hBt i, P.x_loeb_iset _ (hB i), P.x_pre_eq _ (hB i)]
  have htm : ∀ i, MeasurableSet (t i) := fun i => by rw [hBt i]; exact P.x_carath _ (hB i)
  set G := ⋃ i, t i with hG
  have hGm : MeasurableSet G := MeasurableSet.iUnion htm
  have hμG : P.loebMeasure G < P.loebMeasure E + ε := by
    calc P.loebMeasure G ≤ ∑' i, P.loebMeasure (t i) := measure_iUnion_le _
      _ = ∑' i, P.loebPreMeasure (t i) := by simp only [hμt]
      _ < _ := hsum
  have hGE : P.loebMeasure (G \ E) < ε :=
    measure_sdiff_lt_of_lt_add hE.nullMeasurableSet hEt hfin hμG
  -- finite unions
  let C : ℕ → Set P.Omega := fun k => P.internalSet (fun n => ⋃ i ∈ Finset.range (k + 1), B i n)
  have hCeq : ∀ k, C k = Set.accumulate t k := by
    intro k
    simp only [C]
    rw [P.x_iset_range, Set.accumulate_def]
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, hBt]
  have hCm : ∀ k, MeasurableSet (C k) := fun k =>
    P.x_carath _ fun n => Finset.measurableSet_biUnion _ fun i _ => hB i n
  have hCG : ∀ k, C k ⊆ G := by
    intro k
    rw [hCeq k]
    exact Set.accumulate_subset_iUnion k
  have hk : ∃ k, P.loebMeasure G ≤ P.loebMeasure (C k) + ε := by
    by_cases hGε : P.loebMeasure G ≤ ε
    · exact ⟨0, hGε.trans le_add_self⟩
    · push Not at hGε
      have hlt : P.loebMeasure G - ε < P.loebMeasure G :=
        ENNReal.sub_lt_self (measure_ne_top _ _) (ne_of_gt (hε.trans hGε)) hε.ne'
      rw [hG, measure_iUnion_eq_iSup_accumulate] at hlt
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
      refine ⟨k, ?_⟩
      rw [hCeq k, hG, measure_iUnion_eq_iSup_accumulate]
      exact tsub_le_iff_right.mp hk.le
  obtain ⟨k, hk⟩ := hk
  have hGC : P.loebMeasure (G \ C k) ≤ ε :=
    (measure_sdiff_le_iff_le_add (hCm k).nullMeasurableSet (hCG k) (measure_ne_top _ _)).mpr hk
  refine ⟨fun n => ⋃ i ∈ Finset.range (k + 1), B i n,
    fun n => Finset.measurableSet_biUnion _ fun i _ => hB i n, ?_⟩
  change P.loebMeasure (symmDiff E (C k)) ≤ ε + ε
  have hsub : symmDiff E (C k) ⊆ (G \ E) ∪ (G \ C k) := by
    rw [Set.symmDiff_def]
    rintro ω (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨hEt h1, h2⟩
    · exact Or.inl ⟨hCG k h1, h2⟩
  calc P.loebMeasure (symmDiff E (C k)) ≤ P.loebMeasure ((G \ E) ∪ (G \ C k)) := measure_mono hsub
    _ ≤ P.loebMeasure (G \ E) + P.loebMeasure (G \ C k) := measure_union_le _ _
    _ ≤ ε + ε := add_le_add hGE.le hGC

theorem x_part1c (P : InternalProbSpace) (E : Set P.Omega) (hE : MeasurableSet E) :
    ∃ S : Set P.Omega, P.IsInternalMeasSet S ∧ P.loebMeasure (symmDiff E S) = 0 := by
  classical
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := fun k => by positivity
  have hranti : ∀ i j, i ≤ j → r j ≤ r i := fun i j hij => by
    simp only [r]
    gcongr
  have hA : ∀ k, ∃ A : ∀ n, Set (P.carrier n), (∀ n, MeasurableSet (A n)) ∧
      P.loebMeasure (symmDiff E (P.internalSet A)) ≤ ENNReal.ofReal (r k) := by
    intro k
    obtain ⟨A, hAm, hAμ⟩ := P.x_approx_eps E hE (r k / 2) (by linarith [hr k])
    refine ⟨A, hAm, hAμ.trans (le_of_eq ?_)⟩
    rw [← ENNReal.ofReal_add (by linarith [hr k]) (by linarith [hr k])]
    congr 1
    ring
  choose A hAm hAμ using hA
  have hpair : ∀ i j, P.xp (fun n => symmDiff (A i n) (A j n)) ≤ r i + r j := by
    intro i j
    have h1 : P.loebMeasure (P.internalSet fun n => symmDiff (A i n) (A j n)) ≤
        ENNReal.ofReal (r i + r j) := by
      rw [P.x_iset_symmDiff, ENNReal.ofReal_add (hr i).le (hr j).le]
      calc P.loebMeasure (symmDiff (P.internalSet (A i)) (P.internalSet (A j)))
          ≤ P.loebMeasure (symmDiff (P.internalSet (A i)) E ∪ symmDiff E (P.internalSet (A j))) :=
            measure_mono (symmDiff_triangle _ _ _)
        _ ≤ P.loebMeasure (symmDiff (P.internalSet (A i)) E) +
            P.loebMeasure (symmDiff E (P.internalSet (A j))) := measure_union_le _ _
        _ ≤ _ := by
            rw [symmDiff_comm]
            exact add_le_add (hAμ i) (hAμ j)
    rw [P.x_loeb_iset _ fun n => (hAm i n).symmDiff (hAm j n)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hr i, hr j])).mp h1
  have hev : ∀ i j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (P.measure n (symmDiff (A i n) (A j n))).toReal < 3 * r (min i j) := by
    intro i j
    have h1 := hpair i j
    have h2 : r i + r j < 3 * r (min i j) := by
      have := hranti (min i j) i (min_le_left _ _)
      have := hranti (min i j) j (min_le_right _ _)
      linarith [hr (min i j)]
    exact (P.x_tendsto_p _).eventually (gt_mem_nhds (h1.trans_lt h2))
  obtain ⟨K, hK⟩ := x_diag2 _ hev
  let S : ∀ n, Set (P.carrier n) := fun n => A (K n) n
  have hSm : ∀ n, MeasurableSet (S n) := fun n => hAm (K n) n
  refine ⟨P.internalSet S, ⟨S, hSm, rfl⟩, ?_⟩
  have hbound : ∀ j, P.loebMeasure (symmDiff E (P.internalSet S)) ≤ ENNReal.ofReal (4 * r j) := by
    intro j
    have h1 : P.xp (fun n => symmDiff (A j n) (S n)) ≤ 3 * r j := by
      refine le_of_tendsto (P.x_tendsto_p _) ((hK j).mono fun n ⟨hjK, hn⟩ => ?_)
      rw [min_eq_right hjK] at hn
      rw [symmDiff_comm]
      exact hn.le
    have h2 : P.loebMeasure (symmDiff (P.internalSet (A j)) (P.internalSet S)) ≤
        ENNReal.ofReal (3 * r j) := by
      rw [← P.x_iset_symmDiff, P.x_loeb_iset _ fun n => (hAm j n).symmDiff (hSm n)]
      exact ENNReal.ofReal_le_ofReal h1
    calc P.loebMeasure (symmDiff E (P.internalSet S))
        ≤ P.loebMeasure (symmDiff E (P.internalSet (A j)) ∪
            symmDiff (P.internalSet (A j)) (P.internalSet S)) :=
          measure_mono (symmDiff_triangle _ _ _)
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (r j) + ENNReal.ofReal (3 * r j) := add_le_add (hAμ j) h2
      _ = ENNReal.ofReal (4 * r j) := by
          rw [← ENNReal.ofReal_add (hr j).le (by linarith [hr j])]
          congr 1
          ring
  have htend : Tendsto (fun j => ENNReal.ofReal (4 * r j)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (4 : ℝ)
    rw [mul_zero] at this
    exact this
  exact le_antisymm (ge_of_tendsto' htend hbound) bot_le

theorem x_part1 (P : InternalProbSpace) :
    (∀ (A : ∀ n, Set (P.carrier n)),
        (∀ n, @MeasurableSet _ (P.measSpace n) (A n)) →
        @MeasurableSet _ P.loebMeasSpace (P.internalSet A) ∧
        P.loebMeasure (P.internalSet A) = ENNReal.ofReal (stdPart (P.internalProb A))) ∧
      @IsProbabilityMeasure _ P.loebMeasSpace P.loebMeasure ∧
      (∀ E : Set P.Omega, @MeasurableSet _ P.loebMeasSpace E →
        ∃ S : Set P.Omega, P.IsInternalMeasSet S ∧ P.loebMeasure (symmDiff E S) = 0) :=
  ⟨fun A hA => ⟨P.x_carath A hA, P.x_loeb_iset A hA⟩, P.x_isProb, P.x_part1c⟩

end InternalProbSpace
end OMA.S_mo_378822

namespace OMA.S_mo_378822

/-- internal function from a sequence of functions -/
noncomputable def x_ifun (P : InternalProbSpace) (V : InternalNormedSpace)
    (h : ∀ n, P.carrier n → V.carrier n) : P.Omega → V.Space :=
  Quotient.lift (fun x : ∀ n, P.carrier n => (Quotient.mk _ (fun n => h n (x n)) : V.Space))
    (fun _ _ hxy => Quotient.sound (hxy.mono fun n hn => by simp only [hn]))

theorem x_ifun_mk (P : InternalProbSpace) (V : InternalNormedSpace)
    (h : ∀ n, P.carrier n → V.carrier n) (x : ∀ n, P.carrier n) :
    x_ifun P V h (UltraProd.mk x) = UltraProd.mk (fun n => h n (x n)) := rfl

/-- `v` is finite with standard part `y` -/
def x_St (V : InternalNormedSpace) (v : V.Space) (y : V.Hull) : Prop :=
  ∃ hf : V.IsFinite v, V.hullMk ⟨v, hf⟩ = y

namespace InternalNormedSpace

theorem x_St_of_ev (V : InternalNormedSpace) (a b : ∀ n, V.carrier n)
    (hb : V.IsFinite (UltraProd.mk b)) (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n = b n)
    (y : V.Hull) (hy : V.hullMk ⟨UltraProd.mk b, hb⟩ = y) : x_St V (UltraProd.mk a) y := by
  have e : (UltraProd.mk a : V.Space) = UltraProd.mk b := Quotient.sound h
  rw [e]
  exact ⟨hb, hy⟩

theorem x_tendsto_norm_mk (V : InternalNormedSpace) (a : ∀ n, V.carrier n)
    (ha : V.IsFinite (UltraProd.mk a)) :
    Tendsto (fun n => ‖a n‖) (hyperfilter ℕ : Filter ℕ) (𝓝 ‖V.hullMk ⟨UltraProd.mk a, ha⟩‖) := by
  rw [x_norm_mk]
  exact x_tendsto_stdPart _ ha

theorem x_isFinite_of_close (V : InternalNormedSpace) (a b : ∀ n, V.carrier n)
    (ha : V.IsFinite (UltraProd.mk a)) (C : ℝ)
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖b n - a n‖ ≤ C) : V.IsFinite (UltraProd.mk b) := by
  obtain ⟨D, hD⟩ := (V.x_isFinite_iff a).mp ha
  refine (V.x_isFinite_iff b).mpr ⟨C + D, ?_⟩
  filter_upwards [h, hD] with n h1 h2
  calc ‖b n‖ = ‖(b n - a n) + a n‖ := by rw [sub_add_cancel]
    _ ≤ ‖b n - a n‖ + ‖a n‖ := norm_add_le _ _
    _ ≤ C + D := add_le_add h1 h2

theorem x_isFinite_zero (V : InternalNormedSpace) :
    V.IsFinite (UltraProd.mk (fun n => (0 : V.carrier n))) :=
  (V.x_isFinite_iff _).mpr ⟨0, Eventually.of_forall fun n => by simp⟩

theorem x_zero_eq (V : InternalNormedSpace) :
    (0 : V.Hull) = V.hullMk ⟨UltraProd.mk (fun n => (0 : V.carrier n)), V.x_isFinite_zero⟩ := rfl

theorem x_add_eq (V : InternalNormedSpace) (a b : ∀ n, V.carrier n)
    (ha : V.IsFinite (UltraProd.mk a)) (hb : V.IsFinite (UltraProd.mk b))
    (hab : V.IsFinite (UltraProd.mk (fun n => a n + b n))) :
    V.hullMk ⟨UltraProd.mk a, ha⟩ + V.hullMk ⟨UltraProd.mk b, hb⟩ =
      V.hullMk ⟨UltraProd.mk (fun n => a n + b n), hab⟩ := rfl

end InternalNormedSpace

theorem x_pw_pos {α β : Type*} [MeasurableSpace α] [Zero β] (S : Set α) (hS : MeasurableSet S)
    (c : β) (a : α) (h : a ∈ S) :
    (SimpleFunc.piecewise S hS (SimpleFunc.const α c) (SimpleFunc.const α 0)) a = c := by
  simp [h]

theorem x_pw_neg {α β : Type*} [MeasurableSpace α] [Zero β] (S : Set α) (hS : MeasurableSet S)
    (c : β) (a : α) (h : a ∉ S) :
    (SimpleFunc.piecewise S hS (SimpleFunc.const α c) (SimpleFunc.const α 0)) a = 0 := by
  simp [h]

theorem x_lift_simple (P : InternalProbSpace) (V : InternalNormedSpace)
    (s : SimpleFunc P.Omega V.Hull) :
    ∃ h : ∀ n, P.carrier n → V.carrier n, (∀ n, StronglyMeasurable (h n)) ∧
      ∀ᵐ ω ∂P.loebMeasure, x_St V (x_ifun P V h ω) (s ω) := by
  classical
  induction s using SimpleFunc.induction with
  | const c hS =>
    rename_i S
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨w, rfl⟩ := Quotient.exists_rep v
    obtain ⟨T, ⟨A, hA, rfl⟩, hnull⟩ := P.x_part1c S hS
    refine ⟨fun n => (A n).indicator (fun _ => w n), fun n =>
      stronglyMeasurable_const.indicator (hA n), ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
    obtain ⟨x, rfl⟩ := P.x_exists_mk ω
    have hω2 : ¬ (((UltraProd.mk x : P.Omega) ∈ S ∧ ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n)) ∨
        ((∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n) ∧ (UltraProd.mk x : P.Omega) ∉ S)) :=
      fun h => hω (Set.mem_symmDiff.mpr h)
    by_cases hT : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n
    · have hS' : (UltraProd.mk x : P.Omega) ∈ S := by
        by_contra hS'
        exact hω2 (Or.inr ⟨hT, hS'⟩)
      exact V.x_St_of_ev (fun n => (A n).indicator (fun _ => w n) (x n)) w hv
        (hT.mono fun n hn => Set.indicator_of_mem hn _) _
        (x_pw_pos S hS _ _ hS').symm
    · have hS' : (UltraProd.mk x : P.Omega) ∉ S := fun hS' => hω2 (Or.inl ⟨hS', hT⟩)
      have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∉ A n :=
        (Ultrafilter.eventually_not (f := hyperfilter ℕ) (p := fun n => x n ∈ A n)).mpr hT
      exact V.x_St_of_ev (fun n => (A n).indicator (fun _ => w n) (x n)) _ V.x_isFinite_zero
        (hev.mono fun n hn => Set.indicator_of_notMem hn _) _
        (V.x_zero_eq.symm.trans (x_pw_neg S hS _ _ hS').symm)
  | add hdisj hf hg =>
    rename_i f g
    obtain ⟨h1, hm1, hl1⟩ := hf
    obtain ⟨h2, hm2, hl2⟩ := hg
    refine ⟨fun n x => h1 n x + h2 n x, fun n => (hm1 n).add (hm2 n), ?_⟩
    filter_upwards [hl1, hl2] with ω ⟨hf1, e1⟩ ⟨hf2, e2⟩
    obtain ⟨x, rfl⟩ := P.x_exists_mk ω
    have hfin : V.IsFinite (UltraProd.mk (fun n => h1 n (x n) + h2 n (x n))) := by
      obtain ⟨C, hC⟩ := (V.x_isFinite_iff _).mp hf1
      obtain ⟨D, hD⟩ := (V.x_isFinite_iff _).mp hf2
      refine (V.x_isFinite_iff _).mpr ⟨C + D, ?_⟩
      filter_upwards [hC, hD] with n h1' h2'
      exact (norm_add_le _ _).trans (add_le_add h1' h2')
    exact ⟨hfin, (V.x_add_eq (fun n => h1 n (x n)) (fun n => h2 n (x n)) hf1 hf2 hfin).symm.trans
      (congrArg₂ (· + ·) e1 e2)⟩

end OMA.S_mo_378822

namespace OMA.S_mo_378822

theorem x_lift (P : InternalProbSpace) (V : InternalNormedSpace) (f : P.Omega → V.Hull)
    (hf : AEStronglyMeasurable f P.loebMeasure) :
    ∃ h : ∀ n, P.carrier n → V.carrier n, (∀ n, StronglyMeasurable (h n)) ∧
      ∀ᵐ ω ∂P.loebMeasure, x_St V (x_ifun P V h ω) (f ω) := by
  classical
  have hg : StronglyMeasurable (hf.mk f) := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[P.loebMeasure] hf.mk f := hf.ae_eq_mk
  have hTIM : TendstoInMeasure P.loebMeasure (fun m => ⇑(hg.approx m)) atTop (hf.mk f) :=
    tendstoInMeasure_of_tendsto_ae (fun m => (hg.approx m).aestronglyMeasurable)
      (ae_of_all _ hg.tendsto_approx)
  set g := hf.mk f with hgdef
  let q : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  have hq : ∀ k, 0 < q k := fun k => by positivity
  have hqanti : ∀ i j, i ≤ j → q j ≤ q i := fun i j hij =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have ht : ∀ k, ∃ t : SimpleFunc P.Omega V.Hull,
      P.loebMeasure {ω | ENNReal.ofReal (q k) ≤ edist (t ω) (g ω)} ≤ ENNReal.ofReal (q k) := by
    intro k
    have hpos : (0 : ENNReal) < ENNReal.ofReal (q k) := ENNReal.ofReal_pos.mpr (hq k)
    obtain ⟨m, hm⟩ := ((hTIM _ hpos).eventually (Iic_mem_nhds hpos)).exists
    exact ⟨hg.approx m, hm⟩
  choose t ht using ht
  choose h hhm hhl using fun k => x_lift_simple P V (t k)
  let B : ℕ → ℕ → ∀ n, Set (P.carrier n) := fun j k n =>
    {x | 2 * q (min j k) ≤ ‖h j n x - h k n x‖}
  have hBm : ∀ j k n, MeasurableSet (B j k n) := fun j k n =>
    measurableSet_le measurable_const (((hhm j n).sub (hhm k n)).norm.measurable)
  have hBμ : ∀ j k, P.loebMeasure (P.internalSet (B j k)) ≤
      ENNReal.ofReal (q j) + ENNReal.ofReal (q k) := by
    intro j k
    calc P.loebMeasure (P.internalSet (B j k))
        ≤ P.loebMeasure ({ω | ENNReal.ofReal (q j) ≤ edist (t j ω) (g ω)} ∪
          {ω | ENNReal.ofReal (q k) ≤ edist (t k ω) (g ω)}) := by
          apply measure_mono_ae
          filter_upwards [hhl j, hhl k] with ω hj hk hω
          obtain ⟨fj, ej⟩ := hj
          obtain ⟨fk, ek⟩ := hk
          obtain ⟨x, rfl⟩ := P.x_exists_mk ω
          have hω' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
              2 * q (min j k) ≤ ‖h j n (x n) - h k n (x n)‖ := hω
          have ej' : V.hullMk ⟨UltraProd.mk (fun n => h j n (x n)), fj⟩ = t j (UltraProd.mk x) := ej
          have ek' : V.hullMk ⟨UltraProd.mk (fun n => h k n (x n)), fk⟩ = t k (UltraProd.mk x) := ek
          have hd := V.x_tendsto_dist_mk (fun n => h j n (x n)) (fun n => h k n (x n)) fj fk
          have h1 := ge_of_tendsto hd hω'
          rw [ej', ek'] at h1
          have h2 := dist_triangle_right (t j (UltraProd.mk x)) (t k (UltraProd.mk x))
            (g (UltraProd.mk x))
          rcases le_or_gt (q (min j k)) (dist (t j (UltraProd.mk x)) (g (UltraProd.mk x)))
            with hc | hc
          · left
            change ENNReal.ofReal (q j) ≤ edist (t j (UltraProd.mk x)) (g (UltraProd.mk x))
            rw [edist_dist]
            exact ENNReal.ofReal_le_ofReal ((hqanti _ _ (min_le_left _ _)).trans hc)
          · right
            change ENNReal.ofReal (q k) ≤ edist (t k (UltraProd.mk x)) (g (UltraProd.mk x))
            rw [edist_dist]
            refine ENNReal.ofReal_le_ofReal ((hqanti (min j k) k (min_le_right j k)).trans ?_)
            linarith
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (ht j) (ht k)
  have hpB : ∀ j k, P.xp (B j k) ≤ q j + q k := by
    intro j k
    have := hBμ j k
    rw [P.x_loeb_iset _ (hBm j k), ← ENNReal.ofReal_add (hq j).le (hq k).le] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hq j, hq k])).mp this
  have hev : ∀ i j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (P.measure n (B i j n)).toReal < 3 * q (min i j) := by
    intro i j
    have h2 : q i + q j < 3 * q (min i j) := by
      have := hqanti (min i j) i (min_le_left _ _)
      have := hqanti (min i j) j (min_le_right _ _)
      linarith [hq (min i j)]
    exact (P.x_tendsto_p _).eventually (gt_mem_nhds ((hpB i j).trans_lt h2))
  obtain ⟨K, hK⟩ := x_diag2 _ hev
  let F : ∀ n, P.carrier n → V.carrier n := fun n => h (K n) n
  have hFm : ∀ n, StronglyMeasurable (F n) := fun n => hhm (K n) n
  let Bad : ℕ → ∀ n, Set (P.carrier n) := fun j n => {x | 2 * q j ≤ ‖F n x - h j n x‖}
  have hBadm : ∀ j n, MeasurableSet (Bad j n) := fun j n =>
    measurableSet_le measurable_const (((hFm n).sub (hhm j n)).norm.measurable)
  have hBadμ : ∀ j, P.loebMeasure (P.internalSet (Bad j)) ≤ ENNReal.ofReal (3 * q j) := by
    intro j
    rw [P.x_loeb_iset _ (hBadm j)]
    apply ENNReal.ofReal_le_ofReal
    refine le_of_tendsto (P.x_tendsto_p _) ((hK j).mono fun n hn => ?_)
    obtain ⟨hjK, hn⟩ := hn
    have e : B (K n) j n = Bad j n := by
      simp only [B, Bad, F, min_eq_right hjK]
    rw [min_eq_right hjK, e] at hn
    exact hn.le
  let N : ℕ → Set P.Omega := fun j =>
    P.internalSet (Bad j) ∪ {ω | ENNReal.ofReal (q j) ≤ edist (t j ω) (g ω)}
  have hNμ : ∀ j, P.loebMeasure (N j) ≤ ENNReal.ofReal (4 * q j) := by
    intro j
    calc P.loebMeasure (N j) ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (3 * q j) + ENNReal.ofReal (q j) := add_le_add (hBadμ j) (ht j)
      _ = ENNReal.ofReal (4 * q j) := by
          rw [← ENNReal.ofReal_add (by linarith [hq j]) (hq j).le]
          congr 1
          ring
  have hsum : ∑' j, P.loebMeasure (N j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hNμ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by linarith [hq j])
      ((summable_geometric_two).mul_left 4)]
    exact ENNReal.ofReal_ne_top
  have hBC := ae_eventually_notMem hsum
  have hall : ∀ᵐ ω ∂P.loebMeasure, ∀ j, x_St V (x_ifun P V (h j) ω) (t j ω) :=
    ae_all_iff.mpr hhl
  refine ⟨F, hFm, ?_⟩
  filter_upwards [hBC, hall, hfg] with ω hω1 hω2 hω3
  rw [hω3]
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hω1
  obtain ⟨x, rfl⟩ := P.x_exists_mk ω
  have hclose : ∀ j ≥ J, (∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ‖F n (x n) - h j n (x n)‖ < 2 * q j) ∧
      dist (t j (UltraProd.mk x)) (g (UltraProd.mk x)) < q j := by
    intro j hj
    have hn := hJ j hj
    have h1 : ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ Bad j n) := fun h' => hn (Or.inl h')
    have h2 : ¬ (ENNReal.ofReal (q j) ≤ edist (t j (UltraProd.mk x)) (g (UltraProd.mk x))) :=
      fun h' => hn (Or.inr h')
    refine ⟨((Ultrafilter.eventually_not (f := hyperfilter ℕ)
      (p := fun n => x n ∈ Bad j n)).mpr h1).mono fun n hn' => lt_of_not_ge hn', ?_⟩
    push Not at h2
    rw [edist_dist] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff (hq j)).mp h2
  obtain ⟨fJ, eJ⟩ := hω2 J
  have hfin : V.IsFinite (UltraProd.mk (fun n => F n (x n))) :=
    V.x_isFinite_of_close (fun n => h J n (x n)) _ fJ (2 * q J)
      ((hclose J le_rfl).1.mono fun n hn => hn.le)
  refine ⟨hfin, ?_⟩
  apply dist_le_zero.mp
  have hb : ∀ j ≥ J, dist (V.hullMk ⟨UltraProd.mk (fun n => F n (x n)), hfin⟩)
      (g (UltraProd.mk x)) ≤ 3 * q j := by
    intro j hj
    obtain ⟨fj, ej⟩ := hω2 j
    have ej' : V.hullMk ⟨UltraProd.mk (fun n => h j n (x n)), fj⟩ = t j (UltraProd.mk x) := ej
    have h1 : dist (V.hullMk ⟨UltraProd.mk (fun n => F n (x n)), hfin⟩)
        (t j (UltraProd.mk x)) ≤ 2 * q j := by
      rw [← ej']
      exact le_of_tendsto (V.x_tendsto_dist_mk _ _ hfin fj)
        ((hclose j hj).1.mono fun n hn => hn.le)
    calc _ ≤ dist (V.hullMk ⟨UltraProd.mk (fun n => F n (x n)), hfin⟩) (t j (UltraProd.mk x)) +
          dist (t j (UltraProd.mk x)) (g (UltraProd.mk x)) := dist_triangle _ _ _
      _ ≤ 2 * q j + q j := add_le_add h1 (hclose j hj).2.le
      _ = 3 * q j := by ring
  have htend : Tendsto (fun j => 3 * q j) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3
    rwa [mul_zero] at this
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨J, hb⟩)

theorem x_part3 (P : InternalProbSpace) (V : InternalNormedSpace) (f : P.Omega → V.Hull)
    (hf : @AEStronglyMeasurable _ _ _ P.loebMeasSpace _ f P.loebMeasure) :
    (∃ F : P.Omega → V.Space,
        IsInternalMeasFun P V F ∧
        ∀ᵐ ω ∂P.loebMeasure, ∃ hfin : V.IsFinite (F ω), V.hullMk ⟨F ω, hfin⟩ = f ω) ∧
      ((∃ M : ℝ, ∀ ω, ‖f ω‖ ≤ M) →
        ∃ (F : P.Omega → V.Space) (hfin : ∀ ω, V.IsFinite (F ω)),
          IsInternalMeasFun P V F ∧
          ∀ᵐ ω ∂P.loebMeasure, V.hullMk ⟨F ω, hfin ω⟩ = f ω) := by
  classical
  obtain ⟨h, hm, hl⟩ := x_lift P V f hf
  refine ⟨⟨x_ifun P V h, ⟨h, hm, fun x => rfl⟩, hl⟩, ?_⟩
  rintro ⟨M, hM⟩
  let F' : ∀ n, P.carrier n → V.carrier n := fun n x =>
    if ‖h n x‖ ≤ |M| + 1 then h n x else 0
  have hF'm : ∀ n, StronglyMeasurable (F' n) := fun n =>
    StronglyMeasurable.ite (measurableSet_le (hm n).norm.measurable measurable_const) (hm n)
      stronglyMeasurable_const
  have hfin : ∀ ω, V.IsFinite (x_ifun P V F' ω) := by
    intro ω
    obtain ⟨x, rfl⟩ := P.x_exists_mk ω
    refine (V.x_isFinite_iff (fun n => F' n (x n))).mpr ⟨|M| + 1, Eventually.of_forall fun n => ?_⟩
    simp only [F']
    split_ifs with hc
    · exact hc
    · rw [norm_zero]
      positivity
  refine ⟨x_ifun P V F', hfin, ⟨F', hF'm, fun x => rfl⟩, ?_⟩
  filter_upwards [hl] with ω hω
  obtain ⟨hf1, e1⟩ := hω
  obtain ⟨x, rfl⟩ := P.x_exists_mk ω
  have hn := V.x_tendsto_norm_mk (fun n => h n (x n)) hf1
  have e1' : V.hullMk ⟨UltraProd.mk (fun n => h n (x n)), hf1⟩ = f (UltraProd.mk x) := e1
  rw [e1'] at hn
  have hlt : ‖f (UltraProd.mk x)‖ < |M| + 1 := (hM _).trans_lt (by linarith [le_abs_self M])
  have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖h n (x n)‖ < |M| + 1 :=
    hn.eventually (gt_mem_nhds hlt)
  have e2 : (x_ifun P V F' (UltraProd.mk x) : V.Space) = x_ifun P V h (UltraProd.mk x) :=
    Quotient.sound (hev.mono fun n hn => if_pos hn.le)
  exact (congrArg V.hullMk (Subtype.ext e2)).trans e1

end OMA.S_mo_378822

theorem OMA.solution : type_of% @OMA.S_mo_378822.main :=
  ⟨fun P => P.x_part1, fun V => V.x_part2, fun P V f hf => OMA.S_mo_378822.x_part3 P V f hf,
    fun E _ _ => OMA.S_mo_378822.InternalNormedSpace.x_part4 E⟩
