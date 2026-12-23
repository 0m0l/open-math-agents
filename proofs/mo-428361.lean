import OMAStatements.S_mo_428361

open OMA.S_mo_428361

namespace OMA.P_mo_428361

open Set Topology Filter

section
variable {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    {B : X → Type*} [∀ x, CStarAlgebra (B x)] (π : ∀ x, A →⋆ₐ[ℂ] B x)

theorem inj (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r)) {a a' : A}
    (h : ∀ x, π x a = π x a') : a = a' := by
  have := (hn (a - a') 0 le_rfl).2 (fun x => by simp [map_sub, h x])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem contr (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r)) (x : X) (c : A) :
    ‖π x c‖ ≤ ‖c‖ :=
  (hn c ‖c‖ (norm_nonneg _)).1 le_rfl x

theorem part1 (hs : ∀ x, Function.Surjective (π x))
    (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (τ : TopologicalSpace (Σ x, B x)) (h : realizes π τ) :
    realizes π (tests π (Set.range fun a : A => fun _ : X => a)) := by
  obtain ⟨_, _, h3, h4⟩ := h
  have hsec : ∀ a : A, Continuous[_, τ] (graphOf (fun x => π x a)) := fun a =>
    (h4 _).2 ⟨a, fun _ => rfl, fun a' ha' => inj π hn ha'⟩
  have hle : ∀ U, IsOpen[τ] U → IsOpen[tests π (Set.range fun a : A => fun _ : X => a)] U := by
    intro U hU
    refine ⟨fun x => ?_, ?_⟩
    · exact continuous_def.1 (h3 x).continuous U hU
    · rintro f ⟨a, rfl⟩
      exact continuous_def.1 (hsec a) U hU
  have hle' : tests π (Set.range fun a : A => fun _ : X => a) ≤ τ :=
    TopologicalSpace.le_def.2 hle
  have hmk : ∀ x, Continuous[_, tests π (Set.range fun a : A => fun _ : X => a)]
      (Sigma.mk x : B x → Σ x, B x) := fun x => continuous_def.2 fun U hU => hU.1 x
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine continuous_def.2 fun V hV => ⟨fun x => (isOpen_const : IsOpen {_b : B x | x ∈ V}), fun f _ => hV⟩
  · intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := hs z.1 z.2
    have ho : IsOpen (graphOf (fun x => π x a) ⁻¹' U) := hU.2 _ ⟨a, rfl⟩
    have hz' : z.1 ∈ graphOf (fun x => π x a) ⁻¹' U := by
      show (⟨z.1, π z.1 a⟩ : Σ x, B x) ∈ U
      rw [ha]; exact hz
    exact Filter.mem_of_superset (ho.mem_nhds hz') fun y hy => ⟨_, hy, rfl⟩
  · intro x
    have e1 : (inferInstance : TopologicalSpace (B x)) ≤ TopologicalSpace.induced (Sigma.mk x)
        (tests π (Set.range fun a : A => fun _ : X => a)) :=
      (continuous_iff_le_induced (t₂ := tests π (Set.range fun a : A => fun _ : X => a))).1 (hmk x)
    have e2 : TopologicalSpace.induced (Sigma.mk x)
        (tests π (Set.range fun a : A => fun _ : X => a)) ≤ TopologicalSpace.induced (Sigma.mk x) τ :=
      induced_mono hle'
    exact @IsInducing.mk _ _ _ (tests π (Set.range fun a : A => fun _ : X => a)) _
      (le_antisymm e1 (e2.trans (h3 x).eq_induced.ge))
  · intro s
    constructor
    · intro hc
      exact (h4 s).1 (continuous_def.2 fun U hU => continuous_def.1 hc U (hle U hU))
    · rintro ⟨a, ha, -⟩
      have : s = fun x => π x a := funext fun x => (ha x).symm
      subst this
      exact continuous_def.2 fun U hU => hU.2 _ ⟨a, rfl⟩

def topo : TopologicalSpace (Σ x, B x) where
  IsOpen U := ∀ z ∈ U, ∀ a : A, π z.1 a = z.2 → ∃ ε > (0 : ℝ), ∃ V ∈ 𝓝 z.1,
    ∀ w : Σ x, B x, w.1 ∈ V → ‖w.2 - π w.1 a‖ < ε → w ∈ U
  isOpen_univ := fun z _ a _ => ⟨1, one_pos, univ, univ_mem, fun w _ _ => trivial⟩
  isOpen_inter := by
    rintro U U' hU hU' z ⟨hz, hz'⟩ a ha
    obtain ⟨ε, hε, V, hV, h⟩ := hU z hz a ha
    obtain ⟨ε', hε', V', hV', h'⟩ := hU' z hz' a ha
    exact ⟨min ε ε', lt_min hε hε', V ∩ V', inter_mem hV hV', fun w hw hw' =>
      ⟨h w hw.1 (hw'.trans_le (min_le_left _ _)), h' w hw.2 (hw'.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    rintro S hS z ⟨U, hUS, hz⟩ a ha
    obtain ⟨ε, hε, V, hV, h⟩ := hS U hUS z hz a ha
    exact ⟨ε, hε, V, hV, fun w hw hw' => ⟨U, hUS, h w hw hw'⟩⟩

theorem tube_open (husc : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r}) (a0 : A) (ε0 : ℝ) :
    IsOpen[topo π] {w : Σ x, B x | ‖w.2 - π w.1 a0‖ < ε0} := by
  intro z hz a ha
  set d := ‖z.2 - π z.1 a0‖
  have hd : d < ε0 := hz
  refine ⟨(ε0 - d) / 2, by linarith, {y | ‖π y (a - a0)‖ < d + (ε0 - d) / 2}, ?_, ?_⟩
  · refine (husc _ _).mem_nhds ?_
    show ‖π z.1 (a - a0)‖ < _
    rw [map_sub, ha]
    have : 0 ≤ ε0 - d := by linarith [norm_nonneg (z.2 - π z.1 a0)]
    show d < _
    linarith
  · intro w hw hw'
    show ‖w.2 - π w.1 a0‖ < ε0
    have hw2 : ‖π w.1 a - π w.1 a0‖ < d + (ε0 - d) / 2 := by
      have := hw; simp only [mem_setOf_eq, map_sub] at this; exact this
    calc ‖w.2 - π w.1 a0‖ ≤ ‖w.2 - π w.1 a‖ + ‖π w.1 a - π w.1 a0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (ε0 - d) / 2 + (d + (ε0 - d) / 2) := add_lt_add hw' hw2
      _ = ε0 := by ring

theorem sec_cont (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (f : C(X, A)) : Continuous[_, topo π] (graphOf (fun x => π x (f x))) := by
  refine continuous_def.2 fun U hU => ?_
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  obtain ⟨ε, hε, V, hV, h⟩ := hU _ hx0 (f x0) rfl
  have h2 : f ⁻¹' Metric.ball (f x0) ε ∈ 𝓝 x0 :=
    f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  refine Filter.mem_of_superset (inter_mem hV h2) fun y hy => h _ hy.1 ?_
  show ‖π y (f y) - π y (f x0)‖ < ε
  rw [← map_sub]
  exact (contr π hn y _).trans_lt (by simpa [dist_eq_norm] using hy.2)

theorem topo_fst : Continuous[topo π, _] (Sigma.fst : (Σ x, B x) → X) :=
  continuous_def.2 fun V hV z hz _ _ => ⟨1, one_pos, V, hV.mem_nhds hz, fun _ hw _ => hw⟩

theorem topo_open (hs : ∀ x, Function.Surjective (π x)) :
    @IsOpenMap _ _ (topo π) _ (Sigma.fst : (Σ x, B x) → X) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ha⟩ := hs z.1 z.2
  obtain ⟨ε, hε, V, hV, h⟩ := hU z hz a ha
  exact Filter.mem_of_superset hV fun y hy => ⟨⟨y, π y a⟩, h _ hy (by simpa using hε), rfl⟩

theorem topo_ind (hs : ∀ x, Function.Surjective (π x))
    (husc : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r}) (x : X) :
    @IsInducing _ _ _ (topo π) (Sigma.mk x : B x → Σ x, B x) := by
  letI := topo π
  have hcont : Continuous (Sigma.mk x : B x → Σ x, B x) := by
    refine continuous_def.2 fun U hU => Metric.isOpen_iff.2 fun b hb => ?_
    obtain ⟨a, ha⟩ := hs x b
    obtain ⟨ε, hε, V, hV, h⟩ := hU _ hb a ha
    exact ⟨ε, hε, fun b' hb' => h ⟨x, b'⟩ (mem_of_mem_nhds hV)
      (by show ‖b' - π x a‖ < ε; rw [ha, ← dist_eq_norm]; exact hb')⟩
  refine isInducing_iff_nhds.2 fun b => le_antisymm (hcont.tendsto b).le_comap ?_
  refine Metric.nhds_basis_ball.ge_iff.2 fun ε hε => ?_
  obtain ⟨a, ha⟩ := hs x b
  refine mem_comap.2 ⟨_, (tube_open π husc a ε).mem_nhds ?_, fun b' hb' => ?_⟩
  · show ‖b - π x a‖ < ε
    rw [ha, sub_self, norm_zero]; exact hε
  · show dist b' b < ε
    rw [dist_eq_norm, ← ha]; exact hb'

theorem approx [CompactSpace X] [T2Space X] (hs : ∀ x, Function.Surjective (π x))
    (husc : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r})
    (hmod : ∀ (c : C(X, ℝ)) (a : A), ∃ b : A, ∀ x, π x b = c x • π x a)
    (s : ∀ x, B x) (hc : Continuous[_, topo π] (graphOf s)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : A, ∀ x, ‖s x - π x b‖ ≤ ε := by
  choose a ha using fun x => hs x (s x)
  let O : X → Set X := fun x => graphOf s ⁻¹' {w | ‖w.2 - π w.1 (a x)‖ < ε}
  have hO : ∀ x, IsOpen (O x) := fun x => continuous_def.1 hc _ (tube_open π husc (a x) ε)
  have hxO : ∀ x, x ∈ O x := fun x => by
    show ‖s x - π x (a x)‖ < ε
    rw [ha x, sub_self, norm_zero]; exact hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun x _ => mem_iUnion.2 ⟨x, hxO x⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) isClosed_univ
    (fun i : t => O i) (fun i => hO i) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  choose b hb using fun i : t => hmod (ρ i) (a i)
  refine ⟨∑ i, b i, fun x => ?_⟩
  have h1 : ∑ i, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)
  have h2 : s x - π x (∑ i, b i) = ∑ i, ρ i x • (s x - π x (a i)) := by
    rw [map_sum]
    simp only [hb, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
  rw [h2]
  calc ‖∑ i, ρ i x • (s x - π x (a i))‖ ≤ ∑ i, ‖ρ i x • (s x - π x (a i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ρ i x * ε := Finset.sum_le_sum fun i _ => ?_
    _ = ε := by rw [← Finset.sum_mul, h1, one_mul]
  rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]
  by_cases h0 : ρ i x = 0
  · rw [h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (le_of_lt (hρ i (subset_tsupport _ (Function.mem_support.2 h0)))) (ρ.nonneg i x)

theorem exact_sec [CompactSpace X] [T2Space X] (hs : ∀ x, Function.Surjective (π x))
    (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (husc : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r})
    (hmod : ∀ (c : C(X, ℝ)) (a : A), ∃ b : A, ∀ x, π x b = c x • π x a)
    (s : ∀ x, B x) (hc : Continuous[_, topo π] (graphOf s)) :
    ∃ c : A, ∀ x, π x c = s x := by
  choose b hb using fun n : ℕ => approx π hs husc hmod s hc (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hcs : CauchySeq b := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hnN => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖b n - b N‖ ≤ 1 / ((n : ℝ) + 1) + 1 / ((N : ℝ) + 1) :=
      (hn _ _ (by positivity)).2 fun x => by
        rw [map_sub]
        calc ‖π x (b n) - π x (b N)‖ ≤ ‖π x (b n) - s x‖ + ‖s x - π x (b N)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ _ := add_le_add (by rw [norm_sub_rev]; exact hb n x) (hb N x)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ n := by exact_mod_cast hnN
        linarith)
    linarith
  obtain ⟨c, hlim⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨c, fun x => ?_⟩
  have key : ‖s x - π x c‖ ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + ‖b n - c‖) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).add
        ((tendsto_iff_norm_sub_tendsto_zero).1 hlim)
    refine ge_of_tendsto' ht fun n => ?_
    calc ‖s x - π x c‖ ≤ ‖s x - π x (b n)‖ + ‖π x (b n) - π x c‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (hb n x) (by rw [← map_sub]; exact contr π hn x _)
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 key)).symm

end

end OMA.P_mo_428361

theorem OMA.solution : type_of% @OMA.S_mo_428361.main := by
  intro X A _ _ _ _ B _ π hs hn
  refine ⟨⟨fun ⟨τ, hτ⟩ => OMA.P_mo_428361.part1 π hs hn τ hτ, fun h => ⟨_, h⟩⟩,
    fun hnt hsep => ⟨?_, ?_⟩⟩
  · rintro ⟨τ, hr, hc, ho⟩
    refine ⟨fun a r => continuous_def.1 (hc (ContinuousMap.const X a)) _ (ho r), ?_⟩
    intro c a
    let f : C(X, A) := ⟨fun x => c x • a, c.continuous.smul continuous_const⟩
    obtain ⟨b, hb, -⟩ := (hr.2.2.2 _).1 (hc f)
    refine ⟨b, fun x => ?_⟩
    rw [hb x]
    show π x (c x • a) = c x • π x a
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  · rintro ⟨husc, hmod⟩
    haveI : T2Space X := ⟨fun x y hxy => by
      obtain ⟨a, hx, hy⟩ := hsep x y hxy
      refine ⟨{z | ‖π z a‖ < 1 / 2}, {z | ‖π z (1 - a)‖ < 1 / 2}, husc _ _, husc _ _, ?_, ?_, ?_⟩
      · show ‖π x a‖ < 1 / 2
        rw [hx]; norm_num
      · show ‖π y (1 - a)‖ < 1 / 2
        rw [map_sub, map_one, hy, sub_self]; norm_num
      · refine Set.disjoint_left.2 fun z hz hz' => ?_
        haveI := hnt z
        have hz1 : ‖π z a‖ < 1 / 2 := hz
        have hz2 : ‖π z (1 - a)‖ < 1 / 2 := hz'
        have : (1 : ℝ) ≤ ‖π z a‖ + ‖π z (1 - a)‖ := by
          calc (1 : ℝ) = ‖(1 : B z)‖ := norm_one.symm
            _ = ‖π z a + π z (1 - a)‖ := by rw [map_sub, map_one, add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith⟩
    refine ⟨OMA.P_mo_428361.topo π, ⟨OMA.P_mo_428361.topo_fst π, OMA.P_mo_428361.topo_open π hs,
      OMA.P_mo_428361.topo_ind π hs husc, fun s => ⟨fun hc => ?_, ?_⟩⟩,
      fun f => OMA.P_mo_428361.sec_cont π hn f, fun r => ?_⟩
    · obtain ⟨c, hc⟩ := OMA.P_mo_428361.exact_sec π hs hn husc hmod s hc
      exact ⟨c, hc, fun a' ha' => OMA.P_mo_428361.inj π hn fun x => (ha' x).trans (hc x).symm⟩
    · rintro ⟨a, ha, -⟩
      have : s = fun x => π x a := funext fun x => (ha x).symm
      subst this
      exact OMA.P_mo_428361.sec_cont π hn (ContinuousMap.const X a)
    · simpa [map_zero] using OMA.P_mo_428361.tube_open π husc 0 r
