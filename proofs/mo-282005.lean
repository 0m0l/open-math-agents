import OMAStatements.S_mo_282005

namespace Core

open Topology Filter Set

/-- A halving basis of neighbourhoods of `1` in the circle. -/
theorem circle_basis : ∃ V : ℕ → Set Circle,
    (∀ n x, x ∈ V n → x * x ∈ V n → x ∈ V (n + 1)) ∧
      (𝓝 (1 : Circle)).HasBasis (fun _ => True) V := by
  let Vn : ℕ → Set Circle := fun n ↦ Circle.centeredArc (Real.pi / 2 ^ (n + 1))
  have hVn : ∀ n x, x ∈ Vn n ↔ |Complex.arg x| < Real.pi / 2 ^ (n + 1) :=
    fun n x ↦ Circle.mem_centeredArc (z := x)
      (div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two))
  refine ⟨Vn, ?_, ?_⟩
  · intro n x h1 h2
    rw [hVn] at h1 h2 ⊢
    rwa [Circle.coe_mul, Complex.arg_mul x.coe_ne_zero x.coe_ne_zero,
      ← two_mul, abs_mul, abs_two, ← lt_div_iff₀' two_pos, div_div, ← pow_succ] at h2
    apply Set.Ioo_subset_Ioc_self
    rw [← two_mul, Set.mem_Ioo, ← abs_lt, abs_mul, abs_two, ← lt_div_iff₀' two_pos]
    refine h1.trans_le ?_
    gcongr
    exact le_self_pow₀ one_le_two n.succ_ne_zero
  · simpa [Vn] using Circle.hasBasis_centeredArc_div_two_pow

/-- Homomorphisms sending a fixed neighbourhood of `1` into `V 0` are equicontinuous at `1`. -/
theorem equicontinuousAt_polar {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {V : ℕ → Set Circle} (hV : ∀ n x, x ∈ V n → x * x ∈ V n → x ∈ V (n + 1))
    (hVo : (𝓝 (1 : Circle)).HasBasis (fun _ => True) V) {U0 : Set X} (hU0 : U0 ∈ 𝓝 (1 : X)) :
    EquicontinuousAt (fun f : {f : X →* Circle | MapsTo f U0 (V 0)} ↦ (f : X → Circle)) 1 := by
  have key : ∀ n, ∃ U ∈ 𝓝 (1 : X), ∀ f : X →* Circle, MapsTo f U0 (V 0) → MapsTo f U (V n) := by
    intro n
    induction n with
    | zero => exact ⟨U0, hU0, fun f hf => hf⟩
    | succ n ih =>
      obtain ⟨U, hU, h⟩ := ih
      have hsq : ∀ᶠ x in 𝓝 (1 : X), x * x ∈ U := by
        have hc : Tendsto (fun x : X => x * x) (𝓝 1) (𝓝 1) := by
          have hm : Continuous fun x : X => x * x := continuous_id.mul continuous_id
          have ht := hm.tendsto 1
          rwa [mul_one] at ht
        exact hc hU
      refine ⟨_, inter_mem hU hsq, fun f hf x hx => ?_⟩
      exact hV n _ (h f hf hx.1) (map_mul f x x ▸ h f hf hx.2)
  rw [hVo.uniformity_of_nhds_one.equicontinuousAt_iff_right]
  intro n _
  obtain ⟨U, hU, h⟩ := key n
  refine Filter.eventually_iff_exists_mem.mpr ⟨U, hU, fun x hx ⟨f, hf⟩ ↦ ?_⟩
  rw [Set.mem_ofPred_eq, map_one, div_one]
  exact h f hf hx

/-- For some closed neighbourhood `W` of `1` in the circle, the `W`-polar of every
neighbourhood of `1` is compact in the compact-open topology. -/
theorem exists_isCompact_polar (X : Type*) [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] :
    ∃ W : Set Circle, W ∈ 𝓝 1 ∧ IsClosed W ∧
      ∀ U ∈ 𝓝 (1 : X), IsCompact {f : X →ₜ* Circle | MapsTo f U W} := by
  obtain ⟨V, hV, hVo⟩ := circle_basis
  obtain ⟨W, hWo, hWV, hWc⟩ := local_compact_nhds (hVo.mem_of_mem (i := 0) trivial)
  refine ⟨W, hWo, hWc.isClosed, fun U hU => ?_⟩
  have h := equicontinuous_of_equicontinuousAt_one _ (equicontinuousAt_polar hV hVo hU)
  let S1 : Set (X →* Circle) := {f | Set.MapsTo f U W}
  let S2 : Set (X →ₜ* Circle) := {f | Set.MapsTo f U W}
  let S3 : Set C(X, Circle) := (↑) '' S2
  let S4 : Set (X → Circle) := (↑) '' S3
  replace h : Equicontinuous ((↑) : S1 → X → Circle) :=
    h.comp (Subtype.map _root_.id fun f hf ↦ hf.mono_right hWV)
  have hS4 : S4 = (↑) '' S1 := by
    ext
    constructor
    · rintro ⟨-, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, h.continuous ⟨f, hf⟩⟩, ⟨⟨f, h.continuous ⟨f, hf⟩⟩, hf, rfl⟩, rfl⟩
  replace h : Equicontinuous ((↑) : S3 → X → Circle) := by
    rw [equicontinuous_iff_range, ← Set.image_eq_range] at h ⊢
    rwa [← hS4] at h
  replace hS4 : S4 = Set.pi U (fun _ ↦ W) ∩
      Set.range ((↑) : (X →* Circle) → (X → Circle)) := by
    simp_rw [hS4, Set.ext_iff, Set.mem_image, S1, Set.mem_ofPred_eq]
    exact fun f ↦ ⟨fun ⟨g, hg, hf⟩ ↦ hf ▸ ⟨hg, g, rfl⟩, fun ⟨hg, g, hf⟩ ↦ ⟨g, hf ▸ hg, hf⟩⟩
  replace hS4 : IsClosed S4 :=
    hS4.symm ▸ (isClosed_set_pi (fun _ _ ↦ hWc.isClosed)).inter
      (MonoidHom.isClosed_range_coe X Circle)
  exact (ContinuousMonoidHom.isInducing_toContinuousMap X Circle).isCompact_iff.mpr
    (ArzelaAscoli.isCompact_of_equicontinuous S3 hS4.isCompact h)

/-- Finite sets shrinking to `x` form, together with `x`, a compact set. -/
theorem isCompact_insert_iUnion {X : Type*} [TopologicalSpace X] {x : X} {B : ℕ → Set X}
    (hB : (𝓝 x).HasAntitoneBasis B) {E : ℕ → Set X} (hf : ∀ n, (E n).Finite)
    (hE : ∀ n, E n ⊆ B n) : IsCompact (insert x (⋃ n, E n)) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  by_cases h : (u : Filter X) ≤ 𝓝 x
  · exact ⟨x, mem_insert _ _, h⟩
  have hex : ∃ n, B n ∉ (u : Filter X) := by
    by_contra hc
    apply h
    intro s hs
    obtain ⟨i, hi⟩ := hB.mem_iff.1 hs
    exact mem_of_superset (by_contra fun hn => hc ⟨i, hn⟩) hi
  obtain ⟨n, hn⟩ := hex
  have hQ : (⋃ m ∈ Iio n, E m) ∈ (u : Filter X) := by
    have h1 : (B n)ᶜ ∈ (u : Filter X) := Ultrafilter.compl_mem_iff_notMem.2 hn
    filter_upwards [le_principal_iff.1 hu, h1] with y hy hyn
    rcases hy with hy | hy
    · exact (hyn (hy ▸ mem_of_mem_nhds (hB.mem n))).elim
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      refine mem_iUnion₂.2 ⟨m, ?_, hm⟩
      by_contra hmn
      exact hyn (hB.antitone (not_lt.1 hmn) (hE m hm))
  have hfin : IsCompact (⋃ m ∈ Iio n, E m) :=
    ((finite_Iio n).biUnion fun m _ => hf m).isCompact
  obtain ⟨y, hy, hle⟩ := isCompact_iff_ultrafilter_le_nhds.1 hfin u (le_principal_iff.2 hQ)
  obtain ⟨m, _, hm⟩ := mem_iUnion₂.1 hy
  exact ⟨y, Or.inr (mem_iUnion.2 ⟨m, hm⟩), hle⟩

/-- Banach-Dieudonne for the dual of a first countable group: a set containing `1` whose trace
on every compact set is relatively open is a neighbourhood of `1`. -/
theorem mem_nhds_one_of_polar {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [FirstCountableTopology X] {S : Set (X →ₜ* Circle)} {W : Set Circle}
    (hW : W ∈ 𝓝 1) (hWc : IsClosed W)
    (hcomp : ∀ U ∈ 𝓝 (1 : X), IsCompact {f : X →ₜ* Circle | MapsTo f U W}) (h1 : 1 ∈ S)
    (hS : ∀ U ∈ 𝓝 (1 : X), ∃ O, IsOpen O ∧
      {f : X →ₜ* Circle | MapsTo f U W} ∩ O = {f : X →ₜ* Circle | MapsTo f U W} ∩ S) :
    S ∈ 𝓝 1 := by
  obtain ⟨B, hB⟩ := (𝓝 (1 : X)).exists_antitone_basis
  let Q : Set X → Set (X →ₜ* Circle) := fun A => {f | MapsTo f A W}
  have hev : ∀ a : X, IsClosed ((fun f : X →ₜ* Circle => f a) ⁻¹' W) :=
    fun a => hWc.preimage (continuous_eval_const a)
  have hQc : ∀ A, IsClosed (Q A) := by
    intro A
    have : Q A = ⋂ a ∈ A, (fun f : X →ₜ* Circle => f a) ⁻¹' W := by
      ext f
      simp [Q, MapsTo]
    rw [this]
    exact isClosed_biInter fun a _ => hev a
  have hQB : ∀ n, IsCompact (Q (B n)) := fun n => hcomp _ (hB.mem n)
  obtain ⟨O, hO, hOS⟩ := hS (B 0) (hB.mem 0)
  have h1Q : (1 : X →ₜ* Circle) ∈ Q (B 0) := fun _ _ => mem_of_mem_nhds hW
  have h1O : (1 : X →ₜ* Circle) ∈ O := by
    have : (1 : X →ₜ* Circle) ∈ Q (B 0) ∩ O := by
      rw [hOS]
      exact ⟨h1Q, h1⟩
    exact this.2
  obtain ⟨N, hN, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds h1O)
  have step : ∀ (n : ℕ) (A : Set X), ∃ F : Set X, F.Finite ∧ F ⊆ B n ∧
      (N ∩ Q A ∩ Q (B n) ⊆ S → N ∩ Q (A ∪ F) ∩ Q (B (n + 1)) ⊆ S) := by
    intro n A
    by_cases h : N ∩ Q A ∩ Q (B n) ⊆ S
    swap
    · exact ⟨∅, finite_empty, empty_subset _, fun h' => (h h').elim⟩
    obtain ⟨O, hO, hOS⟩ := hS (B (n + 1)) (hB.mem _)
    have hK : IsCompact (Q (B (n + 1)) ∩ (N ∩ Q A ∩ Oᶜ)) :=
      (hQB _).inter_right ((hNc.inter (hQc A)).inter hO.isClosed_compl)
    obtain ⟨u, hu⟩ := hK.elim_finite_subfamily_closed
      (fun b : B n => (fun f : X →ₜ* Circle => f (b : X)) ⁻¹' W) (fun b => hev b) (by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro f ⟨⟨hf1, ⟨hfN, hfA⟩, hfO⟩, hf2⟩
        have hfS : f ∈ S := h ⟨⟨hfN, hfA⟩, fun b hb => mem_iInter.1 hf2 ⟨b, hb⟩⟩
        have : f ∈ Q (B (n + 1)) ∩ O := by
          rw [hOS]
          exact ⟨hf1, hfS⟩
        exact hfO this.2)
    refine ⟨Subtype.val '' (u : Set (B n)), u.finite_toSet.image _, ?_, ?_⟩
    · rintro _ ⟨b, _, rfl⟩
      exact b.2
    · rintro _ f ⟨⟨hfN, hfA⟩, hfB⟩
      by_contra hfS
      have hfO : f ∉ O := by
        intro hfO
        have : f ∈ Q (B (n + 1)) ∩ S := by
          rw [← hOS]
          exact ⟨hfB, hfO⟩
        exact hfS this.2
      have : f ∈ (∅ : Set (X →ₜ* Circle)) := by
        rw [← hu]
        exact ⟨⟨hfB, ⟨hfN, fun a ha => hfA (Or.inl ha)⟩, hfO⟩,
          mem_iInter₂.2 fun b hb => hfA (Or.inr ⟨b, hb, rfl⟩)⟩
      exact this
  choose F hF1 hF2 hF3 using step
  let A : ℕ → Set X := fun n => Nat.rec ∅ (fun n A => A ∪ F n A) n
  have hAs : ∀ n, A (n + 1) = A n ∪ F n (A n) := fun _ => rfl
  have good : ∀ n, N ∩ Q (A n) ∩ Q (B n) ⊆ S := by
    intro n
    induction n with
    | zero =>
      rintro f ⟨⟨hfN, _⟩, hfB⟩
      have : f ∈ Q (B 0) ∩ S := by
        rw [← hOS]
        exact ⟨hfB, hNO hfN⟩
      exact this.2
    | succ n ih =>
      rw [hAs]
      exact hF3 n (A n) ih
  let K : Set X := insert 1 (⋃ n, F n (A n))
  have hK : IsCompact K :=
    isCompact_insert_iUnion hB (fun n => hF1 n (A n)) (fun n => hF2 n (A n))
  have hAK : ∀ n, A n ⊆ K := by
    intro n
    induction n with
    | zero => exact empty_subset _
    | succ n ih =>
      rw [hAs]
      exact union_subset ih fun x hx => Or.inr (mem_iUnion.2 ⟨n, hx⟩)
  have hnb : Q K ∈ 𝓝 (1 : X →ₜ* Circle) := by
    have ho : IsOpen {f : X →ₜ* Circle | MapsTo f K (interior W)} :=
      isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_interior)
    exact mem_of_superset (ho.mem_nhds fun _ _ => mem_interior_iff_mem_nhds.2 hW)
      fun f hf => MapsTo.mono_right hf interior_subset
  filter_upwards [hN, hnb] with f hfN hfK
  have hfW : f ⁻¹' W ∈ 𝓝 (1 : X) :=
    (map_continuous f).continuousAt.preimage_mem_nhds (by rw [map_one]; exact hW)
  obtain ⟨n, hn⟩ := hB.mem_iff.1 hfW
  exact good n ⟨⟨hfN, fun a ha => hfK (hAK n ha)⟩, hn⟩

/-- Every point of the circle has a real representative of the same size. -/
theorem exists_rep (y : AddCircle (1 : ℝ)) :
    ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = y ∧ |t| = ‖y‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨t - round t, ?_, (UnitAddCircle.norm_eq (x := t)).symm⟩
  have h0 : (((round t : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round t, by simp⟩
  rw [AddCircle.coe_sub, h0, sub_zero]

theorem norm_three_nsmul (y : AddCircle (1 : ℝ)) (hy : ‖y‖ ≤ 1 / 6) :
    ‖3 • y‖ = 3 * ‖y‖ := by
  obtain ⟨t, rfl, ht⟩ := exists_rep y
  have h3 : 3 • (t : AddCircle (1 : ℝ)) = ((3 * t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul]
    simp
  have ha : |3 * t| = 3 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [h3, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2, ha, ht]
  rw [ha, ht, abs_one]
  linarith

theorem eq_zero_of_tripling (x : AddCircle (1 : ℝ))
    (hx : ∀ n : ℕ, ‖3 ^ n • x‖ ≤ 1 / 12) : x = 0 := by
  have hn : ∀ n : ℕ, ‖3 ^ n • x‖ = 3 ^ n * ‖x‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 3 ^ (n + 1) • x = 3 • (3 ^ n • x) := by rw [smul_smul, pow_succ']
      rw [h1, norm_three_nsmul _ ((hx n).trans (by norm_num)), ih, pow_succ']
      ring
  by_contra hne
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hne
  obtain ⟨n, hlt⟩ := pow_unbounded_of_one_lt (1 / ‖x‖) (by norm_num : (1 : ℝ) < 3)
  have h1 : 1 < 3 ^ n * ‖x‖ := (div_lt_iff₀ hpos).1 hlt
  have h2 := hx n
  rw [hn n] at h2
  linarith

theorem exists_tripling_eq_zero (x : AddCircle (1 : ℝ))
    (hx : Filter.Tendsto (fun n : ℕ => 3 ^ n • x) Filter.atTop (nhds 0)) :
    ∃ n : ℕ, 3 ^ n • x = 0 := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, ‖3 ^ n • x‖ < 1 / 12 := by
    have h2 := hx.norm
    rw [norm_zero] at h2
    exact h2.eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  refine ⟨N, eq_zero_of_tripling _ fun n => ?_⟩
  rw [smul_smul, ← pow_add]
  exact (hN (n + N) (Nat.le_add_left N n)).le

theorem rep_add {a b c : ℝ}
    (h : (c : AddCircle (1 : ℝ)) = (a : AddCircle (1 : ℝ)) + (b : AddCircle (1 : ℝ)))
    (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) (hc : |c| ≤ 1 / 4) : c = a + b := by
  have h0 : ((c - (a + b) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  rw [zsmul_eq_mul, mul_one] at hn
  rw [abs_le] at ha hb hc
  have h1 : (n : ℝ) < 1 := by linarith [ha.1, hb.1, hc.2]
  have h2 : (-1 : ℝ) < n := by linarith [ha.2, hb.2, hc.1]
  have h3 : n < 1 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  have h5 : n = 0 := by omega
  rw [h5, Int.cast_zero] at hn
  linarith

/-- A character that is at most `1/4` on a ball lifts to a bounded linear functional. -/
theorem exists_lift {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (h : V →+ AddCircle (1 : ℝ)) (ε : ℝ) (hε : 0 < ε)
    (hh : ∀ v : V, ‖v‖ < ε → ‖h v‖ ≤ 1 / 4) :
    ∃ l : V →L[ℝ] ℝ, (∀ v, h v = ((l v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∀ v, |l v| ≤ ‖v‖ / (4 * ε) := by
  choose r hr hr' using exists_rep
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ v, f v = r (h v) := ⟨_, fun _ => rfl⟩
  have hfc : ∀ v, ((f v : ℝ) : AddCircle (1 : ℝ)) = h v := fun v => by rw [hf, hr]
  have hfb : ∀ v, ‖v‖ < ε → |f v| ≤ 1 / 4 := fun v hv => by
    rw [hf, hr']
    exact hh v hv
  have hadd : ∀ v w, ‖v‖ < ε → ‖w‖ < ε → ‖v + w‖ < ε → f (v + w) = f v + f w :=
    fun v w hv hw hvw =>
      rep_add (by rw [hfc, hfc, hfc, map_add]) (hfb v hv) (hfb w hw) (hfb _ hvw)
  have hnorm : ∀ (k : ℕ) (w : V), ‖(k : ℝ) • w‖ = k * ‖w‖ := fun k w => by
    rw [norm_smul, Real.norm_natCast]
  have hmul : ∀ (k : ℕ) (w : V), ‖(k : ℝ) • w‖ < ε → f ((k : ℝ) • w) = k * f w := by
    intro k w
    induction k with
    | zero =>
      intro _
      have h0 : ‖(0 : V)‖ < ε := by rwa [norm_zero]
      have h1 := hadd 0 0 h0 h0 (by rwa [add_zero])
      rw [add_zero] at h1
      rw [Nat.cast_zero, zero_smul, zero_mul]
      linarith
    | succ k ih =>
      intro hk
      have hk' := hk
      rw [hnorm, Nat.cast_add, Nat.cast_one] at hk'
      have hw := norm_nonneg w
      have hkw : 0 ≤ (k : ℝ) * ‖w‖ := by positivity
      have h1 : ‖(k : ℝ) • w‖ < ε := by
        rw [hnorm]
        linarith
      have h2 : ‖w‖ < ε := by linarith
      have h3 : ((k + 1 : ℕ) : ℝ) • w = (k : ℝ) • w + w := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [h3] at hk ⊢
      rw [hadd _ _ h1 h2 hk, ih h1, Nat.cast_add, Nat.cast_one]
      ring
  have hpos : ∀ (n : ℕ) (v : V), ‖v‖ < ε * n → (0 : ℝ) < n := fun n v hv =>
    (mul_pos_iff_of_pos_left hε).1 (lt_of_le_of_lt (norm_nonneg v) hv)
  have hball : ∀ (n : ℕ) (v : V), ‖v‖ < ε * n → ‖(n : ℝ)⁻¹ • v‖ < ε := by
    intro n v hv
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ (hpos n v hv), mul_comm]
    exact hv
  have hwd : ∀ (m n : ℕ) (v : V), ‖v‖ < ε * m → ‖v‖ < ε * n →
      (m : ℝ) * f ((m : ℝ)⁻¹ • v) = n * f ((n : ℝ)⁻¹ • v) := by
    intro m n v hm hn
    have hm0 := (hpos m v hm).ne'
    have hn0 := (hpos n v hn).ne'
    have e1 : (m : ℝ)⁻¹ • v = (n : ℝ) • (((m : ℝ) * n)⁻¹ • v) := by
      rw [smul_smul]
      congr 1
      field_simp
    have e2 : (n : ℝ)⁻¹ • v = (m : ℝ) • (((m : ℝ) * n)⁻¹ • v) := by
      rw [smul_smul]
      congr 1
      field_simp
    have b1 := hball m v hm
    have b2 := hball n v hn
    rw [e1] at b1
    rw [e2] at b2
    rw [e1, e2, hmul _ _ b1, hmul _ _ b2]
    ring
  have hex : ∀ t : ℝ, ∃ n : ℕ, t < ε * n := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / ε)
    exact ⟨n, by rwa [div_lt_iff₀ hε, mul_comm] at hn⟩
  choose N hN using fun v : V => hex ‖v‖
  obtain ⟨L, hL⟩ : ∃ L : V → ℝ, ∀ (n : ℕ) (v : V), ‖v‖ < ε * n →
      L v = n * f ((n : ℝ)⁻¹ • v) :=
    ⟨fun v => N v * f ((N v : ℝ)⁻¹ • v), fun n v hv => hwd _ _ v (hN v) hv⟩
  have hLadd : ∀ v w, L (v + w) = L v + L w := by
    intro v w
    obtain ⟨n, hn⟩ := hex (‖v‖ + ‖w‖)
    have hv : ‖v‖ < ε * n := by linarith [norm_nonneg w]
    have hw : ‖w‖ < ε * n := by linarith [norm_nonneg v]
    have hvw : ‖v + w‖ < ε * n := lt_of_le_of_lt (norm_add_le v w) hn
    have b := hball n _ hvw
    rw [hL n _ hvw, hL n _ hv, hL n _ hw]
    rw [smul_add] at b ⊢
    rw [hadd _ _ (hball n v hv) (hball n w hw) b]
    ring
  have hLc : ∀ v, h v = ((L v : ℝ) : AddCircle (1 : ℝ)) := by
    intro v
    have hv := hN v
    have hn0 := (hpos _ v hv).ne'
    rw [hL _ v hv, ← nsmul_eq_mul, AddCircle.coe_nsmul, hfc, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn0]
  have hLb : ∀ v, ‖v‖ < ε → |L v| ≤ 1 / 4 := by
    intro v hv
    have h1 := hL 1 v (by simpa using hv)
    rw [Nat.cast_one, inv_one, one_smul, one_mul] at h1
    rw [h1]
    exact hfb v hv
  let A : V →+ ℝ := AddMonoidHom.mk' L hLadd
  have hA : ∀ v, A v = L v := fun _ => rfl
  have hcont : Continuous A := by
    refine continuous_of_continuousAt_zero A ?_
    rw [Metric.continuousAt_iff]
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
    refine ⟨ε / n, by positivity, fun {v} hv => ?_⟩
    rw [dist_zero_right, lt_div_iff₀ hn0] at hv
    have h1 : ‖(n : ℝ) • v‖ < ε := by
      rw [hnorm, mul_comm]
      exact hv
    have h2 : A ((n : ℝ) • v) = n * A v := by
      rw [Nat.cast_smul_eq_nsmul ℝ, map_nsmul, nsmul_eq_mul]
    have h3 := hLb _ h1
    rw [← hA, h2, abs_mul, abs_of_pos hn0] at h3
    rw [map_zero, dist_zero_right, Real.norm_eq_abs]
    have h4 : 1 < n * δ := (div_lt_iff₀ hδ).1 hn
    by_contra hc
    have h5 := mul_le_mul_of_nonneg_left (not_lt.1 hc) hn0.le
    linarith
  refine ⟨A.toRealLinearMap hcont, hLc, fun v => ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have h4 : 0 < 4 * ε := by positivity
  have hs : ‖v‖ < a * (4 * ε) := (div_lt_iff₀ h4).1 ha
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hc : 0 < (4 * a)⁻¹ := by positivity
  have h1 : ‖(4 * a)⁻¹ • v‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have h2 : |(A.toRealLinearMap hcont) ((4 * a)⁻¹ • v)| ≤ 1 / 4 := hLb _ h1
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc, inv_mul_le_iff₀ (by positivity)] at h2
  linarith

section Reduction

variable {H : Type*} [CommGroup H] [TopologicalSpace H]

theorem continuous_eval_point (x : H) : Continuous fun φ : PontryaginDual H => φ x :=
  (ContinuousMonoidHom.instContinuousEvalConst H Circle).continuous_eval_const x

/-- Evaluation at `x`, as an element of the bidual. -/
noncomputable def evalAt (x : H) : PontryaginDual (PontryaginDual H) :=
  ({ toFun := fun φ => φ x
     map_one' := rfl
     map_mul' := fun _ _ => rfl
     continuous_toFun := continuous_eval_point x } : PontryaginDual H →ₜ* Circle)

@[simp]
theorem evalAt_apply (x : H) (φ : PontryaginDual H) : evalAt x φ = φ x := rfl

theorem not_main_of_witness (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace.MetrizableSpace G]
    (Φ : PontryaginDual (PontryaginDual (PontryaginDual G)))
    (hΦ : ∀ g : G, Φ (evalAt g) = 1) (hne : Φ ≠ 1) :
    ¬ (∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace.MetrizableSpace G],
      ∃ e : ContinuousMulEquiv (PontryaginDual G)
          (PontryaginDual (PontryaginDual (PontryaginDual G))),
        ∀ (x : PontryaginDual G) (φ : PontryaginDual (PontryaginDual G)), e x φ = φ x) := by
  intro h
  obtain ⟨e, he⟩ := h G
  obtain ⟨x, rfl⟩ := e.surjective Φ
  have hx : x = 1 := PontryaginDual.ext fun g => (he x (evalAt g)).symm.trans (hΦ g)
  exact hne (by rw [hx, map_one])

end Reduction


/-! ### The circle -/

abbrev T : Type := AddCircle (1 : ℝ)

/-- The isomorphism `ℝ/ℤ → 𝕋`. -/
noncomputable def c : T → Circle := AddCircle.toCircle

theorem c_add (x y : T) : c (x + y) = c x * c y := AddCircle.toCircle_add x y
theorem c_zero : c 0 = 1 := AddCircle.toCircle_zero
theorem c_neg (x : T) : c (-x) = (c x)⁻¹ := AddCircle.toCircle_neg x
theorem c_inj : Function.Injective c := AddCircle.injective_toCircle one_ne_zero
theorem continuous_c : Continuous c := AddCircle.continuous_toCircle
theorem c_surj : Function.Surjective c := fun z =>
  ⟨(AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm z, by
    unfold c
    rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0), Homeomorph.apply_symm_apply]⟩

theorem coe_int (z : ℤ) : (((z : ℤ) : ℝ) : T) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨z, by simp⟩

theorem c_eq_one_iff (x : ℝ) : c (x : T) = 1 ↔ ∃ z : ℤ, x = z := by
  rw [← c_zero, c_inj.eq_iff, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← hn]; simp⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; simp⟩

/-- `c '' {‖x‖ < ε}` is a neighbourhood of `1`. -/
theorem image_ball_mem (ε : ℝ) (hε : 0 < ε) : {z : Circle | ∃ x : T, c x = z ∧ ‖x‖ < ε} ∈ 𝓝 (1 : Circle) := by
  have h1 : ∀ z, c ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm z) = z := fun z => by
    unfold c
    rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0), Homeomorph.apply_symm_apply]
  have h0 : (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm 1 = 0 :=
    c_inj (by rw [h1, c_zero])
  have h2 : Tendsto (fun z => ‖(AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm z‖)
      (𝓝 1) (𝓝 0) := by
    have := ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.norm).tendsto 1
    rwa [h0, norm_zero] at this
  filter_upwards [h2.eventually_lt_const hε] with z hz
  exact ⟨_, h1 z, hz⟩

/-! ### The group -/

/-- The steps `1, 2, 6, 18, ...`. -/
def u : ℕ → ℕ
  | 0 => 1
  | (i + 1) => 2 * 3 ^ i

theorem u_zero : u 0 = 1 := rfl
theorem u_succ (i : ℕ) : u (i + 1) = 2 * 3 ^ i := rfl

/-- `f` is periodic with period `3 ^ k`. -/
def Per (k : ℕ) (f : ℤ → ℝ) : Prop := ∀ n, f (n + 3 ^ k) = f n

theorem Per.add_mul {k : ℕ} {f : ℤ → ℝ} (hf : Per k f) (n m : ℤ) : f (n + 3 ^ k * m) = f n := by
  have h := Function.Periodic.int_mul (f := f) (c := (3 : ℤ) ^ k) hf m n
  rwa [mul_comm]

theorem Per.mono {k l : ℕ} (h : k ≤ l) {f : ℤ → ℝ} (hf : Per k f) : Per l f := by
  intro n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hf.add_mul n _

theorem Per.add {k : ℕ} {f g : ℤ → ℝ} (hf : Per k f) (hg : Per k g) : Per k (f + g) := fun n => by
  rw [Pi.add_apply, Pi.add_apply, hf, hg]

theorem Per.exists_bound {k : ℕ} {f : ℤ → ℝ} (hf : Per k f) : ∃ C, ∀ n, |f n| ≤ C := by
  refine ⟨∑ m ∈ Finset.Ico (0 : ℤ) (3 ^ k), |f m|, fun n => ?_⟩
  have h1 : f n = f (n % 3 ^ k) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n (3 ^ k)]
    exact hf.add_mul _ _
  rw [h1]
  have hp : (0 : ℤ) < 3 ^ k := by positivity
  exact Finset.single_le_sum (f := fun m => |f m|) (fun m _ => abs_nonneg _)
    (Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩)

/-- The increments of `f` along the steps. -/
def dd (f : ℤ → ℝ) (q : ℕ × ℤ) : ℝ := f (q.2 + u q.1) - f q.2

abbrev BR : Type := BoundedContinuousFunction (ℕ × ℤ) ℝ
abbrev BT : Type := BoundedContinuousFunction (ℕ × ℤ) T

/-- The increment functions, with real values. -/
def VS : Submodule ℝ BR where
  carrier := {F | ∃ f k, Per k f ∧ ∀ q, F q = dd f q}
  zero_mem' := ⟨0, 0, fun _ => rfl, fun q => by simp [dd]⟩
  add_mem' := by
    rintro F F' ⟨f, k, hf, hF⟩ ⟨f', k', hf', hF'⟩
    refine ⟨f + f', max k k', (hf.mono (le_max_left _ _)).add (hf'.mono (le_max_right _ _)),
      fun q => ?_⟩
    rw [BoundedContinuousFunction.add_apply, hF, hF']
    simp only [dd, Pi.add_apply]
    ring
  smul_mem' := by
    rintro a F ⟨f, k, hf, hF⟩
    refine ⟨a • f, k, fun n => by simp only [Pi.smul_apply, hf n], fun q => ?_⟩
    rw [BoundedContinuousFunction.smul_apply, hF]
    simp only [dd, Pi.smul_apply, smul_eq_mul]
    ring

/-- The increment functions modulo `1`: the counterexample group, written additively. -/
def G0 : AddSubgroup BT where
  carrier := {F | ∃ f k, Per k f ∧ ∀ q, F q = ((dd f q : ℝ) : T)}
  zero_mem' := ⟨0, 0, fun _ => rfl, fun q => by simp [dd]⟩
  add_mem' := by
    rintro F F' ⟨f, k, hf, hF⟩ ⟨f', k', hf', hF'⟩
    refine ⟨f + f', max k k', (hf.mono (le_max_left _ _)).add (hf'.mono (le_max_right _ _)),
      fun q => ?_⟩
    rw [BoundedContinuousFunction.add_apply, hF, hF', ← AddCircle.coe_add]
    congr 1
    simp only [dd, Pi.add_apply]
    ring
  neg_mem' := by
    rintro F ⟨f, k, hf, hF⟩
    refine ⟨-f, k, fun n => by simp only [Pi.neg_apply, hf n], fun q => ?_⟩
    rw [BoundedContinuousFunction.neg_apply, hF, ← AddCircle.coe_neg]
    congr 1
    simp only [dd, Pi.neg_apply]
    ring

abbrev G : Type := Multiplicative G0

/-- The dual of `G`. -/
abbrev H : Type := PontryaginDual G

noncomputable instance : CommGroup G := inferInstance
instance : IsTopologicalGroup G := inferInstance
instance : TopologicalSpace.MetrizableSpace G := inferInstanceAs (TopologicalSpace.MetrizableSpace G0)

/-- The real increment function of a periodic function. -/
noncomputable def mkR (f : ℤ → ℝ) (hf : ∃ k, Per k f) : VS :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (dd f) continuous_of_discreteTopology
    (2 * hf.choose_spec.exists_bound.choose) (fun q => by
      have h := hf.choose_spec.exists_bound.choose_spec
      have h1 := h (q.2 + u q.1)
      have h2 := h q.2
      have h3 := norm_sub_le (f (q.2 + u q.1)) (f q.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs (f (q.2 + u q.1)), Real.norm_eq_abs (f q.2)] at h3
      unfold dd
      rw [Real.norm_eq_abs]
      linarith), f, hf.choose, hf.choose_spec, fun _ => rfl⟩

theorem mkR_apply (f : ℤ → ℝ) (hf : ∃ k, Per k f) (q : ℕ × ℤ) : (mkR f hf).1 q = dd f q := rfl

/-- The element of `G` given by a periodic function. -/
noncomputable def mk (f : ℤ → ℝ) (hf : ∃ k, Per k f) : G :=
  Multiplicative.ofAdd ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q => ((dd f q : ℝ) : T)) continuous_of_discreteTopology (1 / 2) (fun q => by
      simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := ((dd f q : ℝ) : T)) one_ne_zero),
    f, hf.choose, hf.choose_spec, fun _ => rfl⟩

theorem mk_apply (f : ℤ → ℝ) (hf : ∃ k, Per k f) (q : ℕ × ℤ) :
    (Multiplicative.toAdd (mk f hf)).1 q = ((dd f q : ℝ) : T) := rfl

theorem G_ext {g g' : G} (h : ∀ q, (Multiplicative.toAdd g).1 q = (Multiplicative.toAdd g').1 q) :
    g = g' := by
  apply Multiplicative.toAdd.injective
  exact Subtype.ext (BoundedContinuousFunction.ext h)

theorem mk_surj (g : G) : ∃ f hf, g = mk f hf := by
  obtain ⟨f, k, hf, hF⟩ := (Multiplicative.toAdd g).2
  exact ⟨f, ⟨k, hf⟩, G_ext hF⟩

theorem mk_mul (f f' : ℤ → ℝ) (hf hf') (hff : ∃ k, Per k (f + f')) :
    mk (f + f') hff = mk f hf * mk f' hf' := by
  refine G_ext fun q => ?_
  rw [toAdd_mul, AddSubgroup.coe_add, BoundedContinuousFunction.add_apply, mk_apply, mk_apply,
    mk_apply, ← AddCircle.coe_add]
  congr 1
  simp only [dd, Pi.add_apply]
  ring

/-- Integer valued functions give the trivial element. -/
theorem mk_eq_one (f : ℤ → ℝ) (hf) (h : ∀ n, ∃ z : ℤ, f n = z) : mk f hf = 1 := by
  refine G_ext fun q => ?_
  rw [mk_apply]
  show _ = (0 : T)
  obtain ⟨a, ha⟩ := h (q.2 + u q.1)
  obtain ⟨b, hb⟩ := h q.2
  unfold dd
  rw [ha, hb, ← Int.cast_sub]
  exact coe_int _

/-- The norm on `G`. -/
noncomputable def nG (g : G) : ℝ := ‖Multiplicative.toAdd g‖

theorem nG_ball_mem (ε : ℝ) (hε : 0 < ε) : {g : G | nG g < ε} ∈ 𝓝 (1 : G) := by
  have h : {x : G0 | ‖x‖ < ε} ∈ 𝓝 (0 : G0) := by
    have := Metric.ball_mem_nhds (0 : G0) hε
    rwa [show Metric.ball (0 : G0) ε = {x : G0 | ‖x‖ < ε} by ext; simp] at this
  exact h

theorem exists_nG_ball {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : ∃ ε > 0, ∀ g, nG g < ε → g ∈ U := by
  have h : (Multiplicative.ofAdd ⁻¹' U : Set G0) ∈ 𝓝 (0 : G0) := hU
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨ε, hε, fun g hg => h (show Multiplicative.toAdd g ∈ Metric.ball (0 : G0) ε by
    rw [mem_ball_zero_iff]; exact hg)⟩

theorem norm_apply_le (g : G) (q : ℕ × ℤ) : ‖(Multiplicative.toAdd g).1 q‖ ≤ nG g :=
  BoundedContinuousFunction.norm_coe_le_norm (Multiplicative.toAdd g).1 q

/-- The generating characters `g ↦ g (n + u i) - g n`. -/
noncomputable def ev (i : ℕ) (n : ℤ) : H :=
  ({ toFun := fun g => c ((Multiplicative.toAdd g).1 (i, n))
     map_one' := c_zero
     map_mul' := fun a b => c_add _ _
     continuous_toFun := continuous_c.comp
      ((continuous_eval_const (F := BT) (i, n)).comp
        (continuous_subtype_val.comp continuous_toAdd)) } : G →ₜ* Circle)

theorem ev_apply (i : ℕ) (n : ℤ) (g : G) : ev i n g = c ((Multiplicative.toAdd g).1 (i, n)) := rfl

theorem ev_mk (i : ℕ) (n : ℤ) (f hf) : ev i n (mk f hf) = c ((f (n + u i) - f n : ℝ) : T) := rfl

/-- A good closed neighbourhood of `1` in the circle. -/
theorem exists_W : ∃ W : Set Circle, W ∈ 𝓝 1 ∧ IsClosed W ∧
    (∀ z ∈ W, ∃ x : T, c x = z ∧ ‖x‖ ≤ 1 / 4) ∧
    ∀ U ∈ 𝓝 (1 : G), IsCompact {f : H | MapsTo f U W} := by
  obtain ⟨W, hW, hWc, hcomp⟩ := exists_isCompact_polar G
  obtain ⟨W', hW', hWc', hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hW (image_ball_mem (1 / 4) (by norm_num)))
  refine ⟨W', hW', hWc', fun z hz => ?_, fun U hU => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := (hsub hz).2
    exact ⟨x, hx, hx'.le⟩
  · have hcl : IsClosed {f : G →ₜ* Circle | MapsTo f U W'} := by
      have : {f : G →ₜ* Circle | MapsTo f U W'} = ⋂ a ∈ U, (fun f : G →ₜ* Circle => f a) ⁻¹' W' := by
        ext f
        simp [MapsTo]
      rw [this]
      exact isClosed_biInter fun a _ => hWc'.preimage (continuous_eval_const a)
    exact (hcomp U hU).of_isClosed_subset hcl fun f hf => MapsTo.mono_right hf fun z hz => (hsub hz).1

theorem per_cast (k : ℕ) (φ : ZMod (3 ^ k) → ℝ) : ∃ k', Per k' fun n : ℤ => φ (n : ZMod (3 ^ k)) :=
  ⟨k, fun n => by
    have : (((3 : ℤ) ^ k : ℤ) : ZMod (3 ^ k)) = 0 := by
      have h := ZMod.natCast_self (3 ^ k)
      push_cast at h ⊢
      exact h
    show φ ((n + 3 ^ k : ℤ) : ZMod (3 ^ k)) = φ (n : ZMod (3 ^ k))
    rw [Int.cast_add, this, add_zero]⟩

theorem exists_hom {V : Type*} [AddCommGroup V] (φ : V → Circle) (hφ : ∀ a b, φ (a + b) = φ a * φ b) :
    ∃ h' : V →+ T, ∀ F, c (h' F) = φ F := by
  choose r hr using c_surj
  exact ⟨AddMonoidHom.mk' (fun F => r (φ F)) fun F F' =>
    c_inj (by rw [hr, c_add, hr, hr, hφ]), fun F => hr _⟩

/-- A small character of a seminormed space lifts to a bounded real functional. -/
theorem lift_semi {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) (h0 : N 0 = 0)
    (hadd : ∀ v w, N (v + w) ≤ N v + N w) (hsmul : ∀ (a : ℝ) v, N (a • v) = |a| * N v)
    (ψ : V → Circle) (hψ : ∀ v w, ψ (v + w) = ψ v * ψ w) (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ v, N v < ε → ∃ x : T, c x = ψ v ∧ ‖x‖ ≤ 1 / 4) :
    ∃ l : V →ₗ[ℝ] ℝ, (∀ v, ψ v = c ((l v : ℝ) : T)) ∧ ∀ v, |l v| ≤ N v / (4 * ε) := by
  let p : AddGroupSeminorm V :=
    { toFun := N, map_zero' := h0, add_le' := hadd,
      neg' := fun v => by rw [← neg_one_smul ℝ v, hsmul]; simp }
  letI : SeminormedAddCommGroup V := p.toSeminormedAddCommGroup
  letI : NormedSpace ℝ V := { norm_smul_le := fun a v => (hsmul a v).le }
  obtain ⟨h', hh'⟩ := exists_hom ψ hψ
  obtain ⟨l, hl, hlb⟩ := exists_lift h' ε hε fun v hv => by
    obtain ⟨x, hx, hx'⟩ := hs v hv
    have : h' v = x := c_inj (by rw [hx, hh'])
    rwa [this]
  exact ⟨l.toLinearMap, fun v => by rw [← hh', hl]; rfl, hlb⟩

/-- Increments of functions of level `k`, as a linear map. -/
noncomputable def DL (k : ℕ) : (ZMod (3 ^ k) → ℝ) →ₗ[ℝ] VS where
  toFun φ := mkR (fun n : ℤ => φ (n : ZMod (3 ^ k))) (per_cast k φ)
  map_add' φ ψ := Subtype.ext (BoundedContinuousFunction.ext fun q => by
    rw [Submodule.coe_add, BoundedContinuousFunction.add_apply, mkR_apply, mkR_apply, mkR_apply]
    simp only [dd, Pi.add_apply]
    ring)
  map_smul' a φ := Subtype.ext (BoundedContinuousFunction.ext fun q => by
    rw [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, mkR_apply, mkR_apply]
    simp only [dd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring)

theorem DL_apply (k : ℕ) (φ : ZMod (3 ^ k) → ℝ) (q : ℕ × ℤ) :
    (DL k φ).1 q = φ ((q.2 : ZMod (3 ^ k)) + (u q.1 : ZMod (3 ^ k))) - φ (q.2 : ZMod (3 ^ k)) := by
  have h : (DL k φ).1 q = φ ((q.2 + u q.1 : ℤ) : ZMod (3 ^ k)) - φ (q.2 : ZMod (3 ^ k)) := rfl
  rw [h, Int.cast_add, Int.cast_natCast]

/-- A character of `G` that is small on a ball is, at every finite level, a real functional
bounded by the largest increment. -/
theorem lift_level (h : H) (ε : ℝ) (hε : 0 < ε)
    (hh : ∀ g, nG g < ε → ∃ x : T, c x = h g ∧ ‖x‖ ≤ 1 / 4) (k : ℕ) :
    ∃ L : (ZMod (3 ^ k) → ℝ) →ₗ[ℝ] ℝ,
      (∀ φ : ZMod (3 ^ k) → ℝ, h (mk (fun n : ℤ => φ (n : ZMod (3 ^ k))) (per_cast k φ)) = c ((L φ : ℝ) : T)) ∧
      ∀ (φ : ZMod (3 ^ k) → ℝ) (M : ℝ), 0 ≤ M →
        (∀ (i : ℕ) (n : ZMod (3 ^ k)), |φ (n + (u i : ZMod (3 ^ k))) - φ n| ≤ M) →
        |L φ| ≤ 1 / (4 * ε) * M := by
  obtain ⟨L, hL, hLb⟩ := lift_semi (fun φ => ‖(DL k φ).1‖) (by rw [map_zero]; exact norm_zero)
    (fun φ ψ => by rw [map_add]; exact norm_add_le (DL k φ).1 (DL k ψ).1)
    (fun a φ => by rw [map_smul]; exact norm_smul a (DL k φ).1)
    (fun φ => h (mk (fun n : ℤ => φ (n : ZMod (3 ^ k))) (per_cast k φ)))
    (fun φ ψ => by
      rw [← map_mul]
      exact congrArg h (mk_mul _ _ _ _ (per_cast k (φ + ψ)))) ε hε
    (fun φ hφ => hh _ (lt_of_le_of_lt (by
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q => ?_
      have h1 : ∀ x : ℝ, ‖(x : T)‖ ≤ |x| := fun x => by
        rw [UnitAddCircle.norm_eq]
        have := round_le x 0
        simpa using this
      exact (h1 ((DL k φ).1 q)).trans (BoundedContinuousFunction.norm_coe_le_norm (DL k φ).1 q)) hφ))
  refine ⟨L, hL, fun φ M hM hφ => ?_⟩
  have h2 : ‖(DL k φ).1‖ ≤ M := by
    refine (BoundedContinuousFunction.norm_le hM).2 fun q => ?_
    rw [Real.norm_eq_abs, DL_apply]
    exact hφ q.1 (q.2 : ZMod (3 ^ k))
  refine (hLb φ).trans ?_
  rw [one_div, inv_mul_eq_div]
  gcongr

end Core
namespace Core

open Topology Filter Set

/-! ### Parity functions -/

/-- half the parity of the residue of n - 3^k - 1 mod 3^(k+1) -/
noncomputable def fk (k : ℕ) (n : ℤ) : ℝ := ((((n - 3 ^ k - 1) % 3 ^ (k + 1)) % 2 : ℤ) : ℝ) / 2

theorem fk_per (k : ℕ) : Per (k + 1) (fk k) := by
  intro n
  unfold fk
  have h : (n + 3 ^ (k + 1) - 3 ^ k - 1 : ℤ) = (n - 3 ^ k - 1) + 3 ^ (k + 1) := by ring
  rw [h, Int.add_emod_right]

theorem fk_two (k : ℕ) (n : ℤ) : ∃ z : ℤ, 2 * fk k n = z :=
  ⟨((n - 3 ^ k - 1) % 3 ^ (k + 1)) % 2, by unfold fk; ring⟩

theorem fk_int_iff (k : ℕ) (m n : ℤ) : (∃ z : ℤ, fk k m - fk k n = z) ↔
    ((m - 3 ^ k - 1) % 3 ^ (k + 1)) % 2 = ((n - 3 ^ k - 1) % 3 ^ (k + 1)) % 2 := by
  unfold fk
  generalize (m - 3 ^ k - 1) % 3 ^ (k + 1) = a
  generalize (n - 3 ^ k - 1) % 3 ^ (k + 1) = b
  constructor
  · rintro ⟨z, hz⟩
    have h : ((a % 2 - b % 2 : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by
      push_cast
      linarith
    have h' : a % 2 - b % 2 = 2 * z := by exact_mod_cast h
    omega
  · intro h
    exact ⟨0, by rw [h]; simp⟩

theorem emod_shift (N a s : ℤ) (hs : 0 ≤ s) (hs' : s ≤ N) (hN : 0 < N) :
    ((a + s) % N = a % N + s ∧ a % N + s < N) ∨
      ((a + s) % N = a % N + s - N ∧ N ≤ a % N + s) := by
  have h := Int.emod_add_mul_ediv a N
  have h0 := Int.emod_nonneg a hN.ne'
  have h1 := Int.emod_lt_of_pos a hN
  rcases lt_or_ge (a % N + s) N with hlt | hge
  · left
    refine ⟨?_, hlt⟩
    have e : a + s = (a % N + s) + N * (a / N) := by linarith
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hlt]
  · right
    refine ⟨?_, hge⟩
    have e : a + s = (a % N + s - N) + N * (a / N + 1) := by linarith
    have e' : (a + s) % N = ((a % N + s - N) + N * (a / N + 1)) % N := by rw [← e]
    rw [e', Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem fk_odd_dvd (k : ℕ) (n : ℤ) (h : ∃ z : ℤ, fk k (n + 1) - fk k n = z) :
    (3 : ℤ) ^ (k + 1) ∣ n - 3 ^ k := by
  rw [fk_int_iff] at h
  have hN : (0 : ℤ) < 3 ^ (k + 1) := by positivity
  have e : (n + 1 - 3 ^ k - 1 : ℤ) = (n - 3 ^ k - 1) + 1 := by ring
  have h2 := Int.emod_add_mul_ediv (n - 3 ^ k - 1) (3 ^ (k + 1))
  have h1 := Int.emod_lt_of_pos (n - 3 ^ k - 1) hN
  rw [e] at h
  rcases emod_shift (3 ^ (k + 1)) (n - 3 ^ k - 1) 1 (by norm_num) (by omega) hN with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3] at h
    omega
  · have h5 : (n - 3 ^ k - 1) % 3 ^ (k + 1) = 3 ^ (k + 1) - 1 := by omega
    exact ⟨(n - 3 ^ k - 1) / 3 ^ (k + 1) + 1, by rw [h5] at h2; linarith⟩

theorem fk_odd (n : ℤ) (k k' : ℕ) (h : k < k') :
    ¬ ((∃ z : ℤ, fk k (n + 1) - fk k n = z) ∧ (∃ z : ℤ, fk k' (n + 1) - fk k' n = z)) := by
  rintro ⟨h1, h2⟩
  have d1 := fk_odd_dvd k n h1
  have d2 := (pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ k' + 1)).trans (fk_odd_dvd k' n h2)
  have d3 := pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ k')
  have d4 : (3 : ℤ) ^ (k + 1) ∣ 3 ^ k := by
    have := dvd_sub (dvd_add d2 d3) d1
    have e : n - 3 ^ k' + 3 ^ k' - (n - 3 ^ k) = (3 : ℤ) ^ k := by ring
    rwa [e] at this
  have hp : (0 : ℤ) < 3 ^ k := by positivity
  have := Int.le_of_dvd hp d4
  rw [pow_succ] at this
  linarith

theorem fk_even_bad (i k : ℕ) (n : ℤ) (h : ¬ ∃ z : ℤ, fk k (n + u (i + 1)) - fk k n = z) :
    i ≤ k ∧ ∃ a : ℤ, 0 ≤ a ∧ a < 2 * 3 ^ i ∧ (3 : ℤ) ^ (k + 1) ∣ n - 3 ^ k + a := by
  rw [fk_int_iff] at h
  have hN : (0 : ℤ) < 3 ^ (k + 1) := by positivity
  have hu : ((u (i + 1) : ℕ) : ℤ) = 2 * 3 ^ i := by simp [u]
  have e : (n + (u (i + 1) : ℕ) - 3 ^ k - 1 : ℤ) = (n - 3 ^ k - 1) + 2 * 3 ^ i := by rw [hu]; ring
  rw [e] at h
  have hik : i ≤ k := by
    by_contra hc
    apply h
    obtain ⟨t, ht⟩ := pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ i)
    have e2 : (2 * 3 ^ i : ℤ) = 3 ^ (k + 1) * (2 * t) := by rw [ht]; ring
    rw [e2, Int.add_mul_emod_self_left]
  refine ⟨hik, ?_⟩
  have hle : (3 : ℤ) ^ i ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hik
  have hp : (0 : ℤ) < 3 ^ i := by positivity
  have hs : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
  have h2 := Int.emod_add_mul_ediv (n - 3 ^ k - 1) (3 ^ (k + 1))
  have h1 := Int.emod_lt_of_pos (n - 3 ^ k - 1) hN
  rcases emod_shift (3 ^ (k + 1)) (n - 3 ^ k - 1) (2 * 3 ^ i) (by omega) (by omega) hN with
    ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3] at h
    omega
  · refine ⟨3 ^ (k + 1) - 1 - (n - 3 ^ k - 1) % 3 ^ (k + 1), by omega, by omega,
      (n - 3 ^ k - 1) / 3 ^ (k + 1) + 1, by linarith⟩

theorem fk_even_pair (i k k' : ℕ) (n a a' : ℤ) (hkk : k < k') (hik : i ≤ k) (h0 : 0 ≤ a)
    (h1 : a < 2 * 3 ^ i) (h0' : 0 ≤ a') (h1' : a' < 2 * 3 ^ i)
    (hd : (3 : ℤ) ^ (k + 1) ∣ n - 3 ^ k + a) (hd' : (3 : ℤ) ^ (k' + 1) ∣ n - 3 ^ k' + a') :
    k = i := by
  by_contra hne
  have d2 := (pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ k' + 1)).trans hd'
  have d3 := pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ k')
  have d4 := dvd_sub (dvd_add d2 d3) hd
  have e : n - 3 ^ k' + a' + 3 ^ k' - (n - 3 ^ k + a) = (3 : ℤ) ^ k + a' - a := by ring
  rw [e] at d4
  have hle : (3 : ℤ) ^ (i + 1) ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℤ) < 3 ^ i := by positivity
  rw [pow_succ] at hle
  have := Int.le_of_dvd (by linarith) d4
  rw [pow_succ] at this
  linarith

theorem fk_even (i : ℕ) (n : ℤ) (k k' k'' : ℕ) (h : k < k') (h' : k' < k'') :
    (∃ z : ℤ, fk k (n + u (i + 1)) - fk k n = z) ∨ (∃ z : ℤ, fk k' (n + u (i + 1)) - fk k' n = z) ∨
      (∃ z : ℤ, fk k'' (n + u (i + 1)) - fk k'' n = z) := by
  by_contra hc
  rw [not_or, not_or] at hc
  obtain ⟨b1, b2, b3⟩ := hc
  obtain ⟨i1, a1, p1, q1, d1⟩ := fk_even_bad i k n b1
  obtain ⟨i2, a2, p2, q2, d2⟩ := fk_even_bad i k' n b2
  obtain ⟨i3, a3, p3, q3, d3⟩ := fk_even_bad i k'' n b3
  have e1 := fk_even_pair i k k' n a1 a2 h i1 p1 q1 p2 q2 d1 d2
  have e2 := fk_even_pair i k' k'' n a2 a3 h' i2 p2 q2 p3 q3 d2 d3
  omega

/-! ### The ultrafilter limit -/

theorem circle_neg_one_ne1 : (-1 : Circle) ≠ 1 := by
  intro h
  have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num at h1

theorem sigma_exists {H' : Type*} [CommGroup H'] [TopologicalSpace H'] (h : ℕ → H' →* Circle)
    (hc : ∀ k, Continuous (h k)) (hsq : ∀ k x, h k x = 1 ∨ h k x = -1) :
    ∃ σ : H' →* Circle, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      (∀ A : Set H', (∀ y ∈ A, ∀ k k', k < k' → ¬ (h k y = 1 ∧ h k' y = 1)) → ∀ x ∈ closure A, σ x = -1) ∧
      (∀ A : Set H', (∀ y ∈ A, ∀ k k' k'', k < k' → k' < k'' → (h k y = 1 ∨ h k' y = 1 ∨ h k'' y = 1)) →
        ∀ x ∈ closure A, σ x = 1) := by
  classical
  have hgt : ∀ m : ℕ, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), m < k := fun m =>
    Nat.hyperfilter_le_atTop (eventually_gt_atTop m)
  have hneg : ∀ x, ¬ (∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = 1) →
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = -1 := fun x hx =>
    (Ultrafilter.eventually_not.2 hx).mono fun k hk => (hsq k x).resolve_left hk
  have hval : ∀ (x : H') (s : Circle), (∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = s) →
      (if ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = 1 then (1 : Circle) else -1) = s := by
    intro x s hs
    split_ifs with h1
    · obtain ⟨k, hk, hk'⟩ := (h1.and hs).exists
      rw [← hk, hk']
    · obtain ⟨k, hk, hk'⟩ := ((hneg x h1).and hs).exists
      rw [← hk, hk']
  have hlim : ∀ x, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
      h k x = (if ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = 1 then (1 : Circle) else -1) := by
    intro x
    split_ifs with h1
    · exact h1
    · exact hneg x h1
  refine ⟨{ toFun := fun x => if ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = 1 then (1 : Circle) else -1
            map_one' := hval 1 1 (Eventually.of_forall fun k => map_one (h k))
            map_mul' := fun x y => hval (x * y) _ (by
              filter_upwards [hlim x, hlim y] with k hx hy
              rw [map_mul, ← hx, ← hy]) }, ?_, ?_, ?_⟩
  · intro x
    show (if ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = 1 then (1 : Circle) else -1) = 1 ∨
      (if ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), h k x = 1 then (1 : Circle) else -1) = -1
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro A hA x hx
    refine hval x (-1) (hneg x fun h1 => ?_)
    obtain ⟨k, hk⟩ := h1.exists
    obtain ⟨k', hk', hkk⟩ := (h1.and (hgt k)).exists
    have hcl : IsClosed {y : H' | h k y = -1 ∨ h k' y = -1} :=
      (isClosed_eq (hc k) continuous_const).union (isClosed_eq (hc k') continuous_const)
    have hsub : A ⊆ {y : H' | h k y = -1 ∨ h k' y = -1} := by
      intro y hy
      have := hA y hy k k' hkk
      rcases hsq k y with e | e
      · rcases hsq k' y with e' | e'
        · exact absurd ⟨e, e'⟩ this
        · exact Or.inr e'
      · exact Or.inl e
    rcases closure_minimal hsub hcl hx with e | e
    · exact circle_neg_one_ne1 (e.symm.trans hk)
    · exact circle_neg_one_ne1 (e.symm.trans hk')
  · intro A hA x hx
    refine hval x 1 (by_contra fun h1 => ?_)
    have h2 := hneg x h1
    obtain ⟨k, hk⟩ := h2.exists
    obtain ⟨k', hk', hkk⟩ := (h2.and (hgt k)).exists
    obtain ⟨k'', hk'', hkk'⟩ := (h2.and (hgt k')).exists
    have hcl : IsClosed {y : H' | h k y = 1 ∨ h k' y = 1 ∨ h k'' y = 1} :=
      (isClosed_eq (hc k) continuous_const).union
        ((isClosed_eq (hc k') continuous_const).union (isClosed_eq (hc k'') continuous_const))
    rcases closure_minimal (fun y hy => hA y hy k k' k'' hkk hkk') hcl hx with e | e | e
    · exact circle_neg_one_ne1 (hk.symm.trans e)
    · exact circle_neg_one_ne1 (hk'.symm.trans e)
    · exact circle_neg_one_ne1 (hk''.symm.trans e)

/-! ### Integral flows -/

/-- The incidence matrix of a directed graph. -/
noncomputable def inc {X E : Type} [DecidableEq X] (src tgt : E → X) (x : X) (e : E) : ℝ :=
  (if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)

theorem sum_inc {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] (src tgt : E → X)
    (w : E → ℝ) (f : X → ℝ) :
    ∑ x, f x * ∑ e, w e * inc src tgt x e = ∑ e, w e * (f (tgt e) - f (src e)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : ∀ x, f x * (w e * inc src tgt x e) = w e * (f x * inc src tgt x e) := fun x => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  simp [inc, mul_sub, Finset.sum_sub_distrib]

/-- Hahn-Banach: a functional bounded by the largest increment is a real flow. -/
theorem real_flow {X E : Type} [Fintype X] [Fintype E] (src tgt : E → X)
    (l : (X → ℝ) →ₗ[ℝ] ℝ) (R : ℝ)
    (hl : ∀ (f : X → ℝ) (M : ℝ), 0 ≤ M → (∀ e, |f (tgt e) - f (src e)| ≤ M) → |l f| ≤ R * M) :
    ∃ w : E → ℝ, ∑ e, |w e| ≤ R ∧ ∀ f : X → ℝ, l f = ∑ e, w e * (f (tgt e) - f (src e)) := by
  classical
  have hR : 0 ≤ R := by
    have := hl 0 1 zero_le_one (fun e => by simp)
    simpa using this
  let D : (X → ℝ) →ₗ[ℝ] (E → ℝ) := LinearMap.funLeft ℝ ℝ tgt - LinearMap.funLeft ℝ ℝ src
  have hD : ∀ f e, D f e = f (tgt e) - f (src e) := fun f e => rfl
  have hbd : ∀ f, |l f| ≤ R * ‖D f‖ := fun f => hl f _ (norm_nonneg _) fun e => by
    have := norm_le_pi_norm (D f) e
    rwa [Real.norm_eq_abs, hD] at this
  have hker : LinearMap.ker D ≤ LinearMap.ker l := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have := hbd f
    rw [hf, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let l0 : LinearMap.range D →ₗ[ℝ] ℝ :=
    ((LinearMap.ker D).liftQ l hker) ∘ₗ D.quotKerEquivRange.symm.toLinearMap
  have hl0 : ∀ f, l0 ⟨D f, LinearMap.mem_range_self D f⟩ = l f := by
    intro f
    show (LinearMap.ker D).liftQ l hker (D.quotKerEquivRange.symm ⟨D f, _⟩) = l f
    rw [LinearMap.quotKerEquivRange_symm_apply_image D f (LinearMap.mem_range_self D f)]
    rfl
  have hl0b : ∀ y, ‖l0 y‖ ≤ R * ‖y‖ := by
    rintro ⟨_, f, rfl⟩
    rw [hl0 f]
    exact hbd f
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range D) (l0.mkContinuous R hl0b)
  have hgR : ‖g‖ ≤ R := by
    rw [hgn]
    exact LinearMap.mkContinuous_norm_le l0 hR hl0b
  have hsum : ∀ y : E → ℝ, g y = ∑ e, g (Pi.single e 1) * y e := by
    intro y
    have h1 : y = ∑ e, y e • (Pi.single e (1 : ℝ) : E → ℝ) := by
      ext e'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun e => g (Pi.single e 1), ?_, ?_⟩
  · let s : E → ℝ := fun e => if 0 ≤ g (Pi.single e 1) then 1 else -1
    have hs : ‖s‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun e => ?_
      show ‖(if 0 ≤ g (Pi.single e 1) then (1 : ℝ) else -1)‖ ≤ 1
      split_ifs <;> simp
    have h1 : ∑ e, |g (Pi.single e 1)| = g s := by
      rw [hsum s]
      refine Finset.sum_congr rfl fun e _ => ?_
      show _ = g (Pi.single e 1) * (if 0 ≤ g (Pi.single e 1) then (1 : ℝ) else -1)
      split_ifs with h0
      · rw [abs_of_nonneg h0, mul_one]
      · rw [abs_of_neg (not_le.1 h0)]
        ring
    rw [h1]
    calc g s ≤ ‖g s‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖s‖ := g.le_opNorm s
      _ ≤ R * 1 := mul_le_mul hgR hs (norm_nonneg _) hR
      _ = R := mul_one R
  · intro f
    have h1 := hg ⟨D f, LinearMap.mem_range_self D f⟩
    rw [LinearMap.mkContinuous_apply, hl0] at h1
    rw [← h1, hsum]
    exact Finset.sum_congr rfl fun e _ => rfl

/-- In a flow with integral divergence every vertex touched by a non-integral edge is
touched at least twice. -/
theorem two_le_degree {X E : Type} [DecidableEq X] [Fintype E] [DecidableEq E]
    (src tgt : E → X) (w : E → ℝ) (F : Finset E) (hF : ∀ e, e ∉ F → ∃ z : ℤ, w e = z)
    (hF' : ∀ e ∈ F, ¬ ∃ z : ℤ, w e = z)
    (hint : ∀ x, ∃ z : ℤ, ∑ e, w e * inc src tgt x e = z) (p0 : E × Bool)
    (hp0 : p0 ∈ F ×ˢ (Finset.univ : Finset Bool)) :
    2 ≤ ((F ×ˢ (Finset.univ : Finset Bool)).filter
      fun p => (if p.2 then tgt p.1 else src p.1) = (if p0.2 then tgt p0.1 else src p0.1)).card := by
  by_contra hlt
  have h1 := Finset.card_le_one.1 (by omega : ((F ×ˢ (Finset.univ : Finset Bool)).filter
      fun p => (if p.2 then tgt p.1 else src p.1) = (if p0.2 then tgt p0.1 else src p0.1)).card ≤ 1)
  obtain ⟨e0, b0⟩ := p0
  have he0 : e0 ∈ F := (Finset.mem_product.1 hp0).1
  generalize hx : (if (e0, b0).2 = true then tgt (e0, b0).1 else src (e0, b0).1) = x at h1
  have h2 : ∀ e ∈ F, ∀ b : Bool, (if b then tgt e else src e) = x → e = e0 ∧ b = b0 := by
    intro e he b hb
    have := h1 (e, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩, hb⟩)
      (e0, b0) (Finset.mem_filter.2 ⟨hp0, hx⟩)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  apply hF' e0 he0
  have h3 : ∀ e ∈ Finset.univ.erase e0, ∃ z : ℤ, w e * inc src tgt x e = z := by
    intro e he
    have hne := Finset.ne_of_mem_erase he
    by_cases heF : e ∈ F
    · have t1 : tgt e ≠ x := fun hh => hne (h2 e heF true hh).1
      have t2 : src e ≠ x := fun hh => hne (h2 e heF false (by simpa using hh)).1
      exact ⟨0, by simp [inc, t1, t2]⟩
    · obtain ⟨z, hz⟩ := hF e heF
      refine ⟨z * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)), ?_⟩
      rw [hz, inc]
      push_cast
      rfl
  choose! ζ hζ using h3
  obtain ⟨z, hz⟩ := hint x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0), Finset.sum_congr rfl hζ,
    ← Int.cast_sum] at hz
  cases b0 with
  | true =>
    have t1 : tgt e0 = x := by simpa using hx
    have t2 : src e0 ≠ x := fun hh => by simpa using (h2 e0 he0 false (by simpa using hh)).2
    refine ⟨z - ∑ e ∈ Finset.univ.erase e0, ζ e, ?_⟩
    rw [inc, if_pos t1, if_neg t2] at hz
    push_cast at hz ⊢
    linarith
  | false =>
    have t1 : src e0 = x := by simpa using hx
    have t2 : tgt e0 ≠ x := fun hh => by simpa using (h2 e0 he0 true hh).2
    refine ⟨∑ e ∈ Finset.univ.erase e0, ζ e - z, ?_⟩
    rw [inc, if_neg t2, if_pos t1] at hz
    push_cast at hz ⊢
    linarith

/-- A nonzero circulation on the non-integral edges. -/
theorem exists_circulation {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (src tgt : E → X) (w : E → ℝ) (F : Finset E) (hF : ∀ e, e ∉ F → ∃ z : ℤ, w e = z)
    (hF' : ∀ e ∈ F, ¬ ∃ z : ℤ, w e = z) (hne : F.Nonempty)
    (hint : ∀ x, ∃ z : ℤ, ∑ e, w e * inc src tgt x e = z) :
    ∃ Z : E → ℝ, (∃ e, Z e ≠ 0) ∧ (∀ e, e ∉ F → Z e = 0) ∧
      ∀ x, ∑ e, Z e * inc src tgt x e = 0 := by
  obtain ⟨X', hX'⟩ : ∃ X' : Finset X, X' = (F ×ˢ (Finset.univ : Finset Bool)).image
    fun p => if p.2 then tgt p.1 else src p.1 := ⟨_, rfl⟩
  have hcard : 2 * X'.card ≤ 2 * F.card := by
    rw [hX']
    refine (Finset.mul_card_image_le_card _ 2 ?_).trans ?_
    · intro x hx
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hx
      exact two_le_degree src tgt w F hF hF' hint p0 hp0
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hsrc : ∀ e ∈ F, src e ∈ X' := fun e he => by
    rw [hX']
    exact Finset.mem_image.2 ⟨(e, false), Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩, by simp⟩
  have htgt : ∀ e ∈ F, tgt e ∈ X' := fun e he => by
    rw [hX']
    exact Finset.mem_image.2 ⟨(e, true), Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩, by simp⟩
  obtain ⟨e1, he1⟩ := hne
  have hx0 := hsrc e1 he1
  generalize src e1 = x0 at hx0
  let A : (F → ℝ) →ₗ[ℝ] (↥(X'.erase x0) → ℝ) :=
    Matrix.mulVecLin (Matrix.of fun (x : ↥(X'.erase x0)) (e : F) => inc src tgt x.1 e.1)
  have hAker : LinearMap.ker A ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe, Finset.card_erase_of_mem hx0]
    have := Finset.card_pos.2 ⟨x0, hx0⟩
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAker
  let Z : E → ℝ := fun e => if h : e ∈ F then z ⟨e, h⟩ else 0
  have hZ0 : ∀ e, e ∉ F → Z e = 0 := fun e he => dif_neg he
  have hZ1 : ∀ e : F, Z e = z e := fun e => dif_pos e.2
  have hsum : ∀ x, ∑ e, Z e * inc src tgt x e = ∑ e : F, inc src tgt x e * z e := by
    intro x
    rw [← Finset.sum_subset (Finset.subset_univ F)
      (fun e _ he => by rw [hZ0 e he, zero_mul]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun e _ => by rw [hZ1, mul_comm]
  have hdiv : ∀ x, x ≠ x0 → ∑ e, Z e * inc src tgt x e = 0 := by
    intro x hx
    by_cases hxX : x ∈ X'
    · rw [hsum]
      exact congrFun (LinearMap.mem_ker.1 hz) ⟨x, Finset.mem_erase.2 ⟨hx, hxX⟩⟩
    · refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e ∈ F
      · have t1 : tgt e ≠ x := fun hh => hxX (hh ▸ htgt e he)
        have t2 : src e ≠ x := fun hh => hxX (hh ▸ hsrc e he)
        simp [inc, t1, t2]
      · rw [hZ0 e he, zero_mul]
  refine ⟨Z, ?_, hZ0, fun x => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hz0 (funext fun e => (hZ1 e).symm.trans (hcon e))
  · by_cases hx : x = x0
    · have htot := sum_inc src tgt Z (fun _ => 1)
      simp only [one_mul, sub_self, mul_zero, Finset.sum_const_zero] at htot
      rw [Finset.sum_eq_single x0 (fun y _ hy => hdiv y hy)
        (fun h => absurd (Finset.mem_univ _) h)] at htot
      rw [hx, htot]
    · exact hdiv x hx

/-- Moving along `Z` until the first entry becomes integral. -/
theorem exists_move {E : Type} [Fintype E] (w Z : E → ℝ) (hZ : ∃ e, Z e ≠ 0)
    (hZ0 : ∀ e, (∃ z : ℤ, w e = z) → Z e = 0)
    (hs : ∑ e, (if 0 ≤ w e then (1 : ℝ) else -1) * Z e ≤ 0) :
    ∃ t : ℝ, ∑ e, |w e + t * Z e| ≤ ∑ e, |w e| ∧
      ∃ e, (¬ ∃ z : ℤ, w e = z) ∧ ∃ z : ℤ, w e + t * Z e = z := by
  classical
  let τ : E → ℝ := fun e => if 0 < Z e then (⌈w e⌉ - w e) / Z e else (⌊w e⌋ - w e) / Z e
  have hτ0 : ∀ e, 0 ≤ τ e := by
    intro e
    show 0 ≤ if 0 < Z e then (⌈w e⌉ - w e) / Z e else (⌊w e⌋ - w e) / Z e
    split_ifs with h
    · exact div_nonneg (sub_nonneg.2 (Int.le_ceil _)) h.le
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (Int.floor_le _)) (not_lt.1 h)
  obtain ⟨e1, he1⟩ := hZ
  obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun e => Z e ≠ 0) τ
    ⟨e1, Finset.mem_filter.2 ⟨Finset.mem_univ _, he1⟩⟩
  have hZe0 : Z e0 ≠ 0 := (Finset.mem_filter.1 he0).2
  have ht0 := hτ0 e0
  refine ⟨τ e0, ?_, e0, fun h => hZe0 (hZ0 e0 h), ?_⟩
  · have hpt : ∀ e, |w e + τ e0 * Z e| = |w e| + τ e0 * ((if 0 ≤ w e then (1 : ℝ) else -1) * Z e) := by
      intro e
      by_cases hz : Z e = 0
      · simp [hz]
      have hle : τ e0 ≤ τ e := hmin e (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
      have hle' : τ e0 ≤ if 0 < Z e then (⌈w e⌉ - w e) / Z e else (⌊w e⌋ - w e) / Z e := hle
      have hb : (⌊w e⌋ : ℝ) ≤ w e + τ e0 * Z e ∧ w e + τ e0 * Z e ≤ ⌈w e⌉ := by
        have h1 := Int.floor_le (w e)
        have h2 := Int.le_ceil (w e)
        split_ifs at hle' with hp
        · have h3 := (le_div_iff₀ hp).1 hle'
          have h4 := mul_nonneg ht0 hp.le
          exact ⟨by linarith, by linarith⟩
        · have hn : Z e < 0 := lt_of_le_of_ne (not_lt.1 hp) hz
          have h3 := (le_div_iff_of_neg hn).1 hle'
          have h4 := mul_nonpos_of_nonneg_of_nonpos ht0 hn.le
          exact ⟨by linarith, by linarith⟩
      split_ifs with hw
      · have h1 : (0 : ℝ) ≤ ⌊w e⌋ := by exact_mod_cast Int.floor_nonneg.2 hw
        rw [abs_of_nonneg hw, abs_of_nonneg (h1.trans hb.1)]
        ring
      · have hw' := not_le.1 hw
        have h1 : ((⌈w e⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using hw'.le)
        rw [abs_of_neg hw', abs_of_nonpos (hb.2.trans h1)]
        ring
    rw [Finset.sum_congr rfl fun e _ => hpt e, Finset.sum_add_distrib, ← Finset.mul_sum]
    have := mul_nonpos_of_nonneg_of_nonpos ht0 hs
    linarith
  · by_cases hp : 0 < Z e0
    · refine ⟨⌈w e0⌉, ?_⟩
      have h1 : τ e0 = (⌈w e0⌉ - w e0) / Z e0 := if_pos hp
      rw [h1, div_mul_cancel₀ _ hZe0]
      ring
    · refine ⟨⌊w e0⌋, ?_⟩
      have h1 : τ e0 = (⌊w e0⌋ - w e0) / Z e0 := if_neg hp
      rw [h1, div_mul_cancel₀ _ hZe0]
      ring

open Classical in
/-- A real flow with integral divergence can be rounded without increasing its mass. -/
theorem round_flow {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] (src tgt : E → X) (N : ℕ) :
    ∀ w : E → ℝ, (Finset.univ.filter fun e => ¬ ∃ z : ℤ, w e = z).card = N →
      (∀ x, ∃ z : ℤ, ∑ e, w e * inc src tgt x e = z) →
      ∃ w' : E → ℤ, ∑ e, |(w' e : ℝ)| ≤ ∑ e, |w e| ∧
        ∀ x, ∑ e, (w' e : ℝ) * inc src tgt x e = ∑ e, w e * inc src tgt x e := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro w hN hint
    rcases (Finset.univ.filter fun e => ¬ ∃ z : ℤ, w e = z).eq_empty_or_nonempty with h0 | h0
    · have h1 : ∀ e, ∃ z : ℤ, w e = z := by
        intro e
        by_contra hc
        have : e ∈ (Finset.univ.filter fun e => ¬ ∃ z : ℤ, w e = z) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
        rw [h0] at this
        exact absurd this (Finset.notMem_empty e)
      choose w' hw' using h1
      exact ⟨w', le_of_eq (Finset.sum_congr rfl fun e _ => by rw [← hw' e]),
        fun x => Finset.sum_congr rfl fun e _ => by rw [← hw' e]⟩
    · obtain ⟨Z, hZ1, hZ2, hZ3⟩ := exists_circulation src tgt w _
        (fun e he => by
          by_contra hc
          exact he (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩))
        (fun e he => (Finset.mem_filter.1 he).2) h0 hint
      have hZ2' : ∀ e, (∃ z : ℤ, w e = z) → Z e = 0 := fun e he =>
        hZ2 e fun h => (Finset.mem_filter.1 h).2 he
      obtain ⟨Z', hZ1', hZ2'', hZ3', hs⟩ : ∃ Z' : E → ℝ, (∃ e, Z' e ≠ 0) ∧
          (∀ e, (∃ z : ℤ, w e = z) → Z' e = 0) ∧ (∀ x, ∑ e, Z' e * inc src tgt x e = 0) ∧
          ∑ e, (if 0 ≤ w e then (1 : ℝ) else -1) * Z' e ≤ 0 := by
        rcases le_total (∑ e, (if 0 ≤ w e then (1 : ℝ) else -1) * Z e) 0 with hs | hs
        · exact ⟨Z, hZ1, hZ2', hZ3, hs⟩
        · refine ⟨fun e => -Z e, ?_, fun e he => by show -Z e = 0; rw [hZ2' e he, neg_zero], fun x => ?_, ?_⟩
          · obtain ⟨e, he⟩ := hZ1
            exact ⟨e, neg_ne_zero.2 he⟩
          · simp only [neg_mul, Finset.sum_neg_distrib, hZ3 x, neg_zero]
          · simp only [mul_neg, Finset.sum_neg_distrib]
            linarith
      obtain ⟨t, ht1, e0, he0, he0'⟩ := exists_move w Z' hZ1' hZ2'' hs
      have hdiv : ∀ x, ∑ e, (w e + t * Z' e) * inc src tgt x e = ∑ e, w e * inc src tgt x e := by
        intro x
        have h1 : ∀ e, (w e + t * Z' e) * inc src tgt x e =
            w e * inc src tgt x e + t * (Z' e * inc src tgt x e) := fun e => by ring
        rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, ← Finset.mul_sum, hZ3' x,
          mul_zero, add_zero]
      have hlt : (Finset.univ.filter fun e => ¬ ∃ z : ℤ, w e + t * Z' e = z).card < N := by
        rw [← hN]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun e he => ?_, fun heq => ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.1 he).2 ?_⟩
          rw [hZ2'' e h, mul_zero, add_zero]
          exact h
        · have : e0 ∈ (Finset.univ.filter fun e => ¬ ∃ z : ℤ, w e = z) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, he0⟩
          rw [← heq] at this
          exact (Finset.mem_filter.1 this).2 he0'
      obtain ⟨w', h1, h2⟩ := ih _ hlt (fun e => w e + t * Z' e) rfl
        (fun x => by rw [hdiv x]; exact hint x)
      exact ⟨w', h1.trans ht1, fun x => (h2 x).trans (hdiv x)⟩

/-- An integral functional bounded by `R` times the largest increment along the edges is an
integral flow of mass at most `R`. -/
theorem flow {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] (src tgt : E → X)
    (l : (X → ℝ) →ₗ[ℝ] ℝ) (R : ℝ)
    (hl : ∀ (f : X → ℝ) (M : ℝ), 0 ≤ M → (∀ e, |f (tgt e) - f (src e)| ≤ M) → |l f| ≤ R * M)
    (hint : ∀ x, ∃ z : ℤ, l (Pi.single x 1) = z) :
    ∃ w : E → ℤ, ∑ e, |(w e : ℝ)| ≤ R ∧ ∀ f : X → ℝ, l f = ∑ e, (w e : ℝ) * (f (tgt e) - f (src e)) := by
  obtain ⟨w, hw, hlw⟩ := real_flow src tgt l R hl
  have h1 : ∀ x, ∑ e, w e * inc src tgt x e = l (Pi.single x 1) := by
    intro x
    rw [hlw]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inc, Pi.single_apply, Pi.single_apply]
  obtain ⟨w', h2, h3⟩ := round_flow src tgt _ w rfl (fun x => by rw [h1 x]; exact hint x)
  refine ⟨w', h2.trans hw, fun f => ?_⟩
  rw [hlw, ← sum_inc, ← sum_inc]
  exact Finset.sum_congr rfl fun x _ => by rw [h3 x]

end Core
namespace Core

open Topology Filter Set

/-! ### Periodic functions with near-integral window sums -/

theorem shift_sum (ρ : ℤ → ℝ) (N : ℕ) (n : ℤ) :
    ∑ j ∈ Finset.range N, ρ (n + 1 + j) =
      ∑ j ∈ Finset.range N, ρ (n + j) + ρ (n + N) - ρ n := by
  have h1 : ∑ j ∈ Finset.range (N + 1), ρ (n + j) =
      ∑ j ∈ Finset.range N, ρ (n + j) + ρ (n + N) :=
    Finset.sum_range_succ (fun j : ℕ => ρ (n + j)) N
  have h2 : ∑ j ∈ Finset.range (N + 1), ρ (n + j) =
      ∑ j ∈ Finset.range N, ρ (n + ((j + 1 : ℕ) : ℤ)) + ρ (n + ((0 : ℕ) : ℤ)) :=
    Finset.sum_range_succ' (fun j : ℕ => ρ (n + j)) N
  have h3 : ∑ j ∈ Finset.range N, ρ (n + 1 + j) =
      ∑ j ∈ Finset.range N, ρ (n + ((j + 1 : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun j _ => by
      congr 1
      push_cast
      ring
  have h4 : ρ (n + ((0 : ℕ) : ℤ)) = ρ n := by simp
  rw [h3]
  linarith

theorem const_of_succ {α : Type*} (z : ℤ → α) (h : ∀ n, z (n + 1) = z n) (n : ℤ) :
    z n = z 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ i hi => rw [h, hi]
  | pred i hi => rw [← h (-(i : ℤ) - 1), sub_add_cancel, hi]

theorem sum_period {k : ℕ} {ρ : ℤ → ℝ} (hρ : Per k ρ) (n : ℤ) :
    ∑ j ∈ Finset.range (3 ^ k), ρ (n + j) = ∑ j ∈ Finset.range (3 ^ k), ρ j := by
  have h := const_of_succ (fun n : ℤ => ∑ j ∈ Finset.range (3 ^ k), ρ (n + j)) (fun n => by
    have h1 := shift_sum ρ (3 ^ k) n
    have h2 := hρ n
    push_cast at h1
    show ∑ j ∈ Finset.range (3 ^ k), ρ (n + 1 + j) = ∑ j ∈ Finset.range (3 ^ k), ρ (n + j)
    linarith) n
  simpa using h

theorem int_eq_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  rw [← Int.cast_abs] at h
  have h2 : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 h2

/-- Window sums near integers are near one fixed integer. -/
theorem near_const (r s : ℤ → ℝ) (N : ℕ) (hr : ∀ n, |r n| ≤ 1 / 100)
    (hs : ∀ n, |s n| ≤ 1 / 100)
    (h : ∀ n, ∃ z : ℤ, ∑ j ∈ Finset.range N, r (n + j) = z + s n) :
    ∃ z : ℤ, ∀ n, ∑ j ∈ Finset.range N, r (n + j) = z + s n := by
  choose z hz using h
  have hc : ∀ n, z (n + 1) = z n := fun n => by
    have h0 : z (n + 1) - z n = 0 := int_eq_zero _ (by
      have h1 := shift_sum r N n
      rw [hz, hz] at h1
      have a1 := abs_le.1 (hr (n + N))
      have a2 := abs_le.1 (hr n)
      have a3 := abs_le.1 (hs (n + 1))
      have a4 := abs_le.1 (hs n)
      push_cast
      rw [abs_lt]
      constructor <;> linarith)
    omega
  exact ⟨z 0, fun n => by rw [hz n, const_of_succ z hc n]⟩

theorem lemC_mean {k : ℕ} {ρ : ℤ → ℝ} (hρ : Per k ρ) (N : ℕ) (a δ : ℝ)
    (h : ∀ n : ℤ, |∑ j ∈ Finset.range N, ρ (n + j) - a| ≤ δ) :
    |N * ((∑ j ∈ Finset.range (3 ^ k), ρ j) / 3 ^ k) - a| ≤ δ := by
  have hP : (0 : ℝ) < 3 ^ k := by positivity
  have h1 : ∑ n ∈ Finset.range (3 ^ k), (∑ j ∈ Finset.range N, ρ ((n : ℤ) + j) - a) =
      N * (∑ j ∈ Finset.range (3 ^ k), ρ j) - 3 ^ k * a := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have h2 : ∀ j ∈ Finset.range N, ∑ n ∈ Finset.range (3 ^ k), ρ ((n : ℤ) + j) =
        ∑ j ∈ Finset.range (3 ^ k), ρ j := fun j _ => by
      rw [← sum_period hρ j]
      exact Finset.sum_congr rfl fun n _ => by rw [add_comm]
    rw [Finset.sum_congr rfl h2]
    simp
  have h3 : |∑ n ∈ Finset.range (3 ^ k), (∑ j ∈ Finset.range N, ρ ((n : ℤ) + j) - a)| ≤
      3 ^ k * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun (n : ℕ) _ => h (n : ℤ)).trans ?_
    simp
  rw [h1] at h3
  have h4 : N * (∑ j ∈ Finset.range (3 ^ k), ρ j) - 3 ^ k * a =
      3 ^ k * (N * ((∑ j ∈ Finset.range (3 ^ k), ρ j) / 3 ^ k) - a) := by
    field_simp
  rw [h4, abs_mul, abs_of_pos hP] at h3
  exact le_of_mul_le_mul_left h3 hP

/-- Lemma C. -/
theorem lemC {k : ℕ} {ρ : ℤ → ℝ} (hρ : Per k ρ) (h1 : ∀ n, |ρ n| ≤ 1 / 100)
    (h2 : ∀ (i : ℕ) (n : ℤ), ∃ z : ℤ,
      |∑ j ∈ Finset.range (2 * 3 ^ i), ρ (n + j) - z| ≤ 1 / 100) :
    ∑ j ∈ Finset.range (3 ^ k), ρ j = 0 := by
  have key : ∀ i : ℕ, ∃ z : ℤ, ∀ n : ℤ,
      |∑ j ∈ Finset.range (2 * 3 ^ i), ρ (n + j) - z| ≤ 1 / 100 := by
    intro i
    choose z hz using h2 i
    obtain ⟨z0, h0⟩ := near_const ρ
      (fun n => ∑ j ∈ Finset.range (2 * 3 ^ i), ρ (n + j) - z n) (2 * 3 ^ i) h1 hz
      (fun n => ⟨z n, by ring⟩)
    refine ⟨z0, fun n => ?_⟩
    have e : ∑ j ∈ Finset.range (2 * 3 ^ i), ρ (n + j) - z0 =
        ∑ j ∈ Finset.range (2 * 3 ^ i), ρ (n + j) - z n := by
      have := h0 n
      linarith
    rw [e]
    exact hz n
  choose a ha using key
  have hP : (0 : ℝ) < 3 ^ k := by positivity
  have hm := fun i => lemC_mean hρ (2 * 3 ^ i) (a i) (1 / 100) (ha i)
  have hJ := lemC_mean hρ 1 0 (1 / 100) (fun n => by simpa using h1 n)
  have hzero : (∑ j ∈ Finset.range (3 ^ k), ρ j) / 3 ^ k = 0 → 
      ∑ j ∈ Finset.range (3 ^ k), ρ j = 0 := fun h => by
    rwa [div_eq_zero_iff, or_iff_left hP.ne'] at h
  apply hzero
  generalize (∑ j ∈ Finset.range (3 ^ k), ρ j) / 3 ^ k = J at hm hJ
  have ha0 : ∀ i, a i = 0 := by
    intro i
    induction i with
    | zero =>
      apply int_eq_zero
      have h3 := abs_le.1 (hm 0)
      have h4 := abs_le.1 hJ
      push_cast at h3 h4
      rw [abs_lt]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    | succ i ih =>
      apply int_eq_zero
      have h3 := abs_le.1 (hm i)
      have h4 := abs_le.1 (hm (i + 1))
      rw [ih] at h3
      rw [pow_succ] at h4
      push_cast at h3 h4
      rw [abs_lt]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  by_contra hne
  have hpos : 0 < |J| := abs_pos.2 hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |J|) (by norm_num : (1 : ℝ) < 3)
  rw [div_lt_iff₀ hpos] at hn
  have h5 := hm n
  rw [ha0 n] at h5
  push_cast at h5
  rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * 3 ^ n)] at h5
  linarith

theorem telescope {g ρ : ℤ → ℝ} (h : ∀ n, g (n + 1) - g n = ρ n) (n : ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ρ (n + j) = g (n + N) - g n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← h]
    push_cast
    rw [← add_assoc]
    ring

/-- A periodic function of zero sum has a periodic primitive. -/
theorem exists_prim {k : ℕ} {ρ : ℤ → ℝ} (hρ : Per k ρ)
    (h0 : ∑ j ∈ Finset.range (3 ^ k), ρ j = 0) :
    ∃ g : ℤ → ℝ, Per k g ∧ ∀ n, g (n + 1) - g n = ρ n := by
  let g : ℤ → ℝ := fun n => ∑ j ∈ Finset.range n.toNat, ρ j -
    ∑ j ∈ Finset.range (-n).toNat, ρ (-((j : ℤ) + 1))
  have hg : ∀ n, g (n + 1) - g n = ρ n := by
    intro n
    have hn : ∃ m : ℕ, n = m ∨ n = -((m : ℤ) + 1) := by
      rcases le_or_gt 0 n with h | h
      · exact ⟨n.toNat, Or.inl (by omega)⟩
      · exact ⟨(-n - 1).toNat, Or.inr (by omega)⟩
    obtain ⟨m, rfl | rfl⟩ := hn
    · have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
      have e2 : (-((m : ℤ) + 1)).toNat = 0 := by omega
      have e3 : ((m : ℤ)).toNat = m := by omega
      have e4 : (-(m : ℤ)).toNat = 0 := by omega
      simp only [g]
      rw [e1, e2, e3, e4, Finset.sum_range_succ]
      ring
    · have e1 : (-((m : ℤ) + 1) + 1).toNat = 0 := by omega
      have e2 : (-(-((m : ℤ) + 1) + 1)).toNat = m := by omega
      have e3 : (-((m : ℤ) + 1)).toNat = 0 := by omega
      have e4 : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
      simp only [g]
      rw [e1, e2, e3, e4, Finset.sum_range_succ]
      ring
  refine ⟨g, fun n => ?_, hg⟩
  have h1 := telescope hg n (3 ^ k)
  rw [sum_period hρ, h0] at h1
  push_cast at h1
  linarith

theorem mean_bound (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ m, |f m| ≤ C) (M : ℕ) :
    |(∑ m ∈ Finset.range M, f m) / M| ≤ C := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hC
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [abs_div, abs_of_pos hM', div_le_iff₀ hM']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => h n).trans ?_
    simp [mul_comm]

/-- Averages along a progression converge along an ultrafilter to a periodic function. -/
theorem exists_mean (k : ℕ) (r : ℤ → ℝ) (hr : ∀ n, |r n| ≤ 1 / 100) :
    ∃ ρ : ℤ → ℝ, Per k ρ ∧ (∀ n, |ρ n| ≤ 1 / 100) ∧
      ∀ n, Tendsto (fun M : ℕ => (∑ m ∈ Finset.range M, r (n + 3 ^ k * m)) / M)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ n)) := by
  have h1 : ∀ n, ∃ x ∈ Icc (-(1 / 100) : ℝ) (1 / 100),
      Tendsto (fun M : ℕ => (∑ m ∈ Finset.range M, r (n + 3 ^ k * m)) / M)
        (hyperfilter ℕ : Filter ℕ) (𝓝 x) := fun n => by
    obtain ⟨x, hx, hx'⟩ := isCompact_Icc.ultrafilter_le_nhds
      ((hyperfilter ℕ).map
        (fun M : ℕ => (∑ m ∈ Finset.range M, r (n + 3 ^ k * m)) / M))
      (s := Icc (-(1 / 100) : ℝ) (1 / 100)) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact Filter.univ_mem' fun M : ℕ =>
          abs_le.1 (mean_bound (fun m : ℕ => r (n + 3 ^ k * m)) _ (by norm_num)
            (fun m => hr _) M))
    exact ⟨x, hx, hx'⟩
  choose ρ hρ hρ' using h1
  refine ⟨ρ, fun n => ?_, fun n => abs_le.2 (hρ n), hρ'⟩
  have h2 := (hρ' (n + 3 ^ k)).sub (hρ' n)
  have h3 : Tendsto (fun M : ℕ => (∑ m ∈ Finset.range M, r (n + 3 ^ k + 3 ^ k * m)) / (M : ℝ) -
      (∑ m ∈ Finset.range M, r (n + 3 ^ k * m)) / M) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun M : ℕ => (2 / 100 : ℝ) / M) (fun M => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat _)
    have h4 := shift_sum (fun t : ℤ => r (n + 3 ^ k * t)) M 0
    have h5 : ∑ m ∈ Finset.range M, r (n + 3 ^ k + 3 ^ k * m) =
        ∑ m ∈ Finset.range M, r (n + 3 ^ k * (0 + 1 + (m : ℤ))) :=
      Finset.sum_congr rfl fun m _ => by
        congr 1
        ring
    simp only [zero_add, mul_zero, add_zero] at h4 h5
    rw [h5, h4, ← sub_div, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
    have a1 := abs_le.1 (hr (n + 3 ^ k * M))
    have a2 := abs_le.1 (hr n)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h4 := tendsto_nhds_unique h2 (h3.mono_left Nat.hyperfilter_le_atTop)
  linarith

theorem mean_sub (f : ℕ → ℝ) (a : ℝ) (M : ℕ) (hM : 0 < M) :
    (∑ m ∈ Finset.range M, f m) / M - a = (∑ m ∈ Finset.range M, (f m - a)) / M := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem lemD_sum {k : ℕ} (r s ρ : ℤ → ℝ) (N : ℕ) (z : ℤ) (η : ℝ) (hη : 0 ≤ η)
    (hs : ∀ n, |s n| ≤ 1 / 100)
    (hz : ∀ n, ∑ j ∈ Finset.range N, r (n + j) = z + s n)
    (hsη : ∀ (n : ℤ) (m : ℕ), |s n - s (n + 3 ^ k * m)| ≤ η)
    (hρ : ∀ n, Tendsto (fun M : ℕ => (∑ m ∈ Finset.range M, r (n + 3 ^ k * m)) / M)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ n))) (n : ℤ) :
    |∑ j ∈ Finset.range N, ρ (n + j) - z| ≤ 1 / 100 ∧
      |∑ j ∈ Finset.range N, ρ (n + j) - (z + s n)| ≤ η := by
  have h1 : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range N,
      (∑ m ∈ Finset.range M, r (n + j + 3 ^ k * m)) / (M : ℝ))
        (hyperfilter ℕ : Filter ℕ) (𝓝 (∑ j ∈ Finset.range N, ρ (n + j))) :=
    tendsto_finsetSum _ fun j _ => hρ (n + j)
  have h2 : ∀ M : ℕ, ∑ j ∈ Finset.range N, (∑ m ∈ Finset.range M, r (n + j + 3 ^ k * m)) / (M : ℝ)
      = (∑ m ∈ Finset.range M, (z + s (n + 3 ^ k * m))) / M := fun M => by
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hpos : ∀ᶠ M : ℕ in (hyperfilter ℕ : Filter ℕ), 0 < M :=
    Nat.hyperfilter_le_atTop (eventually_gt_atTop 0)
  constructor
  · refine le_of_tendsto (h1.sub_const (z : ℝ)).abs (hpos.mono fun M hM => ?_)
    rw [h2, mean_sub _ _ M hM]
    exact mean_bound _ _ (by norm_num) (fun m => by simpa using hs (n + 3 ^ k * m)) M
  · refine le_of_tendsto (h1.sub_const (z + s n : ℝ)).abs (hpos.mono fun M hM => ?_)
    rw [h2, mean_sub _ _ M hM]
    refine mean_bound _ _ hη (fun m => ?_) M
    have := hsη n m
    rw [abs_sub_comm] at this
    rwa [add_sub_add_left_eq_sub]

/-- Lemma D. -/
theorem lemD {k : ℕ} (r : ℤ → ℝ) (s : ℕ → ℤ → ℝ) (η : ℝ) (hr : ∀ n, |r n| ≤ 1 / 100)
    (hs : ∀ i n, |s i n| ≤ 1 / 100)
    (h : ∀ i n, ∃ z : ℤ, ∑ j ∈ Finset.range (u i), r (n + j) = z + s i n)
    (hsη : ∀ (i : ℕ) (n : ℤ) (m : ℕ), |s i n - s i (n + 3 ^ k * m)| ≤ η) :
    ∃ g : ℤ → ℝ, Per k g ∧ ∀ i n, ∃ z : ℤ, |g (n + u i) - g n - z - s i n| ≤ η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hsη 0 0 0)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_mean k r hr
  choose z hz using fun i => near_const r (s i) (u i) hr (hs i) (h i)
  have key := fun i => lemD_sum (k := k) r (s i) ρ (u i) (z i) η hη (hs i) (hz i) (hsη i) hρ2
  obtain ⟨g, hg, hg'⟩ := exists_prim hρ (lemC hρ hρ1 fun i n =>
    ⟨z (i + 1), by simpa only [u_succ] using (key (i + 1) n).1⟩)
  refine ⟨g, hg, fun i n => ⟨z i, ?_⟩⟩
  rw [← telescope hg' n (u i), sub_sub]
  exact (key i n).2

/-- Lemma E. -/
theorem lemE {k : ℕ} {g : ℤ → ℝ} (hg : Per k g)
    (h0 : ∀ n, ∃ z : ℤ, |g (n + 1) - g n - 1 / 2 - z| ≤ 1 / 100)
    (h1 : ∀ (i : ℕ) (n : ℤ), ∃ z : ℤ, |g (n + u (i + 1)) - g n - z| ≤ 1 / 100) : False := by
  let R : ℤ → ℤ := fun n => round (g (n + 1) - g n - 1 / 2)
  let ρ : ℤ → ℝ := fun n => g (n + 1) - g n - 1 / 2 - R n
  have hx : ∀ n, g (n + 3 ^ k + 1) - g (n + 3 ^ k) - 1 / 2 = g (n + 1) - g n - 1 / 2 := fun n => by
    rw [show n + 3 ^ k + 1 = n + 1 + 3 ^ k by ring, hg, hg]
  have hρ : Per k ρ := fun n => by
    simp only [ρ, R]
    rw [hx]
  have hρ1 : ∀ n, |ρ n| ≤ 1 / 100 := fun n => by
    obtain ⟨z, hz⟩ := h0 n
    exact (round_le _ z).trans hz
  have hsum : ∀ (n : ℤ) (N : ℕ), ∑ j ∈ Finset.range N, ρ (n + j) =
      g (n + N) - g n - N / 2 - ((∑ j ∈ Finset.range N, R (n + j) : ℤ) : ℝ) := fun n N => by
    rw [← telescope (g := g) (fun _ => rfl) n N]
    simp only [ρ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Int.cast_sum]
    simp
    ring
  have h2 := lemC hρ hρ1 fun i n => by
    obtain ⟨z, hz⟩ := h1 i n
    refine ⟨z - 3 ^ i - ∑ j ∈ Finset.range (2 * 3 ^ i), R (n + j), ?_⟩
    rw [hsum]
    rw [u_succ] at hz
    convert hz using 2
    push_cast
    ring
  have h3 := hsum 0 (3 ^ k)
  have h4 : ∑ j ∈ Finset.range (3 ^ k), ρ (0 + j) = 0 := by rw [sum_period hρ, h2]
  have h5 := hg 0
  rw [h4] at h3
  generalize ∑ j ∈ Finset.range (3 ^ k), R (0 + j) = z at h3
  push_cast at h3
  have h6 : (3 : ℝ) ^ k = -2 * z := by linarith
  have h7 : (3 : ℤ) ^ k = -2 * z := by exact_mod_cast h6
  have h8 : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  obtain ⟨m, hm⟩ := h8
  omega

end Core

namespace Core
open Topology Filter Set
open scoped Pointwise

/-! ### Words in the generating characters -/

/-- The odd generators. -/
def OdG : Set H := {x | ∃ n, x = ev 0 n ∨ x = (ev 0 n)⁻¹}

/-- The even generators and `1`. -/
def EvG : Set H := {x | x = 1 ∨ ∃ i n, x = ev (i + 1) n ∨ x = (ev (i + 1) n)⁻¹}

/-- Products of `a` odd and `m` even limits of generators. -/
def Wd (a m : ℕ) : Set H := closure OdG ^ a * closure EvG ^ m

def Cu (m : ℕ) : Set H := ⋃ a ∈ Finset.range (m + 1), Wd a m

theorem ev_small {W : Set Circle} (hW : W ∈ 𝓝 1) :
    ∃ ε > 0, ∀ i n g, nG g < ε → ev i n g ∈ W ∧ (ev i n)⁻¹ g ∈ W := by
  have h : c ⁻¹' W ∈ 𝓝 (0 : T) :=
    continuous_c.continuousAt.preimage_mem_nhds (by rw [c_zero]; exact hW)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε, hε, fun i n g hg => ?_⟩
  have h1 : ‖(Multiplicative.toAdd g).1 (i, n)‖ < ε := (norm_apply_le g (i, n)).trans_lt hg
  constructor
  · exact hb (mem_ball_zero_iff.2 h1)
  · have h2 : c (-(Multiplicative.toAdd g).1 (i, n)) ∈ W :=
      hb (mem_ball_zero_iff.2 ((norm_neg _).trans_lt h1))
    rw [c_neg] at h2
    exact h2

theorem isCompact_closure_gen {A : Set H}
    (hA : ∀ x ∈ A, x = 1 ∨ ∃ i n, x = ev i n ∨ x = (ev i n)⁻¹) : IsCompact (closure A) := by
  obtain ⟨W, hW, hWc, hW4, hWk⟩ := exists_W
  obtain ⟨ε, hε, hs⟩ := ev_small hW
  have hK := hWk _ (nG_ball_mem ε hε)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx g hg
  rcases hA x hx with rfl | ⟨i, n, rfl | rfl⟩
  · exact mem_of_mem_nhds hW
  · exact (hs i n g hg).1
  · exact (hs i n g hg).2

theorem isCompact_pow {A : Set H} (hA : IsCompact A) : ∀ a : ℕ, IsCompact (A ^ a)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | a + 1 => by rw [pow_succ]; exact (isCompact_pow hA a).mul hA

theorem isCompact_Wd (a m : ℕ) : IsCompact (Wd a m) := by
  refine (isCompact_pow (isCompact_closure_gen ?_) a).mul
    (isCompact_pow (isCompact_closure_gen ?_) m)
  · rintro x ⟨n, hn⟩
    exact Or.inr ⟨0, n, hn⟩
  · rintro x (hx | ⟨i, n, hn⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i + 1, n, hn⟩

theorem isCompact_Cu (m : ℕ) : IsCompact (Cu m) :=
  Finset.isCompact_biUnion _ fun a _ => isCompact_Wd a m

theorem zpow_mem_natAbs {A : Set H} {x : H} (hx : x ∈ A) (hx' : x⁻¹ ∈ A) (z : ℤ) :
    x ^ z ∈ A ^ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast, Int.natAbs_natCast]
    exact Set.pow_mem_pow hx
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
    exact Set.pow_mem_pow hx'

theorem ev_zpow_mem (i : ℕ) (n z : ℤ) :
    ∃ a b, a + b ≤ z.natAbs ∧ ev i n ^ z ∈ closure OdG ^ a * closure EvG ^ b := by
  cases i with
  | zero =>
    refine ⟨z.natAbs, 0, le_rfl, ?_⟩
    rw [pow_zero, mul_one]
    have h1 : ev 0 n ∈ OdG := ⟨n, Or.inl rfl⟩
    have h2 : (ev 0 n)⁻¹ ∈ OdG := ⟨n, Or.inr rfl⟩
    exact zpow_mem_natAbs (subset_closure h1) (subset_closure h2) z
  | succ i =>
    refine ⟨0, z.natAbs, by rw [zero_add], ?_⟩
    rw [pow_zero, one_mul]
    have h1 : ev (i + 1) n ∈ EvG := Or.inr ⟨i, n, Or.inl rfl⟩
    have h2 : (ev (i + 1) n)⁻¹ ∈ EvG := Or.inr ⟨i, n, Or.inr rfl⟩
    exact zpow_mem_natAbs (subset_closure h1) (subset_closure h2) z

theorem word_mem {ι : Type*} (s : Finset ι) (i : ι → ℕ) (n w : ι → ℤ) :
    ∃ a b, a + b ≤ ∑ e ∈ s, (w e).natAbs ∧
      ∏ e ∈ s, ev (i e) (n e) ^ w e ∈ closure OdG ^ a * closure EvG ^ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, le_rfl, ?_⟩
    rw [Finset.prod_empty, pow_zero, pow_zero, mul_one]
    exact Set.one_mem_one
  | insert e s he ih =>
    obtain ⟨a, b, hab, h⟩ := ih
    obtain ⟨a', b', hab', h'⟩ := ev_zpow_mem (i e) (n e) (w e)
    refine ⟨a' + a, b' + b, by rw [Finset.sum_insert he]; omega, ?_⟩
    rw [Finset.prod_insert he, pow_add, pow_add, mul_mul_mul_comm]
    exact Set.mul_mem_mul h' h

theorem word_mem_Cu {ι : Type*} (s : Finset ι) (i : ι → ℕ) (n w : ι → ℤ) (m : ℕ)
    (hm : ∑ e ∈ s, |(w e : ℝ)| ≤ m) : ∏ e ∈ s, ev (i e) (n e) ^ w e ∈ Cu m := by
  obtain ⟨a, b, hab, h⟩ := word_mem s i n w
  have h1 : ∑ e ∈ s, (w e).natAbs ≤ m := by
    have h2 : ((∑ e ∈ s, (w e).natAbs : ℕ) : ℝ) = ∑ e ∈ s, |(w e : ℝ)| := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← h2] at hm
    exact_mod_cast hm
  refine mem_iUnion₂.2 ⟨a, Finset.mem_range.2 (by omega), ?_⟩
  have h3 : (1 : H) ∈ EvG := Or.inl rfl
  have h4 : closure EvG ^ b ⊆ closure EvG ^ m :=
    Set.pow_subset_pow_right (subset_closure h3) (by omega)
  obtain ⟨y, hy, z, hz, hyz⟩ := Set.mem_mul.1 h
  exact Set.mem_mul.2 ⟨y, hy, z, h4 hz, hyz⟩

/-! ### Finite levels -/

theorem per_val {k : ℕ} {f : ℤ → ℝ} (hf : Per k f) (n : ℤ) :
    f (((n : ZMod (3 ^ k)).val : ℕ) : ℤ) = f n := by
  have h := hf.add_mul (n % 3 ^ k) (n / 3 ^ k)
  rw [Int.emod_add_mul_ediv] at h
  rw [h, ZMod.val_intCast]
  push_cast
  rfl

theorem mk_val {k : ℕ} {f : ℤ → ℝ} (hf) (hP : Per k f) :
    mk f hf = mk (fun n : ℤ => (fun x : ZMod (3 ^ k) => f ((x.val : ℕ) : ℤ)) (n : ZMod (3 ^ k)))
      (per_cast k fun x : ZMod (3 ^ k) => f ((x.val : ℕ) : ℤ)) := by
  refine G_ext fun q => ?_
  rw [mk_apply, mk_apply]
  simp only [dd, per_val hP]

theorem u_cast {i k : ℕ} (h : k < i) : (u i : ZMod (3 ^ k)) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [u_succ, ZMod.natCast_eq_zero_iff]
  exact Dvd.dvd.mul_left (pow_dvd_pow 3 (by omega)) 2

theorem level_flow (h : H) (ε : ℝ) (hε : 0 < ε)
    (hh : ∀ g, nG g < ε → ∃ x : T, c x = h g ∧ ‖x‖ ≤ 1 / 4) (k : ℕ) :
    ∃ w : Fin (k + 1) × ZMod (3 ^ k) → ℤ, ∑ e, |(w e : ℝ)| ≤ 1 / (4 * ε) ∧
      ∀ f hf, Per k f → h (mk f hf) =
        c ((∑ e, (w e : ℝ) * (f (((e.2.val : ℕ) : ℤ) + u e.1) - f ((e.2.val : ℕ) : ℤ)) : ℝ) : T) := by
  obtain ⟨L, hL1, hL2⟩ := lift_level h ε hε hh k
  obtain ⟨w, hw1, hw2⟩ := flow (X := ZMod (3 ^ k)) (E := Fin (k + 1) × ZMod (3 ^ k))
    (fun e => e.2) (fun e => e.2 + (u e.1 : ZMod (3 ^ k))) L (1 / (4 * ε))
    (fun f M hM hE => hL2 f M hM fun i n => by
      by_cases hi : k < i
      · rw [u_cast hi, add_zero, sub_self, abs_zero]
        exact hM
      · exact hE (⟨i, by omega⟩, n))
    (fun x => by
      rw [← c_eq_one_iff, ← hL1]
      rw [mk_eq_one, map_one]
      intro n
      by_cases hn : (n : ZMod (3 ^ k)) = x
      · exact ⟨1, by rw [hn, Pi.single_eq_same, Int.cast_one]⟩
      · exact ⟨0, by rw [Pi.single_eq_of_ne hn, Int.cast_zero]⟩)
  refine ⟨w, hw1, fun f hf hP => ?_⟩
  rw [mk_val hf hP]
  refine (hL1 fun x : ZMod (3 ^ k) => f ((x.val : ℕ) : ℤ)).trans ?_
  rw [hw2]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := per_val hP (((e.2.val : ℕ) : ℤ) + u e.1)
  rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h1
  rw [h1]

theorem c_sum {ι : Type*} (s : Finset ι) (w : ι → ℤ) (t : ι → ℝ) :
    ∏ e ∈ s, c ((t e : ℝ) : T) ^ w e = c ((∑ e ∈ s, (w e : ℝ) * t e : ℝ) : T) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, AddCircle.coe_zero, c_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddCircle.coe_add, c_add, ← zsmul_eq_mul,
      AddCircle.coe_zsmul]
    congr 1
    exact (AddCircle.toCircle_zsmul _ _).symm

/-- Evaluation at a point of `G`. -/
noncomputable def evg (g : G) : H →* Circle where
  toFun x := x g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evg_apply (g : G) (x : H) : evg g x = x g := rfl

theorem level (h : H) (ε : ℝ) (hε : 0 < ε)
    (hh : ∀ g, nG g < ε → ∃ x : T, c x = h g ∧ ‖x‖ ≤ 1 / 4) (m : ℕ) (hm : 1 / (4 * ε) ≤ m)
    (k : ℕ) : ∃ x ∈ Cu m, ∀ f hf, Per k f → x (mk f hf) = h (mk f hf) := by
  obtain ⟨w, hw1, hw2⟩ := level_flow h ε hε hh k
  refine ⟨_, word_mem_Cu Finset.univ (fun e => (e.1 : ℕ)) (fun e => ((e.2.val : ℕ) : ℤ)) w m
    (hw1.trans hm), fun f hf hP => ?_⟩
  rw [hw2 f hf hP, ← c_sum, ← evg_apply, map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_zpow, evg_apply, ev_mk]

/-- Characters that are small on a ball are words of bounded length. -/
theorem mem_Cu (h : H) (ε : ℝ) (hε : 0 < ε)
    (hh : ∀ g, nG g < ε → ∃ x : T, c x = h g ∧ ‖x‖ ≤ 1 / 4) (m : ℕ) (hm : 1 / (4 * ε) ≤ m) :
    h ∈ Cu m := by
  have hcl : ∀ k, IsClosed {x : H | ∀ f hf, Per k f → x (mk f hf) = h (mk f hf)} := fun k => by
    simp only [setOf_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_point _) continuous_const
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => Cu m ∩ {x : H | ∀ f hf, Per k f → x (mk f hf) = h (mk f hf)})
    (fun k x hx => ⟨hx.1, fun f hf hP => hx.2 f hf (hP.mono k.le_succ)⟩)
    (fun k => by
      obtain ⟨x, hx, hx'⟩ := level h ε hε hh m hm k
      exact ⟨x, hx, hx'⟩)
    ((isCompact_Cu m).inter_right (hcl 0))
    (fun k => (isCompact_Cu m).isClosed.inter (hcl k))
  rw [mem_iInter] at hx
  have he : x = h := PontryaginDual.ext fun g => by
    obtain ⟨f, hf, rfl⟩ := mk_surj g
    obtain ⟨k, hk⟩ := id hf
    exact (hx k).2 f hf hk
  exact he ▸ (hx 0).1

/-! ### The character `σ` -/

theorem circle_sq {z : Circle} (h : z * z = 1) : z = 1 ∨ z = -1 := by
  have h1 : (z : ℂ) * z = 1 := by rw [← Circle.coe_mul, h, Circle.coe_one]
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · exact Or.inl (Circle.ext (by rw [h2, Circle.coe_one]))
  · exact Or.inr (Circle.ext (by rw [h2, Circle.coe_neg, Circle.coe_one]))

theorem circle_neg_one_ne : (-1 : Circle) ≠ 1 := fun h => by
  have h1 : ((-1 : Circle) : ℂ) = 1 := by rw [h, Circle.coe_one]
  rw [Circle.coe_neg, Circle.coe_one] at h1
  norm_num at h1

noncomputable def gk (k : ℕ) : G := mk (fk k) ⟨k + 1, fk_per k⟩

theorem gk_sq (k : ℕ) (x : H) : evg (gk k) x = 1 ∨ evg (gk k) x = -1 := by
  refine circle_sq ?_
  rw [evg_apply, ← map_mul, gk, ← mk_mul _ _ _ _ ⟨k + 1, (fk_per k).add (fk_per k)⟩, mk_eq_one,
    map_one]
  intro n
  obtain ⟨z, hz⟩ := fk_two k n
  exact ⟨z, by rw [Pi.add_apply, ← hz, two_mul]⟩

theorem ev_gk (i : ℕ) (n : ℤ) (k : ℕ) {x : H} (hx : x = ev i n ∨ x = (ev i n)⁻¹) :
    evg (gk k) x = 1 ↔ ∃ z : ℤ, fk k (n + u i) - fk k n = z := by
  have h : evg (gk k) (ev i n) = 1 ↔ ∃ z : ℤ, fk k (n + u i) - fk k n = z := by
    rw [evg_apply, gk, ev_mk, c_eq_one_iff]
  rcases hx with rfl | rfl
  · exact h
  · rw [map_inv, inv_eq_one]
    exact h

theorem exists_sigma_hom : ∃ σ : H →* Circle,
    (∀ x ∈ closure OdG, σ x = -1) ∧ ∀ x ∈ closure EvG, σ x = 1 := by
  obtain ⟨σ, -, h2, h3⟩ := sigma_exists (fun k => evg (gk k))
    (fun k => continuous_eval_point (gk k)) gk_sq
  refine ⟨σ, h2 OdG ?_, h3 EvG ?_⟩
  · rintro y ⟨n, hy⟩ k k' hk ⟨h, h'⟩
    refine fk_odd n k k' hk ⟨?_, ?_⟩
    · simpa [u_zero] using (ev_gk 0 n k hy).1 h
    · simpa [u_zero] using (ev_gk 0 n k' hy).1 h'
  · rintro y (rfl | ⟨i, n, hy⟩) k k' k'' hk hk'
    · exact Or.inl (map_one _)
    · rw [ev_gk _ n k hy, ev_gk _ n k' hy, ev_gk _ n k'' hy]
      exact fk_even i n k k' k'' hk hk'

theorem hom_pow {A : Set H} (σ : H →* Circle) (v : Circle) (hA : ∀ x ∈ A, σ x = v) :
    ∀ (a : ℕ) (x : H), x ∈ A ^ a → σ x = v ^ a
  | 0, x, hx => by
    rw [pow_zero, Set.mem_one] at hx
    rw [hx, map_one, pow_zero]
  | a + 1, x, hx => by
    rw [pow_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.1 hx
    rw [map_mul, hom_pow σ v hA a y hy, hA z hz, pow_succ]

theorem sigma_Wd {σ : H →* Circle} (h2 : ∀ x ∈ closure OdG, σ x = -1)
    (h3 : ∀ x ∈ closure EvG, σ x = 1) {a m : ℕ} {x : H} (hx : x ∈ Wd a m) : σ x = (-1) ^ a := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.1 hx
  rw [map_mul, hom_pow σ _ h2 a y hy, hom_pow σ _ h3 m z hz, one_pow, mul_one]

theorem sigma_nhds {σ : H →* Circle} (h2 : ∀ x ∈ closure OdG, σ x = -1)
    (h3 : ∀ x ∈ closure EvG, σ x = 1) : {x : H | σ x = 1} ∈ 𝓝 (1 : H) := by
  obtain ⟨W, hW, hWc, hW4, hWk⟩ := exists_W
  refine mem_nhds_one_of_polar (X := G) (S := {x : H | σ x = 1}) hW hWc hWk (map_one σ)
    fun U hU => ?_
  obtain ⟨ε, hε, hU'⟩ := exists_nG_ball hU
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / (4 * ε))
  have hP : IsCompact (⋃ a ∈ (Finset.range (m + 1)).filter Odd, Wd a m) :=
    Finset.isCompact_biUnion _ fun a _ => isCompact_Wd a m
  refine ⟨_, hP.isClosed.isOpen_compl, ?_⟩
  ext x
  refine and_congr_right fun hx => ?_
  have hxC : x ∈ Cu m := mem_Cu x ε hε (fun g hg => hW4 _ (hx (hU' g hg))) m hm
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxC
  constructor
  · intro hxP
    show σ x = 1
    rw [sigma_Wd h2 h3 hxa]
    rcases Nat.even_or_odd a with he | ho
    · exact he.neg_one_pow
    · exact absurd (mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, ho⟩, hxa⟩) hxP
  · intro (hs : σ x = 1) hxP
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxP
    rw [sigma_Wd h2 h3 hxb, (Finset.mem_filter.1 hb).2.neg_one_pow] at hs
    exact circle_neg_one_ne hs

theorem sigma_continuous {σ : H →* Circle} (h2 : ∀ x ∈ closure OdG, σ x = -1)
    (h3 : ∀ x ∈ closure EvG, σ x = 1) : Continuous σ := by
  refine continuous_of_continuousAt_one σ ?_
  rw [ContinuousAt, map_one]
  exact tendsto_const_nhds.congr' (by
    filter_upwards [sigma_nhds h2 h3] with x hx
    exact hx.symm)

theorem exists_sigma : ∃ σ : PontryaginDual H, (∀ n, σ (ev 0 n) = -1) ∧ ∀ i n, σ (ev (i + 1) n) = 1 := by
  obtain ⟨σ, h2, h3⟩ := exists_sigma_hom
  refine ⟨({ toMonoidHom := σ, continuous_toFun := sigma_continuous h2 h3 } : H →ₜ* Circle),
    fun n => ?_, fun i n => ?_⟩
  · exact h2 _ (subset_closure ⟨n, Or.inl rfl⟩)
  · exact h3 _ (subset_closure (Or.inr ⟨i, n, Or.inl rfl⟩))

end Core
namespace Core

open Topology Filter Set

/-! ### Uniform periodicity of the generators -/

theorem ev_add_period {l k : ℕ} (hlk : l ≤ k) {f : ℤ → ℝ} (hf) (hP : Per l f) (i : ℕ) (n m : ℤ) :
    ev i (n + 3 ^ k * m) (mk f hf) = ev i n (mk f hf) := by
  have h := hP.mono hlk
  rw [ev_mk, ev_mk, h.add_mul,
    show n + 3 ^ k * m + (u i : ℤ) = n + u i + 3 ^ k * m by ring, h.add_mul]

/-- Shifts by multiples of `3 ^ k` are uniformly small in the dual. -/
theorem ev_shift {V : Set H} (hV : V ∈ 𝓝 (1 : H)) :
    ∃ k : ℕ, ∀ (i : ℕ) (n m : ℤ), ev i (n + 3 ^ k * m) * (ev i n)⁻¹ ∈ V := by
  by_contra hcon
  push Not at hcon
  choose i n m h using hcon
  obtain ⟨W, hW, hWc, hW4, hWk⟩ := exists_W
  obtain ⟨W', hW'o, hW'1, hW'⟩ := exists_open_nhds_one_mul_subset hW
  obtain ⟨ε, hε, hs⟩ := ev_small (hW'o.mem_nhds hW'1)
  have ht : Tendsto (fun k => ev (i k) (n k + 3 ^ k * m k) * (ev (i k) (n k))⁻¹) atTop
      (𝓝 (1 : H)) := by
    refine (hWk _ (nG_ball_mem ε hε)).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k g hg => ?_) (fun x _ hx => ?_)
    · exact hW' (Set.mul_mem_mul (hs _ _ g hg).1 (hs _ _ g hg).2)
    · refine PontryaginDual.ext fun g => ?_
      obtain ⟨f, hf, rfl⟩ := mk_surj g
      obtain ⟨l, hl⟩ := id hf
      have hcl : IsClosed {y : H | y (mk f hf) = 1} :=
        isClosed_eq (continuous_eval_point _) continuous_const
      have hev : ∀ᶠ k in atTop, ev (i k) (n k + 3 ^ k * m k) * (ev (i k) (n k))⁻¹ ∈
          {y : H | y (mk f hf) = 1} := by
        filter_upwards [eventually_ge_atTop l] with k hk
        show ev (i k) (n k + 3 ^ k * m k) (mk f hf) * (ev (i k) (n k) (mk f hf))⁻¹ = 1
        rw [ev_add_period hk hf hl, mul_inv_cancel]
      have h1 : ClusterPt x (𝓟 {y : H | y (mk f hf) = 1}) :=
        ClusterPt.mono hx (le_principal_iff.2 hev)
      have h2 := mem_closure_iff_clusterPt.2 h1
      rw [hcl.closure_eq] at h2
      exact h2
  obtain ⟨k, hk⟩ := (ht.eventually hV).exists
  exact h k hk

/-! ### The cocycle relation -/

theorem c_eq_iff (x y : ℝ) : c (x : T) = c (y : T) ↔ ∃ z : ℤ, x - y = z := by
  rw [← c_eq_one_iff, sub_eq_add_neg, AddCircle.coe_add, c_add, AddCircle.coe_neg, c_neg,
    mul_inv_eq_one]

theorem c_prod (s : Finset ℕ) (t : ℕ → ℝ) :
    ∏ j ∈ s, c ((t j : ℝ) : T) = c ((∑ j ∈ s, t j : ℝ) : T) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, AddCircle.coe_zero, c_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddCircle.coe_add, c_add]

theorem ev_sum (f : ℤ → ℝ) (hf) (n : ℤ) (N : ℕ) :
    ∏ j ∈ Finset.range N, ev 0 (n + j) (mk f hf) = c ((f (n + N) - f n : ℝ) : T) := by
  induction N with
  | zero => simp [c_zero]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, ev_mk, ← c_add, ← AddCircle.coe_add]
    refine congrArg (fun t : ℝ => c (t : T)) ?_
    have e : n + ((N + 1 : ℕ) : ℤ) = n + N + 1 := by push_cast; ring
    rw [u_zero, Nat.cast_one, e]
    ring

theorem ev_prod (i : ℕ) (n : ℤ) : ev i n = ∏ j ∈ Finset.range (u i), ev 0 (n + j) := by
  refine PontryaginDual.ext fun g => ?_
  obtain ⟨f, hf, rfl⟩ := mk_surj g
  show _ = evg (mk f hf) (∏ j ∈ Finset.range (u i), ev 0 (n + j))
  rw [map_prod]
  exact (ev_mk i n f hf).trans (ev_sum f hf n (u i)).symm

theorem c_half : c ((1 / 2 : ℝ) : T) = -1 := by
  have h : c ((1 / 2 : ℝ) : T) * c ((1 / 2 : ℝ) : T) = 1 := by
    rw [← c_add, ← AddCircle.coe_add, c_eq_one_iff]
    exact ⟨1, by norm_num⟩
  refine (circle_sq h).resolve_left fun h1 => ?_
  obtain ⟨z, hz⟩ := (c_eq_one_iff _).1 h1
  have h2 : (2 * z : ℝ) = 1 := by linarith
  have h3 : (2 * z : ℤ) = 1 := by exact_mod_cast h2
  omega

/-! ### The open subgroup -/

/-- `χ` is within `η` of the evaluation at `g` on all generators. -/
def Near (χ : PontryaginDual H) (g : G) (η : ℝ) : Prop :=
  ∀ i n, ∃ t : ℝ, |t| ≤ η ∧ χ (ev i n) = c (t : T) * ev i n g

/-- The elements of the bidual that are approximated by evaluations on the generators. -/
def K : Subgroup (PontryaginDual H) where
  carrier := {χ | ∀ η > 0, ∃ g, Near χ g η}
  one_mem' := fun η hη => ⟨1, fun i n => ⟨0, by rw [abs_zero]; exact hη.le, by
    rw [map_one (ev i n), AddCircle.coe_zero, c_zero, mul_one]
    rfl⟩⟩
  mul_mem' := by
    intro χ χ' h h' η hη
    obtain ⟨g, hg⟩ := h (η / 2) (half_pos hη)
    obtain ⟨g', hg'⟩ := h' (η / 2) (half_pos hη)
    refine ⟨g * g', fun i n => ?_⟩
    obtain ⟨t, ht, e⟩ := hg i n
    obtain ⟨t', ht', e'⟩ := hg' i n
    refine ⟨t + t', (abs_add_le t t').trans (by linarith), ?_⟩
    show χ (ev i n) * χ' (ev i n) = _
    rw [e, e', map_mul, AddCircle.coe_add, c_add, mul_mul_mul_comm]
  inv_mem' := by
    intro χ h η hη
    obtain ⟨g, hg⟩ := h η hη
    refine ⟨g⁻¹, fun i n => ?_⟩
    obtain ⟨t, ht, e⟩ := hg i n
    refine ⟨-t, by rwa [abs_neg], ?_⟩
    show (χ (ev i n))⁻¹ = _
    rw [e, map_inv, AddCircle.coe_neg, c_neg, mul_inv]

theorem evalAt_mem_K (g : G) : evalAt g ∈ K := fun η hη =>
  ⟨g, fun i n => ⟨0, by rw [abs_zero]; exact hη.le, by
    rw [AddCircle.coe_zero, c_zero, one_mul]
    rfl⟩⟩

theorem sigma_not_mem {σ : PontryaginDual H} (h1 : ∀ n, σ (ev 0 n) = -1)
    (h2 : ∀ i n, σ (ev (i + 1) n) = 1) : σ ∉ K := by
  intro hK
  obtain ⟨g, hg⟩ := hK (1 / 100) (by norm_num)
  obtain ⟨f, hf, rfl⟩ := mk_surj g
  obtain ⟨k, hk⟩ := id hf
  refine lemE hk (fun n => ?_) (fun i n => ?_)
  · obtain ⟨t, ht, e⟩ := hg 0 n
    rw [h1, ← c_half, ev_mk, ← c_add, ← AddCircle.coe_add, c_eq_iff, u_zero, Nat.cast_one] at e
    obtain ⟨z, hz⟩ := e
    refine ⟨-z, ?_⟩
    rw [show f (n + 1) - f n - 1 / 2 - ((-z : ℤ) : ℝ) = -t by push_cast; linarith, abs_neg]
    exact ht
  · obtain ⟨t, ht, e⟩ := hg (i + 1) n
    rw [h2, ev_mk, ← c_add, ← AddCircle.coe_add, eq_comm, c_eq_one_iff] at e
    obtain ⟨z, hz⟩ := e
    refine ⟨z, ?_⟩
    rw [show f (n + u (i + 1)) - f n - z = -t by linarith, abs_neg]
    exact ht

theorem mem_K_of_small (χ : PontryaginDual H)
    (h : ∀ i n, ∃ t : ℝ, |t| ≤ 1 / 100 ∧ χ (ev i n) = c (t : T)) : χ ∈ K := by
  choose s hs hχ using h
  intro η hη
  obtain ⟨δ, hδ0, hδη, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ δ ≤ 1 / 100 :=
    ⟨min η (1 / 100), lt_min hη (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hV : {x : H | ∃ y : T, c y = χ x ∧ ‖y‖ < δ} ∈ 𝓝 (1 : H) :=
    (map_continuous χ).continuousAt.preimage_mem_nhds (by
      rw [map_one]
      exact image_ball_mem δ hδ0)
  obtain ⟨k, hk⟩ := ev_shift hV
  have h1 : ∀ i n, ∃ z : ℤ, ∑ j ∈ Finset.range (u i), s 0 (n + j) = z + s i n := by
    intro i n
    have e : c ((s i n : ℝ) : T) = c ((∑ j ∈ Finset.range (u i), s 0 (n + j) : ℝ) : T) := by
      rw [← hχ, ev_prod, map_prod, ← c_prod]
      exact Finset.prod_congr rfl fun j _ => hχ 0 (n + j)
    obtain ⟨z, hz⟩ := (c_eq_iff _ _).1 e.symm
    exact ⟨z, by linarith⟩
  have h2 : ∀ (i : ℕ) (n : ℤ) (m : ℕ), |s i n - s i (n + 3 ^ k * m)| ≤ η := by
    intro i n m
    obtain ⟨y, hy, hyδ⟩ := hk i n m
    obtain ⟨t, rfl, ht⟩ := exists_rep y
    rw [map_mul, map_inv, hχ, hχ, ← c_neg, ← c_add, ← AddCircle.coe_neg, ← AddCircle.coe_add,
      c_eq_iff] at hy
    obtain ⟨z, hz⟩ := hy
    rw [← ht] at hyδ
    have a1 := abs_le.1 (hs i n)
    have a2 := abs_le.1 (hs i (n + 3 ^ k * m))
    have a3 := abs_lt.1 hyδ
    have hz0 : z = 0 := int_eq_zero z (by
      rw [← hz, abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
    rw [hz0, Int.cast_zero] at hz
    rw [abs_le]
    constructor <;> linarith [a3.1, a3.2]
  obtain ⟨g, hg, h3⟩ := lemD (k := k) (s 0) s η (hs 0) hs h1 h2
  refine ⟨mk g ⟨k, hg⟩, fun i n => ?_⟩
  obtain ⟨z, hz⟩ := h3 i n
  refine ⟨s i n - (g (n + u i) - g n - z), by rw [abs_sub_comm]; exact hz, ?_⟩
  rw [hχ, ev_mk, ← c_add, ← AddCircle.coe_add, c_eq_iff]
  exact ⟨-z, by push_cast; ring⟩

theorem K_mem_nhds : (K : Set (PontryaginDual H)) ∈ 𝓝 (1 : PontryaginDual H) := by
  have hC : IsCompact (closure {x : H | ∃ i n, x = ev i n}) := isCompact_closure_gen (by
    rintro x ⟨i, n, h⟩
    exact Or.inr ⟨i, n, Or.inl h⟩)
  obtain ⟨O, hO, hOo, hO1⟩ := mem_nhds_iff.1 (image_ball_mem (1 / 100) (by norm_num))
  have hU : {χ : PontryaginDual H | MapsTo χ (closure {x : H | ∃ i n, x = ev i n}) O} ∈
      𝓝 (1 : PontryaginDual H) :=
    ((ContinuousMap.isOpen_setOf_mapsTo hC hOo).preimage
      (ContinuousMonoidHom.isInducing_toContinuousMap H Circle).continuous).mem_nhds
      (fun x _ => hO1)
  filter_upwards [hU] with χ hχ
  refine mem_K_of_small χ fun i n => ?_
  obtain ⟨y, hy, hy'⟩ := hO (hχ (subset_closure ⟨i, n, rfl⟩))
  obtain ⟨t, rfl, ht⟩ := exists_rep y
  exact ⟨t, by rw [ht]; exact hy'.le, hy.symm⟩

/-! ### Characters of a discrete quotient -/

/-- The inclusion of `ℚ/ℤ` in `ℝ/ℤ`. -/
noncomputable def ratT : AddCircle (1 : ℚ) →+ T :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)

theorem ratT_ne_zero {x : AddCircle (1 : ℚ)} (hx : x ≠ 0) : ratT x ≠ 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  intro h
  have h1 : (((q : ℚ) : ℝ) : T) = 0 := h
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  refine hx ((AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨z, ?_⟩)
  have h2 : ((z • (1 : ℚ) : ℚ) : ℝ) = q := by
    rw [← hz]
    simp
  exact_mod_cast h2

theorem exists_hom_of_notMem {A : Type*} [CommGroup A] (L : Subgroup A) {a : A} (ha : a ∉ L) :
    ∃ ψ : A →* Circle, (∀ x ∈ L, ψ x = 1) ∧ ψ a ≠ 1 := by
  have hb : Additive.ofMul (QuotientGroup.mk' L a) ≠ 0 := fun h =>
    ha ((QuotientGroup.eq_one_iff a).1 h)
  obtain ⟨φ, hφ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hb
  refine ⟨{ toFun := fun x => c (ratT (φ (Additive.ofMul (QuotientGroup.mk' L x))))
            map_one' := by rw [map_one, ofMul_one, map_zero, map_zero, c_zero]
            map_mul' := fun x y => by rw [map_mul, ofMul_mul, map_add, map_add, c_add] },
    fun x hx => ?_, fun h => ?_⟩
  · show c (ratT (φ (Additive.ofMul (QuotientGroup.mk' L x)))) = 1
    have h1 : QuotientGroup.mk' L x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    rw [h1, ofMul_one, map_zero, map_zero, c_zero]
  · have h1 : c (ratT (φ (Additive.ofMul (QuotientGroup.mk' L a)))) = c 0 := h.trans c_zero.symm
    exact ratT_ne_zero hφ (c_inj h1)

theorem exists_witness : ∃ Φ : PontryaginDual (PontryaginDual H),
    (∀ g : G, Φ (evalAt g) = 1) ∧ Φ ≠ 1 := by
  obtain ⟨σ, h1, h2⟩ := exists_sigma
  obtain ⟨ψ, hψ, hσ⟩ := exists_hom_of_notMem K (sigma_not_mem h1 h2)
  have hc : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ?_
    rw [ContinuousAt, map_one]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [K_mem_nhds] with x hx
      exact (hψ x hx).symm)
  refine ⟨({ toMonoidHom := ψ, continuous_toFun := hc } : PontryaginDual H →ₜ* Circle),
    fun g => hψ _ (evalAt_mem_K g), fun h => hσ ?_⟩
  exact congrArg (fun x : PontryaginDual (PontryaginDual H) => x σ) h

end Core

open OMA.S_mo_282005 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282005.main) := by
  obtain ⟨Φ, h1, h2⟩ := Core.exists_witness
  exact Core.not_main_of_witness Core.G Φ h1 h2
