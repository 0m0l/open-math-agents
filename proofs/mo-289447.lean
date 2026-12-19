import OMAStatements.S_mo_289447
import Mathlib

open Filter Topology OMA.S_mo_289447

theorem OMA.solution : type_of% @OMA.S_mo_289447.main := by
  intro p _ L _ _ _ _ π hπ hgen
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  have hp : p.Prime := Fact.out
  have pne : (p : L) ≠ 0 := by
    have : (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) := by rw [map_natCast]
    rw [this, Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have plt : ‖(p : L)‖ < 1 := by
    have : (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) := by rw [map_natCast]
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have π0 : π ≠ 0 := by
    intro h
    obtain ⟨y, -, e⟩ := hgen _ plt
    rw [h, zero_mul] at e
    exact pne e
  have rpos : 0 < ‖π‖ := norm_pos_iff.mpr π0
  have anti : ∀ {m k : ℕ}, m ≤ k → ‖π‖^k ≤ ‖π‖^m :=
    fun h => pow_le_pow_of_le_one (norm_nonneg _) hπ.le h
  have small : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ‖π‖^m < ε :=
    fun ε h => exists_pow_lt_of_lt_one h hπ
  let V : ℕ → AddSubgroup (A L) := fun m =>
    { carrier := {f | ∀ n : ℤ, n < m → ‖f.1 n‖ ≤ ‖π‖^m}
      add_mem' := fun {a b} ha hb n hn =>
        (IsUltrametricDist.norm_add_le_max (a.1 n) (b.1 n)).trans (max_le (ha n hn) (hb n hn))
      zero_mem' := fun n _ => by
        show ‖(0 : L)‖ ≤ _
        rw [norm_zero]; positivity
      neg_mem' := fun {a} ha n hn => by
        show ‖-(a.1 n)‖ ≤ _
        rw [norm_neg]; exact ha n hn }
  have Vmem : ∀ (m : ℕ) (f : A L), f ∈ V m ↔ ∀ n : ℤ, n < m → ‖f.1 n‖ ≤ ‖π‖^m :=
    fun _ _ => Iff.rfl
  have Vanti : ∀ {m k : ℕ}, m ≤ k → ∀ f ∈ V k, f ∈ V m := by
    intro m k h f hf n hn
    exact (hf n (lt_of_lt_of_le hn (by exact_mod_cast h))).trans (anti h)
  have Uiff : ∀ (m : ℕ) (f : A L), (f : ℤ → L) ∈ U π m ↔ f ∈ V m := by
    intro m f
    have pm0 : π^m ≠ 0 := pow_ne_zero _ π0
    constructor
    · rintro ⟨g, h, hg, hg0, hh, e⟩ n hn
      have : f.1 n = π^m * h n := by
        have := congrFun e n
        simpa [hg0 n hn] using this
      rw [this, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hh.1 n)
    · intro hf
      refine ⟨fun n => if n < (m:ℤ) then 0 else f.1 n,
        fun n => if n < (m:ℤ) then f.1 n / π^m else 0, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro n
        dsimp only
        split_ifs
        · simp
        · exact f.2.1 n
      · intro n hn
        exact if_pos hn
      · intro n
        dsimp only
        split_ifs with hn
        · rw [norm_div, norm_pow, div_le_one (by positivity)]
          exact hf n hn
        · simp
      · have := f.2.2.div_const (π^m)
        rw [zero_div] at this
        refine this.congr' ?_
        filter_upwards [eventually_lt_atBot (m:ℤ)] with n hn
        rw [if_pos hn]
      · funext n
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [zero_add, mul_div_cancel₀ _ pm0]
        · rw [mul_zero, add_zero]
  letI T : TopologicalSpace (A L) := weakTopology π
  have opens : ∀ s : Set (A L), IsOpen s → ∀ g ∈ s, ∃ m : ℕ, 1 ≤ m ∧ ∀ x, x - g ∈ V m → x ∈ s := by
    intro s hs
    change TopologicalSpace.GenerateOpen _ s at hs
    induction hs with
    | basic s hs =>
      obtain ⟨f, m, hm, rfl⟩ := hs
      intro g hg
      refine ⟨m, hm, fun x hx => ?_⟩
      have hg' : g - f ∈ V m := (Uiff m _).mp hg
      refine (Uiff m _).mpr ?_
      have := (V m).add_mem hx hg'
      rwa [sub_add_sub_cancel] at this
    | univ => exact fun g _ => ⟨1, le_rfl, fun _ _ => trivial⟩
    | inter s t _ _ ihs iht =>
      intro g hg
      obtain ⟨m, hm, h1⟩ := ihs g hg.1
      obtain ⟨k, _, h2⟩ := iht g hg.2
      exact ⟨max m k, le_trans hm (le_max_left _ _), fun x hx =>
        ⟨h1 x (Vanti (le_max_left _ _) _ hx), h2 x (Vanti (le_max_right _ _) _ hx)⟩⟩
    | sUnion S _ ih =>
      intro g hg
      obtain ⟨s, hs, hgs⟩ := hg
      obtain ⟨m, hm, h⟩ := ih s hs g hgs
      exact ⟨m, hm, fun x hx => ⟨s, hs, h x hx⟩⟩
  have cosetOpen : ∀ (g : A L) (m : ℕ), 1 ≤ m → IsOpen {x : A L | x - g ∈ V m} := by
    intro g m hm
    refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, m, hm, ?_⟩
    ext x
    exact (Uiff m (x - g)).symm
  have hb : ∀ g : A L, (𝓝 g).HasBasis (fun m : ℕ => 1 ≤ m) (fun m => {x | x - g ∈ V m}) := by
    intro g
    refine ⟨fun t => ?_⟩
    constructor
    · intro ht
      obtain ⟨s, hst, hs, hg⟩ := mem_nhds_iff.mp ht
      obtain ⟨m, hm, h⟩ := opens s hs g hg
      exact ⟨m, hm, fun x hx => hst (h x hx)⟩
    · rintro ⟨m, hm, h⟩
      refine mem_of_superset ((cosetOpen g m hm).mem_nhds ?_) h
      show g - g ∈ V m
      rw [sub_self]; exact zero_mem _
  have cadd : Continuous (fun q : A L × A L => q.1 + q.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b⟩
    have h := (hb a).prod_nhds (hb b)
    refine (h.tendsto_iff (hb (a+b))).mpr (fun m hm => ⟨(m, m), ⟨hm, hm⟩, ?_⟩)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    show x + y - (a + b) ∈ V m
    rw [add_sub_add_comm]
    exact (V m).add_mem hx hy
  have cneg : Continuous (fun a : A L => -a) := by
    rw [continuous_iff_continuousAt]
    intro a
    refine ((hb a).tendsto_iff (hb (-a))).mpr (fun m hm => ⟨m, hm, fun x hx => ?_⟩)
    show -x - -a ∈ V m
    rw [neg_sub_neg, ← neg_sub]
    exact (V m).neg_mem hx
  have hG : IsTopologicalAddGroup (A L) :=
    { continuous_add := cadd, continuous_neg := cneg }
  have summ : ∀ (a b : A L) (n : ℤ), Summable (fun i : ℤ => a.1 i * b.1 (n - i)) := by
    intro a b n
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Int.cofinite_eq, tendsto_sup]
    constructor
    · refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp a.2.2)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (b.2.1 _)
    · have l : Tendsto (fun i : ℤ => n - i) atTop atBot := by
        refine tendsto_atBot.mpr (fun c => ?_)
        filter_upwards [eventually_ge_atTop (n - c)] with i hi
        omega
      refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (b.2.2.comp l))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (a.2.1 _)
  have far : ∀ (b : A L) (m : ℕ), ∃ K : ℕ, ∀ j : ℤ, j ≤ -(K:ℤ) → ‖b.1 j‖ ≤ ‖π‖^m := by
    intro b m
    have := (tendsto_zero_iff_norm_tendsto_zero.mp b.2.2).eventually
      (eventually_le_nhds (show (0:ℝ) < ‖π‖^m by positivity))
    obtain ⟨N, hN⟩ := eventually_atBot.mp this
    exact ⟨(-N).toNat, fun j hj => hN j (by omega)⟩
  have cmul : Continuous (fun q : A L × A L => q.1 * q.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b⟩
    have h := (hb a).prod_nhds (hb b)
    refine (h.tendsto_iff (hb (a*b))).mpr (fun m hm => ?_)
    obtain ⟨K, hK⟩ := far a m
    obtain ⟨M, hM⟩ := far b m
    set k := m + K + M with hk
    have mk : m ≤ k := by omega
    have k1 : 1 ≤ k := le_trans hm mk
    refine ⟨(k, k), ⟨k1, k1⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    show x * y - a * b ∈ V m
    intro n hn
    have e : (x * y - a * b : A L).1 n
        = ∑' i : ℤ, (x.1 i * y.1 (n - i) - a.1 i * b.1 (n - i)) := by
      rw [Summable.tsum_sub (summ x y n) (summ a b n)]
      rfl
    rw [e]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun i => ?_)
    set d := x - a with hd
    set f := y - b with hf
    have split : x.1 i * y.1 (n - i) - a.1 i * b.1 (n - i)
        = d.1 i * f.1 (n - i) + d.1 i * b.1 (n - i) + a.1 i * f.1 (n - i) := by
      have e1 : d.1 i = x.1 i - a.1 i := rfl
      have e2 : f.1 (n - i) = y.1 (n - i) - b.1 (n - i) := rfl
      rw [e1, e2]; ring
    have mul1 : ∀ u v : L, ‖u‖ ≤ ‖π‖^m → ‖v‖ ≤ 1 → ‖u * v‖ ≤ ‖π‖^m := by
      intro u v hu hv
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans hu
    have mul2 : ∀ u v : L, ‖u‖ ≤ 1 → ‖v‖ ≤ ‖π‖^m → ‖u * v‖ ≤ ‖π‖^m := by
      intro u v hu hv
      rw [mul_comm]; exact mul1 v u hv hu
    have t1 : ‖d.1 i * f.1 (n - i)‖ ≤ ‖π‖^m := by
      by_cases hi : i < (k:ℤ)
      · exact mul1 _ _ ((hx i hi).trans (anti mk)) (f.2.1 _)
      · exact mul2 _ _ (d.2.1 _) ((hy (n - i) (by omega)).trans (anti mk))
    have t2 : ‖d.1 i * b.1 (n - i)‖ ≤ ‖π‖^m := by
      by_cases hi : i < (k:ℤ)
      · exact mul1 _ _ ((hx i hi).trans (anti mk)) (b.2.1 _)
      · exact mul2 _ _ (d.2.1 _) (hM (n - i) (by omega))
    have t3 : ‖a.1 i * f.1 (n - i)‖ ≤ ‖π‖^m := by
      by_cases hi : n - i < (k:ℤ)
      · exact mul2 _ _ (a.2.1 _) ((hy (n - i) hi).trans (anti mk))
      · exact mul1 _ _ (hK i (by omega)) (f.2.1 _)
    rw [split]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le t1 t2)) t3)
  have t2 : T2Space (A L) := by
    refine ⟨fun x y hxy => ?_⟩
    have : ∃ n : ℤ, (x - y : A L).1 n ≠ 0 := by
      by_contra h
      apply hxy
      apply Subtype.ext
      funext n
      have : x.1 n - y.1 n = 0 := by_contra (fun c => h ⟨n, c⟩)
      exact sub_eq_zero.mp this
    obtain ⟨n, hn⟩ := this
    obtain ⟨m, hm⟩ := small _ (norm_pos_iff.mpr hn)
    set k := m + n.toNat + 1 with hk
    have k1 : 1 ≤ k := by omega
    refine ⟨{z | z - x ∈ V k}, {z | z - y ∈ V k}, cosetOpen x k k1, cosetOpen y k k1, ?_, ?_, ?_⟩
    · show x - x ∈ V k
      rw [sub_self]; exact zero_mem _
    · show y - y ∈ V k
      rw [sub_self]; exact zero_mem _
    · rw [Set.disjoint_left]
      intro z hz hz'
      have := (V k).sub_mem hz' hz
      rw [sub_sub_sub_cancel_left] at this
      have b := (this n (by omega)).trans (anti (show m ≤ k by omega))
      exact absurd (lt_of_le_of_lt b hm) (lt_irrefl _)
  refine ⟨hG, ?_, ⟨cmul⟩, t2, ?_⟩
  · have e : (fun m : ℕ => {f : A L | (f : ℤ → L) ∈ U π m})
        = (fun m => {x : A L | x - 0 ∈ V m}) := by
      funext m
      ext f
      show _ ↔ f - 0 ∈ V m
      rw [sub_zero]
      exact Uiff m f
    rw [e]
    exact hb 0
  · letI : UniformSpace (A L) := IsTopologicalAddGroup.rightUniformSpace (A L)
    have : IsUniformAddGroup (A L) := isUniformAddGroup_of_addCommGroup
    refine ⟨fun {F} hF => ?_⟩
    have hne : F.NeBot := hF.1
    have cs : ∀ m : ℕ, 1 ≤ m → ∃ s ∈ F, ∀ x ∈ s, ∀ y ∈ s, y - x ∈ V m := by
      intro m hm
      have u : {q : A L × A L | q.2 - q.1 ∈ V m} ∈ uniformity (A L) := by
        rw [uniformity_eq_comap_nhds_zero (A L)]
        refine preimage_mem_comap (m := fun q : A L × A L => q.2 - q.1)
          (t := {x : A L | x - 0 ∈ V m}) ((hb 0).mem_of_mem hm) |> fun h => ?_
        refine mem_of_superset h (fun q hq => ?_)
        have : q.2 - q.1 - 0 ∈ V m := hq
        rwa [sub_zero] at this
      obtain ⟨s, hs, h⟩ := mem_prod_same_iff.mp (hF.2 u)
      exact ⟨s, hs, fun x hx y hy => h (Set.mk_mem_prod hx hy)⟩
    have coeff : ∀ n : ℤ, ∃ c : L, Tendsto (fun f : A L => f.1 n) F (𝓝 c) := by
      intro n
      have : Cauchy (map (fun f : A L => f.1 n) F) := by
        rw [Metric.cauchy_iff]
        refine ⟨hne.map _, fun ε hε => ?_⟩
        obtain ⟨m, hm⟩ := small ε hε
        set k := m + n.toNat + 1 with hk
        obtain ⟨s, hs, h⟩ := cs k (by omega)
        refine ⟨(fun f : A L => f.1 n) '' s, image_mem_map hs, ?_⟩
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [dist_eq_norm]
        exact lt_of_le_of_lt ((h y hy x hx n (by omega)).trans (anti (show m ≤ k by omega))) hm
      exact CompleteSpace.complete this
    choose c hc using coeff
    have c1 : ∀ n, ‖c n‖ ≤ 1 := fun n =>
      le_of_tendsto' (hc n).norm (fun f => f.2.1 n)
    have c0 : Tendsto c atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := small ε hε
      set k := m + 1 with hk
      obtain ⟨s, hs, h⟩ := cs k (by omega)
      obtain ⟨f0, hf0⟩ := hne.nonempty_of_mem hs
      have ev := (Metric.tendsto_nhds.mp f0.2.2) ε hε
      filter_upwards [ev, eventually_lt_atBot (k:ℤ)] with n h1 h2
      rw [dist_zero_right] at h1 ⊢
      refine lt_of_le_of_lt (b := max (‖π‖^k) ‖f0.1 n‖) ?_
        (max_lt (lt_of_le_of_lt (anti (show m ≤ k by omega)) hm) h1)
      refine le_of_tendsto (hc n).norm ?_
      filter_upwards [hs] with f hf
      have e : f.1 n = (f - f0 : A L).1 n + f0.1 n := (sub_add_cancel (f.1 n) (f0.1 n)).symm
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (h f0 hf0 f hf n h2) le_rfl)
    let a : A L := ⟨c, c1, c0⟩
    refine ⟨a, (hb a).ge_iff.mpr (fun m hm => ?_)⟩
    obtain ⟨s, hs, h⟩ := cs m hm
    refine mem_of_superset hs (fun x hx n hn => ?_)
    show ‖x.1 n - c n‖ ≤ _
    refine le_of_tendsto ((tendsto_const_nhds.sub (hc n)).norm) ?_
    filter_upwards [hs] with f hf
    exact h f hf x hx n hn
