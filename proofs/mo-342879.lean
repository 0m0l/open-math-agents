import OMAStatements.S_mo_342879

open Filter Topology OMA.S_mo_342879

section
variable {X : Type} {L : Set (X → ℝ)}

private theorem bdd_ind (A : Set X) : IsBdd (A.indicator fun _ => (1 : ℝ)) :=
  ⟨1, fun x => by by_cases h : x ∈ A <;> simp [h]⟩

private theorem fsub_mem (hL : IsFunLambda L) {f g : X → ℝ} (hf : f ∈ L) (hg : g ∈ L) :
    f - g ∈ L := by
  convert hL.add_mem f hf _ (hL.smul_mem (-1) g hg) using 1; ext x; simp [sub_eq_add_neg]

private theorem const_mem (hL : IsFunLambda L) (c : ℝ) : (fun _ => c) ∈ L := by
  convert hL.smul_mem c _ hL.one_mem using 1; ext x; simp

private theorem mono_lim' (hL : IsFunLambda L) (f : ℕ → X → ℝ) (g : X → ℝ) (hf : ∀ n, f n ∈ L)
    (hm : ∀ x, Monotone fun n => f n x) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hg : IsBdd g) : g ∈ L := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hL.bdd _ (hf 0)
  have h := hL.mono_lim (fun n => f n - f 0) (g - f 0) (fun n => fsub_mem hL (hf n) (hf 0))
    (fun n x => by simpa using hm x (Nat.zero_le n)) (fun x a b hab => by simpa using hm x hab)
    (fun x => by simpa using (ht x).sub_const (f 0 x))
    ⟨C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩
  convert hL.add_mem _ h _ (hf 0) using 1; ext x; simp

/-- Part 1: indicator sets of a functional `λ`-system form a Dynkin system. -/
private theorem compl_mem (hL : IsFunLambda L) {A : Set X} (hA : A ∈ indSets L) :
    Aᶜ ∈ indSets L := by
  show _ ∈ L
  convert fsub_mem hL hL.one_mem hA using 1; ext x; by_cases h : x ∈ A <;> simp [h]

private theorem iUnion_mem (hL : IsFunLambda L) (A : ℕ → Set X) (hA : ∀ n, A n ∈ indSets L)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : (⋃ n, A n) ∈ indSets L := by
  let S : ℕ → X → ℝ := fun n => ∑ i ∈ Finset.range n, (A i).indicator fun _ => (1 : ℝ)
  have hS : ∀ n, S n ∈ L := fun n => by
    induction n with
    | zero => simp only [S, Finset.sum_range_zero]; exact const_mem hL 0
    | succ n ih => simpa [S, Finset.sum_range_succ] using hL.add_mem _ ih _ (hA n)
  refine mono_lim' hL S _ hS (fun x => monotone_nat_of_le_succ fun n => ?_) (fun x => ?_)
    (bdd_ind _)
  · simp only [S, Finset.sum_apply, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · by_cases hx : x ∈ ⋃ n, A n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => ?_
      simp only [S, Finset.sum_apply]
      rw [Finset.sum_eq_single k (fun i _ hik => Set.indicator_of_notMem
        (Set.disjoint_left.1 (hd hik.symm) hk) _)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h),
        Set.indicator_of_mem hk, Set.indicator_of_mem hx]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      simp only [S, Finset.sum_apply, Set.indicator_of_notMem hx]
      exact Finset.sum_eq_zero fun i _ =>
        Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩)) _

/-- Part 2 helpers: multiplicatively closed functional `λ`-systems. -/
private theorem inter_mem (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) {A B : Set X}
    (hA : A ∈ indSets L) (hB : B ∈ indSets L) : A ∩ B ∈ indSets L := by
  show _ ∈ L
  convert hmul _ hA _ hB using 1; ext x; by_cases h : x ∈ A <;> by_cases h' : x ∈ B <;> simp [h, h']

/-- Newton iteration for `√u`. -/
private noncomputable def nw (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => nw u n + (u - nw u n ^ 2) / 2

private theorem nw_bound {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) :
    0 ≤ nw u n ∧ nw u n ≤ √u := by
  have hs := Real.sq_sqrt h0
  have hs1 : √u ≤ 1 := Real.sqrt_le_one.2 h1
  induction n with
  | zero => simp [nw]
  | succ n ih =>
    simp only [nw]
    have := mul_nonneg (sub_nonneg.2 ih.2) (by linarith [ih.2] : (0 : ℝ) ≤ 2 - √u - nw u n)
    constructor <;> nlinarith [ih.1, ih.2]

private theorem nw_tendsto {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Monotone (nw u) ∧ Tendsto (nw u) atTop (𝓝 √u) := by
  have hb := nw_bound h0 h1
  have hm : Monotone (nw u) := monotone_nat_of_le_succ fun n => by
    simp only [nw]; nlinarith [hb n, Real.sq_sqrt h0]
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (nw u) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup hm ⟨√u, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩⟩
  have h2 : Tendsto (fun n => nw u (n + 1)) atTop (𝓝 (l + (u - l ^ 2) / 2)) := by
    simp only [nw]; exact hl.add ((tendsto_const_nhds.sub (hl.pow 2)).div_const 2)
  have he := tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1)) h2
  have hl0 : 0 ≤ l := ge_of_tendsto' hl fun n => (hb n).1
  have : l = √u := by rw [← Real.sqrt_sq hl0]; congr 1; linarith
  exact ⟨hm, this ▸ hl⟩

private theorem abs_mem (hL : IsFunLambda L) (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) {f : X → ℝ}
    (hf : f ∈ L) : (fun x => |f x|) ∈ L := by
  obtain ⟨C, hC⟩ := hL.bdd f hf
  set K := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hu0 : ∀ x, 0 ≤ (f x / K) ^ 2 := fun x => sq_nonneg _
  have hu1 : ∀ x, (f x / K) ^ 2 ≤ 1 := fun x => by
    rw [div_pow, div_le_one (by positivity), ← sq_abs]
    have := (hC x).trans (le_abs_self C)
    nlinarith [abs_nonneg (f x)]
  have hu : (fun x => (f x / K) ^ 2) ∈ L := by
    convert hL.smul_mem (1 / K ^ 2) _ (hmul f hf f hf) using 1; ext x
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; rw [div_pow, ← sq]; ring
  have hn : ∀ n, (fun x => nw ((f x / K) ^ 2) n) ∈ L := fun n => by
    induction n with
    | zero => simpa [nw] using const_mem hL 0
    | succ n ih =>
      convert hL.add_mem _ ih _ (hL.smul_mem (1 / 2) _ (fsub_mem hL hu (hmul _ ih _ ih))) using 1
      ext x; simp only [nw, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
      ring
  have hsq := mono_lim' hL _ _ hn (fun x => (nw_tendsto (hu0 x) (hu1 x)).1)
    (fun x => (nw_tendsto (hu0 x) (hu1 x)).2)
    ⟨1, fun x => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (hu1 x)⟩
  convert hL.smul_mem K _ hsq using 1
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hK0]
  field_simp

private theorem max_mem (hL : IsFunLambda L) (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L)
    {f g : X → ℝ} (hf : f ∈ L) (hg : g ∈ L) : (fun x => max (f x) (g x)) ∈ L := by
  convert hL.smul_mem (1 / 2) _ (hL.add_mem _ (hL.add_mem f hf g hg) _
    (abs_mem hL hmul (fsub_mem hL hf hg))) using 1
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

private theorem level_mem (hL : IsFunLambda L) (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L)
    {f : X → ℝ} (hf : f ∈ L) (t : ℝ) : {x | t < f x} ∈ indSets L := by
  have hp : (fun x => max (f x - t) 0) ∈ L :=
    max_mem hL hmul (fsub_mem hL hf (const_mem hL t)) (const_mem hL 0)
  have hφ : ∀ n : ℕ, (fun x => min 1 ((n : ℝ) * max (f x - t) 0)) ∈ L := fun n => by
    have := max_mem hL hmul (hL.smul_mem (-1) _ (const_mem hL 1))
      (hL.smul_mem (-(n : ℝ)) _ hp)
    convert hL.smul_mem (-1) _ this using 1
    ext x; simp only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, mul_one]
    generalize (n : ℝ) * max (f x - t) 0 = y
    rcases le_total 1 y with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  refine mono_lim' hL _ _ hφ (fun x a b hab => min_le_min_left _ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hab) (le_max_right _ _))) (fun x => ?_) (bdd_ind _)
  by_cases hx : t < f x
  · obtain ⟨N, hN⟩ := exists_nat_ge (1 / (f x - t))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    rw [Set.indicator_of_mem (show x ∈ {x | t < f x} from hx), max_eq_left (by linarith)]
    refine min_eq_left ?_
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)] at hN
    nlinarith
  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
    rw [Set.indicator_of_notMem (show x ∉ {x | t < f x} from hx),
      max_eq_right (by linarith [not_lt.1 hx])]
    simp

private theorem fsum_mem (hL : IsFunLambda L) {ι : Type*} (s : Finset ι) (g : ι → X → ℝ)
    (hg : ∀ i ∈ s, g i ∈ L) : ∑ i ∈ s, g i ∈ L :=
  Finset.sum_induction _ (· ∈ L) (fun a b ha hb => hL.add_mem a ha b hb)
    (const_mem hL 0) hg

end

theorem OMA.solution : type_of% @OMA.S_mo_342879.main := by
  refine ⟨fun X L hL => ⟨⟨by simpa [indSets] using const_mem hL 0, fun A hA => compl_mem hL hA,
    fun A hA hd => iUnion_mem hL A hA hd⟩, fun hmul => ?_⟩, fun X M => ?_⟩
  · let D : MeasurableSpace.DynkinSystem X :=
      { Has := fun A => A ∈ indSets L
        has_empty := by simpa [indSets] using const_mem hL 0
        has_compl := fun h => compl_mem hL h
        has_iUnion_nat := fun hd h => iUnion_mem hL _ h hd }
    let M := D.toMeasurableSpace fun s t hs ht => inter_mem hmul hs ht
    refine ⟨M, fun A => Iff.rfl, fun f => ⟨fun hf => ⟨hL.bdd f hf, ?_⟩, fun ⟨hb, hm⟩ => ?_⟩⟩
    · let _ : MeasurableSpace X := M
      exact measurable_of_Ioi fun t => level_mem hL hmul hf t
    · obtain ⟨C, hC⟩ := hb
      let _ : MeasurableSpace X := M
      have hfC : ∀ x, |f x| ≤ |C| := fun x => (hC x).trans (le_abs_self C)
      set g : X → ℝ := fun x => f x + |C| with hg
      have hg0 : ∀ x, 0 ≤ g x := fun x => by have := neg_abs_le (f x); linarith [hfC x]
      have hg2 : ∀ x, g x ≤ 2 * |C| := fun x => by have := le_abs_self (f x); linarith [hfC x]
      have hgm : Measurable g := hm.add_const _
      let s : ℕ → X → ℝ := fun n x => (⌊2 ^ n * g x⌋₊ : ℝ) / 2 ^ n
      have hs : ∀ n, s n ∈ L := fun n => by
        have hE : ∀ k : ℕ, {x | ⌊2 ^ n * g x⌋₊ = k} ∈ indSets L := fun k =>
          (hgm.const_mul (2 ^ n)).nat_floor (measurableSet_singleton k)
        convert fsum_mem hL (Finset.range (⌊2 ^ n * (2 * |C|)⌋₊ + 1))
          (fun k => ((k : ℝ) / 2 ^ n) • {x | ⌊2 ^ n * g x⌋₊ = k}.indicator fun _ => (1 : ℝ))
          (fun k _ => hL.smul_mem _ _ (hE k)) using 1
        ext x
        rw [Finset.sum_apply, Finset.sum_eq_single ⌊2 ^ n * g x⌋₊]
        · simp [s]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exfalso; apply h
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact Nat.floor_le_floor (by have := hg2 x; gcongr)
      have hgL : g ∈ L := by
        refine mono_lim' hL s g hs (fun x => monotone_nat_of_le_succ fun n => ?_) (fun x => ?_)
          ⟨2 * |C|, fun x => abs_le.2 ⟨by linarith [hg0 x, abs_nonneg C], hg2 x⟩⟩
        · have ha : 0 ≤ 2 ^ n * g x := mul_nonneg (by positivity) (hg0 x)
          have h1 : 2 * ⌊2 ^ n * g x⌋₊ ≤ ⌊2 ^ (n + 1) * g x⌋₊ :=
            Nat.le_floor (by push_cast; rw [pow_succ]; nlinarith [Nat.floor_le ha])
          have h2 : (2 : ℝ) * ⌊2 ^ n * g x⌋₊ ≤ ⌊2 ^ (n + 1) * g x⌋₊ := by exact_mod_cast h1
          simp only [s]
          rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
          rw [pow_succ] at h2
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
        · have hp : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) : Tendsto (fun n : ℕ =>
                g x - (1 / 2 : ℝ) ^ n) atTop (𝓝 (g x)))
            tendsto_const_nhds (fun n => ?_) (fun n => ?_)
          · show g x - (1 / 2 : ℝ) ^ n ≤ (⌊2 ^ n * g x⌋₊ : ℝ) / 2 ^ n
            rw [le_div_iff₀ (by positivity)]
            nlinarith [Nat.lt_floor_add_one (2 ^ n * g x), hp n]
          · show (⌊2 ^ n * g x⌋₊ : ℝ) / 2 ^ n ≤ g x
            rw [div_le_iff₀ (by positivity)]
            nlinarith [Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n) (hg0 x))]
      convert fsub_mem hL hgL (const_mem hL |C|) using 1
      ext x; simp [hg]
  · intro L
    refine ⟨⟨fun f hf => hf.1, ⟨⟨1, by simp⟩, measurable_const⟩, fun f hf g hg => ?_,
      fun c f hf => ?_, fun f g hf _ _ ht hb => ⟨hb, measurable_of_tendsto_metrizable
        (fun n => (hf n).2) (tendsto_pi_nhds.2 ht)⟩⟩, fun f hf g hg => ?_, fun A =>
      ⟨fun h => (measurable_indicator_const_iff (1 : ℝ)).1 h.2,
        fun h => ⟨bdd_ind A, measurable_const.indicator h⟩⟩⟩
    · obtain ⟨⟨C₁, h₁⟩, m₁⟩ := hf
      obtain ⟨⟨C₂, h₂⟩, m₂⟩ := hg
      exact ⟨⟨C₁ + C₂, fun x => (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩, m₁.add m₂⟩
    · obtain ⟨⟨C, h⟩, m⟩ := hf
      refine ⟨⟨|c| * C, fun x => ?_⟩, m.const_smul c⟩
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)
    · obtain ⟨⟨C₁, h₁⟩, m₁⟩ := hf
      obtain ⟨⟨C₂, h₂⟩, m₂⟩ := hg
      refine ⟨⟨C₁ * C₂, fun x => ?_⟩, m₁.mul m₂⟩
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) ((abs_nonneg _).trans (h₁ x))
