import OMAStatements.S_mo_297380

open MeasureTheory Set Filter OMA.S_mo_297380
open scoped ENNReal Topology

private theorem orderedPaths {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (ε : ℕ → Ω → ℝ)
    (he : ∀ n, @Measurable Ω ℝ (F n) _ (ε n))
    (hpos : ∀ n (s : Set Ω), @MeasurableSet Ω (F n) s → 0 < μ s →
      0 < μ (s ∩ {ω | 0 ≤ ε (n+1) ω}))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n (s : Set Ω) (a b : Ω → ℝ) (d : ℝ),
      @MeasurableSet Ω (F n) s →
      @Measurable Ω ℝ (F n) _ a → @Measurable Ω ℝ (F n) _ b →
      (∀ ω, b ω - a ω ≤ d) →
      μ (s ∩ {ω | a ω < ε (n+1) ω ∧ ε (n+1) ω ≤ b ω}) ≤ ENNReal.ofReal (C*d)*μ s)
    (β x y : ℝ) (hβ : 0 < β) (hlt : β < 1) (hx : 0 < x) (hxy : x ≤ y) :
    0 < μ {ω | ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω} := by
  classical
  have hp (u : ℝ) (n : ℕ) : @Measurable Ω ℝ (F n) _ (path ε β u n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact ((ih.mono (F.mono (Nat.le_succ n)) le_rfl).const_mul β).add (he _)
  have hgap (n : ℕ) (ω : Ω) :
      path ε β y n ω - path ε β x n ω = β^n * (y-x) := by
    induction n with
    | zero => simp [path]
    | succ n ih => simp only [path, pow_succ]; linear_combination β * ih
  have horder (n : ℕ) (ω : Ω) : path ε β x n ω ≤ path ε β y n ω := by
    have := mul_nonneg (pow_nonneg hβ.le n) (sub_nonneg.mpr hxy)
    linarith [hgap n ω]
  let S : ℕ → Set Ω := Nat.rec univ (fun n s => s ∩ {ω | 0 ≤ ε (n+1) ω})
  have hS (n : ℕ) : @MeasurableSet Ω (F n) (S n) ∧ 0 < μ (S n) := by
    induction n with
    | zero => exact ⟨MeasurableSet.univ, by simp [S]⟩
    | succ n ih =>
      exact ⟨((F.mono (Nat.le_succ n)) _ ih.1).inter (measurableSet_le measurable_const (he _)),
        hpos n _ ih.1 ih.2⟩
  have hprefix (N : ℕ) {ω : Ω} (hw : ω ∈ S N) (n : ℕ) (hn : n ≤ N) :
      0 < path ε β x n ω := by
    induction N generalizing n with
    | zero => simpa [Nat.eq_zero_of_le_zero hn, path] using hx
    | succ N ih =>
      obtain ⟨hw, heps⟩ := hw
      rcases Nat.eq_or_lt_of_le hn with rfl | hn
      · exact add_pos_of_pos_of_nonneg (mul_pos hβ (ih hw N le_rfl)) heps
      · exact ih hw n (Nat.le_of_lt_succ hn)
  let K := C * (y-x)
  have hK : 0 ≤ K := mul_nonneg hC (sub_nonneg.mpr hxy)
  have hlimit : Tendsto (fun N : ℕ => (K * (1-β)⁻¹) * β^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hlt).const_mul (K*(1-β)⁻¹)
  obtain ⟨N,hN⟩ := (hlimit.eventually_lt_const (by norm_num : (0:ℝ)<1)).exists
  let A := K * β^N
  have hA : 0 ≤ A := mul_nonneg hK (pow_nonneg hβ.le N)
  let bad (j : ℕ) := S N ∩ {ω | ¬ (0 < path ε β x (N+j+1) ω ↔ 0 < path ε β y (N+j+1) ω)}
  have hbad (j : ℕ) : μ (bad j) ≤ ENNReal.ofReal (A * β^j) * μ (S N) := by
    let n := N+j
    let a := fun ω => -β * path ε β y n ω
    let b := fun ω => -β * path ε β x n ω
    have hm : @MeasurableSet Ω (F n) (S N) := F.mono (Nat.le_add_right N j) _ (hS N).1
    have sub : bad j ⊆ S N ∩ {ω | a ω < ε (n+1) ω ∧ ε (n+1) ω ≤ b ω} := by
      rintro ω ⟨hs,hn⟩
      refine ⟨hs, ?_⟩
      have hy : 0 < path ε β y (n+1) ω := by
        by_contra! h
        exact hn (iff_of_false (not_lt.mpr ((horder _ _).trans h)) (not_lt.mpr h))
      have hx' : path ε β x (n+1) ω ≤ 0 := le_of_not_gt (fun h => hn (iff_of_true h hy))
      simp only [path] at hy hx'
      dsimp [a,b]; constructor <;> linarith
    have gap : ∀ ω, b ω - a ω ≤ β^n * (y-x) := by
      intro ω
      have heq : b ω - a ω = β * (β^n * (y-x)) := by
        dsimp [a,b]; linear_combination β * hgap n ω
      rw [heq]
      exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hβ.le n) (sub_nonneg.mpr hxy)) hlt.le
    have eq : C*(β^n*(y-x)) = A*β^j := by dsimp [n,A,K]; rw [pow_add]; ring
    exact (measure_mono sub).trans (eq ▸ hbound n _ a b _ hm ((hp y n).const_mul (-β))
      ((hp x n).const_mul (-β)) gap)
  have hsum := (hasSum_geometric_of_lt_one hβ.le hlt).mul_left A
  have hsmall : (∑' j : ℕ, ENNReal.ofReal (A * β^j)) < 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hA (pow_nonneg hβ.le j)) hsum.summable,
      hsum.tsum_eq, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    dsimp [A]; linarith only [show K * β^N * (1-β)⁻¹ = K*(1-β)⁻¹*β^N by ring, hN]
  have hbadUnion : μ (⋃ j, bad j) < μ (S N) := by
    calc
      μ (⋃ j, bad j) ≤ ∑' j, μ (bad j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (A * β^j) * μ (S N) := ENNReal.tsum_le_tsum hbad
      _ = (∑' j : ℕ, ENNReal.ofReal (A * β^j)) * μ (S N) := ENNReal.tsum_mul_right
      _ < 1 * μ (S N) := ENNReal.mul_left_strictMono (ne_of_gt (hS N).2) (measure_ne_top _ _) hsmall
      _ = _ := one_mul _
  by_contra! hz
  have sub : S N ⊆ {ω | ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω} ∪ ⋃ j, bad j := by
    intro ω hs
    by_cases h : ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω
    · exact Or.inl h
    · obtain ⟨n,hn⟩ := not_forall.mp h
      have hl : N < n := by
        by_contra! hle
        have hx' := hprefix N hs n hle
        exact hn (iff_of_true hx' (hx'.trans_le (horder n ω)))
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hl)
      exact Or.inr (mem_iUnion.mpr ⟨j, hs, by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hn⟩)
  have hh := (measure_mono (μ := μ) sub).trans (measure_union_le _ _)
  rw [nonpos_iff_eq_zero.mp hz, zero_add] at hh
  exact (not_le.mpr hbadUnion) hh

theorem OMA.solution : type_of% @OMA.S_mo_297380.main := by
  intro Ω m μ _ F ε he _ hpos ⟨C,hC,hbound⟩ β x y hβ hlt hx hy
  rcases le_total x y with h | h
  · exact orderedPaths μ F ε he hpos C hC hbound β x y hβ hlt hx h
  · simpa only [iff_comm] using orderedPaths μ F ε he hpos C hC hbound β y x hβ hlt hy h
