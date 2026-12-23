import OMAStatements.S_mo_14303

open Set Filter Topology MeasureTheory

namespace OMA.R_mo_14303_R1

private theorem glue_on {f : ℤ → ℝ → ℝ}
    (hm : ∀ n : ℤ, f n ((n : ℝ) + 1) = f (n + 1) ((n : ℝ) + 1))
    (n : ℤ) : EqOn ((fun t => f ⌊t⌋ t)) (f n) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with h | h
  · simp [Int.floor_eq_iff.mpr ⟨ht.1, h⟩]
  · subst t
    change f ⌊(n : ℝ) + 1⌋ ((n : ℝ) + 1) = f n ((n : ℝ) + 1)
    rw [Int.floor_add_one, Int.floor_intCast, hm]

private theorem continuous_glue {f : ℤ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hm : ∀ n : ℤ, f n ((n : ℝ) + 1) = f (n + 1) ((n : ℝ) + 1)) :
    Continuous ((fun t => f ⌊t⌋ t)) := by
  have hcov : (⋃ n : ℤ, Icc (n : ℝ) ((n : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_iUnion.mpr ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  have hbot : Tendsto (fun n : ℤ => (n : ℝ) + 1) atBot atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (⌊b⌋ - 1)] with n hn
    have hh : n + 1 ≤ ⌊b⌋ := by omega
    exact (by exact_mod_cast hh : (n : ℝ) + 1 ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
  have hfinite : LocallyFinite (fun n : ℤ => Icc (n : ℝ) ((n : ℝ) + 1)) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop hbot
  exact hfinite.continuous hcov (fun _ => isClosed_Icc)
    (fun n => (hc n).continuousOn.congr (glue_on hm n))

private theorem across_cells {R : ℝ → ℝ → Prop} (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (hcell : ∀ (n : ℤ) ⦃a b⦄, a ∈ Icc (n : ℝ) ((n : ℝ) + 1) → b ∈ Icc (n : ℝ) ((n : ℝ) + 1) → a ≤ b → R a b)
    {a b : ℝ} (hab : a ≤ b) : R a b := by
  have hcast : ∀ (n : ℤ), R (n : ℝ) ((n : ℝ) + 1) :=
    fun n => hcell n ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hn : ∀ (n : ℤ) (k : ℕ), R (n : ℝ) ((n + (k : ℤ) : ℤ) : ℝ) := by
    intro n k
    induction k with
    | zero => simpa using hcell n ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ le_rfl
    | succ k ih =>
      have h := htrans ih (hcast (n + (k : ℤ)))
      push_cast at h ⊢
      simpa [add_assoc] using h
  by_cases he : ⌊a⌋ = ⌊b⌋
  · exact hcell ⌊a⌋ ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
      ⟨by rw [he]; exact Int.floor_le b, by rw [he]; exact (Int.lt_floor_add_one b).le⟩ hab
  · have hlt : ⌊a⌋ + 1 ≤ ⌊b⌋ :=
      Int.add_one_le_iff.mpr (lt_of_le_of_ne (Int.floor_mono hab) he)
    have h₁ : R a ((⌊a⌋ : ℝ) + 1) :=
      hcell _ ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
        ⟨by linarith, le_rfl⟩ (Int.lt_floor_add_one a).le
    have h₂ : R ((⌊a⌋ : ℝ) + 1) (⌊b⌋ : ℝ) := by
      have hdiff : 0 ≤ ⌊b⌋ - (⌊a⌋ + 1) := sub_nonneg.mpr hlt
      have h := hn (⌊a⌋ + 1) (⌊b⌋ - (⌊a⌋ + 1)).toNat
      rw [Int.toNat_of_nonneg hdiff] at h
      convert h using 1
      · push_cast
        rfl
      · congr 1
        omega
    have h₃ : R (⌊b⌋ : ℝ) b :=
      hcell _ ⟨le_rfl, by linarith⟩ ⟨Int.floor_le b, (Int.lt_floor_add_one b).le⟩
        (Int.floor_le b)
    exact htrans (htrans h₁ h₂) h₃

private theorem integral_glue {f g : ℝ → ℝ}
    (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hl : ∀ n : ℤ, ∀ a b, a ∈ Icc (n : ℝ) ((n : ℝ) + 1) → b ∈ Icc (n : ℝ) ((n : ℝ) + 1) → a ≤ b →
      (∫ t in a..b, g t) = f b - f a)
    (a b : ℝ) : (∫ t in a..b, g t) = f b - f a := by
  have h : ∀ {a b : ℝ}, a ≤ b → (∫ t in a..b, g t) = f b - f a := by
    intro a b hab
    refine across_cells (R := fun a b => (∫ t in a..b, g t) = f b - f a) ?_ ?_ hab
    · intro a b c h₁ h₂
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c), h₁, h₂]
      ring
    · exact hl
  rcases le_total a b with hab | hba
  · exact h hab
  · rw [intervalIntegral.integral_symm, h hba, neg_sub]

private theorem acc_integrable {x : ℝ → ℝ} (hx : Continuous x) (a b : ℝ) :
    IntervalIntegrable (fun t => (-1 : ℝ) ^ (⌊t⌋ + ⌊x t⌋)) volume a b := by
  apply intervalIntegrable_iff.mpr
  have hm : Measurable (fun t => (-1 : ℝ) ^ (⌊t⌋ + ⌊x t⌋)) :=
    (measurable_of_countable (fun k : ℤ => (-1 : ℝ) ^ k)).comp (Int.measurable_floor.add (Int.measurable_floor.comp hx.measurable))
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIoc a b) volume :=
    integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  exact h1.mono' hm.aestronglyMeasurable (ae_of_all _ (fun t => by simp))

/-- A bi-infinite unbounded orbit of the explicit integer-time recurrence.
Here `d` is the time to cross a full spatial cell at the frozen energy, and
`θ` is the normalized spatial phase at the beginning of the time slab. -/
def H1 : Prop :=
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  ∃ d θ : ℤ → ℝ,
    (∀ n, 0 < d n ∧ d n < 1) ∧
    (∀ n, P (d n) (θ n + 1 / d n) = 1 + P (d (n + 1)) (θ (n + 1))) ∧
    (∀ n, W (d n) (θ n + 1 / d n) = W (d (n + 1)) (θ (n + 1))) ∧
    ¬ BddAbove (range fun n => |W (d n) (θ n)|)

/-- The normalized phase formulas give an integral solution over one time slab,
with the prescribed endpoint positions and velocities. -/
def H2 : Prop :=
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  ∀ (n : ℤ) (d θ : ℝ), 0 < d → d < 1 →
    ∃ X V : ℝ → ℝ, Continuous X ∧ Continuous V ∧
      X n = n + P d θ ∧ X ((n : ℝ) + 1) = n + P d (θ + 1 / d) ∧
      V n = W d θ ∧ V ((n : ℝ) + 1) = W d (θ + 1 / d) ∧
      ∀ a b : ℝ, a ∈ Icc (n : ℝ) ((n : ℝ) + 1) →
        b ∈ Icc (n : ℝ) ((n : ℝ) + 1) → a ≤ b →
        (∫ t in a..b, V t) = X b - X a ∧
        (∫ t in a..b, (-1 : ℝ) ^ (⌊t⌋ + ⌊X t⌋)) = V b - V a

theorem main : H1 → H2 → type_of% @OMA.S_mo_14303.main := by
  intro horbit hlocal
  dsimp only [H1] at horbit
  dsimp only [H2] at hlocal
  obtain ⟨d, θ, hd, hp, hv, hu⟩ := horbit
  choose X V hXc hVc hX₀ hX₁ hV₀ hV₁ hI using
    fun n => hlocal n (d n) (θ n) (hd n).1 (hd n).2
  let x (t : ℝ) := X ⌊t⌋ t
  let v (t : ℝ) := V ⌊t⌋ t
  let A (t : ℝ) := (-1 : ℝ) ^ (⌊t⌋ + ⌊x t⌋)
  have hX (n : ℤ) : X n ((n : ℝ) + 1) = X (n+1) ((n : ℝ) + 1) := by
    have he : ((n+1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hX₁ n, ← he, hX₀ (n+1), he, hp n]
    ring
  have hV (n : ℤ) : V n ((n : ℝ) + 1) = V (n+1) ((n : ℝ) + 1) := by
    have he : ((n+1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hV₁ n, ← he, hV₀ (n+1), hv n]
  have hx : Continuous x := continuous_glue hXc hX
  have hvc : Continuous v := continuous_glue hVc hV
  refine ⟨x, v, hx, hvc, ?_, ?_, ?_⟩
  · intro t
    have he : (∫ s in (0 : ℝ)..t, v s) = x t - x 0 := by
      apply integral_glue (fun a b => hvc.intervalIntegrable a b) _ 0 t
      intro n a b ha hb hab
      rw [show x a = X n a from glue_on hX n ha, show x b = X n b from glue_on hX n hb]
      rw [← (hI n a b ha hb hab).1]
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro s hs
      exact glue_on hV n ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
    linarith
  · intro t
    change v t = v 0 + ∫ s in (0 : ℝ)..t, A s
    have he : (∫ s in (0 : ℝ)..t, A s) = v t - v 0 := by
      apply integral_glue (acc_integrable hx) _ 0 t
      intro n a b ha hb hab
      rw [show v a = V n a from glue_on hV n ha, show v b = V n b from glue_on hV n hb]
      rw [← (hI n a b ha hb hab).2]
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro s hs
      have heq : x s = X n s := glue_on hX n ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
      simp only [heq]
    linarith
  · intro hb
    apply hu
    apply hb.mono
    rintro _ ⟨n, rfl⟩
    refine ⟨(n : ℝ), ?_⟩
    simp only [v, Int.floor_intCast, hV₀]

end OMA.R_mo_14303_R1
