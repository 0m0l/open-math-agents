import OMAReductions.R_mo_452181_R2

-- Credit: @bigdegenenergy

open MeasureTheory Filter Topology Set Function

namespace ExactTail

private theorem centered_tail {X : Type} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace X)
    (hm : Antitone m) (hle : ∀ n, m n ≤ m₀)
    (htriv : ∀ S : Set X, (∀ n, MeasurableSet[m n] S) → μ S = 0 ∨ μ S = 1)
    (A : Set X) (hA : MeasurableSet A) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ k ≥ n, ∀ S : Set X, MeasurableSet[m k] S →
      |μ.real (A ∩ S) - μ.real A * μ.real S| < ε := by
  classical
  let f (S : Set X) := μ.real (A ∩ S) - μ.real A * μ.real S
  change ∃ n, ∀ k ≥ n, ∀ S, MeasurableSet[m k] S → |f S| < ε
  have hmod (S R : Set X) (hR : MeasurableSet R) :
      f (S ∪ R) + f (S ∩ R) = f S + f R := by
    have h₁ := measureReal_union_add_inter (μ := μ) (s := S) hR
    have he : (A ∩ S) ∩ (A ∩ R) = A ∩ (S ∩ R) := by ext x; simp; tauto
    have h₂ := measureReal_union_add_inter (μ := μ) (s := A ∩ S) (hA.inter hR)
    rw [← inter_union_distrib_left, he] at h₂
    dsimp [f]
    linear_combination h₂ - μ.real A * h₁
  have hcomp (S : Set X) (hS : MeasurableSet S) : f Sᶜ = -f S := by
    have he := hmod S Sᶜ hS.compl
    have h0 : f ∅ = 0 := by simp [f]
    have h1 : f univ = 0 := by simp [f]
    rw [union_compl_self, inter_compl_self, h0, h1] at he
    linarith
  have hbound (S : Set X) : f S ≤ 1 := by
    have h₁ : μ.real (A ∩ S) ≤ μ.real (univ : Set X) :=
      measureReal_mono (subset_univ _)
    have h₂ : 0 ≤ μ.real A * μ.real S := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    simp only [probReal_univ] at h₁
    dsimp [f]
    linarith
  let E (n : ℕ) := {r : ℝ | ∃ S : Set X, MeasurableSet[m n] S ∧ f S = r}
  let M (n : ℕ) := sSup (E n)
  have hb (n : ℕ) : BddAbove (E n) := by
    refine ⟨1, ?_⟩
    rintro r ⟨S, _, rfl⟩
    exact hbound S
  have hn (n : ℕ) : (E n).Nonempty := ⟨f ∅, ∅, @MeasurableSet.empty X (m n), rfl⟩
  have hsup (n : ℕ) (S : Set X) (hS : MeasurableSet[m n] S) : f S ≤ M n :=
    le_csSup (hb n) ⟨S, hS, rfl⟩
  by_contra! hf
  have hM (n : ℕ) : ε ≤ M n := by
    obtain ⟨k, hk, S, hS, he⟩ := hf n
    have hs : MeasurableSet[m n] S := hm hk S hS
    rcases le_abs.mp he with h | h
    · exact h.trans (hsup n S hs)
    · have hh := hsup n Sᶜ hs.compl
      rw [hcomp S (hle n S hs)] at hh
      linarith
  -- Choose near-maximizers, with a telescoping budget for the union error.
  let b (n : ℕ) : ℝ := ε / 2 / 2 ^ n
  have hbpos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hbnext (n : ℕ) : b (n + 1) = b n / 2 := by
    dsimp [b]
    rw [pow_succ, div_mul_eq_div_div]
  have hblt (n : ℕ) : b (n + 1) < b n := by rw [hbnext]; linarith [hbpos n]
  have hbhalf (n : ℕ) : b n ≤ ε / 2 := by
    have hh := (antitone_nat_of_succ_le fun n => (hblt n).le) (Nat.zero_le n)
    simpa [b] using hh
  have hex (n : ℕ) : ∃ S : Set X, MeasurableSet[m n] S ∧
      M n - b n + b (n + 1) < f S := by
    have hh : M n - b n + b (n + 1) < M n := by linarith [hblt n]
    obtain ⟨r, ⟨S, hS, rfl⟩, hr⟩ := (lt_csSup_iff (hb n) (hn n)).mp hh
    exact ⟨S, hS, hr⟩
  choose S hS hnear using hex
  let V (n d : ℕ) := ⋃ j : ℕ, ⋃ (_ : n ≤ j ∧ j ≤ n + d), S j
  let U (n : ℕ) := ⋃ j : ℕ, ⋃ (_ : n ≤ j), S j
  have hV (n d : ℕ) : MeasurableSet[m n] (V n d) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => hm hj.1 (S j) (hS j)
  have hU (n : ℕ) : MeasurableSet[m n] (U n) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => hm hj (S j) (hS j)
  have hV0 (n : ℕ) : V n 0 = S n := by
    ext x
    simp only [V, Nat.add_zero, mem_iUnion]
    constructor
    · rintro ⟨j, hj, hx⟩
      rwa [show j = n by omega] at hx
    · exact fun hx => ⟨n, ⟨le_rfl, le_rfl⟩, hx⟩
  have hVsucc (n d : ℕ) : V n (d + 1) = S n ∪ V (n + 1) d := by
    ext x
    simp only [V, mem_iUnion, mem_union]
    constructor
    · rintro ⟨j, hj, hx⟩
      by_cases he : j = n
      · exact Or.inl (he ▸ hx)
      · exact Or.inr ⟨j, ⟨by omega, by omega⟩, hx⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨n, ⟨le_rfl, by omega⟩, hx⟩
      · exact ⟨j, ⟨by omega, by omega⟩, hx⟩
  have hVlower (d n : ℕ) : ε - b n ≤ f (V n d) := by
    induction d generalizing n with
    | zero => rw [hV0]; linarith [hnear n, hbpos (n + 1), hM n]
    | succ d ih =>
      rw [hVsucc]
      have hv := hm (Nat.le_succ n) _ (hV (n + 1) d)
      have h₁ := hmod (S n) (V (n + 1) d) (hle n _ hv)
      have h₂ := hsup n _ ((hS n).inter hv)
      linarith [hnear n, ih (n + 1)]
  have hVmono (n : ℕ) : Monotone (V n) := by
    intro i j hij x hx
    simp only [V, mem_iUnion] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, ⟨hk.1, by omega⟩, hx⟩
  have hVU (n : ℕ) : (⋃ d, V n d) = U n := by
    ext x
    simp only [V, U, mem_iUnion]
    constructor
    · rintro ⟨d, j, hj, hx⟩
      exact ⟨j, hj.1, hx⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨j, j, ⟨hj, by omega⟩, hx⟩
  have hUlower (n : ℕ) : ε / 2 ≤ f (U n) := by
    have ht (P : Set X) : Tendsto (fun d => μ.real (P ∩ V n d)) atTop
        (𝓝 (μ.real (P ∩ U n))) := by
      have hh := tendsto_measure_iUnion_atTop (μ := μ)
        (show Monotone (fun d => P ∩ V n d) from fun i j hij =>
          inter_subset_inter_right _ (hVmono n hij))
      rw [← inter_iUnion, hVU] at hh
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hh
    have ht' : Tendsto (fun d => f (V n d)) atTop (𝓝 (f (U n))) := by
      simpa only [f, univ_inter] using (ht A).sub ((ht univ).const_mul (μ.real A))
    exact ge_of_tendsto' ht' fun d => by linarith [hVlower d n, hbhalf n]
  let Q := ⋂ n, U n
  have hUanti : Antitone U := by
    intro i j hij x hx
    simp only [U, mem_iUnion] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, hij.trans hk, hx⟩
  have hQ (n : ℕ) : MeasurableSet[m n] Q := by
    have he : Q = ⋂ j : ℕ, U (n + j) := by
      ext x
      simp only [Q, mem_iInter]
      exact ⟨fun h j => h (n + j), fun h j => hUanti (by omega : j ≤ n + j) (h j)⟩
    rw [he]
    exact MeasurableSet.iInter fun j => hm (by omega : n ≤ n + j) _ (hU (n + j))
  have ht (P : Set X) (hP : MeasurableSet P) :
      Tendsto (fun n => μ.real (P ∩ U n)) atTop (𝓝 (μ.real (P ∩ Q))) := by
    have hh := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (hP.inter (hle n _ (hU n))).nullMeasurableSet)
      (show Antitone (fun n => P ∩ U n) from fun _ _ hij =>
        inter_subset_inter_right _ (hUanti hij)) ⟨0, measure_ne_top μ _⟩
    rw [← inter_iInter] at hh
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hh
  have ht' : Tendsto (fun n => f (U n)) atTop (𝓝 (f Q)) := by
    simpa only [f, univ_inter] using (ht A hA).sub
      ((ht univ MeasurableSet.univ).const_mul (μ.real A))
  have hQlower := ge_of_tendsto' ht' hUlower
  have hQzero : f Q = 0 := by
    rcases htriv Q hQ with hz | ho
    · have hi : μ (A ∩ Q) = 0 := measure_mono_null inter_subset_right hz
      simp [f, Measure.real, hz, hi]
    · have hu : μ (A ∪ Q) = 1 := by
        apply le_antisymm
        · calc
            μ (A ∪ Q) ≤ μ univ := measure_mono (subset_univ _)
            _ = 1 := measure_univ
        · calc
            1 = μ Q := ho.symm
            _ ≤ μ (A ∪ Q) := measure_mono subset_union_right
      have he := measureReal_union_add_inter (μ := μ) (s := A) (hle 0 _ (hQ 0))
      simp only [Measure.real, ho, hu, ENNReal.toReal_one] at he
      simp only [f, Measure.real, ho, ENNReal.toReal_one, mul_one]
      linarith
  linarith

end ExactTail

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_mo_452181_R2.H1 := by
  intro X m₀ μ hμ T hT htail A hA ε hε
  let m (n : ℕ) := m₀.comap (T^[n])
  have hm : Antitone m := by
    apply antitone_nat_of_succ_le
    intro n
    exact MeasurableSpace.comap_le_comap_of_eq_comp T hT.measurable
      (Function.iterate_succ' T n)
  have hle (n : ℕ) : m n ≤ m₀ := measurable_iff_comap_le.mp (hT.measurable.iterate n)
  have ht (S : Set X) (hS : ∀ n, MeasurableSet[m n] S) : μ S = 0 ∨ μ S = 1 := by
    apply htail S
    intro n
    obtain ⟨D, hD, he⟩ := MeasurableSpace.measurableSet_comap.mp (hS n)
    exact ⟨D, hD, he.symm⟩
  obtain ⟨N, hN⟩ := ExactTail.centered_tail μ m hm hle ht A hA ε hε
  refine ⟨N, fun k hk D hD => ?_⟩
  have he := hN k hk (T^[k] ⁻¹' D)
    (MeasurableSpace.measurableSet_comap.mpr ⟨D, hD, rfl⟩)
  rw [(hT.iterate k).measureReal_preimage hD.nullMeasurableSet] at he
  exact he
