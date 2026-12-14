import OMAStatements.S_mo_344844
import Mathlib

section
variable {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ)

noncomputable def PP (k : ℤ) : R := ((π ^ k : Rˣ) : R)

lemma PP_add (a b : ℤ) : PP π (a + b) = PP π a * PP π b := by
  simp [PP, zpow_add]

lemma PP_nat_mem (hπ : (π : R) ∈ A₀) (j : ℕ) : PP π (j : ℤ) ∈ A₀ := by
  simp only [PP, zpow_natCast, Units.val_pow_eq_pow_val]
  exact A₀.pow_mem hπ j

lemma PP_mono (hπ : (π : R) ∈ A₀) {k k' : ℤ} {z : R} (h : PP π k * z ∈ A₀) (hk : k ≤ k') :
    PP π k' * z ∈ A₀ := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k' = k + j := ⟨(k' - k).toNat, by omega⟩
  rw [hj, PP_add, mul_comm (PP π k), mul_assoc]
  exact A₀.mul_mem (PP_nat_mem A₀ π hπ j) h

lemma PP_pow {k : ℤ} {z : R} (h : PP π k * z ∈ A₀) (j : ℕ) :
    PP π (k * j) * z ^ j ∈ A₀ := by
  have := A₀.pow_mem h j
  rw [mul_pow] at this
  convert this using 2
  simp [PP, zpow_mul]

lemma PP_mul {a b : ℤ} {z z' : R} (h : PP π a * z ∈ A₀) (h' : PP π b * z' ∈ A₀) :
    PP π (a + b) * (z * z') ∈ A₀ := by
  have := A₀.mul_mem h h'
  rw [PP_add]
  convert this using 1
  ring

lemma expand (hπ : (π : R) ∈ A₀) (x y : R) (M : ℕ) (hM : 0 < M) (c : ℤ) (e : ℕ)
    (hx : PP π c * x ^ M ∈ A₀) (hy : PP π c * y ^ M ∈ A₀)
    (he : ∀ β < M, ∀ δ < M, PP π e * (x ^ β * y ^ δ) ∈ A₀) (q : ℕ) :
    PP π (c * q + |c| + e) * (x + y) ^ (q * M) ∈ A₀ := by
  rw [add_pow, Finset.mul_sum]
  apply A₀.sum_mem
  intro i hi
  rw [Finset.mem_range] at hi
  have hiN : i ≤ q * M := by omega
  set α := i / M
  set β := i % M
  set γ := (q * M - i) / M
  set δ := (q * M - i) % M
  have hβ : β < M := Nat.mod_lt _ hM
  have hδ : δ < M := Nat.mod_lt _ hM
  have hi1 : M * α + β = i := Nat.div_add_mod i M
  have hi2 : M * γ + δ = q * M - i := Nat.div_add_mod _ M
  have hsum : (α + γ) * M + (β + δ) = q * M := by
    have : M * α + β + (M * γ + δ) = q * M := by omega
    linarith [this]
  have hle : α + γ ≤ q := by
    by_contra h
    push_neg at h
    have : (q + 1) * M ≤ (α + γ) * M := Nat.mul_le_mul_right _ h
    nlinarith
  have hge : q ≤ α + γ + 1 := by
    by_contra h
    push_neg at h
    have : (α + γ + 2) * M ≤ q * M := Nat.mul_le_mul_right _ h
    nlinarith
  have key : PP π (c * (α : ℤ) + c * (γ : ℤ) + e) *
      ((x ^ M) ^ α * (y ^ M) ^ γ * (x ^ β * y ^ δ)) ∈ A₀ :=
    PP_mul A₀ π (PP_mul A₀ π (PP_pow A₀ π hx α) (PP_pow A₀ π hy γ)) (he β hβ δ hδ)
  have hmono : c * (α : ℤ) + c * (γ : ℤ) + e ≤ c * q + |c| + e := by
    have h1 : ((α + γ : ℕ) : ℤ) ≤ q := by exact_mod_cast hle
    have h2 : (q : ℤ) ≤ ((α + γ : ℕ) : ℤ) + 1 := by exact_mod_cast hge
    push_cast at h1 h2
    rcases le_total 0 c with hc | hc
    · nlinarith [abs_of_nonneg hc]
    · nlinarith [abs_of_nonpos hc]
  have key2 := PP_mono A₀ π hπ key hmono
  have heq : (x ^ M) ^ α * (y ^ M) ^ γ * (x ^ β * y ^ δ) = x ^ i * y ^ (q * M - i) := by
    have hxi : x ^ i = (x ^ M) ^ α * x ^ β := by rw [← pow_mul, ← pow_add, hi1]
    have hyi : y ^ (q * M - i) = (y ^ M) ^ γ * y ^ δ := by rw [← pow_mul, ← pow_add, hi2]
    rw [hxi, hyi]
    ring
  rw [heq] at key2
  rw [show PP π (c * q + |c| + e) * (x ^ i * y ^ (q * M - i) * ((q * M).choose i : R)) =
    (PP π (c * q + |c| + e) * (x ^ i * y ^ (q * M - i))) * ((q * M).choose i : R) by ring]
  exact A₀.mul_mem key2 (natCast_mem A₀ _)

end

theorem OMA.solution : type_of% @OMA.S_mo_344844.main := by
  intro R _ A₀ π hπ hex hsep ρ
  refine ⟨?_, ?_⟩
  · -- nonarchimedean
    have hS : ∀ z : R, ∀ (m : ℕ+) (k : ℤ), PP π k * z ^ (m : ℕ) ∈ A₀ →
        ρ z ≤ Real.exp ((k : ℝ) / (m : ℝ)) := by
      intro z m k h
      apply csInf_le
      · exact ⟨0, by rintro r ⟨m', k', -, rfl⟩; exact (Real.exp_pos _).le⟩
      · exact ⟨m, k, h, rfl⟩
    have hne : ∀ z : R, {r : ℝ | ∃ (m : ℕ+) (k : ℤ),
        PP π k * z ^ (m : ℕ) ∈ A₀ ∧ r = Real.exp ((k : ℝ) / (m : ℝ))}.Nonempty := by
      intro z
      obtain ⟨k, hk⟩ := hex z
      exact ⟨_, 1, k, by simpa [PP] using hk, rfl⟩
    choose ex hex' using hex
    intro x y
    -- pairwise bound
    have pair : ∀ (m n : ℕ+) (k l : ℤ), PP π k * x ^ (m : ℕ) ∈ A₀ → PP π l * y ^ (n : ℕ) ∈ A₀ →
        ρ (x + y) ≤ max (Real.exp ((k : ℝ) / (m : ℝ))) (Real.exp ((l : ℝ) / (n : ℝ))) := by
      intro m n k l hk hl
      set M : ℕ := (m : ℕ) * (n : ℕ) with hMd
      have hM : 0 < M := by positivity
      set c : ℤ := max (k * (n : ℕ)) (l * (m : ℕ)) with hcd
      have hxM : PP π c * x ^ M ∈ A₀ := by
        have := PP_pow A₀ π hk (n : ℕ)
        rw [← pow_mul] at this
        exact PP_mono A₀ π hπ this (le_max_left _ _)
      have hyM : PP π c * y ^ M ∈ A₀ := by
        have := PP_pow A₀ π hl (m : ℕ)
        rw [← pow_mul, mul_comm (n : ℕ)] at this
        exact PP_mono A₀ π hπ this (le_max_right _ _)
      set e : ℕ := ∑ β ∈ Finset.range M, ∑ δ ∈ Finset.range M, ex (x ^ β * y ^ δ) with hed
      have he : ∀ β < M, ∀ δ < M, PP π e * (x ^ β * y ^ δ) ∈ A₀ := by
        intro β hβ δ hδ
        have h0 := hex' (x ^ β * y ^ δ)
        have h0' : PP π (ex (x ^ β * y ^ δ) : ℤ) * (x ^ β * y ^ δ) ∈ A₀ := by
          simpa [PP] using h0
        apply PP_mono A₀ π hπ h0'
        have : ex (x ^ β * y ^ δ) ≤ e := by
          rw [hed]
          calc ex (x ^ β * y ^ δ) ≤ ∑ δ' ∈ Finset.range M, ex (x ^ β * y ^ δ') :=
                Finset.single_le_sum (f := fun δ' => ex (x ^ β * y ^ δ')) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr hδ)
            _ ≤ _ := Finset.single_le_sum
                (f := fun β' => ∑ δ' ∈ Finset.range M, ex (x ^ β' * y ^ δ'))
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hβ)
        exact_mod_cast this
      have hbound : ∀ q : ℕ, ρ (x + y) ≤
          Real.exp (((c * (q + 1 : ℕ) + |c| + e : ℤ) : ℝ) / (((q + 1) * M : ℕ) : ℝ)) := by
        intro q
        have := expand A₀ π hπ x y M hM c e hxM hyM he (q + 1)
        have hpos : 0 < (q + 1) * M := by positivity
        have h2 := hS (x + y) ⟨(q + 1) * M, hpos⟩ _ this
        simpa using h2
      have hlim : Filter.Tendsto (fun q : ℕ =>
          Real.exp (((c * (q + 1 : ℕ) + |c| + e : ℤ) : ℝ) / (((q + 1) * M : ℕ) : ℝ)))
          Filter.atTop (nhds (Real.exp ((c : ℝ) / (M : ℝ)))) := by
        apply (Real.continuous_exp.tendsto _).comp
        have hMr : (0 : ℝ) < M := by exact_mod_cast hM
        have h1 : Filter.Tendsto (fun q : ℕ => (c : ℝ) / M + ((|c| + e : ℤ) : ℝ) / M * (1 / ((q : ℝ) + 1)))
            Filter.atTop (nhds ((c : ℝ) / M + ((|c| + e : ℤ) : ℝ) / M * 0)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
        rw [mul_zero, add_zero] at h1
        refine h1.congr fun q => ?_
        push_cast
        field_simp
        ring
      have h3 := ge_of_tendsto' hlim hbound
      refine h3.trans ?_
      have hm0 : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
      have hn0 : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
      rcases le_total (k * (n : ℕ)) (l * (m : ℕ)) with h | h
      · have hc : c = l * (m : ℕ) := max_eq_right h
        apply le_max_of_le_right
        apply Real.exp_le_exp.mpr (le_of_eq _)
        rw [hc, hMd]; push_cast; field_simp
      · have hc : c = k * (n : ℕ) := max_eq_left h
        apply le_max_of_le_left
        apply Real.exp_le_exp.mpr (le_of_eq _)
        rw [hc, hMd]; push_cast; field_simp
    -- conclude
    by_contra hcon
    push_neg at hcon
    have hx := exists_lt_of_csInf_lt (hne x) (lt_of_le_of_lt (le_max_left _ _) hcon)
    have hy := exists_lt_of_csInf_lt (hne y) (lt_of_le_of_lt (le_max_right _ _) hcon)
    obtain ⟨u, ⟨m, k, hk, rfl⟩, hu⟩ := hx
    obtain ⟨v, ⟨n, l, hl, rfl⟩, hv⟩ := hy
    have := pair m n k l hk hl
    exact absurd (lt_of_le_of_lt this (max_lt hu hv)) (lt_irrefl _)
  · rintro ⟨x, hx0, n, hxn⟩ ⟨B, ⟨N, hN⟩, hroot⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, pow_zero] at hxn
        exact absurd (by rw [← one_mul x, hxn, zero_mul]) hx0
      · exact h
    apply hx0
    apply hsep
    intro k
    have hz : ((π ^ (-((N + k : ℕ) : ℤ)) : Rˣ) : R) * x ∈ B := by
      apply hroot _ n hn
      rw [mul_pow, hxn, mul_zero]
      exact B.zero_mem
    have := hN _ hz
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add] at this
    convert this using 4
    push_cast; ring
