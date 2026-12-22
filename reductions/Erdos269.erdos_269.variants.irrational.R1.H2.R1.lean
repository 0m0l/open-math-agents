import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1

-- Reduction Erdos269.erdos_269.variants.irrational.R1.H2.R1 of step Erdos269.erdos_269.variants.irrational.R1.H2
-- Credit: @Alewawa

/-!
A quadratic lower bound on the denominators gives a telescoping bound on the
truncation error. A finite residue estimate then places the scaled series
strictly between consecutive integers.
-/

namespace OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1

open scoped BigOperators

private noncomputable abbrev D (P : Finset ℕ) (n : ℕ) : ℕ :=
  Erdos269.partialLcm (P : Set ℕ) n

/-- Quadratic growth of the successive least common multiples. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
    ∃ C : ℕ, ∀ n : ℕ, (n + 1) * (n + 2) ≤ C * D P n

/-- Finite truncations whose scaled residues stay uniformly below the next integer. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
    ∀ b : ℕ, 0 < b → ∃ K : ℕ, 0 < K ∧ ∀ A : ℕ,
      ∃ n m : ℕ, n < m ∧ A * D P n ≤ m ∧
        let d := D P m
        let u := b * D P n * (∑ i ∈ Finset.range m, d / D P i)
        K * (u % d) + d ≤ K * d

private theorem truncation_bounds {f : ℕ → ℝ} {C : ℝ}
    (hpos : ∀ i, 0 < f i)
    (hbound : ∀ i : ℕ, f i ≤ C / (((i : ℝ) + 1) * ((i : ℝ) + 2)))
    (m : ℕ) :
    (∑ i ∈ Finset.range m, f i) < ∑' i, f i ∧
      (∑' i, f i) ≤ (∑ i ∈ Finset.range m, f i) + C / ((m : ℝ) + 1) := by
  let g (i : ℕ) := C / ((i : ℝ) + 1)
  have hC : 0 ≤ C := by
    have h := (hpos 0).trans_le (hbound 0)
    norm_num at h
    linarith
  have htel (i : ℕ) : C / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = g i - g (i + 1) := by
    simp only [g, Nat.cast_add, Nat.cast_one]
    have h₁ : (i : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (i : ℝ) + 2 ≠ 0 := by positivity
    have h₃ : (i : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hsum (j k : ℕ) :
      (∑ i ∈ Finset.range k, f (i + j)) ≤ g j := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, (g (i + j) - g ((i + 1) + j)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [show i + 1 + j = i + j + 1 by omega, ← htel]
        exact hbound _
      _ = g j - g (k + j) := by
        simpa only [zero_add] using Finset.sum_range_sub' (fun i => g (i + j)) k
      _ ≤ g j := sub_le_self _ (div_nonneg hC (by positivity))
  have hs (j : ℕ) : Summable (fun i => f (i + j)) :=
    summable_of_sum_range_le (fun i => (hpos _).le) (hsum j)
  have hf : Summable f := by simpa using hs 0
  rw [← hf.sum_add_tsum_nat_add m]
  constructor
  · have ht : 0 < ∑' i, f (i + m) :=
      (hpos (0 + m)).trans_le ((hs m).le_tsum 0 (fun i _ => (hpos _).le))
    linarith
  · exact add_le_add_right
      (Real.tsum_le_of_sum_range_le (fun i => (hpos _).le) (hsum m)) _

theorem main : H1 → H2 → OMA.R_Erdos269_erdos_269_variants_irrational_R1.H2 := by
  intro h1 h2 P hP hcard
  obtain ⟨C, hC⟩ := h1 P hP hcard
  have hD (i : ℕ) : 0 < D P i := by
    by_contra! h
    have hz : D P i = 0 := by omega
    specialize hC i
    rw [hz, mul_zero] at hC
    exact (not_le_of_gt (by positivity : 0 < (i + 1) * (i + 2))) hC
  have hDr (i : ℕ) : 0 < (D P i : ℝ) := by exact_mod_cast hD i
  have hdvd (i m : ℕ) (hi : i ≤ m) : D P i ∣ D P m :=
    Finset.lcm_dvd (fun j hj => Finset.dvd_lcm (Finset.range_mono hi hj))
  let f (i : ℕ) : ℝ := 1 / (D P i : ℝ)
  have hfpos (i : ℕ) : 0 < f i := one_div_pos.mpr (hDr i)
  have hfbound (i : ℕ) : f i ≤ (C : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
    apply (div_le_div_iff₀ (hDr i) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hC i
  change ¬ Erdos269.series (P : Set ℕ) ∈ Set.range ((↑) : ℚ → ℝ)
  rintro ⟨q, hq⟩
  obtain ⟨K, hK, hcut⟩ := h2 P hP hcard q.den q.den_pos
  obtain ⟨n, m, _, hsize, hres⟩ := hcut (q.den * C * K)
  let d := D P m
  let B := q.den * D P n
  let u := B * (∑ i ∈ Finset.range m, d / D P i)
  change K * (u % d) + d ≤ K * d at hres
  have hd : (0 : ℝ) < d := hDr m
  have hB : (0 : ℝ) < B := by
    exact_mod_cast (Nat.mul_pos q.den_pos (hD n))
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hfrac : (u : ℝ) / d = (B : ℝ) * ∑ i ∈ Finset.range m, f i := by
    have hterm (i : ℕ) (hi : i ∈ Finset.range m) :
        ((d / D P i : ℕ) : ℝ) = (d : ℝ) * f i := by
      have he : (d / D P i) * D P i = d :=
        Nat.div_mul_cancel (hdvd i m (Finset.mem_range.mp hi).le)
      have he' : ((d / D P i : ℕ) : ℝ) * (D P i : ℝ) = d := by exact_mod_cast he
      simpa only [f, mul_one_div] using (eq_div_iff (hDr i).ne').mpr he'
    simp only [u, Nat.cast_mul, Nat.cast_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    field_simp
  have hrem : (u : ℝ) / d = (u / d : ℕ) + (u % d : ℕ) / (d : ℝ) := by
    have he : ((u % d : ℕ) : ℝ) + (d : ℝ) * ((u / d : ℕ) : ℝ) = u := by
      exact_mod_cast Nat.mod_add_div u d
    apply (div_eq_iff hd.ne').2
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  have hgap : (u % d : ℕ) / (d : ℝ) + 1 / (K : ℝ) ≤ 1 := by
    have he : (K : ℝ) * (u % d : ℕ) + d ≤ K * d := by exact_mod_cast hres
    calc
      _ = ((K : ℝ) * (u % d : ℕ) + d) / ((K : ℝ) * d) := by
        field_simp
      _ ≤ 1 := (div_le_one (mul_pos hKr hd)).mpr he
  have herr : (B : ℝ) * ((C : ℝ) / ((m : ℝ) + 1)) < 1 / (K : ℝ) := by
    have he : (q.den : ℝ) * C * K * D P n ≤ m := by exact_mod_cast hsize
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) hKr, one_mul]
    simp only [B, Nat.cast_mul]
    calc
      _ = (q.den : ℝ) * C * K * D P n := by ring
      _ ≤ m := he
      _ < (m : ℝ) + 1 := by linarith
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  have hZ : (B : ℝ) * Erdos269.series (P : Set ℕ) =
      ((q.num * (D P n : ℤ) : ℤ) : ℝ) := by
    rw [← hq, hq']
    push_cast [B]
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp
  obtain ⟨hlo, hhi⟩ := truncation_bounds hfpos hfbound m
  have hlow := mul_lt_mul_of_pos_left hlo hB
  have hhigh := mul_le_mul_of_nonneg_left hhi hB.le
  change (B : ℝ) * (∑ i ∈ Finset.range m, f i) <
      (B : ℝ) * Erdos269.series (P : Set ℕ) at hlow
  change (B : ℝ) * Erdos269.series (P : Set ℕ) ≤
      (B : ℝ) * ((∑ i ∈ Finset.range m, f i) + C / ((m : ℝ) + 1)) at hhigh
  rw [← hfrac, hrem, hZ] at hlow
  rw [mul_add, ← hfrac, hrem, hZ] at hhigh
  have hr : (0 : ℝ) ≤ (u % d : ℕ) / (d : ℝ) := by positivity
  have hz : ((u / d : ℕ) : ℝ) < ((q.num * (D P n : ℤ) : ℤ) : ℝ) := by linarith
  rw [← Int.cast_natCast] at hz
  have hz' := Int.cast_lt.mp hz
  have hint : ((u / d : ℕ) : ℤ) + 1 ≤ q.num * (D P n : ℤ) := by omega
  have hint' := Int.cast_le (R := ℝ).mpr hint
  push_cast only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hint'
  linarith

end OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1
