import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1

namespace OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H2_R1

private noncomputable abbrev D (P : Finset ℕ) (i : ℕ) : ℕ :=
  Erdos269.partialLcm (P : Set ℕ) i

private noncomputable def S (P : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, 1 / (D P j : ℝ)

/-- A linear bound on the finite tail in units of its first term.
It suffices, for example, to bound the number of indices before the
denominator doubles successively by a polynomial in the doubling count
times i+1. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
    (∀ i : ℕ, 0 < D P i) ∧
    ∃ C : ℕ, ∀ i m : ℕ, i ≤ m →
      (D P i : ℝ) * (S P m - S P i) ≤ C * ((i : ℝ) + 1)

/-- For each slope there is a finite obstruction to positive integer carries.
At a plateau a carry drops by b, and at a jump the remainder is multiplied
by the jump ratio. Only finitely many initial values need to be tested. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
    ∀ b : ℕ, 0 < b → ∀ L : ℕ, ∃ t : ℕ, ¬ ∃ x : ℕ → ℝ,
      (∀ i : ℕ, i ≤ t → (∃ z : ℤ, x i = z) ∧ 0 < x i ∧
        x i ≤ L * ((i : ℝ) + 1)) ∧
      (∀ i : ℕ, i < t → x (i+1) * D P i = (x i - b) * D P (i+1))

private theorem scaled (P : Finset ℕ) (hp : ∀ i : ℕ, 0 < D P i) (m : ℕ) :
    ((∑ j ∈ Finset.range m, D P m / D P j : ℕ) : ℝ) = D P m * S P m := by
  unfold S
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hd : D P j ∣ D P m :=
    Finset.lcm_dvd (fun k hk => Finset.dvd_lcm
      (Finset.range_mono (Finset.mem_range.mp hj).le hk))
  rw [mul_one_div]
  apply (eq_div_iff (by exact_mod_cast (hp j).ne' : (D P j : ℝ) ≠ 0)).mpr
  exact_mod_cast Nat.div_mul_cancel hd

theorem main : H1 → H2 → OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1.H2 := by
  intro h1 h2 P hP hc b hb
  obtain ⟨hp, C, hC⟩ := h1 P hP hc
  obtain ⟨t, ht⟩ := h2 P hP hc b hb (b*C+1)
  have hr (i : ℕ) : (0 : ℝ) < D P i := by exact_mod_cast hp i
  let K := D P t
  refine ⟨K, hp t, fun A => ?_⟩
  let m := A + t + 1
  have h0 : D P 0 = 1 := by simp [D, Erdos269.partialLcm]
  refine ⟨0, m, by unfold m; omega, by change A * D P 0 ≤ m; rw [h0, mul_one]; unfold m; omega, ?_⟩
  change K * ((b * D P 0 * (∑ j ∈ Finset.range m, D P m / D P j)) % D P m) + D P m ≤ K * D P m
  rw [h0, mul_one]
  let d := D P m
  let u := b * (∑ j ∈ Finset.range m, d / D P j)
  change K * (u % d) + d ≤ K * d
  by_contra! h
  let q := u / d + 1
  have hd : 0 < d := hp m
  have hq : q * d = u / d * d + d := by simp [q, add_mul]
  have hu : u % d + u / d * d = u := Nat.mod_add_div' u d
  have hu' : u < q * d := by have := Nat.mod_lt u hd; omega
  have hk : K * (q*d) < K*u + d := by
    rw [hq, mul_add, show K*u = K*(u%d) + K*(u/d*d) by rw [← mul_add, hu]]
    omega
  have he : (u : ℝ) = b * (d : ℝ) * S P m := by
    unfold u d
    rw [Nat.cast_mul, scaled P hp, mul_assoc]
  have hpos : b * S P m < (q : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (hr m).le
    calc
      _ = (u : ℝ) := by rw [he]; unfold d; ring
      _ < (q : ℝ) * D P m := by exact_mod_cast hu'
  have hsmall : (K : ℝ) * (q - b * S P m) < 1 := by
    apply lt_of_mul_lt_mul_right _ (hr m).le
    have hh : (K : ℝ) * (q * (d : ℝ)) < K * (u : ℝ) + d := by exact_mod_cast hk
    rw [he] at hh
    unfold d at hh
    linarith
  let x (i : ℕ) := (D P i : ℝ) * (q - b * S P i)
  apply ht
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    have him : i ≤ m := by unfold m; omega
    have hle : S P i ≤ S P m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono him)
        (fun j _ _ => by positivity)
    have hdi : D P i ≤ K := Nat.le_of_dvd (hp t)
      (Finset.lcm_dvd (fun j hj => Finset.dvd_lcm (Finset.range_mono hi hj)))
    refine ⟨?_, mul_pos (hr i) (sub_pos.mpr
      ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b)).trans_lt hpos)), ?_⟩
    · refine ⟨(D P i : ℤ) * q - (b : ℤ) *
        ((∑ j ∈ Finset.range i, D P i / D P j : ℕ) : ℤ), ?_⟩
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, scaled P hp]
      unfold x
      ring
    · have hs := (mul_le_mul_of_nonneg_right
        (show (D P i : ℝ) ≤ K by exact_mod_cast hdi) (sub_pos.mpr hpos).le).trans hsmall.le
      have hc' := mul_le_mul_of_nonneg_left (hC i m him) (Nat.cast_nonneg b (α := ℝ))
      unfold x
      push_cast
      linarith [Nat.cast_nonneg i (α := ℝ)]
  · intro i _
    have hs : S P (i+1) = S P i + 1 / (D P i : ℝ) := Finset.sum_range_succ _ _
    unfold x
    rw [hs]
    have hn := (hr i).ne'
    field_simp
    ring

end OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H2_R1
