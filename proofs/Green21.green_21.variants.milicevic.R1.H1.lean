import OMAReductions.R_Green21_green_21_variants_milicevic_R1

/-!
For a nonempty coefficient subset with sum s, write D for its exact power-of-two
divisor. Every odd multiple of s lies halfway around the circle modulo 2D.
For each coefficient and subset, record which of 2k+1 equal intervals contains
the normalized residue of the product. Replacing a common odd input by inputs
of its color moves the sum less than half a turn.
-/

/-- An odd multiple of a number with exact dyadic divisor `D` has residue `D`
modulo `2 * D`. -/
private theorem dyadic_half (m s : ℕ) (hs : ¬ (2 : ℕ) ^ m ∣ s) :
    let D := (2 : ℕ) ^ s.factorization 2
    0 < D ∧ 2 * D ∣ (2 : ℕ) ^ m ∧ ∀ u : ℕ, Odd u → (s * u) % (2 * D) = D := by
  let e := s.factorization 2
  let D := (2 : ℕ) ^ e
  change 0 < D ∧ 2 * D ∣ (2 : ℕ) ^ m ∧ ∀ u : ℕ, Odd u → (s * u) % (2 * D) = D
  have hs0 : s ≠ 0 := fun h => hs (h ▸ dvd_zero _)
  have he : e < m := lt_of_not_ge fun h =>
    hs ((Nat.prime_two.pow_dvd_iff_le_factorization hs0).2 h)
  have hD : 0 < D := pow_pos (by decide) _
  have hnext : 2 * D = (2 : ℕ) ^ (e + 1) := (pow_succ' 2 e).symm
  refine ⟨hD, hnext ▸ pow_dvd_pow 2 (Nat.succ_le_of_lt he), ?_⟩
  have hdiv : D ∣ s := (Nat.prime_two.pow_dvd_iff_le_factorization hs0).2 le_rfl
  have hnnext : ¬ (2 : ℕ) ^ (e + 1) ∣ s := fun h =>
    Nat.not_succ_le_self e ((Nat.prime_two.pow_dvd_iff_le_factorization hs0).1 h)
  obtain ⟨v, hv⟩ := hdiv
  have hvOdd : Odd v := Nat.not_even_iff_odd.1 (by
    rintro ⟨k, hk⟩
    apply hnnext
    rw [← hnext]
    refine ⟨k, ?_⟩
    rw [hv, hk, ← two_mul]
    ac_rfl)
  intro u hu
  obtain ⟨k, hk⟩ := (hvOdd.mul hu).exists_bit1
  calc
    (s * u) % (2 * D) = ((2 * D) * k + D) % (2 * D) := by
      rw [hv, mul_assoc, hk]
      rw [mul_add, mul_one]
      ac_rfl
    _ = D := by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Equal bins rule out subset sums at opposite residues modulo `2 * D`. -/
private theorem sameBins_not_half
    {k D : ℕ} (hD : 0 < D) (I : Finset (Fin k)) (x y : Fin k → ℕ)
    (hbin : ∀ i ∈ I, ((2 * k + 1) * x i) / (2 * D) =
      ((2 * k + 1) * y i) / (2 * D))
    (hx : 2 * D ∣ ∑ i ∈ I, x i) :
    (∑ i ∈ I, y i) % (2 * D) ≠ D := by
  intro hy
  let B : ℤ := 2 * (k : ℤ) + 1
  let Q : ℤ := 2 * (D : ℤ)
  have hQ : 0 < (2 * D : ℕ) := by omega
  have hDi : 0 < (D : ℤ) := by exact_mod_cast hD
  have hcap : I.card ≤ k := by simpa using (Finset.card_le_univ I)
  have hcapZ : (I.card : ℤ) ≤ (k : ℤ) := by exact_mod_cast hcap
  have hpoint : ∀ i ∈ I, |B * ((y i : ℤ) - (x i : ℤ))| ≤ Q := by
    intro i hi
    let u : ℕ := (2 * k + 1) * x i
    let v : ℕ := (2 * k + 1) * y i
    have he : u / (2 * D) = v / (2 * D) := hbin i hi
    have hu := Nat.div_add_mod u (2 * D)
    have hv := Nat.div_add_mod v (2 * D)
    have hur := Nat.mod_lt u hQ
    have hvr := Nat.mod_lt v hQ
    rw [he] at hu
    have hs : v ≤ u + 2 * D ∧ u ≤ v + 2 * D := by omega
    rcases hs with ⟨hvu, huv⟩
    have huvZ : (u : ℤ) ≤ (v : ℤ) + (2 * D : ℕ) := by exact_mod_cast huv
    have hvuZ : (v : ℤ) ≤ (u : ℤ) + (2 * D : ℕ) := by exact_mod_cast hvu
    have hscaled : B * ((y i : ℤ) - (x i : ℤ)) = (v : ℤ) - (u : ℤ) := by
      dsimp [B, u, v]
      ring
    rw [hscaled]
    push_cast [Q] at huvZ hvuZ
    exact abs_le.mpr ⟨by dsimp [Q]; linarith, by dsimp [Q]; linarith⟩
  have hdiff :
      B * (((∑ i ∈ I, y i : ℕ) : ℤ) - ((∑ i ∈ I, x i : ℕ) : ℤ)) =
        ∑ i ∈ I, B * ((y i : ℤ) - (x i : ℤ)) := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum :
      |B * (((∑ i ∈ I, y i : ℕ) : ℤ) - ((∑ i ∈ I, x i : ℕ) : ℤ))| ≤
        (k : ℤ) * Q := by
    rw [hdiff]
    calc
      _ ≤ ∑ i ∈ I, |B * ((y i : ℤ) - (x i : ℤ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, Q := Finset.sum_le_sum hpoint
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcapZ (by dsimp [Q]; omega)
  obtain ⟨a, ha⟩ := hx
  have hb := Nat.div_add_mod (∑ i ∈ I, y i) (2 * D)
  rw [hy] at hb
  let b : ℕ := (∑ i ∈ I, y i) / (2 * D)
  have haZ : ((∑ i ∈ I, x i : ℕ) : ℤ) = 2 * (D : ℤ) * (a : ℤ) := by
    exact_mod_cast ha
  have hbZ : 2 * (D : ℤ) * (b : ℤ) + (D : ℤ) = ((∑ i ∈ I, y i : ℕ) : ℤ) := by
    exact_mod_cast hb
  have hBD : (k : ℤ) * Q < B * (D : ℤ) := by
    dsimp [B, Q]
    nlinarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rcases le_or_gt (a : ℤ) (b : ℤ) with hab | hba
  · have hsmall : (D : ℤ) ≤ ((∑ i ∈ I, y i : ℕ) : ℤ) - ((∑ i ∈ I, x i : ℕ) : ℤ) := by
      have := mul_nonneg hDi.le (sub_nonneg.mpr hab)
      nlinarith
    exact (not_le_of_gt hBD) ((mul_le_mul_of_nonneg_left hsmall hB).trans (le_abs_self _ |>.trans hsum))
  · have hba' : (b : ℤ) + 1 ≤ (a : ℤ) := by omega
    have hsmall : (D : ℤ) ≤ ((∑ i ∈ I, x i : ℕ) : ℤ) - ((∑ i ∈ I, y i : ℕ) : ℤ) := by
      have := mul_nonneg hDi.le (sub_nonneg.mpr hba')
      nlinarith
    have hneg := neg_le_abs (B * (((∑ i ∈ I, y i : ℕ) : ℤ) - ((∑ i ∈ I, x i : ℕ) : ℤ)))
    have hscaled := mul_le_mul_of_nonneg_left hsmall hB
    rw [← neg_sub, mul_neg] at hscaled
    exact (not_le_of_gt hBD) (hscaled.trans (hneg.trans hsum))

open Finset

private abbrev Palette (k : ℕ) := Finset (Fin k) → Fin k → Fin (2*k+1)

theorem OMA.solution : OMA.R_Green21_green_21_variants_milicevic_R1.H1 := by
  classical
  intro k
  refine ⟨Fintype.card (Palette k), ?_⟩
  intro m _ a ha
  let D (I : Finset (Fin k)) := 2^((∑ i ∈ I, a i).factorization 2)
  let color (v : ℕ) : Palette k := fun I i =>
    ⟨(2*k+1) * ((a i * v) % (2*D I)) / (2*D I), by
      have hq : 0 < 2*D I := by dsimp [D]; positivity
      exact (Nat.div_lt_iff_lt_mul hq).2
        (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hq) (by omega))⟩
  refine ⟨fun v => Fintype.equivFin (Palette k) (color v), ?_⟩
  intro I u hI hu hcol hdiv
  obtain ⟨j,hj⟩ := hI
  obtain ⟨hD,hQ,href⟩ := dyadic_half m (∑ i ∈ I, a i) (ha I ⟨j,hj⟩)
  let x (i : Fin k) := (a i * u i) % (2*D I)
  let y (i : Fin k) := (a i * u j) % (2*D I)
  have hclose (i : Fin k) (hi : i ∈ I) :
      (2*k+1)*x i/(2*D I) = (2*k+1)*y i/(2*D I) := by
    have he := (Fintype.equivFin (Palette k)).injective (hcol i hi j hj)
    exact congrArg (fun f : Palette k => (f I i).val) he
  have hsumx : 2*D I ∣ ∑ i ∈ I, x i := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Finset.sum_nat_mod]
    exact Nat.mod_eq_zero_of_dvd (dvd_trans hQ hdiv)
  have hsumy : (∑ i ∈ I, y i) % (2*D I) = D I := by
    change (∑ i ∈ I, (a i * u j) % (2*D I)) % (2*D I) = D I
    rw [← Finset.sum_nat_mod, ← Finset.sum_mul]
    exact href _ (hu j hj)
  exact sameBins_not_half hD I x y hclose hsumx hsumy
