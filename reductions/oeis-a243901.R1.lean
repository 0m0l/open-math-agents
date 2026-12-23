import OMAStatements.S_oeis_a243901

namespace OMA.R_oeis_a243901_R1

def H1 : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ (g : ℕ) (h : ℕ → ℕ), 0 < g → Set.InjOn h (Set.Iio k) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℕ, ∀ j, j < k → ¬ ℓ ∣ g * x + h j) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ t : ℕ, ∀ i, i < m →
      ∃ j, j < k ∧ Nat.nth Nat.Prime (t + i) = g * n + h j

def H2 : Prop :=
  ∀ k ℓ : ℕ, ℓ.Prime → ∃ x : ℕ, ∀ j, j < k → ¬ ℓ ∣ 8 * primorial k * (x + j) + 1

def H3 : Prop :=
  ∀ (q : ℕ) (d : ℤ), q.Prime → q % 8 = 1 →
    (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ d → ℓ ∣ q - 1) → IsSquare (d : ZMod q)

theorem dvd_primorial_of_le {ℓ k : ℕ} (hℓ : ℓ.Prime) (hle : ℓ ≤ k) : ℓ ∣ primorial k := by
  unfold primorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hℓ⟩)

theorem prime_dvd_of_dvd_diff {k ℓ a b : ℕ} (hℓ : ℓ.Prime) (ha : a < k) (hb : b < k)
    (hab : a ≠ b) (hd : (ℓ : ℤ) ∣ ((8 * primorial k : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ))) :
    ℓ ∣ 8 * primorial k := by
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  rcases hpr.dvd_or_dvd hd with h | h
  · exact Int.natCast_dvd_natCast.mp h
  · apply Dvd.dvd.mul_left
    apply dvd_primorial_of_le hℓ
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have e : (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) := by
        rw [Nat.cast_sub hlt.le]
        ring
      rw [e, dvd_neg] at h
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h)
      omega
    · have e : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by
        rw [Nat.cast_sub hgt.le]
      rw [e] at h
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h)
      omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a243901.main := by
  intro h1 h2 h3 m _
  obtain ⟨k, hk⟩ := h1 (m + 1)
  have hP : 0 < primorial k := primorial_pos k
  have hG : 0 < 8 * primorial k := by omega
  have hinj : Set.InjOn (fun j => 8 * primorial k * j + 1) (Set.Iio k) := by
    intro a _ b _ hab
    have hab' : 8 * primorial k * a + 1 = 8 * primorial k * b + 1 := hab
    exact Nat.eq_of_mul_eq_mul_left hG (Nat.add_right_cancel hab')
  have hadm : ∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℕ, ∀ j, j < k →
      ¬ ℓ ∣ 8 * primorial k * x + (fun j => 8 * primorial k * j + 1) j := by
    intro ℓ hℓ
    obtain ⟨x, hx⟩ := h2 k ℓ hℓ
    refine ⟨x, fun j hj => ?_⟩
    have e : 8 * primorial k * x + (8 * primorial k * j + 1) = 8 * primorial k * (x + j) + 1 := by
      ring
    show ¬ ℓ ∣ 8 * primorial k * x + (8 * primorial k * j + 1)
    rw [e]
    exact hx j hj
  have key := hk (8 * primorial k) (fun j => 8 * primorial k * j + 1) hG hinj hadm
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, t, ht⟩ := key (Nat.nth Nat.Prime B + 1)
  have htB : B < t := by
    by_contra hcon
    have hle : t ≤ B := not_lt.mp hcon
    obtain ⟨j, _, hj⟩ := ht 0 (Nat.succ_pos m)
    have hj' : Nat.nth Nat.Prime t = 8 * primorial k * n + (8 * primorial k * j + 1) := hj
    have hmono : Nat.nth Nat.Prime t ≤ Nat.nth Nat.Prime B :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hle
    have hnG : n ≤ 8 * primorial k * n := Nat.le_mul_of_pos_left n hG
    generalize 8 * primorial k * n = X at hj' hnG
    generalize 8 * primorial k * j = Y at hj'
    omega
  have hmem : t + 1 ∈ {n : ℕ | 0 < n ∧ ∀ i j : ℕ, i ≤ m → j ≤ m → i ≠ j →
      IsSquare ((OMA.S_oeis_a243901.pr (n + i) : ℕ) : ZMod (OMA.S_oeis_a243901.pr (n + j)))} := by
    rw [Set.mem_ofPred_eq]
    refine ⟨Nat.succ_pos t, fun i j hi hj hij => ?_⟩
    have hpi : OMA.S_oeis_a243901.pr (t + 1 + i) = Nat.nth Nat.Prime (t + i) := by
      unfold OMA.S_oeis_a243901.pr
      congr 1
      omega
    have hpj : OMA.S_oeis_a243901.pr (t + 1 + j) = Nat.nth Nat.Prime (t + j) := by
      unfold OMA.S_oeis_a243901.pr
      congr 1
      omega
    rw [hpi, hpj]
    obtain ⟨a, ha, hpa⟩ := ht i (by omega)
    obtain ⟨b, hb, hpb⟩ := ht j (by omega)
    have hpa' : Nat.nth Nat.Prime (t + i) = 8 * primorial k * n + (8 * primorial k * a + 1) := hpa
    have hpb' : Nat.nth Nat.Prime (t + j) = 8 * primorial k * n + (8 * primorial k * b + 1) := hpb
    have hqprime : (Nat.nth Nat.Prime (t + j)).Prime := Nat.prime_nth_prime (t + j)
    have hpq : Nat.nth Nat.Prime (t + i) ≠ Nat.nth Nat.Prime (t + j) := by
      intro h
      have := Nat.nth_injective Nat.infinite_setOfPred_prime h
      omega
    have hab : a ≠ b := by
      intro h
      apply hpq
      rw [hpa', hpb', h]
    have hq8 : Nat.nth Nat.Prime (t + j) % 8 = 1 := by
      rw [hpb']
      have e : 8 * primorial k * n + (8 * primorial k * b + 1) =
          8 * (primorial k * n + primorial k * b) + 1 := by ring
      rw [e]
      generalize primorial k * n + primorial k * b = X
      omega
    have hq1 : Nat.nth Nat.Prime (t + j) - 1 = 8 * primorial k * (n + b) := by
      rw [hpb']
      have e : 8 * primorial k * n + (8 * primorial k * b + 1) = 8 * primorial k * (n + b) + 1 := by
        ring
      rw [e, Nat.add_sub_cancel]
    have hd : ((Nat.nth Nat.Prime (t + i) : ℤ) - (Nat.nth Nat.Prime (t + j) : ℤ)) =
        ((8 * primorial k : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      rw [hpa', hpb']
      push_cast
      ring
    have hsq := h3 (Nat.nth Nat.Prime (t + j))
      ((Nat.nth Nat.Prime (t + i) : ℤ) - (Nat.nth Nat.Prime (t + j) : ℤ)) hqprime hq8
      (fun ℓ hℓ hdvd => by
        rw [hd] at hdvd
        rw [hq1]
        exact Dvd.dvd.mul_right (prime_dvd_of_dvd_diff hℓ ha hb hab hdvd) _)
    have hcast : ((((Nat.nth Nat.Prime (t + i) : ℤ) - (Nat.nth Nat.Prime (t + j) : ℤ) : ℤ) :
        ZMod (Nat.nth Nat.Prime (t + j)))) =
        ((Nat.nth Nat.Prime (t + i) : ℕ) : ZMod (Nat.nth Nat.Prime (t + j))) := by
      push_cast
      rw [ZMod.natCast_self, sub_zero]
    rw [hcast] at hsq
    exact hsq
  have := hB hmem
  omega

end OMA.R_oeis_a243901_R1
