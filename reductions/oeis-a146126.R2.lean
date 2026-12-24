import OMAStatements.S_oeis_a146126

/-!
# Four-Pillar Reduction for OEIS A146126

Reduces Colin Barker's conjectures for OEIS A146126 (`OMA.S_oeis_a146126.main`)
to four independent lemmas:
- `H1`: Base values `a 4 = 0`, `a 5 = 235`, and vanishing of the 5th finite
  difference of `a` for all `n ≥ 15` (via row/column compression).
- `H2`: Core-cardinality decomposition for all `m ≥ 2`, splitting `a (m + 4)`
  into grids with core sum `≤ 3` plus the closed-form count of core-sum-5 grids.
- `H3`: Exact core-sum-`≤ 3` counts for `m = 2, 3`, and exact counts with interior
  core sum `≤ 1` for `m = 4, ..., 15`.
- `H4`: Exact core-sum-`≤ 3` counts with interior core sum `≥ 2` for `m = 4, ..., 15`.
-/

namespace OMA.R_oeis_a146126_R2

open OMA.S_oeis_a146126 PowerSeries

def H1 : Prop :=
  a 4 = 0 ∧ a 5 = 235 ∧
  ∀ n : ℕ, 15 ≤ n →
    (a (n + 5) : ℤ) - 5 * a (n + 4) + 10 * a (n + 3) - 10 * a (n + 2) + 5 * a (n + 1) - a n = 0

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (a (m + 4) : ℤ) =
      (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3} : ℤ) +
      (if m = 2 then 0 else if m = 3 then 65 else
        12 * (m : ℤ) ^ 4 - 36 * (m : ℤ) ^ 3 - 77 * (m : ℤ) ^ 2 + 328 * (m : ℤ) - 220)

def H3 : Prop :=
  ∀ i : Fin 14,
    let m : ℕ := i.val + 2
    (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
      (4 ≤ m → (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card ≤ 1)} : ℤ) =
    ([9716, 43136, 119220, 266372, 519260, 919956, 1517828, 2369540,
      3539052, 5097620, 7123796, 9703428, 12929660, 16902932] : List ℤ).get (i.cast rfl)

def H4 : Prop :=
  ∀ i : Fin 12,
    let m : ℕ := i.val + 4
    (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
      2 ≤ (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card} : ℤ) =
    ([5216, 21560, 57936, 125528, 237920, 411096,
      663440, 1015736, 1491168, 2115320, 2916176, 3924120] : List ℤ).get (i.cast rfl)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a146126.main := by
  classical
  intro ⟨ha4, ha5, hdiff⟩ hsplit hk01 hk23
  have hcard_lt4 : ∀ {m : ℕ} (hm : m < 4),
      Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3} =
      Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
        (4 ≤ m → (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card ≤ 1)} := by
    intro m hm
    refine Nat.card_congr
      ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, fun h4 => absurd h4 (by omega)⟩,
       fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩,
       fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  have hcard_ge4 : ∀ {m : ℕ} (hm : 4 ≤ m),
      (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3} : ℤ) =
      (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
        (4 ≤ m → (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card ≤ 1)} : ℤ) +
      (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3 ∧
        2 ≤ (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card} : ℤ) := by
    intro m hm
    norm_cast
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_sum]
    refine Fintype.card_congr
      ⟨fun x =>
        if h1 : (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
            3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x.1 p.1 p.2 = true).card ≤ 1
        then Sum.inl ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, fun _ => h1⟩
        else Sum.inr ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, by omega⟩,
       fun y => match y with
        | Sum.inl x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
        | Sum.inr x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩,
       fun x => by dsimp only; split_ifs <;> rfl,
       fun y => by
         rcases y with x | x
         · dsimp only; rw [dif_pos (x.2.2.2.2 hm)]
         · dsimp only; rw [dif_neg (by have := x.2.2.2.2; omega)]⟩
  have ha6 : (a 6 : ℤ) = 9716 := by
    have h1 := hsplit 2 (by omega); have h2 := hk01 ⟨0, by decide⟩; dsimp only at h2
    rw [hcard_lt4 (by omega)] at h1; rw [h1, h2]; norm_num
  have ha7 : (a 7 : ℤ) = 43201 := by
    have h1 := hsplit 3 (by omega); have h2 := hk01 ⟨1, by decide⟩; dsimp only at h2
    rw [hcard_lt4 (by omega)] at h1; rw [h1, h2]; norm_num
  have ha_ge8 : ∀ i : Fin 12,
      (a (i.val + 8) : ℤ) =
        ([119220, 266372, 519260, 919956, 1517828, 2369540,
          3539052, 5097620, 7123796, 9703428, 12929660, 16902932] : List ℤ).get (i.cast rfl) +
        ([5216, 21560, 57936, 125528, 237920, 411096,
          663440, 1015736, 1491168, 2115320, 2916176, 3924120] : List ℤ).get (i.cast rfl) +
        (12 * ((i.val + 4 : ℕ) : ℤ) ^ 4 - 36 * ((i.val + 4 : ℕ) : ℤ) ^ 3 -
          77 * ((i.val + 4 : ℕ) : ℤ) ^ 2 + 328 * ((i.val + 4 : ℕ) : ℤ) - 220) := by
    intro i
    have h1 := hsplit (i.val + 4) (by omega)
    rw [show i.val + 4 + 4 = i.val + 8 by omega, if_neg (by omega), if_neg (by omega)] at h1
    rw [hcard_ge4 (show 4 ≤ i.val + 4 by omega)] at h1
    have h2 := hk01 ⟨i.val + 2, by omega⟩
    have h3 := hk23 i
    dsimp only at h2 h3
    rw [h1, h2, h3]
    have hget : ([9716, 43136, 119220, 266372, 519260, 919956, 1517828, 2369540,
        3539052, 5097620, 7123796, 9703428, 12929660, 16902932] : List ℤ).get
        ((⟨i.val + 2, by omega⟩ : Fin 14).cast rfl) =
      ([119220, 266372, 519260, 919956, 1517828, 2369540,
        3539052, 5097620, 7123796, 9703428, 12929660, 16902932] : List ℤ).get (i.cast rfl) := by
      fin_cases i <;> rfl
    rw [hget]
  have ha8 : (a 8 : ℤ) = 125064 := by simpa using ha_ge8 ⟨0, by decide⟩
  have ha9 : (a 9 : ℤ) = 290427 := by simpa using ha_ge8 ⟨1, by decide⟩
  have ha10 : (a 10 : ℤ) = 583948 := by simpa using ha_ge8 ⟨2, by decide⟩
  have ha11 : (a 11 : ℤ) = 1060251 := by simpa using ha_ge8 ⟨3, by decide⟩
  have ha12 : (a 12 : ℤ) = 1783944 := by simpa using ha_ge8 ⟨4, by decide⟩
  have ha13 : (a 13 : ℤ) = 2829619 := by simpa using ha_ge8 ⟨5, by decide⟩
  have ha14 : (a 14 : ℤ) = 4281852 := by simpa using ha_ge8 ⟨6, by decide⟩
  have ha15 : (a 15 : ℤ) = 6235203 := by simpa using ha_ge8 ⟨7, by decide⟩
  have ha16 : (a 16 : ℤ) = 8794216 := by simpa using ha_ge8 ⟨8, by decide⟩
  have ha17 : (a 17 : ℤ) = 12073419 := by simpa using ha_ge8 ⟨9, by decide⟩
  have ha18 : (a 18 : ℤ) = 16197324 := by simpa using ha_ge8 ⟨10, by decide⟩
  have ha19 : (a 19 : ℤ) = 21300427 := by simpa using ha_ge8 ⟨11, by decide⟩
  have hrec : ∀ n : ℕ, 12 < n →
      (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
    intro n hn
    by_cases h20 : 20 ≤ n
    · have hd := hdiff (n - 5) (by omega)
      rw [show n - 5 + 5 = n by omega, show n - 5 + 4 = n - 1 by omega,
          show n - 5 + 3 = n - 2 by omega, show n - 5 + 2 = n - 3 by omega,
          show n - 5 + 1 = n - 4 by omega] at hd
      omega
    · interval_cases n <;> simp only [ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19] <;> norm_num
  refine ⟨?_, hrec⟩
  let f : ℕ → ℚ := fun n => if n < 4 then 0 else (a n : ℚ)
  have h15 : (1 - (X : PowerSeries ℚ)) ^ 5 =
      1 - 5 * X + 10 * X ^ 2 - 10 * X ^ 3 + 5 * X ^ 4 - X ^ 5 := by ring
  have hmul : PowerSeries.mk f * (1 - (X : PowerSeries ℚ)) ^ 5 =
      PowerSeries.mk f - 5 * (X ^ 1 * PowerSeries.mk f) + 10 * (X ^ 2 * PowerSeries.mk f) -
      10 * (X ^ 3 * PowerSeries.mk f) + 5 * (X ^ 4 * PowerSeries.mk f) -
      X ^ 5 * PowerSeries.mk f := by
    rw [h15]; ring
  ext k
  rw [hmul]
  simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow,
    show (5 : PowerSeries ℚ) = C 5 by rfl, show (10 : PowerSeries ℚ) = C 10 by rfl,
    show (235 : PowerSeries ℚ) = C 235 by rfl, show (8541 : PowerSeries ℚ) = C 8541 by rfl,
    show (3029 : PowerSeries ℚ) = C 3029 by rfl, show (3869 : PowerSeries ℚ) = C 3869 by rfl,
    show (1132 : PowerSeries ℚ) = C 1132 by rfl, show (1212 : PowerSeries ℚ) = C 1212 by rfl,
    show (430 : PowerSeries ℚ) = C 430 by rfl, show (18 : PowerSeries ℚ) = C 18 by rfl,
    PowerSeries.coeff_C_mul]
  by_cases hk : k ≤ 12
  · have ha4q : (a 4 : ℚ) = 0 := by exact_mod_cast ha4
    have ha5q : (a 5 : ℚ) = 235 := by exact_mod_cast ha5
    have ha6q : (a 6 : ℚ) = 9716 := by exact_mod_cast ha6
    have ha7q : (a 7 : ℚ) = 43201 := by exact_mod_cast ha7
    have ha8q : (a 8 : ℚ) = 125064 := by exact_mod_cast ha8
    have ha9q : (a 9 : ℚ) = 290427 := by exact_mod_cast ha9
    have ha10q : (a 10 : ℚ) = 583948 := by exact_mod_cast ha10
    have ha11q : (a 11 : ℚ) = 1060251 := by exact_mod_cast ha11
    have ha12q : (a 12 : ℚ) = 1783944 := by exact_mod_cast ha12
    interval_cases k <;> simp [f, ha4q, ha5q, ha6q, ha7q, ha8q, ha9q, ha10q, ha11q, ha12q] <;> norm_num
  · have hk12 : 12 < k := by omega
    have hr := hrec k hk12
    have hrq : (a k : ℚ) = 5 * (a (k - 1) : ℚ) - 10 * (a (k - 2) : ℚ) +
        10 * (a (k - 3) : ℚ) - 5 * (a (k - 4) : ℚ) + (a (k - 5) : ℚ) := by
      exact_mod_cast hr
    have hk4 : ¬(k < 4) := by omega
    have hif : ∀ d ≤ 5, d ≤ k ∧ ¬(k - d < 4) := fun d hd => ⟨by omega, by omega⟩
    have hne : ∀ d ≤ 12, k ≠ d := fun d hd => by omega
    simp only [f, hk4, (hif 1 (by omega)).1, (hif 1 (by omega)).2,
      (hif 2 (by omega)).1, (hif 2 (by omega)).2, (hif 3 (by omega)).1, (hif 3 (by omega)).2,
      (hif 4 (by omega)).1, (hif 4 (by omega)).2, (hif 5 (by omega)).1, (hif 5 (by omega)).2,
      hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hne 8 (by omega),
      hne 9 (by omega), hne 10 (by omega), hne 11 (by omega), hne 12 (by omega),
      ↓reduceIte, mul_zero, add_zero, sub_zero]
    linarith

end OMA.R_oeis_a146126_R2
