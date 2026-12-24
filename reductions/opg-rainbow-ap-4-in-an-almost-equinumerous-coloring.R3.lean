import OMAStatements.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

/-
# Exact Inclusion-Exclusion Double-Count Reduction for Rainbow AP(4) (`R3`)

Reduces `opg-rainbow-ap-4-in-an-almost-equinumerous-coloring` via an unconditional exact
inclusion-exclusion identity over all `p * (p - 1)` non-degenerate 4-term arithmetic progressions
`(a, r)` (`r ≠ 0`) in `ZMod p` for every prime `p ≥ 5`:

1. **Pointwise excess-pair identity**: for every 4-tuple of colors `c : Fin 4 → Fin 4`,
   `(if Injective c then 1 else 0) + pairCount c = 1 + (pairCount c - 1)`,
   where `pairCount c` counts equal pairs among the 6 index pairs `0 ≤ i < j ≤ 3`
   (so `pairCount c - 1` equals `0` on rainbow and `(2,1,1)` patterns, `1` on `(2,2)`,
   `2` on `(3,1)`, and `5` on `(4)`).
2. **Six affine bijections on `ZMod p`**: for each `0 ≤ i < j ≤ 3`, since `p ≥ 5` is prime,
   `((j : ZMod p) - (i : ZMod p)) ≠ 0`, so `(a, r) ↦ (a + i * r, a + j * r)` bijects
   `ZMod p × (ZMod p \ {0})` onto `{(x, y) | x ≠ y}`. Summing over all 6 pairs yields
   `R + 6 * ∑ c, |A_c| * (|A_c| - 1) = p * (p - 1) + ∑_{a, r ≠ 0} (pairCount(a, r) - 1)`.
3. Combining this unconditional identity with `H1` (exact second-moment evaluation
   `4 * ∑ c, |A_c| * (|A_c| - 1) = (p - 1) * (p - 3)` for odd primes `p ≥ 5`) gives the lossless
   identity `2 * R + (p - 1) * (p - 9) = 2 * ∑_{a, r ≠ 0} (pairCount(a, r) - 1)`, so `H2`
   forces `R > 0` and yields a rainbow 4-AP.
-/

namespace OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R3

open OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

private lemma diff_ne_zero_zmod {p i j : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hij : i < j) (hj3 : j ≤ 3) : ((j : ZMod p) - (i : ZMod p)) ≠ 0 := by
  have hcast : ((j : ZMod p) - (i : ZMod p)) = ((j - i : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (le_of_lt hij)]
  rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private lemma pair_sum_of_affine {p i j : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hij : i < j) (hj3 : j ≤ 3) (col : ZMod p → Fin 4) :
    ∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (if col (a + (i : ZMod p) * r) = col (a + (j : ZMod p) * r) then (1 : ℕ) else 0) =
    ∑ c : Fin 4,
      Set.ncard {x : ZMod p | col x = c} * (Set.ncard {x : ZMod p | col x = c} - 1) := by
  have hd : ((j : ZMod p) - (i : ZMod p)) ≠ 0 := diff_ne_zero_zmod hp5 hij hj3
  let d : ZMod p := (j : ZMod p) - (i : ZMod p)
  have h1 :
      ∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (if col (a + (i : ZMod p) * r) = col (a + (j : ZMod p) * r) then (1 : ℕ) else 0) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).offDiag,
        (if col x.1 = col x.2 then (1 : ℕ) else 0) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun ar _ => (ar.1 + (i : ZMod p) * ar.2, ar.1 + (j : ZMod p) * ar.2))
      ?_ ?_ ?_ ?_
    · intro ar har
      rw [Finset.mem_product, Finset.mem_erase] at har
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      intro heq
      have hsub : d * ar.2 = 0 := by
        dsimp only [d]
        linear_combination -heq
      rcases mul_eq_zero.mp hsub with h | h
      · exact hd h
      · exact har.2.1 h
    · intro ar₁ _ ar₂ _ h
      have hfst : ar₁.1 + (i : ZMod p) * ar₁.2 = ar₂.1 + (i : ZMod p) * ar₂.2 :=
        congrArg Prod.fst h
      have hsnd : ar₁.1 + (j : ZMod p) * ar₁.2 = ar₂.1 + (j : ZMod p) * ar₂.2 :=
        congrArg Prod.snd h
      have hmul : d * (ar₁.2 - ar₂.2) = 0 := by
        dsimp only [d]
        linear_combination hsnd - hfst
      have hr : ar₁.2 = ar₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd)
      have ha : ar₁.1 = ar₂.1 := by
        rw [hr] at hfst
        exact add_right_cancel hfst
      exact Prod.ext ha hr
    · intro xy hxy
      rw [Finset.mem_offDiag] at hxy
      let r : ZMod p := (xy.2 - xy.1) * d⁻¹
      let a : ZMod p := xy.1 - (i : ZMod p) * r
      refine ⟨(a, r), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_erase]
        refine ⟨Finset.mem_univ _, ?_, Finset.mem_univ _⟩
        intro hr0
        have hdiff : xy.2 - xy.1 = 0 :=
          (mul_eq_zero.mp hr0).resolve_right (inv_ne_zero hd)
        exact hxy.2.2 (sub_eq_zero.mp hdiff).symm
      · refine Prod.ext ?_ ?_
        · dsimp only [a]
          ring
        · have hdr : d * r = xy.2 - xy.1 := by
            dsimp only [r]
            rw [mul_comm, mul_assoc, inv_mul_cancel₀ hd, mul_one]
          dsimp only [a]
          linear_combination hdr
    · intro ar _
      rfl
  rw [h1]
  have hsplit : ∀ xy : ZMod p × ZMod p,
      (if col xy.1 = col xy.2 then (1 : ℕ) else 0) =
      ∑ c : Fin 4, (if col xy.1 = c ∧ col xy.2 = c then (1 : ℕ) else 0) := by
    intro xy
    by_cases h : col xy.1 = col xy.2
    · rw [if_pos h]
      rw [Finset.sum_eq_single (col xy.1)]
      · simp [h]
      · intro c _ hc
        simp [Ne.symm hc]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero ?_
      intro c _
      refine if_neg ?_
      rintro ⟨h1c, h2c⟩
      exact h (h1c.trans h2c.symm)
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  have hfilt :
      ∑ xy ∈ (Finset.univ : Finset (ZMod p)).offDiag,
        (if col xy.1 = c ∧ col xy.2 = c then (1 : ℕ) else 0) =
      ((Finset.univ.filter fun x : ZMod p => col x = c).offDiag).card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    congr 1
    ext ⟨x, y⟩
    simp [Finset.mem_offDiag, and_left_comm, and_comm]
  rw [hfilt, Finset.offDiag_card]
  have hset : ({x : ZMod p | col x = c} : Set (ZMod p)) =
      ↑(Finset.univ.filter fun x : ZMod p => col x = c) := by
    ext x
    simp
  rw [hset, Set.ncard_coe_finset]
  have hmul : ∀ m : ℕ, m * m - m = m * (m - 1) := by
    intro m
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.mul_succ]
      omega
  exact hmul _

private lemma tuple_injective_iff (c₀ c₁ c₂ c₃ : Fin 4) :
    Function.Injective ![c₀, c₁, c₂, c₃] ↔
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ := by
  constructor
  · intro hinj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := 1) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := 2) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := 3) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := (1 : Fin 4)) (a₂ := 2) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := (1 : Fin 4)) (a₂ := 3) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := (2 : Fin 4)) (a₂ := 3) h) (by decide)
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private lemma pointwise_rainbow_identity (c₀ c₁ c₂ c₃ : Fin 4) :
    (if Function.Injective ![c₀, c₁, c₂, c₃] then (1 : ℕ) else 0) +
      ((if c₀ = c₁ then 1 else 0) + (if c₀ = c₂ then 1 else 0) +
       (if c₀ = c₃ then 1 else 0) + (if c₁ = c₂ then 1 else 0) +
       (if c₁ = c₃ then 1 else 0) + (if c₂ = c₃ then 1 else 0)) =
    1 + (((if c₀ = c₁ then 1 else 0) + (if c₀ = c₂ then 1 else 0) +
          (if c₀ = c₃ then 1 else 0) + (if c₁ = c₂ then 1 else 0) +
          (if c₁ = c₃ then 1 else 0) + (if c₂ = c₃ then 1 else 0)) - 1) := by
  simp only [tuple_injective_iff]
  by_cases h : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃
  · rcases h with ⟨h01, h02, h03, h12, h13, h23⟩
    simp [h01, h02, h03, h12, h13, h23]
  · rw [if_neg h]
    have hpos : 1 ≤ (if c₀ = c₁ then 1 else 0) + (if c₀ = c₂ then 1 else 0) +
        (if c₀ = c₃ then 1 else 0) + (if c₁ = c₂ then 1 else 0) +
        (if c₁ = c₃ then 1 else 0) + (if c₂ = c₃ then 1 else 0) := by
      by_contra h0
      apply h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; simp [heq] at h0)
    omega

private lemma ap4_eq_vec {p : ℕ} (col : ZMod p → Fin 4) (a r : ZMod p) :
    (fun i : Fin 4 => col (a + i.val * r)) =
      ![col a, col (a + r), col (a + 2 * r), col (a + 3 * r)] := by
  funext i
  fin_cases i <;> simp

private lemma double_count_identity {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (col : ZMod p → Fin 4) :
    (∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      if Function.Injective (fun i : Fin 4 => col (a + i.val * r)) then (1 : ℕ) else 0) +
    6 * (∑ c : Fin 4,
      Set.ncard {x : ZMod p | col x = c} * (Set.ncard {x : ZMod p | col x = c} - 1)) =
    p * (p - 1) +
    (∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (((if col a = col (a + r) then 1 else 0) +
        (if col a = col (a + 2 * r) then 1 else 0) +
        (if col a = col (a + 3 * r) then 1 else 0) +
        (if col (a + r) = col (a + 2 * r) then 1 else 0) +
        (if col (a + r) = col (a + 3 * r) then 1 else 0) +
        (if col (a + 2 * r) = col (a + 3 * r) then 1 else 0)) - 1)) := by
  have hsum :
      ∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ((if Function.Injective (fun i : Fin 4 => col (a + i.val * r)) then (1 : ℕ) else 0) +
         ((if col a = col (a + r) then 1 else 0) +
          (if col a = col (a + 2 * r) then 1 else 0) +
          (if col a = col (a + 3 * r) then 1 else 0) +
          (if col (a + r) = col (a + 2 * r) then 1 else 0) +
          (if col (a + r) = col (a + 3 * r) then 1 else 0) +
          (if col (a + 2 * r) = col (a + 3 * r) then 1 else 0))) =
      ∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (1 + (((if col a = col (a + r) then 1 else 0) +
               (if col a = col (a + 2 * r) then 1 else 0) +
               (if col a = col (a + 3 * r) then 1 else 0) +
               (if col (a + r) = col (a + 2 * r) then 1 else 0) +
               (if col (a + r) = col (a + 3 * r) then 1 else 0) +
               (if col (a + 2 * r) = col (a + 3 * r) then 1 else 0)) - 1)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
    rw [ap4_eq_vec]
    exact pointwise_rainbow_identity (col a) (col (a + r)) (col (a + 2 * r)) (col (a + 3 * r))
  simp only [Finset.sum_add_distrib] at hsum
  have h01 := pair_sum_of_affine (i := 0) (j := 1) hp5 (by omega) (by omega) col
  have h02 := pair_sum_of_affine (i := 0) (j := 2) hp5 (by omega) (by omega) col
  have h03 := pair_sum_of_affine (i := 0) (j := 3) hp5 (by omega) (by omega) col
  have h12 := pair_sum_of_affine (i := 1) (j := 2) hp5 (by omega) (by omega) col
  have h13 := pair_sum_of_affine (i := 1) (j := 3) hp5 (by omega) (by omega) col
  have h23 := pair_sum_of_affine (i := 2) (j := 3) hp5 (by omega) (by omega) col
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at h01 h02 h03 h12 h13 h23
  have hones :
      ∑ _a : ZMod p, ∑ _r ∈ (Finset.univ : Finset (ZMod p)).erase 0, (1 : ℕ) = p * (p - 1) := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), ZMod.card]
  rw [h01, h02, h03, h12, h13, h23, hones] at hsum
  omega

/-- Exact second-moment identity for almost equinumerous 4-colorings on odd primes `p ≥ 5`:
since `p ≡ 1` or `3 (mod 4)` and the four color-class sizes sum to `p` with each in
`{p / 4, (p + 3) / 4}`, the ordered monochromatic pair count satisfies
`4 * ∑ c, |A_c| * (|A_c| - 1) = (p - 1) * (p - 3)`. -/
def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p.Prime → ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
    4 * (∑ c : Fin 4,
      Set.ncard {x : ZMod p | col x = c} * (Set.ncard {x : ZMod p | col x = c} - 1)) =
    (p - 1) * (p - 3)

/-- Lossless excess-multiplicity condition: for all sufficiently large primes `p ≥ N`
(`N ≥ 11`) and every almost equinumerous 4-coloring `col : ZMod p → Fin 4`, twice the total
excess monochromatic pair sum `∑_{a, r ≠ 0} (pairCount(a, r) - 1)` strictly exceeds
`(p - 1) * (p - 9)`. Combined with `H1` and the unconditional double-count identity in `main`,
this is strictly equivalent to the existence of a rainbow 4-term arithmetic progression. -/
def H2 : Prop :=
  ∃ N : ℕ, 11 ≤ N ∧ ∀ (p : ℕ) [NeZero p], N ≤ p → p.Prime →
    ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
      (p - 1) * (p - 9) <
        2 * ∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (((if col a = col (a + r) then 1 else 0) +
            (if col a = col (a + 2 * r) then 1 else 0) +
            (if col a = col (a + 3 * r) then 1 else 0) +
            (if col (a + r) = col (a + 2 * r) then 1 else 0) +
            (if col (a + r) = col (a + 3 * r) then 1 else 0) +
            (if col (a + 2 * r) = col (a + 3 * r) then 1 else 0)) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring.main := by
  intro h1 h2
  rcases h2 with ⟨N, hN11, h2⟩
  refine ⟨N, ?_⟩
  intro p hpN hp col hcol
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp5 : 5 ≤ p := by omega
  have hp9 : 9 ≤ p := by omega
  have hid := double_count_identity hp5 col
  have heq := h1 p hp5 hp col hcol
  have hlt := h2 p hpN hp col hcol
  have h3eq : 3 * ((p - 1) * (p - 3)) = 2 * (p * (p - 1)) + (p - 1) * (p - 9) := by
    have hsub : 3 * (p - 3) = 2 * p + (p - 9) := by omega
    calc
      3 * ((p - 1) * (p - 3)) = (p - 1) * (3 * (p - 3)) := by ring
      _ = (p - 1) * (2 * p + (p - 9)) := by rw [hsub]
      _ = 2 * (p * (p - 1)) + (p - 1) * (p - 9) := by ring
  have hpos :
      0 < ∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (if Function.Injective (fun i : Fin 4 => col (a + i.val * r)) then (1 : ℕ) else 0) := by
    omega
  have hne :
      (∑ a : ZMod p, ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (if Function.Injective (fun i : Fin 4 => col (a + i.val * r)) then (1 : ℕ) else 0)) ≠ 0 :=
    Nat.ne_of_gt hpos
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨r, hr_mem, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨a, r, (Finset.mem_erase.mp hr_mem).1, ?_⟩
  by_contra hnot
  simp [hnot] at hr

end OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R3
