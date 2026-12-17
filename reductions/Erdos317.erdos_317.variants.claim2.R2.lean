import FormalConjectures.ErdosProblems.«317»

/-!
# Erdős 317: reduction by support size

Credit: @bigdegenenergy.
-/
namespace OMA.R_Erdos317_erdos_317_variants_claim2_R2

open Filter Finset

private lemma consecutive_product_lt_lcm {n : ℕ} (hn : 5 ≤ n) :
    n * (n - 1) < (Icc 1 n).lcm id := by
  let L := (Icc 1 n).lcm id
  change n * (n - 1) < L
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero
    simp [L, Finset.lcm_eq_zero_iff]
  have hd (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) : d ∣ L :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd1, hdn⟩)
  have hcop : Nat.Coprime n (n - 1) := by
    have h : Nat.Coprime (1 + (n - 1)) (n - 1) :=
      Nat.coprime_add_self_left.mpr (by simp)
    rwa [show 1 + (n - 1) = n by omega] at h
  have hp : n * (n - 1) ∣ L := hcop.mul_dvd_of_dvd_of_dvd
    (hd n (by omega) le_rfl) (hd (n - 1) (by omega) (by omega))
  refine lt_of_le_of_ne (Nat.le_of_dvd hL hp) ?_
  intro he
  -- Equality would force n - 2 to divide the remainder 2.
  have hm : n - 2 ∣ n * (n - 1) := he.symm ▸ hd (n - 2) (by omega) (by omega)
  have hexp : n * (n - 1) = (n - 2) * ((n - 2) + 3) + 2 := by
    calc
      n * (n - 1) = ((n - 2) + 2) * ((n - 2) + 1) :=
        congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  rw [hexp] at hm
  have h2 : n - 2 ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_right (n - 2) _)).mpr hm
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

/-- Sparse case, including opposite signs on two different denominators. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ δ : Fin n → ℚ, δ '' Set.univ ⊆ {-1, 0, 1} →
    (univ.filter (fun k => δ k ≠ 0)).card ≤ 2 →
    letI lhs := |∑ k, ((δ k : ℚ) / (k + 1))|
    lhs ≠ 0 → lhs > 1 / (Icc 1 n).lcm id

/-- Open remainder: the eventual strict bound for at least three nonzero coefficients. -/
def H2 : Prop :=
  ∀ᶠ n in atTop, ∀ δ : Fin n → ℚ, δ '' Set.univ ⊆ {-1, 0, 1} →
    3 ≤ (univ.filter (fun k => δ k ≠ 0)).card →
    letI lhs := |∑ k, ((δ k : ℚ) / (k + 1))|
    lhs ≠ 0 → lhs > 1 / (Icc 1 n).lcm id

lemma h1_proved : H1 := by
  intro n hn δ hδ hs hne
  -- Pad the support to two distinct indices, with an extra zero if needed.
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs
    (show 2 ≤ Fintype.card (Fin n) by simpa using (show 2 ≤ n by omega))
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ht
  have hsum : (∑ k : Fin n, δ k / (k + 1)) =
      δ i / ((i : ℚ) + 1) + δ j / ((j : ℚ) + 1) := by
    calc
      _ = ∑ k ∈ ({i, j} : Finset (Fin n)), δ k / (k + 1) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hz : δ k = 0 := by
          by_contra hz
          exact hk (hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
        simp [hz]
      _ = _ := by simp [hij]
  let a : ℕ := i.val + 1
  let b : ℕ := j.val + 1
  let D : ℕ := a * b
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hai : a ≤ n := by dsimp [a]; exact i.isLt
  have hbj : b ≤ n := by dsimp [b]; exact j.isLt
  have hab : a ≠ b := by
    intro he
    apply hij
    apply Fin.ext
    dsimp [a, b] at he
    omega
  have hDle : D ≤ n * (n - 1) := by
    rcases lt_or_gt_of_ne hab with h | h
    · change a * b ≤ n * (n - 1)
      rw [Nat.mul_comm a b]
      exact Nat.mul_le_mul hbj (by omega)
    · exact Nat.mul_le_mul hai (by omega)
  have hDpos : 0 < (D : ℚ) := by exact_mod_cast (Nat.mul_pos ha hb)
  have hDL : (D : ℚ) < ((Icc 1 n).lcm id : ℕ) := by
    exact_mod_cast (lt_of_le_of_lt hDle (consecutive_product_lt_lcm hn))
  have hint (k : Fin n) : ∃ z : ℤ, δ k = (z : ℚ) := by
    rcases hδ ⟨k, Set.mem_univ k, rfl⟩ with h | h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨u, hu⟩ := hint i
  obtain ⟨v, hv⟩ := hint j
  let z : ℤ := u * (b : ℤ) + v * (a : ℤ)
  have hfrac : δ i / ((i : ℚ) + 1) + δ j / ((j : ℚ) + 1) = (z : ℚ) / D := by
    have hai' : (i : ℚ) + 1 = (a : ℚ) := by simp [a]
    have hbj' : (j : ℚ) + 1 = (b : ℚ) := by simp [b]
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [hu, hv, hai', hbj']
    dsimp [z, D]
    push_cast
    field_simp
  rw [hsum, hfrac, abs_div, abs_of_pos hDpos] at hne ⊢
  have hz : z ≠ 0 := by
    intro h
    exact hne (by simp [h])
  have hnum : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
  exact lt_of_lt_of_le (div_lt_div_of_pos_left (by norm_num) hDpos hDL)
    (div_le_div_of_nonneg_right hnum hDpos.le)

theorem main : H1 → H2 → type_of% @Erdos317.erdos_317.variants.claim2 := by
  intro h1 h2
  filter_upwards [eventually_ge_atTop (5 : ℕ), h2] with n hn hdense
  intro δ hδ hne
  by_cases hs : (univ.filter (fun k => δ k ≠ 0)).card ≤ 2
  · exact h1 n hn δ hδ hs hne
  · exact hdense δ hδ (by omega) hne

end OMA.R_Erdos317_erdos_317_variants_claim2_R2
