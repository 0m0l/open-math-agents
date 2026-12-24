import OMAStatements.S_mo_359114

-- Credit: @mjkang-estrella

namespace OMA.P_mo_359114

open Polynomial OMA.S_mo_359114

lemma card_degreeLT (F : Type) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (degreeLT F n) = Fintype.card F ^ n := by
  rw [Nat.card_congr (degreeLTEquiv F n).toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

lemma autCard_eq (F : Type) [Field F] [Fintype F] (a : ℤ) :
    (autCard F a a : ℝ) = ((Fintype.card F : ℝ) ^ 2 - 1) * ((Fintype.card F : ℝ) ^ 2 - Fintype.card F) := by
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h2 : Fintype.card F ≤ Fintype.card F ^ 2 := by nlinarith
  unfold autCard
  rw [if_pos rfl, Matrix.card_GL_field]
  simp [Fin.prod_univ_two]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ h1), Nat.cast_sub h2]
  push_cast; ring

lemma autCard_ne (F : Type) [Field F] [Fintype F] (a b : ℤ) (h : a ≠ b) :
    (autCard F a b : ℝ) = ((Fintype.card F : ℝ) - 1) ^ 2 *
      (Fintype.card F : ℝ) ^ ((a - b).natAbs + 1) := by
  classical
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  unfold autCard
  rw [if_neg h, Nat.card_prod, Nat.card_prod, card_degreeLT, Nat.card_eq_fintype_card,
    Fintype.card_units]
  push_cast [Nat.cast_sub h1]
  ring

lemma geom (q : ℝ) (hq : 1 < q) (c : ℕ) :
    ∑' k : ℕ, 1 / ((q - 1) ^ 2 * q ^ (2 * k + c)) =
      1 / ((q - 1) ^ 2 * q ^ c) * (q ^ 2 / (q ^ 2 - 1)) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ 1 / q ^ 2 := by positivity
  have hr1 : 1 / q ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hfun : (fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ (2 * k + c))) =
      fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ c) * (1 / q ^ 2) ^ k := by
    funext k
    rw [pow_add, pow_mul, one_div_pow]
    field_simp
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  congr 1
  have : q ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp

lemma summ (q : ℝ) (hq : 1 < q) (c : ℕ) :
    Summable (fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ (2 * k + c))) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ 1 / q ^ 2 := by positivity
  have hr1 : 1 / q ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hfun : (fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ (2 * k + c))) =
      fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ c) * (1 / q ^ 2) ^ k := by
    funext k
    rw [pow_add, pow_mul, one_div_pow]
    field_simp
  rw [hfun]
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left _

/-- Splitting types of degree `d` are indexed by `ℕ`. -/
def idx (d : ℤ) : ℕ ≃ {a : ℤ // d ≤ 2 * a} where
  toFun k := ⟨(d + 1) / 2 + k, by omega⟩
  invFun a := (a.1 - (d + 1) / 2).toNat
  left_inv k := by simp
  right_inv a := by
    ext
    simp only
    have := a.2
    omega

end OMA.P_mo_359114

open OMA.P_mo_359114 OMA.S_mo_359114 in
theorem OMA.solution : type_of% @OMA.S_mo_359114.main := by
  intro F _ _ d
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq2 : (2 : ℝ) ≤ q := by
    have h : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
    rw [hqdef]; exact_mod_cast h
  have hq : 1 < q := by linarith
  unfold massRank2
  rw [← (idx d).tsum_eq]
  simp only [idx, Equiv.coe_fn_mk]
  rcases Int.emod_two_eq_zero_or_one d with hd | hd
  · -- even degree: the balanced type `O(d/2) ⊕ O(d/2)` and then `a - b = 2k`, `k ≥ 1`
    have hfun : (fun k : ℕ => (1 : ℝ) / (autCard F ((d + 1) / 2 + k) (d - ((d + 1) / 2 + k)) : ℝ)) =
        fun k : ℕ => if k = 0 then 1 / ((q ^ 2 - 1) * (q ^ 2 - q))
          else 1 / ((q - 1) ^ 2 * q ^ (2 * k + 1)) := by
      funext k
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have : d - ((d + 1) / 2 + ((0 : ℕ) : ℤ)) = (d + 1) / 2 + ((0 : ℕ) : ℤ) := by omega
        rw [this, autCard_eq, if_pos rfl]
      · rw [autCard_ne _ _ _ (by omega), if_neg (by omega)]
        have : ((d + 1) / 2 + (k : ℤ) - (d - ((d + 1) / 2 + k))).natAbs = 2 * k := by omega
        rw [this]
    rw [hfun]
    have hs : Summable (fun k : ℕ => if k = 0 then 1 / ((q ^ 2 - 1) * (q ^ 2 - q))
          else 1 / ((q - 1) ^ 2 * q ^ (2 * k + 1))) := by
      rw [← summable_nat_add_iff 1]
      have := summ q hq 3
      refine this.congr (fun k => ?_)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      congr 3 <;> ring
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, if_true, ↓reduceIte]
    have : (fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ (2 * (k + 1) + 1))) =
        fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ (2 * k + 3)) := by
      funext k; congr 3 <;> ring
    rw [this, geom q hq 3]
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : q ^ 2 - 1 ≠ 0 := by nlinarith
    have h3 : q ^ 2 - q ≠ 0 := by nlinarith
    have h4 : q ≠ 0 := by linarith
    field_simp
    ring
  · -- odd degree: `a - b = 2k + 1`
    have hfun : (fun k : ℕ => (1 : ℝ) / (autCard F ((d + 1) / 2 + k) (d - ((d + 1) / 2 + k)) : ℝ)) =
        fun k : ℕ => 1 / ((q - 1) ^ 2 * q ^ (2 * k + 2)) := by
      funext k
      rw [autCard_ne _ _ _ (by omega)]
      have : ((d + 1) / 2 + (k : ℤ) - (d - ((d + 1) / 2 + k))).natAbs = 2 * k + 1 := by omega
      rw [this]
    rw [hfun, geom q hq 2]
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : q ^ 2 - 1 ≠ 0 := by nlinarith
    have h4 : q ≠ 0 := by linarith
    field_simp
