import OMAStatements.S_mo_440978

namespace OMA.R_mo_440978_R1

open OMA.S_mo_440978 (IsHarmonic Q BoundedAboveOnPortion)

-- Credit: @bigdegenenergy
/-- The one-coordinate case holds with a fixed error of one quarter. -/
def H1 : Prop :=
  ∀ u : ℤ × ℤ → ℝ, IsHarmonic u →
    ((∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f n) ∨
     (∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f m)) →
    BoundedAboveOnPortion (1 / 4) u → ∃ c : ℝ, ∀ x : ℤ × ℤ, u x = c

/-- The complementary uniform estimate, for functions that genuinely depend on both coordinates. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
    ∀ u : ℤ × ℤ → ℝ, IsHarmonic u →
      (¬ ∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f n) →
      (¬ ∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f m) →
      ¬ BoundedAboveOnPortion ε u

theorem eq_zero_of_step_constant {g : ℤ → ℝ}
    (h : ∀ n : ℤ, g (n + 1) = g n) (n : ℤ) : g n = g 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h n).trans ih
  | pred n ih =>
      have hn := h (-(n : ℤ) - 1)
      rw [sub_add_cancel] at hn
      exact hn.symm.trans ih

private theorem affine_of_midpoint {f : ℤ → ℝ}
    (h : ∀ n : ℤ, 2 * f n = f (n + 1) + f (n - 1)) :
    ∀ n : ℤ, f n = (f 1 - f 0) * (n : ℝ) + f 0 := by
  have hd : ∀ n : ℤ, f (n + 1) - f n = f 1 - f 0 := by
    intro n
    apply eq_zero_of_step_constant (g := fun k => f (k + 1) - f k)
    intro k
    have hk := h (k + 1)
    rw [add_sub_cancel_right] at hk
    linarith
  intro n
  have hn := eq_zero_of_step_constant (g := fun k => f k - (f 1 - f 0) * (k : ℝ))
    (by
      intro k
      push_cast
      linarith [hd k]) n
  norm_num at hn
  linarith

private theorem interval_card (l r : ℤ) (h : l ≤ r + 1) :
    ((Finset.Icc l r).card : ℝ) = (r : ℝ) + 1 - (l : ℝ) := by
  exact_mod_cast Int.card_Icc_of_le l r h

private theorem affine_slope_zero {a b : ℝ} (first : Bool)
    (h : BoundedAboveOnPortion (1 / 4)
      (fun x => a * ((if first then x.1 else x.2 : ℤ) : ℝ) + b)) : a = 0 := by
  classical
  by_contra ha
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 - b) / |a|)
  have hk : 1 < |a| * (K : ℝ) + b := by
    have hk' := (div_lt_iff₀ (abs_pos.mpr ha)).mp hK
    linarith [mul_comm (K : ℝ) |a|]
  obtain ⟨N₀, hN₀⟩ := h
  let N := max N₀ (4 * K + 4)
  have hNK : 4 * (K : ℝ) + 4 ≤ (N : ℝ) := by
    exact_mod_cast (le_max_right N₀ (4 * K + 4))
  have hKle : (K : ℤ) ≤ (N : ℤ) := by
    have hn : 4 * K + 4 ≤ N := le_max_right _ _
    omega
  have hd := hN₀ N (le_max_left _ _)
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J := if 0 < a then Finset.Icc (-(N : ℤ)) (K : ℤ)
    else Finset.Icc (-(K : ℤ)) (N : ℤ)
  let R := if first then J ×ˢ I else I ×ˢ J
  have hI : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by
    dsimp [I]
    rw [interval_card _ _ (by omega)]
    push_cast
    ring
  have hJ : (J.card : ℝ) = (N : ℝ) + (K : ℝ) + 1 := by
    dsimp [J]
    split <;> rw [interval_card _ _ (by omega)] <;> push_cast <;> ring
  have hR : (R.card : ℝ) = ((N : ℝ) + K + 1) * (2 * (N : ℝ) + 1) := by
    cases first <;> simp [R, Finset.card_product, hI, hJ, mul_comm]
  have hQ : ((Q N).card : ℝ) = (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
    change (((I ×ˢ I).card : ℕ) : ℝ) = _
    rw [Finset.card_product, Nat.cast_mul, hI]
  have hJmem (t : ℤ) (ht : t ∈ I) (hv : a * (t : ℝ) + b ≤ 1) : t ∈ J := by
    have hti := Finset.mem_Icc.mp ht
    dsimp [J]
    split_ifs with hap
    · apply Finset.mem_Icc.mpr
      refine ⟨hti.1, ?_⟩
      rw [abs_of_pos hap] at hk
      by_contra! hbad
      have hcast : (K : ℝ) < (t : ℝ) := by exact_mod_cast hbad
      linarith [mul_lt_mul_of_pos_left hcast hap]
    · apply Finset.mem_Icc.mpr
      refine ⟨?_, hti.2⟩
      have han : a < 0 := lt_of_le_of_ne (le_of_not_gt hap) ha
      rw [abs_of_neg han] at hk
      by_contra! hbad
      have hcast : (t : ℝ) < -(K : ℝ) := by exact_mod_cast hbad
      linarith [mul_lt_mul_of_neg_left hcast han]
  have hs : {x : ℤ × ℤ | x ∈ Q N ∧ a * ((if first then x.1 else x.2 : ℤ) : ℝ) + b ≤ 1} ⊆
      (R : Set (ℤ × ℤ)) := by
    rintro x ⟨hx, hv⟩
    change x ∈ I ×ˢ I at hx
    have hp := Finset.mem_product.mp hx
    change x ∈ R
    cases first
    · exact Finset.mem_product.mpr ⟨hp.1, hJmem x.2 hp.2 hv⟩
    · exact Finset.mem_product.mpr ⟨hJmem x.1 hp.1 hv, hp.2⟩
  have hc := Set.ncard_le_ncard hs R.finite_toSet
  rw [Set.ncard_coe_finset] at hc
  have hcr : ((Set.ncard {x : ℤ × ℤ | x ∈ Q N ∧
      a * ((if first then x.1 else x.2 : ℤ) : ℝ) + b ≤ 1} : ℕ) : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast hc
  change (1 - 1 / 4) * ((Q N).card : ℝ) ≤ _ at hd
  rw [hQ] at hd
  rw [hR] at hcr
  have hwidth : (N : ℝ) + K + 1 < (1 - 1 / 4) * (2 * (N : ℝ) + 1) := by
    have hk0 : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
    linarith
  have hpos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hstrict := mul_lt_mul_of_pos_right hwidth hpos
  rw [mul_assoc] at hstrict
  exact (not_lt_of_ge (hd.trans hcr)) hstrict

theorem one_coordinate_case : H1 := by
  intro u hu hc hden
  obtain ⟨first, f, hf⟩ : ∃ (first : Bool) (f : ℤ → ℝ),
      ∀ n m : ℤ, u (n, m) = f (if first then n else m) := by
    rcases hc with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact ⟨true, f, hf⟩
    · exact ⟨false, f, hf⟩
  have hm (k : ℤ) : 2 * f k = f (k + 1) + f (k - 1) := by
    cases first
    · have hh := hu 0 k
      simp only [hf, Bool.false_eq_true, if_false] at hh
      linarith
    · have hh := hu k 0
      simp only [hf, if_true] at hh
      linarith
  have haf := affine_of_midpoint hm
  have heq : u = fun x : ℤ × ℤ => (f 1 - f 0) *
      ((if first then x.1 else x.2 : ℤ) : ℝ) + f 0 := by
    funext x
    rcases x with ⟨n, m⟩
    exact (hf n m).trans (haf _)
  rw [heq] at hden
  have hz := affine_slope_zero first hden
  exact ⟨f 0, fun x => by simp [heq, hz]⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_440978.main := by
  classical
  intro h₁ h₂
  obtain ⟨ε, hε, hεq, hrest⟩ := h₂
  refine ⟨ε, hε, by linarith, ?_⟩
  intro u hu hd
  by_cases hc : (∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f n) ∨
      (∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f m)
  · apply h₁ u hu hc
    obtain ⟨N₀, hN₀⟩ := hd
    refine ⟨N₀, fun N hN => ?_⟩
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (Q N).card)).trans (hN₀ N hN)
  · exact (hrest u hu (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h)) hd).elim

end OMA.R_mo_440978_R1
