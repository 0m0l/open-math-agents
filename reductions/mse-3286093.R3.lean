import OMAStatements.S_mse_3286093

namespace OMA.R_mse_3286093_R3

-- Credit: @bigdegenenergy.
open OMA.S_mse_3286093 (L)

/-- Uniqueness up to swapping for values strictly below the cutoff. -/
def H1 : Prop :=
  ∀ a b m n : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ m → 2 ≤ n →
    L a b < 2 ^ 30 → L a b = L m n → (a = m ∧ b = n) ∨ (a = n ∧ b = m)

/-- The complementary, unbounded uniqueness problem. -/
def H2 : Prop :=
  ∀ a b m n : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ m → 2 ≤ n →
    2 ^ 30 ≤ L a b → L a b = L m n → (a = m ∧ b = n) ∨ (a = n ∧ b = m)

private theorem entries_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : L a b < 2 ^ 30) : a < 30 ∧ b < 30 := by
  have lower (x y : ℕ) (hy : 2 ≤ y) (hx : 30 ≤ x) : 2 ^ 30 ≤ y ^ x :=
    (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hx).trans (Nat.pow_le_pow_left hy x)
  unfold L at h
  constructor <;> by_contra! hge
  · have := lower a b hb hge
    omega
  · have := lower b a ha hge
    omega

private theorem L_comm (a b : ℕ) : L a b = L b a := Nat.add_comm _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_sorted {a b m n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hab : a ≤ b) (hmn : m ≤ n)
    (hsmall : L a b < 2 ^ 30) (heq : L a b = L m n) : (a, b) = (m, n) := by
  let s := ((Finset.Ico 2 30).product (Finset.Ico 2 30)).filter
    (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ L p.1 p.2 < 2 ^ 30)
  let f := fun p : ℕ × ℕ => L p.1 p.2
  have hc : (s.image f).card = s.card := by decide +revert
  have hinj := Finset.injOn_of_card_image_eq hc
  have hsmall' : L m n < 2 ^ 30 := heq ▸ hsmall
  obtain ⟨ha', hb'⟩ := entries_lt ha hb hsmall
  obtain ⟨hm', hn'⟩ := entries_lt hm hn hsmall'
  have hmem {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hx' : x < 30) (hy' : y < 30)
      (hxy : x ≤ y) (hv : L x y < 2 ^ 30) : (x, y) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hx, hx'⟩, Finset.mem_Ico.mpr ⟨hy, hy'⟩⟩, hxy, hv⟩
  exact hinj (hmem ha hb ha' hb' hab hsmall) (hmem hm hn hm' hn' hmn hsmall') heq

/-- The bounded hypothesis is a theorem: check the cardinality of the image of the finite set
of sorted pairs. Sorting allows equal-entry pairs as well. -/
theorem bounded_uniqueness : H1 := by
  intro a b m n ha hb hm hn hs he
  rcases le_total a b with hab | hba <;> rcases le_total m n with hmn | hnm
  · exact Or.inl (Prod.mk.inj (small_sorted ha hb hm hn hab hmn hs he))
  · exact Or.inr (Prod.mk.inj (small_sorted ha hb hn hm hab hnm hs
      (he.trans (L_comm m n))))
  · exact Or.inr ((Prod.mk.inj (small_sorted hb ha hm hn hba hmn
      ((L_comm b a).trans_lt hs) ((L_comm b a).trans he))).symm)
  · exact Or.inl ((Prod.mk.inj (small_sorted hb ha hn hm hba hnm
      ((L_comm b a).trans_lt hs) ((L_comm b a).trans (he.trans (L_comm m n))))).symm)

theorem main : H1 → H2 → type_of% @OMA.S_mse_3286093.main := by
  intro h₁ h₂ a b m n ha hb hm hn he
  rcases lt_or_ge (L a b) (2 ^ 30) with hs | hs
  · exact h₁ a b m n ha hb hm hn hs he
  · exact h₂ a b m n ha hb hm hn hs he

end OMA.R_mse_3286093_R3
