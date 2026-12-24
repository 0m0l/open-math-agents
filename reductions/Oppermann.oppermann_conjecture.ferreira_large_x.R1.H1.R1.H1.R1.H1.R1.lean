import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

/-! Larger dyadic blocks contain enough disjoint narrow blocks to account for empty blocks. -/

namespace OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1

private theorem pow_split {a b : ℕ} (h : a ≤ b) :
    (2 : ℕ) ^ (b - a) * 2 ^ a = 2 ^ b := by
  rw [← pow_add, Nat.sub_add_cancel h]

private theorem count_of_pack
    {r a b j e : ℕ} {E : Finset ℕ}
    (hab : a ≤ b) (hbr : b ≤ r) (hE : E.card ≤ e)
    (hlo : 2 ^ r ≤ j * 2 ^ b) (hhi : j * 2 ^ b ≤ 2 ^ (r + 1))
    (hfit : (r + 5 + e) * 2 ^ a ≤ 2 ^ b)
    (hprime : ∀ i : ℕ, 2 ^ r ≤ i * 2 ^ a → i * 2 ^ a < 2 ^ (r + 2) → i ∉ E →
      ∃ m ∈ Finset.Ioc (i * 2 ^ a) ((i + 1) * 2 ^ a), m.Prime) :
    r + 5 ≤ ((Finset.Ioc (j * 2 ^ b) ((j + 1) * 2 ^ b)).filter Nat.Prime).card := by
  let s := j * 2 ^ (b - a)
  let t := s + (r + 5 + e)
  let I := Finset.Ico s t
  let J := I \ E
  have hs : s * 2 ^ a = j * 2 ^ b := by
    simp only [s, mul_assoc, pow_split hab]
  have ht : t * 2 ^ a ≤ (j + 1) * 2 ^ b := by
    calc
      t * 2 ^ a = j * 2 ^ b + (r + 5 + e) * 2 ^ a := by
        change (s + (r + 5 + e)) * 2 ^ a = _
        rw [add_mul, hs]
      _ ≤ j * 2 ^ b + 2 ^ b := Nat.add_le_add_left hfit _
      _ = (j + 1) * 2 ^ b := by rw [add_mul, one_mul]
  have hend : (j + 1) * 2 ^ b < 2 ^ (r + 2) := by
    have hwidth : 2 ^ b ≤ (2 : ℕ) ^ r := Nat.pow_le_pow_right (by decide) hbr
    have hstep : (2 : ℕ) ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [add_mul, one_mul, show r + 2 = (r + 1) + 1 by omega, pow_succ]
    omega
  have hbounds (i : J) : s ≤ i.val ∧ i.val < t :=
    Finset.mem_Ico.mp (Finset.mem_sdiff.mp i.property).1
  have hright (i : J) : (i.val + 1) * 2 ^ a ≤ (j + 1) * 2 ^ b :=
    (Nat.mul_le_mul_right _ (hbounds i).2).trans ht
  have hex (i : J) : ∃ m ∈ Finset.Ioc (i.val * 2 ^ a) ((i.val + 1) * 2 ^ a), m.Prime := by
    apply hprime i.val
    · calc
        2 ^ r ≤ j * 2 ^ b := hlo
        _ = s * 2 ^ a := hs.symm
        _ ≤ i.val * 2 ^ a := Nat.mul_le_mul_right _ (hbounds i).1
    · exact (Nat.mul_le_mul_right _ (by omega : i.val ≤ i.val + 1)).trans_lt
        ((hright i).trans_lt hend)
    · exact (Finset.mem_sdiff.mp i.property).2
  choose f hf hfp using hex
  have hmono : StrictMono f := by
    intro i k hik
    have hik' : i.val + 1 ≤ k.val := hik
    exact ((Finset.mem_Ioc.mp (hf i)).2.trans
      (Nat.mul_le_mul_right _ hik')).trans_lt (Finset.mem_Ioc.mp (hf k)).1
  let P := (Finset.Ioc (j * 2 ^ b) ((j + 1) * 2 ^ b)).filter Nat.Prime
  have hsub : J.attach.map ⟨f, hmono.injective⟩ ⊆ P := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hfp i⟩
    · rw [← hs]
      exact (Nat.mul_le_mul_right _ (hbounds i).1).trans_lt (Finset.mem_Ioc.mp (hf i)).1
    · exact (Finset.mem_Ioc.mp (hf i)).2.trans (hright i)
  have hJ : J.card ≤ P.card := by
    simpa using Finset.card_le_card hsub
  have hI : I.card = r + 5 + e := by simp [I, t]
  have hcards : I.card ≤ J.card + E.card := Finset.card_le_card_sdiff_add_card
  change r + 5 ≤ P.card
  omega

/-- The number of empty aligned narrow blocks on an extended dyadic shell is small. -/
def H1 : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 2 * p < q ∧ ∀ᶠ r : ℕ in Filter.atTop,
    let a := p * r / q
    ((Finset.Ico (2 ^ (r - a)) (2 ^ (r + 2 - a))).filter (fun i =>
      ((Finset.Ioc (i * 2 ^ a) ((i + 1) * 2 ^ a)).filter Nat.Prime).card = 0)).card ≤
      2 ^ (r / (8 * q))

/-- A block at the midpoint exponent fits enough narrow blocks even if some are empty. -/
def H2 : Prop :=
  ∀ p q : ℕ, 0 < p → 2 * p < q → ∀ᶠ r : ℕ in Filter.atTop,
    (r + 5 + 2 ^ (r / (8 * q))) * 2 ^ (p * r / q) ≤ 2 ^ ((2 * p + q) * r / (4 * q))

theorem main : H1 → H2 →
    OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨p, q, hp, hpq, h1⟩ h2
  refine ⟨2 * p + q, 4 * q, by omega, by omega, ?_⟩
  filter_upwards [h1, h2 p q hp hpq] with r hr1 hr2
  intro j hj
  let a := p * r / q
  let b := (2 * p + q) * r / (4 * q)
  have hbr : b ≤ r := Nat.div_le_of_le_mul (Nat.mul_le_mul_right r (by omega))
  have hab : a ≤ b := by
    have hb : 2 ^ a ≤ (2 : ℕ) ^ b := calc
      2 ^ a ≤ (r + 5 + 2 ^ (r / (8 * q))) * 2 ^ a := by
        simpa only [one_mul] using
          (Nat.mul_le_mul_right (2 ^ a) (by omega : 1 ≤ r + 5 + 2 ^ (r / (8 * q))))
      _ ≤ 2 ^ b := hr2
    exact le_of_not_gt (fun h => (Nat.pow_lt_pow_right (by decide) h).not_ge hb)
  have har : a ≤ r := hab.trans hbr
  let E := (Finset.Ico (2 ^ (r - a)) (2 ^ (r + 2 - a))).filter (fun i =>
    ((Finset.Ioc (i * 2 ^ a) ((i + 1) * 2 ^ a)).filter Nat.Prime).card = 0)
  have hE : E.card ≤ 2 ^ (r / (8 * q)) := hr1
  have hprime (i : ℕ) (hlo : 2 ^ r ≤ i * 2 ^ a) (hhi : i * 2 ^ a < 2 ^ (r + 2))
      (hi : i ∉ E) : ∃ m ∈ Finset.Ioc (i * 2 ^ a) ((i + 1) * 2 ^ a), m.Prime := by
    have hlo' : 2 ^ (r - a) ≤ i := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ a)
      rw [pow_split har]
      exact hlo
    have hhi' : i < 2 ^ (r + 2 - a) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ a)
      rw [pow_split (show a ≤ r + 2 by omega)]
      exact hhi
    have hcard : 0 < ((Finset.Ioc (i * 2 ^ a) ((i + 1) * 2 ^ a)).filter Nat.Prime).card := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo', hhi'⟩, hz⟩)
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
    obtain ⟨hm, hmp⟩ := Finset.mem_filter.mp hm
    exact ⟨m, hm, hmp⟩
  have hj' : 2 ^ (r - b) ≤ j ∧ j ≤ 2 ^ (r + 1 - b) := Finset.mem_Icc.mp hj
  have hlo : 2 ^ r ≤ j * 2 ^ b := by
    rw [← pow_split hbr]
    exact Nat.mul_le_mul_right _ hj'.1
  have hhi : j * 2 ^ b ≤ 2 ^ (r + 1) := by
    rw [← pow_split (show b ≤ r + 1 by omega)]
    exact Nat.mul_le_mul_right _ hj'.2
  exact count_of_pack hab hbr hE hlo hhi hr2 hprime

end OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1
