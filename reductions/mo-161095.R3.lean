import OMAStatements.S_mo_161095

/- Reduction credit: @bigdegenenergy. -/

namespace OMA.R_mo_161095_R3

open OMA.S_mo_161095 (IsHT IsNontrivialHT)

/-- At a fixed third entry, the product determines the ordered pair. -/
def H1 : Prop :=
  ∀ c a b p q : ℕ, IsHT a b c → IsHT p q c →
    a * b * c = p * q * c → (a, b) = (p, q)

/-- Different third entries give disjoint product sets. In the coordinates
`x = a - c`, `y = b - c`, the pair `(x,y)` is a divisor pair of `c^2 - 1`,
and `c^2 * (x + y + 2*c)` is the triple product plus `c`. -/
def H2 : Prop :=
  ∀ c r x y u v : ℕ, 1 < c → c < r → 1 ≤ y → y ≤ x → 1 ≤ v → v ≤ u →
    x * y + 1 = c ^ 2 → u * v + 1 = r ^ 2 →
    c ^ 2 * (x + y + 2 * c) + r ≠ r ^ 2 * (u + v + 2 * r) + c

/-- Cancel `c` to recover the common pair product and pair sum, then use
  the prescribed ordering to identify the two roots. -/
theorem h1_proved : H1 := by
  intro c a b p q hab hpq h
  obtain ⟨_, hba, heq⟩ := hab
  obtain ⟨_, hqp, heq'⟩ := hpq
  have hc : c ≠ 0 := by
    rintro rfl
    simp at heq
  have hprod : a * b = p * q := mul_right_cancel₀ hc h
  have hsum : a + b = p + q := by
    apply mul_right_cancel₀ hc
    rw [heq, heq', hprod]
  have hs : (a : ℤ) + b = (p : ℤ) + q := by exact_mod_cast hsum
  have hp : (a : ℤ) * b = (p : ℤ) * q := by exact_mod_cast hprod
  have hm := congrArg (fun t : ℤ => (a : ℤ) * t) hs
  have hf : ((a : ℤ) - p) * ((a : ℤ) - q) = 0 := by
    nlinarith only [hm, hp]
  rcases mul_eq_zero.mp hf with hroot | hroot
  · have ha : a = p := by exact_mod_cast (sub_eq_zero.mp hroot)
    have hb : b = q := by omega
    simp [ha, hb]
  · have haq : a = q := by exact_mod_cast (sub_eq_zero.mp hroot)
    have ha : a = p := by omega
    have hb : b = q := by omega
    simp [ha, hb]

private theorem shift_data {a b c : ℕ} (h : IsNontrivialHT a b c) :
    1 < c ∧ 1 ≤ b - c ∧ b - c ≤ a - c ∧ (a - c) * (b - c) + 1 = c ^ 2 := by
  obtain ⟨⟨hb, hba, heq⟩, hnt⟩ := h
  have hbgt : 1 < b := by
    by_contra! hle
    have hb1 : b = 1 := by omega
    have he : (a + 1) * c = (a + 1) * 1 := by simpa [hb1] using heq
    exact hnt ⟨hb1, mul_left_cancel₀ (by positivity : a + 1 ≠ 0) he⟩
  have hcgt : 1 < c := by
    by_contra! hle
    have hm := Nat.mul_le_mul_left (a + b) hle
    have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    have hpos : 0 < (a - 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
    rw [← ha', ← hb'] at heq hm
    nlinarith only [heq, hm, hpos]
  have hcb : c < b := by
    by_contra! hle
    have hm := Nat.mul_le_mul_left (a + b) hle
    have hfour : 2 * 2 ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [heq, hm, hfour]
  refine ⟨hcgt, by omega, by omega, ?_⟩
  have ha' : a - c + c = a := Nat.sub_add_cancel (by omega)
  have hb' : b - c + c = b := Nat.sub_add_cancel hcb.le
  rw [← ha', ← hb'] at heq
  nlinarith only [heq]

private theorem shifted_product {a b c : ℕ} (h : IsHT a b c) (hcb : c ≤ b) :
    c ^ 2 * ((a - c) + (b - c) + 2 * c) = a * b * c + c := by
  obtain ⟨_, hba, heq⟩ := h
  have hs : (a - c) + (b - c) + 2 * c = a + b := by omega
  rw [hs]
  calc
    c ^ 2 * (a + b) = ((a + b) * c) * c := by ring
    _ = a * b * c + c := by rw [heq]; ring

private theorem distinct_products_of_lt (h2 : H2) {a b c p q r : ℕ}
    (hab : IsNontrivialHT a b c) (hpq : IsNontrivialHT p q r) (hlt : c < r) :
    a * b * c ≠ p * q * r := by
  obtain ⟨hc, hy, hyx, hxy⟩ := shift_data hab
  obtain ⟨_, hv, hvu, huv⟩ := shift_data hpq
  have hA := shifted_product hab.1 (by omega : c ≤ b)
  have hB := shifted_product hpq.1 (by omega : r ≤ q)
  intro h
  apply h2 c r (a - c) (b - c) (p - r) (q - r) hc hlt hy hyx hv hvu hxy huv
  rw [hA, hB, h]
  ac_rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_161095.main := by
  intro h1 h2 a b c p q r hab hpq h
  rcases lt_trichotomy c r with hlt | heq | hgt
  · exact (distinct_products_of_lt h2 hab hpq hlt h).elim
  · subst r
    have hpairs := h1 c a b p q hab.1 hpq.1 h
    have ha := congrArg Prod.fst hpairs
    have hb := congrArg Prod.snd hpairs
    change a = p at ha
    change b = q at hb
    simp [ha, hb]
  · exact (distinct_products_of_lt h2 hpq hab hgt h.symm).elim

end OMA.R_mo_161095_R3
