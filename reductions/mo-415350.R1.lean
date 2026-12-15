import OMAStatements.S_mo_415350

/- Reduction credit: @bigdegenenergy.
The catalogue asks for existence, so two exclusions would give the wrong polarity.
Instead we retain the divisibility information from the excluded case and use it
on the linear part a of a prospective witness y = a*b. -/
namespace OMA.R_mo_415350_R1

/-- A cube supported on the linear factor away from 3 must lie entirely there.
The size bound rules out such a cube as the whole witness. -/
def H1 : Prop :=
  ∀ x a : ℕ, 2 ≤ x → a ∣ x + 1 → ¬ 3 ∣ a → a ^ 3 ∣ x ^ 3 + 1 →
    a ^ 3 ∣ x + 1 ∧ a ^ 3 ≤ x ^ 2

/-- Open complementary search. Reserve a power 3^t dividing the linear
factor, since 3 may also divide the quadratic factor. The remaining
cube b³ must involve 3 or a divisor not supplied by x+1. -/
def H2 : Prop :=
  ∃ x a b t : ℕ, 2 ≤ x ∧ a ∣ x + 1 ∧ ¬ 3 ∣ a ∧ a ^ 3 ∣ x ^ 3 + 1 ∧
    3 ^ t ∣ x + 1 ∧ (¬ b ∣ x + 1 ∨ 3 ∣ b) ∧
    b ^ 3 ∣ 3 ^ t * (x ^ 2 - x + 1) ∧ x ^ 2 < (a * b) ^ 3

lemma factor (x : ℕ) (hx : 2 ≤ x) :
    x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) := by
  have h : x ≤ x ^ 2 := by nlinarith
  calc
    _ = (x + 1) * (x ^ 2 - x + 1) + (x + 1) * x - (x + 1) * x := by
      rw [← mul_add]
      have e : x ^ 2 - x + 1 + x = x ^ 2 + 1 := by omega
      rw [e, Nat.eq_sub_of_add_eq (by ring : x ^ 3 + 1 + (x + 1) * x = (x + 1) * (x ^ 2 + 1))]
    _ = _ := Nat.add_sub_cancel _ _

lemma linear_case : H1 := by
  intro x a hx ha h3 hd
  let q := x ^ 2 - x + 1
  have eq : q = 3 + (x + 1) * (x - 2) := by
    dsimp [q]
    have h : x ≤ x ^ 2 := by nlinarith
    rw [Nat.mul_sub_left_distrib]
    have he : (x + 1) * 2 ≤ (x + 1) * x := Nat.mul_le_mul_left _ hx
    nlinarith [Nat.sub_add_cancel h, Nat.sub_add_cancel he]
  have hc : Nat.Coprime a 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hq : Nat.Coprime a q := by
    rw [eq]
    obtain ⟨d, hd'⟩ := ha
    rw [hd', mul_assoc, mul_comm a]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr hc
  rw [factor x hx] at hd
  have hl : a ^ 3 ∣ x + 1 := (hq.pow_left 3).dvd_of_dvd_mul_right hd
  exact ⟨hl, (Nat.le_of_dvd (by omega) hl).trans (by nlinarith)⟩

lemma exclude_linear (x y k : ℕ) (hk : 0 < k) (hlt : k < x)
    (hy : y ∣ x + 1) (h3 : ¬ 3 ∣ y) :
    x ^ 3 + 1 ≠ (x - k) * y ^ 3 := by
  intro he
  have hd : y ^ 3 ∣ x ^ 3 + 1 := ⟨x - k, he.trans (mul_comm _ _)⟩
  have bound := (linear_case x y (by omega) hy h3 hd).2
  have h := Nat.mul_le_mul (Nat.sub_le x k) bound
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_415350.main := by
  intro linear search
  obtain ⟨x, a, b, t, hx, ha, h3, hd, hc, _, hb, hsize⟩ := search
  have hl := (linear x a hx ha h3 hd).1
  have hac : Nat.Coprime a 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hprod := ((hac.pow_right t).pow_left 3).mul_dvd_of_dvd_of_dvd hl hc
  obtain ⟨u, hu⟩ := hprod
  obtain ⟨v, hv⟩ := hb
  have hcube : (a * b) ^ 3 ∣ x ^ 3 + 1 := by
    refine ⟨u * v, ?_⟩
    rw [factor x hx, mul_pow, hu]
    calc
      _ = a ^ 3 * u * (3 ^ t * (x ^ 2 - x + 1)) := by ring
      _ = _ := by rw [hv]; ring
  obtain ⟨m, hm⟩ := hcube
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
  have hmx : m < x := by
    by_contra! h
    have ht := Nat.mul_le_mul (show x ^ 2 + 1 ≤ (a * b) ^ 3 from hsize) h
    nlinarith
  have hy : 0 < a * b := Nat.pos_of_ne_zero (by intro h; simp [h] at hsize)
  refine ⟨x, a * b, x - m, by omega, hy, by omega, by omega, ?_⟩
  rw [Nat.sub_sub_self hmx.le, mul_comm m, ← hm]

end OMA.R_mo_415350_R1
