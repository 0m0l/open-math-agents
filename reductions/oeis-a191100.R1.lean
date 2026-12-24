import OMAStatements.S_oeis_a191100

-- Credit: @green87945
-- Only primes on the legs count. Separate small angles at the 30 degree threshold.
namespace OMA.R_oeis_a191100_R1

open OMA.S_oeis_a191100 UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ x y z : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    x^2 + y^2 = z^2 → 2 * min x y ≤ z → B < z →
    (z : ℝ) ≤ (sqp (x * y) : ℝ) ^ (1 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ x y z : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    x^2 + y^2 = z^2 → z < 2 * min x y → B < z →
    (z : ℝ) ≤ (sqp (x * y) : ℝ) ^ (1 + ε)

lemma extra_factor (n k : ℕ) (hk : 0 < k) : sqp (n * k) ≤ k * sqp n := by
  unfold sqp
  rw [mul_comm k]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero radical_ne_zero) hk)
    (radical_mul_dvd.trans (mul_dvd_mul_left _ radical_dvd_self))

-- Euclid's parameters are c and b, with a = c - b odd.
lemma triangle {a b c : ℕ} (h : IsAbcTriple a b c) (ho : Odd a) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧ x^2 + y^2 = z^2 ∧
      c^2 ≤ z ∧ sqp (x * y) ≤ 4 * c * sqp (a * b * c) := by
  obtain ⟨ha, hb, rfl, hab⟩ := h
  let c := a + b
  have hc : 0 < c := by unfold c; omega
  have hcb : Nat.Coprime c b := Nat.coprime_add_self_left.mpr hab
  have hac : Nat.Coprime a c := by unfold c; rw [add_comm, Nat.coprime_add_self_right]; exact hab
  have hxc : Nat.Coprime (c + b) c := by rw [add_comm, Nat.coprime_add_self_left]; exact hcb.symm
  have hodd : Odd (c + b) := by rw [Nat.odd_iff] at *; unfold c; omega
  refine ⟨a * (c + b), 2 * b * c, c^2 + b^2, by positivity, by positivity, ?_, ?_,
    Nat.le_add_right _ _, ?_⟩
  · exact (((Nat.coprime_two_right.mpr (ho.mul hodd)).mul_right
      (hab.mul_left (Nat.coprime_add_self_left.mpr hcb))).mul_right (hac.mul_left hxc))
  · unfold c; ring
  · rw [show a * (c + b) * (2 * b * c) = a * b * c * (2 * (c + b)) by ring]
    exact (extra_factor _ _ (by positivity)).trans (Nat.mul_le_mul_right _ (by unfold c; omega))

-- Absorb the linear cost of the extra factor against the quadratic height.
lemma transfer {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ c r : ℕ, N < c →
      (c : ℝ)^2 ≤ (4 * (c : ℝ) * r) ^ (1 + δ) → (c : ℝ) ≤ (r : ℝ) ^ (1 + ε) := by
  let t := (1 + ε)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let s := (1 - t) / 2
  have hs : 0 < s := by unfold s; linarith
  let d := 1 + s + t
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d < 2 := by unfold d s; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ s⁻¹)
  refine ⟨2 / d - 1, sub_pos.mpr ((one_lt_div hd).mpr hd2), N, ?_⟩
  intro c r hc h
  have hc' : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have h4 : (4 : ℝ) ≤ (c : ℝ) ^ s := by
    have hh := Real.rpow_le_rpow (by positivity) (hN.trans (Nat.cast_lt.mpr hc)).le hs.le
    rwa [Real.rpow_inv_rpow (by norm_num) hs.ne'] at hh
  by_contra! bad
  have hr : (r : ℝ) < (c : ℝ) ^ t := by
    have hh := Real.rpow_lt_rpow (by positivity) bad ht
    unfold t at hh
    rwa [Real.rpow_rpow_inv (by positivity) (by linarith : 1 + ε ≠ 0)] at hh
  rw [add_sub_cancel] at h
  have hlt : 4 * (c : ℝ) * r < (c : ℝ) ^ d := by
    unfold d
    rw [Real.rpow_add hc', Real.rpow_add hc', Real.rpow_one, mul_comm (4 : ℝ)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (mul_le_mul_of_nonneg_left h4 hc'.le)
      hr (by positivity) (by positivity)
  have hh := h.trans_lt (Real.rpow_lt_rpow (by positivity) hlt (by positivity))
  rw [← Real.rpow_mul hc'.le, mul_div_cancel₀ _ hd.ne', Real.rpow_two] at hh
  exact (lt_irrefl _ hh)

-- Conversely, apply ABC to the squares, then discard every prime on the hypotenuse.
lemma converse (h : abcConjecture) : H1 ∧ H2 := by
  have both : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ x y z : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      x^2 + y^2 = z^2 → B < z → (z : ℝ) ≤ (sqp (x * y) : ℝ) ^ (1 + ε) := by
    intro ε he
    obtain ⟨δ, hd, N, ht⟩ := transfer he
    obtain ⟨P, hp⟩ := h δ hd
    refine ⟨max N P, ?_⟩
    intro x y z hx hy hxy eq hz
    have hzz := Nat.le_self_pow (by decide : 2 ≠ 0) z
    have bound := hp (x^2) (y^2) (z^2)
      ⟨by positivity, by positivity, eq, (hxy.pow_left 2).pow_right 2⟩ (by omega)
    rw [← mul_pow, ← mul_pow, Nat.cast_pow] at bound
    have rad : sqp ((x * y * z)^2) = sqp (x * y * z) := radical_pow _ (by decide)
    rw [rad] at bound
    have hr : sqp (x * y * z) ≤ 4 * z * sqp (x * y) :=
      (extra_factor _ z (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    apply ht z _ (by omega)
    exact bound.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by positivity))
  constructor <;> intro ε he <;> obtain ⟨B, hb⟩ := both ε he <;>
    exact ⟨B, fun x y z hx hy hxy eq _ => hb x y z hx hy hxy eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191100.main := by
  intro thin balanced ε he
  obtain ⟨δ, hd, N, ht⟩ := transfer he
  obtain ⟨P, hp⟩ := thin δ hd
  obtain ⟨Q, hq⟩ := balanced δ hd
  refine ⟨max N (max P Q), ?_⟩
  intro a b c h hc
  suffices go : ∀ u v : ℕ, IsAbcTriple u v c → Odd u →
      (c : ℝ) ≤ (sqp (u * v * c) : ℝ) ^ (1 + ε) by
    by_cases ha : Odd a
    · exact go a b h ha
    obtain ⟨ha', hb, hab, cop⟩ := h
    have ob : Odd b := by
      by_contra hn
      rw [Nat.odd_iff] at ha hn
      have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (by omega) (by omega)
      rw [cop.gcd_eq_one] at h2
      omega
    rw [mul_comm a b]
    exact go b a ⟨hb, ha', (add_comm b a).trans hab, cop.symm⟩ ob
  intro u v huv hu
  obtain ⟨x, y, z, hx, hy, hxy, eq, hz, hr⟩ := triangle huv hu
  have hcz := (Nat.le_self_pow (by decide : 2 ≠ 0) c).trans hz
  have bound : (z : ℝ) ≤ (sqp (x * y) : ℝ) ^ (1 + δ) := by
    rcases le_or_gt (2 * min x y) z with hl | hl
    · exact hp x y z hx hy hxy eq hl (by omega)
    · exact hq x y z hx hy hxy eq hl (by omega)
  apply ht c _ (by omega)
  exact (show (c : ℝ)^2 ≤ z by exact_mod_cast hz).trans
    (bound.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by positivity)))

end OMA.R_oeis_a191100_R1
