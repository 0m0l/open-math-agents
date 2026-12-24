import OMAStatements.S_mo_516513

-- Reduction mo-516513.R3 of the half-representation conjecture.
-- Credit: @sunidhiashtekar
-- Extends the divisor-interval approach of @dotneet to arbitrary prime powers
-- on a deficient cofactor. The perfect-divisor case was isolated by @Mapika.

namespace OddAbundantHalf

open Finset Nat ArithmeticFunction

private def Represents (m t : ℕ) : Prop := ∃ s ⊆ m.divisors, ∑ d ∈ s, d = t

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e + p ^ (e + 1)

private theorem geom_mul_add {p : ℕ} (hp : 0 < p) (e : ℕ) :
    (p - 1) * geom p e + 1 = p ^ (e + 1) := by
  have hs : p - 1 + 1 = p := by omega
  induction e with
  | zero => simpa [geom] using hs
  | succ e ih =>
    calc
      (p - 1) * geom p (e + 1) + 1 = ((p - 1) * geom p e + 1) + (p - 1) * p ^ (e + 1) := by
        simp only [geom]
        ring
      _ = (p - 1 + 1) * p ^ (e + 1) := by rw [ih]; ring
      _ = p ^ (e + 1 + 1) := by rw [hs, pow_succ']; ring

private theorem interval_sum {a b c d q t : ℕ} (hq : 0 < q) (hcd : c ≤ d)
    (gap : a + q ≤ b + 1) (low : a + q * c ≤ t) (high : t ≤ b + q * d) :
    ∃ x y : ℕ, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x + q * y = t := by
  let y := min d ((t - a) / q)
  have yl : c ≤ y := by
    apply le_min hcd
    exact (Nat.le_div_iff_mul_le hq).2 (by rw [mul_comm]; omega)
  have yr : q * y ≤ t - a := by
    apply (Nat.mul_le_mul_left q (min_le_right ..)).trans
    exact Nat.mul_div_le _ _
  have ya : a ≤ t - q * y := by omega
  have yb : t - q * y ≤ b := by
    by_cases hy : y = d
    · rw [hy]
      omega
    · have hf : y = (t - a) / q := by
        unfold y at hy ⊢
        omega
      have hm : t - a < (y + 1) * q := (Nat.div_lt_iff_lt_mul hq).1 (by omega)
      rw [add_mul, one_mul, mul_comm y q] at hm
      omega
  exact ⟨t - q * y, y, ya, yb, yl, min_le_left .., by omega⟩

private theorem lift {p m e x y : ℕ} (hp : p.Prime) (hm : 0 < m) (hc : ¬ p ∣ m)
    (hx : Represents (p ^ e * m) x) (hy : Represents m y) :
    Represents (p ^ (e + 1) * m) (x + p ^ (e + 1) * y) := by
  obtain ⟨s, hs, sx⟩ := hx
  obtain ⟨u, hu, uy⟩ := hy
  let f (t : ℕ) := p ^ (e + 1) * t
  have fi : Function.Injective f := fun _ _ eq => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) eq
  have disj : Disjoint s (u.image f) := by
    apply Finset.disjoint_left.mpr
    intro d hd hdu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hdu
    apply hc
    have old : f t ∣ p ^ e * m := Nat.dvd_of_mem_divisors (hs hd)
    have key : p ^ e * p ∣ p ^ e * m := by
      rw [← pow_succ]
      exact (dvd_mul_right _ _ : p ^ (e + 1) ∣ p ^ (e + 1) * t).trans old
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) key
  refine ⟨s ∪ u.image f, ?_, ?_⟩
  · intro d hd
    have pos : p ^ (e + 1) * m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (pow_pos hp.pos _) hm)
    apply Nat.mem_divisors.mpr
    refine ⟨?_, pos⟩
    rcases mem_union.mp hd with hd | hd
    · have d₀ := Nat.dvd_of_mem_divisors (hs hd)
      refine d₀.trans ?_
      rw [pow_succ', mul_assoc]
      exact dvd_mul_left _ _
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hu ht))
  · rw [sum_union disj, sx, sum_image fi.injOn]
    change x + ∑ t ∈ u, p ^ (e + 1) * t = _
    rw [← mul_sum, uy]

/-- A divisor-sum interval persists through all powers of a new prime if
the original interval is wide enough for the first overlap. -/
private theorem band_prime_power {m p a b : ℕ} (hm : 0 < m) (hp : p.Prime) (hc : ¬ p ∣ m)
    (hab : a ≤ b) (overlap : a + (p - 1) ≤ b)
    (seed : ∀ t : ℕ, a ≤ t → t ≤ b → Represents m t) (e t : ℕ)
    (lo : a * geom p e ≤ t) (hi : t ≤ b * geom p e) : Represents (p ^ e * m) t := by
  induction e generalizing t with
  | zero => simpa [geom] using seed t (by simpa [geom] using lo) (by simpa [geom] using hi)
  | succ e ih =>
    have g := geom_mul_add hp.pos e
    have prod := Nat.mul_le_mul_right (geom p e) overlap
    rw [add_mul] at prod
    have gap : a * geom p e + p ^ (e + 1) ≤ b * geom p e + 1 := by omega
    have l : a * geom p e + p ^ (e + 1) * a ≤ t := by
      simpa only [geom, mul_add, mul_comm a (p ^ (e + 1))] using lo
    have u : t ≤ b * geom p e + p ^ (e + 1) * b := by
      simpa only [geom, mul_add, mul_comm b (p ^ (e + 1))] using hi
    obtain ⟨x, y, hx, hx', hy, hy', rfl⟩ := interval_sum (pow_pos hp.pos _) hab gap l u
    exact lift hp hm hc (ih x hx hx') (seed y hy hy')

private theorem geom_eq_sum (p e : ℕ) : geom p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, sum_range_succ, ih]

private theorem geom_lower (p e : ℕ) : p ^ e ≤ geom p e := by
  cases e <;> simp [geom]

private theorem geom_upper {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 2 * geom p e ≤ 3 * p ^ e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    have large : 3 * p ^ e ≤ p ^ (e + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp
    simp only [geom, mul_add]
    omega

/-- A deficient cofactor with a sufficiently wide central interval gives a
half-sum after any new prime power of base at least seven crosses abundance. -/
private theorem half_of_deficient_band {m p a e : ℕ} (hm : 0 < m) (hp : p.Prime) (pbig : 13 ≤ p)
    (hc : ¬ p ∣ m) (odd : Odd (p ^ e * m)) (small : 6 * a ≤ m)
    (deficit : sigma 1 m + 4 ≤ 2 * m) (abundant : OMA.S_mo_516513.IsAbundant (p ^ e * m))
    (seed : ∀ t, a ≤ t → t ≤ sigma 1 m - m - a → Represents m t) :
    Represents (p ^ e * m) ((p ^ e * m + 1) / 2) := by
  let S := sigma 1 m
  let G := geom p e
  let P := p ^ e
  have pp : 0 < P := pow_pos hp.pos _
  have linear : (p - 1) * G + 1 = p * P := by
    dsimp [G, P]
    rw [← pow_succ']
    exact geom_mul_add hp.pos e
  have large : 2 * (P * m) < G * S := by
    have h := abundant
    unfold OMA.S_mo_516513.IsAbundant at h
    have hsigma : sigma 1 (p ^ e * m) = G * S := by
      rw [isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hc).pow_left _),
        sigma_one_apply_prime_pow hp, ← geom_eq_sum]
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
    change 2 * (p ^ e * m) < _
    omega
  have predpos : 0 < p - 1 := by omega
  have scaled : ((p - 1) * (2 * m)) * P < (S * p) * P := calc
    _ = (p - 1) * (2 * (P * m)) := by ring
    _ < (p - 1) * (G * S) := Nat.mul_lt_mul_of_pos_left large predpos
    _ = S * ((p - 1) * G) := by ring
    _ ≤ S * (p * P) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have ratio : (p - 1) * (2 * m) < S * p := lt_of_mul_lt_mul_right scaled (Nat.zero_le _)
  have pe : p - 1 + 1 = p := by omega
  have p_le_m : 2 * p ≤ m := by
    have hd : (S + 4) * p ≤ (2 * m) * p := Nat.mul_le_mul_right p deficit
    have he : ((p - 1) * (2 * m)) + 2 * m = (2 * m) * p := by
      calc
        _ = (2 * m) * (p - 1 + 1) := by ring
        _ = _ := by rw [pe]
    rw [add_mul] at hd
    omega
  have Sbig : 11 * m ≤ 6 * S := by
    have htwo : 11 * p ≤ 12 * (p - 1) := by omega
    have h₁ : (11 * m) * p ≤ 6 * ((p - 1) * (2 * m)) := by
      calc
        _ = m * (11 * p) := by ring
        _ ≤ m * (12 * (p - 1)) := Nat.mul_le_mul_left _ htwo
        _ = _ := by ring
    have h₂ : 6 * ((p - 1) * (2 * m)) < (6 * S) * p := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ratio (by decide)
    exact le_of_lt (lt_of_mul_lt_mul_right (h₁.trans_lt h₂) (Nat.zero_le _))
  have ab : a ≤ S - m - a := by omega
  have overlap : a + (p - 1) ≤ S - m - a := by omega
  apply band_prime_power hm hp hc ab overlap seed e
  · have h := Nat.mul_le_mul_left a (geom_upper (by omega : 3 ≤ p) e)
    have h' := Nat.mul_le_mul_right P (show 3 * a ≤ m by omega)
    change a * G ≤ (P * m + 1) / 2
    have low : 2 * (a * G) ≤ P * m := by
      calc
        _ = a * (2 * G) := by ring
        _ ≤ a * (3 * P) := h
        _ = (3 * a) * P := by ring
        _ ≤ m * P := h'
        _ = P * m := by ring
    omega
  · have he : m ≤ 2 * (S - m - a) := by omega
    have upper : P * m ≤ 2 * ((S - m - a) * G) := calc
      _ ≤ P * (2 * (S - m - a)) := Nat.mul_le_mul_left _ he
      _ = (2 * (S - m - a)) * P := by ring
      _ ≤ (2 * (S - m - a)) * G := Nat.mul_le_mul_left _ (geom_lower p e)
      _ = _ := by ring
    obtain ⟨k, hk⟩ := odd
    change P * m = 2 * k + 1 at hk
    change (P * m + 1) / 2 ≤ (S - m - a) * G
    omega

end OddAbundantHalf

namespace OMA.R_mo_516513_R3

open OddAbundantHalf ArithmeticFunction Finset OMA.S_mo_516513

/-- The case with a perfect proper divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∃ d ∈ n.properDivisors, sigma 1 d = 2 * d) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- The remaining case where no deficient cofactor has a wide enough divisor-sum interval. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∀ d ∈ n.properDivisors, sigma 1 d ≠ 2 * d) →
    (∀ m p a e : ℕ, n = p ^ e * m → 0 < m → p.Prime → 13 ≤ p → (¬ p ∣ m) →
      6 * a ≤ m → sigma 1 m + 4 ≤ 2 * m →
      ∃ t : ℕ, a ≤ t ∧ t ≤ sigma 1 m - m - a ∧
        ¬ (∃ s ⊆ m.divisors, ∑ d ∈ s, d = t)) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_516513.main := by
  intro perfect residual n hn hab hprim
  by_cases h : ∃ d ∈ n.properDivisors, sigma 1 d = 2 * d
  · exact perfect n hn hab hprim h
  · by_cases liftable : ∃ m p a e : ℕ, n = p ^ e * m ∧ 0 < m ∧ p.Prime ∧ 13 ≤ p ∧
        (¬ p ∣ m) ∧ 6 * a ≤ m ∧ sigma 1 m + 4 ≤ 2 * m ∧
        (∀ t, a ≤ t → t ≤ sigma 1 m - m - a → Represents m t)
    · obtain ⟨m, p, a, e, rfl, hm, hp, pbig, hc, hsmall, hdef, seed⟩ := liftable
      exact half_of_deficient_band hm hp pbig hc hn hsmall hdef hab seed
    · apply residual n hn hab hprim (fun d hd he => h ⟨d, hd, he⟩)
      intro m p a e he hm hp pbig hc hs hd
      by_contra! hseed
      apply liftable
      refine ⟨m, p, a, e, he, hm, hp, pbig, hc, hs, hd, ?_⟩
      intro t low high
      exact hseed t low high

end OMA.R_mo_516513_R3
