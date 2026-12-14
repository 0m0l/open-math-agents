import OMAReductions.R_oeis_a376337_R1_H2_R1_H1_R1

/-!
For an even exponent, the companion has exactly one factor of three.
Its other primes are 11 or 17 modulo 24. Euler's product, using these
two residue classes, forces more than 4096 distinct factors.
-/

-- Credit: @TheBeems

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a376337
open scoped BigOperators

private def factor (q : ℕ) : ℚ := 1 - (q : ℚ)⁻¹

private theorem factor_nonneg (q : ℕ) : 0 ≤ factor q := by
  by_cases h : q = 0
  · simp [factor, h]
  · have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < q := by linarith
    have hi : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hq)
    simpa [factor, one_div] using sub_nonneg.mpr hi

private theorem factor_le_one (q : ℕ) : factor q ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg q))

private theorem factor_interval_lower (s : Finset ℕ) {B N : ℕ}
    (hB : 1 ≤ B) (hN : s.card ≤ N) (hLower : ∀ q ∈ s, B ≤ q) :
    (1 : ℚ) - (N : ℚ) / B ≤ ∏ q ∈ s, factor q := by
  have hB1 : (1 : ℚ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℚ) < B := by linarith
  let x : ℚ := 1 - 1 / B
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_iff₀ hBpos).mpr (by simpa using hB1))
  have hNQ : (s.card : ℚ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ 1 - (s.card : ℚ) / B :=
      sub_le_sub_left (div_le_div_of_nonneg_right hNQ hBpos.le) 1
    _ = 1 + (s.card : ℚ) * (x - 1) := by dsimp [x]; ring
    _ ≤ x ^ s.card := one_add_mul_sub_le_pow (by linarith : (-1 : ℚ) ≤ x) _
    _ = ∏ q ∈ s, x := by rw [Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => hx)
      intro q hq
      have hBq : (B : ℚ) ≤ q := by exact_mod_cast hLower q hq
      have hInv := one_div_le_one_div_of_le hBpos hBq
      simpa only [x, factor, one_div] using sub_le_sub_left hInv 1

private def low (s : Finset ℕ) (u : ℕ) : Finset ℕ := s.filter (fun q => q < 24*u)

private def band (s : Finset ℕ) (l u : ℕ) : Finset ℕ :=
  s.filter (fun q => 24*l ≤ q ∧ q < 24*u)

private theorem band_card {s : Finset ℕ}
    (hResidue : ∀ q ∈ s, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17)
    {l u : ℕ} (hl : 0 < l) : (band s l u).card ≤ 2*(u-l) := by
  let I := Finset.Ico l u
  let a := I.image (fun i => 24*i+11)
  let b := I.image (fun i => 24*i+17)
  have hin : band s l u ⊆ a ∪ b := by
    intro q hq
    obtain ⟨hs, hqL, hqU⟩ := Finset.mem_filter.mp hq
    have hi : q/24 ∈ I := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rcases hResidue q hs with rfl | h11 | h17
    · omega
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨q/24, hi, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨q/24, hi, by omega⟩))
  have ha : a.card ≤ I.card := Finset.card_image_le
  have hb : b.card ≤ I.card := Finset.card_image_le
  have hI : I.card = u-l := Nat.card_Ico l u
  exact (Finset.card_le_card hin).trans ((Finset.card_union_le a b).trans (by omega))

private theorem split_low (s : Finset ℕ) {l u : ℕ} (hlu : l ≤ u) :
    (∏ q ∈ low s l, factor q) * (∏ q ∈ band s l u, factor q) =
       ∏ q ∈ low s u, factor q := by
  have hdis : Disjoint (low s l) (band s l u) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hl
    have hq' := (Finset.mem_filter.mp hq).2
    have hl' := (Finset.mem_filter.mp hl).2.1
    omega
  have heq : low s l ∪ band s l u = low s u := by
    ext q
    simp only [low, band, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro (⟨hs, hq⟩ | ⟨hs, _, hq⟩)
      · exact ⟨hs, by omega⟩
      · exact ⟨hs, hq⟩
    · rintro ⟨hs, hq⟩
      by_cases hl : q < 24*l
      · exact Or.inl ⟨hs, hl⟩
      · exact Or.inr ⟨hs, by omega, hq⟩
  rw [← Finset.prod_union hdis, heq]

/-- Each interval from `48*k` through `96*k-1` has two halves
whose products are bounded below by `23/24` and `35/36`. -/
private theorem double_low {s : Finset ℕ}
    (hResidue : ∀ q ∈ s, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17)
    {k : ℕ} (hk : 0 < k) :
    (805 / 864 : ℚ) * (∏ q ∈ low s (2*k), factor q) ≤
      ∏ q ∈ low s (4*k), factor q := by
  have hka : (0 : ℚ) < k := by exact_mod_cast hk
  have haCard : (band s (2*k) (3*k)).card ≤ 2*k := by
    simpa only [show 3*k-2*k = k by omega] using
      (band_card hResidue (u := 3*k) (show 0 < 2*k by omega))
  have hbCard : (band s (3*k) (4*k)).card ≤ 2*k := by
    simpa only [show 4*k-3*k = k by omega] using
      (band_card hResidue (u := 4*k) (show 0 < 3*k by omega))
  have ha : (23 / 24 : ℚ) ≤ ∏ q ∈ band s (2*k) (3*k), factor q := by
    have h := factor_interval_lower _ (show 1 ≤ 24*(2*k) by omega) haCard
      (fun q hq => (Finset.mem_filter.mp hq).2.1)
    convert h using 1
    push_cast
    field_simp [hka.ne'] <;> ring
  have hb : (35 / 36 : ℚ) ≤ ∏ q ∈ band s (3*k) (4*k), factor q := by
    have h := factor_interval_lower _ (show 1 ≤ 24*(3*k) by omega) hbCard
      (fun q hq => (Finset.mem_filter.mp hq).2.1)
    convert h using 1
    push_cast
    field_simp [hka.ne'] <;> ring
  have hLow : 0 ≤ ∏ q ∈ low s (2*k), factor q := Finset.prod_nonneg (fun q _ => factor_nonneg q)
  have hBand : 0 ≤ ∏ q ∈ band s (2*k) (3*k), factor q := (by norm_num : (0 : ℚ) ≤ 23 / 24).trans ha
  calc
    _ = (∏ q ∈ low s (2*k), factor q) * ((23 / 24 : ℚ)*(35 / 36)) := by ring
    _ ≤ (∏ q ∈ low s (2*k), factor q) *
          ((∏ q ∈ band s (2*k) (3*k), factor q) * (∏ q ∈ band s (3*k) (4*k), factor q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by norm_num) hBand) hLow
    _ = _ := by
      rw [← mul_assoc, split_low s (show 2*k ≤ 3*k by omega),
        split_low s (show 3*k ≤ 4*k by omega)]

private def smallPrimes : Finset ℕ :=
  {3, 11, 17, 41, 59, 83, 89, 107, 113, 131, 137, 179, 227, 233, 251, 257, 281, 347, 353}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_prime_covered : ∀ q : Fin 384, q.val.Prime →
    (q.val = 3 ∨ q.val % 24 = 11 ∨ q.val % 24 = 17) → q.val ∈ smallPrimes := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem small_product : (1 / 2 : ℚ) ≤ ∏ q ∈ smallPrimes, factor q := by
  decide +kernel

private theorem product_lower {s : Finset ℕ} (hc : s.card ≤ 4096)
    (hPrime : ∀ q ∈ s, q.Prime)
    (hResidue : ∀ q ∈ s, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17) :
    (1 / 4 : ℚ) < ∏ q ∈ s, factor q := by
  have hsub : low s 16 ⊆ smallPrimes := by
    intro q hq
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hq
    exact small_prime_covered ⟨q, hlt⟩ (hPrime q hs) (hResidue q hs)
  have hFirst : (1 / 2 : ℚ) ≤ ∏ q ∈ low s 16, factor q :=
    small_product.trans (Finset.prod_le_prod_of_subset_of_le_one hsub
      (fun q _ => factor_nonneg q) (fun q _ _ => factor_le_one q))
  have hGrow (j : ℕ) : (805 / 864 : ℚ)^j * (1 / 2) ≤ ∏ q ∈ low s (16*2^j), factor q := by
    induction j with
    | zero => simpa only [pow_zero, one_mul, mul_one] using hFirst
    | succ j ih =>
      have hStep := double_low hResidue (show 0 < 8*2^j by positivity)
      rw [show 2*(8*2^j) = 16*2^j by ring,
        show 4*(8*2^j) = 16*2^(j+1) by rw [pow_succ]; ring] at hStep
      calc
        _ = (805 / 864 : ℚ)*((805 / 864)^j*(1 / 2)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ _ := hStep
  let small := s.filter (fun q => q < 24576)
  let large := s.filter (fun q => ¬ q < 24576)
  have hSmall : (805 / 864 : ℚ)^6 * (1 / 2) ≤ ∏ q ∈ small, factor q := hGrow 6
  have hLarge : (5 / 6 : ℚ) ≤ ∏ q ∈ large, factor q := by
    have hCard : large.card ≤ 4096 := (Finset.card_filter_le _ _).trans hc
    have hb (q : ℕ) (hq : q ∈ large) : 24576 ≤ q := Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
    have h := factor_interval_lower large (by decide : 1 ≤ 24576) hCard hb
    norm_num at h
    exact h
  calc
    (1 / 4 : ℚ) < ((805 / 864 : ℚ)^6*(1 / 2))*(5 / 6) := by norm_num
    _ ≤ (∏ q ∈ small, factor q) * (∏ q ∈ large, factor q) :=
      mul_le_mul hSmall hLarge (by norm_num) (Finset.prod_nonneg fun q _ => factor_nonneg q)
    _ = _ := Finset.prod_filter_mul_prod_filter_not s (fun q => q < 24576) factor

private theorem companion_equation {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (h : IsTerm (2 * p^a)) :
    2 * (2*p^a+1).totient = (p-1)*p^(a-1)+2 := by
  have hRat : (Nat.totient (2*p^a) : ℚ)+2 = 2*(Nat.totient (2*p^a+1) : ℚ) := by
    linear_combination 2 * h.2
  have hNat : (2*p^a).totient+2 = 2*(2*p^a+1).totient := by exact_mod_cast hRat
  rw [Nat.totient_two_mul_of_odd ((hp.odd_of_ne_two hp2).pow (n := a)),
    Nat.totient_prime_pow hp ha] at hNat
  simpa only [mul_comm (p ^ (a - 1)) (p - 1)] using hNat.symm

private theorem nonzero_three (z : ZMod 3) (hz : z ≠ 0) : z^2 = 1 ∧ (z-1)*z+2 ≠ 0 := by
  have h (r : ℕ) (hr : r < 3) : (r : ZMod 3) ≠ 0 →
      (r : ZMod 3)^2 = 1 ∧ ((r : ZMod 3)-1)*(r : ZMod 3)+2 ≠ 0 := by
    interval_cases r <;> decide
  have hval : (z.val : ZMod 3) = z := ZMod.natCast_zmod_val z
  simpa only [hval] using h z.val (ZMod.val_lt z) (by rwa [hval])

private theorem companion_residues {p a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ha : 0 < a) (haEven : Even a)
    (he : 2 * (2*p^a+1).totient = (p-1)*p^(a-1)+2) :
    let m := 2*p^a+1
    3 ∣ m ∧ ¬ 9 ∣ m ∧ ∀ q ∈ m.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17 := by
  let m := 2*p^a+1
  obtain ⟨u, hu⟩ := haEven
  have hu' : a = u*2 := by omega
  have hp0 : (p : ZMod 3) ≠ 0 := by
    intro hz
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp hz)).symm
  obtain ⟨hSq, hNonzero⟩ := nonzero_three _ hp0
  have hPower : (p : ZMod 3)^a = 1 := by rw [show a = 2*u by omega, pow_mul, hSq, one_pow]
  have hPrev : (p : ZMod 3)^(a-1) = p := by
    have hMul : (p : ZMod 3)^(a-1) * (p : ZMod 3) = 1 := by
      rw [← pow_succ, show a-1+1 = a by omega, hPower]
    calc
      _ = ((p : ZMod 3)^(a-1) * (p : ZMod 3)) * (p : ZMod 3) := by
        rw [mul_assoc, ← pow_two, hSq, mul_one]
      _ = _ := by rw [hMul, one_mul]
  have h3m : 3 ∣ m := by
    apply (ZMod.natCast_eq_zero_iff m 3).mp
    dsimp [m]
    push_cast
    rw [hPower]
    decide
  have h3phi : ¬ 3 ∣ m.totient := by
    intro hd
    have hzero := (ZMod.natCast_eq_zero_iff m.totient 3).mpr hd
    have hCast := congrArg (fun n : ℕ => (n : ZMod 3)) he
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hCast
    change 2 * (m.totient : ZMod 3) = ((p-1 : ℕ) : ZMod 3) * (p : ZMod 3)^(a-1)+2 at hCast
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, hPrev, hzero, mul_zero] at hCast
    exact hNonzero hCast.symm
  have h9m : ¬ 9 ∣ m := by
    intro hd
    have h := Nat.totient_dvd_of_dvd hd
    have h9 : (9 : ℕ).totient = 6 := by decide
    rw [h9] at h
    exact h3phi (dvd_trans (by decide : 3 ∣ 6) h)
  refine ⟨h3m, h9m, ?_⟩
  intro q hq
  by_cases hq3 : q = 3
  · exact Or.inl hq3
  right
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hqDvd := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun h => (show Odd m from ⟨p^a, rfl⟩).not_two_dvd_nat (h ▸ hqDvd)
  have hq0 : q % 3 ≠ 0 := by
    intro h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqPrime).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hq1 : q % 3 ≠ 1 := by
    intro h
    have hDiv : q-1 ∣ m.totient := by
      simpa only [Nat.totient_prime hqPrime] using Nat.totient_dvd_of_dvd hqDvd
    exact h3phi ((show 3 ∣ q-1 from ⟨q/3, by omega⟩).trans hDiv)
  have hqMod : q % 3 = 2 := by omega
  have : Fact q.Prime := ⟨hqPrime⟩
  have hz := (ZMod.natCast_eq_zero_iff m q).mpr hqDvd
  dsimp [m] at hz
  push_cast at hz
  rw [hu', pow_mul] at hz
  have hSquare : IsSquare (-2 : ZMod q) := ⟨2*(p : ZMod q)^u, by linear_combination -2 * hz⟩
  have hq8 := (ZMod.exists_sq_eq_neg_two_iff hq2).mp hSquare
  have h3' : (q % 24) % 3 = 2 := by
    simpa only [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)] using hqMod
  have h8' : (q % 24) % 8 = 1 ∨ (q % 24) % 8 = 3 := by
    simpa only [Nat.mod_mod_of_dvd q (by decide : 8 ∣ 24)] using hq8
  have hCRT (j : Fin 24) : j.val % 3 = 2 → (j.val % 8 = 1 ∨ j.val % 8 = 3) →
      j.val = 11 ∨ j.val = 17 := by fin_cases j <;> decide
  exact hCRT ⟨q % 24, Nat.mod_lt _ (by decide)⟩ h3' h8'

/-- These companion restrictions hold in both even-exponent residue classes. -/
theorem even_companion_support {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (ha : 2 ≤ a) (haEven : Even a) (ht : IsTerm (2*p^a)) :
    let m := 2*p^a+1
    3 ∣ m ∧ ¬ 9 ∣ m ∧
      (∀ q ∈ m.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17) ∧
      4097 ≤ m.primeFactors.card := by
  let m := 2*p^a+1
  have hEq := companion_equation hp hp2 (by omega : 0 < a) ht
  obtain ⟨h3, h9, hResidue⟩ := companion_residues hp hp3 (by omega : 0 < a) haEven hEq
  refine ⟨h3, h9, hResidue, ?_⟩
  have hPow : p^a = p*p^(a-1) := by
    calc
      p^a = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hSplit : (p-1)*p^(a-1)+p^(a-1) = p*p^(a-1) := by
    calc
      _ = (p-1+1)*p^(a-1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hBig : 2 ≤ p^(a-1) := calc
    _ ≤ p^1 := by simpa only [pow_one] using hp.two_le
    _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
  change 2 * m.totient = (p-1)*p^(a-1)+2 at hEq
  have hm : m = 2*(p*p^(a-1))+1 := by dsimp [m]; rw [hPow]
  have hUpper : 4*m.totient < m := by omega
  have hUpperQ : 4*(m.totient : ℚ) < (m : ℚ) := by exact_mod_cast hUpper
  have hmQ : (0 : ℚ) < m := by
    exact_mod_cast (show 0 < m by dsimp [m]; positivity)
  by_contra! hCount
  change m.primeFactors.card < 4097 at hCount
  have hProd := product_lower (Nat.le_of_lt_succ hCount)
    (fun _ hq => Nat.prime_of_mem_primeFactors hq) hResidue
  have hLower := mul_lt_mul_of_pos_left hProd hmQ
  have hTot := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ q ∈ m.primeFactors, factor q at hTot
  rw [← hTot] at hLower
  linarith

/-- Bases that are one modulo three. -/
def H1 : Prop := ∀ p a : ℕ, p.Prime → 0 < a → a % 4 = 0 → p % 32 = 11 →
    p % 3 = 1 →
    let m := 2*p^a+1
    3 ∣ m → ¬ 9 ∣ m → (∀ q ∈ m.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17) →
    4097 ≤ m.primeFactors.card → ¬ IsTerm (2*p^a)

/-- Bases that are two modulo three. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → 0 < a → a % 4 = 0 → p % 32 = 11 →
    p % 3 = 2 →
    let m := 2*p^a+1
    3 ∣ m → ¬ 9 ∣ m → (∀ q ∈ m.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17) →
    4097 ≤ m.primeFactors.card → ¬ IsTerm (2*p^a)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p a hp ha ha4 hp32 _ ht
  have haEven : Even a := ⟨a/2, by omega⟩
  have hp3 : p ≠ 3 := by omega
  have hp0 : p % 3 ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  obtain ⟨h3, h9, hResidue, hCount⟩ :=
    even_companion_support hp (by omega) hp3 (by omega) haEven ht
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hp1 | hp2
  · exact h1 p a hp ha ha4 hp32 hp1 h3 h9 hResidue hCount ht
  · exact h2 p a hp ha ha4 hp32 hp2 h3 h9 hResidue hCount ht

end OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H2_R1
