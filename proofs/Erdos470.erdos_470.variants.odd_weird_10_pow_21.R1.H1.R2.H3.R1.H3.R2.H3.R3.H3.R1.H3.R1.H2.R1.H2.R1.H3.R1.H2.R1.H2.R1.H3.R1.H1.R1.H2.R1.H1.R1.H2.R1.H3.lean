import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of hypothesis `H3` of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1`:
no primitive odd weird number below `10 ^ 21` has prime support
`3 ^ 1 * 5 ^ e5 * 7 ^ e7 * 53 ^ e53` (`e5 ≥ 2, e7 ≥ 2, e53 ≥ 1`)
together with four odd primes `55 ≤ q1 < q2 < q3 < q4`.
-/

namespace OMA_E470_53

private def NB : ℕ := 10 ^ 21
private def M0 : ℕ := 194775

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp [sigmaPE]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 < p) :
    ∀ e : ℕ, sigmaPE p e * (p - 1) < p ^ (e + 1)
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_sub_lt hp e
    simp only [sigmaPE]
    have hmul : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have h1 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) * 1 = p ^ (e + 1) * ((p - 1) + 1) := (mul_add _ _ _).symm
      rw [mul_one, show p - 1 + 1 = p by omega, ← pow_succ] at h1
      exact h1
    have hadd : (sigmaPE p e + p ^ (e + 1)) * (p - 1) = sigmaPE p e * (p - 1) + p ^ (e + 1) * (p - 1) := add_mul _ _ _
    rw [hadd]
    rw [Nat.add_comm]; exact lt_of_lt_of_le (Nat.add_lt_add_left ih _) (by simpa [Nat.add_assoc] using hmul.le)

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 := sigmaPE_mul_sub_lt (by omega : 1 < p) e
  have h4 : (p - 1) * (sigmaPE p e * (b - 1)) < (p - 1) * (p ^ e * b) := by
    calc (p - 1) * (sigmaPE p e * (b - 1))
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < p ^ (e + 1) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (b - 1)) := by rw [pow_succ]; ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ (by
          zify [show 1 ≤ p by omega, show 1 ≤ b by omega]; nlinarith)
      _ = (p - 1) * (p ^ e * b) := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

private lemma sigmaPE_sub_pow {p : ℕ} :
    ∀ e : ℕ, 1 ≤ e → sigmaPE p e - p ^ e = sigmaPE p (e - 1)
  | 0, h => by omega
  | e + 1, _ => by simp [sigmaPE]

private lemma sigmaPE_le_two_pow {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e ≤ 2 * p ^ e := by
  have h1 := sigmaPE_mul_sub_lt (by omega : 1 < p) e
  have h2 : p ^ (e + 1) = p * p ^ e := by rw [pow_succ]; ring
  have h3 : sigmaPE p e * (p - 1) < p * p ^ e := h2 ▸ h1
  have h4 : sigmaPE p e * 1 ≤ sigmaPE p e * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : p * p ^ e ≤ 2 * (p - 1) * p ^ e := Nat.mul_le_mul_right _ (by omega)
  nlinarith

private lemma coprime_prime_pow_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (q ^ a) (p ^ b) :=
  ((Nat.coprime_primes hq hp).mpr (by omega)).pow a b

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    exact (((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2).mul_right
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 1: Kernel DFS eliminating e = 2 and e = 14 -/

private def Ds : List ℕ := [2, 14]

private def okB (D u s : ℕ) : Bool :=
  Nat.beq (D % Nat.gcd s u) 0 && Nat.blt s (2 * u)

private def wheelB (q : ℕ) : Bool :=
  (q % 3 != 0) && (q % 5 != 0) && (q % 7 != 0) && (q % 11 != 0) && (q % 13 != 0)

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let d := 2 * u - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ u s D qhi (qhi + 2 - qlo) qlo

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * u * (q - 1) ^ k) (s * q ^ k) && Nat.blt (u * q ^ k) NB

private def eLoop (D k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (u * pe * q ^ (k - 1)) NB then
      (if okB D (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop D k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (D k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if condB k u s q then
      (if wheelB q then eLoop D k u s next q 80 q (1 + q) else true) && qLoop D k u s next f (q + 2)
    else true

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * u + D ∧ u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ Odd q ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (u * q ^ e)) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys


private def q3Fast (s2 d2 D qhi : ℕ) (skip7 : Bool) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q =>
    if Nat.ble q qhi then
      let m5 := q % 5
      let m7 := q % 7
      (if m5 != 0 && m5 != 4 && m7 != 0 && (!skip7 || m7 != 6) then
        (s2 * (q + 1) - D) % (d2 * q - s2) != 0
       else true) && q3Fast s2 d2 D qhi skip7 f (q + 6)
    else true

private def chk2Fast (D u2 s2 lo : ℕ) : Bool :=
  if s2 % 3 == 2 then
    let d2 := 2 * u2 - s2
    let q0 := s2 / d2 + 1
    let qlo0 := if Nat.ble lo q0 then q0 else lo
    let qlo := qlo0 + (7 - qlo0 % 6) % 6
    let qhi1 := (4 * u2) / d2
    let qhi2 := Nat.sqrt (NB / u2)
    let qh := if Nat.ble qhi1 qhi2 then qhi1 else qhi2
    let skip7 := (D == 2) || (s2 % 7 == 0)
    q3Fast s2 d2 D qh skip7 ((qh + 6 - qlo) / 6 + 1) qlo
  else true

private lemma q3Fast_sound {s2 d2 D qhi : ℕ} {skip7 : Bool} :
    ∀ (f cur : ℕ), cur % 6 = 1 →
      q3Fast s2 d2 D qhi skip7 f cur = true →
      ∀ q, cur ≤ q → q ≤ qhi → q % 6 = 1 →
        (q % 5 ≠ 0 ∧ q % 5 ≠ 4 ∧ q % 7 ≠ 0 ∧ (skip7 = true → q % 7 ≠ 6)) →
        (s2 * (q + 1) - D) % (d2 * q - s2) ≠ 0
  | 0, cur, _, h, q, h1, h2, _, _ => by simp only [q3Fast, Nat.blt_eq] at h; omega
  | f + 1, cur, hcur6, h, q, h1, h2, hq6, hmod => by
    simp only [q3Fast] at h
    rw [if_pos (Nat.ble_eq.mpr (le_trans h1 h2))] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      have hc : ((cur % 5 != 0) && (cur % 5 != 4) && (cur % 7 != 0) && (!skip7 || (cur % 7 != 6))) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
        refine ⟨⟨⟨hmod.1, hmod.2.1⟩, hmod.2.2.1⟩, ?_⟩
        cases hs : skip7
        · exact Or.inl rfl
        · exact Or.inr (hmod.2.2.2 hs)
      have h1' := h.1
      rw [if_pos hc] at h1'
      exact bne_iff_ne.mp h1'
    · exact q3Fast_sound f (cur + 6) (by omega) h.2 q (by omega) h2 hq6 hmod

private lemma chk2Fast_sound {D u2 s2 lo q3 q4 e3 e4 : ℕ}
    (hD : D = 2 ∨ D = 14) (h3u : 3 ∣ u2) (h5u : 5 ∣ u2) (h49u : 49 ∣ u2)
    (hbig : NB ≤ u2 * lo * lo * lo) (hs : s2 < 2 * u2)
    (hlo : lo ≤ q3) (hq3_p : q3.Prime) (hq3_o : Odd q3) (he3 : 1 ≤ e3)
    (hq4_lo : q3 + 2 ≤ q4) (hq4_p : q4.Prime) (hq4_o : Odd q4) (he4 : 1 ≤ e4)
    (hlo17 : 17 ≤ lo)
    (hsol : Sol D u2 s2 lo [(q3, e3), (q4, e4)])
    (hchk : chk2Fast D u2 s2 lo = true) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heq, hsz⟩ := hsol
  -- Step 1: e3 = 1 and e4 = 1
  have he34 : e3 = 1 ∧ e4 = 1 := by
    by_contra hne
    have hsum : 3 ≤ e3 + e4 := by omega
    have h3 : lo ^ e3 ≤ q3 ^ e3 := Nat.pow_le_pow_left hlo e3
    have h4 : lo ^ e4 ≤ q4 ^ e4 := Nat.pow_le_pow_left (by omega) e4
    have hp : lo ^ 3 ≤ lo ^ (e3 + e4) := Nat.pow_le_pow_right (by omega) hsum
    have hle : u2 * lo * lo * lo ≤ u2 * q3 ^ e3 * q4 ^ e4 := by
      calc u2 * lo * lo * lo = u2 * lo ^ 3 := by ring
        _ ≤ u2 * lo ^ (e3 + e4) := Nat.mul_le_mul_left u2 hp
        _ = u2 * (lo ^ e3 * lo ^ e4) := by rw [pow_add]
        _ ≤ u2 * (q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_left u2 (Nat.mul_le_mul h3 h4)
        _ = u2 * q3 ^ e3 * q4 ^ e4 := by ring
    omega
  rcases he34 with ⟨rfl, rfl⟩
  simp only [sigmaPE, zero_add, pow_one] at heq hsz
  have heq_a : s2 * (1 + q3) * (1 + q4) = 2 * (u2 * q3 * q4) + D := heq
  have heq_b : s2 * ((1 + q3) * (1 + q4)) = 2 * (u2 * q3 * q4) + D := by rw [← mul_assoc]; exact heq_a
  -- Step 2: mod 3, mod 5, mod 7
  have hD3 : D % 3 = 2 := by rcases hD with rfl | rfl <;> norm_num
  have hD5 : ¬ 5 ∣ D := by rcases hD with rfl | rfl <;> norm_num
  have hD49 : ¬ 49 ∣ D := by rcases hD with rfl | rfl <;> norm_num
  have hD7_2 : D = 2 → ¬ 7 ∣ D := by intro h; subst h; norm_num
  have h3_dvd_s : ¬ 3 ∣ s2 * (1 + q3) * (1 + q4) := by
    intro hd
    obtain ⟨c, hc⟩ := h3u
    have : 3 ∣ 2 * (u2 * q3 * q4) := ⟨2 * c * q3 * q4, by rw [hc]; ring⟩
    have h3D : 3 ∣ D := (Nat.dvd_add_right this).mp (heq_a ▸ hd)
    omega
  have h5_dvd_s : ¬ 5 ∣ s2 * (1 + q3) * (1 + q4) := by
    intro hd
    obtain ⟨c, hc⟩ := h5u
    have : 5 ∣ 2 * (u2 * q3 * q4) := ⟨2 * c * q3 * q4, by rw [hc]; ring⟩
    exact hD5 ((Nat.dvd_add_right this).mp (heq_a ▸ hd))
  have h49_dvd_s : ¬ 49 ∣ s2 * (1 + q3) * (1 + q4) := by
    intro hd
    obtain ⟨c, hc⟩ := h49u
    have : 49 ∣ 2 * (u2 * q3 * q4) := ⟨2 * c * q3 * q4, by rw [hc]; ring⟩
    exact hD49 ((Nat.dvd_add_right this).mp (heq_a ▸ hd))
  have hq3_m3 : q3 % 3 ≠ 0 := fun h0 => by
    rcases hq3_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq4_m3 : q4 % 3 ≠ 0 := fun h0 => by
    rcases hq4_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq3_31 : q3 % 3 = 1 := by
    by_contra hne
    have : 3 ∣ 1 + q3 := ⟨q3 / 3 + 1, by omega⟩
    exact h3_dvd_s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _)
  have hq4_31 : q4 % 3 = 1 := by
    by_contra hne
    have : 3 ∣ 1 + q4 := ⟨q4 / 3 + 1, by omega⟩
    exact h3_dvd_s (dvd_mul_of_dvd_right this _)
  have hs2_32 : s2 % 3 = 2 := by
    have hprod : ((1 + q3) * (1 + q4)) % 3 = 1 := by
      rw [show 1 + q3 = 3 * (q3 / 3) + 2 by omega, show 1 + q4 = 3 * (q4 / 3) + 2 by omega]
      rw [show (3 * (q3 / 3) + 2) * (3 * (q4 / 3) + 2) = 3 * (3 * (q3 / 3) * (q4 / 3) + 2 * (q3 / 3) + 2 * (q4 / 3) + 1) + 1 by ring]
      omega
    have heq' : s2 * ((1 + q3) * (1 + q4)) = 2 * (u2 * q3 * q4) + D := by
      rw [← mul_assoc]; exact heq
    obtain ⟨c, hc⟩ := h3u
    have hm : (s2 * ((1 + q3) * (1 + q4))) % 3 = 2 := by
      rw [heq', hc]; rw [show 2 * (3 * c * q3 * q4) + D = 3 * (2 * c * q3 * q4) + D by ring]; omega
    rw [Nat.mul_mod, hprod, mul_one, Nat.mod_mod] at hm
    exact hm
  have hq3_61 : q3 % 6 = 1 := by obtain ⟨a, ha⟩ := hq3_o; omega
  have hq3_m50 : q3 % 5 ≠ 0 := fun h0 => by
    rcases hq3_p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq3_m54 : q3 % 5 ≠ 4 := fun h4 => by
    have : 5 ∣ 1 + q3 := ⟨q3 / 5 + 1, by omega⟩
    exact h5_dvd_s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _)
  have hq3_m70 : q3 % 7 ≠ 0 := fun h0 => by
    rcases hq3_p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hskip7 : ((D == 2) || (s2 % 7 == 0)) = true → q3 % 7 ≠ 6 := by
    intro hsk h6
    have hd7 : 7 ∣ 1 + q3 := ⟨q3 / 7 + 1, by omega⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hsk
    rcases hsk with rfl | hs7
    · obtain ⟨c, hc⟩ := dvd_trans (by norm_num : 7 ∣ 49) h49u
      have h7s : 7 ∣ s2 * (1 + q3) * (1 + q4) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd7 _) _
      have : 7 ∣ 2 * (u2 * q3 * q4) := ⟨2 * c * q3 * q4, by rw [hc]; ring⟩
      have : 7 ∣ 2 := (Nat.dvd_add_right this).mp (heq_a ▸ h7s)
      omega
    · have : 49 ∣ s2 * (1 + q3) * (1 + q4) :=
        dvd_mul_of_dvd_left (by simpa using mul_dvd_mul (Nat.dvd_of_mod_eq_zero hs7) hd7) _
      exact h49_dvd_s this
  -- Step 3: Algebra for d2, q3 bounds, divisibility
  set d2 := 2 * u2 - s2
  have hd2_pos : 0 < d2 := by omega
  have hs2_ge2 : 2 ≤ s2 := by omega
  have hD_le14 : D ≤ 14 := by rcases hD with rfl | rfl <;> norm_num
  have hs2q_gt : D < s2 * (q3 + 1) := lt_of_le_of_lt hD_le14 (lt_of_lt_of_le (by norm_num : 14 < 2 * 18) (Nat.mul_le_mul hs2_ge2 (by omega)))
  have hs2q_ge : D ≤ s2 * (q3 + 1) := hs2q_gt.le
  have hkey : (d2 * q3 - s2) * q4 = s2 * (q3 + 1) - D := by
    have hlin : s2 * (q3 + 1) + s2 * q4 + s2 * q3 * q4 = d2 * q3 * q4 + s2 * q3 * q4 + D := by
      have h2u : 2 * u2 = s2 + d2 := by omega
      have hL : s2 * (1 + q3) * (1 + q4) = s2 * (q3 + 1) + s2 * q4 + s2 * q3 * q4 := by ring
      have hR : 2 * (u2 * q3 * q4) + D = d2 * q3 * q4 + s2 * q3 * q4 + D := by
        calc 2 * (u2 * q3 * q4) + D = (2 * u2) * (q3 * q4) + D := by ring
          _ = (s2 + d2) * (q3 * q4) + D := by rw [h2u]
          _ = d2 * q3 * q4 + s2 * q3 * q4 + D := by ring
      rw [← hL, ← hR]; exact heq_a
    have hlin2 : s2 * (q3 + 1) + s2 * q4 = d2 * q3 * q4 + D := by omega
    have hmul : s2 ≤ d2 * q3 := by
      by_contra hlt
      have : d2 * q3 * q4 ≤ s2 * q4 := Nat.mul_le_mul_right q4 (by omega)
      omega
    have hsub : (d2 * q3 - s2) * q4 = d2 * q3 * q4 - s2 * q4 := Nat.mul_sub_right_distrib _ _ _
    rw [hsub]
    have hsq_le : s2 * q4 ≤ d2 * q3 * q4 := Nat.mul_le_mul_right q4 hmul
    omega
  have hrhs_pos : 0 < s2 * (q3 + 1) - D := by omega
  have hden_pos : 0 < d2 * q3 - s2 := by
    by_contra h0
    have : d2 * q3 - s2 = 0 := by omega
    rw [this, zero_mul] at hkey
    omega
  have hq3_gt : s2 / d2 + 1 ≤ q3 := by
    have : s2 < d2 * q3 := by omega
    have hdiv : s2 / d2 < q3 := (Nat.div_lt_iff_lt_mul hd2_pos).mpr (by rwa [mul_comm])
    omega
  have hq3_le1 : q3 ≤ (4 * u2) / d2 := by
    have hrat : 2 * u2 * (q3 - 1) ^ 2 < s2 * q3 ^ 2 := by
      have hA : (1 + q3) * (q3 - 1) ≤ q3 * q3 := by
        zify [show 1 ≤ q3 by omega]; nlinarith
      have hB : (1 + q4) * (q3 - 1) < q4 * q3 := by
        have : (1 + q4) * (q3 - 1) + (q4 - q3) + 1 = q4 * q3 := by
          zify [show 1 ≤ q3 by omega, show q3 ≤ q4 by omega]; ring
        omega
      have hpos3 : 0 < q3 * q3 := Nat.mul_pos hq3_p.pos hq3_p.pos
      have hAB : (1 + q3) * (q3 - 1) * ((1 + q4) * (q3 - 1)) < (q3 * q3) * (q4 * q3) :=
        Nat.mul_lt_mul_of_le_of_lt hA hB hpos3
      have hm : s2 * ((1 + q3) * (1 + q4)) * (q3 - 1) ^ 2 < s2 * (q3 * q4) * q3 ^ 2 := by
        calc s2 * ((1 + q3) * (1 + q4)) * (q3 - 1) ^ 2
            = s2 * ((1 + q3) * (q3 - 1) * ((1 + q4) * (q3 - 1))) := by ring
          _ < s2 * ((q3 * q3) * (q4 * q3)) := Nat.mul_lt_mul_of_pos_left hAB (by omega)
          _ = s2 * (q3 * q4) * q3 ^ 2 := by ring
      have hgt : 2 * (u2 * q3 * q4) < s2 * ((1 + q3) * (1 + q4)) := by
        rw [heq_b]; rcases hD with rfl | rfl <;> omega
      have hm2 : 2 * (u2 * q3 * q4) * (q3 - 1) ^ 2 < s2 * (q3 * q4) * q3 ^ 2 :=
        lt_trans (Nat.mul_lt_mul_of_pos_right hgt (pow_pos (by omega) 2)) hm
      have hm3 : (q3 * q4) * (2 * u2 * (q3 - 1) ^ 2) < (q3 * q4) * (s2 * q3 ^ 2) := by
        calc (q3 * q4) * (2 * u2 * (q3 - 1) ^ 2) = 2 * (u2 * q3 * q4) * (q3 - 1) ^ 2 := by ring
          _ < s2 * (q3 * q4) * q3 ^ 2 := hm2
          _ = (q3 * q4) * (s2 * q3 ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hm3
    have hd_q : d2 * q3 ^ 2 < 4 * u2 * q3 := by
      have h2u : 2 * u2 = s2 + d2 := by omega
      have hexp : 2 * u2 * (q3 - 1) ^ 2 + 4 * u2 * q3 = 2 * u2 * q3 ^ 2 + 2 * u2 := by
        zify [show 1 ≤ q3 by omega]; ring
      have hsd : 2 * u2 * q3 ^ 2 = s2 * q3 ^ 2 + d2 * q3 ^ 2 := by rw [h2u, add_mul]
      omega
    have hlt_q : q3 * (d2 * q3) < q3 * (4 * u2) := by
      calc q3 * (d2 * q3) = d2 * q3 ^ 2 := by ring
        _ < 4 * u2 * q3 := hd_q
        _ = q3 * (4 * u2) := by ring
    exact (Nat.le_div_iff_mul_le hd2_pos).mpr (by rw [mul_comm]; exact (Nat.lt_of_mul_lt_mul_left hlt_q).le)
  have hq3_le2 : q3 ≤ Nat.sqrt (NB / u2) := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < u2)).mpr
    have : q3 * q3 * u2 ≤ u2 * q3 * q4 := by
      rw [show q3 * q3 * u2 = u2 * q3 * q3 by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact le_of_lt (lt_of_le_of_lt this hsz)
  have hdvd : (s2 * (q3 + 1) - D) % (d2 * q3 - s2) = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨q4, hkey.symm⟩
  dsimp only [chk2Fast] at hchk
  rw [if_pos (by simp [hs2_32])] at hchk
  set qlo0 := max lo (s2 / d2 + 1)
  have hqlo0_eq : (if Nat.ble lo (s2 / d2 + 1) = true then s2 / d2 + 1 else lo) = qlo0 := by
    split_ifs with hb
    · rw [Nat.ble_eq] at hb; exact (max_eq_right hb).symm
    · rw [Nat.ble_eq] at hb; exact (max_eq_left (by omega)).symm
  set qh := min ((4 * u2) / d2) (Nat.sqrt (NB / u2))
  have hqh_eq : (if Nat.ble ((4 * u2) / d2) (Nat.sqrt (NB / u2)) = true
      then (4 * u2) / d2 else Nat.sqrt (NB / u2)) = qh := by
    split_ifs with hb
    · rw [Nat.ble_eq] at hb; exact (min_eq_left hb).symm
    · rw [Nat.ble_eq] at hb; exact (min_eq_right (by omega)).symm
  rw [hqlo0_eq, hqh_eq] at hchk
  have hq3_ge_lo : qlo0 + (7 - qlo0 % 6) % 6 ≤ q3 := by
    have : qlo0 ≤ q3 := max_le hlo hq3_gt
    omega
  have hq3_le_qh : q3 ≤ qh := le_min hq3_le1 hq3_le2
  exact q3Fast_sound _ _ (by omega) hchk q3 hq3_ge_lo hq3_le_qh hq3_61
    ⟨hq3_m50, hq3_m54, hq3_m70, hskip7⟩ hdvd

private def chkN (D : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, u, s, lo => lastD u s lo D
  | 2, u, s, lo =>
      if Nat.ble NB (u * lo * lo * lo) then chk2Fast D u s lo
      else qLoop D 2 u s (fun u' s' lo' => lastD u' s' lo' D) 1000000000 lo
  | k + 3, u, s, lo => qLoop D (k + 3) u s
      (fun u' s' lo' => chkN D (k + 2) u' s' lo') 1000000000 lo


private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (u * T) + D ∧ u * T < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], u, s, lo, h => ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp,
      fun b _ _ => by simp, by norm_num⟩
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, _, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT⟩ := sol_total D ys _ _ _ hrest
    have hqe : q ≤ q ^ e := le_trans (by simp : q ≤ q ^ 1) (Nat.pow_le_pow_right hq.one_lt.le he)
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (u * q ^ e * T) + D := hW
        _ = 2 * (u * (q ^ e * T)) + D := by ring
    · simpa [mul_assoc] using hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul (le_trans hlo hqe) (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB : W * (b - 1) ^ ys.length ≤ T * b ^ ys.length := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
              simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
              simp only [List.length_cons, pow_succ]; ring

private lemma okB_of_sol {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hs : s < 2 * u)
    (h : Sol D u s lo ys) : okB D u s = true := by
  obtain ⟨W, T, hW, _, _, _, _⟩ := sol_total D ys u s lo h
  have hdvd : Nat.gcd s u ∣ D := by
    have h1 : Nat.gcd s u ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left s u) W
    have h2 : Nat.gcd s u ∣ 2 * (u * T) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right s u) T) 2
    have h3 := Nat.dvd_sub h1 h2
    have he : s * W - 2 * (u * T) = D := by omega
    rwa [he] at h3
  have hmod : D % Nat.gcd s u = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp only [okB, hmod, Nat.beq_refl, Nat.blt_eq.mpr hs]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  simp only [wheelB, bne_iff_ne, Bool.and_eq_true]
  exact ⟨⟨⟨⟨hne 3 (by norm_num) (by norm_num), hne 5 (by norm_num) (by norm_num)⟩,
    hne 7 (by norm_num) (by norm_num)⟩, hne 11 (by norm_num) (by norm_num)⟩,
    hne 13 (by norm_num) (by norm_num)⟩

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc, ← hX]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma e_le_80 {u q e : ℕ} (hu : 1 ≤ u) (hq : 2 ≤ q) (hsz : u * q ^ e < NB) : e ≤ 80 := by
  by_contra h
  have h1 : 2 ^ 81 ≤ q ^ e := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 81 ≤ e))
    (Nat.pow_le_pow_left hq e)
  have h2 : 2 ^ 81 ≤ u * q ^ e := le_trans h1 (Nat.le_mul_of_pos_left _ hu)
  have h3 : NB ≤ 2 ^ 81 := by unfold NB; norm_num
  omega

private lemma eLoop_sound {D k u s q e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : 2 ≤ q) (he : 1 ≤ e) (hsz : u * q ^ e * q ^ (k - 1) < NB)
    (hok : okB D (u * q ^ e) (s * sigmaPE q e) = true)
    (he80 : e ≤ 80) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → e - j < f →
      eLoop D k u s next q f pe se = true →
      next (u * q ^ e) (s * sigmaPE q e) (q + 2) = true
  | 0, _, _, _, _, _, _, hf, _ => by omega
  | f + 1, j, pe, se, hpe, hse, hj, hf, h => by
    simp only [eLoop] at h
    have hbound : u * pe * q ^ (k - 1) < NB := by
      rw [hpe]
      have : q ^ j ≤ q ^ e := Nat.pow_le_pow_right (by omega) hj
      have : u * q ^ j * q ^ (k - 1) ≤ u * q ^ e * q ^ (k - 1) := by gcongr
      omega
    rw [if_pos (Nat.blt_eq.mpr hbound)] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · have h1 := h.1
      rw [hpe, hse, if_pos hok] at h1
      exact h1
    · refine eLoop_sound hq he hsz hok he80 f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt (by omega) h.2
      · rw [hpe, pow_succ]
      · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]

private lemma chkN_sound {D : ℕ} (hD214 : D = 2 ∨ D = 14) :
    ∀ {k u s lo : ℕ} {ys : List (ℕ × ℕ)},
      ys.length = k → 17 ≤ lo → Odd lo → 1 ≤ u → 3 ∣ u → 5 ∣ u → 49 ∣ u → s < 2 * u → Sol D u s lo ys →
      chkN D k u s lo = true → False
  | 0, _, _, _, [], _, _, _, _, _, _, _, _, h, _ => by
    have : 0 < D := by rcases hD214 with rfl | rfl <;> norm_num
    simp [Sol] at h; omega
  | 1, u, s, lo, [(q, e)], _, _, _, hu1, _, _, _, hs, hsol, hchk => by
    have hD : 0 < D := by rcases hD214 with rfl | rfl <;> norm_num
    obtain ⟨hlo, hq, _, he, _, hrest⟩ := hsol
    obtain ⟨heq, hsz⟩ := hrest
    have heq' : s * sigmaPE q e = 2 * u * q ^ e + D := by rw [← mul_assoc] at heq; exact heq
    have hwin := leaf_window hD hs hq.two_le he heq'
    have hqle : q ≤ (s - 1) / (2 * u - s) + 1 := hwin.2
    have hqge : max lo ((s - D + (2 * u - s) - 1) / (2 * u - s)) ≤ q := max_le hlo hwin.1
    dsimp only [chkN, lastD] at hchk
    have hqlo_eq : (if Nat.ble lo ((s - D + (2 * u - s) - 1) / (2 * u - s)) = true
        then (s - D + (2 * u - s) - 1) / (2 * u - s) else lo) =
        max lo ((s - D + (2 * u - s) - 1) / (2 * u - s)) := by
      split_ifs with hb
      · rw [Nat.ble_eq] at hb; exact (max_eq_right hb).symm
      · rw [Nat.ble_eq] at hb; exact (max_eq_left (by omega)).symm
    rw [hqlo_eq] at hchk
    have heL := lastQ_sound _ _ hchk q hqge hqle
    have he80 := e_le_80 hu1 hq.two_le hsz
    exact lastE_sound hq.one_lt.le hsz 80 1 q (1 + q) (by simp) (by simp [sigmaPE]) he heL heq'
  | k + 2, u, s, lo, (q, e) :: ys, hlen, hlo17, hlo_odd, hu1, h3u, h5u, h49u, hs, hsol, hchk => by
    cases k with
    | zero =>
      dsimp only [chkN] at hchk
      split_ifs at hchk with hfast
      · rcases ys with _ | ⟨⟨q4, e4⟩, _ | ⟨_, _⟩⟩ <;> try (simp at hlen; done)
        obtain ⟨hlo, hq, hqodd, he, hlt3, hrest⟩ := hsol
        obtain ⟨hq4_lo, hq4_p, hq4_o, he4, hlt4, hrest2⟩ := hrest
        exact chk2Fast_sound hD214 h3u h5u h49u (Nat.ble_eq.mp hfast) hs hlo hq hqodd he
          hq4_lo hq4_p hq4_o he4 hlo17 ⟨hlo, hq, hqodd, he, hlt3, hq4_lo, hq4_p, hq4_o, he4, hlt4, hrest2⟩ hchk
      · have hys_len : ys.length = 1 := by simpa using hlen
        have hys_ne : ys ≠ [] := by intro h; simp [h] at hys_len
        obtain ⟨hlo, hq, hqodd, he, hlt_s, hrest⟩ := hsol
        have hlt_s' := hlt_s hys_ne
        obtain ⟨W2, T2, _, hsz2, hpow2, hrat2, _⟩ := sol_total D ((q, e) :: ys) u s q
          ⟨le_refl q, hq, hqodd, he, hlt_s, hrest⟩
        have hlen2 : ((q, e) :: ys).length = 2 := by simpa using hlen
        have hcond : ∀ q', lo ≤ q' → q' ≤ q → condB 2 u s q' = true := by
          intro q' hq'_lo hq'_le
          have hrat' := hrat2 q' (by omega) hq'_le
          have hq'1 : 0 < (q' - 1) ^ 2 := pow_pos (by omega) _
          have hm1 : 2 * (u * T2) * (q' - 1) ^ 2 < s * W2 * (q' - 1) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by omega) hq'1
          have hm2 : s * W2 * (q' - 1) ^ 2 ≤ s * (T2 * q' ^ 2) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s (hlen2 ▸ hrat')
          have hm3 : T2 * (2 * u * (q' - 1) ^ 2) < T2 * (s * q' ^ 2) := by
            calc T2 * (2 * u * (q' - 1) ^ 2) = 2 * (u * T2) * (q' - 1) ^ 2 := by ring
              _ < s * (T2 * q' ^ 2) := lt_of_lt_of_le hm1 hm2
              _ = T2 * (s * q' ^ 2) := by ring
          have hsz' : u * q' ^ 2 < NB :=
            lt_of_le_of_lt (Nat.mul_le_mul_left u (le_trans (Nat.pow_le_pow_left hq'_le _) (hlen2 ▸ hpow2))) hsz2
          simp only [condB, Bool.and_eq_true, Nat.blt_eq]
          exact ⟨Nat.lt_of_mul_lt_mul_left hm3, hsz'⟩
        have hq_step : ∀ (f cur : ℕ), cur ≤ q → (q - cur) % 2 = 0 → (q - cur) / 2 < f →
            (∀ q', cur ≤ q' → q' ≤ q → condB 2 u s q' = true) →
            qLoop D 2 u s (fun u' s' lo' => lastD u' s' lo' D) f cur = true →
            eLoop D 2 u s (fun u' s' lo' => lastD u' s' lo' D) q 80 q (1 + q) = true := by
          intro f
          induction f with
          | zero => intro cur _ _ hf; omega
          | succ f ih =>
            intro cur hcur hpar hf hc hql
            simp only [qLoop] at hql
            rw [if_pos (hc cur (le_refl cur) hcur)] at hql
            rw [Bool.and_eq_true] at hql
            rcases Nat.eq_or_lt_of_le hcur with rfl | hlt
            · have hw := wheelB_of hq (by omega)
              have h1 := hql.1; rw [if_pos hw] at h1; exact h1
            · exact ih (cur + 2) (by omega) (by omega) (by omega)
                (fun q' h1 h2 => hc q' (by omega) h2) hql.2
        have hpar : (q - lo) % 2 = 0 := by obtain ⟨a, ha⟩ := hlo_odd; obtain ⟨b, hb⟩ := hqodd; omega
        have hq_fuel : (q - lo) / 2 < 1000000000 := by
          have h15u : 15 ∣ u := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3u h5u
          have h735u : 735 ∣ u := (by decide : Nat.Coprime 15 49).mul_dvd_of_dvd_of_dvd h15u h49u
          have hu735 : 735 ≤ u := Nat.le_of_dvd hu1 h735u
          have hq2 : u * q ^ 2 < NB := lt_of_le_of_lt (Nat.mul_le_mul_left u (hlen2 ▸ hpow2)) hsz2
          by_contra hbig
          have hq_ge : 2000000000 ≤ q := by omega
          have hlow : 735 * 2000000000 ^ 2 ≤ u * q ^ 2 := Nat.mul_le_mul hu735 (Nat.pow_le_pow_left hq_ge 2)
          have hb : NB ≤ 735 * 2000000000 ^ 2 := by unfold NB; norm_num
          exact not_lt_of_ge (le_trans hb hlow) hq2
        have heL := hq_step 1000000000 lo hlo hpar hq_fuel hcond hchk
        have hok := okB_of_sol hlt_s' hrest
        have hsz_e : u * q ^ e * q ^ 1 < NB := by
          obtain ⟨_, T3, _, hsz3, hpow3, _, _⟩ := sol_total D ys (u * q ^ e) (s * sigmaPE q e) (q + 2) hrest
          have hqpow : q ^ 1 ≤ T3 := le_trans (Nat.pow_le_pow_left (by omega : q ≤ q + 2) _) (hys_len ▸ hpow3)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hqpow) hsz3
        have he80 : e ≤ 80 := e_le_80 hu1 hq.two_le (by
          have : 1 ≤ q ^ 1 := pow_pos hq.pos _
          exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ this) hsz_e)
        have hnext := eLoop_sound hq.two_le he (by simpa using hsz_e) hok he80 80 1 q (1 + q)
          (by simp) (by simp [sigmaPE]) he (by omega) heL
        have hu' : 1 ≤ u * q ^ e := Nat.mul_pos hu1 (pow_pos hq.pos e)
        have hq2_odd : Odd (q + 2) := by obtain ⟨b, hb⟩ := hqodd; exact ⟨b + 1, by omega⟩
        exact chkN_sound hD214 hys_len (by omega) hq2_odd hu'
          (dvd_mul_of_dvd_left h3u _) (dvd_mul_of_dvd_left h5u _) (dvd_mul_of_dvd_left h49u _)
          hlt_s' hrest hnext
    | succ k' =>
      change qLoop D (k' + 3) u s (fun u' s' lo' => chkN D (k' + 2) u' s' lo') 1000000000 lo = true at hchk
      have hlen3 : ((q, e) :: ys).length = k' + 3 := by simpa using hlen
      have hys_len : ys.length = k' + 2 := by simpa using hlen
      have hys_ne : ys ≠ [] := by intro h; simp [h] at hys_len
      obtain ⟨hlo, hq, hqodd, he, hlt_s, hrest⟩ := hsol
      have hlt_s' := hlt_s hys_ne
      obtain ⟨W2, T2, _, hsz2, hpow2, hrat2, _⟩ := sol_total D ((q, e) :: ys) u s q
        ⟨le_refl q, hq, hqodd, he, hlt_s, hrest⟩
      have hcond : ∀ q', lo ≤ q' → q' ≤ q → condB (k' + 3) u s q' = true := by
        intro q' hq'_lo hq'_le
        have hrat' := hrat2 q' (by omega) hq'_le
        have hq'1 : 0 < (q' - 1) ^ (k' + 3) := pow_pos (by omega) _
        have hm1 : 2 * (u * T2) * (q' - 1) ^ (k' + 3) < s * W2 * (q' - 1) ^ (k' + 3) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hq'1
        have hm2 : s * W2 * (q' - 1) ^ (k' + 3) ≤ s * (T2 * q' ^ (k' + 3)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s (hlen3 ▸ hrat')
        have hm3 : T2 * (2 * u * (q' - 1) ^ (k' + 3)) < T2 * (s * q' ^ (k' + 3)) := by
          calc T2 * (2 * u * (q' - 1) ^ (k' + 3)) = 2 * (u * T2) * (q' - 1) ^ (k' + 3) := by ring
            _ < s * (T2 * q' ^ (k' + 3)) := lt_of_lt_of_le hm1 hm2
            _ = T2 * (s * q' ^ (k' + 3)) := by ring
        have hsz' : u * q' ^ (k' + 3) < NB :=
          lt_of_le_of_lt (Nat.mul_le_mul_left u (le_trans (Nat.pow_le_pow_left hq'_le _) (hlen3 ▸ hpow2))) hsz2
        simp only [condB, Bool.and_eq_true, Nat.blt_eq]
        exact ⟨Nat.lt_of_mul_lt_mul_left hm3, hsz'⟩
      have hq_step : ∀ (f cur : ℕ), cur ≤ q → (q - cur) % 2 = 0 → (q - cur) / 2 < f →
          (∀ q', cur ≤ q' → q' ≤ q → condB (k' + 3) u s q' = true) →
          qLoop D (k' + 3) u s (fun u' s' lo' => chkN D (k' + 2) u' s' lo') f cur = true →
          eLoop D (k' + 3) u s (fun u' s' lo' => chkN D (k' + 2) u' s' lo') q 80 q (1 + q) = true := by
        intro f
        induction f with
        | zero => intro cur _ _ hf; omega
        | succ f ih =>
          intro cur hcur hpar hf hc hql
          simp only [qLoop] at hql
          rw [if_pos (hc cur (by omega) hcur)] at hql
          rw [Bool.and_eq_true] at hql
          rcases Nat.eq_or_lt_of_le hcur with rfl | hlt
          · have hw := wheelB_of hq (by omega)
            have h1 := hql.1; rw [if_pos hw] at h1; exact h1
          · exact ih (cur + 2) (by omega) (by omega) (by omega)
              (fun q' h1 h2 => hc q' (by omega) h2) hql.2
      have hpar : (q - lo) % 2 = 0 := by obtain ⟨a, ha⟩ := hlo_odd; obtain ⟨b, hb⟩ := hqodd; omega
      have hq_fuel : (q - lo) / 2 < 1000000000 := by
        have h15u : 15 ∣ u := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3u h5u
        have h735u : 735 ∣ u := (by decide : Nat.Coprime 15 49).mul_dvd_of_dvd_of_dvd h15u h49u
        have hu735 : 735 ≤ u := Nat.le_of_dvd hu1 h735u
        have hp : q ^ 2 ≤ q ^ (k' + 3) := Nat.pow_le_pow_right hq.one_lt.le (by omega)
        have hq2 : u * q ^ 2 < NB := lt_of_le_of_lt (Nat.mul_le_mul_left u (le_trans hp (hlen ▸ hpow2))) hsz2
        by_contra hbig
        have hq_ge : 2000000000 ≤ q := by omega
        have hlow : 735 * 2000000000 ^ 2 ≤ u * q ^ 2 := Nat.mul_le_mul hu735 (Nat.pow_le_pow_left hq_ge 2)
        have hb : NB ≤ 735 * 2000000000 ^ 2 := by unfold NB; norm_num
        exact not_lt_of_ge (le_trans hb hlow) hq2
      have heL := hq_step 1000000000 lo hlo hpar hq_fuel hcond hchk
      have hok := okB_of_sol hlt_s' hrest
      have hsz_e : u * q ^ e * q ^ (k' + 2) < NB := by
        obtain ⟨_, T3, _, hsz3, hpow3, _, _⟩ := sol_total D ys (u * q ^ e) (s * sigmaPE q e) (q + 2) hrest
        have hqpow : q ^ (k' + 2) ≤ T3 := le_trans (Nat.pow_le_pow_left (by omega : q ≤ q + 2) _) (hys_len ▸ hpow3)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hqpow) hsz3
      have he80 : e ≤ 80 := e_le_80 hu1 hq.two_le (by
        have : 1 ≤ q ^ (k' + 2) := pow_pos hq.pos _
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ this) hsz_e)
      have hnext := eLoop_sound hq.two_le he (by simpa using hsz_e) hok he80 80 1 q (1 + q)
        (by simp) (by simp [sigmaPE]) he (by omega) heL
      have hu' : 1 ≤ u * q ^ e := Nat.mul_pos hu1 (pow_pos hq.pos e)
      have hq2_odd : Odd (q + 2) := by obtain ⟨b, hb⟩ := hqodd; exact ⟨b + 1, by omega⟩
      exact chkN_sound hD214 hys_len (by omega) hq2_odd hu'
        (dvd_mul_of_dvd_left h3u _) (dvd_mul_of_dvd_left h5u _) (dvd_mul_of_dvd_left h49u _)
        hlt_s' hrest hnext

private lemma ok_init_roots (D e5 e7 ep4 : ℕ) (hD : D ∈ Ds) (he5 : 2 ≤ e5) (he7 : 2 ≤ e7) (hep4 : 1 ≤ ep4)
    (hsz : 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * 55 ^ 4 < NB)
    (hok : okB D (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4) (4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4) = true) :
    (D, e5, e7, ep4) ∈ ([(14, 2, 4, 2), (2, 2, 4, 4), (14, 2, 4, 4), (14, 2, 6, 2), (2, 2, 6, 4), (14, 2, 6, 4), (14, 2, 9, 2), (14, 2, 10, 2), (14, 4, 4, 2), (2, 4, 4, 4), (14, 4, 4, 4), (14, 4, 6, 2), (14, 6, 4, 2), (14, 6, 6, 2), (14, 8, 4, 2)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  have he5_le : e5 ≤ 15 := by
    by_contra h
    have hp : 5 ^ 16 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : 49 ≤ 7 ^ e7 := le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by norm_num) he7)
    have hp4 : 53 ≤ 53 ^ ep4 := le_trans (by simp : 53 ≤ 53 ^ 1) (Nat.pow_le_pow_right (by norm_num) hep4)
    have hm : 3 * 5 ^ 16 * 49 * 53 * 55 ^ 4 ≤ 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * 55 ^ 4 :=
      Nat.mul_le_mul_right (55 ^ 4) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp) h7) hp4)
    have hb : NB ≤ 3 * 5 ^ 16 * 49 * 53 * 55 ^ 4 := by unfold NB; norm_num
    exact not_lt_of_ge (le_trans hb hm) hsz
  have he7_le : e7 ≤ 12 := by
    by_contra h
    have h5 : 25 ≤ 5 ^ e5 := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by norm_num) he5)
    have hp : 7 ^ 13 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp4 : 53 ≤ 53 ^ ep4 := le_trans (by simp : 53 ≤ 53 ^ 1) (Nat.pow_le_pow_right (by norm_num) hep4)
    have hm : 3 * 25 * 7 ^ 13 * 53 * 55 ^ 4 ≤ 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * 55 ^ 4 :=
      Nat.mul_le_mul_right (55 ^ 4) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) hp) hp4)
    have hb : NB ≤ 3 * 25 * 7 ^ 13 * 53 * 55 ^ 4 := by unfold NB; norm_num
    exact not_lt_of_ge (le_trans hb hm) hsz
  have hep4_le : ep4 ≤ 7 := by
    by_contra h
    have h5 : 25 ≤ 5 ^ e5 := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by norm_num) he5)
    have h7 : 49 ≤ 7 ^ e7 := le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by norm_num) he7)
    have hp : 53 ^ 8 ≤ 53 ^ ep4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : 3 * 25 * 49 * 53 ^ 8 * 55 ^ 4 ≤ 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * 55 ^ 4 :=
      Nat.mul_le_mul_right (55 ^ 4) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h7) hp)
    have hb : NB ≤ 3 * 25 * 49 * 53 ^ 8 * 55 ^ 4 := by unfold NB; norm_num
    exact not_lt_of_ge (le_trans hb hm) hsz
  have hchk : (Ds.all fun d =>
    (List.range 14).all fun i5 =>
    (List.range 11).all fun i7 =>
    (List.range 7).all fun ip =>
      let a5 := i5 + 2; let a7 := i7 + 2; let ap := ip + 1
      !(Nat.blt (3 * 5 ^ a5 * 7 ^ a7 * 53 ^ ap * 55 ^ 4) NB &&
        okB d (3 * 5 ^ a5 * 7 ^ a7 * 53 ^ ap) (4 * sigmaPE 5 a5 * sigmaPE 7 a7 * sigmaPE 53 ap)) ||
      decide ((d, a5, a7, ap) ∈ ([(14, 2, 4, 2), (2, 2, 4, 4), (14, 2, 4, 4), (14, 2, 6, 2), (2, 2, 6, 4), (14, 2, 6, 4), (14, 2, 9, 2), (14, 2, 10, 2), (14, 4, 4, 2), (2, 4, 4, 4), (14, 4, 4, 4), (14, 4, 6, 2), (14, 6, 4, 2), (14, 6, 6, 2), (14, 8, 4, 2)] : List (ℕ × ℕ × ℕ × ℕ)))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq] at hchk
  have := hchk D hD (e5 - 2) (by omega) (e7 - 2) (by omega) (ep4 - 1) (by omega)
  have r5 : e5 - 2 + 2 = e5 := by omega
  have r7 : e7 - 2 + 2 = e7 := by omega
  have rp : ep4 - 1 + 1 = ep4 := by omega
  simp only [r5, r7, rp] at this
  rcases this with (hb | hokf) | hmem
  · have hblt : (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * 55 ^ 4).blt NB = true := Nat.blt_eq.mpr hsz
    rw [hblt] at hb; cases hb
  · rw [hok] at hokf; cases hokf
  · exact hmem

private theorem ok_root_14_2_4_2 :
    chkN 14 4 505830675 994388612 55 = true := by decide +kernel
private theorem ok_root_2_2_4_4 :
    chkN 2 4 1420878366075 2793256366604 55 = true := by decide +kernel
private theorem ok_root_14_2_4_4 :
    chkN 14 4 1420878366075 2793256366604 55 = true := by decide +kernel
private theorem ok_root_14_2_6_2 :
    chkN 14 4 24785703075 48727882084 55 = true := by decide +kernel
private theorem ok_root_2_2_6_4 :
    chkN 2 4 69623039937675 136877539846828 55 = true := by decide +kernel
private theorem ok_root_14_2_6_4 :
    chkN 14 4 69623039937675 136877539846828 55 = true := by decide +kernel
private theorem ok_root_14_2_9_2 :
    chkN 14 4 8501496154725 16713683790496 55 = true := by decide +kernel
private theorem ok_root_14_2_10_2 :
    chkN 14 4 59510473083075 116995786888484 55 = true := by decide +kernel
private theorem ok_root_14_4_4_2 :
    chkN 14 4 12645766875 25052177612 55 = true := by decide +kernel
private theorem ok_root_2_4_4_4 :
    chkN 2 4 35521959151875 70372039429604 55 = true := by decide +kernel
private theorem ok_root_14_4_4_4 :
    chkN 14 4 35521959151875 70372039429604 55 = true := by decide +kernel
private theorem ok_root_14_4_6_2 :
    chkN 14 4 619642576875 1227628255084 55 = true := by decide +kernel
private theorem ok_root_14_6_4_2 :
    chkN 14 4 316144171875 626496902612 55 = true := by decide +kernel
private theorem ok_root_14_6_6_2 :
    chkN 14 4 15491064421875 30700137580084 55 = true := by decide +kernel
private theorem ok_root_14_8_4_2 :
    chkN 14 4 7903604296875 15662615027612 55 = true := by decide +kernel

private lemma no_small_D {D e5 e7 ep4 : ℕ} {ys : List (ℕ × ℕ)}
    (hD : D ∈ Ds) (he5 : 2 ≤ e5) (he7 : 2 ≤ e7) (hep4 : 1 ≤ ep4)
    (hlen : ys.length = 4)
    (hs : 4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 < 2 * (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4))
    (hsol : Sol D (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4) (4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4) 55 ys) :
    False := by
  have hu1 : 1 ≤ 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
  have hsz : 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * 55 ^ 4 < NB := by
    obtain ⟨_, T, _, hsz', hpow, _, _⟩ := sol_total D ys _ _ _ hsol
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hlen ▸ hpow)) hsz'
  have hok := okB_of_sol hs hsol
  have hmem := ok_init_roots D e5 e7 ep4 hD he5 he7 hep4 hsz hok
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 4 * 53 ^ 2 = 505830675 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 4 * sigmaPE 53 2 = 994388612 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_2_4_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 4 * 53 ^ 4 = 1420878366075 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 4 * sigmaPE 53 4 = 2793256366604 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_2_2_4_4
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 4 * 53 ^ 4 = 1420878366075 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 4 * sigmaPE 53 4 = 2793256366604 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_2_4_4
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 6 * 53 ^ 2 = 24785703075 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 6 * sigmaPE 53 2 = 48727882084 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_2_6_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 6 * 53 ^ 4 = 69623039937675 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 6 * sigmaPE 53 4 = 136877539846828 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_2_2_6_4
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 6 * 53 ^ 4 = 69623039937675 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 6 * sigmaPE 53 4 = 136877539846828 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_2_6_4
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 9 * 53 ^ 2 = 8501496154725 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 9 * sigmaPE 53 2 = 16713683790496 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_2_9_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 2 * 7 ^ 10 * 53 ^ 2 = 59510473083075 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 2 * sigmaPE 7 10 * sigmaPE 53 2 = 116995786888484 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_2_10_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 4 * 7 ^ 4 * 53 ^ 2 = 12645766875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 4 * sigmaPE 7 4 * sigmaPE 53 2 = 25052177612 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_4_4_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 4 * 7 ^ 4 * 53 ^ 4 = 35521959151875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 4 * sigmaPE 7 4 * sigmaPE 53 4 = 70372039429604 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_2_4_4_4
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 4 * 7 ^ 4 * 53 ^ 4 = 35521959151875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 4 * sigmaPE 7 4 * sigmaPE 53 4 = 70372039429604 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_4_4_4
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 4 * 7 ^ 6 * 53 ^ 2 = 619642576875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 4 * sigmaPE 7 6 * sigmaPE 53 2 = 1227628255084 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_4_6_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 6 * 7 ^ 4 * 53 ^ 2 = 316144171875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 6 * sigmaPE 7 4 * sigmaPE 53 2 = 626496902612 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_6_4_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 6 * 7 ^ 6 * 53 ^ 2 = 15491064421875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 6 * sigmaPE 7 6 * sigmaPE 53 2 = 30700137580084 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_6_6_2
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hu_eq : 3 * 5 ^ 8 * 7 ^ 4 * 53 ^ 2 = 7903604296875 := by decide +kernel
    have hs_eq : 4 * sigmaPE 5 8 * sigmaPE 7 4 * sigmaPE 53 2 = 15662615027612 := by decide +kernel
    exact chkN_sound (by decide) hlen (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hu_eq, hs_eq] at hs; exact hs)
      (by rw [hu_eq, hs_eq] at hsol; exact hsol) ok_root_14_8_4_2

/- ### Part 2: Universal IntervalCovered [18, hi] for all exponents -/

private def baseDivs : List ℕ := [1, 3, 5, 7, 15, 21, 25, 35, 49, 53, 75, 105, 147, 159, 175, 245, 265, 371, 525, 735, 795, 1113, 1225, 1325, 1855, 2597, 3675, 3975, 5565, 7791, 9275, 12985, 27825, 38955, 64925]
private def prefix7 : List ℕ := [1, 3, 5, 7, 15, 21, 25]
private def tail28 : List ℕ := [35, 49, 53, 75, 105, 147, 159, 175, 245, 265, 371, 525, 735, 795, 1113, 1225, 1325, 1855, 2597, 3675, 3975, 5565, 7791, 9275, 12985, 27825, 38955, 64925]

private def checkListSum : List ℕ → ℕ → Bool
  | [], s => s == 0
  | d :: ds, s => checkListSum ds s || (d ≤ s && checkListSum ds (s - d))

private def checkRange (L : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => checkListSum L (lo + i)

private def tailHi (hi : ℕ) : List ℕ → ℕ
  | [] => hi
  | d :: ds => tailHi (hi + d) ds

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (18 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_split : prefix7 ++ tail28 = baseDivs := by decide +kernel
private theorem ok_nodup : baseDivs.Nodup := by decide +kernel
private theorem ok_dvd : baseDivs.all (fun d => M0 % d == 0 && decide (d < M0)) = true := by decide +kernel
private theorem ok_p7 : checkRange prefix7 18 59 = true := by decide +kernel
private theorem ok_tail : checkTail 59 tail28 = true := by decide +kernel
private theorem ok_tailHi : tailHi 59 tail28 = 186879 := by decide +kernel

private def IntervalCovered (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ t ⊆ S, ∑ x ∈ t, x = s

private lemma subsetSum_of_checkListSum :
    ∀ (L : List ℕ) (_ : L.Nodup) (s : ℕ), checkListSum L s = true →
      ∃ t ⊆ L.toFinset, ∑ x ∈ t, x = s
  | [], _, s, h => by
    simp [checkListSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, hnd, s, h => by
    simp only [checkListSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hnd
    rcases h with h | ⟨hd_le, hs⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 s h
      exact ⟨t, ht.trans (fun x hx => by
        simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢; exact Or.inr hx), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 (s - d) hs
      have hd_not : d ∉ t := fun hm => hnd.1 (by simpa using ht hm)
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.toFinset_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ht hx)
      · rw [Finset.sum_insert hd_not, hsum]; omega

private lemma intervalCovered_of_checkRange (L : List ℕ) (hnd : L.Nodup) (lo hi : ℕ)
    (h : checkRange L lo hi = true) : IntervalCovered L.toFinset lo hi := by
  intro s hs1 hs2
  simp only [checkRange, List.all_eq_true, List.mem_range] at h
  have hmem := h (s - lo) (by omega)
  rw [show lo + (s - lo) = s by omega] at hmem
  exact subsetSum_of_checkListSum L hnd s hmem

private lemma intervalCovered_tail :
    ∀ (L2 L1 : List ℕ) (hi : ℕ), (L1 ++ L2).Nodup →
      IntervalCovered L1.toFinset 18 hi → checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 18 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      have h1 := hnd; rw [List.nodup_append] at h1
      exact fun hm => h1.2.2 d hm d (by simp) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 18 (hi + d) := by
      intro s hs18 hshi
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs18 hs
        exact ⟨t, ht.trans (fun x hx => by
          simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx), hsum⟩
      · obtain ⟨t, ht, hsum⟩ := hcov (s - d) (by omega) (by omega)
        have hd_not_t : d ∉ t := fun hm => hd_not (by simpa using ht hm)
        refine ⟨insert d t, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (ht hx)
        · rw [Finset.sum_insert hd_not_t, hsum]; omega
    have hfin := intervalCovered_tail ds (L1 ++ [d]) (hi + d) hnd' hcov' hchk.2
    simpa [List.append_assoc, tailHi] using hfin

private lemma base_covered : IntervalCovered M0.properDivisors 18 186879 := by
  have hnd : prefix7.Nodup := by
    have h := ok_nodup; rw [← ok_split, List.nodup_append] at h; exact h.1
  have hcov0 := intervalCovered_of_checkRange prefix7 hnd 18 59 ok_p7
  have hcov1 := intervalCovered_tail tail28 prefix7 59 (ok_split ▸ ok_nodup) hcov0 ok_tail
  rw [ok_split, ok_tailHi] at hcov1
  intro s hs1 hs2
  obtain ⟨t, ht, hsum⟩ := hcov1 s hs1 hs2
  refine ⟨t, fun x hx => ?_, hsum⟩
  have hx' := List.mem_toFinset.mp (ht hx)
  have h := ok_dvd; rw [List.all_eq_true] at h
  have hok := h x hx'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hok.1, hok.2⟩

private lemma covered_mul_prime_res {p B rmax K hi : ℕ} (hp : 0 < p) (hBK : B ∣ K)
    (hB_lt : B < K * p) (hcop : ∀ b, b ∣ B → ¬ p ∣ b)
    (hreps : ∀ r < p, ∃ t : Finset ℕ, (∀ x ∈ t, x ∣ B) ∧ (∑ x ∈ t, x) % p = r ∧ ∑ x ∈ t, x ≤ rmax)
    (hcov : IntervalCovered K.properDivisors 18 hi)
    (hstep : 18 * p + rmax ≤ hi + 1) :
    IntervalCovered (K * p).properDivisors 18 (hi * p) := by
  intro s hs18 hshi
  by_cases hs : s ≤ hi
  · obtain ⟨t, ht, hsum⟩ := hcov s hs18 hs
    refine ⟨t, fun x hx => ?_, hsum⟩
    have hx' := Nat.mem_properDivisors.mp (ht hx)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 p,
      lt_of_lt_of_le hx'.2 (Nat.le_mul_of_pos_right K hp)⟩
  · obtain ⟨tr, htr_dvd, htr_mod, htr_le⟩ := hreps (s % p) (Nat.mod_lt s hp)
    set u := ∑ x ∈ tr, x
    have hu_le_s : u ≤ s := by nlinarith [show 0 < p by exact hp]
    have hsu_mod : p ∣ s - u := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq htr_mod.symm)
    obtain ⟨k, hk⟩ := hsu_mod
    have hpk : u + p * k = s := by omega
    have hk_lo : 18 ≤ k := by
      by_contra hlt
      have : p * k ≤ p * 17 := Nat.mul_le_mul_left p (by omega)
      omega
    have hk_hi : k ≤ hi := by
      by_contra hgt
      have : p * (hi + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      nlinarith
    obtain ⟨tk, htk, htk_sum⟩ := hcov k hk_lo hk_hi
    have hdisj : Disjoint tr (tk.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact hcop (p * y) (htr_dvd _ hx1) (dvd_mul_right p y)
    refine ⟨tr ∪ tk.image (p * ·), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with hx1 | ⟨y, hy, rfl⟩
      · have hd := htr_dvd x hx1
        have hBpos : 0 < B := by
          by_contra h0; have : B = 0 := by omega
          subst this; exact hcop 0 (dvd_refl 0) (dvd_zero p)
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans hd hBK) p,
          lt_of_le_of_lt (Nat.le_of_dvd hBpos hd) hB_lt⟩
      · have hy' := Nat.mem_properDivisors.mp (htk hy)
        exact Nat.mem_properDivisors.mpr
          ⟨(mul_dvd_mul_left p hy'.1).trans (by rw [mul_comm]),
           by rw [mul_comm K p]; exact Nat.mul_lt_mul_of_pos_left hy'.2 hp⟩
    · rw [Finset.sum_union hdisj, Finset.sum_image]
      · have hps : ∑ x ∈ tk, p * x = p * ∑ x ∈ tk, x := (Finset.mul_sum tk id p).symm
        rw [hps, htk_sum]; omega
      · intro a _ b _ hab; exact mul_left_cancel₀ (by omega) hab

private def okReps (p B rmax : ℕ) (L : List (List ℕ)) : Bool :=
  (List.range p).all fun r =>
    match L[r]? with
    | none => false
    | some t =>
      t.Nodup && t.all (fun x => B % x == 0) && decide (t.sum % p = r) && decide (t.sum ≤ rmax)

private lemma sum_toFinset_eq_list_sum : ∀ (L : List ℕ), L.Nodup → ∑ x ∈ L.toFinset, x = L.sum
  | [], _ => by simp
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), List.sum_cons,
      sum_toFinset_eq_list_sum as hnd.2]

private lemma reps_of_okReps (p B rmax : ℕ) (L : List (List ℕ)) (h : okReps p B rmax L = true) :
    ∀ r < p, ∃ t : Finset ℕ, (∀ x ∈ t, x ∣ B) ∧ (∑ x ∈ t, x) % p = r ∧ ∑ x ∈ t, x ≤ rmax := by
  intro r hr
  simp only [okReps, List.all_eq_true, List.mem_range] at h
  have hr' := h r hr
  cases hget : L[r]? with
  | none => rw [hget] at hr'; simp at hr'
  | some t =>
    rw [hget] at hr'
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hr'
    refine ⟨t.toFinset, ?_, ?_, ?_⟩
    · intro x hx; exact Nat.dvd_of_mod_eq_zero (hr'.1.1.2 x (List.mem_toFinset.mp hx))
    · rw [sum_toFinset_eq_list_sum t hr'.1.1.1]; exact hr'.1.2
    · rw [sum_toFinset_eq_list_sum t hr'.1.1.1]; exact hr'.2

private def reps5 : List (List ℕ) := [[], [1], [7], [3], [1, 3]]
private def reps7 : List (List ℕ) := [[], [1], [1, 3, 5], [3], [1, 3], [5], [1, 5]]
private def repsP4 : List (List ℕ) := [[], [1], [3, 5, 7, 15, 25], [3], [1, 3], [5], [1, 5], [7], [3, 5], [1, 3, 5], [3, 7], [1, 3, 7], [5, 7], [1, 5, 7], [1, 5, 15, 21, 25], [3, 5, 7], [1, 3, 5, 7], [1, 3, 5, 15, 21, 25], [3, 15], [1, 3, 15], [5, 15], [1, 5, 15], [7, 15], [3, 5, 15], [1, 3, 5, 15], [3, 7, 15], [1, 3, 7, 15], [5, 7, 15], [1, 5, 7, 15], [3, 5, 21], [3, 5, 7, 15], [1, 3, 5, 7, 15], [1, 3, 7, 21], [5, 7, 21], [1, 5, 7, 21], [3, 7, 25], [3, 5, 7, 21], [1, 3, 5, 7, 21], [1, 5, 7, 25], [3, 15, 21], [1, 3, 15, 21], [5, 15, 21], [1, 5, 15, 21], [7, 15, 21], [3, 5, 15, 21], [1, 3, 5, 15, 21], [3, 7, 15, 21], [1, 3, 7, 15, 21], [5, 7, 15, 21], [1, 5, 7, 15, 21], [3, 7, 15, 25], [3, 5, 7, 15, 21], [1, 3, 5, 7, 15, 21]]

private theorem ok_reps5 : okReps 5 147 7 reps5 = true := by decide +kernel
private theorem ok_reps7 : okReps 7 75 9 reps7 = true := by decide +kernel
private theorem ok_repsP4 : okReps 53 3675 70 repsP4 = true := by decide +kernel

private lemma covered_mul_pow_res {p B rmax K hi : ℕ} (hp : 0 < p) (hBK : B ∣ K)
    (hB_lt : B < K) (hcop : ∀ b, b ∣ B → ¬ p ∣ b)
    (hreps : ∀ r < p, ∃ t : Finset ℕ, (∀ x ∈ t, x ∣ B) ∧ (∑ x ∈ t, x) % p = r ∧ ∑ x ∈ t, x ≤ rmax)
    (hcov : IntervalCovered K.properDivisors 18 hi)
    (hstep : 18 * p + rmax ≤ hi + 1) :
    ∀ a : ℕ, IntervalCovered (K * p ^ a).properDivisors 18 (hi * p ^ a)
  | 0 => by simpa using hcov
  | a + 1 => by
    have ih := covered_mul_pow_res hp hBK hB_lt hcop hreps hcov hstep a
    have hp_pos : 1 ≤ p ^ a := pow_pos hp a
    have hstep' : 18 * p + rmax ≤ hi * p ^ a + 1 :=
      le_trans hstep (Nat.add_le_add_right (Nat.le_mul_of_pos_right hi hp_pos) 1)
    have hBK' : B ∣ K * p ^ a := dvd_mul_of_dvd_left hBK _
    have hBlt' : B < K * p ^ a * p := lt_of_lt_of_le hB_lt
      (le_trans (Nat.le_mul_of_pos_right K hp_pos) (Nat.le_mul_of_pos_right _ hp))
    have hres := covered_mul_prime_res hp hBK' hBlt' hcop hreps ih hstep'
    simpa [pow_succ, mul_assoc] using hres

private lemma covered_M_full {e5 e7 ep4 : ℕ} (he5 : 2 ≤ e5) (he7 : 2 ≤ e7) (hep4 : 1 ≤ ep4) :
    ∃ hi0 : ℕ, IntervalCovered (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4).properDivisors 18 hi0 ∧
      20 * hi0 ≥ 19 * (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4) ∧ 186879 ≤ hi0 := by
  have hc5 : ∀ b, b ∣ 147 → ¬ 5 ∣ b := fun b hb hd =>
    (by decide : ¬ 5 ∣ 147) (dvd_trans hd hb)
  have hc7 : ∀ b, b ∣ 75 → ¬ 7 ∣ b := fun b hb hd =>
    (by decide : ¬ 7 ∣ 75) (dvd_trans hd hb)
  have hcp4 : ∀ b, b ∣ 3675 → ¬ 53 ∣ b := fun b hb hd =>
    (by decide : ¬ 53 ∣ 3675) (dvd_trans hd hb)
  have h1 := covered_mul_pow_res (by norm_num : 0 < 5) (by decide : 147 ∣ M0) (by decide : 147 < M0) hc5
    (reps_of_okReps 5 147 7 reps5 ok_reps5) base_covered (by decide) (e5 - 2)
  have h2 := covered_mul_pow_res (by norm_num : 0 < 7)
    (dvd_mul_of_dvd_left (by decide : 75 ∣ M0) _)
    (lt_of_lt_of_le (by decide : 75 < M0) (Nat.le_mul_of_pos_right M0 (pow_pos (by norm_num) _))) hc7
    (reps_of_okReps 7 75 9 reps7 ok_reps7) h1
    (le_trans (by decide : 18 * 7 + 9 ≤ 186879 + 1)
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)) 1)) (e7 - 2)
  have h3 := covered_mul_pow_res (by norm_num : 0 < 53)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3675 ∣ M0) _) _)
    (lt_of_lt_of_le (by decide : 3675 < M0)
      (le_trans (Nat.le_mul_of_pos_right M0 (pow_pos (by norm_num) _))
        (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)))) hcp4
    (reps_of_okReps 53 3675 70 repsP4 ok_repsP4) h2
    (le_trans (by decide : 18 * 53 + 70 ≤ 186879 + 1)
      (Nat.add_le_add_right (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
        (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))) 1)) (ep4 - 1)
  have hM_eq : M0 * 5 ^ (e5 - 2) * 7 ^ (e7 - 2) * 53 ^ (ep4 - 1) =
      3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 := by
    have p5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have p7 : 7 ^ 2 * 7 ^ (e7 - 2) = 7 ^ e7 := by rw [← pow_add, show 2 + (e7 - 2) = e7 by omega]
    have pp : 53 ^ 1 * 53 ^ (ep4 - 1) = 53 ^ ep4 := by rw [← pow_add, show 1 + (ep4 - 1) = ep4 by omega]
    calc M0 * 5 ^ (e5 - 2) * 7 ^ (e7 - 2) * 53 ^ (ep4 - 1)
        = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (7 ^ 2 * 7 ^ (e7 - 2)) * (53 ^ 1 * 53 ^ (ep4 - 1)) := by
            unfold M0; ring
      _ = 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 := by rw [p5, p7, pp]
  refine ⟨186879 * 5 ^ (e5 - 2) * 7 ^ (e7 - 2) * 53 ^ (ep4 - 1), hM_eq ▸ h3, ?_, ?_⟩
  · rw [← hM_eq]
    have hbase : 19 * M0 ≤ 20 * 186879 := by unfold M0; norm_num
    have hmul := Nat.mul_le_mul_right (5 ^ (e5 - 2) * 7 ^ (e7 - 2) * 53 ^ (ep4 - 1)) hbase
    linarith
  · exact le_trans (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
      (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)))
      (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))


private lemma covered_mul_prime_pow_step {K hi q : ℕ}
    (hcov : IntervalCovered K.properDivisors 18 hi)
    (hq : q.Prime) (hcop : q.Coprime K)
    (hstep : 18 * q + 18 ≤ hi + 1) :
    ∀ e : ℕ, 1 ≤ e →
      ∃ hi' : ℕ, IntervalCovered (K * q ^ e).properDivisors 18 hi' ∧
        hi * q ^ e ≤ hi' := by
  have hKpos : 0 < K := by
    by_contra h0; have : K = 0 := by omega
    subst this; simp at hcop; exact hq.ne_one hcop
  -- Prove stronger: for all j, IntervalCovered (K * q ^ j).properDivisors 18 (hi * sigmaPE q j)
  have hgen : ∀ j : ℕ, IntervalCovered (K * q ^ j).properDivisors 18 (hi * sigmaPE q j) := by
    intro j
    induction j with
    | zero => simpa [sigmaPE] using hcov
    | succ j ih =>
      set hj := hi * sigmaPE q j
      set Q := q ^ (j + 1)
      have hQpos : 0 < Q := pow_pos hq.pos (j + 1)
      have hdisj : ∀ (t1 t2 : Finset ℕ), t1 ⊆ (K * q ^ j).properDivisors →
          Disjoint t1 (t2.image (Q * ·)) := by
        intro t1 t2 ht1
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        have hdvd := (Nat.mem_properDivisors.mp (ht1 hx1)).1
        have h1 : Q ∣ K * q ^ j := dvd_trans (dvd_mul_right Q y) hdvd
        have hcopQ : Q.Coprime K := hcop.pow_left (j + 1)
        have h2 : Q ∣ q ^ j := hcopQ.dvd_of_dvd_mul_left h1
        have hle := Nat.le_of_dvd (pow_pos hq.pos j) h2
        have hlt : q ^ j < q ^ (j + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self j)
        exact not_lt_of_ge hle hlt
      intro s hs18 hshi
      have hsig_eq : hi * sigmaPE q (j + 1) = hj + hi * Q := by
        simp only [sigmaPE, hj, Q]; ring
      rw [hsig_eq] at hshi
      by_cases hs : s ≤ hj
      · obtain ⟨t, ht, hsum⟩ := ih s hs18 hs
        refine ⟨t, fun x hx => ?_, hsum⟩
        have hx' := Nat.mem_properDivisors.mp (ht hx)
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans hx'.1 (by rw [show K * q ^ (j + 1) = K * q ^ j * q by rw [pow_succ]; ring]; exact dvd_mul_right _ _),
           lt_of_lt_of_le hx'.2 (by rw [show K * q ^ (j + 1) = K * q ^ j * q by rw [pow_succ]; ring]; exact Nat.le_mul_of_pos_right _ hq.pos)⟩
      · have hhi_ge_q : 18 * q + 17 ≤ hi := by omega
        have hqpow_ge : 1 ≤ q ^ j := pow_pos hq.pos j
        have hstepQ : 18 * Q + 18 ≤ hj + 1 := by
          have h1 : hi * q ^ j ≤ hj := Nat.mul_le_mul_left hi (sigmaPE_ge_pow q j)
          have h2 : (18 * q + 17) * q ^ j ≤ hi * q ^ j := Nat.mul_le_mul_right _ hhi_ge_q
          have h3 : 18 * q * q ^ j = 18 * Q := by simp only [Q, pow_succ]; ring
          have h4 : (18 * q + 17) * q ^ j = 18 * q * q ^ j + 17 * q ^ j := add_mul _ _ _
          rw [h4, h3] at h2
          have h5 : 17 ≤ 17 * q ^ j := Nat.le_mul_of_pos_right 17 hqpow_ge
          omega
        let k := min hi ((s - 18) / Q)
        let r := s - Q * k
        have hk_lo : 18 ≤ k := by
          dsimp [k]; apply le_min
          · have := hq.two_le; omega
          · rw [Nat.le_div_iff_mul_le hQpos]; omega
        have hk_hi : k ≤ hi := min_le_left _ _
        have hdm := Nat.div_add_mod (s - 18) Q
        have hml := Nat.mod_lt (s - 18) hQpos
        have hr_lo : 18 ≤ r := by
          dsimp [k, r]
          by_cases hc : hi ≤ (s - 18) / Q
          · rw [min_eq_left hc]
            have : Q * hi ≤ s - 18 := by linarith [(Nat.le_div_iff_mul_le hQpos).mp hc]
            omega
          · rw [min_eq_right (le_of_not_ge hc)]; omega
        have hr_hi : r ≤ hj := by
          dsimp [k, r]
          by_cases hc : hi ≤ (s - 18) / Q
          · rw [min_eq_left hc]
            have hle : Q * hi ≤ s - 18 := by linarith [(Nat.le_div_iff_mul_le hQpos).mp hc]
            have : hi * Q = Q * hi := mul_comm hi Q
            omega
          · rw [min_eq_right (le_of_not_ge hc)]
            have hQ_hj : Q + 17 ≤ hj := by nlinarith
            omega
        have hqr : Q * k + r = s := by
          dsimp [k, r]
          by_cases hc : hi ≤ (s - 18) / Q
          · rw [min_eq_left hc]
            have : Q * hi ≤ s - 18 := by linarith [(Nat.le_div_iff_mul_le hQpos).mp hc]
            omega
          · rw [min_eq_right (le_of_not_ge hc)]; omega
        obtain ⟨t1, ht1, hs1⟩ := ih r hr_lo hr_hi
        obtain ⟨t2, ht2, hs2⟩ := hcov k hk_lo hk_hi
        refine ⟨t1 ∪ t2.image (Q * ·), ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_image] at hx
          rcases hx with hx1 | ⟨y, hy, rfl⟩
          · have hx' := Nat.mem_properDivisors.mp (ht1 hx1)
            exact Nat.mem_properDivisors.mpr
              ⟨dvd_trans hx'.1 (by rw [show K * q ^ (j + 1) = K * q ^ j * q by rw [pow_succ]; ring]; exact dvd_mul_right _ _),
               lt_of_lt_of_le hx'.2 (by rw [show K * q ^ (j + 1) = K * q ^ j * q by rw [pow_succ]; ring]; exact Nat.le_mul_of_pos_right _ hq.pos)⟩
          · have hy' := Nat.mem_properDivisors.mp (ht2 hy)
            exact Nat.mem_properDivisors.mpr
              ⟨by rw [show K * q ^ (j + 1) = Q * K by simp only [Q]; ring]
                  exact mul_dvd_mul_left Q hy'.1,
               by rw [show K * q ^ (j + 1) = Q * K by simp only [Q]; ring]
                  exact Nat.mul_lt_mul_of_pos_left hy'.2 hQpos⟩
        · rw [Finset.sum_union (hdisj t1 t2 ht1), hs1, Finset.sum_image]
          · have hqs : ∑ x ∈ t2, Q * x = Q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id Q).symm
            rw [hqs, hs2]; omega
          · intro a _ b _ hab; exact mul_left_cancel₀ (by omega) hab
  intro e _
  exact ⟨hi * sigmaPE q e, hgen e, Nat.mul_le_mul_left hi (sigmaPE_ge_pow q e)⟩

private lemma q1_le_999 {e5 e7 ep4 q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hq1 : 55 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3) (hq4 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hab : 2 * (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
      4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) :
    q1 ≤ 999 := by
  by_contra hbig
  have hq1_1000 : 1000 ≤ q1 := by omega
  have r5 : sigmaPE 5 e5 * 4 < 5 ^ e5 * 5 := by
    have := sigmaPE_mul_sub_lt (p := 5) (by norm_num) e5; simpa [pow_succ] using this
  have r7 : sigmaPE 7 e7 * 6 < 7 ^ e7 * 7 := by
    have := sigmaPE_mul_sub_lt (p := 7) (by norm_num) e7; simpa [pow_succ] using this
  have rp4 : sigmaPE 53 ep4 * (53 - 1) < 53 ^ ep4 * 53 := by
    have := sigmaPE_mul_sub_lt (p := 53) (by norm_num) ep4; simpa [pow_succ] using this
  have rq1 : sigmaPE q1 e1 * 999 < q1 ^ e1 * 1000 :=
    sigmaPE_mul_sub_lt_of_le (b := 1000) (by norm_num) hq1_1000 e1
  have rq2 : sigmaPE q2 e2 * 999 < q2 ^ e2 * 1000 :=
    sigmaPE_mul_sub_lt_of_le (b := 1000) (by norm_num) (by omega) e2
  have rq3 : sigmaPE q3 e3 * 999 < q3 ^ e3 * 1000 :=
    sigmaPE_mul_sub_lt_of_le (b := 1000) (by norm_num) (by omega) e3
  have rq4 : sigmaPE q4 e4 * 999 < q4 ^ e4 * 1000 :=
    sigmaPE_mul_sub_lt_of_le (b := 1000) (by norm_num) (by omega) e4
  have hprod : (4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) *
      (4 * 6 * (53 - 1) * 999 ^ 4) <
      (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
      (2 * (4 * 6 * (53 - 1) * 999 ^ 4)) := by
    have hmul : (sigmaPE 5 e5 * 4) * (sigmaPE 7 e7 * 6) * (sigmaPE 53 ep4 * (53 - 1)) *
        (sigmaPE q1 e1 * 999) * (sigmaPE q2 e2 * 999) * (sigmaPE q3 e3 * 999) * (sigmaPE q4 e4 * 999) <
        (5 ^ e5 * 5) * (7 ^ e7 * 7) * (53 ^ ep4 * 53) *
        (q1 ^ e1 * 1000) * (q2 ^ e2 * 1000) * (q3 ^ e3 * 1000) * (q4 ^ e4 * 1000) := by
      have p5 : 0 < 5 ^ e5 * 5 := Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num)
      have p7 : 0 < 7 ^ e7 * 7 := Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num)
      have pp : 0 < 53 ^ ep4 * 53 := Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num)
      have pq1 : 0 < q1 ^ e1 * 1000 := Nat.mul_pos (pow_pos (by omega : 0 < q1) _) (by norm_num)
      have pq2 : 0 < q2 ^ e2 * 1000 := Nat.mul_pos (pow_pos (by omega : 0 < q2) _) (by norm_num)
      have pq3 : 0 < q3 ^ e3 * 1000 := Nat.mul_pos (pow_pos (by omega : 0 < q3) _) (by norm_num)
      have m1 := Nat.mul_lt_mul_of_le_of_lt r5.le r7 p5
      have m2 := Nat.mul_lt_mul_of_le_of_lt m1.le rp4 (Nat.mul_pos p5 p7)
      have m3 := Nat.mul_lt_mul_of_le_of_lt m2.le rq1 (Nat.mul_pos (Nat.mul_pos p5 p7) pp)
      have m4 := Nat.mul_lt_mul_of_le_of_lt m3.le rq2 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p5 p7) pp) pq1)
      have m5 := Nat.mul_lt_mul_of_le_of_lt m4.le rq3 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p5 p7) pp) pq1) pq2)
      exact Nat.mul_lt_mul_of_le_of_lt m5.le rq4 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p5 p7) pp) pq1) pq2) pq3)
    have hconst : 4 * 5 * 7 * 53 * 1000 ^ 4 ≤ 3 * (2 * (4 * 6 * (53 - 1) * 999 ^ 4)) := by
      norm_num
    calc (4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) *
          (4 * 6 * (53 - 1) * 999 ^ 4)
        = 4 * ((sigmaPE 5 e5 * 4) * (sigmaPE 7 e7 * 6) * (sigmaPE 53 ep4 * (53 - 1)) *
          (sigmaPE q1 e1 * 999) * (sigmaPE q2 e2 * 999) * (sigmaPE q3 e3 * 999) * (sigmaPE q4 e4 * 999)) := by ring
      _ < 4 * ((5 ^ e5 * 5) * (7 ^ e7 * 7) * (53 ^ ep4 * 53) *
          (q1 ^ e1 * 1000) * (q2 ^ e2 * 1000) * (q3 ^ e3 * 1000) * (q4 ^ e4 * 1000)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by norm_num)
      _ = (5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
          (4 * 5 * 7 * 53 * 1000 ^ 4) := by ring
      _ ≤ (5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
          (3 * (2 * (4 * 6 * (53 - 1) * 999 ^ 4))) := Nat.mul_le_mul_left _ hconst
      _ = (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
          (2 * (4 * 6 * (53 - 1) * 999 ^ 4)) := by ring
  have hpos : 0 < 4 * 6 * (53 - 1) * 999 ^ 4 := by norm_num
  have hge : (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
      (2 * (4 * 6 * (53 - 1) * 999 ^ 4)) <
      (4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) *
      (4 * 6 * (53 - 1) * 999 ^ 4) := by
    rw [← mul_assoc, mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_right hab hpos
  exact lt_irrefl _ (lt_trans hprod hge)

private lemma big_q4_coeff (e hi3 m : ℕ)
    (hm_min : 1000000 ≤ m) (hhi_lo : 19 * m ≤ 20 * hi3) (hhi_le : hi3 < e)
    (hq4_lo : m ≤ 19 * q4) (he_up : e + 2 * q4 + 2 ≤ 2 * m) :
    ∃ c ∈ ([1, 3, 5, 7, 9, 11, 13, 15, 16, 18, 19, 21] : List ℕ),
      18 ≤ e - c * q4 ∧ e - c * q4 ≤ hi3 := by
  by_cases h1 : e ≤ hi3 + q4
  · refine ⟨1, by decide, ?_, by omega⟩
    have : 2 * q4 ≤ 2 * m - hi3 - 2 := by omega
    omega
  by_cases h3 : e ≤ hi3 + 3 * q4
  · exact ⟨3, by decide, by omega, by omega⟩
  by_cases h5 : e ≤ hi3 + 5 * q4
  · exact ⟨5, by decide, by omega, by omega⟩
  by_cases h7 : e ≤ hi3 + 7 * q4
  · exact ⟨7, by decide, by omega, by omega⟩
  by_cases h9 : e ≤ hi3 + 9 * q4
  · exact ⟨9, by decide, by omega, by omega⟩
  by_cases h11 : e ≤ hi3 + 11 * q4
  · exact ⟨11, by decide, by omega, by omega⟩
  by_cases h13 : e ≤ hi3 + 13 * q4
  · exact ⟨13, by decide, by omega, by omega⟩
  by_cases h15 : e ≤ hi3 + 15 * q4
  · exact ⟨15, by decide, by omega, by omega⟩
  by_cases h16 : e ≤ hi3 + 16 * q4
  · exact ⟨16, by decide, by omega, by omega⟩
  by_cases h18 : e ≤ hi3 + 18 * q4
  · exact ⟨18, by decide, by omega, by omega⟩
  by_cases h19 : e ≤ hi3 + 19 * q4
  · exact ⟨19, by decide, by omega, by omega⟩
  · refine ⟨21, by decide, by omega, by omega⟩

private lemma coeff_subset_105 (c : ℕ)
    (hc : c ∈ ([1, 3, 5, 7, 9, 11, 13, 15, 16, 18, 19, 21] : List ℕ)) :
    ∃ t : Finset ℕ, (∀ x ∈ t, x ∣ 105) ∧ ∑ x ∈ t, x = c := by
  have h1 : ∀ x ∈ ({1, 3, 5, 7, 15} : Finset ℕ), x ∣ 105 := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{1}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]), by decide⟩
  · exact ⟨{3}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]), by decide⟩
  · exact ⟨{5}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]), by decide⟩
  · exact ⟨{7}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]), by decide⟩
  · exact ⟨{1, 3, 5}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{1, 3, 7}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{1, 5, 7}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{3, 5, 7}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{1, 3, 5, 7}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{3, 15}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{1, 3, 15}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩
  · exact ⟨{1, 5, 15}, fun x hx => h1 x (by simp_all [Finset.mem_insert, Finset.mem_singleton]; tauto), by decide⟩

private lemma big_q4_contra {m hi3 e q4 e4 : ℕ}
    (hm_min : M0 * 55 * (55 + 2) * (55 + 4) ≤ m) (hm_pos : 0 < m) (h105_dvd : 105 ∣ m)
    (hm_def2 : ∑ d ∈ m.divisors, d + 2 ≤ 2 * m)
    (hq4_p : q4.Prime) (c4 : q4.Coprime m) (he4 : 1 ≤ e4) (hn_lt : m * q4 ^ e4 < NB)
    (he_ge18 : 18 ≤ e) (hrat3 : 19 * m ≤ 20 * hi3)
    (hcov3 : IntervalCovered m.properDivisors 18 hi3)
    (hq4_sm : ¬ 18 * q4 + 18 ≤ hi3 + 1)
    (hdiv_eq : ∑ d ∈ (m * q4 ^ e4).divisors, d = 2 * (m * q4 ^ e4) + e)
    (hsig_eq : ∑ d ∈ (m * q4 ^ e4).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q4 e4)
    (hcontradict : ∀ t ⊆ (m * q4 ^ e4).properDivisors, ∑ x ∈ t, x = e → False) : False := by
  have hm_big : 1000000 ≤ m := le_trans (by unfold M0; norm_num) hm_min
  have hq4_ge_m : m ≤ 19 * q4 := by
    have hhi3_lt : hi3 ≤ 18 * q4 + 16 := by
      have := Nat.lt_of_not_ge hq4_sm; omega
    have h19m : 19 * m ≤ 360 * q4 + 320 := le_trans hrat3 (by omega)
    have hq4_320 : 320 ≤ q4 := by
      by_contra hlt
      have h1 : 19 * 1000000 ≤ 19 * m := Nat.mul_le_mul_left 19 hm_big
      have h2 : 360 * q4 + 320 ≤ 360 * 320 + 320 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 360 (Nat.le_of_not_ge hlt)) 320
      exact not_lt_of_ge (le_trans h1 h19m) (lt_of_le_of_lt h2 (by norm_num))
    have h361 : 19 * m ≤ 19 * (19 * q4) := le_trans h19m (by omega)
    exact Nat.le_of_mul_le_mul_left h361 (by norm_num)
  have he4_eq1 : e4 = 1 := by
    by_contra hne
    have h2 : 2 ≤ e4 := Nat.lt_of_le_of_ne he4 (Ne.symm hne)
    have hp : q4 ^ 2 ≤ q4 ^ e4 := Nat.pow_le_pow_right hq4_p.one_lt.le h2
    have hcube : m ^ 3 ≤ 361 * (m * q4 ^ e4) := by
      calc m ^ 3 = m * m * m := by ring
        _ ≤ m * (19 * q4) * (19 * q4) := Nat.mul_le_mul (Nat.mul_le_mul_left m hq4_ge_m) hq4_ge_m
        _ = 361 * (m * q4 ^ 2) := by ring
        _ ≤ 361 * (m * q4 ^ e4) := Nat.mul_le_mul_left 361 (Nat.mul_le_mul_left m hp)
    have hmb : 361 * NB ≤ (M0 * 55 * (55 + 2) * (55 + 4)) ^ 3 := by unfold NB M0; norm_num
    have hmc : (M0 * 55 * (55 + 2) * (55 + 4)) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm_min 3
    have hlt361 : 361 * (m * q4 ^ e4) < 361 * NB := Nat.mul_lt_mul_of_pos_left hn_lt (by norm_num)
    exact not_lt_of_ge (le_trans hmb (le_trans hmc hcube)) hlt361
  subst he4_eq1
  simp only [pow_one, sigmaPE, zero_add] at hdiv_eq hsig_eq hcontradict
  have he_up : e + 2 * q4 + 2 ≤ 2 * m := by
    have hm_le2 : ∑ d ∈ m.divisors, d ≤ 2 * m - 2 := Nat.le_sub_of_add_le hm_def2
    have hmul_le : (∑ d ∈ m.divisors, d) * (1 + q4) ≤ (2 * m - 2) * (1 + q4) :=
      Nat.mul_le_mul_right _ hm_le2
    have hlin : (2 * m - 2) * (1 + q4) + 2 * q4 + 2 = 2 * m * q4 + 2 * m := by
      have h2m_sub : 2 ≤ 2 * m := Nat.mul_le_mul_left 2 hm_pos
      have hle_sub : 2 * (1 + q4) ≤ 2 * m * (1 + q4) := Nat.mul_le_mul_right (1 + q4) h2m_sub
      rw [Nat.sub_mul, show (2 * m * (1 + q4) - 2 * (1 + q4)) + 2 * q4 + 2 =
          (2 * m * (1 + q4) - 2 * (1 + q4)) + 2 * (1 + q4) by ring, Nat.sub_add_cancel hle_sub]
      ring
    have heq_n : 2 * m * q4 + e = (∑ d ∈ m.divisors, d) * (1 + q4) := by
      rw [← hsig_eq, hdiv_eq]; ring
    have hle1 : 2 * m * q4 + e ≤ (2 * m - 2) * (1 + q4) := heq_n.le.trans hmul_le
    have hle2 : 2 * m * q4 + (e + 2 * q4 + 2) ≤ 2 * m * q4 + 2 * m := by
      calc 2 * m * q4 + (e + 2 * q4 + 2) = (2 * m * q4 + e) + 2 * q4 + 2 := by ring
        _ ≤ (2 * m - 2) * (1 + q4) + 2 * q4 + 2 := Nat.add_le_add_right (Nat.add_le_add_right hle1 _) _
        _ = 2 * m * q4 + 2 * m := hlin
    exact Nat.le_of_add_le_add_left hle2
  by_cases he_le3 : e ≤ hi3
  · obtain ⟨t, ht, hsum⟩ := hcov3 e he_ge18 he_le3
    refine hcontradict t (fun x hx => ?_) hsum
    have hx' := Nat.mem_properDivisors.mp (ht hx)
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left hx'.1 _,
       lt_of_lt_of_le hx'.2 (Nat.le_mul_of_pos_right m hq4_p.pos)⟩
  · obtain ⟨c, hc_mem, hlo_r, hhi_r⟩ := big_q4_coeff e hi3 m hm_big hrat3 (by omega) hq4_ge_m he_up
    obtain ⟨tc, htc_dvd, htc_sum⟩ := coeff_subset_105 c hc_mem
    obtain ⟨tr, htr_sub, htr_sum⟩ := hcov3 (e - c * q4) hlo_r hhi_r
    have hdisj : Disjoint tr (tc.image (q4 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      have hdvd := (Nat.mem_properDivisors.mp (htr_sub hx1)).1
      have hq_m : q4 ∣ m := dvd_trans (dvd_mul_right q4 y) hdvd
      have hq_1 : q4 ∣ 1 :=
        (Nat.coprime_iff_gcd_eq_one.mp c4) ▸ Nat.dvd_gcd (dvd_refl q4) hq_m
      exact hq4_p.not_dvd_one hq_1
    refine hcontradict (tr ∪ tc.image (q4 * ·)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with hx1 | ⟨y, hy, rfl⟩
      · have hx' := Nat.mem_properDivisors.mp (htr_sub hx1)
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_mul_of_dvd_left hx'.1 _,
           lt_of_lt_of_le hx'.2 (Nat.le_mul_of_pos_right m hq4_p.pos)⟩
      · have hy' := htc_dvd y hy
        have hylt : y < m := lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hy')
          (lt_of_lt_of_le (by norm_num : 105 < 1000000) hm_big)
        exact Nat.mem_properDivisors.mpr
          ⟨by rw [mul_comm m q4]; exact mul_dvd_mul_left q4 (dvd_trans hy' h105_dvd),
           by rw [mul_comm m q4]; exact Nat.mul_lt_mul_of_pos_left hylt hq4_p.pos⟩
    · rw [Finset.sum_union hdisj, htr_sum, Finset.sum_image]
      · have hqs : ∑ x ∈ tc, q4 * x = q4 * ∑ x ∈ tc, x := (Finset.mul_sum tc id q4).symm
        rw [hqs, htc_sum]
        have hmul : q4 * c = c * q4 := mul_comm q4 c
        have hle_cq : c * q4 ≤ e := by omega
        omega
      · intro a _ b _ hab; exact mul_left_cancel₀ (by omega) hab

private lemma contradict_weird_main (e5 e7 ep4 q1 q2 q3 q4 e1 e2 e3 e4 : ℕ)
    (he5 : 2 ≤ e5) (he7 : 2 ≤ e7) (hep4 : 1 ≤ ep4)
    (hq1_lo : 55 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < NB)
    (hn_weird : (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ d ∈ (3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors,
      d.Deficient) : False := by
  set M := 3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4
  set m := M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
  set n := m * q4 ^ e4
  have hM_ge : M0 ≤ M := by
    have h5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
    have h7 : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by norm_num) he7
    have hp : 53 ^ 1 ≤ 53 ^ ep4 := Nat.pow_le_pow_right (by norm_num) hep4
    have hM0_eq : M0 = 3 * 5 ^ 2 * 7 ^ 2 * 53 ^ 1 := by decide
    rw [hM0_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h7) hp
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide : 0 < M0) hM_ge
  have hm_pos : 0 < m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos (pow_pos hq1_p.pos _)) (pow_pos hq2_p.pos _)) (pow_pos hq3_p.pos _)
  have hpw : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3), (q4, e4)] :
      List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by norm_num, by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩,
      by linarith, trivial, List.Pairwise.nil⟩
  have hpr : ∀ x ∈ ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3), (q4, e4)] :
      List (ℕ × ℕ)), x.1.Prime := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact hq1_p
    · exact hq2_p
    · exact hq3_p
    · exact hq4_p
  have hsig_n : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    have := sum_divisors_eq_prod_sigmaPE
      [(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3), (q4, e4)] hpr hpw
    have heq_p : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3), (q4, e4)].map
        fun ((p, e) : ℕ × ℕ) => p ^ e).prod = n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, n, m, M]; ring
    have heq_s : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3), (q4, e4)].map
        fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod =
        4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        show sigmaPE 3 1 = 4 by decide]; ring
    rw [heq_p, heq_s] at this; exact this
  have hsig_m : ∑ d ∈ m.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    have := sum_divisors_eq_prod_sigmaPE
      [(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3)]
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> [norm_num; norm_num; norm_num; norm_num; exact hq1_p; exact hq2_p; exact hq3_p])
      (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true];
          exact ⟨⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith⟩,
            ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith⟩,
            ⟨by norm_num, by linarith, by linarith, by linarith⟩,
            ⟨by linarith, by linarith, by linarith⟩,
            ⟨by linarith, by linarith⟩,
            by linarith, trivial, List.Pairwise.nil⟩)
    have heq_p : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3)].map
        fun ((p, e) : ℕ × ℕ) => p ^ e).prod = m := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, m, M]; ring
    have heq_s : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2), (q3, e3)].map
        fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod =
        4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        show sigmaPE 3 1 = 4 by decide]; ring
    rw [heq_p, heq_s] at this; exact this
  have hodd_n : Odd n := by
    have o3 : Odd 3 := ⟨1, by norm_num⟩
    have o5 : Odd (5 ^ e5) := (show Odd 5 from ⟨2, by norm_num⟩).pow
    have o7 : Odd (7 ^ e7) := (show Odd 7 from ⟨3, by norm_num⟩).pow
    have op4 : Odd (53 ^ ep4) := (show Odd 53 from ⟨26, by norm_num⟩).pow
    exact (((((((o3.mul o5).mul o7).mul op4).mul ho1.pow).mul ho2.pow).mul ho3.pow).mul ho4.pow)
  have hprop_add : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
  set e := (∑ d ∈ n.properDivisors, d) - n
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + e := by omega
  have he_pos : 0 < e := by omega
  have hdiv_eq : ∑ d ∈ n.divisors, d = 2 * n + e := by omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right 4 _) _) _) _) _) _) _
  have he_mod4 : e % 4 = 2 := by
    obtain ⟨k, hk⟩ := hodd_n; obtain ⟨c, hc⟩ := h4_sig; omega
  have hcontradict : ∀ t : Finset ℕ, t ⊆ n.properDivisors → ∑ x ∈ t, x = e → False := by
    intro t ht hsum
    have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
      have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht
      rw [hsum, hprop_eq] at hs; omega
    exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩
  have hM_dvd_n : M ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _
  have hM_le_n : M ≤ n := by
    have : 1 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq1_p.pos _) (pow_pos hq2_p.pos _)) (pow_pos hq3_p.pos _)) (pow_pos hq4_p.pos _)
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_left M this
      _ = n := by simp only [n, m]; ring
  -- Small e: 6, 10 from (1, 3, 5, 7); 2, 14 from DFS
  by_cases he6 : e = 6
  · refine hcontradict {1, 5} ?_ (by rw [he6]; decide)
    intro x hx
    have hxd : x ∣ M0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
    have hM0_dvd_M : M0 ∣ M := by
      have p5 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5
      have p7 : 7 ^ 2 ∣ 7 ^ e7 := Nat.pow_dvd_pow 7 he7
      have pp : 53 ^ 1 ∣ 53 ^ ep4 := Nat.pow_dvd_pow 53 hep4
      unfold M0 M; exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl 3) p5) p7) pp
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxd (dvd_trans hM0_dvd_M hM_dvd_n),
      lt_of_lt_of_le (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> decide : x < M0) (le_trans hM_ge hM_le_n)⟩
  by_cases he10 : e = 10
  · refine hcontradict {3, 7} ?_ (by rw [he10]; decide)
    intro x hx
    have hxd : x ∣ M0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
    have hM0_dvd_M : M0 ∣ M := by
      have p5 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5
      have p7 : 7 ^ 2 ∣ 7 ^ e7 := Nat.pow_dvd_pow 7 he7
      have pp : 53 ^ 1 ∣ 53 ^ ep4 := Nat.pow_dvd_pow 53 hep4
      unfold M0 M; exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl 3) p5) p7) pp
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxd (dvd_trans hM0_dvd_M hM_dvd_n),
      lt_of_lt_of_le (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> decide : x < M0) (le_trans hM_ge hM_le_n)⟩
  -- Helper: prefix deficiency for Sol
  have hdef_of_prop : ∀ {u s : ℕ}, (∑ d ∈ u.divisors, d = s) → u ∈ n.properDivisors → s < 2 * u := by
    intro u s hsu hu
    have hd := hdef u hu
    rw [Nat.Deficient] at hd
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  have hM_def_s : 4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 < 2 * M := by
    refine hdef_of_prop ?_ (Nat.mem_properDivisors.mpr ⟨hM_dvd_n, ?_⟩)
    · have := sum_divisors_eq_prod_sigmaPE [(3, 1), (5, e5), (7, e7), (53, ep4)]
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
        (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              List.Pairwise.nil, forall_eq_or_imp, forall_eq, and_true]; norm_num)
      have hp : ([(3, 1), (5, e5), (7, e7), (53, ep4)].map fun ((p, e) : ℕ × ℕ) => p ^ e).prod = M := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, M]; ring
      have hs : ([(3, 1), (5, e5), (7, e7), (53, ep4)].map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod =
          4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          show sigmaPE 3 1 = 4 by decide]; ring
      rw [hp, hs] at this; exact this
    · have hgt : 1 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
        have : 1 < q1 ^ e1 := lt_of_lt_of_le hq1_p.one_lt (Nat.le_self_pow (by omega) q1)
        have h234 : 1 ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.mul_pos (Nat.mul_pos (pow_pos hq2_p.pos _) (pow_pos hq3_p.pos _)) (pow_pos hq4_p.pos _)
        have hmul_assoc : q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 = q1 ^ e1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
        rw [hmul_assoc]
        exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ h234)
      calc M = M * 1 := (mul_one M).symm
        _ < M * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_lt_mul_of_pos_left hgt hM_pos
        _ = n := by simp only [n, m]; ring
  by_cases he214 : e = 2 ∨ e = 14
  · have hD_mem : e ∈ Ds := by simp only [Ds, List.mem_cons, List.not_mem_nil, or_false]; exact he214
    have hdef_1 : 4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 * sigmaPE q1 e1 <
        2 * (M * q1 ^ e1) := by
      refine hdef_of_prop ?_ (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_right _ _) _) _, ?_⟩)
      · have := sum_divisors_eq_prod_sigmaPE [(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1)]
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> [norm_num; norm_num; norm_num; norm_num; exact hq1_p])
          (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true];
              exact ⟨⟨by norm_num, by norm_num, by norm_num, by linarith⟩,
                ⟨by norm_num, by norm_num, by linarith⟩,
                ⟨by norm_num, by linarith⟩,
                by linarith, trivial, List.Pairwise.nil⟩)
        have hp : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1)].map fun ((p, e) : ℕ × ℕ) => p ^ e).prod =
            M * q1 ^ e1 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, M]; ring
        have hs : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1)].map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod =
            4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 * sigmaPE q1 e1 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            show sigmaPE 3 1 = 4 by decide]; ring
        rw [hp, hs] at this; exact this
      · have hgt : 1 < q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
          have : 1 < q2 ^ e2 := lt_of_lt_of_le hq2_p.one_lt (Nat.le_self_pow (by omega) q2)
          have h34 : 1 ≤ q3 ^ e3 * q4 ^ e4 := Nat.mul_pos (pow_pos hq3_p.pos _) (pow_pos hq4_p.pos _)
          rw [mul_assoc]
          exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ h34)
        calc M * q1 ^ e1 = M * q1 ^ e1 * 1 := (mul_one _).symm
          _ < M * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_lt_mul_of_pos_left hgt (Nat.mul_pos hM_pos (pow_pos hq1_p.pos _))
          _ = n := by simp only [n, m]; ring
    have hdef_2 : 4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 * sigmaPE q1 e1 * sigmaPE q2 e2 <
        2 * (M * q1 ^ e1 * q2 ^ e2) := by
      refine hdef_of_prop ?_ (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩)
      · have := sum_divisors_eq_prod_sigmaPE [(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2)]
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> [norm_num; norm_num; norm_num; norm_num; exact hq1_p; exact hq2_p])
          (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true];
              exact ⟨⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩,
                ⟨by norm_num, by norm_num, by linarith, by linarith⟩,
                ⟨by norm_num, by linarith, by linarith⟩,
                ⟨by linarith, by linarith⟩,
                by linarith, trivial, List.Pairwise.nil⟩)
        have hp : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2)].map fun ((p, e) : ℕ × ℕ) => p ^ e).prod =
            M * q1 ^ e1 * q2 ^ e2 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, M]; ring
        have hs : ([(3, 1), (5, e5), (7, e7), (53, ep4), (q1, e1), (q2, e2)].map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod =
            4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 * sigmaPE q1 e1 * sigmaPE q2 e2 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            show sigmaPE 3 1 = 4 by decide]; ring
        rw [hp, hs] at this; exact this
      · have hgt : 1 < q3 ^ e3 * q4 ^ e4 := by
          have : 1 < q3 ^ e3 := lt_of_lt_of_le hq3_p.one_lt (Nat.le_self_pow (by omega) q3)
          have h4 : 1 ≤ q4 ^ e4 := pow_pos hq4_p.pos _
          exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ h4)
        calc M * q1 ^ e1 * q2 ^ e2 = M * q1 ^ e1 * q2 ^ e2 * 1 := (mul_one _).symm
          _ < M * q1 ^ e1 * q2 ^ e2 * (q3 ^ e3 * q4 ^ e4) := Nat.mul_lt_mul_of_pos_left hgt (Nat.mul_pos (Nat.mul_pos hM_pos (pow_pos hq1_p.pos _)) (pow_pos hq2_p.pos _))
          _ = n := by simp only [n, m]; ring
    have hdef_3 : 4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4 *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * m := by
      refine hdef_of_prop hsig_m (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, ?_⟩)
      have hgt : 1 < q4 ^ e4 := lt_of_lt_of_le hq4_p.one_lt (Nat.le_self_pow (by omega) q4)
      calc m = m * 1 := (mul_one m).symm
        _ < m * q4 ^ e4 := Nat.mul_lt_mul_of_pos_left hgt hm_pos
    have hsol : Sol e M (4 * sigmaPE 5 e5 * sigmaPE 7 e7 * sigmaPE 53 ep4) 55
        [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] := by
      refine ⟨hq1_lo, hq1_p, ho1, he1, fun _ => hdef_1,
        hq2_lo, hq2_p, ho2, he2, fun _ => hdef_2,
        hq3_lo, hq3_p, ho3, he3, fun _ => hdef_3,
        hq4_lo, hq4_p, ho4, he4, fun h => absurd rfl h,
        ?_, hn_lt⟩
      rw [← hsig_n, hdiv_eq]
    exact no_small_D hD_mem he5 he7 hep4 rfl hM_def_s hsol
  -- Now e >= 18!
  have he_ge18 : 18 ≤ e := by omega
  have hq1_le : q1 ≤ 999 := q1_le_999 hq1_lo hq2_lo hq3_lo hq4_lo he1 he2 he3 he4 (by rw [← hsig_n, hdiv_eq]; simp only [n, m, M]; omega)
  have hq2_le : q2 ≤ 45363 := by
    by_contra h
    have h1 : M0 * 55 * (45363 + 1) ^ 3 ≤ n := by
      have : M0 ≤ M := hM_ge
      have : 55 ≤ q1 ^ e1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
      have : 45363 + 1 ≤ q2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) q2)
      have : 45363 + 1 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) q3)
      have : 45363 + 1 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) q4)
      calc M0 * 55 * (45363 + 1) ^ 3
          = M0 * 55 * (45363 + 1) * (45363 + 1) * (45363 + 1) := by ring
        _ ≤ M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by gcongr
    have hb : NB ≤ M0 * 55 * (45363 + 1) ^ 3 := by decide +kernel
    omega
  have hq3_le : q3 ≤ 1279720 := by
    by_contra h
    have h1 : M0 * 55 * (55 + 2) * (1279720 + 1) ^ 2 ≤ n := by
      have : M0 ≤ M := hM_ge
      have : 55 ≤ q1 ^ e1 := le_trans hq1_lo (Nat.le_self_pow (by omega) q1)
      have : 55 + 2 ≤ q2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) q2)
      have : 1279720 + 1 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) q3)
      have : 1279720 + 1 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) q4)
      calc M0 * 55 * (55 + 2) * (1279720 + 1) ^ 2
          = M0 * 55 * (55 + 2) * (1279720 + 1) * (1279720 + 1) := by ring
        _ ≤ M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by gcongr
    have hb : NB ≤ M0 * 55 * (55 + 2) * (1279720 + 1) ^ 2 := by decide +kernel
    omega
  -- Coprimality helpers
  have hcM : ∀ q, q.Prime → 53 < q → q.Coprime M := by
    intro q hq hgt
    have c3 := coprime_prime_pow_pow_of_lt (a := 1) (b := 1) (by norm_num : (3 : ℕ).Prime) hq (by omega)
    have c5 := coprime_prime_pow_pow_of_lt (a := 1) (b := e5) (by norm_num : (5 : ℕ).Prime) hq (by omega)
    have c7 := coprime_prime_pow_pow_of_lt (a := 1) (b := e7) (by norm_num : (7 : ℕ).Prime) hq (by omega)
    have cp := coprime_prime_pow_pow_of_lt (a := 1) (b := ep4) (by norm_num : (53 : ℕ).Prime) hq hgt
    simp only [pow_one] at c3 c5 c7 cp
    exact ((c3.mul_right c5).mul_right c7).mul_right cp
  have c1 : q1.Coprime M := hcM q1 hq1_p (by omega)
  have c2 : q2.Coprime (M * q1 ^ e1) :=
    (hcM q2 hq2_p (by omega)).mul_right (by simpa using coprime_prime_pow_pow_of_lt (a := 1) (b := e1) hq1_p hq2_p (by omega))
  have c3 : q3.Coprime (M * q1 ^ e1 * q2 ^ e2) :=
    ((hcM q3 hq3_p (by omega)).mul_right (by simpa using coprime_prime_pow_pow_of_lt (a := 1) (b := e1) hq1_p hq3_p (by omega))).mul_right
      (by simpa using coprime_prime_pow_pow_of_lt (a := 1) (b := e2) hq2_p hq3_p (by omega))
  have c4 : q4.Coprime m :=
    (((hcM q4 hq4_p (by omega)).mul_right (by simpa using coprime_prime_pow_pow_of_lt (a := 1) (b := e1) hq1_p hq4_p (by omega))).mul_right
      (by simpa using coprime_prime_pow_pow_of_lt (a := 1) (b := e2) hq2_p hq4_p (by omega))).mul_right
      (by simpa using coprime_prime_pow_pow_of_lt (a := 1) (b := e3) hq3_p hq4_p (by omega))
  obtain ⟨hi0, hcov0, hrat0, hhi0_ge⟩ := covered_M_full he5 he7 hep4
  obtain ⟨hi1, hcov1, hhi1⟩ := covered_mul_prime_pow_step hcov0 hq1_p c1 (by omega) e1 he1
  obtain ⟨hi2, hcov2, hhi2⟩ := covered_mul_prime_pow_step hcov1 hq2_p c2 (by
    have : 186879 * 55 ≤ hi1 := le_trans (Nat.mul_le_mul hhi0_ge (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))) hhi1
    have : 18 * 45363 + 18 ≤ 186879 * 55 + 1 := by decide +kernel
    omega) e2 he2
  obtain ⟨hi3, hcov3, hhi3⟩ := covered_mul_prime_pow_step hcov2 hq3_p c3 (by
    have h1' : 186879 * 55 ≤ hi1 := le_trans (Nat.mul_le_mul hhi0_ge (le_trans hq1_lo (Nat.le_self_pow (by omega) q1))) hhi1
    have h2' : 186879 * 55 * (55 + 2) ≤ hi2 :=
      le_trans (Nat.mul_le_mul h1' (le_trans (by omega : 55 + 2 ≤ q2) (Nat.le_self_pow (by omega) q2))) hhi2
    have : 18 * 1279720 + 18 ≤ 186879 * 55 * (55 + 2) + 1 := by decide +kernel
    omega) e3 he3
  have hrat3 : 19 * m ≤ 20 * hi3 := by
    have h1 : hi0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 ≤ hi3 :=
      le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_right _ hhi1) hhi2)) hhi3
    calc 19 * m = (19 * M) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by simp only [m]; ring
      _ ≤ (20 * hi0) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_right _ hrat0
      _ = 20 * (hi0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
      _ ≤ 20 * hi3 := Nat.mul_le_mul_left 20 h1
  -- m is deficient and 4 | sigma(m)
  have hm_mem : m ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, ?_⟩
    have hgt : 1 < q4 ^ e4 := lt_of_lt_of_le hq4_p.one_lt (Nat.le_self_pow (by omega) q4)
    calc m = m * 1 := (mul_one m).symm
      _ < m * q4 ^ e4 := Nat.mul_lt_mul_of_pos_left hgt hm_pos
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m := by
    have hd := hdef m hm_mem; rw [Nat.Deficient] at hd
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have hm_sig_even : 2 ∣ ∑ d ∈ m.divisors, d := by
    rw [hsig_m]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right 2 2 |> fun h => dvd_trans h (dvd_mul_right 4 _)) _) _) _) _) _
  have hm_def2 : ∑ d ∈ m.divisors, d + 2 ≤ 2 * m := by
    obtain ⟨c, hc⟩ := hm_sig_even; omega
  -- Split on 18 * q4 + 18 ≤ hi3 + 1
  by_cases hq4_sm : 18 * q4 + 18 ≤ hi3 + 1
  · obtain ⟨hi4, hcov4, hhi4⟩ := covered_mul_prime_pow_step hcov3 hq4_p c4 hq4_sm e4 he4
    have hrat4 : 19 * n ≤ 20 * hi4 := by
      calc 19 * n = (19 * m) * q4 ^ e4 := by simp only [n]; ring
        _ ≤ (20 * hi3) * q4 ^ e4 := Nat.mul_le_mul_right _ hrat3
        _ = 20 * (hi3 * q4 ^ e4) := by ring
        _ ≤ 20 * hi4 := Nat.mul_le_mul_left 20 hhi4
    have hsig_eq_m : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q4 e4 := by
      rw [hsig_n, hsig_m]
    have he_lt : e < 2 * m * sigmaPE q4 (e4 - 1) := by
      have hsub := sigmaPE_sub_pow (p := q4) e4 he4
      have hge := sigmaPE_ge_pow q4 e4
      have h1 : (∑ d ∈ m.divisors, d) * sigmaPE q4 e4 < 2 * m * sigmaPE q4 e4 :=
        Nat.mul_lt_mul_of_pos_right hm_def (lt_of_lt_of_le (pow_pos hq4_p.pos e4) hge)
      have h2 : 2 * m * sigmaPE q4 e4 = 2 * m * q4 ^ e4 + 2 * m * sigmaPE q4 (e4 - 1) := by
        rw [← hsub]; have : sigmaPE q4 e4 = q4 ^ e4 + (sigmaPE q4 e4 - q4 ^ e4) := by omega
        rw [← mul_add, ← this]
      rw [hsig_eq_m] at hdiv_eq; have hlt' := lt_of_eq_of_lt hdiv_eq.symm h1; simp only [n] at hlt'; rw [← mul_assoc] at hlt'; omega
    have hsig_le2 : sigmaPE q4 (e4 - 1) ≤ 2 * q4 ^ (e4 - 1) := sigmaPE_le_two_pow hq4_p.two_le _
    have he_q4 : e * q4 < 4 * n := by
      have hpow : q4 ^ (e4 - 1) * q4 = q4 ^ e4 := by
        rw [← pow_succ, show e4 - 1 + 1 = e4 by omega]
      calc e * q4 < (2 * m * sigmaPE q4 (e4 - 1)) * q4 := Nat.mul_lt_mul_of_pos_right he_lt hq4_p.pos
        _ ≤ (2 * m * (2 * q4 ^ (e4 - 1))) * q4 := Nat.mul_le_mul_right q4 (Nat.mul_le_mul_left (2 * m) hsig_le2)
        _ = 4 * m * (q4 ^ (e4 - 1) * q4) := by ring
        _ = 4 * n := by rw [hpow]; simp only [n]; ring
    have he_hi4 : e ≤ hi4 := by
      have h1 : 20 * 53 * e ≤ 20 * (e * q4) := by
        calc 20 * 53 * e = 20 * (e * 53) := by ring
          _ ≤ 20 * (e * q4) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left e (by omega))
      have h2 : 20 * (e * q4) < 80 * n := by
        have := Nat.mul_lt_mul_of_pos_left he_q4 (by norm_num : 0 < 20); linarith
      have h3 : 80 * n ≤ 53 * (19 * n) := by omega
      have h4 : 53 * (19 * n) ≤ 53 * (20 * hi4) := Nat.mul_le_mul_left 53 hrat4
      have h5 : (20 * 53) * e < (20 * 53) * hi4 := by linarith
      exact (Nat.lt_of_mul_lt_mul_left h5).le
    obtain ⟨t, ht, hsum⟩ := hcov4 e he_ge18 he_hi4
    exact hcontradict t ht hsum
  · -- Big q4 case: 19 * q4 ≥ m
    have hq2_57 : 55 + 2 ≤ q2 := le_trans (Nat.add_le_add_right hq1_lo 2) hq2_lo
    have hq3_59 : 55 + 4 ≤ q3 := le_trans (Nat.add_le_add_right hq2_57 2) hq3_lo
    have hm_min : M0 * 55 * (55 + 2) * (55 + 4) ≤ m := by
      have h1 : M0 * 55 ≤ M * q1 ^ e1 := Nat.mul_le_mul hM_ge (le_trans hq1_lo (Nat.le_self_pow (Nat.ne_of_gt he1) q1))
      have h2 : M0 * 55 * (55 + 2) ≤ M * q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul h1 (le_trans hq2_57 (Nat.le_self_pow (Nat.ne_of_gt he2) q2))
      exact Nat.mul_le_mul h2 (le_trans hq3_59 (Nat.le_self_pow (Nat.ne_of_gt he3) q3))
    have h105_dvd : 105 ∣ m := by
      have h105_M : 105 ∣ M := by
        have p5 : 5 ∣ 5 ^ e5 := dvd_trans (by norm_num : 5 ∣ 5 ^ 2) (Nat.pow_dvd_pow 5 he5)
        have p7 : 7 ∣ 7 ^ e7 := dvd_trans (by norm_num : 7 ∣ 7 ^ 2) (Nat.pow_dvd_pow 7 he7)
        unfold M
        exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (dvd_refl 3) p5) p7) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h105_M _) _) _
    have hsig_eq : ∑ d ∈ (m * q4 ^ e4).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q4 e4 := by
      change ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q4 e4
      rw [hsig_n, hsig_m]
    exact big_q4_contra hm_min hm_pos h105_dvd hm_def2 hq4_p c4 he4 hn_lt he_ge18 hrat3 hcov3 hq4_sm hdiv_eq hsig_eq hcontradict

end OMA_E470_53

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3]
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨p0, a0⟩, _ | ⟨⟨p1, e5⟩, _ | ⟨⟨p2, e7⟩, _ | ⟨⟨p3, ep4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
  · cases hxs
  · cases hxs with | cons _ h1 => cases h1
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3
  · cases hxs with | cons h0 hxs1 =>
    cases hxs1 with | cons h1 hxs2 =>
    cases hxs2 with | cons h2 hxs3 =>
    cases hxs3 with | cons h3 hxs4 =>
    cases hxs4 with | nil =>
    obtain ⟨_, hp0, _, ha0b⟩ := h0
    obtain ⟨_, hp1, he5, _⟩ := h1
    obtain ⟨_, hp2, he7, _⟩ := h2
    obtain ⟨_, hp3, hep4, _⟩ := h3
    have hp0' : p0 = 3 := hp0.symm
    have hp1' : p1 = 5 := hp1.symm
    have hp2' : p2 = 7 := hp2.symm
    have hp3' : p3 = 53 := hp3.symm
    have ha0 : a0 = 1 := (ha0b rfl).symm
    rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      try (simp at hys_len; done)
    dsimp [List.foldr] at hys_fold
    rcases hys_fold with ⟨hq1_lo, _, hq1_p, ho1, he1, hq2_lo, _, hq2_p, ho2, he2,
      hq3_lo, _, hq3_p, ho3, he3, hq4_lo, _, hq4_p, ho4, he4, _⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, hp0', hp1', hp2', hp3', ha0, pow_one] at hn_lt hn_weird hdef
    have hn_norm : (3 * (5 ^ e5 * (7 ^ e7 * (53 ^ ep4 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1)))))))) =
        3 * 5 ^ e5 * 7 ^ e7 * 53 ^ ep4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    rw [hn_norm] at hn_lt hn_weird hdef
    exact OMA_E470_53.contradict_weird_main e5 e7 ep4 q1 q2 q3 q4 e1 e2 e3 e4
      he5 he7 hep4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p
      ho1 ho2 ho3 ho4 he1 he2 he3 he4 hn_lt hn_weird hdef
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4
