import OMAReductions.R_oeis_a065657_R1_H2_R1

/-!
For a minimizer divisible by five and not divisible by three, compare to
the quotient of `3417 * 3^t` in the same decade. If the support includes
seven and eleven, two further prime factors force a lower bound on the
argument. If seven is absent, exact bounds for the four remaining prime
factors rule out supports of size five.
-/

namespace OMA.R_oeis_a065657_R1_H2_R1_H1_R1

open OMA.S_oeis_a065657 Finset

private theorem golden_bounds : (1618033 / 1000000 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < 1618034 / 1000000 := by
  have hlo : (2236066 / 1000000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (2236068 / 1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem totient_candidate (t : ℕ) : (3417 * 3 ^ t).totient = 2112 * 3 ^ t := by
  induction t with
  | zero =>
    change (3417 : ℕ).totient = 2112
    rw [show (3417 : ℕ) = 3 * (17 * 67) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (17 * 67)),
      Nat.totient_mul (by decide : (17 : ℕ).Coprime 67),
      Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 17),
      Nat.totient_prime (by decide : Nat.Prime 67)]
  | succ t ih =>
    have hd : 3 ∣ 3417 * 3 ^ t := dvd_mul_of_dvd_left (by decide : (3 : ℕ) ∣ 3417) _
    calc
      (3417 * 3 ^ (t + 1)).totient = (3 * (3417 * 3 ^ t)).totient := by
        congr 1
        rw [pow_succ]
        ring
      _ = 3 * (3417 * 3 ^ t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = 2112 * 3 ^ (t + 1) := by
        rw [ih, pow_succ]
        ring

private theorem candidate_distance (t : ℕ) :
    OMA.S_oeis_a065657.dist (3417 * 3 ^ t) = Real.goldenRatio - 1139 / 704 := by
  unfold OMA.S_oeis_a065657.dist
  rw [totient_candidate]
  push_cast
  have hr : ((3417 : ℝ) * 3 ^ t) / (2112 * 3 ^ t) = 1139 / 704 := by
    field_simp [pow_ne_zero t (by norm_num : (3 : ℝ) ≠ 0)] <;> ring
  have hneg : (1139 / 704 : ℝ) - Real.goldenRatio ≤ 0 := by linarith [golden_bounds.1]
  rw [hr, abs_of_nonpos hneg, neg_sub]

/-- Every digit interval from four digits onward contains a number of the form
3417 times a power of three. Its totient quotient is always 1139/704. -/
private theorem digit_candidate {r : ℕ} (hr : 4 ≤ r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ 3417 * 3 ^ t ∧ 3417 * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ 3417 * 3 ^ t := by
    have pow_bound (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    exact ⟨t, (pow_bound t).trans (by omega : 3 ^ t ≤ 3417 * 3 ^ t)⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero =>
    have hcap : 10000 ≤ (10 : ℕ) ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
    simpa [he] using (show (3417 : ℕ) < 10 ^ r by omega)
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : 3417 * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      3417 * 3 ^ (j + 1) = 3 * (3417 * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          10 * 10 ^ (r - 1) = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = 10 ^ r := congrArg (fun t : ℕ => 10 ^ t) (by omega)
private theorem narrow_ratio {r n : ℕ} (hr : 4 ≤ r) (hn : n ∈ M r) :
    (16178 / 10000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ 16183 / 10000 := by
  obtain ⟨t, hlow, hhigh⟩ := digit_candidate hr
  have hdist := hn.2.2 (3417 * 3 ^ t) hlow hhigh
  rw [candidate_distance] at hdist
  unfold OMA.S_oeis_a065657.dist at hdist
  have hb := abs_le.mp hdist
  have hR : (16178 / 10000 : ℝ) ≤ (n : ℝ) / n.totient ∧
      (n : ℝ) / n.totient ≤ 16183 / 10000 := by
    constructor <;> linarith [hb.1, hb.2, golden_bounds.2]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.2

private def factor (p : ℕ) : ℚ := p / ((p : ℚ) - 1)

private theorem factor_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold factor
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem factor_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    factor q ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpqQ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold factor
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [hpqQ])

private theorem factor_add_inv {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℚ) + 1 / p ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have he : factor p = 1 + 1 / ((p : ℚ)-1) := by
    unfold factor
    field_simp [show (p : ℚ) - 1 ≠ 0 by linarith] <;> ring
  rw [he]
  have hInv := one_div_le_one_div_of_le (by linarith : 0 < (p : ℚ)-1)
    (by linarith : (p : ℚ)-1 ≤ p)
  linarith only [hInv]

private theorem ratio_euler {n : ℕ} (hn : 0 < n) :
    (n : ℚ) / n.totient = ∏ p ∈ n.primeFactors, factor p := by
  have ht : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hProd : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    exact Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hcast : (∏ p ∈ n.primeFactors, ((p : ℚ)-1)) =
      (↑(∏ p ∈ n.primeFactors, (p-1)) : ℚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  simp only [factor, Finset.prod_div_distrib]
  rw [hcast, ← Nat.cast_prod]
  apply (div_eq_div_iff ht.ne' (by exact_mod_cast hProd.ne')).mpr
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm.trans (mul_comm _ _)

private def fourProduct (p q u v : ℕ) : ℚ :=
  factor 5 * factor p * factor q * factor u * factor v

private theorem product_bound {p q u v a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hp : a ≤ p) (hq : b ≤ q) (hu : c ≤ u) (hv : d ≤ v) :
    fourProduct p q u v ≤ fourProduct a b c d := by
  have h5 : 0 ≤ factor 5 := (factor_ge_one (by decide : 2 ≤ 5)).trans' zero_le_one
  have hA := (factor_ge_one ha).trans' zero_le_one
  have hB := (factor_ge_one hb).trans' zero_le_one
  have hC := (factor_ge_one hc).trans' zero_le_one
  have hq0 := (factor_ge_one (hb.trans hq)).trans' zero_le_one
  have hu0 := (factor_ge_one (hc.trans hu)).trans' zero_le_one
  have hv0 := (factor_ge_one (hd.trans hv)).trans' zero_le_one
  unfold fourProduct
  exact mul_le_mul (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (factor_antitone ha hp) h5)
    (factor_antitone hb hq) hq0 (mul_nonneg h5 hA))
    (factor_antitone hc hu) hu0 (mul_nonneg (mul_nonneg h5 hA) hB))
    (factor_antitone hd hv) hv0 (mul_nonneg (mul_nonneg (mul_nonneg h5 hA) hB) hC)

private theorem four_elements {l : List ℕ} (h : l.length = 4) :
    ∃ p q u v : ℕ, l = [p,q,u,v] := by
  rcases l with _ | ⟨p, l⟩
  · simp at h
  rcases l with _ | ⟨q, l⟩
  · simp at h
  rcases l with _ | ⟨u, l⟩
  · simp at h
  rcases l with _ | ⟨v, l⟩
  · simp at h
  have hnil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
  subst l
  exact ⟨p,q,u,v,rfl⟩

private theorem primes_below_eleven : ∀ p : Fin 11, p.val.Prime →
    p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 := by
  decide

private theorem prime_at_least_seventeen (u : ℕ) (hu : u.Prime) (hb : 14 ≤ u) : 17 ≤ u := by
  by_contra! h
  interval_cases u
  · exact (by decide : ¬ (14 : ℕ).Prime) hu
  · exact (by decide : ¬ (15 : ℕ).Prime) hu
  · exact (by decide : ¬ (16 : ℕ).Prime) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem five_certificate :
    ∀ p : Fin 17, 11 ≤ p.val → p.val.Prime →
    ∀ q : Fin 19, p.val < q.val → q.val.Prime →
    ∀ u : Fin 29, q.val < u.val → u.val.Prime →
    ∀ v : Fin 47, u.val < v.val → v.val.Prime →
    ¬ ((16178 / 10000 : ℚ) ≤ fourProduct p q u v ∧
      fourProduct p q u v ≤ (16183 / 10000 : ℚ)) := by
  decide +kernel

private theorem no_seven_six {n : ℕ} (hn : 0 < n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (hc : 5 ≤ n.primeFactors.card)
    (hRatio : (16178 / 10000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ 16183 / 10000) : 6 ≤ n.primeFactors.card := by
  by_contra! hsmall
  have hfive := Nat.prime_five.mem_primeFactors h5 hn.ne'
  let others := n.primeFactors.erase 5
  let l := others.sort (· ≤ ·)
  have hLen : l.length = 4 := by
    rw [Finset.length_sort]
    change (n.primeFactors.erase 5).card = 4
    rw [Finset.card_erase_of_mem hfive]
    omega
  have hNodup : l.Nodup := others.sort_nodup (· ≤ ·)
  have hSorted : l.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨others.pairwise_sort (· ≤ ·), hNodup⟩).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hSet : l.toFinset = others := others.sort_toFinset (· ≤ ·)
  obtain ⟨p,q,u,v,he⟩ := four_elements hLen
  rw [he] at hNodup hSorted hSet
  have hinfo (x : ℕ) (hx : x ∈ [p,q,u,v]) : x.Prime ∧ 11 ≤ x := by
    have hm : x ∈ others := hSet ▸ List.mem_toFinset.mpr hx
    obtain ⟨hNotFive, hmem⟩ := Finset.mem_erase.mp hm
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hdiv := Nat.dvd_of_mem_primeFactors hmem
    refine ⟨hprime, ?_⟩
    by_contra! hlt
    rcases primes_below_eleven ⟨x,hlt⟩ hprime with hx2 | hx3 | hx5 | hx7
    · exact h2 (hx2 ▸ hdiv)
    · exact h3 (hx3 ▸ hdiv)
    · exact hNotFive hx5
    · exact h7 (hx7 ▸ hdiv)
  obtain ⟨hpp, hp⟩ := hinfo p (by simp)
  obtain ⟨hqp, _⟩ := hinfo q (by simp)
  obtain ⟨hup, _⟩ := hinfo u (by simp)
  obtain ⟨hvp, _⟩ := hinfo v (by simp)
  obtain ⟨hpRest, hRest⟩ := List.pairwise_cons.mp hSorted
  obtain ⟨hqRest, huRest⟩ := List.pairwise_cons.mp hRest
  have hpq : p < q := hpRest q (by simp)
  have hqu : q < u := hqRest u (by simp)
  have huv : u < v := (List.pairwise_cons.mp huRest).1 v (by simp)
  have hq : 13 ≤ q := by
    by_contra! h
    have heq : q = 12 := by omega
    exact (by decide : ¬ (12 : ℕ).Prime) (heq ▸ hqp)
  have hu : 17 ≤ u := prime_at_least_seventeen u hup (by omega)
  have hProduct : (n : ℚ) / n.totient = fourProduct p q u v := by
    have h := ratio_euler hn
    rw [← Finset.mul_prod_erase n.primeFactors factor hfive] at h
    change (n : ℚ) / n.totient = factor 5 * ∏ x ∈ others, factor x at h
    rw [← hSet, List.prod_toFinset factor hNodup] at h
    simpa [fourProduct, mul_assoc] using h
  rw [hProduct] at hRatio
  have hpMax : p < 17 := by
    by_contra! h
    have hBound := product_bound (p := p) (q := q) (u := u) (v := v)
      (a := 17) (b := 17) (c := 17) (d := 17)
      (by decide) (by decide) (by decide) (by decide) h (by omega) hu (by omega)
    exact (not_lt_of_ge hRatio.1) (hBound.trans_lt (by norm_num [fourProduct, factor]))
  have hqMax : q < 19 := by
    by_contra! h
    have hBound := product_bound (p := p) (q := q) (u := u) (v := v)
      (a := 11) (b := 19) (c := 19) (d := 19)
      (by decide) (by decide) (by decide) (by decide) hp h (by omega) (by omega)
    exact (not_lt_of_ge hRatio.1) (hBound.trans_lt (by norm_num [fourProduct, factor]))
  have huMax : u < 29 := by
    by_contra! h
    have hBound := product_bound (p := p) (q := q) (u := u) (v := v)
      (a := 11) (b := 13) (c := 29) (d := 29)
      (by decide) (by decide) (by decide) (by decide) hp hq h (by omega)
    exact (not_lt_of_ge hRatio.1) (hBound.trans_lt (by norm_num [fourProduct, factor]))
  have hvMax : v < 47 := by
    by_contra! h
    have hBound := product_bound (p := p) (q := q) (u := u) (v := v)
      (a := 11) (b := 13) (c := 17) (d := 47)
      (by decide) (by decide) (by decide) (by decide) hp hq hu h
    exact (not_lt_of_ge hRatio.1) (hBound.trans_lt (by norm_num [fourProduct, factor]))
  exact five_certificate ⟨p,hpMax⟩ hp hpp ⟨q,hqMax⟩ hpq hqp ⟨u,huMax⟩ hqu hup ⟨v,hvMax⟩ huv hvp hRatio

private theorem two_factor_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (77 / 48 : ℚ) * factor a * factor b ≤ 16183 / 10000) :
    19800000 ≤ 385 * a * b := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hbQ : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  let d : ℚ := ((16183 / 10000) - (77 / 48)) / (77 / 48)
  have he : (77 / 48 : ℚ)*(1+1/a+1/b) ≤ 16183 / 10000 := by
    calc
      _ ≤ (77 / 48 : ℚ)*((1+1/a)*(1+1/b)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        nlinarith only [mul_nonneg (by positivity : (0 : ℚ) ≤ 1/a) (by positivity : (0 : ℚ) ≤ 1/b)]
      _ ≤ (77 / 48 : ℚ)*factor a*factor b := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (factor_add_inv ha) (factor_add_inv hb) (by positivity)
          ((factor_ge_one ha).trans' zero_le_one)
      _ ≤ _ := h
  have hsum : (a : ℚ) + b ≤ d * ((a : ℚ)*b) := by
    have hInv : (1 : ℚ)/a + 1/b ≤ d := by dsimp [d]; linarith
    have hDiv : ((a : ℚ)+b)/((a : ℚ)*b) = 1/a + 1/b := by
      field_simp [haQ.ne', hbQ.ne'] <;> ring
    rw [← hDiv] at hInv
    exact (div_le_iff₀ (mul_pos haQ hbQ)).mp hInv
  have hab : (4 : ℚ) * ((a : ℚ)*b) ≤ (d^2 * ((a : ℚ)*b)) * ((a : ℚ)*b) := by
    calc
      _ ≤ ((a : ℚ)+b)^2 := by nlinarith [sq_nonneg ((a : ℚ)-b)]
      _ ≤ (d*((a : ℚ)*b))^2 :=
        (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ (a : ℚ)+b).trans hsum)).mpr hsum
      _ = _ := by ring
  have hp := le_of_mul_le_mul_right hab (mul_pos haQ hbQ)
  have hl : (19800000 : ℚ) ≤ 385*(a : ℚ)*b := by
    norm_num [d] at hp
    linarith only [hp]
  exact_mod_cast hl

private theorem both_primes_bound {n : ℕ} (hn : 0 < n)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) (hc : 5 ≤ n.primeFactors.card)
    (hRatio : (n : ℚ)/n.totient ≤ 16183 / 10000) : 19800000 ≤ n := by
  let base : Finset ℕ := {5,7,11}
  have h5s : 5 ∈ n.primeFactors := Nat.prime_five.mem_primeFactors h5 hn.ne'
  have h7s : 7 ∈ n.primeFactors := (by decide : Nat.Prime 7).mem_primeFactors h7 hn.ne'
  have h11s : 11 ∈ n.primeFactors := (by decide : Nat.Prime 11).mem_primeFactors h11 hn.ne'
  have hBase : base ⊆ n.primeFactors := by
    intro x hx
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h5s
    · exact h7s
    · exact h11s
  have hRest : 1 < (n.primeFactors \ base).card := by
    rw [Finset.card_sdiff_of_subset hBase, show base.card = 3 by decide]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hRest
  obtain ⟨haS, haB⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbS, hbB⟩ := Finset.mem_sdiff.mp hb
  have haQ := (Nat.prime_of_mem_primeFactors haS).two_le
  have hbQ := (Nat.prime_of_mem_primeFactors hbS).two_le
  have ha5 : 5 ≠ a := fun e => haB (by simp [base, ← e])
  have ha7 : 7 ≠ a := fun e => haB (by simp [base, ← e])
  have ha11 : 11 ≠ a := fun e => haB (by simp [base, ← e])
  have hb5 : 5 ≠ b := fun e => hbB (by simp [base, ← e])
  have hb7 : 7 ≠ b := fun e => hbB (by simp [base, ← e])
  have hb11 : 11 ≠ b := fun e => hbB (by simp [base, ← e])
  let picked : Finset ℕ := {5,7,11,a,b}
  have hSubset : picked ⊆ n.primeFactors := by
    intro x hx
    simp only [picked, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h5s
    · exact h7s
    · exact h11s
    · exact haS
    · exact hbS
  have expand {T : Type} [CommMonoid T] (f : ℕ → T) :
      (∏ p ∈ picked, f p) = f 5 * f 7 * f 11 * f a * f b := by
    change (∏ p ∈ ({5,7,11,a,b} : Finset ℕ), f p) = _
    rw [Finset.prod_insert (by simp [ha5, hb5] : (5 : ℕ) ∉ ({7,11,a,b} : Finset ℕ)),
      Finset.prod_insert (by simp [ha7, hb7] : (7 : ℕ) ∉ ({11,a,b} : Finset ℕ)),
      Finset.prod_insert (by simp [ha11, hb11] : (11 : ℕ) ∉ ({a,b} : Finset ℕ)),
      Finset.prod_pair hab]
    ac_rfl
  have hRatioPicked : (∏ p ∈ picked, factor p) ≤ (n : ℚ)/n.totient := by
    rw [ratio_euler hn]
    exact Finset.prod_le_prod_of_subset_of_one_le hSubset
      (fun p hp => (factor_ge_one (Nat.prime_of_mem_primeFactors (hSubset hp)).two_le).trans' zero_le_one)
      (fun p hp _ => factor_ge_one (Nat.prime_of_mem_primeFactors hp).two_le)
  have hBaseFactor : factor 5 * factor 7 * factor 11 = (77 / 48 : ℚ) := by norm_num [factor]
  have hPickedRatio : (77 / 48 : ℚ) * factor a * factor b ≤ 16183 / 10000 := calc
    _ = factor 5 * factor 7 * factor 11 * factor a * factor b := by rw [hBaseFactor]
    _ = ∏ p ∈ picked, factor p := (expand factor).symm
    _ ≤ _ := hRatioPicked.trans hRatio
  have hPicked : (∏ p ∈ picked, p) ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le hSubset (fun _ _ => Nat.zero_le _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  calc
    19800000 ≤ 385 * a * b := two_factor_bound haQ hbQ hPickedRatio
    _ = ∏ p ∈ picked, p := (expand (fun p : ℕ => p)).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := hPicked
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- When both seven and eleven occur, only arguments above the new bound remain. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → 5 ≤ n.primeFactors.card → 5 ∣ n → 7 ∣ n → 11 ∣ n →
  19800000 ≤ n → 3 ∣ n

/-- When seven occurs and eleven is absent. -/
def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → 5 ≤ n.primeFactors.card → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 3 ∣ n

/-- When seven is absent, only supports with at least six primes remain. -/
def H3 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → 6 ≤ n.primeFactors.card → 5 ∣ n → ¬ 7 ∣ n → 3 ∣ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a065657_R1_H2_R1.H1 := by
  intro both noEleven noSeven r hr n hn h2 hc h5
  have hnPos : 0 < n := lt_of_lt_of_le (by positivity : 0 < 10^(r-1)) hn.1
  have hRatio := narrow_ratio hr hn
  by_cases h7 : 7 ∣ n
  · by_cases h11 : 11 ∣ n
    · exact both r hr n hn h2 hc h5 h7 h11 (both_primes_bound hnPos h5 h7 h11 hc hRatio.2)
    · exact noEleven r hr n hn h2 hc h5 h7 h11
  · by_contra h3
    exact h3 (noSeven r hr n hn h2 (no_seven_six hnPos h2 h3 h5 h7 hc hRatio) h5 h7)

end OMA.R_oeis_a065657_R1_H2_R1_H1_R1
