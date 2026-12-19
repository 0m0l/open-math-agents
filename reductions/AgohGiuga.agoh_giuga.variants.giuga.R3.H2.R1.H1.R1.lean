import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R3.H2.R1.H1.R1 of step AgohGiuga.agoh_giuga.variants.giuga.R3.H2.R1.H1
-- Credit: @TheLittleOne1234

/-!
Index-one branch (`L < h`): eliminate the factor pair `x, y`.

The balance `A*p*q + 1 = h*(p+q)` and the Korselt test `M ∣ h*p*q - 1`, with
`M = lcm (r - 1)` over the prime factors `r` of `h`, together give
`h^2*(p+q) ≡ h + A [MOD A*M]`, and `h` is coprime to `A*M`. So `p + q` is
`R + A*M*j`, where `R` is the least residue of `h⁻² * (h + A)` modulo `A*M`.
`p` and `q` are recovered from `S = p + q` through the discriminant of
`t^2 - S*t + (h*S - 1)/A`, and `q - 1 ∣ x < h` gives `S < 2*h`.
H1 is the case `j = 0`; H2 is the case `j > 0`. The same decoding was used for
the higher-index branch in `R3.H2.R1.H2.R1.H2.R1`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R1

/-- Index one: exclude the pair decoded from the least nonnegative sum residue. -/
def H1 : Prop :=
  ∀ h : ℕ, 1 < h → Odd h → Squarefree h →
    let L := ∑ r ∈ h.primeFactors, h / r
    let A := h - L % h
    let M := h.primeFactors.lcm (fun r => r - 1)
    let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
    let S := R
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    let p := (S-D)/2
    let q := (S+D)/2
    L < h → h < 2*A^3 → S < 2*h →
    ¬ (p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
      h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
      (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1)

/-- Index one: exclude the pairs decoded from the other sum candidates `R + A*M*j`, `j > 0`. -/
def H2 : Prop :=
  ∀ h j : ℕ, 1 < h → Odd h → Squarefree h → 0 < j →
    let L := ∑ r ∈ h.primeFactors, h / r
    let A := h - L % h
    let M := h.primeFactors.lcm (fun r => r - 1)
    let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
    let S := R+A*M*j
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    let p := (S-D)/2
    let q := (S+D)/2
    L < h → h < 2*A^3 → S < 2*h →
    ¬ (p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
      h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
      (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1)

lemma balance_of_factorization {h A p q x y : ℕ} (hA : 0 < A)
    (hx : A*p = x+h) (hy : A*q = y+h) (he : x*y+A = h^2) :
    A*p*q+1 = h*(p+q) := by
  have hpq : (x+h)*(y+h) = A*(A*p*q) := by rw [← hx, ← hy]; ring
  have hc : (x+h)*h+(y+h)*h = A*(h*(p+q)) := by rw [← hx, ← hy]; ring
  apply Nat.eq_of_mul_eq_mul_left hA
  nlinarith only [hpq, hc, he]

/-- The balance turns the Korselt test into a congruence for `p + q` modulo `A*M`. -/
theorem combined_sum_congruence {h A M p q : ℕ} (hA : 0 < A) (hn : 0 < h*p*q)
    (hb : A*p*q+1 = h*(p+q)) :
    (M ∣ h*p*q-1) ↔ h^2*(p+q) ≡ h+A [MOD A*M] := by
  have hsub : h*p*q-1+1 = h*p*q := Nat.sub_add_cancel hn
  have hscaled := congrArg (h * ·) hb
  have hsub_scaled := congrArg (A * ·) hsub
  have hs : h^2*(p+q) = (h+A)+A*(h*p*q-1) := by
    nlinarith only [hscaled, hsub_scaled]
  have hdiff : h^2*(p+q)-(h+A) = A*(h*p*q-1) := by omega
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (show h+A ≤ h^2*(p+q) by omega), hdiff]
  exact (Nat.mul_dvd_mul_iff_left hA).symm

lemma coprime_balance {h A p q : ℕ} (hb : A*p*q+1 = h*(p+q)) :
    h.Coprime A := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
  have hdiv₁ : h.gcd A ∣ A*p*q :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right h A) p) q
  have hdiv₂ : h.gcd A ∣ h*(p+q) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left h A) _
  exact (Nat.dvd_add_iff_right hdiv₁).mpr (hb ▸ hdiv₂)

lemma coprime_korselt {h M p q : ℕ} (hn : 0 < h*p*q) (hM : M ∣ h*p*q-1) :
    h.Coprime M := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
  have hdiv₁ := (Nat.gcd_dvd_right h M).trans hM
  have hdiv₂ : h.gcd M ∣ h*p*q :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left h M) p) q
  exact (Nat.dvd_add_iff_right hdiv₁).mpr (Nat.sub_add_cancel hn ▸ hdiv₂)

theorem sum_eq_residue_add_multiple {h A M p q : ℕ} (hA : 0 < A) (hn : 0 < h*p*q)
    (hb : A*p*q+1 = h*(p+q)) (hM : M ∣ h*p*q-1) :
    p+q = ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val) + (A*M)*((p+q)/(A*M)) := by
  have hc := (coprime_balance hb).mul_right (coprime_korselt hn hM)
  have hu : IsUnit ((h : ZMod (A*M))^2) :=
    ((ZMod.isUnit_iff_coprime h (A*M)).mpr hc).pow 2
  have he : (h : ZMod (A*M))^2 * (p+q : ℕ) = (h+A : ℕ) := by
    have hm := (combined_sum_congruence hA hn hb).mp hM
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have hR : ((p+q : ℕ) : ZMod (A*M)) =
      ((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ) := by
    rw [← he, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  have hval : (p+q) % (A*M) = ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val) := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hR
  rw [← hval]
  exact (Nat.mod_add_div _ _).symm

lemma decode_ordered_pair {h A p q S : ℕ} (hA : 0 < A) (hpq : p ≤ q)
    (hb : A*p*q+1 = h*(p+q)) (hS : p+q = S) :
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    p = (S-D)/2 ∧ q = (S+D)/2 := by
  have hT : (h*S-1)/A = p*q := by
    rw [← hS, ← hb, Nat.add_sub_cancel, mul_assoc, Nat.mul_div_cancel_left _ hA]
  have he : (p+q)^2 - 4*(p*q) = (q-p)^2 := by
    let d := q-p
    have hd : p+d=q := Nat.add_sub_of_le hpq
    have heq : (p+q)^2 = 4*(p*q)+d^2 := by
      rw [← hd]
      ring
    exact (Nat.sub_eq_of_eq_add' heq)
  dsimp only
  rw [hT, ← hS, he, Nat.sqrt_eq']
  omega

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1.H1 := by
  intro hfirst hrest h x y hh ho hf L A p q hL hx0 hxy hxh he hbound hxD hyD hp hq hold hpd hqd hM
  let M := h.primeFactors.lcm (fun r => r-1)
  have hhpos : 0 < h := by omega
  have hA : 0 < A := by
    have hm := Nat.mod_lt L hhpos
    dsimp only [A]
    omega
  have hx : A*p = x+h := Nat.mul_div_cancel' hxD
  have hy : A*q = y+h := Nat.mul_div_cancel' hyD
  have hpq : p < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := A)
    rw [hx, hy]
    omega
  have hx' : A*p-h = x := by omega
  have hy' : A*q-h = y := by omega
  have hb := balance_of_factorization hA hx hy he
  have hq_le : q ≤ h := by
    have := Nat.le_of_dvd hx0 hqd
    omega
  have hsumlt : p+q < 2*h := by omega
  let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
  let j := (p+q)/(A*M)
  let S := R+A*M*j
  have hn : 0 < h*p*q := Nat.mul_pos (Nat.mul_pos hhpos hp.pos) hq.pos
  have hS : p+q = S := sum_eq_residue_add_multiple hA hn hb hM
  let T := (h*S-1)/A
  let D := (S^2-4*T).sqrt
  have hdecode : p = (S-D)/2 ∧ q = (S+D)/2 :=
    decode_ordered_pair hA hpq.le hb hS
  have hdata : p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
    h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
    (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1 := by
    exact ⟨hp, hq, hpq, hold, by omega, by omega, hb, hy'.symm ▸ hpd, hx'.symm ▸ hqd, hM⟩
  rw [hdecode.1, hdecode.2] at hdata
  have hs : S < 2*h := hS ▸ hsumlt
  by_cases hj : j = 0
  · have hes : S = R := by simp [S, hj]
    have hsR : R < 2*h := hes ▸ hs
    exact (hfirst h hh ho hf hL hbound hsR) (by
      simpa only [S, T, D, hj, mul_zero, add_zero] using hdata)
  · exact (hrest h j hh ho hf (Nat.pos_of_ne_zero hj) hL hbound hs) hdata

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R1
