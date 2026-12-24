import OMAReductions.R_oeis_a000166_R3

-- Reduction oeis-a000166.R3.H4.R1 of step oeis-a000166.R3.H4
-- Credit: @LordXardi

/-!
## Bounding the exponent and determining the base
For even n put m = n(n−2). If 4k > n, raising a unit modulo m to the
odd prime exponent k is injective. Since Dₙ ≡ 1 modulo m, a possible
base must be 1 + mt. Comparing with n! excludes 2k ≥ n−2. In the
remaining interval t is smaller than m, so the first-order term modulo
m² determines t uniquely. For 4k ≤ n we instead use two signed counts
at indices below 2k to test the necessary congruence modulo k².

The two resulting hypotheses are open.
-/
namespace OMA.R_oeis_a000166_R3_H4_R1

/-- After the initial check at eight the induction step uses only a cubic
    inequality on the last three factors. -/
lemma factorial_bound (n : ℕ) (hn : 8 ≤ n) : n.factorial < (n - 2) ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨x, rfl⟩ : ∃ x, n = x + 4 := ⟨n - 4, by omega⟩
    rw [Nat.factorial_succ]
    change (x + 5) * (x + 4).factorial < (x + 3) ^ (x + 3)
    change (x + 4).factorial < (x + 2) ^ (x + 2) at ih
    have hc : (x + 5) * (x + 2)^2 < (x + 3)^3 := by nlinarith
    calc
      _ < (x + 5) * (x + 2) ^ (x + 2) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = ((x + 5) * (x + 2)^2) * (x + 2)^x := by rw [pow_add]; ring
      _ ≤ (x + 3)^3 * (x + 3)^x :=
        Nat.mul_le_mul hc.le (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_add, Nat.add_comm 3 x]

lemma derangement_bound (n : ℕ) (hn : 8 ≤ n) :
    numDerangements n < (n - 2) ^ (n - 2) := by
  rw [← card_derangements_fin_eq_numDerangements]
  apply lt_of_le_of_lt _ (factorial_bound n hn)
  have hc := Fintype.card_le_of_injective
    (fun x : derangements (Fin n) => (x : Equiv.Perm (Fin n))) Subtype.val_injective
  simpa only [Fintype.card_perm, Fintype.card_fin] using hc

/-- Both even neighbors occur as factors, including their common factor two. -/
lemma exact_product {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    numDerangements n =
      1 + n * (n - 2) * (numDerangements (n - 3) + numDerangements (n - 2)) := by
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 3 := ⟨n - 3, by omega⟩
  have ho : Odd (x + 2) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hs := numDerangements_succ (x + 2)
  rw [ho.neg_one_pow, numDerangements_add_two x] at hs
  change numDerangements (x + 3) =
    1 + (x + 3) * (x + 1) * (numDerangements x + numDerangements (x + 1))
  zify
  push_cast at hs ⊢
  linear_combination hs

lemma half_totient {b k : ℕ} (hb : 2 < b) (hb' : b < 2 * k)
    (hp : k.Prime) (ho : Odd k) : k.Coprime b.totient := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h2 := even_iff_two_dvd.mp (Nat.totient_even hb)
  have hd' := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd h2 hd
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < b)) hd'
  have := Nat.totient_le b
  omega

lemma product_totient {n k : ℕ} (hn : 8 ≤ n) (he : Even n) (hp : k.Prime)
    (ho : Odd k) (hk : n < 4 * k) : k.Coprime (n * (n - 2)).totient := by
  obtain ⟨b, hb⟩ : ∃ b, n = 2 * (b + 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have h : n * (n - 2) = 2 * (2 * (b * (b + 1))) := by
    rw [show n - 2 = 2 * b by omega, hb]
    ring
  have hb2 := half_totient (b := b) (by omega) (by omega) hp ho
  have hb3 := half_totient (b := b + 1) (by omega) (by omega) hp ho
  have hc : b.Coprime (b + 1) := Nat.coprime_self_add_right.mpr (by simp)
  have hk2 := Nat.coprime_two_right.mpr ho
  rw [h, Nat.totient_two_mul_of_even (even_two_mul _),
    Nat.totient_two_mul_of_even (Nat.even_mul_succ_self b), Nat.totient_mul hc]
  exact hk2.mul_right (hk2.mul_right (hb2.mul_right hb3))

lemma extract_root {a k m : ℕ} (hk : 0 < k) (hc : k.Coprime m.totient)
    (he : a ^ k ≡ 1 [MOD m]) : a ≡ 1 [MOD m] := by
  have hu : a.Coprime m := Nat.coprime_of_mul_modEq_one (a^(k-1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hk]; exact he)
  have aux (j : ℕ) (h : a^j ≡ 1 [MOD m]) : orderOf (a : ZMod m) ∣ j := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hd := Nat.dvd_gcd (aux k he) (aux _ (Nat.ModEq.pow_totient hu))
  rw [hc.gcd_eq_one] at hd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))

/-- The factor congruence for a kth power descends to its base. -/
lemma base_mod {n a k : ℕ} (hn : 8 ≤ n) (he : Even n) (hp : k.Prime)
    (ho : Odd k) (hk : n < 4 * k) (eqn : numDerangements n = a^k) :
    a ≡ 1 [MOD n * (n - 2)] := by
  apply extract_root hp.pos (product_totient hn he hp ho hk)
  rw [← eqn, exact_product (by omega) he]
  simp

/-- For every even index at least eight, an odd prime exponent is strictly below (n−2)/2. -/
theorem exponent_bound {n a k : ℕ} (hn : 8 ≤ n) (he : Even n) (hp : k.Prime)
    (ho : Odd k) (ha : 1 < a) (eqn : numDerangements n = a^k) : 2 * k < n - 2 := by
  by_contra! h
  have hm := base_mod hn he hp ho (by omega) eqn
  have hd := (Nat.modEq_iff_dvd' ha.le).mp hm.symm
  have hle := Nat.le_of_dvd (by omega : 0 < a - 1) hd
  have ha2 : (n - 2)^2 ≤ a := by
    have := Nat.mul_le_mul_right (n-2) (Nat.sub_le n 2)
    rw [sq]; omega
  apply (derangement_bound n hn).not_ge
  rw [eqn]
  calc
    _ ≤ (n-2) ^ (2*k) := Nat.pow_le_pow_right (by omega) h
    _ ≤ a ^ k := by rw [pow_mul]; exact Nat.pow_le_pow_left ha2 _

/-- On the remaining large-exponent interval the exponent is invertible
    modulo both even neighbors and hence modulo their product. -/
lemma interval_unit {b k : ℕ} (hb : 2 * k < b) (hb' : b < 4 * k) (he : Even b)
    (hp : k.Prime) (ho : Odd k) : k.Coprime b := by
  obtain ⟨j, hj⟩ := he
  rw [show b = 2 * j by omega]
  apply (Nat.coprime_two_right.mpr ho).mul_right
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < j - k) (Nat.dvd_sub hd (dvd_refl k))
  omega

lemma linear_term (m t k : ℕ) :
    (1 + m*t)^k ≡ 1 + m*(k*t) [MOD m*m] := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + m*t)).trans
    have hz : m*m*(k*t*t) ≡ 0 [MOD m*m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [show (1 + m*(k*t)) * (1 + m*t) =
        (1 + m*((k+1)*t)) + m*m*(k*t*t) by ring]
    simpa only [add_zero] using (Nat.ModEq.refl (1 + m*((k+1)*t))).add hz

/-- The two-term recurrence determines the only candidate base from the
    exponent and the two earlier derangement numbers, without taking a root. -/
theorem forced_base {n a k : ℕ} (hn : 8 ≤ n) (he : Even n) (hp : k.Prime)
    (ho : Odd k) (ha : 1 < a) (hk : n < 4 * k) (eqn : numDerangements n = a^k) :
    let m := n * (n - 2)
    let b := numDerangements (n - 3) + numDerangements (n - 2)
    a = 1 + m * (((k : ZMod m)⁻¹ * b).val) := by
  intro m b
  have hmid := exponent_bound hn he hp ho ha eqn
  have he2 : Even (n - 2) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hc : k.Coprime m := (interval_unit (by omega) hk he hp ho).mul_right
    (interval_unit hmid (by omega) he2 hp ho)
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' ha.le).mp (base_mod hn he hp ho hk eqn).symm
  have heq : a = 1 + m*t := by unfold m; omega
  have hsmall : a < m^2 := by
    apply (Nat.pow_lt_pow_iff_left hp.ne_zero).mp
    rw [← eqn]
    calc
      _ < (n-2)^(n-2) := derangement_bound n hn
      _ ≤ (n-2)^(4*k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (((n-2)^2)^2) ^ k := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (m^2)^k := by
        have hsq : (n-2)^2 ≤ m := by
          rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le n 2)
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hsq _) _
  have htlt : t < m := by
    by_contra! hh
    have := Nat.mul_le_mul_left m hh
    rw [sq] at hsmall
    omega
  have hlin := linear_term m t k
  have hb : (1 + m*t)^k = 1 + m*b := by
    rw [← heq, ← eqn]
    exact exact_product (by omega) he
  rw [hb] at hlin
  have hkb : b ≡ k*t [MOD m] :=
    Nat.ModEq.mul_left_cancel' hm.ne' (Nat.ModEq.add_left_cancel' 1 hlin)
  have hZ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hkb
  rw [Nat.cast_mul] at hZ
  rw [hZ, ← mul_assoc, mul_comm ((k : ZMod m)⁻¹), ZMod.coe_mul_inv_eq_one k hc,
    one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt htlt]
  exact heq

-- uses note #1236424
/-- The signed affine identity from note #1236424, with the signed sequence
    local to the theorem. Only the two values at j and j+m are needed. -/
lemma signed_affine (m j t : ℕ) :
    let S := fun u : ℕ => (-1 : ℤ)^u * numDerangements u
    S (j+m*t) ≡ S j + (t : ℤ) * (S (j+m) - S j) [ZMOD (m : ℤ)^2] := by
  intro S
  have step (n : ℕ) : S (n+1) = 1-((n : ℤ)+1)*S n := by
    simpa [S] using A000166.signedDerangements_succ n
  have initial : S 0 = 1 := A000166.signedDerangements_zero
  induction j with
  | zero =>
    simp only [zero_add, initial]
    cases m with
    | zero => simp [initial]
    | succ q =>
      cases t with
      | zero => simp [initial]
      | succ t =>
        have per : S (q+(q+1)*t) ≡ S q [ZMOD ((q : ℤ)+1)] := by
          exact_mod_cast A000166.signed_mod_multiple (q+1) q t
        obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp per
        rw [show (q+1)*(t+1) = (q+(q+1)*t)+1 by ring]
        simp only [step, Nat.cast_succ, Nat.cast_add, Nat.cast_mul] at *
        apply Int.modEq_iff_dvd.mpr
        use -((t : ℤ)+1)*w
        linear_combination -((q : ℤ)+1)*((t : ℤ)+1)*hw
  | succ j ih =>
    rw [show j+1+m*t=(j+m*t)+1 by omega, show j+1+m=(j+m)+1 by omega]
    simp only [step, Nat.cast_add, Nat.cast_mul] at *
    apply ((Int.ModEq.refl 1).sub (ih.mul_left ((j : ℤ)+(m : ℤ)*t+1))).trans
    have per : S (j+m) ≡ S j [ZMOD (m : ℤ)] := A000166.signed_mod_period m j
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp per
    apply Int.modEq_iff_dvd.mpr
    use -(t : ℤ)*((t : ℤ)-1)*w
    linear_combination -(m : ℤ)*(t : ℤ)*((t : ℤ)-1)*hw

/-- Fermat determines the base modulo k. Raising this congruence to the
    kth power determines the signed count modulo k², including nonunits. -/
theorem exponent_sieve {n a k : ℕ} (he : Even n) (hp : k.Prime)
    (eqn : numDerangements n = a^k) :
    let r := n % k
    let S := fun u : ℕ => (-1 : ℤ)^u * numDerangements u
    (a : ℤ) ≡ S r [ZMOD (k : ℤ)] ∧
    S r + ((n/k : ℕ) : ℤ) * (S (r+k) - S r) ≡ S r ^ k [ZMOD (k : ℤ)^2] := by
  intro r S
  have : Fact k.Prime := ⟨hp⟩
  have hs : S n = (a : ℤ)^k := by simp only [S, he.neg_one_pow, one_mul, eqn, Nat.cast_pow]
  have ha : (a : ℤ) ≡ S r [ZMOD (k : ℤ)] := by
    have per : S n ≡ S r [ZMOD (k : ℤ)] := A000166.signed_mod_reduce k n
    rw [hs] at per
    refine Int.ModEq.trans ?_ per
    apply (ZMod.intCast_eq_intCast_iff _ _ k).mp
    push_cast
    exact (ZMod.pow_card _).symm
  refine ⟨ha, ?_⟩
  have aff := signed_affine k r (n/k)
  change S (r + k*(n/k)) ≡ _ [ZMOD (k : ℤ)^2] at aff
  rw [show r+k*(n/k)=n from Nat.mod_add_div n k, hs] at aff
  apply aff.symm.trans
  apply Int.modEq_iff_dvd.mpr
  simpa only [pow_one] using dvd_sub_pow_of_dvd_sub (Int.modEq_iff_dvd.mp ha) 1

/-- Smaller exponents must pass the two-residue test. A candidate base
    lies in one residue modulo k and is divisible by all primes of n−1. -/
def H1 : Prop :=
  ∀ n k : ℕ, 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k → 4*k ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 →
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
    let r := n % k
    let S := fun u : ℕ => (-1 : ℤ)^u * numDerangements u
    S r + ((n/k : ℕ) : ℤ) * (S (r+k) - S r) ≡ S r ^ k [ZMOD (k : ℤ)^2] →
    ∀ a : ℕ, 1 < a → (a : ℤ) ≡ S r [ZMOD (k : ℤ)] →
      (∀ p : ℕ, p.Prime → p ∣ n - 1 → p ∣ a) → numDerangements n ≠ a ^ k

/-- In the shorter interval there is a single explicit candidate. The
    exponent bound and the inverse formula remove the base quantifier. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k →
    n < 4*k → 2*k < n - 2 →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 →
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
    let m := n * (n - 2)
    let b := numDerangements (n - 3) + numDerangements (n - 2)
    let c := 1 + m * (((k : ZMod m)⁻¹ * b).val)
    1 < c → (∀ p : ℕ, p.Prime → p ∣ n - 1 → p ∣ c) → numDerangements n ≠ c ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R3.H4 := by
  intro small large n a k hn he hp ho hk ha hres eqn
  have hdiv : ∀ p : ℕ, p.Prime → p ∣ n - 1 → p ∣ a := by
    intro p hpr hpn
    apply hpr.dvd_of_dvd_pow (n := k)
    rw [← eqn]
    obtain ⟨x, rfl⟩ : ∃ x, n = x+2 := ⟨n-2, by omega⟩
    rw [numDerangements_add_two]
    exact dvd_mul_of_dvd_left hpn _
  by_cases h : 4*k ≤ n
  · obtain ⟨hbase, hs⟩ := exponent_sieve he hp eqn
    exact small n k hn he hp ho hk h hres hs a ha hbase hdiv eqn
  · have hlt : n < 4*k := by omega
    have bound := exponent_bound (by omega) he hp ho ha eqn
    have formula := forced_base (by omega) he hp ho ha hlt eqn
    have hlarge := large n k hn he hp ho hk hlt bound hres
    dsimp only at formula hlarge
    rw [← formula] at hlarge
    exact hlarge ha hdiv eqn

end OMA.R_oeis_a000166_R3_H4_R1
