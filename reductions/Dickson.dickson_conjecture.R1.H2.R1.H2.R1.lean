import OMAReductions.R_Dickson_dickson_conjecture_R1_H2_R1

/-!
Choose one progression avoiding all local obstructions at primes up to
the number of forms. Moving its origin makes every intercept positive.
The new slopes absorb the factorial while the forms remain primitive.

On this progression sieve each value at its cube root. The remaining
values are primes or products of two primes. Expanding the simultaneous
prime indicator over subsets isolates the signed correlations needed
in addition to a lower bound on the survivor count. We allow losses in
every nonconstant moment, even if they are all negative at the same
scale. The loss per moment is scaled by the size of the power set.
-/

namespace OMA.R_Dickson_dickson_conjecture_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

/-- Lower bound with a single extra logarithmic loss at unbounded scales. -/
def H1 : Prop :=
  ∀ T : Finset (ℕ × ℕ),
    (∀ u ∈ T, 0 < u.1 ∧ 0 < u.2 ∧ u.1.Coprime u.2 ∧ T.card.factorial ∣ u.1) →
    ∀ M : ℕ, ∃ X ≥ M,
      let R := (Ico X (2 * X)).filter fun n =>
        ∀ u ∈ T, u.1 * n + u.2 < (u.1 * n + u.2).minFac ^ 3
      2 * X ≤ (Nat.log 2 X) ^ (T.card + 1) * R.card

/-- One-sided bounds on nonconstant mixed moments on the sifted set. -/
def H2 : Prop :=
  ∀ T : Finset (ℕ × ℕ),
    (∀ u ∈ T, 0 < u.1 ∧ 0 < u.2 ∧ u.1.Coprime u.2 ∧ T.card.factorial ∣ u.1) →
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let R := (Ico X (2 * X)).filter fun n =>
        ∀ u ∈ T, u.1 * n + u.2 < (u.1 * n + u.2).minFac ^ 3
      ∀ U ⊆ T, U.Nonempty →
        -(X : ℤ) ≤ (2 : ℤ) ^ T.card * (Nat.log 2 X : ℤ) ^ (T.card + 1) *
          ∑ n ∈ R, ∏ u ∈ U, -liouville (u.1 * n + u.2)

lemma sign_of_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

lemma sign_of_rough_composite {n : ℕ} (hn : 2 ≤ n) (hr : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) : liouville n = 1 := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 2 ≤ m := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have hprime : m.Prime := by
    by_contra h
    have hleast : p ≤ m.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
        (dvd_trans (Nat.minFac_dvd m) (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
    apply hr.not_ge
    calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * m := Nat.mul_le_mul_left p
        ((Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) h))
      _ = n := hpm
  calc
    liouville n = liouville (p * m) := congrArg _ hpm.symm
    _ = 1 := by rw [liouville_apply_mul, sign_of_prime hp, sign_of_prime hprime]; norm_num

lemma extract_tuple (h1 : H1) (h2 : H2) (T : Finset (ℕ × ℕ))
    (ht : ∀ u ∈ T, 0 < u.1 ∧ 0 < u.2 ∧ u.1.Coprime u.2 ∧ T.card.factorial ∣ u.1) :
    ∃ n : ℕ, ∀ u ∈ T, (u.1 * n + u.2).Prime := by
  obtain ⟨X₀, hcorr⟩ := h2 T ht
  obtain ⟨X, hx, hcount⟩ := h1 T ht (max 1 X₀)
  let R := (Ico X (2 * X)).filter fun n =>
    ∀ u ∈ T, u.1 * n + u.2 < (u.1 * n + u.2).minFac ^ 3
  let f (n : ℕ) (u : ℕ × ℕ) := -liouville (u.1 * n + u.2)
  let L : ℤ := (Nat.log 2 X : ℤ) ^ (T.card + 1)
  let A : ℤ := 2 ^ T.card
  let m (U : Finset (ℕ × ℕ)) : ℤ := ∑ n ∈ R, ∏ u ∈ U, f n u
  have hxpos : 0 < (X : ℤ) := by omega
  have ha : 0 < A := by unfold A; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  have hzero : 2 * (X : ℤ) ≤ L * m ∅ := by
    simp only [m, prod_empty, sum_const, nsmul_eq_mul, mul_one, L]
    change 2 * X ≤ (Nat.log 2 X) ^ (T.card + 1) * R.card at hcount
    exact_mod_cast hcount
  let P := T.powerset.erase ∅
  have htail : -(A * X) ≤ ∑ U ∈ P, A * L * m U := by
    have hc : (P.card : ℤ) ≤ A := by
      have hle : P.card ≤ 2 ^ T.card := card_powerset T ▸ card_le_card (erase_subset ∅ T.powerset)
      unfold A
      exact_mod_cast hle
    calc
      -(A * X) ≤ -((P.card : ℤ) * X) := neg_le_neg (mul_le_mul_of_nonneg_right hc hxpos.le)
      _ = ∑ _U ∈ P, -(X : ℤ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro U hU
        obtain ⟨hu, hsub⟩ := mem_erase.mp hU
        exact hcorr X (by omega) U (mem_powerset.mp hsub) (nonempty_iff_ne_empty.mpr hu)
  have mass : 0 < ∑ n ∈ R, ∏ u ∈ T, (1 + f n u) := by
    simp_rw [prod_one_add]
    rw [sum_comm]
    change 0 < ∑ U ∈ T.powerset, m U
    have hmain := mul_le_mul_of_nonneg_left hzero ha.le
    have hpos := mul_pos ha hxpos
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hl) hn
    rw [mul_sum, ← sum_erase_add _ _ (mem_powerset.mpr (empty_subset T))] at he
    change (∑ U ∈ P, A * L * m U) + A * L * m ∅ ≤ 0 at he
    linarith only [he, hmain, hpos, htail]
  obtain ⟨n, hn, hnz⟩ := exists_ne_zero_of_sum_ne_zero mass.ne'
  obtain ⟨hnx, hrough⟩ := mem_filter.mp hn
  have hnpos : 1 ≤ n := by have := (mem_Ico.mp hnx).1; omega
  refine ⟨n, ?_⟩
  intro u hu
  by_contra hc
  have hl := Nat.le_mul_of_pos_left n (ht u hu).1
  have hb := (ht u hu).2.1
  have hs := sign_of_rough_composite (by omega) (hrough u hu) hc
  exact hnz (prod_eq_zero hu (by simp [f, hs]))

lemma avoid_small (S : Finset (ℕ × ℤ))
    (hloc : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧
      ∀ u ∈ S, ¬ (p : ℤ) ∣ (u.1 : ℤ) * (r : ℤ) + u.2) (B : ℕ) :
    ∃ r : ℕ, B ≤ r ∧ ∀ p : ℕ, p.Prime → p ≤ S.card →
      ∀ u ∈ S, ¬ (p : ℤ) ∣ (u.1 : ℤ) * (r : ℤ) + u.2 := by
  let P := S.card.primesLE
  have prime : ∀ p ∈ P, Nat.Prime p := fun _ h => (Nat.mem_primesLE.mp h).2
  have avail : ∀ p : ℕ, ∃ r : ℕ, r ≤ p ∧ (p ∈ P →
      ∀ u ∈ S, ¬ (p : ℤ) ∣ (u.1 : ℤ) * (r : ℤ) + u.2) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨r, hr, h⟩ := hloc p (prime p hp)
      exact ⟨r, hr.le, fun _ => h⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hp h).elim⟩
  choose a ha using avail
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a id P
    (fun p h => (prime p h).ne_zero)
    (fun p hp q hq h => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr h)
  refine ⟨b + S.card.factorial * B, (Nat.le_mul_of_pos_left B
    (Nat.factorial_pos _)).trans (Nat.le_add_left _ _), ?_⟩
  intro p hp hle u hu
  have hmem : p ∈ P := Nat.mem_primesLE.mpr ⟨hle, hp⟩
  have hmod : b + S.card.factorial * B ≡ a p [MOD p] := by
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
      (Nat.dvd_factorial hp.pos hle) B)
    simpa using (hz.add_left b).trans (by simpa using hb p hmem : b + 0 ≡ a p [MOD p])
  have h := ((Int.natCast_modEq_iff.mpr hmod).mul_left (u.1 : ℤ)).add_right u.2
  exact fun hd => (ha p).2 hmem u hu (h.dvd_iff.mp hd)

theorem main : H1 → H2 → OMA.R_Dickson_dickson_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 S hprim hloc _ N
  let L := S.sup (fun u => u.2.natAbs)
  obtain ⟨r, hr, havoid⟩ := avoid_small S hloc (max N (L + 1))
  let W := S.card.factorial
  let g (u : ℕ × ℤ) := (u.1 * W, ((u.1 : ℤ) * r + u.2).toNat)
  have pos : ∀ u ∈ S, 0 < (u.1 : ℤ) * r + u.2 := by
    intro u hu
    have hl : u.2.natAbs ≤ L := le_sup (f := fun v : ℕ × ℤ => v.2.natAbs) hu
    have hm : (r : ℤ) ≤ (u.1 : ℤ) * r := by
      exact_mod_cast Nat.le_mul_of_pos_left r (hprim u hu).1
    omega
  have cast : ∀ u ∈ S, ((g u).2 : ℤ) = (u.1 : ℤ) * r + u.2 :=
    fun u hu => Int.toNat_of_nonneg (pos u hu).le
  have norm : ∀ v ∈ S.image g, 0 < v.1 ∧ 0 < v.2 ∧ v.1.Coprime v.2 ∧
      (S.image g).card.factorial ∣ v.1 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    have hp : 0 < (g u).2 := by
      have h := pos u hu
      rw [← cast u hu] at h
      exact_mod_cast h
    refine ⟨Nat.mul_pos (hprim u hu).1 (Nat.factorial_pos _), hp,
      Nat.coprime_of_dvd ?_, dvd_mul_of_dvd_right
        (Nat.factorial_dvd_factorial card_image_le) _⟩
    intro p pp hd he
    have hd' := Int.natCast_dvd_natCast.mpr he
    rw [cast u hu] at hd'
    rcases pp.dvd_mul.mp (show p ∣ u.1 * W from hd) with hpa | hpw
    · have hpb : (p : ℤ) ∣ u.2 :=
        (Int.dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpa)
          (r : ℤ))).mp hd'
      have hcop := ((hprim u hu).2.of_dvd_left hpa)
      exact (pp.coprime_iff_not_dvd.mp hcop)
        (by simpa using Int.natAbs_dvd_natAbs.mpr hpb)
    · exact havoid p pp (pp.dvd_factorial.mp hpw) u hu hd'
  obtain ⟨n, hn⟩ := extract_tuple h1 h2 _ norm
  refine ⟨r + W * n, by omega, ?_⟩
  intro u hu
  refine ⟨(g u).1 * n + (g u).2, hn _ (mem_image_of_mem g hu), ?_⟩
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cast u hu]
  change (u.1 : ℤ) * (r + W * (n : ℤ)) + u.2 =
    ((u.1 * W : ℕ) : ℤ) * n + ((u.1 : ℤ) * r + u.2)
  push_cast
  ring

end OMA.R_Dickson_dickson_conjecture_R1_H2_R1_H2_R1
