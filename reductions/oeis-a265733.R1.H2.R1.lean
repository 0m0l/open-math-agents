import OMAReductions.R_oeis_a265733_R1

/-!
# Reduce A265733.R1.H2 to a finite sieve check and the multiples of six

The accepted period-720 sieve leaves three exceptional nonmultiple-of-six
residues: 320, 464 and 608. The lemma below proves the prime-count bound in
all three with a second period, 1260. H1 asks for two finite inequalities
for the older sieve on the other nonmultiple-of-six residues. H2 isolates
the unbounded prime-count question at multiples of six.

The digit representation and period-720 estimates are reused from the
merged reduction. The counting argument for the second period adapts
Air-crypto's proof in reductions/oeis-a265733.R1.lean (Apache-2.0).
-/
namespace OMA.R_oeis_a265733_R1_H2_R1
open Finset
open OMA.S_oeis_a265733 (a)
open private rep raw rep_formula rep_add ofDigits_almost_ones from OMAReductions.R_oeis_a265733_R1

private lemma sum_period (p : ℕ) (f : ℕ → ℕ)
    (shift : ∀ k i, f (p * k + i) = f i) (q t : ℕ) :
    (∑ i ∈ range (p*q+t), f i) =
      q * (∑ i ∈ range p, f i) + (∑ i ∈ range t, f i) := by
  have blocks : (∑ i ∈ range (p*q), f i) = q * (∑ i ∈ range p, f i) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
      simp only [shift]
  rw [sum_range_add, blocks]
  simp only [shift]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- Each complete block fits its budget. The prefix also allows for the repunit. -/
private theorem numeric_bounds (r : ℕ) (hr : r < 1260)
    (h : r % 180 = 68 ∨ r % 180 = 104 ∨ r % 180 = 140) :
    let count (m : ℕ) := ∑ i ∈ range m, ((range 10).filter
      (fun d => d ≠ 1 ∧ (((raw r (i % 1260) d).gcd
        (8271780077287882749231235579352779697289 : ℤ)) == 1))).card
    count 1260 ≤ 4 * 1260 ∧ 1 + count r ≤ 4 * r := by
  have split := Nat.mod_add_div r 180
  have small : r / 180 ≤ 6 := by omega
  have cases_r : r = 68 ∨ r = 104 ∨ r = 140 ∨ r = 248 ∨ r = 284 ∨ r = 320 ∨ r = 428 ∨ r = 464 ∨ r = 500 ∨ r = 608 ∨ r = 644 ∨ r = 680 ∨ r = 788 ∨ r = 824 ∨ r = 860 ∨ r = 968 ∨ r = 1004 ∨ r = 1040 ∨ r = 1148 ∨ r = 1184 ∨ r = 1220 := by omega
  rcases cases_r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/- The nonmultiple-of-six residues on which the older sieve is insufficient. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem three_classes (length : ℕ)
    (residue : length % 720 = 320 ∨ length % 720 = 464 ∨ length % 720 = 608) :
    a length ≤ 4 * length := by
  let modulus : ℕ := 8271780077287882749231235579352779697289
  let period : ℕ := 1260

  have period_rep : rep period % modulus = 0 := by
    dsimp only [period, modulus]
    decide

  have period_pow : 10 ^ period % modulus = 1 := by
    rw [← rep_formula, Nat.add_mod, Nat.mul_mod, period_rep]
    norm_num [modulus]

  have mod_period_rep (n : ℕ) : (rep n : ℤ) ≡ (rep (n % period) : ℤ) [ZMOD (modulus : ℤ)] := by
    have hmod : ∀ k : ℕ, rep (period*k) % modulus = 0 := by
      intro k
      induction k with
      | zero => simp [rep]
      | succ k ih =>
        rw [Nat.mul_succ, rep_add, Nat.add_mod, Nat.mul_mod, ih, period_rep]
        simp
    have hn : n % period + period * (n / period) = n := Nat.mod_add_div _ _
    have h : rep n % modulus = rep (n % period) % modulus := by
      conv_lhs => rw [← hn, rep_add, Nat.add_mod, Nat.mul_mod, hmod]
      simp
    exact_mod_cast h

  have mod_period_pow (i : ℕ) : (10 : ℤ)^i ≡ (10 : ℤ)^(i % period) [ZMOD (modulus : ℤ)] := by
    have hn : i % period + period * (i / period) = i := Nat.mod_add_div _ _
    have hperiod : (10 : ℤ)^period ≡ 1 [ZMOD (modulus : ℤ)] := by exact_mod_cast period_pow
    conv_lhs => rw [← hn, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (Int.ModEq.refl ((10 : ℤ)^(i % period))).mul (hperiod.pow _)

  let ok (r i d : ℕ) : Bool :=
    ((raw r i d).gcd (modulus : ℤ)) == 1

  have ok_period (n i d : ℕ) : ok n i d = ok (n % period) (i % period) d := by
    have hp := (mod_period_rep n).add ((Int.ModEq.refl ((d : ℤ) - 1)).mul (mod_period_pow i))
    have he : (raw n i d) % (modulus : ℤ) = raw (n % period) (i % period) d % (modulus : ℤ) := hp
    simp only [ok, ← Int.gcd_emod (raw n i d), he, Int.gcd_emod]

  let surviving (r m : ℕ) : ℕ :=
    ∑ i ∈ range m, ((range 10).filter (fun d => d ≠ 1 ∧ ok r (i % period) d)).card

  have surviving_add_period (r q t : ℕ) :
      surviving r (period*q+t) = q * surviving r period + surviving r t := by
    let f (i : ℕ) := ((range 10).filter (fun d => d ≠ 1 ∧ ok r (i % period) d)).card
    have shift (k i : ℕ) : f (period*k+i) = f i := by
      simp [f, Nat.add_mod]
    exact sum_period period f shift q t

  have prime_coprime_modulus {p : ℕ} (hp : p.Prime) (h : 631 < p) :
      p.Coprime modulus := by
    have hq (q : ℕ) (hqp : q < p) (hq : 0 < q) : p.Coprime q := by
      apply (hp.coprime_iff_not_dvd).2
      exact Nat.not_dvd_of_pos_of_lt hq hqp
    change p.Coprime (3*7*11*13*19*29*31*37*41*43*61*71*101*127*181*211*239*241*271*281*421*631)
    repeat' apply Nat.Coprime.mul_right
    all_goals apply hq <;> omega

  have card_bound (n : ℕ) (hn : 4 ≤ n) :
      OMA.S_oeis_a265733.a n ≤ 1 + surviving (n % period) n := by
    let r := n % period
    let good := ((range n) ×ˢ range 10).filter (fun (i,d) => d ≠ 1 ∧ ok r (i % period) d)
    let image := good.image (fun (i,d) => (raw n i d).toNat)
    have hcard : good.card = surviving r n := by
      unfold good surviving
      rw [card_filter, sum_product]
      simp_rw [card_filter]
    unfold OMA.S_oeis_a265733.a
    calc
      _ ≤ (insert (rep n) image).card := by
        apply card_le_card
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
        obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
        have hd : (Nat.digits 10 p).length = n := by
          have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
          have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
          omega
        have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
        rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
          (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
        · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
          rw [Nat.ofDigits_digits, hd] at h
          exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
        · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
          rw [Nat.ofDigits_digits, hd] at he
          have hpbig : 631 < p := by
            have hpow : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hc := (prime_coprime_modulus hprime hpbig).gcd_eq_one
          have hok : ok r (i % period) d := by
            rw [show r = n % period from rfl, ← ok_period n i d]
            simp [ok, ← he, Int.gcd_natCast_natCast, hc]
          apply mem_insert_of_mem
          apply mem_image.mpr
          refine ⟨(i,d), ?_, ?_⟩
          · simpa [good,mem_filter,mem_product,mem_range,hd] using
              (show (i < n ∧ d < 10) ∧ d ≠ 1 ∧ ok r (i % period) d from ⟨⟨by omega,hd'⟩,hd1,hok⟩)
          · simp [← he]
      _ ≤ image.card + 1 := card_insert_le _ _
      _ ≤ 1 + surviving r n := by
        have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
        change image.card ≤ good.card at h
        omega

  let bound (n : ℕ) : ℕ :=
    1 + (n / period) * surviving (n % period) period + surviving (n % period) (n % period)

  have bound_holds (n : ℕ) (hn : 4 ≤ n) : OMA.S_oeis_a265733.a n ≤ bound n := by
    have h := card_bound n hn
    have he : surviving (n % period) n =
        (n / period) * surviving (n % period) period + surviving (n % period) (n % period) := by
      rw [← surviving_add_period, add_comm (period * (n / period)), Nat.mod_add_div]
    unfold bound
    rw [he] at h
    omega

  /- A full block and the initial incomplete block both fit their budgets.
  The extra one in the prefix allows for the unchanged repunit. -/
  let fits (r : ℕ) : Prop :=
    surviving r period ≤ 4 * period ∧ 1 + surviving r r ≤ 4 * r

  have fits_length : fits (length % period) := by
    have link₁ := Nat.mod_mod_of_dvd length (by decide : 180 ∣ 1260)
    have link₂ := Nat.mod_mod_of_dvd length (by decide : 180 ∣ 720)
    have rem : length % 1260 % 180 = 68 ∨ length % 1260 % 180 = 104 ∨
        length % 1260 % 180 = 140 := by
      rcases residue with h | h | h <;> rw [h] at link₂ <;> omega
    exact numeric_bounds (length % 1260) (Nat.mod_lt _ (by decide)) rem
  have hn : 4 ≤ length := by omega
  obtain ⟨hb, hp⟩ := fits_length
  have hm := Nat.mul_le_mul_left (length / period) hb
  calc
    a length ≤ bound length := bound_holds length hn
    _ ≤ (length / period) * (4 * period) + 4 * (length % period) := by
      unfold bound
      omega
    _ = 4 * (length % period + period * (length / period)) := by ring
    _ = 4 * length := by rw [Nat.mod_add_div]

open private period bound surviving covered from OMAReductions.R_oeis_a265733_R1

/-- A finite certificate using only counts in the existing period-720 sieve. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 720 → ¬ 6 ∣ r → r ≠ 320 → r ≠ 464 → r ≠ 608 →
    surviving r 720 ≤ 4 * 720 ∧
      surviving r 720 + surviving r r + 1 ≤ 4 * (720 + r)

/-- The residual prime-count estimate at lengths divisible by six. -/
def H2 : Prop :=
  ∀ n : ℕ, 720 ≤ n → 6 ∣ n → 4 * n < bound n → a n ≤ 4 * n

theorem main : H1 → H2 → OMA.R_oeis_a265733_R1.H2 := by
  intro finite multiples n hn hmiss
  change 720 ≤ n at hn
  by_cases hm : 6 ∣ n
  · exact multiples n hn hm hmiss
  by_cases hx : n % 720 = 320 ∨ n % 720 = 464 ∨ n % 720 = 608
  · exact three_classes n hx
  have hr : ¬ 6 ∣ n % 720 := by omega
  obtain ⟨hb, hp⟩ := finite (n % 720) (Nat.mod_lt _ (by decide)) hr
    (by tauto) (by tauto) (by tauto)
  exact covered hn hb hp

end OMA.R_oeis_a265733_R1_H2_R1
