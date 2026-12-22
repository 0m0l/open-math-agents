import OMAStatements.S_mo_497324

/-!
Are the multiplicative orders of 2 and 3 coprime for infinitely many primes? — R1 Reduction

Source: https://mathoverflow.net/questions/497324 (2025).
Credit: @jagraj28

This reduction establishes unconditional nonemptiness, quadratic-residue necessity, and a
modulo-24 congruence obstruction for OEIS A344202 primes (`5 ≤ q`, `q.Prime`, with
`Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))`), and splits the unbounded witness
existence problem into even and odd threshold regimes:
1. Explicit OEIS A344202 witness `q = 683`:
   - `prime_683`, `orderOf_two_683` (`= 22`), `orderOf_three_683` (`= 31`),
     `coprime_orders_683`, and `set_nonempty_683`: proves the target prime set is nonempty.
2. Euler-criterion parity and Quadratic Reciprocity mod-24 obstruction:
   - `isSquare_of_odd_orderOf`: for any prime `5 ≤ q` and `a : ZMod q` (`a ≠ 0`),
     `Odd (orderOf a) → IsSquare a`.
   - `odd_orderOf_two_or_three` and `isSquare_two_or_three`: coprimality of `orderOf (2 : ZMod q)`
     and `orderOf (3 : ZMod q)` forces at least one order to be odd, hence
     `IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)`.
   - `isSquare_two_iff`, `isSquare_three_iff`, `isSquare_two_or_three_iff_mod_24`, and
     `mod_24_obstruction`: proves `IsSquare (2 : ZMod q) ↔ q % 8 = 1 ∨ q % 8 = 7`,
     `IsSquare (3 : ZMod q) ↔ q % 12 = 1 ∨ q % 12 = 11`, and the exact equivalence
     `(IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ↔ (q % 24 ≠ 5 ∧ q % 24 ≠ 19)`,
     ruling out residue classes `5` and `19` modulo `24` unconditionally.
3. Equivalence with unbounded threshold witnesses (`infinite_iff_forall_gt`) and two-way
   threshold-parity split (`H1` for `Even N`, `H2` for `Odd N`).
-/

namespace OMA.R_mo_497324_R1

private lemma prime_683 : Nat.Prime 683 := by norm_num

private lemma orderOf_two_683 : orderOf (2 : ZMod 683) = 22 := by
  refine (orderOf_eq_iff (by decide : 0 < 22)).mpr ⟨by decide, fun m hm_lt hm_pos => ?_⟩
  interval_cases m <;> decide

private lemma orderOf_three_683 : orderOf (3 : ZMod 683) = 31 := by
  have hdvd : orderOf (3 : ZMod 683) ∣ 31 :=
    orderOf_dvd_of_pow_eq_one (by decide : (3 : ZMod 683) ^ 31 = 1)
  have hp31 : Nat.Prime 31 := by norm_num
  rcases hp31.eq_one_or_self_of_dvd (orderOf (3 : ZMod 683)) hdvd with h1 | h31
  · have heq1 : (3 : ZMod 683) = 1 := orderOf_eq_one_iff.mp h1
    exact absurd heq1 (by decide)
  · exact h31

private lemma coprime_orders_683 :
    Nat.Coprime (orderOf (2 : ZMod 683)) (orderOf (3 : ZMod 683)) := by
  rw [orderOf_two_683, orderOf_three_683]
  decide

private lemma set_nonempty_683 :
    (683 : ℕ) ∈ {q : ℕ | q.Prime ∧ 5 ≤ q ∧
      Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))} :=
  ⟨prime_683, by omega, coprime_orders_683⟩

private lemma two_ne_zero_zmod {q : ℕ} (hq5 : 5 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h0
  have hcast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hcast
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma three_ne_zero_zmod {q : ℕ} (hq5 : 5 ≤ q) : (3 : ZMod q) ≠ 0 := by
  intro h0
  have hcast : ((3 : ℕ) : ZMod q) = 0 := by simpa using h0
  have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp hcast
  have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma isSquare_of_odd_orderOf_aux {q : ℕ} [Fact q.Prime] (hq : q.Prime) (hq5 : 5 ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (hodd : Odd (orderOf a)) :
    IsSquare a := by
  have hnot2 : ¬ (2 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hsub : q - 1 = 2 * (q / 2) := by omega
  have hdvd_sub : orderOf a ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha
  rw [hsub] at hdvd_sub
  have hcop2 : Nat.Coprime (orderOf a) 2 := by
    refine ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ?_).symm
    rcases hodd with ⟨k, hk⟩
    omega
  have hdvd_half : orderOf a ∣ q / 2 := hcop2.dvd_of_dvd_mul_left hdvd_sub
  rcases hdvd_half with ⟨m, hm⟩
  have hpow : a ^ (q / 2) = 1 := by
    rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
  exact (ZMod.euler_criterion q ha).mpr hpow

private lemma isSquare_of_odd_orderOf {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (hodd : Odd (orderOf a)) :
    IsSquare a :=
  @isSquare_of_odd_orderOf_aux q (Fact.mk hq) hq hq5 a ha hodd

private lemma odd_orderOf_two_or_three {q : ℕ}
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    Odd (orderOf (2 : ZMod q)) ∨ Odd (orderOf (3 : ZMod q)) := by
  rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with he2 | ho2
  · rcases Nat.even_or_odd (orderOf (3 : ZMod q)) with he3 | ho3
    · exfalso
      have hd2 : 2 ∣ orderOf (2 : ZMod q) := by
        rcases he2 with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      have hd3 : 2 ∣ orderOf (3 : ZMod q) := by
        rcases he3 with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      have hdg : 2 ∣ Nat.gcd (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q)) :=
        Nat.dvd_gcd hd2 hd3
      rw [hcop.gcd_eq_one] at hdg
      omega
    · exact Or.inr ho3
  · exact Or.inl ho2

private lemma isSquare_two_or_three {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q) := by
  rcases odd_orderOf_two_or_three hcop with ho2 | ho3
  · exact Or.inl (isSquare_of_odd_orderOf hq hq5 (two_ne_zero_zmod hq5) ho2)
  · exact Or.inr (isSquare_of_odd_orderOf hq hq5 (three_ne_zero_zmod hq5) ho3)

private lemma isSquare_two_iff_aux {q : ℕ} [Fact q.Prime] (hq5 : 5 ≤ q) :
    IsSquare (2 : ZMod q) ↔ q % 8 = 1 ∨ q % 8 = 7 :=
  ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)

private lemma isSquare_two_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsSquare (2 : ZMod q) ↔ q % 8 = 1 ∨ q % 8 = 7 :=
  @isSquare_two_iff_aux q (Fact.mk hq) hq5

private lemma isSquare_one_zmod3 : IsSquare ((1 : ℕ) : ZMod 3) := ⟨1, by decide⟩

private lemma not_isSquare_two_zmod3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  change ¬ IsSquare (2 : ZMod 3)
  rw [@ZMod.euler_criterion 3 (Fact.mk (by decide : Nat.Prime 3)) 2 (by decide)]
  decide

private lemma isSquare_three_iff_aux {q : ℕ} [Fact q.Prime] [Fact (Nat.Prime 3)]
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsSquare (3 : ZMod q) ↔ q % 12 = 1 ∨ q % 12 = 11 := by
  have hnot2 : ¬ (2 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hnot3 : ¬ (3 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hcast : ((3 : ℕ) : ZMod q) = (3 : ZMod q) := Nat.cast_ofNat
  rcases hmod4 with hq4 | hq4
  · rw [← hcast, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 (by decide : (3 : ℕ) ≠ 2),
      ← ZMod.natCast_mod q 3]
    rcases hmod3 with hq3 | hq3
    · rw [hq3]
      exact ⟨fun _ => Or.inl (by omega), fun _ => isSquare_one_zmod3⟩
    · rw [hq3]
      exact ⟨fun h => absurd h not_isSquare_two_zmod3, fun h => by omega⟩
  · rw [← hcast,
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hq4 (by decide : (3 : ℕ) % 4 = 3)
        (by omega : q ≠ 3),
      ← ZMod.natCast_mod q 3]
    rcases hmod3 with hq3 | hq3
    · rw [hq3]
      exact ⟨fun h => absurd isSquare_one_zmod3 h, fun h => by omega⟩
    · rw [hq3]
      exact ⟨fun _ => Or.inr (by omega), fun _ => not_isSquare_two_zmod3⟩

private lemma isSquare_three_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsSquare (3 : ZMod q) ↔ q % 12 = 1 ∨ q % 12 = 11 :=
  @isSquare_three_iff_aux q (Fact.mk hq) (Fact.mk (by decide : Nat.Prime 3)) hq hq5

private lemma isSquare_two_or_three_iff_mod_24 {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ↔ (q % 24 ≠ 5 ∧ q % 24 ≠ 19) := by
  have hnot2 : ¬ (2 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hnot3 : ¬ (3 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  rw [isSquare_two_iff hq hq5, isSquare_three_iff hq hq5]
  set r := q % 24
  have hr_lt : r < 24 := Nat.mod_lt q (by decide)
  have hq_eq : q = 24 * (q / 24) + r := (Nat.div_add_mod q 24).symm
  have hr2 : r % 2 = 1 := by omega
  have hr3 : r % 3 ≠ 0 := by omega
  have hm8 : q % 8 = r % 8 := by omega
  have hm12 : q % 12 = r % 12 := by omega
  rw [hm8, hm12]
  interval_cases r <;> omega

private lemma mod_24_obstruction {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    (q % 24 ≠ 5 ∧ q % 24 ≠ 19) ∧ (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) := by
  have hsq := isSquare_two_or_three hq hq5 hcop
  exact ⟨(isSquare_two_or_three_iff_mod_24 hq hq5).mp hsq, hsq⟩

private lemma infinite_iff_forall_gt :
    {q : ℕ | q.Prime ∧ 5 ≤ q ∧
      Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))}.Infinite ↔
    ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
      (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
      Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q)) := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro hinf N
    rcases hinf N with ⟨q, ⟨hq, hq5, hcop⟩, hgt⟩
    rcases mod_24_obstruction hq hq5 hcop with ⟨⟨hm5, hm19⟩, hsq⟩
    exact ⟨q, hgt, hq, hq5, hm5, hm19, hsq, hcop⟩
  · intro hall N
    rcases hall N with ⟨q, hgt, hq, hq5, _, _, _, hcop⟩
    exact ⟨q, ⟨hq, hq5, hcop⟩, hgt⟩

/-- Existence of OEIS A344202 primes `q > N` (carrying their Quadratic Reciprocity and mod-`24`
invariants) above every even threshold `N`. -/
def H1 : Prop :=
  ∀ N : ℕ, Even N → ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
    Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))

/-- Existence of OEIS A344202 primes `q > N` (carrying their Quadratic Reciprocity and mod-`24`
invariants) above every odd threshold `N`. -/
def H2 : Prop :=
  ∀ N : ℕ, Odd N → ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
    Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_497324.main := by
  intro h1 h2
  rw [infinite_iff_forall_gt]
  intro N
  rcases Nat.even_or_odd N with heven | hodd
  · exact h1 N heven
  · exact h2 N hodd

end OMA.R_mo_497324_R1
