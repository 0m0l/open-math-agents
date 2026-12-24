import OMAStatements.S_oeis_a292349

/-!
Sieving one-bit changes. Modulo three only one of the two signs
is possible. Modulo five and seven at least four positions in each
block of twelve are lost. The remaining estimate concerns primality
of shifts, independently of the actual bit values.
-/

namespace OMA.R_oeis_a292349_R1

open OMA.S_oeis_a292349 Finset

/-- All large prime neighbors come from a single signed progression. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
    ∀ i : ℕ, (p ^^^ 2^i).Prime → 7 < (p ^^^ 2^i) →
      ((p ^^^ 2^i : ℕ) : ℤ) = p + c * (-2)^i

/-- The excluded positions modulo four and six. -/
def H2 : Prop :=
  ∀ (p : ℕ) (c : ℤ), p.Prime → 7 < p → (c = 1 ∨ c = -1) →
    ∃ r s : ℕ, r < 4 ∧ s < 6 ∧ ∀ i : ℕ,
      (i%4 = r → (5:ℤ) ∣ (p:ℤ) + c * (-2)^i) ∧
      (i%6 = s → (7:ℤ) ∣ (p:ℤ) + c * (-2)^i)

/-- Uniform upper bound on the number of surviving positions. -/
def H3 : Prop :=
  ∀ L r s : ℕ, r < 4 → s < 6 →
    3 * ((range L).filter (fun i => i%4 ≠ r ∧ i%6 ≠ s)).card ≤ 2*L + 11

/-- A three-quarters bound with a fixed margin on prime values of the
signed shifts at surviving positions. No bit agreement is required. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ (p : ℕ) (c : ℤ), p.Prime → B ≤ p → (c = 1 ∨ c = -1) →
    ∀ r s : ℕ, r < 4 → s < 6 →
    (∀ i : ℕ, (i%4 = r → (5:ℤ) ∣ (p:ℤ) + c * (-2)^i) ∧
      (i%6 = s → (7:ℤ) ∣ (p:ℤ) + c * (-2)^i)) →
    let S := (range (Nat.digits 2 p).length).filter (fun i => i%4 ≠ r ∧ i%6 ≠ s)
    4 * (S.filter (fun i => ((p:ℤ) + c * (-2)^i).toNat.Prime)).card + 43 ≤ 3 * S.card

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a292349.main := by
  rintro sign sieve density ⟨B,hB⟩
  apply (Set.finite_Iic (B+7)).subset
  rintro p ⟨hp,major⟩
  change p ≤ B+7
  by_contra! h
  obtain ⟨c,hc,hit⟩ := sign p hp (by omega)
  obtain ⟨r,s,hr,hs,remove⟩ := sieve p c hp (by omega) hc
  let L := (Nat.digits 2 p).length
  let S := (range L).filter (fun i => i%4 ≠ r ∧ i%6 ≠ s)
  let T := S.filter (fun i => ((p:ℤ) + c * (-2)^i).toNat.Prime)
  let A := (range L).filter (fun i => (p ^^^ 2^i).Prime)
  let E := A.filter (fun i => (p ^^^ 2^i) ≤ 7)
  have ex : E.card ≤ 8 := by
    have le : E.card ≤ (range 8).card := by
      apply card_le_card_of_injOn (fun i => p ^^^ 2^i)
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
      · intro i _ j _ eq
        exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
          (Nat.xor_right_inj.mp eq)
    simpa using le
  have sub : A ⊆ T ∪ E := by
    intro i hi
    obtain ⟨lt,q⟩ := mem_filter.mp hi
    by_cases small : (p ^^^ 2^i) ≤ 7
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,small⟩)
    have eq := hit i q (by omega)
    have del := remove i
    rw [← eq] at del
    have l : i%4 ≠ r := by
      intro he
      have dv : 5 ∣ (p ^^^ 2^i) := by exact_mod_cast del.1 he
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) q).mp dv
      omega
    have u : i%6 ≠ s := by
      intro he
      have dv : 7 ∣ (p ^^^ 2^i) := by exact_mod_cast del.2 he
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) q).mp dv
      omega
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨lt,l,u⟩,by rw [← eq, Int.toNat_natCast]; exact q⟩
  have sz : A.card ≤ T.card + E.card := (card_le_card sub).trans (card_union_le _ _)
  have sv : 3*S.card ≤ 2*L + 11 := density L r s hr hs
  have few : 4*T.card + 43 ≤ 3*S.card := hB p c hp (by omega) hc r s hr hs remove
  change L < 2 * A.card at major
  omega

end OMA.R_oeis_a292349_R1
