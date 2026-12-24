import OMAStatements.S_oeis_a160023

/-!
# A160023 via a sieve and a balanced semiprime estimate

Credit: @teamwong111

Take X = t^9 and F(p) = p^4 + 2482. Let B consist of the primes in (X, 2X]
for which F has no prime divisor up to t. Split the composite values at the
cube root of F. Above that cutoff, the only possible loss is a product of
two primes on opposite sides of p². The finite inequality below leaves at
least one prime value per 80 members of B when both loss bounds hold.

H1 is a weak form of the lower sieve bound in P.-H. Kao, arXiv:1606.03505,
section 5, with alpha = 1/36. The polynomial is Eisenstein at 2 and the
two test arguments 1 and 2 give coprime products 2483 and 4996.
H2 and H3 are open estimates. For motivation only, the random rough integer
model predicts proportions 1 - (1 + log 2)/(36 exp(-gamma)) and
(log 2)/(36 exp(-gamma)), about 0.916 and 0.034 respectively.
-/

namespace OMA.R_oeis_a160023_R2

open Finset
open scoped Classical

/-- A nonempty sifted set at every sufficiently large scale. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    0 < ((Ioc (t ^ 9) (2 * t ^ 9)).filter fun p =>
      p.Prime ∧ t < (p ^ 4 + 2482).minFac).card

/-- On arbitrarily large scales, at most 15/16 are lost up to the cube root. -/
def H2 : Prop :=
  ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    let B := (Ioc (t ^ 9) (2 * t ^ 9)).filter fun p =>
      p.Prime ∧ t < (p ^ 4 + 2482).minFac
    16 * (B.filter fun p => (p ^ 4 + 2482).minFac ^ 3 ≤ p ^ 4 + 2482).card ≤
      15 * B.card

/-- Upper bound for balanced prime factorizations of the shifted fourth power. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let P := (Ioc (t ^ 9) (2 * t ^ 9)).filter Nat.Prime
    20 * (P.filter fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
      q ≤ p ^ 2 ∧ p ^ 2 < r ∧ p ^ 4 + 2482 < q ^ 3 ∧ p ^ 4 + 2482 = q * r).card ≤
      ((Ioc (t ^ 9) (2 * t ^ 9)).filter fun p =>
        p.Prime ∧ t < (p ^ 4 + 2482).minFac).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA135508.conjecture.R1.H2.R2.lean#L107-L127 (via LTS Wiki)
-- Adapted to retain the ordered factors and the lower bound on the smaller one.
lemma large_factors {n : ℕ} (h : 2 ≤ n) (hc : ¬n.Prime) (hs : n < n.minFac ^ 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ n < q ^ 3 ∧ n = q * r := by
  let q := n.minFac
  let r := n / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have prod : q * r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hc
  refine ⟨q, r, hq, ?_, hqr, hs, prod.symm⟩
  by_contra hr
  have hr2 : 2 ≤ r := hq.two_le.trans hqr
  have rdvd : r ∣ n := prod ▸ dvd_mul_left r q
  have least : q ≤ r.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
      ((Nat.minFac_dvd r).trans rdvd)
  have bound : q ^ 2 ≤ r := (Nat.pow_le_pow_left least 2).trans
    (Nat.minFac_sq_le_self (by omega) hr)
  apply hs.not_ge
  calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left q bound
    _ = n := prod

lemma straddle {p q r : ℕ} (hp : 36 ≤ p) (hqr : q ≤ r)
    (he : p ^ 4 + 2482 = q * r) : q ≤ p ^ 2 ∧ p ^ 2 < r := by
  have hsq : 36 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have upper : p ^ 4 + 2482 < (p ^ 2 + 1) * (p ^ 2 + 1) := by linarith
  constructor
  · by_contra! h
    have h' : p ^ 2 + 1 ≤ q := h
    exact upper.not_ge (he.symm ▸ Nat.mul_le_mul h' (h'.trans hqr))
  · by_contra! h
    have h' := Nat.mul_le_mul (hqr.trans h) h
    nlinarith

lemma sieve_gap {b m s g : ℕ} (h : b ≤ m + s + g)
    (hm : 16 * m ≤ 15 * b) (hs : 20 * s ≤ b) : b ≤ 80 * g := by
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160023.main := by
  rintro ⟨u, hu⟩ hm ⟨v, hv⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, hm'⟩ := hm (N + u + v + 36)
  have ht9 : t ≤ t ^ 9 := le_self_pow (by omega) (by decide)
  let I := Ioc (t ^ 9) (2 * t ^ 9)
  let B := I.filter fun p => p.Prime ∧ t < (p ^ 4 + 2482).minFac
  let M := B.filter fun p => (p ^ 4 + 2482).minFac ^ 3 ≤ p ^ 4 + 2482
  let S := (I.filter Nat.Prime).filter fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
    q ≤ p ^ 2 ∧ p ^ 2 < r ∧ p ^ 4 + 2482 < q ^ 3 ∧ p ^ 4 + 2482 = q * r
  let G := B.filter fun p => (p ^ 4 + 2482).Prime
  have cover : B ⊆ (M ∪ S) ∪ G := by
    intro p hp
    obtain ⟨hi, hprime, _⟩ := mem_filter.mp hp
    have hpt : t ^ 9 < p := (mem_Ioc.mp hi).1
    rw [mem_union, mem_union]
    by_cases hg : (p ^ 4 + 2482).Prime
    · exact Or.inr (mem_filter.mpr ⟨hp, hg⟩)
    left
    rcases le_or_gt ((p ^ 4 + 2482).minFac ^ 3) (p ^ 4 + 2482) with h | h
    · exact Or.inl (mem_filter.mpr ⟨hp, h⟩)
    obtain ⟨q, r, hq, hr, hqr, hcube, he⟩ := large_factors (by omega) hg h
    obtain ⟨hl, hu'⟩ := straddle (by omega) hqr he
    exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hprime⟩, q, r, hq, hr, hl, hu', hcube, he⟩)
  have total : B.card ≤ M.card + S.card + G.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hB : 0 < B.card := hu t (by omega)
  have hG : B.card ≤ 80 * G.card := sieve_gap total hm' (hv t (by omega))
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨hb, hf⟩ := mem_filter.mp hp
  obtain ⟨hi, hprime, _⟩ := mem_filter.mp hb
  refine ⟨p, ⟨hprime, ?_⟩, lt_of_le_of_lt (by omega : N ≤ t ^ 9) (mem_Ioc.mp hi).1⟩
  rwa [show p ^ 4 + 7 ^ 4 + 3 ^ 4 = p ^ 4 + 2482 by ring]

end OMA.R_oeis_a160023_R2
