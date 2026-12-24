import OMAStatements.S_oeis_a324250

/-!
# Reduction R1 for A324250: the Frobenius-Markoff uniqueness conjecture

For a Markoff number `m` the target asks for the pairs `0 < x < y < m` with
`F m x y = x^2 - 3*m*x*y + y^2 = -m^2` (these are exactly the Markoff triples `(x,y,m)`):

* `m > 2`: there is exactly one such pair;
* `m <= 2`: the only pair (with `0 < x <= y <= m`) is `(1,1)`.

This file proves the case `m <= 2` and the *existence* half for all `m > 2`, and leaves the
uniqueness half, split by the parity of `m`, as `H1` and `H2`.

Existence is the classical Vieta descent on Markoff triples. If `(a,b,c)` is a solution with
`c` the strict maximum, then `a^2 + b^2 = c*(3*a*b - c)` and `a^2 + b^2 < c^2`, so
`c' = 3*a*b - c` satisfies `0 < c' < c` and `(a,b,c')` is again a solution. Repeating this
strictly decreases the maximum while keeping `m` as one of the entries, so a triple whose
maximum is exactly `m` exists; in that triple the other two entries are positive, distinct and
below `m` (`two_eq` rules out two equal entries `>= 2`).

The remaining uniqueness statement is the open Frobenius-Markoff conjecture.
-/

namespace OMA.R_oeis_a324250_R1

open OMA.S_oeis_a324250

lemma two_eq : ∀ c : ℕ, 0 < c → ∀ a : ℕ, 0 < a → 2 * a ^ 2 + c ^ 2 = 3 * a ^ 2 * c → a = 1 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc a ha h
    by_contra h1
    have ha2 : 2 ≤ a := by omega
    have hcsq : c ^ 2 = a ^ 2 * (3 * c - 2) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : a ^ 2 * (3 * c) = 3 * a ^ 2 * c := by ring
      have h2 : a ^ 2 * 2 = 2 * a ^ 2 := by ring
      rw [h1, h2]; omega
    have hc2 : 2 ≤ c := by
      rcases Nat.lt_or_ge c 2 with hlt | hge
      · interval_cases c
        nlinarith [h]
      · exact hge
    have hc3 : c ≤ 3 * a ^ 2 := by nlinarith [h]
    have hprod : c * (3 * a ^ 2 - c) = 2 * a ^ 2 := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : c * (3 * a ^ 2) = 3 * a ^ 2 * c := by ring
      have h2 : c * c = c ^ 2 := by ring
      rw [h1, h2]; omega
    have hlt : 2 * a ^ 2 < c ^ 2 := by
      rw [hcsq]
      have h3 : 2 < 3 * c - 2 := by omega
      calc 2 * a ^ 2 = a ^ 2 * 2 := by ring
        _ < a ^ 2 * (3 * c - 2) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
    have hc'pos : 0 < 3 * a ^ 2 - c := by
      rcases Nat.eq_zero_or_pos (3 * a ^ 2 - c) with h0 | h0
      · rw [h0, mul_zero] at hprod; omega
      · exact h0
    have hc'lt : 3 * a ^ 2 - c < c := by nlinarith [hprod, hlt]
    have hsum : c + (3 * a ^ 2 - c) = 3 * a ^ 2 := Nat.add_sub_cancel' hc3
    have heq' : 2 * a ^ 2 + (3 * a ^ 2 - c) ^ 2 = 3 * a ^ 2 * (3 * a ^ 2 - c) := by
      nlinarith [hprod, hsum]
    exact absurd (ih (3 * a ^ 2 - c) hc'lt hc'pos a ha heq') (by omega)

lemma vieta_lt (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) (hac : a < c) (hbc : b < c) :
    a ^ 2 + b ^ 2 < c ^ 2 := by
  nlinarith [heq, sq_nonneg ((a:ℤ) - 1), sq_nonneg ((b:ℤ) - 1),
    sq_nonneg ((c:ℤ) - (a:ℤ)), sq_nonneg ((c:ℤ) - (b:ℤ))]

lemma ne_max {m x y w : ℕ} (hm : 3 ≤ m) (hw : 0 < w) (hy : 0 < y)
    (heq : x ^ 2 + y ^ 2 + w ^ 2 = 3 * x * y * w) (hmw : m < w) : x ≠ w := by
  intro hxw
  rw [hxw] at heq
  have heq' : 2 * w ^ 2 + y ^ 2 = 3 * w ^ 2 * y := by
    have := heq
    ring_nf at this ⊢
    linarith
  have h : w = 1 := two_eq y hy w hw heq'
  omega

lemma descent {m a b c : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    (hac : a < c) (hbc : b < c) (hcm : m < c) (hmemb : a = m ∨ b = m) :
    a < c ∧ b < c ∧ 3 * a * b - c < c ∧
    0 < 3 * a * b - c ∧
    a ^ 2 + b ^ 2 + (3 * a * b - c) ^ 2 = 3 * a * b * (3 * a * b - c) ∧
    (a = m ∨ b = m ∨ 3 * a * b - c = m) := by
  have hlt : a ^ 2 + b ^ 2 < c ^ 2 := vieta_lt a b c ha hb hc heq hac hbc
  have hc3 : c ≤ 3 * a * b := by nlinarith [heq]
  have hprod : c * (3 * a * b - c) = a ^ 2 + b ^ 2 := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : c * (3 * a * b) = 3 * a * b * c := by ring
    have h2 : c * c = c ^ 2 := by ring
    rw [h1, h2]; omega
  have hpos : 0 < 3 * a * b - c := by
    rcases Nat.eq_zero_or_pos (3 * a * b - c) with h0 | h0
    · rw [h0, mul_zero] at hprod
      have hpos' : 0 < a ^ 2 + b ^ 2 := by positivity
      omega
    · exact h0
  have hc'lt : 3 * a * b - c < c := by nlinarith [hprod, hlt]
  have hsum : c + (3 * a * b - c) = 3 * a * b := Nat.add_sub_cancel' hc3
  have heq' : a ^ 2 + b ^ 2 + (3 * a * b - c) ^ 2 = 3 * a * b * (3 * a * b - c) := by
    nlinarith [hprod, hsum]
  exact ⟨hac, hbc, hc'lt, hpos, heq', by tauto⟩

lemma pair_of_two {m x y : ℕ} (_hm : 3 ≤ m) (hx : 0 < x) (hy : 0 < y)
    (hxm : x < m) (hym : y < m) (hxy : x ≠ y)
    (heq : x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p < q ∧ q < m ∧ p ^ 2 + q ^ 2 + m ^ 2 = 3 * p * q * m := by
  rcases le_total x y with h | h
  · exact ⟨x, y, hx, hy, by omega, hym, heq⟩
  · exact ⟨y, x, hy, hx, by omega, hxm, by nlinarith [heq]⟩

lemma extract {m a b c : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    (ham : a ≤ m) (hbm : b ≤ m) (hcm : c ≤ m) (hmemb : a = m ∨ b = m ∨ c = m) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p < q ∧ q < m ∧ p ^ 2 + q ^ 2 + m ^ 2 = 3 * p * q * m := by
  have hm0 : 0 < m := by omega
  rcases hmemb with h | h | h
  · rw [h] at heq
    have hbne : b ≠ m := by
      intro hbm'
      rw [hbm'] at heq
      exact absurd (two_eq c hc m hm0 (by nlinarith [heq])) (by omega)
    have hcne : c ≠ m := by
      intro hcm'
      rw [hcm'] at heq
      exact absurd (two_eq b hb m hm0 (by nlinarith [heq])) (by omega)
    have hbc : b ≠ c := by
      intro hbc'
      rw [hbc'] at heq
      have h1 : c = 1 := two_eq m hm0 c hc (by nlinarith [heq])
      rw [h1] at heq
      have h2 : m ≤ 2 := by nlinarith [heq]
      omega
    exact pair_of_two hm hb hc (by omega) (by omega) hbc (by nlinarith [heq])
  · rw [h] at heq
    have hane : a ≠ m := by
      intro ham'
      rw [ham'] at heq
      exact absurd (two_eq c hc m hm0 (by nlinarith [heq])) (by omega)
    have hcne : c ≠ m := by
      intro hcm'
      rw [hcm'] at heq
      exact absurd (two_eq a ha m hm0 (by nlinarith [heq])) (by omega)
    have hac : a ≠ c := by
      intro hac'
      rw [hac'] at heq
      have h1 : c = 1 := two_eq m hm0 c hc (by nlinarith [heq])
      rw [h1] at heq
      have h2 : m ≤ 2 := by nlinarith [heq]
      omega
    exact pair_of_two hm ha hc (by omega) (by omega) hac (by nlinarith [heq])
  · rw [h] at heq
    have hane : a ≠ m := by
      intro ham'
      rw [ham'] at heq
      exact absurd (two_eq b hb m hm0 (by nlinarith [heq])) (by omega)
    have hbne : b ≠ m := by
      intro hbm'
      rw [hbm'] at heq
      exact absurd (two_eq a ha m hm0 (by nlinarith [heq])) (by omega)
    have hab : a ≠ b := by
      intro hab'
      rw [hab'] at heq
      have h1 : b = 1 := two_eq m hm0 b hb (by nlinarith [heq])
      rw [h1] at heq
      have h2 : m ≤ 2 := by nlinarith [heq]
      omega
    exact pair_of_two hm ha hb (by omega) (by omega) hab (by nlinarith [heq])

lemma exists_max_aux (m : ℕ) (hm : 3 ≤ m) :
    ∀ n : ℕ, ∀ a b c : ℕ, a + b + c ≤ n → 0 < a → 0 < b → 0 < c →
      a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → (a = m ∨ b = m ∨ c = m) →
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p < q ∧ q < m ∧ p ^ 2 + q ^ 2 + m ^ 2 = 3 * p * q * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hsum ha hb hc heq hmemb
    by_cases hall : a ≤ m ∧ b ≤ m ∧ c ≤ m
    · exact extract hm ha hb hc heq hall.1 hall.2.1 hall.2.2 hmemb
    · have hmax : m < max a (max b c) := by
        have h1 : a ≤ max a (max b c) := le_max_left _ _
        have h2 : b ≤ max b c := le_max_left _ _
        have h3 : c ≤ max b c := le_max_right _ _
        have h4 : max b c ≤ max a (max b c) := le_max_right _ _
        omega
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · have hmaxc : m < c := by
            have h5 : max a (max b c) ≤ c := by omega
            omega
          have hmem : a = m ∨ b = m := by
            rcases hmemb with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · omega
          have hac : a < c := lt_of_le_of_ne (le_trans hab hbc) (ne_max hm hc hb heq hmaxc)
          have hbc' : b < c := lt_of_le_of_ne hbc (ne_max hm hc ha (by nlinarith [heq]) hmaxc)
          obtain ⟨-, -, hclt, hpos, heq', hmem'⟩ := descent hm ha hb hc heq hac hbc' hmaxc hmem
          exact ih (a + b + (3 * a * b - c)) (by omega) a b (3 * a * b - c) le_rfl ha hb hpos heq' hmem'
        · have hmaxb : m < b := by
            have h5 : max a (max b c) ≤ b := by omega
            omega
          have hmem : a = m ∨ c = m := by
            rcases hmemb with h | h | h
            · exact Or.inl h
            · omega
            · exact Or.inr h
          have hac : a < b := lt_of_le_of_ne hab (ne_max hm hb hc (by nlinarith [heq]) hmaxb)
          have hcb' : c < b := lt_of_le_of_ne hcb (ne_max hm hb ha (by nlinarith [heq]) hmaxb)
          obtain ⟨-, -, hclt, hpos, heq', hmem'⟩ := descent hm ha hc hb (by nlinarith [heq]) hac hcb' hmaxb hmem
          exact ih (a + c + (3 * a * c - b)) (by omega) a c (3 * a * c - b) le_rfl ha hc hpos heq' hmem'
      · rcases le_total a c with hac | hca
        · have hmaxc : m < c := by
            have h5 : max a (max b c) ≤ c := by omega
            omega
          have hmem : b = m ∨ a = m := by
            rcases hmemb with h | h | h
            · exact Or.inr h
            · exact Or.inl h
            · omega
          have hbc' : b < c := lt_of_le_of_ne (le_trans hba hac) (ne_max hm hc ha (by nlinarith [heq]) hmaxc)
          have hach : a < c := lt_of_le_of_ne hac (ne_max hm hc hb (by nlinarith [heq]) hmaxc)
          obtain ⟨-, -, hclt, hpos, heq', hmem'⟩ := descent hm hb ha hc (by nlinarith [heq]) hbc' hach hmaxc hmem
          exact ih (b + a + (3 * b * a - c)) (by omega) b a (3 * b * a - c) le_rfl hb ha hpos heq' hmem'
        · have hmaxa : m < a := by
            have h5 : max a (max b c) ≤ a := by omega
            omega
          have hmem : b = m ∨ c = m := by
            rcases hmemb with h | h | h
            · omega
            · exact Or.inl h
            · exact Or.inr h
          have hba' : b < a := lt_of_le_of_ne hba (ne_max hm ha hc (by nlinarith [heq]) hmaxa)
          have hca' : c < a := lt_of_le_of_ne hca (ne_max hm ha hb (by nlinarith [heq]) hmaxa)
          obtain ⟨-, -, hclt, hpos, heq', hmem'⟩ := descent hm hb hc ha (by nlinarith [heq]) hba' hca' hmaxa hmem
          exact ih (b + c + (3 * b * c - a)) (by omega) b c (3 * b * c - a) le_rfl hb hc hpos heq' hmem'

lemma exists_of_isMarkoff (m : ℕ) (hm : IsMarkoff m) (hm2 : 2 < m) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p < q ∧ q < m ∧ p ^ 2 + q ^ 2 + m ^ 2 = 3 * p * q * m := by
  obtain ⟨hm0, x, y, hx, hy, heq⟩ := hm
  exact exists_max_aux m hm2 (x + y + m) x y m le_rfl hx hy hm0 heq (Or.inr (Or.inr rfl))

lemma F_eq_of_sq {m p q : ℕ} (h : p ^ 2 + q ^ 2 + m ^ 2 = 3 * p * q * m) :
    F (m : ℤ) (p : ℤ) (q : ℤ) = -(m : ℤ) ^ 2 := by
  dsimp [F]
  have h' : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (m : ℤ) ^ 2 = 3 * (p : ℤ) * (q : ℤ) * (m : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) h
    push_cast at this
    linarith
  nlinarith [h']


lemma small_case (m : ℕ) (hm : IsMarkoff m) (hm2 : m ≤ 2) :
    ∀ p : ℕ × ℕ, (0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m ∧
      F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) ↔ p = (1, 1) := by
  have hm0 : 0 < m := hm.1
  interval_cases m
  · intro p
    constructor
    · rintro ⟨h1, h12, h2, -⟩
      ext <;> omega
    · rintro rfl
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [F]⟩
  · intro p
    constructor
    · rintro ⟨h1, h12, h2, hF⟩
      have e1 : p.1 = 1 ∨ p.1 = 2 := by omega
      have e2 : p.2 = 1 ∨ p.2 = 2 := by omega
      rcases e1 with h | h <;> rcases e2 with k | k <;>
        simp_all [F] <;> ext <;> omega
    · rintro rfl
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [F]⟩

def H1 : Prop :=
  ∀ m : ℕ, IsMarkoff m → 2 < m → Even m → ∀ p q : ℕ × ℕ,
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) →
    (0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2) →
    p = q

def H2 : Prop :=
  ∀ m : ℕ, IsMarkoff m → 2 < m → ¬ Even m → ∀ p q : ℕ × ℕ,
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) →
    (0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2) →
    p = q


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324250.main := by
  intro h1 h2 m hm
  constructor
  · intro hm2
    obtain ⟨p, q, hp1, hpq, hqm, hqmm, heq⟩ := exists_of_isMarkoff m hm hm2
    have hF : F (m : ℤ) (p : ℤ) (q : ℤ) = -(m : ℤ) ^ 2 := F_eq_of_sq heq
    refine ⟨(p, q), ⟨hp1, hqm, hqmm, hF⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx1, hxy, hym, hFy⟩
    by_cases hev : Even m
    · exact h1 m hm hm2 hev (x, y) (p, q) ⟨hx1, hxy, hym, hFy⟩ ⟨hp1, hqm, hqmm, hF⟩
    · exact h2 m hm hm2 hev (x, y) (p, q) ⟨hx1, hxy, hym, hFy⟩ ⟨hp1, hqm, hqmm, hF⟩
  · intro hm2 p
    exact small_case m hm hm2 p

end OMA.R_oeis_a324250_R1
