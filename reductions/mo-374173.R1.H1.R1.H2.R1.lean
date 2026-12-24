import OMAReductions.R_mo_374173_R1_H1_R1

-- Reduction mo-374173.R1.H1.R1.H2.R1 of step mo-374173.R1.H1.R1.H2
-- Credit: @neurofoo

/-!
The count in the parent reduction counts choices, which may repeat residues.
For example k=12 has base-five digits 22 with nine nonzero choices but only
three nonzero residues. We track collisions for arbitrary lengths in base five.

In the absence of a digit 1, a nonzero product can use a factor 3 only at a
digit 2, and a factor 4 only at a digit 3. To obtain residue 2 we need at least
one digit 2 and additionally either a digit 3 or at least three digits 2.
We prove the obstructions and reduce both surviving families to finding a
prime and an omitted value of a product of independent single-digit choices.
-/

namespace OMA.R_mo_374173_R1_H1_R1_H2_R1
open Finset

-- The one-digit Lucas identity is also used in this merged proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-281705.lean#L58-L60 (via LTS Wiki)
private theorem digits {p : ℕ} (hp : p.Prime) (m n k : ℕ) (hk : k < p^m) :
    Nat.ModEq p (n.choose k)
      (∏ i ∈ range m, (n / p^i % p).choose (k / p^i % p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction m generalizing n k with
  | zero =>
    rw [Nat.pow_zero] at hk
    have e : k = 0 := by omega
    simp [e, Nat.ModEq]
  | succ m ih =>
    have div : k / p < p^m := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      rwa [← Nat.pow_succ]
    have recStep := (ih (n / p) (k / p) div).mul_left ((n % p).choose (k % p))
    have low := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
    apply low.trans
    rw [Finset.prod_range_succ']
    simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.pow_zero, Nat.div_one,
      Nat.mul_comm] using recStep

private theorem table5 : ∀ a : ℕ, a < 5 → ∀ b : ℕ, b < 5 → b ≠ 1 →
    (a.choose b % 5 = 0 ∨ a.choose b % 5 = 1 ∨
      (b = 2 ∧ a.choose b % 5 = 3) ∨ (b = 3 ∧ a.choose b % 5 = 4)) := by
  decide +kernel

/-- Without a 1 or 2 digit the product stays in {0,1,-1} modulo 5. -/
private theorem signed_only (f g : ℕ → ℕ) (hf : ∀ i, f i < 5) (hg : ∀ i, g i < 5)
    (S : Finset ℕ) (none : ∀ i ∈ S, g i ≠ 1 ∧ g i ≠ 2) :
    (∏ i ∈ S, (f i).choose (g i)) % 5 = 0 ∨
    (∏ i ∈ S, (f i).choose (g i)) % 5 = 1 ∨
    (∏ i ∈ S, (f i).choose (g i)) % 5 = 4 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨h1, h2⟩ := none a (mem_insert_self _ _)
    have tail := ih (fun i hi => none i (mem_insert_of_mem hi))
    rw [prod_insert ha]
    have e := Nat.mul_mod ((f a).choose (g a)) (∏ i ∈ S, (f i).choose (g i)) 5
    rcases table5 _ (hf a) _ (hg a) h1 with z|z|⟨h, _⟩|⟨_, z⟩
    · rw [z] at e
      omega
    · rw [z] at e
      omega
    · contradiction
    · rw [z] at e
      omega

/-- Without a digit 1 or 3, count how many factors of 3 are available. -/
private theorem few_twos (f g : ℕ → ℕ) (hf : ∀ i, f i < 5) (hg : ∀ i, g i < 5)
    (S : Finset ℕ) (none : ∀ i ∈ S, g i ≠ 1 ∧ g i ≠ 3) :
    let c := (S.filter (fun i => g i = 2)).card
    let r := (∏ i ∈ S, (f i).choose (g i)) % 5
    r = 0 ∨ r = 1 ∨ (1 ≤ c ∧ r = 3) ∨ (2 ≤ c ∧ r = 4) ∨ 3 ≤ c := by
  dsimp only
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨h1, h3⟩ := none a (mem_insert_self _ _)
    have tail := ih (fun i hi => none i (mem_insert_of_mem hi))
    have out : a ∉ S.filter (fun i => g i = 2) := fun h => ha (mem_filter.mp h).1
    have monotone : (S.filter (fun i => g i = 2)).card ≤
        ((insert a S : Finset ℕ).filter (fun i => g i = 2)).card := by
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem out]
        omega
      · exact le_rfl
    rw [prod_insert ha]
    have e := Nat.mul_mod ((f a).choose (g a)) (∏ i ∈ S, (f i).choose (g i)) 5
    rcases table5 _ (hf a) _ (hg a) h1 with z|z|⟨h, z⟩|⟨h, _⟩
    · rw [z] at e
      omega
    · rw [z] at e
      omega
    · rw [z] at e
      rw [filter_insert, if_pos h, card_insert_of_notMem out]
      rcases tail with t|t|⟨hc, t⟩|⟨hc, t⟩|t <;> omega
    · contradiction

private theorem transfer (k : ℕ)
    (h : ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p^i % p)) r) :
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ n < p ^ (1 + Nat.log p k), ¬ Nat.ModEq p (n.choose k) r := by
  obtain ⟨p, r, hp, le, lt, miss⟩ := h
  refine ⟨p, r, hp, le, lt, ?_⟩
  intro n _ he
  have hk : k < p ^ (1 + Nat.log p k) := by
    rw [Nat.add_comm 1]
    exact Nat.lt_pow_succ_log_self hp.one_lt k
  exact miss (fun i => n / p^i % p) (fun _ => Nat.mod_lt _ hp.pos)
    ((digits hp _ n k hk).symm.trans he)

/-- A base-five digit 1 makes every residue at 5 available. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    (∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 1) →
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p^i % p)) r

/-- Without a 1, enough 2s and 3s are necessary to survive at 5. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    (∀ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 ≠ 1) →
    (∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 2) →
    ((∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 3) ∨
      3 ≤ ((range (1 + Nat.log 5 k)).filter (fun i => k / 5^i % 5 = 2)).card) →
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p^i % p)) r

theorem main : H1 → H2 → OMA.R_mo_374173_R1_H1_R1.H2 := by
  intro h1 h2 k pos omit1 omit2 weight
  have large : 5 ≤ k := by
    by_contra low
    have small : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases small with rfl|rfl|rfl|rfl <;> simp at omit1
  let S := range (1 + Nat.log 5 k)
  let g := fun i : ℕ => k / 5^i % 5
  have hg (i : ℕ) : g i < 5 := Nat.mod_lt _ (by decide)
  by_cases hasOne : ∃ i ∈ S, g i = 1
  · exact transfer k (h1 k large omit1 omit2 weight hasOne)
  push Not at hasOne
  have hit (n : ℕ) (eq : Nat.ModEq 5 (n.choose k) 2) :
      (∏ i ∈ S, (n / 5^i % 5).choose (g i)) % 5 = 2 := by
    have bound : k < 5 ^ (1 + Nat.log 5 k) := by
      rw [Nat.add_comm 1]
      exact Nat.lt_pow_succ_log_self Nat.prime_five.one_lt k
    exact (digits Nat.prime_five _ n k bound).symm.trans eq
  by_cases hasTwo : ∃ i ∈ S, g i = 2
  · by_cases enough : (∃ i ∈ S, g i = 3) ∨ 3 ≤ (S.filter (fun i => g i = 2)).card
    · exact transfer k (h2 k large omit1 omit2 weight hasOne hasTwo enough)
    push Not at enough
    refine ⟨5, 2, Nat.prime_five, large, by decide, ?_⟩
    intro n _ eq
    have h := few_twos (fun i => n / 5^i % 5) g (fun _ => Nat.mod_lt _ (by decide))
      hg S (fun i hi => ⟨hasOne i hi, enough.1 i hi⟩)
    dsimp only at h
    have got := hit n eq
    have low := enough.2
    omega
  push Not at hasTwo
  refine ⟨5, 2, Nat.prime_five, large, by decide, ?_⟩
  intro n _ eq
  have h := signed_only (fun i => n / 5^i % 5) g (fun _ => Nat.mod_lt _ (by decide))
    hg S (fun i hi => ⟨hasOne i hi, hasTwo i hi⟩)
  have got := hit n eq
  omega

end OMA.R_mo_374173_R1_H1_R1_H2_R1
