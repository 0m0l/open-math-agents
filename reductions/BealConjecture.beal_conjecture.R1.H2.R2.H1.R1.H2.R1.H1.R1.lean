import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1

-- Credit: @ilakkmanoharan
-- Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
-- ORCID: 0009-0008-8073-5416. OpenAI Codex assisted with formalization.
-- The parent reduction is by @njridings.
-- Research source: https://sci-layer.vercel.app/articles/beal-local-residue-certificates

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1

private theorem fourth_mod16_table :
    ∀ a : Fin 16, a.val ^ 4 % 16 = a.val % 2 := by decide

private theorem fourth_mod16 (a : Nat) : a ^ 4 % 16 = a % 2 := by
  rw [Nat.pow_mod a 4 16]
  have h := fourth_mod16_table ⟨a % 16, Nat.mod_lt _ (by decide)⟩
  change (a % 16) ^ 4 % 16 = a % 16 % 2 at h
  omega

private theorem high_even_base_power_mod16 {a n : Nat} (ha : a % 2 = 0) (hn : 4 ≤ n) :
    a ^ n % 16 = 0 := by
  have hfour : a ^ 4 % 16 = 0 := (fourth_mod16 a).trans ha
  have hn' : n = 4 + (n - 4) := by omega
  calc
    a ^ n % 16 = (a ^ 4 * a ^ (n - 4)) % 16 := by rw [← Nat.pow_add, ← hn']
    _ = 0 := by rw [Nat.mul_mod, hfour]; simp

private theorem odd_exponent_residue_table :
    ∀ (a : Fin 16) (n : Fin 4) (r : Fin 16), n.val % 2 = 1 →
      (r.val = 1 ∨ r.val = 7 ∨ r.val = 9 ∨ r.val = 15) →
      a.val ^ n.val % 16 = r.val → a.val = r.val := by decide

private theorem odd_base_power_period_mod16 {a n : Nat} (ha : a % 2 = 1) :
    a ^ n % 16 = a ^ (n % 4) % 16 := by
  have hfour : a ^ 4 % 16 = 1 := (fourth_mod16 a).trans ha
  calc
    a ^ n % 16 = ((a ^ 4) ^ (n / 4) * a ^ (n % 4)) % 16 := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 2
      omega
    _ = a ^ (n % 4) % 16 := by
      rw [Nat.mul_mod, Nat.pow_mod (a ^ 4) (n / 4) 16, hfour]
      simp

private theorem odd_power_reflects_square_one_mod16 {a n r : Nat}
    (ha : a % 2 = 1) (hn : n % 2 = 1)
    (hr : r = 1 ∨ r = 7 ∨ r = 9 ∨ r = 15) (heq : a ^ n % 16 = r) :
    a % 16 = r := by
  rw [odd_base_power_period_mod16 ha, Nat.pow_mod a (n % 4) 16] at heq
  have hrlt : r < 16 := by omega
  exact odd_exponent_residue_table ⟨a % 16, Nat.mod_lt _ (by decide)⟩
    ⟨n % 4, Nat.mod_lt _ (by decide)⟩ ⟨r, hrlt⟩
    (by change n % 4 % 2 = 1; omega) hr heq

private theorem cubic_even_table : ∀ a : Fin 16,
    a.val % 2 = 0 → a.val ^ 3 % 16 = (if a.val % 4 = 2 then 8 else 0) := by decide

private theorem cubic_even_mod16 {a : ℕ} (ha : a % 2 = 0) :
    a ^ 3 % 16 = (if a % 4 = 2 then 8 else 0) := by
  rw [Nat.pow_mod a 3 16]
  have h := cubic_even_table ⟨a % 16, Nat.mod_lt _ (by decide)⟩
    (by change a % 16 % 2 = 0; omega)
  change (a % 16) ^ 3 % 16 = (if a % 16 % 4 = 2 then 8 else 0) at h
  rwa [show a % 16 % 4 = a % 4 by omega] at h

private theorem odd_summand_residue {a b w p q : ℕ}
    (ha : a % 2 = 0) (hp : 2 < p) (hb : b % 2 = 1) (hq : q % 2 = 1)
    (hw : w % 2 = 1) (heq : a ^ p + b ^ q = w ^ 4) :
    ((4 ≤ p ∨ a % 4 = 0) ∧ b % 16 = 1) ∨
      (p = 3 ∧ a % 4 = 2 ∧ b % 16 = 9) := by
  have hsum := congrArg (fun n : ℕ => n % 16) heq
  rw [Nat.add_mod, fourth_mod16, hw] at hsum
  by_cases hlarge : 4 ≤ p
  · rw [high_even_base_power_mod16 ha hlarge] at hsum
    exact Or.inl ⟨Or.inl hlarge,
      odd_power_reflects_square_one_mod16 hb hq (Or.inl rfl) (by omega)⟩
  have hp3 : p = 3 := by omega
  rw [hp3, cubic_even_mod16 ha] at hsum
  by_cases ha2 : a % 4 = 2
  · rw [if_pos ha2] at hsum
    exact Or.inr ⟨hp3, ha2,
      odd_power_reflects_square_one_mod16 hb hq (Or.inr (Or.inr (Or.inl rfl))) (by omega)⟩
  rw [if_neg ha2] at hsum
  exact Or.inl ⟨Or.inr (by omega),
    odd_power_reflects_square_one_mod16 hb hq (Or.inl rfl) (by omega)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem odd_pair_mod16_table :
    ∀ (a b : Fin 16) (p q : Fin 4),
      a.val % 2 = 1 → b.val % 2 = 1 → p.val % 2 = 1 → q.val % 2 = 1 →
      (a.val ^ p.val + b.val ^ q.val) % 16 = 0 →
      b.val = (16 - a.val ^ (p.val * q.val) % 16) % 16 := by decide

private theorem even_fourth_base_residue {a b p q : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hsum : 16 ∣ a ^ p + b ^ q) :
    b % 16 = (16 - (a % 16) ^ ((p % 4) * (q % 4)) % 16) % 16 := by
  have hpa := (odd_base_power_period_mod16 (n := p) ha).trans (Nat.pow_mod a (p % 4) 16)
  have hqb := (odd_base_power_period_mod16 (n := q) hb).trans (Nat.pow_mod b (q % 4) 16)
  have hmod := Nat.mod_eq_zero_of_dvd hsum
  rw [Nat.add_mod, hpa, hqb, ← Nat.add_mod] at hmod
  exact odd_pair_mod16_table ⟨a % 16, Nat.mod_lt _ (by decide)⟩
    ⟨b % 16, Nat.mod_lt _ (by decide)⟩ ⟨p % 4, Nat.mod_lt _ (by decide)⟩
    ⟨q % 4, Nat.mod_lt _ (by decide)⟩
    (by change a % 16 % 2 = 1; omega) (by change b % 16 % 2 = 1; omega)
    (by change p % 4 % 2 = 1; omega) (by change q % 4 % 2 = 1; omega) hmod

/-- The fourth-power base is even. The exact odd power residues are negatives modulo 16. -/
def H1 : Prop :=
  ∀ {p q a b w : ℕ}, p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 2 ≤ w →
    a.Coprime b → a.Coprime w → b.Coprime w →
    (2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 16 ∣ a ^ p + b ^ q) →
    b % 16 = (16 - (a % 16) ^ ((p % 4) * (q % 4)) % 16) % 16 →
    a ^ p + b ^ q ≠ w ^ 4

/-- The first summand has even base. The other base is fixed modulo 16 by the cubic exception. -/
def H2 : Prop :=
  ∀ {p q a b w : ℕ}, p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 2 ≤ w →
    a.Coprime b → a.Coprime w → b.Coprime w →
    (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ 8 ∣ a ^ p) →
    (((4 ≤ p ∨ a % 4 = 0) ∧ b % 16 = 1) ∨ (p = 3 ∧ a % 4 = 2 ∧ b % 16 = 9)) →
    a ^ p + b ^ q ≠ w ^ 4

/-- The second summand has even base. The symmetric cubic exception fixes the first base. -/
def H3 : Prop :=
  ∀ {p q a b w : ℕ}, p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 2 ≤ w →
    a.Coprime b → a.Coprime w → b.Coprime w →
    (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ 8 ∣ b ^ q) →
    (((4 ≤ q ∨ b % 4 = 0) ∧ a % 16 = 1) ∨ (q = 3 ∧ b % 4 = 2 ∧ a % 16 = 9)) →
    a ^ p + b ^ q ≠ w ^ 4

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 p q a b w hp hq hp2 hpq ha hb hw hab haw hbw hpar heq
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  rcases hpar with heven | heven | heven
  · have hmod := even_fourth_base_residue heven.2.1 heven.2.2.1 hpodd hqodd heven.2.2.2.2
    exact h1 hp hq hp2 hpq ha hb hw hab haw hbw heven hmod heq
  · have hmod := odd_summand_residue (Nat.mod_eq_zero_of_dvd heven.1) hp2
      heven.2.1 hqodd heven.2.2.1 heq
    exact h2 hp hq hp2 hpq ha hb hw hab haw hbw heven hmod heq
  · have hswap : b ^ q + a ^ p = w ^ 4 := (Nat.add_comm _ _).trans heq
    have hmod := odd_summand_residue (Nat.mod_eq_zero_of_dvd heven.1) (by omega)
      heven.2.1 hpodd heven.2.2.1 hswap
    exact h3 hp hq hp2 hpq ha hb hw hab haw hbw heven hmod heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1
