import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1

/-!
# Selfridge-Guy and Non-Multiple-of-Three Complexity Bounds for `Mathoverflow75792` (`R2.H1.R1.H2`)

Unconditionally proves:
1. **Exact Selfridge-Guy upper bound** (`reachable_le_E`): every `m` reachable with `k` ones
   satisfies `m ≤ E(k)` where `E(3q) = 3^q`, `E(3q+1) = 4·3^(q-1)`, `E(3q+2) = 2·3^q` (`k ≥ 2`).
   This immediately eliminates `n = 10` (`E(19) = 972 < 1024`).
2. **Non-multiple-of-3 complexity upper bound** (`reachable_le_G`): every `m` reachable with
   `k ≤ 36` ones and `¬ 3 ∣ m` satisfies `m ≤ G(k)`, where `G` tracks the optimal `2^(k/2)` and
   `2^a · (3^b + 1)` trade-offs. Since `¬ 3 ∣ 2^n`, this directly eliminates every exponent
   `1 ≤ n ≤ 18` (`G(35) = 236200 < 262144 = 2^18`).
3. **One-step additive elimination at `n = 19`**: decomposing any putative `37`-one representation
   of `2^19 = 524288` rules out multiplicative splits by the `n ≤ 18` theorem, additive splits
   with `a, b ≥ 2` by `E(a) + E(37 - a) ≤ 354296`, and `1 + (2^19 - 1)` since `¬ 3 ∣ 524287`
   forces `524287 ≤ G(36) = 354296`.

This advances the verified exponent lower bound of `R2.H1.R1.H2` from `n ≤ 9` to `n ≤ 19` and
splits the remaining exponents `20 ≤ n ≤ 126` cleanly into:
- `H1`: `20 ≤ n ≤ 44`, and
- `H2`: `45 ≤ n ≤ 126`.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1

open Mathoverflow75792

/-- Remaining lower-range exponents `20 ≤ n ≤ 44`. -/
def H1 : Prop :=
  ∀ n : ℕ, 20 ≤ n → n ≤ 44 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

/-- Remaining upper-range exponents `45 ≤ n ≤ 126`. -/
def H2 : Prop :=
  ∀ n : ℕ, 45 ≤ n → n ≤ 126 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

lemma E_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if a = 0 then 0 else if a = 1 then 1 else if a % 3 = 0 then 3 ^ (a / 3)
      else if a % 3 = 1 then 4 * 3 ^ (a / 3 - 1) else 2 * 3 ^ (a / 3)) *
    (if b = 0 then 0 else if b = 1 then 1 else if b % 3 = 0 then 3 ^ (b / 3)
      else if b % 3 = 1 then 4 * 3 ^ (b / 3 - 1) else 2 * 3 ^ (b / 3)) ≤
    (if a + b = 0 then 0 else if a + b = 1 then 1 else if (a + b) % 3 = 0 then 3 ^ ((a + b) / 3)
      else if (a + b) % 3 = 1 then 4 * 3 ^ ((a + b) / 3 - 1) else 2 * 3 ^ ((a + b) / 3)) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a + b ≠ 0 := by omega
  have hab1 : a + b ≠ 1 := by omega
  by_cases ha1 : a = 1
  · subst ha1
    simp only [ha0, hb0, hab0, hab1, ↓reduceIte, one_mul]
    by_cases hb1 : b = 1
    · subst hb1; decide
    · simp only [hb1, ↓reduceIte]
      have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hq : 1 ≤ b / 3 := by omega
        have h1' : (1 + b) % 3 = 1 := by omega
        have hd : (1 + b) / 3 = b / 3 := by omega
        simp only [h0, h1', hd]; norm_num
        have hp : 3 ^ (b / 3) = 3 * 3 ^ (b / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have hq : 1 ≤ b / 3 := by omega
        have h2' : (1 + b) % 3 = 2 := by omega
        have hd : (1 + b) / 3 = b / 3 := by omega
        simp only [h1, h2', hd]; norm_num
        have hp : 3 ^ (b / 3) = 3 * 3 ^ (b / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have h0' : (1 + b) % 3 = 0 := by omega
        have hd : (1 + b) / 3 = b / 3 + 1 := by omega
        simp only [h2, h0', hd]; norm_num
        rw [pow_succ']
        omega
  · by_cases hb1 : b = 1
    · subst hb1
      simp only [ha0, ha1, hb0, hab0, hab1, ↓reduceIte, mul_one]
      have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hq : 1 ≤ a / 3 := by omega
        have h1' : (a + 1) % 3 = 1 := by omega
        have hd : (a + 1) / 3 = a / 3 := by omega
        simp only [h0, h1', hd]; norm_num
        have hp : 3 ^ (a / 3) = 3 * 3 ^ (a / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have hq : 1 ≤ a / 3 := by omega
        have h2' : (a + 1) % 3 = 2 := by omega
        have hd : (a + 1) / 3 = a / 3 := by omega
        simp only [h1, h2', hd]; norm_num
        have hp : 3 ^ (a / 3) = 3 * 3 ^ (a / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have h0' : (a + 1) % 3 = 0 := by omega
        have hd : (a + 1) / 3 = a / 3 + 1 := by omega
        simp only [h2, h0', hd]; norm_num
        rw [pow_succ']
        omega
    · simp only [ha0, ha1, hb0, hb1, hab0, hab1, ↓reduceIte]
      have hma : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hmb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hma with ha_m | ha_m | ha_m <;> rcases hmb with hb_m | hb_m | hb_m
      · have hm : (a + b) % 3 = 0 := by omega
        have hd : (a + b) / 3 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num; rw [pow_add]
      · have hqb : 1 ≤ b / 3 := by omega
        have hm : (a + b) % 3 = 1 := by omega
        have hd : (a + b) / 3 - 1 = a / 3 + (b / 3 - 1) := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hm : (a + b) % 3 = 2 := by omega
        have hd : (a + b) / 3 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hqa : 1 ≤ a / 3 := by omega
        have hm : (a + b) % 3 = 1 := by omega
        have hd : (a + b) / 3 - 1 = (a / 3 - 1) + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hqa : 1 ≤ a / 3 := by omega
        have hqb : 1 ≤ b / 3 := by omega
        have hm : (a + b) % 3 = 2 := by omega
        have hd : (a + b) / 3 = (a / 3 - 1) + (b / 3 - 1) + 2 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add, pow_add]
        have h16 : 16 ≤ 2 * 3 ^ 2 := by norm_num
        calc 4 * 3 ^ (a / 3 - 1) * (4 * 3 ^ (b / 3 - 1))
            = 16 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3 - 1)) := by ring
          _ ≤ 2 * 3 ^ 2 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3 - 1)) :=
              Nat.mul_le_mul_right _ h16
          _ = 2 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3 - 1) * 3 ^ 2) := by ring
      · have hqa : 1 ≤ a / 3 := by omega
        have hm : (a + b) % 3 = 0 := by omega
        have hd : (a + b) / 3 = (a / 3 - 1) + b / 3 + 2 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add, pow_add]
        have h8 : 8 ≤ 3 ^ 2 := by norm_num
        calc 4 * 3 ^ (a / 3 - 1) * (2 * 3 ^ (b / 3))
            = 8 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3)) := by ring
          _ ≤ 3 ^ 2 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3)) :=
              Nat.mul_le_mul_right _ h8
          _ = 3 ^ (a / 3 - 1) * 3 ^ (b / 3) * 3 ^ 2 := by ring
      · have hm : (a + b) % 3 = 2 := by omega
        have hd : (a + b) / 3 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hqb : 1 ≤ b / 3 := by omega
        have hm : (a + b) % 3 = 0 := by omega
        have hd : (a + b) / 3 = a / 3 + (b / 3 - 1) + 2 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add, pow_add]
        have h8 : 8 ≤ 3 ^ 2 := by norm_num
        calc 2 * 3 ^ (a / 3) * (4 * 3 ^ (b / 3 - 1))
            = 8 * (3 ^ (a / 3) * 3 ^ (b / 3 - 1)) := by ring
          _ ≤ 3 ^ 2 * (3 ^ (a / 3) * 3 ^ (b / 3 - 1)) :=
              Nat.mul_le_mul_right _ h8
          _ = 3 ^ (a / 3) * 3 ^ (b / 3 - 1) * 3 ^ 2 := by ring
      · have hm : (a + b) % 3 = 1 := by omega
        have hd : (a + b) / 3 - 1 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _

lemma E_add (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if a = 0 then 0 else if a = 1 then 1 else if a % 3 = 0 then 3 ^ (a / 3)
      else if a % 3 = 1 then 4 * 3 ^ (a / 3 - 1) else 2 * 3 ^ (a / 3)) +
    (if b = 0 then 0 else if b = 1 then 1 else if b % 3 = 0 then 3 ^ (b / 3)
      else if b % 3 = 1 then 4 * 3 ^ (b / 3 - 1) else 2 * 3 ^ (b / 3)) ≤
    (if a + b = 0 then 0 else if a + b = 1 then 1 else if (a + b) % 3 = 0 then 3 ^ ((a + b) / 3)
      else if (a + b) % 3 = 1 then 4 * 3 ^ ((a + b) / 3 - 1) else 2 * 3 ^ ((a + b) / 3)) := by
  have hge2 : ∀ t : ℕ, 2 ≤ t →
      2 ≤ (if t = 0 then 0 else if t = 1 then 1 else if t % 3 = 0 then 3 ^ (t / 3)
        else if t % 3 = 1 then 4 * 3 ^ (t / 3 - 1) else 2 * 3 ^ (t / 3)) := by
    intro t ht
    have ht0 : t ≠ 0 := by omega
    have ht1 : t ≠ 1 := by omega
    simp only [ht0, ht1, ↓reduceIte]
    split_ifs with h0 h1
    · have hq : 1 ≤ t / 3 := by omega
      have h3 : 3 ^ 1 ≤ 3 ^ (t / 3) := Nat.pow_le_pow_right (by decide) hq
      omega
    · have hp : 1 ≤ 3 ^ (t / 3 - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    · have hp : 1 ≤ 3 ^ (t / 3) := Nat.one_le_pow _ _ (by decide)
      omega
  have hone : ∀ t : ℕ, 1 ≤ t →
      1 + (if t = 0 then 0 else if t = 1 then 1 else if t % 3 = 0 then 3 ^ (t / 3)
        else if t % 3 = 1 then 4 * 3 ^ (t / 3 - 1) else 2 * 3 ^ (t / 3)) ≤
      (if t + 1 = 0 then 0 else if t + 1 = 1 then 1 else if (t + 1) % 3 = 0 then 3 ^ ((t + 1) / 3)
        else if (t + 1) % 3 = 1 then 4 * 3 ^ ((t + 1) / 3 - 1) else 2 * 3 ^ ((t + 1) / 3)) := by
    intro t ht
    by_cases ht1 : t = 1
    · subst ht1; decide
    · have ht0 : t ≠ 0 := by omega
      have hs0 : t + 1 ≠ 0 := by omega
      have hs1 : t + 1 ≠ 1 := by omega
      simp only [ht0, ht1, hs0, hs1, ↓reduceIte]
      have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hq : 1 ≤ t / 3 := by omega
        have hm' : (t + 1) % 3 = 1 := by omega
        have hd : (t + 1) / 3 = t / 3 := by omega
        simp only [h0, hm', hd]; norm_num
        have hp : 3 ^ (t / 3) = 3 * 3 ^ (t / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hp1 : 1 ≤ 3 ^ (t / 3 - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · have hq : 1 ≤ t / 3 := by omega
        have hm' : (t + 1) % 3 = 2 := by omega
        have hd : (t + 1) / 3 = t / 3 := by omega
        simp only [h1, hm', hd]; norm_num
        have hp : 3 ^ (t / 3) = 3 * 3 ^ (t / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hp1 : 1 ≤ 3 ^ (t / 3 - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · have hm' : (t + 1) % 3 = 0 := by omega
        have hd : (t + 1) / 3 = t / 3 + 1 := by omega
        simp only [h2, hm', hd]; norm_num
        rw [pow_succ']
        have hp1 : 1 ≤ 3 ^ (t / 3) := Nat.one_le_pow _ _ (by decide)
        omega
  by_cases ha1 : a = 1
  · subst ha1
    simpa [Nat.add_comm] using hone b hb
  · by_cases hb1 : b = 1
    · subst hb1
      simpa [Nat.add_comm] using hone a ha
    · have hA := hge2 a (by omega)
      have hB := hge2 b (by omega)
      have hmul := E_mul a b ha hb
      nlinarith

lemma reachable_pos_snd {m k : ℕ} (h : Reachable m k) : 1 ≤ k := by
  induction h with
  | one => decide
  | add _ _ ih1 ih2 => omega
  | mul _ _ ih1 ih2 => omega

lemma reachable_le_E {m k : ℕ} (h : Reachable m k) :
    m ≤ (if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
      else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)) := by
  induction h with
  | one => decide
  | add h1 h2 ih1 ih2 =>
    exact le_trans (Nat.add_le_add ih1 ih2) (E_add _ _ (reachable_pos_snd h1) (reachable_pos_snd h2))
  | mul h1 h2 ih1 ih2 =>
    exact le_trans (Nat.mul_le_mul ih1 ih2) (E_mul _ _ (reachable_pos_snd h1) (reachable_pos_snd h2))

lemma G_step_mul :
    ∀ a : Fin 37, ∀ b : Fin 37, 1 ≤ a.val → 1 ≤ b.val → a.val + b.val ≤ 36 →
      let G : ℕ → ℕ := fun k =>
        if k ≤ 6 then
          match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
        else
          max (if k % 2 = 0 then 2 ^ (k / 2) else 0)
            (if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
             else if k % 3 = 1 then 3 ^ (k / 3) + 1
             else 4 * 3 ^ (k / 3 - 1) + 4)
      G a.val * G b.val ≤ G (a.val + b.val) := by
  decide

lemma G_step_add :
    ∀ a : Fin 37, ∀ b : Fin 37, 1 ≤ a.val → 1 ≤ b.val →
      7 ≤ a.val + b.val → a.val + b.val ≤ 36 →
      let E : ℕ → ℕ := fun k =>
        if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
        else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)
      let G : ℕ → ℕ := fun k =>
        if k ≤ 6 then
          match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
        else
          max (if k % 2 = 0 then 2 ^ (k / 2) else 0)
            (if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
             else if k % 3 = 1 then 3 ^ (k / 3) + 1
             else 4 * 3 ^ (k / 3 - 1) + 4)
      E a.val + E b.val ≤ G (a.val + b.val) := by
  decide

lemma reachable_le_G {m k : ℕ} (h : Reachable m k) (hk : k ≤ 36) (h3 : ¬ 3 ∣ m) :
    m ≤ (if k ≤ 6 then
          match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
        else
          max (if k % 2 = 0 then 2 ^ (k / 2) else 0)
            (if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
             else if k % 3 = 1 then 3 ^ (k / 3) + 1
             else 4 * 3 ^ (k / 3 - 1) + 4)) := by
  induction h with
  | one => decide
  | @add x y a b hx hy _ _ =>
    by_cases h6 : a + b ≤ 6
    · have hE := reachable_le_E (hx.add hy)
      interval_cases hsum : a + b <;> simp_all <;> omega
    · have ha1 := reachable_pos_snd hx
      have hb1 := reachable_pos_snd hy
      have hEx := reachable_le_E hx
      have hEy := reachable_le_E hy
      have hadd := G_step_add ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      dsimp only at hadd
      exact le_trans (Nat.add_le_add hEx hEy) hadd
  | @mul x y a b hx hy ihx ihy =>
    have ha1 := reachable_pos_snd hx
    have hb1 := reachable_pos_snd hy
    have h3x : ¬ 3 ∣ x := fun hd => h3 (dvd_mul_of_dvd_left hd y)
    have h3y : ¬ 3 ∣ y := fun hd => h3 (dvd_mul_of_dvd_right hd x)
    have hGx := ihx (by omega) h3x
    have hGy := ihy (by omega) h3y
    have hmul := G_step_mul ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    dsimp only at hmul
    exact le_trans (Nat.mul_le_mul hGx hGy) hmul

lemma not_three_dvd_two_pow (n : ℕ) : ¬ 3 ∣ 2 ^ n := by
  intro hd
  have h1 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hd
  omega

lemma two_pow_le_18 (n : ℕ) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) (k : ℕ) (hk : k < 2 * n) :
    ¬ Reachable (2 ^ n) k := by
  intro hr
  have hk36 : k ≤ 36 := by omega
  have hG := reachable_le_G hr hk36 (not_three_dvd_two_pow n)
  have hGmono : ∀ t : Fin 37, ∀ s : Fin 37, t.val ≤ s.val →
      (if t.val ≤ 6 then
          match t.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
        else
          max (if t.val % 2 = 0 then 2 ^ (t.val / 2) else 0)
            (if t.val % 3 = 0 then 2 * 3 ^ (t.val / 3 - 1) + 2
             else if t.val % 3 = 1 then 3 ^ (t.val / 3) + 1
             else 4 * 3 ^ (t.val / 3 - 1) + 4)) ≤
      (if s.val ≤ 6 then
          match s.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
        else
          max (if s.val % 2 = 0 then 2 ^ (s.val / 2) else 0)
            (if s.val % 3 = 0 then 2 * 3 ^ (s.val / 3 - 1) + 2
             else if s.val % 3 = 1 then 3 ^ (s.val / 3) + 1
             else 4 * 3 ^ (s.val / 3 - 1) + 4)) := by
    decide
  have hle : 2 ^ n ≤
      (if (2 * n - 1) ≤ 6 then
          match (2 * n - 1) with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
        else
          max (if (2 * n - 1) % 2 = 0 then 2 ^ ((2 * n - 1) / 2) else 0)
            (if (2 * n - 1) % 3 = 0 then 2 * 3 ^ ((2 * n - 1) / 3 - 1) + 2
             else if (2 * n - 1) % 3 = 1 then 3 ^ ((2 * n - 1) / 3) + 1
             else 4 * 3 ^ ((2 * n - 1) / 3 - 1) + 4)) :=
    le_trans hG (hGmono ⟨k, by omega⟩ ⟨2 * n - 1, by omega⟩ (by dsimp; omega))
  interval_cases n <;> norm_num at hle

lemma E_sum_37_ge2 :
    ∀ a : Fin 36, 2 ≤ a.val → a.val ≤ 35 →
      let E : ℕ → ℕ := fun k =>
        if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
        else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)
      E a.val + E (37 - a.val) < 2 ^ 19 := by
  decide

lemma two_pow_19 (k : ℕ) (hk : k < 38) : ¬ Reachable (2 ^ 19) k := by
  intro hr
  by_cases hk36 : k ≤ 36
  · have hG := reachable_le_G hr hk36 (not_three_dvd_two_pow 19)
    have hGmono : ∀ t : Fin 37,
        (if t.val ≤ 6 then
            match t.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
          else
            max (if t.val % 2 = 0 then 2 ^ (t.val / 2) else 0)
              (if t.val % 3 = 0 then 2 * 3 ^ (t.val / 3 - 1) + 2
               else if t.val % 3 = 1 then 3 ^ (t.val / 3) + 1
               else 4 * 3 ^ (t.val / 3 - 1) + 4)) < 2 ^ 19 := by
      decide
    have hlt := hGmono ⟨k, by omega⟩
    dsimp only at hlt
    omega
  · have hk37 : k = 37 := by omega
    subst hk37
    obtain ⟨m₁, hm₁, m₂, hm₂, n₁, hn₁, n₂, hn₂, hsum, hr₁, hr₂, hop⟩ :=
      (reachable_iff_of_two_le (2 ^ 19) 37 (by norm_num)).1 hr
    rcases hop with hadd | hmul
    · have hn1_pos := reachable_pos_snd hr₁
      have hn2_pos := reachable_pos_snd hr₂
      by_cases h1 : n₁ = 1
      · subst h1
        have hm1_eq : m₁ = 1 := by
          have hle1 := reachable_le_E hr₁
          norm_num at hle1
          have hpos : 0 < m₁ := by
            by_contra h0
            have : m₁ = 0 := by omega
            subst this
            exact not_reachable_zero_fst 1 hr₁
          omega
        have hm2_eq : m₂ = 2 ^ 19 - 1 := by omega
        have hn2_eq : n₂ = 36 := by omega
        subst hn2_eq
        rw [hm2_eq] at hr₂
        have hG := reachable_le_G hr₂ (le_refl 36) (by decide : ¬ 3 ∣ (2 ^ 19 - 1))
        norm_num at hG
      · by_cases h2 : n₂ = 1
        · subst h2
          have hm2_eq : m₂ = 1 := by
            have hle2 := reachable_le_E hr₂
            norm_num at hle2
            have hpos : 0 < m₂ := by
              by_contra h0
              have : m₂ = 0 := by omega
              subst this
              exact not_reachable_zero_fst 1 hr₂
            omega
          have hm1_eq : m₁ = 2 ^ 19 - 1 := by omega
          have hn1_eq : n₁ = 36 := by omega
          subst hn1_eq
          rw [hm1_eq] at hr₁
          have hG := reachable_le_G hr₁ (le_refl 36) (by decide : ¬ 3 ∣ (2 ^ 19 - 1))
          norm_num at hG
        · have hE1 := reachable_le_E hr₁
          have hE2 := reachable_le_E hr₂
          have hn2_sub : n₂ = 37 - n₁ := by omega
          rw [hn2_sub] at hE2
          have hlt := E_sum_37_ge2 ⟨n₁, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp only at hlt
          omega
    · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
      have hm2_eq : m₂ = 2 ^ (19 - i) := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
        rw [hmul, ← pow_add]
        congr 1
        omega
      subst hm2_eq
      have hi18 : i ≤ 18 := by
        have hlt : 2 ^ i < 2 ^ 19 := hm₁
        have : i < 19 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      have hi1 : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        subst this
        simp at hm₂
      have hn1_ge : 2 * i ≤ n₁ := by
        by_contra hlt
        exact two_pow_le_18 i hi1 hi18 n₁ (by omega) hr₁
      have hn2_ge : 2 * (19 - i) ≤ n₂ := by
        by_contra hlt
        exact two_pow_le_18 (19 - i) (by omega) (by omega) n₂ (by omega) hr₂
      omega

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1.H2 := by
  intro h1 h2 n hn9 hn126 k hk
  by_cases hn18 : n ≤ 18
  · exact two_pow_le_18 n (by omega) hn18 k hk
  · by_cases hn19 : n = 19
    · subst hn19
      exact two_pow_19 k hk
    · by_cases hn44 : n ≤ 44
      · exact h1 n (by omega) hn44 k hk
      · exact h2 n (by omega) hn126 k hk

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1
