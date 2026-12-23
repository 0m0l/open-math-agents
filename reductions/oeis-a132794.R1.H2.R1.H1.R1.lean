import OMAReductions.R_oeis_a132794_R1_H2_R1

/-!
The zero-mod-four branch of the Chowla/totient equation forces a precise
residue of the divisor sum of the odd square core of the totient.
Credit: @kimihiro64; builds on @parton69 and @Value-DD.
-/

namespace OMA.R_oeis_a132794_R1_H2_R1_H1_R1

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

private theorem sigLarge {m : ℕ} (hm : 1 < m) : m + 1 ≤ sig m := by
  have h : ({1,m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · rw [Finset.mem_singleton.mp hd]
      exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have h' := Finset.sum_le_sum_of_subset h (f := id)
  rw [Finset.sum_insert (by simpa using hm.ne), Finset.sum_singleton] at h'
  simpa [sig, Nat.add_comm] using h'

private theorem sigSelf {u : ℕ} (hu : Odd u) : u ≤ sig u := by
  have hu0 : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl,hu0⟩)

private theorem sigmaMul {a b : ℕ} (h : a.Coprime b) : sig (a * b) = sig a * sig b := by
  simp only [sig_eq]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private theorem readout {n b u : ℕ} (hn : 2 < n) (hu : Odd u)
    (h : n.totient = 2 ^ b * u) :
    1 ≤ b ∧ (sig n.totient - n.totient - 1) + sig u + 1 =
      2 ^ b * (2 * sig u - u) := by
  have he := Nat.totient_even hn
  have hb : 1 ≤ b := by
    by_contra! hs
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero, one_mul] at h
    rw [h] at he
    obtain ⟨x,hx⟩ := he
    obtain ⟨y,hy⟩ := hu
    omega
  have ht0 : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have ht1 : 1 < n.totient := by obtain ⟨z,hz⟩ := he; omega
  have bound := sigLarge ht1
  have hs := sigSelf hu
  have sigProd : sig n.totient = sig (2 ^ b) * sig u := by
    rw [h]
    exact sigmaMul ((Nat.coprime_two_left.mpr hu).pow_left b)
  have sigTotal : sig n.totient + sig u = 2 ^ b * (2 * sig u) := by
    rw [sigProd]
    calc
      _ = (sig (2 ^ b) + 1) * sig u := by ring
      _ = _ := by rw [sig2, pow_succ]; ring
  have hu2 : u ≤ 2 * sig u := by omega
  have bal : 2 ^ b * (2 * sig u - u) + n.totient = sig n.totient + sig u := by
    rw [h, ← Nat.mul_add, Nat.sub_add_cancel hu2]
    simpa only [h] using sigTotal.symm
  exact ⟨hb, by omega⟩

private def Affine (n b u : ℕ) : Prop :=
  (sig n.totient - n.totient - 1) + sig u + 1 = 2 ^ b * (2 * sig u - u)

/-- Valuation one: the odd square core has divisor sum 1 modulo 4. -/
def H1 : Prop :=
  ∀ a m u : ℕ, 1 ≤ a → Odd m → 1 < m →
    ¬ (m.Prime ∧ ∃ c, m = 2 ^ c + 1) →
    Odd u → IsSquare u → (2 ^ a * m).totient = 2 * u →
    Affine (2 ^ a * m) 1 u → sig u % 4 = 1 →
    let n := 2 ^ a * m
    let s := sig n - n - 1
    let L := sig n.totient - n.totient - 1
    L % 4 = 0 → s.totient ≠ L

/-- Valuation at least two: the odd square core has divisor sum 3 modulo 4. -/
def H2 : Prop :=
  ∀ a m b u : ℕ, 1 ≤ a → Odd m → 1 < m →
    ¬ (m.Prime ∧ ∃ c, m = 2 ^ c + 1) →
    Odd u → IsSquare u → (2 ^ a * m).totient = 2 ^ b * u →
    2 ≤ b → Affine (2 ^ a * m) b u → sig u % 4 = 3 →
    let n := 2 ^ a * m
    let s := sig n - n - 1
    let L := sig n.totient - n.totient - 1
    L % 4 = 0 → s.totient ≠ L

theorem main : H1 → H2 → OMA.R_oeis_a132794_R1_H2_R1.H1 := by
  intro first high a m b u ha hm hm1 hnsp hu husq hf
  dsimp only
  intro hL
  let n := 2 ^ a * m
  let L := sig n.totient - n.totient - 1
  change L % 4 = 0 at hL
  change (sig n - n - 1).totient ≠ L
  have hpow : 2 ≤ (2 : ℕ) ^ a := by
    change 2 ^ 1 ≤ (2 : ℕ) ^ a
    exact Nat.pow_le_pow_right (by decide) ha
  have hn : 2 < n := by
    have e := Nat.mul_le_mul_right m hpow
    dsimp only [n]
    omega
  obtain ⟨hb,hbal⟩ := readout hn hu (show n.totient = 2 ^ b * u from hf)
  change L + sig u + 1 = 2 ^ b * (2 * sig u - u) at hbal
  have hAff : Affine n b u := hbal
  by_cases hb1 : b = 1
  · subst b
    have hs := sigSelf hu
    have hu1 := Nat.odd_iff.mp hu
    rw [pow_one] at hbal
    have out : sig u % 4 = 1 := by omega
    exact first a m u ha hm hm1 hnsp hu husq (by simpa using hf) hAff out hL
  · have hb2 : 2 ≤ b := by omega
    have hd : 4 ∣ (2 : ℕ) ^ b := Nat.pow_dvd_pow 2 hb2
    have hd' : 4 ∣ 2 ^ b * (2 * sig u - u) := dvd_mul_of_dvd_left hd _
    have out : sig u % 4 = 3 := by omega
    exact high a m b u ha hm hm1 hnsp hu husq hf hb2 hAff out hL

end OMA.R_oeis_a132794_R1_H2_R1_H1_R1

