import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2
import Mathlib

/-! Dyadic intervals contain Sidon sets of size comparable to their square-root length. -/

open Finset

-- The Erdős–Turán construction is adapted from `proofs/Erdos44.sidon_set_lower_bound.lean`.
private lemma exists_sidon_block (p t : ℕ) (hp : p.Prime) (hp₂ : 2 < p)
    (hlen : 2 * p ^ 2 ≤ t) :
    ∃ S : Finset ℕ, S ⊆ Ico t (t + t) ∧ IsSidon (S : Set ℕ) ∧ S.card = p := by
  let r (a : ℕ) := a ^ 2 % p
  let f (a : ℕ) := t + (2 * p * a + r a)
  have hr (a : ℕ) : r a < p := Nat.mod_lt _ hp.pos
  have hrepr (a b : ℕ) :
      f a + f b = (t + t) + (2 * p * (a + b) + (r a + r b)) := by
    dsimp [f]
    ring
  -- The sum of the low digits is below the base, so it causes no carry.
  have hdiv (a b : ℕ) : (f a + f b - (t + t)) / (2 * p) = a + b := by
    have hbase : 0 < 2 * p := Nat.mul_pos (by decide) hp.pos
    have hlow : r a + r b < 2 * p := by
      have ha := hr a
      have hb := hr b
      omega
    rw [hrepr, Nat.add_sub_cancel_left, Nat.mul_add_div hbase, Nat.div_eq_of_lt hlow, Nat.add_zero]
  have hindex {a b c d : ℕ} (h : f a + f b = f c + f d) : a + b = c + d := by
    simpa only [hdiv] using congrArg (fun n : ℕ => (n - (t + t)) / (2 * p)) h
  have : Fact p.Prime := ⟨hp⟩
  have hcast := CharP.natCast_injOn_Iio (ZMod p) p
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : (2 : ℕ) = 0 := hcast hp₂ hp.pos (by simpa using h)
    omega
  refine ⟨(range p).image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    refine mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ t⟩
    calc
      2 * p * a + r a < 2 * p * (a + 1) := by
        have := hr a
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ 2 * p * p := Nat.mul_le_mul_left _ (mem_range.mp ha)
      _ ≤ t := by simpa only [pow_two, Nat.mul_assoc] using hlen
  · intro x hx z hz y hy w hw he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    obtain ⟨d, hd, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    have hsum := hindex he
    have hres : r a + r b = r c + r d := by
      simp only [hrepr, hsum] at he
      exact Nat.add_left_cancel (Nat.add_left_cancel he)
    have hs : (a : ZMod p) + b = (c : ZMod p) + d := by
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hsum
    have hq : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 =
        (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
      simpa only [r, Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using
        congrArg (fun n : ℕ => (n : ZMod p)) hres
    have hzero : (2 : ZMod p) * (((a : ZMod p) - c) * ((a : ZMod p) - d)) = 0 := by
      linear_combination ((a : ZMod p) - b - c - d) * hs + hq
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left htwo) with hac | had
    · have h : a = c := hcast (mem_range.mp ha) (mem_range.mp hc) (sub_eq_zero.mp hac)
      exact Or.inl ⟨congrArg f h, congrArg f (by omega : b = d)⟩
    · have h : a = d := hcast (mem_range.mp ha) (mem_range.mp hd) (sub_eq_zero.mp had)
      exact Or.inr ⟨congrArg f h, congrArg f (by omega : b = c)⟩
  · rw [card_image_of_injOn, card_range]
    intro a _ b _ h
    simpa only [Nat.add_zero] using
      hindex (b := 0) (d := 0) (congrArg (fun n => n + f 0) h)

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H1 := by
  classical
  have hex (j : ℕ) :
      ∃ S : Finset ℕ, S ⊆ Ico (2 ^ j) (2 ^ (j + 1)) ∧ IsSidon (S : Set ℕ) ∧
        (5 ≤ j → 2 ^ j ≤ S.card ^ 2 * (j + 1) ^ 2) := by
    by_cases hj : 5 ≤ j
    · let k := (j - 3) / 2
      let n : ℕ := 2 ^ k
      have hk : 1 ≤ k := by
        dsimp [k]
        omega
      have hn : 2 ≤ n := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk
      obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
      have hlo : n ^ 2 * 8 ≤ 2 ^ j := by
        change (2 ^ k : ℕ) ^ 2 * 2 ^ 3 ≤ 2 ^ j
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [k]
        omega
      have hhi : 2 ^ j ≤ n ^ 2 * 16 := by
        change 2 ^ j ≤ (2 ^ k : ℕ) ^ 2 * 2 ^ 4
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [k]
        omega
      have hfit : 2 * p ^ 2 ≤ 2 ^ j := by
        calc
          2 * p ^ 2 ≤ 2 * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpn _)
          _ = n ^ 2 * 8 := by ring
          _ ≤ 2 ^ j := hlo
      obtain ⟨S, hloc, hsid, hcard⟩ := exists_sidon_block p (2 ^ j) hp (by omega) hfit
      refine ⟨S, ?_, hsid, ?_⟩
      · simpa only [pow_succ, Nat.mul_two] using hloc
      · intro _
        rw [hcard]
        have hscale : 16 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega : 4 ≤ j + 1) 2
        exact hhi.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hnp.le 2) hscale)
    · exact ⟨∅, empty_subset _, by simp [IsSidon], fun hj' => (hj hj').elim⟩
  choose A hloc hsid hDens using hex
  refine ⟨0, 5, A, hloc, ?_, hDens⟩
  intro j a ha b hb u hu v hv hsum
  exact hsid j a ha u hu b hb v hv hsum
