import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R3
import Mathlib

-- Reduction OeisA232616.conjecture_3.R1.H1.R3.H2.R1 of step OeisA232616.conjecture_3.R1.H1.R3.H2
-- Credit: @francescog91

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40ca0c80ee12a60949c2c4b336ac1bf3b974284e/reductions/OeisA232616.conjecture_3.R1.H1.R3.H1.R1.lean (via LTS Wiki)
private lemma no_square_base (x z n : ℕ) (hx : 1 < x) (hn : 1 < n) (hs : IsSquare x) :
    x ^ n + n ≠ z ^ 2 := by
  obtain ⟨a, rfl⟩ := hs
  have ha : 1 < a := by
    by_contra! h
    exact hx.not_ge (by simpa using Nat.mul_le_mul h h)
  intro he
  rw [mul_pow, ← pow_two] at he
  have hg : n < a ^ n := Nat.lt_pow_self ha
  have hz : a ^ n < z := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have := Nat.pow_le_pow_left (show a ^ n + 1 ≤ z from hz) 2
  nlinarith

private lemma factor_gap (p a j n u w : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hu : ¬ p ∣ u)
    (he : p ^ j * a ^ n + u * u = w ^ 2) :
    ∃ c d : ℕ, c * d = a ^ n ∧
      (p ^ j * c + 2 * u = d ∨ d + 2 * u = p ^ j * c) := by
  have huw : u ≤ w := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0)
    rw [pow_two u] at this
    omega
  have prod : (w - u) * (w + u) = p ^ j * a ^ n := by
    rw [pow_two] at he
    rw [Nat.sub_mul]
    simp only [Nat.mul_add, Nat.mul_comm u w]
    omega
  have div : p ^ j ∣ (w - u) * (w + u) := prod.symm ▸ dvd_mul_right _ _
  have pos := pow_pos hp.pos j
  by_cases h : p ∣ w - u
  · have hn : ¬ p ∣ w + u := by
      intro hplus
      have hd := Nat.dvd_sub hplus h
      rw [show w + u - (w - u) = 2 * u by omega] at hd
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp ((hp.dvd_mul.mp hd).resolve_right hu)
        |>.resolve_left hp.ne_one)
    obtain ⟨c, hc⟩ := hp.prime.pow_dvd_of_dvd_mul_right j hn div
    refine ⟨c, w + u, Nat.eq_of_mul_eq_mul_left pos ?_, Or.inl (by omega)⟩
    rwa [← mul_assoc, ← hc]
  · obtain ⟨c, hc⟩ := hp.prime.pow_dvd_of_dvd_mul_left j h div
    refine ⟨c, w - u, Nat.eq_of_mul_eq_mul_left pos ?_, Or.inr (by omega)⟩
    rw [← mul_assoc, ← hc, mul_comm (w + u)]
    exact prod

/-- Square residual index. The entire remaining prime power lies on
one side of a factor pair with prescribed gap. -/
def H1 : Prop :=
  ∀ p a k n u : ℕ, p.Prime → p ≠ 2 → 0 < a → 0 < k → 0 < u →
    ¬ p ∣ u → n = p ^ (k * 2) * (u * u) → ¬ 2 ∣ n → ¬ IsSquare (p * a) →
    ∀ c d : ℕ, c * d = a ^ n →
      ¬ (p ^ (n - k * 2) * c + 2 * u = d ∨ d + 2 * u = p ^ (n - k * 2) * c)

/-- Nonsquare residual index. Only units that are squares modulo p
can occur, and the new square root must be prime to p. -/
def H2 : Prop :=
  ∀ p a k n m : ℕ, p.Prime → p ≠ 2 → 0 < a → 0 < k → 0 < m →
    ¬ p ∣ m → n = p ^ (k * 2) * m → ¬ 2 ∣ n → ¬ IsSquare (p * a) →
    ¬ IsSquare m → (∃ t : ℕ, t < p ∧ m ≡ t ^ 2 [MOD p]) →
    ∀ w : ℕ, ¬ p ∣ w → p ^ (n - k * 2) * a ^ n + m ≠ w ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R3.H2 := by
  intro gap nonsq x z n hx _hz hn hodd hcommon _hsq heven eqn
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcommon
  have hp2 : p ≠ 2 := fun h => hodd (h ▸ hpn)
  have hn0 : n ≠ 0 := by omega
  obtain ⟨k, hk⟩ := heven p hp hpx
  have he : n.factorization p = k * 2 := by omega
  have hkpos : 0 < k := by
    have := (hp.dvd_iff_one_le_factorization hn0).mp hpn
    omega
  have hlt : k * 2 < n := he ▸ Nat.factorization_lt p hn0
  let m := n / p ^ n.factorization p
  have hm : 0 < m := Nat.ordCompl_pos p hn0
  have hunit : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hnfac : n = p ^ (k * 2) * m := by
    rw [← he]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hns : ¬ IsSquare x := fun h => no_square_base x z n hx hn h eqn
  obtain ⟨a, rfl⟩ := hpx
  have ha : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < p * a)
  have partial_eq : p ^ (k * 2) * (p ^ (n - k * 2) * a ^ n + m) = z ^ 2 := by
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, ← hnfac, ← mul_pow]
    exact eqn
  have hzdiv : p ^ k ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← partial_eq]
    exact dvd_mul_right _ _
  obtain ⟨w, hw⟩ := hzdiv
  rw [hw, mul_pow, ← pow_mul] at partial_eq
  have hw2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k * 2)) partial_eq
  by_cases hs : IsSquare m
  · obtain ⟨u, hu⟩ := hs
    rw [hu] at hw2 hnfac hunit hm
    have hpu : ¬ p ∣ u := fun h => hunit (dvd_mul_of_dvd_left h u)
    obtain ⟨c, d, hcd, hor⟩ := factor_gap p a (n - k * 2) n u w hp hp2 hpu hw2
    exact gap p a k n u hp hp2 ha hkpos (Nat.pos_of_mul_pos_left hm)
      hpu hnfac hodd hns c d hcd hor
  · have hd : p ∣ p ^ (n - k * 2) * a ^ n :=
      dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hmw : m ≡ w ^ 2 [MOD p] := by
      rw [← hw2]
      exact Nat.right_modEq_add_iff.mpr hd
    have hwunit : ¬ p ∣ w := by
      intro h
      have hh := dvd_pow h (by decide : (2 : ℕ) ≠ 0)
      rw [← hw2] at hh
      exact hunit ((Nat.dvd_add_iff_right hd).mpr hh)
    exact nonsq p a k n m hp hp2 ha hkpos hm hunit hnfac hodd hns hs
      ⟨w % p, Nat.mod_lt _ hp.pos, hmw.trans ((Nat.mod_modEq w p).symm.pow 2)⟩ w hwunit hw2

end OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1
