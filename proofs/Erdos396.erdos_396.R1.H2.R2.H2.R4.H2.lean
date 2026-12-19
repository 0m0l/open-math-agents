import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R4
import Mathlib

theorem carry_aux (u v q : ℕ) (hu : u < q) (hv : v < q) : q ≤ u + v ↔ (u + v) % q < u := by
  constructor
  · intro h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    by_contra hlt
    rw [Nat.not_le] at hlt
    rw [Nat.mod_eq_of_lt hlt] at h
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R4.H2 := by
  classical
  intro p a r L hp hr hL
  have hpos : 0 < p := hp.pos
  have hp2 := hp.two_le
  have hpa : 0 < p ^ a := by positivity
  have hlog : ∀ y : ℕ, y < p ^ (a + 1) → Nat.log p y < a + 1 := by
    intro y hy
    rcases Nat.eq_zero_or_pos y with rfl | h
    · simp
    · exact Nat.log_lt_of_lt_pow h.ne' hy
  have hlogr : Nat.log p r < a + 1 := by
    apply hlog
    rw [pow_succ]; nlinarith
  have hlogc : Nat.log p (2 * r) < a + 1 := by
    apply hlog
    rw [pow_succ]; nlinarith
  have hdesc : (r.descFactorial L).factorization p =
      L.factorial.factorization p + (r.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hL).ne']
    rfl
  have hch : (r.choose L).factorization p =
      ((Finset.Ico 1 (a + 1)).filter fun i => p ^ i ≤ L % p ^ i + (r - L) % p ^ i).card :=
    Nat.factorization_choose hp hL hlogr
  have hcb : r.centralBinom.factorization p =
      ((Finset.Ico 1 (a + 1)).filter fun i => p ^ i ≤ r % p ^ i + (2 * r - r) % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose hp (by omega) hlogc
  have e1 : ((Finset.Ico 1 (a + 1)).filter fun i => p ^ i ≤ L % p ^ i + (r - L) % p ^ i) =
      (Finset.Icc 1 a).filter (fun j => r % p ^ j < L % p ^ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    have hq : 0 < p ^ j := by positivity
    have hu := Nat.mod_lt L hq
    have hv := Nat.mod_lt (r - L) hq
    have hm : r % p ^ j = (L % p ^ j + (r - L) % p ^ j) % p ^ j := by
      rw [← Nat.add_mod]; congr 1; omega
    rw [hm, ← carry_aux _ _ _ hu hv]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨⟨hj.1, by omega⟩, h⟩
    · rintro ⟨hj, h⟩
      exact ⟨⟨hj.1, by omega⟩, h⟩
  have e2 : ((Finset.Ico 1 (a + 1)).filter fun i => p ^ i ≤ r % p ^ i + (2 * r - r) % p ^ i) =
      (Finset.Icc 1 a).filter (fun j => p ^ j ≤ 2 * (r % p ^ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    have : 2 * r - r = r := by omega
    rw [this]
    constructor <;> rintro ⟨hj, h⟩ <;> exact ⟨⟨hj.1, by omega⟩, by omega⟩
  rw [hdesc, hch, hcb, e1, e2]
