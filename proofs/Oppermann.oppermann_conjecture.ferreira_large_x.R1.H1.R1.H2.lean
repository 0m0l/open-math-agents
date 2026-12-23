import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H2: hypothesis H2 of reduction
-- Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.
-- A proper prime power in (x, x + sqrt x] is p ^ (j + 2); its exponent j + 2 is at most log2 (x + sqrt x),
-- and two of them with the same exponent are equal, since (p + 1) ^ (j + 2) - p ^ (j + 2) > sqrt x.

namespace OppermannH2Aux

lemma decomp {m : ℕ} (hpp : IsPrimePow m) (hnp : ¬ m.Prime) :
    ∃ p j : ℕ, p.Prime ∧ m = p ^ (j + 2) := by
  have h : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ^ k = m := by
    first
      | exact (isPrimePow_nat_iff m).mp hpp
      | (obtain ⟨p, k, hp, hk, hm⟩ := hpp
         exact ⟨p, k, Nat.prime_iff.mpr hp, hk, hm⟩)
  obtain ⟨p, k, hp, hk, rfl⟩ := h
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnp (by simpa using hp)
  refine ⟨p, k - 2, hp, ?_⟩
  congr 1
  omega

lemma fval {p j : ℕ} (hp : p.Prime) :
    (p ^ (j + 2)).factorization (p ^ (j + 2)).minFac = j + 2 := by
  have hmin : (p ^ (j + 2)).minFac = p := Nat.Prime.pow_minFac hp (by omega)
  rw [hmin]
  first
    | rw [hp.factorization_pow, Finsupp.single_eq_same]
    | simp [Nat.factorization_pow, hp.factorization]

lemma unpack {x m : ℕ}
    (hm : m ∈ (Finset.Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)) :
    ∃ p j : ℕ, p.Prime ∧ m = p ^ (j + 2) ∧ x < m ∧ m ≤ x + x.sqrt := by
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  obtain ⟨⟨h1, h2⟩, hpp, hnp⟩ := hm
  obtain ⟨p, j, hp, rfl⟩ := decomp hpp hnp
  exact ⟨p, j, hp, rfl, h1, h2⟩

lemma gap {x p q j : ℕ} (hp : p.Prime) (hpq : p < q) (h1 : x < p ^ (j + 2))
    (h2 : q ^ (j + 2) ≤ x + x.sqrt) : False := by
  have hs : x.sqrt * x.sqrt ≤ x := Nat.sqrt_le x
  have hpow : p ^ (j + 2) ≤ p ^ (j + 1) * p ^ (j + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hsl : x.sqrt < p ^ (j + 1) := by
    by_contra hc
    have hc' : p ^ (j + 1) ≤ x.sqrt := Nat.le_of_not_lt hc
    have hmul := Nat.mul_le_mul hc' hc'
    exact absurd (lt_of_le_of_lt hs (lt_of_lt_of_le h1 hpow)) (not_lt.mpr hmul)
  have hexp : p ^ (j + 2) + 2 * p ^ (j + 1) + p ^ j ≤ (p + 1) ^ (j + 2) := by
    have h3 : p ^ j ≤ (p + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ p) j
    calc p ^ (j + 2) + 2 * p ^ (j + 1) + p ^ j = p ^ j * (p * p + 2 * p + 1) := by ring
      _ ≤ (p + 1) ^ j * (p * p + 2 * p + 1) := Nat.mul_le_mul_right _ h3
      _ = (p + 1) ^ (j + 2) := by ring
  have hq : (p + 1) ^ (j + 2) ≤ q ^ (j + 2) := Nat.pow_le_pow_left (Nat.succ_le_of_lt hpq) (j + 2)
  clear hpow hs
  generalize p ^ (j + 2) = A at *
  generalize p ^ (j + 1) = B at *
  generalize p ^ j = C at *
  generalize (p + 1) ^ (j + 2) = E at *
  generalize q ^ (j + 2) = G at *
  generalize x.sqrt = s at *
  omega

end OppermannH2Aux

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H2 := by
  intro x
  have hcard : (Finset.Icc 1 (Nat.log 2 (x + x.sqrt))).card = Nat.log 2 (x + x.sqrt) := by
    simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun m : ℕ => m.factorization m.minFac)
  · intro m hm
    have hm' : m ∈ (Finset.Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime) := by
      first
        | exact hm
        | exact Finset.mem_coe.mp hm
    obtain ⟨p, j, hp, rfl, _, h2⟩ := OppermannH2Aux.unpack hm'
    have hlog : j + 2 ≤ Nat.log 2 (x + x.sqrt) := by
      have hb : 2 ^ (j + 2) ≤ x + x.sqrt := le_trans (Nat.pow_le_pow_left hp.two_le _) h2
      first
        | exact Nat.le_log_of_pow_le (by norm_num) hb
        | exact (Nat.pow_le_iff_le_log (by norm_num) (by omega)).mp hb
    have hmem : (p ^ (j + 2)).factorization (p ^ (j + 2)).minFac ∈
        Finset.Icc 1 (Nat.log 2 (x + x.sqrt)) := by
      rw [OppermannH2Aux.fval hp, Finset.mem_Icc]
      exact ⟨by omega, hlog⟩
    first
      | exact hmem
      | exact Finset.mem_coe.mpr hmem
  · intro m1 hm1 m2 hm2 heq
    have hm1' : m1 ∈ (Finset.Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime) := by
      first
        | exact hm1
        | exact Finset.mem_coe.mp hm1
    have hm2' : m2 ∈ (Finset.Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime) := by
      first
        | exact hm2
        | exact Finset.mem_coe.mp hm2
    obtain ⟨p, j, hp, rfl, hl1, hu1⟩ := OppermannH2Aux.unpack hm1'
    obtain ⟨q, i, hq, rfl, hl2, hu2⟩ := OppermannH2Aux.unpack hm2'
    have e : (p ^ (j + 2)).factorization (p ^ (j + 2)).minFac =
        (q ^ (i + 2)).factorization (q ^ (i + 2)).minFac := heq
    rw [OppermannH2Aux.fval hp, OppermannH2Aux.fval hq] at e
    have hij : i = j := by omega
    subst hij
    rcases lt_trichotomy p q with h | h | h
    · exact (OppermannH2Aux.gap hp h hl1 hu2).elim
    · rw [h]
    · exact (OppermannH2Aux.gap hq h hl2 hu1).elim
