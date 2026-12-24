import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1

-- Step oeis-a400171.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a400171.R2.H2.R1.H2.R2.H2.R1
-- Credit: @mjkang-estrella
-- H1 := ∀ k : ℕ, 1 < k → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →     Squarefree k → k.primeFactors.card = 8 →     primorialLog k ∣ arithmeticDerivative k →     arithmeticDerivative k / primorialLog k = 1

open OMA.S_oeis_a400171
open Finset Nat

private theorem primorial_peel_cert {p : ℕ} (hp : p.Prime) :
    primorial p = p * primorial (p - 1) := by
  have he : p.primesLE = insert p (p - 1).primesLE := by
    ext x
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨hl, hx⟩
      by_cases h : x = p
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hx⟩
    · rintro (rfl | ⟨hl, hx⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, hx⟩
  have hn : p ∉ (p - 1).primesLE := by
    intro hm
    have hh := (Nat.mem_primesLE.mp hm).1
    have hpp := hp.two_le
    omega
  rw [primorial_eq_prod_primesLE, he, Finset.prod_insert hn, ← primorial_eq_prod_primesLE]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem eight_base :
    ∀ q : Fin 256, q.val.Prime → 41 ≤ q.val →
      8 * q.val ^ 7 < primorial (q.val - 1) := by
  decide +kernel

private theorem eight_lower (q : ℕ) (hq : q.Prime) (hqlo : 41 ≤ q) :
    8 * q ^ 7 < primorial (q - 1) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hs : q < 256
    · exact eight_base ⟨q,hs⟩ hq hqlo
    · have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      obtain ⟨p,hp,hpL,hpU⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
      have hpq : p < q := by omega
      have hpB : 128 ≤ p := by omega
      have hqp : q ≤ 2*p := by omega
      have hl := ih p hpq hp (by omega)
      have hpow : q^7 ≤ (2*p)^7 := by gcongr
      calc
        8*q^7 ≤ 8*(2*p)^7 := Nat.mul_le_mul_left _ hpow
        _ = 128 * (8 * p^7) := by ring
        _ ≤ p * (8 * p^7) := Nat.mul_le_mul_right _ hpB
        _ < p * primorial (p-1) := Nat.mul_lt_mul_of_pos_left hl hp.pos
        _ = primorial p := (primorial_peel_cert hp).symm
        _ ≤ primorial (q-1) := primorial_mono (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem eight_finite :
    ∀ s : ↥((primesLE 40).powersetCard 8),
      ¬ (∑ p ∈ s.val, primorial (p - 1)) ∣ (∑ p ∈ s.val, ∏ t ∈ s.val.erase p, t) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro k hk hn hsq hc hdvd
  classical
  let s := k.primeFactors
  have hscard : s.card = 8 := hc
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  let q := s.max' hs
  have hqs : q ∈ s := Finset.max'_mem _ _
  have hp (p : ℕ) (hps : p ∈ s) : p.Prime :=
    (Nat.mem_primeFactors.mp hps).1
  have hpd (p : ℕ) (hps : p ∈ s) : p ∣ k :=
    (Nat.mem_primeFactors.mp hps).2.1
  have hq : q.Prime := hp q hqs
  have hle (p : ℕ) (hps : p ∈ s) : p ≤ q :=
    Finset.le_max' s p hps
  have hone (p : ℕ) (hps : p ∈ s) : k.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hsq (hp p hps) (hpd p hps)
  have quot (p : ℕ) (hps : p ∈ s) : k / p = ∏ t ∈ s.erase p, t := by
    have hsprod : (∏ t ∈ s.erase p, t) * p = k :=
      (Finset.prod_erase_mul s (fun t : ℕ => t) hps).trans
        (Nat.prod_primeFactors_of_squarefree hsq)
    rw [← hsprod, Nat.mul_div_cancel _ (hp p hps).pos]
  have hL : primorialLog k = ∑ p ∈ s, primorial (p - 1) := by
    unfold primorialLog
    apply Finset.sum_congr rfl
    intro p hps
    rw [hone p hps, one_mul]
  have hD : arithmeticDerivative k = ∑ p ∈ s, ∏ t ∈ s.erase p, t := by
    unfold arithmeticDerivative
    apply Finset.sum_congr rfl
    intro p hps
    rw [hone p hps, one_mul, quot p hps]
  have lb : primorial (q-1) ≤ primorialLog k := by
    rw [hL]
    exact Finset.single_le_sum (fun p _ => Nat.zero_le (primorial (p-1))) hqs
  have dp : 0 < arithmeticDerivative k := by
    have dlow : k/q ≤ arithmeticDerivative k := by
      unfold arithmeticDerivative
      have hh := Finset.single_le_sum (fun (p : ℕ) (_ : p ∈ k.primeFactors) =>
        Nat.zero_le (k.factorization p * (k/p))) hqs
      simpa only [hone q hqs,one_mul] using hh
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd (by omega) (hpd q hqs)) hq.pos) dlow
  have db : arithmeticDerivative k ≤ s.card * q^(s.card-1) := by
    rw [hD]
    have each (p : ℕ) (hps : p ∈ s) : (∏ t ∈ s.erase p, t) ≤ q^(s.card-1) := by
      have hw : (∏ t ∈ s.erase p, t) ≤ ∏ _t ∈ s.erase p, q :=
        Finset.prod_le_prod' (fun t ht => hle t (Finset.mem_of_mem_erase ht))
      rwa [Finset.prod_const, Finset.card_erase_of_mem hps] at hw
    calc
      _ ≤ ∑ _p ∈ s, q^(s.card-1) := Finset.sum_le_sum each
      _ = s.card * q^(s.card-1) := by simp
  by_cases hsmall : q < 41
  · have hsub : s ⊆ primesLE 40 := fun p hp' =>
      Nat.mem_primesLE.mpr ⟨by have := hle p hp'; omega, hp p hp'⟩
    exact (eight_finite ⟨s,Finset.mem_powersetCard.mpr ⟨hsub,hc⟩⟩
      (by simpa only [hL,hD] using hdvd)).elim
  · have hbig := eight_lower q hq (by omega)
    have hup : arithmeticDerivative k ≤ 8*q^7 := by simpa [hscard] using db
    exact ((not_lt_of_ge (Nat.le_of_dvd dp hdvd))
      (lt_of_le_of_lt hup (lt_of_lt_of_le hbig lb))).elim
