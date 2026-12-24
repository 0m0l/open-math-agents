import OMAReductions.R_Erdos291_erdos_291_parts_i_R2

namespace OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R2

open Erdos291

/-- One direction of the local harmonic congruence. -/
def H1 : Prop :=
  let bad := fun (p k : ℕ) =>
    (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num
  ∀ n p : ℕ, p.Prime → p ≤ n → p ∣ a n → bad p (n / p ^ Nat.log p n)

/-- A square-root lower bound along an unbounded sequence of scales. -/
def H2 : Prop :=
  let bad := fun (p k : ℕ) =>
    (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num
  let survivors := fun (x : ℕ) =>
    {n | x ≤ n ∧ n < 2*x ∧ ∀ p : ℕ, p.Prime → p ≤ n → p*p ≤ 2*x →
      ¬ bad p (n / p ^ Nat.log p n)}
  ∀ b : ℕ, ∃ x : ℕ, b < x ∧ Nat.sqrt x ≤ (survivors x).ncard

/-- On sufficiently populated scales, the large-prime blocks miss some survivors. -/
def H3 : Prop :=
  let bad := fun (p k : ℕ) =>
    (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num
  let survivors := fun (x : ℕ) =>
    {n | x ≤ n ∧ n < 2*x ∧ ∀ p : ℕ, p.Prime → p ≤ n → p*p ≤ 2*x →
      ¬ bad p (n / p ^ Nat.log p n)}
  let losses := fun (x : ℕ) =>
    {n ∈ survivors x | ∃ p k : ℕ, p.Prime ∧ p ≤ n ∧ 2*x < p*p ∧
      k*p ≤ n ∧ n < (k+1)*p ∧ bad p k}
  ∃ B : ℕ, ∀ x : ℕ, B < x → Nat.sqrt x ≤ (survivors x).ncard →
    (losses x).ncard < (survivors x).ncard

theorem main : H1 → H2 → H3 → OMA.R_Erdos291_erdos_291_parts_i_R2.H2 := by
  let bad := fun (p k : ℕ) =>
    (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num
  let survivors := fun (x : ℕ) =>
    {n | x ≤ n ∧ n < 2*x ∧ ∀ p : ℕ, p.Prime → p ≤ n → p*p ≤ 2*x →
      ¬ bad p (n / p ^ Nat.log p n)}
  let losses := fun (x : ℕ) =>
    {n ∈ survivors x | ∃ p k : ℕ, p.Prime ∧ p ≤ n ∧ 2*x < p*p ∧
      k*p ≤ n ∧ n < (k+1)*p ∧ bad p k}
  intro localRule many sparsity m
  obtain ⟨B, sparse⟩ := sparsity
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨x, hx, count⟩ := many (max B N)
    obtain ⟨hb, hn⟩ := max_lt_iff.mp hx
    have fin : (losses x).Finite :=
      (Set.finite_Iio (2*x)).subset (fun _ h => h.1.2.1)
    obtain ⟨n, hs, hl⟩ : ∃ n ∈ survivors x, n ∉ losses x := by
      by_contra! h
      exact (sparse x hb count).not_ge (Set.ncard_le_ncard h fin)
    have good : Nat.gcd (a n) (L n) = 1 := by
      by_contra h
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨ha, hL⟩ := Nat.dvd_gcd_iff.mp hd
      obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff id).mp
        (hL.trans ((Finset.Icc 1 n).lcm_dvd_prod id))
      have hpn := (Nat.le_of_dvd (Finset.mem_Icc.mp hi).1 hpi).trans (Finset.mem_Icc.mp hi).2
      have hk := localRule n p hp hpn ha
      rcases le_or_gt (p*p) (2*x) with small | large
      · exact hs.2.2 p hp hpn small hk
      have logeq : Nat.log p n = 1 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · simpa using hpn
        · simpa [pow_two] using hs.2.1.trans large
      rw [logeq, pow_one] at hk
      exact hl ⟨hs, p, n/p, hp, hpn, large, Nat.div_mul_le_self n p,
        (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _), hk⟩
    refine ⟨2*x, ?_⟩
    let S := {i : ℕ | Nat.gcd (a i) (L i) = 1}
    have fresh : n ∉ S ∩ Set.Iio N := fun h => (hn.trans_le hs.1).not_ge (le_of_lt h.2)
    have sub : insert n (S ∩ Set.Iio N) ⊆ S ∩ Set.Iio (2*x) := by
      rintro i (rfl | hi)
      · exact ⟨good, hs.2.1⟩
      · exact ⟨hi.1, lt_trans hi.2 (hn.trans (hs.1.trans_lt hs.2.1))⟩
    have bound := Set.ncard_le_ncard sub ((Set.finite_Iio _).inter_of_right _)
    rw [Set.ncard_insert_of_notMem fresh ((Set.finite_Iio _).inter_of_right _)] at bound
    exact (Nat.succ_le_succ hN).trans bound

end OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R2
