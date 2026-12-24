import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2

open scoped Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H2_R2

/-- Peel off the two smallest prime factors, retaining multiplicities. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ Nat.Prime m →
    ∃ r s t : ℕ, r = m.minFac ∧ r.Prime ∧ s.Prime ∧ r ≤ s ∧
      m = r * s * t ∧ (t = 1 ∨ (2 ≤ t ∧ s ≤ t.minFac))

theorem factorization : H1 := by
  intro m hm hc
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u, hu⟩ : r ∣ m := Nat.minFac_dvd m
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u
    · simp at hu
      omega
    · rw [mul_one] at hu
      exact hc (hu.symm ▸ hr)
  let s := u.minFac
  have hs : s.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht⟩ : s ∣ u := Nat.minFac_dvd u
  have hsm : s ∣ m := ⟨r * t, by rw [hu, ht]; ring⟩
  refine ⟨r, s, t, rfl, hr, hs, Nat.minFac_le_of_dvd hs.two_le hsm,
    by rw [hu, ht, mul_assoc], ?_⟩
  by_cases h : t = 1
  · exact Or.inl h
  have ht2 : 2 ≤ t := by
    have : t ≠ 0 := by intro e; rw [e, mul_zero] at ht; omega
    omega
  have hp : t.minFac.Prime := Nat.minFac_prime (by omega)
  exact Or.inr ⟨ht2, Nat.minFac_le_of_dvd hp.two_le
    (dvd_trans (Nat.minFac_dvd t) (show t ∣ u from ⟨s, by rw [ht, mul_comm]⟩))⟩

/-- Shifted semiprimes with smaller factor in the specified range. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    (((Finset.Icc ((N + 2) / 2) N).filter fun q =>
      q.Prime ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2*N < r^6 ∧ r^3 ≤ 2*N ∧
        r ≤ s ∧ 2*q-1 = r*s).card : ℝ) ≤
      13/20 * (N : ℝ) / (Real.log N)^2

/-- Ordered products with a nontrivial rough cofactor.
The cube cutoff follows automatically from the ordering. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    (((Finset.Icc ((N + 2) / 2) N).filter fun q =>
      q.Prime ∧ ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ 2*N < r^6 ∧ r ≤ s ∧
        2 ≤ t ∧ s ≤ t.minFac ∧ 2*q-1 = r*s*t).card : ℝ) ≤
      11/20 * (N : ℝ) / (Real.log N)^2

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H2 := by
  rintro hf ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, fun N hN => ?_⟩
  have hA := ha N (le_trans (le_max_left _ _) hN)
  have hB := hb N (le_trans (le_max_right _ _) hN)
  rw [show (6:ℝ)/5 * N / (Real.log N)^2 =
      13/20 * N / (Real.log N)^2 + 11/20 * N / (Real.log N)^2 by ring]
  refine le_trans ?_ (add_le_add hA hB)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro q hq
  obtain ⟨hi, hp, hn, p, pp, pc, pd⟩ := Finset.mem_filter.mp hq
  have hq2 := hp.two_le
  have hlo := (Finset.mem_Icc.mp hi).1
  have hpl := pp.two_le
  have hlt : p < 2*q-1 := by
    have h4 : 4 * p ≤ p^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right p (Nat.pow_le_pow_left hpl 2)
    omega
  have hc : ¬ Nat.Prime (2*q-1) := by
    intro h
    rcases (Nat.dvd_prime h).mp pd with e | e <;> omega
  obtain ⟨r,s,t,hr,rp,sp,rs,he,ht⟩ := hf (2*q-1) (by omega) hc
  have hd : r ∣ 2*q-1 := hr.symm ▸ Nat.minFac_dvd _
  have hl := lt_of_not_ge (fun h => hn r rp h hd)
  rcases ht with e | ⟨ht2,st⟩
  · have hrc : r^3 ≤ 2*N := by
      rw [hr]
      exact le_trans (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hpl pd) 3) pc
    rw [e, mul_one] at he
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hi,hp,r,s,rp,sp,hl,hrc,rs,he⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hi,hp,r,s,t,rp,sp,hl,rs,ht2,st,he⟩)

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H2_R2
