import OMAReductions.R_oeis_a083557_R1_H2_R1

/-! For starts divisible by four with prime first iterate, the second
iterate either descends or is the prime 18*(m/4)+5. In the latter
case only cofactors 1, 5, 7, 11, and 13 can obstruct descent at
the third iterate. -/
namespace OMA.R_oeis_a083557_R1_H2_R1_H2_R1

open OMA.S_oeis_a083557

private def Descends (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < orbit m n ∧ orbit m n < m

private def secondForm (m : ℕ) : ℕ := 18*(m/4)+5

private def thirdForm (m : ℕ) : ℕ := 54*(m/4)+17

private theorem gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

private theorem gpf_twice_prime {p : ℕ} (hp : p.Prime) : gpf (2*p) = p := by
  rw [gpf, Nat.primeFactors_mul (by decide) hp.ne_zero, Nat.prime_two.primeFactors,
    hp.primeFactors, Finset.sup_union, Finset.sup_singleton, Finset.sup_singleton]
  exact max_eq_right hp.two_le

private theorem factor_positive {N : ℕ} (size : 2 ≤ N) : 0 < gpf N := by
  have hp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hm : N.minFac ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd N, by omega⟩
  exact hp.pos.trans_le (Finset.le_sup (f := id) hm)

private theorem large_factor {m N limit : ℕ} (pos : 0 < m)
    (bound : N < m*limit) (large : m ≤ gpf N) :
    ∃ q k : ℕ, q.Prime ∧ m ≤ q ∧ N = q*k ∧ k < limit := by
  obtain ⟨q, hq, le⟩ := (Finset.le_sup_iff (s := N.primeFactors) (f := id)
    (show ⊥ < m from pos)).mp large
  obtain ⟨qp, div, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨k, eq⟩ := div
  refine ⟨q,k,qp,le,eq,?_⟩
  by_contra! ge
  have a := Nat.mul_le_mul_right limit le
  have b := Nat.mul_le_mul_left q ge
  exact (Nat.not_le_of_gt bound) (eq ▸ a.trans b)

private theorem second_iterate {m : ℕ} (four : m%4=0)
    (prime : (3*(m/2)+1).Prime) : orbit m 2 = gpf (secondForm m) := by
  change gpf (3 * gpf (3*m+2) + 2) = _
  have twice : 3*m+2 = 2*(3*(m/2)+1) := by omega
  rw [twice, gpf_twice_prime prime]
  congr 1
  unfold secondForm
  omega

private theorem third_iterate {m : ℕ} (four : m%4=0)
    (prime : (3*(m/2)+1).Prime) (next : (secondForm m).Prime) :
    orbit m 3 = gpf (thirdForm m) := by
  change gpf (3 * orbit m 2 + 2) = _
  rw [second_iterate four prime, gpf_prime next]
  congr 1
  unfold secondForm thirdForm
  omega

def H1 : Prop := ∀ m : ℕ, 10000 ≤ m → m%4=0 → (3*(m/2)+1).Prime →
  (secondForm m).Prime → (thirdForm m).Prime → Descends m

def H2 : Prop := ∀ m q : ℕ, 10000 ≤ m → m%4=0 → (3*(m/2)+1).Prime →
  (secondForm m).Prime → q.Prime → m ≤ q →
  (thirdForm m = q*5 ∨ thirdForm m = q*7 ∨
    thirdForm m = q*11 ∨ thirdForm m = q*13) → Descends m

theorem main : H1 → H2 → OMA.R_oeis_a083557_R1_H2_R1.H2 := by
  intro h₁ h₂ m big four prime
  by_cases down₂ : gpf (secondForm m) < m
  · refine ⟨2, ?_, ?_⟩
    · rw [second_iterate four prime]
      exact factor_positive (by unfold secondForm; omega)
    · rwa [second_iterate four prime]
  have next : (secondForm m).Prime := by
    obtain ⟨q,k,qp,_,eq,hk⟩ := large_factor (limit := 5) (by omega : 0 < m)
      (by unfold secondForm; omega) (Nat.le_of_not_gt down₂)
    have one : k=1 := by
      unfold secondForm at eq
      interval_cases k <;> omega
    simpa [eq,one] using qp
  by_cases down₃ : gpf (thirdForm m) < m
  · refine ⟨3, ?_, ?_⟩
    · rw [third_iterate four prime next]
      exact factor_positive (by unfold thirdForm; omega)
    · rwa [third_iterate four prime next]
  obtain ⟨q,k,qp,large,eq,hk⟩ := large_factor (limit := 14) (by omega : 0 < m)
    (by unfold thirdForm; omega) (Nat.le_of_not_gt down₃)
  have allowed : k=1 ∨ k=5 ∨ k=7 ∨ k=11 ∨ k=13 := by
    unfold thirdForm at eq
    interval_cases k <;> omega
  rcases allowed with rfl | rfl | rfl | rfl | rfl
  · exact h₁ m big four prime next (by simpa [eq] using qp)
  · exact h₂ m q big four prime next qp large (Or.inl eq)
  · exact h₂ m q big four prime next qp large (Or.inr (Or.inl eq))
  · exact h₂ m q big four prime next qp large (Or.inr (Or.inr (Or.inl eq)))
  · exact h₂ m q big four prime next qp large (Or.inr (Or.inr (Or.inr eq)))

end OMA.R_oeis_a083557_R1_H2_R1_H2_R1
