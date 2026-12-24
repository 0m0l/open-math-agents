import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3
-- Credit: @jaykobdetar
-- This leaf of Fang’s known finite bound (arXiv:2207.12906) follows by
-- bounding the abundancy index strictly below 2: sigma is submultiplicative, each
-- prime power satisfies sigma(p^e) * a ≤ p^e * (a + 1) for a < p, and the exact
-- factors 3^2, 5, 7 together with the six large primes give a ratio below 2.

section

open ArithmeticFunction

private theorem sigma_bound (p e a : ℕ) (hp : p.Prime) (h : a < p) :
    sigma 1 (p ^ e) * a ≤ p ^ e * (a + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have := geom_sum_mul_add k (e + 1)
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at *
  rw [pow_succ] at this
  nlinarith [Nat.mul_le_mul_left (∑ i ∈ Finset.range e, (k + 1) ^ i) h]

private theorem sub (m n : ℕ) : sigma 1 (m * n) ≤ sigma 1 m * sigma 1 n := by
  simp only [sigma_one_apply, Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_image_le_of_nonneg (by simp)

private theorem key : ∀ l u, List.Forall₂ (fun (a, b) x => sigma 1 x * a ≤ x * b) u l →
    sigma 1 l.prod * (u.map Prod.fst).prod ≤ l.prod * (u.map Prod.snd).prod
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    simp only [List.map_cons, List.prod_cons]
    exact (Nat.mul_le_mul_right _ (sub _ _)).trans (by linarith [Nat.mul_le_mul h (key _ _ t)])

private theorem gap {p : ℕ} (hp : p.Prime) (h : 615 ≤ p) : p = 617 ∨ p = 619 ∨ 631 ≤ p := by
  by_cases h' : p < 631
  · interval_cases p <;> first | omega | norm_num at hp
  · omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  rintro xs ys ⟨_ | @⟨_, ⟨_, _⟩, _, _, ⟨-, rfl, -, h3⟩, _ | @⟨_, ⟨_, _⟩, _, _, ⟨-, rfl, -, h5⟩,
    _ | @⟨_, ⟨_, _⟩, _, _, ⟨-, rfl, -, h7⟩, ⟨⟩⟩⟩⟩, ht, hl⟩ - n - hw -
  cases h3 rfl; cases h5 rfl; cases h7 rfl
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  obtain ⟨ha, -, hpa, -, -, _, -, hpb, -, -, _, -, hpc, -, -, _, -, hpd, -, -, _, -, hpe, -, -, _, -, hpf, -⟩ := ht
  have := gap hpa ha
  have := gap hpc (by omega)
  have := Nat.abundant_iff_sum_divisors.mp hw.1
  have : sigma 1 n * _ ≤ n * _ := key _ [(9, 13), (5, 6), (7, 8), (614, 615), (616, 617), (630, 631), (632, 633), (634, 635), (636, 637)]
    (.cons (by decide) <| .cons (by decide) <| .cons (by decide) <|
      .cons (sigma_bound _ _ _ hpa (by omega)) <| .cons (sigma_bound _ _ _ hpb (by omega)) <|
      .cons (sigma_bound _ _ _ hpc (by omega)) <| .cons (sigma_bound _ _ _ hpd (by omega)) <|
      .cons (sigma_bound _ _ _ hpe (by omega)) <| .cons (sigma_bound _ _ _ hpf (by omega)) .nil)
  norm_num [sigma_one_apply] at this
  omega

end
