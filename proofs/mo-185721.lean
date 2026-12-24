import OMAStatements.S_mo_185721

-- Credit: @mjkang-estrella

namespace OMA.P_mo_185721

open OMA.S_mo_185721

lemma inner (a b : ℤ) :
    ∑ s ∈ ({1, -1} : Finset ℤ), ∑ t ∈ ({1, -1} : Finset ℤ), (s * a + t * b) ^ 2
      = 4 * (a ^ 2 + b ^ 2) := by
  rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
  ring

lemma signed (n : ℕ) (x : Fin n → ℤ) : signedUnitSum n x = 2 * ∑ i, x i ^ 2 := by
  unfold signedUnitSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_pair (by norm_num)]
  ring

lemma pairSum (n : ℕ) (a : Fin n → ℤ) :
    2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (a p.1 + a p.2) = (2 * (n : ℤ) - 2) * ∑ i, a i := by
  set g : Fin n × Fin n → ℤ := fun p => a p.1 + a p.2 with hg
  have hall : ∑ p : Fin n × Fin n, g p = 2 * (n : ℤ) * ∑ i, a i := by
    simp only [hg, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have hlt := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
    (fun p => p.1 < p.2) g
  have hnl := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)) (fun p => p.2 < p.1) g
  have hswap : ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
      (fun p => p.2 < p.1), g p
      = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), g p := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨lt_asymm hp, hp⟩
    · intro p _
      simp [hg, add_comm]
  have hdiag : ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
      (fun p => ¬ p.2 < p.1), g p = 2 * ∑ i, a i := by
    have : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
        (fun p => ¬ p.2 < p.1) = (Finset.univ : Finset (Fin n)).map
          ⟨fun i => (i, i), fun i j h => by simpa using h⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨i, by rw [le_antisymm h2 h1]; rfl⟩
      · rintro ⟨k, hk⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hk
        subst h1; subst h2
        exact ⟨le_rfl, le_rfl⟩
    rw [this, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show a i + a i = 2 * a i
    ring
  rw [hswap, hdiag] at hnl
  rw [← hnl] at hlt
  rw [hall] at hlt
  linarith

theorem solve : ∀ (n : ℕ) (x : Fin n → ℤ),
    longRootSum n x = (2 * (n : ℤ) - 2) * signedUnitSum n x ∧
    longRootSum n x + signedUnitSum n x
      = (2 * (n : ℤ) - 1) * (signedUnitSum n x + (0 : ℤ) ^ 2) := by
  intro n x
  have hL : longRootSum n x = 4 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2), (x p.1 ^ 2 + x p.2 ^ 2) := by
    unfold longRootSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => inner _ _
  have hP := pairSum n (fun i => x i ^ 2)
  have hS := signed n x
  constructor
  · rw [hL, hS]; linear_combination 2 * hP
  · rw [hL, hS]; linear_combination 2 * hP

end OMA.P_mo_185721

theorem OMA.solution : type_of% @OMA.S_mo_185721.main := OMA.P_mo_185721.solve
