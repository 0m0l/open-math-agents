import OMAStatements.S_mo_57629

namespace OMA.S_mo_57629.Aux

private lemma card_perm_apply_eq {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card = (n - 1).factorial := by
  have hcard : ∀ k : Fin n,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = k)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card := by
    intro k
    refine Finset.card_nbij' (fun σ => Equiv.swap k j * σ) (fun σ => Equiv.swap k j * σ)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      have hk : σ i = k := (Finset.mem_filter.mp hσ).2
      simp [Equiv.Perm.mul_apply, hk]
    · intro σ hσ
      have hj : σ i = j := (Finset.mem_filter.mp hσ).2
      simp [Equiv.Perm.mul_apply, hj]
    · intro σ _
      simp [← mul_assoc]
    · intro σ _
      simp [← mul_assoc]
  have hsum : ∑ k : Fin n, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = k)).card =
      n.factorial := by
    simpa [Fintype.card_perm] using
      Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin n) => σ i) (fun _ => (1 : ℕ))
  rw [Finset.sum_congr rfl (fun k _ => hcard k)] at hsum
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [Nat.mul_factorial_pred (Nat.ne_of_gt hn)]
  simpa using hsum

end OMA.S_mo_57629.Aux

theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro n hn A
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_fiberwise' Finset.univ (fun σ : Equiv.Perm (Fin n) => σ i) (A i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, OMA.S_mo_57629.Aux.card_perm_apply_eq hn i j, nsmul_eq_mul]
