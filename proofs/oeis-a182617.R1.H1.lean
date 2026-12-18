import OMAReductions.R_oeis_a182617_R1

open OMA.S_oeis_a182617

-- Vertices persist in the visited list, so completed hexagons persist as well.
private lemma visited_step (t : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ (walk t).2.2) : p ∈ (walk (t + 1)).2.2 := by
  simp only [walk, Function.iterate_succ_apply', step]
  exact List.mem_cons_of_mem _ hp

private lemma centers_finite (t : ℕ) :
    {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t).2.2}.Finite := by
  apply (((walk t).2.2).finite_toSet.image (fun p => p - dvec 0)).subset
  intro c hc
  exact ⟨c + dvec 0, hc 0, by simp⟩

theorem OMA.solution : OMA.R_oeis_a182617_R1.H1 := by
  intro s t hst
  have visited : ∀ p ∈ (walk s).2.2, p ∈ (walk t).2.2 := by
    induction t, hst using Nat.le_induction with
    | base => exact fun p hp => hp
    | succ t ht ih => exact fun p hp => visited_step t p (ih p hp)
  apply Set.ncard_le_ncard (t := {c : ℤ × ℤ | ∀ k : Fin 6,
    c + dvec k ∈ (walk t).2.2}) ?_ (centers_finite t)
  intro c hc k
  exact visited _ (hc k)
