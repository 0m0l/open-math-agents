import OMAStatements.S_mo_498362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498362.main := by
  constructor
  · intro h
    by_contra hne
    have hlt : (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.continuum :=
      lt_of_le_of_ne Cardinal.aleph_one_le_continuum hne
    let ι : Type := (Cardinal.aleph.{0} 1).out
    have hι : Cardinal.mk ι = Cardinal.aleph 1 := Cardinal.mk_out _
    have : Infinite ι := by
      rw [Cardinal.infinite_iff, hι]; exact Cardinal.aleph0_le_aleph 1
    have hunc : ¬ Countable ι := by
      rw [← Cardinal.mk_le_aleph0_iff, hι, not_le]
      exact Cardinal.aleph0_lt_aleph_one
    have hG : Cardinal.mk (Multiplicative (ι →₀ Additive (Equiv.Perm (Fin 3))))
        < Cardinal.continuum := by
      have e : Cardinal.mk (Multiplicative (ι →₀ Additive (Equiv.Perm (Fin 3))))
          = Cardinal.mk (ι →₀ Additive (Equiv.Perm (Fin 3))) := rfl
      rw [e, Cardinal.mk_finsupp_of_infinite, hι]
      have hfin : Cardinal.mk (Additive (Equiv.Perm (Fin 3))) ≤ Cardinal.aleph 1 :=
        (Cardinal.lt_aleph0_of_finite _).le.trans (Cardinal.aleph0_le_aleph 1)
      rw [max_eq_left hfin]
      exact hlt
    obtain ⟨f, hf⟩ := h _ hG
    let a : ι → Equiv.Perm ℕ := fun i =>
      f (Multiplicative.ofAdd (Finsupp.single i (Additive.ofMul (Equiv.swap (0 : Fin 3) 1))))
    let b : ι → Equiv.Perm ℕ := fun i =>
      f (Multiplicative.ofAdd (Finsupp.single i (Additive.ofMul (Equiv.swap (1 : Fin 3) 2))))
    have hcomm : ∀ i j, i ≠ j → a i * b j = b j * a i := by
      intro i j hij
      simp only [a, b, ← map_mul, ← ofAdd_add]
      congr 2
      ext k : 1
      simp only [Finsupp.add_apply]
      by_cases h1 : i = k
      · have h2 : j ≠ k := fun h2 => hij (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    have hnc : ∀ i, a i * b i ≠ b i * a i := by
      intro i hab
      simp only [a, b, ← map_mul, ← ofAdd_add, ← Finsupp.single_add] at hab
      have h1 := Finsupp.single_injective i (Multiplicative.ofAdd.injective (hf hab))
      have h2 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
          = Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := h1
      revert h2
      decide
    have hpt : ∀ i, ∃ n : ℕ, a i (b i n) ≠ b i (a i n) := by
      intro i
      by_contra hcon
      exact hnc i (Equiv.ext fun m => not_not.mp fun hm => hcon ⟨m, hm⟩)
    choose n hn using hpt
    let g : ι → ℕ × ℕ × ℕ × ℕ := fun i => (n i, a i (n i), b i (n i), b i (a i (n i)))
    have hginj : ¬ Function.Injective g := fun hg => hunc hg.countable
    have hex : ∃ i j, g i = g j ∧ i ≠ j := by
      by_contra hcon
      exact hginj fun i j hgij => not_not.mp fun hij => hcon ⟨i, j, hgij, hij⟩
    obtain ⟨i, j, hgij, hij⟩ := hex
    simp only [g, Prod.mk.injEq] at hgij
    obtain ⟨e1, e2, e3, e4⟩ := hgij
    apply hn i
    have hc := congrArg (fun p : Equiv.Perm ℕ => p (n i)) (hcomm i j hij)
    simp only [Equiv.Perm.mul_apply] at hc
    calc a i (b i (n i)) = a i (b j (n j)) := by rw [e3]
      _ = a i (b j (n i)) := by rw [e1]
      _ = b j (a i (n i)) := hc
      _ = b j (a j (n j)) := by rw [e2]
      _ = b i (a i (n i)) := e4.symm
  · intro hCH G _ hG
    rw [← hCH, ← Cardinal.succ_aleph0, Order.lt_succ_iff] at hG
    have hc : Countable G := Cardinal.mk_le_aleph0_iff.mp hG
    obtain ⟨e, he⟩ := exists_injective_nat G
    exact ⟨(Equiv.Perm.viaEmbeddingHom ⟨e, he⟩).comp (MulAction.toPermHom G G),
      (Equiv.Perm.viaEmbeddingHom_injective _).comp MulAction.toPerm_injective⟩
