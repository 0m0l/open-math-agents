import OMAStatements.S_mo_490052

open OMA.S_mo_490052
open scoped Pointwise

namespace OMA.P_mo_490052

lemma mul_zero_free {A B : Set ℚ} (ha : 0 ∉ A) (hb : 0 ∉ B) :
    0 ∉ A * B := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp h
  exact (mul_ne_zero (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hy))) hxy

lemma build (k r : ℕ) (T : Fin k → Set ℚ) (hT : ∀ l, Thick (T l)) :
    ∀ n b : ℕ, ∃ (S : Fin k → ℕ → Set ℚ) (A : Set ℚ),
      A.Finite ∧ 0 ∉ A ∧ 1 ∈ A ∧
      (∀ l j, b ≤ j → j < b+n → S l j ⊆ T l ∧ AdditiveIP r (S l j)) ∧
      (∀ i j, b ≤ i → i ≤ j → j < b+n → ∀ l : ℕ → Fin k,
        (∏ t ∈ Finset.Icc i j, S (l t) t) ⊆ T (l i) ∧
        (∏ t ∈ Finset.Icc i j, S (l t) t) ⊆ A) := by
  classical
  intro n
  induction n with
  | zero =>
    intro b
    refine ⟨fun _ _ => ∅, {1}, Set.finite_singleton _, by simp, by simp, ?_, ?_⟩
    · intro l j h₁ h₂
      omega
    · intro i j h₁ h₂ h₃
      omega
  | succ n ih =>
    intro b
    obtain ⟨S, A, hAf, hAz, hA1, hS, hP⟩ := ih (b+1)
    let C : Set ℚ := Set.range (fun J : {J : Finset (Fin r) // J.Nonempty} =>
      (J.val.card : ℚ))
    have hCf : C.Finite := Set.finite_range _
    have hCz : 0 ∉ C := by
      rintro ⟨J, hJ⟩
      have hp := Finset.card_pos.mpr J.property
      have : (0 : ℚ) < (J.val.card : ℚ) := by exact_mod_cast hp
      linarith
    choose a ha0 ha using fun l => (hT l).2 (C * A) (hCf.mul hAf)
      (mul_zero_free hCz hAz)
    let D : Fin k → Set ℚ := fun l => C * {a l}
    have hDsub (l : Fin k) : D l * A ⊆ T l := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hy
      have hd' : d = a l := Set.mem_singleton_iff.mp hd
      subst d
      have hh := ha l (c*z) (Set.mul_mem_mul hc hz)
      convert hh using 1 <;> ring
    have hD (l : Fin k) : D l ⊆ T l ∧ AdditiveIP r (D l) := by
      constructor
      · intro x hx
        exact hDsub l (by simpa using Set.mul_mem_mul hx hA1)
      · refine ⟨fun _ => a l, ?_⟩
        intro J hJ
        rw [Finset.sum_const, nsmul_eq_mul]
        exact Set.mul_mem_mul (show (J.card : ℚ) ∈ C from ⟨⟨J, hJ⟩, rfl⟩)
          (Set.mem_singleton _)
    let B : Set ℚ := ⋃ l, D l
    have hBf : B.Finite := Set.finite_iUnion fun l => hCf.mul (Set.finite_singleton _)
    have hBz : 0 ∉ B := by
      intro h
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
      exact mul_zero_free hCz (by simpa [eq_comm] using ha0 l) hl
    let S' : Fin k → ℕ → Set ℚ := fun l j => if j = b then D l else S l j
    refine ⟨S', A ∪ B * A, hAf.union (hBf.mul hAf), ?_, Or.inl hA1, ?_, ?_⟩
    · rintro (h | h)
      · exact hAz h
      · exact mul_zero_free hBz hAz h
    · intro l j h₁ h₂
      by_cases h : j = b
      · simpa [S', h] using hD l
      · simpa [S', h] using hS l j (by omega) (by omega)
    · intro i j hi hij hj l
      have eqTail (u : ℕ) (hu : b < u) :
          (∏ t ∈ Finset.Icc u j, S' (l t) t) =
          (∏ t ∈ Finset.Icc u j, S (l t) t) := by
        apply Finset.prod_congr rfl
        intro t ht
        have ht' := Finset.mem_Icc.mp ht
        simp [S', show t ≠ b by omega]
      by_cases h : i = b
      · subst i
        have hI : Finset.Icc b j = insert b (Finset.Icc (b+1) j) := by
          ext t
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : b ∉ Finset.Icc (b+1) j := by simp
        have htA : (∏ t ∈ Finset.Icc (b+1) j, S (l t) t) ⊆ A := by
          by_cases hj' : b+1 ≤ j
          · exact (hP (b+1) j (by omega) hj' (by omega) l).2
          · rw [Finset.Icc_eq_empty (by omega : ¬ b+1 ≤ j), Finset.prod_empty]
            intro x hx
            have hx' : x = 1 := by simpa using hx
            simpa [hx'] using hA1
        rw [hI, Finset.prod_insert hnot, eqTail (b+1) (by omega)]
        simp only [S', if_pos rfl]
        constructor
        · intro x hx
          obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
          exact hDsub (l b) (Set.mul_mem_mul hy (htA hz))
        · intro x hx
          obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
          exact Or.inr (Set.mul_mem_mul (Set.mem_iUnion.mpr ⟨l b, hy⟩) (htA hz))
      · rw [eqTail i (by omega)]
        obtain ⟨h₁, h₂⟩ := hP i j (by omega) hij (by omega) l
        exact ⟨h₁, fun x hx => Or.inl (h₂ hx)⟩

end OMA.P_mo_490052

theorem OMA.solution : type_of% @OMA.S_mo_490052.main := by
  intro k r N T hT
  obtain ⟨S, A, _, _, _, hs, hp⟩ := OMA.P_mo_490052.build k r T hT N 0
  exact ⟨S, fun l j hj => hs l j (Nat.zero_le _) (by omega),
    fun i j hij hj l => (hp i j (Nat.zero_le _) hij (by omega) l).1⟩
