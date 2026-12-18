import OMAStatements.S_arxiv_2505_08211
import Mathlib

namespace X250508211
open OMA.S_arxiv_2505_08211

theorem B_zero (k i j : ℕ) (hij : i ≠ j) (z : ℂ) (s c : Fin k) (hs : i ≤ s.val) (hc : c.val < i) :
    braidMatrix k j z s c = 0 := by
  simp only [braidMatrix]
  split_ifs <;> try omega
  rw [Matrix.one_apply_ne]
  intro hsc; rw [hsc] at hs; omega

theorem main' : ∀ (k i j : ℕ), 1 ≤ i → i ≤ k - 1 → 1 ≤ j → j ≤ k - 1 → i ≠ j →
    ∀ (M : Matrix (Fin k) (Fin k) ℂ) (z : ℂ) (I : Finset (Fin k)), I.card = i →
    ∀ h : (firstIndices k i).card = I.card,
    minor (M * braidMatrix k j z) I (firstIndices k i) h = minor M I (firstIndices k i) h := by
  intro k i j hi1 hik hj1 hjk hij M z I hI h
  set n := I.card with hn
  set e := I.orderEmbOfFin rfl
  set g := (firstIndices k i).orderEmbOfFin h with hgdef
  have hg : ∀ m : Fin n, (g m).val = m.val := by
    have hu := Finset.orderEmbOfFin_unique h (f := fun m : Fin n => (⟨m.val, by omega⟩ : Fin k))
      (fun m => by simp [firstIndices]; omega) (fun a b hab => by simpa using hab)
    intro m
    rw [hgdef, ← hu]
  have hrange : Finset.univ.map g.toEmbedding = firstIndices k i := by
    simp [g, Finset.map_orderEmbOfFin_univ]
  set B := braidMatrix k j z
  have step1 : (M * B).submatrix e g = M.submatrix e g * B.submatrix g g := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (firstIndices k i))]
    · rw [← hrange, Finset.sum_map]; rfl
    · intro s _ hs
      simp only [firstIndices, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
      rw [show B s (g b) = 0 from B_zero k i j hij z s (g b) hs (by rw [hg]; omega), mul_zero]
  have hCe : ∀ a b : Fin n, B.submatrix g g a b =
      (if a.val + 1 = j ∧ b.val + 1 = j then z
       else if a.val + 1 = j ∧ b.val + 1 = j + 1 then -1
       else if a.val + 1 = j + 1 ∧ b.val + 1 = j then 1
       else if a.val + 1 = j + 1 ∧ b.val + 1 = j + 1 then 0
       else if a = b then 1 else 0) := by
    intro a b
    simp only [Matrix.submatrix_apply, B, braidMatrix, hg, Matrix.one_apply, g.injective.eq_iff]
  have detC : (B.submatrix g g).det = 1 := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have : B.submatrix g g = 1 := by
        ext a b
        have ha := a.2; have hb := b.2
        rw [hCe, Matrix.one_apply]
        split_ifs <;> first | rfl | omega | (exfalso; simp_all)
      rw [this, Matrix.det_one]
    · have hjn : j < n := by omega
      set p : Fin n := ⟨j - 1, by omega⟩ with hp
      set q : Fin n := ⟨j, hjn⟩ with hq
      have hpq : p ≠ q := by intro e; have := congrArg Fin.val e; simp [p, q] at this; omega
      have hperm := Matrix.det_permute' (Equiv.swap p q) (B.submatrix g g)
      rw [Equiv.Perm.sign_swap hpq] at hperm
      have htri : ((B.submatrix g g).submatrix id (Equiv.swap p q)).BlockTriangular id := by
        intro a b hab
        have hab' : b.val < a.val := hab
        show (B.submatrix g g) a (Equiv.swap p q b) = 0
        by_cases hbp : b = p
        · rw [hbp, Equiv.swap_apply_left, hCe]
          have h1 : a ≠ p := by intro e; rw [e, ← hbp] at hab'; omega
          have h2 : a.val ≠ j - 1 := fun e => h1 (Fin.ext e)
          simp only [q]
          split_ifs <;> first | rfl | omega | (exfalso; simp_all [Fin.ext_iff])
        · by_cases hbq : b = q
          · rw [hbq, Equiv.swap_apply_right, hCe]
            have h2 : j < a.val := by rw [hbq] at hab'; simpa [q] using hab'
            simp only [p]
            split_ifs <;> first | rfl | omega | (exfalso; simp_all [Fin.ext_iff])
          · rw [Equiv.swap_apply_of_ne_of_ne hbp hbq, hCe]
            have h3 : b.val ≠ j - 1 := fun e => hbp (Fin.ext e)
            have h4 : b.val ≠ j := fun e => hbq (Fin.ext e)
            have h5 : a ≠ b := fun e => by rw [e] at hab'; omega
            split_ifs <;> first | rfl | omega | (exfalso; simp_all [Fin.ext_iff])
      rw [Matrix.det_of_upperTriangular htri, Finset.prod_eq_single p] at hperm
      · have hv : ((B.submatrix g g).submatrix id (Equiv.swap p q)) p p = -1 := by
          show (B.submatrix g g) p (Equiv.swap p q p) = -1
          rw [Equiv.swap_apply_left, hCe]
          simp only [p, q]
          split_ifs <;> first | rfl | omega | (exfalso; simp_all [Fin.ext_iff])
        rw [hv] at hperm
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hperm
        linear_combination hperm
      · intro a _ hap
        show (B.submatrix g g) a (Equiv.swap p q a) = 1
        by_cases haq : a = q
        · rw [haq, Equiv.swap_apply_right, hCe]
          simp only [p, q]
          split_ifs <;> first | rfl | omega | (exfalso; simp_all [Fin.ext_iff])
        · rw [Equiv.swap_apply_of_ne_of_ne hap haq, hCe]
          have h3 : a.val ≠ j - 1 := fun e => hap (Fin.ext e)
          have h4 : a.val ≠ j := fun e => haq (Fin.ext e)
          split_ifs <;> first | rfl | omega | (exfalso; simp_all [Fin.ext_iff])
      · simp
  unfold minor
  rw [step1, Matrix.det_mul, detC, mul_one]

end X250508211

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08211.main := X250508211.main'
