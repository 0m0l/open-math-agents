import OMAReductions.R_mo_513417_R1_H2_R1

-- Credit: @longvvy

open scoped Matrix
open AddMonoidAlgebra

private abbrev R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)

private noncomputable def augment : R →+* ZMod 2 :=
  liftNCRingHom (RingHom.id _) (1 : Multiplicative (Fin 3 → ℤ) →* ZMod 2)
    (fun _ _ => mul_comm _ _)

private theorem augment_reindex (d : (Fin 3 → ℤ) → (Fin 3 → ℤ)) (x : R) :
    augment (AddMonoidAlgebra.mapDomain d x) = (x.coeff.support.card : ZMod 2) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [AddMonoidAlgebra.mapDomain_sum, Finsupp.sum, map_sum]
  calc
    _ = ∑ k ∈ x.coeff.support, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hne := Finsupp.mem_support_iff.mp hk
      have hone : x.coeff k = 1 := by
        exact (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hne
      rw [mapDomain_single, hone]; exact (AddMonoidAlgebra.liftNCRingHom_single (RingHom.id (ZMod 2)) (1 : Multiplicative (Fin 3 → ℤ) →* ZMod 2) (fun _ _ => mul_comm _ _) (d k) 1).trans (by simp)
    _ = _ := by simp

private theorem augment_count (x : R) :
    augment x = (x.coeff.support.card : ZMod 2) := by
  have hid : AddMonoidAlgebra.mapDomain id x = x := by
    ext k
    simp [AddMonoidAlgebra.mapDomain]
  simpa only [hid] using augment_reindex id x

theorem OMA.solution : OMA.R_mo_513417_R1_H2_R1.H1 := by
  dsimp only [OMA.R_mo_513417_R1_H2_R1.H1]
  intro f _ he
  let M : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j =>
    AddMonoidAlgebra.mapDomain
      (fun x k => if i = 0 ∨ i.val = k.val + 1 then x k else -x k) (f (i ^^^ j))
  change M.det.coeff.support.card ≠ 1
  let c (i : Fin 4) : ZMod 2 := (f i).coeff.support.card
  have hsum : (∑ i, c i) = 0 := by
    simpa only [Nat.cast_sum, c] using he.natCast_zmod_two
  have hrows : (M.map augment) *ᵥ (fun _ => 1) = 0 := by
    funext i
    change (∑ j, augment (M i j) * 1) = 0
    simp only [mul_one]
    calc
      _ = ∑ j, c (i ^^^ j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact augment_reindex _ _
      _ = ∑ j, c j := by
        let e : Fin 4 ≃ Fin 4 := (show Function.Involutive (fun j : Fin 4 => i ^^^ j) from
          (by decide : ∀ i j : Fin 4, i ^^^ (i ^^^ j) = j) i).toPerm _
        exact Equiv.sum_comp e c
      _ = 0 := hsum
  have hdet : (M.map augment).det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hrows
      (i := 0) (by simp)
  intro hcard
  have hm : augment M.det = 0 := (RingHom.map_det augment M).trans hdet
  rw [augment_count, hcard, Nat.cast_one] at hm
  exact one_ne_zero hm
