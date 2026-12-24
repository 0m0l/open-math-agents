import OMAStatements.S_mo_377511

open OMA.S_mo_377511
open Matrix Finset

namespace OMA.P_mo_377511

noncomputable def eps {N : ℕ} (j : Fin N → Fin N) : ℂ :=
  (Matrix.of (fun k l => (1 : Matrix (Fin N) (Fin N) ℂ) (j k) l)).det

lemma eps_id (N : ℕ) : eps (fun k : Fin N => k) = 1 := by
  change (1 : Matrix (Fin N) (Fin N) ℂ).det = 1
  exact Matrix.det_one

lemma eps_inv {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det = 1)
    (j : Fin N → Fin N) :
    (∑ i : Fin N → Fin N, (∏ k : Fin N, g (j k) (i k)) * eps i) = eps j := by
  classical
  let D := (Matrix.detRowAlternating (n := Fin N) (R := ℂ)).toMultilinearMap
  let b : Fin N → Fin N → ℂ := fun i l => (1 : Matrix (Fin N) (Fin N) ℂ) i l
  have hrow : (fun k : Fin N => ∑ i : Fin N, g (j k) i • b i) =
      (fun k l => g (j k) l) := by
    funext k l
    simp [b, Matrix.one_apply, mul_ite]
  have h := D.map_sum (fun k i => g (j k) i • b i)
  rw [hrow] at h
  simp_rw [D.map_smul_univ, smul_eq_mul] at h
  change (Matrix.of (fun k l => g (j k) l)).det =
    (∑ i : Fin N → Fin N, (∏ k : Fin N, g (j k) (i k)) * eps i) at h
  rw [← h]
  have hm : Matrix.of (fun k l => g (j k) l) =
      Matrix.of (fun k l => (1 : Matrix (Fin N) (Fin N) ℂ) (j k) l) * g := by
    ext k l
    simp [Matrix.mul_apply, Matrix.one_apply, ite_mul]
  rw [hm, Matrix.det_mul, hg, mul_one]
  rfl

set_option maxHeartbeats 2000000 in
lemma blocks {N n m : ℕ} (e : Fin m × Fin N ≃ Fin n) :
    ∃ v : (Fin n → Fin N) → ℂ, v ≠ 0 ∧
      ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → act g n v = v := by
  classical
  let v : (Fin n → Fin N) → ℂ := fun j => ∏ a : Fin m, eps (fun b => j (e (a,b)))
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have h := congrFun hv (fun k => (e.symm k).2)
    simpa [v, eps_id] using h
  · intro g hg
    funext j
    change (∑ i : Fin n → Fin N, (∏ k : Fin n, g (j k) (i k)) *
      ∏ a : Fin m, eps (fun b => i (e (a,b)))) = _
    let E : (Fin n → Fin N) ≃ (Fin m → Fin N → Fin N) :=
      (e.symm.arrowCongr (Equiv.refl (Fin N))).trans (Equiv.curry _ _ _)
    calc
      _ = ∑ i : Fin m → Fin N → Fin N,
          ∏ a : Fin m, (∏ b : Fin N, g (j (e (a,b))) (i a b)) * eps (i a) := by
        apply Fintype.sum_equiv E
        intro i
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Fintype.prod_prod_type']
        apply Fintype.prod_equiv e.symm
        intro k
        simp [E, Equiv.arrowCongr, Equiv.curry]
      _ = ∏ a : Fin m, ∑ i : Fin N → Fin N,
          (∏ b : Fin N, g (j (e (a,b))) (i b)) * eps i :=
        (Fintype.prod_sum (fun (a : Fin m) (i : Fin N → Fin N) =>
          (∏ b : Fin N, g (j (e (a,b))) (i b)) * eps i)).symm
      _ = v j := by
        unfold v
        exact Finset.prod_congr rfl (fun a _ => eps_inv g hg (fun b => j (e (a,b))))

lemma scalar_act {N n : ℕ} (z : ℂ) (v : (Fin n → Fin N) → ℂ) (j : Fin n → Fin N) :
    act (Matrix.diagonal (fun _ : Fin N => z)) n v j = z ^ n * v j := by
  classical
  unfold act
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have h : ∃ k, j k ≠ i k := by
      by_contra hn
      push_neg at hn
      exact hij (funext hn).symm
    obtain ⟨k, hk⟩ := h
    have hprod : (∏ k : Fin n, Matrix.diagonal (fun _ : Fin N => z) (j k) (i k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)
    rw [hprod, zero_mul]
  · simp

end OMA.P_mo_377511

open OMA.P_mo_377511

theorem OMA.solution : type_of% @OMA.S_mo_377511.main := by
  classical
  intro N hN n hn
  constructor
  · rintro ⟨v, hv, hinv⟩
    obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z N :=
      ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
    let g : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun _ => z)
    have hzn : ‖z‖ = 1 := hz.norm'_eq_one hN.ne'
    have hzc : z * star z = 1 := by
      simpa [hzn] using Complex.mul_conj' z
    have hg : g ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · unfold g
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal]
        change Matrix.diagonal (fun _ : Fin N => z * star z) = 1
        rw [hzc, Matrix.diagonal_one]
      · simpa [g, Matrix.det_diagonal] using hz.pow_eq_one
    have hj : ∃ j, v j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨j, hj⟩ := hj
    have he := congrFun (hinv g hg) j
    change act (Matrix.diagonal (fun _ : Fin N => z)) n v j = v j at he
    rw [scalar_act] at he
    exact (hz.pow_eq_one_iff_dvd n).mp (mul_right_cancel₀ hj (he.trans (one_mul _).symm))
  · rintro ⟨m, rfl⟩
    obtain ⟨v, hv, h⟩ := blocks ((finProdFinEquiv : Fin m × Fin N ≃ Fin (m*N)).trans
      (finCongr (Nat.mul_comm m N)))
    exact ⟨v, hv, fun g hg => h g (Matrix.mem_specialUnitaryGroup_iff.mp hg).2⟩
