import OMAStatements.S_mo_53898

open OMA.S_mo_53898
open Module MeasureTheory

namespace OMA.P_mo_53898

lemma choose_bound (n : ℕ) (hn : 9 ≤ n) :
    n * n < n.choose 3 := by
  suffices h : n * n < n.choose 3 ∧ 2*n+1 ≤ n.choose 2 by exact h.1
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.choose_succ_succ' k 2, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    constructor <;> nlinarith [ih.1, ih.2]

abbrev V (n : ℕ) := Fin n → ℝ
abbrev A (n : ℕ) := AlternatingMap ℝ (V n) ℝ (Fin 3)
abbrev I (n : ℕ) := Set.powersetCard (Fin n) 3

noncomputable def coeff (s : I n) : Fin 3 → Fin n :=
  fun i => Set.powersetCard.ofFinEmbEquiv.symm s i

noncomputable def orbit (φ : A n) (x : Fin n → V n) : I n → ℝ :=
  fun s => φ (fun i => x (coeff s i))

lemma orbit_smooth (φ : A n) : ContDiff ℝ 1 (orbit φ) := by
  classical
  apply contDiff_pi.mpr
  intro s
  change ContDiff ℝ 1 (fun x : Fin n → V n => φ (fun i => x (coeff s i)))
  have hexp (x : Fin n → V n) :
      φ (fun i => x (coeff s i)) =
      ∑ r : Fin 3 → Fin n, (∏ i, x (coeff s i) (r i)) *
        φ (fun i => Pi.basisFun ℝ (Fin n) (r i)) := by
    have h (i : Fin 3) : (∑ j : Fin n, x (coeff s i) j •
        Pi.basisFun ℝ (Fin n) j) = x (coeff s i) := by
      simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin n)).sum_repr (x (coeff s i))
    change φ.toMultilinearMap _ = _
    calc
      _ = φ.toMultilinearMap (fun i => ∑ j : Fin n, x (coeff s i) j •
          Pi.basisFun ℝ (Fin n) j) := by simp only [h]
      _ = _ := by
        rw [MultilinearMap.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  simp_rw [hexp]
  apply ContDiff.sum
  intro r hr
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro i hi
  exact contDiff_apply_apply ℝ ℝ (coeff s i) (r i)

lemma orbit_dim (φ : A n) :
    dimH (Set.range (orbit φ)) ≤ (n*n : ℕ) := by
  have h := (orbit_smooth φ).dimH_range_le
  simpa [Module.finrank_pi_fintype, Module.finrank_pi] using h

end OMA.P_mo_53898

open OMA.P_mo_53898

theorem OMA.solution : type_of% @OMA.S_mo_53898.main := by
  classical
  intro n hn F
  let U : Set (I n → ℝ) := ⋃ φ : F, Set.range (orbit φ.val)
  have hd : dimH U ≤ (n*n : ℕ) := by
    dsimp [U]
    rw [dimH_iUnion]
    exact iSup_le fun φ => orbit_dim φ.val
  have hc : Module.finrank ℝ (I n → ℝ) = n.choose 3 := by
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Set.powersetCard.card]
    simp
  have hlt : dimH U < (Module.finrank ℝ (I n → ℝ) : ℕ) := by
    rw [hc]
    exact hd.trans_lt (by exact_mod_cast choose_bound n hn)
  obtain ⟨y, hy⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
  let b := Pi.basisFun ℝ (Fin n)
  let B := b.exteriorPower 3
  let L := B.constr ℝ y
  let ψ : A n := exteriorPower.alternatingMapLinearEquiv.symm L
  have heval (s : I n) : ψ (fun i => b (coeff s i)) = y s := by
    change L (exteriorPower.ιMulti ℝ 3 (fun i => b (coeff s i))) = y s
    change L (exteriorPower.ιMulti_family ℝ 3 b s) = y s
    rw [← exteriorPower.basis_apply]
    exact B.constr_basis ℝ y s
  refine ⟨ψ, ?_⟩
  intro φ hφ g hg
  apply hy
  apply Set.mem_iUnion.mpr
  refine ⟨⟨φ,hφ⟩, ?_⟩
  refine ⟨fun j => g (b j), ?_⟩
  funext s
  rw [← heval s, hg]
  rfl
