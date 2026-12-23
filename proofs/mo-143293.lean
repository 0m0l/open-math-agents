import OMAStatements.S_mo_143293

namespace OMA.BV143293

open OMA.S_mo_143293
open scoped BigOperators

noncomputable section

variable {k g : Type} [Field k] [AddCommGroup g] [Module k g]

private def identity : Cochain k g 1 :=
  AlternatingMap.ofSubsingleton k g g 0 LinearMap.id

private lemma identity_apply (f : Fin 1 → g) : (identity : Cochain k g 1) f = f 0 := rfl

private lemma nr_identity_zero (a : Cochain k g 0) (v : Fin 0 → g) :
    NR k g 1 0 0 identity a v = a v := by
  simp [NR, S_mo_143293.insert, identity_apply]
  congr 1
  funext j
  exact Fin.elim0 j

private lemma nr_identity_one (a : Cochain k g 1) (v : Fin 1 → g) :
    NR k g 1 1 1 identity a v = 0 := by
  have j0 (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  have hv : (fun _ : Fin 1 => value g v 0) = v := by
    funext j
    rw [j0 j]
    simp [value]
  have sign : (-1 : k) ^ ((1 + 1) * (1 + 1)) = 1 := by norm_num
  have h₁ : S_mo_143293.insert k g 1 1 1 identity a v = a v := by
    simp [S_mo_143293.insert, identity_apply, j0, hv]
  have h₂ : S_mo_143293.insert k g 1 1 1 a identity v = a v := by
    simp [S_mo_143293.insert, identity_apply, j0, hv]
  rw [NR, h₁, h₂, sign, one_smul, sub_self]

private lemma slot_inj (p : ℕ) {a b : Cochain k g p}
    (h : slot k g p a = slot k g p b) : a = b := by
  simpa [slot] using congrArg (DirectSum.component k ℕ (Cochain k g) p) h

private lemma no_bv [Nontrivial g] : ¬ HasBV k g := by
  intro hd
  obtain ⟨m, Δ, hgr, _, _, hdel0, hdelS, _, _, hbr, hLeib⟩ := hd.exists_data
  let id1 := slot k g 1 identity
  have h10 (x : Cochain k g 0) :
      derived k g m Δ 1 id1 (slot k g 0 x) = slot k g 0 x := by
    obtain ⟨c, hc, hv⟩ := hbr 1 0 0 (by decide) identity x
    have he : c = x := by
      ext v
      exact (hv v).trans (nr_identity_zero x v)
    simpa [id1, he] using hc
  have h11 (x : Cochain k g 1) :
      derived k g m Δ 1 id1 (slot k g 1 x) = 0 := by
    obtain ⟨c, hc, hv⟩ := hbr 1 1 1 (by decide) identity x
    have he : c = 0 := by
      ext v
      simpa using (hv v).trans (nr_identity_one x v)
    simpa [id1, he] using hc
  have h00 (x y : Cochain k g 0) : m (slot k g 0 x) (slot k g 0 y) = 0 := by
    obtain ⟨z, hz⟩ := hgr 0 0 x y
    have hl : derived k g m Δ 1 id1 (m (slot k g 0 x) (slot k g 0 y)) =
        m (slot k g 0 x) (slot k g 0 y) := by
      rw [hz, h10]
    have he := hLeib 1 0 0 identity x y
    change derived k g m Δ 1 id1 (m (slot k g 0 x) (slot k g 0 y)) = _ at he
    simp only [show slot k g 1 identity = id1 from rfl, hl, h10, mul_zero, pow_zero, one_smul] at he
    exact add_left_cancel (show _ + _ = m (slot k g 0 x) (slot k g 0 y) + 0 by
      rw [add_zero, ← he])
  have h10prod (x : Cochain k g 1) (y : Cochain k g 0) :
      m (slot k g 1 x) (slot k g 0 y) = 0 := by
    obtain ⟨z, hz⟩ := hgr 1 0 x y
    have hl : derived k g m Δ 1 id1 (m (slot k g 1 x) (slot k g 0 y)) = 0 := by
      rw [hz, h11]
    have he := hLeib 1 1 0 identity x y
    change derived k g m Δ 1 id1 (m (slot k g 1 x) (slot k g 0 y)) = _ at he
    have hpow : (-1 : k) ^ ((1+1)*1) = 1 := by norm_num
    simpa only [show slot k g 1 identity = id1 from rfl, hl, h11, h10, hpow,
      one_smul, map_zero, LinearMap.zero_apply, zero_add, eq_comm (a := (0 : A k g))] using he
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  let z : Cochain k g 0 := AlternatingMap.constOfIsEmpty k g (Fin 0) x
  obtain ⟨q, hq⟩ := hdelS 0 identity
  have he := h10 z
  have hq' : Δ id1 = slot k g 0 q := hq
  have hprod := h10prod identity z
  change m id1 (slot k g 0 z) = 0 at hprod
  simp only [derived, hprod, map_zero, hdel0, hq', h00, sub_zero, smul_zero] at he
  have he' : z = 0 := slot_inj 0 (by simpa using he.symm)
  have he'' := congrArg (fun z : Cochain k g 0 => z (0 : Fin 0 → g)) he'
  exact hx (by simpa [z] using he'')

private abbrev G := Matrix (Fin 2) (Fin 2) ℚ

private local instance matrixLie : LieRing G := LieRing.ofAssociativeRing

private lemma coord (a : G) (i j : Fin 2) :
    (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).repr a (i,j) = a i j := by
  classical
  have he := congrArg (fun m : G => m i j)
    ((Matrix.stdBasis ℚ (Fin 2) (Fin 2)).sum_repr a)
  simp only [Matrix.sum_apply, Matrix.smul_apply] at he
  rw [Finset.sum_eq_single (i,j)] at he
  · simpa [Matrix.stdBasis_eq_single] using he
  · rintro ⟨i',j'⟩ _ hneq
    rw [Matrix.stdBasis_eq_single, Matrix.single_apply]
    split
    · rename_i h
      exact (hneq (Prod.ext h.1 h.2)).elim
    · simp
  · simp

private lemma matrix_unimodular (a : G) :
    LinearMap.trace ℚ G (LieAlgebra.ad ℚ G a) = 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ (Fin 2) (Fin 2))]
  have diag (i j : Fin 2) :
      LinearMap.toMatrix (Matrix.stdBasis ℚ (Fin 2) (Fin 2))
        (Matrix.stdBasis ℚ (Fin 2) (Fin 2))
        (LieAlgebra.ad ℚ G a : G →ₗ[ℚ] G) (i,j) (i,j) = a i i - a j j := by
    rw [LinearMap.toMatrix_apply, coord, Matrix.stdBasis_eq_single]
    let e : G := Matrix.single i j 1
    change ((a * e - e * a) : G) i j = _
    dsimp only [e]
    simp only [Matrix.sub_apply, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
      mul_one, one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, diag, Fin.sum_univ_two]
  ring

end

end OMA.BV143293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143293.main) := by
  intro h
  letI : LieRing OMA.BV143293.G := OMA.BV143293.matrixLie
  exact OMA.BV143293.no_bv
    (h ℚ OMA.BV143293.G OMA.BV143293.matrix_unimodular)
