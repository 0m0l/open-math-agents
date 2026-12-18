import OMAReductions.R_mo_295691_R1
import Mathlib

-- Credit: @vavo
open Matrix Polynomial Module OMA.S_mo_295691

private theorem changeBasis {k U ι : Type} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [Fintype ι] [DecidableEq ι]
    (b : Basis ι k U) (A : U →ₗ[k] U) :
    localLFactor U 1 A = (1 - (X : Polynomial k) • (LinearMap.toMatrix b b A).map C).det := by
  let c := finBasis k U
  unfold localLFactor
  rw [pow_one]
  change (1 - (X : Polynomial k) • (LinearMap.toMatrix c c A).map C).det = _
  have e := Matrix.det_one_sub_mul_comm
    ((X : Polynomial k) • (LinearMap.toMatrix b c A).map C)
    ((LinearMap.toMatrix c b LinearMap.id).map C)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.comp_id,
    LinearMap.id_comp] at e
  exact e

private theorem splitDet {R O : Type} [CommRing R] [Fintype O] [DecidableEq O]
    {J : O → Type} [∀ o, Fintype (J o)] [∀ o, DecidableEq (J o)]
    (M : Matrix (Sigma J) (Sigma J) R)
    (h : ∀ o p, o ≠ p → ∀ i j, M ⟨o,i⟩ ⟨p,j⟩ = 0) :
    M.det = ∏ o, (M.submatrix (Sigma.mk o) (Sigma.mk o)).det := by
  let _ := LinearOrder.lift' (Fintype.equivFin O) (Fintype.equivFin O).injective
  have ht : M.BlockTriangular Sigma.fst := by
    rintro ⟨o,i⟩ ⟨p,j⟩ lt
    exact h o p (ne_of_gt lt) i j
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro o _
  let e : J o ≃ {x : Sigma J // x.fst = o} :=
    Equiv.ofBijective (fun i => ⟨⟨o,i⟩,rfl⟩) (by
      constructor
      · intro i j eq
        simpa using eq
      · rintro ⟨⟨p,j⟩,hp⟩
        change p = o at hp
        subst p
        exact ⟨j,rfl⟩)
  exact (Matrix.det_submatrix_equiv_self e (M.toSquareBlock Sigma.fst o)).symm

private abbrev Idx (d : ℕ) (ι : Type) := Σ _ : Fin (d+1), ι

private theorem cycleDet {R ι : Type} [CommRing R] [DecidableEq ι] [Fintype ι]
    (d : ℕ) (t : R) (B : Matrix ι ι R) (M : Matrix (Idx d ι) (Idx d ι) R)
    (first : ∀ i j, M ⟨0,i⟩ j = if j.1 = Fin.last d then B i j.2 else 0)
    (next : ∀ (a : Fin d) i j, M ⟨a.succ,i⟩ j = if j = ⟨a.castSucc,i⟩ then 1 else 0) :
    (1 - t • M).det = (1 - t^(d+1) • B).det := by
  let S : Matrix (Idx d ι) (Idx d ι) R := Matrix.of fun i j =>
    Fin.cases 0 (fun a => if j = ⟨a.castSucc,i.2⟩ then 1 else 0) i.1
  let L := 1 - t • S
  have ld : L.det = 1 := by
    have upper : L.transpose.BlockTriangular Sigma.fst := by
      rintro ⟨a,i⟩ ⟨b,j⟩ lt
      change b < a at lt
      have ne : (⟨b,j⟩ : Idx d ι) ≠ ⟨a,i⟩ := fun h => lt.ne (congrArg Sigma.fst h)
      simp only [L, transpose_apply, Matrix.sub_apply, Matrix.one_apply, if_neg ne, Matrix.smul_apply,
        S, of_apply]
      cases b using Fin.cases with
      | zero => simp
      | succ b =>
        have neq : (⟨a,i⟩ : Idx d ι) ≠ ⟨b.castSucc,j⟩ := fun h =>
          (ne_of_gt (lt_trans Fin.castSucc_lt_succ lt)) (congrArg Sigma.fst h)
        simp only [Fin.cases_succ, if_neg neq, smul_zero, sub_zero]
    rw [← det_transpose, upper.det_fintype]
    apply Finset.prod_eq_one
    intro a _
    have eq : L.transpose.toSquareBlock Sigma.fst a = 1 := by
      ext ⟨⟨b,i⟩,hb⟩ ⟨⟨c,j⟩,hc⟩
      change b = a at hb
      change c = a at hc
      subst b c
      change L ⟨a,j⟩ ⟨a,i⟩ = _
      cases a using Fin.cases <;> simp [L,S,Matrix.one_apply,eq_comm, Fin.castSucc_lt_succ.ne]
    rw [eq,det_one]
  -- L removes the ordinary shifts. Its inverse on the initial coordinate
  -- is the column of powers 1, t, ..., t^d.
  let P : Matrix (Idx d ι) ι R := Matrix.of fun i j =>
    if i.2 = j then t ^ i.1.val else 0
  let Q : Matrix ι (Idx d ι) R := Matrix.of fun i j =>
    if j.1 = Fin.last d then t * B i j.2 else 0
  have lp (a : Fin (d+1)) (i j : ι) :
      (L * P) ⟨a,i⟩ j = if a = 0 ∧ i = j then 1 else 0 := by
    rw [show L = 1 - t • S from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
    cases a using Fin.cases with
    | zero => simp [P,S]
    | succ a =>
      simp only [S, of_apply, Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      simp [P, pow_succ', mul_ite]
  have fact : 1 - t • M = L * (1 - P * Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    ext ⟨a,i⟩ j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp_rw [lp]
    cases a using Fin.cases with
    | zero =>
      rw [Matrix.smul_apply,first]
      simp [L, S, Q, ite_mul, mul_ite]
    | succ a =>
      rw [Matrix.smul_apply,next]
      simp [L,S]
  have qp : Q * P = t ^ (d+1) • B := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp [Q,P, ite_mul, mul_ite, pow_succ']
    ring
  rw [fact, det_mul, ld, one_mul, Matrix.det_one_sub_mul_comm, qp]

theorem OMA.solution : OMA.R_mo_295691_R1.H3 := by
  classical
  intro k U O _ _ _ _ _ W _ _ _ d B A e h0 hs
  let J (o : O) := Fin (finrank k (W o))
  let K (o : O) := Idx (d o) (J o)
  let b (o : O) : Basis (J o) k (W o) := finBasis k (W o)
  let c (o : O) : Basis (K o) k (Fin (d o + 1) → W o) :=
    Pi.basis (fun _ : Fin (d o+1) => b o)
  let u := (Pi.basis c).map e.symm
  let M := (LinearMap.toMatrix u u A).map C
  have entry (o : O) (a : Fin (d o+1)) (i : J o) (j : Sigma K) :
      M ⟨o,⟨a,i⟩⟩ j = C (((b o).repr (e (A (u j)) o a)) i) := by
    simp only [M, Matrix.map_apply, LinearMap.toMatrix_apply, u, Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basis_repr, c]
    rfl
  have vec (o : O) (a : Fin (d o+1)) (i : J o) :
      e (u ⟨o,⟨a,i⟩⟩) = Pi.single o (Pi.single a (b o i)) := by
    simp [u,c]
    exact Pi.basis_apply (fun _ : Fin (d o + 1) => b o) ⟨a,i⟩
  have off (o p : O) (h : o ≠ p) (i : K o) (j : K p) :
      (1 - (X : Polynomial k) • M) ⟨o,i⟩ ⟨p,j⟩ = 0 := by
    obtain ⟨a,i⟩ := i
    obtain ⟨z,j⟩ := j
    rw [Matrix.sub_apply, Matrix.one_apply_ne (fun he => h (congrArg Sigma.fst he)),
      Matrix.smul_apply,entry]
    cases a using Fin.cases with
    | zero => rw [h0,vec,Pi.single_eq_of_ne h]; simp
    | succ a => rw [hs,vec,Pi.single_eq_of_ne h]; simp
  rw [changeBasis u A, splitDet _ off]
  apply Finset.prod_congr rfl
  intro o _
  let N := M.submatrix (Sigma.mk o) (Sigma.mk o)
  have restrict :
      (1 - (X : Polynomial k) • M).submatrix (Sigma.mk o) (Sigma.mk o) =
        1 - (X : Polynomial k) • N := by
    ext i j
    simp [N,Matrix.one_apply]
  rw [restrict]
  apply cycleDet (d o) X ((LinearMap.toMatrix (b o) (b o) (B o)).map C) N
  · rintro i ⟨a,j⟩
    unfold N
    rw [Matrix.submatrix_apply, entry, h0, vec, Pi.single_eq_same]
    by_cases ha : a = Fin.last (d o)
    · subst a
      simp [LinearMap.toMatrix_apply]
    · simp [ha]
  · rintro a i ⟨z,j⟩
    unfold N
    rw [Matrix.submatrix_apply,entry,hs,vec,Pi.single_eq_same]
    by_cases hz : z = a.castSucc
    · subst z
      simp [Finsupp.single_apply]
    · simp [hz]
