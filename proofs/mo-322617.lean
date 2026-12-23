import OMAStatements.S_mo_322617
import Mathlib

-- Problem: mo-322617
-- Upstream: https://mathoverflow.net/questions/322617
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix OMA.S_mo_322617
namespace OMA.Aux_mo_322617

variable {R : Type} [CommRing R] {n : ℕ}

lemma sim (i : Fin n) (B : Matrix (Fin n) (Fin n) R)
    (G : Subgroup (GL (Fin n ⊕ Fin n) R))
    (hG : ∀ g, g ∈ G ↔ ∃ u : Rˣ, g.1 * fromBlocks 0 B (1 : Matrix (Fin n) (Fin n) R) 0 *
      g.1ᵀ = (u : R) • fromBlocks 0 B 1 0) :
    let F := fromBlocks 0 B (1 : Matrix (Fin n) (Fin n) R) 0
    ∃ μ : G →* Rˣ, (∀ g : G, g.1.1 * F * g.1.1ᵀ = (μ g : R) • F) ∧
      (∀ g : G, g ∈ μ.ker ↔ g.1.1 * F * g.1.1ᵀ = F) ∧
      Nonempty ((G ⧸ μ.ker) ≃* Rˣ) := by
  intro F
  have uniq {a b : Rˣ} (h : (a : R) • F = (b : R) • F) : a = b := by
    apply Units.ext
    simpa [F] using congrArg (fun M => M (Sum.inr i) (Sum.inl i)) h
  choose f hf using fun g : G => (hG g.1).mp g.2
  change ∀ g : G, g.1.1 * F * g.1.1ᵀ = (f g : R) • F at hf
  let μ : G →* Rˣ := {
    toFun := f
    map_one' := uniq (by rw [← hf]; simp)
    map_mul' := by
      intro a b
      apply uniq
      rw [← hf]
      change (a.1.1 * b.1.1) * F * (a.1.1 * b.1.1)ᵀ = _
      calc
        _ = a.1.1 * (b.1.1 * F * b.1.1ᵀ) * a.1.1ᵀ := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hf, Matrix.mul_smul, Matrix.smul_mul, hf, smul_smul, Units.val_mul, mul_comm] }
  refine ⟨μ, hf, fun g => ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective μ ?_⟩⟩
  · rw [hf]
    change f g = 1 ↔ _
    exact ⟨fun h => by simp [h], fun h => uniq (by simpa using h)⟩
  · intro u
    let D (x : Rˣ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
      fromBlocks ((x : R) • (1 : Matrix (Fin n) (Fin n) R)) 0 0 1
    have inv (x : Rˣ) : D x * D x⁻¹ = 1 := by
      simp [D, fromBlocks_multiply, smul_smul, fromBlocks_one]
    let g : GL (Fin n ⊕ Fin n) R := ⟨D u, D u⁻¹, inv u, by simpa using inv u⁻¹⟩
    have h : g.1 * F * g.1ᵀ = (u : R) • F := by
      change D u * F * (D u)ᵀ = _
      simp [D, F, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_smul]
    let a : G := ⟨g, (hG g).mpr ⟨u, h⟩⟩
    exact ⟨a, uniq ((hf a).symm.trans h)⟩

lemma invariant {ι : Type} [Fintype ι] [DecidableEq ι] (A P : GL ι R)
    (F : Matrix ι ι R)
    (h : (A⁻¹ * P * A).1 * F * (A⁻¹ * P * A).1ᵀ = F) :
    P.1 * (A.1 * F * A.1ᵀ) * P.1ᵀ = A.1 * F * A.1ᵀ := by
  have e := congrArg (fun M => A.1 * M * A.1ᵀ) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ A.1ᵀ, ← transpose_mul] at e
  have t : A.1 * (A⁻¹ * P * A).1 = P.1 * A.1 := by
    change (A * (A⁻¹ * P * A)).1 = _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  rw [t, transpose_mul] at e
  simpa only [Matrix.mul_assoc] using e

lemma spBad [Nontrivial R] (i j : Fin n) (hij : i ≠ j) :
    ¬ (spSubgroup n R).Normal := by
  intro hn
  let B := single i j (1 : R)
  let A : GL (Fin n ⊕ Fin n) R :=
    ⟨fromBlocks 1 B 0 1, fromBlocks 1 (-B) 0 1,
      by simp [fromBlocks_multiply, fromBlocks_one],
      by simp [fromBlocks_multiply, fromBlocks_one]⟩
  let P : GL (Fin n ⊕ Fin n) R :=
    ⟨J _ _, -J _ _, by simp [J_squared], by simp [J_squared]⟩
  have hp : P ∈ spSubgroup n R := by
    change J (Fin n) R * J _ _ * (J _ _)ᵀ = _
    simp [J_squared]
  have h := hn.conj_mem P hp A⁻¹
  rw [inv_inv] at h
  have e := invariant A P (J (Fin n) R) h
  simp [P, A, J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_inj] at e
  have t := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) e.1
  simp [B, hij, hij.symm] at t

lemma orthBad [Nontrivial R] (i j : Fin n) (hij : i ≠ j) :
    ¬ (orthSubgroup n R).Normal := by
  intro hn
  let A : GL (Fin n) R := ⟨transvection i j 1, transvection i j (-1),
    by rw [transvection_mul_transvection_same i j hij]; simp,
    by rw [transvection_mul_transvection_same i j hij]; simp⟩
  let s := Equiv.swap i j
  let P : GL (Fin n) R := ⟨s.permMatrix R, s⁻¹.permMatrix R,
    by rw [← permMatrix_mul]; simp, by rw [← permMatrix_mul]; simp⟩
  have hp : P ∈ orthSubgroup n R := by
    change s.permMatrix R * (s.permMatrix R)ᵀ = 1
    rw [transpose_permMatrix, ← permMatrix_mul]
    simp
  have h := hn.conj_mem P hp A⁻¹
  rw [inv_inv] at h
  have e := invariant A P 1 (by rw [Matrix.mul_one]; exact h)
  change s.permMatrix R * _ * (s.permMatrix R)ᵀ = _ at e
  rw [Matrix.mul_one, transpose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv] at e
  have t := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i i) e
  simp only [submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm, s,
    Equiv.swap_apply_left, A] at t
  rw [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ hij.symm] at t
  simp [transvection, one_apply, hij, hij.symm] at t

lemma small (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    M * J _ _ * Mᵀ = M.det • J _ _ := by
  rw [← det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)).symm]
  have e0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have e1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
  rw [det_fin_two]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fintype.sum_sum_type, e0, e1] <;> ring

lemma orthDet (i : Fin n) (u : mu2Subgroup R) :
    ∃ g : orthSubgroup n R, GeneralLinearGroup.det g.1 = u.1 := by
  let D := diagonal (fun j => if j = i then u.1.1 else (1 : R))
  have hu : u.1.1 ^ 2 = 1 := congrArg Units.val (show u.1 ^ 2 = 1 from u.2)
  have h : D * D = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    funext j
    split_ifs <;> simp [← sq, hu]
  refine ⟨⟨⟨D,D,h,h⟩, ?_⟩, ?_⟩
  · change D * Dᵀ = 1
    rwa [show Dᵀ = D from diagonal_transpose _]
  · apply Units.ext
    change D.det = _
    simp [D]

lemma scalarOrth (i : Fin n) (g : GL (Fin n) R) (c : Rˣ)
    (h : g.1 = (c : R) • 1) : g ∈ orthSubgroup n R ↔ c ∈ mu2Subgroup R := by
  change g.1 * g.1ᵀ = 1 ↔ c ^ 2 = 1
  rw [h, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, ← sq, Units.ext_iff]
  change _ ↔ (c : R) ^ 2 = 1
  exact ⟨fun e => by simpa using congrArg (fun M => M i i) e, fun e => by rw [e, one_smul]⟩

end OMA.Aux_mo_322617

open OMA.Aux_mo_322617

theorem OMA.solution : type_of% @OMA.S_mo_322617.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro R _ n hn
    let : NeZero n := ⟨hn.ne'⟩
    refine ⟨inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _
      GeneralLinearGroup.det_surjective⟩, ?_⟩
    intro g
    have H (c : Rˣ) (h : g.1 = (c : R) • 1) : g ∈ slSubgroup n R ↔ c ^ n = 1 := by
      change GeneralLinearGroup.det g = 1 ↔ _
      rw [Units.ext_iff, Units.ext_iff (u := c ^ n)]
      change g.1.det = _ ↔ _
      simp [h]
    constructor
    · rintro ⟨hg,c,h⟩
      exact ⟨c, (H c h).mp hg, h⟩
    · rintro ⟨c,hc,h⟩
      exact ⟨(H c h).mpr hc,c,h⟩
  · intro R _
    ext g
    change g.1 * J _ _ * g.1ᵀ = J _ _ ↔ GeneralLinearGroup.det g = 1
    rw [small, Units.ext_iff]
    change _ ↔ g.1.det = 1
    constructor
    · intro h
      simpa [J] using congrArg (fun M => M (Sum.inr 0) (Sum.inl 0)) h
    · intro h
      rw [h, one_smul]
  · intro R _ _ n hn
    exact spBad ⟨0, by omega⟩ ⟨1, hn⟩ (by simp)
  · intro R _ n hn
    exact sim ⟨0, hn⟩ (-1) (gspSubgroup n R) (fun _ => Iff.rfl)
  · intro R _ _ n hn
    exact orthBad ⟨0, by omega⟩ ⟨1, hn⟩ (by simp)
  · intro R _ n hn
    constructor
    · let d : orthSubgroup n R →* mu2Subgroup R :=
        (GeneralLinearGroup.det.comp (orthSubgroup n R).subtype).codRestrict _ (by
          intro g
          change GeneralLinearGroup.det g.1 ^ 2 = 1
          apply Units.ext
          change g.1.1.det ^ 2 = 1
          have h : g.1.1 * g.1.1ᵀ = 1 := g.2
          simpa [sq] using congrArg Matrix.det h)
      refine ⟨d, fun _ => rfl, fun g => ?_,
        ⟨QuotientGroup.quotientKerEquivOfSurjective d ?_⟩⟩
      · exact Subtype.ext_iff
      · intro u
        obtain ⟨g,h⟩ := orthDet ⟨0, hn⟩ u
        exact ⟨g, Subtype.ext h⟩
    · intro g
      constructor
      · rintro ⟨hg,c,h⟩
        exact ⟨c, (scalarOrth ⟨0, hn⟩ g c h).mp hg,h⟩
      · rintro ⟨c,hc,h⟩
        exact ⟨(scalarOrth ⟨0, hn⟩ g c h).mpr hc,c,h⟩
  · intro R _ m hm
    exact sim ⟨0, hm⟩ 1 (splitOrthSimSubgroup m R) (fun _ => Iff.rfl)
