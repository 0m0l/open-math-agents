import OMAReductions.R_mo_120452_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_120452

namespace RankOneLusztig

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

private noncomputable def eMat (t : ℂ) : M :=
  !![0, 1, 0; 0, 0, t + t⁻¹; 0, 0, 0]

private noncomputable def fMat (t : ℂ) : M :=
  !![0, 0, 0; t + t⁻¹, 0, 0; 0, 1, 0]

private noncomputable def weights (t : ℂ) : Fin 3 → ℂ := ![t ^ 2, 1, t⁻¹ ^ 2]

private noncomputable def onGen {I : Type} (t : ℂ) : Gen I → M
  | .E _ => eMat t
  | .F _ => fMat t
  | .K _ => Matrix.diagonal (weights t)
  | .Kinv _ => Matrix.diagonal (weights t⁻¹)

private theorem respects {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (t : ℂ)
    (ht : t = q ^ d i) (ht0 : t ≠ 0) (hden : t - t⁻¹ ≠ 0)
    (hA : ∀ j, A j j = 2) :
    ∀ ⦃x y⦄, Rel A d q x y →
      FreeAlgebra.lift ℂ (onGen t) x = FreeAlgebra.lift ℂ (onGen t) y := by
  have hq' (j : I) : q ^ d j = t := by rw [Subsingleton.elim j i, ht]
  have hcoeff (j k : I) : q ^ ((d j : ℤ) * A j k) = t ^ 2 := by
    rw [Subsingleton.elim k j, hA]
    have hn : (d j : ℤ) * 2 = ((d j * 2 : ℕ) : ℤ) := by simp
    rw [hn, zpow_natCast, pow_mul, hq']
  intro x y h
  cases h with
  | K_Kinv j =>
      simp only [map_mul, map_one, X, FreeAlgebra.lift_ι_apply, onGen,
        Matrix.diagonal_mul_diagonal']
      apply Matrix.ext
      intro a b
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp [weights] <;> field_simp [ht0]
  | Kinv_K j =>
      simp only [map_mul, map_one, X, FreeAlgebra.lift_ι_apply, onGen,
        Matrix.diagonal_mul_diagonal']
      apply Matrix.ext
      intro a b
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp [weights] <;> field_simp [ht0]
  | K_K j k => simp [X, onGen]
  | K_E j k =>
      simp only [map_mul, map_smul, X, FreeAlgebra.lift_ι_apply, onGen, hcoeff]
      apply Matrix.ext
      intro a b
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> simp [weights, eMat] <;> field_simp [ht0]
  | K_F j k =>
      simp only [map_mul, map_smul, X, FreeAlgebra.lift_ι_apply, onGen, zpow_neg, hcoeff]
      apply Matrix.ext
      intro a b
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> simp [weights, fMat] <;> field_simp [ht0]
  | E_F j k =>
      have hc : (t - t⁻¹)⁻¹ * (t ^ 2 - t⁻¹ ^ 2) = t + t⁻¹ := by
        rw [show t ^ 2 - t⁻¹ ^ 2 = (t - t⁻¹) * (t + t⁻¹) by ring,
          ← mul_assoc, inv_mul_cancel₀ hden, one_mul]
      have hc' : (t - t⁻¹)⁻¹ * (t⁻¹ ^ 2 - t ^ 2) = -(t + t⁻¹) := by
        rw [← neg_sub (t ^ 2) (t⁻¹ ^ 2), mul_neg, hc]
      simp only [inv_pow] at hc hc'
      simp only [if_pos (Subsingleton.elim j k), hq', map_sub, map_mul, map_smul,
        X, FreeAlgebra.lift_ι_apply, onGen]
      apply Matrix.ext
      intro a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.diagonal_apply]
      fin_cases a <;> fin_cases b <;> simp [eMat, fMat, weights, hc, hc']
  | serre_E j k hne => exact (hne (Subsingleton.elim j k)).elim
  | serre_F j k hne => exact (hne (Subsingleton.elim j k)).elim

private noncomputable def rep {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (t : ℂ)
    (ht : t = q ^ d i) (ht0 : t ≠ 0) (hden : t - t⁻¹ ≠ 0)
    (hA : ∀ j, A j j = 2) : Uq A d q →ₐ[ℂ] M :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (onGen t), respects A d q i t ht ht0 hden hA⟩

private theorem rep_gen {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (t : ℂ)
    (ht : t = q ^ d i) (ht0 : t ≠ 0) (hden : t - t⁻¹ ≠ 0)
    (hA : ∀ j, A j j = 2) (g : Gen I) :
    rep A d q i t ht ht0 hden hA (gen A d q g) = onGen t g := by
  rw [rep, gen, RingQuot.liftAlgHom_mkAlgHom_apply, X, FreeAlgebra.lift_ι_apply]

private theorem powers_surj {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (i : I) :
    Function.Surjective (fun n : ℤ => (PresentedGroup.of i : BraidGroup A) ^ n) := by
  have hr : Set.range (PresentedGroup.of : I → BraidGroup A) =
      {PresentedGroup.of i} := by
    ext g
    constructor
    · rintro ⟨j, rfl⟩
      rw [Subsingleton.elim j i]
      exact Set.mem_singleton _
    · intro h
      exact ⟨i, h.symm⟩
  have hs := PresentedGroup.closure_range_of (braidRels A)
  rw [hr, ← Subgroup.zpowers_eq_closure] at hs
  intro g
  have hg : g ∈ Subgroup.zpowers (PresentedGroup.of i : BraidGroup A) := by
    rw [hs]
    exact Subgroup.mem_top g
  exact hg

end RankOneLusztig

open RankOneLusztig in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_120452_R1.H1 := by
  intro I _ _ A d q hA hsub hq horder ρ hρ
  let _ : Subsingleton I := hsub
  obtain ⟨i⟩ := hA.2.2.2.2.2.1
  let t : ℂ := q ^ d i
  have ht0 : t ≠ 0 := pow_ne_zero _ hq
  have htOrder (n : ℕ) (hn : 0 < n) : t ^ n ≠ 1 := by
    dsimp [t]
    rw [← pow_mul]
    exact horder _ (Nat.mul_pos (hA.2.2.1 i) hn)
  have hden : t - t⁻¹ ≠ 0 := by
    intro h
    apply htOrder 2 (by decide)
    rw [pow_two]
    calc
      t * t = t⁻¹ * t := congrArg (· * t) (sub_eq_zero.mp h)
      _ = 1 := inv_mul_cancel₀ ht0
  let P := rep A d q i t rfl ht0 hden hA.1
  let g : BraidGroup A := PresentedGroup.of i
  let T := ρ g
  let E := gen A d q (.E i)
  let F := gen A d q (.F i)
  let K := gen A d q (.K i)
  let L := gen A d q (.Kinv i)
  obtain ⟨he, hf, hk, hl, _⟩ := hρ i
  change T E = -(F * K) at he
  change T F = -(L * E) at hf
  change T K = L at hk
  change T L = K at hl
  have hTE : (T ^ 2) E = L * E * L := by
    rw [pow_two, AlgEquiv.mul_apply, he, map_neg, map_mul, hf, hk]
    calc
      -(-(L * E) * L) = -(-(L * E)) * L := (neg_mul (-(L * E)) L).symm
      _ = _ := by rw [neg_neg]
  have hTL : (T ^ 2) L = L := by
    rw [pow_two, AlgEquiv.mul_apply, hl, hk]
  -- The square fixes K⁻¹ and repeatedly sandwiches E by it.
  have hiter (n : ℕ) : ((T ^ 2) ^ n) E = L ^ n * E * L ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_mul, map_pow, hTL, hTE]
        simp only [pow_succ' L n, ← mul_assoc]
        rw [← pow_succ L n, pow_succ' L n]
  have hinf : ¬ IsOfFinOrder T := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    have hpow2 : (T ^ 2) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]
    have h := hiter n
    rw [hpow2, AlgEquiv.one_apply] at h
    -- The (0,1) entry in the three-dimensional representation detects the power.
    have hentry := congrArg (fun x => P x 0 1) h
    change P E 0 1 = P (L ^ n * E * L ^ n) 0 1 at hentry
    change P (gen A d q (.E i)) 0 1 =
      P (gen A d q (.Kinv i) ^ n * gen A d q (.E i) * gen A d q (.Kinv i) ^ n) 0 1
      at hentry
    simp only [map_mul, map_pow, P, rep_gen, onGen, Matrix.diagonal_pow,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply] at hentry
    have hc : (t⁻¹ ^ 2) ^ n = 1 := by
      simpa [weights, eMat] using hentry.symm
    apply htOrder (2 * n) (Nat.mul_pos (by decide) hn)
    rw [pow_mul]
    simpa only [inv_pow, inv_eq_one] using hc
  intro a b hab
  obtain ⟨m, rfl⟩ := powers_surj A i a
  obtain ⟨n, rfl⟩ := powers_surj A i b
  rw [map_zpow, map_zpow] at hab
  have hmn : m = n := (injective_zpow_iff_not_isOfFinOrder.mpr hinf) hab
  rw [hmn]
