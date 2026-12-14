import OMAReductions.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1

/-!
The ternary basis reduction and residue counting arguments are adapted from
proofs/OeisA287616.conjecture.R1.H1.lean on open-math-agents main.
The Dirichlet progression and Jacobi root lemmas are adapted from
proofs/oeis-a260625.R1.H1.lean on open-math-agents main.
The reused material is licensed under Apache-2.0.
-/

namespace TernaryBasisReduction

open Matrix Finset

abbrev Gram := Matrix (Fin 3) (Fin 3) ℤ
abbrev IntegralBasis := Matrix.GeneralLinearGroup (Fin 3) ℤ

def changeBasis (A : Gram) (T : IntegralBasis) : Gram := (T : Gram)ᵀ * A * (T : Gram)

theorem change_one (A : Gram) : changeBasis A 1 = A := by simp [changeBasis]

theorem change_mul (A : Gram) (S T : IntegralBasis) :
    changeBasis (changeBasis A S) T = changeBasis A (S*T) := by
  simp only [changeBasis, Units.val_mul, transpose_mul, Matrix.mul_assoc]

theorem map_change {R : Type*} [CommRing R] (φ : ℤ →+* R) (A : Gram) (T : IntegralBasis) :
    let U := Matrix.GeneralLinearGroup.map φ T
    (changeBasis A T).map φ = (U : Matrix _ _ _)ᵀ * A.map φ * (U : Matrix _ _ _) := by
  change φ.mapMatrix ((T : Gram)ᵀ * A * (T : Gram)) = _
  rw [map_mul, map_mul]
  rfl

def nonnegativeForm (A : Gram) : Prop := ∀ v : Fin 3 → ℤ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

theorem eval_change (A : Gram) (T : IntegralBasis) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (changeBasis A T *ᵥ v) = ((T : Gram) *ᵥ v) ⬝ᵥ (A *ᵥ ((T : Gram) *ᵥ v)) := by
  rw [changeBasis, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]

theorem exists_trace_minimizer (A : Gram) (hA : nonnegativeForm A) :
    ∃ S : IntegralBasis, ∀ T : IntegralBasis, (changeBasis A S).trace ≤ (changeBasis A T).trace := by
  classical
  have hnonneg (T : IntegralBasis) : 0 ≤ (changeBasis A T).trace := by
    apply sum_nonneg
    intro i _
    have h := hA ((T : Gram) *ᵥ (Pi.single i 1))
    rw [← eval_change A T] at h
    simpa [Pi.single, Function.update, Matrix.mulVec, dotProduct] using h
  have hex : ∃ n : ℕ, ∃ T : IntegralBasis, ((changeBasis A T).trace).toNat = n := ⟨_,1,rfl⟩
  obtain ⟨S,hS⟩ := Nat.find_spec hex
  refine ⟨S, fun T => ?_⟩
  have hmin := Nat.find_min' hex (show ∃ S : IntegralBasis, ((changeBasis A S).trace).toNat =
    ((changeBasis A T).trace).toNat from ⟨T,rfl⟩)
  have hS0 := hnonneg S
  have hT0 := hnonneg T
  omega

private noncomputable def transvectionUnit {i j : Fin 3} (h : i ≠ j) (s : ℤ) : IntegralBasis :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.transvection i j s) (by rw [det_transvection_of_ne i j h]; exact isUnit_one)

private theorem trace_transvection {i j : Fin 3} (h : i ≠ j) (A : Gram) (s : ℤ) :
    (changeBasis A (transvectionUnit h s)).trace = A.trace + s*A i j + s*A j i + s*s*A i i := by
  have ht : (Matrix.transvection i j s)ᵀ = Matrix.transvection j i s := by
    ext a b
    simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  let B := changeBasis A (transvectionUnit h s)
  have hB : B = Matrix.transvection j i s * (A * Matrix.transvection i j s) := by
    change (Matrix.transvection i j s)ᵀ * A * Matrix.transvection i j s = _
    rw [ht, Matrix.mul_assoc]
  have hj : B j j = A j j + s*A i j + s*A j i + s*s*A i i := by
    rw [hB, Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_same,
      Matrix.mul_transvection_apply_same]
    ring
  have ho (k : Fin 3) (hk : k ≠ j) : B k k = A k k := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ hk, Matrix.mul_transvection_apply_of_ne _ _ _ _ hk]
  change B.trace = _
  have hs : B.trace - A.trace = B j j - A j j := by
    simp only [Matrix.trace, Matrix.diag_apply, ← sum_sub_distrib]
    exact sum_eq_single j (fun k _ hk => by simp [ho k hk]) (by simp)
  omega

theorem trace_minimal_off_diagonal {A : Gram} (hs : A.IsSymm)
    (hmin : ∀ T : IntegralBasis, A.trace ≤ (changeBasis A T).trace) {i j : Fin 3} (hij : i ≠ j) :
    2 * |A i j| ≤ A i i := by
  have hg := hmin (transvectionUnit hij 1)
  have hl := hmin (transvectionUnit hij (-1))
  rw [trace_transvection hij] at hg hl
  have e : A j i = A i j := congrFun (congrFun hs.eq i) j
  rw [e] at hg hl
  rw [show 2 * |A i j| = |2 * A i j| by rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))], abs_le]
  constructor <;> linarith

private theorem change_transvection {i j : Fin 3} (h : i ≠ j) (A : Gram) (s : ℤ) :
    changeBasis A (transvectionUnit h s) = Matrix.transvection j i s * (A * Matrix.transvection i j s) := by
  have ht : (Matrix.transvection i j s)ᵀ = Matrix.transvection j i s := by
    ext a b
    simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  change (Matrix.transvection i j s)ᵀ * A * Matrix.transvection i j s = _
  rw [ht, Matrix.mul_assoc]

theorem trace_minimal_triple {A : Gram} (hs : A.IsSymm)
    (hmin : ∀ T : IntegralBasis, A.trace ≤ (changeBasis A T).trace) :
    0 ≤ A 0 0 + A 1 1 + 2 * (A 0 1 + A 0 2 + A 1 2) := by
  let S := transvectionUnit (show (0 : Fin 3) ≠ 2 by decide) 1
  let T := transvectionUnit (show (1 : Fin 3) ≠ 2 by decide) 1
  let B := changeBasis A S
  have hB : B = Matrix.transvection 2 0 1 * (A * Matrix.transvection 0 2 1) :=
    change_transvection _ A 1
  have hS : B.trace = A.trace + A 0 2 + A 2 0 + A 0 0 := by
    simpa only [one_mul] using trace_transvection (show (0 : Fin 3) ≠ 2 by decide) A 1
  have hT : (changeBasis B T).trace = B.trace + B 1 2 + B 2 1 + B 1 1 := by
    simpa only [one_mul] using trace_transvection (show (1 : Fin 3) ≠ 2 by decide) B 1
  have h11 : B 1 1 = A 1 1 := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.mul_transvection_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2)]
  have h12 : B 1 2 = A 1 2 + A 1 0 := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.mul_transvection_apply_same, one_mul]
  have h21 : B 2 1 = A 2 1 + A 0 1 := by
    rw [hB, Matrix.transvection_mul_apply_same]
    simp only [Matrix.mul_transvection_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2), one_mul]
  have H := hmin (S*T)
  rw [← change_mul, show changeBasis A S = B from rfl, hT, hS, h11, h12, h21] at H
  have h10 : A 1 0 = A 0 1 := congrFun (congrFun hs.eq 0) 1
  have h20 : A 2 0 = A 0 2 := congrFun (congrFun hs.eq 0) 2
  have h21' : A 2 1 = A 1 2 := congrFun (congrFun hs.eq 1) 2
  rw [h10,h20,h21'] at H
  linarith

def relabel (σ : Equiv.Perm (Fin 3)) : IntegralBasis where
  val := (σ⁻¹).permMatrix ℤ
  inv := σ.permMatrix ℤ
  val_inv := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

theorem relabel_entries (A : Gram) (σ : Equiv.Perm (Fin 3)) :
    changeBasis A (relabel σ) = A.submatrix σ σ := by
  change ((σ⁻¹).permMatrix ℤ)ᵀ * A * (σ⁻¹).permMatrix ℤ = _
  rw [Matrix.transpose_permMatrix, inv_inv]
  change σ.toPEquiv.toMatrix * A * (σ⁻¹).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private theorem sort_three (u : Fin 3 → ℤ) :
    ∃ σ : Equiv.Perm (Fin 3), u (σ 0) ≤ u (σ 1) ∧ u (σ 1) ≤ u (σ 2) := by
  by_cases h01 : u 0 ≤ u 1
  · by_cases h12 : u 1 ≤ u 2
    · exact ⟨Equiv.refl _,h01,h12⟩
    · by_cases h02 : u 0 ≤ u 2
      · refine ⟨Equiv.swap 1 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro h02 (le_of_not_ge h12)
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h02) h01
  · by_cases h02 : u 0 ≤ u 2
    · refine ⟨Equiv.swap 0 1, ?_⟩
      simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h01) h02
    · by_cases h12 : u 1 ≤ u 2
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro h12 (le_of_not_ge h02)
      · refine ⟨Equiv.swap 0 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h12) (le_of_not_ge h01)

private def signs (s : Fin 3 → ℤ) (hs : ∀ i, s i * s i = 1) : IntegralBasis where
  val := Matrix.diagonal s
  inv := Matrix.diagonal s
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [hs]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [hs]

private theorem signs_entries (A : Gram) (s : Fin 3 → ℤ) (hs : ∀ i, s i * s i = 1) (i j : Fin 3) :
    changeBasis A (signs s hs) i j = s i * A i j * s j := by
  change ((Matrix.diagonal s)ᵀ * A * Matrix.diagonal s) i j = _
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem change_symm {A : Gram} (hA : A.IsSymm) (T : IntegralBasis) : (changeBasis A T).IsSymm := by
  change (changeBasis A T)ᵀ = changeBasis A T
  rw [changeBasis, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem reduction_basis (A : Gram) (hA : nonnegativeForm A) :
    ∃ T : IntegralBasis, let B := changeBasis A T
      (∀ U : IntegralBasis, B.trace ≤ (changeBasis B U).trace) ∧
      B 0 0 ≤ B 1 1 ∧ B 1 1 ≤ B 2 2 ∧ B 0 1 ≤ 0 ∧ B 0 2 ≤ 0 := by
  obtain ⟨T,hT⟩ := exists_trace_minimizer A hA
  let B := changeBasis A T
  obtain ⟨σ,hσ1,hσ2⟩ := sort_three fun i => B i i
  let C := changeBasis B (relabel σ)
  have hCl : C = B.submatrix σ σ := relabel_entries B σ
  have htrace : C.trace = B.trace := by
    rw [hCl]
    exact Equiv.sum_comp σ (fun i => B i i)
  let s (i : Fin 3) : ℤ := if i = 0 then 1 else if 0 < C 0 i then -1 else 1
  have hs (i : Fin 3) : s i * s i = 1 := by
    by_cases hi : i = 0 <;> by_cases h : 0 < C 0 i <;> simp [s, hi, h]
  let U := signs s hs
  let D := changeBasis C U
  have hD : ∀ i j, D i j = s i * C i j * s j := signs_entries C s hs
  have hd (i : Fin 3) : D i i = C i i := by rw [hD]; linear_combination C i i * hs i
  have hDtrace : D.trace = C.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, hd]
  have hsign (i : Fin 3) (hi : i ≠ 0) : D 0 i ≤ 0 := by
    rw [hD]
    simp only [s, if_pos rfl, one_mul, if_neg hi]
    split <;> (simp; omega)
  have hDform : D = changeBasis A (T * relabel σ * U) := by
    rw [← change_mul, ← change_mul]
  refine ⟨T * relabel σ * U, ?_⟩
  rw [← hDform]
  refine ⟨?_,?_,?_,hsign 1 (by decide),hsign 2 (by decide)⟩
  · intro V
    rw [hDtrace,htrace,hDform,change_mul]
    exact hT _
  · rw [hd,hd,hCl]
    exact hσ1
  · rw [hd,hd,hCl]
    exact hσ2

end TernaryBasisReduction


namespace TernaryReducedBound

theorem determinant_lower {a b c d e f : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : 2 * |d| ≤ b) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : 2 * e ≤ a) (hf : 2 * f ≤ a)
    (htriple : 2 * (d + e + f) ≤ a + b) :
    a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have he' : e ≤ a / 2 := by linarith
  have hf' : f ≤ a / 2 := by linarith
  have hd' : |d| ≤ b / 2 := by linarith
  obtain ⟨hdlo,hdhi⟩ := abs_le.mp hd'
  have halfa : 0 ≤ a / 2 := by positivity
  have heSq := mul_le_mul he' he' he0 halfa
  have hfSq := mul_le_mul hf' hf' hf0 halfa
  have hAfirst : (3 / 4 : ℝ) * a*b ≤ a*b - f*f := by
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    nlinarith only [hfSq, hAA]
  have hAsecond : (3 / 4 : ℝ) * c ≤ c - e*e/a := by
    have hAA := mul_le_mul_of_nonneg_left (hab.trans hbc) ha.le
    have hE : e*e/a ≤ c / 4 := (div_le_iff₀ ha).mpr (by nlinarith only [heSq, hAA])
    linarith only [hE]
  let u := d + e*f/a
  have hulo : -(9 * b / 16) ≤ u := by
    dsimp [u]
    linarith only [hdlo, div_nonneg (mul_nonneg he0 hf0) ha.le, hb.le]
  have huhi : u ≤ 9 * b / 16 := by
    by_cases hdpos : 0 ≤ d
    · let t := b/2 - d
      let s := e + f
      have ht : 0 ≤ t := sub_nonneg.mpr hdhi
      have hs0 : 0 ≤ s := add_nonneg he0 hf0
      have hsA : s ≤ a := by dsimp [s]; linarith only [he',hf']
      have hst : s - a/2 ≤ t := by dsimp [s,t]; linarith only [htriple]
      have hs₁ := mul_le_mul_of_nonneg_right hst (add_nonneg hs0 halfa)
      have hs₂ := mul_le_mul_of_nonneg_left (show s + a/2 ≤ 3*a/2 by linarith only [hsA]) ht
      have heqs : e*f ≤ a*a/16 + a*t := by
        have hsq : 4*e*f ≤ s*s := by dsimp [s]; nlinarith only [sq_nonneg (e-f)]
        have hst' : 0 ≤ a*t := mul_nonneg ha.le ht
        nlinarith only [hs₁, hs₂, hsq, hst']
      have hediv : e*f/a ≤ a/16 + t := (div_le_iff₀ ha).mpr (by linarith only [heqs])
      dsimp [u,t] at *
      linarith only [hediv,hab]
    · have hef := mul_le_mul he' hf' hf0 halfa
      have hediv : e*f/a ≤ a/4 := (div_le_iff₀ ha).mpr (by nlinarith only [hef])
      dsimp [u]
      linarith only [le_of_not_ge hdpos, hediv, hab, hb.le]
  have hu : |u| ≤ 9*b/16 := abs_le.mpr ⟨hulo,huhi⟩
  have huSq : u*u ≤ (9*b/16)*(9*b/16) := by
    have h := mul_le_mul hu hu (abs_nonneg u) (by positivity : 0 ≤ 9*b/16)
    rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg u)] at h
  have hlin : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f =
      (a*b - f*f) * (c - e*e/a) - a*u*u := by
    dsimp [u]
    field_simp
    ring
  have habc : 0 ≤ a*b*c := by positivity
  have hfst := mul_le_mul hAfirst hAsecond (by positivity : 0 ≤ (3 / 4 : ℝ) * c)
    ((by positivity : 0 ≤ (3 / 4 : ℝ) * a*b).trans hAfirst)
  have hsec := mul_le_mul_of_nonneg_left huSq ha.le
  have hBB := mul_le_mul_of_nonneg_left hbc (show 0 ≤ a*b from mul_nonneg ha.le hb.le)
  rw [hlin]
  nlinarith only [hfst,hsec,hBB,habc]

end TernaryReducedBound


namespace A255916H2GenusCertificate

open Finset

def value (a b c d e f x y z : ℤ) : ℤ :=
  a*x*x + b*y*y + c*z*z - 2*d*y*z - 2*e*x*z - 2*f*x*y

def residueCount (m : ℕ) (r a b c d e f : ℤ) : ℕ :=
  ((univ : Finset (Fin m × Fin m × Fin m)).filter fun xyz =>
    value a b c d e f xyz.1.val xyz.2.1.val xyz.2.2.val % (m : ℤ) = r).card

def isRepresentative (a b c d e f : ℤ) : Prop :=
  a = 1 ∧ b = 2 ∧ c = 5 ∧ d = 0 ∧ e = 0 ∧ f = 0

instance (a b c d e f : ℤ) : Decidable (isRepresentative a b c d e f) := by
  unfold isRepresentative
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem finite_certificate :
    ∀ (aa : Fin 4) (bb : Fin ((50 / aa.val).sqrt + 1)) (dd : Fin (bb.val + 1))
      (ee ff : Fin (aa.val / 2 + 1)),
      let a : ℤ := aa.val
      let b : ℤ := bb.val
      let d : ℤ := (dd.val : ℤ) - (bb.val : ℤ) / 2
      let e : ℤ := ee.val
      let f : ℤ := ff.val
      let c := (10 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f)
      0 < a → a ≤ b → b ≤ c → a*b*c ≤ 50 →
      2*|d| ≤ b → 2*e ≤ a → 2*f ≤ a →
      a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 10 →
      residueCount 2 1 a b c d e f = 4 →
      residueCount 5 0 a b c d e f = 5 → isRepresentative a b c d e f := by
  intro a
  fin_cases a <;> decide +kernel

theorem classify_reduced {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 50) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a)
    (hdet : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 10)
    (h21 : residueCount 2 1 a b c d e f = 4)
    (h50 : residueCount 5 0 a b c d e f = 5) : isRepresentative a b c d e f := by
  have ha4 : a < 4 := by
    by_contra! h
    have hab16 : 16 ≤ a*b := by
      have hh := mul_le_mul h (h.trans hab) (by norm_num) ha.le
      norm_num at hh
      exact hh
    have hh := mul_le_mul hab16 (h.trans (hab.trans hbc)) (by norm_num) (by positivity : 0 ≤ a*b)
    norm_num at hh
    omega
  have hb0 := ha.le.trans hab
  have hbMax : b.toNat ≤ (50 / a.toNat).sqrt := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < a.toNat)]
    have h := (mul_le_mul_of_nonneg_left hbc (mul_nonneg ha.le hb0)).trans hprod
    have h' : b*b*a ≤ 50 := by linarith only [h]
    exact_mod_cast (show ((b.toNat : ℤ) * (b.toNat : ℤ) * (a.toNat : ℤ)) ≤ (50 : ℤ) by
      simpa only [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg ha.le] using h')
  have hdL : -(b / 2) ≤ d := by
    have hh := neg_abs_le d
    omega
  have hdU : d ≤ b / 2 := by
    have hh := le_abs_self d
    omega
  have hden : a*b - f*f ≠ 0 := by
    have hff := mul_self_lt_mul_self hf0 (by omega : f < a)
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    omega
  have hc : (10 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f) = c := by
    have h := show 10 + a*d*d + b*e*e + 2*d*e*f = c * (a*b - f*f) by
      linear_combination -hdet
    rw [h, Int.mul_ediv_cancel _ hden]
  let aa : Fin 4 := ⟨a.toNat, by omega⟩
  let bb : Fin ((50 / aa.val).sqrt + 1) := ⟨b.toNat, Nat.lt_succ_of_le hbMax⟩
  let dd : Fin (bb.val + 1) := ⟨(d+b/2).toNat, by change (d+b/2).toNat < b.toNat + 1; omega⟩
  let ee : Fin (aa.val / 2 + 1) := ⟨e.toNat, by change e.toNat < a.toNat / 2 + 1; omega⟩
  let ff : Fin (aa.val / 2 + 1) := ⟨f.toNat, by change f.toNat < a.toNat / 2 + 1; omega⟩
  have ha' : (aa.val : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hb' : (bb.val : ℤ) = b := Int.toNat_of_nonneg (ha.le.trans hab)
  have hd' : (dd.val : ℤ) - (bb.val : ℤ) / 2 = d := by
    have h : (dd.val : ℤ) = d + b / 2 := Int.toNat_of_nonneg (by omega)
    rw [h,hb']; ring
  have he' : (ee.val : ℤ) = e := Int.toNat_of_nonneg he0
  have hf' : (ff.val : ℤ) = f := Int.toNat_of_nonneg hf0
  have h := finite_certificate aa bb dd ee ff
  dsimp only at h
  rw [hd',ha',hb',he',hf',hc] at h
  exact h ha hab hbc hprod hd he hf hdet h21 h50

open Matrix

def gram (a b c d e f : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, -f, -e; -f, b, -d; -e, -d, c]

private def tripleEquiv (R : Type*) : R × R × R ≃ (Fin 3 → R) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv x := by cases x; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private def residues (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun i := i.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private theorem gram_value {m : ℕ} (a b c d e f : ℤ) (x y z : ℕ) :
    let v : Fin 3 → ZMod m := ![(x : ZMod m), (y : ZMod m), (z : ZMod m)]
    v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) =
      (value a b c d e f (x : ℤ) y z : ZMod m) := by
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
  change (x : ZMod m) * ((a : ZMod m) * x + (-f : ℤ) * y + (-e : ℤ) * z) +
    (y : ZMod m) * (((-f : ℤ) : ZMod m) * x + (b : ZMod m) * y + (-d : ℤ) * z) +
    (z : ZMod m) * (((-e : ℤ) : ZMod m) * x + ((-d : ℤ) : ZMod m) * y + (c : ZMod m) * z) = _
  push_cast [value]
  ring

theorem residue_count_as_gram {m : ℕ} [NeZero m] {r : ℤ} (hr : 0 ≤ r) (hrm : r < m)
    (a b c d e f : ℤ) : residueCount m r a b c d e f =
      Fintype.card {v : Fin 3 → ZMod m //
        v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) = (r : ZMod m)} := by
  let E : Fin m × Fin m × Fin m ≃ (Fin 3 → ZMod m) :=
    ((residues m).prodCongr ((residues m).prodCongr (residues m))).trans (tripleEquiv _)
  unfold residueCount
  rw [← Fintype.card_coe]
  apply Fintype.card_congr (E.subtypeEquiv ?_)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)] ⬝ᵥ
      ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ
        ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)]) = (r : ZMod m)
  rw [gram_value, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hr hrm]

private def matrixEquiv {R : Type*} [CommRing R] (T : Matrix.GeneralLinearGroup (Fin 3) R) :
    (Fin 3 → R) ≃ (Fin 3 → R) where
  toFun v := (T : Matrix _ _ _) *ᵥ v
  invFun v := ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _) *ᵥ v
  left_inv v := by
    dsimp only
    have hT : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
        (T : Matrix (Fin 3) (Fin 3) R) = 1 := T.inv_val
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]
  right_inv v := by
    dsimp only
    have hT : (T : Matrix (Fin 3) (Fin 3) R) *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = 1 := T.val_inv
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]

theorem card_of_gram_congruence {m : ℕ} [NeZero m] (r : ZMod m)
    (A B : Matrix (Fin 3) (Fin 3) (ZMod m)) (T : Matrix.GeneralLinearGroup (Fin 3) (ZMod m))
    (h : A = (T : Matrix _ _ _)ᵀ * B * (T : Matrix _ _ _)) :
    Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (A *ᵥ v) = r} =
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (B *ᵥ v) = r} := by
  apply Fintype.card_congr ((matrixEquiv T).subtypeEquiv ?_)
  intro v
  change v ⬝ᵥ (A *ᵥ v) = r ↔ ((T : Matrix _ _ _) *ᵥ v) ⬝ᵥ (B *ᵥ ((T : Matrix _ _ _) *ᵥ v)) = r
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]


end A255916H2GenusCertificate

namespace A255916H2Classify

open Matrix Finset TernaryBasisReduction A255916H2GenusCertificate

private theorem eval_gram (a b c d e f : ℤ) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (gram a b c d e f *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simp [A255916H2GenusCertificate.gram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem positive_change {M : Gram}
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (S : IntegralBasis) (v : Fin 3 → ℤ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (changeBasis M S *ᵥ v) := by
  rw [eval_change]
  apply hpos
  intro h
  have he := congrArg (fun w => ((S⁻¹ : IntegralBasis) : Gram) *ᵥ w) h
  have hh : ((S⁻¹ : IntegralBasis) : Gram) * (S : Gram) = 1 := S.inv_val
  rw [Matrix.mulVec_mulVec, hh, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact hv he

theorem classify (M : Gram) (hSymm : M.IsSymm) (hDet : M.det = 10)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (h2 : Fintype.card {v : Fin 3 → ZMod 2 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 2)) *ᵥ v) = 1} = 4)
    (h5 : Fintype.card {v : Fin 3 → ZMod 5 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 5)) *ᵥ v) = 0} = 5) :
    ∀ v : Fin 3 → ℤ, ∃ x y z : ℤ, v ⬝ᵥ (M *ᵥ v) = x^2 + 2*y^2 + 5*z^2 := by
  obtain ⟨S,hmin,hab,hbc,hf0,he0⟩ := reduction_basis M (by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le)
  let N := changeBasis M S
  have hnSymm := change_symm hSymm S
  have ha : 0 < N 0 0 := by
    have hv : (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) ≠ 0 := by
      intro he
      have := congrFun he 0
      simp at this
    have hp := positive_change hpos S _ hv
    simpa [dotProduct, Matrix.mulVec, Pi.single, Function.update] using hp
  let a := N 0 0
  let b := N 1 1
  let c := N 2 2
  let d := -N 1 2
  let e := -N 0 2
  let f := -N 0 1
  have hN : N = gram a b c d e f := by
    have h10 : N 1 0 = N 0 1 := congrFun (congrFun hnSymm.eq 0) 1
    have h20 : N 2 0 = N 0 2 := congrFun (congrFun hnSymm.eq 0) 2
    have h21 : N 2 1 = N 1 2 := congrFun (congrFun hnSymm.eq 1) 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | change _ = -(-_) <;> rw [neg_neg] <;> first | rfl | assumption
  have hDetS : (S : Gram).det * (S : Gram).det = 1 := by
    rcases Int.isUnit_iff.mp (Matrix.isUnits_det_units S) with h | h <;> simp [h]
  have hDetN : N.det = 10 := by
    simp only [N, changeBasis, Matrix.det_mul, Matrix.det_transpose, hDet]
    rw [mul_comm ((S : Gram).det) 10, mul_assoc, hDetS, mul_one]
  have hpoly : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 10 := by
    rw [hN, Matrix.det_fin_three] at hDetN
    change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 10 at hDetN
    linear_combination hDetN
  have hd : 2*|d| ≤ b := by
    simpa [d,b] using trace_minimal_off_diagonal hnSymm hmin (show (1 : Fin 3) ≠ 2 by decide)
  have he : 2*e ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 2 by decide)
    dsimp [e,a]
    linarith [neg_abs_le (N 0 2)]
  have hf : 2*f ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 1 by decide)
    dsimp [f,a]
    linarith [neg_abs_le (N 0 1)]
  have ht : 2*(d+e+f) ≤ a+b := by
    have hh := trace_minimal_triple hnSymm hmin
    dsimp [a,b,d,e,f]
    linarith
  have hbound : a*b*c ≤ 50 := by
    have hh : a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
      exact_mod_cast TernaryReducedBound.determinant_lower
        (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ)) (d := (d : ℝ)) (e := (e : ℝ)) (f := (f : ℝ))
        (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hd)
        (by exact_mod_cast neg_nonneg.mpr he0) (by exact_mod_cast neg_nonneg.mpr hf0) (by exact_mod_cast he)
        (by exact_mod_cast hf) (by exact_mod_cast ht)
    rw [hpoly] at hh
    exact hh
  have hc (m : ℕ) [NeZero m] (r : ZMod m) :
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (N.map (Int.castRingHom (ZMod m)) *ᵥ v) = r} =
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (M.map (Int.castRingHom (ZMod m)) *ᵥ v) = r} := by
    exact card_of_gram_congruence r _ _ (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)) S)
      (map_change (Int.castRingHom (ZMod m)) M S)
  have h21 : residueCount 2 1 a b c d e f = 4 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num), ← hN]
    exact (hc 2 1).trans h2
  have h50 : residueCount 5 0 a b c d e f = 5 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num), ← hN]
    exact (hc 5 0).trans h5
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := classify_reduced ha hab hbc hbound hd
    (neg_nonneg.mpr he0) he (neg_nonneg.mpr hf0) hf hpoly h21 h50
  change a = 1 at h1
  change b = 2 at h2
  change c = 5 at h3
  change e = 0 at h5
  change f = 0 at h6
  rw [h1,h2,h3,h4,h5,h6] at hN
  have hInv : changeBasis (gram 1 2 5 0 0 0) S⁻¹ = M := by
    rw [← hN]
    change changeBasis (changeBasis M S) S⁻¹ = M
    rw [change_mul, mul_inv_cancel, change_one]
  intro v
  let w := ((S⁻¹ : IntegralBasis) : Gram) *ᵥ v
  refine ⟨w 0,w 1,w 2,?_⟩
  rw [← hInv, eval_change]
  simpa only [one_mul, mul_zero, zero_mul, sub_zero] using eval_gram 1 2 5 0 0 0 w

end A255916H2Classify

namespace A255916H2Arith

open scoped NumberTheorySymbols

lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  refine ⟨p, p / (4 * N), hp, ?_⟩
  have h1 := Nat.div_add_mod p (4 * N)
  have h2 : p % (4 * N) = r := by
    have : p % (4 * N) = r % (4 * N) := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

/-- Coprimality from a linear relation. -/
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  apply Nat.Coprime.mul_right
  · have : Nat.Coprime r (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1 : Nat.gcd r N ∣ a * r := Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2 : Nat.gcd r N ∣ a * r + 1 := by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)


lemma jacobi_aux (p D N : ℕ) (hp4 : p % 4 = 1) (hDodd : D % 2 = 1)
    (hD5 : D % 5 = 1 ∨ D % 5 = 4) (hN8 : N % 8 = 6)
    (hrel : D * N = 5 * p + 1) : J(-((2 * D : ℕ) : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd D := Nat.odd_iff.mpr hDodd
  have h5 : J(5 | D) = 1 := by
    have hrec5 : J(5 | D) = J((D : ℤ) | 5) := by
      simpa only [Nat.cast_ofNat] using
        (jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num : (5 : ℕ) % 4 = 1) hdodd)
    rw [hrec5, jacobiSym.mod_left, ← Int.natCast_emod]
    rcases hD5 with h | h <;> rw [h] <;> norm_num
  have hpd : J((p : ℤ) | D) = J(-1 | D) := by
    have he : J(5 * (p : ℤ) | D) = J(-1 | D) := by
      apply jacobiSym.mod_left'
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
      have hc : (D : ℤ) * N = 5 * p + 1 := by exact_mod_cast hrel
      refine ⟨(N : ℤ), ?_⟩
      linear_combination -hc
    simpa [jacobiSym.mul_left, h5] using he
  have hrec : J((D : ℤ) | p) = J((p : ℤ) | D) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd).symm
  have hsign : J(-1 | p) = 1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4]
  have hmul : J(2 | p) * J(-1 | D) = 1 := by
    rw [jacobiSym.at_two hpodd, jacobiSym.at_neg_one hdodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have he := congrArg (fun t : ℕ => t % 8) hrel
    conv_lhs at he => rw [Nat.mul_mod,hN8]
    conv_rhs at he => rw [Nat.add_mod,Nat.mul_mod]
    norm_num at he
    have hp2 : p % 2 = 1 := by omega
    have hD4 : D % 4 = 1 ∨ D % 4 = 3 := by omega
    rcases hD4 with hd | hd
    · have hp8 : p % 8 = 1 := by omega
      simp [hp2,hp8,hDodd,hd]
    · have hp8 : p % 8 = 5 := by omega
      simp [hp2,hp8,hDodd,hd]
  have he : -((2 * D : ℕ) : ℤ) = -1 * (2 * (D : ℤ)) := by push_cast; ring
  rw [he, jacobiSym.mul_left, jacobiSym.mul_left, hsign, one_mul, hrec, hpd]
  exact hmul

lemma lift_even (p D : ℕ) (hp2 : p % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + 2 * D) :
    ∃ b : ℤ, b % 2 = 0 ∧ (2 * p : ℤ) ∣ b ^ 2 + 2 * D := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, b % 2 = 0 ∧ (p : ℤ) ∣ b ^ 2 + 2 * D := by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · exact ⟨b0, h0, h⟩
    · refine ⟨b0 + p, by omega, ?_⟩
      have he : (b0 + p) ^ 2 + 2 * (D : ℤ) = (b0 ^ 2 + 2 * D) + p * (2 * b0 + p) := by ring
      rw [he]
      exact dvd_add h (dvd_mul_right _ _)
  refine ⟨b,hb2,?_⟩
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k,hk⟩ : ∃ k : ℤ, b = 2*k := ⟨b/2, by omega⟩
  exact ⟨2*k^2+D, by rw [hk]; ring⟩

lemma auxiliary (N : ℕ) (hN8 : N % 8 = 6) (hN5 : N % 5 = 1 ∨ N % 5 = 4) :
    ∃ p D : ℕ, ∃ a b : ℤ,
      0 < p ∧ p % 4 = 1 ∧ D % 2 = 1 ∧ (D % 5 = 1 ∨ D % 5 = 4) ∧
      D*N = 5*p+1 ∧ 2*(p : ℤ)*a = b^2+2*D ∧ b % 2 = 0 := by
  obtain ⟨c,r,hr,hc2,hc5,hr4,hlt⟩ : ∃ c r : ℕ,
      5*r+1=c*N ∧ c % 2 = 1 ∧ (c % 5 = 1 ∨ c % 5 = 4) ∧
      r % 4 = 1 ∧ r < 4*N := by
    rcases hN5 with h | h
    · refine ⟨1,(N-1)/5,?_,by norm_num,by norm_num,?_,?_⟩ <;> omega
    · refine ⟨9,(9*N-1)/5,?_,by norm_num,by norm_num,?_,?_⟩ <;> omega
  have hcop := coprime_four_mul N r 5 c (by omega) hr
  obtain ⟨p,j,hp,hpj⟩ := exists_prime_in_progression N r (by omega) hcop hlt
  let D := 20*j+c
  have hp4 : p % 4 = 1 := by
    rw [hpj, mul_assoc, Nat.mul_add_mod]
    exact hr4
  have hd2 : D % 2 = 1 := by dsimp [D]; omega
  have hd5 : D % 5 = 1 ∨ D % 5 = 4 := by dsimp [D]; omega
  have hrel : D*N = 5*p+1 := by dsimp [D]; rw [hpj]; linear_combination -hr
  have hj := jacobi_aux p D N hp4 hd2 hd5 hN8 hrel
  obtain ⟨b0,hb0⟩ := exists_sq_of_jacobi p (2*D) hp hj
  have hb0' : (p : ℤ) ∣ b0^2+2*D := by exact_mod_cast hb0
  obtain ⟨b,hb2,a,ha⟩ := lift_even p D (by omega) b0 hb0'
  exact ⟨p,D,a,b,hp.pos,hp4,hd2,hd5,hrel,ha.symm,hb2⟩

end A255916H2Arith

namespace A255916H2Construct

open Matrix

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem count_five : ∀ A B C : ZMod 5,
    (A*C-B^2=2 ∨ A*C-B^2=3) →
    Fintype.card {v : Fin 3 → ZMod 5 //
      v ⬝ᵥ (!![A,B,0;B,C,0;0,0,0] *ᵥ v)=0}=5 := by
  decide +kernel

private theorem zero_five : ∀ x y : ZMod 5, x^2+2*y^2=0 → x=0 ∧ y=0 := by
  decide +kernel

private theorem positivity (N p D : ℕ) (a b : ℤ) (hN : 0<N) (hp : 0<p)
    (hrel : D*N=5*p+1) (ha : 2*(p : ℤ)*a=b^2+2*D)
    (x y z : ℤ) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < a*x^2+2*p*y^2+5*N*z^2+2*b*x*y+10*x*z := by
  have hnz : 0<(N : ℤ) := by exact_mod_cast hN
  have hpz : 0<(p : ℤ) := by exact_mod_cast hp
  have hrz : (D : ℤ)*N=5*p+1 := by exact_mod_cast hrel
  have he : 2*(p : ℤ)*N*(a*x^2+2*p*y^2+5*N*z^2+2*b*x*y+10*x*z) =
      N*(b*x+2*p*y)^2+2*x^2+10*p*(x+N*z)^2 := by
    linear_combination (N : ℤ)*x^2*ha+2*x^2*hrz
  by_contra hneg
  have hn : 2*(p : ℤ)*N*(a*x^2+2*p*y^2+5*N*z^2+2*b*x*y+10*x*z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
  rw [he] at hn
  have h1 : 0 ≤ (N : ℤ)*(b*x+2*p*y)^2 := by positivity
  have h2 : 0 ≤ 10*(p : ℤ)*(x+N*z)^2 := by positivity
  have hx : x=0 := by nlinarith only [hn,h1,h2,sq_nonneg x]
  have he1 : (N : ℤ)*(b*x+2*p*y)^2=0 := by nlinarith only [hn,h1,h2,sq_nonneg x]
  have he2 : 10*(p : ℤ)*(x+N*z)^2=0 := by nlinarith only [hn,h1,h2,sq_nonneg x]
  have hy' : b*x+2*p*y=0 := by
    have hh := (mul_eq_zero.mp he1).resolve_left (ne_of_gt hnz)
    exact sq_eq_zero_iff.mp hh
  have hz' : x+N*z=0 := by
    have hh := (mul_eq_zero.mp he2).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hh
  have hy : y=0 := by rw [hx] at hy'; nlinarith only [hy',hpz]
  have hz : z=0 := by rw [hx] at hz'; nlinarith only [hz',hnz]
  rcases hxyz with h | h | h <;> contradiction

theorem representation (N : ℕ) (hN8 : N%8=6) (hN5 : N%5=1 ∨ N%5=4) :
    ∃ w u v : ℤ, (N : ℤ)=w^2+5*u^2+10*v^2 := by
  obtain ⟨p,D,a,b,hp,hp4,hd2,hd5,hrel,ha,hb⟩ := A255916H2Arith.auxiliary N hN8 hN5
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![a,b,5;b,2*p,0;5,0,5*N]
  have hSymm : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hDet : M.det=10 := by
    simp [M,Matrix.det_fin_three]
    have hrz : (D : ℤ)*N=5*p+1 := by exact_mod_cast hrel
    linear_combination 5*(N : ℤ)*ha+10*hrz
  have hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
    intro v hv
    have hh := positivity N p D a b (by omega) hp hrel ha (v 0) (v 1) (v 2) (by
      by_contra! he
      apply hv
      ext i
      fin_cases i <;> simp_all)
    convert hh using 1 <;> simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have hp4z : (p : ℤ)%4=1 := by omega
  have hb4 : b^2%4=0 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, b=2*k := ⟨b/2,by omega⟩
    rw [hk]
    have he : (2*k)^2=4*k^2 := by ring
    rw [he]
    omega
  have had : a%2=1 := by
    have hz : (2*(p : ℤ)*a)%4=2 := by rw [ha]; omega
    have hp2z : (2*(p : ℤ))%4=2 := by omega
    rw [Int.mul_emod,hp2z] at hz
    norm_num at hz
    omega
  have hac : (a : ZMod 2)=1 := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
    simpa using had
  have hbc : (b : ZMod 2)=0 := by
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff']
    simpa using hb
  have hnc : (N : ZMod 2)=0 := by
    rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']
    omega
  have htwo : Fintype.card {v : Fin 3 → ZMod 2 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 2)) *ᵥ v)=1}=4 := by
    have he : M.map (Int.castRingHom (ZMod 2))=!![1,0,1;0,0,0;1,0,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M,Matrix.map_apply,hac,hbc,hnc,
        show (5 : ZMod 2)=1 by decide, show (2 : ZMod 2)=0 by decide]
    rw [he]
    decide +kernel
  have hfive : Fintype.card {v : Fin 3 → ZMod 5 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 5)) *ᵥ v)=0}=5 := by
    have he : M.map (Int.castRingHom (ZMod 5))=!![(a : ZMod 5),(b : ZMod 5),0;b,2*p,0;0,0,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M,Matrix.map_apply,show (5 : ZMod 5)=0 by decide]
    rw [he]
    apply count_five
    have ha5 := congrArg (Int.castRingHom (ZMod 5)) ha
    simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,map_ofNat,Int.cast_natCast] at ha5
    have hd5c : (D : ZMod 5)=1 ∨ (D : ZMod 5)=4 := by
      rcases hd5 with h | h
      · left
        rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff']
        simpa using h
      · right
        rw [← show ((4 : ℕ) : ZMod 5)=4 by rfl,ZMod.natCast_eq_natCast_iff']
        simpa using h
    rcases hd5c with hd | hd
    · left
      rw [hd] at ha5
      linear_combination ha5
    · right
      rw [hd, show (2 : ZMod 5)*4=3 by decide] at ha5
      linear_combination ha5
  obtain ⟨x,y,z,he⟩ := A255916H2Classify.classify M hSymm hDet hpos htwo hfive ![0,0,1]
  have hre : 5*(N : ℤ)=x^2+2*y^2+5*z^2 := by
    simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using he
  have he5 := congrArg (Int.castRingHom (ZMod 5)) hre
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at he5
  obtain ⟨hx5,hy5⟩ := zero_five (x : ZMod 5) (y : ZMod 5) (by simpa only [show (5 : ZMod 5)=0 by decide,zero_mul,add_zero] using he5.symm)
  have hx0 : x%5=0 := by
    rw [← Int.cast_zero,ZMod.intCast_eq_intCast_iff'] at hx5
    simpa using hx5
  have hy0 : y%5=0 := by
    rw [← Int.cast_zero,ZMod.intCast_eq_intCast_iff'] at hy5
    simpa using hy5
  refine ⟨z,x/5,y/5,?_⟩
  have hx : x=5*(x/5) := by omega
  have hy : y=5*(y/5) := by omega
  rw [hx,hy] at hre
  nlinarith only [hre]

end A255916H2Construct

namespace A255916H2Parity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem finite_residues : ∀ w u v : Fin 16,
    ((w.val : ℤ)^2+5*(u.val : ℤ)^2+10*(v.val : ℤ)^2)%8=6 → v.val%2=1 →
    ((w.val : ℤ)+5*u.val+10*v.val)%16=8 ∨
    ((w.val : ℤ)+5*u.val-10*v.val)%16=8 ∨
    ((w.val : ℤ)-5*u.val+10*v.val)%16=8 ∨
    ((w.val : ℤ)-5*u.val-10*v.val)%16=8 ∨
    ((w.val : ℤ)+3*u.val+2*v.val)%16=8 ∨
    ((w.val : ℤ)+3*u.val-2*v.val)%16=8 ∨
    ((w.val : ℤ)-3*u.val+2*v.val)%16=8 ∨
    ((w.val : ℤ)-3*u.val-2*v.val)%16=8 := by
  decide +kernel

private theorem residue_options (w u v : ℤ)
    (h : (w^2+5*u^2+10*v^2)%8=6) (hv : v%2=1) :
    (w+5*u+10*v)%16=8 ∨ (w+5*u-10*v)%16=8 ∨
    (w-5*u+10*v)%16=8 ∨ (w-5*u-10*v)%16=8 ∨
    (w+3*u+2*v)%16=8 ∨ (w+3*u-2*v)%16=8 ∨
    (w-3*u+2*v)%16=8 ∨ (w-3*u-2*v)%16=8 := by
  let W : Fin 16 := ⟨(w%16).toNat, by omega⟩
  let U : Fin 16 := ⟨(u%16).toNat, by omega⟩
  let V : Fin 16 := ⟨(v%16).toNat, by omega⟩
  have hw : (W.val : ℤ) = w%16 := Int.toNat_of_nonneg (by omega)
  have hu : (U.val : ℤ) = u%16 := Int.toNat_of_nonneg (by omega)
  have hv' : (V.val : ℤ) = v%16 := Int.toNat_of_nonneg (by omega)
  have h2 : V.val%2=1 := by omega
  have h8 : ((W.val : ℤ)^2+5*(U.val : ℤ)^2+10*(V.val : ℤ)^2)%8=6 := by
    rw [hw,hu,hv']
    simpa [pow_two,Int.add_emod,Int.mul_emod,
      Int.emod_emod_of_dvd _ (show (8 : ℤ) ∣ 16 by norm_num)] using h
  have ho := finite_residues W U V h8 h2
  rw [hw,hu,hv'] at ho
  simpa [Int.add_emod,Int.sub_emod,Int.mul_emod] using ho

private theorem reflect_one (w u v s t k : ℤ) (hs : s^2=1) (ht : t^2=1)
    (hk : 8*k=w+5*s*u+10*t*v) :
    (w-k)^2+5*(u-s*k)^2+10*(v-t*k)^2=w^2+5*u^2+10*v^2 := by
  have he : (w-k)^2+5*(u-s*k)^2+10*(v-t*k)^2 =
      w^2+5*u^2+10*v^2+k^2*(1+5*s^2+10*t^2)-2*k*(w+5*s*u+10*t*v) := by ring
  rw [hs,ht,← hk] at he
  linear_combination he

private theorem reflect_two (w u v s t k : ℤ) (hs : s^2=1) (ht : t^2=1)
    (hk : 8*k=w+3*s*u+2*t*v) :
    (w-5*k)^2+5*(u-3*s*k)^2+10*(v-t*k)^2=w^2+5*u^2+10*v^2 := by
  have he : (w-5*k)^2+5*(u-3*s*k)^2+10*(v-t*k)^2 =
      w^2+5*u^2+10*v^2+k^2*(25+45*s^2+10*t^2)-10*k*(w+3*s*u+2*t*v) := by ring
  rw [hs,ht,← hk] at he
  linear_combination he

private theorem even_finish (w u v : ℤ) (hv : v%2=0) :
    ∃ a b c : ℤ, w^2+5*u^2+10*v^2=a^2+5*b^2+40*c^2 := by
  refine ⟨w,u,v/2,?_⟩
  have he : v=2*(v/2) := by omega
  conv_lhs => rw [he]
  ring

private theorem one_finish (w u v s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (hv : v%2=1) (hr : (w+5*s*u+10*t*v)%16=8) :
    ∃ a b c : ℤ, w^2+5*u^2+10*v^2=a^2+5*b^2+40*c^2 := by
  let k := (w+5*s*u+10*t*v)/8
  have hk : 8*k=w+5*s*u+10*t*v := by dsimp [k]; omega
  have hk2 : k%2=1 := by dsimp [k]; omega
  have he : (v-t*k)%2=0 := by rcases ht with rfl | rfl <;> omega
  have hs' : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : t^2=1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨a,b,c,hc⟩ := even_finish (w-k) (u-s*k) (v-t*k) he
  refine ⟨a,b,c,?_⟩
  rw [reflect_one w u v s t k hs' ht' hk] at hc
  exact hc

private theorem two_finish (w u v s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (hv : v%2=1) (hr : (w+3*s*u+2*t*v)%16=8) :
    ∃ a b c : ℤ, w^2+5*u^2+10*v^2=a^2+5*b^2+40*c^2 := by
  let k := (w+3*s*u+2*t*v)/8
  have hk : 8*k=w+3*s*u+2*t*v := by dsimp [k]; omega
  have hk2 : k%2=1 := by dsimp [k]; omega
  have he : (v-t*k)%2=0 := by rcases ht with rfl | rfl <;> omega
  have hs' : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : t^2=1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨a,b,c,hc⟩ := even_finish (w-5*k) (u-3*s*k) (v-t*k) he
  refine ⟨a,b,c,?_⟩
  rw [reflect_two w u v s t k hs' ht' hk] at hc
  exact hc

theorem finish (N w u v : ℤ) (hN : N%8=6) (h : N=w^2+5*u^2+10*v^2) :
    ∃ a b c : ℤ, N=a^2+5*b^2+40*c^2 := by
  rw [h]
  rcases Int.emod_two_eq_zero_or_one v with hv | hv
  · exact even_finish w u v hv
  have ho := residue_options w u v (by rwa [← h]) hv
  rcases ho with ho | ho | ho | ho | ho | ho | ho | ho
  · exact one_finish w u v 1 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact one_finish w u v 1 (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact one_finish w u v (-1) 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact one_finish w u v (-1) (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v 1 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v 1 (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v (-1) 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v (-1) (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)

end A255916H2Parity


theorem OMA.solution : OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1.H2 := by
  intro N hN8 hN5
  obtain ⟨w,u,v,h⟩ := A255916H2Construct.representation N hN8 hN5
  exact A255916H2Parity.finish (N : ℤ) w u v (by omega) h
