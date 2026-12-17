import OMAStatements.S_mo_80969

/-!
# Identical character tables and distinct permutation characters for D_4 and Q_8

We construct an explicit character-preserving, irreducibility-preserving bijection
between complex representations of `DihedralGroup 4` and `QuaternionGroup 2` on
`Fin d → ℂ` using the central involution `r^2 ↔ a^2`: on its `+1`-eigenspace the
two groups act identically, while on its `-1`-eigenspace multiplying the reflection
generator by `i` turns `s^2 = 1` into `x^2 = -1 = a^2` without changing traces.
Finally, `reflectionChar` is realized by the permutation action of `D_4` on the four
vertices of the square, whereas `quaternionChar` cannot arise from any permutation
action of `Q_8` because `xa 0` fixes two points while its square `a 2` fixes none.
-/

namespace OMA.P_mo_80969

open OMA.S_mo_80969

lemma r2_central (g : D) : DihedralGroup.r 2 * g = g * DihedralGroup.r 2 := by
  revert g; decide

lemma a2_central (q : Q) : QuaternionGroup.a 2 * q = q * QuaternionGroup.a 2 := by
  revert q; decide

lemma r2_sq : (DihedralGroup.r 2 : D) * DihedralGroup.r 2 = 1 := by
  decide

lemma a2_sq : (QuaternionGroup.a 2 : Q) * QuaternionGroup.a 2 = 1 := by
  decide

lemma mul_equiv_a_left (i : ZMod 4) (g : D) :
    elementEquiv (DihedralGroup.r i * g) = QuaternionGroup.a i * elementEquiv g := by
  revert i g
  decide

lemma mul_equiv_a_right (g : D) (j : ZMod 4) :
    elementEquiv (g * DihedralGroup.r j) = elementEquiv g * QuaternionGroup.a j := by
  revert g j
  decide

lemma mul_equiv_xa_xa (i j : ZMod 4) :
    (QuaternionGroup.xa i : Q) * QuaternionGroup.xa j =
      elementEquiv (DihedralGroup.r 2 * (DihedralGroup.sr i * DihedralGroup.sr j)) := by
  revert i j
  decide

lemma r1_conj_sr (j : ZMod 4) :
    (DihedralGroup.r 1 : D) * DihedralGroup.sr j * DihedralGroup.r 3 =
      DihedralGroup.sr j * DihedralGroup.r 2 := by
  revert j; decide

lemma r1_mul_r3 : (DihedralGroup.r 1 : D) * DihedralGroup.r 3 = 1 := by
  decide

lemma r3_mul_r1 : (DihedralGroup.r 3 : D) * DihedralGroup.r 1 = 1 := by
  decide

section RepBij

variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → ℂ

noncomputable def projPlus (Z : V d →ₗ[ℂ] V d) : V d →ₗ[ℂ] V d :=
  ((1 / 2 : ℂ)) • (1 + Z)

noncomputable def projMinus (Z : V d →ₗ[ℂ] V d) : V d →ₗ[ℂ] V d :=
  ((1 / 2 : ℂ)) • (1 - Z)

noncomputable def twistOp (Z : V d →ₗ[ℂ] V d) : V d →ₗ[ℂ] V d :=
  projPlus Z + Complex.I • projMinus Z

noncomputable def twistInv (Z : V d →ₗ[ℂ] V d) : V d →ₗ[ℂ] V d :=
  projPlus Z - Complex.I • projMinus Z

lemma proj_sum (Z : V d →ₗ[ℂ] V d) : projPlus Z + projMinus Z = 1 := by
  apply LinearMap.ext; intro v; funext i
  simp [projPlus, projMinus]
  ring

lemma projPlus_sub_projMinus (Z : V d →ₗ[ℂ] V d) : projPlus Z - projMinus Z = Z := by
  apply LinearMap.ext; intro v; funext i
  simp [projPlus, projMinus]
  ring

lemma projMinus_mul_self {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    projMinus Z * Z = -projMinus Z := by
  calc projMinus Z * Z
      = ((1 / 2 : ℂ)) • (1 - Z) * Z := rfl
    _ = ((1 / 2 : ℂ)) • (Z - Z * Z) := by rw [Algebra.smul_mul_assoc, sub_mul, one_mul]
    _ = ((1 / 2 : ℂ)) • (Z - 1) := by rw [hZ]
    _ = ((1 / 2 : ℂ)) • (-(1 - Z)) := by rw [neg_sub]
    _ = -(((1 / 2 : ℂ)) • (1 - Z)) := smul_neg _ _

lemma commute_projPlus {T Z : V d →ₗ[ℂ] V d} (h : T * Z = Z * T) :
    T * projPlus Z = projPlus Z * T := by
  calc T * (((1 / 2 : ℂ)) • (1 + Z))
      = ((1 / 2 : ℂ)) • (T + T * Z) := by rw [Algebra.mul_smul_comm, mul_add, mul_one]
    _ = ((1 / 2 : ℂ)) • (T + Z * T) := by rw [h]
    _ = ((1 / 2 : ℂ)) • (1 + Z) * T := by rw [Algebra.smul_mul_assoc, add_mul, one_mul]

lemma commute_projMinus {T Z : V d →ₗ[ℂ] V d} (h : T * Z = Z * T) :
    T * projMinus Z = projMinus Z * T := by
  calc T * (((1 / 2 : ℂ)) • (1 - Z))
      = ((1 / 2 : ℂ)) • (T - T * Z) := by rw [Algebra.mul_smul_comm, mul_sub, mul_one]
    _ = ((1 / 2 : ℂ)) • (T - Z * T) := by rw [h]
    _ = ((1 / 2 : ℂ)) • (1 - Z) * T := by rw [Algebra.smul_mul_assoc, sub_mul, one_mul]

lemma commute_twistOp {T Z : V d →ₗ[ℂ] V d} (h : T * Z = Z * T) :
    T * twistOp Z = twistOp Z * T := by
  dsimp [twistOp]
  rw [mul_add, add_mul, commute_projPlus h, Algebra.mul_smul_comm, commute_projMinus h,
    Algebra.smul_mul_assoc]

lemma commute_twistInv {T Z : V d →ₗ[ℂ] V d} (h : T * Z = Z * T) :
    T * twistInv Z = twistInv Z * T := by
  dsimp [twistInv]
  rw [mul_sub, sub_mul, commute_projPlus h, Algebra.mul_smul_comm, commute_projMinus h,
    Algebra.smul_mul_assoc]

lemma projPlus_mul_projPlus {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    projPlus Z * projPlus Z = projPlus Z := by
  dsimp [projPlus]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h1 : (1 + Z) * (1 + Z) = (2 : ℂ) • (1 + Z) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hZ]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  rw [h1, smul_smul]
  norm_num

lemma projMinus_mul_projMinus {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    projMinus Z * projMinus Z = projMinus Z := by
  dsimp [projMinus]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h1 : (1 - Z) * (1 - Z) = (2 : ℂ) • (1 - Z) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hZ]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  rw [h1, smul_smul]
  norm_num

lemma projPlus_mul_projMinus {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    projPlus Z * projMinus Z = 0 := by
  dsimp [projPlus, projMinus]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h1 : (1 + Z) * (1 - Z) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, hZ]; abel
  rw [h1, smul_zero]

lemma projMinus_mul_projPlus {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    projMinus Z * projPlus Z = 0 := by
  dsimp [projPlus, projMinus]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h1 : (1 - Z) * (1 + Z) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, hZ]; abel
  rw [h1, smul_zero]

lemma twistOp_mul_twistInv {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    twistOp Z * twistInv Z = 1 := by
  have hexp : twistOp Z * twistInv Z =
      (projPlus Z * projPlus Z - Complex.I • (projPlus Z * projMinus Z)) +
        (Complex.I • (projMinus Z * projPlus Z) -
          (Complex.I * Complex.I) • (projMinus Z * projMinus Z)) := by
    dsimp [twistOp, twistInv]
    rw [add_mul, mul_sub, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hneg : (-1 : ℂ) • projMinus Z = -projMinus Z := by
    apply LinearMap.ext; intro v; simp
  rw [hexp, projPlus_mul_projPlus hZ, projPlus_mul_projMinus hZ,
    projMinus_mul_projPlus hZ, projMinus_mul_projMinus hZ, Complex.I_mul_I]
  simp only [smul_zero, hneg]
  rw [← proj_sum Z]
  abel

lemma twistInv_mul_twistOp {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    twistInv Z * twistOp Z = 1 := by
  have hexp : twistInv Z * twistOp Z =
      (projPlus Z * projPlus Z + Complex.I • (projPlus Z * projMinus Z)) -
        (Complex.I • (projMinus Z * projPlus Z) +
          (Complex.I * Complex.I) • (projMinus Z * projMinus Z)) := by
    dsimp [twistOp, twistInv]
    rw [sub_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hneg : (-1 : ℂ) • projMinus Z = -projMinus Z := by
    apply LinearMap.ext; intro v; simp
  rw [hexp, projPlus_mul_projPlus hZ, projPlus_mul_projMinus hZ,
    projMinus_mul_projPlus hZ, projMinus_mul_projMinus hZ, Complex.I_mul_I]
  simp only [smul_zero, hneg]
  rw [← proj_sum Z]
  abel

lemma twistOp_mul_twistOp {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    twistOp Z * twistOp Z = Z := by
  have hexp : twistOp Z * twistOp Z =
      (projPlus Z * projPlus Z + Complex.I • (projPlus Z * projMinus Z)) +
        (Complex.I • (projMinus Z * projPlus Z) +
          (Complex.I * Complex.I) • (projMinus Z * projMinus Z)) := by
    dsimp [twistOp]
    rw [add_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hneg : (-1 : ℂ) • projMinus Z = -projMinus Z := by
    apply LinearMap.ext; intro v; simp
  rw [hexp, projPlus_mul_projPlus hZ, projPlus_mul_projMinus hZ,
    projMinus_mul_projPlus hZ, projMinus_mul_projMinus hZ, Complex.I_mul_I]
  simp only [smul_zero, hneg]
  calc projPlus Z + 0 + (0 + -projMinus Z)
      = projPlus Z - projMinus Z := by abel
    _ = Z := projPlus_sub_projMinus Z

lemma twistInv_mul_twistInv {Z : V d →ₗ[ℂ] V d} (hZ : Z * Z = 1) :
    twistInv Z * twistInv Z = Z := by
  have hexp : twistInv Z * twistInv Z =
      (projPlus Z * projPlus Z - Complex.I • (projPlus Z * projMinus Z)) -
        (Complex.I • (projMinus Z * projPlus Z) -
          (Complex.I * Complex.I) • (projMinus Z * projMinus Z)) := by
    dsimp [twistInv]
    rw [sub_mul, mul_sub, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hneg : (-1 : ℂ) • projMinus Z = -projMinus Z := by
    apply LinearMap.ext; intro v; simp
  rw [hexp, projPlus_mul_projPlus hZ, projPlus_mul_projMinus hZ,
    projMinus_mul_projPlus hZ, projMinus_mul_projMinus hZ, Complex.I_mul_I]
  simp only [smul_zero, hneg]
  calc projPlus Z - 0 - (0 - -projMinus Z)
      = projPlus Z - projMinus Z := by abel
    _ = Z := projPlus_sub_projMinus Z

lemma trace_projMinus_mul_eq_zero {R1 R3 Z S : V d →ₗ[ℂ] V d}
    (hZ : Z * Z = 1) (hR31 : R3 * R1 = 1)
    (hR1Z : R1 * Z = Z * R1) (hSZ : S * Z = Z * S) (hconj : R1 * S * R3 = S * Z) :
    LinearMap.trace ℂ (V d) (projMinus Z * S) = 0 := by
  have hcomm : R1 * projMinus Z = projMinus Z * R1 := commute_projMinus hR1Z
  have h1 : R1 * (projMinus Z * S) * R3 = -(projMinus Z * S) := by
    calc R1 * (projMinus Z * S) * R3
        = ((R1 * projMinus Z) * S) * R3 := by simp only [mul_assoc]
      _ = ((projMinus Z * R1) * S) * R3 := by rw [hcomm]
      _ = projMinus Z * (R1 * S * R3) := by simp only [mul_assoc]
      _ = projMinus Z * (S * Z) := by rw [hconj]
      _ = projMinus Z * (Z * S) := by rw [hSZ]
      _ = (projMinus Z * Z) * S := by rw [mul_assoc]
      _ = (-projMinus Z) * S := by rw [projMinus_mul_self hZ]
      _ = -(projMinus Z * S) := by apply LinearMap.ext; intro v; simp [Module.End.mul_apply]
  have htr : LinearMap.trace ℂ (V d) (projMinus Z * S) =
      -LinearMap.trace ℂ (V d) (projMinus Z * S) := by
    calc LinearMap.trace ℂ (V d) (projMinus Z * S)
        = LinearMap.trace ℂ (V d) ((R3 * R1) * (projMinus Z * S)) := by rw [hR31, one_mul]
      _ = LinearMap.trace ℂ (V d) (R3 * (R1 * (projMinus Z * S))) := by rw [mul_assoc]
      _ = LinearMap.trace ℂ (V d) (R1 * (projMinus Z * S) * R3) := by
          rw [LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℂ (V d) (-(projMinus Z * S)) := by rw [h1]
      _ = -LinearMap.trace ℂ (V d) (projMinus Z * S) := map_neg _ _
  have h2 : (2 : ℂ) * LinearMap.trace ℂ (V d) (projMinus Z * S) = 0 := by
    calc (2 : ℂ) * LinearMap.trace ℂ (V d) (projMinus Z * S)
        = LinearMap.trace ℂ (V d) (projMinus Z * S) +
            LinearMap.trace ℂ (V d) (projMinus Z * S) := two_mul _
      _ = (-LinearMap.trace ℂ (V d) (projMinus Z * S)) +
            LinearMap.trace ℂ (V d) (projMinus Z * S) := by nth_rw 1 [htr]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma trace_twistOp_mul {R1 R3 Z S : V d →ₗ[ℂ] V d}
    (hZ : Z * Z = 1) (hR31 : R3 * R1 = 1)
    (hR1Z : R1 * Z = Z * R1) (hSZ : S * Z = Z * S) (hconj : R1 * S * R3 = S * Z) :
    LinearMap.trace ℂ (V d) (twistOp Z * S) = LinearMap.trace ℂ (V d) S := by
  have htr0 := trace_projMinus_mul_eq_zero hZ hR31 hR1Z hSZ hconj
  have hsplit : S = projPlus Z * S + projMinus Z * S := by
    calc S = 1 * S := (one_mul S).symm
      _ = (projPlus Z + projMinus Z) * S := by rw [proj_sum]
      _ = projPlus Z * S + projMinus Z * S := add_mul _ _ _
  have htw : twistOp Z * S = projPlus Z * S + Complex.I • (projMinus Z * S) := by
    dsimp [twistOp]
    rw [add_mul, Algebra.smul_mul_assoc]
  rw [htw, map_add, map_smul, htr0, smul_zero, add_zero]
  conv_rhs => rw [hsplit, map_add, htr0, add_zero]

def isSR : D → Bool
  | .r _ => false
  | .sr _ => true

def isXA : Q → Bool
  | .a _ => false
  | .xa _ => true

lemma isXA_elementEquiv (g : D) : isXA (elementEquiv g) = isSR g := by
  cases g <;> rfl

lemma isSR_elementEquiv_symm (q : Q) : isSR (elementEquiv.symm q) = isXA q := by
  cases q <;> rfl

lemma d_mul_to_q (g h : D) :
    elementEquiv g * elementEquiv h =
      elementEquiv (if isSR g && isSR h then DihedralGroup.r 2 * (g * h) else g * h) := by
  revert g h
  decide

lemma q_mul_to_d (q₁ q₂ : Q) :
    elementEquiv.symm q₁ * elementEquiv.symm q₂ =
      elementEquiv.symm (if isXA q₁ && isXA q₂ then QuaternionGroup.a 2 * (q₁ * q₂) else q₁ * q₂) := by
  revert q₁ q₂
  decide

lemma sr_not_isSR_r (k : ZMod 4) : isSR (DihedralGroup.r k) = false := rfl

lemma d_mul_isSR (g h : D) :
    isSR (g * h) = xor (isSR g) (isSR h) := by
  revert g h
  decide

lemma q_mul_isXA (q₁ q₂ : Q) :
    isXA (q₁ * q₂) = xor (isXA q₁) (isXA q₂) := by
  revert q₁ q₂
  decide

lemma elementEquiv_r2 : elementEquiv (DihedralGroup.r 2) = QuaternionGroup.a 2 := rfl

noncomputable def dToQ (ρ : Representation ℂ D (V d)) : Representation ℂ Q (V d) where
  toFun q :=
    (if isXA q then twistOp (ρ (DihedralGroup.r 2)) else 1) * ρ (elementEquiv.symm q)
  map_one' := by
    have h1 : isXA (1 : Q) = false := by decide
    have h2 : elementEquiv.symm (1 : Q) = (1 : D) := by decide
    simp [h1, h2]
  map_mul' q₁ q₂ := by
    let Z := ρ (DihedralGroup.r 2)
    have hZ : Z * Z = 1 := by
      dsimp [Z]; rw [← map_mul, r2_sq, map_one]
    have hcomm : ∀ g : D, ρ g * Z = Z * ρ g := fun g => by
      dsimp [Z]; rw [← map_mul, ← map_mul, r2_central]
    have hcommT : ∀ g : D, ρ g * twistOp Z = twistOp Z * ρ g := fun g =>
      commute_twistOp (hcomm g)
    have h1 : elementEquiv.symm (q₁ * q₂) =
        if isXA q₁ && isXA q₂ then DihedralGroup.r 2 * (elementEquiv.symm q₁ * elementEquiv.symm q₂)
        else elementEquiv.symm q₁ * elementEquiv.symm q₂ := by
      revert q₁ q₂; decide
    have hxa : isXA (q₁ * q₂) = xor (isXA q₁) (isXA q₂) := q_mul_isXA q₁ q₂
    cases hq1 : isXA q₁ <;> cases hq2 : isXA q₂ <;> simp [hq1, hq2, hxa, h1]
    · rw [← mul_assoc, ← hcommT, mul_assoc]
    · rw [mul_assoc]
    · symm
      calc (twistOp Z * ρ (elementEquiv.symm q₁)) * (twistOp Z * ρ (elementEquiv.symm q₂))
          = twistOp Z * ((ρ (elementEquiv.symm q₁) * twistOp Z) * ρ (elementEquiv.symm q₂)) := by
              simp only [mul_assoc]
        _ = twistOp Z * ((twistOp Z * ρ (elementEquiv.symm q₁)) * ρ (elementEquiv.symm q₂)) := by
              rw [hcommT]
        _ = (twistOp Z * twistOp Z) * (ρ (elementEquiv.symm q₁) * ρ (elementEquiv.symm q₂)) := by
              simp only [mul_assoc]
        _ = ρ (DihedralGroup.r 2) * (ρ (elementEquiv.symm q₁) * ρ (elementEquiv.symm q₂)) := by
              rw [twistOp_mul_twistOp hZ]

noncomputable def qToD (σ : Representation ℂ Q (V d)) : Representation ℂ D (V d) where
  toFun g :=
    (if isSR g then twistInv (σ (QuaternionGroup.a 2)) else 1) * σ (elementEquiv g)
  map_one' := by
    have h1 : isSR (1 : D) = false := by decide
    have h2 : elementEquiv (1 : D) = (1 : Q) := by decide
    simp [h1, h2]
  map_mul' g h := by
    let Z := σ (QuaternionGroup.a 2)
    have hZ : Z * Z = 1 := by
      dsimp [Z]; rw [← map_mul, a2_sq, map_one]
    have hcomm : ∀ q : Q, σ q * Z = Z * σ q := fun q => by
      dsimp [Z]; rw [← map_mul, ← map_mul, a2_central]
    have hcommT : ∀ q : Q, σ q * twistInv Z = twistInv Z * σ q := fun q =>
      commute_twistInv (hcomm q)
    have h1 : elementEquiv (g * h) =
        if isSR g && isSR h then QuaternionGroup.a 2 * (elementEquiv g * elementEquiv h)
        else elementEquiv g * elementEquiv h := by
      revert g h; decide
    have hsr : isSR (g * h) = xor (isSR g) (isSR h) := d_mul_isSR g h
    cases hg : isSR g <;> cases hh : isSR h <;> simp [hg, hh, hsr, h1]
    · rw [← mul_assoc, ← hcommT, mul_assoc]
    · rw [mul_assoc]
    · symm
      calc (twistInv Z * σ (elementEquiv g)) * (twistInv Z * σ (elementEquiv h))
          = twistInv Z * ((σ (elementEquiv g) * twistInv Z) * σ (elementEquiv h)) := by
              simp only [mul_assoc]
        _ = twistInv Z * ((twistInv Z * σ (elementEquiv g)) * σ (elementEquiv h)) := by
              rw [hcommT]
        _ = (twistInv Z * twistInv Z) * (σ (elementEquiv g) * σ (elementEquiv h)) := by
              simp only [mul_assoc]
        _ = σ (QuaternionGroup.a 2) * (σ (elementEquiv g) * σ (elementEquiv h)) := by
              rw [twistInv_mul_twistInv hZ]

lemma dToQ_a2 (ρ : Representation ℂ D (V d)) :
    dToQ ρ (QuaternionGroup.a 2) = ρ (DihedralGroup.r 2) := by
  have h1 : isXA (QuaternionGroup.a 2 : Q) = false := rfl
  have h2 : elementEquiv.symm (QuaternionGroup.a 2 : Q) = DihedralGroup.r 2 := rfl
  change (if isXA (QuaternionGroup.a 2 : Q) then twistOp (ρ (DihedralGroup.r 2)) else 1) *
    ρ (elementEquiv.symm (QuaternionGroup.a 2 : Q)) = ρ (DihedralGroup.r 2)
  rw [h1, h2]
  simp

lemma qToD_r2 (σ : Representation ℂ Q (V d)) :
    qToD σ (DihedralGroup.r 2) = σ (QuaternionGroup.a 2) := by
  have h1 : isSR (DihedralGroup.r 2 : D) = false := rfl
  have h2 : elementEquiv (DihedralGroup.r 2 : D) = QuaternionGroup.a 2 := rfl
  change (if isSR (DihedralGroup.r 2 : D) then twistInv (σ (QuaternionGroup.a 2)) else 1) *
    σ (elementEquiv (DihedralGroup.r 2 : D)) = σ (QuaternionGroup.a 2)
  rw [h1, h2]
  simp

noncomputable def repEquiv (d : ℕ) :
    Representation ℂ D (V d) ≃ Representation ℂ Q (V d) where
  toFun := dToQ
  invFun := qToD
  left_inv ρ := by
    ext g v i
    have hZ : ρ (DihedralGroup.r 2) * ρ (DihedralGroup.r 2) = 1 := by
      rw [← map_mul, r2_sq, map_one]
    have hq : qToD (dToQ ρ) g = ρ g := by
      change (if isSR g then twistInv (dToQ ρ (QuaternionGroup.a 2)) else 1) *
        dToQ ρ (elementEquiv g) = ρ g
      rw [dToQ_a2]
      change (if isSR g then twistInv (ρ (DihedralGroup.r 2)) else 1) *
        ((if isXA (elementEquiv g) then twistOp (ρ (DihedralGroup.r 2)) else 1) *
          ρ (elementEquiv.symm (elementEquiv g))) = ρ g
      rw [isXA_elementEquiv, Equiv.symm_apply_apply]
      cases hg : isSR g
      · simp
      · simp only [↓reduceIte, ← mul_assoc, twistInv_mul_twistOp hZ, one_mul]
    rw [hq]
  right_inv σ := by
    ext q v i
    have hZ : σ (QuaternionGroup.a 2) * σ (QuaternionGroup.a 2) = 1 := by
      rw [← map_mul, a2_sq, map_one]
    have hd : dToQ (qToD σ) q = σ q := by
      change (if isXA q then twistOp (qToD σ (DihedralGroup.r 2)) else 1) *
        qToD σ (elementEquiv.symm q) = σ q
      rw [qToD_r2]
      change (if isXA q then twistOp (σ (QuaternionGroup.a 2)) else 1) *
        ((if isSR (elementEquiv.symm q) then twistInv (σ (QuaternionGroup.a 2)) else 1) *
          σ (elementEquiv (elementEquiv.symm q))) = σ q
      rw [isSR_elementEquiv_symm, Equiv.apply_symm_apply]
      cases hq : isXA q
      · simp
      · simp only [↓reduceIte, ← mul_assoc, twistOp_mul_twistInv hZ, one_mul]
    rw [hd]

lemma dToQ_character (ρ : Representation ℂ D (V d)) (g : D) :
    (dToQ ρ).character (elementEquiv g) = ρ.character g := by
  change LinearMap.trace ℂ (V d) (dToQ ρ (elementEquiv g)) = LinearMap.trace ℂ (V d) (ρ g)
  change LinearMap.trace ℂ (V d)
    ((if isXA (elementEquiv g) then twistOp (ρ (DihedralGroup.r 2)) else 1) *
      ρ (elementEquiv.symm (elementEquiv g))) = LinearMap.trace ℂ (V d) (ρ g)
  rw [isXA_elementEquiv, Equiv.symm_apply_apply]
  cases hg : isSR g
  · simp
  · simp only [↓reduceIte]
    rcases g with j | j
    · simp [isSR] at hg
    · have hZ : ρ (DihedralGroup.r 2) * ρ (DihedralGroup.r 2) = 1 := by
        rw [← map_mul, r2_sq, map_one]
      have hR31 : ρ (DihedralGroup.r 3) * ρ (DihedralGroup.r 1) = 1 := by
        rw [← map_mul, r3_mul_r1, map_one]
      have hR1Z : ρ (DihedralGroup.r 1) * ρ (DihedralGroup.r 2) =
          ρ (DihedralGroup.r 2) * ρ (DihedralGroup.r 1) := by
        rw [← map_mul, ← map_mul, r2_central]
      have hSZ : ρ (DihedralGroup.sr j) * ρ (DihedralGroup.r 2) =
          ρ (DihedralGroup.r 2) * ρ (DihedralGroup.sr j) := by
        rw [← map_mul, ← map_mul, r2_central]
      have hconj : ρ (DihedralGroup.r 1) * ρ (DihedralGroup.sr j) * ρ (DihedralGroup.r 3) =
          ρ (DihedralGroup.sr j) * ρ (DihedralGroup.r 2) := by
        rw [← map_mul, ← map_mul, ← map_mul, r1_conj_sr]
      exact trace_twistOp_mul hZ hR31 hR1Z hSZ hconj

lemma submodule_invariant_iff (ρ : Representation ℂ D (V d)) (W : Submodule ℂ (V d)) :
    (∀ q : Q, ∀ v ∈ W, dToQ ρ q v ∈ W) ↔ (∀ g : D, ∀ v ∈ W, ρ g v ∈ W) := by
  have hZ : ρ (DihedralGroup.r 2) * ρ (DihedralGroup.r 2) = 1 := by
    rw [← map_mul, r2_sq, map_one]
  constructor
  · intro hW g v hv
    have hr2 : ∀ w ∈ W, ρ (DihedralGroup.r 2) w ∈ W := by
      intro w hw
      have hq := hW (QuaternionGroup.a 2) w hw
      rwa [dToQ_a2] at hq
    have htwinv : ∀ w ∈ W, twistInv (ρ (DihedralGroup.r 2)) w ∈ W := by
      intro w hw
      dsimp [twistInv, projPlus, projMinus]
      exact W.sub_mem
        (W.smul_mem _ (W.add_mem hw (hr2 w hw)))
        (W.smul_mem _ (W.smul_mem _ (W.sub_mem hw (hr2 w hw))))
    have hq := hW (elementEquiv g) v hv
    have hq' : (if isSR g then twistOp (ρ (DihedralGroup.r 2)) else 1) (ρ g v) ∈ W := by
      have h' : dToQ ρ (elementEquiv g) v ∈ W := hq
      change ((if isXA (elementEquiv g) then twistOp (ρ (DihedralGroup.r 2)) else 1) *
        ρ (elementEquiv.symm (elementEquiv g))) v ∈ W at h'
      rw [isXA_elementEquiv, Equiv.symm_apply_apply, Module.End.mul_apply] at h'
      exact h'
    cases hg : isSR g
    · rw [hg, if_neg Bool.false_ne_true, Module.End.one_apply] at hq'
      exact hq'
    · rw [hg, if_pos rfl] at hq'
      have hback := htwinv _ hq'
      have hmul : twistInv (ρ (DihedralGroup.r 2)) (twistOp (ρ (DihedralGroup.r 2)) (ρ g v)) =
          ρ g v := by
        have := LinearMap.congr_fun (twistInv_mul_twistOp hZ) (ρ g v)
        simpa [Module.End.mul_apply, Module.End.one_apply] using this
      rwa [hmul] at hback
  · intro hW q v hv
    have hr2 : ∀ w ∈ W, ρ (DihedralGroup.r 2) w ∈ W := hW (DihedralGroup.r 2)
    have htw : ∀ w ∈ W, twistOp (ρ (DihedralGroup.r 2)) w ∈ W := by
      intro w hw
      dsimp [twistOp, projPlus, projMinus]
      exact W.add_mem
        (W.smul_mem _ (W.add_mem hw (hr2 w hw)))
        (W.smul_mem _ (W.smul_mem _ (W.sub_mem hw (hr2 w hw))))
    have hg := hW (elementEquiv.symm q) v hv
    change ((if isXA q then twistOp (ρ (DihedralGroup.r 2)) else 1) *
      ρ (elementEquiv.symm q)) v ∈ W
    rw [Module.End.mul_apply]
    cases hq : isXA q
    · simp only [Bool.false_eq_true, ↓reduceIte, Module.End.one_apply]
      exact hg
    · simp only [↓reduceIte]
      exact htw _ hg

noncomputable def subrepEquiv (ρ : Representation ℂ D (V d)) :
    Subrepresentation (dToQ ρ) ≃o Subrepresentation ρ where
  toFun W := ⟨W.toSubmodule, fun g _ hv =>
    (submodule_invariant_iff ρ W.toSubmodule).mp
      (fun q _ hvq => W.apply_mem_toSubmodule q hvq) g _ hv⟩
  invFun W := ⟨W.toSubmodule, fun q _ hv =>
    (submodule_invariant_iff ρ W.toSubmodule).mpr
      (fun g _ hvg => W.apply_mem_toSubmodule g hvg) q _ hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma dToQ_irreducible_iff (ρ : Representation ℂ D (V d)) :
    Representation.IsIrreducible (dToQ ρ) ↔ Representation.IsIrreducible ρ := by
  exact (subrepEquiv ρ).isSimpleOrder_iff

end RepBij

def sqAction (g : D) : Equiv.Perm (Fin 4) :=
  match g with
  | .r i =>
    { toFun := fun x => x - Fin.ofNat 4 i.val
      invFun := fun x => x + Fin.ofNat 4 i.val
      left_inv := fun x => sub_add_cancel x _
      right_inv := fun x => add_sub_cancel_right x _ }
  | .sr i =>
    { toFun := fun x => Fin.ofNat 4 i.val - x
      invFun := fun x => Fin.ofNat 4 i.val - x
      left_inv := fun x => sub_sub_cancel _ x
      right_inv := fun x => sub_sub_cancel _ x }

def sqHom : D →* Equiv.Perm (Fin 4) where
  toFun := sqAction
  map_one' := by
    ext x
    have h1 : (1 : D) = DihedralGroup.r 0 := rfl
    rw [h1]
    simp [sqAction]
  map_mul' g h := by
    ext x
    rcases g with i | i <;> rcases h with j | j <;>
      revert i j x <;> decide

lemma permChar_D_reflection : permChar D reflectionChar := by
  refine ⟨4, sqHom, fun g => ?_⟩
  rcases g with i | i <;> revert i <;> decide

lemma not_permChar_Q_quaternion : ¬ permChar Q quaternionChar := by
  rintro ⟨d, ρ, hfix⟩
  have hxa0 : fixedCount (ρ (QuaternionGroup.xa 0)) = 2 := by
    have h := hfix (QuaternionGroup.xa 0)
    dsimp [quaternionChar] at h
    simpa using h
  have ha2 : fixedCount (ρ (QuaternionGroup.a 2)) = 0 := by
    have h := hfix (QuaternionGroup.a 2)
    dsimp [quaternionChar] at h
    have hne2 : (2 : ZMod 4) ≠ 0 := by decide
    rwa [if_neg hne2] at h
  have hne : (Finset.univ.filter fun x : Fin d => ρ (QuaternionGroup.xa 0) x = x).Nonempty :=
    Finset.card_pos.mp (by rw [← fixedCount, hxa0]; omega)
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_filter] at hx
  have hxfix : ρ (QuaternionGroup.xa 0) x = x := hx.2
  have hsq : (QuaternionGroup.xa 0 : Q) * QuaternionGroup.xa 0 = QuaternionGroup.a 2 := by
    decide
  have hfix_a2 : ρ (QuaternionGroup.a 2) x = x := by
    rw [← hsq, map_mul, Equiv.Perm.mul_apply, hxfix, hxfix]
  have hzero_card : (Finset.univ.filter fun y : Fin d => ρ (QuaternionGroup.a 2) y = y) = ∅ :=
    Finset.card_eq_zero.mp (by rw [← fixedCount, ha2])
  have hxmem : x ∈ Finset.univ.filter fun y : Fin d => ρ (QuaternionGroup.a 2) y = y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfix_a2⟩
  rw [hzero_card] at hxmem
  exact Finset.notMem_empty x hxmem

end OMA.P_mo_80969

open OMA.P_mo_80969 OMA.S_mo_80969

theorem OMA.solution : type_of% @OMA.S_mo_80969.main := by
  refine ⟨fun d => ⟨repEquiv d, dToQ_character, dToQ_irreducible_iff⟩, ?_,
    permChar_D_reflection, not_permChar_Q_quaternion⟩
  rintro (i | i) <;> rfl
