import OMAStatements.S_mo_92348

open OMA.S_mo_92348

namespace OMA.P_mo_92348

universe u

section CommonDefs

/-- The Weyl vector shift `ρ_i = (n - 1)/2 - i` for `gl_n`. -/
def rho (K : Type u) [Field K] (n : ℕ) (i : Fin n) : K :=
  ((n : K) - 1) / 2 - (i : K)

/-- The `k`-th elementary symmetric sum of a vector `v : Fin n → K`. -/
def esymmVec {K : Type u} [CommSemiring K] {n : ℕ} (v : Fin n → K) (k : ℕ) : K :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, v i

/-- The principal minor `det(X_{S × S}) ∈ MvPolynomial (Fin n × Fin n) K`. -/
noncomputable def principalMinorPoly (K : Type u) [CommRing K] {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n × Fin n) K :=
  Matrix.det (Matrix.of fun i j : S => MvPolynomial.X (R := K) (i.1, j.1))

/-- The sum of all `k × k` principal minors `e_k(X)` of the generic `n × n` matrix `X`. -/
noncomputable def matrixEsymm (K : Type u) [CommRing K] (n k : ℕ) :
    MvPolynomial (Fin n × Fin n) K :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, principalMinorPoly K S

/-- The target polynomial `∑_{k=0}^n (e_{n-k}(ρ) / C(n, k)) • e_k(X)`. -/
noncomputable def targetPoly (K : Type u) [Field K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) K :=
  ∑ k ∈ Finset.range (n + 1),
    (esymmVec (rho K n) (n - k) / (Nat.choose n k : K)) • matrixEsymm K n k

/-- The constant-term pairing `⟨F, P⟩ = ∑_α F_α * P_α * α!` between power series and polynomials. -/
noncomputable def seriesPolyPair {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) (P : MvPolynomial ι K) : K :=
  ∑ α ∈ P.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α P * (multiFactorial α : K)

/-- Specialization of `seriesPolyPair` to two polynomials. -/
noncomputable def polyPair {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (Q P : MvPolynomial ι K) : K :=
  seriesPolyPair (Q : MvPowerSeries ι K) P

/-- The Vandermonde polynomial `∏_{i < j} (X_i - X_j)` in `MvPolynomial (Fin k) K`. -/
noncomputable def vandermondePoly (K : Type u) [CommRing K] (k : ℕ) : MvPolynomial (Fin k) K :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j)

/-- The staircase multi-index `(k, k-1, ..., 1)` on `Fin k`. -/
noncomputable def staircase (k : ℕ) : Fin k →₀ ℕ :=
  ∑ i : Fin k, Finsupp.single i (k - i.1)

/-- The 1-variable power series `sinh(X/2) / (X/2) = ∑_{r ≥ 0} X^{2r} / ((2r+1)! 2^{2r})`. -/
noncomputable def sinhOverX (K : Type u) [Field K] : PowerSeries K :=
  PowerSeries.mk fun d =>
    if d % 2 = 0 then (1 : K) / (((d + 1).factorial : K) * (2 : K) ^ d) else 0

/-- The diagonal restriction of `j_n^{1/2}` to a `k × k` block:
`∏_{a < b} (sinh((y_a - y_b)/2)/((y_a - y_b)/2)) * ∏_a (sinh(y_a/2)/(y_a/2))^{n - k}`. -/
noncomputable def jHalfDiag (K : Type u) [Field K] (n k : ℕ) : MvPowerSeries (Fin k) K :=
  (∏ a : Fin k, ∏ b ∈ Finset.Ioi a,
      PowerSeries.subst (MvPowerSeries.X a - MvPowerSeries.X b) (sinhOverX K)) *
    (∏ a : Fin k, (PowerSeries.subst (MvPowerSeries.X a) (sinhOverX K)) ^ (n - k))

end CommonDefs

namespace PartA
section PartA

variable {K : Type u} [Field K] [CharZero K]

private abbrev uE {n : ℕ} (i j : Fin n) : UniversalEnvelopingAlgebra K (gl K n) :=
  UniversalEnvelopingAlgebra.ι K (E K i j)

private lemma bracket_E {n : ℕ} (i j k l : Fin n) :
    ⁅E K i j, E K k l⁆ =
      (if j = k then E K i l else 0) - (if i = l then E K k j else 0) := by
  change (Matrix.single i j (1 : K)) * (Matrix.single k l (1 : K)) -
      (Matrix.single k l (1 : K)) * (Matrix.single i j (1 : K)) =
    (if j = k then Matrix.single i l (1 : K) else 0) -
      (if i = l then Matrix.single k j (1 : K) else 0)
  by_cases hjk : j = k <;> by_cases hil : i = l <;>
    simp [hjk, hil, Ne.symm, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]

private lemma comm_uE {n : ℕ} (i j k l : Fin n) :
    (uE (K := K) i j) * (uE (K := K) k l) - (uE (K := K) k l) * (uE (K := K) i j) =
      (if j = k then uE (K := K) i l else 0) - (if i = l then uE (K := K) k j else 0) := by
  have h : UniversalEnvelopingAlgebra.ι K ⁅E K i j, E K k l⁆ =
      uE (K := K) i j * uE (K := K) k l - uE (K := K) k l * uE (K := K) i j := by
    let : LieRing (UniversalEnvelopingAlgebra K (gl K n)) := LieRing.ofAssociativeRing
    let : LieAlgebra K (UniversalEnvelopingAlgebra K (gl K n)) :=
      LieAlgebra.ofAssociativeAlgebra
    exact (UniversalEnvelopingAlgebra.ι K (L := gl K n)).map_lie (E K i j) (E K k l)
  rw [← h, bracket_E]
  have hsub : ∀ x y : gl K n, UniversalEnvelopingAlgebra.ι K (x - y) =
      UniversalEnvelopingAlgebra.ι K x - UniversalEnvelopingAlgebra.ι K y := fun x y => by
    have hadd : UniversalEnvelopingAlgebra.ι K ((x - y) + y) =
        UniversalEnvelopingAlgebra.ι K (x - y) + UniversalEnvelopingAlgebra.ι K y :=
      (UniversalEnvelopingAlgebra.ι K (L := gl K n)).map_add' (x - y) y
    rw [sub_add_cancel] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have hzero : UniversalEnvelopingAlgebra.ι K (0 : gl K n) = 0 := by
    have h0 := hsub 0 0
    rw [sub_self, sub_self] at h0
    exact h0
  rw [hsub]
  congr 1
  · split_ifs <;> simp [uE, hzero]
  · split_ifs <;> simp [uE, hzero]

/-- The Lie algebra automorphism of `gl_n(K)` conjugating by a permutation `π`. -/
private def permLieHom {n : ℕ} (π : Equiv.Perm (Fin n)) : gl K n →ₗ⁅K⁆ gl K n where
  toFun A := Matrix.reindex π π A
  map_add' A B := by
    change Matrix.reindex π π (A + B : Matrix (Fin n) (Fin n) K) =
      Matrix.reindex π π A + Matrix.reindex π π B
    ext i j; rfl
  map_smul' c A := by
    change Matrix.reindex π π (c • (A : Matrix (Fin n) (Fin n) K)) =
      c • Matrix.reindex π π A
    ext i j; rfl
  map_lie' {A B} := by
    let Am : Matrix (Fin n) (Fin n) K := A
    let Bm : Matrix (Fin n) (Fin n) K := B
    change Matrix.reindex π π (Am * Bm - Bm * Am) =
      Matrix.reindex π π Am * Matrix.reindex π π Bm -
      Matrix.reindex π π Bm * Matrix.reindex π π Am
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma permLieHom_E {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permLieHom (K := K) π (E K i j) = E K (π i) (π j) := by
  change Matrix.reindex π π (Matrix.single i j (1 : K)) = Matrix.single (π i) (π j) (1 : K)
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single, Matrix.of_apply]
  have hiff : (i = π.symm a ∧ j = π.symm b) ↔ (π i = a ∧ π j = b) := by
    simp [Equiv.eq_symm_apply]
  simp [hiff]

/-- The algebra automorphism of `U(gl_n(K))` induced by a permutation `π ∈ S_n`. -/
private noncomputable def permAut {n : ℕ} (π : Equiv.Perm (Fin n)) :
    UniversalEnvelopingAlgebra K (gl K n) →ₐ[K] UniversalEnvelopingAlgebra K (gl K n) :=
  letI : LieRing (UniversalEnvelopingAlgebra K (gl K n)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (UniversalEnvelopingAlgebra K (gl K n)) :=
    LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp (permLieHom π))

private lemma permAut_uE {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permAut (K := K) π (uE i j) = uE (π i) (π j) := by
  letI : LieRing (UniversalEnvelopingAlgebra K (gl K n)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (UniversalEnvelopingAlgebra K (gl K n)) :=
    LieAlgebra.ofAssociativeAlgebra
  simp only [permAut, uE, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_comp,
    Function.comp_apply, permLieHom_E]

private lemma permAut_one {n : ℕ} :
    permAut (K := K) (1 : Equiv.Perm (Fin n)) = AlgHom.id K _ := by
  let : LieRing (UniversalEnvelopingAlgebra K (gl K n)) := LieRing.ofAssociativeRing
  let : LieAlgebra K (UniversalEnvelopingAlgebra K (gl K n)) :=
    LieAlgebra.ofAssociativeAlgebra
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro A
  change permAut (1 : Equiv.Perm (Fin n)) (UniversalEnvelopingAlgebra.ι K A) =
    UniversalEnvelopingAlgebra.ι K A
  simp only [permAut, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_comp, Function.comp_apply]
  congr 1

private lemma permAut_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permAut (K := K) (π₁ * π₂) = (permAut π₁).comp (permAut π₂) := by
  let : LieRing (UniversalEnvelopingAlgebra K (gl K n)) := LieRing.ofAssociativeRing
  let : LieAlgebra K (UniversalEnvelopingAlgebra K (gl K n)) :=
    LieAlgebra.ofAssociativeAlgebra
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro A
  change permAut (π₁ * π₂) (UniversalEnvelopingAlgebra.ι K A) =
    permAut π₁ (permAut π₂ (UniversalEnvelopingAlgebra.ι K A))
  simp only [permAut, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_comp, Function.comp_apply]
  congr 1

/-- Helper: adjacent 2-column Capelli cancellation identity. -/
private lemma two_col_cancel {n : ℕ} {a b p q : Fin n}
    (hab : a ≠ b) (hpq : p ≠ q)
    (hdiff : rho K n a - rho K n b = 1) :
    let ca : K := rho K n a
    let cb : K := rho K n b
    let M : Fin n → Fin n → K → UniversalEnvelopingAlgebra K (gl K n) :=
      fun i j c => uE i j + if i = j then algebraMap K _ c else 0
    M p a ca * M q b cb - M q a ca * M p b cb =
      M q b ca * M p a cb - M p b ca * M q a cb := by
  intro ca cb M
  have hca_eq : ca = cb + 1 := by
    have : ca - cb = 1 := hdiff
    calc ca = (ca - cb) + cb := (sub_add_cancel ca cb).symm
      _ = 1 + cb := by rw [this]
      _ = cb + 1 := add_comm 1 cb
  have hca' : algebraMap K (UniversalEnvelopingAlgebra K (gl K n)) ca =
      algebraMap K (UniversalEnvelopingAlgebra K (gl K n)) cb + 1 := by
    rw [hca_eq, map_add, map_one]
  have hcomm_a : ∀ (x : UniversalEnvelopingAlgebra K (gl K n)) (c : K),
      algebraMap K _ c * x = x * algebraMap K _ c := fun x c => Algebra.commutes c x
  -- Move everything to one side and case split on p, q ∈ {a, b}
  by_cases hpa : p = a
  · subst hpa
    have hpb : p ≠ b := hab
    have hqa : q ≠ p := hpq.symm
    by_cases hqb : q = b
    · subst hqb
      -- Case: p = a, q = b
      have hbr := comm_uE (K := K) p p q q
      have hbr2 := comm_uE (K := K) q p p q
      simp only [hab, hab.symm, ite_false, ite_true, sub_zero, sub_self] at hbr hbr2
      have hmul : uE (K := K) p p * uE (K := K) q q = uE (K := K) q q * uE (K := K) p p :=
        sub_eq_zero.mp hbr
      have hswap : uE (K := K) q p * uE (K := K) p q =
          uE (K := K) p q * uE (K := K) q p + uE (K := K) q q - uE (K := K) p p := by
        rw [add_sub_assoc, ← hbr2]; abel
      dsimp only [M]
      simp only [ite_true, hab, hab.symm, ite_false, add_zero]
      rw [hca', hswap]
      calc (uE p p + (algebraMap K _ cb + 1)) * (uE q q + algebraMap K _ cb) -
              (uE p q * uE q p + uE q q - uE p p)
          = uE p p * uE q q + uE p p * algebraMap K _ cb + algebraMap K _ cb * uE q q +
              algebraMap K _ cb * algebraMap K _ cb + uE p p + algebraMap K _ cb -
              uE p q * uE q p := by noncomm_ring
        _ = uE q q * uE p p + algebraMap K _ cb * uE p p + uE q q * algebraMap K _ cb +
              algebraMap K _ cb * algebraMap K _ cb + uE p p + algebraMap K _ cb -
              uE p q * uE q p := by
            rw [hmul, hcomm_a (uE p p) cb, hcomm_a (uE q q) cb]
        _ = (uE q q + (algebraMap K _ cb + 1)) * (uE p p + algebraMap K _ cb) -
              uE p q * uE q p := by noncomm_ring
    · -- Case: p = a, q ∉ {a, b}
      have hbr := comm_uE (K := K) p p q b
      have hbr2 := comm_uE (K := K) q p p b
      simp only [hab, hab.symm, hqa, hqa.symm, hqb, ite_false, ite_true, sub_zero, sub_self] at hbr hbr2
      have hmul : uE (K := K) p p * uE (K := K) q b = uE (K := K) q b * uE (K := K) p p :=
        sub_eq_zero.mp hbr
      dsimp only [M]
      simp only [ite_true, hqa, hpb, hqb, ite_false, add_zero]
      have hswap : uE (K := K) q p * uE (K := K) p b =
          uE (K := K) p b * uE (K := K) q p + uE (K := K) q b := by
        rw [← hbr2]; abel
      rw [hca', hswap]
      calc (uE p p + (algebraMap K _ cb + 1)) * uE q b - (uE p b * uE q p + uE q b)
          = uE p p * uE q b + algebraMap K _ cb * uE q b - uE p b * uE q p := by noncomm_ring
        _ = uE q b * uE p p + uE q b * algebraMap K _ cb - uE p b * uE q p := by
            rw [hmul, hcomm_a (uE q b) cb]
        _ = uE q b * (uE p p + algebraMap K _ cb) - uE p b * uE q p := by noncomm_ring
  · by_cases hpb : p = b
    · subst hpb
      have hqb : q ≠ p := hpq.symm
      by_cases hqa : q = a
      · subst hqa
        -- Case: p = b, q = a
        have hbr := comm_uE (K := K) q q p p
        have hbr2 := comm_uE (K := K) p q q p
        simp only [hab, hab.symm, ite_false, ite_true, sub_zero, sub_self] at hbr hbr2
        have hmul : uE (K := K) q q * uE (K := K) p p = uE (K := K) p p * uE (K := K) q q :=
          sub_eq_zero.mp hbr
        have hswap : uE (K := K) p q * uE (K := K) q p =
            uE (K := K) q p * uE (K := K) p q + uE (K := K) p p - uE (K := K) q q := by
          rw [add_sub_assoc, ← hbr2]; abel
        dsimp only [M]
        simp only [ite_true, hab, hab.symm, ite_false, add_zero]
        rw [hca', hswap]
        calc uE q p * uE p q + uE p p - uE q q -
              (uE q q + (algebraMap K _ cb + 1)) * (uE p p + algebraMap K _ cb)
            = uE q p * uE p q - uE q q * uE p p - uE q q * algebraMap K _ cb -
              algebraMap K _ cb * uE p p - algebraMap K _ cb * algebraMap K _ cb -
              uE q q - algebraMap K _ cb := by noncomm_ring
          _ = uE q p * uE p q - uE p p * uE q q - algebraMap K _ cb * uE q q -
              uE p p * algebraMap K _ cb - algebraMap K _ cb * algebraMap K _ cb -
              uE q q - algebraMap K _ cb := by
              rw [hmul, hcomm_a (uE q q) cb, hcomm_a (uE p p) cb]
          _ = uE q p * uE p q - (uE p p + (algebraMap K _ cb + 1)) * (uE q q + algebraMap K _ cb) := by
              noncomm_ring
      · -- Case: p = b, q ∉ {a, b}
        have hbr := comm_uE (K := K) q a p p
        have hbr2 := comm_uE (K := K) p a q p
        simp only [hab, hab.symm, hqa, Ne.symm hqa, hqb, Ne.symm hqb, ite_false, ite_true,
          sub_zero, zero_sub, sub_self] at hbr hbr2
        have hmul : uE (K := K) q a * uE (K := K) p p = uE (K := K) p p * uE (K := K) q a :=
          sub_eq_zero.mp hbr
        have hswap : uE (K := K) p a * uE (K := K) q p =
            uE (K := K) q p * uE (K := K) p a - uE (K := K) q a := by
          rw [← neg_neg (uE (K := K) q a), ← hbr2]; abel
        dsimp only [M]
        simp only [ite_true, hqa, hpa, hqb, ite_false, add_zero]
        rw [hca', hswap]
        calc uE q p * uE p a - uE q a - uE q a * (uE p p + algebraMap K _ cb)
            = uE q p * uE p a - uE q a * uE p p - uE q a * algebraMap K _ cb - uE q a := by
              noncomm_ring
          _ = uE q p * uE p a - uE p p * uE q a - algebraMap K _ cb * uE q a - uE q a := by
              rw [hmul, hcomm_a (uE q a) cb]
          _ = uE q p * uE p a - (uE p p + (algebraMap K _ cb + 1)) * uE q a := by noncomm_ring
    · -- p ∉ {a, b}
      by_cases hqa : q = a
      · subst hqa
        -- Case: p ∉ {a, b}, q = a
        have hbr := comm_uE (K := K) q q p b
        have hbr2 := comm_uE (K := K) p q q b
        simp only [hab, hab.symm, hpa, Ne.symm hpa, hpb, Ne.symm hpb, ite_false, ite_true,
          sub_zero, sub_self] at hbr hbr2
        have hmul : uE (K := K) q q * uE (K := K) p b = uE (K := K) p b * uE (K := K) q q :=
          sub_eq_zero.mp hbr
        have hswap : uE (K := K) p q * uE (K := K) q b =
            uE (K := K) q b * uE (K := K) p q + uE (K := K) p b := by
          rw [← hbr2]; abel
        dsimp only [M]
        simp only [ite_true, hpa, hpb, hab, ite_false, add_zero]
        rw [hca', hswap]
        calc uE q b * uE p q + uE p b - (uE q q + (algebraMap K _ cb + 1)) * uE p b
            = uE q b * uE p q - uE q q * uE p b - algebraMap K _ cb * uE p b := by noncomm_ring
          _ = uE q b * uE p q - uE p b * uE q q - uE p b * algebraMap K _ cb := by
              rw [hmul, hcomm_a (uE p b) cb]
          _ = uE q b * uE p q - uE p b * (uE q q + algebraMap K _ cb) := by noncomm_ring
      · by_cases hqb : q = b
        · subst hqb
          -- Case: p ∉ {a, b}, q = b
          have hbr := comm_uE (K := K) p a q q
          have hbr2 := comm_uE (K := K) q a p q
          simp only [hab, hab.symm, hpa, Ne.symm hpa, hpb, Ne.symm hpb, ite_false, ite_true,
            sub_zero, zero_sub, sub_self] at hbr hbr2
          have hmul : uE (K := K) p a * uE (K := K) q q = uE (K := K) q q * uE (K := K) p a :=
            sub_eq_zero.mp hbr
          have hswap : uE (K := K) q a * uE (K := K) p q =
              uE (K := K) p q * uE (K := K) q a - uE (K := K) p a := by
            rw [← neg_neg (uE (K := K) p a), ← hbr2]; abel
          dsimp only [M]
          simp only [ite_true, hpa, hpb, hqa, ite_false, add_zero]
          rw [hca', hswap]
          calc uE p a * (uE q q + algebraMap K _ cb) - (uE p q * uE q a - uE p a)
              = uE p a * uE q q + uE p a * algebraMap K _ cb + uE p a - uE p q * uE q a := by
                noncomm_ring
            _ = uE q q * uE p a + algebraMap K _ cb * uE p a + uE p a - uE p q * uE q a := by
                rw [hmul, hcomm_a (uE p a) cb]
            _ = (uE q q + (algebraMap K _ cb + 1)) * uE p a - uE p q * uE q a := by noncomm_ring
        · -- Case: p, q ∉ {a, b}
          have hbr1 := comm_uE (K := K) p a q b
          have hbr2 := comm_uE (K := K) q a p b
          simp only [hpa, hpb, hqa, hqb, Ne.symm hqa, Ne.symm hpa, ite_false, sub_self] at hbr1 hbr2
          have h1' : uE (K := K) p a * uE (K := K) q b = uE (K := K) q b * uE (K := K) p a :=
            sub_eq_zero.mp hbr1
          have h2' : uE (K := K) q a * uE (K := K) p b = uE (K := K) p b * uE (K := K) q a :=
            sub_eq_zero.mp hbr2
          dsimp only [M]
          simp only [hpa, hpb, hqa, hqb, ite_false, add_zero]
          rw [h1', h2']

private lemma list_finRange_split {n : ℕ} (a : Fin n) (ha : a.1 + 1 < n) :
    List.finRange n =
      (List.finRange n).take a.1 ++ [a, ⟨a.1 + 1, ha⟩] ++ (List.finRange n).drop (a.1 + 2) := by
  have h1 : (List.finRange n).drop a.1 =
      a :: ⟨a.1 + 1, ha⟩ :: (List.finRange n).drop (a.1 + 2) := by
    have hlen : (List.finRange n).length = n := List.length_finRange
    have ha1 : a.1 < (List.finRange n).length := by rw [hlen]; exact a.2
    have ha2 : a.1 + 1 < (List.finRange n).length := by rw [hlen]; exact ha
    rw [List.drop_eq_getElem_cons ha1, List.drop_eq_getElem_cons ha2]
    simp [List.getElem_finRange]
  conv_lhs => rw [← List.take_append_drop a.1 (List.finRange n)]
  rw [h1]
  simp

private lemma permAut_adj_swap_capelliDet {n : ℕ} (a : Fin n) (ha : a.1 + 1 < n) :
    permAut (K := K) (Equiv.swap a ⟨a.1 + 1, ha⟩) (capelliDet K n) = capelliDet K n := by
  set b : Fin n := ⟨a.1 + 1, ha⟩
  set s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
  have hs_mul : s * s = 1 := Equiv.swap_mul_self a b
  have hrho : rho K n a - rho K n b = 1 := by
    simp only [rho, b, Fin.val_mk, Nat.cast_add, Nat.cast_one]
    ring
  -- Define C(i, j, c) = uE i j + δ_{ij} c
  let M : Fin n → Fin n → K → UniversalEnvelopingAlgebra K (gl K n) :=
    fun i j c => uE i j + if i = j then algebraMap K _ c else 0
  have hcap_entry : ∀ i j : Fin n, capelliMatrix K n i j = M i j (rho K n j) := fun i j => by
    simp only [capelliMatrix, Matrix.of_apply, M, uE, rho]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hperm_entry : ∀ i j : Fin n,
      permAut (K := K) s (capelliMatrix K n i j) = M (s i) (s j) (rho K n j) := fun i j => by
    rw [hcap_entry]
    simp only [M, map_add, permAut_uE]
    congr 1
    by_cases h1 : i = j
    · subst h1; simp [AlgHom.commutes]
    · have h2 : s i ≠ s j := fun h => h1 (s.injective h)
      simp [h1, h2]
  -- Rewrite permAut s (capelliDet K n) by conjugating σ by s
  have hLHS : permAut (K := K) s (capelliDet K n) =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
          ((List.finRange n).map fun j => M (σ (s j)) (s j) (rho K n j)).prod := by
    simp only [capelliDet, colDet, map_sum, map_zsmul, map_list_prod, List.map_map]
    rw [← Equiv.sum_comp (Equiv.mulRight s |>.trans (Equiv.mulLeft s))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsign : Equiv.Perm.sign (s * (σ * s)) = Equiv.Perm.sign σ := by
      have hss_sign : Equiv.Perm.sign s * Equiv.Perm.sign s = 1 := by
        rw [← map_mul, hs_mul, map_one]
      calc Equiv.Perm.sign (s * (σ * s))
          = Equiv.Perm.sign s * (Equiv.Perm.sign σ * Equiv.Perm.sign s) := by simp [map_mul]
        _ = Equiv.Perm.sign σ * (Equiv.Perm.sign s * Equiv.Perm.sign s) := by
            rw [mul_comm (Equiv.Perm.sign σ), ← mul_assoc, mul_comm (Equiv.Perm.sign s * _)]
        _ = Equiv.Perm.sign σ := by rw [hss_sign, mul_one]
    change (Equiv.Perm.sign (s * (σ * s)) : ℤ) • _ = _
    rw [hsign]
    congr 1
    congr 1
    apply List.map_congr_left
    intro j _
    change permAut (K := K) s (capelliMatrix K n ((s * (σ * s)) j) j) = _
    rw [hperm_entry]
    have hss : s (s j) = j := Equiv.swap_apply_self a b j
    have hact : s ((s * (σ * s)) j) = σ (s j) := by
      show s (s (σ (s j))) = σ (s j)
      exact Equiv.swap_apply_self a b (σ (s j))
    rw [hact]
  have hRHS : capelliDet K n =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
          ((List.finRange n).map fun j => M (σ j) j (rho K n j)).prod := by
    simp only [capelliDet, colDet]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1; congr 1
    apply List.map_congr_left
    intro j _
    exact hcap_entry (σ j) j
  rw [hLHS, hRHS]
  -- Pair σ and σ * s using 2-torsion-freeness (CharZero K)
  set F : Equiv.Perm (Fin n) → UniversalEnvelopingAlgebra K (gl K n) := fun σ =>
    (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun j => M (σ (s j)) (s j) (rho K n j)).prod
  set G : Equiv.Perm (Fin n) → UniversalEnvelopingAlgebra K (gl K n) := fun σ =>
    (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun j => M (σ j) j (rho K n j)).prod
  have h2F : (2 : K) • (∑ σ, F σ) = ∑ σ, (F σ + F (σ * s)) := by
    rw [two_smul, Finset.sum_add_distrib]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulRight s) F).symm
  have h2G : (2 : K) • (∑ σ, G σ) = ∑ σ, (G σ + G (σ * s)) := by
    rw [two_smul, Finset.sum_add_distrib]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulRight s) G).symm
  have h2eq : (2 : K) • (∑ σ, F σ) = (2 : K) • (∑ σ, G σ) := by
    rw [h2F, h2G]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsign_s : Equiv.Perm.sign (σ * s) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap hab]; simp
    have hsplit : List.finRange n =
        (List.finRange n).take a.1 ++ [a, b] ++ (List.finRange n).drop (a.1 + 2) :=
      list_finRange_split a ha
    have hs_off : ∀ j ∈ (List.finRange n).take a.1 ++ (List.finRange n).drop (a.1 + 2),
        s j = j := by
      intro j hj
      have hjne : j ≠ a ∧ j ≠ b := by
        rw [List.mem_append] at hj
        rcases hj with h1 | h2
        · have hidx := List.mem_iff_getElem.mp h1
          rcases hidx with ⟨k, hk, rfl⟩
          simp only [List.getElem_take, List.getElem_finRange]
          have hka : k < a.1 := by
            have := List.length_take_le a.1 (List.finRange n)
            omega
          constructor <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp [b] at this <;> omega
        · have hidx := List.mem_iff_getElem.mp h2
          rcases hidx with ⟨k, hk, rfl⟩
          simp only [List.getElem_drop, List.getElem_finRange]
          constructor <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp [b] at this <;> omega
      exact Equiv.swap_apply_of_ne_of_ne hjne.1 hjne.2
    have hpref_F1 : ((List.finRange n).take a.1).map (fun j => M (σ (s j)) (s j) (rho K n j)) =
        ((List.finRange n).take a.1).map (fun j => M (σ j) j (rho K n j)) := by
      apply List.map_congr_left; intro j hj
      rw [hs_off j (List.mem_append_left _ hj)]
    have hpref_F2 : ((List.finRange n).take a.1).map (fun j => M ((σ * s) (s j)) (s j) (rho K n j)) =
        ((List.finRange n).take a.1).map (fun j => M (σ j) j (rho K n j)) := by
      apply List.map_congr_left; intro j hj
      have hj' := hs_off j (List.mem_append_left _ hj)
      simp [Equiv.Perm.mul_apply, hj']
    have hpref_G2 : ((List.finRange n).take a.1).map (fun j => M ((σ * s) j) j (rho K n j)) =
        ((List.finRange n).take a.1).map (fun j => M (σ j) j (rho K n j)) := by
      apply List.map_congr_left; intro j hj
      have hj' := hs_off j (List.mem_append_left _ hj)
      simp [Equiv.Perm.mul_apply, hj']
    have hsuff_F1 : ((List.finRange n).drop (a.1 + 2)).map (fun j => M (σ (s j)) (s j) (rho K n j)) =
        ((List.finRange n).drop (a.1 + 2)).map (fun j => M (σ j) j (rho K n j)) := by
      apply List.map_congr_left; intro j hj
      rw [hs_off j (List.mem_append_right _ hj)]
    have hsuff_F2 : ((List.finRange n).drop (a.1 + 2)).map (fun j => M ((σ * s) (s j)) (s j) (rho K n j)) =
        ((List.finRange n).drop (a.1 + 2)).map (fun j => M (σ j) j (rho K n j)) := by
      apply List.map_congr_left; intro j hj
      have hj' := hs_off j (List.mem_append_right _ hj)
      simp [Equiv.Perm.mul_apply, hj']
    have hsuff_G2 : ((List.finRange n).drop (a.1 + 2)).map (fun j => M ((σ * s) j) j (rho K n j)) =
        ((List.finRange n).drop (a.1 + 2)).map (fun j => M (σ j) j (rho K n j)) := by
      apply List.map_congr_left; intro j hj
      have hj' := hs_off j (List.mem_append_right _ hj)
      simp [Equiv.Perm.mul_apply, hj']
    set P := (((List.finRange n).take a.1).map fun j => M (σ j) j (rho K n j)).prod
    set Q := (((List.finRange n).drop (a.1 + 2)).map fun j => M (σ j) j (rho K n j)).prod
    have hmid := two_col_cancel (K := K) hab (fun h => hab (σ.injective h)) hrho
    have hsa : s a = b := Equiv.swap_apply_left a b
    have hsb : s b = a := Equiv.swap_apply_right a b
    dsimp only [F, G]
    rw [hsign_s, Units.val_neg, neg_zsmul, neg_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← smul_sub, ← smul_sub]
    congr 1
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hpref_F1, hpref_F2, hpref_G2, hsuff_F1, hsuff_F2, hsuff_G2]
    simp only [Equiv.Perm.mul_apply, hsa, hsb]
    have hmid' : M (σ b) b (rho K n a) * M (σ a) a (rho K n b) -
        M (σ a) b (rho K n a) * M (σ b) a (rho K n b) =
      M (σ a) a (rho K n a) * M (σ b) b (rho K n b) -
        M (σ b) a (rho K n a) * M (σ a) b (rho K n b) := hmid.symm
    have hP : (List.map (fun j => M (σ j) j (rho K n j)) (List.take a.1 (List.finRange n))).prod = P := rfl
    have hQ : (List.map (fun j => M (σ j) j (rho K n j)) (List.drop (a.1 + 2) (List.finRange n))).prod = Q := rfl
    rw [hP, hQ, ← sub_mul, ← sub_mul, ← mul_sub, ← mul_sub, hmid']
  exact smul_right_injective _ (two_ne_zero : (2 : K) ≠ 0) h2eq

/-- Every permutation in `S_n` is generated by adjacent transpositions. -/
private lemma perm_induction_adj_swap {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    (h1 : P 1)
    (hmul : ∀ π₁ π₂, P π₁ → P π₂ → P (π₁ * π₂))
    (hadj : ∀ (a : Fin n) (ha : a.1 + 1 < n), P (Equiv.swap a ⟨a.1 + 1, ha⟩)) :
    ∀ π : Equiv.Perm (Fin n), P π := by
  have hswap_lt : ∀ d (i j : Fin n), j.1 - i.1 = d → i.1 < j.1 → P (Equiv.swap i j) := by
    intro d
    induction d with
    | zero => intro i j hd hlt; omega
    | succ d ih =>
      intro i j hd hlt
      by_cases hd0 : d = 0
      · have ha : i.1 + 1 < n := by omega
        have hij : j = ⟨i.1 + 1, ha⟩ := by apply Fin.ext; dsimp; omega
        rw [hij]
        exact hadj i ha
      · set k : Fin n := ⟨j.1 - 1, by omega⟩
        have hik : i.1 < k.1 := by dsimp [k]; omega
        have hkd : k.1 - i.1 = d := by dsimp [k]; omega
        have hk1 : k.1 + 1 < n := by dsimp [k]; omega
        have hkj : j = ⟨k.1 + 1, hk1⟩ := by apply Fin.ext; dsimp [k]; omega
        have hp1 : P (Equiv.swap i k) := ih i k hkd hik
        have hp2 : P (Equiv.swap k j) := by rw [hkj]; exact hadj k hk1
        have hconj : Equiv.swap i j = Equiv.swap k j * Equiv.swap i k * Equiv.swap k j := by
          ext x
          have hik' : i ≠ k := Fin.ne_of_lt hik
          have hij' : i ≠ j := Fin.ne_of_lt hlt
          have hkj' : k ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
          by_cases hxi : x = i
          · subst hxi
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik' hij',
              Equiv.swap_apply_left, Equiv.swap_apply_right]
          · by_cases hxj : x = j
            · subst hxj
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik' hij',
                Equiv.swap_apply_left, Equiv.swap_apply_right]
            · by_cases hxk : x = k
              · subst hxk
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hik') hkj',
                  Equiv.swap_apply_of_ne_of_ne (Ne.symm hij') hkj'.symm,
                  Equiv.swap_apply_left, Equiv.swap_apply_right]
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hxi, hxj, hxk]
        rw [hconj]
        exact hmul _ _ (hmul _ _ hp2 hp1) hp2
  intro π
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact h1
  | swap_mul f x y hxy hf =>
    apply hmul _ _ _ hf
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hswap_lt (y.1 - x.1) x y rfl hlt
    · rw [Equiv.swap_comm]
      exact hswap_lt (x.1 - y.1) y x rfl hgt

private lemma permAut_capelliDet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permAut (K := K) π (capelliDet K n) = capelliDet K n := by
  refine perm_induction_adj_swap
    (fun π => permAut (K := K) π (capelliDet K n) = capelliDet K n) ?_ ?_ ?_ π
  · rw [permAut_one]; rfl
  · intro π₁ π₂ h1 h2
    rw [permAut_mul, AlgHom.comp_apply, h2, h1]
  · intro a ha
    exact permAut_adj_swap_capelliDet a ha

/-- Expansion of an ordered product `∏_{x ∈ L} (A x + c x • 1)` into a sum over subsets of `L`
(for nodup lists `L`). -/
private lemma list_prod_add_smul_one {α R : Type*} [DecidableEq α] [Ring R] [Algebra K R]
    (L : List α) (hL : L.Nodup) (A : α → R) (c : α → K) :
    (L.map fun x => A x + algebraMap K R (c x)).prod =
      ∑ Rset ∈ L.toFinset.powerset,
        (∏ x ∈ L.toFinset \ Rset, c x) • ((L.filter (· ∈ Rset)).map A).prod := by
  induction L with
  | nil =>
    simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hL
    rcases hL with ⟨hnotmem, htl⟩
    have hnotmem' : hd ∉ tl.toFinset := by simpa using hnotmem
    simp only [List.map_cons, List.prod_cons, ih htl]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    -- Split powerset of insert hd tl.toFinset into subsets containing hd and not containing hd
    have hpow : (List.toFinset (hd :: tl)).powerset =
        tl.toFinset.powerset ∪ (tl.toFinset.powerset.image (insert hd)) := by
      simp [List.toFinset_cons, Finset.powerset_insert]
    have hdisj : Disjoint tl.toFinset.powerset (tl.toFinset.powerset.image (insert hd)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_image] at hs2
      rcases hs2 with ⟨t, _, rfl⟩
      rw [Finset.mem_powerset] at hs1
      exact hnotmem' (hs1 (Finset.mem_insert_self hd t))
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_comm]
      congr 1
      · -- Subsets not containing hd: multiply by algebraMap (c hd)
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_powerset] at hs
        have hhd_not_s : hd ∉ s := fun h => hnotmem' (hs h)
        have hsdiff : (hd :: tl).toFinset \ s = insert hd (tl.toFinset \ s) := by
          ext x; simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxs⟩
          · rintro (rfl | ⟨hx, hxs⟩)
            · exact ⟨Or.inl rfl, hhd_not_s⟩
            · exact ⟨Or.inr hx, hxs⟩
        rw [hsdiff, Finset.prod_insert (by simp [hnotmem']), mul_smul, ← Algebra.smul_def]
        congr 2
        simp [List.filter_cons, hhd_not_s]
      · -- Subsets insert hd s: multiply on left by A hd
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_powerset] at hs
        have hhd_not_s : hd ∉ s := fun h => hnotmem' (hs h)
        have hsdiff : (hd :: tl).toFinset \ insert hd s = tl.toFinset \ s := by
          ext x; simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnot⟩
            · exact False.elim (hnot (Or.inl rfl))
            · exact ⟨hx, fun hxs => hnot (Or.inr hxs)⟩
          · rintro ⟨hx, hxs⟩
            refine ⟨Or.inr hx, ?_⟩
            rintro (rfl | h)
            · exact hnotmem' hx
            · exact hxs h
        rw [hsdiff, Algebra.mul_smul_comm]
        congr 1
        have hfilt : (hd :: tl).filter (· ∈ insert hd s) = hd :: tl.filter (· ∈ s) := by
          simp only [List.filter_cons, Finset.mem_insert_self, decide_true, ↓reduceIte]
          congr 1
          apply List.filter_congr
          intro x hx
          have hne : x ≠ hd := fun h => hnotmem (h ▸ hx)
          simp [hne]
        rw [hfilt, List.map_cons, List.prod_cons]
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
      have h1 : hd ∉ s₁ := fun hmem => hnotmem' (hs₁ hmem)
      have h2 : hd ∉ s₂ := fun hmem => hnotmem' (hs₂ hmem)
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_insert] at hx
      by_cases hxh : x = hd
      · subst hxh; simp [h1, h2]
      · simpa [hxh] using hx

/-- Counting permutations `π ∈ S_n` with `π(R) = S` and a given induced bijection `Fin k ≃ S`. -/
private lemma pbwSymmetrize_principalMinorPoly {n : ℕ} (S : Finset (Fin n)) :
    pbwSymmetrize K n (principalMinorPoly K S) =
      (1 / (S.card.factorial : K)) •
        ∑ τ : Fin S.card ≃ S,
          ∑ σ : Equiv.Perm S,
            (Equiv.Perm.sign σ : ℤ) •
              ((List.finRange S.card).map fun r => uE (K := K) (σ (τ r)).1 (τ r).1).prod := by
  classical
  set k := S.card
  -- Expand principalMinorPoly K S as sum over σ : Equiv.Perm S of sign σ • monomial d_σ 1
  let dOf : Equiv.Perm S → (Fin n × Fin n) →₀ ℕ := fun σ =>
    ∑ j : S, Finsupp.single ((σ j).1, j.1) 1
  have hdet : principalMinorPoly K S =
      ∑ σ : Equiv.Perm S, (Equiv.Perm.sign σ : ℤ) • MvPolynomial.monomial (dOf σ) (1 : K) := by
    simp only [principalMinorPoly, Matrix.det_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [dOf, MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MvPolynomial.X]
  rw [hdet, map_sum]
  simp only [map_zsmul]
  -- Swap sums on RHS
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum, smul_comm]
  congr 1
  -- Compute pbwSymmetrize on monomial (dOf σ) 1
  have hpbw_mon : pbwSymmetrize K n (MvPolynomial.monomial (dOf σ) (1 : K)) =
      pbwMonomial K n (dOf σ) := by
    simp only [pbwSymmetrize, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, one_smul]
  rw [hpbw_mon]
  -- Compute multiDegree (dOf σ) = k and multiFactorial (dOf σ) = 1
  have hdOf_apply : ∀ p : Fin n × Fin n, dOf σ p =
      if hp : p.2 ∈ S then if (σ ⟨p.2, hp⟩).1 = p.1 then 1 else 0 else 0 := by
    intro ⟨a, b⟩
    simp only [dOf, Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hb : b ∈ S
    · rw [dif_pos hb]
      rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp [Prod.mk.injEq, eq_comm]
      · intro j _ hj
        have hne : j.1 ≠ b := fun h => hj (Subtype.ext h)
        simp [Prod.mk.injEq, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dif_neg hb]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 ≠ b := fun h => hb (h ▸ j.2)
      simp [Prod.mk.injEq, hne]
  have hdeg : multiDegree (dOf σ) = k := by
    simp only [multiDegree, dOf]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.finset_sum_apply]
    rw [Finset.sum_comm]
    simp [k]
  have hfact : multiFactorial (dOf σ) = 1 := by
    simp only [multiFactorial]
    refine Finset.prod_eq_one fun p hp => ?_
    have hval := hdOf_apply p
    split_ifs at hval <;> simp_all
  dsimp only [pbwMonomial]
  generalize hdeg' : multiDegree (dOf σ) = m
  have hmk : m = k := hdeg'.symm.trans hdeg
  subst hmk
  rw [hfact, Nat.cast_one]
  congr 1
  -- Bijection between {f : Fin k → Fin n × Fin n | tupleMultiIndex f = dOf σ} and (Fin k ≃ S)
  refine Finset.sum_bij (fun (f : Fin k → Fin n × Fin n) hf => ?_) ?_ ?_ ?_ ?_
  · -- Construct τ : Fin k ≃ S from f
    have hmem : ∀ r : Fin k, (f r).2 ∈ S ∧ (σ ⟨(f r).2, by
        have h1 : 1 ≤ dOf σ (f r) := by
          rw [← (Finset.mem_filter.mp hf).2]
          simp only [tupleMultiIndex, Finsupp.finset_sum_apply]
          exact Finset.single_le_sum (f := fun s => Finsupp.single (f s) 1 (f r))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) |>.trans_eq' (by simp)
        have hv := hdOf_apply (f r)
        by_contra hnot
        rw [dif_neg hnot] at hv
        omega⟩).1 = (f r).1 := by
      intro r
      have h1 : 1 ≤ dOf σ (f r) := by
        rw [← (Finset.mem_filter.mp hf).2]
        simp only [tupleMultiIndex, Finsupp.finset_sum_apply]
        exact Finset.single_le_sum (f := fun s => Finsupp.single (f s) 1 (f r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) |>.trans_eq' (by simp)
      have hv := hdOf_apply (f r)
      by_cases hb : (f r).2 ∈ S
      · refine ⟨hb, ?_⟩
        rw [dif_pos hb] at hv
        by_contra hne
        rw [if_neg hne] at hv
        omega
      · rw [dif_neg hb] at hv; omega
    let g : Fin k → S := fun r => ⟨(f r).2, (hmem r).1⟩
    have hginj : Function.Injective g := by
      intro r₁ r₂ hEq
      have hf_eq : f r₁ = f r₂ := by
        apply Prod.ext
        · have h1 := (hmem r₁).2
          have h2 := (hmem r₂).2
          have hsub : (⟨(f r₁).2, (hmem r₁).1⟩ : S) = ⟨(f r₂).2, (hmem r₂).1⟩ := hEq
          rw [← h1, ← h2, hsub]
        · exact congrArg Subtype.val hEq
      by_contra hne
      have hle2 : 2 ≤ tupleMultiIndex f (f r₁) := by
        simp only [tupleMultiIndex, Finsupp.finset_sum_apply]
        have hsub : ({r₁, r₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun r => Finsupp.single (f r) 1 (f r₁)) hsub
        rw [Finset.sum_pair hne] at hsum
        simpa [hf_eq] using hsum
      have heq1 : tupleMultiIndex f (f r₁) = 1 := by
        rw [(Finset.mem_filter.mp hf).2, hdOf_apply (f r₁), dif_pos (hmem r₁).1, if_pos (hmem r₁).2]
      omega
    exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
      ⟨hginj, by simp [k]⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro f₁ hf₁ f₂ hf₂ hEq
    funext r
    have hr : (f₁ r).2 = (f₂ r).2 := by
      have := congrArg (fun e : Fin k ≃ S => (e r).1) hEq
      simpa using this
    have hmem1 : ∀ (f : Fin k → Fin n × Fin n),
        f ∈ (Finset.univ.filter fun f => tupleMultiIndex f = dOf σ) →
        ∀ r, ∃ h : (f r).2 ∈ S, (σ ⟨(f r).2, h⟩).1 = (f r).1 := by
      intro f hf r
      have h1 : 1 ≤ dOf σ (f r) := by
        rw [← (Finset.mem_filter.mp hf).2]
        simp only [tupleMultiIndex, Finsupp.finset_sum_apply]
        exact Finset.single_le_sum (f := fun s => Finsupp.single (f s) 1 (f r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) |>.trans_eq' (by simp)
      have hv := hdOf_apply (f r)
      by_cases hb : (f r).2 ∈ S
      · refine ⟨hb, ?_⟩
        rw [dif_pos hb] at hv
        by_contra hne; rw [if_neg hne] at hv; omega
      · rw [dif_neg hb] at hv; omega
    obtain ⟨hb1, ha1⟩ := hmem1 f₁ hf₁ r
    obtain ⟨hb2, ha2⟩ := hmem1 f₂ hf₂ r
    apply Prod.ext _ hr
    rw [← ha1, ← ha2]
    congr 2
    exact Subtype.ext hr
  · intro τ _
    let f : Fin k → Fin n × Fin n := fun r => ((σ (τ r)).1, (τ r).1)
    refine ⟨f, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext p
      simp only [tupleMultiIndex, dOf, f]
      exact (Equiv.sum_comp τ (fun j : S => Finsupp.single ((σ j).1, j.1) 1)) ▸ rfl
    · ext r; rfl
  · intro f hf
    congr 1
    apply List.map_congr_left
    intro r _
    have h1 : 1 ≤ dOf σ (f r) := by
      rw [← (Finset.mem_filter.mp hf).2]
      simp only [tupleMultiIndex, Finsupp.finset_sum_apply]
      exact Finset.single_le_sum (f := fun s => Finsupp.single (f s) 1 (f r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) |>.trans_eq' (by simp)
    have hv := hdOf_apply (f r)
    have hb : (f r).2 ∈ S := by
      by_contra hnot; rw [dif_neg hnot] at hv; omega
    have ha : (σ ⟨(f r).2, hb⟩).1 = (f r).1 := by
      rw [dif_pos hb] at hv
      by_contra hne; rw [if_neg hne] at hv; omega
    simp [ha]

/-- Part A: The Capelli determinant equals the PBW symmetrization of `targetPoly K n`. -/
theorem capelliDet_eq_pbwSymmetrize_targetPoly (n : ℕ) :
    capelliDet K n = pbwSymmetrize K n (targetPoly K n) := by
  classical
  have hnfact : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  -- Step 1: Average permAut π (capelliDet K n) over all π ∈ S_n
  have havg : capelliDet K n =
      (1 / (n.factorial : K)) • ∑ π : Equiv.Perm (Fin n), permAut (K := K) π (capelliDet K n) := by
    have hsum : ∑ π : Equiv.Perm (Fin n), permAut (K := K) π (capelliDet K n) =
        (n.factorial : K) • capelliDet K n := by
      calc ∑ π : Equiv.Perm (Fin n), permAut (K := K) π (capelliDet K n)
          = ∑ _π : Equiv.Perm (Fin n), capelliDet K n :=
            Finset.sum_congr rfl fun π _ => permAut_capelliDet π
        _ = (Fintype.card (Equiv.Perm (Fin n))) • capelliDet K n := by simp
        _ = (n.factorial : K) • capelliDet K n := by
            rw [Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, one_div, inv_mul_cancel₀ hnfact, one_smul]
  rw [havg]
  -- Step 2: Expand each permAut π (capelliDet K n) by conjugating σ by π and expanding the product
  have hperm_expand : ∀ π : Equiv.Perm (Fin n),
      permAut (K := K) π (capelliDet K n) =
        ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ r ∈ Finset.univ \ R, rho K n r) •
            ∑ σ : Equiv.Perm (R.image π : Finset (Fin n)),
              (Equiv.Perm.sign σ : ℤ) •
                (((List.finRange n).filter (· ∈ R)).map fun r =>
                  uE (K := K) (Equiv.Perm.ofSubtype σ (π r)) (π r)).prod := by
    intro π
    -- First rewrite permAut π (capelliDet K n) by conjugating σ by π
    have hconj : permAut (K := K) π (capelliDet K n) =
        ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℤ) •
            ((List.finRange n).map fun r =>
              uE (K := K) (σ (π r)) (π r) +
                algebraMap K _ (if σ (π r) = π r then rho K n r else 0)).prod := by
      simp only [capelliDet, colDet, map_sum, map_zsmul, map_list_prod, List.map_map]
      rw [← Equiv.sum_comp (Equiv.mulRight π |>.trans (Equiv.mulLeft π⁻¹))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsign : Equiv.Perm.sign (π⁻¹ * (σ * π)) = Equiv.Perm.sign σ := by
        calc Equiv.Perm.sign (π⁻¹ * (σ * π))
            = Equiv.Perm.sign π⁻¹ * (Equiv.Perm.sign σ * Equiv.Perm.sign π) := by simp [map_mul]
          _ = Equiv.Perm.sign σ * (Equiv.Perm.sign π⁻¹ * Equiv.Perm.sign π) := by
              rw [mul_comm (Equiv.Perm.sign σ), ← mul_assoc, mul_comm (Equiv.Perm.sign π⁻¹ * _)]
          _ = Equiv.Perm.sign σ := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      change (Equiv.Perm.sign (π⁻¹ * (σ * π)) : ℤ) • _ = _
      rw [hsign]
      congr 1; congr 1
      apply List.map_congr_left
      intro r _
      change permAut π (capelliMatrix K n ((π⁻¹ * (σ * π)) r) r) = _
      simp only [capelliMatrix, Matrix.of_apply, map_add, permAut_uE, uE]
      have h1 : π ((π⁻¹ * (σ * π)) r) = σ (π r) := by simp [Equiv.Perm.mul_apply]
      rw [h1]
      congr 1
      have hiff : (π⁻¹ * (σ * π)) r = r ↔ σ (π r) = π r := by
        constructor
        · intro h; rw [← h1, h]
        · intro h; apply π.injective; rw [h1, h]
      by_cases h : (π⁻¹ * (σ * π)) r = r
      · rw [if_pos h, if_pos (hiff.mp h), h, AlgHom.commutes]; rfl
      · rw [if_neg h, if_neg (mt hiff.mpr h), map_zero, map_zero]
    rw [hconj]
    -- Expand each list product over subsets R ⊆ Finset.univ
    have hfinRange_toFinset : (List.finRange n).toFinset = Finset.univ := by
      ext x; simp
    have hprod_exp : ∀ σ : Equiv.Perm (Fin n),
        ((List.finRange n).map fun r =>
            uE (K := K) (σ (π r)) (π r) +
              algebraMap K _ (if σ (π r) = π r then rho K n r else 0)).prod =
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
            (∏ r ∈ Finset.univ \ R, (if σ (π r) = π r then rho K n r else 0)) •
              (((List.finRange n).filter (· ∈ R)).map fun r => uE (K := K) (σ (π r)) (π r)).prod := by
      intro σ
      have h := list_prod_add_smul_one (K := K) (List.finRange n) (List.nodup_finRange n)
        (fun r => uE (K := K) (σ (π r)) (π r))
        (fun r => if σ (π r) = π r then rho K n r else 0)
      simpa [hfinRange_toFinset] using h
    simp_rw [hprod_exp, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    -- Only permutations σ fixing (R.image π)ᶜ contribute
    have hkill : ∀ σ : Equiv.Perm (Fin n),
        (∏ r ∈ Finset.univ \ R, (if σ (π r) = π r then rho K n r else 0)) •
            (((List.finRange n).filter (· ∈ R)).map fun r => uE (K := K) (σ (π r)) (π r)).prod =
          if ∀ r ∈ Finset.univ \ R, σ (π r) = π r then
            (∏ r ∈ Finset.univ \ R, rho K n r) •
              (((List.finRange n).filter (· ∈ R)).map fun r => uE (K := K) (σ (π r)) (π r)).prod
          else 0 := by
      intro σ
      split_ifs with hfix
      · congr 1
        refine Finset.prod_congr rfl fun r hr => if_pos (hfix r hr)
      · push_neg at hfix
        rcases hfix with ⟨r, hr, hne⟩
        have hzero : ∏ x ∈ Finset.univ \ R, (if σ (π x) = π x then rho K n x else 0) = 0 :=
          Finset.prod_eq_zero hr (if_neg hne)
        rw [hzero, zero_smul]
    simp_rw [hkill]
    have hsmul_ite : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
            (if ∀ r ∈ Finset.univ \ R, σ (π r) = π r then
              (∏ r ∈ Finset.univ \ R, rho K n r) •
                (((List.finRange n).filter (· ∈ R)).map fun r => uE (K := K) (σ (π r)) (π r)).prod
            else 0) =
          if ∀ r ∈ Finset.univ \ R, σ (π r) = π r then
            (Equiv.Perm.sign σ : ℤ) • (∏ r ∈ Finset.univ \ R, rho K n r) •
              (((List.finRange n).filter (· ∈ R)).map fun r => uE (K := K) (σ (π r)) (π r)).prod
          else 0 := fun σ => by
      by_cases h : ∀ r ∈ Finset.univ \ R, σ (π r) = π r
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, smul_zero]
    simp_rw [hsmul_ite]
    rw [← Finset.sum_filter]
    -- Bijection between {σ | ∀ r ∉ R, σ (π r) = π r} and Equiv.Perm (R.image π)
    have hπinv : ∀ z : Fin n, π (π⁻¹ z) = z := fun z => π.apply_symm_apply z
    have hfix_iff : ∀ (σ : Equiv.Perm (Fin n)), (∀ r ∈ Finset.univ \ R, σ (π r) = π r) →
        ∀ x : Fin n, σ x ∈ (R.image π : Finset (Fin n)) ↔ x ∈ (R.image π : Finset (Fin n)) := by
      intro σ hfix x
      have hnot_fix : ∀ y : Fin n, y ∉ R.image π → σ y = y := by
        intro y hy
        have hpre : π⁻¹ y ∈ Finset.univ \ R := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hR
          have hmem : π (π⁻¹ y) ∈ R.image π := Finset.mem_image_of_mem π hR
          rw [hπinv] at hmem
          exact hy hmem
        have h := hfix (π⁻¹ y) hpre
        rwa [hπinv] at h
      constructor
      · intro hsx
        by_contra hx
        rw [hnot_fix x hx] at hsx
        exact hx hsx
      · intro hx
        by_contra hsx
        have h1 := hnot_fix (σ x) hsx
        have h2 : σ x = x := σ.injective h1
        rw [h2] at hsx
        exact hsx hx
    refine Finset.sum_bij (fun σ hσ => Equiv.Perm.subtypePerm σ (hfix_iff σ (Finset.mem_filter.mp hσ).2))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ hEq
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ R.image π
      · have hval := congrArg (fun e : Equiv.Perm (R.image π : Finset (Fin n)) => (e ⟨x, hx⟩).1) hEq
        simpa using hval
      · have hpre : π⁻¹ x ∈ Finset.univ \ R := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hR
          have hmem : π (π⁻¹ x) ∈ R.image π := Finset.mem_image_of_mem π hR
          rw [hπinv] at hmem
          exact hx hmem
        have h1 := (Finset.mem_filter.mp hσ₁).2 (π⁻¹ x) hpre
        have h2 := (Finset.mem_filter.mp hσ₂).2 (π⁻¹ x) hpre
        rw [hπinv] at h1 h2
        rw [h1, h2]
    · intro τ _
      refine ⟨Equiv.Perm.ofSubtype τ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun r hr => ?_⟩
        have hnot : π r ∉ R.image π := by
          intro him
          rw [Finset.mem_image] at him
          rcases him with ⟨r', hr', heq⟩
          have : r' = r := π.injective heq
          subst this
          exact (Finset.mem_sdiff.mp hr).2 hr'
        exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hnot
      · apply Equiv.ext; rintro ⟨x, hx⟩
        apply Subtype.ext
        simp [Equiv.Perm.ofSubtype_apply_of_mem]
    · intro σ hσ
      have hof : Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm σ (hfix_iff σ (Finset.mem_filter.mp hσ).2)) = σ := by
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ R.image π
        · simp [Equiv.Perm.ofSubtype_apply_of_mem, hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          have hpre : π⁻¹ x ∈ Finset.univ \ R := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
            intro hR
            have hmem : π (π⁻¹ x) ∈ R.image π := Finset.mem_image_of_mem π hR
            rw [hπinv] at hmem
            exact hx hmem
          have hfx := (Finset.mem_filter.mp hσ).2 (π⁻¹ x) hpre
          rw [hπinv] at hfx
          exact hfx.symm
      rw [smul_comm, ← Equiv.Perm.sign_ofSubtype, hof]
  simp_rw [hperm_expand]
  rw [Finset.sum_comm]
  -- Group by R.card = k and S = R.image π
  -- For each fixed R (of size k), split sum over π by S = R.image π (with S.card = k)
  have hgroup_R : ∀ R ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ π : Equiv.Perm (Fin n),
        (∏ r ∈ Finset.univ \ R, rho K n r) •
          ∑ σ : Equiv.Perm (R.image π : Finset (Fin n)),
            (Equiv.Perm.sign σ : ℤ) •
              (((List.finRange n).filter (· ∈ R)).map fun r =>
                uE (K := K) (Equiv.Perm.ofSubtype σ (π r)) (π r)).prod =
      (∏ r ∈ Finset.univ \ R, rho K n r) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard R.card,
          ((n - R.card).factorial * R.card.factorial : K) •
            pbwSymmetrize K n (principalMinorPoly K S) := by
    intro R _
    rw [← Finset.smul_sum]
    congr 1
    -- Partition π ∈ Equiv.Perm (Fin n) by S = R.image π
    have hpart : ∑ π : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (R.image π : Finset (Fin n)),
          (Equiv.Perm.sign σ : ℤ) •
            (((List.finRange n).filter (· ∈ R)).map fun r =>
              uE (K := K) (Equiv.Perm.ofSubtype σ (π r)) (π r)).prod =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard R.card,
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => R.image π = S),
          ∑ σ : Equiv.Perm S,
            (Equiv.Perm.sign σ : ℤ) •
              (((List.finRange n).filter (· ∈ R)).map fun r =>
                uE (K := K) (Equiv.Perm.ofSubtype σ (π r)) (π r)).prod := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => R.image π)
        (t := (Finset.univ : Finset (Fin n)).powersetCard R.card)]
      · refine Finset.sum_congr rfl fun S _ => ?_
        refine Finset.sum_congr rfl fun π hπ => ?_
        have hEq : R.image π = S := (Finset.mem_filter.mp hπ).2
        subst hEq
        rfl
      · intro π _
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_image_of_injective R π.injective⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = R.card := (Finset.mem_powersetCard.mp hS).2
    -- Relate the filtered finRange to Fin R.card via orderIsoOfFin
    let eR : Fin R.card ≃o R := R.orderIsoOfFin rfl
    have hfilt_eq : (List.finRange n).filter (· ∈ R) =
        (List.finRange R.card).map (fun r => (eR r).1) := by
      apply List.Perm.eq_of_pairwise (le := fun a b : Fin n => a < b)
        (fun a b _ _ hab hba => (lt_asymm hab hba).elim)
      · exact (List.pairwise_lt_finRange n).filter _
      · exact (List.pairwise_lt_finRange R.card).map _ (fun a b hab => eR.strictMono hab)
      · have hnd1 : ((List.finRange n).filter (· ∈ R)).Nodup :=
          (List.nodup_finRange n).filter _
        have hnd2 : ((List.finRange R.card).map (fun r => (eR r).1)).Nodup :=
          (List.nodup_finRange R.card).map (fun a b h => eR.injective (Subtype.ext h))
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
        constructor
        · intro hx; exact ⟨eR.symm ⟨x, hx⟩, by simp⟩
        · rintro ⟨r, rfl⟩; exact (eR r).2
    -- Bijection between {π | R.image π = S} and (Fin S.card ≃ S) × Equiv.Perm (Finset.univ \ R : Finset (Fin n))?
    -- Actually (Fin R.card ≃ S) × ((Finset.univ \ R) ≃ (Finset.univ \ S))!
    let eCard : Fin S.card ≃ Fin R.card := finCongr hcard
    have hbijection : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => R.image π = S),
        ∑ σ : Equiv.Perm S,
          (Equiv.Perm.sign σ : ℤ) •
            (((List.finRange n).filter (· ∈ R)).map fun r =>
              uE (K := K) (Equiv.Perm.ofSubtype σ (π r)) (π r)).prod =
      ∑ p : (Fin S.card ≃ S) × ((Finset.univ \ R : Finset (Fin n)) ≃ (Finset.univ \ S : Finset (Fin n))),
        ∑ σ : Equiv.Perm S,
          (Equiv.Perm.sign σ : ℤ) •
            ((List.finRange S.card).map fun r => uE (K := K) (σ (p.1 r)).1 (p.1 r).1).prod := by
      refine Finset.sum_bij (fun π hπ => ?_) ?_ ?_ ?_ ?_
      · have hRS : R.image π = S := (Finset.mem_filter.mp hπ).2
        let f1 : Fin S.card → S := fun r =>
          ⟨π (eR (eCard r)).1, hRS.subset (Finset.mem_image_of_mem π (eR (eCard r)).2)⟩
        have hf1_inj : Function.Injective f1 := fun a b h =>
          eCard.injective (eR.injective (Subtype.ext (π.injective (congrArg Subtype.val h))))
        let eq1 : Fin S.card ≃ S := Equiv.ofBijective f1
          ((Fintype.bijective_iff_injective_and_card f1).2 ⟨hf1_inj, by simp⟩)
        let f2 : (Finset.univ \ R : Finset (Fin n)) → (Finset.univ \ S : Finset (Fin n)) := fun x =>
          ⟨π x.1, by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
            intro hmem
            rw [← hRS, Finset.mem_image] at hmem
            rcases hmem with ⟨y, hy, hyx⟩
            have := π.injective hyx
            subst this
            exact (Finset.mem_sdiff.mp x.2).2 hy⟩
        have hf2_inj : Function.Injective f2 := fun a b h =>
          Subtype.ext (π.injective (congrArg Subtype.val h))
        have hcard_diff : Fintype.card (Finset.univ \ R : Finset (Fin n)) =
            Fintype.card (Finset.univ \ S : Finset (Fin n)) := by
          simp [Finset.card_sdiff, hcard]
        let eq2 := Equiv.ofBijective f2 ((Fintype.bijective_iff_injective_and_card f2).2
          ⟨hf2_inj, hcard_diff⟩)
        exact (eq1, eq2)
      · intro _ _; exact Finset.mem_univ _
      · intro π₁ hπ₁ π₂ hπ₂ hEq
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ R
        · have h1x := congrArg (fun e : Fin S.card ≃ S => (e (eCard.symm (eR.symm ⟨x, hx⟩))).1) h1
          simpa using h1x
        · have hx' : x ∈ Finset.univ \ R := by simp [hx]
          have h2x := congrArg (fun e : (Finset.univ \ R : Finset (Fin n)) ≃ (Finset.univ \ S : Finset (Fin n)) =>
            (e ⟨x, hx'⟩).1) h2
          simpa using h2x
      · rintro ⟨eq1, eq2⟩ _
        let g : Fin n → Fin n := fun x =>
          if hx : x ∈ R then (eq1 (eCard.symm (eR.symm ⟨x, hx⟩))).1
          else (eq2 ⟨x, by simp [hx]⟩).1
        have hg_inj : Function.Injective g := by
          intro x y hxy
          by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
          · simp only [g, dif_pos hx, dif_pos hy] at hxy
            have := eq1.injective (Subtype.ext hxy)
            have := eCard.symm.injective this
            have := eR.symm.injective this
            exact congrArg Subtype.val this
          · simp only [g, dif_pos hx, dif_neg hy] at hxy
            have h1 := (eq1 (eCard.symm (eR.symm ⟨x, hx⟩))).2
            have h2 := (Finset.mem_sdiff.mp (eq2 ⟨y, by simp [hy]⟩).2).2
            exact False.elim (h2 (hxy ▸ h1))
          · simp only [g, dif_neg hx, dif_pos hy] at hxy
            have h1 := (eq1 (eCard.symm (eR.symm ⟨y, hy⟩))).2
            have h2 := (Finset.mem_sdiff.mp (eq2 ⟨x, by simp [hx]⟩).2).2
            exact False.elim (h2 (hxy.symm ▸ h1))
          · simp only [g, dif_neg hx, dif_neg hy] at hxy
            have := eq2.injective (Subtype.ext hxy)
            exact congrArg Subtype.val this
        let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        refine ⟨π, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            change g x ∈ S
            simp only [g, dif_pos hx]
            exact (eq1 _).2
          · intro hy
            let r := eR (eCard (eq1.symm ⟨y, hy⟩))
            refine ⟨r.1, r.2, ?_⟩
            change g r.1 = y
            simp [g, r, r.2]
        · apply Prod.ext
          · apply Equiv.ext; intro r
            apply Subtype.ext
            show g (eR (eCard r)).1 = (eq1 r).1
            simp only [g, (eR (eCard r)).2, ↓reduceDIte, Subtype.eta, OrderIso.symm_apply_apply,
              Equiv.symm_apply_apply]
          · apply Equiv.ext; intro ⟨x, hx⟩
            apply Subtype.ext
            have hnot : x ∉ R := (Finset.mem_sdiff.mp hx).2
            show g x = (eq2 ⟨x, hx⟩).1
            simp only [g, hnot, ↓reduceDIte]
      · intro π hπ
        have hRS : R.image π = S := (Finset.mem_filter.mp hπ).2
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1; congr 1
        have hmap1 : (((List.finRange n).filter (· ∈ R)).map fun r =>
            uE (K := K) (Equiv.Perm.ofSubtype σ (π r)) (π r)) =
            ((List.finRange R.card).map (fun r =>
              uE (K := K) (Equiv.Perm.ofSubtype σ (π (eR r).1)) (π (eR r).1))) := by
          rw [hfilt_eq, List.map_map]; rfl
        have hrange_eq : List.finRange R.card = (List.finRange S.card).map eCard := by
          apply List.ext_getElem
          · simp [hcard]
          · intro i h1 h2
            simp [eCard]
        have hmap2 : ((List.finRange R.card).map (fun r =>
              uE (K := K) (Equiv.Perm.ofSubtype σ (π (eR r).1)) (π (eR r).1))) =
            ((List.finRange S.card).map (fun r =>
              uE (K := K) (Equiv.Perm.ofSubtype σ (π (eR (eCard r)).1)) (π (eR (eCard r)).1))) := by
          rw [hrange_eq, List.map_map]; rfl
        refine (hmap1.trans hmap2).trans ?_
        apply List.map_congr_left
        intro r _
        have hmem : π (eR (eCard r)).1 ∈ S :=
          hRS.subset (Finset.mem_image_of_mem π (eR (eCard r)).2)
        have hof := Equiv.Perm.ofSubtype_apply_of_mem σ hmem
        congr 1
    rw [hbijection]
    -- The inner sum does not depend on the second component of the product!
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ]
    have hcard_eq2 : Fintype.card ((Finset.univ \ R : Finset (Fin n)) ≃ (Finset.univ \ S : Finset (Fin n))) =
        (n - R.card).factorial := by
      have h1 : Fintype.card (Finset.univ \ R : Finset (Fin n)) = n - R.card := by simp
      have h2 : Fintype.card (Finset.univ \ S : Finset (Fin n)) = n - R.card := by simp [hcard]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans h2.symm)), h1]
    rw [hcard_eq2, ← Nat.cast_smul_eq_nsmul K]
    -- Compare with pbwSymmetrize_principalMinorPoly
    rw [pbwSymmetrize_principalMinorPoly S, smul_smul]
    have hSfact : (S.card.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcoef : ((n - R.card).factorial : K) =
        ((n - R.card).factorial : K) * (R.card.factorial : K) * (1 / (S.card.factorial : K)) := by
      rw [hcard] at hSfact ⊢
      field_simp [hSfact]
    rw [← hcoef]
  -- Finish Part A by summing hgroup_R over R and grouping by k = R.card!
  have hsum_R : ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ r ∈ Finset.univ \ R, rho K n r) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard R.card,
          ((n - R.card).factorial * R.card.factorial : K) •
            pbwSymmetrize K n (principalMinorPoly K S) =
      (n.factorial : K) • pbwSymmetrize K n (targetPoly K n) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
      (fun R _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ R)))]
    simp only [targetPoly, map_sum, map_smul, matrixEsymm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun R => R.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext R; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hLHS_k : ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ r ∈ Finset.univ \ R, rho K n r) •
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard R.card,
            ((n - R.card).factorial * R.card.factorial : K) •
              pbwSymmetrize K n (principalMinorPoly K S) =
        (∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ r ∈ Finset.univ \ R, rho K n r) •
          (((n - k).factorial * k.factorial : K) •
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              pbwSymmetrize K n (principalMinorPoly K S)) := by
      have h1 : ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∏ r ∈ Finset.univ \ R, rho K n r) •
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard R.card,
              ((n - R.card).factorial * R.card.factorial : K) •
                pbwSymmetrize K n (principalMinorPoly K S) =
          (∏ r ∈ Finset.univ \ R, rho K n r) •
            (((n - k).factorial * k.factorial : K) •
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                pbwSymmetrize K n (principalMinorPoly K S)) := by
        intro R hR
        rw [(Finset.mem_powersetCard.mp hR).2, ← Finset.smul_sum]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
    -- Reindex R ↦ univ \ R to identify ∑_{R : |R|=k} ∏_{r ∉ R} ρ_r = esymmVec ρ (n - k)
    have hes : ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∏ r ∈ Finset.univ \ R, rho K n r = esymmVec (rho K n) (n - k) := by
      simp only [esymmVec]
      refine Finset.sum_bij (fun R _ => Finset.univ \ R) ?_ ?_ ?_ ?_
      · intro R hR
        rw [Finset.mem_powersetCard] at hR ⊢
        exact ⟨Finset.subset_univ _, by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR.2]⟩
      · intro R₁ _ R₂ _ hEq
        ext x
        have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        exact not_iff_not.mp hx
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        refine ⟨Finset.univ \ T, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT.2]
          omega
        · ext x; simp
      · intro _ _; rfl
    have hLHS_k' : ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard R.card,
          (∏ r ∈ Finset.univ \ R, rho K n r) •
            ((n - R.card).factorial * R.card.factorial : K) •
              pbwSymmetrize K n (principalMinorPoly K S) =
        (∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ r ∈ Finset.univ \ R, rho K n r) •
          (((n - k).factorial * k.factorial : K) •
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              pbwSymmetrize K n (principalMinorPoly K S)) := by
      rw [← hLHS_k]
      refine Finset.sum_congr rfl fun R _ => (Finset.smul_sum).symm
    rw [hLHS_k', hes, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_smul]
    congr 1
    have hchoose : (Nat.choose n k : K) * (k.factorial : K) * ((n - k).factorial : K) = (n.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hch_ne : (Nat.choose n k : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [← hchoose]
    field_simp [hch_ne]
  rw [Finset.sum_congr rfl hgroup_R, hsum_R, smul_smul, one_div, inv_mul_cancel₀ hnfact, one_smul]

end PartA

end PartA

namespace Stage2A
section Lemma2A

variable {K : Type u} [Field K] [CharZero K]

/-- Multi-index of the permutation monomial `∏_j X_{(σ j, j)}`. -/
noncomputable def permMonomial {k : ℕ} (σ : Equiv.Perm (Fin k)) : (Fin k × Fin k) →₀ ℕ :=
  ∑ j : Fin k, Finsupp.single (σ j, j) 1

private lemma permMonomial_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (p : Fin k × Fin k) :
    permMonomial σ p = if σ p.2 = p.1 then 1 else 0 := by
  classical
  rcases p with ⟨a, b⟩
  simp only [permMonomial, Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single b]
  · simp [Prod.mk.injEq, eq_comm]
  · intro j _ hj; simp [Prod.mk.injEq, hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma permMonomial_injective {k : ℕ} :
    Function.Injective (permMonomial (k := k)) := by
  intro σ₁ σ₂ h
  apply Equiv.ext; intro j
  have hv := congrArg (fun d => d (σ₁ j, j)) h
  simp only [permMonomial_apply, ↓reduceIte] at hv
  by_contra hne
  rw [if_neg (Ne.symm hne)] at hv
  exact one_ne_zero hv

private lemma multiFactorial_permMonomial {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    multiFactorial (permMonomial σ) = 1 := by
  simp only [multiFactorial]
  refine Finset.prod_eq_one fun p _ => ?_
  have hv := permMonomial_apply σ p
  split_ifs at hv <;> simp [hv]

private lemma commDet_eq_sum_monomial (k : ℕ) :
    commDet K k = ∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : K) • MvPolynomial.monomial (permMonomial σ) (1 : K) := by
  classical
  simp only [commDet, Matrix.det_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k × Fin k) K) =
      MvPolynomial.C (Equiv.Perm.sign σ : K) := by
    simp
  rw [hcast, ← MvPolynomial.smul_eq_C_mul]
  congr 1
  simp only [permMonomial, MvPolynomial.monomial_sum_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [MvPolynomial.X]

private lemma seriesPolyPair_commDet {k : ℕ} (F : MvPowerSeries (Fin k × Fin k) K) :
    seriesPolyPair F (commDet K k) =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : K) * MvPowerSeries.coeff (permMonomial σ) F := by
  classical
  have hcoeff : ∀ d, MvPolynomial.coeff d (commDet K k) =
      ∑ σ : Equiv.Perm (Fin k),
        if permMonomial σ = d then (Equiv.Perm.sign σ : K) else 0 := by
    intro d
    rw [commDet_eq_sum_monomial, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs <;> simp
  have hsupp : (commDet K k).support ⊆ Finset.univ.image (permMonomial (k := k)) := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, hcoeff] at hd
    by_contra hnot
    apply hd
    refine Finset.sum_eq_zero fun σ _ => if_neg fun heq => hnot ?_
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, heq⟩
  simp only [seriesPolyPair]
  rw [Finset.sum_subset hsupp]
  · rw [Finset.sum_image (fun a _ b _ h => permMonomial_injective h)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [multiFactorial_permMonomial, Nat.cast_one, mul_one, hcoeff]
    rw [Finset.sum_eq_single σ]
    · simp [mul_comm]
    · intro τ _ hne; exact if_neg (fun h => hne (permMonomial_injective h))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero, zero_mul]

private lemma polyPair_commDet {k : ℕ} (Q : MvPolynomial (Fin k × Fin k) K) :
    polyPair Q (commDet K k) =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : K) * MvPolynomial.coeff (permMonomial σ) Q := by
  simp only [polyPair, seriesPolyPair_commDet, MvPolynomial.coeff_coe]

private lemma polyPair_commDet_monomial {k : ℕ} (d : (Fin k × Fin k) →₀ ℕ) (c : K) :
    polyPair (MvPolynomial.monomial d c) (commDet K k) =
      ∑ σ : Equiv.Perm (Fin k),
        if d = permMonomial σ then (Equiv.Perm.sign σ : K) * c else 0 := by
  rw [polyPair_commDet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma polyPair_commDet_add {k : ℕ} (P Q : MvPolynomial (Fin k × Fin k) K) :
    polyPair (P + Q) (commDet K k) = polyPair P (commDet K k) + polyPair Q (commDet K k) := by
  simp only [polyPair_commDet, MvPolynomial.coeff_add, mul_add, Finset.sum_add_distrib]

private lemma polyPair_commDet_smul {k : ℕ} (c : K) (P : MvPolynomial (Fin k × Fin k) K) :
    polyPair (c • P) (commDet K k) = c * polyPair P (commDet K k) := by
  simp only [polyPair_commDet, MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

private lemma polyPair_commDet_sum {k : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin k × Fin k) K) :
    polyPair (∑ x ∈ s, f x) (commDet K k) = ∑ x ∈ s, polyPair (f x) (commDet K k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyPair_commDet]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyPair_commDet_add, ih]

/-- Lemma 2A: For any `m` and any `a : Fin m → ℕ` with `∑ r, a r = k`,
`⟨∏ r, e_{a r}(Y), det(Y)⟩ = k!`. -/
lemma polyPair_prod_matrixEsymm_commDet {k m : ℕ} (a : Fin m → ℕ) (ha : ∑ r : Fin m, a r = k) :
    polyPair (∏ r : Fin m, matrixEsymm K k (a r)) (commDet K k) = (k.factorial : K) := by
  classical
  -- Expand ∏ r, matrixEsymm K k (a r) as sum over tuples S : Fin m → Finset (Fin k) with |S r| = a r
  let Pset : Finset (Fin m → Finset (Fin k)) :=
    Fintype.piFinset fun r => (Finset.univ : Finset (Fin k)).powersetCard (a r)
  have hexp : ∏ r : Fin m, matrixEsymm K k (a r) =
      ∑ S ∈ Pset, ∏ r : Fin m, principalMinorPoly K (S r) := by
    simp only [matrixEsymm, Pset]
    rw [Finset.prod_univ_sum]
  rw [hexp, polyPair_commDet_sum]
  -- Evaluate polyPair (∏ r, principalMinorPoly K (S r)) (commDet K k) for each S ∈ Pset
  have hS_val : ∀ S ∈ Pset,
      polyPair (∏ r : Fin m, principalMinorPoly K (S r)) (commDet K k) =
        if Pairwise (fun r₁ r₂ => Disjoint (S r₁) (S r₂)) then
          ((∏ r : Fin m, (a r).factorial : ℕ) : K)
        else 0 := by
    intro S hS
    have hcard : ∀ r : Fin m, (S r).card = a r := fun r =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS r)).2
    -- Expand ∏ r, principalMinorPoly K (S r) as sum over σ : (r : Fin m) → Equiv.Perm (S r)
    have hminor : ∀ r : Fin m, principalMinorPoly K (S r) =
        ∑ τ : Equiv.Perm (S r),
          (Equiv.Perm.sign τ : K) •
            MvPolynomial.monomial (∑ j : S r, Finsupp.single ((τ j).1, j.1) 1) (1 : K) := by
      intro r
      simp only [principalMinorPoly, Matrix.det_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      have hcast : ((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin k × Fin k) K) =
          MvPolynomial.C (Equiv.Perm.sign τ : K) := by simp
      rw [hcast, ← MvPolynomial.smul_eq_C_mul]
      congr 1
      simp only [MvPolynomial.monomial_sum_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [MvPolynomial.X]
    have hprod_minor : ∏ r : Fin m, principalMinorPoly K (S r) =
        ∑ τ : (r : Fin m) → Equiv.Perm (S r),
          (∏ r : Fin m, (Equiv.Perm.sign (τ r) : K)) •
            MvPolynomial.monomial
              (∑ r : Fin m, ∑ j : S r, Finsupp.single ((τ r j).1, j.1) 1) (1 : K) := by
      simp_rw [hminor]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hprod_smul : ∀ (f : Fin m → K) (g : Fin m → MvPolynomial (Fin k × Fin k) K),
          ∏ r : Fin m, f r • g r = (∏ r : Fin m, f r) • ∏ r : Fin m, g r := by
        intro f g
        simp_rw [MvPolynomial.smul_eq_C_mul]
        rw [Finset.prod_mul_distrib, map_prod]
      rw [hprod_smul]
      congr 1
      simp [MvPolynomial.monomial_sum_one]
    rw [hprod_minor, polyPair_commDet_sum]
    split_ifs with hdisj
    · -- S is pairwise disjoint and ∑ |S r| = k, so Finset.biUnion univ S = univ
      have hunion : Finset.univ.biUnion S = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hdisj hne)]
        simp only [hcard, ha, Fintype.card_fin]
      -- Each τ : (r : Fin m) → Equiv.Perm (S r) glues to a permutation π : Equiv.Perm (Fin k)
      have hterm : ∀ τ : (r : Fin m) → Equiv.Perm (S r),
          polyPair ((∏ r : Fin m, (Equiv.Perm.sign (τ r) : K)) •
            MvPolynomial.monomial
              (∑ r : Fin m, ∑ j : S r, Finsupp.single ((τ r j).1, j.1) 1) (1 : K))
            (commDet K k) = 1 := by
        intro τ
        -- Build π = ∏ r, Equiv.Perm.ofSubtype (τ r) (wait: disjoint supports, so order doesn't matter!)
        have hex_r : ∀ j : Fin k, ∃! r : Fin m, j ∈ S r := by
          intro j
          have hj : j ∈ Finset.univ.biUnion S := hunion ▸ Finset.mem_univ j
          rw [Finset.mem_biUnion] at hj
          rcases hj with ⟨r, _, hjr⟩
          refine ⟨r, hjr, fun r' hjr' => ?_⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hjr' hjr
        let blockOf : Fin k → Fin m := fun j => (hex_r j).choose
        have hmem_block : ∀ j : Fin k, j ∈ S (blockOf j) := fun j => (hex_r j).choose_spec.1
        have hblock_eq : ∀ (r : Fin m) (j : Fin k), j ∈ S r → blockOf j = r := fun r j h =>
          ((hex_r j).choose_spec.2 r h).symm
        have htau_congr : ∀ {r₁ r₂ : Fin m} (_ : r₁ = r₂) (x : Fin k) (h1 : x ∈ S r₁) (h2 : x ∈ S r₂),
            (τ r₁ ⟨x, h1⟩).1 = (τ r₂ ⟨x, h2⟩).1 := by
          rintro r₁ r₂ rfl x h1 h2; rfl
        let fπ : Fin k → Fin k := fun j => (τ (blockOf j) ⟨j, hmem_block j⟩).1
        have hfπ_inj : Function.Injective fπ := by
          intro j₁ j₂ hEq
          have h1 : fπ j₁ ∈ S (blockOf j₁) := (τ (blockOf j₁) ⟨j₁, hmem_block j₁⟩).2
          have h2 : fπ j₂ ∈ S (blockOf j₂) := (τ (blockOf j₂) ⟨j₂, hmem_block j₂⟩).2
          have hbr : blockOf j₁ = blockOf j₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) h1 (hEq ▸ h2)
          have hval : (τ (blockOf j₁) ⟨j₁, hmem_block j₁⟩).1 =
              (τ (blockOf j₁) ⟨j₂, hbr ▸ hmem_block j₂⟩).1 :=
            hEq.trans (htau_congr hbr.symm j₂ (hmem_block j₂) (hbr ▸ hmem_block j₂))
          have hsub : (⟨j₁, hmem_block j₁⟩ : S (blockOf j₁)) =
              ⟨j₂, hbr ▸ hmem_block j₂⟩ :=
            (τ (blockOf j₁)).injective (Subtype.ext hval)
          exact congrArg Subtype.val hsub
        let π : Equiv.Perm (Fin k) := Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
        have hπ_apply : ∀ (r : Fin m) (j : S r), π j.1 = (τ r j).1 := by
          intro r j
          exact htau_congr (hblock_eq r j.1 j.2) j.1 (hmem_block j.1) j.2
        have hd_eq : (∑ r : Fin m, ∑ j : S r, Finsupp.single ((τ r j).1, j.1) 1) =
            permMonomial π := by
          ext ⟨x, y⟩
          rw [permMonomial_apply]
          simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
          rw [Finset.sum_eq_single (blockOf y)]
          · rw [Finset.sum_eq_single (⟨y, hmem_block y⟩ : S (blockOf y))]
            · have hpi : π y = (τ (blockOf y) ⟨y, hmem_block y⟩).1 :=
                hπ_apply (blockOf y) ⟨y, hmem_block y⟩
              simp [Prod.mk.injEq, hpi, eq_comm]
            · intro j _ hne
              have hy : j.1 ≠ y := fun h => hne (Subtype.ext h)
              simp [Prod.mk.injEq, hy]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro r _ hne
            refine Finset.sum_eq_zero fun j _ => ?_
            have hy : j.1 ≠ y := fun h => hne (hblock_eq r y (h ▸ j.2)).symm
            simp [Prod.mk.injEq, hy]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        -- Sign of π equals ∏ r, sign (τ r) because π = ∏ r, Equiv.Perm.ofSubtype (τ r)
        have hπ_prod : π = ((List.finRange m).map fun r => Equiv.Perm.ofSubtype (τ r)).prod := by
          -- Wait: prove for any list of pairwise disjoint blocks!
          have haux : ∀ (L : List (Fin m)), L.Nodup → ∀ (j : Fin k),
              ((L.map fun r => Equiv.Perm.ofSubtype (τ r)).prod) j =
                if blockOf j ∈ L then π j else j := by
            intro L hL
            induction L with
            | nil => intro j; simp
            | cons r tl ih =>
              rw [List.nodup_cons] at hL
              intro j
              simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hL.2]
              by_cases htl : blockOf j ∈ tl
              · rw [if_pos htl, if_pos (List.mem_cons_of_mem r htl)]
                have hne : blockOf j ≠ r := fun h => hL.1 (h ▸ htl)
                have hnot : π j ∉ S r := by
                  have hmem' : π j ∈ S (blockOf j) := by
                    have := hπ_apply (blockOf j) ⟨j, hmem_block j⟩
                    rw [this]; exact (τ (blockOf j) _).2
                  exact Finset.disjoint_left.mp (hdisj hne) hmem'
                exact Equiv.Perm.ofSubtype_apply_of_not_mem (τ r) hnot
              · rw [if_neg htl]
                by_cases hr : blockOf j = r
                · rw [if_pos (hr ▸ List.mem_cons_self ..)]
                  have hjr : j ∈ S r := hr ▸ hmem_block j
                  rw [Equiv.Perm.ofSubtype_apply_of_mem (τ r) hjr]
                  exact (hπ_apply r ⟨j, hjr⟩).symm
                · rw [if_neg (by simp [hr, htl])]
                  have hnot : j ∉ S r := fun h => hr (hblock_eq r j h)
                  exact Equiv.Perm.ofSubtype_apply_of_not_mem (τ r) hnot
          apply Equiv.ext; intro j
          have h := haux (List.finRange m) (List.nodup_finRange m) j
          simpa using h.symm
        have hsign_eq : Equiv.Perm.sign π = ∏ r : Fin m, Equiv.Perm.sign (τ r) := by
          rw [hπ_prod, map_list_prod, List.map_map]
          have h1 : ∀ r : Fin m, Equiv.Perm.sign (Equiv.Perm.ofSubtype (τ r)) =
              Equiv.Perm.sign (τ r) := fun r => Equiv.Perm.sign_ofSubtype (τ r)
          have h2 : ((List.finRange m).map (Equiv.Perm.sign ∘ fun r => Equiv.Perm.ofSubtype (τ r))).prod =
              ((List.finRange m).map (fun r => Equiv.Perm.sign (τ r))).prod := by
            congr 1; apply List.map_congr_left; intro r _; exact h1 r
          rw [h2]
          exact (Fin.prod_univ_def _).symm
        rw [polyPair_commDet_smul, polyPair_commDet_monomial, hd_eq]
        rw [Finset.sum_eq_single π]
        · simp only [↓reduceIte, mul_one]
          have hcast_prod : (∏ r : Fin m, (Equiv.Perm.sign (τ r) : K)) = (Equiv.Perm.sign π : K) := by
            rw [hsign_eq]
            have h1 : ((∏ r : Fin m, Equiv.Perm.sign (τ r) : ℤˣ) : ℤ) =
                ∏ r : Fin m, (Equiv.Perm.sign (τ r) : ℤ) := by
              exact map_prod (Units.coeHom ℤ) _ _
            rw [h1, Int.cast_prod]
          rw [hcast_prod]
          have hsq : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
            have := congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self (Equiv.Perm.sign π))
            simpa using this
          exact_mod_cast hsq
        · intro σ _ hne
          exact if_neg (fun h => hne (permMonomial_injective h.symm))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [Finset.sum_congr rfl (fun τ _ => hterm τ)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_pi, Fintype.card_perm, Fintype.card_coe, hcard]
    · -- S is NOT pairwise disjoint: some column j appears in two blocks S r₁ and S r₂,
      -- so ∑_i d(i, j) ≥ 2 whereas for every permMonomial σ, ∑_i permMonomial σ (i, j) = 1!
      refine Finset.sum_eq_zero fun τ _ => ?_
      rw [polyPair_commDet_smul, polyPair_commDet_monomial]
      suffices hzero : ∑ σ : Equiv.Perm (Fin k),
          (if (∑ r : Fin m, ∑ j : S r, Finsupp.single ((τ r j).1, j.1) 1) = permMonomial σ
           then (Equiv.Perm.sign σ : K) * 1 else 0) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun σ _ => if_neg fun hEq => hdisj ?_
      -- From hEq, deduce S is pairwise disjoint!
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      -- Sum both sides of hEq over first coordinate i : Fin k with second coordinate j!
      have hcol : ∀ d : (Fin k × Fin k) →₀ ℕ,
          ∑ i : Fin k, d (i, j) =
            ∑ i : Fin k, d (i, j) := fun _ => rfl
      have hRHS : ∑ i : Fin k, permMonomial σ (i, j) = 1 := by
        simp only [permMonomial_apply]
        rw [Finset.sum_eq_single (σ j)]
        · simp
        · intro i _ hi; exact if_neg (Ne.symm hi)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hLHS : 2 ≤ ∑ i : Fin k,
          (∑ r : Fin m, ∑ x : S r, Finsupp.single ((τ r x).1, x.1) 1) (i, j) := by
        simp only [Finsupp.finset_sum_apply]
        rw [Finset.sum_comm]
        have hsub : ({r₁, r₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
        rw [Finset.sum_pair hne]
        have hone : ∀ (r : Fin m), j ∈ S r →
            1 ≤ ∑ i : Fin k, ∑ x : S r, Finsupp.single ((τ r x).1, x.1) 1 (i, j) := by
          intro r hjr
          have hle1 : (1 : ℕ) ≤ ∑ x : S r, Finsupp.single ((τ r x).1, x.1) 1 ((τ r ⟨j, hjr⟩).1, j) :=
            le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ (⟨j, hjr⟩ : S r)))
          exact le_trans hle1 (Finset.single_le_sum
            (f := fun i : Fin k => ∑ x : S r, Finsupp.single ((τ r x).1, x.1) 1 (i, j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (τ r ⟨j, hjr⟩).1))
        exact Nat.add_le_add (hone r₁ hj₁) (hone r₂ hj₂)
      rw [hEq, hRHS] at hLHS
      omega
  rw [Finset.sum_congr rfl hS_val]
  -- Now count ∑_{S ∈ Pset, pairwise disjoint} ∏ r, (a r)! = k!
  rw [← Finset.sum_filter]
  -- Bijection between (Σ S ∈ Pset_disj, (r : Fin m) → Equiv.Perm (S r)) and Equiv.Perm (Fin k)!
  -- First construct canonical disjoint intervals B : Fin m → Finset (Fin k) of sizes a r!
  let pref : Fin m → ℕ := fun r => ∑ s ∈ Finset.univ.filter (· < r), a s
  let B : Fin m → Finset (Fin k) := fun r =>
    Finset.univ.filter fun j : Fin k => pref r ≤ j.1 ∧ j.1 < pref r + a r
  have hB_disj : Pairwise fun r₁ r₂ => Disjoint (B r₁) (B r₂) := by
    have hlt : ∀ r₁ r₂ : Fin m, r₁ < r₂ → pref r₁ + a r₁ ≤ pref r₂ := by
      intro r₁ r₂ h12
      have hsub : insert r₁ (Finset.univ.filter (· < r₁)) ⊆ Finset.univ.filter (· < r₂) := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rcases hs with rfl | h; exact h12; exact lt_trans h h12
      have hle := Finset.sum_le_sum_of_subset (f := a) hsub
      rw [Finset.sum_insert (by simp)] at hle
      change a r₁ + pref r₁ ≤ pref r₂ at hle
      omega
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have := hlt r₁ r₂ h12; omega
    · have := hlt r₂ r₁ h21; omega
  have hpref_add_le : ∀ r : Fin m, pref r + a r ≤ k := by
    intro r
    rw [← ha]
    have hsub : insert r (Finset.univ.filter (· < r)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := a) hsub
    rw [Finset.sum_insert (by simp)] at hle
    change a r + pref r ≤ ∑ x, a x at hle
    omega
  have hB_card : ∀ r : Fin m, (B r).card = a r := by
    intro r
    have hbij : (B r).card = (Finset.range (a r)).card := by
      refine Finset.card_bij (fun j _ => j.1 - pref r) ?_ ?_ ?_
      · intro j hj
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro t ht
        simp only [Finset.mem_range] at ht
        have hlt : pref r + t < k := lt_of_lt_of_le (by omega) (hpref_add_le r)
        refine ⟨⟨pref r + t, hlt⟩, ?_, by simp⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    simpa using hbij
  have hB_union : Finset.univ.biUnion B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hB_disj hne)]
    simp only [hB_card, ha, Fintype.card_fin]
  -- Now prove ∑_{S ∈ Pset_disj} ∏ r, (a r)! = k! in ℕ, then cast to K!
  suffices hnat : ∑ S ∈ Pset.filter (fun S => Pairwise fun r₁ r₂ => Disjoint (S r₁) (S r₂)),
      ∏ r : Fin m, (a r).factorial = k.factorial by
    rw [← Nat.cast_sum, hnat]
  -- Rewrite LHS as cardinality of Sigma type Σ S : Pset_disj, (r : Fin m) → Equiv.Perm (S r)
  set Pdisj := Pset.filter (fun S => Pairwise fun r₁ r₂ => Disjoint (S r₁) (S r₂))
  have hcard_sigma : ∑ S ∈ Pdisj, ∏ r : Fin m, (a r).factorial =
      Fintype.card (Σ S : Pdisj, (r : Fin m) → Equiv.Perm (S.1 r)) := by
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort Pdisj]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hc : ∀ r, (S.1 r).card = a r := fun r =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp S.2).1 r)).2
    simp [Fintype.card_pi, Fintype.card_perm, hc]
  have hfact_eq : k.factorial = Fintype.card (Equiv.Perm (Fin k)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard_sigma, hfact_eq]
  refine Fintype.card_congr ?_
  -- Build bijection from (Σ S : Pdisj, (r : Fin m) → Equiv.Perm (S.1 r)) to Equiv.Perm (Fin k)
  let eB : ∀ r : Fin m, Fin (a r) ≃o B r := fun r => (B r).orderIsoOfFin (hB_card r)
  have hexB : ∀ j : Fin k, ∃! r : Fin m, j ∈ B r := by
    intro j
    have hj : j ∈ Finset.univ.biUnion B := hB_union ▸ Finset.mem_univ j
    rw [Finset.mem_biUnion] at hj
    rcases hj with ⟨r, _, hjr⟩
    refine ⟨r, hjr, fun r' hjr' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hB_disj hne) hjr' hjr
  let blk : Fin k → Fin m := fun j => (hexB j).choose
  have hblk_mem : ∀ j : Fin k, j ∈ B (blk j) := fun j => (hexB j).choose_spec.1
  have hblk_eq : ∀ (r : Fin m) (j : Fin k), j ∈ B r → blk j = r := fun r j h =>
    ((hexB j).choose_spec.2 r h).symm
  let toPerm : (Σ S : Pdisj, (r : Fin m) → Equiv.Perm (S.1 r)) → Equiv.Perm (Fin k) :=
    fun ⟨S, τ⟩ =>
      have hScard : ∀ r, (S.1 r).card = a r := fun r =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp S.2).1 r)).2
      have hSdisj : Pairwise fun r₁ r₂ => Disjoint (S.1 r₁) (S.1 r₂) :=
        (Finset.mem_filter.mp S.2).2
      let eS : ∀ r, Fin (a r) ≃o S.1 r := fun r => (S.1 r).orderIsoOfFin (hScard r)
      let f : Fin k → Fin k := fun j =>
        (τ (blk j) (eS (blk j) ((eB (blk j)).symm ⟨j, hblk_mem j⟩))).1
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun j₁ j₂ hEq => by
        have h1 : f j₁ ∈ S.1 (blk j₁) := (τ (blk j₁) _).2
        have h2 : f j₂ ∈ S.1 (blk j₂) := (τ (blk j₂) _).2
        have hbr : blk j₁ = blk j₂ := by
          by_contra hne; exact Finset.disjoint_left.mp (hSdisj hne) h1 (hEq ▸ h2)
        have hcongr : ∀ {r₁ r₂ : Fin m} (_ : r₁ = r₂) (x : Fin k) (hx1 : x ∈ B r₁) (hx2 : x ∈ B r₂),
            (τ r₁ (eS r₁ ((eB r₁).symm ⟨x, hx1⟩))).1 = (τ r₂ (eS r₂ ((eB r₂).symm ⟨x, hx2⟩))).1 := by
          rintro r₁ r₂ rfl x hx1 hx2; rfl
        have hval : (τ (blk j₁) (eS (blk j₁) ((eB (blk j₁)).symm ⟨j₁, hblk_mem j₁⟩))).1 =
            (τ (blk j₁) (eS (blk j₁) ((eB (blk j₁)).symm ⟨j₂, hbr ▸ hblk_mem j₂⟩))).1 :=
          hEq.trans (hcongr hbr.symm j₂ (hblk_mem j₂) (hbr ▸ hblk_mem j₂))
        have hsub : (⟨j₁, hblk_mem j₁⟩ : B (blk j₁)) = ⟨j₂, hbr ▸ hblk_mem j₂⟩ :=
          (eB (blk j₁)).symm.injective ((eS (blk j₁)).injective ((τ (blk j₁)).injective (Subtype.ext hval)))
        exact congrArg Subtype.val hsub)
  have htoPerm_apply : ∀ (S : Pdisj) (τ : (r : Fin m) → Equiv.Perm (S.1 r)) (r : Fin m) (j : B r),
      toPerm ⟨S, τ⟩ j.1 =
        (τ r ((S.1 r).orderIsoOfFin
          ((Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp S.2).1 r)).2)
          ((eB r).symm j))).1 := by
    intro S τ r j
    have hcongr : ∀ {r₁ r₂ : Fin m} (_ : r₁ = r₂) (x : Fin k) (hx1 : x ∈ B r₁) (hx2 : x ∈ B r₂)
        (hc1 : (S.1 r₁).card = a r₁) (hc2 : (S.1 r₂).card = a r₂),
        (τ r₁ ((S.1 r₁).orderIsoOfFin hc1 ((eB r₁).symm ⟨x, hx1⟩))).1 =
        (τ r₂ ((S.1 r₂).orderIsoOfFin hc2 ((eB r₂).symm ⟨x, hx2⟩))).1 := by
      rintro r₁ r₂ rfl x hx1 hx2 hc1 hc2; rfl
    exact hcongr (hblk_eq r j.1 j.2) j.1 (hblk_mem j.1) j.2 _ _
  have htoPerm_image : ∀ (S : Pdisj) (τ : (r : Fin m) → Equiv.Perm (S.1 r)) (r : Fin m),
      (B r).image (toPerm ⟨S, τ⟩) = S.1 r := by
    intro S τ r
    have hScard : (S.1 r).card = a r :=
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp S.2).1 r)).2
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [htoPerm_apply S τ r ⟨j, hj⟩]
      exact (τ r _).2
    · intro hx
      let j : B r := eB r (((S.1 r).orderIsoOfFin hScard).symm ((τ r).symm ⟨x, hx⟩))
      refine ⟨j.1, j.2, ?_⟩
      rw [htoPerm_apply S τ r j]
      simp [j]
  have hbij : Function.Bijective toPerm := by
    constructor
    · rintro ⟨S₁, τ₁⟩ ⟨S₂, τ₂⟩ hEq
      have hS : S₁ = S₂ := by
        apply Subtype.ext; funext r
        rw [← htoPerm_image S₁ τ₁ r, ← htoPerm_image S₂ τ₂ r, hEq]
      subst hS
      congr 1
      funext r
      apply Equiv.ext; intro x
      apply Subtype.ext
      have hScard : (S₁.1 r).card = a r :=
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp S₁.2).1 r)).2
      let j : B r := eB r (((S₁.1 r).orderIsoOfFin hScard).symm x)
      have hj := congrArg (fun π : Equiv.Perm (Fin k) => π j.1) hEq
      rw [htoPerm_apply S₁ τ₁ r j, htoPerm_apply S₁ τ₂ r j] at hj
      simpa [j] using hj
    · intro π
      let Sfun : Fin m → Finset (Fin k) := fun r => (B r).image π
      have hSmem : Sfun ∈ Pdisj := by
        rw [Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ π.injective, hB_card]⟩,
          fun r₁ r₂ hne => by
            dsimp only
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            rw [Finset.mem_image] at hy₁ hy₂
            rcases hy₁ with ⟨x₁, hx₁, rfl⟩
            rcases hy₂ with ⟨x₂, hx₂, hxEq⟩
            have : x₂ = x₁ := π.injective hxEq
            exact Finset.disjoint_left.mp (hB_disj hne) hx₁ (this ▸ hx₂)⟩
      have hScard : ∀ r, (Sfun r).card = a r := fun r => by
        rw [Finset.card_image_of_injective _ π.injective, hB_card]
      let eS : ∀ r, Fin (a r) ≃o Sfun r := fun r => (Sfun r).orderIsoOfFin (hScard r)
      let τ : (r : Fin m) → Equiv.Perm (Sfun r) := fun r =>
        let g : Sfun r → Sfun r := fun x =>
          ⟨π (eB r ((eS r).symm x)).1, Finset.mem_image_of_mem π (eB r _).2⟩
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun x y hxy =>
          (eS r).symm.injective ((eB r).injective (Subtype.ext (π.injective (congrArg Subtype.val hxy)))))
      refine ⟨⟨⟨Sfun, hSmem⟩, τ⟩, ?_⟩
      apply Equiv.ext; intro j
      rw [htoPerm_apply ⟨Sfun, hSmem⟩ τ (blk j) ⟨j, hblk_mem j⟩]
      change π (eB (blk j) ((eS (blk j)).symm ((eS (blk j)) ((eB (blk j)).symm ⟨j, hblk_mem j⟩)))).1 = π j
      simp
  exact Equiv.ofBijective toPerm hbij

end Lemma2A

end Stage2A

namespace Stage2B
section ReversedVandermonde

/-- Reversed Vandermonde determinant:
`det (v_i^{k - 1 - j}) = ∏_{i < j} (v_i - v_j)`. -/
lemma det_revVandermonde {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R) :
    Matrix.det (Matrix.of fun i j : Fin k => v i ^ (k - 1 - j.1)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  -- Reindex Matrix.vandermonde (v ∘ Fin.rev) by Fin.revPerm on both rows and columns!
  have hsub : (Matrix.of fun i j : Fin k => v i ^ (k - 1 - j.1)) =
      Matrix.reindex Fin.revPerm Fin.revPerm (Matrix.vandermonde (v ∘ Fin.rev)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.vandermonde_apply, Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.rev_rev, Fin.val_rev]
    congr 1
    omega
  rw [hsub, Matrix.det_reindex_self, Matrix.det_vandermonde]
  -- Reindex (i, j) with i < j to (j.rev, i.rev) with j.rev < i.rev!
  have hpair : ∀ (f : Fin k → Fin k → R),
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    intro f
    have hsig : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
        ∏ p ∈ Finset.univ.sigma (fun i : Fin k => Finset.Ioi i), f p.1 p.2 :=
      (Finset.prod_sigma Finset.univ (fun i : Fin k => Finset.Ioi i) (fun p => f p.1 p.2)).symm
    rw [hsig]
    refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
    · intro _ _; rfl
  rw [hpair, hpair]
  refine Finset.prod_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Fin.rev_injective (congrArg Prod.snd h))
      (Fin.rev_injective (congrArg Prod.fst h))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2.rev, q.1.rev), by simp [Fin.rev_lt_rev.mpr hq], ?_⟩
    simp
  · intro p _
    simp [Function.comp_apply]

lemma vandermondePoly_eq_det (K : Type u) [CommRing K] (k : ℕ) :
    vandermondePoly K k =
      Matrix.det (Matrix.of fun i j : Fin k => (MvPolynomial.X (R := K) i) ^ (k - 1 - j.1)) :=
  (det_revVandermonde (fun i : Fin k => MvPolynomial.X (R := K) i)).symm

end ReversedVandermonde

section Lemma2B

variable {K : Type u} [Field K] [CharZero K]

private lemma coeff_subst_X_apply {R : Type*} [CommRing R] {k : ℕ}
    (a : Fin k) (f : PowerSeries R) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X a) f) =
      if e = Finsupp.single a (e a) then PowerSeries.coeff (e a) f else 0 := by
  classical
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X a)]
  by_cases he : e = Finsupp.single a (e a)
  · rw [if_pos he]
    rw [finsum_eq_single _ (e a)]
    · have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := R) a) ^ (e a)) = 1 := by
        conv_lhs => rw [he]
        rw [MvPowerSeries.X_pow_eq]
        simp only [Finsupp.single_eq_same]
        exact MvPowerSeries.coeff_monomial_same _ _
      rw [hX, smul_eq_mul, mul_one]
    · intro m hm
      have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := R) a) ^ m) = 0 := by
        conv_lhs => rw [he]
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_ne]
        intro hEq
        have := congrArg (fun g : Fin k →₀ ℕ => g a) hEq
        simp at this
        exact hm this.symm
      rw [hX, smul_eq_mul, mul_zero]
  · rw [if_neg he]
    refine finsum_eq_zero_of_forall_eq_zero fun m => ?_
    have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := R) a) ^ m) = 0 := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_ne]
      intro hEq
      apply he
      rw [hEq]
      simp
    rw [hX, smul_eq_mul, mul_zero]

private lemma coeff_prod_subst_X_eq_zero {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → PowerSeries R) (s : Finset (Fin k)) (a : Fin k) (ha : a ∉ s)
    (e : Fin k →₀ ℕ) (he : e a ≠ 0) :
    MvPowerSeries.coeff e (∏ j ∈ s, PowerSeries.subst (MvPowerSeries.X (R := R) j) (f j)) = 0 := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    have he0 : e ≠ 0 := fun h => he (by simp [h])
    rw [Finset.prod_empty, MvPowerSeries.coeff_one, if_neg he0]
  | insert b t hb iht =>
    have hab : b ≠ a := fun h => ha (h ▸ Finset.mem_insert_self b t)
    have ha' : a ∉ t := fun h => ha (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 a = 0
    · have hp2 : p.2 a ≠ 0 := by
        intro h2
        have := congrArg (fun g : Fin k →₀ ℕ => g a) hp
        simp [hp1, h2] at this
        exact he this.symm
      rw [iht ha' p.2 hp2, mul_zero]
    · rw [coeff_subst_X_apply, if_neg, zero_mul]
      intro hEq
      have := congrArg (fun g : Fin k →₀ ℕ => g a) hEq
      simp [hab] at this
      exact hp1 this

/-- Coefficient of `staircase k` in a product of univariate functions of `X j` (for `MvPowerSeries`). -/
lemma coeff_staircase_prod_subst {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → PowerSeries R) :
    MvPowerSeries.coeff (staircase k)
        (∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) (f j)) =
      ∏ j : Fin k, PowerSeries.coeff (k - j.1) (f j) := by
  classical
  suffices hgen : ∀ (s : Finset (Fin k)) (d : Fin k →₀ ℕ),
      (∀ j, j ∉ s → d j = 0) →
      MvPowerSeries.coeff d (∏ j ∈ s, PowerSeries.subst (MvPowerSeries.X j) (f j)) =
        ∏ j ∈ s, PowerSeries.coeff (d j) (f j) by
    have h := hgen Finset.univ (staircase k) (fun j hj => (hj (Finset.mem_univ j)).elim)
    rw [h]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    simp only [staircase, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    have hd0 : d = 0 := Finsupp.ext fun j => hd j (Finset.notMem_empty j)
    subst hd0
    simp
  | insert a s ha ih =>
    intro d hd
    rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    let d1 : Fin k →₀ ℕ := Finsupp.single a (d a)
    let d2 : Fin k →₀ ℕ := d - d1
    have hsum_d : d1 + d2 = d := by
      ext j
      by_cases hja : j = a
      · subst hja; simp [d1, d2]
      · simp [d1, d2, hja]
    rw [Finset.sum_eq_single (d1, d2)]
    · rw [coeff_subst_X_apply, if_pos (by simp [d1]), ih d2 (fun j hj => by
        by_cases hja : j = a
        · subst hja; simp [d1, d2]
        · have hnot : j ∉ insert a s := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hja rfl
            · exact hj h'
          simp [d1, d2, hja, hd j hnot])]
      congr 1
      · simp [d1]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        simp [d1, d2, hja]
    · rintro ⟨e1, e2⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases he2a : e2 a = 0
      · rw [coeff_subst_X_apply]
        split_ifs with he1
        · dsimp only at he1
          exfalso
          apply hne
          have he1a : e1 a = d a := by
            have := congrArg (fun g : Fin k →₀ ℕ => g a) hp
            simp [he2a] at this
            exact this
          have he1eq : e1 = d1 := by rw [he1, he1a]
          have he2eq : e2 = d2 := by
            ext j
            have := congrArg (fun g : Fin k →₀ ℕ => g j) hp
            simp only [Finsupp.coe_add, Pi.add_apply] at this
            by_cases hja : j = a
            · subst hja; simp [d1, d2, he2a]
            · have he1j : e1 j = 0 := by rw [he1]; simp [hja]
              simp [d1, d2, hja, ← this, he1j]
          exact Prod.ext he1eq he2eq
        · simp
      · rw [coeff_prod_subst_X_eq_zero f s a ha e2 he2a, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_d))

/-- Coefficient of `staircase k` in `det(subst (X j) (g i j))` equals `det(coeff (k - j) (g i j))`. -/
lemma coeff_staircase_det_subst {R : Type*} [CommRing R] {k : ℕ}
    (g : Fin k → Fin k → PowerSeries R) :
    MvPowerSeries.coeff (staircase k)
        (Matrix.det (Matrix.of fun i j : Fin k => PowerSeries.subst (MvPowerSeries.X j) (g i j))) =
      Matrix.det (Matrix.of fun i j : Fin k => PowerSeries.coeff (k - j.1) (g i j)) := by
  simp only [Matrix.det_apply, Matrix.of_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  exact coeff_staircase_prod_subst (fun j => g (σ j) j)

/-- Determinant of the `k × k` Jacobi–Trudi matrix `Hmat` equals `h_k`. -/
lemma det_jacobiTrudi_completeHom {R : Type*} [CommRing R] (e h : ℕ → R)
    (he0 : e 0 = 1) (hh0 : h 0 = 1)
    (hrec : ∀ d : ℕ, 1 ≤ d → ∑ p ∈ Finset.range (d + 1), (-1 : R) ^ p * e (d - p) * h p = 0)
    (k : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin k => if i.1 ≤ j.1 + 1 then e (j.1 + 1 - i.1) else 0) =
      h k := by
  cases k with
  | zero =>
    simp [hh0]
  | succ k =>
    let Hmat : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => if i.1 ≤ j.1 + 1 then e (j.1 + 1 - i.1) else 0
    let Umat : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => if i.1 ≤ j.1 then (-1 : R) ^ (j.1 - i.1) * h (j.1 - i.1) else 0
    have hU_tri : Umat.BlockTriangular id := by
      intro i j hij
      have hnot : ¬(i.1 ≤ j.1) := not_le.mpr (Fin.lt_iff_val_lt_val.mp hij)
      simp only [Umat, Matrix.of_apply, if_neg hnot]
    have hdetU : Umat.det = 1 := by
      rw [Matrix.det_of_upperTriangular hU_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [Umat, hh0]
    have hmul : Hmat * Umat =
        Matrix.of fun i j : Fin (k + 1) =>
          if i.1 = 0 then (-1 : R) ^ j.1 * h (j.1 + 1)
          else if i.1 = j.1 + 1 then 1 else 0 := by
      ext i j
      simp only [Matrix.mul_apply, Hmat, Umat, Matrix.of_apply]
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0]
        -- ∑ r : Fin (k + 1), (if 0 ≤ r+1 then e(r+1) else 0) * (if r ≤ j then (-1)^(j-r) h(j-r) else 0)
        -- = ∑ p ∈ range (j+1), (-1)^p e(j+1-p) h(p) = - (-1)^(j+1) e(0) h(j+1) = (-1)^j h(j+1)
        have hsum : ∑ r : Fin (k + 1),
            (if i.1 ≤ r.1 + 1 then e (r.1 + 1 - i.1) else 0) *
              (if r.1 ≤ j.1 then (-1 : R) ^ (j.1 - r.1) * h (j.1 - r.1) else 0) =
            ∑ p ∈ Finset.range (j.1 + 1), (-1 : R) ^ p * e (j.1 + 1 - p) * h p := by
          rw [← Finset.sum_filter_of_ne (p := fun r : Fin (k + 1) => r.1 ≤ j.1)]
          · refine Finset.sum_bij (fun r _ => j.1 - r.1) ?_ ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              simp only [Finset.mem_range]; omega
            · intro r₁ hr₁ r₂ hr₂ hEq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
              exact Fin.ext (by omega)
            · intro p hp
              simp only [Finset.mem_range] at hp
              refine ⟨⟨j.1 - p, by omega⟩, ?_, by simp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              rw [if_pos (by omega), if_pos hr, hi0, Nat.sub_zero]
              have hsub : j.1 + 1 - (j.1 - r.1) = r.1 + 1 := by omega
              rw [hsub]; ring
          · intro r _ hne
            by_contra hle; exact hne (by simp [hle])
        rw [hsum]
        have h0 := hrec (j.1 + 1) (Nat.succ_pos _)
        rw [Finset.sum_range_succ] at h0
        simp only [Nat.sub_self, he0, mul_one] at h0
        have hsign : (-1 : R) ^ (j.1 + 1) = -((-1 : R) ^ j.1) := by
          rw [pow_succ]; ring
        rw [hsign] at h0
        linear_combination h0
      · rw [if_neg hi0]
        by_cases hij1 : i.1 = j.1 + 1
        · rw [if_pos hij1]
          rw [Finset.sum_eq_single j]
          · rw [if_pos (by omega), if_pos le_rfl]
            have h1 : j.1 + 1 - i.1 = 0 := by omega
            simp [h1, he0, hh0]
          · intro r _ hr
            by_cases hrj : r.1 ≤ j.1
            · have hlt : r.1 + 1 < i.1 := by
                have : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
                omega
              rw [if_neg (by omega), zero_mul]
            · rw [if_neg hrj, mul_zero]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · rw [if_neg hij1]
          by_cases hgt : j.1 + 1 < i.1
          · refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hrj : r.1 ≤ j.1
            · rw [if_neg (by omega), zero_mul]
            · rw [if_neg hrj, mul_zero]
          · -- i.1 ≤ j.1 and i.1 ≥ 1: sum is ∑_{p=0}^{j+1-i} (-1)^p e(j+1-i-p) h(p) = 0!
            have hsum : ∑ r : Fin (k + 1),
                (if i.1 ≤ r.1 + 1 then e (r.1 + 1 - i.1) else 0) *
                  (if r.1 ≤ j.1 then (-1 : R) ^ (j.1 - r.1) * h (j.1 - r.1) else 0) =
                ∑ p ∈ Finset.range (j.1 + 1 - i.1 + 1),
                  (-1 : R) ^ p * e (j.1 + 1 - i.1 - p) * h p := by
              rw [← Finset.sum_filter_of_ne (p := fun r : Fin (k + 1) => i.1 ≤ r.1 + 1 ∧ r.1 ≤ j.1)]
              · refine Finset.sum_bij (fun r _ => j.1 - r.1) ?_ ?_ ?_ ?_
                · intro r hr
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                  simp only [Finset.mem_range]; omega
                · intro r₁ hr₁ r₂ hr₂ hEq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
                  exact Fin.ext (by omega)
                · intro p hp
                  simp only [Finset.mem_range] at hp
                  refine ⟨⟨j.1 - p, by omega⟩, ?_, by simp; omega⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                · intro r hr
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                  rw [if_pos hr.1, if_pos hr.2]
                  have hsub : j.1 + 1 - i.1 - (j.1 - r.1) = r.1 + 1 - i.1 := by omega
                  rw [hsub]; ring
              · intro r _ hne
                by_contra h
                apply hne
                by_cases h1 : i.1 ≤ r.1 + 1
                · have h2 : ¬(r.1 ≤ j.1) := fun h2 => h ⟨h1, h2⟩
                  simp [h2]
                · simp [h1]
            rw [hsum]
            exact hrec (j.1 + 1 - i.1) (by omega)
    -- Compute det (Hmat * Umat) by expanding along the last column (Fin.last k)!
    have hdet_prod : (Hmat * Umat).det = h (k + 1) := by
      rw [hmul, Matrix.det_succ_column _ (Fin.last k)]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_last, zero_add]
        have hsub_one : (Matrix.of fun i j : Fin (k + 1) =>
            if i.1 = 0 then (-1 : R) ^ j.1 * h (j.1 + 1)
            else if i.1 = j.1 + 1 then 1 else 0).submatrix
              (0 : Fin (k + 1)).succAbove (Fin.last k).succAbove = 1 := by
          ext a b
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply,
            Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
          have hne0 : a.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          rw [if_neg hne0]
          have hiff : a.1 + 1 = b.1 + 1 ↔ a = b := by
            constructor
            · intro h; exact Fin.ext (by omega)
            · intro h; subst h; rfl
          by_cases hab : a = b
          · rw [if_pos (hiff.mpr hab), if_pos hab]
          · rw [if_neg (mt hiff.mp hab), if_neg hab]
        rw [hsub_one, Matrix.det_one, mul_one]
        have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : R) ^ k * ((-1 : R) ^ k * h (k + 1))
            = ((-1 : R) ^ k * (-1 : R) ^ k) * h (k + 1) := by ring
          _ = h (k + 1) := by rw [hsq, one_mul]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hik : i.1 ≠ (Fin.last k).1 + 1 := by
          have := i.2
          simp only [Fin.val_last]
          omega
        simp only [Matrix.of_apply, if_neg hi0, if_neg hik, mul_zero, zero_mul]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    rw [Matrix.det_mul, hdetU, mul_one] at hdet_prod
    exact hdet_prod

/-- Lemma 2B: For any `a : Fin m → ℕ` with `∑ r, a r = k`,
`[y^{staircase k}](Δ(y) * ∏ r, e_{a r}(y)) = 1`. -/
lemma coeff_staircase_vandermonde_prod_esymm {k m : ℕ} (a : Fin m → ℕ) (ha : ∑ r : Fin m, a r = k) :
    MvPolynomial.coeff (staircase k)
        (vandermondePoly K k * ∏ r : Fin m, MvPolynomial.esymm (Fin k) K (a r)) = 1 := by
  classical
  -- Work over R = MvPolynomial (Fin m) K (variables t_r)
  let R := MvPolynomial (Fin m) K
  let t : Fin m → R := fun r => MvPolynomial.X r
  -- Power series E(X) = ∏ r, (1 - t_r X) and H(X) = ∏ r, (1 - t_r X)^{-1}
  let E_ps : PowerSeries R := ∏ r : Fin m, (1 - PowerSeries.C (t r) * PowerSeries.X)
  let H_ps : PowerSeries R := ∏ r : Fin m, PowerSeries.mk (fun d => (t r) ^ d)
  have hEH : E_ps * H_ps = 1 := by
    simp only [E_ps, H_ps, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    ext d
    cases d with
    | zero => simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero]
    | succ d =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d)]
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      rw [pow_succ', sub_self]
  let Q_ps : PowerSeries R := ∏ r : Fin m, (1 + PowerSeries.C (t r) * PowerSeries.X)
  -- Express coeff d Q_ps = esymm (Fin m) K d, coeff d E_ps = (-1)^d * esymm (Fin m) K d
  have hQ_coeff : ∀ d : ℕ, PowerSeries.coeff d Q_ps = MvPolynomial.esymm (Fin m) K d := by
    have hgen : ∀ (s : Finset (Fin m)),
        (∏ r ∈ s, (1 + PowerSeries.C (t r) * PowerSeries.X)) =
          ∑ u ∈ s.powerset, PowerSeries.C (∏ r ∈ u, t r) * PowerSeries.X ^ u.card := by
      intro s
      simp_rw [add_comm (1 : PowerSeries R)]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Finset.prod_mul_distrib, map_prod]
    intro d
    rw [show Q_ps = ∑ u ∈ (Finset.univ : Finset (Fin m)).powerset,
        PowerSeries.C (∏ r ∈ u, t r) * PowerSeries.X ^ u.card from hgen Finset.univ]
    rw [map_sum]
    simp only [MvPolynomial.esymm]
    rw [← Finset.sum_filter_of_ne (p := fun u => u.card = d)]
    · have hfilt : (Finset.univ : Finset (Fin m)).powerset.filter (fun u => u.card = d) =
          (Finset.univ : Finset (Fin m)).powersetCard d := by
        ext u; simp [Finset.mem_powersetCard]
      rw [hfilt]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcard : u.card = d := (Finset.mem_powersetCard.mp hu).2
      rw [hcard, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro u _ hne
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hne
      by_contra hc
      exact hne (by rw [if_neg (Ne.symm hc), mul_zero])
  have hE_coeff : ∀ d : ℕ, PowerSeries.coeff d E_ps = (-1 : R) ^ d * MvPolynomial.esymm (Fin m) K d := by
    have hgen : ∀ (s : Finset (Fin m)),
        (∏ r ∈ s, (1 - PowerSeries.C (t r) * PowerSeries.X)) =
          ∑ u ∈ s.powerset, PowerSeries.C ((-1 : R) ^ u.card * ∏ r ∈ u, t r) * PowerSeries.X ^ u.card := by
      intro s
      simp_rw [sub_eq_add_neg, add_comm (1 : PowerSeries R)]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_mul_distrib, map_mul,
        map_pow, map_neg, map_one, map_prod, Finset.prod_const]
      ring
    intro d
    rw [show E_ps = ∑ u ∈ (Finset.univ : Finset (Fin m)).powerset,
        PowerSeries.C ((-1 : R) ^ u.card * ∏ r ∈ u, t r) * PowerSeries.X ^ u.card from hgen Finset.univ]
    rw [map_sum, MvPolynomial.esymm, Finset.mul_sum]
    rw [← Finset.sum_filter_of_ne (p := fun u => u.card = d)]
    · have hfilt : (Finset.univ : Finset (Fin m)).powerset.filter (fun u => u.card = d) =
          (Finset.univ : Finset (Fin m)).powersetCard d := by
        ext u; simp [Finset.mem_powersetCard]
      rw [hfilt]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcard : u.card = d := (Finset.mem_powersetCard.mp hu).2
      rw [hcard, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro u _ hne
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hne
      by_contra hc
      exact hne (by rw [if_neg (Ne.symm hc), mul_zero])
  have hH0 : PowerSeries.coeff 0 H_ps = 1 := by
    simp [H_ps, PowerSeries.coeff_zero_eq_constantCoeff]
  have hrec : ∀ d : ℕ, 1 ≤ d →
      ∑ p ∈ Finset.range (d + 1),
        (-1 : R) ^ p * MvPolynomial.esymm (Fin m) K (d - p) * PowerSeries.coeff p H_ps = 0 := by
    intro d hd
    have hcoeff_d : PowerSeries.coeff d (E_ps * H_ps) = 0 := by
      rw [hEH, PowerSeries.coeff_one, if_neg (by omega)]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a E_ps * PowerSeries.coeff b H_ps)] at hcoeff_d
    have hswap : ∑ p ∈ Finset.range (d + 1),
        (-1 : R) ^ (d - p) * MvPolynomial.esymm (Fin m) K (d - p) * PowerSeries.coeff p H_ps = 0 := by
      rw [← hcoeff_d]
      refine Finset.sum_bij (fun p _ => d - p) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_range] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_range] at hp₁ hp₂; omega
      · intro q hq; simp only [Finset.mem_range] at hq
        exact ⟨d - q, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro p hp
        simp only [Finset.mem_range] at hp
        rw [hE_coeff (d - p), Nat.sub_sub_self (by omega)]
    have hmul_sign : (-1 : R) ^ d * ∑ p ∈ Finset.range (d + 1),
        (-1 : R) ^ (d - p) * MvPolynomial.esymm (Fin m) K (d - p) * PowerSeries.coeff p H_ps = 0 := by
      rw [hswap, mul_zero]
    rw [Finset.mul_sum] at hmul_sign
    rw [← hmul_sign]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    have hpow : (-1 : R) ^ d * (-1 : R) ^ (d - p) = (-1 : R) ^ p := by
      rw [← pow_add]
      have h1 : d + (d - p) = 2 * (d - p) + p := by omega
      rw [h1, pow_add, pow_mul]
      norm_num
    calc (-1 : R) ^ p * MvPolynomial.esymm (Fin m) K (d - p) * PowerSeries.coeff p H_ps
        = ((-1 : R) ^ d * (-1 : R) ^ (d - p)) * MvPolynomial.esymm (Fin m) K (d - p) *
            PowerSeries.coeff p H_ps := by rw [hpow]
      _ = (-1 : R) ^ d * ((-1 : R) ^ (d - p) * MvPolynomial.esymm (Fin m) K (d - p) *
            PowerSeries.coeff p H_ps) := by ring
  -- Now compare the two sides of:
  -- coeff (staircase k) (vandermondePoly R k * ∏ j : Fin k, subst (X j) Q_ps) = PowerSeries.coeff k H_ps
  have hdet_eq : MvPowerSeries.coeff (staircase k)
      ((vandermondePoly R k : MvPowerSeries (Fin k) R) *
        ∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) Q_ps) = PowerSeries.coeff k H_ps := by
    have hprod : (vandermondePoly R k : MvPowerSeries (Fin k) R) *
        ∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) Q_ps =
        Matrix.det (Matrix.of fun i j : Fin k =>
          PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.X ^ (k - 1 - i.1) * Q_ps)) := by
      rw [vandermondePoly_eq_det R k]
      rw [← Matrix.det_transpose]
      have hcoe_det : ((Matrix.transpose (Matrix.of fun i j : Fin k =>
            (MvPolynomial.X (R := R) i) ^ (k - 1 - j.1))).det : MvPowerSeries (Fin k) R) =
          Matrix.det (Matrix.of fun i j : Fin k => (MvPowerSeries.X (R := R) j) ^ (k - 1 - i.1)) := by
        change MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin k) (R := R) _ = _
        rw [RingHom.map_det]
        congr 1; apply Matrix.ext; intro i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
          Matrix.of_apply, map_pow]
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
      rw [hcoe_det]
      have hmul_col : Matrix.det (Matrix.of fun i j : Fin k => (MvPowerSeries.X (R := R) j) ^ (k - 1 - i.1)) *
          ∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) Q_ps =
          Matrix.det ((Matrix.of fun i j : Fin k => (MvPowerSeries.X (R := R) j) ^ (k - 1 - i.1)) *
            Matrix.diagonal fun j : Fin k => PowerSeries.subst (MvPowerSeries.X j) Q_ps) := by
        rw [Matrix.det_mul, Matrix.det_diagonal]
      rw [hmul_col]
      apply congrArg Matrix.det
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [PowerSeries.subst_mul (PowerSeries.HasSubst.X j),
        PowerSeries.subst_pow (PowerSeries.HasSubst.X j),
        PowerSeries.subst_X (PowerSeries.HasSubst.X j)]
    rw [hprod, coeff_staircase_det_subst]
    have hentry : (Matrix.of fun i j : Fin k =>
          PowerSeries.coeff (k - j.1) (PowerSeries.X ^ (k - 1 - i.1) * Q_ps)) =
        Matrix.transpose (Matrix.of fun i j : Fin k =>
          if i.1 ≤ j.1 + 1 then MvPolynomial.esymm (Fin m) K (j.1 + 1 - i.1) else 0) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.transpose_apply, PowerSeries.coeff_X_pow_mul']
      have hi : i.1 < k := i.2
      have hj : j.1 < k := j.2
      have hiff : k - 1 - i.1 ≤ k - j.1 ↔ j.1 ≤ i.1 + 1 := by omega
      by_cases h : j.1 ≤ i.1 + 1
      · rw [if_pos (hiff.mpr h), if_pos h, hQ_coeff]
        have hsub : k - j.1 - (k - 1 - i.1) = i.1 + 1 - j.1 := by omega
        rw [hsub]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hentry, Matrix.det_transpose]
    exact det_jacobiTrudi_completeHom
      (fun d => MvPolynomial.esymm (Fin m) K d)
      (fun d => PowerSeries.coeff d H_ps)
      (MvPolynomial.esymm_zero (Fin m) K) hH0 hrec k
  -- Now extract the coefficient of t^a from both sides of hdet_eq!
  let da : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have hRHS_a : MvPolynomial.coeff da (PowerSeries.coeff k H_ps) = 1 := by
    -- Compute PowerSeries.coeff k H_ps directly via Finset.prod_...
    have hH_coeff : ∀ (s : Finset (Fin m)) (d : ℕ) (e : Fin m →₀ ℕ),
        (∀ r, r ∉ s → e r = 0) →
        MvPolynomial.coeff e (PowerSeries.coeff d (∏ r ∈ s, PowerSeries.mk (fun c => (t r) ^ c))) =
          if (∑ r ∈ s, e r) = d then 1 else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro d e he
        have he0 : e = 0 := Finsupp.ext fun r => he r (Finset.notMem_empty r)
        subst he0
        simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
        by_cases hd : d = 0
        · subst hd; simp
        · simp [hd, Ne.symm hd]
      | insert b s hb ih =>
        intro d e he
        rw [Finset.prod_insert hb, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
          MvPolynomial.coeff e
            (PowerSeries.coeff x (PowerSeries.mk fun n => t b ^ n) *
              PowerSeries.coeff y (∏ r ∈ s, PowerSeries.mk fun n => t r ^ n)))]
        -- For each c ∈ range (d + 1), term is coeff e ((t b)^c * coeff (d - c) (∏_{r∈s} ...))
        have hterm : ∀ c ∈ Finset.range (d + 1),
            MvPolynomial.coeff e
              (PowerSeries.coeff c (PowerSeries.mk fun n => t b ^ n) *
                PowerSeries.coeff (d - c) (∏ r ∈ s, PowerSeries.mk fun n => t r ^ n)) =
            if c = e b then
              MvPolynomial.coeff (e - Finsupp.single b (e b))
                (PowerSeries.coeff (d - c) (∏ r ∈ s, PowerSeries.mk fun n => t r ^ n))
            else 0 := by
          intro c _
          rw [PowerSeries.coeff_mk]
          have hpow : t b ^ c = MvPolynomial.monomial (Finsupp.single b c) (1 : K) :=
            MvPolynomial.X_pow_eq_monomial
          rw [hpow, MvPolynomial.coeff_monomial_mul']
          -- Check if Finsupp.single b c ≤ e and whether remaining support avoids b!
          have hrest_b : ∀ (N : ℕ) (f : Fin m →₀ ℕ), f b ≠ 0 →
              MvPolynomial.coeff f (PowerSeries.coeff N (∏ r ∈ s, PowerSeries.mk fun n => t r ^ n)) = 0 := by
            clear * - hb t
            intro N f hf
            induction s using Finset.induction_on generalizing N f with
            | empty =>
              simp only [Finset.prod_empty, PowerSeries.coeff_one]
              split_ifs
              · rw [MvPolynomial.coeff_one, if_neg (fun h => hf (by rw [← h]; rfl))]
              · simp
            | insert u w hu ihw =>
              have hub : u ≠ b := fun h => hb (h ▸ Finset.mem_insert_self u w)
              have hb' : b ∉ w := fun h => hb (Finset.mem_insert_of_mem h)
              rw [Finset.prod_insert hu, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
              refine Finset.sum_eq_zero fun p _ => ?_
              rw [PowerSeries.coeff_mk]
              have hp : t u ^ p.1 = MvPolynomial.monomial (Finsupp.single u p.1) (1 : K) :=
                MvPolynomial.X_pow_eq_monomial
              rw [hp, MvPolynomial.coeff_monomial_mul']
              split_ifs with hle
              · rw [one_mul]
                have hfb : (f - Finsupp.single u p.1) b ≠ 0 := by simp [hub, hf]
                exact ihw hb' p.2 (f - Finsupp.single u p.1) hfb
              · rfl
          by_cases hcb : c = e b
          · rw [if_pos hcb, if_pos (by intro r; by_cases hr : r = b <;> simp [hr, hcb]), one_mul, hcb]
          · rw [if_neg hcb]
            split_ifs with hle
            · rw [one_mul]
              have hne0 : (e - Finsupp.single b c) b ≠ 0 := by
                have hle_b := hle b
                simp only [Finsupp.single_eq_same] at hle_b
                simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
                omega
              exact hrest_b (d - c) _ hne0
            · rfl
        rw [Finset.sum_congr rfl hterm]
        by_cases heb : e b ≤ d
        · rw [Finset.sum_eq_single (e b)]
          · rw [if_pos rfl, ih (d - e b) (e - Finsupp.single b (e b)) (fun r hr => by
              by_cases hrb : r = b
              · subst hrb; simp
              · have hnot : r ∉ insert b s := by simp [hrb, hr]
                simp [hrb, he r hnot])]
            have hsum_sub : (∑ r ∈ s, (e - Finsupp.single b (e b)) r) = ∑ r ∈ s, e r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrb : r ≠ b := fun h => hb (h ▸ hr)
              simp [hrb]
            rw [hsum_sub, Finset.sum_insert hb]
            have hiff : (∑ r ∈ s, e r) = d - e b ↔ e b + ∑ r ∈ s, e r = d := by omega
            by_cases h : e b + ∑ r ∈ s, e r = d
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (mt hiff.mp h), if_neg h]
          · intro c _ hne; rw [if_neg hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero (fun c hc => if_neg (by simp only [Finset.mem_range] at hc; omega))]
          rw [Finset.sum_insert hb, if_neg (by omega)]
    have h := hH_coeff Finset.univ k da (fun r hr => (hr (Finset.mem_univ r)).elim)
    have hsum_da : ∑ r : Fin m, da r = k := by simpa [da] using ha
    simpa [H_ps, hsum_da] using h
  -- Now extract coeff da from LHS of hdet_eq!
  have hLHS_a : MvPolynomial.coeff da (MvPowerSeries.coeff (staircase k)
      ((vandermondePoly R k : MvPowerSeries (Fin k) R) *
        ∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) Q_ps)) =
      MvPolynomial.coeff (staircase k)
        (vandermondePoly K k * ∏ r : Fin m, MvPolynomial.esymm (Fin k) K (a r)) := by
    -- Express ∏ j, subst (X j) Q_ps as a polynomial in MvPolynomial (Fin k) R!
    have hprod_poly : (∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) Q_ps) =
        ((∏ r : Fin m, ∏ j : Fin k, (1 + MvPolynomial.C (t r) * MvPolynomial.X j) :
            MvPolynomial (Fin k) R) : MvPowerSeries (Fin k) R) := by
      rw [Finset.prod_comm]
      change _ = MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin k) (R := R) _
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Q_ps]
      rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X j), map_prod, map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      have h1 : PowerSeries.subst (MvPowerSeries.X (R := R) j) (1 : PowerSeries R) = 1 := by
        rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X j), map_one]
      simp [PowerSeries.coe_substAlgHom, PowerSeries.subst_add, PowerSeries.subst_mul,
        PowerSeries.subst_C, PowerSeries.subst_X, PowerSeries.HasSubst.X, h1]
    rw [hprod_poly, ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe]
    -- Expand ∏ j : Fin k, (1 + C (t r) * X j) = ∑ d ∈ range (k+1), C (t r ^ d) * esymm (Fin k) R d
    have hgen_r : ∀ r : Fin m,
        (∏ j : Fin k, (1 + MvPolynomial.C (t r) * MvPolynomial.X j : MvPolynomial (Fin k) R)) =
          ∑ d ∈ Finset.range (k + 1),
            MvPolynomial.C (t r ^ d) * MvPolynomial.esymm (Fin k) R d := by
      intro r
      simp_rw [add_comm (1 : MvPolynomial (Fin k) R)]
      rw [Finset.prod_add]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
        (fun u _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ u)))]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hfilt : (Finset.univ : Finset (Fin k)).powerset.filter (fun u => u.card = d) =
          (Finset.univ : Finset (Fin k)).powersetCard d := by
        ext u; simp [Finset.mem_powersetCard]
      rw [hfilt, MvPolynomial.esymm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hc : u.card = d := (Finset.mem_powersetCard.mp hu).2
      simp [Finset.prod_mul_distrib, hc]
    simp_rw [hgen_r]
    rw [Finset.prod_univ_sum, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    have hfactor_gen : ∀ b : Fin m → ℕ,
        vandermondePoly R k *
            ∏ r : Fin m, MvPolynomial.C (t r ^ b r) * MvPolynomial.esymm (Fin k) R (b r) =
          MvPolynomial.C (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm b) (1 : K)) *
            MvPolynomial.map (MvPolynomial.C (R := K))
              (vandermondePoly K k * ∏ r : Fin m, MvPolynomial.esymm (Fin k) K (b r)) := by
      intro b
      have hmon : (∏ r : Fin m, t r ^ b r) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm b) (1 : K) := by
        have hdb : Finsupp.equivFunOnFinite.symm b = ∑ r : Fin m, Finsupp.single r (b r) := by
          ext r
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
          rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hs; simp [hs]
          · intro hr; exact False.elim (hr (Finset.mem_univ r))
        rw [hdb, MvPolynomial.monomial_sum_one]
        refine Finset.prod_congr rfl fun r _ => ?_
        exact MvPolynomial.X_pow_eq_monomial
      have hvand : MvPolynomial.map (MvPolynomial.C (R := K)) (vandermondePoly K k) =
          vandermondePoly R k := by
        simp [vandermondePoly, map_prod, map_sub]
      have hes : ∀ r : Fin m,
          MvPolynomial.map (MvPolynomial.C (R := K)) (MvPolynomial.esymm (Fin k) K (b r)) =
            MvPolynomial.esymm (Fin k) R (b r) := fun r =>
        MvPolynomial.map_esymm (σ := Fin k) (R := K) (b r) MvPolynomial.C
      have hCprod : (∏ r : Fin m, MvPolynomial.C (σ := Fin k) (t r ^ b r)) =
          MvPolynomial.C (σ := Fin k) (∏ r : Fin m, t r ^ b r) :=
        (map_prod (MvPolynomial.C (σ := Fin k) (R := R)) _ _).symm
      rw [Finset.prod_mul_distrib, hCprod, hmon, map_mul, map_prod, hvand]
      simp_rw [hes]
      ring
    rw [Finset.sum_eq_single a]
    · rw [hfactor_gen a, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        MvPolynomial.coeff_monomial_mul', if_pos le_rfl, one_mul, tsub_self, MvPolynomial.coeff_C]
      simp
    · intro b _ hne
      rw [hfactor_gen b, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul, MvPolynomial.coeff_C, if_neg]
        intro hsub0
        apply hne
        funext r
        have hle_r : b r ≤ a r := hle r
        have hsub_r := congrArg (fun g : Fin m →₀ ℕ => g r) hsub0
        simp only [da, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at hsub_r
        have hda_r : (Finsupp.equivFunOnFinite.symm a) r = a r := rfl
        have hdb_r : (Finsupp.equivFunOnFinite.symm b) r = b r := rfl
        rw [hda_r, hdb_r] at hsub_r
        omega
      · rfl
    · intro hnot
      exfalso
      apply hnot
      rw [Fintype.mem_piFinset]
      intro r
      rw [Finset.mem_range]
      have hle : a r ≤ ∑ s : Fin m, a s :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
  rw [← hLHS_a, hdet_eq, hRHS_a]

end Lemma2B

end Stage2B

namespace Stage2C
section LemmaB2

variable {K : Type u} [Field K] [CharZero K]

/-- Reversed Vandermonde determinant (duplicated here for standalone testing; shared in final proof). -/
private lemma det_revVandermonde' {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R) :
    Matrix.det (Matrix.of fun i j : Fin k => v i ^ (k - 1 - j.1)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  have hsub : (Matrix.of fun i j : Fin k => v i ^ (k - 1 - j.1)) =
      Matrix.reindex Fin.revPerm Fin.revPerm (Matrix.vandermonde (v ∘ Fin.rev)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.vandermonde_apply, Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.rev_rev, Fin.val_rev]
    congr 1; omega
  rw [hsub, Matrix.det_reindex_self, Matrix.det_vandermonde]
  have hpair : ∀ (f : Fin k → Fin k → R),
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    intro f
    have hsig : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
        ∏ p ∈ Finset.univ.sigma (fun i : Fin k => Finset.Ioi i), f p.1 p.2 :=
      (Finset.prod_sigma Finset.univ (fun i : Fin k => Finset.Ioi i) (fun p => f p.1 p.2)).symm
    rw [hsig]
    refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
    · intro _ _; rfl
  rw [hpair, hpair]
  refine Finset.prod_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Fin.rev_injective (congrArg Prod.snd h))
      (Fin.rev_injective (congrArg Prod.fst h))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2.rev, q.1.rev), by simp [Fin.rev_lt_rev.mpr hq], ?_⟩
    simp
  · intro p _
    simp [Function.comp_apply]

/-- `X * sinhOverX K = exp(X/2) - exp(-X/2)` in `PowerSeries K`. -/
private lemma X_mul_sinhOverX :
    PowerSeries.X * sinhOverX K =
      PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K) -
        PowerSeries.rescale (-1 / 2 : K) (PowerSeries.exp K) := by
  ext d
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, sinhOverX, PowerSeries.coeff_mk]
    have hfact : ((d + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have halg : algebraMap ℚ K (1 / ((d + 1).factorial : ℚ)) = 1 / ((d + 1).factorial : K) := by
      simp
    rw [halg]
    by_cases heven : d % 2 = 0
    · rw [if_pos heven]
      have hodd : (-1 : K) ^ (d + 1) = -1 := by
        obtain ⟨r, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr heven
        rw [pow_succ, pow_mul]; norm_num
      have hneg : (-1 / 2 : K) ^ (d + 1) = -((1 / 2 : K) ^ (d + 1)) := by
        rw [show (-1 / 2 : K) = (-1) * (1 / 2) by ring, mul_pow, hodd]; ring
      rw [hneg]
      have hpow2 : ((1 / 2 : K) ^ d) * (2 : K) ^ d = 1 := by
        rw [← mul_pow]; norm_num
      field_simp [hfact, h2]
      rw [pow_succ]
      calc (1 : K) = (1 / 2 : K) ^ d * (2 : K) ^ d := hpow2.symm
        _ = (2 : K) ^ d * ((1 / 2 : K) ^ d * (1 / 2 : K)) * (1 - -1) := by ring
    · rw [if_neg heven]
      have hev1 : (-1 : K) ^ (d + 1) = 1 := by
        have hmod : d % 2 = 1 := by omega
        have hd : d = 2 * (d / 2) + 1 := by omega
        rw [hd, show 2 * (d / 2) + 1 + 1 = 2 * (d / 2 + 1) by omega, pow_mul]; norm_num
      have hneg : (-1 / 2 : K) ^ (d + 1) = (1 / 2 : K) ^ (d + 1) := by
        rw [show (-1 / 2 : K) = (-1) * (1 / 2) by ring, mul_pow, hev1, one_mul]
      rw [hneg, sub_self]

/-- Helper: `PowerSeries.rescale c (exp K) * PowerSeries.rescale d (exp K) = PowerSeries.rescale (c + d) (exp K)`. -/
private lemma rescale_exp_mul (c d : K) :
    PowerSeries.rescale c (PowerSeries.exp K) * PowerSeries.rescale d (PowerSeries.exp K) =
      PowerSeries.rescale (c + d) (PowerSeries.exp K) := by
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (PowerSeries.rescale c (PowerSeries.exp K)) *
        PowerSeries.coeff b (PowerSeries.rescale d (PowerSeries.exp K))),
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [add_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hr1 : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hr2 : ((m - r).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
  have hch : (Nat.choose m r : K) * (r.factorial : K) * ((m - r).factorial : K) = (m.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
  have hch_ne : (Nat.choose m r : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrm).ne'
  rw [← hch]
  field_simp [hr1, hr2, hch_ne]

private lemma rescale_exp_zero :
    PowerSeries.rescale (0 : K) (PowerSeries.exp K) = 1 := by
  ext m
  cases m with
  | zero => simp
  | succ m => simp [PowerSeries.coeff_one]

private lemma rescale_exp_pow (c : K) (r : ℕ) :
    (PowerSeries.rescale c (PowerSeries.exp K)) ^ r =
      PowerSeries.rescale ((r : K) * c) (PowerSeries.exp K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, rescale_exp_mul]
    congr 1
    push_cast; ring

/-- Key finite-difference vanishing: `∑_{r=0}^m (-1)^r C(m, r) (x - r)^p = 0` for `p < m`. -/
private lemma backward_diff_pow_eq_zero (m : ℕ) :
    ∀ (p : ℕ), p < m → ∀ (x : K),
      ∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * (Nat.choose m r : K) * (x - (r : K)) ^ p = 0 := by
  induction m with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp x
    -- Use Pascal's rule: Δ^{m+1}(f)(x) = Δ^m(f)(x) - Δ^m(f)(x - 1)
    have hstep : ∀ (f : K → K),
        ∑ r ∈ Finset.range (m + 2), (-1 : K) ^ r * (Nat.choose (m + 1) r : K) * f (x - r) =
        (∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * (Nat.choose m r : K) * f (x - r)) -
        (∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * (Nat.choose m r : K) * f ((x - 1) - r)) := by
      intro f
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero]
      have hsplit : ∑ r ∈ Finset.range (m + 1),
          (-1 : K) ^ (r + 1) * (Nat.choose (m + 1) (r + 1) : K) * f (x - ((r + 1 : ℕ) : K)) =
          (∑ r ∈ Finset.range (m + 1),
            (-1 : K) ^ (r + 1) * (Nat.choose m (r + 1) : K) * f (x - ((r + 1 : ℕ) : K))) -
          (∑ r ∈ Finset.range (m + 1),
            (-1 : K) ^ r * (Nat.choose m r : K) * f ((x - 1) - (r : K))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        have hsub : x - ((r + 1 : ℕ) : K) = (x - 1) - (r : K) := by push_cast; ring
        rw [hsub]
        ring
      rw [hsplit]
      -- Combine f x + ∑_{r=0}^m (-1)^{r+1} C(m, r+1) f(x - (r+1)) = ∑_{r=0}^m (-1)^r C(m, r) f(x - r)
      have hcomb : (∑ r ∈ Finset.range (m + 1),
          (-1 : K) ^ (r + 1) * (Nat.choose m (r + 1) : K) * f (x - ((r + 1 : ℕ) : K))) + f x =
          ∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * (Nat.choose m r : K) * f (x - (r : K)) := by
        rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' (f := fun r => (-1 : K) ^ r * (Nat.choose m r : K) * f (x - (r : K)))]
        simp
      linear_combination hcomb
    rw [hstep (fun y => y ^ p)]
    -- Expand (x - r)^p - (x - 1 - r)^p as a linear combination of (x - r)^q with q < p < m!
    rw [← Finset.sum_sub_distrib]
    have hdiff_pow : ∀ y : K, y ^ p - (y - 1) ^ p =
        ∑ q ∈ Finset.range p, (-1 : K) ^ (p - 1 - q) * (Nat.choose p q : K) * y ^ q := by
      intro y
      have hbin : (y - 1) ^ p = ∑ q ∈ Finset.range (p + 1),
          y ^ q * (-1 : K) ^ (p - q) * (Nat.choose p q : K) := by
        rw [sub_eq_add_neg, add_pow]
      rw [hbin, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp : q < p := Finset.mem_range.mp hq
      have hsign : -((-1 : K) ^ (p - q)) = (-1 : K) ^ (p - 1 - q) := by
        have h1 : p - q = (p - 1 - q) + 1 := by omega
        rw [h1, pow_succ]; ring
      calc -(y ^ q * (-1 : K) ^ (p - q) * (Nat.choose p q : K))
          = -((-1 : K) ^ (p - q)) * (Nat.choose p q : K) * y ^ q := by ring
        _ = (-1 : K) ^ (p - 1 - q) * (Nat.choose p q : K) * y ^ q := by rw [hsign]
    have hrew : ∀ r ∈ Finset.range (m + 1),
        (-1 : K) ^ r * (Nat.choose m r : K) * (x - (r : K)) ^ p -
          (-1 : K) ^ r * (Nat.choose m r : K) * ((x - 1) - (r : K)) ^ p =
        ∑ q ∈ Finset.range p,
          ((-1 : K) ^ (p - 1 - q) * (Nat.choose p q : K)) *
            ((-1 : K) ^ r * (Nat.choose m r : K) * (x - (r : K)) ^ q) := by
      intro r _
      have h1 : (x - 1) - (r : K) = (x - (r : K)) - 1 := by ring
      rw [h1, ← mul_sub, hdiff_pow (x - (r : K)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [← Finset.mul_sum, ih q (by have := Finset.mem_range.mp hq; omega) x, mul_zero]

/-- Determinant of the `n × n` matrix `W` obtained by omitting column `n - k` from the reversed
Vandermonde matrix of `v : Fin n → K` equals `esymmVec v k * ∏_{i < j} (v i - v j)`. -/
private lemma det_omitted_revVandermonde {n k : ℕ} (hkn : k ≤ n) (v : Fin n → K) :
    Matrix.det (Matrix.of fun i j : Fin n =>
      v i ^ (if j.1 < k then n - j.1 else n - 1 - j.1)) =
      esymmVec v k * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  -- Work in Polynomial K with indeterminate T = Polynomial.X!
  let T : Polynomial K := Polynomial.X
  let vP : Fin (n + 1) → Polynomial K := Fin.snoc (fun i => Polynomial.C (v i)) T
  let Vmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial K) :=
    Matrix.of fun i j => vP i ^ (n - j.1)
  -- Step 1: det Vmat = (∏_{i < j} C(v i - v j)) * ∏ i, (C(v i) - T)
  have hdetV : Vmat.det =
      Polynomial.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j)) *
        ∏ i : Fin n, (Polynomial.C (v i) - T) := by
    have hrv := det_revVandermonde' vP
    have hVeq : Vmat = Matrix.of fun i j : Fin (n + 1) => vP i ^ ((n + 1) - 1 - j.1) := by
      ext i j; simp [Vmat]
    rw [hVeq, hrv, Fin.prod_univ_castSucc]
    have hlast : (∏ j ∈ Finset.Ioi (Fin.last n), (vP (Fin.last n) - vP j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      exfalso
      have := Finset.mem_Ioi.mp hj
      exact not_lt.mpr (Fin.le_last j) this
    rw [hlast, mul_one]
    -- For each i : Fin n, split Ioi i.castSucc into castSucc '' Ioi i and {Fin.last n}
    have hsplit : ∀ i : Fin n,
        (∏ j ∈ Finset.Ioi i.castSucc, (vP i.castSucc - vP j)) =
          (∏ j ∈ Finset.Ioi i, Polynomial.C (v i - v j)) * (Polynomial.C (v i) - T) := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last n) ((Finset.Ioi i).image Fin.castSucc) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
        refine Fin.lastCases ?_ (fun a => ?_) j
        · simp [Fin.castSucc_lt_last]
        · constructor
          · intro hlt
            right
            exact ⟨a, by exact_mod_cast hlt, rfl⟩
          · rintro (h | ⟨b, hb, hba⟩)
            · exact False.elim (Fin.castSucc_ne_last a h)
            · have := Fin.castSucc_injective n hba
              subst this
              exact Fin.castSucc_lt_castSucc_iff.mpr hb
      have hnotmem : Fin.last n ∉ (Finset.Ioi i).image Fin.castSucc := by
        simp
      rw [hset, Finset.prod_insert hnotmem, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [vP]
      · simp [vP]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => (map_prod Polynomial.C _ _).symm
  -- Step 2: Coefficient of T^(n - k) in RHS of hdetV is (-1)^(n - k) * esymmVec v k * Δ(v)
  have hRHS_coeff : Polynomial.coeff Vmat.det (n - k) =
      (-1 : K) ^ (n - k) * esymmVec v k * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
    rw [hdetV, Polynomial.coeff_C_mul]
    have hprod_poly : (∏ i : Fin n, (Polynomial.C (v i) - T)) =
        ∑ u ∈ (Finset.univ : Finset (Fin n)).powerset,
          Polynomial.C ((-1 : K) ^ (n - u.card) * ∏ i ∈ u, v i) * T ^ (n - u.card) := by
      have h1 : ∀ i : Fin n, Polynomial.C (v i) - T = Polynomial.C (v i) + (-T) := fun i => sub_eq_add_neg _ _
      simp_rw [h1]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hcard_sdiff : (Finset.univ \ u).card = n - u.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, hcard_sdiff, neg_eq_neg_one_mul, mul_pow, ← map_prod,
        show (-1 : Polynomial K) = Polynomial.C (-1 : K) by simp, ← map_pow,
        ← mul_assoc, ← map_mul]
      ring
    rw [hprod_poly, Polynomial.finsetSum_coeff]
    rw [← Finset.sum_filter_of_ne (p := fun u => u.card = k)]
    · have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun u => u.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext u; simp [Finset.mem_powersetCard]
      rw [hfilt, esymmVec, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hc : u.card = k := (Finset.mem_powersetCard.mp hu).2
      rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      ring
    · intro u _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne
      by_contra hck
      have hule : u.card ≤ n := by simpa using Finset.card_le_univ u
      have hsub_ne : n - k ≠ n - u.card := by omega
      exact hne (by rw [if_neg hsub_ne, mul_zero])
  -- Step 3: Expand Vmat.det along the last row (Fin.last n) and extract coeff of T^(n - k)!
  have hLHS_coeff : Polynomial.coeff Vmat.det (n - k) =
      (-1 : K) ^ (n + k) *
        Matrix.det (Matrix.of fun i j : Fin n =>
          v i ^ (if j.1 < k then n - j.1 else n - 1 - j.1)) := by
    rw [Matrix.det_succ_row Vmat (Fin.last n), Polynomial.finsetSum_coeff]
    let ck : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hkn⟩
    have hsub_eq : ∀ c : Fin (n + 1),
        (Vmat.submatrix (Fin.last n).succAbove c.succAbove).det =
          Polynomial.C (Matrix.det (Matrix.of fun i j : Fin n =>
            v i ^ (n - (c.succAbove j).1))) := by
      intro c
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      simp [Vmat, vP, Fin.succAbove_last]
    rw [Finset.sum_eq_single ck]
    · rw [hsub_eq ck]
      simp only [Vmat, vP, Matrix.of_apply, Fin.snoc_last, Fin.val_last, ck]
      rw [show (-1 : Polynomial K) ^ (n + k) = Polynomial.C ((-1 : K) ^ (n + k)) by simp]
      rw [mul_assoc, mul_comm (T ^ (n - k)), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, mul_one]
      congr 1; apply congrArg Matrix.det; apply Matrix.ext; intro i j
      simp only [Matrix.of_apply]
      congr 1
      by_cases hjk : j.1 < k
      · rw [if_pos hjk, Fin.succAbove_of_castSucc_lt _ _ (by exact hjk)]
        simp
      · rw [if_neg hjk, Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_lt hjk)]
        simp; omega
    · intro c _ hc
      rw [hsub_eq c]
      simp only [Vmat, vP, Matrix.of_apply, Fin.snoc_last, Fin.val_last]
      rw [show (-1 : Polynomial K) ^ (n + c.1) = Polynomial.C ((-1 : K) ^ (n + c.1)) by simp]
      rw [mul_assoc, mul_comm (T ^ (n - c.1)), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hne : n - k ≠ n - c.1 := by
        have hc_le : c.1 ≤ n := Nat.lt_succ_iff.mp c.2
        have hc_ne : c.1 ≠ k := fun h => hc (Fin.ext h)
        omega
      rw [if_neg hne, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hEq := hLHS_coeff.symm.trans hRHS_coeff
  have hsign : (-1 : K) ^ (n + k) = (-1 : K) ^ (n - k) := by
    have h1 : n + k = (n - k) + 2 * k := by omega
    rw [h1, pow_add, pow_mul]; norm_num
  rw [hsign] at hEq
  have hne : (-1 : K) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hne (by linear_combination hEq)

/-- Key product identity for consecutive differences of `rho`:
`∏_{i < j} (rho i - rho j) = ∏_{j : Fin n} j!`. -/
private lemma prod_rho_diff (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (rho K n i - rho K n j)) =
      ∏ j : Fin n, (j.1.factorial : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiff : ∀ (m : ℕ) (i j : Fin m), rho K m i - rho K m j = (j.1 : K) - (i.1 : K) := by
      intro m i j; simp only [rho]; ring
    simp_rw [hdiff]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast : (∏ j ∈ Finset.Ioi (Fin.last n), ((j.1 : K) - ((Fin.last n).1 : K))) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      exfalso; exact not_lt.mpr (Fin.le_last j) (Finset.mem_Ioi.mp hj)
    rw [hlast, mul_one]
    have hsplit : ∀ i : Fin n,
        (∏ j ∈ Finset.Ioi i.castSucc, ((j.1 : K) - (i.castSucc.1 : K))) =
          (∏ j ∈ Finset.Ioi i, ((j.1 : K) - (i.1 : K))) * ((n : K) - (i.1 : K)) := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last n) ((Finset.Ioi i).image Fin.castSucc) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
        refine Fin.lastCases ?_ (fun a => ?_) j
        · simp [Fin.castSucc_lt_last]
        · constructor
          · intro hlt; right; exact ⟨a, by exact_mod_cast hlt, rfl⟩
          · rintro (h | ⟨b, hb, hba⟩)
            · exact False.elim (Fin.castSucc_ne_last a h)
            · have := Fin.castSucc_injective n hba; subst this
              exact Fin.castSucc_lt_castSucc_iff.mpr hb
      have hnotmem : Fin.last n ∉ (Finset.Ioi i).image Fin.castSucc := by
        simp
      rw [hset, Finset.prod_insert hnotmem, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
      rw [mul_comm]
      simp
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    have ih' : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.1 : K) - (i.1 : K))) =
        ∏ j : Fin n, (j.1.factorial : K) := by
      simpa [hdiff] using ih
    rw [ih']
    congr 1
    -- ∏ i : Fin n, (n - i) = n!
    have hfact : (∏ i : Fin n, ((n : K) - (i.1 : K))) = (n.factorial : K) := by
      have hnat : (∏ i : Fin n, (n - i.1)) = n.factorial := by
        have hbij : (∏ i : Fin n, (n - i.1)) = ∏ r ∈ Finset.range n, (r + 1) := by
          refine Finset.prod_bij (fun i _ => n - 1 - i.1) ?_ ?_ ?_ ?_
          · intro i _; simp [Finset.mem_range]; omega
          · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨⟨n - 1 - r, by omega⟩, Finset.mem_univ _, by simp; omega⟩
          · intro i _; have := i.2; omega
        rw [hbij]
        exact Finset.prod_range_add_one_eq_factorial n
      rw [← hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (le_of_lt i.2)]
    simpa using hfact

/-- Lemma B2: The exact evaluation of `[y^{staircase k}](Δ(y) * jHalfDiag n k)`:
`k! * [y^{staircase k}](Δ(y) * jHalfDiag K n k) = esymmVec (rho K n) k / C(n, k)`. -/
lemma coeff_staircase_vandermonde_jHalfDiag (n k : ℕ) (hkn : k ≤ n) :
    (k.factorial : K) * MvPowerSeries.coeff (staircase k)
        ((vandermondePoly K k : MvPowerSeries (Fin k) K) * jHalfDiag K n k) =
      esymmVec (rho K n) k / (Nat.choose n k : K) := by
  set m := n - k
  -- Define g i (y) = exp(((k - 1)/2 - i) * y) * (sinhOverX K)^m
  let g : Fin k → PowerSeries K := fun i =>
    PowerSeries.rescale (rho K k i) (PowerSeries.exp K) * (sinhOverX K) ^ m
  -- Step 1: Show Δ(y) * jHalfDiag K n k = det (subst (X j) (g i))
  have hdet_form : (vandermondePoly K k : MvPowerSeries (Fin k) K) * jHalfDiag K n k =
      Matrix.det (Matrix.of fun i j : Fin k => PowerSeries.subst (MvPowerSeries.X j) (g i)) := by
    -- First show Δ(y) * ∏_{a < b} sinhOverX(y_a - y_b) = det (exp(rho_i * y_j))
    have hfactor1 : (vandermondePoly K k : MvPowerSeries (Fin k) K) *
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a,
          PowerSeries.subst (MvPowerSeries.X a - MvPowerSeries.X b) (sinhOverX K)) =
        Matrix.det (Matrix.of fun i j : Fin k =>
          PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.rescale (rho K k i) (PowerSeries.exp K))) := by
      -- Combine the two double products over a < b
      have hv_coe : (vandermondePoly K k : MvPowerSeries (Fin k) K) =
          ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (MvPowerSeries.X a - MvPowerSeries.X b) := by
        change MvPolynomial.coeToMvPowerSeries.ringHom (vandermondePoly K k) = _
        simp [vandermondePoly, map_prod, map_sub]
      rw [hv_coe, ← Finset.prod_mul_distrib]
      have hpair_prod : ∀ a : Fin k,
          (∏ b ∈ Finset.Ioi a, (MvPowerSeries.X (R := K) a - MvPowerSeries.X b)) *
            (∏ b ∈ Finset.Ioi a,
              PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) =
          ∏ b ∈ Finset.Ioi a,
            (PowerSeries.subst (MvPowerSeries.X (R := K) a) (PowerSeries.rescale (1/2 : K) (PowerSeries.exp K)) *
              PowerSeries.subst (MvPowerSeries.X (R := K) b) (PowerSeries.rescale (-1/2 : K) (PowerSeries.exp K)) -
             PowerSeries.subst (MvPowerSeries.X (R := K) a) (PowerSeries.rescale (-1/2 : K) (PowerSeries.exp K)) *
              PowerSeries.subst (MvPowerSeries.X (R := K) b) (PowerSeries.rescale (1/2 : K) (PowerSeries.exp K))) := by
        intro a
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ => ?_
        have hsub0 : PowerSeries.HasSubst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) :=
          PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
        have h1 : (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) *
            PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K) =
            PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (PowerSeries.X * sinhOverX K) := by
          rw [PowerSeries.subst_mul hsub0, PowerSeries.subst_X hsub0]
        rw [h1, X_mul_sinhOverX, PowerSeries.subst_sub hsub0]
        -- Use exp(c * (X a - X b)) = exp(c * X a) * exp(-c * X b)!
        have hexp_sub : ∀ c : K,
            PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b)
              (PowerSeries.rescale c (PowerSeries.exp K)) =
            PowerSeries.subst (MvPowerSeries.X a) (PowerSeries.rescale c (PowerSeries.exp K)) *
              PowerSeries.subst (MvPowerSeries.X b) (PowerSeries.rescale (-c) (PowerSeries.exp K)) := by
          intro c
          have hab : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp ‹b ∈ Finset.Ioi a›)
          have hcoeff_single : ∀ (idx : Fin k) (r : K) (e : Fin k →₀ ℕ),
              MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X idx)
                (PowerSeries.rescale r (PowerSeries.exp K))) =
              if e = Finsupp.single idx (e idx) then r ^ (e idx) / ((e idx).factorial : K) else 0 := by
            intro idx r e
            rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X idx)]
            by_cases he : e = Finsupp.single idx (e idx)
            · rw [if_pos he, finsum_eq_single _ (e idx)]
              · have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) idx) ^ (e idx)) = 1 := by
                  conv_lhs => rw [he]
                  rw [MvPowerSeries.X_pow_eq]
                  simp only [Finsupp.single_eq_same]
                  exact MvPowerSeries.coeff_monomial_same _ _
                rw [hX, smul_eq_mul, mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
                simp [div_eq_mul_inv]
              · intro r' hr'
                have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) idx) ^ r') = 0 := by
                  conv_lhs => rw [he]
                  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_ne]
                  intro hEq
                  have := congrArg (fun g : Fin k →₀ ℕ => g idx) hEq
                  simp at this
                  exact hr' this.symm
                rw [hX, smul_eq_mul, mul_zero]
            · rw [if_neg he]
              refine finsum_eq_zero_of_forall_eq_zero fun r' => ?_
              have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) idx) ^ r') = 0 := by
                rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_ne]
                intro hEq; apply he; rw [hEq]; simp
              rw [hX, smul_eq_mul, mul_zero]
          ext e
          rw [PowerSeries.coeff_subst hsub0, MvPowerSeries.coeff_mul]
          -- Compute coeff e ((X a - X b)^r)
          have hpow_coeff : ∀ r : ℕ,
              MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) a - MvPowerSeries.X b) ^ r) =
                if e = Finsupp.single a (e a) + Finsupp.single b (e b) ∧ r = e a + e b then
                  (-1 : K) ^ (e b) * (Nat.choose (e a + e b) (e a) : K)
                else 0 := by
            intro r
            rw [sub_eq_add_neg, add_pow, map_sum]
            have hterm : ∀ j ∈ Finset.range (r + 1),
                MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) a) ^ j * (-MvPowerSeries.X b) ^ (r - j) *
                  (Nat.choose r j : MvPowerSeries (Fin k) K)) =
                if e = Finsupp.single a j + Finsupp.single b (r - j) then
                  (-1 : K) ^ (r - j) * (Nat.choose r j : K)
                else 0 := by
              intro j _
              rw [neg_eq_neg_one_mul, mul_pow, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq]
              have hC1 : ((-1 : MvPowerSeries (Fin k) K) ^ (r - j)) = MvPowerSeries.C ((-1 : K) ^ (r - j)) := by
                simp
              have hC2 : (Nat.choose r j : MvPowerSeries (Fin k) K) = MvPowerSeries.C (Nat.choose r j : K) := by
                simp
              rw [hC1, hC2]
              have hrew : MvPowerSeries.monomial (Finsupp.single a j) (1 : K) *
                  (MvPowerSeries.C ((-1 : K) ^ (r - j)) * MvPowerSeries.monomial (Finsupp.single b (r - j)) 1) *
                  MvPowerSeries.C (Nat.choose r j : K) =
                  MvPowerSeries.C ((-1 : K) ^ (r - j) * (Nat.choose r j : K)) *
                    MvPowerSeries.monomial (Finsupp.single a j + Finsupp.single b (r - j)) (1 : K) := by
                calc MvPowerSeries.monomial (Finsupp.single a j) (1 : K) *
                      (MvPowerSeries.C ((-1 : K) ^ (r - j)) * MvPowerSeries.monomial (Finsupp.single b (r - j)) 1) *
                      MvPowerSeries.C (Nat.choose r j : K)
                    = (MvPowerSeries.C ((-1 : K) ^ (r - j)) * MvPowerSeries.C (Nat.choose r j : K)) *
                        (MvPowerSeries.monomial (Finsupp.single a j) (1 : K) *
                          MvPowerSeries.monomial (Finsupp.single b (r - j)) (1 : K)) := by ring
                  _ = MvPowerSeries.C ((-1 : K) ^ (r - j) * (Nat.choose r j : K)) *
                        MvPowerSeries.monomial (Finsupp.single a j + Finsupp.single b (r - j)) (1 : K) := by
                      rw [← map_mul, MvPowerSeries.monomial_mul_monomial, mul_one]
              rw [hrew, MvPowerSeries.coeff_C_mul]
              by_cases h : e = Finsupp.single a j + Finsupp.single b (r - j)
              · rw [if_pos h, h, MvPowerSeries.coeff_monomial_same, mul_one]
              · rw [if_neg h, MvPowerSeries.coeff_monomial_ne h, mul_zero]
            rw [Finset.sum_congr rfl hterm]
            by_cases hcond : e = Finsupp.single a (e a) + Finsupp.single b (e b) ∧ r = e a + e b
            · rw [if_pos hcond]
              rw [Finset.sum_eq_single (e a)]
              · rw [hcond.2, Nat.add_sub_cancel_left, if_pos hcond.1]
              · intro j _ hne
                rw [if_neg]
                intro hEq
                have := congrArg (fun g : Fin k →₀ ℕ => g a) hEq
                simp [hab] at this
                exact hne this.symm
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
            · rw [if_neg hcond]
              refine Finset.sum_eq_zero fun j hj => if_neg fun hEq => hcond ?_
              have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hea : e a = j := by
                have := congrArg (fun g : Fin k →₀ ℕ => g a) hEq
                simpa [hab] using this
              have heb : e b = r - j := by
                have := congrArg (fun g : Fin k →₀ ℕ => g b) hEq
                simpa [hab.symm] using this
              exact ⟨by rw [hea, heb]; exact hEq, by omega⟩
          -- Evaluate LHS using hpow_coeff
          have hLHS : (∑ᶠ r : ℕ, PowerSeries.coeff r (PowerSeries.rescale c (PowerSeries.exp K)) •
                MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) a - MvPowerSeries.X b) ^ r)) =
              if e = Finsupp.single a (e a) + Finsupp.single b (e b) then
                (c ^ (e a) / ((e a).factorial : K)) * ((-c) ^ (e b) / ((e b).factorial : K))
              else 0 := by
            by_cases he : e = Finsupp.single a (e a) + Finsupp.single b (e b)
            · rw [if_pos he, finsum_eq_single _ (e a + e b)]
              · rw [hpow_coeff, if_pos ⟨he, rfl⟩, smul_eq_mul, PowerSeries.coeff_rescale,
                  PowerSeries.coeff_exp]
                simp only [map_div₀, map_one, map_natCast]
                have h1 : ((e a).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have h2 : ((e b).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have hch : (Nat.choose (e a + e b) (e a) : K) * ((e a).factorial : K) * ((e b).factorial : K) =
                    ((e a + e b).factorial : K) := by
                  have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e a) (e b))
                  rw [Nat.add_sub_cancel_left] at this
                  exact_mod_cast this
                have hch_ne : (Nat.choose (e a + e b) (e a) : K) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
                rw [← hch, pow_add, neg_eq_neg_one_mul c, mul_pow]
                field_simp [h1, h2, hch_ne]
              · intro r hr
                rw [hpow_coeff, if_neg (fun h => hr h.2), smul_zero]
            · rw [if_neg he]
              refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
              rw [hpow_coeff, if_neg (fun h => he h.1), smul_zero]
          -- Evaluate RHS using hcoeff_single
          have hRHS : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
              MvPowerSeries.coeff p.1 (PowerSeries.subst (MvPowerSeries.X a) (PowerSeries.rescale c (PowerSeries.exp K))) *
              MvPowerSeries.coeff p.2 (PowerSeries.subst (MvPowerSeries.X b) (PowerSeries.rescale (-c) (PowerSeries.exp K))) =
              if e = Finsupp.single a (e a) + Finsupp.single b (e b) then
                (c ^ (e a) / ((e a).factorial : K)) * ((-c) ^ (e b) / ((e b).factorial : K))
              else 0 := by
            simp_rw [hcoeff_single]
            by_cases he : e = Finsupp.single a (e a) + Finsupp.single b (e b)
            · rw [if_pos he]
              rw [Finset.sum_eq_single (Finsupp.single a (e a), Finsupp.single b (e b))]
              · simp
              · rintro ⟨e1, e2⟩ hp hne
                rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
                split_ifs with h1 h2
                · dsimp only at h1 h2 hp
                  exfalso; apply hne
                  have ha1 : e1 a = e a := by
                    have := congrArg (fun g : Fin k →₀ ℕ => g a) hp
                    have he2a : e2 a = 0 := by rw [h2]; simp [hab]
                    simp [he2a] at this; exact this
                  have hb2 : e2 b = e b := by
                    have := congrArg (fun g : Fin k →₀ ℕ => g b) hp
                    have he1b : e1 b = 0 := by rw [h1]; simp [hab.symm]
                    simp [he1b] at this; exact this
                  exact Prod.ext (by rw [h1, ha1]) (by rw [h2, hb2])
                · simp
                · simp
                · simp
              · intro hnot
                exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr he.symm))
            · rw [if_neg he]
              refine Finset.sum_eq_zero fun p hp => ?_
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
              split_ifs with h1 h2
              · exfalso; apply he
                have ha1 : p.1 a = e a := by
                  have := congrArg (fun g : Fin k →₀ ℕ => g a) hp
                  have h2a : p.2 a = 0 := by rw [h2]; simp [hab]
                  simp [h2a] at this; exact this
                have hb2 : p.2 b = e b := by
                  have := congrArg (fun g : Fin k →₀ ℕ => g b) hp
                  have h1b : p.1 b = 0 := by rw [h1]; simp [hab.symm]
                  simp [h1b] at this; exact this
                exact hp.symm.trans (by rw [h1, h2, ha1, hb2])
              · simp
              · simp
              · simp
          rw [hLHS, hRHS]
        rw [hexp_sub (1 / 2 : K), hexp_sub (-1 / 2 : K),
          show -(1 / 2 : K) = -1 / 2 by ring, show -(-1 / 2 : K) = 1 / 2 by ring]
      simp_rw [hpair_prod]
      -- Now match with det (exp(((k-1)/2 - i) * X j)) via det_revVandermonde'!
      let u : Fin k → MvPowerSeries (Fin k) K := fun j =>
        PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.rescale (1 : K) (PowerSeries.exp K))
      let w : Fin k → MvPowerSeries (Fin k) K := fun j =>
        PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.rescale (-((k : K) - 1) / 2) (PowerSeries.exp K))
      have hmat : (Matrix.of fun i j : Fin k =>
            PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.rescale (rho K k i) (PowerSeries.exp K))) =
          Matrix.transpose (Matrix.of fun j i : Fin k => u j ^ (k - 1 - i.1)) * Matrix.diagonal w := by
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, u, w]
        rw [← PowerSeries.subst_pow (PowerSeries.HasSubst.X j),
          ← PowerSeries.subst_mul (PowerSeries.HasSubst.X j), rescale_exp_pow, rescale_exp_mul]
        congr 2
        simp only [rho, mul_one]
        have hi : i.1 < k := i.2
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, det_revVandermonde']
      -- Compare ∏_{a < b} (u a - u b) * ∏ j, w j with ∏_{a < b} (exp(X a/2) exp(-X b/2) - exp(-X a/2) exp(X b/2))!
      let eHalf : Fin k → MvPowerSeries (Fin k) K := fun j =>
        PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.rescale (-1 / 2 : K) (PowerSeries.exp K))
      have hw_pow : ∀ j : Fin k, w j = (eHalf j) ^ (k - 1) := by
        intro j
        simp only [w, eHalf]
        rw [← PowerSeries.subst_pow (PowerSeries.HasSubst.X j), rescale_exp_pow]
        congr 2
        have hk1 : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j.2)
        rw [Nat.cast_sub hk1]; push_cast; ring
      have hprod_w : (∏ j : Fin k, w j) =
          ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (eHalf a * eHalf b) := by
        -- Count how many times each j appears in ∏_{a < b} (eHalf a * eHalf b):
        -- j appears (k - 1 - j) times as a, and j times as b, total k - 1 times!
        have hsplit : (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (eHalf a * eHalf b)) =
            (∏ a : Fin k, (eHalf a) ^ (Finset.Ioi a).card) *
              (∏ b : Fin k, (eHalf b) ^ (Finset.Iio b).card) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
          congr 1
          -- Swap double product ∏ a, ∏ b ∈ Ioi a, eHalf b = ∏ b, ∏ a ∈ Iio b, eHalf b
          have h1 : (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, eHalf b) =
              ∏ a : Fin k, ∏ b : Fin k, (if a < b then eHalf b else 1) := by
            refine Finset.prod_congr rfl fun a _ => ?_
            rw [← Finset.prod_filter]
            congr 1; ext b; simp
          have h2 : (∏ b : Fin k, (eHalf b) ^ (Finset.Iio b).card) =
              ∏ b : Fin k, ∏ a : Fin k, (if a < b then eHalf b else 1) := by
            refine Finset.prod_congr rfl fun b _ => ?_
            rw [← Finset.prod_filter, Finset.prod_const]
            congr 2; ext a; simp
          rw [h1, h2, Finset.prod_comm]
        rw [hsplit, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hw_pow j, ← pow_add]
        congr 1
        have hdisj : Disjoint (Finset.Ioi j) (Finset.Iio j) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Ioi, Finset.mem_Iio] at hx1 hx2
          exact lt_asymm hx1 hx2
        have hunion : Finset.Ioi j ∪ Finset.Iio j = Finset.univ.erase j := by
          ext x
          simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
            Finset.mem_univ, and_true]
          constructor
          · rintro (h | h) <;> [exact ne_of_gt h; exact ne_of_lt h]
          · intro h; rcases lt_or_gt_of_ne h with hlt | hgt
            · exact Or.inr hlt
            · exact Or.inl hgt
        have hcard : (Finset.Ioi j).card + (Finset.Iio j).card = k - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
        omega
      rw [hprod_w, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hu_mul : ∀ j : Fin k, u j * eHalf j =
          PowerSeries.subst (MvPowerSeries.X j) (PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K)) := by
        intro j
        simp only [u, eHalf]
        rw [← PowerSeries.subst_mul (PowerSeries.HasSubst.X j), rescale_exp_mul]
        congr 2; norm_num
      calc (PowerSeries.subst (MvPowerSeries.X a) (PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K)) *
              PowerSeries.subst (MvPowerSeries.X b) (PowerSeries.rescale (-1 / 2 : K) (PowerSeries.exp K)) -
            PowerSeries.subst (MvPowerSeries.X a) (PowerSeries.rescale (-1 / 2 : K) (PowerSeries.exp K)) *
              PowerSeries.subst (MvPowerSeries.X b) (PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K)))
          = (u a * eHalf a) * eHalf b - eHalf a * (u b * eHalf b) := by rw [hu_mul a, hu_mul b]
        _ = (u a - u b) * (eHalf a * eHalf b) := by ring
    simp only [jHalfDiag]
    rw [← mul_assoc, hfactor1]
    have hmul_col : Matrix.det (Matrix.of fun i j : Fin k =>
            PowerSeries.subst (MvPowerSeries.X (R := K) j) (PowerSeries.rescale (rho K k i) (PowerSeries.exp K))) *
          (∏ j : Fin k, (PowerSeries.subst (MvPowerSeries.X (R := K) j) (sinhOverX K)) ^ m) =
        Matrix.det ((Matrix.of fun i j : Fin k =>
            PowerSeries.subst (MvPowerSeries.X (R := K) j) (PowerSeries.rescale (rho K k i) (PowerSeries.exp K))) *
          Matrix.diagonal fun j : Fin k => (PowerSeries.subst (MvPowerSeries.X (R := K) j) (sinhOverX K)) ^ m) := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
    rw [hmul_col]
    apply congrArg Matrix.det; apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g]
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.X j),
      PowerSeries.subst_pow (PowerSeries.HasSubst.X j)]
  -- Step 2: Compute coeff d (g i) for every i : Fin k and d : ℕ
  have hg_coeff : ∀ (i : Fin k) (d : ℕ),
      PowerSeries.coeff d (g i) =
        (1 / (((d + m).factorial : K))) *
          ∑ r ∈ Finset.range (m + 1),
            (-1 : K) ^ r * (Nat.choose m r : K) * (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - (r : K)) ^ (d + m) := by
    intro i d
    -- Multiply g i by X ^ m:
    have hXm : PowerSeries.X ^ m * g i =
        ∑ r ∈ Finset.range (m + 1),
          PowerSeries.C ((-1 : K) ^ r * (Nat.choose m r : K)) *
            PowerSeries.rescale (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - (r : K)) (PowerSeries.exp K) := by
      have h1 : PowerSeries.X ^ m * g i =
          PowerSeries.rescale (rho K k i) (PowerSeries.exp K) * (PowerSeries.X * sinhOverX K) ^ m := by
        simp only [g, mul_pow]; ring
      rw [h1, X_mul_sinhOverX]
      -- Factor (exp(X/2) - exp(-X/2)) = exp(X/2) * (1 - exp(-X))
      have hfac : PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K) -
          PowerSeries.rescale (-1 / 2 : K) (PowerSeries.exp K) =
          PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K) *
            (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) := by
        rw [mul_sub, mul_one, rescale_exp_mul]
        congr 2; norm_num
      rw [hfac, mul_pow, ← mul_assoc, rescale_exp_pow, rescale_exp_mul]
      have hrho_shift : rho K k i + (m : K) * (1 / 2 : K) = rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ := by
        simp only [rho, m]
        rw [Nat.cast_sub hkn]; ring
      rw [hrho_shift]
      -- Expand (1 - exp(-X))^m via add_pow
      rw [sub_eq_add_neg, add_comm (1 : PowerSeries K), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, rescale_exp_pow]
      rw [show (-1 : PowerSeries K) = PowerSeries.C (-1 : K) by simp, ← map_pow,
        show (Nat.choose m r : PowerSeries K) = PowerSeries.C (Nat.choose m r : K) by simp]
      calc PowerSeries.rescale (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) (PowerSeries.exp K) *
              (PowerSeries.C ((-1 : K) ^ r) * PowerSeries.rescale ((r : K) * (-1 : K)) (PowerSeries.exp K) *
                PowerSeries.C (Nat.choose m r : K))
          = (PowerSeries.C ((-1 : K) ^ r) * PowerSeries.C (Nat.choose m r : K)) *
              (PowerSeries.rescale (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) (PowerSeries.exp K) *
                PowerSeries.rescale ((r : K) * (-1 : K)) (PowerSeries.exp K)) := by ring
        _ = PowerSeries.C ((-1 : K) ^ r * (Nat.choose m r : K)) *
              PowerSeries.rescale (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - (r : K)) (PowerSeries.exp K) := by
            rw [← map_mul, rescale_exp_mul]; congr 2; ring
    have hcoeff_dm := congrArg (PowerSeries.coeff (d + m)) hXm
    rw [PowerSeries.coeff_X_pow_mul' (p := g i), if_pos (Nat.le_add_left m d),
      Nat.add_sub_cancel] at hcoeff_dm
    rw [hcoeff_dm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [map_inv₀, map_natCast, one_div]
    ring
  -- Step 3: Evaluate Matrix.det (fun i j => coeff (k - j.1) (g i)) via the n × n block-triangular matrix U_diff * W!
  -- First reduce LHS to k! * det M using coeff_staircase_det_subst!
  have hLHS_det : MvPowerSeries.coeff (staircase k)
      ((vandermondePoly K k : MvPowerSeries (Fin k) K) * jHalfDiag K n k) =
      Matrix.det (Matrix.of fun i j : Fin k => PowerSeries.coeff (k - j.1) (g i)) := by
    rw [hdet_form]
    simp only [Matrix.det_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    -- Copy of coeff_staircase_prod_subst for f j = g (σ j)
    classical
    have hcoeff_single : ∀ (a : Fin k) (f : PowerSeries K) (e : Fin k →₀ ℕ),
        MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X a) f) =
          if e = Finsupp.single a (e a) then PowerSeries.coeff (e a) f else 0 := by
      intro a f e
      rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X a)]
      by_cases he : e = Finsupp.single a (e a)
      · rw [if_pos he, finsum_eq_single _ (e a)]
        · have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) a) ^ (e a)) = 1 := by
            conv_lhs => rw [he]
            rw [MvPowerSeries.X_pow_eq]
            simp only [Finsupp.single_eq_same]
            exact MvPowerSeries.coeff_monomial_same _ _
          rw [hX, smul_eq_mul, mul_one]
        · intro r hr
          have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) a) ^ r) = 0 := by
            conv_lhs => rw [he]
            rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_ne]
            intro hEq
            have := congrArg (fun q : Fin k →₀ ℕ => q a) hEq
            simp at this; exact hr this.symm
          rw [hX, smul_eq_mul, mul_zero]
      · rw [if_neg he]
        refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
        have hX : MvPowerSeries.coeff e ((MvPowerSeries.X (R := K) a) ^ r) = 0 := by
          rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_ne]
          intro hEq; apply he; rw [hEq]; simp
        rw [hX, smul_eq_mul, mul_zero]
    have hrest : ∀ (s : Finset (Fin k)) (a : Fin k), a ∉ s → ∀ (e : Fin k →₀ ℕ), e a ≠ 0 →
        MvPowerSeries.coeff e (∏ j ∈ s, PowerSeries.subst (MvPowerSeries.X (R := K) j) (g (σ j))) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro a _ e he
        rw [Finset.prod_empty, MvPowerSeries.coeff_one, if_neg (fun h => he (by simp [h]))]
      | insert b t hb iht =>
        intro a ha e he
        have hab : b ≠ a := fun h => ha (h ▸ Finset.mem_insert_self b t)
        have ha' : a ∉ t := fun h => ha (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hb, MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp1 : p.1 a = 0
        · have hp2 : p.2 a ≠ 0 := by
            intro h2; have := congrArg (fun q : Fin k →₀ ℕ => q a) hp
            simp [hp1, h2] at this; exact he this.symm
          rw [iht a ha' p.2 hp2, mul_zero]
        · rw [hcoeff_single b (g (σ b)) p.1, if_neg, zero_mul]
          intro hEq; have := congrArg (fun q : Fin k →₀ ℕ => q a) hEq
          simp [hab] at this; exact hp1 this
    suffices hgen : ∀ (s : Finset (Fin k)) (d : Fin k →₀ ℕ),
        (∀ j, j ∉ s → d j = 0) →
        MvPowerSeries.coeff d (∏ j ∈ s, PowerSeries.subst (MvPowerSeries.X (R := K) j) (g (σ j))) =
          ∏ j ∈ s, PowerSeries.coeff (d j) (g (σ j)) by
      have h := hgen Finset.univ (staircase k) (fun j hj => (hj (Finset.mem_univ j)).elim)
      rw [h]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      simp only [staircase, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro d hd
      have hd0 : d = 0 := Finsupp.ext fun j => hd j (Finset.notMem_empty j)
      subst hd0; simp
    | insert a s ha ih =>
      intro d hd
      rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul]
      let d1 : Fin k →₀ ℕ := Finsupp.single a (d a)
      let d2 : Fin k →₀ ℕ := d - d1
      have hsum_d : d1 + d2 = d := by
        ext j; by_cases hja : j = a
        · subst hja; simp [d1, d2]
        · simp [d1, d2]
      rw [Finset.sum_eq_single (d1, d2)]
      · rw [hcoeff_single a (g (σ a)) d1, if_pos (by simp [d1]), ih d2 (fun j hj => by
          by_cases hja : j = a
          · subst hja; simp [d1, d2]
          · simp [d1, d2, hja, hd j (by simp [hja, hj])])]
        congr 1
        · simp [d1]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          simp [d1, d2, hja]
      · rintro ⟨e1, e2⟩ hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        dsimp only
        by_cases he2a : e2 a = 0
        · rw [hcoeff_single a (g (σ a)) e1]
          split_ifs with he1
          · exfalso; apply hne
            have he1a : e1 a = d a := by
              have := congrArg (fun q : Fin k →₀ ℕ => q a) hp
              simp [he2a] at this; exact this
            have he1eq : e1 = d1 := by rw [he1, he1a]
            have he2eq : e2 = d2 := by
              ext j; have := congrArg (fun q : Fin k →₀ ℕ => q j) hp
              simp only [Finsupp.coe_add, Pi.add_apply] at this
              by_cases hja : j = a
              · subst hja; simp [d1, d2, he2a]
              · have he1j : e1 j = 0 := by rw [he1]; simp [hja]
                simp [d1, d2, hja, ← this, he1j]
            exact Prod.ext he1eq he2eq
          · simp
        · rw [hrest s a ha e2 he2a, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_d))
  rw [hLHS_det]
  -- Now construct W and U_diff on Fin n × Fin n!
  let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => PowerSeries.coeff (k - j.1) (g i)
  let W : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => rho K n i ^ (if j.1 < k then n - j.1 else n - 1 - j.1)
  let U_diff : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j =>
      if i.1 < k then
        if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + m then (-1 : K) ^ (j.1 - i.1) * (Nat.choose m (j.1 - i.1) : K)
        else 0
      else if i = j then 1 else 0
  have hU_tri : U_diff.BlockTriangular id := by
    intro i j hij
    have hlt : j.1 < i.1 := Fin.lt_def.mp hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [U_diff, Matrix.of_apply]
    by_cases h1 : i.1 < k
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1, if_neg hne]
  have hdetU : U_diff.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [U_diff, Matrix.of_apply]
    by_cases h1 : i.1 < k
    · rw [if_pos h1, if_pos ⟨le_rfl, Nat.le_add_right _ _⟩]; simp
    · rw [if_neg h1]; simp
  -- Reindex U_diff * W by eSplit : Fin k ⊕ Fin m ≃ Fin n
  have hkm : k + m = n := Nat.add_sub_of_le hkn
  let eSplit : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
  let A_blk : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j => ((n - j.1).factorial : K) * M i j
  let D_blk : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j => rho K n ⟨k + i.1, by omega⟩ ^ (m - 1 - j.1)
  let C_blk : Matrix (Fin m) (Fin k) K :=
    Matrix.of fun i j => (U_diff * W) (eSplit (Sum.inr i)) (eSplit (Sum.inl j))
  have hblock : Matrix.reindex eSplit.symm eSplit.symm (U_diff * W) =
      Matrix.fromBlocks A_blk 0 C_blk D_blk := by
    apply Matrix.ext; rintro (i | i) (j | j)
    · -- Top-left block (i : Fin k, j : Fin k)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, U_diff, W, A_blk, M, Matrix.of_apply]
      have hei : (eSplit (Sum.inl i)).1 = i.1 := by simp [eSplit]
      have hej : (eSplit (Sum.inl j)).1 = j.1 := by simp [eSplit]
      simp_rw [if_pos (by omega : (eSplit (Sum.inl i)).1 < k)]
      -- Rewrite sum over t : Fin n as sum over r ∈ range (m + 1) with t = i + r
      have hsum : ∑ t : Fin n,
          (if (eSplit (Sum.inl i)).1 ≤ t.1 ∧ t.1 ≤ (eSplit (Sum.inl i)).1 + m then
            (-1 : K) ^ (t.1 - (eSplit (Sum.inl i)).1) *
              (Nat.choose m (t.1 - (eSplit (Sum.inl i)).1) : K) else 0) *
          rho K n t ^ (if (eSplit (Sum.inl j)).1 < k then n - (eSplit (Sum.inl j)).1
            else n - 1 - (eSplit (Sum.inl j)).1) =
          ∑ r ∈ Finset.range (m + 1),
            (-1 : K) ^ r * (Nat.choose m r : K) *
              (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - (r : K)) ^ (n - j.1) := by
        rw [← Finset.sum_filter_of_ne (p := fun t : Fin n => i.1 ≤ t.1 ∧ t.1 ≤ i.1 + m)]
        · refine Finset.sum_bij (fun t _ => t.1 - i.1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp only [Finset.mem_range]; omega
          · intro t₁ ht₁ t₂ ht₂ hEq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            exact Fin.ext (by omega)
          · intro r hr; simp only [Finset.mem_range] at hr
            have hlt : i.1 + r < n := by have := i.2; omega
            refine ⟨⟨i.1 + r, hlt⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [hei, hej, if_pos ht, if_pos j.2]
            have hrho_t : rho K n t = rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - ((t.1 - i.1 : ℕ) : K) := by
              simp only [rho]
              rw [Nat.cast_sub ht.1]; ring
            rw [hrho_t]
        · intro t _ hne
          by_contra h
          rw [hei] at hne
          exact hne (by simp [h])
      rw [hsum, hg_coeff i (k - j.1)]
      have hdeg : k - j.1 + m = n - j.1 := by have := j.2; omega
      rw [hdeg]
      have hfact_ne : ((n - j.1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfact_ne]
    · -- Top-right block (i : Fin k, j : Fin m) = 0!
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply, U_diff, W, Matrix.of_apply]
      have hei : (eSplit (Sum.inl i)).1 = i.1 := by simp [eSplit]
      have hej : (eSplit (Sum.inr j)).1 = k + j.1 := by simp [eSplit]
      simp_rw [if_pos (by omega : (eSplit (Sum.inl i)).1 < k)]
      have hsum : ∑ t : Fin n,
          (if (eSplit (Sum.inl i)).1 ≤ t.1 ∧ t.1 ≤ (eSplit (Sum.inl i)).1 + m then
            (-1 : K) ^ (t.1 - (eSplit (Sum.inl i)).1) *
              (Nat.choose m (t.1 - (eSplit (Sum.inl i)).1) : K) else 0) *
          rho K n t ^ (if (eSplit (Sum.inr j)).1 < k then n - (eSplit (Sum.inr j)).1
            else n - 1 - (eSplit (Sum.inr j)).1) =
          ∑ r ∈ Finset.range (m + 1),
            (-1 : K) ^ r * (Nat.choose m r : K) *
              (rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - (r : K)) ^ (m - 1 - j.1) := by
        rw [← Finset.sum_filter_of_ne (p := fun t : Fin n => i.1 ≤ t.1 ∧ t.1 ≤ i.1 + m)]
        · refine Finset.sum_bij (fun t _ => t.1 - i.1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp only [Finset.mem_range]; omega
          · intro t₁ ht₁ t₂ ht₂ hEq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            exact Fin.ext (by omega)
          · intro r hr; simp only [Finset.mem_range] at hr
            have hlt : i.1 + r < n := by have := i.2; omega
            refine ⟨⟨i.1 + r, hlt⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [hei, hej, if_pos ht, if_neg (by omega)]
            have hrho_t : rho K n t = rho K n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ - ((t.1 - i.1 : ℕ) : K) := by
              simp only [rho]
              rw [Nat.cast_sub ht.1]; ring
            have hexp : n - 1 - (k + j.1) = m - 1 - j.1 := by omega
            rw [hrho_t, hexp]
        · intro t _ hne
          by_contra h
          rw [hei] at hne
          exact hne (by simp [h])
      rw [hsum]
      exact backward_diff_pow_eq_zero m (m - 1 - j.1) (by have := j.2; omega) _
    · -- Bottom-left block: matches C_blk by definition!
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, C_blk]
    · -- Bottom-right block (i : Fin m, j : Fin m): matches D_blk!
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, U_diff, W, D_blk, Matrix.of_apply]
      have hei : (eSplit (Sum.inr i)).1 = k + i.1 := by simp [eSplit]
      have hej : (eSplit (Sum.inr j)).1 = k + j.1 := by simp [eSplit]
      simp_rw [if_neg (by omega : ¬(eSplit (Sum.inr i)).1 < k)]
      rw [Finset.sum_eq_single (eSplit (Sum.inr i))]
      · rw [if_pos rfl, one_mul, hej, if_neg (by omega)]
        have hexp : n - 1 - (k + j.1) = m - 1 - j.1 := by omega
        have hi_eq : eSplit (Sum.inr i) = ⟨k + i.1, by omega⟩ := Fin.ext hei
        rw [hi_eq, hexp]
      · intro t _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  -- Take determinants!
  have hdet_A : A_blk.det = (∏ j : Fin k, ((n - j.1).factorial : K)) * M.det := by
    have hmul : A_blk = M * Matrix.diagonal fun j : Fin k => ((n - j.1).factorial : K) := by
      apply Matrix.ext; intro i j
      simp [A_blk, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  have hdet_D : D_blk.det = ∏ j : Fin m, (j.1.factorial : K) := by
    rw [det_revVandermonde' (fun i : Fin m => rho K n ⟨k + i.1, by omega⟩)]
    have hdiff_m : ∀ a b : Fin m,
        rho K n ⟨k + a.1, by omega⟩ - rho K n ⟨k + b.1, by omega⟩ = rho K m a - rho K m b := by
      intro a b; simp only [rho]; push_cast; ring
    simp_rw [hdiff_m]
    exact prod_rho_diff m
  have hdet_W_lhs : W.det =
      (∏ j : Fin k, ((n - j.1).factorial : K)) * M.det * (∏ j : Fin m, (j.1.factorial : K)) := by
    have h1 : W.det = (U_diff * W).det := by rw [Matrix.det_mul, hdetU, one_mul]
    rw [h1, ← Matrix.det_reindex_self eSplit.symm (U_diff * W), hblock,
      Matrix.det_fromBlocks_zero₁₂, hdet_A, hdet_D]
  have hdet_W_rhs : W.det = esymmVec (rho K n) k * (∏ j : Fin n, (j.1.factorial : K)) := by
    rw [det_omitted_revVandermonde hkn (rho K n), prod_rho_diff n]
  -- Telescoping factorial identity in ℕ:
  -- (∏ j : Fin k, (n - j)!) * (∏ j : Fin m, j!) = (∏ j : Fin n, j!) * (C(n, k) * k!)
  have htele_nat : (∏ j : Fin k, (n - j.1).factorial) * (∏ j : Fin m, j.1.factorial) =
      (∏ j : Fin n, j.1.factorial) * (Nat.choose n k * k.factorial) := by
    -- Multiply both sides by m.factorial (nonzero)!
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
    -- Split ∏ j : Fin n, j! into j < m and m ≤ j < n
    have hsplit_n : (∏ j : Fin n, j.1.factorial) * n.factorial =
        (∏ j : Fin k, (n - j.1).factorial) * (∏ j : Fin m, j.1.factorial) * m.factorial := by
      -- LHS = ∏ r ∈ range (n + 1), r!
      -- Split range (n + 1) at m + 1: range (m + 1) and Ico (m + 1) (n + 1)
      have hL : (∏ j : Fin n, j.1.factorial) * n.factorial =
          ∏ r ∈ Finset.range (n + 1), r.factorial := by
        rw [Finset.prod_range_succ, Fin.prod_univ_eq_prod_range]
      have hM : (∏ j : Fin m, j.1.factorial) * m.factorial =
          ∏ r ∈ Finset.range (m + 1), r.factorial := by
        rw [Finset.prod_range_succ, Fin.prod_univ_eq_prod_range]
      have hK : (∏ j : Fin k, (n - j.1).factorial) =
          ∏ r ∈ Finset.Ico (m + 1) (n + 1), r.factorial := by
        refine Finset.prod_bij (fun j _ => n - j.1) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_Ico]; have := j.2; omega
        · intro j₁ _ j₂ _ h; have := j₁.2; have := j₂.2; exact Fin.ext (by omega)
        · intro r hr; simp only [Finset.mem_Ico] at hr
          exact ⟨⟨n - r, by omega⟩, Finset.mem_univ _, by simp; omega⟩
        · intro _ _; rfl
      rw [hL, mul_assoc, hM, hK, mul_comm, ← Finset.prod_union]
      · congr 1; ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
    have hch : Nat.choose n k * k.factorial * m.factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkn
    calc (∏ j : Fin k, (n - j.1).factorial) * (∏ j : Fin m, j.1.factorial) * m.factorial
        = (∏ j : Fin n, j.1.factorial) * n.factorial := hsplit_n.symm
      _ = (∏ j : Fin n, j.1.factorial) * (Nat.choose n k * k.factorial * m.factorial) := by rw [hch]
      _ = (∏ j : Fin n, j.1.factorial) * (Nat.choose n k * k.factorial) * m.factorial := by ring
  have htele : (∏ j : Fin k, ((n - j.1).factorial : K)) * (∏ j : Fin m, (j.1.factorial : K)) =
      (∏ j : Fin n, (j.1.factorial : K)) * ((Nat.choose n k : K) * (k.factorial : K)) := by
    exact_mod_cast htele_nat
  have hW := hdet_W_lhs.symm.trans hdet_W_rhs
  have hprod_ne : (∏ j : Fin n, (j.1.factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : (Nat.choose n k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hEq : (∏ j : Fin n, (j.1.factorial : K)) * ((Nat.choose n k : K) * ((k.factorial : K) * M.det)) =
      (∏ j : Fin n, (j.1.factorial : K)) * esymmVec (rho K n) k := by
    calc (∏ j : Fin n, (j.1.factorial : K)) * ((Nat.choose n k : K) * ((k.factorial : K) * M.det))
        = ((∏ j : Fin n, (j.1.factorial : K)) * ((Nat.choose n k : K) * (k.factorial : K))) * M.det := by ring
      _ = ((∏ j : Fin k, ((n - j.1).factorial : K)) * (∏ j : Fin m, (j.1.factorial : K))) * M.det := by rw [htele]
      _ = (∏ j : Fin k, ((n - j.1).factorial : K)) * M.det * (∏ j : Fin m, (j.1.factorial : K)) := by ring
      _ = esymmVec (rho K n) k * (∏ j : Fin n, (j.1.factorial : K)) := hW
      _ = (∏ j : Fin n, (j.1.factorial : K)) * esymmVec (rho K n) k := by ring
  have hEq2 := mul_left_cancel₀ hprod_ne hEq
  exact eq_div_of_mul_eq hch_ne (by linear_combination hEq2)

end LemmaB2

end Stage2C

namespace Stage3
/-- Flatten a matrix into its `(Fin n × Fin n) → K` coordinate map without `Matrix`/`Fun` diamonds. -/
def matCoords {n : ℕ} {K : Type*} (A : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → K :=
  fun p => A p.1 p.2

/-- Entrywise ring-hom map preserves matrix multiplication. -/
lemma map_matrix_mul {ι R S : Type*} [Fintype ι] [Semiring R] [Semiring S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (f : F) (A B : Matrix ι ι R) :
    (A * B).map f = A.map f * B.map f := by
  apply Matrix.ext; intro i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Entrywise ring-hom map preserves the identity matrix. -/
lemma map_matrix_one {ι R S : Type*} [DecidableEq ι] [Semiring R] [Semiring S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (f : F) :
    (1 : Matrix ι ι R).map f = (1 : Matrix ι ι S) := by
  apply Matrix.ext; intro i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Entrywise `AlgHom` preserves `Matrix.det`. -/
lemma algHom_map_det {ι R A B : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (M : Matrix ι ι A) :
    f M.det = (M.map f).det :=
  RingHom.map_det f.toRingHom M

-- ============================================================================
-- Section 3.1: Basic helpers for multiFactorial, multiDegree, seriesPolyPair,
-- and pairing duality `eval_applyPowerSeriesDiff`
-- ============================================================================

section PairingDuality

lemma multiFactorial_eq_prod_univ {ι : Type*} [Fintype ι] (d : ι →₀ ℕ) :
    multiFactorial d = ∏ i : ι, (d i).factorial := by
  unfold multiFactorial
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi]; simp

lemma multiDegree_eq_sum_univ {ι : Type*} [Fintype ι] (d : ι →₀ ℕ) :
    multiDegree d = ∑ i : ι, d i := by
  unfold multiDegree Finsupp.sum
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  exact Finsupp.notMem_support_iff.mp hi

lemma multiDegree_add {ι : Type*} (a b : ι →₀ ℕ) :
    multiDegree (a + b) = multiDegree a + multiDegree b := by
  unfold multiDegree
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma multiDegree_single {ι : Type*} (i : ι) (n : ℕ) :
    multiDegree (Finsupp.single i n) = n := by
  unfold multiDegree
  exact Finsupp.sum_single_index rfl

lemma multiDegree_zero {ι : Type*} :
    multiDegree (0 : ι →₀ ℕ) = 0 := by
  unfold multiDegree; simp

lemma multiDegree_eq_zero_iff {ι : Type*} (d : ι →₀ ℕ) :
    multiDegree d = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    unfold multiDegree Finsupp.sum at h
    by_contra hi
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
    have hle : d i ≤ ∑ x ∈ d.support, d x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    rw [h] at hle
    exact hi (Nat.eq_zero_of_le_zero hle)
  · rintro rfl; exact multiDegree_zero

lemma seriesPolyPair_add {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) (P Q : MvPolynomial ι K) :
    seriesPolyPair F (P + Q) = seriesPolyPair F P + seriesPolyPair F Q := by
  classical
  unfold seriesPolyPair
  have hP : ∑ α ∈ P.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α P * (multiFactorial α : K) =
      ∑ α ∈ P.support ∪ Q.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α P * (multiFactorial α : K) :=
    Finset.sum_subset Finset.subset_union_left (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul])
  have hQ : ∑ α ∈ Q.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α Q * (multiFactorial α : K) =
      ∑ α ∈ P.support ∪ Q.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α Q * (multiFactorial α : K) :=
    Finset.sum_subset Finset.subset_union_right (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul])
  have hPQ : ∑ α ∈ (P + Q).support, MvPowerSeries.coeff α F * MvPolynomial.coeff α (P + Q) * (multiFactorial α : K) =
      ∑ α ∈ P.support ∪ Q.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α (P + Q) * (multiFactorial α : K) :=
    Finset.sum_subset MvPolynomial.support_add (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul])
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_add]; ring

lemma seriesPolyPair_smul {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) (c : K) (P : MvPolynomial ι K) :
    seriesPolyPair F (c • P) = c * seriesPolyPair F P := by
  classical
  unfold seriesPolyPair
  have hcp : ∑ α ∈ (c • P).support, MvPowerSeries.coeff α F * MvPolynomial.coeff α (c • P) * (multiFactorial α : K) =
      ∑ α ∈ P.support, MvPowerSeries.coeff α F * MvPolynomial.coeff α (c • P) * (multiFactorial α : K) :=
    Finset.sum_subset MvPolynomial.support_smul (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul])
  rw [hcp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

lemma seriesPolyPair_zero {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) :
    seriesPolyPair F 0 = 0 := by
  simp [seriesPolyPair]

lemma seriesPolyPair_sum {ι α : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) (s : Finset α) (f : α → MvPolynomial ι K) :
    seriesPolyPair F (∑ a ∈ s, f a) = ∑ a ∈ s, seriesPolyPair F (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seriesPolyPair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesPolyPair_add, ih]

lemma seriesPolyPair_monomial {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) (d : ι →₀ ℕ) (c : K) :
    seriesPolyPair F (MvPolynomial.monomial d c) = MvPowerSeries.coeff d F * c * (multiFactorial d : K) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [seriesPolyPair_zero]
  · unfold seriesPolyPair
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma polyPair_add_left {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (Q₁ Q₂ P : MvPolynomial ι K) :
    polyPair (Q₁ + Q₂) P = polyPair Q₁ P + polyPair Q₂ P := by
  simp only [polyPair, seriesPolyPair, MvPolynomial.coe_add, map_add, add_mul, Finset.sum_add_distrib]

lemma polyPair_smul_left {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (c : K) (Q P : MvPolynomial ι K) :
    polyPair (c • Q) P = c * polyPair Q P := by
  simp only [polyPair, seriesPolyPair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hcoeff : MvPowerSeries.coeff α ((c • Q : MvPolynomial ι K) : MvPowerSeries ι K) =
      c * MvPowerSeries.coeff α (Q : MvPowerSeries ι K) := by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_smul, smul_eq_mul]
  rw [hcoeff]; ring

lemma polyPair_sum_left {ι α : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (s : Finset α) (f : α → MvPolynomial ι K) (P : MvPolynomial ι K) :
    polyPair (∑ a ∈ s, f a) P = ∑ a ∈ s, polyPair (f a) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyPair, seriesPolyPair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyPair_add_left, ih]

/-- Shift a multivariate polynomial `P(X)` by a point `A : ι → K`, giving `P(A + X)`. -/
noncomputable def shiftPoly {ι : Type*} {K : Type u} [CommRing K]
    (A : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval fun i => MvPolynomial.C (A i) + MvPolynomial.X i

lemma coeff_shiftPoly_monomial {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} [CommRing K]
    (A : ι → K) (β α : ι →₀ ℕ) :
    MvPolynomial.coeff α (shiftPoly A (MvPolynomial.monomial β (1 : K))) =
      if α ≤ β then ∏ i : ι, (Nat.choose (β i) (α i) : K) * (A i) ^ (β i - α i) else 0 := by
  have hmon : shiftPoly A (MvPolynomial.monomial β (1 : K)) =
      ∏ i : ι, (MvPolynomial.C (A i) + MvPolynomial.X i) ^ (β i) := by
    simp only [shiftPoly, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hmon]
  have hsingle : ∀ (i : ι) (n : ℕ) (e : ι →₀ ℕ),
      MvPolynomial.coeff e ((MvPolynomial.C (A i) + MvPolynomial.X i) ^ n) =
        if e = Finsupp.single i (e i) ∧ e i ≤ n then
          (Nat.choose n (e i) : K) * (A i) ^ (n - e i)
        else 0 := by
    intro i n e
    rw [add_comm, add_pow, MvPolynomial.coeff_sum]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        MvPolynomial.coeff e (MvPolynomial.X i ^ r * MvPolynomial.C (A i) ^ (n - r) * ((n.choose r : ℕ) : MvPolynomial ι K)) =
          if e = Finsupp.single i r then (Nat.choose n r : K) * (A i) ^ (n - r) else 0 := by
      intro r _
      have hrew : MvPolynomial.X (R := K) i ^ r * MvPolynomial.C (A i) ^ (n - r) * ((Nat.choose n r : ℕ) : MvPolynomial ι K) =
          MvPolynomial.monomial (Finsupp.single i r) ((Nat.choose n r : K) * (A i) ^ (n - r)) := by
        rw [← map_pow, show ((Nat.choose n r : ℕ) : MvPolynomial ι K) = MvPolynomial.C (Nat.choose n r : K) by simp,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, MvPolynomial.C_apply]
        simp only [MvPolynomial.monomial_mul, add_zero, zero_add]
        congr 1; ring
      rw [hrew, MvPolynomial.coeff_monomial]
      by_cases h : e = Finsupp.single i r
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hcond : e = Finsupp.single i (e i) ∧ e i ≤ n
    · rw [if_pos hcond, Finset.sum_eq_single (e i)]
      · rw [if_pos hcond.1]
      · intro r _ hr; rw [if_neg]
        intro hEq; have := congrArg (fun q : ι →₀ ℕ => q i) hEq
        simp at this; exact hr this.symm
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2)))
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun r hr => if_neg fun hEq => hcond ?_
      have hle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hei : e i = r := by have := congrArg (fun q : ι →₀ ℕ => q i) hEq; simpa using this
      exact ⟨by rw [hei]; exact hEq, by omega⟩
  have hgen : ∀ (s : Finset ι) (e : ι →₀ ℕ),
      MvPolynomial.coeff e (∏ i ∈ s, (MvPolynomial.C (A i) + MvPolynomial.X i) ^ (β i)) =
        if (∀ i, i ∉ s → e i = 0) ∧ (∀ i ∈ s, e i ≤ β i) then
          ∏ i ∈ s, (Nat.choose (β i) (e i) : K) * (A i) ^ (β i - e i)
        else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro e
      simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
        IsEmpty.forall_iff]
      by_cases he : e = 0
      · subst he; simp
      · have hne : ¬((∀ i, e i = 0) ∧ ∀ _i : ι, True) := fun h => he (Finsupp.ext h.1)
        rw [if_neg hne, MvPolynomial.coeff_one, if_neg (Ne.symm he)]
    | insert a s ha ih =>
      intro e
      rw [Finset.prod_insert ha, MvPolynomial.coeff_mul]
      let e1 : ι →₀ ℕ := Finsupp.single a (e a)
      let e2 : ι →₀ ℕ := e - e1
      have hsum_e : e1 + e2 = e := by
        ext i; by_cases hia : i = a
        · subst hia; simp [e1, e2]
        · simp [e1, e2, hia]
      have hother : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, p ≠ (e1, e2) →
          MvPolynomial.coeff p.1 ((MvPolynomial.C (A a) + MvPolynomial.X a) ^ (β a)) *
            MvPolynomial.coeff p.2 (∏ i ∈ s, (MvPolynomial.C (A i) + MvPolynomial.X i) ^ (β i)) = 0 := by
        rintro ⟨p1, p2⟩ hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        dsimp only
        rw [hsingle, ih]
        split_ifs with h1 h2
        · exfalso; apply hne
          have hp2a : p2 a = 0 := h2.1 a ha
          have hp1a : p1 a = e a := by
            have := congrArg (fun q : ι →₀ ℕ => q a) hp
            simp [hp2a] at this; exact this
          have hp1eq : p1 = e1 := by rw [h1.1, hp1a]
          have hp2eq : p2 = e2 := by
            ext i
            have := congrArg (fun q : ι →₀ ℕ => q i) hp
            simp only [Finsupp.coe_add, Pi.add_apply] at this
            by_cases hia : i = a
            · subst hia; simp [e1, e2, hp2a]
            · have hp1i : p1 i = 0 := by rw [h1.1]; simp [hia]
              simp [e1, e2, hia, ← this, hp1i]
          exact Prod.ext hp1eq hp2eq
        · simp
        · simp
        · simp
      rw [Finset.sum_eq_single (e1, e2) hother (fun hnot => False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_e)))]
      rw [hsingle, ih]
      have hiff : ((e1 = Finsupp.single a (e1 a) ∧ e1 a ≤ β a) ∧
          ((∀ i, i ∉ s → e2 i = 0) ∧ (∀ i ∈ s, e2 i ≤ β i))) ↔
          ((∀ i, i ∉ insert a s → e i = 0) ∧ (∀ i ∈ insert a s, e i ≤ β i)) := by
        constructor
        · rintro ⟨⟨_, ha_le⟩, ⟨hzero, hle⟩⟩
          constructor
          · intro i hi
            have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
            have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
            have := hzero i his
            simpa [e1, e2, hia] using this
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | his
            · simpa [e1] using ha_le
            · have hia : i ≠ a := fun h => ha (h ▸ his)
              have := hle i his
              simpa [e1, e2, hia] using this
        · rintro ⟨hzero, hle⟩
          refine ⟨⟨by simp [e1], by simpa [e1] using hle a (Finset.mem_insert_self a s)⟩, ?_, ?_⟩
          · intro i his
            by_cases hia : i = a
            · subst hia; simp [e1, e2]
            · have hi : i ∉ insert a s := by simp [hia, his]
              simp [e1, e2, hia, hzero i hi]
          · intro i his
            have hia : i ≠ a := fun h => ha (h ▸ his)
            simpa [e1, e2, hia] using hle i (Finset.mem_insert_of_mem his)
      by_cases hcond : (∀ i, i ∉ insert a s → e i = 0) ∧ (∀ i ∈ insert a s, e i ≤ β i)
      · have hcond' := hiff.mpr hcond
        rw [if_pos hcond, if_pos hcond'.1, if_pos hcond'.2, Finset.prod_insert ha]
        congr 1
        · simp [e1]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [e1, e2, hia]
      · rw [if_neg hcond]
        by_cases h1 : e1 = Finsupp.single a (e1 a) ∧ e1 a ≤ β a
        · rw [if_pos h1, if_neg (fun h2 => hcond (hiff.mp ⟨h1, h2⟩)), mul_zero]
        · rw [if_neg h1, zero_mul]
  have hu := hgen Finset.univ α
  rw [hu]
  have hiff : ((∀ i : ι, i ∉ (Finset.univ : Finset ι) → α i = 0) ∧ ∀ i ∈ (Finset.univ : Finset ι), α i ≤ β i) ↔ α ≤ β := by
    simp [Finsupp.le_def]
  by_cases hle : α ≤ β
  · rw [if_pos hle, if_pos (hiff.mpr hle)]
  · rw [if_neg hle, if_neg (fun h => hle (hiff.mp h))]

/-- Pairing duality: evaluating `F(∂) P` at `A` equals pairing `F` with `P(A + Y)`. -/
lemma eval_applyPowerSeriesDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type u} [Field K] [CharZero K]
    (F : MvPowerSeries ι K) (P : MvPolynomial ι K) (A : ι → K) :
    MvPolynomial.eval A (applyPowerSeriesDiff F P) = seriesPolyPair F (shiftPoly A P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, seriesPolyPair_add, hp, hq]
  | monomial β c =>
    have hsmul : MvPolynomial.monomial β c = c • MvPolynomial.monomial β (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      map_smul, seriesPolyPair_smul]
    congr 1
    -- Check on monomial β 1
    have hLHS : MvPolynomial.eval A (applyPowerSeriesDiff F (MvPolynomial.monomial β (1 : K))) =
        ∑ α ∈ Finset.Iic β, MvPowerSeries.coeff α F *
          ((multiFactorial β : K) / (multiFactorial (β - α) : K)) *
          ∏ i : ι, (A i) ^ (β i - α i) := by
      change MvPolynomial.eval A (∑ d ∈ (MvPolynomial.monomial β (1 : K)).support,
        MvPolynomial.coeff d (MvPolynomial.monomial β (1 : K)) •
          ∑ α ∈ Finset.Iic d,
            (MvPowerSeries.coeff α F * ((multiFactorial d : K) / (multiFactorial (d - α) : K))) •
              MvPolynomial.monomial (d - α) (1 : K)) = _
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, if_pos rfl, one_smul, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul]
      congr 1
      unfold Finsupp.prod
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h0 : (β - α) i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [h0]
    rw [hLHS]
    unfold seriesPolyPair
    have hsub : (shiftPoly A (MvPolynomial.monomial β (1 : K))).support ⊆ Finset.Iic β := by
      intro α hα
      rw [MvPolynomial.mem_support_iff, coeff_shiftPoly_monomial] at hα
      by_contra hnot
      rw [Finset.mem_Iic] at hnot
      exact hα (if_neg hnot)
    rw [Finset.sum_subset hsub (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hle : α ≤ β := Finset.mem_Iic.mp hα
    rw [coeff_shiftPoly_monomial, if_pos hle, mul_assoc, mul_assoc]
    congr 1
    rw [multiFactorial_eq_prod_univ β, multiFactorial_eq_prod_univ (β - α),
      multiFactorial_eq_prod_univ α, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod]
    have hdenom : (∏ i : ι, (((β - α) i).factorial : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_mul_eq_mul_div, div_eq_iff hdenom]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : α i ≤ β i := Finsupp.le_def.mp hle i
    have hch : (Nat.choose (β i) (α i) : K) * ((α i).factorial : K) * ((β i - α i).factorial : K) =
        ((β i).factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    calc ((β i).factorial : K) * (A i) ^ (β i - α i)
        = ((Nat.choose (β i) (α i) : K) * ((α i).factorial : K) * ((β i - α i).factorial : K)) * (A i) ^ (β i - α i) := by rw [hch]
      _ = (Nat.choose (β i) (α i) : K) * (A i) ^ (β i - α i) * ((α i).factorial : K) * ((β i - α i).factorial : K) := by ring

end PairingDuality

-- ============================================================================
-- Section 3.2: Linear substitutions on polynomials & power series, and
-- adjointness under `seriesPolyPair`
-- ============================================================================

section LinearSubstAdjoint

/-- Linear change of variables `X i ↦ ∑ j, M i j • X j` on polynomials. -/
noncomputable def linearSubst {ι : Type*} [Fintype ι] {K : Type u} [CommRing K]
    (M : Matrix ι ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval fun i => ∑ j : ι, M i j • MvPolynomial.X j

lemma hasSubst_linear {ι : Type*} [Fintype ι] {K : Type u} [CommRing K]
    (M : Matrix ι ι K) :
    MvPowerSeries.HasSubst (fun i : ι => ∑ j : ι, M i j • MvPowerSeries.X (R := K) j) := by
  refine ⟨fun i => ?_, fun _ => Set.toFinite _⟩
  have h0 : MvPowerSeries.constantCoeff (∑ j : ι, M i j • MvPowerSeries.X (R := K) j) = 0 := by
    simp [map_sum]
  rw [h0]; exact IsNilpotent.zero

/-- Linear change of variables `X i ↦ ∑ j, M i j • X j` on power series. -/
noncomputable def linearSubstPS {ι : Type*} [Fintype ι] {K : Type u} [CommRing K]
    (M : Matrix ι ι K) : MvPowerSeries ι K →ₐ[K] MvPowerSeries ι K :=
  MvPowerSeries.substAlgHom (hasSubst_linear M)

/-- Degree-`m` homogeneous component of a power series, as a polynomial (when `ι` is finite). -/
noncomputable def homogPart {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} [CommRing K]
    (m : ℕ) (F : MvPowerSeries ι K) : MvPolynomial ι K :=
  ∑ d ∈ (Finset.univ : Finset (ι → Fin (m + 1))).image
      (fun f => ∑ i : ι, Finsupp.single i (f i).1) |>.filter (fun d => multiDegree d = m),
    MvPolynomial.monomial d (MvPowerSeries.coeff d F)

lemma mem_degFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (d : ι →₀ ℕ)
    (hd : multiDegree d = m) :
    d ∈ ((Finset.univ : Finset (ι → Fin (m + 1))).image
      (fun f => ∑ i : ι, Finsupp.single i (f i).1)).filter (fun d => multiDegree d = m) := by
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨fun i => ⟨d i, ?_⟩, Finset.mem_univ _, ?_⟩, hd⟩
  · have hle : d i ≤ m := by
      rw [← hd, multiDegree_eq_sum_univ]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · ext i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma coeff_homogPart {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} [CommRing K]
    (m : ℕ) (F : MvPowerSeries ι K) (d : ι →₀ ℕ) :
    MvPolynomial.coeff d (homogPart m F) = if multiDegree d = m then MvPowerSeries.coeff d F else 0 := by
  unfold homogPart
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : multiDegree d = m
  · rw [if_pos hd, Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact False.elim (hnot (mem_degFinset m d hd))
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : multiDegree b = m := (Finset.mem_filter.mp hb).2
    rw [if_neg]; rintro rfl; exact hd hbm

lemma isHomogeneous_homogPart {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} [CommRing K]
    (m : ℕ) (F : MvPowerSeries ι K) :
    (homogPart m F).IsHomogeneous m := by
  intro d hd
  rw [coeff_homogPart] at hd
  by_contra hne
  have hm : multiDegree d ≠ m := by
    intro h; apply hne
    simpa [Finsupp.weight_apply, multiDegree] using h
  exact hd (if_neg hm)

lemma isHomogeneous_iff_multiDegree {ι : Type*} {K : Type u} [CommRing K]
    (m : ℕ) (P : MvPolynomial ι K) :
    P.IsHomogeneous m ↔ ∀ d, MvPolynomial.coeff d P ≠ 0 → multiDegree d = m := by
  constructor
  · intro h d hd
    have := h hd
    simpa [Finsupp.weight_apply, multiDegree] using this
  · intro h d hd
    have := h d hd
    simpa [Finsupp.weight_apply, multiDegree] using this

lemma isHomogeneous_linearSubst {ι : Type*} [Fintype ι] {K : Type u} [CommRing K]
    (M : Matrix ι ι K) {m : ℕ} {P : MvPolynomial ι K} (hP : P.IsHomogeneous m) :
    (linearSubst M P).IsHomogeneous m := by
  have hlin : ∀ i : ι, (∑ j : ι, M i j • MvPolynomial.X (R := K) j).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C ι (M i j)).mul (MvPolynomial.isHomogeneous_X K j)
  -- Check by summing over P.support
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdm : multiDegree d = m := (isHomogeneous_iff_multiDegree m P).mp hP d (MvPolynomial.mem_support_iff.mp hd)
  simp only [linearSubst, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (d.prod fun i k => (∑ j : ι, M i j • MvPolynomial.X (R := K) j) ^ k).IsHomogeneous m := by
    unfold Finsupp.prod
    have hdeg : ∑ i ∈ d.support, d i = m := hdm
    rw [← hdeg]
    have h1 : ∀ i ∈ d.support, ((∑ j : ι, M i j • MvPolynomial.X (R := K) j) ^ (d i)).IsHomogeneous (d i) := by
      intro i _
      simpa using (hlin i).pow (d i)
    exact MvPolynomial.IsHomogeneous.prod d.support _ _ h1
  simpa using (MvPolynomial.isHomogeneous_C ι (MvPolynomial.coeff d P)).mul hprod

lemma linearSubstPS_coe {ι : Type*} [Fintype ι] {K : Type u} [CommRing K]
    (M : Matrix ι ι K) (P : MvPolynomial ι K) :
    linearSubstPS M (P : MvPowerSeries ι K) = (linearSubst M P : MvPowerSeries ι K) := by
  unfold linearSubstPS linearSubst
  rw [MvPowerSeries.substAlgHom_coe]
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.coe_mul, hp]
    congr 1
    simp only [MvPolynomial.aeval_X]
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom (∑ j : ι, M i j • MvPolynomial.X j)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    simp [Algebra.smul_def, MvPowerSeries.algebraMap_apply]

lemma coeff_linearSubstPS {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} [CommRing K]
    (M : Matrix ι ι K) (F : MvPowerSeries ι K) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (linearSubstPS M F) =
      MvPolynomial.coeff d (linearSubst M (homogPart (multiDegree d) F)) := by
  set m := multiDegree d
  unfold linearSubstPS
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst (hasSubst_linear M)]
  have hprod_coe : ∀ e : ι →₀ ℕ,
      (e.prod fun i k => (∑ j : ι, M i j • MvPowerSeries.X (R := K) j) ^ k) =
        ((e.prod fun i k => (∑ j : ι, M i j • MvPolynomial.X (R := K) j) ^ k : MvPolynomial ι K) : MvPowerSeries ι K) := by
    intro e
    unfold Finsupp.prod
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    refine congrArg (· ^ e i) ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    simp [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  have hdeg_zero : ∀ e : ι →₀ ℕ, multiDegree e ≠ m →
      MvPowerSeries.coeff d (e.prod fun i k => (∑ j : ι, M i j • MvPowerSeries.X (R := K) j) ^ k) = 0 := by
    intro e he
    rw [hprod_coe e, MvPolynomial.coeff_coe]
    have hmon : (MvPolynomial.monomial e (1 : K)).IsHomogeneous (multiDegree e) := by
      rw [isHomogeneous_iff_multiDegree]
      intro a ha
      rw [MvPolynomial.coeff_monomial] at ha
      split_ifs at ha with h
      · rw [← h]
      · exact (ha rfl).elim
    have hlin := isHomogeneous_linearSubst M hmon
    simp only [linearSubst, MvPolynomial.aeval_monomial, map_one, one_mul] at hlin
    by_contra hne
    exact he ((isHomogeneous_iff_multiDegree _ _).mp hlin d hne).symm
  -- Restrict finsum to finite set of multi-indices of degree m
  let S : Finset (ι →₀ ℕ) :=
    ((Finset.univ : Finset (ι → Fin (m + 1))).image
      (fun f => ∑ i : ι, Finsupp.single i (f i).1)).filter (fun e => multiDegree e = m)
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · unfold homogPart
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hprod_coe e, MvPolynomial.coeff_coe, smul_eq_mul]
    simp only [linearSubst, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul]
  · intro e he
    simp only [Function.mem_support, ne_eq] at he
    have hem : multiDegree e = m := by
      by_contra hne
      rw [hdeg_zero e hne, smul_zero] at he
      exact he rfl
    exact mem_degFinset m e hem

/-- Cardinality of permutations `σ : Perm (Fin m)` with `f ∘ σ = b`: equals `multiFactorial (tupleMultiIndex b)`
when `tupleMultiIndex f = tupleMultiIndex b`, else `0`. -/
lemma card_perm_comp_eq {ι : Type*} [DecidableEq ι] {m : ℕ} (f b : Fin m → ι) :
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => ∀ r, f (σ r) = b r)).card =
      if tupleMultiIndex f = tupleMultiIndex b then multiFactorial (tupleMultiIndex b) else 0 := by
  classical
  by_cases hEq : tupleMultiIndex f = tupleMultiIndex b
  · rw [if_pos hEq]
    -- Fiberwise bijection with ∏ a ∈ (tupleMultiIndex b).support, Perm {r | b r = a}
    -- First show there exists at least one σ₀ with f ∘ σ₀ = b
    have hcard_fiber : ∀ a : ι,
        ((Finset.univ : Finset (Fin m)).filter (fun r => f r = a)).card =
          ((Finset.univ : Finset (Fin m)).filter (fun r => b r = a)).card := by
      intro a
      have hf : tupleMultiIndex f a = ((Finset.univ : Finset (Fin m)).filter (fun r => f r = a)).card := by
        simp [tupleMultiIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, eq_comm]
      have hb : tupleMultiIndex b a = ((Finset.univ : Finset (Fin m)).filter (fun r => b r = a)).card := by
        simp [tupleMultiIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, eq_comm]
      rw [← hf, ← hb, hEq]
    have hex : ∃ σ₀ : Equiv.Perm (Fin m), ∀ r, f (σ₀ r) = b r := by
      have hfib : ∀ a : ι, Nonempty ({r : Fin m // b r = a} ≃ {r : Fin m // f r = a}) := by
        intro a
        apply Fintype.card_eq.mp
        simp only [Fintype.card_subtype]
        exact (hcard_fiber a).symm
      let e : ∀ a : ι, {r : Fin m // b r = a} ≃ {r : Fin m // f r = a} := fun a => Classical.choice (hfib a)
      let fwd : Fin m → Fin m := fun r => (e (b r) ⟨r, rfl⟩).1
      let bwd : Fin m → Fin m := fun r => ((e (f r)).symm ⟨r, rfl⟩).1
      have hfb : ∀ r, f (fwd r) = b r := fun r => (e (b r) ⟨r, rfl⟩).2
      have hbf : ∀ r, b (bwd r) = f r := fun r => ((e (f r)).symm ⟨r, rfl⟩).2
      have hleft : Function.LeftInverse bwd fwd := by
        intro r
        dsimp only [bwd, fwd]
        have h1 : f (e (b r) ⟨r, rfl⟩).1 = b r := (e (b r) ⟨r, rfl⟩).2
        have hcongr : ∀ {a₁ a₂ : ι} (ha : a₁ = a₂) (x : {x : Fin m // f x = a₁}),
            ((e a₁).symm x).1 = ((e a₂).symm ⟨x.1, ha ▸ x.2⟩).1 := by
          rintro a₁ _ rfl x; rfl
        rw [hcongr h1 ⟨(e (b r) ⟨r, rfl⟩).1, rfl⟩]
        simp
      have hright : Function.RightInverse bwd fwd := by
        intro r
        dsimp only [bwd, fwd]
        have h1 : b ((e (f r)).symm ⟨r, rfl⟩).1 = f r := ((e (f r)).symm ⟨r, rfl⟩).2
        have hcongr : ∀ {a₁ a₂ : ι} (ha : a₁ = a₂) (x : {x : Fin m // b x = a₁}),
            (e a₁ x).1 = (e a₂ ⟨x.1, ha ▸ x.2⟩).1 := by
          rintro a₁ _ rfl x; rfl
        rw [hcongr h1 ⟨((e (f r)).symm ⟨r, rfl⟩).1, rfl⟩]
        simp
      exact ⟨⟨fwd, bwd, hleft, hright⟩, hfb⟩
    rcases hex with ⟨σ₀, hσ₀⟩
    -- Biject {σ | f ∘ σ = b} with {τ | b ∘ τ = b} via τ ↦ σ₀ ∘ τ
    have hbij_self : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => ∀ r, f (σ r) = b r)).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun τ => ∀ r, b (τ r) = b r)).card := by
      refine Finset.card_bij (fun σ _ => σ₀.symm * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro r
        have h1 := hσ₀ (σ₀.symm (σ r))
        rw [Equiv.apply_symm_apply] at h1
        rw [Equiv.Perm.mul_apply, ← h1, hσ r]
      · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨σ₀ * τ, ?_, by ext r; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro r; rw [Equiv.Perm.mul_apply, hσ₀, hτ r]
    rw [hbij_self]
    -- Count {τ : Perm (Fin m) | ∀ r, b (τ r) = b r} = ∏ a ∈ (tupleMultiIndex b).support, (tupleMultiIndex b a)!
    let B := (tupleMultiIndex b).support
    have hmemB : ∀ r : Fin m, b r ∈ B := by
      intro r
      rw [Finsupp.mem_support_iff]
      have : tupleMultiIndex b (b r) = ((Finset.univ : Finset (Fin m)).filter (fun j => b j = b r)).card := by
        simp [tupleMultiIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, eq_comm]
      rw [this]
      exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
    let ePerm : {τ : Equiv.Perm (Fin m) // ∀ r, b (τ r) = b r} ≃
        ∀ a : B, Equiv.Perm {r : Fin m // b r = a.1} :=
      Equiv.ofBijective
        (fun τ a =>
          { toFun := fun x => ⟨τ.1 x.1, (τ.2 x.1).trans x.2⟩
            invFun := fun x => ⟨τ.1.symm x.1, by
              have := τ.2 (τ.1.symm x.1)
              rw [Equiv.apply_symm_apply] at this
              exact this.symm.trans x.2⟩
            left_inv := fun x => Subtype.ext (τ.1.symm_apply_apply x.1)
            right_inv := fun x => Subtype.ext (τ.1.apply_symm_apply x.1) })
        ⟨by
          rintro ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ hEq
          apply Subtype.ext; apply Equiv.ext; intro r
          have ha := congrFun hEq ⟨b r, hmemB r⟩
          have hr := congrArg (fun (p : Equiv.Perm {x : Fin m // b x = b r}) => (p ⟨r, rfl⟩).1) ha
          exact hr,
         by
          intro g
          let fwd : Fin m → Fin m := fun r => (g ⟨b r, hmemB r⟩ ⟨r, rfl⟩).1
          let bwd : Fin m → Fin m := fun r => ((g ⟨b r, hmemB r⟩).symm ⟨r, rfl⟩).1
          have hfb : ∀ r, b (fwd r) = b r := fun r => (g ⟨b r, hmemB r⟩ ⟨r, rfl⟩).2
          have hbf : ∀ r, b (bwd r) = b r := fun r => ((g ⟨b r, hmemB r⟩).symm ⟨r, rfl⟩).2
          have hcongr : ∀ {a₁ a₂ : B} (ha : a₁ = a₂) (x : {r : Fin m // b r = a₁.1}),
              (g a₁ x).1 = (g a₂ ⟨x.1, ha ▸ x.2⟩).1 := by rintro a₁ _ rfl x; rfl
          have hcongr' : ∀ {a₁ a₂ : B} (ha : a₁ = a₂) (x : {r : Fin m // b r = a₁.1}),
              ((g a₁).symm x).1 = ((g a₂).symm ⟨x.1, ha ▸ x.2⟩).1 := by rintro a₁ _ rfl x; rfl
          let τ : Equiv.Perm (Fin m) :=
            { toFun := fwd
              invFun := bwd
              left_inv := fun r => by
                dsimp only [bwd, fwd]
                have hsub : (⟨b (fwd r), hmemB (fwd r)⟩ : B) = ⟨b r, hmemB r⟩ := Subtype.ext (hfb r)
                rw [hcongr' hsub ⟨fwd r, rfl⟩]
                simp [fwd]
              right_inv := fun r => by
                dsimp only [bwd, fwd]
                have hsub : (⟨b (bwd r), hmemB (bwd r)⟩ : B) = ⟨b r, hmemB r⟩ := Subtype.ext (hbf r)
                rw [hcongr hsub ⟨bwd r, rfl⟩]
                simp [bwd] }
          refine ⟨⟨τ, hfb⟩, ?_⟩
          funext a; apply Equiv.ext; intro x; apply Subtype.ext
          dsimp only [τ, fwd]
          exact hcongr (Subtype.ext x.2) ⟨x.1, rfl⟩⟩
    have hcard := Fintype.card_congr ePerm
    simp only [Fintype.card_subtype, Fintype.card_pi, Fintype.card_perm] at hcard
    rw [hcard]
    unfold multiFactorial
    rw [← Finset.prod_coe_sort B (fun a => (tupleMultiIndex b a).factorial)]
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 1
    simp [tupleMultiIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, eq_comm]
  · rw [if_neg hEq]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply hEq
    unfold tupleMultiIndex
    symm
    calc ∑ r : Fin m, Finsupp.single (b r) 1
        = ∑ r : Fin m, Finsupp.single (f (σ r)) 1 := by
          refine Finset.sum_congr rfl fun r _ => by rw [hσ r]
      _ = ∑ r : Fin m, Finsupp.single (f r) 1 := Equiv.sum_comp σ (fun r => Finsupp.single (f r) 1)

lemma prod_X_eq_monomial {ι : Type*} [DecidableEq ι] {K : Type u} [CommRing K]
    {m : ℕ} (a : Fin m → ι) :
    (∏ r : Fin m, MvPolynomial.X (R := K) (a r)) =
      MvPolynomial.monomial (tupleMultiIndex a) (1 : K) := by
  have hgen : ∀ (s : Finset (Fin m)),
      (∏ r ∈ s, MvPolynomial.X (R := K) (a r)) =
        MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (a r) 1) (1 : K) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul, mul_one]
  exact hgen Finset.univ

lemma polyPair_prod_X {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    {m : ℕ} (b f : Fin m → ι) :
    polyPair (∏ r : Fin m, MvPolynomial.X (R := K) (b r))
        (∏ r : Fin m, MvPolynomial.X (R := K) (f r)) =
      ∑ σ : Equiv.Perm (Fin m), if (∀ r, f (σ r) = b r) then (1 : K) else 0 := by
  rw [prod_X_eq_monomial, prod_X_eq_monomial]
  unfold polyPair
  rw [seriesPolyPair_monomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_perm_comp_eq f b]
  by_cases h : tupleMultiIndex b = tupleMultiIndex f
  · rw [if_pos h, if_pos h.symm, h, one_mul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul, Nat.cast_zero]

/-- Adjointness of linear substitution under `seriesPolyPair`:
`⟨F, linearSubst M P⟩ = ⟨linearSubstPS M.transpose F, P⟩`. -/
lemma seriesPolyPair_linearSubst {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type u} [Field K]
    (M : Matrix ι ι K) (F : MvPowerSeries ι K) (P : MvPolynomial ι K) :
    seriesPolyPair F (linearSubst M P) = seriesPolyPair (linearSubstPS M.transpose F) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, seriesPolyPair_add, seriesPolyPair_add, hp, hq]
  | monomial d c =>
    have hsmul : MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, seriesPolyPair_smul, seriesPolyPair_smul]
    congr 1
    set m := multiDegree d
    -- Step 1: Replace F by its homogeneous degree-m part on both sides!
    have hLHS_trunc : seriesPolyPair F (linearSubst M (MvPolynomial.monomial d (1 : K))) =
        polyPair (homogPart m F) (linearSubst M (MvPolynomial.monomial d (1 : K))) := by
      unfold polyPair seriesPolyPair
      refine Finset.sum_congr rfl fun α hα => ?_
      have hmon_hom : (MvPolynomial.monomial d (1 : K)).IsHomogeneous m := by
        rw [isHomogeneous_iff_multiDegree]; intro e he
        rw [MvPolynomial.coeff_monomial] at he
        split_ifs at he with h
        · rw [← h]
        · exact (he rfl).elim
      have hαm : multiDegree α = m :=
        (isHomogeneous_iff_multiDegree m _).mp (isHomogeneous_linearSubst M hmon_hom) α
          (MvPolynomial.mem_support_iff.mp hα)
      rw [MvPolynomial.coeff_coe, coeff_homogPart, if_pos hαm]
    have hRHS_trunc : seriesPolyPair (linearSubstPS M.transpose F) (MvPolynomial.monomial d (1 : K)) =
        polyPair (linearSubst M.transpose (homogPart m F)) (MvPolynomial.monomial d (1 : K)) := by
      rw [seriesPolyPair_monomial, polyPair, seriesPolyPair_monomial,
        coeff_linearSubstPS, MvPolynomial.coeff_coe]
    rw [hLHS_trunc, hRHS_trunc]
    -- Step 2: Expand homogPart m F into monomials of degree m!
    have hlist_sum_map : ∀ (s : Finset ι) (f : ι → ℕ),
        (s.toList.map f).sum = ∑ x ∈ s, f x := by
      intro s f
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hlist_count : ∀ (L : List ι) (i : ι),
        ((Finset.univ : Finset (Fin L.length)).filter (fun r => L[r.1]'r.2 = i)).card = L.count i := by
      intro L i
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.count_cons, ← ih]
        have hsplit : ((Finset.univ : Finset (Fin (x :: xs).length)).filter (fun r => (x :: xs)[r.1]'r.2 = i)).card =
            (if x = i then 1 else 0) +
              ((Finset.univ : Finset (Fin xs.length)).filter (fun r => xs[r.1]'r.2 = i)).card := by
          rw [Finset.card_filter, Finset.card_filter]
          have h1 : ∑ r : Fin (x :: xs).length, (if (x :: xs)[r.1]'r.2 = i then 1 else 0) =
              ∑ r : Fin (xs.length + 1), (if (x :: xs)[r.1]'r.2 = i then 1 else 0) := rfl
          rw [h1, Fin.sum_univ_succ]; rfl
        rw [hsplit, add_comm]
        by_cases hxi : x = i <;> simp [hxi]
    have hex_tuple : ∀ e : ι →₀ ℕ, multiDegree e = m → ∃ a : Fin m → ι, tupleMultiIndex a = e := by
      intro e he
      let L : List ι := (Finset.univ : Finset ι).toList.flatMap (fun i => List.replicate (e i) i)
      have hLlen : L.length = m := by
        rw [List.length_flatMap]
        have h1 : (Finset.univ : Finset ι).toList.map (fun i => (List.replicate (e i) i).length) =
            (Finset.univ : Finset ι).toList.map (fun i => e i) := by
          simp [List.length_replicate]
        rw [h1, hlist_sum_map Finset.univ (fun i => e i), ← multiDegree_eq_sum_univ]
        exact he
      let a : Fin m → ι := fun r => L[r.1]'(by omega)
      refine ⟨a, ?_⟩
      ext i
      have ha_cnt : tupleMultiIndex a i = ((Finset.univ : Finset (Fin m)).filter (fun r => a r = i)).card := by
        simp [tupleMultiIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, eq_comm]
      rw [ha_cnt]
      have hcount : ((Finset.univ : Finset (Fin m)).filter (fun r => a r = i)).card = L.count i := by
        rw [← hlist_count L i]
        refine Finset.card_bij (fun r _ => (⟨r.1, by omega⟩ : Fin L.length)) ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
        · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.1, by omega⟩, by simp [a, hr], rfl⟩
      rw [hcount]
      simp only [L, List.count_flatMap]
      rw [hlist_sum_map Finset.univ (List.count i ∘ fun j => List.replicate (e j) j)]
      have hterm : ∀ j : ι, (List.count i ∘ fun j => List.replicate (e j) j) j = if j = i then e j else 0 := by
        intro j
        simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hprod_smul : ∀ (s : Finset (Fin m)) (c : Fin m → K) (f : Fin m → MvPolynomial ι K),
        (∏ r ∈ s, c r • f r) = (∏ r ∈ s, c r) • (∏ r ∈ s, f r) := by
      intro s c f
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.prod_insert hr, ih,
          smul_mul_smul_comm]
    -- Reduce to checking on two monomials of degree m!
    have hmon_pair : ∀ (b a : Fin m → ι),
        polyPair (∏ r : Fin m, MvPolynomial.X (R := K) (b r))
          (linearSubst M (∏ r : Fin m, MvPolynomial.X (R := K) (a r))) =
        polyPair (linearSubst M.transpose (∏ r : Fin m, MvPolynomial.X (R := K) (b r)))
          (∏ r : Fin m, MvPolynomial.X (R := K) (a r)) := by
      intro b a
      have hexpand : ∀ (N : Matrix ι ι K) (c : Fin m → ι),
          linearSubst N (∏ r : Fin m, MvPolynomial.X (R := K) (c r)) =
            ∑ f : Fin m → ι, (∏ r : Fin m, N (c r) (f r)) •
              (∏ r : Fin m, MvPolynomial.X (R := K) (f r)) := by
        intro N c
        simp only [linearSubst, map_prod, MvPolynomial.aeval_X]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => hprod_smul Finset.univ _ _
      have heval : ∀ (N : Matrix ι ι K) (u v : Fin m → ι),
          polyPair (∏ r : Fin m, MvPolynomial.X (R := K) (u r))
            (linearSubst N (∏ r : Fin m, MvPolynomial.X (R := K) (v r))) =
          ∑ σ : Equiv.Perm (Fin m), ∏ r : Fin m, N (v (σ r)) (u r) := by
        intro N u v
        rw [hexpand N v]
        unfold polyPair
        rw [seriesPolyPair_sum]
        have hpair : ∀ f : Fin m → ι,
            seriesPolyPair ((∏ r : Fin m, MvPolynomial.X (R := K) (u r) : MvPolynomial ι K) : MvPowerSeries ι K)
              ((∏ r : Fin m, N (v r) (f r)) • ∏ r : Fin m, MvPolynomial.X (R := K) (f r)) =
            (∏ r : Fin m, N (v r) (f r)) *
              ∑ σ : Equiv.Perm (Fin m), if (∀ r, f (σ r) = u r) then (1 : K) else 0 := by
          intro f
          rw [seriesPolyPair_smul]
          congr 1
          exact polyPair_prod_X u f
        rw [Finset.sum_congr rfl (fun f _ => hpair f)]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => u (σ.symm r))]
        · rw [if_pos (fun r => by simp), mul_one]
          exact (Equiv.prod_comp σ (fun r => N (v r) (u (σ.symm r)))).symm.trans (by
            refine Finset.prod_congr rfl fun r _ => by simp)
        · intro f _ hne
          rw [if_neg, mul_zero]
          intro h; apply hne; funext r
          have := h (σ.symm r); simpa using this
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      have heval_left : ∀ (N : Matrix ι ι K) (u v : Fin m → ι),
          polyPair (linearSubst N (∏ r : Fin m, MvPolynomial.X (R := K) (u r)))
            (∏ r : Fin m, MvPolynomial.X (R := K) (v r)) =
          ∑ σ : Equiv.Perm (Fin m), ∏ r : Fin m, N (u r) (v (σ r)) := by
        intro N u v
        rw [hexpand N u, polyPair_sum_left]
        have hpair : ∀ f : Fin m → ι,
            polyPair ((∏ r : Fin m, N (u r) (f r)) • ∏ r : Fin m, MvPolynomial.X (R := K) (f r))
              (∏ r : Fin m, MvPolynomial.X (R := K) (v r)) =
            (∏ r : Fin m, N (u r) (f r)) *
              ∑ σ : Equiv.Perm (Fin m), if (∀ r, v (σ r) = f r) then (1 : K) else 0 := by
          intro f
          rw [polyPair_smul_left, polyPair_prod_X]
        rw [Finset.sum_congr rfl (fun f _ => hpair f)]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => v (σ r))]
        · rw [if_pos (fun _ => rfl), mul_one]
        · intro f _ hne
          rw [if_neg, mul_zero]
          intro h; apply hne; funext r
          exact (h r).symm
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [heval M b a, heval_left M.transpose b a]
      simp only [Matrix.transpose_apply]
    -- Apply hmon_pair to each term of homogPart m F and d
    obtain ⟨a, ha⟩ := hex_tuple d rfl
    rw [← ha, ← prod_X_eq_monomial a]
    unfold homogPart
    rw [map_sum, polyPair_sum_left, polyPair_sum_left]
    refine Finset.sum_congr rfl fun e he => ?_
    have hem : multiDegree e = m := (Finset.mem_filter.mp he).2
    obtain ⟨b, hb⟩ := hex_tuple e hem
    have hsm : MvPolynomial.monomial e (MvPowerSeries.coeff e F) =
        MvPowerSeries.coeff e F • MvPolynomial.monomial e (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul, polyPair_smul_left, polyPair_smul_left, ← hb, ← prod_X_eq_monomial b, hmon_pair b a]

end LinearSubstAdjoint

-- ============================================================================
-- Section 3.3: GL_n-conjugation invariance of dufloJ, dufloJHalf,
-- applyPowerSeriesDiff (dufloJHalf) (commDet), and matrixEsymm
-- ============================================================================

section ConjugationInvariance

/-- The linear map matrix `Y ↦ g * Y * gInv` on `Fin n × Fin n` coordinates. -/
def conjMat {K : Type u} [CommRing K] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) K) : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun p q => g p.1 q.1 * gInv q.2 p.2

lemma conjMat_transpose {K : Type u} [CommRing K] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) K) :
    (conjMat g gInv).transpose = conjMat g.transpose gInv.transpose := by
  apply Matrix.ext; intro p q
  simp [conjMat]

lemma conjMat_mul {K : Type u} [CommRing K] {n : ℕ}
    (g₁ g₁Inv g₂ g₂Inv : Matrix (Fin n) (Fin n) K) :
    conjMat g₁ g₁Inv * conjMat g₂ g₂Inv = conjMat (g₁ * g₂) (g₂Inv * g₁Inv) := by
  apply Matrix.ext; intro p q
  simp only [Matrix.mul_apply, conjMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma conjMat_one {K : Type u} [CommRing K] {n : ℕ} :
    conjMat (1 : Matrix (Fin n) (Fin n) K) (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  apply Matrix.ext; intro p q
  simp only [conjMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    simp [h1, h2, hpq]
  · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
    simp [h1, Ne.symm h2, hpq]
  · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    simp [h1, hpq]
  · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    simp [h1, hpq]

lemma adMat_map_conj {K : Type u} [CommRing K] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) K) (hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    (adMat K n).map (linearSubst (conjMat g gInv)) =
      (conjMat g gInv).map MvPolynomial.C * adMat K n * (conjMat gInv g).map MvPolynomial.C := by
  apply Matrix.ext; intro p q
  simp only [Matrix.map_apply, adMat, Matrix.of_apply, Matrix.mul_apply,
    map_sub, apply_ite (linearSubst (conjMat g gInv)), map_zero]
  simp only [linearSubst, MvPolynomial.aeval_X, conjMat, Matrix.of_apply]
  -- Expand RHS
  have hRHS : (∑ x : Fin n × Fin n,
      (∑ y : Fin n × Fin n, MvPolynomial.C (g p.1 y.1 * gInv y.2 p.2) *
        ((if y.2 = x.2 then MvPolynomial.X (R := K) (y.1, x.1) else 0) -
         (if y.1 = x.1 then MvPolynomial.X (R := K) (x.2, y.2) else 0))) *
      MvPolynomial.C (gInv x.1 q.1 * g q.2 x.2)) =
      (if p.2 = q.2 then ∑ r : Fin n × Fin n, (g p.1 r.1 * gInv r.2 q.1) • MvPolynomial.X (R := K) r else 0) -
      (if p.1 = q.1 then ∑ r : Fin n × Fin n, (g q.2 r.1 * gInv r.2 p.2) • MvPolynomial.X (R := K) r else 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · -- First term: y.2 = x.2
      simp_rw [Finset.sum_mul, Fintype.sum_prod_type]
      have h1 : ∀ a b : Fin n,
          (∑ c : Fin n, ∑ d : Fin n,
            MvPolynomial.C (g p.1 c * gInv d p.2) * (if d = b then MvPolynomial.X (R := K) (c, a) else 0) *
              MvPolynomial.C (gInv a q.1 * g q.2 b)) =
          (∑ c : Fin n, MvPolynomial.C (g q.2 b * gInv b p.2) *
            ((g p.1 c * gInv a q.1) • MvPolynomial.X (R := K) (c, a))) := by
        intro a b
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [if_pos rfl, MvPolynomial.smul_eq_C_mul]
          simp only [map_mul]; ring
        · intro d _ hdb; rw [if_neg hdb, mul_zero, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n,
            MvPolynomial.C (g q.2 b * gInv b p.2) * ((g p.1 c * gInv a q.1) • MvPolynomial.X (R := K) (c, a)) =
          MvPolynomial.C ((g * gInv) q.2 p.2) *
            (∑ c : Fin n, ∑ a : Fin n, (g p.1 c * gInv a q.1) • MvPolynomial.X (R := K) (c, a)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
        rw [Matrix.mul_apply]
        congr 1
        rw [Finset.sum_comm]
      rw [h2, hg1, Matrix.one_apply]
      by_cases h : p.2 = q.2
      · rw [if_pos h, if_pos h.symm, map_one, one_mul]
      · rw [if_neg h, if_neg (Ne.symm h), map_zero, zero_mul]
    · -- Second term: y.1 = x.1
      simp_rw [Finset.sum_mul, Fintype.sum_prod_type]
      have h1 : ∀ a b : Fin n,
          (∑ c : Fin n, ∑ d : Fin n,
            MvPolynomial.C (g p.1 c * gInv d p.2) * (if c = a then MvPolynomial.X (R := K) (b, d) else 0) *
              MvPolynomial.C (gInv a q.1 * g q.2 b)) =
          (∑ d : Fin n, MvPolynomial.C (g p.1 a * gInv a q.1) *
            ((g q.2 b * gInv d p.2) • MvPolynomial.X (R := K) (b, d))) := by
        intro a b
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun d _ => ?_
          rw [if_pos rfl, MvPolynomial.smul_eq_C_mul]
          simp only [map_mul]; ring
        · intro c _ hca
          refine Finset.sum_eq_zero fun d _ => ?_
          rw [if_neg hca, mul_zero, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [h1]
      have h2 : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            MvPolynomial.C (g p.1 a * gInv a q.1) * ((g q.2 b * gInv d p.2) • MvPolynomial.X (R := K) (b, d)) =
          MvPolynomial.C ((g * gInv) p.1 q.1) *
            (∑ b : Fin n, ∑ d : Fin n, (g q.2 b * gInv d p.2) • MvPolynomial.X (R := K) (b, d)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
        rw [Matrix.mul_apply]
      rw [h2, hg1, Matrix.one_apply]
      by_cases h : p.1 = q.1
      · rw [if_pos h, if_pos h, map_one, one_mul]
      · rw [if_neg h, if_neg h, map_zero, zero_mul]
  exact hRHS.symm

lemma isHomogeneous_adMat_pow {K : Type u} [CommRing K] {n : ℕ} (m : ℕ) (p q : Fin n × Fin n) :
    (((adMat K n) ^ m) p q).IsHomogeneous m := by
  induction m generalizing p q with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => ?_
    have had : (adMat K n r q).IsHomogeneous 1 := by
      simp only [adMat, Matrix.of_apply]
      have h1 : (if r.2 = q.2 then MvPolynomial.X (R := K) (r.1, q.1) else 0).IsHomogeneous 1 := by
        split_ifs
        · exact MvPolynomial.isHomogeneous_X K _
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      have h2 : (if r.1 = q.1 then MvPolynomial.X (R := K) (q.2, r.2) else 0).IsHomogeneous 1 := by
        split_ifs
        · exact MvPolynomial.isHomogeneous_X K _
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      exact h1.sub h2
    exact (ih p r).mul had

lemma sinhAdOverAd_map_conj {K : Type u} [Field K] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) K) (hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    (sinhAdOverAd K n).map (linearSubstPS (conjMat g gInv)) =
      (conjMat g gInv).map MvPowerSeries.C * sinhAdOverAd K n *
        (conjMat gInv g).map MvPowerSeries.C := by
  have hpow : ∀ m : ℕ, ((adMat K n) ^ m).map (linearSubst (conjMat g gInv)) =
      (conjMat g gInv).map MvPolynomial.C * (adMat K n) ^ m *
        (conjMat gInv g).map MvPolynomial.C := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      rw [map_matrix_one, ← map_matrix_mul, conjMat_mul, hg1, conjMat_one, map_matrix_one]
    | succ m ih =>
      rw [pow_succ, map_matrix_mul, ih, adMat_map_conj g gInv hg1 hg2]
      have hmid : (conjMat gInv g).map (MvPolynomial.C (σ := Fin n × Fin n)) *
          (conjMat g gInv).map (MvPolynomial.C (σ := Fin n × Fin n)) = 1 := by
        rw [← map_matrix_mul, conjMat_mul, hg2, conjMat_one, map_matrix_one]
      calc (conjMat g gInv).map MvPolynomial.C * adMat K n ^ m * (conjMat gInv g).map MvPolynomial.C *
            ((conjMat g gInv).map MvPolynomial.C * adMat K n * (conjMat gInv g).map MvPolynomial.C)
          = (conjMat g gInv).map MvPolynomial.C * adMat K n ^ m *
              ((conjMat gInv g).map MvPolynomial.C * (conjMat g gInv).map MvPolynomial.C) *
              adMat K n * (conjMat gInv g).map MvPolynomial.C := by simp only [Matrix.mul_assoc]
        _ = (conjMat g gInv).map MvPolynomial.C * (adMat K n ^ m * adMat K n) *
              (conjMat gInv g).map MvPolynomial.C := by rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (conjMat g gInv).map MvPolynomial.C * adMat K n ^ (m + 1) *
              (conjMat gInv g).map MvPolynomial.C := by rw [pow_succ]
  apply Matrix.ext; intro p q
  ext d
  set m := multiDegree d
  simp only [Matrix.map_apply, coeff_linearSubstPS]
  -- Compute homogPart m (sinhAdOverAd K n p q)
  have hhom : ∀ a b, homogPart m (sinhAdOverAd K n a b) =
      if m % 2 = 0 then
        ((1 : K) / (((m + 1).factorial : K) * (2 : K) ^ m)) • (((adMat K n) ^ m) a b)
      else 0 := by
    intro a b
    ext e
    rw [coeff_homogPart]
    by_cases hem : multiDegree e = m
    · rw [if_pos hem]
      change (if multiDegree e % 2 = 0 then _ else 0) = _
      rw [hem]
      split_ifs with heven
      · simp
      · simp
    · rw [if_neg hem]
      split_ifs with heven
      · rw [MvPolynomial.coeff_smul, smul_eq_mul]
        have h0 : MvPolynomial.coeff e (((adMat K n) ^ m) a b) = 0 := by
          by_contra hne
          exact hem ((isHomogeneous_iff_multiDegree m _).mp (isHomogeneous_adMat_pow m a b) e hne)
        rw [h0, mul_zero]
      · simp
  rw [hhom p q]
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_mul_C]
  -- Evaluate LHS
  have hLHS : MvPolynomial.coeff d (linearSubst (conjMat g gInv)
      (if m % 2 = 0 then ((1 : K) / (((m + 1).factorial : K) * (2 : K) ^ m)) • (((adMat K n) ^ m) p q) else 0)) =
      if m % 2 = 0 then
        ((1 : K) / (((m + 1).factorial : K) * (2 : K) ^ m)) *
          MvPolynomial.coeff d ((((conjMat g gInv).map (MvPolynomial.C (σ := Fin n × Fin n)) * (adMat K n) ^ m *
            (conjMat gInv g).map (MvPolynomial.C (σ := Fin n × Fin n))) p q))
      else 0 := by
    split_ifs with heven
    · rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      congr 1
      have h := congrFun (congrFun (hpow m) p) q
      simp only [Matrix.map_apply] at h
      rw [h]
    · simp
  rw [hLHS]
  by_cases heven : m % 2 = 0
  · rw [if_pos heven]
    simp only [Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm _ (MvPolynomial.C (conjMat gInv g x q)), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MvPolynomial.coeff_C_mul]
    change _ = (conjMat g gInv p y * (if m % 2 = 0 then _ else 0)) * conjMat gInv g x q
    rw [if_pos heven]; ring
  · rw [if_neg heven]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finset.sum_eq_zero, zero_mul]
    intro y _
    change conjMat g gInv p y * (if m % 2 = 0 then _ else 0) = 0
    rw [if_neg heven, mul_zero]

lemma linearSubstPS_conj_dufloJ {K : Type u} [Field K] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) K) (hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    linearSubstPS (conjMat g gInv) (dufloJ K n) = dufloJ K n := by
  unfold dufloJ
  rw [algHom_map_det, sinhAdOverAd_map_conj g gInv hg1 hg2, Matrix.det_mul, Matrix.det_mul]
  have hdet1 : ((conjMat g gInv).map (MvPowerSeries.C (σ := Fin n × Fin n))).det *
      ((conjMat gInv g).map (MvPowerSeries.C (σ := Fin n × Fin n))).det = 1 := by
    rw [← Matrix.det_mul, ← map_matrix_mul, conjMat_mul, hg1, conjMat_one, map_matrix_one, Matrix.det_one]
  calc ((conjMat g gInv).map (MvPowerSeries.C (σ := Fin n × Fin n))).det * (sinhAdOverAd K n).det *
        ((conjMat gInv g).map (MvPowerSeries.C (σ := Fin n × Fin n))).det
      = (((conjMat g gInv).map (MvPowerSeries.C (σ := Fin n × Fin n))).det *
          ((conjMat gInv g).map (MvPowerSeries.C (σ := Fin n × Fin n))).det) *
          (sinhAdOverAd K n).det := by ring
    _ = (sinhAdOverAd K n).det := by rw [hdet1, one_mul]

lemma constantCoeff_dufloJ {K : Type u} [Field K] (n : ℕ) :
    MvPowerSeries.constantCoeff (dufloJ K n) = 1 := by
  unfold dufloJ
  rw [RingHom.map_det (MvPowerSeries.constantCoeff (σ := Fin n × Fin n) (R := K)),
    RingHom.mapMatrix_apply]
  have h1 : (sinhAdOverAd K n).map MvPowerSeries.constantCoeff = 1 := by
    apply Matrix.ext; intro p q
    rw [Matrix.map_apply, Matrix.one_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff]
    change (if multiDegree (0 : Fin n × Fin n →₀ ℕ) % 2 = 0 then
      ((1 : K) / (((multiDegree (0 : Fin n × Fin n →₀ ℕ) + 1).factorial : K) *
        (2 : K) ^ multiDegree (0 : Fin n × Fin n →₀ ℕ))) *
        MvPolynomial.coeff 0 (((adMat K n) ^ multiDegree (0 : Fin n × Fin n →₀ ℕ)) p q) else 0) = _
    simp only [multiDegree_zero, Nat.zero_mod, ↓reduceIte, pow_zero, mul_one, Nat.factorial_one,
      Nat.cast_one, div_one, one_mul, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  rw [h1, Matrix.det_one]

lemma hasSubst_dufloJ_sub_one {K : Type u} [Field K] (n : ℕ) :
    PowerSeries.HasSubst (dufloJ K n - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp [constantCoeff_dufloJ])

lemma linearSubstPS_conj_dufloJHalf {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) K) (hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    linearSubstPS (conjMat g gInv) (dufloJHalf K n) = dufloJHalf K n := by
  unfold dufloJHalf linearSubstPS
  rw [← PowerSeries.coe_substAlgHom (hasSubst_dufloJ_sub_one (K := K) n)]
  unfold PowerSeries.substAlgHom
  rw [MvPowerSeries.substAlgHom_comp_substAlgHom_apply]
  simp only [MvPowerSeries.substAlgHom_apply]
  apply congrArg (fun a => MvPowerSeries.subst a (PowerSeries.binomialSeries K (1 / 2 : ℚ)))
  funext u
  rw [← MvPowerSeries.substAlgHom_apply (hasSubst_linear (conjMat g gInv))]
  change linearSubstPS (conjMat g gInv) (dufloJ K n - 1) = dufloJ K n - 1
  rw [map_sub, map_one, linearSubstPS_conj_dufloJ g gInv hg1 hg2]

lemma eval_conj_applyPowerSeriesDiff_dufloJHalf_commDet {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (g gInv A : Matrix (Fin n) (Fin n) K) (hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    MvPolynomial.eval (matCoords (g * A * gInv))
        (applyPowerSeriesDiff (dufloJHalf K n) (commDet K n)) =
      MvPolynomial.eval (matCoords A)
        (applyPowerSeriesDiff (dufloJHalf K n) (commDet K n)) := by
  rw [eval_applyPowerSeriesDiff, eval_applyPowerSeriesDiff]
  have hshift : shiftPoly (matCoords (g * A * gInv)) (commDet K n) =
      linearSubst (conjMat gInv g) (shiftPoly (matCoords A) (commDet K n)) := by
    have hL : shiftPoly (matCoords (g * A * gInv)) (commDet K n) =
        ((g * A * gInv).map MvPolynomial.C +
          Matrix.of fun i j => MvPolynomial.X (R := K) (i, j)).det := by
      unfold commDet
      rw [algHom_map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, shiftPoly,
        MvPolynomial.aeval_X, matCoords]
    have hR : linearSubst (conjMat gInv g) (shiftPoly (matCoords A) (commDet K n)) =
        (A.map MvPolynomial.C +
          gInv.map MvPolynomial.C * (Matrix.of fun i j => MvPolynomial.X (R := K) (i, j)) *
            g.map MvPolynomial.C).det := by
      unfold commDet
      rw [algHom_map_det, algHom_map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, shiftPoly,
        MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        matCoords, linearSubst, conjMat, Matrix.mul_apply, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul]; ring
    rw [hL, hR]
    let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
      Matrix.of fun i j => MvPolynomial.X (R := K) (i, j)
    let gC := g.map (MvPolynomial.C (σ := Fin n × Fin n))
    let gInvC := gInv.map (MvPolynomial.C (σ := Fin n × Fin n))
    have hgg1 : gC * gInvC = 1 := by
      rw [← map_matrix_mul, hg1, map_matrix_one]
    have hmat : (g * A * gInv).map MvPolynomial.C + Xmat =
        gC * (A.map MvPolynomial.C + gInvC * Xmat * gC) * gInvC := by
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · rw [map_matrix_mul, map_matrix_mul]
      · calc Xmat = (1 : Matrix (Fin n) (Fin n) _) * Xmat * 1 := by simp
          _ = (gC * gInvC) * Xmat * (gC * gInvC) := by rw [hgg1]
          _ = gC * (gInvC * Xmat * gC) * gInvC := by simp only [Matrix.mul_assoc]
    change ((g * A * gInv).map MvPolynomial.C + Xmat).det = (A.map MvPolynomial.C + gInvC * Xmat * gC).det
    rw [hmat, Matrix.det_mul, Matrix.det_mul]
    have hdet1 : gC.det * gInvC.det = 1 := by rw [← Matrix.det_mul, hgg1, Matrix.det_one]
    rw [mul_comm (gC.det * _) gInvC.det, ← mul_assoc, mul_comm gInvC.det gC.det, hdet1, one_mul]
  rw [hshift, seriesPolyPair_linearSubst, conjMat_transpose]
  have ht1 : gInv.transpose * g.transpose = 1 := by rw [← Matrix.transpose_mul, hg1, Matrix.transpose_one]
  have ht2 : g.transpose * gInv.transpose = 1 := by rw [← Matrix.transpose_mul, hg2, Matrix.transpose_one]
  rw [linearSubstPS_conj_dufloJHalf gInv.transpose g.transpose ht1 ht2]

/-- Expansion of `det(diag(t) + M)` into principal minors of `M`. -/
lemma det_diagonal_add_matrix {R : Type*} [CommRing R] {n : ℕ}
    (t : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.diagonal t + M).det =
      ∑ S : Finset (Fin n),
        (∏ i ∈ Finset.univ \ S, t i) * (Matrix.of fun i j : S => M i.1 j.1).det := by
  classical
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ j : Fin n, (Matrix.diagonal t + M) (σ j) j) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ j ∈ S, M (σ j) j) * (∏ j ∈ Finset.univ \ S, if σ j = j then t j else 0) := by
    intro σ
    have h1 : ∀ j : Fin n, (Matrix.diagonal t + M) (σ j) j =
        M (σ j) j + (if σ j = j then t j else 0) := by
      intro j
      by_cases h : σ j = j <;> simp [Matrix.diagonal_apply, h, add_comm]
    simp_rw [h1]
    rw [Finset.prod_add]
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  -- Only permutations fixing univ \ S pointwise survive
  have hvanish : ∀ σ : Equiv.Perm (Fin n), (¬∀ j ∈ Finset.univ \ S, σ j = j) →
      (Equiv.Perm.sign σ : ℤ) • ((∏ j ∈ S, M (σ j) j) * (∏ j ∈ Finset.univ \ S, if σ j = j then t j else 0)) = 0 := by
    intro σ hnot
    push Not at hnot
    rcases hnot with ⟨j₀, hj₀, hne⟩
    have hprod0 : (∏ j ∈ Finset.univ \ S, if σ j = j then t j else 0) = 0 :=
      Finset.prod_eq_zero hj₀ (if_neg hne)
    rw [hprod0, mul_zero, smul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun σ : Equiv.Perm (Fin n) => ∀ j ∈ Finset.univ \ S, σ j = j)
    (fun σ _ hne => by by_contra h; exact hne (hvanish σ h))]
  refine Finset.sum_bij (fun (τ : Equiv.Perm S) _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_ |>.symm
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    intro j hj
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hj
  · intro τ₁ _ τ₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hσ
    have hS : ∀ x : Fin n, σ x ∈ S ↔ x ∈ S := by
      intro x
      constructor
      · intro hx; by_contra hnx
        have := hσ x hnx; rw [this] at hx; exact hnx hx
      · intro hx; by_contra hnx
        have h1 := hσ (σ x) hnx
        have h2 : σ x = x := σ.injective h1
        rw [h2] at hnx; exact hnx hx
    let τ : Equiv.Perm S :=
      { toFun := fun x => ⟨σ x.1, (hS x.1).mpr x.2⟩
        invFun := fun x => ⟨σ.symm x.1, (hS (σ.symm x.1)).mp (by simpa using x.2)⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    apply Equiv.ext; intro x
    by_cases hx : x ∈ S
    · exact Equiv.Perm.ofSubtype_apply_of_mem τ hx
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hx, hσ x hx]
  · intro τ _
    have hsign : Equiv.Perm.sign (Equiv.Perm.ofSubtype τ) = Equiv.Perm.sign τ :=
      Equiv.Perm.sign_ofSubtype τ
    rw [hsign, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    have hprod_out : (∏ j ∈ Finset.univ \ S, if (Equiv.Perm.ofSubtype τ) j = j then t j else 0) =
        ∏ j ∈ Finset.univ \ S, t j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [if_pos (Equiv.Perm.ofSubtype_apply_of_not_mem τ (Finset.mem_sdiff.mp hj).2)]
    have hprod_in : (∏ j ∈ S, M ((Equiv.Perm.ofSubtype τ) j) j) = ∏ j : S, M (τ j).1 j.1 := by
      rw [← Finset.prod_coe_sort S (fun j => M ((Equiv.Perm.ofSubtype τ) j) j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Equiv.Perm.ofSubtype_apply_coe]
    rw [hprod_out, hprod_in]
    simp only [Matrix.of_apply]
    ring

lemma eval_conj_matrixEsymm {K : Type u} [CommRing K] {n : ℕ} (k : ℕ)
    (g gInv A : Matrix (Fin n) (Fin n) K) (hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    MvPolynomial.eval (matCoords (g * A * gInv)) (matrixEsymm K n k) =
      MvPolynomial.eval (matCoords A) (matrixEsymm K n k) := by
  by_cases hkn : k ≤ n
  · -- Compare coefficient of T^(n - k) in det(T I + g A gInv) = det(T I + A)
    let T : Polynomial K := Polynomial.X
    have hdet_eq : (Matrix.diagonal (fun _ : Fin n => T) + (g * A * gInv).map Polynomial.C).det =
        (Matrix.diagonal (fun _ : Fin n => T) + A.map Polynomial.C).det := by
      have hmat : Matrix.diagonal (fun _ : Fin n => T) + (g * A * gInv).map Polynomial.C =
          g.map Polynomial.C * (Matrix.diagonal (fun _ : Fin n => T) + A.map Polynomial.C) *
            gInv.map Polynomial.C := by
        rw [Matrix.mul_add, Matrix.add_mul, map_matrix_mul, map_matrix_mul]
        congr 1
        have hdiag : Matrix.diagonal (fun _ : Fin n => T) = T • (1 : Matrix (Fin n) (Fin n) (Polynomial K)) := by
          apply Matrix.ext; intro i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        have hgg : g.map Polynomial.C * gInv.map Polynomial.C = 1 := by
          rw [← map_matrix_mul, hg1, map_matrix_one]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hgg]
      rw [hmat, Matrix.det_mul, Matrix.det_mul]
      have hdet1 : (g.map Polynomial.C).det * (gInv.map Polynomial.C).det = 1 := by
        rw [← Matrix.det_mul, ← map_matrix_mul, hg1, map_matrix_one, Matrix.det_one]
      rw [mul_comm ((g.map Polynomial.C).det * _) (gInv.map Polynomial.C).det, ← mul_assoc,
        mul_comm (gInv.map Polynomial.C).det (g.map Polynomial.C).det, hdet1, one_mul]
    have hcoeff : ∀ (B : Matrix (Fin n) (Fin n) K),
        Polynomial.coeff (Matrix.diagonal (fun _ : Fin n => T) + B.map Polynomial.C).det (n - k) =
          MvPolynomial.eval (matCoords B) (matrixEsymm K n k) := by
      intro B
      rw [det_diagonal_add_matrix, Polynomial.finsetSum_coeff]
      have hminor : ∀ S : Finset (Fin n),
          (Matrix.of fun i j : S => (B.map Polynomial.C) i.1 j.1).det =
            Polynomial.C (MvPolynomial.eval (matCoords B) (principalMinorPoly K S)) := by
        intro S
        unfold principalMinorPoly
        rw [RingHom.map_det (MvPolynomial.eval (matCoords B)), RingHom.map_det Polynomial.C]
        congr 1; apply Matrix.ext; intro i j; simp [matCoords]
      simp_rw [hminor, Finset.prod_const]
      rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) => S.card = k)]
      · have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) =
            (Finset.univ : Finset (Fin n)).powersetCard k := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hfilt, matrixEsymm, map_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcard : (Finset.univ \ S).card = n - k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hS).2]
        rw [hcard, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro S _ hne
        have hcard : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [hcard, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hne
        by_contra hck
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        have hsub_ne : n - k ≠ n - S.card := by omega
        exact hne (by rw [if_neg hsub_ne, mul_zero])
    rw [← hcoeff (g * A * gInv), ← hcoeff A, hdet_eq]
  · -- If k > n, powersetCard k is empty so matrixEsymm = 0
    have hempty : (Finset.univ : Finset (Fin n)).powersetCard k = ∅ := by
      rw [Finset.powersetCard_eq_empty]; simp; omega
    simp [matrixEsymm, hempty]

end ConjugationInvariance

-- ============================================================================
-- Section 3.4: Conjugation-invariant polynomial over ℂ vanishing on diagonal
-- matrices is identically zero
-- ============================================================================

section ReductionToDiagonal

/-- Every `n × n` matrix over `ℂ` is similar to an upper-triangular matrix. -/
lemma exists_conj_upperTriangular :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      ∃ (P PInv T : Matrix (Fin n) (Fin n) ℂ),
        P * PInv = 1 ∧ PInv * P = 1 ∧ PInv * A * P = T ∧ T.BlockTriangular id := by
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨1, 1, A, by simp, by simp, by simp, fun i _ _ => Fin.elim0 i⟩
  | succ n ih =>
    intro A
    -- Get an eigenvalue μ and nonzero eigenvector v of A
    have hnt : Nontrivial (Fin (n + 1) → ℂ) := inferInstance
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hAv : A.mulVec v = μ • v := by
      have h1 := Module.End.mem_eigenspace_iff.mp hv_mem
      simpa [Matrix.toLin'_apply] using h1
    -- Pick i₀ with v i₀ ≠ 0
    have hex_i0 : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    rcases hex_i0 with ⟨i₀, hi0⟩
    -- Build invertible matrix Q with col 0 = v and col (j.succ) = e_{i₀.succAbove j}
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => Fin.cases (v i) (fun k => if i = i₀.succAbove k then 1 else 0) j
    have hdetQ : Q.det ≠ 0 := by
      rw [Matrix.det_succ_row Q i₀]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · have hsub : Q.submatrix i₀.succAbove (0 : Fin (n + 1)).succAbove = 1 := by
          apply Matrix.ext; intro a b
          simp only [Matrix.submatrix_apply, Matrix.one_apply, Q, Matrix.of_apply, Fin.succAbove_zero,
            Fin.cases_succ]
          by_cases hab : a = b
          · subst hab; simp
          · rw [if_neg (fun h => hab (Fin.succAbove_right_injective h)), if_neg hab]
        rw [hsub, Matrix.det_one, mul_one]
        simp only [Q, Matrix.of_apply, Fin.cases_zero]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hi0
      · intro j _ hj0
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        simp only [Q, Matrix.of_apply, Fin.cases_succ, if_neg (Fin.succAbove_ne i₀ k).symm,
          mul_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdetQ
    let QInv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q⁻¹
    have hQQ1 : Q * QInv = 1 := Matrix.mul_nonsing_inv Q hQunit
    have hQQ2 : QInv * Q = 1 := Matrix.nonsing_inv_mul Q hQunit
    let A1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := QInv * A * Q
    -- Check first column of A1 is (μ, 0, ..., 0)
    have hA1_col0 : ∀ i : Fin (n + 1), A1 i 0 = if i = 0 then μ else 0 := by
      have hAQ0 : ∀ r : Fin (n + 1), (A * Q) r 0 = μ * Q r 0 := by
        intro r
        have h1 : (A * Q) r 0 = (A.mulVec v) r := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
        rw [h1, hAv, Pi.smul_apply, smul_eq_mul]
        simp [Q]
      intro i
      simp only [A1, Matrix.mul_assoc]
      calc (QInv * (A * Q)) i 0
          = ∑ r : Fin (n + 1), QInv i r * (A * Q) r 0 := rfl
        _ = ∑ r : Fin (n + 1), QInv i r * (μ * Q r 0) := by
            refine Finset.sum_congr rfl fun r _ => by rw [hAQ0 r]
        _ = μ * (QInv * Q) i 0 := by rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = μ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 := by rw [hQQ2]
        _ = if i = 0 then μ else 0 := by simp [Matrix.one_apply]
    -- Apply IH to bottom-right n × n block of A1
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => A1 i.succ j.succ
    obtain ⟨R, RInv, T_sub, hRR1, hRR2, hRBR, hTsub_tri⟩ := ih B
    -- Lift R and RInv to blockDiag(1, R) and blockDiag(1, RInv)
    let liftMat : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun M =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
    have hlift_mul : ∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℂ,
        liftMat M₁ * liftMat M₂ = liftMat (M₁ * M₂) := by
      intro M₁ M₂; apply Matrix.ext; intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
    have hlift_one : liftMat 1 = 1 := by
      apply Matrix.ext; intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [liftMat]
      · simp [liftMat, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
      · simp [liftMat, Matrix.one_apply, Fin.succ_ne_zero]
      · simp [liftMat, Matrix.one_apply, Fin.succ_inj]
    let P := Q * liftMat R
    let PInv := liftMat RInv * QInv
    have hPP1 : P * PInv = 1 := by
      calc P * PInv = Q * (liftMat R * liftMat RInv) * QInv := by simp only [P, PInv, Matrix.mul_assoc]
        _ = Q * liftMat (R * RInv) * QInv := by rw [hlift_mul]
        _ = Q * QInv := by rw [hRR1, hlift_one, Matrix.mul_one]
        _ = 1 := hQQ1
    have hPP2 : PInv * P = 1 := by
      calc PInv * P = liftMat RInv * (QInv * Q) * liftMat R := by simp only [P, PInv, Matrix.mul_assoc]
        _ = liftMat (RInv * R) := by rw [hQQ2, Matrix.mul_one, hlift_mul]
        _ = 1 := by rw [hRR2, hlift_one]
    let T := PInv * A * P
    have hT_eq : T = liftMat RInv * A1 * liftMat R := by
      simp only [T, P, PInv, A1, Matrix.mul_assoc]
    have hT_tri : T.BlockTriangular id := by
      intro i j hij
      dsimp only [id] at hij
      rw [hT_eq]
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero j hij).elim
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftMat, Matrix.of_apply,
            Fin.cases_succ, Fin.cases_zero, mul_zero, zero_mul, zero_add, mul_one,
            Finset.sum_const_zero, add_zero]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [hA1_col0 r.succ, if_neg (Fin.succ_ne_zero r), mul_zero]
        | succ j' =>
          have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
          have hentry : (liftMat RInv * A1 * liftMat R) i'.succ j'.succ = T_sub i' j' := by
            rw [← hRBR]
            simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftMat, B, Matrix.of_apply,
              Fin.cases_succ, Fin.cases_zero, mul_zero, zero_mul, zero_add]
          rw [hentry]
          exact hTsub_tri hij'
    exact ⟨P, PInv, T, hPP1, hPP2, rfl, hT_tri⟩

/-- Recursive helper defining the upper unitriangular eigenvector matrix `V` of `U`. -/
private noncomputable def buildV {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : ℕ → Fin n → Fin n → ℂ
  | 0, i, j => if i = j then 1 else 0
  | d + 1, i, j =>
    if j.1 - i.1 = d + 1 ∧ i.1 < j.1 then
      (∑ r : Fin n, if i.1 < r.1 ∧ r.1 ≤ j.1 then U i r * buildV U (j.1 - r.1) r j else 0) /
        (U j j - U i i)
    else buildV U d i j

/-- Upper-triangular matrix with distinct diagonal entries is diagonalizable! -/
lemma exists_conj_diagonal_of_upperTriangular_distinct {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.BlockTriangular id)
    (hdist : Function.Injective fun i : Fin n => U i i) :
    ∃ (V VInv : Matrix (Fin n) (Fin n) ℂ),
      V * VInv = 1 ∧ VInv * V = 1 ∧ VInv * U * V = Matrix.diagonal (fun i => U i i) := by
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => buildV U (j.1 - i.1) i j
  have hV_lt : ∀ i j : Fin n, j < i → V i j = 0 := by
    intro i j hij
    have h0 : j.1 - i.1 = 0 := by have := Fin.lt_def.mp hij; omega
    simp only [V, Matrix.of_apply, h0, buildV, if_neg (ne_of_gt hij)]
  have hV_diag : ∀ i : Fin n, V i i = 1 := by
    intro i
    simp [V, buildV]
  have hV_gt : ∀ i j : Fin n, i.1 < j.1 →
      V i j = (∑ r : Fin n, if i.1 < r.1 ∧ r.1 ≤ j.1 then U i r * V r j else 0) /
        (U j j - U i i) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 - i.1 ≠ 0)
    simp only [V, Matrix.of_apply]
    conv_lhs => rw [hd]
    simp only [buildV, Nat.succ_eq_add_one] at hd ⊢
    rw [if_pos ⟨hd, hij⟩]
  have hV_tri : V.BlockTriangular id := hV_lt
  have hdetV : V.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hV_tri]
    exact Finset.prod_eq_one fun i _ => hV_diag i
  have hVunit : IsUnit V.det := by rw [hdetV]; exact isUnit_one
  let VInv := V⁻¹
  have hVV1 : V * VInv = 1 := Matrix.mul_nonsing_inv V hVunit
  have hVV2 : VInv * V = 1 := Matrix.nonsing_inv_mul V hVunit
  have hUV : U * V = V * Matrix.diagonal (fun i => U i i) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · -- i < j
      have hsplit : ∑ r : Fin n, U i r * V r j =
          U i i * V i j + ∑ r : Fin n, if i.1 < r.1 ∧ r.1 ≤ j.1 then U i r * V r j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have hi0 : (if i.1 < i.1 ∧ i.1 ≤ j.1 then U i i * V i j else 0) = 0 := by simp
        rw [hi0, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        by_cases h1 : i.1 < r.1 ∧ r.1 ≤ j.1
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases hlt : r.1 < i.1
          · rw [hU (Fin.lt_def.mpr hlt), zero_mul]
          · have hgt : j.1 < r.1 := by
              have hne : r.1 ≠ i.1 := fun h => hri (Fin.ext h)
              omega
            rw [hV_lt r j (Fin.lt_def.mpr hgt), mul_zero]
      rw [hsplit]
      have hne : U j j - U i i ≠ 0 := sub_ne_zero.mpr fun h => (Fin.ne_of_lt (Fin.lt_def.mpr hij)).symm (hdist h)
      have hrel : (∑ r : Fin n, if i.1 < r.1 ∧ r.1 ≤ j.1 then U i r * V r j else 0) =
          V i j * (U j j - U i i) := by
        rw [hV_gt i j hij, div_mul_cancel₀ _ hne]
      rw [hrel]; ring
    · -- i = j
      have heq : i = j := Fin.ext hij
      subst heq
      rw [Finset.sum_eq_single i]
      · rw [hV_diag i, mul_one, one_mul]
      · intro r _ hri
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · rw [hU hlt, zero_mul]
        · rw [hV_lt r i hgt, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · -- j < i
      rw [hV_lt i j (Fin.lt_def.mpr hij), zero_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hlt : r.1 < i.1
      · rw [hU (Fin.lt_def.mpr hlt), zero_mul]
      · rw [hV_lt r j (Fin.lt_def.mpr (by omega)), mul_zero]
  refine ⟨V, VInv, hVV1, hVV2, ?_⟩
  rw [Matrix.mul_assoc, hUV, ← Matrix.mul_assoc, hVV2, Matrix.one_mul]

/-- Any `GL_n(ℂ)`-conjugation-invariant polynomial vanishing on all diagonal matrices is `0`. -/
lemma eq_zero_of_conj_invariant_of_diag_zero {n : ℕ}
    (R : MvPolynomial (Fin n × Fin n) ℂ)
    (hconj : ∀ (g gInv A : Matrix (Fin n) (Fin n) ℂ), g * gInv = 1 → gInv * g = 1 →
      MvPolynomial.eval (matCoords (g * A * gInv)) R = MvPolynomial.eval (matCoords A) R)
    (hdiag : ∀ t : Fin n → ℂ, MvPolynomial.eval (matCoords (Matrix.diagonal t)) R = 0) :
    R = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
  have hx : x = matCoords A := by funext ⟨i, j⟩; rfl
  rw [hx]
  obtain ⟨P, PInv, T, hPP1, hPP2, hPAP, hT_tri⟩ := exists_conj_upperTriangular n A
  rw [← hconj PInv P A hPP2 hPP1, hPAP]
  -- Perturb T by z • diag(0, 1, ..., n-1)
  let p : Polynomial ℂ :=
    MvPolynomial.aeval (fun q : Fin n × Fin n =>
      Polynomial.C (T q.1 q.2) + if q.1 = q.2 then Polynomial.C (q.1.1 : ℂ) * Polynomial.X else 0) R
  have hp_eval : ∀ z : ℂ, p.eval z =
      MvPolynomial.eval (matCoords (T + Matrix.diagonal (fun i => (i.1 : ℂ) * z))) R := by
    intro z
    have hcomp : (Polynomial.evalRingHom z).comp
        (MvPolynomial.aeval (fun q : Fin n × Fin n =>
          Polynomial.C (T q.1 q.2) + if q.1 = q.2 then Polynomial.C (q.1.1 : ℂ) * Polynomial.X else 0)).toRingHom =
        MvPolynomial.eval (matCoords (T + Matrix.diagonal (fun i => (i.1 : ℂ) * z))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · rintro ⟨i, j⟩
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_C, MvPolynomial.eval_X, matCoords,
          Matrix.add_apply, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h]
    exact RingHom.congr_fun hcomp R
  -- Collect finitely many bad z where diagonal entries of T + z * diag(0..n-1) collide
  let badZ : Finset ℂ :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2)).image
      (fun q => (T q.2 q.2 - T q.1 q.1) / ((q.1.1 : ℂ) - (q.2.1 : ℂ)))
  have hp_zero_off_bad : ∀ z : ℂ, z ∉ badZ → p.eval z = 0 := by
    intro z hz
    rw [hp_eval z]
    let U := T + Matrix.diagonal (fun i => (i.1 : ℂ) * z)
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      dsimp only [id] at hij
      simp only [U, Matrix.add_apply, Matrix.diagonal_apply, if_neg (ne_of_gt hij), add_zero]
      exact hT_tri hij
    have hU_dist : Function.Injective (fun i : Fin n => U i i) := by
      intro i j hEq
      by_contra hne
      apply hz
      rw [Finset.mem_image]
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
      simp only [U, Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte] at hEq
      have hdiff_ne : ((i.1 : ℂ) - (j.1 : ℂ)) ≠ 0 := by
        intro h0
        have : (i.1 : ℂ) = (j.1 : ℂ) := sub_eq_zero.mp h0
        exact hne (Fin.ext (Nat.cast_injective this))
      rw [div_eq_iff hdiff_ne]
      linear_combination -hEq
    obtain ⟨V, VInv, hVV1, hVV2, hVUV⟩ := exists_conj_diagonal_of_upperTriangular_distinct U hU_tri hU_dist
    rw [← hconj VInv V U hVV2 hVV1, hVUV]
    exact hdiag _
  have hp0 : p = 0 := by
    by_contra hpne
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (badZ ∪ p.roots.toFinset)
    have hz_bad : z ∉ badZ := fun h => hz (Finset.mem_union_left _ h)
    have hz_root : z ∉ p.roots.toFinset := fun h => hz (Finset.mem_union_right _ h)
    have hev : p.eval z = 0 := hp_zero_off_bad z hz_bad
    exact hz_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hev))
  have h0 := hp_eval 0
  rw [hp0, Polynomial.eval_zero] at h0
  have hT0 : T + Matrix.diagonal (fun i : Fin n => (i.1 : ℂ) * (0 : ℂ)) = T := by
    apply Matrix.ext; intro i j; simp [Matrix.diagonal_apply]
  rw [hT0] at h0
  exact h0.symm

end ReductionToDiagonal

-- ============================================================================
-- Section 3.5: Diagonal restriction of `dufloJ` and `dufloJHalf`,
-- block restriction, and evaluation of `seriesPolyPair (dufloJHalf ℂ n) (principalMinorPoly ℂ S)`
-- ============================================================================

section DiagonalRestriction

lemma sinhOverX_even {K : Type u} [Field K] {σ : Type*}
    (f : MvPowerSeries σ K) (hf : PowerSeries.HasSubst f) :
    PowerSeries.subst (-f) (sinhOverX K) = PowerSeries.subst f (sinhOverX K) := by
  have hnf : PowerSeries.HasSubst (-f) := by
    rw [PowerSeries.hasSubst_iff]
    refine ⟨fun _ => ?_, fun _ => Set.toFinite _⟩
    rw [Function.const_apply, map_neg]
    exact IsNilpotent.neg ((hf.const).const_coeff ())
  ext d
  rw [PowerSeries.coeff_subst hnf, PowerSeries.coeff_subst hf]
  refine finsum_congr fun m => ?_
  simp only [sinhOverX, PowerSeries.coeff_mk]
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]
    obtain ⟨r, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr hm
    rw [neg_eq_neg_one_mul, mul_pow, pow_mul]; norm_num
  · rw [if_neg hm, zero_smul, zero_smul]

lemma constantCoeff_sinhOverX {K : Type u} [Field K] :
    PowerSeries.constantCoeff (sinhOverX K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, sinhOverX, PowerSeries.coeff_mk]
  simp

lemma dufloJHalf_sq {K : Type u} [Field K] [CharZero K] (n : ℕ) :
    (dufloJHalf K n) ^ 2 = dufloJ K n := by
  unfold dufloJHalf
  rw [sq, ← PowerSeries.subst_mul (hasSubst_dufloJ_sub_one (K := K) n),
    ← PowerSeries.binomialSeries_add]
  have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
  rw [hhalf, PowerSeries.binomialSeries_nat, pow_one,
    PowerSeries.subst_add (hasSubst_dufloJ_sub_one (K := K) n),
    show PowerSeries.subst (dufloJ K n - 1) (1 : PowerSeries K) = 1 from by
      rw [show (1 : PowerSeries K) = PowerSeries.C 1 by simp, PowerSeries.subst_C, map_one],
    PowerSeries.subst_X (hasSubst_dufloJ_sub_one (K := K) n)]
  ring

lemma constantCoeff_dufloJHalf {K : Type u} [Field K] [CharZero K] (n : ℕ) :
    MvPowerSeries.constantCoeff (dufloJHalf K n) = 1 := by
  unfold dufloJHalf
  rw [PowerSeries.constantCoeff_subst (hasSubst_dufloJ_sub_one (K := K) n)]
  -- Only m = 0 term survives because constantCoeff (dufloJ - 1) = 0
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.binomialSeries_coeff]
  · intro m hm
    have h0 : MvPowerSeries.constantCoeff (dufloJ K n - 1) = 0 := by
      simp [constantCoeff_dufloJ]
    rw [map_pow, h0, zero_pow hm, smul_zero]

lemma mvPowerSeries_eq_of_sq_eq_of_constantCoeff_one {σ : Type*} {K : Type u} [Field K] [CharZero K]
    (A B : MvPowerSeries σ K) (hsq : A ^ 2 = B ^ 2)
    (hA : MvPowerSeries.constantCoeff A = 1) (hB : MvPowerSeries.constantCoeff B = 1) :
    A = B := by
  have hmul : (A + B) * (A - B) = 0 := by linear_combination hsq
  have hunit : IsUnit (A + B) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, hA, hB]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hsub : A - B = 0 := hunit.mul_right_eq_zero.mp hmul
  exact sub_eq_zero.mp hsub

/-- Substitute `X (i, j) ↦ if i = j ∧ i < k then X i else 0` from `n × n` to `k` variables. -/
noncomputable def diagSubstPoly (K : Type u) [CommRing K] {n k : ℕ} :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin k) K :=
  MvPolynomial.aeval fun p =>
    if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (⟨p.1.1, h.2⟩ : Fin k) else 0

lemma hasSubst_diag {K : Type u} [CommRing K] (n k : ℕ) :
    MvPowerSeries.HasSubst (fun p : Fin n × Fin n =>
      if h : p.1 = p.2 ∧ p.1.1 < k then MvPowerSeries.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0) := by
  refine ⟨fun p => ?_, fun _ => Set.toFinite _⟩
  split_ifs
  · simp [IsNilpotent.zero]
  · simp [IsNilpotent.zero]

noncomputable def diagSubstPS (K : Type u) [CommRing K] (n k : ℕ) :
    MvPowerSeries (Fin n × Fin n) K →ₐ[K] MvPowerSeries (Fin k) K :=
  MvPowerSeries.substAlgHom (hasSubst_diag (K := K) n k)

lemma coeff_diagSubstPS_homog {K : Type u} [CommRing K] (n k : ℕ)
    (F : MvPowerSeries (Fin n × Fin n) K) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (diagSubstPS K n k F) =
      MvPolynomial.coeff d (diagSubstPoly K (homogPart (multiDegree d) F)) := by
  set m := multiDegree d
  unfold diagSubstPS
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst (hasSubst_diag n k)]
  have hprod_coe : ∀ e : (Fin n × Fin n) →₀ ℕ,
      (e.prod fun p r => (if h : p.1 = p.2 ∧ p.1.1 < k then MvPowerSeries.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0) ^ r) =
        ((e.prod fun p r => (if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0) ^ r : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) := by
    intro e; unfold Finsupp.prod
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom _
    rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_pow]
    refine congrArg (· ^ e p) ?_
    by_cases h : p.1 = p.2 ∧ p.1.1 < k
    · rw [dif_pos h, dif_pos h]; simp
    · rw [dif_neg h, dif_neg h]; simp
  have hdeg_zero : ∀ e : (Fin n × Fin n) →₀ ℕ, multiDegree e ≠ m →
      MvPowerSeries.coeff d
        (e.prod fun p r => (if h : p.1 = p.2 ∧ p.1.1 < k then MvPowerSeries.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0) ^ r) = 0 := by
    intro e he
    rw [hprod_coe e, MvPolynomial.coeff_coe]
    have hhom_fac : ∀ p : Fin n × Fin n,
        (if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0).IsHomogeneous 1 := by
      intro p; split_ifs
      · exact MvPolynomial.isHomogeneous_X K _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have hprod_hom : (e.prod fun p r =>
        (if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0) ^ r).IsHomogeneous (multiDegree e) := by
      unfold Finsupp.prod
      exact MvPolynomial.IsHomogeneous.prod e.support _ _ fun p _ => by
        simpa using (hhom_fac p).pow (e p)
    by_contra hne
    exact he ((isHomogeneous_iff_multiDegree _ _).mp hprod_hom d hne).symm
  let S : Finset ((Fin n × Fin n) →₀ ℕ) :=
    ((Finset.univ : Finset ((Fin n × Fin n) → Fin (m + 1))).image
      (fun f => ∑ p : Fin n × Fin n, Finsupp.single p (f p).1)).filter (fun e => multiDegree e = m)
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · unfold homogPart
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hprod_coe e, MvPolynomial.coeff_coe, smul_eq_mul]
    simp only [diagSubstPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul]
  · intro e he
    simp only [Function.mem_support, ne_eq] at he
    have hem : multiDegree e = m := by
      by_contra hne; rw [hdeg_zero e hne, smul_zero] at he; exact he rfl
    exact mem_degFinset m e hem

/-- On diagonal matrices `diag(y_0, ..., y_{k-1}, 0, ..., 0)`, `dufloJ K n` restricts to `(jHalfDiag K n k)^2`. -/
lemma diagSubstPS_dufloJ {K : Type u} [Field K] [CharZero K] (n k : ℕ) (hkn : k ≤ n) :
    diagSubstPS K n k (dufloJ K n) = (jHalfDiag K n k) ^ 2 := by
  let yP : Fin n → MvPolynomial (Fin k) K := fun i =>
    if h : i.1 < k then MvPolynomial.X ⟨i.1, h⟩ else 0
  let yS : Fin n → MvPowerSeries (Fin k) K := fun i =>
    if h : i.1 < k then MvPowerSeries.X ⟨i.1, h⟩ else 0
  have had_diag : (adMat K n).map (diagSubstPoly K (k := k)) =
      Matrix.diagonal (fun p : Fin n × Fin n => yP p.1 - yP p.2) := by
    apply Matrix.ext; intro p q
    simp only [Matrix.map_apply, Matrix.diagonal_apply, adMat, Matrix.of_apply,
      map_sub, apply_ite (diagSubstPoly K (k := k)), map_zero]
    simp only [diagSubstPoly, MvPolynomial.aeval_X]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, true_and, yP]
    · rw [if_neg hpq]
      have h1 : (if p.2 = q.2 then if h : p.1 = q.1 ∧ p.1.1 < k then MvPolynomial.X (R := K) (⟨p.1.1, h.2⟩ : Fin k) else 0 else 0) = 0 := by
        split_ifs with h2 h1
        · exact False.elim (hpq (Prod.ext h1.1 h2))
        · rfl
        · rfl
      have h2 : (if p.1 = q.1 then if h : q.2 = p.2 ∧ q.2.1 < k then MvPolynomial.X (R := K) (⟨q.2.1, h.2⟩ : Fin k) else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exact False.elim (hpq (Prod.ext h1 h2.1.symm))
        · rfl
        · rfl
      rw [h1, h2, sub_self]
  have had_pow : ∀ m : ℕ, ((adMat K n) ^ m).map (diagSubstPoly K (k := k)) =
      Matrix.diagonal (fun p : Fin n × Fin n => (yP p.1 - yP p.2) ^ m) := by
    intro m
    rw [show ((adMat K n) ^ m).map (diagSubstPoly K (k := k)) =
        ((adMat K n).map (diagSubstPoly K (k := k))) ^ m from by
          induction m with
          | zero => exact map_matrix_one _
          | succ m ih => rw [pow_succ, pow_succ, map_matrix_mul, ih]]
    rw [had_diag, Matrix.diagonal_pow]; rfl
  have hsinh_diag : (sinhAdOverAd K n).map (diagSubstPS K n k) =
      Matrix.diagonal (fun p : Fin n × Fin n => PowerSeries.subst (yS p.1 - yS p.2) (sinhOverX K)) := by
    apply Matrix.ext; intro p q
    ext d
    set m := multiDegree d
    rw [Matrix.map_apply, coeff_diagSubstPS_homog]
    have hhom : homogPart m (sinhAdOverAd K n p q) =
        if m % 2 = 0 then
          ((1 : K) / (((m + 1).factorial : K) * (2 : K) ^ m)) • (((adMat K n) ^ m) p q)
        else 0 := by
      ext e
      rw [coeff_homogPart]
      by_cases hem : multiDegree e = m
      · rw [if_pos hem]
        change (if multiDegree e % 2 = 0 then _ else 0) = _
        rw [hem]
        split_ifs <;> simp
      · rw [if_neg hem]
        split_ifs
        · rw [MvPolynomial.coeff_smul, smul_eq_mul]
          have h0 : MvPolynomial.coeff e (((adMat K n) ^ m) p q) = 0 := by
            by_contra hne
            exact hem ((isHomogeneous_iff_multiDegree m _).mp (isHomogeneous_adMat_pow m p q) e hne)
          rw [h0, mul_zero]
        · simp
    rw [hhom]
    simp only [Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl]
      have hsub : PowerSeries.HasSubst (yS p.1 - yS p.2) :=
        PowerSeries.HasSubst.of_constantCoeff_zero (by simp [yS, apply_dite])
      rw [PowerSeries.coeff_subst hsub]
      have hy_coe : ∀ r : ℕ, (yS p.1 - yS p.2) ^ r = (((yP p.1 - yP p.2) ^ r : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) := by
        intro r
        change _ = MvPolynomial.coeToMvPowerSeries.ringHom _
        rw [map_pow, map_sub]
        refine congrArg (· ^ r) ?_
        congr 1
        · simp only [yS, yP]; by_cases h : p.1.1 < k <;> simp [h]
        · simp only [yS, yP]; by_cases h : p.2.1 < k <;> simp [h]
      have hy_hom : ∀ r : ℕ, ((yP p.1 - yP p.2) ^ r).IsHomogeneous r := by
        intro r
        have h1 : (yP p.1).IsHomogeneous 1 := by
          simp only [yP]; split_ifs; exact MvPolynomial.isHomogeneous_X K _; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h2 : (yP p.2).IsHomogeneous 1 := by
          simp only [yP]; split_ifs; exact MvPolynomial.isHomogeneous_X K _; exact MvPolynomial.isHomogeneous_zero _ _ _
        simpa using (h1.sub h2).pow r
      rw [finsum_eq_single _ m]
      · simp only [sinhOverX, PowerSeries.coeff_mk, smul_eq_mul]
        rw [hy_coe m, MvPolynomial.coeff_coe]
        split_ifs with heven
        · rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
          congr 1
          have h := congrFun (congrFun (had_pow m) p) p
          simp only [Matrix.map_apply, Matrix.diagonal_apply, ↓reduceIte] at h
          rw [h]
        · simp
      · intro r hr
        rw [hy_coe r, MvPolynomial.coeff_coe]
        have h0 : MvPolynomial.coeff d ((yP p.1 - yP p.2) ^ r) = 0 := by
          by_contra hne
          exact hr ((isHomogeneous_iff_multiDegree r _).mp (hy_hom r) d hne).symm
        rw [h0, smul_zero]
    · rw [if_neg hpq, map_zero]
      split_ifs with heven
      · rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
        have h := congrFun (congrFun (had_pow m) p) q
        simp only [Matrix.map_apply, Matrix.diagonal_apply, if_neg hpq] at h
        rw [h, MvPolynomial.coeff_zero, mul_zero]
      · simp
  unfold dufloJ
  rw [algHom_map_det, hsinh_diag, Matrix.det_diagonal]
  rw [Fintype.prod_prod_type]
  let A : Finset (Fin n) := Finset.univ.filter (fun i => i.1 < k)
  let B : Finset (Fin n) := Finset.univ.filter (fun i => ¬i.1 < k)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hAB_union : A ∪ B = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    exact em _
  have hsplit : ∀ f : Fin n → MvPowerSeries (Fin k) K,
      (∏ i : Fin n, f i) = (∏ i ∈ A, f i) * (∏ i ∈ B, f i) := by
    intro f; rw [← Finset.prod_union hAB_disj, hAB_union]
  rw [hsplit]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hsubst0 : PowerSeries.subst (0 : MvPowerSeries (Fin k) K) (sinhOverX K) = 1 := by
    rw [PowerSeries.subst_zero_eq_C_constantCoeff, constantCoeff_sinhOverX, map_one, map_one]
  have hBB : (∏ i ∈ B, ∏ j ∈ B, PowerSeries.subst (yS i - yS j) (sinhOverX K)) = 1 := by
    refine Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun j hj => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [yS]
    rw [dif_neg hi', dif_neg hj', sub_self, hsubst0]
  have hBcard : B.card = n - k := by
    have hAcard : A.card = k := by
      have h1 : A.card = (Finset.univ : Finset (Fin k)).card := by
        symm
        refine Finset.card_bij (fun (i : Fin k) _ => (⟨i.1, lt_of_lt_of_le i.2 hkn⟩ : Fin n)) ?_ ?_ ?_
        · intro i _; simp [A, i.2]
        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      simpa using h1
    have htot : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
    omega
  have hAB : (∏ i ∈ A, ∏ j ∈ B, PowerSeries.subst (yS i - yS j) (sinhOverX K)) =
      ∏ a : Fin k, (PowerSeries.subst (MvPowerSeries.X (R := K) a) (sinhOverX K)) ^ (n - k) := by
    have hinner : ∀ i ∈ A, (∏ j ∈ B, PowerSeries.subst (yS i - yS j) (sinhOverX K)) =
        (PowerSeries.subst (yS i) (sinhOverX K)) ^ (n - k) := by
      intro i _
      rw [← hBcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [yS]; rw [dif_neg hj', sub_zero]
    rw [Finset.prod_congr rfl hinner]
    symm
    refine Finset.prod_bij (fun (a : Fin k) _ => (⟨a.1, lt_of_lt_of_le a.2 hkn⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro a _; simp [A, a.2]
    · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro a _; dsimp only [yS]; rw [dif_pos a.2]
  have hBA : (∏ i ∈ B, ∏ j ∈ A, PowerSeries.subst (yS i - yS j) (sinhOverX K)) =
      ∏ a : Fin k, (PowerSeries.subst (MvPowerSeries.X (R := K) a) (sinhOverX K)) ^ (n - k) := by
    rw [Finset.prod_comm]
    have hinner : ∀ j ∈ A, (∏ i ∈ B, PowerSeries.subst (yS i - yS j) (sinhOverX K)) =
        (PowerSeries.subst (yS j) (sinhOverX K)) ^ (n - k) := by
      intro j hj
      rw [← hBcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [yS]
      rw [dif_neg hi', dif_pos hj', zero_sub]
      exact sinhOverX_even (MvPowerSeries.X (R := K) (⟨j.1, hj'⟩ : Fin k))
        (PowerSeries.HasSubst.X (⟨j.1, hj'⟩ : Fin k))
    rw [Finset.prod_congr rfl hinner]
    symm
    refine Finset.prod_bij (fun (a : Fin k) _ => (⟨a.1, lt_of_lt_of_le a.2 hkn⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro a _; simp [A, a.2]
    · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro a _; dsimp only [yS]; rw [dif_pos a.2]
  have hAA : (∏ i ∈ A, ∏ j ∈ A, PowerSeries.subst (yS i - yS j) (sinhOverX K)) =
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a,
        PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) ^ 2 := by
    have hbijA : (∏ i ∈ A, ∏ j ∈ A, PowerSeries.subst (yS i - yS j) (sinhOverX K)) =
        ∏ a : Fin k, ∏ b : Fin k,
          PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K) := by
      symm
      refine Finset.prod_bij (fun (a : Fin k) _ => (⟨a.1, lt_of_lt_of_le a.2 hkn⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro a _; simp [A, a.2]
      · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro a _
        refine Finset.prod_bij (fun (b : Fin k) _ => (⟨b.1, lt_of_lt_of_le b.2 hkn⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro b _; simp [A, b.2]
        · intro b₁ _ b₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
        · intro b _; dsimp only [yS]; rw [dif_pos a.2, dif_pos b.2]
    rw [hbijA, sq]
    have hsplit_b : ∀ a : Fin k,
        (∏ b : Fin k, PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) =
          (∏ b ∈ Finset.Ioi a, PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) *
          (∏ b ∈ Finset.Iio a, PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) := by
      intro a
      have hdiag1 : PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X a) (sinhOverX K) = 1 := by
        rw [sub_self, hsubst0]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hdiag1, one_mul]
      have hdisj : Disjoint (Finset.Ioi a) (Finset.Iio a) :=
        Finset.disjoint_left.mpr fun x h1 h2 => lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
      have hunion : Finset.Ioi a ∪ Finset.Iio a = Finset.univ.erase a := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · rintro (h | h) <;> [exact ne_of_gt h; exact ne_of_lt h]
        · intro h; rcases lt_or_gt_of_ne h with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl hgt
      rw [← hunion, Finset.prod_union hdisj]
    simp_rw [hsplit_b, Finset.prod_mul_distrib]
    congr 1
    have hswap : (∏ a : Fin k, ∏ b ∈ Finset.Iio a,
          PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) =
        ∏ a : Fin k, ∏ b : Fin k,
          if b < a then PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K) else 1 := by
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_filter]; congr 1; ext b; simp
    rw [hswap, Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← Finset.prod_filter]
    have hset : (Finset.univ : Finset (Fin k)).filter (fun a => b < a) = Finset.Ioi b := by
      ext a; simp
    rw [hset]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hsub : PowerSeries.HasSubst (MvPowerSeries.X (R := K) b - MvPowerSeries.X a) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [show MvPowerSeries.X (R := K) a - MvPowerSeries.X b = -(MvPowerSeries.X b - MvPowerSeries.X a) by ring]
    exact sinhOverX_even _ hsub
  rw [hAA, hAB, hBA, hBB, mul_one]
  unfold jHalfDiag
  ring

/-- On diagonal matrices `diag(y_0, ..., y_{k-1}, 0, ..., 0)`, `dufloJHalf K n` restricts to `jHalfDiag K n k`! -/
lemma diagSubstPS_dufloJHalf {K : Type u} [Field K] [CharZero K] (n k : ℕ) (hkn : k ≤ n) :
    diagSubstPS K n k (dufloJHalf K n) = jHalfDiag K n k := by
  apply mvPowerSeries_eq_of_sq_eq_of_constantCoeff_one
  · rw [← map_pow, dufloJHalf_sq, diagSubstPS_dufloJ n k hkn]
  · -- constantCoeff (diagSubstPS (dufloJHalf K n)) = 1
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_diagSubstPS_homog, multiDegree_zero]
    have h0 : homogPart 0 (dufloJHalf K n) = 1 := by
      ext e; rw [coeff_homogPart]
      by_cases he : e = 0
      · subst he
        rw [if_pos multiDegree_zero, MvPowerSeries.coeff_zero_eq_constantCoeff,
          constantCoeff_dufloJHalf, MvPolynomial.coeff_one, if_pos rfl]
      · rw [if_neg (fun h => he ((multiDegree_eq_zero_iff e).mp h)),
          MvPolynomial.coeff_one, if_neg (Ne.symm he)]
    rw [h0, map_one, MvPolynomial.coeff_one, if_pos rfl]
  · -- constantCoeff (jHalfDiag K n k) = 1
    unfold jHalfDiag
    rw [map_mul, map_prod, map_prod]
    have h1 : ∀ a : Fin k, MvPowerSeries.constantCoeff
        (∏ b ∈ Finset.Ioi a, PowerSeries.subst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) (sinhOverX K)) = 1 := by
      intro a
      rw [map_prod]
      refine Finset.prod_eq_one fun b _ => ?_
      have hsub : PowerSeries.HasSubst (MvPowerSeries.X (R := K) a - MvPowerSeries.X b) :=
        PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
      rw [PowerSeries.constantCoeff_subst hsub, finsum_eq_single _ 0]
      · simp [constantCoeff_sinhOverX, PowerSeries.coeff_zero_eq_constantCoeff]
      · intro r hr; simp [zero_pow hr]
    have h2 : ∀ a : Fin k, MvPowerSeries.constantCoeff
        ((PowerSeries.subst (MvPowerSeries.X (R := K) a) (sinhOverX K)) ^ (n - k)) = 1 := by
      intro a
      rw [map_pow, PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.X a), finsum_eq_single _ 0]
      · simp [constantCoeff_sinhOverX, PowerSeries.coeff_zero_eq_constantCoeff]
      · intro r hr; simp [zero_pow hr]
    simp [h1, h2]

end DiagonalRestriction

-- ============================================================================
-- Section 3.6: Block restriction, Fundamental Theorem of Symmetric Polynomials,
-- and Part B over ℂ
-- ============================================================================

section PartBComplex

/-- Restrict a power series from `Fin n × Fin n` to the top-left `Fin k × Fin k` block. -/
lemma hasSubst_block {K : Type u} [CommRing K] (n k : ℕ) :
    MvPowerSeries.HasSubst (fun p : Fin n × Fin n =>
      if h : p.1.1 < k ∧ p.2.1 < k then
        MvPowerSeries.X (R := K) ((⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩) : Fin k × Fin k)
      else 0) := by
  refine ⟨fun p => ?_, fun _ => Set.toFinite _⟩
  split_ifs <;> simp [IsNilpotent.zero]

noncomputable def blockSubstPS (K : Type u) [CommRing K] (n k : ℕ) :
    MvPowerSeries (Fin n × Fin n) K →ₐ[K] MvPowerSeries (Fin k × Fin k) K :=
  MvPowerSeries.substAlgHom (hasSubst_block (K := K) n k)

noncomputable def blockSubstPoly (K : Type u) [CommRing K] (n k : ℕ) :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin k × Fin k) K :=
  MvPolynomial.aeval fun p =>
    if h : p.1.1 < k ∧ p.2.1 < k then
      MvPolynomial.X (R := K) (⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩)
    else 0

lemma coeff_blockSubstPS {K : Type u} [CommRing K] {n k : ℕ} (hkn : k ≤ n)
    (F : MvPowerSeries (Fin n × Fin n) K) (d : (Fin k × Fin k) →₀ ℕ) :
    MvPowerSeries.coeff d (blockSubstPS K n k F) =
      MvPowerSeries.coeff (Finsupp.mapDomain (fun q : Fin k × Fin k =>
        (Fin.castLE hkn q.1, Fin.castLE hkn q.2)) d) F := by
  unfold blockSubstPS
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst (hasSubst_block n k)]
  let emb : Fin k × Fin k → Fin n × Fin n := fun q => (Fin.castLE hkn q.1, Fin.castLE hkn q.2)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h
    exact Prod.ext (Fin.castLE_injective hkn (congrArg Prod.fst h))
      (Fin.castLE_injective hkn (congrArg Prod.snd h))
  let e₀ : (Fin n × Fin n) →₀ ℕ := Finsupp.mapDomain emb d
  have hprod_eval : ∀ e : (Fin n × Fin n) →₀ ℕ,
      MvPowerSeries.coeff d
        (e.prod fun p r => (if h : p.1.1 < k ∧ p.2.1 < k then
          MvPowerSeries.X (R := K) (⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩) else 0) ^ r) =
      if e = e₀ then 1 else 0 := by
    intro e
    by_cases hsupp : ∀ p ∈ e.support, p.1.1 < k ∧ p.2.1 < k
    · let d' : (Fin k × Fin k) →₀ ℕ := Finsupp.comapDomain emb e hemb_inj.injOn
      have he_eq : Finsupp.mapDomain emb d' = e := by
        ext p
        by_cases hp : p.1.1 < k ∧ p.2.1 < k
        · let q : Fin k × Fin k := (⟨p.1.1, hp.1⟩, ⟨p.2.1, hp.2⟩)
          have hq : emb q = p := by ext <;> rfl
          rw [← hq, Finsupp.mapDomain_apply hemb_inj, Finsupp.comapDomain_apply]
        · have hnot : p ∉ e.support := fun hm => hp (hsupp p hm)
          rw [Finsupp.notMem_support_iff.mp hnot]
          by_contra hne
          have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨q, _, hq⟩
          rw [← hq] at hp
          exact hp ⟨q.1.2, q.2.2⟩
      have hprod_mon : (e.prod fun p r => (if h : p.1.1 < k ∧ p.2.1 < k then
              MvPowerSeries.X (R := K) ((⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩) : Fin k × Fin k) else 0) ^ r) =
            MvPowerSeries.monomial d' (1 : K) := by
        rw [← he_eq, Finsupp.prod_mapDomain_index_inj hemb_inj]
        have h1 : (d'.prod fun q r => (if h : (emb q).1.1 < k ∧ (emb q).2.1 < k then
              MvPowerSeries.X (R := K) ((⟨(emb q).1.1, h.1⟩, ⟨(emb q).2.1, h.2⟩) : Fin k × Fin k) else 0) ^ r) =
            d'.prod fun q r => (MvPowerSeries.X (R := K) q) ^ r := by
          refine Finset.prod_congr rfl fun q _ => ?_
          dsimp only
          have hq : (emb q).1.1 < k ∧ (emb q).2.1 < k := ⟨q.1.2, q.2.2⟩
          rw [dif_pos hq]; rfl
        rw [h1]
        induction d' using Finsupp.induction with
        | zero => simp
        | single_add q r f hq hr ih =>
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          have hsing : ((Finsupp.single q r).prod fun x m => MvPowerSeries.X (R := K) x ^ m) =
              MvPowerSeries.X (R := K) q ^ r := Finsupp.prod_single_index (pow_zero _)
          rw [hsing, ih, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [hprod_mon]
      by_cases hdd : d = d'
      · subst hdd
        rw [MvPowerSeries.coeff_monomial_same, if_pos he_eq.symm]
      · rw [MvPowerSeries.coeff_monomial_ne hdd, if_neg]
        intro hEq
        apply hdd
        have h2 : Finsupp.mapDomain emb d' = Finsupp.mapDomain emb d := he_eq.trans hEq
        exact (Finsupp.mapDomain_injective hemb_inj h2).symm
    · push Not at hsupp
      rcases hsupp with ⟨p₀, hp₀, hbad⟩
      have h0 : (e.prod fun p r => (if h : p.1.1 < k ∧ p.2.1 < k then
            MvPowerSeries.X (R := K) ((⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩) : Fin k × Fin k) else 0) ^ r) = 0 := by
        refine Finset.prod_eq_zero hp₀ ?_
        dsimp only
        rw [dif_neg (fun h => by have := hbad h.1; omega), zero_pow (Finsupp.mem_support_iff.mp hp₀)]
      rw [h0, map_zero]
      have hne : e ≠ e₀ := by
        rintro rfl
        have hmem := Finsupp.mapDomain_support hp₀
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨q, _, hq⟩
        rw [← hq] at hbad
        simp only [emb, Fin.val_castLE] at hbad
        have := hbad q.1.2
        have := q.2.2
        omega
      rw [if_neg hne]
  rw [finsum_eq_single _ e₀]
  · rw [hprod_eval e₀, if_pos rfl, smul_eq_mul, mul_one]
  · intro e he; rw [hprod_eval e, if_neg he, smul_zero]

lemma seriesPolyPair_rename_emb {K : Type u} [Field K] {n k : ℕ} (hkn : k ≤ n)
    (F : MvPowerSeries (Fin n × Fin n) K) (P : MvPolynomial (Fin k × Fin k) K) :
    seriesPolyPair F (MvPolynomial.rename (fun q : Fin k × Fin k =>
      (Fin.castLE hkn q.1, Fin.castLE hkn q.2)) P) =
      seriesPolyPair (blockSubstPS K n k F) P := by
  let emb : Fin k × Fin k → Fin n × Fin n := fun q => (Fin.castLE hkn q.1, Fin.castLE hkn q.2)
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h =>
    Prod.ext (Fin.castLE_injective hkn (congrArg Prod.fst h))
      (Fin.castLE_injective hkn (congrArg Prod.snd h))
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, seriesPolyPair_add, seriesPolyPair_add, hp, hq]
  | monomial d c =>
    rw [MvPolynomial.rename_monomial, seriesPolyPair_monomial, seriesPolyPair_monomial,
      coeff_blockSubstPS hkn]
    congr 2
    -- multiFactorial (mapDomain emb d) = multiFactorial d
    unfold multiFactorial
    have hsupp : (Finsupp.mapDomain emb d).support = d.support.image emb := by
      ext p; simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hp
        have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hp)
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨q, hq, rfl⟩
        exact ⟨q, Finsupp.mem_support_iff.mp hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        rwa [Finsupp.mapDomain_apply hemb_inj]
    rw [hsupp, Finset.prod_image (fun a _ b _ h => hemb_inj h)]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Finsupp.mapDomain_apply hemb_inj]

lemma principalMinorPoly_topBlock_eq_rename {K : Type u} [CommRing K] {n k : ℕ} (hkn : k ≤ n) :
    principalMinorPoly K (Finset.univ.image (Fin.castLE hkn)) =
      MvPolynomial.rename (fun q : Fin k × Fin k =>
        (Fin.castLE hkn q.1, Fin.castLE hkn q.2)) (commDet K k) := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hkn)
  let e : Fin k ≃ S :=
    { toFun := fun i => ⟨Fin.castLE hkn i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun x => ⟨x.1.1, by
        rcases Finset.mem_image.mp x.2 with ⟨i, _, hi⟩
        rw [← hi]; exact i.2⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  unfold principalMinorPoly commDet
  rw [algHom_map_det,
    ← Matrix.det_reindex_self e.symm (Matrix.of fun i j : S => MvPolynomial.X (R := K) (i.1, j.1))]
  congr 1; apply Matrix.ext; intro i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]

lemma eval_linearSubst_conj {K : Type u} [CommRing K] {n : ℕ}
    (g gInv A : Matrix (Fin n) (Fin n) K) (P : MvPolynomial (Fin n × Fin n) K) :
    MvPolynomial.eval (matCoords A) (linearSubst (conjMat g gInv) P) =
      MvPolynomial.eval (matCoords (g * A * gInv)) P := by
  have hcomp : (MvPolynomial.eval (matCoords A)).comp (linearSubst (conjMat g gInv)).toRingHom =
      MvPolynomial.eval (matCoords (g * A * gInv)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearSubst,
        MvPolynomial.aeval_X, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, matCoords, conjMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
  exact RingHom.congr_fun hcomp P

lemma blockSubstPS_conj_comm {K : Type u} [Field K] {n k : ℕ} (hkn : k ≤ n)
    (g gInv : Matrix (Fin k) (Fin k) K) (F : MvPowerSeries (Fin n × Fin n) K) :
    let G : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j =>
        if hi : i.1 < k then if hj : j.1 < k then g ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if i = j then 1 else 0
    let GInv : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j =>
        if hi : i.1 < k then if hj : j.1 < k then gInv ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if i = j then 1 else 0
    linearSubstPS (conjMat g gInv) (blockSubstPS K n k F) =
      blockSubstPS K n k (linearSubstPS (conjMat G GInv) F) := by
  intro G GInv
  unfold linearSubstPS blockSubstPS
  rw [MvPowerSeries.substAlgHom_comp_substAlgHom_apply,
    MvPowerSeries.substAlgHom_comp_substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  congr 1
  funext p
  simp only [Function.comp_apply, MvPowerSeries.substAlgHom_apply]
  by_cases hp : p.1.1 < k ∧ p.2.1 < k
  · rw [dif_pos hp, MvPowerSeries.subst_X (hasSubst_linear (conjMat g gInv)),
      ← MvPowerSeries.substAlgHom_apply (hasSubst_block n k), map_sum]
    have hL : ∑ q : Fin k × Fin k, conjMat g gInv (⟨p.1.1, hp.1⟩, ⟨p.2.1, hp.2⟩) q • MvPowerSeries.X (R := K) q =
        ∑ q : Fin k × Fin k, (g ⟨p.1.1, hp.1⟩ q.1 * gInv q.2 ⟨p.2.1, hp.2⟩) • MvPowerSeries.X (R := K) q := rfl
    rw [hL]
    let emb : Fin k × Fin k → Fin n × Fin n := fun q => (Fin.castLE hkn q.1, Fin.castLE hkn q.2)
    rw [← Finset.sum_filter_of_ne (p := fun r : Fin n × Fin n => r.1.1 < k ∧ r.2.1 < k)]
    · refine Finset.sum_bij (fun q _ => emb q) ?_ ?_ ?_ ?_
      · intro q _; simp [emb, q.1.2, q.2.2]
      · intro q₁ _ q₂ _ h
        exact Prod.ext (Fin.castLE_injective hkn (congrArg Prod.fst h))
          (Fin.castLE_injective hkn (congrArg Prod.snd h))
      · intro r hr
        have hr' := (Finset.mem_filter.mp hr).2
        exact ⟨(⟨r.1.1, hr'.1⟩, ⟨r.2.1, hr'.2⟩), Finset.mem_univ _, by ext <;> rfl⟩
      · intro q _
        rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_smul (hasSubst_block n k),
          MvPowerSeries.subst_X (hasSubst_block n k), dif_pos ⟨q.1.2, q.2.2⟩]
        simp only [conjMat, G, GInv, Matrix.of_apply, emb, Fin.val_castLE,
          dif_pos hp.1, dif_pos hp.2, dif_pos q.1.2, dif_pos q.2.2]
    · intro r _ hne
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_smul (hasSubst_block n k),
        MvPowerSeries.subst_X (hasSubst_block n k)] at hne
      by_contra hr; rw [dif_neg hr, smul_zero] at hne; exact hne rfl
  · rw [dif_neg hp, ← MvPowerSeries.substAlgHom_apply (hasSubst_linear (conjMat g gInv)), map_zero,
      ← MvPowerSeries.substAlgHom_apply (hasSubst_block n k), map_sum]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_smul (hasSubst_block n k),
      MvPowerSeries.subst_X (hasSubst_block n k)]
    by_cases hr : r.1.1 < k ∧ r.2.1 < k
    · rw [dif_pos hr]
      have h0 : conjMat G GInv p r = 0 := by
        simp only [conjMat, G, GInv, Matrix.of_apply]
        by_cases h1 : p.1.1 < k
        · have h2 : ¬p.2.1 < k := fun h2 => hp ⟨h1, h2⟩
          rw [dif_pos hr.2, dif_neg h2, mul_zero]
        · have hne : p.1 ≠ r.1 := fun h => h1 (h ▸ hr.1)
          rw [dif_neg h1, if_neg hne, zero_mul]
      rw [h0, zero_smul]
    · rw [dif_neg hr, smul_zero]

lemma blockDiag_mul_inv {K : Type u} [CommRing K] {n k : ℕ} (hkn : k ≤ n)
    (g gInv : Matrix (Fin k) (Fin k) K) (hg : g * gInv = 1) :
    (Matrix.of fun i j : Fin n =>
        if hi : i.1 < k then if hj : j.1 < k then g ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if i = j then 1 else 0) *
      (Matrix.of fun i j : Fin n =>
        if hi : i.1 < k then if hj : j.1 < k then gInv ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if i = j then 1 else 0) = 1 := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < k
  · simp_rw [dif_pos hi]
    by_cases hj : j.1 < k
    · rw [← Finset.sum_filter_of_ne (p := fun r : Fin n => r.1 < k)]
      · have hsum : (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 < k),
            (if hr : r.1 < k then g ⟨i.1, hi⟩ ⟨r.1, hr⟩ else 0) *
            (if hr : r.1 < k then if hj' : j.1 < k then gInv ⟨r.1, hr⟩ ⟨j.1, hj'⟩ else 0 else if r = j then 1 else 0)) =
            (g * gInv) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
          rw [Matrix.mul_apply]
          symm
          refine Finset.sum_bij (fun (r : Fin k) _ => (⟨r.1, lt_of_lt_of_le r.2 hkn⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro r _; simp [r.2]
          · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro r hr; exact ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩
          · intro r _; simp [r.2, hj]
        rw [hsum, hg, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (Fin.mk.inj h)))]
      · intro r _ hne; by_contra hr; rw [dif_neg hr, zero_mul] at hne; exact hne rfl
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hij]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.1 < k
      · rw [dif_pos hr, dif_pos hr, dif_neg hj, mul_zero]
      · rw [dif_neg hr, zero_mul]
  · simp_rw [dif_neg hi]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, one_mul, dif_neg hi]
    · intro r _ hri; rw [if_neg (Ne.symm hri), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))

lemma diagSubstPS_comp_blockSubstPS {K : Type u} [CommRing K] {n k : ℕ} (hkn : k ≤ n)
    (F : MvPowerSeries (Fin n × Fin n) K) :
    diagSubstPS K k k (blockSubstPS K n k F) = diagSubstPS K n k F := by
  unfold diagSubstPS blockSubstPS
  rw [MvPowerSeries.substAlgHom_comp_substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  congr 1; funext p
  simp only [Function.comp_apply, MvPowerSeries.substAlgHom_apply]
  by_cases hp : p.1.1 < k ∧ p.2.1 < k
  · rw [dif_pos hp, MvPowerSeries.subst_X (hasSubst_diag k k)]
    by_cases h12 : p.1 = p.2
    · have h12' : (⟨p.1.1, hp.1⟩ : Fin k) = ⟨p.2.1, hp.2⟩ := Fin.ext (show p.1.1 = p.2.1 from congrArg Fin.val h12)
      rw [dif_pos ⟨h12', hp.1⟩, dif_pos ⟨h12, hp.1⟩]
    · have h12' : (⟨p.1.1, hp.1⟩ : Fin k) ≠ ⟨p.2.1, hp.2⟩ := fun h => h12 (Fin.ext (Fin.mk.inj h))
      rw [dif_neg (fun h => h12' h.1), dif_neg (fun h => h12 h.1)]
  · rw [dif_neg hp, ← MvPowerSeries.substAlgHom_apply (hasSubst_diag k k), map_zero]
    rw [dif_neg]; rintro ⟨h12, hlt⟩
    exact hp ⟨hlt, h12 ▸ hlt⟩

lemma eval_diag_matrixEsymm {K : Type u} [CommRing K] (k m : ℕ) (y : Fin k → K) :
    MvPolynomial.eval (matCoords (Matrix.diagonal y)) (matrixEsymm K k m) =
      MvPolynomial.eval y (MvPolynomial.esymm (Fin k) K m) := by
  unfold matrixEsymm MvPolynomial.esymm
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold principalMinorPoly
  rw [RingHom.map_det (MvPolynomial.eval (matCoords (Matrix.diagonal y))),
    RingHom.mapMatrix_apply, map_prod]
  have hdiag : (Matrix.of fun i j : S => MvPolynomial.X (R := K) (i.1, j.1)).map
      (MvPolynomial.eval (matCoords (Matrix.diagonal y))) =
      Matrix.diagonal (fun i : S => y i.1) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X, matCoords,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_coe_sort]
  simp

lemma eval_diag_eq_eval_diagSubstPoly {K : Type u} [CommRing K] {k : ℕ}
    (y : Fin k → K) (P : MvPolynomial (Fin k × Fin k) K) :
    MvPolynomial.eval (matCoords (Matrix.diagonal y)) P =
      MvPolynomial.eval y (diagSubstPoly K (k := k) P) := by
  have hcomp : (MvPolynomial.eval y).comp (diagSubstPoly K (n := k) (k := k)).toRingHom =
      MvPolynomial.eval (matCoords (Matrix.diagonal y)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, diagSubstPoly,
        MvPolynomial.aeval_X, MvPolynomial.eval_X, matCoords, Matrix.diagonal_apply]
      by_cases hp : p.1 = p.2
      · rw [dif_pos ⟨hp, p.1.2⟩, if_pos hp, MvPolynomial.eval_X]
      · rw [dif_neg (fun h => hp h.1), if_neg hp, map_zero]
  exact (RingHom.congr_fun hcomp P).symm

lemma isHomogeneous_vandermondePoly {K : Type u} [CommRing K] (k : ℕ) :
    (vandermondePoly K k).IsHomogeneous (k * (k - 1) / 2) := by
  have hcard_pairs : (∑ i : Fin k, (Finset.Ioi i).card) = k * (k - 1) / 2 := by
    have h2 : 2 * (∑ i : Fin k, (Finset.Ioi i).card) = k * (k - 1) := by
      have hsum_eq : ∑ i : Fin k, ((Finset.Ioi i).card + (Finset.Iio i).card) = k * (k - 1) := by
        have heach : ∀ i : Fin k, (Finset.Ioi i).card + (Finset.Iio i).card = k - 1 := by
          intro i
          have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
            Finset.disjoint_left.mpr fun x h1 h2 => lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
          have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
            ext x; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · rintro (h | h) <;> [exact ne_of_gt h; exact ne_of_lt h]
            · intro h; rcases lt_or_gt_of_ne h with hlt | hgt
              · exact Or.inr hlt
              · exact Or.inl hgt
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hswap : (∑ i : Fin k, (Finset.Iio i).card) = ∑ i : Fin k, (Finset.Ioi i).card := by
        have h1 : (∑ i : Fin k, (Finset.Iio i).card) = ∑ i : Fin k, ∑ j : Fin k, if j < i then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j; simp
        have h2 : (∑ i : Fin k, (Finset.Ioi i).card) = ∑ i : Fin k, ∑ j : Fin k, if i < j then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j; simp
        rw [h1, h2, Finset.sum_comm]
      rw [Finset.sum_add_distrib, hswap] at hsum_eq
      omega
    omega
  rw [← hcard_pairs]
  unfold vandermondePoly
  refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
  have h1 : (Finset.Ioi i).card = ∑ _j ∈ Finset.Ioi i, 1 := by simp
  rw [h1]
  exact MvPolynomial.IsHomogeneous.prod (Finset.Ioi i) _ _ fun j _ =>
    (MvPolynomial.isHomogeneous_X K i).sub (MvPolynomial.isHomogeneous_X K j)

lemma multiDegree_staircase (k : ℕ) :
    multiDegree (staircase k) = k * (k - 1) / 2 + k := by
  rw [multiDegree_eq_sum_univ]
  have hval : ∀ j : Fin k, staircase k j = k - j.1 := by
    intro j
    simp only [staircase, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hval]
  clear hval
  have h2 : 2 * (∑ j : Fin k, (k - j.1)) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [mul_add, ih]; ring
  have heven : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · refine ⟨(2 * r + 1) * r, ?_⟩
      rw [Nat.add_sub_cancel]; ring
  have hmul : k * (k + 1) = k * (k - 1) + 2 * k := by
    cases k with
    | zero => simp
    | succ k => simp [Nat.add_sub_cancel]; ring
  omega

/-- Key evaluation of `seriesPolyPair (dufloJHalf ℂ n) (principalMinorPoly ℂ S)` given
Lemmas 2A, 2B, and B2! -/
lemma seriesPolyPair_dufloJHalf_principalMinor_complex
    (h2A : ∀ (k m : ℕ) (a : Fin m → ℕ), (∑ r : Fin m, a r) = k →
      polyPair (∏ r : Fin m, matrixEsymm ℂ k (a r)) (commDet ℂ k) = (k.factorial : ℂ))
    (h2B : ∀ (k m : ℕ) (a : Fin m → ℕ), (∑ r : Fin m, a r) = k →
      MvPolynomial.coeff (staircase k)
        (vandermondePoly ℂ k * ∏ r : Fin m, MvPolynomial.esymm (Fin k) ℂ (a r)) = 1)
    (hB2 : ∀ (n k : ℕ), k ≤ n →
      (k.factorial : ℂ) * MvPowerSeries.coeff (staircase k)
          ((vandermondePoly ℂ k : MvPowerSeries (Fin k) ℂ) * jHalfDiag ℂ n k) =
        esymmVec (rho ℂ n) k / (Nat.choose n k : ℂ))
    (n : ℕ) (S : Finset (Fin n)) :
    seriesPolyPair (dufloJHalf ℂ n) (principalMinorPoly ℂ S) =
      esymmVec (rho ℂ n) S.card / (Nat.choose n S.card : ℂ) := by
  set k := S.card
  have hkn : k ≤ n := by simpa [k] using Finset.card_le_univ S
  -- Step 1: By permutation conjugation invariance, reduce S to topBlock = {0, ..., k-1}
  let topBlock : Finset (Fin n) := Finset.univ.image (Fin.castLE hkn)
  have htop_card : topBlock.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_univ, Fintype.card_fin]
  have hS_to_top : seriesPolyPair (dufloJHalf ℂ n) (principalMinorPoly ℂ S) =
      seriesPolyPair (dufloJHalf ℂ n) (principalMinorPoly ℂ topBlock) := by
    -- Pick π : Perm (Fin n) mapping topBlock to S
    have hcard_c : (Finset.univ \ topBlock).card = (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, htop_card]
    let eIn : {x : Fin n // x ∈ topBlock} ≃ {x : Fin n // x ∈ S} :=
      Fintype.equivOfCardEq (by simp [htop_card, k])
    let eOut : {x : Fin n // x ∉ topBlock} ≃ {x : Fin n // x ∉ S} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ∉ topBlock} = (Finset.univ \ topBlock).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        have h2 : Fintype.card {x : Fin n // x ∉ S} = (Finset.univ \ S).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [h1, h2, hcard_c])
    let π : Equiv.Perm (Fin n) :=
      { toFun := fun x => if hx : x ∈ topBlock then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
        invFun := fun y => if hy : y ∈ S then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ topBlock
          · simp only [dif_pos hx, dif_pos (eIn ⟨x, hx⟩).2]
            exact congrArg Subtype.val (eIn.symm_apply_apply ⟨x, hx⟩)
          · simp only [dif_neg hx, dif_neg (eOut ⟨x, hx⟩).2]
            exact congrArg Subtype.val (eOut.symm_apply_apply ⟨x, hx⟩)
        right_inv := fun y => by
          by_cases hy : y ∈ S
          · simp only [dif_pos hy, dif_pos (eIn.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (eIn.apply_symm_apply ⟨y, hy⟩)
          · simp only [dif_neg hy, dif_neg (eOut.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hy⟩) }
    have hπ_mem : ∀ x : Fin n, π x ∈ S ↔ x ∈ topBlock := by
      intro x; by_cases hx : x ∈ topBlock
      · simp [π, hx, (eIn ⟨x, hx⟩).2]
      · simp [π, hx, (eOut ⟨x, hx⟩).2]
    let Pπ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if π i = j then 1 else 0
    let PπInv : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = π j then 1 else 0
    have hP1 : Pπ * PπInv = 1 := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Pπ, PπInv, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (π i)]
      · simp [π.injective.eq_iff]
      · intro r _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hP2 : PπInv * Pπ = 1 := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Pπ, PπInv, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (π.symm i)]
      · simp [Equiv.apply_symm_apply, eq_comm]
      · intro r _ hne
        have : i ≠ π r := fun h => hne (by rw [h, Equiv.symm_apply_apply])
        rw [if_neg this, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hlin_minor : linearSubst (conjMat Pπ PπInv) (principalMinorPoly ℂ topBlock) =
        principalMinorPoly ℂ S := by
      -- Check linearSubst (conjMat Pπ PπInv) (X (i, j)) = X (π i, π j)
      have hX : ∀ i j : Fin n, linearSubst (conjMat Pπ PπInv) (MvPolynomial.X (R := ℂ) (i, j)) =
          MvPolynomial.X (R := ℂ) (π i, π j) := by
        intro i j
        simp only [linearSubst, MvPolynomial.aeval_X, conjMat, Pπ, PπInv, Matrix.of_apply]
        rw [Finset.sum_eq_single (π i, π j)]
        · simp
        · rintro ⟨a, b⟩ _ hne
          by_cases ha : π i = a
          · have hb : b ≠ π j := fun hb => hne (Prod.ext ha.symm hb)
            rw [if_neg hb, mul_zero, zero_smul]
          · rw [if_neg ha, zero_mul, zero_smul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      unfold principalMinorPoly
      rw [algHom_map_det]
      let eBlk : topBlock ≃ S :=
        { toFun := fun x => ⟨π x.1, (hπ_mem x.1).mpr x.2⟩
          invFun := fun y => ⟨π.symm y.1, (hπ_mem (π.symm y.1)).mp (by simpa using y.2)⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
      rw [← Matrix.det_reindex_self eBlk.symm (Matrix.of fun i j : S => MvPolynomial.X (R := ℂ) (i.1, j.1))]
      congr 1; apply Matrix.ext; intro i j
      simp [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hX, eBlk]
    rw [← hlin_minor, seriesPolyPair_linearSubst, conjMat_transpose]
    have ht1 : Pπ.transpose * PπInv.transpose = 1 := by rw [← Matrix.transpose_mul, hP2, Matrix.transpose_one]
    have ht2 : PπInv.transpose * Pπ.transpose = 1 := by rw [← Matrix.transpose_mul, hP1, Matrix.transpose_one]
    rw [linearSubstPS_conj_dufloJHalf Pπ.transpose PπInv.transpose ht1 ht2]
  rw [hS_to_top, principalMinorPoly_topBlock_eq_rename hkn, seriesPolyPair_rename_emb hkn]
  -- Step 2: Replace blockSubstPS (dufloJHalf ℂ n) by its degree-k homogeneous part H_k
  let Fblk : MvPowerSeries (Fin k × Fin k) ℂ := blockSubstPS ℂ n k (dufloJHalf ℂ n)
  let Hk : MvPolynomial (Fin k × Fin k) ℂ := homogPart k Fblk
  have hpair_Hk : seriesPolyPair Fblk (commDet ℂ k) = polyPair Hk (commDet ℂ k) := by
    unfold polyPair seriesPolyPair
    refine Finset.sum_congr rfl fun α hα => ?_
    have hdet_hom : (commDet ℂ k).IsHomogeneous k := by
      unfold commDet
      rw [Matrix.det_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      have h1 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k × Fin k) ℂ).IsHomogeneous 0 := by
        rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k × Fin k) ℂ) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp]
        exact MvPolynomial.isHomogeneous_C _ _
      have h2 : (∏ i : Fin k, MvPolynomial.X (R := ℂ) (σ i, i)).IsHomogeneous k := by
        simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun i : Fin k => MvPolynomial.X (R := ℂ) (σ i, i)) (fun _ => 1)
          (fun i _ => MvPolynomial.isHomogeneous_X ℂ _)
      simpa using h1.mul h2
    have hαk : multiDegree α = k :=
      (isHomogeneous_iff_multiDegree k _).mp hdet_hom α (MvPolynomial.mem_support_iff.mp hα)
    rw [MvPolynomial.coeff_coe, coeff_homogPart, if_pos hαk]
  rw [hpair_Hk]
  -- Step 3: Hk is GL_k(ℂ)-conjugation-invariant
  have hHk_conj : ∀ (g gInv A : Matrix (Fin k) (Fin k) ℂ), g * gInv = 1 → gInv * g = 1 →
      MvPolynomial.eval (matCoords (g * A * gInv)) Hk =
        MvPolynomial.eval (matCoords A) Hk := by
    intro g gInv A hg1 hg2
    rw [← eval_linearSubst_conj g gInv A Hk]
    congr 1
    -- Show linearSubst (conjMat g gInv) Hk = Hk
    have hFblk_inv : linearSubstPS (conjMat g gInv) Fblk = Fblk := by
      dsimp only [Fblk]
      rw [blockSubstPS_conj_comm hkn g gInv (dufloJHalf ℂ n)]
      rw [linearSubstPS_conj_dufloJHalf _ _ (blockDiag_mul_inv hkn g gInv hg1) (blockDiag_mul_inv hkn gInv g hg2)]
    ext d
    by_cases hdk : multiDegree d = k
    · have h1 := congrArg (MvPowerSeries.coeff d) hFblk_inv
      rw [coeff_linearSubstPS, hdk] at h1
      rw [h1, coeff_homogPart, if_pos hdk]
    · have hL0 : MvPolynomial.coeff d (linearSubst (conjMat g gInv) Hk) = 0 := by
        by_contra hne
        exact hdk ((isHomogeneous_iff_multiDegree k _).mp (isHomogeneous_linearSubst _ (isHomogeneous_homogPart k Fblk)) d hne)
      rw [hL0, coeff_homogPart, if_neg hdk]
  -- Step 4: Diagonal restriction hk = diagSubstPoly Hk equals homogPart k (jHalfDiag ℂ n k) and is symmetric!
  let hk : MvPolynomial (Fin k) ℂ := diagSubstPoly ℂ (n := k) (k := k) Hk
  have hhk_eq : hk = homogPart k (jHalfDiag ℂ n k) := by
    ext d
    rw [coeff_homogPart]
    by_cases hdk : multiDegree d = k
    · rw [if_pos hdk]
      have h1 : MvPowerSeries.coeff d (diagSubstPS ℂ k k Fblk) =
          MvPowerSeries.coeff d (jHalfDiag ℂ n k) := by
        dsimp only [Fblk]
        rw [diagSubstPS_comp_blockSubstPS hkn, diagSubstPS_dufloJHalf n k hkn]
      rw [coeff_diagSubstPS_homog, hdk] at h1
      exact h1
    · rw [if_neg hdk]
      have hhom : hk.IsHomogeneous k := by
        -- diagSubstPoly preserves degree k
        have hlin : ∀ p : Fin k × Fin k,
            (if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (R := ℂ) (⟨p.1.1, h.2⟩ : Fin k) else 0).IsHomogeneous 1 := by
          intro p; split_ifs
          · exact MvPolynomial.isHomogeneous_X ℂ _
          · exact MvPolynomial.isHomogeneous_zero _ _ _
        rw [show hk = diagSubstPoly ℂ (n := k) (k := k) Hk from rfl, Hk.as_sum, map_sum]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
        have hek : multiDegree e = k :=
          (isHomogeneous_iff_multiDegree k _).mp (isHomogeneous_homogPart k Fblk) e (MvPolynomial.mem_support_iff.mp he)
        simp only [diagSubstPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        have hprod : (e.prod fun p r =>
            (if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (R := ℂ) (⟨p.1.1, h.2⟩ : Fin k) else 0) ^ r).IsHomogeneous k := by
          unfold Finsupp.prod
          have h1 := MvPolynomial.IsHomogeneous.prod e.support
            (fun p => (if h : p.1 = p.2 ∧ p.1.1 < k then MvPolynomial.X (R := ℂ) (⟨p.1.1, h.2⟩ : Fin k) else 0) ^ (e p))
            (fun p => e p) (fun p _ => by simpa using (hlin p).pow (e p))
          rwa [show ∑ p ∈ e.support, e p = k from hek] at h1
        simpa using (MvPolynomial.isHomogeneous_C (Fin k) (MvPolynomial.coeff e Hk)).mul hprod
      by_contra hne
      exact hdk ((isHomogeneous_iff_multiDegree k _).mp hhom d hne)
  have hhk_sym : hk.IsSymmetric := by
    intro σ
    apply MvPolynomial.funext
    intro y
    rw [MvPolynomial.eval_rename]
    rw [← eval_diag_eq_eval_diagSubstPoly (y ∘ σ) Hk, ← eval_diag_eq_eval_diagSubstPoly y Hk]
    -- Matrix.diagonal (y ∘ σ) = Pσ * Matrix.diagonal y * PσInv
    let Pσ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => if σ i = j then 1 else 0
    let PσInv : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => if i = σ j then 1 else 0
    have hP1 : Pσ * PσInv = 1 := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Pσ, PσInv, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · simp [σ.injective.eq_iff]
      · intro r _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hP2 : PσInv * Pσ = 1 := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Pσ, PσInv, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp [Equiv.apply_symm_apply, eq_comm]
      · intro r _ hne
        have : i ≠ σ r := fun h => hne (by rw [h, Equiv.symm_apply_apply])
        rw [if_neg this, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hconj_diag : Matrix.diagonal (y ∘ σ) = Pσ * Matrix.diagonal y * PσInv := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Pσ, PσInv, Matrix.of_apply, Function.comp_apply]
      rw [Finset.sum_eq_single (σ j)]
      · rw [if_pos rfl, mul_one, Finset.sum_eq_single (σ j)]
        · rw [if_pos rfl]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, σ.injective.ne hij]
        · intro r _ hne; rw [if_neg hne, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro r _ hne; rw [if_neg hne, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hconj_diag]
    exact hHk_conj Pσ PσInv (Matrix.diagonal y) hP1 hP2
  -- Step 5: Write hk as a weighted-degree-k polynomial Fk in elementary symmetric polynomials!
  obtain ⟨F, hF⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℂ k).2 ⟨hk, hhk_sym⟩
  have hF_eq : MvPolynomial.aeval (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.1 + 1)) F = hk := by
    have := congrArg Subtype.val hF
    simpa [MvPolynomial.esymmAlgHom_apply] using this
  let wt : (Fin k →₀ ℕ) → ℕ := fun d => ∑ i : Fin k, d i * (i.1 + 1)
  let Fk : MvPolynomial (Fin k) ℂ :=
    ∑ d ∈ F.support.filter (fun d => wt d = k), MvPolynomial.monomial d (MvPolynomial.coeff d F)
  have hFk_eq : MvPolynomial.aeval (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.1 + 1)) Fk = hk := by
    have hmon_hom : ∀ d : Fin k →₀ ℕ,
        (MvPolynomial.aeval (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.1 + 1))
          (MvPolynomial.monomial d (MvPolynomial.coeff d F))).IsHomogeneous (wt d) := by
      intro d
      simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have hprod : (d.prod fun i r => (MvPolynomial.esymm (Fin k) ℂ (i.1 + 1)) ^ r).IsHomogeneous (wt d) := by
        unfold Finsupp.prod wt
        have hwt_supp : ∑ i : Fin k, d i * (i.1 + 1) = ∑ i ∈ d.support, d i * (i.1 + 1) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
        rw [hwt_supp]
        have hesymm_hom : ∀ r : ℕ, (MvPolynomial.esymm (Fin k) ℂ r).IsHomogeneous r := fun r => by
          unfold MvPolynomial.esymm
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
          have hc : s.card = r := (Finset.mem_powersetCard.mp hs).2
          simpa [hc] using MvPolynomial.IsHomogeneous.prod s
            (fun i => MvPolynomial.X (R := ℂ) i) (fun _ => 1)
            (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
        exact MvPolynomial.IsHomogeneous.prod d.support _ _ fun i _ => by
          simpa [mul_comm] using (hesymm_hom (i.1 + 1)).pow (d i)
      simpa using (MvPolynomial.isHomogeneous_C (Fin k) (MvPolynomial.coeff d F)).mul hprod
    ext e
    by_cases hek : multiDegree e = k
    · rw [← hF_eq, F.as_sum, map_sum, MvPolynomial.coeff_sum]
      simp only [Fk, map_sum, MvPolynomial.coeff_sum]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun d => wt d = k)]
      intro d _ hne
      by_contra hwt
      exact hne (by
        by_contra hnz
        exact hwt (((isHomogeneous_iff_multiDegree (wt d) _).mp (hmon_hom d) e hnz).symm.trans hek))
    · have hL0 : MvPolynomial.coeff e
          (MvPolynomial.aeval (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.1 + 1)) Fk) = 0 := by
        simp only [Fk, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hwt : wt d = k := (Finset.mem_filter.mp hd).2
        by_contra hnz
        exact hek (((isHomogeneous_iff_multiDegree (wt d) _).mp (hmon_hom d) e hnz).trans hwt)
      have hR0 : MvPolynomial.coeff e hk = 0 := by
        rw [hhk_eq, coeff_homogPart, if_neg hek]
      rw [hL0, hR0]
  -- Step 6: Lift to Qk = aeval (matrixEsymm ℂ k (i+1)) Fk and prove Hk = Qk!
  let Qk : MvPolynomial (Fin k × Fin k) ℂ :=
    MvPolynomial.aeval (fun i : Fin k => matrixEsymm ℂ k (i.1 + 1)) Fk
  have hHk_eq_Qk : Hk = Qk := by
    apply sub_eq_zero.mp
    apply eq_zero_of_conj_invariant_of_diag_zero
    · intro g gInv A hg1 hg2
      rw [map_sub, map_sub, hHk_conj g gInv A hg1 hg2]
      congr 1
      -- Qk is conjugation-invariant because every matrixEsymm ℂ k (i+1) is!
      have heval_Q : ∀ B : Matrix (Fin k) (Fin k) ℂ,
          MvPolynomial.eval (matCoords B) Qk =
            MvPolynomial.eval (fun i : Fin k => MvPolynomial.eval (matCoords B) (matrixEsymm ℂ k (i.1 + 1))) Fk := by
        intro B
        have hcomp : (MvPolynomial.eval (matCoords B)).comp
            (MvPolynomial.aeval (fun i : Fin k => matrixEsymm ℂ k (i.1 + 1))).toRingHom =
            MvPolynomial.eval (fun i : Fin k => MvPolynomial.eval (matCoords B) (matrixEsymm ℂ k (i.1 + 1))) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        exact RingHom.congr_fun hcomp Fk
      rw [heval_Q (g * A * gInv), heval_Q A]
      congr 2; funext i
      exact eval_conj_matrixEsymm (i.1 + 1) g gInv A hg1 hg2
    · intro y
      rw [map_sub, eval_diag_eq_eval_diagSubstPoly y Hk]
      have hQdiag : MvPolynomial.eval (matCoords (Matrix.diagonal y)) Qk = MvPolynomial.eval y hk := by
        rw [← hFk_eq]
        have hcomp1 : (MvPolynomial.eval (matCoords (Matrix.diagonal y))).comp
            (MvPolynomial.aeval (R := ℂ) (fun i : Fin k => matrixEsymm ℂ k (i.1 + 1))).toRingHom =
            (MvPolynomial.eval y).comp
            (MvPolynomial.aeval (R := ℂ) (fun i : Fin k => MvPolynomial.esymm (Fin k) ℂ (i.1 + 1))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp [eval_diag_matrixEsymm]
        exact RingHom.congr_fun hcomp1 Fk
      rw [hQdiag, sub_self]
  -- Step 7: Pair Hk = Qk with commDet ℂ k using Lemma 2A and Lemma 2B!
  have hpair_eq_staircase : polyPair Hk (commDet ℂ k) =
      (k.factorial : ℂ) * MvPolynomial.coeff (staircase k) (vandermondePoly ℂ k * hk) := by
    rw [hHk_eq_Qk, ← hFk_eq]
    simp only [Qk, Fk, map_sum, polyPair_sum_left, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hwt : wt d = k := (Finset.mem_filter.mp hd).2
    -- Convert d.prod (fun i r => f (i+1) ^ r) into ∏ r : Fin m, f (a r) with ∑ r, a r = k!
    let L : List ℕ := (Finset.univ : Finset (Fin k)).toList.flatMap (fun i => List.replicate (d i) (i.1 + 1))
    let m := L.length
    let a : Fin m → ℕ := fun r => L[r.1]'r.2
    have hsum_a : (∑ r : Fin m, a r) = k := by
      have h1 : (∑ r : Fin m, a r) = L.sum := by
        rw [← List.sum_ofFn (f := a)]
        congr 1
        apply List.ext_getElem
        · simp [m]
        · intro j hj1 hj2; simp [a]
      have hflat : ∀ (xs : List (Fin k)),
          (xs.flatMap (fun i => List.replicate (d i) (i.1 + 1))).sum =
            (xs.map (fun i => d i * (i.1 + 1))).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih, List.sum_replicate, smul_eq_mul]
      rw [h1, hflat]
      have hmap : ((Finset.univ : Finset (Fin k)).toList.map (fun i => d i * (i.1 + 1))).sum =
          ∑ i : Fin k, d i * (i.1 + 1) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hmap]; exact hwt
    have hprod_eq : ∀ {R : Type} [CommRing R] (f : ℕ → R),
        (d.prod fun i r => f (i.1 + 1) ^ r) = ∏ r : Fin m, f (a r) := by
      intro R _ f
      have h1 : (∏ r : Fin m, f (a r)) = (L.map f).prod := by
        rw [← List.prod_ofFn (f := fun r => f (a r))]
        congr 1
        apply List.ext_getElem
        · simp [m]
        · intro j hj1 hj2; simp [a]
      have hflat : ∀ (xs : List (Fin k)),
          ((xs.flatMap (fun i => List.replicate (d i) (i.1 + 1))).map f).prod =
            (xs.map (fun i => f (i.1 + 1) ^ (d i))).prod := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate]
      rw [h1, hflat]
      have hmap : ((Finset.univ : Finset (Fin k)).toList.map (fun i => f (i.1 + 1) ^ (d i))).prod =
          ∏ i : Fin k, f (i.1 + 1) ^ (d i) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hmap]
      unfold Finsupp.prod
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      dsimp only
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
    rw [polyPair_smul_left, mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [hprod_eq (fun r => matrixEsymm ℂ k r), hprod_eq (fun r => MvPolynomial.esymm (Fin k) ℂ r)]
    rw [h2A k m a hsum_a, h2B k m a hsum_a]
    ring
  rw [hpair_eq_staircase]
  -- Step 8: Show coeff (staircase k) (vandermonde * hk) = coeff (staircase k) (vandermonde * jHalfDiag)
  have hcoeff_trunc : MvPolynomial.coeff (staircase k) (vandermondePoly ℂ k * hk) =
      MvPowerSeries.coeff (staircase k)
        ((vandermondePoly ℂ k : MvPowerSeries (Fin k) ℂ) * jHalfDiag ℂ n k) := by
    rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hv : MvPowerSeries.coeff p.1 (vandermondePoly ℂ k : MvPowerSeries (Fin k) ℂ) = 0
    · rw [hv, zero_mul, zero_mul]
    · rw [MvPolynomial.coeff_coe] at hv
      have hp1_deg : multiDegree p.1 = k * (k - 1) / 2 :=
        (isHomogeneous_iff_multiDegree _ _).mp (isHomogeneous_vandermondePoly k) p.1 hv
      have hp2_deg : multiDegree p.2 = k := by
        have hsum := congrArg multiDegree hp
        rw [multiDegree_add, multiDegree_staircase, hp1_deg] at hsum
        omega
      rw [hhk_eq, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_homogPart, if_pos hp2_deg]
  rw [hcoeff_trunc]
  exact hB2 n k hkn

/-- Part B over `ℂ`: `applyPowerSeriesDiff (dufloJHalf ℂ n) (commDet ℂ n) = targetPoly ℂ n`. -/
lemma applyPowerSeriesDiff_dufloJHalf_commDet_complex
    (h2A : ∀ (k m : ℕ) (a : Fin m → ℕ), (∑ r : Fin m, a r) = k →
      polyPair (∏ r : Fin m, matrixEsymm ℂ k (a r)) (commDet ℂ k) = (k.factorial : ℂ))
    (h2B : ∀ (k m : ℕ) (a : Fin m → ℕ), (∑ r : Fin m, a r) = k →
      MvPolynomial.coeff (staircase k)
        (vandermondePoly ℂ k * ∏ r : Fin m, MvPolynomial.esymm (Fin k) ℂ (a r)) = 1)
    (hB2 : ∀ (n k : ℕ), k ≤ n →
      (k.factorial : ℂ) * MvPowerSeries.coeff (staircase k)
          ((vandermondePoly ℂ k : MvPowerSeries (Fin k) ℂ) * jHalfDiag ℂ n k) =
        esymmVec (rho ℂ n) k / (Nat.choose n k : ℂ))
    (n : ℕ) :
    applyPowerSeriesDiff (dufloJHalf ℂ n) (commDet ℂ n) = targetPoly ℂ n := by
  apply sub_eq_zero.mp
  apply eq_zero_of_conj_invariant_of_diag_zero
  · intro g gInv A hg1 hg2
    rw [map_sub, map_sub, eval_conj_applyPowerSeriesDiff_dufloJHalf_commDet g gInv A hg1 hg2]
    congr 1
    unfold targetPoly
    simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_conj_matrixEsymm k g gInv A hg1 hg2]
  · intro t
    rw [map_sub, eval_applyPowerSeriesDiff]
    -- LHS: shiftPoly (diagonal t) (commDet ℂ n) = ∑ S, (∏ i ∈ univ \ S, t i) • principalMinorPoly S
    have hshift_diag : shiftPoly (matCoords (Matrix.diagonal t)) (commDet ℂ n) =
        ∑ S : Finset (Fin n), (∏ i ∈ Finset.univ \ S, t i) • principalMinorPoly ℂ S := by
      unfold commDet
      rw [algHom_map_det]
      have hmat : (Matrix.of fun i j : Fin n => MvPolynomial.X (R := ℂ) (i, j)).map
          (shiftPoly (matCoords (Matrix.diagonal t))) =
          Matrix.diagonal (fun i => MvPolynomial.C (t i)) +
            Matrix.of fun i j : Fin n => MvPolynomial.X (R := ℂ) (i, j) := by
        apply Matrix.ext; intro i j
        simp only [Matrix.map_apply, Matrix.of_apply, shiftPoly,
          MvPolynomial.aeval_X, matCoords, Matrix.add_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hmat, det_diagonal_add_matrix]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← map_prod, MvPolynomial.smul_eq_C_mul]; rfl
    rw [hshift_diag, seriesPolyPair_sum]
    have hLHS : ∑ S : Finset (Fin n),
          seriesPolyPair (dufloJHalf ℂ n) ((∏ i ∈ Finset.univ \ S, t i) • principalMinorPoly ℂ S) =
        ∑ S : Finset (Fin n),
          (∏ i ∈ Finset.univ \ S, t i) * (esymmVec (rho ℂ n) S.card / (Nat.choose n S.card : ℂ)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [seriesPolyPair_smul, seriesPolyPair_dufloJHalf_principalMinor_complex h2A h2B hB2 n S]
    -- RHS: eval (diagonal t) (targetPoly ℂ n)
    have hRHS : MvPolynomial.eval (matCoords (Matrix.diagonal t)) (targetPoly ℂ n) =
        ∑ S : Finset (Fin n),
          (∏ i ∈ Finset.univ \ S, t i) * (esymmVec (rho ℂ n) S.card / (Nat.choose n S.card : ℂ)) := by
      unfold targetPoly
      rw [map_sum]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          MvPolynomial.eval (matCoords (Matrix.diagonal t))
            ((esymmVec (rho ℂ n) (n - k) / (Nat.choose n k : ℂ)) • matrixEsymm ℂ n k) =
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (esymmVec (rho ℂ n) (n - k) / (Nat.choose n k : ℂ)) * (∏ i ∈ R, t i) := by
        intro k _
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_diag_matrixEsymm,
          MvPolynomial.esymm, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => by simp [map_prod]
      rw [Finset.sum_congr rfl hterm]
      -- Combine ∑ k ∈ range (n+1), ∑ R ∈ powersetCard k into ∑ R : Finset (Fin n)
      have hgroup : (∑ k ∈ Finset.range (n + 1),
            ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (esymmVec (rho ℂ n) (n - k) / (Nat.choose n k : ℂ)) * (∏ i ∈ R, t i)) =
          ∑ R : Finset (Fin n),
            (esymmVec (rho ℂ n) (n - R.card) / (Nat.choose n R.card : ℂ)) * (∏ i ∈ R, t i) := by
        have hstep : ∀ k ∈ Finset.range (n + 1),
            ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (esymmVec (rho ℂ n) (n - k) / (Nat.choose n k : ℂ)) * (∏ i ∈ R, t i) =
            ∑ R ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun R => R.card = k),
              (esymmVec (rho ℂ n) (n - R.card) / (Nat.choose n R.card : ℂ)) * (∏ i ∈ R, t i) := by
          intro k _
          have hfilt : (Finset.univ : Finset (Fin n)).powersetCard k =
              (Finset.univ : Finset (Finset (Fin n))).filter (fun R => R.card = k) := by
            ext R; simp [Finset.mem_powersetCard]
          rw [hfilt]
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [(Finset.mem_filter.mp hR).2]
        rw [Finset.sum_congr rfl hstep]
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
        intro R _
        rw [Finset.mem_range]
        have : R.card ≤ n := by simpa using Finset.card_le_univ R
        omega
      rw [hgroup]
      -- Reindex R ↦ univ \ R
      refine Finset.sum_bij (fun R _ => Finset.univ \ R) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro R₁ _ R₂ _ hEq
        ext x
        have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        exact not_iff_not.mp hx
      · intro S _
        refine ⟨Finset.univ \ S, Finset.mem_univ _, ?_⟩
        ext x; simp
      · intro R _
        have hRle : R.card ≤ n := by simpa using Finset.card_le_univ R
        have hcard : (Finset.univ \ R).card = n - R.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hcompl : Finset.univ \ (Finset.univ \ R) = R := by ext x; simp
        rw [hcompl, hcard, Nat.choose_symm hRle, mul_comm]
    rw [hLHS, hRHS, sub_self]

end PartBComplex

-- ============================================================================
-- Section 3.7: Base change `ℂ → ℚ → K` for any `[Field K] [CharZero K]`
-- ============================================================================

section BaseChange

lemma map_commDet {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂) (n : ℕ) :
    MvPolynomial.map φ (commDet K₁ n) = commDet K₂ n := by
  unfold commDet
  rw [RingHom.map_det (MvPolynomial.map φ)]
  congr 1; apply Matrix.ext; intro i j; simp

lemma map_targetPoly {K₁ K₂ : Type*} [Field K₁] [Field K₂] [CharZero K₁] [CharZero K₂]
    (φ : K₁ →+* K₂) (n : ℕ) :
    MvPolynomial.map φ (targetPoly K₁ n) = targetPoly K₂ n := by
  unfold targetPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  congr 1
  · congr 1
    rw [map_div₀, map_natCast]
    congr 1
    unfold esymmVec rho
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [map_sub, map_div₀, map_ofNat]
  · unfold matrixEsymm
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold principalMinorPoly
    rw [RingHom.map_det (MvPolynomial.map φ)]
    congr 1; apply Matrix.ext; intro i j; simp

lemma map_dufloJ {K₁ K₂ : Type*} [Field K₁] [Field K₂] [CharZero K₁] [CharZero K₂]
    (φ : K₁ →+* K₂) (n : ℕ) :
    MvPowerSeries.map φ (dufloJ K₁ n) = dufloJ K₂ n := by
  have had_map : (adMat K₁ n).map (MvPolynomial.map φ) = adMat K₂ n := by
    apply Matrix.ext; intro p q
    simp only [Matrix.map_apply, adMat, Matrix.of_apply, map_sub,
      apply_ite (MvPolynomial.map φ), map_zero, MvPolynomial.map_X]
  have had_pow : ∀ m : ℕ, ((adMat K₁ n) ^ m).map (MvPolynomial.map φ) = (adMat K₂ n) ^ m := by
    intro m
    induction m with
    | zero => exact map_matrix_one _
    | succ m ih => rw [pow_succ, pow_succ, map_matrix_mul, ih, had_map]
  unfold dufloJ
  rw [RingHom.map_det (MvPowerSeries.map φ), RingHom.mapMatrix_apply]
  congr 1; apply Matrix.ext; intro p q; ext d
  rw [Matrix.map_apply, MvPowerSeries.coeff_map]
  change φ (if multiDegree d % 2 = 0 then _ else 0) = if multiDegree d % 2 = 0 then _ else 0
  split_ifs with heven
  · rw [map_mul, map_div₀, map_one, map_mul, map_natCast, map_pow, map_ofNat]
    congr 1
    rw [← MvPolynomial.coeff_map]
    have h := congrFun (congrFun (had_pow (multiDegree d)) p) q
    simp only [Matrix.map_apply] at h
    rw [h]
  · exact map_zero φ

lemma map_dufloJHalf {K₁ K₂ : Type*} [Field K₁] [Field K₂] [CharZero K₁] [CharZero K₂]
    (φ : K₁ →+* K₂) (n : ℕ) :
    MvPowerSeries.map φ (dufloJHalf K₁ n) = dufloJHalf K₂ n := by
  unfold dufloJHalf
  rw [PowerSeries.map_subst (hasSubst_dufloJ_sub_one (K := K₁) n)]
  have h1 : MvPowerSeries.map φ (dufloJ K₁ n - 1) = dufloJ K₂ n - 1 := by
    rw [map_sub, map_one, map_dufloJ]
  have h2 : PowerSeries.map φ (PowerSeries.binomialSeries K₁ (1 / 2 : ℚ)) =
      PowerSeries.binomialSeries K₂ (1 / 2 : ℚ) := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff]
    simp only [Algebra.smul_def, mul_one]
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ K₁)) (algebraMap ℚ K₂)) _
  rw [h1, h2]

lemma map_applyPowerSeriesDiff {ι : Type*} [DecidableEq ι]
    {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ →+* K₂) (F : MvPowerSeries ι K₁) (P : MvPolynomial ι K₁) :
    MvPolynomial.map φ (applyPowerSeriesDiff F P) =
      applyPowerSeriesDiff (MvPowerSeries.map φ F) (MvPolynomial.map φ P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial β c =>
    have hsmul : MvPolynomial.monomial β c = c • MvPolynomial.monomial β (1 : K₁) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmap_mon : MvPolynomial.map φ (MvPolynomial.monomial β c) =
        (φ c) • MvPolynomial.monomial β (1 : K₂) := by
      rw [MvPolynomial.map_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmap_mon, map_smul, hsmul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
    congr 1
    change MvPolynomial.map φ (∑ d ∈ (MvPolynomial.monomial β (1 : K₁)).support,
        MvPolynomial.coeff d (MvPolynomial.monomial β (1 : K₁)) •
          ∑ α ∈ Finset.Iic d,
            (MvPowerSeries.coeff α F * ((multiFactorial d : K₁) / (multiFactorial (d - α) : K₁))) •
              MvPolynomial.monomial (d - α) (1 : K₁)) =
      ∑ d ∈ (MvPolynomial.monomial β (1 : K₂)).support,
        MvPolynomial.coeff d (MvPolynomial.monomial β (1 : K₂)) •
          ∑ α ∈ Finset.Iic d,
            (MvPowerSeries.coeff α (MvPowerSeries.map φ F) * ((multiFactorial d : K₂) / (multiFactorial (d - α) : K₂))) •
              MvPolynomial.monomial (d - α) (1 : K₂)
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, one_smul,
      MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, one_smul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_monomial, map_one, map_mul, map_div₀, map_natCast, map_natCast,
      MvPowerSeries.coeff_map]

/-- Part B for ANY field `K` of characteristic `0`! -/
theorem applyPowerSeriesDiff_dufloJHalf_commDet
    (h2A : ∀ (k m : ℕ) (a : Fin m → ℕ), (∑ r : Fin m, a r) = k →
      polyPair (∏ r : Fin m, matrixEsymm ℂ k (a r)) (commDet ℂ k) = (k.factorial : ℂ))
    (h2B : ∀ (k m : ℕ) (a : Fin m → ℕ), (∑ r : Fin m, a r) = k →
      MvPolynomial.coeff (staircase k)
        (vandermondePoly ℂ k * ∏ r : Fin m, MvPolynomial.esymm (Fin k) ℂ (a r)) = 1)
    (hB2 : ∀ (n k : ℕ), k ≤ n →
      (k.factorial : ℂ) * MvPowerSeries.coeff (staircase k)
          ((vandermondePoly ℂ k : MvPowerSeries (Fin k) ℂ) * jHalfDiag ℂ n k) =
        esymmVec (rho ℂ n) k / (Nat.choose n k : ℂ))
    (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    applyPowerSeriesDiff (dufloJHalf K n) (commDet K n) = targetPoly K n := by
  have hQ : applyPowerSeriesDiff (dufloJHalf ℚ n) (commDet ℚ n) = targetPoly ℚ n := by
    apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (RingHom.injective _)
    rw [map_applyPowerSeriesDiff, map_dufloJHalf, map_commDet, map_targetPoly]
    exact applyPowerSeriesDiff_dufloJHalf_commDet_complex h2A h2B hB2 n
  have hK := congrArg (MvPolynomial.map (algebraMap ℚ K)) hQ
  rw [map_applyPowerSeriesDiff, map_dufloJHalf, map_commDet, map_targetPoly] at hK
  exact hK

end BaseChange

end Stage3

end OMA.P_mo_92348

theorem OMA.solution : type_of% @OMA.S_mo_92348.main := by
  intro K _ _ n
  show OMA.S_mo_92348.pbwSymmetrize K n
      (OMA.S_mo_92348.applyPowerSeriesDiff (OMA.S_mo_92348.dufloJHalf K n)
        (OMA.S_mo_92348.commDet K n)) =
    OMA.S_mo_92348.capelliDet K n
  rw [OMA.P_mo_92348.Stage3.applyPowerSeriesDiff_dufloJHalf_commDet
    (fun k m a ha => OMA.P_mo_92348.Stage2A.polyPair_prod_matrixEsymm_commDet a ha)
    (fun k m a ha => OMA.P_mo_92348.Stage2B.coeff_staircase_vandermonde_prod_esymm a ha)
    (fun n k hkn => OMA.P_mo_92348.Stage2C.coeff_staircase_vandermonde_jHalfDiag n k hkn) K n]
  exact (OMA.P_mo_92348.PartA.capelliDet_eq_pbwSymmetrize_targetPoly (K := K) n).symm
