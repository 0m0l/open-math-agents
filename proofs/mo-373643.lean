import OMAStatements.S_mo_373643

/-!
# Disproof of MathOverflow 373643

Refutes the claim on the OP's own nilcone example: `G = ℤˣ ≅ ℤ/2` acting on `V = 𝔸^2` by `±I_2`,
with quotient `V/G = Spec(ℂ[x^2, x y, y^2])` embedded into `Y = 𝔸^3` via `φ : ℂ[u, v, w] → ℂ[x, y]`,
`u ↦ x^2, v ↦ x y, w ↦ y^2`. The nonzero defining polynomial `h = u w - v^2 ∈ ker φ` satisfies
that every element of `Pushforward φ` (hence of `PushforwardInv ρ φ`) is annihilated on the right
by some power of `embedPoly 3 h`, whereas in `rightOY 3 ≅ Ω_{𝔸^3}` right multiplication by `h^K`
on the canonical generator `⟦1⟧` evaluates to `h^K ≠ 0` in the integral domain `ℂ[u, v, w]`.
-/

namespace Disproof373643

open MvPolynomial MulOpposite OMA.S_mo_373643

private lemma mkWeyl_rel {n : ℕ} {a b : FreeAlgebra ℂ (Fin n ⊕ Fin n)} (h : WeylRel n a b) :
    mkWeyl n a = mkWeyl n b :=
  RingQuot.mkAlgHom_rel ℂ h

private lemma mkWeyl_surjective (n : ℕ) : Function.Surjective (mkWeyl n) :=
  RingQuot.mkAlgHom_surjective ℂ (WeylRel n)

private lemma xGen_comm (n : ℕ) (i j : Fin n) :
    xGen n i * xGen n j = xGen n j * xGen n i := by
  simpa [xGen, map_mul] using mkWeyl_rel (WeylRel.xx i j)

private lemma dGen_comm (n : ℕ) (i j : Fin n) :
    dGen n i * dGen n j = dGen n j * dGen n i := by
  simpa [dGen, map_mul] using mkWeyl_rel (WeylRel.dd i j)

private lemma dGen_xGen (n : ℕ) (i j : Fin n) :
    dGen n i * xGen n j = xGen n j * dGen n i + if i = j then 1 else 0 := by
  have h := mkWeyl_rel (WeylRel.dx i j)
  by_cases hij : i = j
  · subst hij
    simpa [dGen, xGen, map_mul, map_add, map_one] using h
  · simpa [dGen, xGen, hij, map_mul, map_add, map_zero] using h

private noncomputable def foldPow (n : ℕ) (L : List (Fin n)) (a : Fin n →₀ ℕ) : WeylAlg n :=
  L.foldl (fun acc i => acc * (xGen n i) ^ (a i)) 1

private lemma foldl_mul_init {α β : Type*} [Monoid α] (f : β → α) (L : List β) (init : α) :
    L.foldl (fun acc x => acc * f x) init = init * L.foldl (fun acc x => acc * f x) 1 := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * f x), ih (f x), mul_assoc]

private lemma foldPow_cons (n : ℕ) (i : Fin n) (L : List (Fin n)) (a : Fin n →₀ ℕ) :
    foldPow n (i :: L) a = (xGen n i) ^ (a i) * foldPow n L a := by
  unfold foldPow
  simp only [List.foldl_cons, one_mul]
  exact foldl_mul_init (fun j => (xGen n j) ^ (a j)) L ((xGen n i) ^ (a i))

private lemma xGen_pow_comm (n : ℕ) (i j : Fin n) (k : ℕ) :
    (xGen n i) ^ k * xGen n j = xGen n j * (xGen n i) ^ k :=
  (Commute.pow_left (xGen_comm n i j) k).eq

private lemma foldPow_comm_xGen (n : ℕ) (L : List (Fin n)) (a : Fin n →₀ ℕ) (j : Fin n) :
    foldPow n L a * xGen n j = xGen n j * foldPow n L a := by
  induction L with
  | nil => simp [foldPow]
  | cons i xs ih =>
    rw [foldPow_cons, mul_assoc, ih, ← mul_assoc, xGen_pow_comm, mul_assoc]

private lemma foldPow_zero (n : ℕ) (L : List (Fin n)) : foldPow n L 0 = 1 := by
  induction L with
  | nil => simp [foldPow]
  | cons i xs ih => rw [foldPow_cons, Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, ih]

private lemma foldPow_add (n : ℕ) (L : List (Fin n)) (a b : Fin n →₀ ℕ) :
    foldPow n L (a + b) = foldPow n L a * foldPow n L b := by
  induction L with
  | nil => simp [foldPow]
  | cons i xs ih =>
    rw [foldPow_cons, foldPow_cons, foldPow_cons, Finsupp.add_apply, pow_add, ih]
    have h1 : (xGen n i) ^ (b i) * foldPow n xs a = foldPow n xs a * (xGen n i) ^ (b i) :=
      ((Commute.pow_right (foldPow_comm_xGen n xs a i) (b i)).symm).eq
    calc
      (xGen n i) ^ (a i) * (xGen n i) ^ (b i) * (foldPow n xs a * foldPow n xs b)
          = (xGen n i) ^ (a i) * ((xGen n i) ^ (b i) * foldPow n xs a) * foldPow n xs b := by
            simp only [mul_assoc]
      _ = (xGen n i) ^ (a i) * (foldPow n xs a * (xGen n i) ^ (b i)) * foldPow n xs b := by
            rw [h1]
      _ = (xGen n i) ^ (a i) * foldPow n xs a * ((xGen n i) ^ (b i) * foldPow n xs b) := by
            simp only [mul_assoc]

private lemma foldPow_single (n : ℕ) (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) (k : ℕ) :
    foldPow n L (Finsupp.single j k) = if j ∈ L then (xGen n j) ^ k else 1 := by
  induction L with
  | nil => simp [foldPow]
  | cons i xs ih =>
    rw [List.nodup_cons] at hL
    rw [foldPow_cons, ih hL.2]
    by_cases hji : j = i
    · subst hji
      simp [hL.1]
    · simp [hji, Finsupp.single_eq_of_ne (Ne.symm hji)]

private lemma monomWeyl_zero (n : ℕ) : monomWeyl n 0 = 1 :=
  foldPow_zero n (List.finRange n)

private lemma monomWeyl_add (n : ℕ) (a b : Fin n →₀ ℕ) :
    monomWeyl n (a + b) = monomWeyl n a * monomWeyl n b :=
  foldPow_add n (List.finRange n) a b

private lemma monomWeyl_comm_xGen (n : ℕ) (a : Fin n →₀ ℕ) (j : Fin n) :
    monomWeyl n a * xGen n j = xGen n j * monomWeyl n a :=
  foldPow_comm_xGen n (List.finRange n) a j

private lemma monomWeyl_single (n : ℕ) (j : Fin n) (k : ℕ) :
    monomWeyl n (Finsupp.single j k) = (xGen n j) ^ k := by
  have h := foldPow_single n (List.finRange n) (List.nodup_finRange n) j k
  simpa [monomWeyl, foldPow, List.mem_finRange] using h

private lemma embedPoly_eq_sum (n : ℕ) (f : Poly n) {s : Finset (Fin n →₀ ℕ)}
    (hs : f.support ⊆ s) :
    embedPoly n f = ∑ m ∈ s, coeff m f • monomWeyl n m := by
  unfold embedPoly
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]

private lemma embedPoly_zero (n : ℕ) : embedPoly n 0 = 0 := by
  simp [embedPoly]

private lemma embedPoly_monomial (n : ℕ) (m : Fin n →₀ ℕ) (c : ℂ) :
    embedPoly n (monomial m c) = c • monomWeyl n m := by
  by_cases hc : c = 0
  · subst hc; simp [embedPoly]
  · rw [embedPoly_eq_sum n (monomial m c) (s := {m})]
    · simp
    · intro x hx
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
      by_cases hmx : m = x
      · simp [hmx]
      · simp [hmx] at hx

private lemma embedPoly_C (n : ℕ) (c : ℂ) : embedPoly n (C c) = c • (1 : WeylAlg n) := by
  rw [← monomial_zero', embedPoly_monomial, monomWeyl_zero]

private lemma embedPoly_one (n : ℕ) : embedPoly n 1 = 1 := by
  rw [← C_1, embedPoly_C, one_smul]

private lemma embedPoly_X (n : ℕ) (j : Fin n) : embedPoly n (X j) = xGen n j := by
  rw [X, embedPoly_monomial, monomWeyl_single, pow_one, one_smul]

private lemma embedPoly_add (n : ℕ) (f g : Poly n) :
    embedPoly n (f + g) = embedPoly n f + embedPoly n g := by
  classical
  let s := f.support ∪ g.support
  have hfg : (f + g).support ⊆ s := MvPolynomial.support_add
  rw [embedPoly_eq_sum n (f + g) hfg,
      embedPoly_eq_sum n f Finset.subset_union_left,
      embedPoly_eq_sum n g Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_smul]

private lemma embedPoly_smul (n : ℕ) (c : ℂ) (f : Poly n) :
    embedPoly n (c • f) = c • embedPoly n f := by
  have hcf : (c • f).support ⊆ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro hf
    apply hm
    rw [MvPolynomial.coeff_smul, hf, smul_zero]
  rw [embedPoly_eq_sum n (c • f) hcf, embedPoly, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_assoc]

private lemma embedPoly_mul_monomial (n : ℕ) (f : Poly n) (m : Fin n →₀ ℕ) (c : ℂ) :
    embedPoly n (f * monomial m c) = embedPoly n f * (c • monomWeyl n m) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a d =>
    rw [MvPolynomial.monomial_mul, embedPoly_monomial, embedPoly_monomial, monomWeyl_add,
        smul_mul_smul_comm]
  | add p q hp hq =>
    rw [add_mul, embedPoly_add, hp, hq, ← add_mul, embedPoly_add]

private lemma embedPoly_mul (n : ℕ) (f g : Poly n) :
    embedPoly n (f * g) = embedPoly n f * embedPoly n g := by
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [embedPoly_mul_monomial, embedPoly_monomial]
  | add p q hp hq =>
    rw [mul_add, embedPoly_add, hp, hq, ← mul_add, embedPoly_add]

private lemma embedPoly_pow (n : ℕ) (f : Poly n) (k : ℕ) :
    embedPoly n (f ^ k) = (embedPoly n f) ^ k := by
  induction k with
  | zero => simp [embedPoly_one]
  | succ k ih => rw [pow_succ, pow_succ, embedPoly_mul, ih]

private lemma embedPoly_comm_xGen (n : ℕ) (f : Poly n) (j : Fin n) :
    embedPoly n f * xGen n j = xGen n j * embedPoly n f := by
  rw [← embedPoly_X, ← embedPoly_mul, ← embedPoly_mul, mul_comm]

private lemma embedPoly_comm (n : ℕ) (f g : Poly n) :
    embedPoly n f * embedPoly n g = embedPoly n g * embedPoly n f := by
  rw [← embedPoly_mul, ← embedPoly_mul, mul_comm]

private lemma dGen_mul_embedPoly (m : ℕ) (j : Fin m) (h : Poly m) :
    dGen m j * embedPoly m h = embedPoly m h * dGen m j + embedPoly m (pderiv j h) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    rw [embedPoly_C, pderiv_C, embedPoly_zero, add_zero, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
  | add p q hp hq =>
    rw [embedPoly_add, mul_add, hp, hq, map_add, embedPoly_add, add_mul]
    abel
  | mul_X p i hp =>
    rw [embedPoly_mul, embedPoly_X, ← mul_assoc, hp, add_mul, mul_assoc, dGen_xGen,
        mul_add, ← mul_assoc, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul,
        embedPoly_add, embedPoly_mul, embedPoly_mul, embedPoly_X]
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, Pi.single_eq_same, embedPoly_one, mul_one]
      rw [embedPoly_comm_xGen m (pderiv j p) j]
      abel
    · simp only [hji, ite_false, Pi.single_eq_of_ne (Ne.symm hji), embedPoly_zero, mul_zero,
        add_zero, zero_add]
      rw [embedPoly_comm_xGen m (pderiv j p) i]

private def GoodH {m : ℕ} (h : Poly m) (P : WeylAlg m) : Prop :=
  ∃ k : ℕ, ∀ r : ℕ, ∃ Q : WeylAlg m,
    P * (embedPoly m h) ^ (r + k) = (embedPoly m h) ^ r * Q

private lemma goodH_dGen {m : ℕ} (h : Poly m) (j : Fin m) : GoodH h (dGen m j) := by
  refine ⟨1, ?_⟩
  intro r
  induction r with
  | zero =>
    exact ⟨dGen m j * embedPoly m h, by simp⟩
  | succ r ih =>
    rcases ih with ⟨Q₀, hQ₀⟩
    refine ⟨Q₀ + embedPoly m (pderiv j h), ?_⟩
    have hcomm : embedPoly m (pderiv j h) * (embedPoly m h) ^ (r + 1) =
        (embedPoly m h) ^ (r + 1) * embedPoly m (pderiv j h) := by
      rw [← embedPoly_pow, embedPoly_comm]
    have hpow : (embedPoly m h) ^ (r + 1 + 1) = embedPoly m h * (embedPoly m h) ^ (r + 1) := by
      rw [pow_succ']
    calc
      dGen m j * (embedPoly m h) ^ (r + 1 + 1)
          = (dGen m j * embedPoly m h) * (embedPoly m h) ^ (r + 1) := by
            rw [hpow, mul_assoc]
      _ = (embedPoly m h * dGen m j + embedPoly m (pderiv j h)) * (embedPoly m h) ^ (r + 1) := by
            rw [dGen_mul_embedPoly]
      _ = embedPoly m h * (dGen m j * (embedPoly m h) ^ (r + 1)) +
            embedPoly m (pderiv j h) * (embedPoly m h) ^ (r + 1) := by
            rw [add_mul, mul_assoc]
      _ = embedPoly m h * ((embedPoly m h) ^ r * Q₀) +
            (embedPoly m h) ^ (r + 1) * embedPoly m (pderiv j h) := by
            rw [hQ₀, hcomm]
      _ = (embedPoly m h) ^ (r + 1) * (Q₀ + embedPoly m (pderiv j h)) := by
            rw [← mul_assoc, ← pow_succ', mul_add]

private lemma goodH_all {m : ℕ} (h : Poly m) (P : WeylAlg m) : GoodH h P := by
  obtain ⟨x, rfl⟩ := mkWeyl_surjective m P
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨0, fun r => ⟨algebraMap ℂ (WeylAlg m) c, ?_⟩⟩
    rw [add_zero, AlgHom.commutes, Algebra.commutes]
  | grade1 s =>
    cases s with
    | inl i =>
      refine ⟨0, fun r => ⟨xGen m i, ?_⟩⟩
      rw [add_zero]
      change xGen m i * (embedPoly m h) ^ r = (embedPoly m h) ^ r * xGen m i
      rw [← embedPoly_pow, embedPoly_comm_xGen]
    | inr j =>
      exact goodH_dGen h j
  | add x y hx hy =>
    rcases hx with ⟨k₁, hk₁⟩
    rcases hy with ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, fun r => ?_⟩
    rcases hk₁ r with ⟨Q₁, hQ₁⟩
    rcases hk₂ r with ⟨Q₂, hQ₂⟩
    let k := max k₁ k₂
    refine ⟨Q₁ * (embedPoly m h) ^ (k - k₁) + Q₂ * (embedPoly m h) ^ (k - k₂), ?_⟩
    have he1 : r + k = (r + k₁) + (k - k₁) := by omega
    have he2 : r + k = (r + k₂) + (k - k₂) := by omega
    rw [map_add, add_mul, mul_add]
    congr 1
    · rw [he1, pow_add, ← mul_assoc, hQ₁, mul_assoc]
    · rw [he2, pow_add, ← mul_assoc, hQ₂, mul_assoc]
  | mul x y hx hy =>
    rcases hx with ⟨k₁, hk₁⟩
    rcases hy with ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, fun r => ?_⟩
    rcases hk₂ (r + k₁) with ⟨Q₂, hQ₂⟩
    rcases hk₁ r with ⟨Q₁, hQ₁⟩
    refine ⟨Q₁ * Q₂, ?_⟩
    rw [map_mul, mul_assoc, ← add_assoc, hQ₂, ← mul_assoc, hQ₁, mul_assoc]

private lemma pushforward_torsion {n m : ℕ} (φ : Poly m →ₐ[ℂ] Poly n) (h : Poly m)
    (hh : φ h = 0) (z : Pushforward φ) :
    ∃ K : ℕ, (op (embedPoly m h)) ^ K • z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (pushRel φ) z
  change ∃ K : ℕ, (op (embedPoly m h)) ^ K • toPushforward φ x = 0
  induction x using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add fg P x _ _ ih =>
    rcases fg with ⟨f, g⟩
    rcases goodH_all h P with ⟨k, hk⟩
    rcases hk 1 with ⟨Q, hQ⟩
    have hsingle : (op (embedPoly m h)) ^ (1 + k) • toPushforward φ (Finsupp.single (f, g) P) =
        0 := by
      rw [← map_smul, ← op_pow]
      have hsmul : op ((embedPoly m h) ^ (1 + k)) • Finsupp.single (f, g) P =
          Finsupp.single (f, g) (P * (embedPoly m h) ^ (1 + k)) := by
        rw [Finsupp.smul_single, MulOpposite.smul_eq_mul_unop, unop_op]
      rw [hsmul, hQ, pow_one]
      have hzero : Finsupp.single (f, (0 : Poly n)) Q ∈ pushRel φ := by
        have hs0 : Finsupp.single (f, (0 : ℂ) • (0 : Poly n)) Q -
            Finsupp.single (f, (0 : Poly n)) ((0 : ℂ) • Q) ∈ pushRel φ :=
          Submodule.subset_span (PushRelGen.smulR (0 : ℂ) f 0 Q)
        simpa using hs0
      have hoy : Finsupp.single (f, φ h * g) Q - Finsupp.single (f, g) (embedPoly m h * Q) ∈
          pushRel φ :=
        Submodule.subset_span (PushRelGen.oy f g h Q)
      rw [hh, zero_mul] at hoy
      have hmem : Finsupp.single (f, g) (embedPoly m h * Q) ∈ pushRel φ := by
        simpa using Submodule.sub_mem (pushRel φ) hzero hoy
      exact (Submodule.Quotient.mk_eq_zero (pushRel φ)).mpr hmem
    rcases ih with ⟨K₂, hK₂⟩
    let K₁ := 1 + k
    refine ⟨max K₁ K₂, ?_⟩
    rw [map_add, smul_add]
    have e1 : max K₁ K₂ = (max K₁ K₂ - K₁) + K₁ := by omega
    have e2 : max K₁ K₂ = (max K₁ K₂ - K₂) + K₂ := by omega
    have z1 : (op (embedPoly m h)) ^ (max K₁ K₂) • toPushforward φ (Finsupp.single (f, g) P) =
        0 := by
      rw [e1, pow_add, mul_smul, hsingle, smul_zero]
    have z2 : (op (embedPoly m h)) ^ (max K₁ K₂) • toPushforward φ x = 0 := by
      rw [e2, pow_add, mul_smul, hK₂, smul_zero]
    rw [z1, z2, add_zero]

private noncomputable def mulXOp (m : ℕ) (i : Fin m) : Module.End ℂ (Poly m) :=
  LinearMap.mulLeft ℂ (X i)

private noncomputable def negDerivOp (m : ℕ) (i : Fin m) : Module.End ℂ (Poly m) :=
  -(pderiv i).toLinearMap

private noncomputable def weylGenMap (m : ℕ) :
    Fin m ⊕ Fin m → (Module.End ℂ (Poly m))ᵐᵒᵖ
  | Sum.inl i => op (mulXOp m i)
  | Sum.inr i => op (negDerivOp m i)

private lemma pderiv_comm_local (m : ℕ) (i j : Fin m) (p : Poly m) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k hf =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hf]
    have hc1 : pderiv i (Pi.single (M := fun _ => Poly m) j 1 k) = 0 := by
      by_cases h : k = j
      · subst h; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne h]
    have hc2 : pderiv j (Pi.single (M := fun _ => Poly m) i 1 k) = 0 := by
      by_cases h : k = i
      · subst h; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne h]
    rw [hc1, hc2]
    ring

private noncomputable def weylToEndOp (m : ℕ) :
    WeylAlg m →ₐ[ℂ] (Module.End ℂ (Poly m))ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (weylGenMap m), by
      intro a b hrel
      cases hrel with
      | xx i j =>
        rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        dsimp only [weylGenMap]
        rw [← op_mul, ← op_mul]
        apply congrArg op
        ext p
        simp [mulXOp, Module.End.mul_apply, mul_left_comm]
      | dd i j =>
        rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        dsimp only [weylGenMap]
        rw [← op_mul, ← op_mul]
        apply congrArg op
        ext p
        simp [negDerivOp, Module.End.mul_apply, pderiv_comm_local]
      | dx i j =>
        rw [map_mul, map_add, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        dsimp only [weylGenMap]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, map_one, ← op_mul, ← op_mul, ← op_one, ← op_add]
          apply congrArg op
          ext p
          simp [mulXOp, negDerivOp, Module.End.mul_apply, Derivation.leibniz, pderiv_X]
        · rw [if_neg hij, map_zero, add_zero, ← op_mul, ← op_mul]
          apply congrArg op
          ext p
          have hne : j ≠ i := Ne.symm hij
          simp [mulXOp, negDerivOp, Module.End.mul_apply, Derivation.leibniz, pderiv_X,
            Pi.single_eq_of_ne hne]⟩

private noncomputable def evalWeyl (m : ℕ) : WeylAlg m →ₗ[ℂ] Poly m where
  toFun P := (weylToEndOp m P).unop 1
  map_add' P Q := by simp [map_add]
  map_smul' c P := by simp [map_smul]

private lemma evalWeyl_mul (m : ℕ) (P Q : WeylAlg m) :
    evalWeyl m (P * Q) = (weylToEndOp m Q).unop (evalWeyl m P) := by
  simp [evalWeyl, map_mul, Module.End.mul_apply]

private lemma weylToEndOp_xGen (m : ℕ) (i : Fin m) :
    (weylToEndOp m (xGen m i)).unop = mulXOp m i := by
  change (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (weylGenMap m), _⟩
    (RingQuot.mkAlgHom ℂ (WeylRel m) (FreeAlgebra.ι ℂ (Sum.inl i)))).unop = mulXOp m i
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

private lemma weylToEndOp_dGen (m : ℕ) (i : Fin m) :
    (weylToEndOp m (dGen m i)).unop = negDerivOp m i := by
  change (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (weylGenMap m), _⟩
    (RingQuot.mkAlgHom ℂ (WeylRel m) (FreeAlgebra.ι ℂ (Sum.inr i)))).unop = negDerivOp m i
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

private lemma weylToEndOp_embedPoly (m : ℕ) (h p : Poly m) :
    (weylToEndOp m (embedPoly m h)).unop p = h * p := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    rw [embedPoly_C, map_smul, map_one, unop_smul, unop_one, LinearMap.smul_apply,
        Module.End.one_apply, MvPolynomial.C_mul']
  | add f g hf hg =>
    rw [embedPoly_add, map_add, unop_add, LinearMap.add_apply, hf, hg, add_mul]
  | mul_X f i hf =>
    rw [embedPoly_mul, embedPoly_X, map_mul, unop_mul, Module.End.mul_apply,
        weylToEndOp_xGen, hf, mulXOp, LinearMap.mulLeft_apply]
    ring

private lemma evalWeyl_vanish_dSpan (m : ℕ) (P : WeylAlg m)
    (hP : P ∈ Submodule.span (WeylAlg m)ᵐᵒᵖ (Set.range (dGen m))) :
    evalWeyl m P = 0 := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    simp [evalWeyl, weylToEndOp_dGen, negDerivOp]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx =>
    rw [MulOpposite.smul_eq_mul_unop, evalWeyl_mul, hx, map_zero]

private noncomputable def evalOY (m : ℕ) : rightOY m → Poly m :=
  Quotient.lift (evalWeyl m) fun P Q hPQ => by
    have hsub : P - Q ∈ Submodule.span (WeylAlg m)ᵐᵒᵖ (Set.range (dGen m)) :=
      (Submodule.quotientRel_def _).mp hPQ
    have h0 := evalWeyl_vanish_dSpan m (P - Q) hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0

private lemma evalOY_mk (m : ℕ) (P : WeylAlg m) :
    evalOY m (Submodule.Quotient.mk P) = evalWeyl m P := rfl

private lemma evalOY_smul (m : ℕ) (Q : WeylAlg m) (w : rightOY m) :
    evalOY m (op Q • w) = (weylToEndOp m Q).unop (evalOY m w) := by
  refine Quotient.inductionOn w fun P => ?_
  change evalWeyl m (op Q • P) = (weylToEndOp m Q).unop (evalWeyl m P)
  rw [MulOpposite.smul_eq_mul_unop, unop_op, evalWeyl_mul]

private lemma evalOY_pow_embedPoly (m : ℕ) (h : Poly m) (K : ℕ) :
    evalOY m ((op (embedPoly m h)) ^ K • (Submodule.Quotient.mk (1 : WeylAlg m) : rightOY m)) =
      h ^ K := by
  rw [← op_pow, ← embedPoly_pow, evalOY_smul, evalOY_mk, weylToEndOp_embedPoly]
  have h1 : evalWeyl m 1 = 1 := by simp [evalWeyl]
  rw [h1, mul_one]

/-- Nilcone representation `ℤˣ → GL_2(ℂ)` acting by `±I_2`. -/
private noncomputable def rhoNil : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Units.map (Int.castRingHom (Matrix (Fin 2) (Fin 2) ℂ)).toMonoidHom

private lemma rhoNil_injective : Function.Injective rhoNil := by
  intro u v huv
  have hval : (rhoNil u).1 0 0 = (rhoNil v).1 0 0 := by rw [huv]
  change ((u.1 : ℤ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    ((v.1 : ℤ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at hval
  simp only [Matrix.intCast_apply, ite_true] at hval
  have h1 : u.1 = v.1 := Int.cast_injective hval
  exact Units.ext h1

private lemma actPoly_rhoNil_one (f : Poly 2) : actPoly rhoNil 1 f = f := by
  have hX : ∀ i : Fin 2, actPoly rhoNil 1 (X i) = X i := by
    intro i
    simp [actPoly, rhoNil, Matrix.one_apply]
  induction f using MvPolynomial.induction_on with
  | C c => simp [actPoly]
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, hp, hX]

private lemma actPoly_rhoNil_neg_one_X (i : Fin 2) : actPoly rhoNil (-1) (X i) = -X i := by
  have hmat : (rhoNil (-1)).1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change ((-1 : ℤ) : Matrix (Fin 2) (Fin 2) ℂ) = -1
    simp
  have hinv : (-1 : ℤˣ)⁻¹ = -1 := by decide
  rw [actPoly, aeval_X, hinv, hmat]
  fin_cases i <;> simp [Matrix.one_apply]

private lemma actPoly_rhoNil_neg_one_monomial (s : Fin 2 →₀ ℕ) (c : ℂ) :
    actPoly rhoNil (-1) (monomial s c) = (-1 : ℂ) ^ (s 0 + s 1) • monomial s c := by
  have hmon : monomial s c = C c * X 0 ^ (s 0) * X 1 ^ (s 1) := by
    ext t
    rw [MvPolynomial.coeff_monomial, mul_assoc, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, mul_one]
    have hs : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) = s := by
      ext i
      fin_cases i <;> simp
    rw [hs]
    split_ifs <;> simp
  rw [hmon, map_mul, map_mul, map_pow, map_pow, actPoly_rhoNil_neg_one_X,
      actPoly_rhoNil_neg_one_X, neg_pow, neg_pow]
  have hC : actPoly rhoNil (-1) (C c) = C c := by simp [actPoly]
  rw [hC, pow_add, smul_eq_C_mul, C_mul, C_pow, C_pow, C_neg, C_1]
  ring

private lemma coeff_actPoly_rhoNil_neg_one (f : Poly 2) (s : Fin 2 →₀ ℕ) :
    coeff s (actPoly rhoNil (-1) f) = (-1 : ℂ) ^ (s 0 + s 1) * coeff s f := by
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [actPoly_rhoNil_neg_one_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul]
    split_ifs with hts
    · subst hts; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-- Nilcone embedding `ℂ[u, v, w] → ℂ[x, y]` sending `u ↦ x², v ↦ x y, w ↦ y²`. -/
private noncomputable def phiNil : Poly 3 →ₐ[ℂ] Poly 2 :=
  MvPolynomial.aeval ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

private lemma range_phiNil : Set.range phiNil = fixedSubalgebra rhoNil := by
  ext f
  constructor
  · rintro ⟨p, rfl⟩ g
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact actPoly_rhoNil_one _
    · have hcomp : (actPoly rhoNil (-1)).comp phiNil = phiNil := by
        apply MvPolynomial.algHom_ext
        intro j
        fin_cases j
        · simp [phiNil, actPoly_rhoNil_neg_one_X]
        · simp [phiNil, actPoly_rhoNil_neg_one_X]
        · simp [phiNil, actPoly_rhoNil_neg_one_X]
      exact AlgHom.congr_fun hcomp p
  · intro hf
    have heven : ∀ s ∈ f.support, Even (s 0 + s 1) := by
      intro s hs
      have hfix : coeff s (actPoly rhoNil (-1) f) = coeff s f := by rw [hf (-1)]
      rw [coeff_actPoly_rhoNil_neg_one] at hfix
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [Odd.neg_one_pow hodd] at hfix
      have h0 : coeff s f = 0 := by
        have h2 : (2 : ℂ) * coeff s f = 0 := by linear_combination -hfix
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact MvPolynomial.mem_support_iff.mp hs h0
    have hmon_mem : ∀ s ∈ f.support, ∃ q : Poly 3, phiNil q = monomial s (coeff s f) := by
      intro s hs
      have hmon : monomial s (coeff s f) = C (coeff s f) * X 0 ^ (s 0) * X 1 ^ (s 1) := by
        ext t
        rw [MvPolynomial.coeff_monomial, mul_assoc, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, mul_one]
        have hst : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) = s := by
          ext i
          fin_cases i <;> simp
        rw [hst]
        split_ifs <;> simp
      rcases Nat.even_or_odd (s 0) with ⟨a, ha⟩ | ⟨a, ha⟩
      · have h1 : Even (s 1) := by
          rcases heven s hs with ⟨k, hk⟩
          exact ⟨k - a, by omega⟩
        rcases h1 with ⟨b, hb⟩
        refine ⟨C (coeff s f) * X 0 ^ a * X 2 ^ b, ?_⟩
        rw [hmon, ha, hb]
        simp only [phiNil, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val, ← pow_mul, two_mul, Algebra.algebraMap_eq_smul_one,
          smul_eq_C_mul, mul_one]
      · have h1 : Odd (s 1) := by
          rcases heven s hs with ⟨k, hk⟩
          exact ⟨k - a - 1, by omega⟩
        rcases h1 with ⟨b, hb⟩
        refine ⟨C (coeff s f) * X 0 ^ a * X 1 * X 2 ^ b, ?_⟩
        rw [hmon, ha, hb]
        simp only [phiNil, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, ← pow_mul, Algebra.algebraMap_eq_smul_one,
          smul_eq_C_mul, mul_one]
        ring
    choose q hq using hmon_mem
    refine ⟨∑ s ∈ f.support.attach, q s.1 s.2, ?_⟩
    rw [map_sum]
    calc
      ∑ s ∈ f.support.attach, phiNil (q s.1 s.2)
          = ∑ s ∈ f.support.attach, monomial s.1 (coeff s.1 f) := by
            refine Finset.sum_congr rfl fun s _ => hq s.1 s.2
      _ = ∑ s ∈ f.support, monomial s (coeff s f) :=
            Finset.sum_attach f.support (fun s => monomial s (coeff s f))
      _ = f := (MvPolynomial.as_sum f).symm
private theorem disproof_aux :
    ¬ (∀ (n m : ℕ) (G : Type) [Group G] [Fintype G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)
      (φ : Poly m →ₐ[ℂ] Poly n),
      0 < n → 0 < m → Function.Injective ρ → Set.range φ = fixedSubalgebra ρ →
      Nonempty (PushforwardInv ρ φ ≃ₗ[(WeylAlg m)ᵐᵒᵖ] rightOY m)) := by
  intro hmain
  obtain ⟨e⟩ := hmain 2 3 ℤˣ rhoNil phiNil (by omega) (by omega) rhoNil_injective range_phiNil
  let h : Poly 3 := X 0 * X 2 - X 1 ^ 2
  have hphi : phiNil h = 0 := by
    simp only [h, phiNil, map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hne : h ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval ![1, 0, 1] h = 0 := by rw [h0, map_zero]
    simp [h] at hev
  let oneOY : rightOY 3 := Submodule.Quotient.mk 1
  let z : PushforwardInv rhoNil phiNil := e.symm oneOY
  obtain ⟨K, hK⟩ := pushforward_torsion phiNil h hphi z.1
  have hKz : (op (embedPoly 3 h)) ^ K • z = 0 := Subtype.ext hK
  have hKe : (op (embedPoly 3 h)) ^ K • oneOY = 0 := by
    have := congrArg e hKz
    simpa [z] using this
  have hpow0 : h ^ K = 0 := by
    calc
      h ^ K = evalOY 3 ((op (embedPoly 3 h)) ^ K • oneOY) :=
        (evalOY_pow_embedPoly 3 h K).symm
      _ = evalOY 3 0 := by rw [hKe]
      _ = 0 := by
        change evalOY 3 (Submodule.Quotient.mk 0) = 0
        rw [evalOY_mk, map_zero]
  exact hne (eq_zero_of_pow_eq_zero hpow0)


end Disproof373643

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373643.main) :=
  Disproof373643.disproof_aux
