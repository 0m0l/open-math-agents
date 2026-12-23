import OMAReductions.R_arxiv_2603_18802_R1

/- Field identities in mapped, has_root and splits_from_root are from
   reductions/arxiv-2603.18802.R1.lean, Apache-2.0.

   Each field certificate consists of three integral elements in the Shanks power basis,
   monic cubic equations for these elements, and a list of generators of prime norm.
   PARI/GP supplied the coordinates. All certificate checks use exact arithmetic in Lean. -/
open OMA.S_arxiv_2603_18802 Polynomial NumberField Module
open scoped NumberField nonZeroDivisors

private noncomputable def cub {R : Type*} [CommRing R] (m : R) : R[X] :=
  (⟨1, -m, -(m+3), -1⟩ : Cubic R).toPoly

private theorem cub_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : R) :
    (cub m).map φ = cub (φ m) := by simp [cub, Cubic.toPoly, map_ofNat]

private theorem eq_cub (m : ℤ) : shanksPoly m = cub (m : ℚ) := by
  simp [cub, Cubic.toPoly, shanksPoly, sub_eq_add_neg]
  ring

private theorem irr (m : ℤ) : Irreducible (shanksPoly m) := by
  have hm : (cub m).Monic := Cubic.monic_of_a_eq_one' ..
  rw [eq_cub, ← show (cub m).map (algebraMap ℤ ℚ) = cub (m : ℚ) from cub_map _ _]
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  rw [cub_map]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (cub ((Int.castRingHom (ZMod 2)) m)).natDegree = 3 from
        Cubic.natDegree_of_a_ne_zero' one_ne_zero]
    decide
  · generalize (Int.castRingHom (ZMod 2)) m = t
    intro x
    simp only [Polynomial.IsRoot, cub, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    revert x t
    decide

private theorem mapped (parameter : ℤ) (field : Type*) [Field field] [Algebra ℚ field] :
    (shanksPoly parameter).map (algebraMap ℚ field) =
      X ^ 3 - C (parameter : field) * X ^ 2 - C ((parameter : field) + 3) * X - 1 := by
  simp [shanksPoly]

private theorem has_root (parameter : ℤ) : ∃ root : L parameter,
    root ^ 3 - (parameter : L parameter) * root ^ 2 - ((parameter : L parameter) + 3) * root - 1 = 0 := by
  have degreeThree : (shanksPoly parameter).natDegree = 3 := by
    have form : shanksPoly parameter = (⟨1, -(parameter : ℚ), -((parameter : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
      simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
    rw [form]
    exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)
  have nonconstant : ((shanksPoly parameter).map (algebraMap ℚ (L parameter))).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ (L parameter)).injective, degreeThree]
    decide
  obtain ⟨root, found⟩ := (SplittingField.splits (shanksPoly parameter)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne nonconstant)
  rw [mapped] at found
  exact ⟨root, by simpa only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using found⟩

private theorem splits_from_root {field : Type*} [Field field] [Algebra ℚ field]
    (parameter : ℤ) (root : field)
    (relation : root ^ 3 - (parameter : field) * root ^ 2 - ((parameter : field) + 3) * root - 1 = 0) :
    ((shanksPoly parameter).map (algebraMap ℚ field)).Splits := by
  let next := -root ^ 2 + (parameter : field) * root + (parameter : field) + 2
  let last := root ^ 2 - ((parameter : field) + 1) * root - 2
  have trace : root + next + last = (parameter : field) := by dsimp [next, last]; ring
  have pairs : root * next + root * last + next * last = -((parameter : field) + 3) := by
    dsimp [next, last]; linear_combination ((parameter : field) + 1 - root) * relation
  have prod : root * next * last = 1 := by
    dsimp [next, last]; linear_combination (root * ((parameter : field) + 1 - root) + 1) * relation
  have factors : (shanksPoly parameter).map (algebraMap ℚ field) =
      (X - C root) * (X - C next) * (X - C last) := by
    calc
      _ = X ^ 3 - C (root + next + last) * X ^ 2 +
          C (root * next + root * last + next * last) * X - C (root * next * last) := by
            rw [trace, pairs, prod, mapped]; simp [sub_eq_add_neg]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [factors]
  exact ((Splits.X_sub_C root).mul (Splits.X_sub_C next)).mul (Splits.X_sub_C last)

private theorem power_model (m : ℤ) : ∃ (x : L m) (b : Basis (Fin 3) ℚ (L m)),
    (∀ i : Fin 3, b i = x ^ (i : ℕ)) ∧
    x ^ 3 - (m : L m) * x ^ 2 - ((m : L m) + 3) * x - 1 = 0 := by
  let f := shanksPoly m
  have hi : Fact (Irreducible f) := ⟨irr m⟩
  have hd : f.natDegree = 3 := by
    change (shanksPoly m).natDegree = 3
    rw [eq_cub]
    exact Cubic.natDegree_of_a_ne_zero' one_ne_zero
  obtain ⟨x, hx⟩ := has_root m
  have hx' : aeval x f = 0 := by simpa [f, shanksPoly] using hx
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) x (by simpa [aeval_def] using hx')
  let r := AdjoinRoot.root f
  have hr : aeval r f = 0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  have hr' : r ^ 3 - (m : AdjoinRoot f) * r ^ 2 - ((m : AdjoinRoot f) + 3) * r - 1 = 0 := by
    change aeval r (shanksPoly m) = 0 at hr
    simp only [shanksPoly, map_sub, map_mul, map_pow, aeval_X, map_one, map_add, map_intCast, map_ofNat] at hr
    exact hr
  let ψ := SplittingField.lift f (splits_from_root m r hr')
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := (φ.comp ψ).toLinearMap)
      (φ.comp ψ).injective y
    exact ⟨ψ z, hz⟩
  let e := AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩
  let pb := AdjoinRoot.powerBasis (irr m).ne_zero
  refine ⟨x, (pb.basis.map e.toLinearEquiv).reindex (finCongr hd), ?_, hx⟩
  intro i
  simp only [Basis.reindex_apply, Basis.map_apply, PowerBasis.basis_eq_pow, pb,
    AdjoinRoot.powerBasis_gen, AlgEquiv.toLinearEquiv_apply, map_pow]
  change φ (AdjoinRoot.root f) ^ (i : ℕ) = x ^ (i : ℕ)
  rw [show φ (AdjoinRoot.root f) = x from AdjoinRoot.liftAlgHom_root ..]
private abbrev V := Fin 3 → ℚ

private def mulX (m : ℤ) (a : V) : V :=
  ![a 2, a 0 + (m+3)*a 2, a 1 + m*a 2]

private def times (m : ℤ) (a c : V) : V :=
  fun i => c 0 * a i + c 1 * mulX m a i + c 2 * mulX m (mulX m a) i

private def mat (m : ℤ) (a : V) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => ![a, mulX m a, mulX m (mulX m a)] j i

private def det3 (A : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  A 0 0*A 1 1*A 2 2 - A 0 0*A 1 2*A 2 1 - A 0 1*A 1 0*A 2 2 +
  A 0 1*A 1 2*A 2 0 + A 0 2*A 1 0*A 2 1 - A 0 2*A 1 1*A 2 0

private theorem det3_eq (A : Matrix (Fin 3) (Fin 3) ℚ) : det3 A = A.det := by
  rw [Matrix.det_fin_three]; unfold det3; ring

private def tr (m : ℤ) (v : V) := mat m v 0 0 + mat m v 1 1 + mat m v 2 2

private structure ShanksBasis (m : ℤ) where
  x : L m
  b : Basis (Fin 3) ℚ (L m)
  hb : ∀ i : Fin 3, b i = x ^ (i : ℕ)
  hx : x ^ 3 - (m : L m) * x ^ 2 - ((m : L m) + 3) * x - 1 = 0

namespace ShanksBasis

variable {m : ℤ} (M : ShanksBasis m)

private noncomputable def val (v : V) : L m :=
  (v 0 : L m) + (v 1 : L m) * M.x + (v 2 : L m) * M.x^2

private theorem val_mulX (a : V) : M.val (mulX m a) = M.val a * M.x := by
  simp [val, mulX]
  linear_combination - (a 2 : L m) * M.hx

private theorem val_times (a c : V) : M.val (times m a c) = M.val a * M.val c := by
  have lin (v w t : V) (i j k : ℚ) :
      M.val (fun n => i*v n + j*w n + k*t n) =
        (i : L m)*M.val v + (j : L m)*M.val w + (k : L m)*M.val t := by
    simp [val]; ring
  unfold times
  rw [lin, val_mulX, val_mulX, val_mulX]
  simp only [val]; ring

private theorem repr_val (a : V) (i : Fin 3) : M.b.repr (M.val a) i = a i := by
  have h : M.val a = ∑ j, a j • M.b j := by
    simp [M.hb, Fin.sum_univ_three, val, Algebra.smul_def]
  rw [h]
  simp [Finsupp.single_apply]

private theorem matrix_eq (a : V) : Algebra.leftMulMatrix M.b (M.val a) = mat m a := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, M.hb]
  fin_cases j
  · simpa [mat] using M.repr_val a i
  · simpa [mat, val_mulX] using M.repr_val (mulX m a) i
  · simpa [mat, val_mulX, pow_two, mul_assoc] using M.repr_val (mulX m (mulX m a)) i

private theorem trace_val (a : V) : Algebra.trace ℚ (L m) (M.val a) = tr m a := by
  rw [Algebra.trace_eq_matrix_trace M.b, M.matrix_eq]
  simp [Matrix.trace, Fin.sum_univ_three, tr, add_assoc]

private theorem norm_val (a : V) : Algebra.norm ℚ (M.val a) = det3 (mat m a) := by
  rw [Algebra.norm_eq_matrix_det M.b, M.matrix_eq, det3_eq]

include M in
private theorem rank_three : finrank ℚ (L m) = 3 := by
  simpa using finrank_eq_card_basis M.b

end ShanksBasis

private structure CubRel where
  a : ℤ
  b : ℤ
  c : ℤ

private def CubRel.holds (r : CubRel) {R : Type*} [CommRing R] (z : R) :=
  z^3 = r.a*z^2 + r.b*z + r.c

private def polyCheck (m : ℤ) (r : CubRel) (v : V) : Bool :=
  let sq := times m v v
  let cube := times m sq v
  decide (cube = fun i => (r.a : ℚ)*sq i + (r.b : ℚ)*v i + ![(r.c : ℚ), 0, 0] i)

namespace ShanksBasis
variable {m : ℤ} (M : ShanksBasis m)

private theorem val_rel {r : CubRel} {v : V} (hv : polyCheck m r v) : r.holds (M.val v) := by
  have eqn := of_decide_eq_true hv
  have hvv := congrArg M.val eqn
  rw [M.val_times, M.val_times] at hvv
  unfold CubRel.holds
  calc
    _ = M.val (fun i => (r.a : ℚ)*times m v v i + (r.b : ℚ)*v i +
        ![(r.c : ℚ), 0, 0] i) := by simpa [pow_succ] using hvv
    _ = _ := by
      have h := M.val_times v v
      simp [val] at h ⊢
      linear_combination (r.a : L m) * h

private theorem integral_val {r : CubRel} {v : V} (h : polyCheck m r v) : IsIntegral ℤ (M.val v) := by
  have hh := M.val_rel h
  refine ⟨(⟨1, -r.a, -r.b, -r.c⟩ : Cubic ℤ).toPoly, Cubic.monic_of_a_eq_one' .., ?_⟩
  change aeval (M.val v) ((⟨1, -r.a, -r.b, -r.c⟩ : Cubic ℤ).toPoly) = 0
  simp only [Cubic.toPoly, map_add, map_mul, map_pow, aeval_X, map_intCast, map_neg, map_one, eq_intCast, one_mul]
  unfold CubRel.holds at hh
  linear_combination hh

private def gram (m : ℤ) (v : Fin 3 → V) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => tr m (times m (v i) (v j))

-- The determinant of the trace pairing bounds the field discriminant even for a suborder.
private theorem discr_cert (v : Fin 3 → V) (hv : ∀ i, IsIntegral ℤ (M.val (v i)))
    (f : ℕ) (hf : det3 (gram m v) = (f : ℚ)^2) :
    ∃ d : ℤ, (f : ℤ)^2 = d^2 * discr (L m) := by
  classical
  let w : Fin 3 → 𝓞 (L m) := fun i => ⟨M.val (v i), hv i⟩
  have wg : (Algebra.discr ℤ w : ℚ) = (f : ℚ)^2 := by
    rw [Algebra.discr_def, ← hf, det3_eq]
    change algebraMap ℤ ℚ _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (Algebra.trace ℤ _ (w i * w j) : ℚ) = _
    rw [Algebra.coe_trace_int]
    change Algebra.trace ℚ _ (M.val (v i) * M.val (v j)) = _
    rw [← M.val_times, M.trace_val]
    rfl
  have hr := (RingOfIntegers.rank (K := L m)).trans M.rank_three
  let b := (Module.Free.chooseBasis ℤ (𝓞 (L m))).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ..).symm.trans hr))
  refine ⟨(b.toMatrix w).det, ?_⟩
  have hw : Algebra.discr ℤ w = (b.toMatrix w).det^2 * discr (L m) := by
    conv_lhs => rw [← b.toMatrix_map_vecMul w, Algebra.discr_of_matrix_vecMul]
    rw [NumberField.discr_eq_discr]
  rw [← hw]
  exact_mod_cast wg.symm

end ShanksBasis

private theorem mink_floor {K : Type*} [Field K] [NumberField K] {f : ℕ}
    (rank : finrank ℚ K = 3) (hf : 0 < f)
    (certificate : ∃ d : ℤ, (f : ℤ)^2 = d^2 * discr K) :
    ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|)⌋₊
      ≤ 2*f/9 := by
  obtain ⟨d, hd⟩ := certificate
  have hd0 : d ≠ 0 := by rintro rfl; simp_all
  have hpos : 0 < discr K := pos_of_mul_pos_right (hd ▸ sq_pos_of_pos (by exact_mod_cast hf)) (sq_nonneg d)
  have h1 : 1 ≤ d^2 := by have := sq_pos_of_ne_zero hd0; omega
  have hle : discr K ≤ (f : ℤ)^2 := by nlinarith
  have hr := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hs := NumberField.sign_discr (K := K)
  rw [Int.sign_eq_one_of_pos hpos] at hs
  have hc : InfinitePlace.nrComplexPlaces K = 0 := by
    rw [rank] at hr
    have : InfinitePlace.nrComplexPlaces K ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h
    · exact h
    · simp [h] at hs
  rw [rank, hc]
  have sqle : Real.sqrt |(discr K : ℝ)| ≤ (f : ℝ) := by
    rw [abs_of_pos (by exact_mod_cast hpos)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast hle⟩
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  have hfloor := Nat.floor_le (by positivity :
    (0 : ℝ) ≤ (4 / Real.pi)^0 * ((↑(3 : ℕ).factorial : ℝ) / (3 : ℝ)^3 * Real.sqrt |(discr K : ℝ)|))
  push_cast at hfloor ⊢
  norm_num at hfloor ⊢
  exact_mod_cast (show (⌊2 / 9 * Real.sqrt |(discr K : ℝ)|⌋₊ : ℝ)*9 ≤ 2*(f : ℝ) by linarith)

-- In a Galois cubic, the inertia degree is one or three. In the latter case the
-- prime ideal is generated by the rational prime itself. A degree-one prime gives
-- a homomorphism to ZMod p, where each recorded monic equation must have a root.
private def primeEvidence (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  IsEmpty (𝓞 K →+* ZMod p) ∨ ∃ z : 𝓞 K, (Algebra.norm ℤ z).natAbs = p

open Ideal in
private theorem principal_prime_above {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (rank : finrank ℚ K = 3) {p : ℕ} (hp : p.Prime) (evid : primeEvidence K p) :
    ∃ Q ∈ primesOver (span {(p : ℤ)}) (𝓞 K), Submodule.IsPrincipal Q := by
  classical
  let J : Ideal ℤ := span {(p : ℤ)}
  have hJ : J.IsMaximal := (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  rcases evid with empty | ⟨z, hz⟩
  · obtain ⟨P, hm, ho⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) J
    have ho' : P.LiesOver (span {(p : ℤ)}) := ho
    refine ⟨P, ⟨hm.isPrime, ho⟩, ?_⟩
    have eq := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn J (𝓞 K) (K ≃ₐ[ℚ] K)
    rw [inertiaDegIn_eq_inertiaDeg J P (K ≃ₐ[ℚ] K), IsGalois.card_aut_eq_finrank, rank] at eq
    have dvd : P.inertiaDeg ℤ ∣ 3 := eq ▸ dvd_mul_of_dvd_right (dvd_mul_left ..) _
    have hN := pow_inertiaDeg p P
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd with one | three
    · rw [one, pow_one] at hN
      have hcard : Nat.card (𝓞 K ⧸ P) = p := hN.symm
      have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
      let := Fintype.ofFinite (𝓞 K ⧸ P)
      let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by simpa only [Nat.card_eq_fintype_card] using hcard)
      exact (empty.false (e.symm.toRingHom.comp (Ideal.Quotient.mk P))).elim
    · rw [three] at hN
      have leP : span {(p : 𝓞 K)} ≤ P := by
        apply (span_singleton_le_iff_mem _).mpr
        simpa using (P.mem_of_liesOver J (p : ℤ)).mp (subset_span (Set.mem_singleton _))
      obtain ⟨T, hT⟩ := dvd_iff_le.mpr leP
      have hn := congrArg absNorm hT
      rw [absNorm_span_natCast, RingOfIntegers.rank, rank, map_mul, ← hN] at hn
      have ht : T = ⊤ := absNorm_eq_one_iff.mp (by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
        simpa using hn.symm)
      rw [ht, Ideal.mul_top] at hT
      rw [← hT]
      infer_instance
  · let P : Ideal (𝓞 K) := span {z}
    have hN : absNorm P = p := (absNorm_span_singleton z).trans hz
    refine ⟨P, ⟨isPrime_of_irreducible_absNorm (by rwa [hN, Nat.irreducible_iff_nat_prime]), ⟨?_⟩⟩, ?_⟩
    · rw [← hN]
      exact span_singleton_absNorm (hN ▸ hp)
    · dsimp [P]; infer_instance

private def testBelow (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test n && testBelow test n

private theorem testBelow_spec (test : ℕ → Bool) {n : ℕ} (h : testBelow test n)
    {i : ℕ} (hi : i < n) : test i := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last, rest⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · exact ih rest lt
    · exact last

private def noRoot (r : CubRel) (p : ℕ) : Bool :=
  testBelow (fun k => decide (¬ (p : ℤ) ∣ (k : ℤ)^3 -
    (r.a*(k : ℤ)^2 + r.b*k + r.c))) p

private theorem excludes {m : ℤ} (M : ShanksBasis m) {v : V} {r : CubRel} {p : ℕ} (hp : p.Prime)
    (hr : polyCheck m r v) (hne : noRoot r p) : IsEmpty (𝓞 (L m) →+* ZMod p) := by
  let z : 𝓞 (L m) := ⟨M.val v, M.integral_val hr⟩
  have h : r.holds z := by
    apply Subtype.ext
    exact M.val_rel hr
  constructor
  intro φ
  have hh := congrArg φ h
  simp only [map_pow, map_add, map_mul, map_intCast] at hh
  have : NeZero p := ⟨hp.ne_zero⟩
  apply of_decide_eq_true (testBelow_spec _ hne (φ z).val_lt)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simpa using sub_eq_zero.mpr hh

private abbrev VecZ := ℤ × ℤ × ℤ

private def combo (v : Fin 3 → V) (a : VecZ) : V :=
  fun i => a.1 * v 0 i + a.2.1 * v 1 i + a.2.2 * v 2 i

private theorem integral_combo {m : ℤ} (M : ShanksBasis m) (v : Fin 3 → V) (a : VecZ)
    (h : ∀ i, IsIntegral ℤ (M.val (v i))) : IsIntegral ℤ (M.val (combo v a)) := by
  have eqn : M.val (combo v a) = (a.1 : L m)*M.val (v 0) +
      (a.2.1 : L m)*M.val (v 1) + (a.2.2 : L m)*M.val (v 2) := by
    simp [ShanksBasis.val, combo]; ring
  rw [eqn]
  exact (((isIntegral_algebraMap (x := a.1)).mul (h 0)).add
    ((isIntegral_algebraMap (x := a.2.1)).mul (h 1))).add
    ((isIntegral_algebraMap (x := a.2.2)).mul (h 2))

private def generatorOK (m : ℤ) (v : Fin 3 → V) (p : ℕ) (a : VecZ) : Bool :=
  let n := det3 (mat m (combo v a))
  decide (n = (p : ℚ) ∨ n = -(p : ℚ))

private theorem generated {m : ℤ} (M : ShanksBasis m) {v : Fin 3 → V} {p : ℕ} {a : VecZ}
    (h : ∀ i, IsIntegral ℤ (M.val (v i))) (g : generatorOK m v p a) :
    ∃ z : 𝓞 (L m), (Algebra.norm ℤ z).natAbs = p := by
  let z : 𝓞 (L m) := ⟨_, integral_combo M v a h⟩
  refine ⟨z, ?_⟩
  have hn := (Algebra.coe_norm_int z).trans (M.norm_val (combo v a))
  rcases of_decide_eq_true g with plus | minus
  · have eqn : Algebra.norm ℤ z = (p : ℤ) := by exact_mod_cast hn.trans plus
    rw [eqn, Int.natAbs_natCast]
  · have eqn : Algebra.norm ℤ z = -(p : ℤ) := by exact_mod_cast hn.trans minus
    simp [eqn]

-- The bound f comes from the Gram determinant. The block size keeps each
-- reduction of the residue-class checks small enough for the kernel.
private theorem certifiedPID (m : ℤ) (f : ℕ) (v : Fin 3 → V) (r : Fin 3 → CubRel)
    (gens : List (ℕ × VecZ)) (hf : 0 < f) (hv : ∀ i, polyCheck m (r i) (v i))
    (hg : det3 (ShanksBasis.gram m v) = (f : ℚ)^2)
    (hgen : ∀ pair ∈ gens, generatorOK m v pair.1 pair.2)
    (covered : ∀ j : Fin (2*f/9/16+1), testBelow (fun i =>
      let k := j.val*16+i
      decide (k ≤ 2*f/9 → k.Prime → k ∈ gens.map Prod.fst ∨ noRoot (r 1) k)) 16) :
    IsPrincipalIdealRing (𝓞 (L m)) := by
  obtain ⟨x, b, hb, hx⟩ := power_model m
  let M : ShanksBasis m := ⟨x,b,hb,hx⟩
  have hi := fun i => M.integral_val (hv i)
  have bound := mink_floor M.rank_three hf (M.discr_cert v hi f hg)
  have : (shanksPoly m).IsSplittingField ℚ (L m) := Polynomial.IsSplittingField.splittingField _
  have : IsGalois ℚ (L m) := IsGalois.of_separable_splitting_field (irr m).separable
  apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro p hmem hp
  have hlt := (Finset.mem_Icc.mp hmem).2.trans bound
  have h : primeEvidence (L m) p := by
    let j : Fin (2*f/9/16+1) := ⟨p/16, by omega⟩
    have chk := of_decide_eq_true (testBelow_spec _ (covered j) (Nat.mod_lt p (by decide : 0 < 16)))
    change j.val*16+p%16 ≤ _ → _ at chk
    rw [show j.val*16+p%16 = p by dsimp [j]; omega] at chk
    rcases chk hlt hp with gen | no
    · obtain ⟨pair, hpair, eqn⟩ := List.mem_map.mp gen
      subst p
      exact Or.inr (generated M hi (hgen pair hpair))
    · exact Or.inl (excludes M hp (hv 1) no)
  obtain ⟨Q,hQ,hprin⟩ := principal_prime_above M.rank_three hp h
  exact ⟨Q, hQ, Or.inr hprin⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem fieldNegOne : IsPrincipalIdealRing (𝓞 (L (-1))) := by
  apply certifiedPID (-1) 7
    ![![1, 0, 0], ![0, 1, 0], ![-1, 1, 1]]
    ![⟨3, -3, 1⟩, ⟨-1, 2, 1⟩, ⟨1, 2, -1⟩]
    []
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field0 : IsPrincipalIdealRing (𝓞 (L (0))) := by
  apply certifiedPID (0) 9
    ![![1, 0, 0], ![0, 1, 0], ![-2, -1, 1]]
    ![⟨3, -3, 1⟩, ⟨0, 3, 1⟩, ⟨0, 3, 1⟩]
    []
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field1 : IsPrincipalIdealRing (𝓞 (L (1))) := by
  apply certifiedPID (1) 13
    ![![1, 0, 0], ![0, 1, 0], ![-3, -1, 1]]
    ![⟨3, -3, 1⟩, ⟨1, 4, 1⟩, ⟨-1, 4, -1⟩]
    []
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field2 : IsPrincipalIdealRing (𝓞 (L (2))) := by
  apply certifiedPID (2) 19
    ![![1, 0, 0], ![-1, 1, 0], ![-3, -2, 1]]
    ![⟨3, -3, 1⟩, ⟨-1, 6, 7⟩, ⟨1, 6, -7⟩]
    []
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field4 : IsPrincipalIdealRing (𝓞 (L (4))) := by
  apply certifiedPID (4) 37
    ![![1, 0, 0], ![-1, 1, 0], ![-5, -4, 1]]
    ![⟨3, -3, 1⟩, ⟨1, 12, 11⟩, ⟨-1, 12, -11⟩]
    []
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field7 : IsPrincipalIdealRing (𝓞 (L (7))) := by
  apply certifiedPID (7) 79
    ![![1, 0, 0], ![-2, 1, 0], ![-4, -8, 1]]
    ![⟨3, -3, 1⟩, ⟨1, 26, 41⟩, ⟨1, 26, 41⟩]
    [(17, -2, 1, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field8 : IsPrincipalIdealRing (𝓞 (L (8))) := by
  apply certifiedPID (8) 97
    ![![1, 0, 0], ![-3, 1, 0], ![-7, -8, 1]]
    ![⟨3, -3, 1⟩, ⟨-1, 32, 79⟩, ⟨1, 32, -79⟩]
    [(19, -2, 0, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field10 : IsPrincipalIdealRing (𝓞 (L (10))) := by
  apply certifiedPID (10) 139
    ![![1, 0, 0], ![-3, 1, 0], ![-9, -10, 1]]
    ![⟨3, -3, 1⟩, ⟨1, 46, 103⟩, ⟨-1, 46, -103⟩]
    [(23, -7, -2, 0)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field39 : IsPrincipalIdealRing (𝓞 (L (39))) := by
  apply certifiedPID (39) 61
    ![![1, 0, 0], ![-5/9, -41/9, 1/9], ![-44/9, -38/9, 1/9]]
    ![⟨3, -3, 1⟩, ⟨-1, 20, 9⟩, ⟨-1, 20, 9⟩]
    [(3, -9, 2, -2),
     (11, 0, 1, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field93 : IsPrincipalIdealRing (𝓞 (L (93))) := by
  apply certifiedPID (93) 331
    ![![1, 0, 0], ![-5/9, -95/9, 1/9], ![-98/9, -92/9, 1/9]]
    ![⟨3, -3, 1⟩, ⟨-1, 110, 49⟩, ⟨-1, 110, 49⟩]
    [(7, -11, 1, -1),
     (61, 1, 1, 0),
     (67, 10, 2, 1),
     (73, 11, -1, -2)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field286 : IsPrincipalIdealRing (𝓞 (L (286))) := by
  apply certifiedPID (286) 241
    ![![1, 0, 0], ![-367/49, -284/49, 1/49], ![499/49, 859/49, -3/49]]
    ![⟨3, -3, 1⟩, ⟨1, 80, 125⟩, ⟨1, 80, 125⟩]
    [(5, -37, -9, -3),
     (17, -16, 2, 3),
     (23, 2, 1, 0),
     (41, -11, -2, -1),
     (43, -8, 1, 1),
     (47, -2, 1, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field397 : IsPrincipalIdealRing (𝓞 (L (397))) := by
  apply certifiedPID (397) 463
    ![![1, 0, 0], ![114/49, -400/49, 1/49], ![-682/49, -793/49, 2/49]]
    ![⟨3, -3, 1⟩, ⟨-1, 154, -343⟩, ⟨-1, 154, -343⟩]
    [(7, 56, -6, 3),
     (23, 17, -1, -3),
     (47, -2, 0, 1),
     (71, 15, -1, -2),
     (83, -3, 1, 0),
     (97, -10, 0, 1),
     (101, 12, 1, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field911 : IsPrincipalIdealRing (𝓞 (L (911))) := by
  apply certifiedPID (911) 379
    ![![1, 0, 0], ![549/169, -915/169, 1/169], ![-1470/169, -3647/169, 4/169]]
    ![⟨3, -3, 1⟩, ⟨-1, 126, -365⟩, ⟨1, 126, 365⟩]
    [(5, 22, -4, 1),
     (23, 3, -1, 0),
     (29, -43, 8, -2),
     (37, 22, 1, 3),
     (41, -9, 1, 0),
     (59, -5, -1, 1),
     (67, -8, 1, 0),
     (73, 16, 1, 1),
     (83, -42, -5, 7)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field1283 : IsPrincipalIdealRing (𝓞 (L (1283))) := by
  apply certifiedPID (1283) 751
    ![![1, 0, 0], ![-2084/169, -1280/169, 1/169], ![805/169, 3853/169, -3/169]]
    ![⟨3, -3, 1⟩, ⟨1, 250, 1057⟩, ⟨-1, 250, -1057⟩]
    [(7, 32, 3, 1),
     (41, -161, -15, -5),
     (43, -5, 0, 1),
     (53, -32, -1, 4),
     (71, 12, 1, 0),
     (137, 5, -1, 1),
     (151, 22, 1, -2),
     (157, 31, 3, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field1598 : IsPrincipalIdealRing (𝓞 (L (1598))) := by
  apply certifiedPID (1598) 373
    ![![1, 0, 0], ![-649/361, 3201/361, -2/361], ![-4147/361, -4792/361, 3/361]]
    ![⟨3, -3, 1⟩, ⟨-1, 124, 221⟩, ⟨1, 124, -221⟩]
    [(7, -85, -9, -6),
     (13, -28, -3, -2),
     (17, 10, 1, -2),
     (19, 16, 1, -3),
     (23, 2, 1, 0),
     (31, 29, 3, 2),
     (41, 13, 1, 1),
     (67, 10, -1, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field7837 : IsPrincipalIdealRing (𝓞 (L (7837))) := by
  apply certifiedPID (7837) 1213
    ![![1, 0, 0], ![29200/1369, 31345/1369, -4/1369], ![-2150/1369, 23518/1369, -3/1369]]
    ![⟨3, -3, 1⟩, ⟨1, 404, 629⟩, ⟨1, 404, 629⟩]
    [(13, -492, 21, -28),
     (17, 74, -4, -7),
     (37, -22, -2, -1),
     (61, 18, -1, -2),
     (73, -36, 1, -2),
     (79, 141, -6, 8),
     (101, -53, 2, -3),
     (109, 68, 7, 3),
     (139, 29, -3, -4),
     (167, 2, 1, 0),
     (173, 19, 0, 1),
     (181, 914, -39, 52),
     (227, 1, 1, 0),
     (229, 3, 0, 2),
     (233, 17, 2, 1),
     (257, 93, -4, 5),
     (263, -122, 6, 11),
     (269, -23, 1, 2)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field12745 : IsPrincipalIdealRing (𝓞 (L (12745))) := by
  apply certifiedPID (12745) 1381
    ![![1, 0, 0], ![47538/2401, 38230/2401, -3/2401], ![9307/2401, 63733/2401, -5/2401]]
    ![⟨3, -3, 1⟩, ⟨1, 460, -1739⟩, ⟨1, 460, -1739⟩]
    [(13, 262, -15, 9),
     (29, -54, -5, -3),
     (31, -961, 55, -33),
     (37, 90, -3, -8),
     (47, 17, -1, -2),
     (53, -4, 1, 0),
     (101, 91, -3, -8),
     (137, -11, -3, -1),
     (139, -20, 0, 1),
     (157, -37, 1, 3),
     (167, -116, -11, -7),
     (223, -1835, 105, -63),
     (229, 31, -1, -3),
     (263, 31, -2, 1),
     (269, 349, -20, 12),
     (271, 55, -2, -4),
     (281, -49, -5, -3)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field263135 : IsPrincipalIdealRing (𝓞 (L (263135))) := by
  apply certifiedPID (263135) 2539
    ![![1, 0, 0], ![934620/90601, -1052559/90601, 4/90601], ![3012427/90601, 3947021/90601, -15/90601]]
    ![⟨3, -3, 1⟩, ⟨-1, 846, -7523⟩, ⟨1, 846, 7523⟩]
    [(11, 1151, -60, -16),
     (43, 22, 0, 1),
     (61, -284, 4, -19),
     (67, -157, -10, 8),
     (83, -3165, 165, 44),
     (109, 650, -34, -9),
     (113, 851, -12, 57),
     (127, -1335, -23, -26),
     (139, 12085, -630, -168),
     (151, 8, -4, 1),
     (163, -10, 1, 0),
     (193, -117, -8, 6),
     (197, -494, 7, -33),
     (229, 131, -2, 9),
     (239, -31, 3, 0),
     (241, 77, -4, -1),
     (257, 491, -7, 33),
     (271, -79, -5, 4),
     (307, 89, -5, -2),
     (311, -63, 1, -4),
     (313, 1107, 61, -42),
     (331, 11, 0, 1),
     (347, 54, -2, -1),
     (359, -7769, 405, 108),
     (383, 224, 14, -11),
     (389, -575, 30, 8),
     (401, -74, 4, 1),
     (443, 709, -11, 49),
     (449, 1439, -75, -20),
     (457, -153, 2, -10),
     (463, -120, 5, -1),
     (487, -76, 4, 1),
     (541, 21, 0, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem field506370 : IsPrincipalIdealRing (𝓞 (L (506370))) := by
  apply certifiedPID (506370) 1321
    ![![1, 0, 0], ![-4445587/335241, -1012717/335241, 2/335241], ![-8213717/335241, -12659252/335241, 25/335241]]
    ![⟨3, -3, 1⟩, ⟨1, 440, 3327⟩, ⟨-1, 440, -3327⟩]
    [(3, 6498, 575, -46),
     (59, -44, -3, 1),
     (61, 11, 1, 0),
     (67, -41, 0, 4),
     (71, -5933, -525, 42),
     (79, -57, 4, -4),
     (107, -14, -1, 0),
     (109, 51, 2, 1),
     (227, -1256, -111, 9),
     (229, -40, -3, 0),
     (251, -160, 12, -13),
     (257, 31, 3, 0),
     (283, 108, 10, -1)]
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

theorem OMA.solution : OMA.R_arxiv_2603_18802_R1.H1 := by
  intro m hm I _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fieldNegOne.principal I
  · exact field0.principal I
  · exact field1.principal I
  · exact field2.principal I
  · exact field4.principal I
  · exact field7.principal I
  · exact field8.principal I
  · exact field10.principal I
  · exact field39.principal I
  · exact field93.principal I
  · exact field286.principal I
  · exact field397.principal I
  · exact field911.principal I
  · exact field1283.principal I
  · exact field1598.principal I
  · exact field7837.principal I
  · exact field12745.principal I
  · exact field263135.principal I
  · exact field506370.principal I
