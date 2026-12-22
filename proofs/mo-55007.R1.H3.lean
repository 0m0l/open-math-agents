import OMAReductions.R_mo_55007_R1

/-!
# Complementary Fourier minors for antisymmetric functions of roots of unity

We prove hypothesis `H3` of reduction `mo-55007.R1`: for `1 ≤ N < M`, there exists a
nowhere-zero weight function `s : Finset ℕ → ℂ` such that for every `ℂ`-algebra character
`χ : R M (M - N) →ₐ[ℂ] ℂ`, there exist a character `ρ : R M N →ₐ[ℂ] ℂ` and `e : ℂ` with
`e^3 = e` satisfying `χ (phi M N s f) = e * ρ f` for all antisymmetric `f : R M N`.

Every `χ` evaluates monomials at an `(M - N)`-tuple of `M`-th roots of unity `ω^(a i)`.
If `a` has a repeated entry then `χ` annihilates every `detPoly`, so `e = 0` works.
If `a` is injective, we extend `a` to a bijection `πR : Fin (M - N) ⊕ Fin N ≃ ZMod M`
and apply Jacobi's complementary minor identity (proved via block-matrix multiplication
on the DFT matrix `F_{x, y} = exp(2πi * (x * y).val / M)` and its inverse
`G_{x, y} = M⁻¹ * exp(2πi * (-(x * y)).val / M)`) to equate `χ (detPoly (Eᶜ))` with
`(det F / M^N) * sign(σC E) * sign(σR) * ρ (detPoly E)`. Absorbing the `E`-dependent
prefactor into `s E` leaves `e = sign(σR) ∈ {1, -1}`, and expanding any antisymmetric `f`
in the basis `{detPoly E}` yields `χ (phi M N s f) = e * ρ f`.
-/

namespace OMA.Proof_mo_55007_R1_H3

open OMA.S_mo_55007

private noncomputable def rootChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

private lemma rootChar_zero (M : ℕ) : rootChar M 0 = 1 := by
  simp [rootChar]

private lemma rootChar_add {M : ℕ} (hM : 0 < M) (x y : ZMod M) :
    rootChar M (x + y) = rootChar M x * rootChar M y := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold rootChar
  rw [← Complex.exp_add]
  have hval : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
  set q := (x.val + y.val) / M
  have hdiv : (x.val + y.val) % M + M * q = x.val + y.val := Nat.mod_add_div _ _
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcast : (((x + y).val : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (M : ℂ) * (q : ℂ) := by
    rw [hval]
    have hEq : (((x.val + y.val) % M : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) =
        (x.val : ℂ) + (y.val : ℂ) := by exact_mod_cast hdiv
    linear_combination hEq
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (M : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (M : ℂ)) -
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hcast]
    field_simp [hM0]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma rootChar_nsmul {M : ℕ} (hM : 0 < M) (n : ℕ) (x : ZMod M) :
    rootChar M ((n : ZMod M) * x) = (rootChar M x) ^ n := by
  induction n with
  | zero => simp [rootChar_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, rootChar_add hM, ih, pow_succ]

private lemma rootChar_ne_one {M : ℕ} (hM : 0 < M) {x : ZMod M} (hx : x ≠ 0) :
    rootChar M x ≠ 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold rootChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hmul : (x.val : ℂ) = (n : ℂ) * (M : ℂ) := by
    have h1' : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (M : ℂ) := by
      have := congrArg (· * (M : ℂ)) hn
      simpa [div_mul_cancel₀ _ hM0] using this
    apply mul_left_cancel₀ h2piI
    linear_combination h1'
  have hval_int : (x.val : ℤ) = n * (M : ℤ) := by exact_mod_cast hmul
  have hval_pos : 0 < x.val := by
    by_contra h0
    exact hx ((ZMod.val_eq_zero x).mp (by omega))
  have hval_lt : x.val < M := ZMod.val_lt x
  have hn_pos : 1 ≤ n := by nlinarith
  nlinarith

private lemma rootChar_inj {M : ℕ} (hM : 0 < M) : Function.Injective (rootChar M) := by
  intro x y hxy
  have hdiff : rootChar M (x - y) = 1 := by
    have h1 : rootChar M (x - y) * rootChar M y = rootChar M y := by
      rw [← rootChar_add hM, sub_add_cancel, hxy]
    have hne : rootChar M y ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hne (by simpa using h1)
  by_contra hne
  exact rootChar_ne_one hM (sub_ne_zero.mpr hne) hdiff

private lemma sum_rootChar_mul {M : ℕ} (hM : 0 < M) (x : ZMod M) :
    letI : NeZero M := ⟨hM.ne'⟩
    (∑ y : ZMod M, rootChar M (x * y)) = if x = 0 then (M : ℂ) else 0 := by
  have : NeZero M := ⟨hM.ne'⟩
  by_cases hx : x = 0
  · subst hx
    simp [rootChar_zero, ZMod.card]
  · simp only [hx, ite_false]
    set S : ℂ := ∑ y : ZMod M, rootChar M (x * y)
    have hshift : rootChar M x * S = S := by
      calc rootChar M x * S
          = ∑ y : ZMod M, rootChar M x * rootChar M (x * y) := Finset.mul_sum ..
        _ = ∑ y : ZMod M, rootChar M (x * (1 + y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_add, mul_one, rootChar_add hM]
        _ = ∑ y : ZMod M, rootChar M (x * y) :=
            Fintype.sum_equiv (Equiv.addLeft (1 : ZMod M)) _ _ (fun _ => rfl)
    have hdiff : (rootChar M x - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (rootChar_ne_one hM hx))

private lemma exists_rootChar_eq {M : ℕ} (hM : 0 < M) {z : ℂ} (hz : z ^ M = 1) :
    ∃ a : ZMod M, z = rootChar M a := by
  have : NeZero M := ⟨hM.ne'⟩
  let P : Polynomial ℂ := Polynomial.X ^ M - 1
  have hP0 : P ≠ 0 := by
    intro h0
    have hdeg : P.natDegree = M := by
      simpa [P] using Polynomial.natDegree_X_pow_sub_C (n := M) (r := (1 : ℂ))
    have : P.natDegree = 0 := by rw [h0]; simp
    omega
  let S : Finset ℂ := Finset.univ.image (rootChar M)
  have hScard : S.card = M := by
    rw [Finset.card_image_of_injective _ (rootChar_inj hM), Finset.card_univ, ZMod.card]
  have hSsub : ∀ w ∈ S, w ∈ P.roots.toFinset := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have hpow : (rootChar M a) ^ M = 1 := by
      rw [← rootChar_nsmul hM M a, ZMod.natCast_self, zero_mul, rootChar_zero]
    rw [hpow, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ M := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = M := by simpa [P] using Polynomial.natDegree_X_pow_sub_C (n := M) (r := (1 : ℂ))
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fun w hw => hSsub w hw) (by omega)
  have hz_mem : z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hz]
  rw [← hSeq] at hz_mem
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz_mem
  exact ⟨a, ha.symm⟩

private noncomputable def evalChar {M k : ℕ} (hM : 0 < M) (a : Fin k → ZMod M) :
    Multiplicative (Fin k → ZMod M) →* ℂ where
  toFun e := ∏ i : Fin k, rootChar M (a i * (Multiplicative.toAdd e) i)
  map_one' := by simp [rootChar_zero]
  map_mul' e₁ e₂ := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, rootChar_add hM, Finset.prod_mul_distrib]

private noncomputable def evalAlgHom {M k : ℕ} (hM : 0 < M) (a : Fin k → ZMod M) :
    R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (evalChar hM a)

private lemma evalAlgHom_single {M k : ℕ} (hM : 0 < M) (a e : Fin k → ZMod M) :
    evalAlgHom hM a (AddMonoidAlgebra.single e (1 : ℂ)) =
      ∏ i : Fin k, rootChar M (a i * e i) := by
  simp [evalAlgHom, evalChar]

private lemma algHom_eq_evalAlgHom {M k : ℕ} (hM : 0 < M) (χ : R M k →ₐ[ℂ] ℂ) :
    ∃ a : Fin k → ZMod M, χ = evalAlgHom hM a := by
  have : NeZero M := ⟨hM.ne'⟩
  have hz : ∀ i : Fin k,
      ∃ a : ZMod M, χ (AddMonoidAlgebra.single (Pi.single i (1 : ZMod M)) (1 : ℂ)) =
        rootChar M a := by
    intro i
    apply exists_rootChar_eq hM
    rw [← map_pow]
    have hpow : (AddMonoidAlgebra.single (Pi.single i (1 : ZMod M) : Fin k → ZMod M) (1 : ℂ)) ^ M = 1 := by
      have hgen : ∀ n : ℕ,
          (AddMonoidAlgebra.single (Pi.single i (1 : ZMod M) : Fin k → ZMod M) (1 : ℂ)) ^ n =
            AddMonoidAlgebra.single (n • (Pi.single i (1 : ZMod M) : Fin k → ZMod M)) (1 : ℂ) := by
        intro n
        induction n with
        | zero => simp [AddMonoidAlgebra.one_def]
        | succ n ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
      rw [hgen M]
      have h0 : M • (Pi.single i (1 : ZMod M) : Fin k → ZMod M) = 0 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [h0, AddMonoidAlgebra.one_def]
    rw [hpow, map_one]
  choose a ha using hz
  refine ⟨a, ?_⟩
  apply AddMonoidAlgebra.algHom_ext
  · intro e
    have hsingle : AddMonoidAlgebra.single e (1 : ℂ) =
        ∏ i : Fin k, (AddMonoidAlgebra.single (Pi.single i (1 : ZMod M)) (1 : ℂ)) ^ (e i).val := by
      have hpow : ∀ (i : Fin k) (n : ℕ),
          (AddMonoidAlgebra.single (Pi.single i (1 : ZMod M) : Fin k → ZMod M) (1 : ℂ)) ^ n =
            AddMonoidAlgebra.single (n • (Pi.single i (1 : ZMod M) : Fin k → ZMod M)) (1 : ℂ) := by
        intro i n
        induction n with
        | zero => simp [AddMonoidAlgebra.one_def]
        | succ n ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
      simp_rw [hpow]
      have hprod : ∀ s : Finset (Fin k),
          ∏ i ∈ s, AddMonoidAlgebra.single ((e i).val • (Pi.single i (1 : ZMod M) : Fin k → ZMod M)) (1 : ℂ) =
            AddMonoidAlgebra.single (∑ i ∈ s, (e i).val • (Pi.single i (1 : ZMod M) : Fin k → ZMod M)) (1 : ℂ) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [AddMonoidAlgebra.one_def]
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, ih, AddMonoidAlgebra.single_mul_single, one_mul,
            Finset.sum_insert hi]
      rw [hprod Finset.univ]
      congr 1
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [evalAlgHom_single, hsingle, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ha i, ← rootChar_nsmul hM (e i).val (a i), ZMod.natCast_zmod_val, mul_comm]
  · ext

private lemma evalAlgHom_detPoly {M k : ℕ} (hM : 0 < M) (a : Fin k → ZMod M) (E : Finset ℕ) :
    evalAlgHom hM a (detPoly M k E) =
      (Matrix.of (fun i j : Fin k => rootChar M (a i * sortedExp M k E j))).det := by
  unfold detPoly
  rw [map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      evalAlgHom hM a (((Equiv.Perm.sign σ : ℤ) : ℂ) •
        AddMonoidAlgebra.single (sortedExp M k E ∘ σ) (1 : ℂ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin k, rootChar M (a i * sortedExp M k E (σ i)) := by
    intro σ
    rw [map_smul, smul_eq_mul, evalAlgHom_single]
    rfl
  simp_rw [hterm]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]

private lemma sortedExp_val_eq {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) (i : Fin k) :
    (sortedExp M k E i).val = (E.sort (· ≤ ·)).getD i.val 0 := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
  have hlen : (E.sort (· ≤ ·)).length = k := by rw [Finset.length_sort, hcard]
  have hlt : i.val < (E.sort (· ≤ ·)).length := by omega
  have hmem : (E.sort (· ≤ ·)).getD i.val 0 ∈ E := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
  have hltM : (E.sort (· ≤ ·)).getD i.val 0 < M := Finset.mem_range.mp (hsub hmem)
  have : NeZero M := ⟨by omega⟩
  unfold sortedExp
  exact ZMod.val_natCast_of_lt hltM

private lemma sortedExp_inj {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) :
    Function.Injective (sortedExp M k E) := by
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hE
  have hlen : (E.sort (· ≤ ·)).length = k := by rw [Finset.length_sort, hcard]
  have hnodup : (E.sort (· ≤ ·)).Nodup := E.sort_nodup (· ≤ ·)
  intro i j hij
  have hval : (E.sort (· ≤ ·)).getD i.val 0 = (E.sort (· ≤ ·)).getD j.val 0 := by
    rw [← sortedExp_val_eq hE i, ← sortedExp_val_eq hE j, hij]
  have hi : i.val < (E.sort (· ≤ ·)).length := by omega
  have hj : j.val < (E.sort (· ≤ ·)).length := by omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hval
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)

private lemma image_sortedExp_val {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) :
    Finset.univ.image (fun i : Fin k => (sortedExp M k E i).val) = E := by
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hE
  have hlen : (E.sort (· ≤ ·)).length = k := by rw [Finset.length_sort, hcard]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [sortedExp_val_eq hE i]
    have hi : i.val < (E.sort (· ≤ ·)).length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  · intro hx
    have hx' : x ∈ E.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx'
    refine ⟨⟨idx, by omega⟩, ?_⟩
    rw [sortedExp_val_eq hE, List.getD_eq_getElem _ _ hidx, hget]

private lemma antisym_expansion {M N : ℕ} (hM : 0 < M) {f : R M N} (hf : Antisym M N f) :
    f = ∑ E ∈ (Finset.range M).powersetCard N,
      f.coeff (sortedExp M N E) • detPoly M N E := by
  have : NeZero M := ⟨hM.ne'⟩
  ext a
  have hsum_coeff : ∀ (s : Finset (Finset ℕ)) (g : Finset ℕ → R M N),
      (∑ E ∈ s, g E).coeff a = ∑ E ∈ s, (g E).coeff a := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert E s hEs _ => simp [Finset.sum_insert hEs]
  have hdet_coeff : ∀ E : Finset ℕ,
      (detPoly M N E).coeff a =
        ∑ σ : Equiv.Perm (Fin N),
          if sortedExp M N E ∘ σ = a then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0 := by
    intro E
    unfold detPoly
    have hsc : ∀ (s : Finset (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N) → R M N),
        (∑ σ ∈ s, g σ).coeff a = ∑ σ ∈ s, (g σ).coeff a := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert σ s hσ _ => simp [Finset.sum_insert hσ]
    rw [hsc]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hsum_coeff]
  by_cases hinj : Function.Injective a
  · let E₀ : Finset ℕ := Finset.univ.image (fun i : Fin N => (a i).val)
    have hE₀_mem : E₀ ∈ (Finset.range M).powersetCard N := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (ZMod.val_lt (a i))
      · dsimp only [E₀]
        have hinj_val : Function.Injective (fun i : Fin N => (a i).val) :=
          (ZMod.val_injective M).comp hinj
        rw [Finset.card_image_of_injective _ hinj_val, Finset.card_univ, Fintype.card_fin]
    have hbij : ∀ i : Fin N, ∃! j : Fin N, sortedExp M N E₀ j = a i := by
      intro i
      have hmem : (a i).val ∈ E₀ := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [← image_sortedExp_val hE₀_mem] at hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      refine ⟨j, ZMod.val_injective M hj, fun j' hj' => sortedExp_inj hE₀_mem ?_⟩
      rw [hj', ZMod.val_injective M hj]
    choose σfun hσfun hσuniq using hbij
    have hσinj : Function.Injective σfun := by
      intro i₁ i₂ heq
      apply hinj
      rw [← hσfun i₁, ← hσfun i₂, heq]
    let σ₀ : Equiv.Perm (Fin N) := Equiv.ofBijective σfun
      ⟨hσinj, Finite.injective_iff_surjective.mp hσinj⟩
    have hσ₀ : sortedExp M N E₀ ∘ σ₀ = a := funext hσfun
    have hterm_eq : ∀ E ∈ (Finset.range M).powersetCard N,
        (f.coeff (sortedExp M N E) • detPoly M N E).coeff a =
          if E = E₀ then f.coeff a else 0 := by
      intro E hE
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hdet_coeff]
      by_cases hEE : E = E₀
      · subst hEE
        simp only [ite_true]
        have hsumσ : (∑ σ : Equiv.Perm (Fin N),
            if sortedExp M N E₀ ∘ σ = a then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0) =
            ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) := by
          rw [Finset.sum_eq_single σ₀]
          · simp [hσ₀]
          · intro σ _ hne
            rw [if_neg]
            intro heq
            apply hne
            apply Equiv.ext
            intro i
            exact hσuniq i (σ i) (congrFun heq i)
          · intro h; exact (h (Finset.mem_univ σ₀)).elim
        rw [hsumσ, mul_comm, ← hf σ₀ (sortedExp M N E₀), hσ₀]
      · simp only [hEE, ite_false]
        have hzero : ∀ σ : Equiv.Perm (Fin N), sortedExp M N E ∘ σ ≠ a := by
          intro σ heq
          apply hEE
          rw [← image_sortedExp_val hE]
          ext x
          simp only [E₀, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            refine ⟨σ.symm j, ?_⟩
            have h1 := congrFun heq (σ.symm j)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
            rw [h1]
          · rintro ⟨i, rfl⟩
            refine ⟨σ i, ?_⟩
            have h1 := congrFun heq i
            simp only [Function.comp_apply] at h1
            rw [h1]
        simp [hzero]
    rw [Finset.sum_congr rfl hterm_eq]
    simp [hE₀_mem]
  · have hf0 : f.coeff a = 0 := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      have hswap : a ∘ Equiv.swap i j = a := by
        ext k
        simp only [Function.comp_apply]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hanti := hf (Equiv.swap i j) a
      rw [hswap, Equiv.Perm.sign_swap hne] at hanti
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hanti
      have h2 : (2 : ℂ) * f.coeff a = 0 := by linear_combination hanti
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hf0]
    symm
    apply Finset.sum_eq_zero
    intro E hE
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hdet_coeff]
    have hzero : ∀ σ : Equiv.Perm (Fin N), sortedExp M N E ∘ σ ≠ a := by
      intro σ heq
      exact hinj (heq ▸ (sortedExp_inj hE).comp σ.injective)
    simp [hzero]

private noncomputable def dftMatrix (M : ℕ) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun x y => rootChar M (x * y)

private noncomputable def dftInvMatrix (M : ℕ) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun x y => (M : ℂ)⁻¹ * rootChar M (-(x * y))

private lemma dftMatrix_mul_inv {M : ℕ} (hM : 0 < M) :
    letI : NeZero M := ⟨hM.ne'⟩
    dftMatrix M * dftInvMatrix M = 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext x z
  simp only [Matrix.mul_apply, dftMatrix, dftInvMatrix, Matrix.one_apply]
  have hterm : ∀ y : ZMod M,
      rootChar M (x * y) * ((M : ℂ)⁻¹ * rootChar M (-(y * z))) =
        (M : ℂ)⁻¹ * rootChar M ((x - z) * y) := by
    intro y
    rw [mul_left_comm, ← rootChar_add hM]
    congr 2
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootChar_mul hM]
  by_cases hxz : x = z
  · subst hxz; simp [hM0]
  · simp [sub_ne_zero.mpr hxz, hxz]

private lemma jacobi_block_minor {K N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (F G : Matrix α α ℂ) (hFG : F * G = 1)
    (πR πC : Fin K ⊕ Fin N ≃ α) :
    (F.submatrix (πR ∘ Sum.inl) (πC ∘ Sum.inl)).det =
      (F.submatrix πR πC).det * (G.submatrix (πC ∘ Sum.inr) (πR ∘ Sum.inr)).det := by
  let F' : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ := F.submatrix πR πC
  let G' : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ := G.submatrix πC πR
  have hF'G' : F' * G' = 1 := by
    ext i j
    simp only [F', G', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp πC (fun y => F (πR i) y * G y (πR j))]
    have h1 := congrFun (congrFun hFG (πR i)) (πR j)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [h1]
    simp
  let U : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ :=
    Matrix.fromBlocks 1 (G'.submatrix Sum.inl Sum.inr) 0 (G'.submatrix Sum.inr Sum.inr)
  have hprod : F' * U =
      Matrix.fromBlocks (F'.submatrix Sum.inl Sum.inl) 0 (F'.submatrix Sum.inr Sum.inl) 1 := by
    ext i j
    cases j with
    | inl j =>
      cases i with
      | inl i =>
        simp [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      | inr i =>
        simp [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | inr j =>
      have hij := congrFun (congrFun hF'G' i) (Sum.inr j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at hij
      cases i with
      | inl i =>
        simpa [U, Matrix.mul_apply, Fintype.sum_sum_type] using hij
      | inr i =>
        simpa [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hij
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, mul_one] at hdet
  exact hdet.symm

private lemma det_submatrix_equiv_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Matrix α α ℂ) (e₀ πR πC : β ≃ α) :
    (F.submatrix πR πC).det =
      ((Equiv.Perm.sign (πR.trans e₀.symm) : ℤ) : ℂ) *
        ((Equiv.Perm.sign (πC.trans e₀.symm) : ℤ) : ℂ) *
        (F.submatrix e₀ e₀).det := by
  let σR : Equiv.Perm β := πR.trans e₀.symm
  let σC : Equiv.Perm β := πC.trans e₀.symm
  have hsub : F.submatrix πR πC = ((F.submatrix e₀ e₀).submatrix σR id).submatrix id σC := by
    ext i j
    simp [σR, σC]
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  ring

private noncomputable def colEquiv {M N : ℕ} (hN : N < M) {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard N) :
    Fin (M - N) ⊕ Fin N ≃ ZMod M := by
  have : NeZero M := ⟨by omega⟩
  have hEc : Finset.range M \ E ∈ (Finset.range M).powersetCard (M - N) := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]
  let f : Fin (M - N) ⊕ Fin N → ZMod M :=
    Sum.elim (sortedExp M (M - N) (Finset.range M \ E)) (sortedExp M N E)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact congrArg Sum.inl (sortedExp_inj hEc hxy)
      | inr j =>
        exfalso
        have h1 : (sortedExp M (M - N) (Finset.range M \ E) i).val ∈ Finset.range M \ E := by
          have hmem : (sortedExp M (M - N) (Finset.range M \ E) i).val ∈
              Finset.univ.image (fun k => (sortedExp M (M - N) (Finset.range M \ E) k).val) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          rwa [image_sortedExp_val hEc] at hmem
        have h2 : (sortedExp M N E j).val ∈ E := by
          have hmem : (sortedExp M N E j).val ∈
              Finset.univ.image (fun k => (sortedExp M N E k).val) :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rwa [image_sortedExp_val hE] at hmem
        have hv : (sortedExp M (M - N) (Finset.range M \ E) i).val =
            (sortedExp M N E j).val := congrArg ZMod.val hxy
        exact (Finset.mem_sdiff.mp h1).2 (hv ▸ h2)
    | inr i =>
      cases y with
      | inl j =>
        exfalso
        have h1 : (sortedExp M (M - N) (Finset.range M \ E) j).val ∈ Finset.range M \ E := by
          have hmem : (sortedExp M (M - N) (Finset.range M \ E) j).val ∈
              Finset.univ.image (fun k => (sortedExp M (M - N) (Finset.range M \ E) k).val) :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rwa [image_sortedExp_val hEc] at hmem
        have h2 : (sortedExp M N E i).val ∈ E := by
          have hmem : (sortedExp M N E i).val ∈
              Finset.univ.image (fun k => (sortedExp M N E k).val) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          rwa [image_sortedExp_val hE] at hmem
        have hv : (sortedExp M N E i).val =
            (sortedExp M (M - N) (Finset.range M \ E) j).val := congrArg ZMod.val hxy
        exact (Finset.mem_sdiff.mp h1).2 (hv ▸ h2)
      | inr j =>
        exact congrArg Sum.inr (sortedExp_inj hE hxy)
  have hcard : Fintype.card (Fin (M - N) ⊕ Fin N) = Fintype.card (ZMod M) := by
    simp [ZMod.card]; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

private noncomputable def extendInjToEquiv {M N : ℕ} (hN : N < M) {a : Fin (M - N) → ZMod M}
    (ha : Function.Injective a) : Fin (M - N) ⊕ Fin N ≃ ZMod M := by
  classical
  have : NeZero M := ⟨by omega⟩
  let S : Finset (ZMod M) := Finset.univ.image a
  have hScard : S.card = M - N := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ S).card = N := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hScard]
    omega
  let eCompl : Fin N ≃ {x : ZMod M // x ∈ Finset.univ \ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcompl_card)).symm
  let f : Fin (M - N) ⊕ Fin N → ZMod M :=
    Sum.elim a (fun j => (eCompl j).val)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (ha hxy)
      | inr j =>
        exfalso
        have h1 : a i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have h2 := (Finset.mem_sdiff.mp (eCompl j).property).2
        have hxy' : a i = (eCompl j).val := hxy
        exact h2 (hxy' ▸ h1)
    | inr i =>
      cases y with
      | inl j =>
        exfalso
        have h1 : a j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have h2 := (Finset.mem_sdiff.mp (eCompl i).property).2
        have hxy' : (eCompl i).val = a j := hxy
        exact h2 (hxy'.symm ▸ h1)
      | inr j =>
        exact congrArg Sum.inr (eCompl.injective (Subtype.ext hxy))
  have hcard : Fintype.card (Fin (M - N) ⊕ Fin N) = Fintype.card (ZMod M) := by
    simp [ZMod.card]; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

end OMA.Proof_mo_55007_R1_H3

theorem OMA.solution : OMA.R_mo_55007_R1.H3 := by
  intro M N hN hNM
  classical
  have hM : 0 < M := by omega
  have : NeZero M := ⟨hM.ne'⟩
  open OMA.Proof_mo_55007_R1_H3 in
  have hcard0 : Fintype.card (Fin (M - N) ⊕ Fin N) = Fintype.card (ZMod M) := by
    simp [ZMod.card]; omega
  let e₀ : Fin (M - N) ⊕ Fin N ≃ ZMod M := Fintype.equivOfCardEq hcard0
  let D : ℂ := ((dftMatrix M).submatrix e₀ e₀).det
  have hD_ne : D ≠ 0 := by
    have hmul : (dftMatrix M).det * (dftInvMatrix M).det = 1 := by
      rw [← Matrix.det_mul, dftMatrix_mul_inv hM, Matrix.det_one]
    have hFne : (dftMatrix M).det ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    simpa [D, Matrix.det_submatrix_equiv_self e₀] using hFne
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let s : Finset ℕ → ℂ := fun E =>
    if hE : E ∈ (Finset.range M).powersetCard N then
      (D * ((M : ℂ)⁻¹ ^ N) * ((Equiv.Perm.sign ((colEquiv hNM hE).trans e₀.symm) : ℤ) : ℂ))⁻¹
    else 1
  refine ⟨s, ?_, ?_⟩
  · intro E
    dsimp only [s]
    split_ifs with hE
    · apply inv_ne_zero
      refine mul_ne_zero (mul_ne_zero hD_ne (pow_ne_zero N (inv_ne_zero hM0))) ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign ((colEquiv hNM hE).trans e₀.symm)) with hs | hs <;>
        simp [hs]
    · exact one_ne_zero
  · intro χ
    obtain ⟨a, rfl⟩ := algHom_eq_evalAlgHom hM χ
    by_cases ha : Function.Injective a
    · let πR : Fin (M - N) ⊕ Fin N ≃ ZMod M := extendInjToEquiv hNM ha
      let b : Fin N → ZMod M := fun j => -(πR (Sum.inr j))
      let e : ℂ := ((Equiv.Perm.sign (πR.trans e₀.symm) : ℤ) : ℂ)
      refine ⟨evalAlgHom hM b, e, ?_, ?_⟩
      · rcases Int.units_eq_one_or (Equiv.Perm.sign (πR.trans e₀.symm)) with hs | hs
        · simp [e, hs]
        · simp [e, hs]; norm_num
      · intro f hf
        unfold OMA.S_mo_55007.phi
        rw [map_sum]
        have hterm : ∀ E ∈ (Finset.range M).powersetCard N,
            evalAlgHom hM a ((s E * f.coeff (OMA.S_mo_55007.sortedExp M N E)) •
              OMA.S_mo_55007.detPoly M (M - N) (Finset.range M \ E)) =
            e * (f.coeff (OMA.S_mo_55007.sortedExp M N E) *
              evalAlgHom hM b (OMA.S_mo_55007.detPoly M N E)) := by
          intro E hE
          rw [map_smul, smul_eq_mul, evalAlgHom_detPoly hM a, evalAlgHom_detPoly hM b]
          let πC := colEquiv hNM hE
          have hJac := jacobi_block_minor (dftMatrix M) (dftInvMatrix M)
            (dftMatrix_mul_inv hM) πR πC
          have hF' := det_submatrix_equiv_eq (dftMatrix M) e₀ πR πC
          have hLHS :
              (Matrix.of fun i j : Fin (M - N) =>
                rootChar M (a i * OMA.S_mo_55007.sortedExp M (M - N) (Finset.range M \ E) j)) =
              (dftMatrix M).submatrix (πR ∘ Sum.inl) (πC ∘ Sum.inl) := by
            ext i j
            simp [dftMatrix, πR, πC, extendInjToEquiv, colEquiv]
          have hRHS :
              ((dftInvMatrix M).submatrix (πC ∘ Sum.inr) (πR ∘ Sum.inr)).det =
              (M : ℂ)⁻¹ ^ N *
                (Matrix.of fun i j : Fin N =>
                  rootChar M (b i * OMA.S_mo_55007.sortedExp M N E j)).det := by
            rw [← Matrix.det_transpose]
            have hmat :
                ((dftInvMatrix M).submatrix (πC ∘ Sum.inr) (πR ∘ Sum.inr)).transpose =
                (M : ℂ)⁻¹ • (Matrix.of fun i j : Fin N =>
                  rootChar M (b i * OMA.S_mo_55007.sortedExp M N E j)) := by
              ext i j
              simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Function.comp_apply,
                dftInvMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, b, πC, colEquiv,
                Equiv.ofBijective_apply, Sum.elim_inr]
              congr 2
              ring
            rw [hmat, Matrix.det_smul, Fintype.card_fin]
          rw [hLHS, hJac, hF', hRHS]
          have hsE : s E =
              (D * ((M : ℂ)⁻¹ ^ N) * ((Equiv.Perm.sign (πC.trans e₀.symm) : ℤ) : ℂ))⁻¹ :=
            dif_pos hE
          have hnz : D * ((M : ℂ)⁻¹ ^ N) * ((Equiv.Perm.sign (πC.trans e₀.symm) : ℤ) : ℂ) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero hD_ne (pow_ne_zero N (inv_ne_zero hM0))) ?_
            rcases Int.units_eq_one_or (Equiv.Perm.sign (πC.trans e₀.symm)) with hs | hs <;>
              simp [hs]
          rw [hsE]
          change (D * (M : ℂ)⁻¹ ^ N * ↑↑(Equiv.Perm.sign (πC.trans e₀.symm)))⁻¹ *
              f.coeff (OMA.S_mo_55007.sortedExp M N E) *
              (e * ↑↑(Equiv.Perm.sign (πC.trans e₀.symm)) * D *
                ((M : ℂ)⁻¹ ^ N *
                  (Matrix.of fun i j : Fin N =>
                    rootChar M (b i * OMA.S_mo_55007.sortedExp M N E j)).det)) =
            e * (f.coeff (OMA.S_mo_55007.sortedExp M N E) *
              (Matrix.of fun i j : Fin N =>
                rootChar M (b i * OMA.S_mo_55007.sortedExp M N E j)).det)
          field_simp [hnz]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        congr 1
        conv_rhs => rw [antisym_expansion hM hf]
        rw [map_sum]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [map_smul, smul_eq_mul]
    · refine ⟨evalAlgHom hM (fun _ => 0), 0, by norm_num, ?_⟩
      intro f _
      rw [zero_mul]
      unfold OMA.S_mo_55007.phi
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro E _
      rw [map_smul, smul_eq_mul, evalAlgHom_detPoly hM a]
      unfold Function.Injective at ha
      push Not at ha
      obtain ⟨i, j, hij, hne⟩ := ha
      have hdet0 : (Matrix.of fun r c : Fin (M - N) =>
          rootChar M (a r * OMA.S_mo_55007.sortedExp M (M - N) (Finset.range M \ E) c)).det = 0 := by
        apply Matrix.det_zero_of_row_eq hne
        ext c
        simp [hij]
      rw [hdet0, mul_zero]
