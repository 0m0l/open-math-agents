import OMAReductions.R_mo_453974_R1

/-!
# Proof of `mo-453974.R1.H1`

Proves the explicit double-Schubert expansion of the fat single-column Schur polynomial
`s_{(1^{n-1})}(x₁, …, x_{n-1}; y)` times `S_{w₀^{(n)}}(x; z)` in `S_{n+1}`:
1. **Unique SSYT:** `doubleSchur (n+1) (n-1) (fun _ => 1)` has a unique semistandard Young tableau
   `T i 0 = i`, so it equals `∏ i : Fin (n - 1), (x_i + y_0)`.
2. **Divided difference algebra:** Proves `(x_i - x_{i+1}) * divDiff M i f = f - swapX M i f`,
   deducing linearity, commutation `divDiff M i (divDiff M j f) = divDiff M j (divDiff M i f)`
   for `|i - j| ≥ 2`, and the deletion law `divDiff M i ((x_i + c) * Q) = Q` when `Q` is
   symmetric in `(x_i, x_{i+1})`.
3. **Reduced-word invariance for descending distinct products:** Any permutation
   `v = (T.sort (· ≥ ·)).foldr (adjSwap (n+1) · * ·) 1` has `invLength v = T.card`, and any
   reduced word `l` for `v` is a permutation of `T.sort (· ≥ ·)` keeping `b + 1` before `b`
   whenever `b, b + 1 ∈ T`. Adjacent non-neighboring swaps `|a - c| ≥ 2` sort `l` to
   `T.sort (· ≥ ·)` without changing `doubleSchubertZ`.
4. **Sequential deletion & expansion:** Applying `divDiff` along `T.sort (· ≥ ·)` (right-to-left,
   i.e., in ascending order) deletes `(x_i + z_{n - 1 - i})` for each `i ∈ T` from
   `doubleSchubertZTop (n + 1)`. Writing `x_i + y_0 = (y_0 - z_{n - 1 - i}) + (x_i + z_{n - 1 - i})`
   and expanding by `Finset.prod_add` gives the exact identity.
-/

namespace OMA.P_mo_453974_R1_H1

open OMA.S_mo_453974
open scoped BigOperators

/-! ### Part 1: Divided difference characterization and algebra -/

private def swapVarEquiv (M : ℕ) (i : Fin (M - 1)) : Var M ≃ Var M :=
  Equiv.sumCongr (adjSwap M i) (Equiv.refl _)

private noncomputable def swapX (M : ℕ) (i : Fin (M - 1)) :
    MvPolynomial (Var M) ℤ →ₐ[ℤ] MvPolynomial (Var M) ℤ :=
  MvPolynomial.rename (swapVarEquiv M i)

private lemma swapX_X_inl (M : ℕ) (i : Fin (M - 1)) (k : Fin M) :
    swapX M i (MvPolynomial.X (Sum.inl k)) = MvPolynomial.X (Sum.inl (adjSwap M i k)) := by
  simp [swapX, swapVarEquiv]

private lemma swapX_X_inr (M : ℕ) (i : Fin (M - 1)) (v : Fin M ⊕ Fin M) :
    swapX M i (MvPolynomial.X (Sum.inr v)) = MvPolynomial.X (Sum.inr v) := by
  simp [swapX, swapVarEquiv]

private lemma leftIdx_ne_rightIdx {M : ℕ} (i : Fin (M - 1)) : leftIdx i ≠ rightIdx i := by
  intro h
  have := congrArg Fin.val h
  simp [leftIdx, rightIdx] at this

private lemma swapX_monomial (M : ℕ) (i : Fin (M - 1)) (e : Var M →₀ ℕ) (c : ℤ) :
    swapX M i (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (Finsupp.equivMapDomain (swapVarEquiv M i) e) c := by
  simp [swapX, MvPolynomial.rename_monomial, Finsupp.equivMapDomain_eq_mapDomain]

private lemma geom_diff_mul {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    (x - y) * ∑ t ∈ Finset.range k, x ^ t * y ^ (k - 1 - t) = x ^ k - y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ t ∈ Finset.range k, x ^ t * y ^ (k - t) =
        y * ∑ t ∈ Finset.range k, x ^ t * y ^ (k - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t < k := Finset.mem_range.mp ht
      have hpow : k - t = (k - 1 - t) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [mul_add, hsplit]
    calc
      (x - y) * (y * ∑ t ∈ Finset.range k, x ^ t * y ^ (k - 1 - t)) + (x - y) * x ^ k
          = y * ((x - y) * ∑ t ∈ Finset.range k, x ^ t * y ^ (k - 1 - t)) + (x - y) * x ^ k := by
            ring
      _ = y * (x ^ k - y ^ k) + (x - y) * x ^ k := by rw [ih]
      _ = x ^ (k + 1) - y ^ (k + 1) := by ring

private lemma monomial_decomp (M : ℕ) (i : Fin (M - 1)) (e : Var M →₀ ℕ) :
    let xi : Var M := Sum.inl (leftIdx i)
    let xj : Var M := Sum.inl (rightIdx i)
    let base : Var M →₀ ℕ := (e.erase xi).erase xj
    e = base + Finsupp.single xi (e xi) + Finsupp.single xj (e xj) := by
  intro xi xj base
  have hne : xi ≠ xj := fun h => leftIdx_ne_rightIdx i (Sum.inl.inj h)
  ext v
  simp only [Finsupp.add_apply, Finsupp.single_apply, base, Finsupp.erase_apply]
  by_cases h1 : v = xi
  · subst h1; simp [hne, Ne.symm hne]
  · by_cases h2 : v = xj
    · subst h2; simp [hne]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma equivMapDomain_decomp (M : ℕ) (i : Fin (M - 1)) (e : Var M →₀ ℕ) :
    let xi : Var M := Sum.inl (leftIdx i)
    let xj : Var M := Sum.inl (rightIdx i)
    let base : Var M →₀ ℕ := (e.erase xi).erase xj
    Finsupp.equivMapDomain (swapVarEquiv M i) e =
      base + Finsupp.single xi (e xj) + Finsupp.single xj (e xi) := by
  intro xi xj base
  have hne : xi ≠ xj := fun h => leftIdx_ne_rightIdx i (Sum.inl.inj h)
  have hswap_xi : swapVarEquiv M i xi = xj := by
    simp [swapVarEquiv, adjSwap, xi, xj]
  have hswap_xj : swapVarEquiv M i xj = xi := by
    simp [swapVarEquiv, adjSwap, xi, xj]
  have hswap_symm : (swapVarEquiv M i).symm = swapVarEquiv M i := by
    ext v
    rcases v with k | v
    · simp [swapVarEquiv, adjSwap]
    · simp [swapVarEquiv]
  ext v
  rw [Finsupp.equivMapDomain_apply, hswap_symm]
  simp only [Finsupp.add_apply, Finsupp.single_apply, base, Finsupp.erase_apply]
  by_cases h1 : v = xi
  · subst h1; rw [hswap_xi]; simp [hne, Ne.symm hne]
  · by_cases h2 : v = xj
    · subst h2; rw [hswap_xj]; simp [hne]
    · have hfix : swapVarEquiv M i v = v := by
        rcases v with k | w
        · have hk1 : k ≠ leftIdx i := fun h => h1 (congrArg Sum.inl h)
          have hk2 : k ≠ rightIdx i := fun h => h2 (congrArg Sum.inl h)
          simp only [swapVarEquiv, Equiv.sumCongr_apply, Sum.map_inl, adjSwap,
            Equiv.swap_apply_of_ne_of_ne hk1 hk2]
        · simp [swapVarEquiv]
      rw [hfix]
      simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma mul_divDiffMono (M : ℕ) (i : Fin (M - 1)) (e : Var M →₀ ℕ) :
    (MvPolynomial.X (Sum.inl (leftIdx i)) - MvPolynomial.X (Sum.inl (rightIdx i))) *
        divDiffMono M i e =
      MvPolynomial.monomial e 1 - swapX M i (MvPolynomial.monomial e 1) := by
  set xi : Var M := Sum.inl (leftIdx i)
  set xj : Var M := Sum.inl (rightIdx i)
  set a := e xi
  set b := e xj
  set base : Var M →₀ ℕ := (e.erase xi).erase xj
  have he : MvPolynomial.monomial e (1 : ℤ) =
      MvPolynomial.monomial base 1 * MvPolynomial.X xi ^ a * MvPolynomial.X xj ^ b := by
    conv_lhs => rw [monomial_decomp M i e]
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, base, xi, xj, a, b]
  have hse : swapX M i (MvPolynomial.monomial e (1 : ℤ)) =
      MvPolynomial.monomial base 1 * MvPolynomial.X xi ^ b * MvPolynomial.X xj ^ a := by
    rw [swapX_monomial, equivMapDomain_decomp M i e]
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, base, xi, xj, a, b]
  rw [hse, he]
  unfold divDiffMono
  change (MvPolynomial.X xi - MvPolynomial.X xj) *
    (if a = b then 0
     else if b < a then
       ∑ t ∈ Finset.range (a - b),
         MvPolynomial.monomial (base + Finsupp.single xi (b + t) + Finsupp.single xj (a - 1 - t)) 1
     else
       - ∑ t ∈ Finset.range (b - a),
         MvPolynomial.monomial (base + Finsupp.single xi (a + t) + Finsupp.single xj (b - 1 - t)) 1) = _
  by_cases hab : a = b
  · rw [if_pos hab, mul_zero, hab, sub_self]
  · rw [if_neg hab]
    by_cases hba : b < a
    · rw [if_pos hba]
      have hsum : (∑ t ∈ Finset.range (a - b),
          MvPolynomial.monomial (base + Finsupp.single xi (b + t) + Finsupp.single xj (a - 1 - t)) (1 : ℤ)) =
          MvPolynomial.monomial base (1 : ℤ) * (MvPolynomial.X xi : MvPolynomial (Var M) ℤ) ^ b *
            (MvPolynomial.X xj : MvPolynomial (Var M) ℤ) ^ b *
            ∑ t ∈ Finset.range (a - b), (MvPolynomial.X xi : MvPolynomial (Var M) ℤ) ^ t *
              (MvPolynomial.X xj : MvPolynomial (Var M) ℤ) ^ (a - b - 1 - t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < a - b := Finset.mem_range.mp ht
        have hexp : a - 1 - t = b + (a - b - 1 - t) := by omega
        rw [hexp]
        simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
          Finsupp.single_add]
        congr 1
        abel_nf
      rw [hsum]
      have hpow_a : a = b + (a - b) := by omega
      calc
        (MvPolynomial.X xi - MvPolynomial.X xj) *
            (MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ b * MvPolynomial.X xj ^ b *
              ∑ t ∈ Finset.range (a - b), MvPolynomial.X xi ^ t * MvPolynomial.X xj ^ (a - b - 1 - t))
            = MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ b * MvPolynomial.X xj ^ b *
              ((MvPolynomial.X xi - MvPolynomial.X xj) *
                ∑ t ∈ Finset.range (a - b), MvPolynomial.X xi ^ t * MvPolynomial.X xj ^ (a - b - 1 - t)) := by
              ring
        _ = MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ b * MvPolynomial.X xj ^ b *
              (MvPolynomial.X xi ^ (a - b) - MvPolynomial.X xj ^ (a - b)) := by
              rw [geom_diff_mul]
        _ = MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ a * MvPolynomial.X xj ^ b -
              MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ b * MvPolynomial.X xj ^ a := by
              conv_rhs => rw [hpow_a]
              rw [pow_add]
              ring
    · rw [if_neg hba]
      have hab' : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
      have hsum : (∑ t ∈ Finset.range (b - a),
          MvPolynomial.monomial (base + Finsupp.single xi (a + t) + Finsupp.single xj (b - 1 - t)) (1 : ℤ)) =
          MvPolynomial.monomial base (1 : ℤ) * (MvPolynomial.X xi : MvPolynomial (Var M) ℤ) ^ a *
            (MvPolynomial.X xj : MvPolynomial (Var M) ℤ) ^ a *
            ∑ t ∈ Finset.range (b - a), (MvPolynomial.X xi : MvPolynomial (Var M) ℤ) ^ t *
              (MvPolynomial.X xj : MvPolynomial (Var M) ℤ) ^ (b - a - 1 - t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < b - a := Finset.mem_range.mp ht
        have hexp : b - 1 - t = a + (b - a - 1 - t) := by omega
        rw [hexp]
        simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
          Finsupp.single_add]
        congr 1
        abel_nf
      rw [hsum]
      have hpow_b : b = a + (b - a) := by omega
      calc
        (MvPolynomial.X xi - MvPolynomial.X xj) *
            -(MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ a * MvPolynomial.X xj ^ a *
              ∑ t ∈ Finset.range (b - a), MvPolynomial.X xi ^ t * MvPolynomial.X xj ^ (b - a - 1 - t))
            = -(MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ a * MvPolynomial.X xj ^ a *
              ((MvPolynomial.X xi - MvPolynomial.X xj) *
                ∑ t ∈ Finset.range (b - a), MvPolynomial.X xi ^ t * MvPolynomial.X xj ^ (b - a - 1 - t))) := by
              ring
        _ = -(MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ a * MvPolynomial.X xj ^ a *
              (MvPolynomial.X xi ^ (b - a) - MvPolynomial.X xj ^ (b - a))) := by
              rw [geom_diff_mul]
        _ = MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ a * MvPolynomial.X xj ^ b -
              MvPolynomial.monomial base (1 : ℤ) * MvPolynomial.X xi ^ b * MvPolynomial.X xj ^ a := by
              conv_rhs => rw [hpow_b]
              rw [pow_add]
              ring

private lemma mul_divDiff (M : ℕ) (i : Fin (M - 1)) (f : MvPolynomial (Var M) ℤ) :
    (MvPolynomial.X (Sum.inl (leftIdx i)) - MvPolynomial.X (Sum.inl (rightIdx i))) *
        divDiff M i f =
      f - swapX M i f := by
  unfold divDiff
  rw [Finset.mul_sum]
  have hterm : ∀ e ∈ f.support,
      (MvPolynomial.X (Sum.inl (leftIdx i)) - MvPolynomial.X (Sum.inl (rightIdx i))) *
        (MvPolynomial.coeff e f • divDiffMono M i e) =
      MvPolynomial.monomial e (MvPolynomial.coeff e f) -
        swapX M i (MvPolynomial.monomial e (MvPolynomial.coeff e f)) := by
    intro e _
    rw [Algebra.mul_smul_comm, mul_divDiffMono, smul_sub]
    congr 1
    · simp [MvPolynomial.smul_monomial]
    · rw [show MvPolynomial.monomial e (MvPolynomial.coeff e f) =
        MvPolynomial.coeff e f • MvPolynomial.monomial e (1 : ℤ) by simp [MvPolynomial.smul_monomial]]
      rw [map_zsmul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum,
    ← MvPolynomial.as_sum f]

private lemma X_sub_X_ne_zero (M : ℕ) (i : Fin (M - 1)) :
    (MvPolynomial.X (Sum.inl (leftIdx i)) - MvPolynomial.X (Sum.inl (rightIdx i)) :
      MvPolynomial (Var M) ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single (Sum.inl (leftIdx i)) 1)) h
  have hne : (Sum.inl (leftIdx i) : Var M) ≠ Sum.inl (rightIdx i) :=
    fun h' => leftIdx_ne_rightIdx i (Sum.inl.inj h')
  simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hne.symm] at h1

private lemma divDiff_eq_of_mul (M : ℕ) (i : Fin (M - 1)) (f g : MvPolynomial (Var M) ℤ)
    (h : (MvPolynomial.X (Sum.inl (leftIdx i)) - MvPolynomial.X (Sum.inl (rightIdx i))) * g =
      f - swapX M i f) :
    divDiff M i f = g := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero M i)
  rw [mul_divDiff, h]

private lemma divDiff_comm {M : ℕ} {i j : Fin (M - 1)} (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (f : MvPolynomial (Var M) ℤ) :
    divDiff M i (divDiff M j f) = divDiff M j (divDiff M i f) := by
  set di : MvPolynomial (Var M) ℤ :=
    MvPolynomial.X (Sum.inl (leftIdx i)) - MvPolynomial.X (Sum.inl (rightIdx i))
  set dj : MvPolynomial (Var M) ℤ :=
    MvPolynomial.X (Sum.inl (leftIdx j)) - MvPolynomial.X (Sum.inl (rightIdx j))
  have hdisj : leftIdx i ≠ leftIdx j ∧ leftIdx i ≠ rightIdx j ∧
      rightIdx i ≠ leftIdx j ∧ rightIdx i ≠ rightIdx j := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
      simp [leftIdx, rightIdx] at this <;> omega
  have hswap_comm : ∀ g : MvPolynomial (Var M) ℤ,
      swapX M i (swapX M j g) = swapX M j (swapX M i g) := by
    intro g
    simp only [swapX, ← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
    congr 1
    ext v
    rcases v with k | w
    · simp only [swapVarEquiv, adjSwap]
      congr 1
      by_cases h1 : k = leftIdx i
      · subst h1; simp [Equiv.swap_apply_of_ne_of_ne, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]
      · by_cases h2 : k = rightIdx i
        · subst h2; simp [Equiv.swap_apply_of_ne_of_ne, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]
        · by_cases h3 : k = leftIdx j
          · subst h3
            simp [Equiv.swap_apply_of_ne_of_ne, Ne.symm hdisj.1, Ne.symm hdisj.2.1,
              Ne.symm hdisj.2.2.1, Ne.symm hdisj.2.2.2]
          · by_cases h4 : k = rightIdx j
            · subst h4
              simp [Equiv.swap_apply_of_ne_of_ne, Ne.symm hdisj.1, Ne.symm hdisj.2.1,
                Ne.symm hdisj.2.2.1, Ne.symm hdisj.2.2.2]
            · simp only [MvPolynomial.rename_X, Function.comp_apply, Equiv.sumCongr_apply,
                Sum.map_inl, Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne h3 h4]
    · simp [swapVarEquiv]
  have hswap_i_dj : swapX M i dj = dj := by
    simp [dj, swapX_X_inl, adjSwap, Equiv.swap_apply_of_ne_of_ne,
      Ne.symm hdisj.1, Ne.symm hdisj.2.1, Ne.symm hdisj.2.2.1, Ne.symm hdisj.2.2.2]
  have hswap_j_di : swapX M j di = di := by
    simp [di, swapX_X_inl, adjSwap, Equiv.swap_apply_of_ne_of_ne,
      hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]
  apply mul_left_cancel₀ (X_sub_X_ne_zero M i)
  apply mul_left_cancel₀ (X_sub_X_ne_zero M j)
  have hLHS : dj * (di * divDiff M i (divDiff M j f)) =
      (f - swapX M j f) - swapX M i (f - swapX M j f) := by
    rw [mul_divDiff, mul_sub]
    have h1 : dj * divDiff M j f = f - swapX M j f := mul_divDiff M j f
    have h2 : dj * swapX M i (divDiff M j f) = swapX M i (f - swapX M j f) := by
      rw [← hswap_i_dj, ← map_mul, mul_divDiff]
    rw [h1, h2]
  have hRHS : dj * (di * divDiff M j (divDiff M i f)) =
      (f - swapX M i f) - swapX M j (f - swapX M i f) := by
    rw [show dj * (di * divDiff M j (divDiff M i f)) = di * (dj * divDiff M j (divDiff M i f)) by ring]
    rw [mul_divDiff, mul_sub]
    have h1 : di * divDiff M i f = f - swapX M i f := mul_divDiff M i f
    have h2 : di * swapX M j (divDiff M i f) = swapX M j (f - swapX M i f) := by
      rw [← hswap_j_di, ← map_mul, mul_divDiff]
    rw [h1, h2]
  change dj * (di * divDiff M i (divDiff M j f)) = dj * (di * divDiff M j (divDiff M i f))
  rw [hLHS, hRHS, map_sub, map_sub, hswap_comm]
  ring

private lemma divDiff_delete_linear {M : ℕ} (i : Fin (M - 1))
    (c Q : MvPolynomial (Var M) ℤ) (hc : swapX M i c = c) (hQ : swapX M i Q = Q) :
    divDiff M i ((MvPolynomial.X (Sum.inl (leftIdx i)) + c) * Q) = Q := by
  apply divDiff_eq_of_mul
  rw [map_mul, map_add, swapX_X_inl, hc, hQ]
  simp only [adjSwap, Equiv.swap_apply_left]
  ring

/-! ### Part 2: Reduced-word invariance for descending distinct products -/

private def prodWords (M : ℕ) (l : List (Fin (M - 1))) : Equiv.Perm (Fin M) :=
  l.foldr (fun i acc => adjSwap M i * acc) 1

private lemma prodWords_cons (M : ℕ) (i : Fin (M - 1)) (l : List (Fin (M - 1))) :
    prodWords M (i :: l) = adjSwap M i * prodWords M l := rfl

private lemma prodWords_append (M : ℕ) (l₁ l₂ : List (Fin (M - 1))) :
    prodWords M (l₁ ++ l₂) = prodWords M l₁ * prodWords M l₂ := by
  induction l₁ with
  | nil => simp [prodWords]
  | cons a t ih => simp [prodWords_cons, ih, mul_assoc]

private lemma adjSwap_preserves_le {M : ℕ} {i j : Fin (M - 1)} (hij : j ≠ i) (x : Fin M) :
    (adjSwap M j x).val ≤ i.val ↔ x.val ≤ i.val := by
  have hval : j.val ≠ i.val := fun h => hij (Fin.ext h)
  by_cases h1 : x = leftIdx j
  · subst h1
    simp only [adjSwap, Equiv.swap_apply_left, leftIdx, rightIdx]
    omega
  · by_cases h2 : x = rightIdx j
    · subst h2
      simp only [adjSwap, Equiv.swap_apply_right, leftIdx, rightIdx]
      omega
    · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma prodWords_preserves_le {M : ℕ} {i : Fin (M - 1)} {l : List (Fin (M - 1))}
    (hi : i ∉ l) (x : Fin M) :
    (prodWords M l x).val ≤ i.val ↔ x.val ≤ i.val := by
  induction l generalizing x with
  | nil => simp [prodWords]
  | cons a t ih =>
    have ha : a ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    have ht : i ∉ t := fun h => hi (List.mem_cons_of_mem a h)
    rw [prodWords_cons, Equiv.Perm.mul_apply, adjSwap_preserves_le ha, ih ht]

private lemma prodWords_fixes_mid {M : ℕ} {b : Fin (M - 1)} {b' : Fin (M - 1)}
    (hb : b'.val = b.val + 1) {l : List (Fin (M - 1))} (h1 : b ∉ l) (h2 : b' ∉ l) :
    prodWords M l (rightIdx b) = rightIdx b := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha1 : a ≠ b := fun h => h1 (h ▸ List.mem_cons_self)
    have ha2 : a ≠ b' := fun h => h2 (h ▸ List.mem_cons_self)
    have ht1 : b ∉ t := fun h => h1 (List.mem_cons_of_mem a h)
    have ht2 : b' ∉ t := fun h => h2 (List.mem_cons_of_mem a h)
    rw [prodWords_cons, Equiv.Perm.mul_apply, ih ht1 ht2]
    have hne1 : rightIdx b ≠ leftIdx a := by
      intro h; have := congrArg Fin.val h; simp [leftIdx, rightIdx] at this
      exact ha2 (Fin.ext (by omega))
    have hne2 : rightIdx b ≠ rightIdx a := by
      intro h; have := congrArg Fin.val h; simp [rightIdx] at this
      exact ha1 (Fin.ext (by omega))
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private lemma invLength_adjSwap_mul {M : ℕ} (i : Fin (M - 1)) (σ : Equiv.Perm (Fin M))
    (h : σ.symm (leftIdx i) < σ.symm (rightIdx i)) :
    invLength (adjSwap M i * σ) = invLength σ + 1 := by
  classical
  let A := (Finset.univ : Finset (Fin M × Fin M)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
  let B := (Finset.univ : Finset (Fin M × Fin M)).filter fun p =>
    p.1 < p.2 ∧ (adjSwap M i * σ) p.2 < (adjSwap M i * σ) p.1
  let p₀ : Fin M × Fin M := (σ.symm (leftIdx i), σ.symm (rightIdx i))
  have hp₀_notA : p₀ ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, p₀, Equiv.apply_symm_apply]
    intro ⟨_, hlt⟩
    have : (rightIdx i).val < (leftIdx i).val := hlt
    simp [leftIdx, rightIdx] at this
  have hBeq : B = insert p₀ A := by
    ext ⟨u, v⟩
    simp only [B, A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.Perm.mul_apply]
    by_cases huv : u < v
    · simp only [huv, true_and]
      have hne_uv : σ u ≠ σ v := fun heq => huv.ne (σ.injective heq)
      by_cases hu1 : σ u = leftIdx i
      · by_cases hv2 : σ v = rightIdx i
        · have hu_eq : u = σ.symm (leftIdx i) := by rw [← hu1, Equiv.symm_apply_apply]
          have hv_eq : v = σ.symm (rightIdx i) := by rw [← hv2, Equiv.symm_apply_apply]
          rw [hu1, hv2]
          simp [adjSwap, leftIdx, rightIdx, p₀, hu_eq, hv_eq]
        · have hv1 : σ v ≠ leftIdx i := fun h' => hne_uv (hu1.trans h'.symm)
          have hfix : adjSwap M i (σ v) = σ v := Equiv.swap_apply_of_ne_of_ne hv1 hv2
          rw [hu1, hfix]
          have hnotp0 : (u, v) ≠ p₀ := fun h' => by
            have hv_eq : v = p₀.2 := congrArg Prod.snd h'
            exact hv2 (by rw [hv_eq]; simp [p₀])
          simp only [hnotp0, false_or, adjSwap, Equiv.swap_apply_left]
          have hv_val : (σ v).val ≠ i.val ∧ (σ v).val ≠ i.val + 1 :=
            ⟨fun h' => hv1 (Fin.ext h'), fun h' => hv2 (Fin.ext h')⟩
          change (σ v).val < i.val + 1 ↔ (σ v).val < i.val
          omega
      · by_cases hu2 : σ u = rightIdx i
        · by_cases hv1 : σ v = leftIdx i
          · exfalso
            have hu_eq : u = σ.symm (rightIdx i) := by rw [← hu2, Equiv.symm_apply_apply]
            have hv_eq : v = σ.symm (leftIdx i) := by rw [← hv1, Equiv.symm_apply_apply]
            rw [hu_eq, hv_eq] at huv
            exact not_lt_of_gt h huv
          · have hv2 : σ v ≠ rightIdx i := fun h' => hne_uv (hu2.trans h'.symm)
            have hfix : adjSwap M i (σ v) = σ v := Equiv.swap_apply_of_ne_of_ne hv1 hv2
            rw [hu2, hfix]
            have hnotp0 : (u, v) ≠ p₀ := fun h' => by
              have hu_eq : u = p₀.1 := congrArg Prod.fst h'
              exact hu1 (by rw [hu_eq]; simp [p₀])
            simp only [hnotp0, false_or, adjSwap, Equiv.swap_apply_right]
            have hv_val : (σ v).val ≠ i.val ∧ (σ v).val ≠ i.val + 1 :=
              ⟨fun h' => hv1 (Fin.ext h'), fun h' => hv2 (Fin.ext h')⟩
            change (σ v).val < i.val ↔ (σ v).val < i.val + 1
            omega
        · have hfix_u : adjSwap M i (σ u) = σ u := Equiv.swap_apply_of_ne_of_ne hu1 hu2
          have hnotp0 : (u, v) ≠ p₀ := fun h' => by
            have hu_eq : u = p₀.1 := congrArg Prod.fst h'
            exact hu1 (by rw [hu_eq]; simp [p₀])
          simp only [hnotp0, false_or, hfix_u]
          have hu_val : (σ u).val ≠ i.val ∧ (σ u).val ≠ i.val + 1 :=
            ⟨fun h' => hu1 (Fin.ext h'), fun h' => hu2 (Fin.ext h')⟩
          by_cases hv1 : σ v = leftIdx i
          · rw [hv1]; simp only [adjSwap, Equiv.swap_apply_left]
            change i.val + 1 < (σ u).val ↔ i.val < (σ u).val
            omega
          · by_cases hv2 : σ v = rightIdx i
            · rw [hv2]; simp only [adjSwap, Equiv.swap_apply_right]
              change i.val < (σ u).val ↔ i.val + 1 < (σ u).val
              omega
            · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
    · constructor
      · intro h'
        exact absurd h'.1 huv
      · rintro (heq | h')
        · have h1 : u = p₀.1 := congrArg Prod.fst heq
          have h2 : v = p₀.2 := congrArg Prod.snd heq
          rw [h1, h2] at huv
          exact absurd h huv
        · exact absurd h'.1 huv
  change B.card = A.card + 1
  rw [hBeq, Finset.card_insert_of_notMem hp₀_notA]

private lemma invLength_prodWords_of_nodup {M : ℕ} {l : List (Fin (M - 1))} (hl : l.Nodup) :
    invLength (prodWords M l) = l.length := by
  induction l with
  | nil =>
    unfold invLength
    rw [List.length_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    simp only [prodWords, List.foldr_nil, Equiv.Perm.coe_one, id_eq] at h
    exact not_lt_of_gt h.1 h.2
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [prodWords_cons, invLength_adjSwap_mul a (prodWords M t)]
    · rw [ih hl.2]; simp
    · have hle : ((prodWords M t).symm (leftIdx a)).val ≤ a.val := by
        rw [← prodWords_preserves_le hl.1, Equiv.apply_symm_apply]
        exact le_rfl
      have hgt : ¬ ((prodWords M t).symm (rightIdx a)).val ≤ a.val := by
        rw [← prodWords_preserves_le hl.1, Equiv.apply_symm_apply]
        simp [rightIdx]
      change ((prodWords M t).symm (leftIdx a)).val < ((prodWords M t).symm (rightIdx a)).val
      omega

private lemma mem_of_prodWords_eq_sort_desc {M : ℕ} (T : Finset (Fin (M - 1)))
    {l : List (Fin (M - 1))} (heq : prodWords M l = prodWords M (T.sort (· ≥ ·)))
    {b : Fin (M - 1)} (hb : b ∈ T) : b ∈ l := by
  by_contra hnot
  have hb_sort : b ∈ T.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hb
  obtain ⟨hi, lo, hsplit⟩ := List.append_of_mem hb_sort
  have hpair : (T.sort (· ≥ ·)).Pairwise (· ≥ ·) := T.pairwise_sort (· ≥ ·)
  have hnodup : (T.sort (· ≥ ·)).Nodup := T.sort_nodup (· ≥ ·)
  rw [hsplit] at hpair hnodup
  have hhi_gt : ∀ a ∈ hi, b < a := by
    intro a ha
    have hge : a ≥ b := (List.pairwise_append.mp hpair).2.2 a ha b List.mem_cons_self
    have hne : a ≠ b := by
      intro h; subst h
      exact (List.nodup_append.mp hnodup).2.2 a ha a List.mem_cons_self rfl
    exact lt_of_le_of_ne hge (Ne.symm hne)
  have hlo_lt : ∀ a ∈ lo, a < b := by
    intro a ha
    have hge : b ≥ a := (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 a ha
    have hne : a ≠ b := by
      intro h; subst h
      exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 ha
    exact lt_of_le_of_ne hge hne
  let x : Fin M := (prodWords M lo).symm (leftIdx b)
  have hx_le : x.val ≤ b.val := by
    rw [← prodWords_preserves_le (fun h => (hlo_lt b h).ne rfl)]
    simp [x, leftIdx]
  have hvx_gt : b.val < (prodWords M (T.sort (· ≥ ·)) x).val := by
    rw [hsplit, prodWords_append, prodWords_cons]
    simp only [Equiv.Perm.mul_apply, x, Equiv.apply_symm_apply, adjSwap, Equiv.swap_apply_left]
    have hnot_hi : b ∉ hi := fun h => (hhi_gt b h).ne rfl
    have hgt : ¬ (prodWords M hi (rightIdx b)).val ≤ b.val := by
      rw [prodWords_preserves_le hnot_hi]
      simp [rightIdx]
    omega
  have hvx_le : (prodWords M l x).val ≤ b.val :=
    (prodWords_preserves_le hnot x).mpr hx_le
  rw [heq] at hvx_le
  omega

private lemma order_adj_of_prodWords_eq_sort_desc {M : ℕ} (T : Finset (Fin (M - 1)))
    {l : List (Fin (M - 1))} (hl_nodup : l.Nodup)
    (heq : prodWords M l = prodWords M (T.sort (· ≥ ·)))
    {b b' : Fin (M - 1)} (hbb' : b'.val = b.val + 1)
    {p₁ p₂ p₃ : List (Fin (M - 1))} (hl : l = p₁ ++ b :: p₂ ++ b' :: p₃) : False := by
  -- Show prodWords M (T.sort (· ≥ ·)) maps {x ≥ b + 2} into {y ≥ b + 1}
  have hb_T : b ∈ T := by
    have hb_l : b ∈ l := by rw [hl]; simp
    have hlen : l.length = T.card := by
      have h1 := invLength_prodWords_of_nodup hl_nodup
      have h2 := invLength_prodWords_of_nodup (T.sort_nodup (· ≥ ·))
      rw [heq, h2, Finset.length_sort] at h1
      exact h1.symm
    have hsub : T ⊆ l.toFinset := fun a ha =>
      List.mem_toFinset.mpr (mem_of_prodWords_eq_sort_desc T heq ha)
    have hcard_eq : T.card = l.toFinset.card :=
      le_antisymm (Finset.card_le_card hsub) (by rw [List.toFinset_card_of_nodup hl_nodup, hlen])
    have heq_set : T = l.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    rw [heq_set]
    exact List.mem_toFinset.mpr hb_l
  have hb'_T : b' ∈ T := by
    have hb'_l : b' ∈ l := by rw [hl]; simp
    have hlen : l.length = T.card := by
      have h1 := invLength_prodWords_of_nodup hl_nodup
      have h2 := invLength_prodWords_of_nodup (T.sort_nodup (· ≥ ·))
      rw [heq, h2, Finset.length_sort] at h1
      exact h1.symm
    have hsub : T ⊆ l.toFinset := fun a ha =>
      List.mem_toFinset.mpr (mem_of_prodWords_eq_sort_desc T heq ha)
    have hcard_eq : T.card = l.toFinset.card :=
      le_antisymm (Finset.card_le_card hsub) (by rw [List.toFinset_card_of_nodup hl_nodup, hlen])
    have heq_set : T = l.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    rw [heq_set]
    exact List.mem_toFinset.mpr hb'_l
  -- In T.sort (· ≥ ·), b' appears before b
  have hsort_ge : ∀ x : Fin M, b.val + 2 ≤ x.val →
      b.val + 1 ≤ (prodWords M (T.sort (· ≥ ·)) x).val := by
    intro x hx
    obtain ⟨hi, mid_lo, hsplit1⟩ := List.append_of_mem ((Finset.mem_sort (· ≥ ·)).mpr hb'_T)
    have hpair := T.pairwise_sort (· ≥ ·)
    have hnodup := T.sort_nodup (· ≥ ·)
    rw [hsplit1] at hpair hnodup
    have hhi_gt : ∀ a ∈ hi, b' < a := by
      intro a ha
      have hge := (List.pairwise_append.mp hpair).2.2 a ha b' List.mem_cons_self
      have hne : a ≠ b' := fun h => by
        subst h; exact (List.nodup_append.mp hnodup).2.2 a ha a List.mem_cons_self rfl
      exact lt_of_le_of_ne hge (Ne.symm hne)
    have hml_lt : ∀ a ∈ mid_lo, a < b' := by
      intro a ha
      have hge := (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 a ha
      have hne : a ≠ b' := fun h => by
        subst h; exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 ha
      exact lt_of_le_of_ne hge hne
    rw [hsplit1, prodWords_append, prodWords_cons]
    simp only [Equiv.Perm.mul_apply]
    -- mid_lo only has elements < b', so it fixes x (since x.val ≥ b.val + 2 = b'.val + 1)
    have hml_not_b' : b' ∉ mid_lo := fun h => (hml_lt b' h).ne rfl
    have hy1_ge : b'.val + 1 ≤ (prodWords M mid_lo x).val := by
      by_contra hlt
      have hle : (prodWords M mid_lo x).val ≤ b'.val := by omega
      have hxle := (prodWords_preserves_le hml_not_b' x).mp hle
      omega
    -- adjSwap b' sends anything ≥ b'+1 to ≥ b' (i.e. ≥ b+1)
    have hy2_ge : b.val + 1 ≤ (adjSwap M b' (prodWords M mid_lo x)).val := by
      set y := prodWords M mid_lo x
      by_cases h1 : y = rightIdx b'
      · rw [h1]; simp [adjSwap, leftIdx, hbb']
      · have h2 : y ≠ leftIdx b' := by
          intro heq'; have := congrArg Fin.val heq'; simp [leftIdx] at this; omega
        rw [adjSwap, Equiv.swap_apply_of_ne_of_ne h2 h1]
        omega
    -- hi only has elements > b', so b ∉ hi
    have hhi_not_b : b ∉ hi := fun h => by
      have hlt : b' < b := hhi_gt b h
      change b'.val < b.val at hlt
      omega
    by_contra hlt
    have hle : (prodWords M hi (adjSwap M b' (prodWords M mid_lo x))).val ≤ b.val := by omega
    have := (prodWords_preserves_le hhi_not_b _).mp hle
    omega
  -- On the other hand, in l = (p₁ ++ b :: p₂) ++ b' :: p₃, find x ≥ b + 2 mapped to ≤ b!
  rw [hl] at hl_nodup
  have h12 := List.nodup_append.mp hl_nodup
  have hleft := List.nodup_append.mp h12.1
  have hb_cons := List.nodup_cons.mp hleft.2.1
  have hb'_cons := List.nodup_cons.mp h12.2.1
  have hnot_p1_b : b ∉ p₁ := fun h => hleft.2.2 b h b List.mem_cons_self rfl
  have hnot_p2_b : b ∉ p₂ := hb_cons.1
  have hnot_p2_b' : b' ∉ p₂ := fun h =>
    h12.2.2 b' (List.mem_append_right p₁ (List.mem_cons_of_mem b h)) b' List.mem_cons_self rfl
  have hnot_p3_b' : b' ∉ p₃ := hb'_cons.1
  let x : Fin M := (prodWords M p₃).symm (rightIdx b')
  have hx_ge : b.val + 2 ≤ x.val := by
    by_contra hlt
    have hle : x.val ≤ b'.val := by omega
    have := (prodWords_preserves_le hnot_p3_b' x).mpr hle
    simp only [x, Equiv.apply_symm_apply, rightIdx] at this
    omega
  have hvl_le : (prodWords M l x).val ≤ b.val := by
    rw [hl, prodWords_append, prodWords_append, prodWords_cons, prodWords_cons]
    simp only [Equiv.Perm.mul_apply, x, Equiv.apply_symm_apply, adjSwap, Equiv.swap_apply_right]
    have hlb' : leftIdx b' = rightIdx b := Fin.ext hbb'
    rw [hlb', prodWords_fixes_mid hbb' hnot_p2_b hnot_p2_b']
    simp only [Equiv.swap_apply_right]
    exact (prodWords_preserves_le hnot_p1_b (leftIdx b)).mpr (by simp [leftIdx])
  rw [heq] at hvl_le
  have := hsort_ge x hx_ge
  omega

private lemma swap_fin_lt {N k : ℕ} (hk1 : k + 1 < N) (i j : Fin N) (hij : i < j)
    (hne : ¬ (i.val = k ∧ j.val = k + 1)) :
    Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk1⟩ i <
      Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk1⟩ j := by
  let a : Fin N := ⟨k, by omega⟩
  let b : Fin N := ⟨k + 1, hk1⟩
  have hij' : i.val < j.val := hij
  change (Equiv.swap a b i).val < (Equiv.swap a b j).val
  by_cases hi1 : i = a
  · have hj1 : j ≠ a := fun h => by rw [hi1, h] at hij; exact lt_irrefl _ hij
    have hj2 : j ≠ b := fun h => hne ⟨congrArg Fin.val hi1, congrArg Fin.val h⟩
    rw [hi1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have h1 : i.val = k := congrArg Fin.val hi1
    have h2 : j.val ≠ k + 1 := fun h => hj2 (Fin.ext h)
    dsimp [b]; omega
  · by_cases hi2 : i = b
    · have hj1 : j ≠ a := fun h => by
        have h1 : i.val = k + 1 := congrArg Fin.val hi2
        have h2 : j.val = k := congrArg Fin.val h
        omega
      have hj2 : j ≠ b := fun h => by rw [hi2, h] at hij; exact lt_irrefl _ hij
      rw [hi2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have h1 : i.val = k + 1 := congrArg Fin.val hi2
      dsimp [a]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      have hiv1 : i.val ≠ k := fun h => hi1 (Fin.ext h)
      have hiv2 : i.val ≠ k + 1 := fun h => hi2 (Fin.ext h)
      by_cases hj1 : j = a
      · rw [hj1, Equiv.swap_apply_left]
        have h2 : j.val = k := congrArg Fin.val hj1
        dsimp [b]; omega
      · by_cases hj2 : j = b
        · rw [hj2, Equiv.swap_apply_right]
          have h2 : j.val = k + 1 := congrArg Fin.val hj2
          dsimp [a]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hij'

private lemma doubleSchubertZ_eq_sort_desc {M : ℕ} (T : Finset (Fin (M - 1)))
    (l : List (Fin (M - 1)))
    (hred : IsReducedWord M l (prodWords M (T.sort (· ≥ ·)))) :
    doubleSchubertZ M l = doubleSchubertZ M (T.sort (· ≥ ·)) := by
  have hlen : l.length = T.card := by
    rw [hred.1, invLength_prodWords_of_nodup (T.sort_nodup (· ≥ ·)), Finset.length_sort]
  have hsub : T ⊆ l.toFinset := fun a ha =>
    List.mem_toFinset.mpr (mem_of_prodWords_eq_sort_desc T hred.2 ha)
  have hcard_le : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hcard_eq : l.toFinset.card = l.length :=
    le_antisymm hcard_le (hlen ▸ Finset.card_le_card hsub)
  have hdedup : l.dedup = l :=
    l.dedup_sublist.eq_of_length (by rw [← List.card_toFinset, hcard_eq])
  have hl_nodup : l.Nodup := hdedup ▸ List.nodup_dedup l
  have hl_set : l.toFinset = T :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hlen])).symm
  let ascCount : List (Fin (M - 1)) → ℕ := fun xs =>
    ((Finset.univ : Finset (Fin xs.length × Fin xs.length)).filter
      fun p => p.1 < p.2 ∧ xs[p.1.val] < xs[p.2.val]).card
  suffices hgen : ∀ (k : ℕ) (xs : List (Fin (M - 1))),
      ascCount xs = k → xs.Nodup → xs.toFinset = T →
      (∀ (b b' : Fin (M - 1)), b'.val = b.val + 1 →
        ∀ p₁ p₂ p₃, xs ≠ p₁ ++ b :: p₂ ++ b' :: p₃) →
      doubleSchubertZ M xs = doubleSchubertZ M (T.sort (· ≥ ·)) by
    exact hgen (ascCount l) l rfl hl_nodup hl_set fun b b' hbb' p₁ p₂ p₃ heq =>
      order_adj_of_prodWords_eq_sort_desc T hl_nodup hred.2 hbb' heq
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro xs hk hnodup hset hord
    by_cases hsorted : xs.Pairwise (· ≥ ·)
    · have hxs_eq : xs = T.sort (· ≥ ·) := by
        have hperm : xs.Perm (T.sort (· ≥ ·)) := by
          rw [List.perm_ext_iff_of_nodup hnodup (T.sort_nodup (· ≥ ·))]
          intro a
          rw [← List.mem_toFinset, hset, Finset.mem_sort]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
          hsorted (T.pairwise_sort (· ≥ ·))
      rw [hxs_eq]
    · have hadj : ∃ p a c q, xs = p ++ a :: c :: q ∧ a < c := by
        clear hk hnodup hset hord
        induction xs with
        | nil => exact absurd List.Pairwise.nil hsorted
        | cons x rest ihr =>
          cases rest with
          | nil => exact absurd (by simp) hsorted
          | cons y tl =>
            by_cases hxy : x < y
            · exact ⟨[], x, y, tl, rfl, hxy⟩
            · have hyx : y ≤ x := not_lt.mp hxy
              by_cases htail : (y :: tl).Pairwise (· ≥ ·)
              · exfalso
                apply hsorted
                refine List.pairwise_cons.mpr ⟨?_, htail⟩
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hztl
                · exact hyx
                · exact le_trans ((List.pairwise_cons.mp htail).1 z hztl) hyx
              · obtain ⟨p, a, c, q, hpq, hac⟩ := ihr htail
                exact ⟨x :: p, a, c, q, by simp [hpq], hac⟩
      obtain ⟨p, a, c, q, rfl, hac⟩ := hadj
      have hfar : a.val + 1 < c.val := by
        by_contra hnot
        have hce : c.val = a.val + 1 := by
          have : a.val < c.val := hac
          omega
        exact hord a c hce p [] q (by simp)
      let xs' := p ++ c :: a :: q
      have hschub_eq : doubleSchubertZ M (p ++ a :: c :: q) = doubleSchubertZ M xs' := by
        simp only [doubleSchubertZ, xs', List.foldr_append, List.foldr_cons]
        rw [divDiff_comm (Or.inl hfar)]
      rw [hschub_eq]
      have hperm : xs'.Perm (p ++ a :: c :: q) :=
        List.Perm.append_left p (List.Perm.swap a c q)
      have hnodup' : xs'.Nodup := hperm.nodup_iff.mpr hnodup
      have hset' : xs'.toFinset = T := by
        rw [← hset]
        ext z
        simp only [List.mem_toFinset]
        exact hperm.mem_iff
      have hp1_lt : p.length + 1 < xs'.length := by simp [xs']
      have hxs_len : (p ++ a :: c :: q).length = xs'.length := by simp [xs']
      let sw : Equiv.Perm (Fin xs'.length) :=
        Equiv.swap ⟨p.length, by omega⟩ ⟨p.length + 1, hp1_lt⟩
      let eIdx : Fin xs'.length ≃ Fin (p ++ a :: c :: q).length :=
        sw.trans (finCongr hxs_len.symm)
      have hget : ∀ idx : Fin xs'.length,
          (p ++ a :: c :: q)[(eIdx idx).val] = xs'[idx.val] := by
        intro idx
        change (p ++ a :: c :: q)[(sw idx).val]'(by omega) = xs'[idx.val]
        by_cases h1 : idx = ⟨p.length, by omega⟩
        · subst h1
          simp [sw, xs', List.getElem_append_right]
        · by_cases h2 : idx = ⟨p.length + 1, hp1_lt⟩
          · subst h2
            simp [sw, xs', List.getElem_append_right]
          · have hsw_val : (sw idx).val = idx.val :=
              congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h1 h2)
            simp only [hsw_val]
            have hv1 : idx.val ≠ p.length := fun h => h1 (Fin.ext h)
            have hv2 : idx.val ≠ p.length + 1 := fun h => h2 (Fin.ext h)
            by_cases hlt : idx.val < p.length
            · simp [xs', List.getElem_append_left hlt]
            · have h1' : p.length ≤ idx.val := by omega
              simp only [xs', List.getElem_append_right h1']
              rcases Nat.exists_eq_add_of_le (show 2 ≤ idx.val - p.length by omega) with ⟨d, hd⟩
              simp only [hd, add_comm 2 d, List.getElem_cons_succ]
      have hord' : ∀ (b b' : Fin (M - 1)), b'.val = b.val + 1 →
          ∀ q₁ q₂ q₃, xs' ≠ q₁ ++ b :: q₂ ++ b' :: q₃ := by
        intro b b' hbb' q₁ q₂ q₃ hEq
        have hidx_lt : ∀ (ys : List (Fin (M - 1))) (r₁ r₂ r₃ : List (Fin (M - 1))),
            ys = r₁ ++ b :: r₂ ++ b' :: r₃ →
            ∃ i j : Fin ys.length, i < j ∧ ys[i.val] = b ∧ ys[j.val] = b' := by
          intro ys r₁ r₂ r₃ hys
          subst hys
          have h1 : r₁.length < (r₁ ++ b :: r₂ ++ b' :: r₃).length := by simp
          have h2 : r₁.length + 1 + r₂.length < (r₁ ++ b :: r₂ ++ b' :: r₃).length := by
            simp only [List.length_append, List.length_cons]; omega
          refine ⟨⟨r₁.length, h1⟩, ⟨r₁.length + 1 + r₂.length, h2⟩, ?_, ?_, ?_⟩
          · change r₁.length < r₁.length + 1 + r₂.length; omega
          · simp only [List.append_assoc, List.cons_append]
            rw [List.getElem_append_right le_rfl]
            simp
          · simp only [List.append_assoc, List.cons_append]
            rw [List.getElem_append_right (by omega)]
            have hsub : r₁.length + 1 + r₂.length - r₁.length = r₂.length + 1 := by omega
            simp only [hsub, List.getElem_cons_succ]
            rw [List.getElem_append_right le_rfl]
            simp
        obtain ⟨i, j, hij, hi, hj⟩ := hidx_lt xs' q₁ q₂ q₃ hEq
        have hnot_sw : ¬ (i.val = p.length ∧ j.val = p.length + 1) := by
          rintro ⟨h1, h2⟩
          have hi' : xs'[i.val] = c := by simp [xs', h1]
          have hj' : xs'[j.val] = a := by simp [xs', h2, List.getElem_append_right]
          rw [hi] at hi'; rw [hj] at hj'
          subst hi'; subst hj'
          omega
        have hsw_lt : sw i < sw j := swap_fin_lt hp1_lt i j hij hnot_sw
        let xs0 := p ++ a :: c :: q
        let ii : ℕ := (eIdx i).val
        let jj : ℕ := (eIdx j).val
        have hii : ii < xs0.length := (eIdx i).isLt
        have hjj : jj < xs0.length := (eIdx j).isLt
        have hiijj : ii < jj := hsw_lt
        have hxs0_i : xs0[ii] = b := (hget i).trans hi
        have hxs0_j : xs0[jj] = b' := (hget j).trans hj
        have hsplit_xs0 : xs0 = xs0.take ii ++ b :: (xs0.drop (ii + 1)).take (jj - ii - 1) ++
            b' :: xs0.drop (jj + 1) := by
          have h1 : xs0 = xs0.take ii ++ xs0[ii] :: xs0.drop (ii + 1) := by
            conv_lhs => rw [← List.take_append_drop ii xs0]
            rw [List.drop_eq_getElem_cons hii]
          have h2 : xs0.drop (ii + 1) = (xs0.drop (ii + 1)).take (jj - ii - 1) ++
              xs0[jj] :: xs0.drop (jj + 1) := by
            have hidx : jj - ii - 1 < (xs0.drop (ii + 1)).length := by simp; omega
            have hget_jj : (xs0.drop (ii + 1))[jj - ii - 1]'hidx = xs0[jj]'hjj := by
              rw [List.getElem_drop]; congr 1; omega
            have hdrop_jj : (xs0.drop (ii + 1)).drop (jj - ii - 1 + 1) = xs0.drop (jj + 1) := by
              rw [List.drop_drop]; congr 1; omega
            have h3 := (List.take_append_drop (jj - ii - 1) (xs0.drop (ii + 1))).symm
            rw [List.drop_eq_getElem_cons hidx, hget_jj, hdrop_jj] at h3
            exact h3
          conv_lhs => rw [h1, h2]
          simp only [hxs0_i, hxs0_j, List.cons_append, List.append_assoc]
        exact hord b b' hbb' (xs0.take ii) ((xs0.drop (ii + 1)).take (jj - ii - 1))
          (xs0.drop (jj + 1)) hsplit_xs0
      have hlt_count : ascCount xs' < k := by
        rw [← hk]
        let S₁ := (Finset.univ : Finset (Fin xs'.length × Fin xs'.length)).filter
          fun r => r.1 < r.2 ∧ xs'[r.1.val] < xs'[r.2.val]
        let S₂ := (Finset.univ : Finset (Fin (p ++ a :: c :: q).length × Fin (p ++ a :: c :: q).length)).filter
          fun r => r.1 < r.2 ∧ (p ++ a :: c :: q)[r.1.val] < (p ++ a :: c :: q)[r.2.val]
        let fMap : Fin xs'.length × Fin xs'.length →
            Fin (p ++ a :: c :: q).length × Fin (p ++ a :: c :: q).length :=
          fun r => (eIdx r.1, eIdx r.2)
        have hf_inj : Function.Injective fMap := fun r₁ r₂ h =>
          Prod.ext (eIdx.injective (congrArg Prod.fst h)) (eIdx.injective (congrArg Prod.snd h))
        have hsub_img : S₁.image fMap ⊂ S₂ := by
          rw [Finset.ssubset_iff_of_subset]
          · have hp0 : p.length < (p ++ a :: c :: q).length := by simp
            have hp1 : p.length + 1 < (p ++ a :: c :: q).length := by simp
            refine ⟨(⟨p.length, hp0⟩, ⟨p.length + 1, hp1⟩), ?_, ?_⟩
            · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by change p.length < p.length + 1; omega, ?_⟩
              simpa [List.getElem_append_right] using hac
            · intro hmem
              rw [Finset.mem_image] at hmem
              rcases hmem with ⟨⟨i, j⟩, hij_mem, hfeq⟩
              have hi_eq : sw i = ⟨p.length, by omega⟩ :=
                Fin.ext (congrArg (fun r => r.1.val) hfeq)
              have hj_eq : sw j = ⟨p.length + 1, hp1_lt⟩ :=
                Fin.ext (congrArg (fun r => r.2.val) hfeq)
              have hi_val : i.val = p.length + 1 := by
                have := congrArg sw hi_eq
                simp [sw] at this
                exact congrArg Fin.val this
              have hj_val : j.val = p.length := by
                have := congrArg sw hj_eq
                simp [sw] at this
                exact congrArg Fin.val this
              have hij_lt : i.val < j.val := (Finset.mem_filter.mp hij_mem).2.1
              omega
          · intro r hr
            rw [Finset.mem_image] at hr
            rcases hr with ⟨⟨i, j⟩, hij_mem, rfl⟩
            obtain ⟨hij_lt, hval_lt⟩ := (Finset.mem_filter.mp hij_mem).2
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, fMap]
            refine ⟨?_, by rw [hget i, hget j]; exact hval_lt⟩
            have hnot_swap : ¬ (i.val = p.length ∧ j.val = p.length + 1) := by
              rintro ⟨h1, h2⟩
              have hi' : xs'[i.val] = c := by simp [xs', h1]
              have hj' : xs'[j.val] = a := by simp [xs', h2, List.getElem_append_right]
              rw [hi', hj'] at hval_lt
              exact not_lt_of_gt hac hval_lt
            exact swap_fin_lt hp1_lt i j hij_lt hnot_swap
        calc
          ascCount xs' = S₁.card := rfl
          _ = (S₁.image fMap).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ < S₂.card := Finset.card_lt_card hsub_img
      exact ih (ascCount xs') hlt_count xs' rfl hnodup' hset' hord'

/-! ### Part 3: Sequential deletion on `doubleSchubertZTop (n + 1)` -/

private noncomputable def partialTop (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    MvPolynomial (Var (n + 1)) ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
      (fun p => p.1.val + p.2.val < n ∧
        ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧ p.1.val < k ∧ p.1.val + p.2.val + 1 = n)),
    (MvPolynomial.X (Sum.inl p.1) + MvPolynomial.X (Sum.inr (Sum.inr p.2)))

private lemma partialTop_zero (n : ℕ) (T : Finset (Fin n)) :
    partialTop n T 0 = doubleSchubertZTop (n + 1) := by
  unfold partialTop doubleSchubertZTop
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma swapX_partialTop_step (n : ℕ) (T : Finset (Fin n)) (k : Fin n) :
    let Q := ∏ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
      (fun p => p.1.val + p.2.val < n ∧
        ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧ p.1.val < k.val ∧ p.1.val + p.2.val + 1 = n) ∧
        p ≠ (leftIdx (M := n + 1) k, ⟨n - 1 - k.val, by omega⟩)),
      (MvPolynomial.X (Sum.inl p.1) + MvPolynomial.X (Sum.inr (Sum.inr p.2)))
    swapX (n + 1) k Q = Q := by
  intro Q
  dsimp only [Q]
  rw [map_prod]
  let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1.val + p.2.val < n ∧
      ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧ p.1.val < k.val ∧ p.1.val + p.2.val + 1 = n) ∧
      p ≠ (leftIdx (M := n + 1) k, ⟨n - 1 - k.val, by omega⟩))
  let σ : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) :=
    fun p => (adjSwap (n + 1) k p.1, p.2)
  have hσ_term : ∀ p ∈ S,
      swapX (n + 1) k (MvPolynomial.X (Sum.inl p.1) + MvPolynomial.X (Sum.inr (Sum.inr p.2))) =
      MvPolynomial.X (Sum.inl (σ p).1) + MvPolynomial.X (Sum.inr (Sum.inr (σ p).2)) := by
    intro p _
    rw [map_add, swapX_X_inl, swapX_X_inr]
  rw [Finset.prod_congr rfl hσ_term]
  refine Finset.prod_bij (fun p _ => σ p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨a, b⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hp ⊢
    obtain ⟨hsum, hnot, hne⟩ := hp
    by_cases ha1 : a = leftIdx (M := n + 1) k
    · subst ha1
      simp only [adjSwap, Equiv.swap_apply_left, leftIdx, rightIdx] at hsum hne ⊢
      have hb_ne : b.val ≠ n - 1 - k.val := fun hb =>
        hne (Prod.ext rfl (Fin.ext hb))
      refine ⟨by omega, ?_, ?_⟩
      · rintro ⟨_, _, hlt, _⟩; omega
      · intro h'; have := congrArg (fun p => p.1.val) h'; simp at this
    · by_cases ha2 : a = rightIdx (M := n + 1) k
      · subst ha2
        simp only [adjSwap, Equiv.swap_apply_right, leftIdx, rightIdx] at hsum hne ⊢
        refine ⟨by omega, ?_, ?_⟩
        · rintro ⟨_, _, hlt, _⟩; omega
        · intro h'; have := congrArg (fun p => p.2.val) h'; dsimp at this; omega
      · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
        exact ⟨hsum, hnot, hne⟩
  · intro p₁ _ p₂ _ h
    dsimp only [σ] at h
    exact Prod.ext ((adjSwap (n + 1) k).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · intro p hp
    refine ⟨σ p, ?_, ?_⟩
    · rcases p with ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hp ⊢
      obtain ⟨hsum, hnot, hne⟩ := hp
      by_cases ha1 : a = leftIdx (M := n + 1) k
      · subst ha1
        simp only [adjSwap, Equiv.swap_apply_left, leftIdx, rightIdx] at hsum hne ⊢
        have hb_ne : b.val ≠ n - 1 - k.val := fun hb =>
          hne (Prod.ext rfl (Fin.ext hb))
        refine ⟨by omega, ?_, ?_⟩
        · rintro ⟨_, _, hlt, _⟩; omega
        · intro h'; have := congrArg (fun q => q.1.val) h'; simp at this
      · by_cases ha2 : a = rightIdx (M := n + 1) k
        · subst ha2
          simp only [adjSwap, Equiv.swap_apply_right, leftIdx, rightIdx] at hsum hne ⊢
          refine ⟨by omega, ?_, ?_⟩
          · rintro ⟨_, _, hlt, _⟩; omega
          · intro h'; have := congrArg (fun q => q.2.val) h'; dsimp at this; omega
        · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
          exact ⟨hsum, hnot, hne⟩
    · simp [σ, adjSwap]

private lemma divDiff_partialTop_mem (n : ℕ) (T : Finset (Fin n)) (k : Fin n) (hk : k ∈ T) :
    divDiff (n + 1) k (partialTop n T k.val) = partialTop n T (k.val + 1) := by
  let p₀ : Fin (n + 1) × Fin (n + 1) := (leftIdx (M := n + 1) k, ⟨n - 1 - k.val, by omega⟩)
  let S₁ := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1.val + p.2.val < n ∧
      ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧ p.1.val < k.val ∧ p.1.val + p.2.val + 1 = n))
  let S₂ := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1.val + p.2.val < n ∧
      ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧ p.1.val < k.val + 1 ∧ p.1.val + p.2.val + 1 = n))
  have hp₀_S₁ : p₀ ∈ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, p₀, leftIdx]
    refine ⟨by omega, ?_⟩
    rintro ⟨_, _, hlt, _⟩; omega
  have hS₂_eq : S₂ = S₁.erase p₀ := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hsum, hnot⟩
      refine ⟨?_, hsum, ?_⟩
      · intro hEq
        apply hnot
        have ha_val : a.val = k.val := by
          simpa [p₀, leftIdx] using congrArg (fun p => p.1.val) hEq
        have hb_val : b.val = n - 1 - k.val := by
          simpa [p₀] using congrArg (fun p => p.2.val) hEq
        refine ⟨by omega, ?_, by omega, by omega⟩
        convert hk using 1
        exact Fin.ext ha_val
      · rintro ⟨h, hmem, hlt, heq⟩
        exact hnot ⟨h, hmem, by omega, heq⟩
    · rintro ⟨hne, hsum, hnot⟩
      refine ⟨hsum, ?_⟩
      rintro ⟨h, hmem, hlt, heq⟩
      by_cases hak : a.val = k.val
      · exact hne (Prod.ext (Fin.ext (by dsimp [p₀, leftIdx]; omega))
          (Fin.ext (by dsimp [p₀]; omega)))
      · exact hnot ⟨h, hmem, by omega, heq⟩
  have hQ_eq : partialTop n T (k.val + 1) =
      ∏ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        (fun p => p.1.val + p.2.val < n ∧
          ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧ p.1.val < k.val ∧ p.1.val + p.2.val + 1 = n) ∧
          p ≠ p₀),
        (MvPolynomial.X (Sum.inl p.1) + MvPolynomial.X (Sum.inr (Sum.inr p.2))) := by
    change ∏ p ∈ S₂, _ = _
    rw [hS₂_eq]
    congr 1
    ext p
    simp only [S₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsplit : partialTop n T k.val =
      (MvPolynomial.X (Sum.inl (leftIdx (M := n + 1) k)) +
        MvPolynomial.X (Sum.inr (Sum.inr ⟨n - 1 - k.val, by omega⟩))) *
      partialTop n T (k.val + 1) := by
    change ∏ p ∈ S₁, _ = _ * ∏ p ∈ S₂, _
    rw [hS₂_eq, ← Finset.mul_prod_erase S₁ _ hp₀_S₁]
  rw [hsplit]
  apply divDiff_delete_linear
  · exact swapX_X_inr (n + 1) k _
  · rw [hQ_eq]
    exact swapX_partialTop_step n T k

private lemma partialTop_notMem_step (n : ℕ) (T : Finset (Fin n)) (k : ℕ) (hk : k < n)
    (hnot : (⟨k, hk⟩ : Fin n) ∉ T) :
    partialTop n T (k + 1) = partialTop n T k := by
  unfold partialTop
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hsum, h⟩ <;> refine ⟨hsum, ?_⟩
  · rintro ⟨ha, hmem, hlt, heq⟩; exact h ⟨ha, hmem, by omega, heq⟩
  · rintro ⟨ha, hmem, hlt, heq⟩
    by_cases hak : a.val = k
    · exact hnot (by convert hmem using 1; exact Fin.ext hak.symm)
    · exact h ⟨ha, hmem, by omega, heq⟩

private lemma doubleSchubertZ_sort_desc (n : ℕ) (T : Finset (Fin n)) :
    doubleSchubertZ (n + 1) (T.sort (· ≥ ·)) = partialTop n T n := by
  -- Prove by induction on m ≤ n that foldr over {i ∈ T | i < m} gives partialTop n T m
  suffices h : ∀ m ≤ n,
      List.foldr (divDiff (n + 1)) (doubleSchubertZTop (n + 1))
        ((T.filter (fun i : Fin n => i.val < m)).sort (· ≥ ·)) = partialTop n T m by
    have hfull : T.filter (fun i : Fin n => i.val < n) = T := by
      ext i; simp
    simpa [doubleSchubertZ, hfull] using h n le_rfl
  intro m hm
  induction m with
  | zero =>
    have hempty : T.filter (fun i : Fin n => i.val < 0) = ∅ := by ext i; simp
    rw [hempty, Finset.sort_empty, List.foldr_nil, partialTop_zero]
  | succ m ihm =>
    let k : Fin n := ⟨m, hm⟩
    by_cases hk : k ∈ T
    · have hfilt : T.filter (fun i : Fin n => i.val < m + 1) =
          insert k (T.filter (fun i : Fin n => i.val < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert, k, Fin.ext_iff]
        constructor
        · rintro ⟨hiT, hlt⟩
          by_cases him : i.val = m
          · exact Or.inl him
          · exact Or.inr ⟨hiT, by omega⟩
        · rintro (him | ⟨hiT, hlt⟩)
          · exact ⟨by convert hk; exact Fin.ext him, by omega⟩
          · exact ⟨hiT, by omega⟩
      have hsort_cons : (insert k (T.filter (fun i : Fin n => i.val < m))).sort (· ≥ ·) =
          k :: (T.filter (fun i : Fin n => i.val < m)).sort (· ≥ ·) := by
        have hperm : (insert k (T.filter (fun i : Fin n => i.val < m))).sort (· ≥ ·) |>.Perm
            (k :: (T.filter (fun i : Fin n => i.val < m)).sort (· ≥ ·)) := by
          rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
          · intro a
            simp only [Finset.mem_sort, Finset.mem_insert, List.mem_cons]
          · rw [List.nodup_cons]
            refine ⟨?_, Finset.sort_nodup _ _⟩
            simp [Finset.mem_sort, k]
        refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
          (Finset.pairwise_sort _ _) (List.pairwise_cons.mpr ⟨?_, Finset.pairwise_sort _ _⟩)
        intro a ha
        have ha' := (Finset.mem_sort (· ≥ ·)).mp ha
        have hlt : a.val < m := (Finset.mem_filter.mp ha').2
        change a.val ≤ k.val
        exact le_of_lt hlt
      rw [hfilt, hsort_cons, List.foldr_cons, ihm (Nat.le_of_succ_le hm)]
      exact divDiff_partialTop_mem n T k hk
    · have hfilt : T.filter (fun i : Fin n => i.val < m + 1) =
          T.filter (fun i : Fin n => i.val < m) := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiT, hlt⟩
          refine ⟨hiT, ?_⟩
          by_contra hge
          have heq : i = k := Fin.ext (by dsimp [k]; omega)
          exact hk (heq ▸ hiT)
        · rintro ⟨hiT, hlt⟩; exact ⟨hiT, by omega⟩
      rw [hfilt, ihm (Nat.le_of_succ_le hm), partialTop_notMem_step n T m hm hk]

/-! ### Part 4: Unique SSYT and top-element identification -/

private lemma doubleSchur_col_eq (n : ℕ) (hn : 2 ≤ n) :
    doubleSchur (n + 1) (n - 1) (fun _ => 1) (by omega)
        (by intro; omega) =
      ∏ i : Fin (n - 1),
        (MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩) +
          MvPolynomial.X (Sum.inr (Sum.inl (0 : Fin (n + 1))))) := by
  classical
  let T₀ : (i : Fin (n - 1)) → Fin 1 → Fin (n - 1) := fun i _ => i
  have hT₀ : IsSSYT (fun _ : Fin (n - 1) => 1) T₀ := by
    refine ⟨fun _ _ _ _ => le_rfl, fun i₁ i₂ j h₁ h₂ hlt => hlt⟩
  have huniq : ∀ T : {T : (i : Fin (n - 1)) → Fin 1 → Fin (n - 1) //
      IsSSYT (fun _ : Fin (n - 1) => 1) T}, T = ⟨T₀, hT₀⟩ := by
    rintro ⟨T, _, hcol⟩
    apply Subtype.ext
    funext i j
    fin_cases j
    change T i 0 = i
    have hmono : StrictMono (fun a : Fin (n - 1) => T a 0) :=
      fun a b hab => hcol a b 0 (by simp) (by simp) hab
    have hge : ∀ a : Fin (n - 1), a.val ≤ (T a 0).val := by
      intro a
      rcases a with ⟨a, ha⟩
      induction a with
      | zero => exact Nat.zero_le _
      | succ m ihm =>
        have h1 : m ≤ (T ⟨m, by omega⟩ 0).val := ihm (by omega)
        have h2 : (T ⟨m, by omega⟩ 0).val < (T ⟨m + 1, ha⟩ 0).val :=
          hmono (show (⟨m, by omega⟩ : Fin (n - 1)) < ⟨m + 1, ha⟩ by
            change m < m + 1; omega)
        dsimp only
        omega
    have hle : ∀ a : Fin (n - 1), (T a 0).val ≤ a.val := by
      intro a
      have hdesc : ∀ d : ℕ, ∀ (a : Fin (n - 1)), (n - 1) - 1 - a.val = d → (T a 0).val ≤ a.val := by
        intro d
        induction d with
        | zero =>
          intro a ha
          have : (T a 0).val < n - 1 := (T a 0).isLt
          omega
        | succ d ihd =>
          intro a ha
          have ha_lt : a.val + 1 < n - 1 := by omega
          have h1 : (T ⟨a.val + 1, ha_lt⟩ 0).val ≤ a.val + 1 :=
            ihd ⟨a.val + 1, ha_lt⟩ (by dsimp only; omega)
          have h2 : (T a 0).val < (T ⟨a.val + 1, ha_lt⟩ 0).val :=
            hmono (show a < ⟨a.val + 1, ha_lt⟩ by change a.val < a.val + 1; omega)
          omega
      exact hdesc ((n - 1) - 1 - a.val) a rfl
    exact Fin.ext (le_antisymm (hle i) (hge i))
  unfold doubleSchur
  rw [Finset.sum_eq_single ⟨T₀, hT₀⟩]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [T₀]
  · intro T _ hne; exact absurd (huniq T) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma embed_revPerm_eq_sort_univ (n : ℕ) (hn : 2 ≤ n) :
    (embedPerm (by omega : n ≤ n + 1) (revPerm n))⁻¹ * revPerm (n + 1) =
      prodWords (n + 1) ((Finset.univ : Finset (Fin n)).sort (· ≥ ·)) := by
  -- Both send 0 ↦ n and k + 1 ↦ k (for k < n)
  have hsort_univ : ((Finset.univ : Finset (Fin n)).sort (· ≥ ·)) =
      (List.finRange n).reverse := by
    have hperm : ((Finset.univ : Finset (Fin n)).sort (· ≥ ·)).Perm (List.finRange n).reverse := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_reverse.mpr (List.nodup_finRange n))]
      intro a
      simp [Finset.mem_sort]
    refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (Finset.pairwise_sort _ _) ?_
    rw [List.pairwise_reverse]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact Fin.mk_le_mk.mpr (le_of_lt hij)
  have hprod_rev : ∀ m (hm : m ≤ n),
      ∀ x : Fin (n + 1),
        prodWords (n + 1) ((List.finRange m).reverse.map (fun i : Fin m => (⟨i.val, by omega⟩ : Fin n))) x =
          if x.val = 0 then ⟨m, by omega⟩
          else if x.val ≤ m then ⟨x.val - 1, by omega⟩
          else x := by
    intro m
    induction m with
    | zero =>
      intro _ x
      simp only [List.finRange_zero, List.reverse_nil, List.map_nil, prodWords, List.foldr_nil,
        Equiv.Perm.coe_one, id_eq]
      split_ifs with h0
      · exact Fin.ext h0
      · omega
      · rfl
    | succ m ihm =>
      intro hm x
      have hfin : (List.finRange (m + 1)).reverse =
          (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ::
            (List.finRange m).reverse.map (Fin.castSucc) := by
        rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_reverse]
        rfl
      rw [hfin, List.map_cons, List.map_map, prodWords_cons, Equiv.Perm.mul_apply]
      change adjSwap (n + 1) ⟨m, by omega⟩
        (prodWords (n + 1) ((List.finRange m).reverse.map
          (fun i : Fin m => (⟨i.val, by omega⟩ : Fin n))) x) = _
      rw [ihm (Nat.le_of_succ_le hm) x]
      by_cases hx0 : x.val = 0
      · simp only [hx0, ↓reduceIte]
        have : (⟨m, by omega⟩ : Fin (n + 1)) = leftIdx (M := n + 1) (⟨m, by omega⟩ : Fin n) := rfl
        rw [this, adjSwap, Equiv.swap_apply_left]; rfl
      · by_cases hxm : x.val ≤ m
        · simp only [hx0, hxm, ↓reduceIte, show x.val ≤ m + 1 by omega]
          have hne1 : (⟨x.val - 1, by omega⟩ : Fin (n + 1)) ≠
              leftIdx (M := n + 1) (⟨m, by omega⟩ : Fin n) := by
            intro h; have := congrArg Fin.val h; simp [leftIdx] at this; omega
          have hne2 : (⟨x.val - 1, by omega⟩ : Fin (n + 1)) ≠
              rightIdx (M := n + 1) (⟨m, by omega⟩ : Fin n) := by
            intro h; have := congrArg Fin.val h; simp [rightIdx] at this; omega
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · simp only [hx0, hxm, ↓reduceIte]
          by_cases hx1 : x.val = m + 1
          · simp only [show x.val ≤ m + 1 by omega, ↓reduceIte]
            have : x = rightIdx (M := n + 1) (⟨m, by omega⟩ : Fin n) := Fin.ext hx1
            rw [this, adjSwap, Equiv.swap_apply_right]
            exact Fin.ext (by simp [leftIdx]; omega)
          · simp only [show ¬ x.val ≤ m + 1 by omega, ↓reduceIte]
            have hne1 : x ≠ leftIdx (M := n + 1) (⟨m, by omega⟩ : Fin n) := by
              intro h; have := congrArg Fin.val h; simp [leftIdx] at this; omega
            have hne2 : x ≠ rightIdx (M := n + 1) (⟨m, by omega⟩ : Fin n) := by
              intro h; have := congrArg Fin.val h; simp [rightIdx] at this; omega
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  ext x
  rw [hsort_univ]
  have h1 := hprod_rev n le_rfl x
  have hmap_id : (List.finRange n).reverse.map (fun i : Fin n => (⟨i.val, i.isLt⟩ : Fin n)) =
      (List.finRange n).reverse := by simp
  rw [hmap_id] at h1
  rw [h1]
  simp only [Equiv.Perm.mul_apply, revPerm, Fin.revPerm_apply, embedPerm]
  change (if h : (Fin.rev x).val < n then
      (⟨((Fin.revPerm : Equiv.Perm (Fin n)).symm ⟨(Fin.rev x).val, h⟩).val, by omega⟩ : Fin (n + 1))
    else Fin.rev x).val = _
  have hrev : (Fin.rev x).val = n - x.val := by
    rw [Fin.val_rev]; omega
  by_cases hx0 : x.val = 0
  · rw [if_pos hx0]
    have hnot : ¬ (Fin.rev x).val < n := by omega
    rw [dif_neg hnot]
    dsimp only; omega
  · have hlt : (Fin.rev x).val < n := by omega
    have hle : x.val ≤ n := by omega
    rw [dif_pos hlt, if_neg hx0, if_pos hle]
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    omega

/-! ### Part 5: Main theorem (`OMA.R_mo_453974_R1.H1`) -/

private lemma partialTop_split (n : ℕ) (hn : 2 ≤ n) (s : Finset (Fin (n - 1))) :
    let T : Finset (Fin n) :=
      insert ⟨n - 1, by omega⟩ (s.image (fun i : Fin (n - 1) => (⟨i.val, by omega⟩ : Fin n)))
    partialTop n T n =
      (∏ i ∈ sᶜ, (MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩) +
        MvPolynomial.X (Sum.inr (Sum.inr ⟨n - 1 - i.val, by omega⟩)))) *
      partialTop n (Finset.univ : Finset (Fin n)) n := by
  intro T
  let S_all := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1.val + p.2.val < n ∧
      ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ (Finset.univ : Finset (Fin n)) ∧
        p.1.val < n ∧ p.1.val + p.2.val + 1 = n))
  let S_T := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1.val + p.2.val < n ∧
      ¬ (∃ h : p.1.val < n, ⟨p.1.val, h⟩ ∈ T ∧
        p.1.val < n ∧ p.1.val + p.2.val + 1 = n))
  let D : Finset (Fin (n + 1) × Fin (n + 1)) :=
    sᶜ.image fun i : Fin (n - 1) => (⟨i.val, by omega⟩, ⟨n - 1 - i.val, by omega⟩)
  have hdisj : Disjoint D S_all := by
    rw [Finset.disjoint_left]
    intro p hpD hpA
    rw [Finset.mem_image] at hpD
    rcases hpD with ⟨i, _, rfl⟩
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    exact hpA.2 ⟨by omega, by omega, by omega⟩
  have hunion : S_T = D ∪ S_all := by
    ext ⟨a, b⟩
    simp only [S_T, S_all, D, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, Finset.mem_compl, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hsum, hnot⟩
      by_cases hdiag : a.val + b.val + 1 = n
      · left
        have ha_lt : a.val < n - 1 := by
          by_contra hge
          have ha_eq : a.val = n - 1 := by omega
          apply hnot
          refine ⟨by omega, ?_, by omega, hdiag⟩
          have : (⟨a.val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext ha_eq
          rw [this]
          exact Finset.mem_insert_self _ _
        refine ⟨⟨a.val, ha_lt⟩, ?_, Fin.ext rfl, Fin.ext (by dsimp only; omega)⟩
        intro hmem
        apply hnot
        refine ⟨by omega, ?_, by omega, hdiag⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a.val, ha_lt⟩, hmem, rfl⟩)
      · right
        refine ⟨hsum, ?_⟩
        rintro ⟨_, _, h⟩; exact hdiag h
    · rintro (⟨i, hi_not, ha_eq, hb_eq⟩ | ⟨hsum, hnot⟩)
      · have ha_v : a.val = i.val := (congrArg Fin.val ha_eq).symm
        have hb_v : b.val = n - 1 - i.val := (congrArg Fin.val hb_eq).symm
        refine ⟨by omega, ?_⟩
        rintro ⟨h, hmem, _, _⟩
        simp only [T, Finset.mem_insert, Finset.mem_image, Fin.ext_iff] at hmem
        rcases hmem with h1 | ⟨j, hj, h2⟩
        · omega
        · exact hi_not (by convert hj using 1; exact Fin.ext (by omega))
      · refine ⟨hsum, ?_⟩
        rintro ⟨h, _, hlt, heq⟩
        exact hnot ⟨h, hlt, heq⟩
  change ∏ p ∈ S_T, _ = _ * ∏ p ∈ S_all, _
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  rw [Finset.prod_image]
  intro i _ j _ h
  exact Fin.ext (congrArg (fun p => p.1.val) h)

end OMA.P_mo_453974_R1_H1

open OMA.S_mo_453974 OMA.P_mo_453974_R1_H1 in
theorem OMA.solution : OMA.R_mo_453974_R1.H1 := by
  intro n hn lw hlw
  rw [doubleSchur_col_eq n hn]
  have htop_red : IsReducedWord (n + 1) (lw (embedPerm (by omega) (revPerm n)))
      (prodWords (n + 1) ((Finset.univ : Finset (Fin n)).sort (· ≥ ·))) := by
    rw [← embed_revPerm_eq_sort_univ n hn]
    exact hlw (embedPerm (by omega) (revPerm n))
  have htop_schub : doubleSchubertZ (n + 1) (lw (embedPerm (by omega) (revPerm n))) =
      partialTop n (Finset.univ : Finset (Fin n)) n := by
    rw [doubleSchubertZ_eq_sort_desc (M := n + 1) (Finset.univ : Finset (Fin n)) _ htop_red]
    exact doubleSchubertZ_sort_desc n Finset.univ
  rw [htop_schub]
  have hprod_expand :
      ∏ i : Fin (n - 1),
        (MvPolynomial.X (Sum.inl (⟨i.val, by omega⟩ : Fin (n + 1))) +
          MvPolynomial.X (Sum.inr (Sum.inl (0 : Fin (n + 1)))) : MvPolynomial (Var (n + 1)) ℤ) =
      ∑ s : Finset (Fin (n - 1)),
        (∏ i ∈ s, (MvPolynomial.X (Sum.inr (Sum.inl (0 : Fin (n + 1)))) -
          MvPolynomial.X (Sum.inr (Sum.inr (⟨n - 1 - i.val, by omega⟩ : Fin (n + 1)))) :
            MvPolynomial (Var (n + 1)) ℤ)) *
        (∏ i ∈ sᶜ, (MvPolynomial.X (Sum.inl (⟨i.val, by omega⟩ : Fin (n + 1))) +
          MvPolynomial.X (Sum.inr (Sum.inr (⟨n - 1 - i.val, by omega⟩ : Fin (n + 1)))) :
            MvPolynomial (Var (n + 1)) ℤ)) := by
    have hsplit_i : ∀ i : Fin (n - 1),
        (MvPolynomial.X (Sum.inl (⟨i.val, by omega⟩ : Fin (n + 1))) +
          MvPolynomial.X (Sum.inr (Sum.inl (0 : Fin (n + 1)))) : MvPolynomial (Var (n + 1)) ℤ) =
        (MvPolynomial.X (Sum.inr (Sum.inl (0 : Fin (n + 1)))) -
          MvPolynomial.X (Sum.inr (Sum.inr (⟨n - 1 - i.val, by omega⟩ : Fin (n + 1))))) +
        (MvPolynomial.X (Sum.inl (⟨i.val, by omega⟩ : Fin (n + 1))) +
          MvPolynomial.X (Sum.inr (Sum.inr (⟨n - 1 - i.val, by omega⟩ : Fin (n + 1))))) := by
      intro i; ring
    simp_rw [hsplit_i]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.compl_eq_univ_sdiff]
  rw [hprod_expand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  let T : Finset (Fin n) :=
    insert ⟨n - 1, by omega⟩ (s.image (fun i : Fin (n - 1) => (⟨i.val, by omega⟩ : Fin n)))
  let w : Equiv.Perm (Fin (n + 1)) := revPerm (n + 1) * (prodWords (n + 1) (T.sort (· ≥ ·)))⁻¹
  have hw_eq : w⁻¹ * revPerm (n + 1) = prodWords (n + 1) (T.sort (· ≥ ·)) := by
    have hrev_inv : (revPerm (n + 1))⁻¹ * revPerm (n + 1) = 1 := inv_mul_cancel _
    simp only [w, mul_inv_rev, inv_inv, mul_assoc, hrev_inv, mul_one]
  have hw_red : IsReducedWord (n + 1) (lw w) (prodWords (n + 1) (T.sort (· ≥ ·))) := by
    rw [← hw_eq]
    exact hlw w
  have hschub_s : doubleSchubertZ (n + 1) (lw w) = partialTop n T n := by
    rw [doubleSchubertZ_eq_sort_desc (M := n + 1) T _ hw_red]
    exact doubleSchubertZ_sort_desc n T
  change (∏ i ∈ s, _) * (∏ i ∈ sᶜ, _) * partialTop n Finset.univ n =
    (∏ i ∈ s, _) * doubleSchubertZ (n + 1) (lw w)
  rw [hschub_s, partialTop_split n hn s, mul_assoc]
