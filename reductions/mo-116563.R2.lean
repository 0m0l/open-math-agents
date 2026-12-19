import OMAStatements.S_mo_116563

/-!
# Prescribed maximal minors, Frobenius norm
https://mathoverflow.net/questions/116563

The algebraic input counts free integral row orbits. The analytic input counts
a translated ball in the square unimodular group. The bridge uses Cauchy–Binet
and the positive square root of the row Gram matrix. See desk note #788303
for the formula and Maucourant, arXiv:math/0512240, Corollaries 1.1–1.2.
-/

namespace OMA.R_mo_116563_R2

open OMA.S_mo_116563 Filter Topology Matrix Finset
open scoped MatrixOrder

/-- Every realizable nonzero fiber is a disjoint union of the specified
number of free integral special linear orbits. -/
def H1 : Prop := ∀ (n m : ℕ), 2 ≤ n → 0 < m → ∀ p : MinorIndex n m → ℤ,
  (∃ i, p i ≠ 0) → (∃ A, HasMinors p A) →
    let g := (minorIndices n m).gcd (fun i => (p i).natAbs)
    let I := Fin (sublatticeCount n g)
    ∃ B : I → IntMatrix n m, (∀ i, HasMinors p (B i)) ∧
      ∀ A, HasMinors p A →
        ∃! z : I × {U : Matrix (Fin n) (Fin n) ℤ // U.det = 1}, A = z.2.val * B z.1

/-- Frobenius ball asymptotic on each right translate of SL(n,ℤ) in SL(n,ℝ). -/
def H2 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ h : Matrix (Fin n) (Fin n) ℝ, h.det = 1 →
  let b := n * (n - 1)
  Tendsto (fun r : ℝ =>
    ({U : Matrix (Fin n) (Fin n) ℤ | U.det = 1 ∧
      Real.sqrt (∑ i, ∑ j, ((U.map (Int.castRingHom ℝ) * h) i j) ^ 2) ≤ r}.ncard : ℝ) /
      r ^ b) atTop
    (𝓝 (Real.pi ^ (((n : ℝ) ^ 2) / 2) /
      (Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((b : ℝ) / 2 + 1) *
        ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re)))

variable {n m : ℕ}

theorem sortColumns (f : Fin n → Fin (n + m)) (hf : Function.Injective f) :
    ∃ e : MinorIndex n m, ∃ σ : Equiv.Perm (Fin n), e ∘ σ = f := by
  classical
  let s := univ.image f
  have hs : s.card = n := (card_image_of_injective _ hf).trans (Fintype.card_fin _)
  let e := s.orderEmbOfFin hs
  have h : ∀ i, ∃ j, e j = f i := by
    intro i
    change f i ∈ Set.range (s.orderEmbOfFin hs)
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem _ (mem_univ i)
  choose t ht using h
  have hi : Function.Injective t := fun i j hij =>
    hf ((ht i).symm.trans ((congrArg e hij).trans (ht j)))
  exact ⟨e, Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi), funext ht⟩

theorem memMinor (i : MinorIndex n m) : i ∈ minorIndices n m := by
  simp [minorIndices]

/-- Cauchy–Binet with exactly one increasing embedding for each column set. -/
theorem detProduct {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin (n + m)) R)
    (B : Matrix (Fin (n + m)) (Fin n) R) :
    (A * B).det = ∑ e ∈ minorIndices n m,
      (A.submatrix id e).det * (B.submatrix e id).det := by
  classical
  let F := fun f : Fin n → Fin (n + m) => (A.submatrix id f).det * ∏ i, B (f i) i
  calc
    _ = ∑ f, F f := by
      simp only [F, det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
        sum_mul, prod_mul_distrib, mul_assoc, submatrix_apply, id_eq]
      rw [Finset.sum_comm]
    _ = ∑ f : Fin n → Fin (n + m) with Function.Injective f, F f := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro f hf hbad
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp
        (show ¬Function.Injective f from fun h => hbad (mem_filter.mpr ⟨hf, h⟩))
      unfold F
      rw [det_zero_of_column_eq hne (fun k => by simp [hij]), zero_mul]
    _ = ∑ z ∈ minorIndices n m ×ˢ (univ : Finset (Equiv.Perm (Fin n))),
          F (z.1 ∘ z.2) := by
      symm
      refine sum_bij (fun z _ => z.1 ∘ z.2) (fun z _ =>
        mem_filter.mpr ⟨mem_univ _, z.1.injective.comp z.2.injective⟩) ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨e, σ⟩ _ ⟨e', τ⟩ _ he
        change (e ∘ σ) = (e' ∘ τ) at he
        have hr := congrArg Set.range he
        rw [σ.surjective.range_comp, τ.surjective.range_comp] at hr
        have heq : e = e' := DFunLike.coe_injective ((e.strictMono.range_inj e'.strictMono).mp hr)
        subst e'
        exact Prod.ext rfl (Equiv.ext fun i => e.injective (congrFun he i))
      · intro f hf
        obtain ⟨e, σ, h⟩ := sortColumns f (mem_filter.mp hf).2
        exact ⟨(e, σ), mem_product.mpr ⟨memMinor _, mem_univ _⟩, h⟩
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun e _ => ?_
      rw [det_apply' (B.submatrix e id), mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      change ((A.submatrix id e).submatrix id σ).det * (∏ i, B (e (σ i)) i) =
        _ * (_ * ∏ i, B (e (σ i)) i)
      rw [det_permute']
      ring

theorem gramDet (p : MinorIndex n m → ℤ) (A : IntMatrix n m) (hA : HasMinors p A) :
    let M := A.map (Int.castRingHom ℝ)
    (M * Mᵀ).det = ∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2 := by
  intro M
  rw [detProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [← transpose_submatrix, det_transpose, ← sq]
  have hi : (M.submatrix id i).det = (p i : ℝ) := by
    rw [← hA i, Int.cast_det]
    rfl
  rw [hi]

theorem frobeniusGram {k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    (∑ i, ∑ j, A i j ^ 2) = (A * Aᵀ).trace := by
  simp [trace, diag_apply, mul_apply, sq]

theorem normalize {p : MinorIndex n m → ℤ} (A : IntMatrix n m) (ha : HasMinors p A)
    (d : ℝ) (hd : 0 < d)
    (hc : d ^ n = Real.sqrt (∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2)) :
    ∃ h : Matrix (Fin n) (Fin n) ℝ, h.det = 1 ∧
      ∀ U : Matrix (Fin n) (Fin n) ℤ,
        Real.sqrt (∑ i, ∑ j, ((U * A) i j : ℝ) ^ 2) =
        d * Real.sqrt (∑ i, ∑ j, ((U.map (Int.castRingHom ℝ) * h) i j) ^ 2) := by
  let M := A.map (Int.castRingHom ℝ)
  let Q := M * Mᵀ
  have hQ : Q.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  let S := CFC.sqrt Q
  have hS : S * Sᵀ = Q := by
    have hsym : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (CFC.sqrt_nonneg Q).posSemidef.isHermitian
    rw [hsym]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hdet : S.det = d ^ n := by
    have hsq : S.det ^ 2 = Q.det := by
      rw [← hS, det_mul, det_transpose, sq]
    rw [hc, ← gramDet p A ha]
    change S.det = Real.sqrt Q.det
    rw [← hsq, Real.sqrt_sq (CFC.sqrt_nonneg Q).posSemidef.det_nonneg]
  let h := d⁻¹ • S
  refine ⟨h, ?_, ?_⟩
  · rw [show h = d⁻¹ • S from rfl, det_smul, Fintype.card_fin, inv_pow, hdet,
      inv_mul_cancel₀ (pow_ne_zero _ hd.ne')]
  intro U
  let V := U.map (Int.castRingHom ℝ)
  have he : V * S = d • (V * h) := by
    simp [h, smul_smul, hd.ne']
  have hnorm : (∑ i, ∑ j, ((U * A) i j : ℝ) ^ 2) =
      d ^ 2 * ∑ i, ∑ j, (V * h) i j ^ 2 := by
    change (∑ i, ∑ j, ((U * A).map (Int.castRingHom ℝ) i j) ^ 2) = _
    rw [Matrix.map_mul, frobeniusGram]
    change ((V * M) * (V * M)ᵀ).trace = _
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, ← show S * Sᵀ = M * Mᵀ from hS,
      Matrix.mul_assoc S, ← Matrix.mul_assoc, ← transpose_mul, ← frobeniusGram, he]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  rw [hnorm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]

theorem finiteBall (n m : ℕ) (r : ℝ) :
    {A : IntMatrix n m | Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2) ≤ r}.Finite := by
  refine Set.Finite.of_injOn (f := Matrix.of.symm) ?_ Matrix.of.symm.injective.injOn
    (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-⌈r⌉) ⌈r⌉)
  intro A h i _ j _
  have h₁ : (A i j : ℝ) ^ 2 ≤ ∑ k, ∑ l, (A k l : ℝ) ^ 2 :=
    (single_le_sum (f := fun l => (A i l : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, (A k l : ℝ) ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  have h₂ := (Real.sqrt_le_sqrt h₁).trans (le_trans h (Int.le_ceil r))
  rw [Real.sqrt_sq_eq_abs, ← Int.cast_abs, Int.cast_le] at h₂
  exact abs_le.mp h₂

theorem splitCount {I : Type} [Fintype I] (p : MinorIndex n m → ℤ)
    (B : I → IntMatrix n m) (hb : ∀ i, HasMinors p (B i))
    (hu : ∀ A, HasMinors p A →
        ∃! z : I × {U : Matrix (Fin n) (Fin n) ℤ // U.det = 1}, A = z.2.val * B z.1)
    (r : ℝ) :
    count p r = ∑ i, {U : Matrix (Fin n) (Fin n) ℤ | U.det = 1 ∧
      Real.sqrt (∑ j, ∑ k, ((U * B i) j k : ℝ) ^ 2) ≤ r}.ncard := by
  classical
  let ball := fun i => {U : Matrix (Fin n) (Fin n) ℤ | U.det = 1 ∧
    Real.sqrt (∑ j, ∑ k, ((U * B i) j k : ℝ) ^ 2) ≤ r}
  let S := fun i => (fun U => U * B i) '' ball i
  have good (i) (U) (hU : U ∈ ball i) : HasMinors p (U * B i) := by
    intro e
    change (U * (B i).submatrix id e).det = _
    rw [det_mul, hU.1, one_mul, hb i e]
  have uniq (i j : I) (U V) (hU : U ∈ ball i) (hV : V ∈ ball j)
      (h : U * B i = V * B j) : i = j ∧ U = V := by
    have e := (hu _ (good i U hU)).unique
      (y₁ := (i, ⟨U, hU.1⟩)) (y₂ := (j, ⟨V, hV.1⟩)) rfl h
    exact ⟨congrArg Prod.fst e, congrArg (fun w => w.2.val) e⟩
  have disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨U, hU, rfl⟩ ⟨V, hV, he⟩
    exact hij (uniq i j U V hU hV he.symm).1
  have fin (i) : (S i).Finite := by
    apply (finiteBall n m r).subset
    rintro _ ⟨U, hU, rfl⟩
    exact hU.2
  have union : {A : IntMatrix n m | HasMinors p A ∧
      Real.sqrt (∑ j, ∑ k, (A j k : ℝ) ^ 2) ≤ r} = ⋃ i, S i := by
    ext A
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ha, hr⟩
      obtain ⟨⟨i, U, hd⟩, he, _⟩ := hu A ha
      change A = U * B i at he
      exact ⟨i, U, ⟨hd, he ▸ hr⟩, he.symm⟩
    · rintro ⟨i, U, hU, rfl⟩
      exact ⟨good i U hU, hU.2⟩
  unfold count
  rw [union, Set.ncard_iUnion_of_finite fin disj, finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun i _ => Set.InjOn.ncard_image ?_
  exact fun U hU V hV h => (uniq i i U V hU hV h).2

theorem orbitLimit (analytic : H2) (hn : 2 ≤ n) (p : MinorIndex n m → ℤ)
    (hp : ∃ i, p i ≠ 0) (A : IntMatrix n m) (ha : HasMinors p A) :
    let c := Real.sqrt (∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2)
    let b := n * (n - 1)
    Tendsto (fun r : ℝ =>
      ({U : Matrix (Fin n) (Fin n) ℤ | U.det = 1 ∧
        Real.sqrt (∑ i, ∑ j, ((U * A) i j : ℝ) ^ 2) ≤ r}.ncard : ℝ) / r ^ b) atTop
      (𝓝 (Real.pi ^ (((n : ℝ) ^ 2) / 2) /
        (Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((b : ℝ) / 2 + 1) *
          ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re) / c ^ (n - 1))) := by
  intro c b
  have hc : 0 < c := by
    obtain ⟨e, he⟩ := hp
    exact Real.sqrt_pos.mpr (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨e, memMinor e, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr he)⟩)
  let d := c ^ (n : ℝ)⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos hc _
  have hd₁ : d ^ n = c := Real.rpow_inv_natCast_pow hc.le (by omega)
  have hd₂ : d ^ b = c ^ (n - 1) := by unfold b; rw [pow_mul, hd₁]
  obtain ⟨h, hh, he⟩ := normalize A ha d hd hd₁
  have ht : Tendsto (fun r : ℝ => r / d) atTop atTop := tendsto_id.atTop_div_const hd
  refine (((analytic n hn h hh).comp ht).div_const (c ^ (n - 1))).congr' ?_
  filter_upwards with r
  dsimp only [Function.comp_apply]
  simp_rw [he, mul_comm d, ← le_div_iff₀ hd]
  rw [div_pow, ← hd₂]
  rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hd.ne')]

/-- Rank one has a single matrix, so the numerator eventually equals one. -/
theorem rankOne (p : MinorIndex 1 m → ℤ) (A : IntMatrix 1 m) (ha : HasMinors p A) :
    Tendsto (fun r : ℝ => (count p r : ℝ) / r ^ (1 * (1 - 1 : ℕ)))
      atTop (𝓝 (leadingConstant p)) := by
  have hs (g : ℕ) : sublatticeCount 1 g = 1 := by
    let x : Fin 1 → Fin (g + 1) := fun _ => ⟨g, Nat.lt_succ_self g⟩
    have h : (univ : Finset (Fin 1 → Fin (g + 1))).filter (fun d => (∏ i, (d i).val) = g) = ({x} : Finset _) := by
      ext d
      simp only [mem_filter, mem_univ, true_and, Fin.prod_univ_one, mem_singleton]
      exact ⟨fun hd => funext fun i => by rw [Subsingleton.elim i 0]; exact Fin.ext hd,
        fun hd => by rw [hd]⟩
    unfold sublatticeCount
    rw [h, sum_singleton, Fin.prod_univ_one, Fin.val_zero, pow_zero]
  have hc : leadingConstant p = 1 := by
    simp only [leadingConstant, Nat.sub_self, pow_zero, mul_zero, hs, Nat.cast_one, Nat.cast_zero,
      one_pow, zero_div, zero_add, Real.Gamma_one, mul_one, one_mul]
    rw [show Finset.Icc 2 1 = ∅ by decide, prod_empty, mul_one, Real.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, div_self (Real.rpow_pos_of_pos Real.pi_pos _).ne']
  rw [hc]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2))] with r hr
  have h : {B : IntMatrix 1 m | HasMinors p B ∧
      Real.sqrt (∑ i, ∑ j, (B i j : ℝ) ^ 2) ≤ r} = {A} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ha, hr⟩, ?_⟩
    rintro B ⟨hb, _⟩
    ext i j
    let e : MinorIndex 1 m := OrderEmbedding.ofStrictMono (fun _ => j)
      (fun a b hab => False.elim (hab.ne (Subsingleton.elim a b)))
    have he := (hb e).trans (ha e).symm
    rw [det_unique, det_unique] at he
    rw [Subsingleton.elim i (default : Fin 1)]
    exact he
  simp only [count, h, Set.ncard_singleton, Nat.cast_one, Nat.sub_self, mul_zero, pow_zero, div_one]

theorem main : H1 → H2 → type_of% @OMA.S_mo_116563.main := by
  intro alg analytic n m hn hm p hp hex
  by_cases h : n = 1
  · subst n
    obtain ⟨A, ha⟩ := hex
    exact rankOne p A ha
  have hn' : 2 ≤ n := by omega
  obtain ⟨B, hb, hu⟩ := alg n m hn' hm p hp hex
  have ht := tendsto_finsetSum univ (fun i _ => orbitLimit analytic hn' p hp (B i) (hb i))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  simp only [splitCount p B hb hu, Nat.cast_sum, Finset.sum_div]
  convert ht using 2
  unfold leadingConstant
  simp only [div_eq_mul_inv, mul_inv]
  ring

end OMA.R_mo_116563_R2

