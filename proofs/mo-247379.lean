import OMAStatements.S_mo_247379

open MvPolynomial
open scoped Matrix

/-!
Hephaistos's rank-two skew matrix in MathOverflow 247379 gives, after signed
permutations of the bases, the first differential of a two-periodic complex.
Its differentials are wedge by the first three polynomials plus contraction
by their signed complements on the two parities of the exterior algebra.
Their compositions vanish by the Plücker relation. The six polynomials
annihilate the homology, so the common-zero hypothesis gives exactness in high
degrees. The graded dimension identities and four finite differences then
give the degree divisibility.
-/

namespace OMA.Mo247379

abbrev R := MvPolynomial (Fin 4) ℂ

/-- The projective zero-set condition puts a power of each coordinate in the ideal. -/
private theorem coordinate_pow_mem (S : Fin 6 → R)
    (h : ∀ x : Fin 4 → ℂ, x ≠ 0 → ∃ i, eval x (S i) ≠ 0)
    (j : Fin 4) :
    ∃ n : ℕ, X j ^ n ∈ Ideal.span (Set.range S) := by
  change X j ∈ (Ideal.span (Set.range S)).radical
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro x hx
  have hx0 : x = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := h x hn
    exact hi (by simpa using hx (S i) (Ideal.subset_span (Set.mem_range_self i)))
  simp [hx0]

section Matrices

variable {A : Type*} [CommRing A]

/-- Wedge by f plus contraction by g, on the even exterior powers.
The ordered basis is 1, e₂∧e₃, e₃∧e₁, e₁∧e₂. -/
private def evenToOdd (f₁ f₂ f₃ g₁ g₂ g₃ : A) : Matrix (Fin 4) (Fin 4) A :=
  !![f₁, 0, g₃, -g₂;
     f₂, -g₃, 0, g₁;
     f₃, g₂, -g₁, 0;
     0, f₁, f₂, f₃]

/-- Wedge by f plus contraction by g, on the odd exterior powers.
The ordered basis is e₁, e₂, e₃, e₁∧e₂∧e₃. -/
private def oddToEven (f₁ f₂ f₃ g₁ g₂ g₃ : A) : Matrix (Fin 4) (Fin 4) A :=
  !![g₁, g₂, g₃, 0;
     0, -f₃, f₂, g₁;
     f₃, 0, -f₁, g₂;
     -f₂, f₁, 0, g₃]

set_option maxHeartbeats 600000 in
private theorem even_odd_mul (f₁ f₂ f₃ g₁ g₂ g₃ : A) :
    evenToOdd f₁ f₂ f₃ g₁ g₂ g₃ * oddToEven f₁ f₂ f₃ g₁ g₂ g₃ =
      (f₁ * g₁ + f₂ * g₂ + f₃ * g₃) • (1 : Matrix (Fin 4) (Fin 4) A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenToOdd, oddToEven] <;> ring

set_option maxHeartbeats 600000 in
private theorem odd_even_mul (f₁ f₂ f₃ g₁ g₂ g₃ : A) :
    oddToEven f₁ f₂ f₃ g₁ g₂ g₃ * evenToOdd f₁ f₂ f₃ g₁ g₂ g₃ =
      (f₁ * g₁ + f₂ * g₂ + f₃ * g₃) • (1 : Matrix (Fin 4) (Fin 4) A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenToOdd, oddToEven] <;> ring

set_option maxHeartbeats 1000000 in
private theorem even_cross (f₁ f₂ f₃ g₁ g₂ g₃ f₁' f₂' f₃' g₁' g₂' g₃' : A) :
    oddToEven f₁ f₂ f₃ g₁ g₂ g₃ * evenToOdd f₁' f₂' f₃' g₁' g₂' g₃' +
    oddToEven f₁' f₂' f₃' g₁' g₂' g₃' * evenToOdd f₁ f₂ f₃ g₁ g₂ g₃ =
      (f₁ * g₁' + f₂ * g₂' + f₃ * g₃' + f₁' * g₁ + f₂' * g₂ + f₃' * g₃) •
        (1 : Matrix (Fin 4) (Fin 4) A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenToOdd, oddToEven] <;> ring

set_option maxHeartbeats 1000000 in
private theorem odd_cross (f₁ f₂ f₃ g₁ g₂ g₃ f₁' f₂' f₃' g₁' g₂' g₃' : A) :
    evenToOdd f₁ f₂ f₃ g₁ g₂ g₃ * oddToEven f₁' f₂' f₃' g₁' g₂' g₃' +
    evenToOdd f₁' f₂' f₃' g₁' g₂' g₃' * oddToEven f₁ f₂ f₃ g₁ g₂ g₃ =
      (f₁ * g₁' + f₂ * g₂' + f₃ * g₃' + f₁' * g₁ + f₂' * g₂ + f₃' * g₃) •
        (1 : Matrix (Fin 4) (Fin 4) A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenToOdd, oddToEven] <;> ring

private theorem mem_range_of_cross
    {U V U' V' : Matrix (Fin 4) (Fin 4) A} {r : A}
    (h : V * U' + V' * U = r • 1) {v : Fin 4 → A} (hv : U.mulVecLin v = 0) :
    r • v ∈ LinearMap.range V.mulVecLin := by
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) A => M.mulVec v) h
  change U.mulVec v = 0 at hv
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hv, Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  exact ⟨U'.mulVec v, hh⟩

private abbrev leftMatrix (S : Fin 6 → A) :=
  evenToOdd (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3)

private abbrev rightMatrix (S : Fin 6 → A) :=
  oddToEven (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3)

private theorem left_cycle_smul (S : Fin 6 → A) (i : Fin 6)
    (v : Fin 4 → A) (hv : (leftMatrix S).mulVecLin v = 0) :
    S i • v ∈ LinearMap.range (rightMatrix S).mulVecLin := by
  fin_cases i
  · exact mem_range_of_cross (by simpa using even_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 0 1 0 0) hv
  · exact mem_range_of_cross (by simpa using even_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 0 0 1 0) hv
  · exact mem_range_of_cross (by simpa using even_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 0 0 0 1) hv
  · exact mem_range_of_cross (by simpa using even_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 1 0 0 0) hv
  · exact mem_range_of_cross (by simpa using even_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 (-1) 0 0 0 0) hv
  · exact mem_range_of_cross (by simpa using even_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 1 0 0 0 0 0) hv

private theorem right_cycle_smul (S : Fin 6 → A) (i : Fin 6)
    (v : Fin 4 → A) (hv : (rightMatrix S).mulVecLin v = 0) :
    S i • v ∈ LinearMap.range (leftMatrix S).mulVecLin := by
  fin_cases i
  · exact mem_range_of_cross (by simpa using odd_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 0 1 0 0) hv
  · exact mem_range_of_cross (by simpa using odd_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 0 0 1 0) hv
  · exact mem_range_of_cross (by simpa using odd_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 0 0 0 1) hv
  · exact mem_range_of_cross (by simpa using odd_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 0 1 0 0 0) hv
  · exact mem_range_of_cross (by simpa using odd_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 0 (-1) 0 0 0 0) hv
  · exact mem_range_of_cross (by simpa using odd_cross (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3) 1 0 0 0 0 0) hv

private theorem smul_mem_of_span {M : Type*} [AddCommGroup M] [Module A M]
    {T : Set A} {W : Submodule A M} (v : M) (h : ∀ s ∈ T, s • v ∈ W)
    {r : A} (hr : r ∈ Ideal.span T) : r • v ∈ W := by
  have hle : Ideal.span T ≤ W.comap (LinearMap.toSpanSingleton A M v) :=
    Ideal.span_le.mpr h
  exact hle hr

end Matrices

section Grading

open Finset
open Finsupp

private abbrev V := Fin 4 → R

private noncomputable def component (n : ℤ) : R →ₗ[ℂ] R :=
  if 0 ≤ n then homogeneousComponent n.toNat else 0

private theorem component_of_homogeneous {p : R} {m : ℕ} (h : p.IsHomogeneous m)
    (n : ℤ) : component n p = if n = (m : ℤ) then p else 0 := by
  by_cases hn : 0 ≤ n
  · have he : n.toNat = m ↔ n = (m : ℤ) := by omega
    simp [component, hn, homogeneousComponent_of_mem h, he]
  · have he : n ≠ (m : ℤ) := by omega
    simp [component, hn, he]

private theorem component_mul_of_homogeneous {p : R} {m : ℕ} (h : p.IsHomogeneous m)
    (q : R) (n : ℤ) : component n (p * q) = p * component (n - m) q := by
  conv_lhs => rw [← sum_homogeneousComponent q]
  conv_rhs => rw [← sum_homogeneousComponent q]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [component_of_homogeneous (h.mul (homogeneousComponent_isHomogeneous i q)),
    component_of_homogeneous (homogeneousComponent_isHomogeneous i q)]
  have he : n = ((m + i : ℕ) : ℤ) ↔ n - (m : ℤ) = i := by omega
  by_cases hn : n - (m : ℤ) = i
  · rw [if_pos (he.mpr hn), if_pos hn]
  · rw [if_neg (mt he.mp hn), if_neg hn, mul_zero]

private theorem component_eq_zero_of_totalDegree_lt (p : R) (n : ℤ)
    (h : (p.totalDegree : ℤ) < n) : component n p = 0 := by
  have hn : 0 ≤ n := by omega
  rw [component, if_pos hn]
  exact homogeneousComponent_eq_zero (n := n.toNat) (φ := p) (by omega)

private noncomputable def projection (w : Fin 4 → ℤ) (n : ℤ) : V →ₗ[ℂ] V :=
  LinearMap.pi fun i => (component (n - w i)).comp (LinearMap.proj i)

private theorem projection_apply (w : Fin 4 → ℤ) (n : ℤ) (v : V) (i : Fin 4) :
    projection w n v i = component (n - w i) (v i) := rfl

private theorem projection_mulVec (M : Matrix (Fin 4) (Fin 4) R)
    (w z : Fin 4 → ℤ)
    (h : ∀ i j, M i j = 0 ∨ ∃ m : ℕ, (M i j).IsHomogeneous m ∧ (m : ℤ) = w j - z i)
    (n : ℤ) (v : V) :
    projection z n (M.mulVec v) = M.mulVec (projection w n v) := by
  funext i
  simp only [projection_apply, Matrix.mulVec, dotProduct, map_sum]
  apply sum_congr rfl
  intro j hj
  rcases h i j with h₀ | ⟨m, hm, he⟩
  · simp [h₀]
  · rw [component_mul_of_homogeneous hm]
    rw [show n - z i - (m : ℤ) = n - w j by omega]

private theorem monomial_mem_of_coordinate_pow (I : Ideal R) (k : Fin 4 → ℕ)
    (hk : ∀ i, X i ^ k i ∈ I) (e : Fin 4 →₀ ℕ) (c : ℂ)
    (he : ∑ i, k i ≤ e.degree) :
    monomial e c ∈ I := by
  classical
  have hex : ∃ i, k i ≤ e i := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 4))) Finset.univ_nonempty
      (fun i _ => h i)
    rw [← Finsupp.degree_eq_sum] at hh
    omega
  obtain ⟨i, hi⟩ := hex
  have hm : (∏ j : Fin 4, (X j : R) ^ e j) ∈ I := by
    have hpow : X i ^ e i ∈ I := by
      rw [← Nat.sub_add_cancel hi, pow_add]
      exact I.mul_mem_left _ (hk i)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact I.mul_mem_right _ hpow
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  exact I.mul_mem_left _ hm

private theorem homogeneous_mem_of_coordinate_pow (I : Ideal R) (k : Fin 4 → ℕ)
    (hk : ∀ i, X i ^ k i ∈ I) (p : R) (m : ℕ)
    (hp : p.IsHomogeneous m) (hm : ∑ i, k i ≤ m) : p ∈ I := by
  nth_rw 1 [p.as_sum]
  apply I.sum_mem
  intro e he
  exact monomial_mem_of_coordinate_pow I k hk e _ (by
    rwa [Finsupp.degree_apply, ← hp.degree_eq_sum_deg_support he])

private theorem high_projection_mem
    (I : Ideal R) (k : Fin 4 → ℕ) (hk : ∀ i, X i ^ k i ∈ I)
    (K W : Submodule R V) (w : Fin 4 → ℤ)
    (hI : ∀ r ∈ I, ∀ v ∈ K, r • v ∈ W)
    (hW : ∀ n : ℤ, ∀ v ∈ W, projection w n v ∈ W) :
    ∃ N : ℤ, ∀ n ≥ N, ∀ v ∈ K, projection w n v ∈ W := by
  classical
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian K)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun ij : Fin r × Fin 4 =>
    ((g ij.1 ij.2).totalDegree : ℤ) + w ij.2)).bddAbove
  let L : ℕ := ∑ i, k i
  refine ⟨(L : ℤ) + B, ?_⟩
  intro n hn v hv
  rw [← hg] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
  rw [← hc, map_sum]
  apply W.sum_mem
  intro i hi
  have gi : g i ∈ K := hg ▸ Submodule.subset_span (Set.mem_range_self i)
  rw [← sum_homogeneousComponent (c i), Finset.sum_smul, map_sum]
  apply W.sum_mem
  intro m hm
  by_cases hLm : L ≤ m
  · exact hW _ _ (hI _ (homogeneous_mem_of_coordinate_pow I k hk _ _
      (homogeneousComponent_isHomogeneous _ _) hLm) _ gi)
  · suffices projection w n (homogeneousComponent m (c i) • g i) = 0 by
      rw [this]
      exact W.zero_mem
    funext j
    rw [projection_apply, Pi.zero_apply]
    apply component_eq_zero_of_totalDegree_lt
    change ((homogeneousComponent m (c i) * g i j).totalDegree : ℤ) < n - w j
    have h₀ := totalDegree_mul (homogeneousComponent m (c i)) (g i j)
    have h₁ := (homogeneousComponent_isHomogeneous m (c i)).totalDegree_le
    have h₂ : ((g i j).totalDegree : ℤ) + w j ≤ B := hB (Set.mem_range_self (i, j))
    omega

private def evenWeights (a b c d : ℤ) : Fin 4 → ℤ :=
  ![3 * d, 4 * d - b - c, 4 * d - c - a, 4 * d - a - b]

private def oddWeights (a b c d : ℤ) : Fin 4 → ℤ :=
  ![3 * d - a, 3 * d - b, 3 * d - c, 4 * d - a - b - c]

set_option maxHeartbeats 600000 in
private theorem leftMatrix_homogeneous (S : Fin 6 → R) (dg : Fin 6 → ℕ)
    (hS : ∀ i, (S i).IsHomogeneous (dg i))
    (h₁ : dg 0 + dg 5 = dg 1 + dg 4) (h₂ : dg 0 + dg 5 = dg 2 + dg 3) :
    let a : ℤ := dg 0
    let b : ℤ := dg 1
    let c : ℤ := dg 2
    let d : ℤ := (dg 0 : ℤ) + dg 5
    ∀ i j, leftMatrix S i j = 0 ∨
      ∃ m : ℕ, (leftMatrix S i j).IsHomogeneous m ∧
        (m : ℤ) = evenWeights a b c d j - oddWeights a b c d i := by
  dsimp only
  intro i j
  fin_cases i <;> fin_cases j <;> simp [evenToOdd, evenWeights, oddWeights] <;>
    first
    | exact Or.inr ⟨_, hS _, by omega⟩
    | exact Or.inr ⟨_, (hS _).neg, by omega⟩
    | exact Or.inr (hS _)

set_option maxHeartbeats 600000 in
private theorem rightMatrix_homogeneous (S : Fin 6 → R) (dg : Fin 6 → ℕ)
    (hS : ∀ i, (S i).IsHomogeneous (dg i))
    (h₁ : dg 0 + dg 5 = dg 1 + dg 4) (h₂ : dg 0 + dg 5 = dg 2 + dg 3) :
    let a : ℤ := dg 0
    let b : ℤ := dg 1
    let c : ℤ := dg 2
    let d : ℤ := (dg 0 : ℤ) + dg 5
    ∀ i j, rightMatrix S i j = 0 ∨
      ∃ m : ℕ, (rightMatrix S i j).IsHomogeneous m ∧
        (m : ℤ) = oddWeights a b c d j - (evenWeights a b c d i - d) := by
  dsimp only
  intro i j
  fin_cases i <;> fin_cases j <;> simp [oddToEven, evenWeights, oddWeights] <;>
    first
    | exact Or.inr ⟨_, hS _, by omega⟩
    | exact Or.inr ⟨_, (hS _).neg, by omega⟩
    | exact Or.inr (hS _)

private theorem component_idempotent (n : ℤ) (p : R) :
    component n (component n p) = component n p := by
  by_cases hn : 0 ≤ n
  · simp [component, hn, homogeneousComponent_eq_self
      (homogeneousComponent_isHomogeneous n.toNat p)]
  · simp [component, hn]

private theorem projection_idempotent (w : Fin 4 → ℤ) (n : ℤ) (v : V) :
    projection w n (projection w n v) = projection w n v := by
  funext i
  simp only [projection_apply, component_idempotent]

private theorem finite_component_range (n : ℤ) :
    Module.Finite ℂ (LinearMap.range (component n)) := by
  by_cases hn : 0 ≤ n
  · have hr : LinearMap.range (component n) = homogeneousSubmodule (Fin 4) ℂ n.toNat := by
      rw [component, if_pos hn]
      apply le_antisymm
      · rintro p ⟨q, rfl⟩
        exact homogeneousComponent_mem _ q
      · intro p hp
        exact ⟨p, homogeneousComponent_eq_self hp⟩
    rw [hr]
    exact Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  · rw [component, if_neg hn, LinearMap.range_zero]
    infer_instance

private noncomputable def piece (w : Fin 4 → ℤ) (K : Submodule R V) (n : ℤ) :
    Submodule ℂ V :=
  Submodule.map (projection w n) (K.restrictScalars ℂ)

private theorem finite_piece (w : Fin 4 → ℤ) (K : Submodule R V) (n : ℤ) :
    Module.Finite ℂ (piece w K n) := by
  let _ : ∀ i : Fin 4, Module.Finite ℂ (LinearMap.range (component (n - w i))) :=
    fun i => finite_component_range _
  let f : piece w K n →ₗ[ℂ] (∀ i : Fin 4, LinearMap.range (component (n - w i))) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (piece w K n).subtype).codRestrict _ (by
      rintro ⟨_, q, hq, rfl⟩
      exact ⟨q i, rfl⟩)
  apply Module.Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext i
  exact congrArg (fun x => (x i : R)) huv

private abbrev IsGraded (w : Fin 4 → ℤ) (K : Submodule R V) :=
  ∀ n : ℤ, ∀ v ∈ K, projection w n v ∈ K

private theorem mem_piece_iff {w : Fin 4 → ℤ} {K : Submodule R V} {n : ℤ}
    (hK : IsGraded w K) (v : V) :
    v ∈ piece w K n ↔ v ∈ K ∧ projection w n v = v := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hK n u hu, projection_idempotent _ _ _⟩
  · rintro ⟨hv, hv'⟩
    exact ⟨v, hv, hv'⟩

private abbrev RespectsDegrees (w z : Fin 4 → ℤ) (d : ℤ) (f : V →ₗ[R] V) :=
  ∀ n v, projection z (n + d) (f v) = f (projection w n v)

private theorem respects_mulVec (M : Matrix (Fin 4) (Fin 4) R)
    (w z : Fin 4 → ℤ) (d : ℤ)
    (h : ∀ i j, M i j = 0 ∨ ∃ m : ℕ, (M i j).IsHomogeneous m ∧
        (m : ℤ) = w j - (z i - d)) :
    RespectsDegrees w z d M.mulVecLin := by
  intro n v
  have hh := projection_mulVec M w (fun i => z i - d) h n v
  change projection z (n + d) (M.mulVec v) = M.mulVec (projection w n v)
  rw [← hh]
  funext i
  simp only [projection_apply]
  rw [show n + d - z i = n - (z i - d) by omega]

private theorem graded_comap {w z : Fin 4 → ℤ} {d : ℤ} {f : V →ₗ[R] V}
    (hf : RespectsDegrees w z d f) {K : Submodule R V} (hK : IsGraded z K) :
    IsGraded w (K.comap f) := by
  intro n v hv
  change f (projection w n v) ∈ K
  rw [← hf]
  exact hK _ _ hv

private theorem graded_map {w z : Fin 4 → ℤ} {d : ℤ} {f : V →ₗ[R] V}
    (hf : RespectsDegrees w z d f) {K : Submodule R V} (hK : IsGraded w K) :
    IsGraded z (K.map f) := by
  rintro n v ⟨u, hu, rfl⟩
  have hh := hf (n - d) u
  rw [sub_add_cancel] at hh
  exact ⟨_, hK _ _ hu, hh.symm⟩

private theorem piece_map {w z : Fin 4 → ℤ} {d : ℤ} {f : V →ₗ[R] V}
    (hf : RespectsDegrees w z d f) (K : Submodule R V) (n : ℤ) :
    piece z (K.map f) (n + d) = (piece w K n).map (f.restrictScalars ℂ) := by
  ext v
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (hf n u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, hf n u⟩

private theorem graded_sup {w : Fin 4 → ℤ} {K W : Submodule R V}
    (hK : IsGraded w K) (hW : IsGraded w W) : IsGraded w (K ⊔ W) := by
  intro n v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hK n x hx, _, hW n y hy, rfl⟩

private theorem piece_sup (w : Fin 4 → ℤ) (K W : Submodule R V) (n : ℤ) :
    piece w (K ⊔ W) n = piece w K n ⊔ piece w W n := by
  simp [piece, Submodule.restrictScalars_sup, Submodule.map_sup]

private theorem graded_mul_X (j : Fin 4) (w : Fin 4 → ℤ) :
    RespectsDegrees w w 1 (LinearMap.lsmul R V (X j)) := by
  intro n v
  funext i
  change component (n + 1 - w i) (X j * v i) = X j * component (n - w i) (v i)
  rw [component_mul_of_homogeneous (isHomogeneous_X ℂ j)]
  rw [show n + 1 - w i - ((1 : ℕ) : ℤ) = n - w i by omega]

private noncomputable def pieceDim (w : Fin 4 → ℤ) (K : Submodule R V) (n : ℤ) : ℤ :=
  Module.finrank ℂ (piece w K n)

private noncomputable def hilbert (w : Fin 4 → ℤ) (K W : Submodule R V) (n : ℤ) : ℤ :=
  pieceDim w K n - pieceDim w W n

private theorem piece_mono (w : Fin 4 → ℤ) {K W : Submodule R V} (h : K ≤ W) (n : ℤ) :
    piece w K n ≤ piece w W n := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, h hv, rfl⟩

private theorem graded_inf {w : Fin 4 → ℤ} {K W : Submodule R V}
    (hK : IsGraded w K) (hW : IsGraded w W) : IsGraded w (K ⊓ W) :=
  fun n v hv => ⟨hK n v hv.1, hW n v hv.2⟩

private theorem piece_bot (w : Fin 4 → ℤ) (n : ℤ) : piece w ⊥ n = ⊥ := by simp [piece]

set_option maxHeartbeats 600000 in
private theorem dimension_exact {w z : Fin 4 → ℤ} {d : ℤ} {f : V →ₗ[R] V}
    (hf : RespectsDegrees w z d f) (K W : Submodule R V)
    (hK : IsGraded w K) (hW : IsGraded z W) (n : ℤ) :
    pieceDim w K n + pieceDim z W (n + d) =
      pieceDim w (K ⊓ W.comap f) n + pieceDim z (W ⊔ K.map f) (n + d) := by
  let U := piece w K n
  let L := piece z W (n + d)
  let T := piece z (W ⊔ K.map f) (n + d)
  let B := piece w (K ⊓ W.comap f) n
  have hLT : L ≤ T := piece_mono z le_sup_left _
  have hBU : B ≤ U := piece_mono w inf_le_left _
  let f' := (f.restrictScalars ℂ).comp U.subtype
  let F := L.mkQ.comp f'
  let G := L.mkQ.comp T.subtype
  let _ : Module.Finite ℂ U := finite_piece _ _ _
  let _ : Module.Finite ℂ T := finite_piece _ _ _
  have hr : LinearMap.range F = LinearMap.range G := by
    change LinearMap.range (L.mkQ.comp ((f.restrictScalars ℂ).comp U.subtype)) =
      LinearMap.range (L.mkQ.comp T.subtype)
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype, Submodule.range_subtype]
    have hT : T = L ⊔ U.map (f.restrictScalars ℂ) := by
      exact (piece_sup z W (K.map f) _).trans (congrArg (L ⊔ ·) (piece_map hf K n))
    rw [hT, Submodule.map_sup]
    have hz : L.map L.mkQ = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
    rw [hz, bot_sup_eq]
  have hkF : LinearMap.ker F = B.comap U.subtype := by
    ext x
    have hu := (mem_piece_iff hK _).mp x.property
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, LinearMap.coe_restrictScalars, F, f', B, L]
    rw [mem_piece_iff hW, mem_piece_iff (graded_inf hK (graded_comap hf hW))]
    exact ⟨fun h => ⟨⟨hu.1, h.1⟩, hu.2⟩, fun h => ⟨h.1.2, by rw [hf, hu.2]⟩⟩
  have hkG : LinearMap.ker G = L.comap T.subtype := by
    rw [show G = L.mkQ.comp T.subtype by rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [hr, hkF, (Submodule.comapSubtypeEquivOfLe hBU).finrank_eq] at hF
  rw [hkG, (Submodule.comapSubtypeEquivOfLe hLT).finrank_eq] at hG
  change (Module.finrank ℂ U : ℤ) + Module.finrank ℂ L =
    (Module.finrank ℂ B : ℤ) + Module.finrank ℂ T
  omega

private def diff : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f => f
  | k + 1, f => diff k (fun n => f n - f (n - 1))

private theorem diff_sub (k : ℕ) (f g : ℤ → ℤ) (n : ℤ) :
    diff k (fun m => f m - g m) n = diff k f n - diff k g n := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [diff]
    rw [show (fun m => f m - g m - (f (m - 1) - g (m - 1))) =
        (fun m => (f m - f (m - 1)) - (g m - g (m - 1))) by ext m; ring]
    exact ih _ _

private theorem diff_translate (k : ℕ) (f : ℤ → ℤ) (t n : ℤ) :
    diff k (fun m => f (m + t)) n = diff k f (n + t) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [diff]
    rw [show (fun m => f (m + t) - f (m - 1 + t)) =
        (fun m => f (m + t) - f (m + t - 1)) by ext m; congr 2; ring]
    simpa only using ih (fun m => f m - f (m - 1))

private theorem diff_local {k : ℕ} {f g : ℤ → ℤ} {N : ℤ}
    (h : ∀ n ≥ N, f n = g n) (n : ℤ) (hn : N + k ≤ n) :
    diff k f n = diff k g n := by
  induction k generalizing f g N with
  | zero => exact h n (by omega)
  | succ k ih =>
    apply ih (N := N + 1) _ (by omega)
    intro m hm
    rw [h m (by omega), h (m - 1) (by omega)]

private theorem hilbert_step (w : Fin 4 → ℤ) (K W : Submodule R V)
    (hK : IsGraded w K) (hW : IsGraded w W) (j : Fin 4) (n : ℤ) :
    let f := LinearMap.lsmul R V (X j)
    hilbert w K W n - hilbert w K W (n - 1) =
      hilbert w K (W ⊔ K.map f) n - hilbert w (K ⊓ W.comap f) W (n - 1) := by
  have h := dimension_exact (graded_mul_X j w) K W hK hW (n - 1)
  rw [sub_add_cancel] at h
  dsimp only [hilbert]
  omega

set_option maxHeartbeats 600000 in
private theorem hilbert_finite_difference (J : Finset (Fin 4))
    (w : Fin 4 → ℤ) (K W : Submodule R V)
    (hK : IsGraded w K) (hW : IsGraded w W) (hle : W ≤ K)
    (hann : ∀ j ∉ J, ∀ v ∈ K, (X j : R) • v ∈ W) :
    ∃ N : ℤ, ∀ n ≥ N, diff J.card (hilbert w K W) n = 0 := by
  classical
  induction J using Finset.induction_on generalizing K W with
  | empty =>
    let I : Ideal R := Ideal.span (Set.range (fun j : Fin 4 => (X j : R)))
    have hI : ∀ r ∈ I, ∀ v ∈ K, r • v ∈ W := by
      intro r hr v hv
      apply smul_mem_of_span v _ hr
      rintro s ⟨j, rfl⟩
      exact hann j (by simp) v hv
    obtain ⟨N, hN⟩ := high_projection_mem I (fun _ => 1)
      (fun j => by simpa [I] using Ideal.subset_span (Set.mem_range_self j))
      K W w hI hW
    refine ⟨N, fun n hn => ?_⟩
    have he : piece w K n = piece w W n := by
      apply le_antisymm _ (piece_mono w hle _)
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hN n hn v hv, projection_idempotent _ _ _⟩
    simp only [Finset.card_empty, diff, hilbert, pieceDim]
    rw [he, sub_self]
  | @insert j J hj ih =>
    let f := LinearMap.lsmul R V (X j)
    let T := W ⊔ K.map f
    let B := K ⊓ W.comap f
    have hT : IsGraded w T := graded_sup hW (graded_map (graded_mul_X j w) hK)
    have hB : IsGraded w B := graded_inf hK (graded_comap (graded_mul_X j w) hW)
    have hTK : T ≤ K := by
      apply sup_le hle
      rw [Submodule.map_le_iff_le_comap]
      exact fun _ hv => K.smul_mem _ hv
    have hWB : W ≤ B := fun _ hv => ⟨hle hv, W.smul_mem _ hv⟩
    obtain ⟨N₁, h₁⟩ := ih K T hK hT hTK (by
      intro i hi v hv
      by_cases he : i = j
      · subst i
        exact (le_sup_right : K.map f ≤ T) (Submodule.mem_map_of_mem hv)
      · exact (le_sup_left : W ≤ T) (hann i (by simp [he, hi]) v hv))
    obtain ⟨N₂, h₂⟩ := ih B W hB hW hWB (by
      intro i hi v hv
      by_cases he : i = j
      · subst i
        exact hv.2
      · exact hann i (by simp [he, hi]) v hv.1)
    refine ⟨max N₁ (N₂ + 1), fun n hn => ?_⟩
    rw [Finset.card_insert_of_notMem hj, diff]
    rw [show (fun m => hilbert w K W m - hilbert w K W (m - 1)) =
      (fun m => hilbert w K T m - hilbert w B W (m + (-1))) by
        funext m
        simpa [T, B, f, sub_eq_add_neg] using hilbert_step w K W hK hW j m]
    rw [diff_sub, diff_translate, h₁ n (by omega), h₂ (n + (-1)) (by omega), sub_zero]

private theorem high_exact_pieces {w z : Fin 4 → ℤ} {e : ℤ}
    (f g : V →ₗ[R] V)
    (hg : RespectsDegrees z w e g)
    (hex : LinearMap.range g ≤ LinearMap.ker f)
    (S : Fin 6 → R)
    (hzero : ∀ x : Fin 4 → ℂ, x ≠ 0 → ∃ i, eval x (S i) ≠ 0)
    (hann : ∀ i v, f v = 0 → S i • v ∈ LinearMap.range g) :
    ∃ N : ℤ, ∀ n ≥ N, piece w (LinearMap.ker f) n = piece w (LinearMap.range g) n := by
  let I : Ideal R := Ideal.span (Set.range S)
  choose k hk using coordinate_pow_mem S hzero
  have hg' : IsGraded w (LinearMap.range g) := by
    rw [← Submodule.map_top]
    exact graded_map hg (fun _ _ _ => Submodule.mem_top)
  have hI : ∀ r ∈ I, ∀ v ∈ LinearMap.ker f, r • v ∈ LinearMap.range g := by
    intro r hr v hv
    apply smul_mem_of_span v _ hr
    rintro s ⟨i, rfl⟩
    exact hann i v hv
  obtain ⟨N, hN⟩ := high_projection_mem I k hk (LinearMap.ker f) (LinearMap.range g) w hI hg'
  refine ⟨N, fun n hn => le_antisymm ?_ (piece_mono w hex n)⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, hN n hn v hv, projection_idempotent _ _ _⟩

private theorem dimension_range_ker {w z : Fin 4 → ℤ} {d : ℤ} {f : V →ₗ[R] V}
    (hf : RespectsDegrees w z d f) (n : ℤ) :
    pieceDim w ⊤ n = pieceDim w (LinearMap.ker f) n +
      pieceDim z (LinearMap.range f) (n + d) := by
  have hh := dimension_exact hf ⊤ ⊥
    (fun _ _ _ => Submodule.mem_top)
    (by intro m v hv; have : v = 0 := hv; simp [this]) n
  rw [top_inf_eq, bot_sup_eq, Submodule.map_top] at hh
  have hz : pieceDim z ⊥ (n + d) = 0 := by rw [pieceDim, piece_bot]; simp [finrank_bot]
  rw [hz, add_zero] at hh
  exact hh

private noncomputable def H (n : ℤ) : ℤ :=
  if 0 ≤ n then ((n.toNat + 3).choose 3 : ℤ) else 0

private theorem finrank_homogeneous (m : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin 4) ℂ m) = (m + 3).choose 3 := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e := AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ)
    {v : Fin 4 →₀ ℕ | v.degree = m}
  rw [e.finrank_eq]
  let t : Sym (Fin 4) m ≃ ↥{v : Fin 4 →₀ ℕ | v.degree = m} := Sym.equivNatSum _ _
  let _ : Fintype ↥{v : Fin 4 →₀ ℕ | v.degree = m} := Fintype.ofEquiv _ t
  rw [Module.finrank_finsupp_self, ← Fintype.card_congr t, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [← Nat.choose_symm (by omega : m ≤ 4 + m - 1),
    show 4 + m - 1 - m = 3 by omega, show 4 + m - 1 = m + 3 by omega]

private theorem component_finrank (n : ℤ) :
    (Module.finrank ℂ (LinearMap.range (component n)) : ℤ) = H n := by
  by_cases hn : 0 ≤ n
  · have hr : LinearMap.range (component n) = homogeneousSubmodule (Fin 4) ℂ n.toNat := by
      rw [component, if_pos hn]
      apply le_antisymm
      · rintro p ⟨q, rfl⟩
        exact homogeneousComponent_mem _ q
      · intro p hp
        exact ⟨p, homogeneousComponent_eq_self hp⟩
    rw [H, if_pos hn, hr, finrank_homogeneous]
  · rw [component, H, if_neg hn, if_neg hn, LinearMap.range_zero]
    simp [finrank_bot]

private theorem dimension_top (w : Fin 4 → ℤ) (n : ℤ) :
    pieceDim w ⊤ n = ∑ i, H (n - w i) := by
  let e : piece w ⊤ n ≃ₗ[ℂ] (∀ i : Fin 4, LinearMap.range (component (n - w i))) :=
    { toFun := fun v i => ⟨v.1 i, by
        obtain ⟨q, hq, hh⟩ := v.property
        exact ⟨q i, congrFun hh i⟩⟩
      invFun := fun v => ⟨fun i => (v i : R), by
        classical
        choose q hq using fun i => (v i).property
        exact ⟨q, Submodule.mem_top, funext hq⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let _ : ∀ i : Fin 4, Module.Finite ℂ (LinearMap.range (component (n - w i))) :=
    fun i => finite_component_range _
  rw [pieceDim, e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => component_finrank (n - w i)

end Grading

section Arithmetic

private theorem H_cubic (n : ℤ) (hn : 0 ≤ n) :
    6 * H n = (n + 1) * (n + 2) * (n + 3) := by
  rw [H, if_pos hn]
  have h : 6 * ((n.toNat + 3).choose 3) =
      (n.toNat + 1) * (n.toNat + 2) * (n.toNat + 3) := by
    rw [← show Nat.factorial 3 = 6 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
    change (n.toNat + 3 - 2) * ((n.toNat + 3 - 1) * ((n.toNat + 3 - 0) * 1)) = _
    rw [show n.toNat + 3 - 2 = n.toNat + 1 by omega,
      show n.toNat + 3 - 1 = n.toNat + 2 by omega, Nat.sub_zero, mul_one, mul_assoc]
  have h' := congrArg (fun m : ℕ => (m : ℤ)) h
  push_cast at h'
  rwa [Int.toNat_of_nonneg hn] at h'

private theorem diff_mul (k : ℕ) (f : ℤ → ℤ) (c n : ℤ) :
    diff k (fun m => c * f m) n = c * diff k f n := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [diff]
    simp_rw [← mul_sub]
    exact ih _

private theorem H_diff_four (n : ℤ) (hn : 4 ≤ n) : diff 4 H n = 0 := by
  have h := diff_local (k := 4) (N := 0) H_cubic n (by omega)
  rw [diff_mul] at h
  have hh : diff 4 (fun m => (m + 1) * (m + 2) * (m + 3)) n = 0 := by
    simp only [diff]
    ring
  omega

private theorem telescoping_const (f : ℤ → ℤ) (N c : ℤ)
    (h : ∀ n ≥ N, f (n + 1) - f n = c) (m : ℕ) :
    f (N + m) - f N = (m : ℤ) * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := h (N + m) (by omega)
    rw [Nat.cast_succ, ← add_assoc]
    calc
      f (N + m + 1) - f N = (f (N + m + 1) - f (N + m)) + (f (N + m) - f N) := by ring
      _ = ((m : ℤ) + 1) * c := by rw [hh, ih]; ring

private theorem periodic_polynomial_constant (d : ℕ) (hd : 0 < d) (k : ℕ)
    (f : ℤ → ℤ) (N : ℤ) (per : ∀ n ≥ N, f (n + d) = f n)
    (hf : ∀ n ≥ N, diff k f n = 0) :
    ∃ B c : ℤ, ∀ n ≥ B, f n = c := by
  induction k generalizing f N with
  | zero => exact ⟨N, 0, hf⟩
  | succ k ih =>
    let g : ℤ → ℤ := fun n => f n - f (n - 1)
    have pg : ∀ n ≥ N + 1, g (n + d) = g n := by
      intro n hn
      dsimp [g]
      rw [per n (by omega), show n + (d : ℤ) - 1 = n - 1 + d by ring,
        per (n - 1) (by omega)]
    obtain ⟨B, c, hc⟩ := ih g (N + 1) pg (fun n hn => hf n (by omega))
    let M := max N B
    have hm : ∀ n ≥ M, f (n + 1) - f n = c := by
      intro n hn
      have hh := hc (n + 1) (by dsimp [M] at hn; omega)
      simpa [g] using hh
    have hzero : (d : ℤ) * c = 0 := by
      rw [← telescoping_const f M c hm d, per M (le_max_left _ _), sub_self]
    have hc₀ : c = 0 := (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hd.ne')
    refine ⟨M, f M, fun n hn => ?_⟩
    have hh := telescoping_const f M c hm (n - M).toNat
    rw [show M + ((n - M).toNat : ℤ) = n by omega, hc₀, mul_zero] at hh
    omega

private theorem dvd_of_constant_shift (d : ℕ) (hd : 0 < d) (f : ℤ → ℤ) (N c : ℤ)
    (hs : ∀ n ≥ N, f (n + d) - f n = c)
    (hf : ∀ n ≥ N, diff 4 f n = 0) : (d : ℤ) ∣ c := by
  let g : ℤ → ℤ := fun n => f n - f (n - 1)
  have pg : ∀ n ≥ N + 1, g (n + d) = g n := by
    intro n hn
    have h₀ := hs n (by omega)
    have h₁ := hs (n - 1) (by omega)
    dsimp [g]
    rw [show n + (d : ℤ) - 1 = n - 1 + d by ring]
    omega
  obtain ⟨B, e, he⟩ := periodic_polynomial_constant d hd 3 g (N + 1) pg
    (fun n hn => hf n (by omega))
  let M := max N B
  have hm : ∀ n ≥ M, f (n + 1) - f n = e := by
    intro n hn
    have hh := he (n + 1) (by dsimp [M] at hn; omega)
    simpa [g] using hh
  exact ⟨e, (hs M (le_max_left _ _)).symm.trans (telescoping_const f M e hm d)⟩

private theorem H_mixed_difference (a b c t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : 0 ≤ t) :
    H (t + a + b + c) - H (t + a + b) - H (t + a + c) - H (t + b + c) +
      H (t + a) + H (t + b) + H (t + c) - H t = a * b * c := by
  have h₁ := H_cubic (t + a + b + c) (by omega)
  have h₂ := H_cubic (t + a + b) (by omega)
  have h₃ := H_cubic (t + a + c) (by omega)
  have h₄ := H_cubic (t + b + c) (by omega)
  have h₅ := H_cubic (t + a) (by omega)
  have h₆ := H_cubic (t + b) (by omega)
  have h₇ := H_cubic (t + c) (by omega)
  have h₈ := H_cubic t ht
  have h : 6 * (H (t + a + b + c) - H (t + a + b) - H (t + a + c) - H (t + b + c) +
      H (t + a) + H (t + b) + H (t + c) - H t - a * b * c) = 0 := by
    ring_nf
    linear_combination h₁ - h₂ - h₃ - h₄ + h₅ + h₆ + h₇ - h₈
  omega

end Arithmetic

set_option maxHeartbeats 800000 in
private theorem plucker_divisibility (S : Fin 6 → R) (dg : Fin 6 → ℕ)
    (hS : ∀ i, (S i).IsHomogeneous (dg i))
    (hpl : S 0 * S 5 - S 1 * S 4 + S 2 * S 3 = 0)
    (hzero : ∀ x : Fin 4 → ℂ, x ≠ 0 → ∃ i, eval x (S i) ≠ 0)
    (h₁ : dg 0 + dg 5 = dg 1 + dg 4) (h₂ : dg 0 + dg 5 = dg 2 + dg 3)
    (hd : 0 < dg 0 + dg 5) : dg 0 + dg 5 ∣ dg 0 * dg 1 * dg 2 := by
  let dn : ℕ := dg 0 + dg 5
  let a : ℤ := dg 0
  let b : ℤ := dg 1
  let c : ℤ := dg 2
  let d : ℤ := dn
  let we := evenWeights a b c d
  let wo := oddWeights a b c d
  let A := (leftMatrix S).mulVecLin
  let B := (rightMatrix S).mulVecLin
  have ha : 0 ≤ a := Int.natCast_nonneg _
  have hb : 0 ≤ b := Int.natCast_nonneg _
  have hc : 0 ≤ c := Int.natCast_nonneg _
  have hA : RespectsDegrees we wo 0 A := by
    apply respects_mulVec
    simpa [we, wo, a, b, c, d, dn] using leftMatrix_homogeneous S dg hS h₁ h₂
  have hB : RespectsDegrees wo we d B := by
    apply respects_mulVec
    simpa [we, wo, a, b, c, d, dn] using rightMatrix_homogeneous S dg hS h₁ h₂
  have hrel : S 0 * S 5 + S 1 * (-S 4) + S 2 * S 3 = 0 := by
    simpa [sub_eq_add_neg] using hpl
  have hmAB : leftMatrix S * rightMatrix S = 0 := by
    simpa only [hrel, zero_smul] using even_odd_mul (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3)
  have hmBA : rightMatrix S * leftMatrix S = 0 := by
    simpa only [hrel, zero_smul] using odd_even_mul (S 0) (S 1) (S 2) (S 5) (-S 4) (S 3)
  have hexA : LinearMap.range B ≤ LinearMap.ker A := by
    rintro _ ⟨v, rfl⟩
    change (leftMatrix S).mulVec ((rightMatrix S).mulVec v) = 0
    rw [Matrix.mulVec_mulVec, hmAB, Matrix.zero_mulVec]
  have hexB : LinearMap.range A ≤ LinearMap.ker B := by
    rintro _ ⟨v, rfl⟩
    change (rightMatrix S).mulVec ((leftMatrix S).mulVec v) = 0
    rw [Matrix.mulVec_mulVec, hmBA, Matrix.zero_mulVec]
  obtain ⟨NA, hNA⟩ := high_exact_pieces A B hB hexA S hzero (left_cycle_smul S)
  obtain ⟨NB, hNB⟩ := high_exact_pieces B A hA hexB S hzero (right_cycle_smul S)
  let N := pieceDim we (LinearMap.range B)
  have hN : ∃ NN : ℤ, ∀ n ≥ NN, diff 4 N n = 0 := by
    have hg : IsGraded we (LinearMap.range B) := by
      rw [← Submodule.map_top]
      exact graded_map hB (fun _ _ _ => Submodule.mem_top)
    obtain ⟨NN, hNN⟩ := hilbert_finite_difference Finset.univ we (LinearMap.range B) ⊥ hg
      (by intro m v hv; have : v = 0 := hv; simp [this]) bot_le (by simp)
    refine ⟨NN, fun n hn => ?_⟩
    have h := hNN n hn
    rw [show (Finset.univ : Finset (Fin 4)).card = 4 by decide] at h
    have he : hilbert we (LinearMap.range B) ⊥ = N := by
      funext m
      have hz : pieceDim we ⊥ m = 0 := by rw [pieceDim, piece_bot]; simp [finrank_bot]
      rw [hilbert, hz, sub_zero]
    rw [he] at h
    exact h
  obtain ⟨NN, hNN⟩ := hN
  let G : ℤ → ℤ := fun n => N n -
    (H (n + (-4*d+a)) - (H (n + (-4*d)) - H (n + (-4*d+b)) - H (n + (-4*d+c))))
  let M := max (max NA NB) (max NN (4 + 4*d))
  have hg4 : ∀ n ≥ M, diff 4 G n = 0 := by
    intro n hn
    dsimp only [M] at hn
    simp only [G, diff_sub, diff_translate, hNN n (by omega),
      H_diff_four (n + (-4*d+a)) (by omega), H_diff_four (n + (-4*d)) (by omega),
      H_diff_four (n + (-4*d+b)) (by omega), H_diff_four (n + (-4*d+c)) (by omega),
      sub_zero]
  have hshift : ∀ n ≥ M, G (n + d) - G n = a * b * c := by
    intro n hn
    dsimp only [M] at hn
    have he := dimension_range_ker hA n
    have ho := dimension_range_ker hB n
    rw [add_zero] at he
    unfold pieceDim at he ho
    rw [hNA n (by omega)] at he
    rw [hNB n (by omega)] at ho
    change pieceDim we ⊤ n = N n + pieceDim wo (LinearMap.range A) n at he
    change pieceDim wo ⊤ n = pieceDim wo (LinearMap.range A) n + N (n + d) at ho
    rw [dimension_top] at he ho
    simp [we, wo, evenWeights, oddWeights, Fin.sum_univ_four] at he ho
    have hm := H_mixed_difference a b c (n - 4*d) ha hb hc (by omega)
    dsimp only [G]
    ring_nf at he ho hm ⊢
    linarith only [he, ho, hm]
  have hh := dvd_of_constant_shift dn hd G M (a * b * c) hshift hg4
  dsimp only [dn, a, b, c] at hh
  exact_mod_cast hh

end OMA.Mo247379

theorem OMA.solution : type_of% @OMA.S_mo_247379.main := by
  intro S dg hS hpl hzero h₁ h₂
  by_cases hd : 0 < dg 0 + dg 5
  · exact OMA.Mo247379.plucker_divisibility S dg (fun i => (hS i).2) hpl hzero h₁ h₂ hd
  · have ha : dg 0 = 0 := by omega
    simp [ha]
