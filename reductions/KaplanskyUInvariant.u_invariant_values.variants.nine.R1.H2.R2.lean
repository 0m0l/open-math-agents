import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1
import Mathlib

/-!
Reduction of the single-extension step using Izhboldin, Fields of u-invariant 9,
Lemma 7.9 and the nine-dimensional case of Theorem 7.3.

Credit: @eskrishnaram-ai
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2

open QuadraticMap

/- For an anisotropic ten-form, pass to a countable extension where the essential
nine-form remains essential and the ten-form has a nine-dimensional subform d
outside the similarity class of a modulo the fourth power of the fundamental
ideal. It suffices to treat ten-forms whose coordinate subforms all lie in that
class. The predicate W expresses membership in this class by adding hyperbolic
planes to both sides of a sum of scaled four-fold Pfister forms. -/
def H1 : Prop :=
  let E (F : Type) [Field F] (a : Fin 9 → F) : Prop :=
    (∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
    (∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : F, p ≠ 0 → q ≠ 0 → IsEmpty (CliffordAlgebra.even (weightedSumSquares F a) ≃ₐ[F]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))
  let W (F : Type) [Field F] (a d : Fin 9 → F) : Prop :=
    ∃ (c : F) (m r s : ℕ) (u : Fin m → Fin 4 → F) (v : Fin m → F),
      c ≠ 0 ∧ (∀ k j, u k j ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
      ((weightedSumSquares F (Sum.elim d (fun i => -c * a i))).prod
        (weightedSumSquares F (fun p : Fin r × Bool => if p.2 then (1 : F) else -1))).Equivalent
      ((weightedSumSquares F (fun p : Fin m × (Fin 4 → Bool) =>
        v p.1 * ∏ j : Fin 4, if p.2 j then u p.1 j else 1)).prod
        (weightedSumSquares F (fun p : Fin s × Bool => if p.2 then (1 : F) else -1)))
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K), E K a →
    ∀ b : Fin 10 → K, (∀ x : Fin 10 → K, (∑ j, b j * x j ^ 2) = 0 → x = 0) →
      (∀ k : Fin 10, W K a (b ∘ k.succAbove)) →
      ∃ (F : Type) (_ : Field F) (_ : Countable F) (f : K →+* F)
        (d : Fin 9 → F) (M : Fin 10 → Fin 9 → F),
        (∀ i, d i ≠ 0) ∧ (∀ i k, (∑ j, f (b j) * M j i * M j k) =
          if i = k then d i else 0) ∧ E F (f ∘ a) ∧ ¬ W F (f ∘ a) d

/- In the function field of a nondegenerate nine-form outside that class, the
essential nine-form remains essential. The seven free coordinates and one
quadratic coordinate describe an affine chart of that function field. -/
def H2 : Prop :=
  let E (F : Type) [Field F] (a : Fin 9 → F) : Prop :=
    (∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
    (∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : F, p ≠ 0 → q ≠ 0 → IsEmpty (CliffordAlgebra.even (weightedSumSquares F a) ≃ₐ[F]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))
  let W (F : Type) [Field F] (a d : Fin 9 → F) : Prop :=
    ∃ (c : F) (m r s : ℕ) (u : Fin m → Fin 4 → F) (v : Fin m → F),
      c ≠ 0 ∧ (∀ k j, u k j ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
      ((weightedSumSquares F (Sum.elim d (fun i => -c * a i))).prod
        (weightedSumSquares F (fun p : Fin r × Bool => if p.2 then (1 : F) else -1))).Equivalent
      ((weightedSumSquares F (fun p : Fin m × (Fin 4 → Bool) =>
        v p.1 * ∏ j : Fin 4, if p.2 j then u p.1 j else 1)).prod
        (weightedSumSquares F (fun p : Fin s × Bool => if p.2 then (1 : F) else -1)))
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a d : Fin 9 → K),
    E K a → (∀ i, d i ≠ 0) → ¬ W K a d →
    ∀ (L : Type) [Field L] [Algebra K L] (t : Fin 7 → L) (z : L),
      AlgebraicIndependent K t →
      (∑ i : Fin 7, algebraMap K L (d i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (d 7) + algebraMap K L (d 8) * z ^ 2 = 0 →
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ →
      E L (algebraMap K L ∘ a)

lemma diagonal_embedding_pair {F : Type*} [Field F]
    {b : Fin 10 → F} {d : Fin 9 → F} {M : Fin 10 → Fin 9 → F}
    (hM : ∀ i k, (∑ j, b j * M j i * M j k) = if i = k then d i else 0)
    (x z : Fin 9 → F) :
    (∑ j, b j * (∑ i, M j i * x i) * (∑ k, M j k * z k)) =
      ∑ i, d i * x i * z i := by
  classical
  calc
    _ = ∑ j : Fin 10, ∑ i : Fin 9, ∑ k : Fin 9, (b j * M j i * M j k) * x i * z k := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i : Fin 9, ∑ k : Fin 9, (∑ j : Fin 10, b j * M j i * M j k) * x i * z k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [hM, ite_mul]

lemma diagonal_embedding_coordinate {F : Type*} [Field F]
    (b : Fin 10 → F) (s : Fin 9 ↪ Fin 10) (i k : Fin 9) :
    (∑ j : Fin 10, b j * (if j = s i then 1 else 0) * (if j = s k then 1 else 0)) =
      if i = k then b (s i) else 0 := by
  classical
  by_cases h : i = k
  · subst k
    simp [mul_ite]
  · simp [mul_ite, s.injective.eq_iff, h, Ne.symm h]

lemma diagonal_embedding_isotropic {F L : Type*} [Field F] [Field L] (g : F →+* L)
    {b : Fin 10 → F} {d : Fin 9 → F} {M : Fin 10 → Fin 9 → F}
    (hd : ∀ i, d i ≠ 0)
    (hM : ∀ i k, (∑ j, b j * M j i * M j k) = if i = k then d i else 0)
    {x : Fin 9 → L} (hx : x ≠ 0) (hzero : ∑ i, g (d i) * x i ^ 2 = 0) :
    ∃ y : Fin 10 → L, y ≠ 0 ∧ (∑ j, g (b j) * y j ^ 2) = 0 := by
  classical
  have h : ∀ i k, (∑ j, g (b j) * g (M j i) * g (M j k)) =
      if i = k then g (d i) else 0 := by
    intro i k
    simpa only [map_sum, map_mul, apply_ite g, map_zero] using congrArg g (hM i k)
  let y : Fin 10 → L := fun j => ∑ i, g (M j i) * x i
  refine ⟨y, ?_, ?_⟩
  · intro hy
    apply hx
    ext i
    let e : Fin 9 → L := fun k => if k = i then 1 else 0
    have hz := diagonal_embedding_pair h x e
    change (∑ j : Fin 10, g (b j) * y j * (∑ k, g (M j k) * e k)) =
      ∑ k, g (d k) * x k * e k at hz
    have hz' : g (d i) * x i = 0 := by
      simpa [hy, e, mul_ite] using hz.symm
    exact (mul_eq_zero.mp hz').resolve_left ((map_ne_zero g).mpr (hd i))
  · have hz := diagonal_embedding_pair h x x
    change (∑ j : Fin 10, g (b j) * y j * y j) = ∑ i, g (d i) * x i * x i at hz
    simpa only [pow_two, ← mul_assoc] using hz.trans (by simpa only [pow_two, ← mul_assoc] using hzero)

-- Adapted to dimension nine from markgoho, Left to Solve PR 122507.
lemma exists_nine_quadric_chart (K : Type) [Field K] [Countable K] (b : Fin 9 → K) (h9 : b 8 ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Countable L) (t : Fin 7 → L) (z : L),
      AlgebraicIndependent K t ∧
      (∑ i : Fin 7, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 7) + algebraMap K L (b 8) * z ^ 2 = 0 ∧
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ := by
  let R := MvPolynomial (Fin 7) K
  let E := FractionRing R
  let W := AlgebraicClosure E
  have hR : Cardinal.mk R ≤ Cardinal.aleph0 := by
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    simp [Cardinal.mk_le_aleph0]
  have : Countable R := Cardinal.mk_le_aleph0_iff.1 hR
  have : Countable E :=
    (IsLocalization.mk'_surjective (nonZeroDivisors R) (S := E)).countable
  have hW : Cardinal.mk W ≤ Cardinal.aleph0 := by
    refine (Algebra.IsAlgebraic.cardinalMk_le_max E W).trans ?_
    simp [Cardinal.mk_le_aleph0]
  have : Countable W := Cardinal.mk_le_aleph0_iff.1 hW
  let T : Fin 7 → W := fun i => algebraMap E W (algebraMap R E (MvPolynomial.X i))
  have hT : AlgebraicIndependent K T := by
    have hinj : Function.Injective (algebraMap R W) := by
      rw [IsScalarTower.algebraMap_eq R E W]
      exact (algebraMap E W).injective.comp (IsFractionRing.injective R E)
    have hX := MvPolynomial.algebraicIndependent_X (Fin 7) K
    have := hX.map' (f := IsScalarTower.toAlgHom K R W) hinj
    exact this
  obtain ⟨Z, hZ⟩ := IsAlgClosed.exists_pow_nat_eq
    (-((∑ i : Fin 7, algebraMap K W (b i.castSucc.castSucc) * T i ^ 2) + algebraMap K W (b 7)) /
      algebraMap K W (b 8)) (n := 2) (by norm_num)
  have h9' : algebraMap K W (b 8) ≠ 0 := by simpa using h9
  let L : IntermediateField K W := IntermediateField.adjoin K (Set.range T ∪ {Z})
  have mT : ∀ i, T i ∈ L := fun i =>
    IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
  have mZ : Z ∈ L := IntermediateField.subset_adjoin K _ (Or.inr rfl)
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun i => ⟨T i, mT i⟩, ⟨Z, mZ⟩,
    ?_, ?_, ?_⟩
  · exact AlgebraicIndependent.of_comp L.val hT
  · apply L.val.injective
    simp only [map_add, map_sum, map_mul, map_pow, map_zero]
    change (∑ i : Fin 7, algebraMap K W (b i.castSucc.castSucc) * T i ^ 2) +
      algebraMap K W (b 7) + algebraMap K W (b 8) * Z ^ 2 = 0
    rw [hZ, mul_div_assoc', mul_div_cancel_left₀ _ h9']
    ring
  · apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    congr 1
    rw [Set.image_union, Set.image_singleton, ← Set.range_comp]
    rfl

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1.H2 := by
  classical
  intro h₁ h₂ K _ _ _ a _ hani hpf hcl b hb0
  by_cases hb : ∃ y : Fin 10 → K, y ≠ 0 ∧ (∑ j, b j * y j ^ 2) = 0
  · exact ⟨K, inferInstance, inferInstance, RingHom.id K, hb, hani, hpf, hcl⟩
  have hba : ∀ x : Fin 10 → K, (∑ j, b j * x j ^ 2) = 0 → x = 0 :=
    fun x hx => not_not.mp (fun hn => hb ⟨x, hn, hx⟩)
  let W (F : Type) [Field F] (a d : Fin 9 → F) : Prop :=
    ∃ (c : F) (m r s : ℕ) (u : Fin m → Fin 4 → F) (v : Fin m → F),
      c ≠ 0 ∧ (∀ k j, u k j ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
      ((weightedSumSquares F (Sum.elim d (fun i => -c * a i))).prod
        (weightedSumSquares F (fun p : Fin r × Bool => if p.2 then (1 : F) else -1))).Equivalent
      ((weightedSumSquares F (fun p : Fin m × (Fin 4 → Bool) =>
        v p.1 * ∏ j : Fin 4, if p.2 j then u p.1 j else 1)).prod
        (weightedSumSquares F (fun p : Fin s × Bool => if p.2 then (1 : F) else -1)))
  have hs : ∀ k : Fin 10, Function.Injective k.succAbove := fun k => Fin.succAbove_right_injective
  have hsection : ∃ (F : Type) (_ : Field F) (_ : Countable F) (f : K →+* F)
      (d : Fin 9 → F) (M : Fin 10 → Fin 9 → F),
      (∀ i, d i ≠ 0) ∧
      (∀ i k, (∑ j, f (b j) * M j i * M j k) = if i = k then d i else 0) ∧
      (∀ x : Fin 9 → F, (∑ i, f (a i) * x i ^ 2) = 0 → x = 0) ∧
      (∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
        ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
          ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, f (a i) * x i ^ 2) ∧
      (∀ p q : F, p ≠ 0 → q ≠ 0 → IsEmpty (CliffordAlgebra.even
        (weightedSumSquares F (f ∘ a)) ≃ₐ[F] Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))) ∧
      ¬ W F (f ∘ a) d := by
    by_cases hall : ∀ k : Fin 10, W K a (b ∘ k.succAbove)
    · obtain ⟨F, _, _, f, d, M, hd, hM, hE, hW⟩ := h₁ K a ⟨hani, hpf, hcl⟩ b hba hall
      exact ⟨F, inferInstance, inferInstance, f, d, M, hd, hM, hE.1, hE.2.1, hE.2.2, hW⟩
    · obtain ⟨k, hk⟩ := not_forall.mp hall
      let s : Fin 9 ↪ Fin 10 := ⟨k.succAbove, hs k⟩
      exact ⟨K, inferInstance, inferInstance, RingHom.id K, b ∘ s,
        fun j i => if j = s i then 1 else 0, fun i => hb0 (s i),
        diagonal_embedding_coordinate b s, hani, hpf, hcl, hk⟩
  obtain ⟨F, _, _, f, d, M, hd, hM, haniF, hpfF, hclF, hW⟩ := hsection
  have : NeZero (2 : F) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero f).mpr (NeZero.ne (2 : K))⟩
  obtain ⟨L, _, _, _, t, z, ht, hz, hgen⟩ := exists_nine_quadric_chart F d (hd 8)
  have hEL := h₂ F (f ∘ a) d ⟨haniF, hpfF, hclF⟩ hd hW L t z ht hz hgen
  let x : Fin 9 → L := Fin.snoc (Fin.snoc t 1 : Fin 8 → L) z
  have hx : x ≠ 0 := by
    intro he
    have h := congrFun he (Fin.last 7).castSucc
    simp only [x, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply] at h
    exact one_ne_zero h
  have hzero : (∑ i, algebraMap F L (d i) * x i ^ 2) = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [x, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    exact hz
  let g := algebraMap F L
  obtain ⟨y, hy, hyzero⟩ := diagonal_embedding_isotropic g (b := fun j => f (b j)) hd hM hx hzero
  exact ⟨L, inferInstance, inferInstance, g.comp f, ⟨y, hy, hyzero⟩, hEL⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2
