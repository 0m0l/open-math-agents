import OMAStatements.S_arxiv_2601_04431

-- Reduction R1 of arxiv-2601.04431: Abstract W*-Pedersen Conjecture (Conjecture 1.3).
-- Unconditionally proves three foundational results:
--   1. mem_iff_commute_of_isMASA: every MASA equals its own commutant.
--   2. case_commutative: the equivalence holds for every commutative C*-algebra.
--   3. case_finiteDimensional: the equivalence holds for every finite-dimensional C*-algebra.
-- Splits the remaining infinite-dimensional non-commutative case into:
--   H1: predual descent to every MASA under separately weak*-continuous multiplication,
--   H2: Sakai separate weak*-continuity of multiplication and Pedersen's W*-conjecture
--       for infinite-dimensional non-commutative C*-algebras.
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2601_04431_R1

private lemma mem_of_isSelfAdjoint_commute {A : Type} [CStarAlgebra A]
    (S : StarSubalgebra ℂ A) (hS : OMA.S_arxiv_2601_04431.IsMASA S)
    {x : A} (hx_sa : star x = x) (hx_comm : ∀ s ∈ S, x * s = s * x) : x ∈ S := by
  let s : Set A := insert x (S : Set A)
  have hs_comm : ∀ u ∈ s, ∀ v ∈ s, u * v = v * u := by
    intro u hu v hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · rfl
      · exact hx_comm v hv
    · rcases hv with rfl | hv
      · exact (hx_comm u hu).symm
      · exact congrArg Subtype.val (hS.2.1 ⟨u, hu⟩ ⟨v, hv⟩)
  have hs_star : ∀ v ∈ s, star v ∈ s := by
    intro v hv
    rcases hv with hv | hv
    · rw [hv, hx_sa]
      exact Set.mem_insert x (S : Set A)
    · exact Set.mem_insert_of_mem x (S.star_mem' hv)
  let T : StarSubalgebra ℂ A := StarAlgebra.adjoin ℂ s
  have hT_mc : IsMulCommutative T :=
    StarAlgebra.isMulCommutative_adjoin ℂ hs_comm (fun u hu v hv => hs_comm u hu (star v) (hs_star v hv))
  have hST : S ≤ T := by
    intro u hu
    exact StarAlgebra.subset_adjoin ℂ s (Set.mem_insert_of_mem x hu)
  have hT_comm : ∀ u v : T, u * v = v * u := isMulCommutative_iff.mp hT_mc
  have hTS : T ≤ S := hS.2.2 T hST hT_comm
  exact hTS (StarAlgebra.subset_adjoin ℂ s (Set.mem_insert x (S : Set A)))

/-- Every maximal abelian star-subalgebra of a C*-algebra equals its own commutant. -/
theorem mem_iff_commute_of_isMASA {A : Type} [CStarAlgebra A]
    (S : StarSubalgebra ℂ A) (hS : OMA.S_arxiv_2601_04431.IsMASA S) (a : A) :
    a ∈ S ↔ ∀ s ∈ S, a * s = s * a := by
  constructor
  · intro ha s hs
    exact congrArg Subtype.val (hS.2.1 ⟨a, ha⟩ ⟨s, hs⟩)
  · intro hcomm
    have hstar_comm : ∀ s ∈ S, star a * s = s * star a := by
      intro s hs
      have h1 : a * star s = star s * a := hcomm (star s) (S.star_mem' hs)
      have h2 := congrArg star h1
      simpa [star_mul, star_star] using h2.symm
    let x : A := ((1 / 2 : ℂ)) • (a + star a)
    let y : A := (-(Complex.I / 2)) • (a - star a)
    have hx_sa : star x = x := by
      simp only [x, star_smul, star_add, star_star]
      have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [hhalf, add_comm]
    have hy_sa : star y = y := by
      simp only [y, star_smul, star_sub, star_star]
      have hcoeff : star (-(Complex.I / 2)) = Complex.I / 2 := by
        simp [neg_div]
      rw [hcoeff, ← neg_sub a (star a), smul_neg, ← neg_smul]
    have hx_comm : ∀ s ∈ S, x * s = s * x := by
      intro s hs
      simp only [x, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
        hcomm s hs, hstar_comm s hs]
    have hy_comm : ∀ s ∈ S, y * s = s * y := by
      intro s hs
      simp only [y, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub,
        hcomm s hs, hstar_comm s hs]
    have hxS : x ∈ S := mem_of_isSelfAdjoint_commute S hS hx_sa hx_comm
    have hyS : y ∈ S := mem_of_isSelfAdjoint_commute S hS hy_sa hy_comm
    have hdecomp : x + Complex.I • y = a := by
      simp only [x, y, smul_smul]
      have hc : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
        calc
          Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = -(-1) / 2 := by rw [Complex.I_mul_I]
          _ = (1 / 2 : ℂ) := by ring
      rw [hc, ← smul_add]
      have hsum : a + star a + (a - star a) = (2 : ℂ) • a := by
        rw [two_smul]
        abel
      rw [hsum, smul_smul]
      norm_num
    rw [← hdecomp]
    exact S.add_mem hxS (S.smul_mem hyS Complex.I)

/-- Unconditional verification of the W*-Pedersen equivalence for commutative C*-algebras. -/
theorem case_commutative (A : Type) [CStarAlgebra A] (hcomm : ∀ a b : A, a * b = b * a) :
    OMA.S_arxiv_2601_04431.HasPredual A ↔
      ∀ S : StarSubalgebra ℂ A, OMA.S_arxiv_2601_04431.IsMASA S →
        OMA.S_arxiv_2601_04431.HasPredual S := by
  have htop_masa : OMA.S_arxiv_2601_04431.IsMASA (⊤ : StarSubalgebra ℂ A) :=
    ⟨by simp, fun a b => Subtype.ext (hcomm a.1 b.1), fun _ _ _ => le_top⟩
  have huniq : ∀ S : StarSubalgebra ℂ A, OMA.S_arxiv_2601_04431.IsMASA S → S = ⊤ := by
    intro S hS
    exact le_antisymm le_top (hS.2.2 ⊤ le_top (fun a b => Subtype.ext (hcomm a.1 b.1)))
  let eTop : (⊤ : StarSubalgebra ℂ A) ≃ₗᵢ[ℂ] A :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  constructor
  · intro ⟨E, _, _, _, ⟨e⟩⟩ S hS
    obtain rfl : S = ⊤ := huniq S hS
    exact ⟨E, inferInstance, inferInstance, inferInstance, ⟨eTop.trans e⟩⟩
  · intro h
    obtain ⟨E, _, _, _, ⟨e⟩⟩ := h ⊤ htop_masa
    exact ⟨E, inferInstance, inferInstance, inferInstance, ⟨eTop.symm.trans e⟩⟩

private lemma finiteDimensional_and_finrank_strongDual (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [Module.Finite ℂ W] :
    Module.Finite ℂ (StrongDual ℂ W) ∧ Module.finrank ℂ (StrongDual ℂ W) = Module.finrank ℂ W := by
  let e : Module.Dual ℂ W ≃ₗ[ℂ] StrongDual ℂ W := LinearMap.toContinuousLinearMap
  have hfin : Module.Finite ℂ (StrongDual ℂ W) := Module.Finite.equiv e
  have hrank : Module.finrank ℂ (StrongDual ℂ W) = Module.finrank ℂ W := by
    rw [← e.finrank_eq, Subspace.dual_finrank_eq]
  exact ⟨hfin, hrank⟩

private lemma hasPredual_of_finiteDimensional (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Module.Finite ℂ V] :
    OMA.S_arxiv_2601_04431.HasPredual V := by
  obtain ⟨hfin1, hrank1⟩ := finiteDimensional_and_finrank_strongDual V
  have : Module.Finite ℂ (StrongDual ℂ V) := hfin1
  obtain ⟨hfin2, hrank2⟩ := finiteDimensional_and_finrank_strongDual (StrongDual ℂ V)
  have : Module.Finite ℂ (StrongDual ℂ (StrongDual ℂ V)) := hfin2
  have hdim : Module.finrank ℂ V = Module.finrank ℂ (StrongDual ℂ (StrongDual ℂ V)) := by
    rw [hrank2, hrank1]
  let li : V →ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ V) := NormedSpace.inclusionInDoubleDualLi ℂ
  exact ⟨StrongDual ℂ V, inferInstance, inferInstance, inferInstance,
    ⟨li.toLinearIsometryEquiv hdim⟩⟩

/-- Unconditional verification of the W*-Pedersen equivalence for finite-dimensional C*-algebras. -/
theorem case_finiteDimensional (A : Type) [CStarAlgebra A] [Module.Finite ℂ A] :
    OMA.S_arxiv_2601_04431.HasPredual A ↔
      ∀ S : StarSubalgebra ℂ A, OMA.S_arxiv_2601_04431.IsMASA S →
        OMA.S_arxiv_2601_04431.HasPredual S := by
  constructor
  · intro _ S _
    have : Module.Finite ℂ S :=
      Module.Finite.of_injective S.toSubalgebra.val.toLinearMap Subtype.val_injective
    exact hasPredual_of_finiteDimensional S
  · intro _
    exact hasPredual_of_finiteDimensional A

def H1 : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (e : A ≃ₗᵢ[ℂ] (E →L[ℂ] ℂ)),
    (∀ (s : A) (x : E), ∃ y₁ y₂ : E, ∀ a : A, e (a * s) x = e a y₁ ∧ e (s * a) x = e a y₂) →
    ∀ S : StarSubalgebra ℂ A, OMA.S_arxiv_2601_04431.IsMASA S →
      OMA.S_arxiv_2601_04431.HasPredual S

def H2 : Prop :=
  ∀ (A : Type) [CStarAlgebra A],
    ¬ Module.Finite ℂ A → (∃ a b : A, a * b ≠ b * a) →
    (OMA.S_arxiv_2601_04431.HasPredual A →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
        (e : A ≃ₗᵢ[ℂ] (E →L[ℂ] ℂ)),
        ∀ (s : A) (x : E), ∃ y₁ y₂ : E, ∀ a : A, e (a * s) x = e a y₁ ∧ e (s * a) x = e a y₂) ∧
    ((∀ S : StarSubalgebra ℂ A, OMA.S_arxiv_2601_04431.IsMASA S →
        OMA.S_arxiv_2601_04431.HasPredual S) →
      OMA.S_arxiv_2601_04431.HasPredual A)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_04431.main := by
  intro h1 h2 A _
  by_cases hfin : Module.Finite ℂ A
  · exact case_finiteDimensional A
  · by_cases hcomm : ∀ a b : A, a * b = b * a
    · exact case_commutative A hcomm
    · have hnc : ∃ a b : A, a * b ≠ b * a := by
        push Not at hcomm
        exact hcomm
      obtain ⟨hsakai, hped⟩ := h2 A hfin hnc
      refine ⟨fun hpre S hS => ?_, hped⟩
      obtain ⟨E, _, _, _, e, hmul⟩ := hsakai hpre
      exact h1 A E e hmul S hS

end OMA.R_arxiv_2601_04431_R1
