-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2407_01164_R1
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
Complete proof of hypothesis `H1` of reduction `R1` for arxiv-2407.01164:
every finitely torsion-generated group `G` elementarily equivalent to the
infinite dihedral group `DihedralGroup 0` in the first-order language of groups
is itself isomorphic to `DihedralGroup 0`, and therefore a Coxeter group.

Outline:
1. Transport elementary equivalence from `W ≃* DihedralGroup 0` to obtain
   `DihedralGroup 0 ≅[groupLanguage] G`.
2. Express the rotation subgroup `A(M) = {g | g = 1 ∨ g * g ≠ 1}` by a
   first-order formula and transfer four properties from `DihedralGroup 0` to `G`:
   - `A(G)` is an abelian subgroup;
   - `A(G)` has index 2 and every element outside `A(G)` is an involution
     inverting `A(G)` by conjugation;
   - `A(G)` is torsion-free (`a ^ (k + 1) = 1 → a = 1` for all `k : ℕ`);
   - squares in `A(G)` have index 2 in `A(G)`.
3. Use `FinitelyTorsionGenerated G` to show `A(G)` is finitely generated:
   every nontrivial torsion generator lies outside `A(G)`, and the pairwise
   products with a fixed nontrivial generator `s0` generate `A(G)`.
4. Apply the PID structure theorem (`Module.basisOfFiniteTypeTorsionFree'`) to
   `Additive A(G)` over `ℤ` to obtain an isomorphism `Additive A(G) ≃ₗ[ℤ] (Fin r → ℤ)`.
   The index-2 squares property forces `r = 1`, hence `Additive A(G) ≃+ ℤ`.
5. Reconstruct an explicit isomorphism `DihedralGroup 0 ≃* G`, prove directly
   that `DihedralGroup 0` is the Coxeter group of the `2 × 2` matrix with
   off-diagonal entry `0` (infinity), and transport `IsCoxeterGroup` to `G`.
-/

namespace OMA.Proof_arxiv_2407_01164_R1_H1

private abbrev L : FirstOrder.Language := OMA.S_arxiv_2407_01164.groupLanguage

/-! ### Part 1: First-order equivalence from group isomorphism -/

private def mulEquivToLEquiv {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    @FirstOrder.Language.Equiv L H₁ H₂
      (OMA.S_arxiv_2407_01164.groupStructure H₁)
      (OMA.S_arxiv_2407_01164.groupStructure H₂) := by
  letI := OMA.S_arxiv_2407_01164.groupStructure H₁
  letI := OMA.S_arxiv_2407_01164.groupStructure H₂
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} s x => by
        cases s with
        | one => exact map_one e
        | inv => exact map_inv e (x 0)
        | mul => exact map_mul e (x 0) (x 1)
      map_rel' := fun r _ => nomatch r }

private lemma elementarilyEquivalent_of_mulEquiv {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) :
    @FirstOrder.Language.ElementarilyEquivalent L H₁ H₂
      (OMA.S_arxiv_2407_01164.groupStructure H₁)
      (OMA.S_arxiv_2407_01164.groupStructure H₂) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure H₁
  let _ := OMA.S_arxiv_2407_01164.groupStructure H₂
  exact FirstOrder.Language.StrongHomClass.elementarilyEquivalent (mulEquivToLEquiv e)

/-! ### Part 2: First-order terms, formulas, and transfer from `DihedralGroup 0` -/

private def tOne {n : ℕ} : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Term.func (L := L) OMA.S_arxiv_2407_01164.GroupSymbol.one Fin.elim0

private def tVar {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Term.var (Sum.inr i)

private def tInv {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Functions.apply₁ (L := L) OMA.S_arxiv_2407_01164.GroupSymbol.inv t

private def tMul {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Functions.apply₂ (L := L) OMA.S_arxiv_2407_01164.GroupSymbol.mul t₁ t₂

private def tPow {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : ℕ → L.Term (Empty ⊕ Fin n)
  | 0 => tOne
  | k + 1 => tMul (tPow t k) t

private def InA {M : Type} [Group M] (g : M) : Prop :=
  g = 1 ∨ g * g ≠ 1

private def fInA {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  (t.bdEqual tOne) ⊔ ((tMul t t).bdEqual tOne).not

private lemma realize_tOne {M : Type} [Group M] {n : ℕ} (xs : Fin n → M) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tOne : L.Term (Empty ⊕ Fin n)) = 1 :=
  rfl

private lemma realize_tVar {M : Type} [Group M] {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tVar i) = xs i :=
  rfl

private lemma realize_tInv {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tInv t) =
      (@FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t)⁻¹ :=
  rfl

private lemma realize_tMul {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tMul t₁ t₂) =
      @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t₁ *
      @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t₂ :=
  rfl

private lemma realize_tPow {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) (k : ℕ) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tPow t k) =
      (@FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    rw [tPow, realize_tMul, ih, pow_succ]

private lemma realize_fInA {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.BoundedFormula.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      Empty n (fInA t) default xs ↔
      InA (@FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [fInA, InA, FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_tOne, realize_tMul]

private def z0 (k : ZMod 0) : ℤ := k

private def iz0 (k : ℤ) : ZMod 0 := k

private lemma inA_dihedral_iff (g : DihedralGroup 0) :
    InA g ↔ ∃ i : ZMod 0, g = DihedralGroup.r i := by
  cases g with
  | r i =>
    refine ⟨fun _ => ⟨i, rfl⟩, fun _ => ?_⟩
    by_cases hi : z0 i = 0
    · left
      have hi0 : i = 0 := hi
      subst hi0
      rfl
    · right
      intro h
      rw [DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq] at h
      have h0 : z0 i + z0 i = 0 := h
      omega
  | sr i =>
    constructor
    · rintro (h | h)
      · cases h
      · exact absurd (DihedralGroup.sr_mul_self i) h
    · rintro ⟨i', hi'⟩
      cases hi'

/-! #### Sentence S1: `A` is closed under multiplication and commutative -/

private def sentS1 : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    FirstOrder.Language.BoundedFormula.all <|
      (fInA (tVar (0 : Fin 2))).imp <|
        (fInA (tVar (1 : Fin 2))).imp <|
          fInA (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))) ⊓
            (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))).bdEqual
              (tMul (tVar (1 : Fin 2)) (tVar (0 : Fin 2)))

private lemma realize_sentS1 (M : Type) [Group M] :
    @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentS1 ↔
      ∀ x y : M, InA x → InA y → InA (x * y) ∧ x * y = y * x := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [sentS1, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_fInA, realize_tMul, realize_tVar]
  rfl

private lemma dihedral_realizes_sentS1 :
    @FirstOrder.Language.Sentence.Realize L (DihedralGroup 0)
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)) sentS1 := by
  rw [realize_sentS1]
  intro x y hx hy
  rcases (inA_dihedral_iff x).mp hx with ⟨i, rfl⟩
  rcases (inA_dihedral_iff y).mp hy with ⟨j, rfl⟩
  constructor
  · exact (inA_dihedral_iff _).mpr ⟨i + j, rfl⟩
  · rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]

/-! #### Sentence S2a: `A` has index 2 -/

private def sentS2a : L.Sentence :=
  FirstOrder.Language.BoundedFormula.ex <|
    (fInA (tVar (0 : Fin 1))).not ⊓
      FirstOrder.Language.BoundedFormula.all
        (fInA (tVar (1 : Fin 2)) ⊔ fInA (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))))

private lemma realize_sentS2a (M : Type) [Group M] :
    @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentS2a ↔
      ∃ s : M, ¬ InA s ∧ ∀ g : M, InA g ∨ InA (s * g) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [sentS2a, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_sup,
    realize_fInA, realize_tMul, realize_tVar]
  rfl

private lemma dihedral_realizes_sentS2a :
    @FirstOrder.Language.Sentence.Realize L (DihedralGroup 0)
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)) sentS2a := by
  rw [realize_sentS2a]
  refine ⟨DihedralGroup.sr 0, ?_, fun g => ?_⟩
  · rw [inA_dihedral_iff]
    rintro ⟨i, hi⟩
    cases hi
  · cases g with
    | r i => exact Or.inl ((inA_dihedral_iff _).mpr ⟨i, rfl⟩)
    | sr i =>
      right
      exact (inA_dihedral_iff _).mpr ⟨i - 0, rfl⟩

/-! #### Sentence S2b: every non-element of `A` inverts `A` -/

private def sentS2b : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    FirstOrder.Language.BoundedFormula.all <|
      (fInA (tVar (0 : Fin 2))).not.imp <|
        (fInA (tVar (1 : Fin 2))).imp <|
          (tMul (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))) (tVar (0 : Fin 2))).bdEqual
            (tInv (tVar (1 : Fin 2)))

private lemma realize_sentS2b (M : Type) [Group M] :
    @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentS2b ↔
      ∀ t a : M, ¬ InA t → InA a → t * a * t = a⁻¹ := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [sentS2b, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_fInA, realize_tMul, realize_tInv, realize_tVar]
  rfl

private lemma dihedral_realizes_sentS2b :
    @FirstOrder.Language.Sentence.Realize L (DihedralGroup 0)
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)) sentS2b := by
  rw [realize_sentS2b]
  intro t a ht ha
  rcases (inA_dihedral_iff a).mp ha with ⟨j, rfl⟩
  cases t with
  | r i => exact absurd ((inA_dihedral_iff _).mpr ⟨i, rfl⟩) ht
  | sr i =>
    rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r,
      DihedralGroup.r.injEq]
    ring

/-! #### Sentence S3 (family): `A` is torsion-free -/

private def sentS3 (k : ℕ) : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    (fInA (tVar (0 : Fin 1))).imp <|
      ((tPow (tVar (0 : Fin 1)) (k + 1)).bdEqual tOne).imp <|
        (tVar (0 : Fin 1)).bdEqual tOne

private lemma realize_sentS3 (M : Type) [Group M] (k : ℕ) :
    @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) (sentS3 k) ↔
      ∀ a : M, InA a → a ^ (k + 1) = 1 → a = 1 := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [sentS3, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_fInA, realize_tPow, realize_tOne, realize_tVar]
  rfl

private lemma dihedral_realizes_sentS3 (k : ℕ) :
    @FirstOrder.Language.Sentence.Realize L (DihedralGroup 0)
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)) (sentS3 k) := by
  rw [realize_sentS3]
  intro a ha hpow
  rcases (inA_dihedral_iff a).mp ha with ⟨i, rfl⟩
  rw [DihedralGroup.r_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at hpow
  have hi : z0 i * ((k + 1 : ℕ) : ℤ) = 0 := hpow
  have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hi0 : z0 i = 0 := (mul_eq_zero.mp hi).resolve_right hk
  have hi0' : i = 0 := hi0
  subst hi0'
  rfl

/-! #### Sentence S4: squares have index 2 in `A` -/

private def sentS4 : L.Sentence :=
  FirstOrder.Language.BoundedFormula.ex <|
    fInA (tVar (0 : Fin 1)) ⊓
      (FirstOrder.Language.BoundedFormula.all <|
        (fInA (tVar (1 : Fin 2))).imp <|
          ((tMul (tVar (1 : Fin 2)) (tVar (1 : Fin 2))).bdEqual (tVar (0 : Fin 2))).not) ⊓
      (FirstOrder.Language.BoundedFormula.all <|
        (fInA (tVar (1 : Fin 2))).imp <|
          (FirstOrder.Language.BoundedFormula.ex <|
            fInA (tVar (2 : Fin 3)) ⊓
              (tMul (tVar (2 : Fin 3)) (tVar (2 : Fin 3))).bdEqual (tVar (1 : Fin 3))) ⊔
          (FirstOrder.Language.BoundedFormula.ex <|
            fInA (tVar (2 : Fin 3)) ⊓
              (tMul (tMul (tVar (2 : Fin 3)) (tVar (2 : Fin 3))) (tVar (0 : Fin 3))).bdEqual
                (tVar (1 : Fin 3))))

private lemma realize_sentS4 (M : Type) [Group M] :
    @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentS4 ↔
      ∃ u : M, InA u ∧
        (∀ x : M, InA x → x * x ≠ u) ∧
        (∀ a : M, InA a →
          (∃ x : M, InA x ∧ x * x = a) ∨
          (∃ x : M, InA x ∧ x * x * u = a)) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [sentS4, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_fInA, realize_tMul, realize_tVar]
  refine exists_congr fun u => ?_
  simp only [and_assoc]
  rfl

private lemma dihedral_realizes_sentS4 :
    @FirstOrder.Language.Sentence.Realize L (DihedralGroup 0)
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)) sentS4 := by
  rw [realize_sentS4]
  refine ⟨DihedralGroup.r 1, (inA_dihedral_iff _).mpr ⟨1, rfl⟩, ?_, ?_⟩
  · intro x hx hsq
    rcases (inA_dihedral_iff x).mp hx with ⟨i, rfl⟩
    rw [DihedralGroup.r_mul_r, DihedralGroup.r.injEq] at hsq
    have h : z0 i + z0 i = 1 := hsq
    omega
  · intro a ha
    rcases (inA_dihedral_iff a).mp ha with ⟨j, rfl⟩
    rcases Int.even_or_odd (z0 j) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨DihedralGroup.r (iz0 k), (inA_dihedral_iff _).mpr ⟨iz0 k, rfl⟩, ?_⟩
      rw [DihedralGroup.r_mul_r, DihedralGroup.r.injEq]
      exact hk.symm
    · right
      refine ⟨DihedralGroup.r (iz0 k), (inA_dihedral_iff _).mpr ⟨iz0 k, rfl⟩, ?_⟩
      rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]
      change k + k + 1 = z0 j
      omega

/-! ### Part 3: `DihedralGroup 0` is a Coxeter group -/

private def dihedralCoxeterMatrix : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal := fun i => by simp
  off_diagonal := fun i j h => by simp [h]

private lemma isCoxeterGroup_dihedralGroup_zero : IsCoxeterGroup (DihedralGroup 0) := by
  let M := dihedralCoxeterMatrix
  let W := M.Group
  let cs : CoxeterSystem M W := M.toCoxeterSystem
  let s0 : W := cs.simple 0
  let s1 : W := cs.simple 1
  have hs0_sq : s0 * s0 = 1 := cs.simple_mul_simple_self 0
  have hs1_sq : s1 * s1 = 1 := cs.simple_mul_simple_self 1
  have hs0_inv : s0⁻¹ = s0 := cs.inv_simple 0
  have hs1_inv : s1⁻¹ = s1 := cs.inv_simple 1
  let f : Fin 2 → DihedralGroup 0 := fun i =>
    if i = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1
  have hf : M.IsLiftable f := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hdiag : M i i = 1 := M.diagonal i
      rw [hdiag, pow_one]
      fin_cases i <;> simp [f]
    · have hoff : M i j = 0 := by simp [M, dihedralCoxeterMatrix, hij]
      rw [hoff, pow_zero]
  let φ : W →* DihedralGroup 0 := cs.lift ⟨f, hf⟩
  have hφ0 : φ s0 = DihedralGroup.sr 0 := by
    simp [φ, s0, f]
  have hφ1 : φ s1 = DihedralGroup.sr 1 := by
    simp [φ, s1, f]
  let t : W := s0 * s1
  have hconj : ∀ k : ℤ, s0 * t ^ k * s0 = t ^ (-k) := by
    have hconj1 : s0 * t * s0 = t⁻¹ := by
      calc s0 * t * s0
          = (s0 * s0) * (s1 * s0) := by simp only [t, mul_assoc]
        _ = s1 * s0 := by rw [hs0_sq, one_mul]
        _ = s1⁻¹ * s0⁻¹ := by rw [hs0_inv, hs1_inv]
        _ = (s0 * s1)⁻¹ := (mul_inv_rev s0 s1).symm
    intro k
    have hmulaut := map_zpow (MulAut.conj s0) t k
    simp only [MulAut.conj_apply, hs0_inv] at hmulaut
    rw [hmulaut, hconj1, inv_zpow, zpow_neg]
  have hmul_s0 : ∀ k : ℤ, t ^ k * s0 = s0 * t ^ (-k) := by
    intro k
    calc t ^ k * s0
        = (s0 * s0) * (t ^ k * s0) := by rw [hs0_sq, one_mul]
      _ = s0 * (s0 * t ^ k * s0) := by simp only [mul_assoc]
      _ = s0 * t ^ (-k) := by rw [hconj k]
  let ψFun : DihedralGroup 0 → W
    | DihedralGroup.r k => t ^ (z0 k)
    | DihedralGroup.sr k => s0 * t ^ (z0 k)
  have hψ_mul : ∀ x y : DihedralGroup 0, ψFun (x * y) = ψFun x * ψFun y := by
    rintro (i | i) (j | j)
    · show t ^ (z0 i + z0 j) = t ^ (z0 i) * t ^ (z0 j)
      exact zpow_add t (z0 i) (z0 j)
    · show s0 * t ^ (z0 j - z0 i) = t ^ (z0 i) * (s0 * t ^ (z0 j))
      calc s0 * t ^ (z0 j - z0 i)
          = s0 * t ^ (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = (s0 * t ^ (-z0 i)) * t ^ (z0 j) := by rw [zpow_add, mul_assoc]
        _ = (t ^ (z0 i) * s0) * t ^ (z0 j) := by rw [hmul_s0]
        _ = t ^ (z0 i) * (s0 * t ^ (z0 j)) := by rw [mul_assoc]
    · show s0 * t ^ (z0 i + z0 j) = (s0 * t ^ (z0 i)) * t ^ (z0 j)
      rw [zpow_add, mul_assoc]
    · show t ^ (z0 j - z0 i) = (s0 * t ^ (z0 i)) * (s0 * t ^ (z0 j))
      calc t ^ (z0 j - z0 i)
          = t ^ (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = t ^ (-z0 i) * t ^ (z0 j) := zpow_add t (-z0 i) (z0 j)
        _ = (s0 * t ^ (z0 i) * s0) * t ^ (z0 j) := by rw [hconj]
        _ = (s0 * t ^ (z0 i)) * (s0 * t ^ (z0 j)) := by simp only [mul_assoc]
  let ψ : DihedralGroup 0 →* W := MonoidHom.mk' ψFun hψ_mul
  have hψφ : ψ.comp φ = MonoidHom.id W := by
    apply cs.ext_simple
    intro i
    fin_cases i
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      change ψ (φ s0) = s0
      rw [hφ0]
      change s0 * t ^ (0 : ℤ) = s0
      rw [zpow_zero, mul_one]
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      change ψ (φ s1) = s1
      rw [hφ1]
      change s0 * t ^ (1 : ℤ) = s1
      rw [zpow_one]
      calc s0 * (s0 * s1) = (s0 * s0) * s1 := (mul_assoc s0 s0 s1).symm
        _ = s1 := by rw [hs0_sq, one_mul]
  have hφt : φ t = DihedralGroup.r 1 := by
    change φ (s0 * s1) = DihedralGroup.r 1
    rw [map_mul, hφ0, hφ1, DihedralGroup.sr_mul_sr]
    simp
  have hφψ : ∀ x : DihedralGroup 0, φ (ψ x) = x := by
    rintro (k | k)
    · change φ (t ^ (z0 k)) = DihedralGroup.r k
      rw [map_zpow, hφt, DihedralGroup.r_one_zpow]
      rfl
    · change φ (s0 * t ^ (z0 k)) = DihedralGroup.sr k
      rw [map_mul, hφ0, map_zpow, hφt, DihedralGroup.r_one_zpow, DihedralGroup.sr_mul_r]
      rw [zero_add]
      rfl
  let e : DihedralGroup 0 ≃* W :=
    { toFun := ψ
      invFun := φ
      left_inv := hφψ
      right_inv := fun w => DFunLike.congr_fun hψφ w
      map_mul' := ψ.map_mul' }
  exact ⟨⟨Fin 2, M, ⟨⟨e⟩⟩⟩⟩

/-! ### Part 4: Main proof of `H1` -/

private lemma prove_H1 : OMA.R_arxiv_2407_01164_R1.H1 := by
  intro W G _ _ ⟨eW⟩ hftg heqWG
  let _ := OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)
  let _ := OMA.S_arxiv_2407_01164.groupStructure W
  let _ := OMA.S_arxiv_2407_01164.groupStructure G
  -- Step 1: Transfer elementary equivalence to `DihedralGroup 0 ≅[L] G`.
  have heqDW : @FirstOrder.Language.ElementarilyEquivalent L (DihedralGroup 0) W
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0))
      (OMA.S_arxiv_2407_01164.groupStructure W) :=
    elementarilyEquivalent_of_mulEquiv eW.symm
  have heqDG : @FirstOrder.Language.ElementarilyEquivalent L (DihedralGroup 0) G
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0))
      (OMA.S_arxiv_2407_01164.groupStructure G) :=
    heqDW.trans heqWG
  -- Step 2: Transfer sentences S1, S2a, S2b, S3, S4 to `G`.
  have hS1 : ∀ x y : G, InA x → InA y → InA (x * y) ∧ x * y = y * x :=
    (realize_sentS1 G).mp ((heqDG.realize_sentence sentS1).mp dihedral_realizes_sentS1)
  have hS2a : ∃ s : G, ¬ InA s ∧ ∀ g : G, InA g ∨ InA (s * g) :=
    (realize_sentS2a G).mp ((heqDG.realize_sentence sentS2a).mp dihedral_realizes_sentS2a)
  have hS2b : ∀ t a : G, ¬ InA t → InA a → t * a * t = a⁻¹ :=
    (realize_sentS2b G).mp ((heqDG.realize_sentence sentS2b).mp dihedral_realizes_sentS2b)
  have hS3 : ∀ (k : ℕ) (a : G), InA a → a ^ (k + 1) = 1 → a = 1 := fun k =>
    (realize_sentS3 G k).mp ((heqDG.realize_sentence (sentS3 k)).mp (dihedral_realizes_sentS3 k))
  have hS4 : ∃ u : G, InA u ∧ (∀ x : G, InA x → x * x ≠ u) ∧
      (∀ a : G, InA a → (∃ x : G, InA x ∧ x * x = a) ∨ (∃ x : G, InA x ∧ x * x * u = a)) :=
    (realize_sentS4 G).mp ((heqDG.realize_sentence sentS4).mp dihedral_realizes_sentS4)
  -- Define the abelian subgroup `H = A(G)`.
  let H : Subgroup G :=
    { carrier := {g : G | InA g}
      one_mem' := Or.inl rfl
      mul_mem' := fun hx hy => (hS1 _ _ hx hy).1
      inv_mem' := fun {x} hx => by
        rcases hx with rfl | hx2
        · exact Or.inl inv_one
        · right
          intro hinv
          apply hx2
          have h1 : (x⁻¹ * x⁻¹)⁻¹ = (1 : G)⁻¹ := congrArg Inv.inv hinv
          simpa [mul_inv_rev] using h1 }
  have hnotA_sq : ∀ t : G, t ∉ H → t * t = 1 := by
    intro t ht
    by_contra hne
    exact ht (Or.inr hne)
  have hnotA_inv : ∀ t : G, t ∉ H → t⁻¹ = t := fun t ht =>
    inv_eq_of_mul_eq_one_right (hnotA_sq t ht)
  have hnotA_mul : ∀ x y : G, x ∉ H → y ∉ H → x * y ∈ H := by
    rcases hS2a with ⟨s1, hs1, hcov⟩
    intro x y hx hy
    have hs1x : s1 * x ∈ H := (hcov x).resolve_left hx
    have hs1y : s1 * y ∈ H := (hcov y).resolve_left hy
    have hprod : (s1 * x)⁻¹ * (s1 * y) ∈ H := H.mul_mem (H.inv_mem hs1x) hs1y
    have heq : (s1 * x)⁻¹ * (s1 * y) = x * y := by
      rw [mul_inv_rev, hnotA_inv x hx, mul_assoc, ← mul_assoc s1⁻¹ s1 y,
        inv_mul_cancel, one_mul]
    rwa [heq] at hprod
  -- Step 3: Finite generation of `H` from `FinitelyTorsionGenerated G`.
  classical
  rcases hftg with ⟨S, hS_gen, hS_tor⟩
  have hS_notH : ∀ s ∈ S, s ≠ 1 → s ∉ H := by
    intro s hs hne hsH
    rcases isOfFinOrder_iff_pow_eq_one.mp (hS_tor s hs) with ⟨n, hn, hpow⟩
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ k => exact hne (hS3 k s hsH hpow)
  have hex_s0 : ∃ s0 ∈ S, s0 ∉ H := by
    by_contra hall
    push Not at hall
    have hle : Subgroup.closure (S : Set G) ≤ H := (Subgroup.closure_le H).mpr hall
    rw [hS_gen] at hle
    rcases hS2a with ⟨s1, hs1, _⟩
    exact hs1 (hle (Subgroup.mem_top s1))
  rcases hex_s0 with ⟨s0, hs0S, hs0_notH⟩
  have hs0_sq : s0 * s0 = 1 := hnotA_sq s0 hs0_notH
  have hs0_inv : s0⁻¹ = s0 := hnotA_inv s0 hs0_notH
  let T : Finset G := S.image (fun s => if s = 1 then 1 else s0 * s)
  have hT_sub : (T : Set G) ⊆ H := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨s, hs, rfl⟩
    by_cases hs1 : s = 1
    · simp [hs1]
    · simp only [hs1, ↓reduceIte]
      exact hnotA_mul s0 s hs0_notH (hS_notH s hs hs1)
  let K : Subgroup G := Subgroup.closure (T : Set G)
  have hK_le_H : K ≤ H := (Subgroup.closure_le H).mpr hT_sub
  have hK_conj : ∀ k ∈ K, s0 * k * s0 = k⁻¹ := fun k hk =>
    hS2b s0 k hs0_notH (hK_le_H hk)
  have hK_cov : ∀ g : G, g ∈ K ∨ s0 * g ∈ K := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS_gen.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun x _ => x ∈ K ∨ s0 * x ∈ K) ?_ ?_ ?_ ?_ hg
    · intro s hs
      by_cases hs1 : s = 1
      · exact Or.inl (hs1 ▸ K.one_mem)
      · right
        apply Subgroup.subset_closure
        exact Finset.mem_image.mpr ⟨s, hs, by simp [hs1]⟩
    · exact Or.inl K.one_mem
    · intro x y _ _ hx hy
      rcases hx with hxK | hxK <;> rcases hy with hyK | hyK
      · exact Or.inl (K.mul_mem hxK hyK)
      · right
        have hstep : s0 * (x * y) = x⁻¹ * (s0 * y) := by
          calc s0 * (x * y)
              = (s0 * x) * ((s0 * s0) * y) := by rw [hs0_sq, one_mul, mul_assoc]
            _ = (s0 * x * s0) * (s0 * y) := by simp only [mul_assoc]
            _ = x⁻¹ * (s0 * y) := by rw [hK_conj x hxK]
        rw [hstep]
        exact K.mul_mem (K.inv_mem hxK) hyK
      · right
        rw [← mul_assoc]
        exact K.mul_mem hxK hyK
      · left
        have hstep : x * y = (s0 * x)⁻¹ * (s0 * y) := by
          calc x * y
              = (s0 * s0) * x * ((s0 * s0) * y) := by rw [hs0_sq, one_mul, one_mul]
            _ = (s0 * (s0 * x) * s0) * (s0 * y) := by simp only [mul_assoc]
            _ = (s0 * x)⁻¹ * (s0 * y) := by rw [hK_conj (s0 * x) hxK]
        rw [hstep]
        exact K.mul_mem (K.inv_mem hxK) hyK
    · intro x _ hx
      rcases hx with hxK | hxK
      · exact Or.inl (K.inv_mem hxK)
      · right
        have hstep : s0 * x⁻¹ = s0 * x := by
          have hk : s0 * (s0 * x)⁻¹ * s0 = s0 * x := by
            rw [hK_conj (s0 * x)⁻¹ (K.inv_mem hxK), inv_inv]
          have h1 : s0 * (s0 * x)⁻¹ * s0 = s0 * x⁻¹ := by
            rw [mul_inv_rev, hs0_inv]
            calc s0 * (x⁻¹ * s0) * s0
                = s0 * x⁻¹ * (s0 * s0) := by simp only [mul_assoc]
              _ = s0 * x⁻¹ := by rw [hs0_sq, mul_one]
          rw [← h1, hk]
        rw [hstep]
        exact hxK
  have hH_eq_K : H = K := by
    apply le_antisymm _ hK_le_H
    intro h hh
    rcases hK_cov h with hK | hs0hK
    · exact hK
    · exfalso
      have hs0hH : s0 * h ∈ H := hK_le_H hs0hK
      have hs0_mem : s0 ∈ H := by
        have := H.mul_mem hs0hH (H.inv_mem hh)
        simpa [mul_assoc] using this
      exact hs0_notH hs0_mem
  -- Step 4: Structure of `Additive H` as a finitely generated torsion-free `ℤ`-module.
  let _ : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => Subtype.ext (hS1 a.1 b.1 a.2 b.2).2 }
  let M := Additive H
  let TH : Finset M := T.attach.image fun t =>
    Additive.ofMul (⟨t.1, hT_sub t.2⟩ : H)
  have hM_span : Submodule.span ℤ (TH : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hmK : (Additive.toMul m : H).1 ∈ K := hH_eq_K ▸ (Additive.toMul m : H).2
    have hmem_span : ∀ g : G, g ∈ K →
        ∀ hg : g ∈ H, Additive.ofMul (⟨g, hg⟩ : H) ∈ Submodule.span ℤ (TH : Set M) := by
      intro g hgK
      refine Subgroup.closure_induction
        (p := fun x _ => ∀ hx : x ∈ H, Additive.ofMul (⟨x, hx⟩ : H) ∈ Submodule.span ℤ (TH : Set M))
        ?_ ?_ ?_ ?_ hgK
      · intro x hxT hxH
        apply Submodule.subset_span
        exact Finset.mem_image.mpr ⟨⟨x, hxT⟩, Finset.mem_attach _ _, rfl⟩
      · intro _
        exact Submodule.zero_mem _
      · intro x y hxK hyK ihx ihy hxyH
        have hxH : x ∈ H := hK_le_H hxK
        have hyH : y ∈ H := hK_le_H hyK
        have heq_add : Additive.ofMul (⟨x * y, hxyH⟩ : H) =
            Additive.ofMul (⟨x, hxH⟩ : H) + Additive.ofMul (⟨y, hyH⟩ : H) := rfl
        rw [heq_add]
        exact Submodule.add_mem _ (ihx hxH) (ihy hyH)
      · intro x hxK ihx hxinvH
        have hxH : x ∈ H := hK_le_H hxK
        have heq_neg : Additive.ofMul (⟨x⁻¹, hxinvH⟩ : H) =
            -(Additive.ofMul (⟨x, hxH⟩ : H)) := rfl
        rw [heq_neg]
        exact Submodule.neg_mem _ (ihx hxH)
    exact hmem_span (Additive.toMul m : H).1 hmK (Additive.toMul m : H).2
  have _ : Module.Finite ℤ M := ⟨⟨TH, hM_span⟩⟩
  have _ : Module.IsTorsionFree ℤ M := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro c m hcm
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hpow : (Additive.toMul m : H).1 ^ c = 1 := by
        have h1 : (Additive.toMul m : H) ^ c = 1 := congrArg Additive.toMul hcm
        exact congrArg Subtype.val h1
      have hnat : (Additive.toMul m : H).1 ^ c.natAbs = 1 := by
        rcases Int.natAbs_eq c with hpos | hneg
        · rw [hpos, zpow_natCast] at hpow
          exact hpow
        · have hneg' : c = -((c.natAbs : ℕ) : ℤ) := by omega
          rw [hneg', zpow_neg, zpow_natCast, inv_eq_one] at hpow
          exact hpow
      have hnat_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hnat_pos)
      rw [hk] at hnat
      have hm1 : (Additive.toMul m : H).1 = 1 := hS3 k _ (Additive.toMul m : H).2 hnat
      exact Additive.toMul.injective (Subtype.ext hm1)
  obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) ℤ M :=
    Module.basisOfFiniteTypeTorsionFree'
  let eM : M ≃ₗ[ℤ] (Fin r → ℤ) := b.equivFun
  -- Step 5: Use S4 to force `r = 1`.
  rcases hS4 with ⟨uG, huA, hu_nonsq, hu_cov⟩
  let uM : M := Additive.ofMul (⟨uG, huA⟩ : H)
  let v : Fin r → ℤ := eM uM
  have hv_nonsq : ∀ x : Fin r → ℤ, x + x ≠ v := by
    intro x hxx
    let xM : M := eM.symm x
    have hxM : xM + xM = uM := by
      apply eM.injective
      rw [map_add, LinearEquiv.apply_symm_apply]
      exact hxx
    have hxG : (Additive.toMul xM : H).1 * (Additive.toMul xM : H).1 = uG :=
      congrArg (fun z : M => (Additive.toMul z : H).1) hxM
    exact hu_nonsq _ (Additive.toMul xM : H).2 hxG
  have hv_cov : ∀ a : Fin r → ℤ, (∃ x : Fin r → ℤ, x + x = a) ∨
      (∃ x : Fin r → ℤ, x + x + v = a) := by
    intro a
    let aM : M := eM.symm a
    rcases hu_cov (Additive.toMul aM : H).1 (Additive.toMul aM : H).2 with
      ⟨xG, hxA, hxsq⟩ | ⟨xG, hxA, hxsq⟩
    · left
      let xM : M := Additive.ofMul (⟨xG, hxA⟩ : H)
      refine ⟨eM xM, ?_⟩
      rw [← map_add]
      have hxM : xM + xM = aM := Additive.toMul.injective (Subtype.ext hxsq)
      rw [hxM, LinearEquiv.apply_symm_apply]
    · right
      let xM : M := Additive.ofMul (⟨xG, hxA⟩ : H)
      refine ⟨eM xM, ?_⟩
      rw [← map_add, ← map_add]
      have hxM : xM + xM + uM = aM := Additive.toMul.injective (Subtype.ext hxsq)
      rw [hxM, LinearEquiv.apply_symm_apply]
  have hr_ne_zero : r ≠ 0 := by
    intro hr0
    subst hr0
    apply hv_nonsq 0
    ext i
    exact Fin.elim0 i
  have hr_le_one : r ≤ 1 := by
    by_contra hgt
    have hr2 : 2 ≤ r := by omega
    have hex_odd : ∃ i0 : Fin r, v i0 % 2 ≠ 0 := by
      by_contra hall_even
      push Not at hall_even
      apply hv_nonsq (fun i => v i / 2)
      ext i
      have hi := hall_even i
      dsimp only [Pi.add_apply]
      omega
    rcases hex_odd with ⟨i0, hi0⟩
    let i1 : Fin r := if i0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi1_ne : i1 ≠ i0 := by
      dsimp only [i1]
      split_ifs with h0
      · rw [h0]
        intro h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        omega
      · exact Ne.symm h0
    let a : Fin r → ℤ := fun i => if i = i1 then 1 else 0
    rcases hv_cov a with ⟨x, hx⟩ | ⟨x, hx⟩
    · have h1 := congrFun hx i1
      dsimp only [Pi.add_apply, a] at h1
      simp only [↓reduceIte] at h1
      omega
    · have h0 := congrFun hx i0
      dsimp only [Pi.add_apply, a] at h0
      rw [if_neg (Ne.symm hi1_ne)] at h0
      omega
  have hr_eq_one : r = 1 := by omega
  subst hr_eq_one
  -- Step 6: Build `DihedralGroup 0 ≃* G` and transport `IsCoxeterGroup`.
  let eZ : M ≃ₗ[ℤ] ℤ := eM.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  let f : ℤ → G := fun k => (Additive.toMul (eZ.symm k) : H).1
  have hf_mem : ∀ k : ℤ, f k ∈ H := fun k => (Additive.toMul (eZ.symm k) : H).2
  have hf_add : ∀ i j : ℤ, f (i + j) = f i * f j := by
    intro i j
    dsimp only [f]
    rw [map_add]
    rfl
  have hf_neg : ∀ i : ℤ, f (-i) = (f i)⁻¹ := by
    intro i
    dsimp only [f]
    rw [map_neg]
    rfl
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply eZ.symm.injective
    apply Additive.toMul.injective
    exact Subtype.ext hij
  have hf_conj : ∀ k : ℤ, s0 * f k * s0 = f (-k) := by
    intro k
    rw [hf_neg]
    exact hS2b s0 (f k) hs0_notH (hf_mem k)
  have hf_mul_s0 : ∀ k : ℤ, f k * s0 = s0 * f (-k) := by
    intro k
    calc f k * s0
        = (s0 * s0) * (f k * s0) := by rw [hs0_sq, one_mul]
      _ = s0 * (s0 * f k * s0) := by simp only [mul_assoc]
      _ = s0 * f (-k) := by rw [hf_conj k]
  let φFun : DihedralGroup 0 → G
    | DihedralGroup.r k => f (z0 k)
    | DihedralGroup.sr k => s0 * f (z0 k)
  have hφ_mul : ∀ x y : DihedralGroup 0, φFun (x * y) = φFun x * φFun y := by
    rintro (i | i) (j | j)
    · exact hf_add (z0 i) (z0 j)
    · show s0 * f (z0 j - z0 i) = f (z0 i) * (s0 * f (z0 j))
      calc s0 * f (z0 j - z0 i)
          = s0 * f (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = (s0 * f (-z0 i)) * f (z0 j) := by rw [hf_add, mul_assoc]
        _ = (f (z0 i) * s0) * f (z0 j) := by rw [hf_mul_s0]
        _ = f (z0 i) * (s0 * f (z0 j)) := by rw [mul_assoc]
    · show s0 * f (z0 i + z0 j) = (s0 * f (z0 i)) * f (z0 j)
      rw [hf_add, mul_assoc]
    · show f (z0 j - z0 i) = (s0 * f (z0 i)) * (s0 * f (z0 j))
      calc f (z0 j - z0 i)
          = f (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = f (-z0 i) * f (z0 j) := hf_add (-z0 i) (z0 j)
        _ = (s0 * f (z0 i) * s0) * f (z0 j) := by rw [hf_conj]
        _ = (s0 * f (z0 i)) * (s0 * f (z0 j)) := by simp only [mul_assoc]
  have hφ_inj : Function.Injective φFun := by
    rintro (i | i) (j | j) hij
    · have hzij : z0 i = z0 j := hf_inj hij
      exact congrArg DihedralGroup.r hzij
    · exfalso
      change f (z0 i) = s0 * f (z0 j) at hij
      have hs0_mem : s0 ∈ H := by
        have h1 : s0 = f (z0 i) * (f (z0 j))⁻¹ := by
          calc s0 = (s0 * f (z0 j)) * (f (z0 j))⁻¹ := by simp [mul_assoc]
            _ = f (z0 i) * (f (z0 j))⁻¹ := by rw [← hij]
        rw [h1]
        exact H.mul_mem (hf_mem (z0 i)) (H.inv_mem (hf_mem (z0 j)))
      exact hs0_notH hs0_mem
    · exfalso
      change s0 * f (z0 i) = f (z0 j) at hij
      have hs0_mem : s0 ∈ H := by
        have h1 : s0 = f (z0 j) * (f (z0 i))⁻¹ := by
          calc s0 = (s0 * f (z0 i)) * (f (z0 i))⁻¹ := by simp [mul_assoc]
            _ = f (z0 j) * (f (z0 i))⁻¹ := by rw [hij]
        rw [h1]
        exact H.mul_mem (hf_mem (z0 j)) (H.inv_mem (hf_mem (z0 i)))
      exact hs0_notH hs0_mem
    · have hzij : z0 i = z0 j := hf_inj (mul_left_cancel hij)
      exact congrArg DihedralGroup.sr hzij
  have hφ_surj : Function.Surjective φFun := by
    intro g
    by_cases hg : g ∈ H
    · refine ⟨DihedralGroup.r (iz0 (eZ (Additive.ofMul ⟨g, hg⟩))), ?_⟩
      change (Additive.toMul (eZ.symm (eZ (Additive.ofMul ⟨g, hg⟩))) : H).1 = g
      rw [LinearEquiv.symm_apply_apply]
      rfl
    · have hs0g : s0 * g ∈ H := hnotA_mul s0 g hs0_notH hg
      refine ⟨DihedralGroup.sr (iz0 (eZ (Additive.ofMul ⟨s0 * g, hs0g⟩))), ?_⟩
      change s0 * (Additive.toMul (eZ.symm (eZ (Additive.ofMul ⟨s0 * g, hs0g⟩))) : H).1 = g
      rw [LinearEquiv.symm_apply_apply]
      calc s0 * (s0 * g) = (s0 * s0) * g := (mul_assoc s0 s0 g).symm
        _ = g := by rw [hs0_sq, one_mul]
  let eG : DihedralGroup 0 ≃* G :=
    MulEquiv.ofBijective (MonoidHom.mk' φFun hφ_mul) ⟨hφ_inj, hφ_surj⟩
  rcases isCoxeterGroup_dihedralGroup_zero.nonempty_system with ⟨B, M, ⟨cs⟩⟩
  exact ⟨⟨B, M, ⟨cs.map eG⟩⟩⟩

end OMA.Proof_arxiv_2407_01164_R1_H1

theorem OMA.solution : OMA.R_arxiv_2407_01164_R1.H1 :=
  OMA.Proof_arxiv_2407_01164_R1_H1.prove_H1
