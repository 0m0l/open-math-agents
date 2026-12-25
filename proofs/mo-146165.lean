import OMAStatements.S_mo_146165
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz

/-!
# Disproof of MathOverflow 146165

We take `n = 16`, realize `G = PGL_{4,ℚ} ≤ GL_{16,ℚ}` as the `ℚ`-algebraic group of algebra
automorphisms of `M_4`, and construct the non-trivial `1`-dimensional `ℚ`-anisotropic torus
`T ≤ G` defined by conjugation by `diag(R(Re(z⁴), Im(z⁴)), R(a, b))` for `z = a + i b` with
`a² + b² = 1` (diagonalizing over `ℚ̄` to cocharacter weights `(4, -4, 1, -1)`). Any reductive
`ℚ`-subgroup `H ≤ G` containing `T` as a maximal torus has `1`-dimensional diagonal intersection
in its Lie algebra (via the character lattice of `H_{ℚ̄} ∩ D_G` and Cartier's Lie-algebra
intersection theorem); decomposing `Lie(H_{ℚ̄})` into `T_{ℚ̄}`-weight spaces forces an acyclic
off-diagonal support graph on `Fin 4`, placing `H_{ℚ̄}` inside a Borel subgroup `B_σ` of
`PGL_{4,ℚ̄}` via the characteristic-`0` Zariski-tangent / transcendence-degree dimension theorem.
Reductivity then forces `[H_{ℚ̄}, H_{ℚ̄}]` to be finite unipotent, hence trivial in
characteristic `0`, so `H` is commutative and `T` lies in the centre of `H`.
-/

namespace Mo146165

open OMA.S_mo_146165 MvPolynomial Matrix

abbrev Qbar := AlgebraicClosure ℚ
abbrev GLQ (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) Qbar
abbrev MatQ (n : ℕ) := Matrix (Fin n) (Fin n) Qbar
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) Qbar

/-! ### 1. GL-Zariski topology and vanishing ideals -/

def glIdeal {n : ℕ} (Z : Set (GLQ n)) : Ideal (Poly n) where
  carrier := {p | ∀ g ∈ Z, eval (glEntry g) p = 0}
  add_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  zero_mem' _ _ := by simp
  smul_mem' c _ hp g hg := by simp [hp g hg]

def glZero {n : ℕ} (S : Set (Poly n)) : Set (GLQ n) :=
  {g | ∀ p ∈ S, eval (glEntry g) p = 0}

lemma glZero_glIdeal {n : ℕ} {Z : Set (GLQ n)} (hZ : IsGLZariskiClosed Z) :
    glZero (glIdeal Z : Set (Poly n)) = Z := by
  rcases hZ with ⟨S, rfl⟩
  ext g
  exact ⟨fun h p hp => h p (fun g' hg' => hg' p hp), fun hg p hp => hp g hg⟩

lemma glIdeal_anti {n : ℕ} {Z₁ Z₂ : Set (GLQ n)} (h : Z₁ ⊆ Z₂) :
    glIdeal Z₂ ≤ glIdeal Z₁ :=
  fun _ hp g hg => hp g (h hg)

lemma eq_of_glIdeal_eq {n : ℕ} {Z₁ Z₂ : Set (GLQ n)}
    (h₁ : IsGLZariskiClosed Z₁) (h₂ : IsGLZariskiClosed Z₂)
    (heq : glIdeal Z₁ = glIdeal Z₂) : Z₁ = Z₂ := by
  rw [← glZero_glIdeal h₁, ← glZero_glIdeal h₂, heq]

lemma isGLZariskiClosed_of_qPoly {n : ℕ} {Z : Set (GLQ n)}
    (h : ∃ S : Set (MvPolynomial (Fin n × Fin n) ℚ),
      ∀ g : GLQ n, g ∈ Z ↔ ∀ p ∈ S, MvPolynomial.aeval (glEntry g) p = 0) :
    IsGLZariskiClosed Z := by
  rcases h with ⟨S, hS⟩
  refine ⟨MvPolynomial.map (algebraMap ℚ Qbar) '' S, ?_⟩
  ext g
  simp only [hS g, Set.mem_ofPred, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_map, ← aeval_def]

lemma isGLZariskiClosed_univ {n : ℕ} : IsGLZariskiClosed (Set.univ : Set (GLQ n)) :=
  ⟨∅, by ext; simp⟩

lemma isGLZariskiClosed_empty {n : ℕ} : IsGLZariskiClosed (∅ : Set (GLQ n)) :=
  ⟨{1}, by ext; simp⟩

lemma isGLZariskiClosed_singleton {n : ℕ} (h : GLQ n) :
    IsGLZariskiClosed ({h} : Set (GLQ n)) := by
  refine ⟨Set.range fun ij : Fin n × Fin n => X ij - C (glEntry h ij), ?_⟩
  ext g
  simp only [Set.mem_singleton_iff, Set.mem_ofPred, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, map_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun hg => fun ij => by rw [hg],
    fun he => Units.ext (Matrix.ext fun i j => he (i, j))⟩

lemma isGLZariskiClosed_inter {n : ℕ} {Z₁ Z₂ : Set (GLQ n)}
    (h₁ : IsGLZariskiClosed Z₁) (h₂ : IsGLZariskiClosed Z₂) :
    IsGLZariskiClosed (Z₁ ∩ Z₂) := by
  rcases h₁ with ⟨S₁, rfl⟩; rcases h₂ with ⟨S₂, rfl⟩
  refine ⟨S₁ ∪ S₂, ?_⟩
  ext g; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_union]
  exact ⟨fun h p hp => hp.elim (h.1 p) (h.2 p),
    fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩⟩

lemma isGLZariskiClosed_union {n : ℕ} {Z₁ Z₂ : Set (GLQ n)}
    (h₁ : IsGLZariskiClosed Z₁) (h₂ : IsGLZariskiClosed Z₂) :
    IsGLZariskiClosed (Z₁ ∪ Z₂) := by
  rcases h₁ with ⟨S₁, rfl⟩; rcases h₂ with ⟨S₂, rfl⟩
  refine ⟨{q | ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, q = p₁ * p₂}, ?_⟩
  ext g
  simp only [Set.mem_union, Set.mem_ofPred]
  constructor
  · rintro (h | h) _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    · simp [h p₁ hp₁]
    · simp [h p₂ hp₂]
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨p₁, hp₁, hne₁⟩, ⟨p₂, hp₂, hne₂⟩⟩
    have := h (p₁ * p₂) ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [map_mul] at this
    exact mul_ne_zero hne₁ hne₂ this

lemma isGLZariskiClosed_iInter {n : ℕ} {ι : Type*} {Z : ι → Set (GLQ n)}
    (hZ : ∀ i, IsGLZariskiClosed (Z i)) :
    IsGLZariskiClosed (⋂ i, Z i) := by
  choose S hS using hZ
  refine ⟨⋃ i, S i, ?_⟩
  ext g
  simp only [Set.mem_iInter, Set.mem_ofPred, Set.mem_iUnion]
  constructor
  · rintro h p ⟨i, hp⟩; have hi := h i; rw [hS i] at hi; exact hi p hp
  · intro h i; rw [hS i]; exact fun p hp => h p ⟨i, hp⟩

lemma isGLZariskiClosed_biUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (Z : ι → Set (GLQ n)) (hZ : ∀ i ∈ s, IsGLZariskiClosed (Z i)) :
    IsGLZariskiClosed (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGLZariskiClosed_empty
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isGLZariskiClosed_union (hZ a (Finset.mem_insert_self a s))
      (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

lemma eval_eval₂Hom_C {σ τ : Type*} (F : σ → MvPolynomial τ Qbar)
    (p : MvPolynomial σ Qbar) (x : τ → Qbar) :
    eval x (eval₂Hom C F p) = eval (fun i => eval x (F i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, eval₂Hom_X', eval_X, hp]

lemma isGLZariskiClosed_preimage_poly {n m : ℕ} (f : GLQ n → GLQ m)
    (F : Fin m × Fin m → Poly n)
    (hF : ∀ g ij, glEntry (f g) ij = eval (glEntry g) (F ij))
    {Z : Set (GLQ m)} (hZ : IsGLZariskiClosed Z) :
    IsGLZariskiClosed (f ⁻¹' Z) := by
  rcases hZ with ⟨S, rfl⟩
  refine ⟨(eval₂Hom C F) '' S, ?_⟩
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ => ?_
  rw [eval_eval₂Hom_C, show (fun ij => eval (glEntry g) (F ij)) = glEntry (f g) from
    funext fun ij => (hF g ij).symm]

noncomputable def homogenizeNum {σ : Type*} {n : ℕ} (D : Poly n)
    (F : σ → Poly n) (p : MvPolynomial σ Qbar) : Poly n :=
  let d := p.totalDegree
  ∑ e ∈ p.support,
    C (coeff e p) * D ^ (d - ∑ a ∈ e.support, e a) * ∏ a ∈ e.support, F a ^ e a

lemma eval_homogenizeNum {σ : Type*} {n : ℕ} (D : Poly n) (F : σ → Poly n)
    (p : MvPolynomial σ Qbar) (x : Fin n × Fin n → Qbar) (hD : eval x D ≠ 0) :
    eval x (homogenizeNum D F p) =
      (eval x D) ^ p.totalDegree * eval (fun ij => eval x (F ij) / eval x D) p := by
  classical
  unfold homogenizeNum
  rw [map_sum, eval_eq (f := p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle : (∑ a ∈ e.support, e a) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) he
  rw [map_mul, map_mul, eval_C, map_pow, map_prod]
  simp only [map_pow, div_pow]
  have hsum_eq : (e.sum fun _ k => k) = ∑ a ∈ e.support, e a := rfl
  rw [← hsum_eq]
  have hprod : (∏ a ∈ e.support, eval x (F a) ^ e a / eval x D ^ e a) =
      (∏ a ∈ e.support, eval x (F a) ^ e a) / eval x D ^ (e.sum fun _ k => k) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_eq]
  rw [hprod]
  have hle' : (e.sum fun _ k => k) ≤ p.totalDegree := hsum_eq ▸ hle
  have hpow : eval x D ^ p.totalDegree =
      eval x D ^ (p.totalDegree - e.sum fun _ k => k) *
        eval x D ^ (e.sum fun _ k => k) := by
    rw [← pow_add, Nat.sub_add_cancel hle']
  have hDpow : eval x D ^ (e.sum fun _ k => k) ≠ 0 := pow_ne_zero _ hD
  rw [hpow]
  field_simp [hDpow]

lemma isGLZariskiClosed_preimage_rat {n m : ℕ} (f : GLQ n → GLQ m)
    (D : Poly n) (F : Fin m × Fin m → Poly n)
    (hD : ∀ g, eval (glEntry g) D ≠ 0)
    (hF : ∀ g ij, glEntry (f g) ij = eval (glEntry g) (F ij) / eval (glEntry g) D)
    {Z : Set (GLQ m)} (hZ : IsGLZariskiClosed Z) :
    IsGLZariskiClosed (f ⁻¹' Z) := by
  rcases hZ with ⟨S, rfl⟩
  refine ⟨homogenizeNum D F '' S, ?_⟩
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ => ?_
  rw [eval_homogenizeNum D F p (glEntry g) (hD g)]
  have hfg : (fun ij => eval (glEntry g) (F ij) / eval (glEntry g) D) = glEntry (f g) :=
    funext fun ij => (hF g ij).symm
  rw [hfg, mul_eq_zero, or_iff_right (pow_ne_zero _ (hD g))]

noncomputable def genericMat (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n) :=
  Matrix.of fun i j => X (i, j)

noncomputable def detPoly (n : ℕ) : Poly n := (genericMat n).det

lemma eval_detPoly_mat {n : ℕ} (M : MatQ n) :
    eval (fun ij : Fin n × Fin n => M ij.1 ij.2) (detPoly n) = M.det := by
  unfold detPoly
  rw [RingHom.map_det (eval (fun ij : Fin n × Fin n => M ij.1 ij.2))]
  congr 1; ext i j; simp [genericMat]

lemma eval_detPoly_ne_zero {n : ℕ} (g : GLQ n) :
    eval (glEntry g) (detPoly n) ≠ 0 := by
  rw [eval_detPoly_mat]; exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero

lemma eval_detPoly_one {n : ℕ} :
    eval (glEntry (1 : GLQ n)) (detPoly n) = 1 := by
  rw [eval_detPoly_mat]; simp

noncomputable def leftMulPoly {n : ℕ} (h : GLQ n) (ij : Fin n × Fin n) : Poly n :=
  ∑ l : Fin n, C ((h : MatQ n) ij.1 l) * X (l, ij.2)

lemma eval_leftMulPoly {n : ℕ} (h g : GLQ n) (ij : Fin n × Fin n) :
    glEntry (h * g) ij = eval (glEntry g) (leftMulPoly h ij) := by
  change ((h : MatQ n) * (g : MatQ n)) ij.1 ij.2 = _
  simp [leftMulPoly, Matrix.mul_apply]

noncomputable def conjPoly {n : ℕ} (h : GLQ n) (ij : Fin n × Fin n) : Poly n :=
  ∑ l : Fin n, ∑ r : Fin n,
    C ((h : MatQ n) ij.1 l) * X (l, r) * C ((h⁻¹ : GLQ n) r ij.2)

lemma eval_conjPoly {n : ℕ} (h g : GLQ n) (ij : Fin n × Fin n) :
    glEntry (h * g * h⁻¹) ij = eval (glEntry g) (conjPoly h ij) := by
  change ((h : MatQ n) * (g : MatQ n) * ((h⁻¹ : GLQ n) : MatQ n)) ij.1 ij.2 = _
  simp only [conjPoly, Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul, eval_C, eval_X]
  rw [Finset.sum_comm]

lemma isGLZariskiClosed_leftMul_preimage {n : ℕ} (h : GLQ n) {Z : Set (GLQ n)}
    (hZ : IsGLZariskiClosed Z) : IsGLZariskiClosed ((h * ·) ⁻¹' Z) :=
  isGLZariskiClosed_preimage_poly _ (leftMulPoly h) (eval_leftMulPoly h) hZ

lemma isGLZariskiClosed_leftMul {n : ℕ} (h : GLQ n) {Z : Set (GLQ n)}
    (hZ : IsGLZariskiClosed Z) : IsGLZariskiClosed ((h * ·) '' Z) := by
  have heq : (h * ·) '' Z = (h⁻¹ * ·) ⁻¹' Z := by ext g; simp
  rw [heq]; exact isGLZariskiClosed_leftMul_preimage h⁻¹ hZ

lemma isGLZariskiClosed_rightMul_preimage {n : ℕ} (h : GLQ n) {Z : Set (GLQ n)}
    (hZ : IsGLZariskiClosed Z) : IsGLZariskiClosed ((· * h) ⁻¹' Z) :=
  isGLZariskiClosed_preimage_poly _
    (fun ij => ∑ l : Fin n, X (ij.1, l) * C ((h : MatQ n) l ij.2))
    (fun g ij => by
      change ((g : MatQ n) * (h : MatQ n)) ij.1 ij.2 = _
      simp [Matrix.mul_apply]) hZ

lemma isGLZariskiClosed_conj_preimage {n : ℕ} (h : GLQ n) {Z : Set (GLQ n)}
    (hZ : IsGLZariskiClosed Z) :
    IsGLZariskiClosed ((fun g => h * g * h⁻¹) ⁻¹' Z) :=
  isGLZariskiClosed_preimage_poly _ (conjPoly h) (eval_conjPoly h) hZ

lemma isGLZariskiClosed_conj {n : ℕ} (h : GLQ n) {Z : Set (GLQ n)}
    (hZ : IsGLZariskiClosed Z) :
    IsGLZariskiClosed ((fun g => h * g * h⁻¹) '' Z) := by
  have heq : (fun g => h * g * h⁻¹) '' Z = (fun g => h⁻¹ * g * (h⁻¹)⁻¹) ⁻¹' Z := by
    ext g; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [mul_assoc] using hx
    · intro hg; exact ⟨h⁻¹ * g * h, by simpa using hg, by group⟩
  rw [heq]; exact isGLZariskiClosed_conj_preimage h⁻¹ hZ

lemma isGLZariskiClosed_inv_preimage {n : ℕ} {Z : Set (GLQ n)}
    (hZ : IsGLZariskiClosed Z) : IsGLZariskiClosed ((·⁻¹) ⁻¹' Z) := by
  refine isGLZariskiClosed_preimage_rat (·⁻¹) (detPoly n)
    (fun ij => (genericMat n).adjugate ij.1 ij.2) eval_detPoly_ne_zero (fun g ij => ?_) hZ
  have hmul : ((g⁻¹ : GLQ n) : MatQ n) * (g : MatQ n) = 1 := g.inv_val
  have hadj : (g : MatQ n).adjugate = (g : MatQ n).det • ((g⁻¹ : GLQ n) : MatQ n) := by
    calc (g : MatQ n).adjugate
        = (((g⁻¹ : GLQ n) : MatQ n) * (g : MatQ n)) * (g : MatQ n).adjugate := by rw [hmul, one_mul]
      _ = ((g⁻¹ : GLQ n) : MatQ n) * ((g : MatQ n) * (g : MatQ n).adjugate) := by
        rw [Matrix.mul_assoc]
      _ = (g : MatQ n).det • ((g⁻¹ : GLQ n) : MatQ n) := by rw [Matrix.mul_adjugate]; simp
  have hev : eval (glEntry g) ((genericMat n).adjugate ij.1 ij.2) =
      (g : MatQ n).adjugate ij.1 ij.2 := by
    have hm := RingHom.map_adjugate (eval (glEntry g)) (genericMat n)
    have hgm : (eval (glEntry g)).mapMatrix (genericMat n) = (g : MatQ n) := by
      ext a b; simp [genericMat]
    rw [hgm] at hm
    exact congr_fun (congr_fun hm ij.1) ij.2
  have hdnz : (g : MatQ n).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  rw [hev, eval_detPoly_mat, hadj, Matrix.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hdnz]

/-! ### 2. Irreducibility and the identity component of a closed subgroup -/

def IsGLIrred {n : ℕ} (C : Set (GLQ n)) : Prop :=
  C.Nonempty ∧ ∀ Z₁ Z₂, IsGLZariskiClosed Z₁ → IsGLZariskiClosed Z₂ →
    C ⊆ Z₁ ∪ Z₂ → C ⊆ Z₁ ∨ C ⊆ Z₂

lemma isGLIrred_biUnion_mem {n : ℕ} {C : Set (GLQ n)} (hC : IsGLIrred C)
    {ι : Type*} (s : Finset ι) (Z : ι → Set (GLQ n))
    (hZ : ∀ i ∈ s, IsGLZariskiClosed (Z i)) (hsub : C ⊆ ⋃ i ∈ s, Z i) :
    ∃ i ∈ s, C ⊆ Z i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hC.1 with ⟨x, hx⟩
    exact absurd (hsub hx) (by simp)
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hsub
    rcases hC.2 _ _ (hZ a (Finset.mem_insert_self a s))
        (isGLZariskiClosed_biUnion_finset s Z fun i hi => hZ i (Finset.mem_insert_of_mem hi))
        hsub with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · rcases ih (fun i hi => hZ i (Finset.mem_insert_of_mem hi)) hs with ⟨i, hi, hCi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hCi⟩

lemma isGLIrred_image {n m : ℕ} {C : Set (GLQ n)} (hC : IsGLIrred C)
    (f : GLQ n → GLQ m)
    (hf : ∀ Z, IsGLZariskiClosed Z → IsGLZariskiClosed (f ⁻¹' Z)) :
    IsGLIrred (f '' C) := by
  refine ⟨hC.1.image f, fun Z₁ Z₂ h₁ h₂ hsub => ?_⟩
  have hpre : C ⊆ f ⁻¹' Z₁ ∪ f ⁻¹' Z₂ := fun x hx => hsub ⟨x, hx, rfl⟩
  rcases hC.2 _ _ (hf Z₁ h₁) (hf Z₂ h₂) hpre with h | h
  · exact Or.inl (Set.image_subset_iff.mpr h)
  · exact Or.inr (Set.image_subset_iff.mpr h)

/-- Every GL-Zariski-closed set is a finite union of irreducible GL-Zariski-closed sets. -/
lemma exists_fin_irred_decomp {n : ℕ} (Z : Set (GLQ n)) (hZ : IsGLZariskiClosed Z) :
    ∃ (k : ℕ) (C : Fin k → Set (GLQ n)),
      (∀ i, IsGLZariskiClosed (C i)) ∧ (∀ i, IsGLIrred (C i)) ∧ Z = ⋃ i, C i := by
  classical
  by_contra hbad
  have hnot_empty : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    exact hbad ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  have hsplit : ∀ W : Set (GLQ n), IsGLZariskiClosed W →
      (¬ ∃ (k : ℕ) (C : Fin k → Set (GLQ n)),
        (∀ i, IsGLZariskiClosed (C i)) ∧ (∀ i, IsGLIrred (C i)) ∧ W = ⋃ i, C i) →
      ∃ W' : Set (GLQ n), IsGLZariskiClosed W' ∧ W' ⊂ W ∧
        (¬ ∃ (k : ℕ) (C : Fin k → Set (GLQ n)),
          (∀ i, IsGLZariskiClosed (C i)) ∧ (∀ i, IsGLIrred (C i)) ∧ W' = ⋃ i, C i) := by
    intro W hW hWb
    have hWne : W.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl
      exact hWb ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    have hnotI : ¬ IsGLIrred W := fun hI =>
      hWb ⟨1, fun _ => W, fun _ => hW, fun _ => hI, by ext; simp⟩
    simp only [IsGLIrred, hWne, true_and, not_forall, not_or] at hnotI
    rcases hnotI with ⟨Z₁, Z₂, h₁, h₂, hsub, hn₁, hn₂⟩
    have hss₁ : W ∩ Z₁ ⊂ W := ⟨Set.inter_subset_left, fun h => hn₁ (h.trans Set.inter_subset_right)⟩
    have hss₂ : W ∩ Z₂ ⊂ W := ⟨Set.inter_subset_left, fun h => hn₂ (h.trans Set.inter_subset_right)⟩
    by_cases hb₁ : ∃ (k : ℕ) (C : Fin k → Set (GLQ n)),
        (∀ i, IsGLZariskiClosed (C i)) ∧ (∀ i, IsGLIrred (C i)) ∧ W ∩ Z₁ = ⋃ i, C i
    · by_cases hb₂ : ∃ (k : ℕ) (C : Fin k → Set (GLQ n)),
          (∀ i, IsGLZariskiClosed (C i)) ∧ (∀ i, IsGLIrred (C i)) ∧ W ∩ Z₂ = ⋃ i, C i
      · exfalso; apply hWb
        rcases hb₁ with ⟨k₁, C₁, hc₁, hi₁, hu₁⟩
        rcases hb₂ with ⟨k₂, C₂, hc₂, hi₂, hu₂⟩
        refine ⟨k₁ + k₂, Fin.append C₁ C₂, fun i => ?_, fun i => ?_, ?_⟩
        · exact Fin.addCases (motive := fun i => IsGLZariskiClosed (Fin.append C₁ C₂ i))
            (fun j => by simpa [Fin.append_left] using hc₁ j)
            (fun j => by simpa [Fin.append_right] using hc₂ j) i
        · exact Fin.addCases (motive := fun i => IsGLIrred (Fin.append C₁ C₂ i))
            (fun j => by simpa [Fin.append_left] using hi₁ j)
            (fun j => by simpa [Fin.append_right] using hi₂ j) i
        · ext x; constructor
          · intro hx
            rcases hsub hx with hx₁ | hx₂
            · have : x ∈ W ∩ Z₁ := ⟨hx, hx₁⟩
              rw [hu₁, Set.mem_iUnion] at this; rcases this with ⟨i, hi⟩
              exact Set.mem_iUnion.mpr ⟨Fin.castAdd k₂ i, by simpa [Fin.append_left] using hi⟩
            · have : x ∈ W ∩ Z₂ := ⟨hx, hx₂⟩
              rw [hu₂, Set.mem_iUnion] at this; rcases this with ⟨i, hi⟩
              exact Set.mem_iUnion.mpr ⟨Fin.natAdd k₁ i, by simpa [Fin.append_right] using hi⟩
          · rw [Set.mem_iUnion]; rintro ⟨i, hi⟩
            revert hi
            refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i
            · rw [Fin.append_left] at hj
              exact ((Set.subset_iUnion C₁ j).trans (hu₁ ▸ Set.inter_subset_left)) hj
            · rw [Fin.append_right] at hj
              exact ((Set.subset_iUnion C₂ j).trans (hu₂ ▸ Set.inter_subset_left)) hj
      · exact ⟨W ∩ Z₂, isGLZariskiClosed_inter hW h₂, hss₂, hb₂⟩
    · exact ⟨W ∩ Z₁, isGLZariskiClosed_inter hW h₁, hss₁, hb₁⟩
  let Bad := {W : Set (GLQ n) // IsGLZariskiClosed W ∧
    ¬ ∃ (k : ℕ) (C : Fin k → Set (GLQ n)),
      (∀ i, IsGLZariskiClosed (C i)) ∧ (∀ i, IsGLIrred (C i)) ∧ W = ⋃ i, C i}
  let seq : ℕ → Bad := fun m =>
    Nat.rec ⟨Z, hZ, hbad⟩
      (fun _ cur =>
        let h := hsplit cur.1 cur.2.1 cur.2.2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩) m
  have hstep : ∀ m, (seq (m + 1)).1 ⊂ (seq m).1 := fun m =>
    (hsplit (seq m).1 (seq m).2.1 (seq m).2.2).choose_spec.2.1
  have hmono : Monotone (fun m => glIdeal (seq m).1) :=
    monotone_nat_of_le_succ fun m => glIdeal_anti (hstep m).1
  have hnoeth : IsNoetherian (Poly n) (Poly n) := inferInstance
  rcases (monotone_stabilizes_iff_noetherian.mpr hnoeth)
    ⟨fun m => glIdeal (seq m).1, hmono⟩ with ⟨m, hm⟩
  have heq := eq_of_glIdeal_eq (seq (m + 1)).2.1 (seq m).2.1 (hm (m + 1) (Nat.le_succ m)).symm
  exact (hstep m).ne heq

/-- Existence and properties of the identity component `K°` of a closed subgroup `K ≤ GL_n(ℚ̄)`. -/
lemma exists_identity_component {n : ℕ} (K : Subgroup (GLQ n))
    (hK : IsGLZariskiClosed (K : Set (GLQ n))) :
    ∃ K₀ : Subgroup (GLQ n),
      K₀ ≤ K ∧
      IsGLZariskiClosed (K₀ : Set (GLQ n)) ∧
      IsGLConnected K₀ ∧
      (∃ Z' : Set (GLQ n), IsGLZariskiClosed Z' ∧ (1 : GLQ n) ∉ Z' ∧
        (K : Set (GLQ n)) = (K₀ : Set (GLQ n)) ∪ Z') ∧
      (∀ h : GLQ n, (∀ u ∈ K, h * u * h⁻¹ ∈ K) → ∀ u ∈ K₀, h * u * h⁻¹ ∈ K₀) ∧
      (K₀ = ⊥ → (K : Set (GLQ n)).Finite) := by
  classical
  rcases exists_fin_irred_decomp (K : Set (GLQ n)) hK with ⟨k, C, hCc, hCi, hKu⟩
  -- Remove redundant components: keep `i` if there is no `j` with `C i ⊂ C j`, and keep min index
  -- among equal components.
  let keep : Finset (Fin k) := Finset.univ.filter fun i =>
    (∀ j : Fin k, C i ⊆ C j → C j ⊆ C i) ∧ (∀ j : Fin k, C i = C j → i ≤ j)
  have hdom : ∀ i : Fin k, ∃ j ∈ keep, C i ⊆ C j := by
    intro i
    -- Pick `j₀` maximizing `C j` among `{j | C i ⊆ C j}` (by card of `{l | C l ⊆ C j}`).
    let S : Finset (Fin k) := Finset.univ.filter fun j => C i ⊆ C j
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.Subset.rfl⟩⟩
    let score : Fin k → ℕ := fun j => (Finset.univ.filter fun l => C l ⊆ C j).card
    rcases S.exists_max_image score hSne with ⟨j₀, hj₀S, hj₀max⟩
    have hij₀ : C i ⊆ C j₀ := (Finset.mem_filter.mp hj₀S).2
    have hmax : ∀ m : Fin k, C j₀ ⊆ C m → C m ⊆ C j₀ := by
      intro m hjm
      by_contra hnot
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hij₀.trans hjm⟩
      have hlt : score j₀ < score m := Finset.card_lt_card
        ⟨fun l hl => Finset.mem_filter.mpr
          ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.trans hjm⟩,
         fun h => hnot (Finset.mem_filter.mp
          (h (Finset.mem_filter.mpr ⟨Finset.mem_univ m, Set.Subset.rfl⟩))).2⟩
      exact not_lt_of_ge (hj₀max m hmS) hlt
    let EqS : Finset (Fin k) := Finset.univ.filter fun j => C j = C j₀
    have hEqne : EqS.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩⟩
    let j₁ := EqS.min' hEqne
    have hj₁eq : C j₁ = C j₀ := (Finset.mem_filter.mp (Finset.min'_mem EqS hEqne)).2
    refine ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, ?_, ?_⟩, hj₁eq.symm ▸ hij₀⟩
    · intro m hjm; rw [hj₁eq] at hjm ⊢; exact hmax m hjm
    · intro m hjm; exact Finset.min'_le EqS m
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hjm.symm.trans hj₁eq⟩)
  have hKkeep : (K : Set (GLQ n)) = ⋃ i ∈ keep, C i := by
    ext x; constructor
    · intro hx; rw [hKu, Set.mem_iUnion] at hx; rcases hx with ⟨i, hi⟩
      rcases hdom i with ⟨j, hj, hij⟩; exact Set.mem_biUnion hj (hij hi)
    · intro hx; rw [Set.mem_iUnion₂] at hx; rcases hx with ⟨i, _, hi⟩
      rw [hKu]; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hincomp : ∀ i ∈ keep, ∀ j ∈ keep, C i ⊆ C j → i = j := by
    intro i hi j hj hij
    have hji := (Finset.mem_filter.mp hi).2.1 j hij
    have heq : C i = C j := Set.Subset.antisymm hij hji
    exact le_antisymm ((Finset.mem_filter.mp hi).2.2 j heq)
      ((Finset.mem_filter.mp hj).2.2 i heq.symm)
  have habsorb : ∀ W : Set (GLQ n), IsGLIrred W → W ⊆ (K : Set (GLQ n)) →
      ∃ j ∈ keep, W ⊆ C j := fun W hW hWK =>
    isGLIrred_biUnion_mem hW keep C (fun j _ => hCc j) (hKkeep ▸ hWK)
  have h1mem : (1 : GLQ n) ∈ (K : Set (GLQ n)) := K.one_mem
  rw [hKkeep, Set.mem_iUnion₂] at h1mem
  rcases h1mem with ⟨i₀, hi₀, h1i₀⟩
  -- Uniqueness of the component containing `1`, plus closure under product.
  have hprod : ∀ a ∈ keep, ∀ b ∈ keep, (1 : GLQ n) ∈ C a → (1 : GLQ n) ∈ C b →
      ∃ c ∈ keep, (∀ x ∈ C a, ∀ y ∈ C b, x * y ∈ C c) := by
    intro a ha b hb _ _
    let T : Fin k → Set (GLQ n) := fun c => ⋂ y ∈ C b, (· * y) ⁻¹' C c
    have hTc : ∀ c ∈ keep, IsGLZariskiClosed (T c) := fun c _ => by
      have hTeq : T c = ⋂ y : C b, (· * y.1) ⁻¹' C c := by ext x; simp [T]
      rw [hTeq]
      exact isGLZariskiClosed_iInter fun y => isGLZariskiClosed_rightMul_preimage y.1 (hCc c)
    have hCaT : C a ⊆ ⋃ c ∈ keep, T c := by
      intro x hx
      have hxK : x ∈ K := by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion ha hx
      have hxCb : IsGLIrred ((x * ·) '' C b) :=
        isGLIrred_image (hCi b) (x * ·) (fun _ hZ => isGLZariskiClosed_leftMul_preimage x hZ)
      have hsub : (x * ·) '' C b ⊆ (K : Set (GLQ n)) := by
        rintro _ ⟨y, hy, rfl⟩
        exact K.mul_mem hxK (by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion hb hy)
      rcases habsorb _ hxCb hsub with ⟨c, hc, hxc⟩
      exact Set.mem_biUnion hc (Set.mem_iInter₂.mpr fun y hy => hxc ⟨y, hy, rfl⟩)
    rcases isGLIrred_biUnion_mem (hCi a) keep T hTc hCaT with ⟨c, hc, hac⟩
    exact ⟨c, hc, fun x hx y hy => Set.mem_iInter₂.mp (hac hx) y hy⟩
  have huniq1 : ∀ j ∈ keep, (1 : GLQ n) ∈ C j → j = i₀ := by
    intro j hj h1j
    rcases hprod j hj i₀ hi₀ h1j h1i₀ with ⟨c, hc, hmul⟩
    have hjc : C j ⊆ C c := fun x hx => by simpa using hmul x hx 1 h1i₀
    have hi₀c : C i₀ ⊆ C c := fun y hy => by simpa using hmul 1 h1j y hy
    exact (hincomp j hj c hc hjc).trans (hincomp i₀ hi₀ c hc hi₀c).symm
  have hmul₀ : ∀ x ∈ C i₀, ∀ y ∈ C i₀, x * y ∈ C i₀ := by
    rcases hprod i₀ hi₀ i₀ hi₀ h1i₀ h1i₀ with ⟨c, hc, hmul⟩
    have hci₀ : c = i₀ := (hincomp i₀ hi₀ c hc fun x hx => by simpa using hmul x hx 1 h1i₀).symm
    subst hci₀; exact hmul
  have hinv₀ : ∀ x ∈ C i₀, x⁻¹ ∈ C i₀ := by
    have hI : IsGLIrred ((·⁻¹) '' C i₀) :=
      isGLIrred_image (hCi i₀) (·⁻¹) (fun _ hZ => isGLZariskiClosed_inv_preimage hZ)
    have hsub : (·⁻¹) '' C i₀ ⊆ (K : Set (GLQ n)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact K.inv_mem (by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion hi₀ hx)
    rcases habsorb _ hI hsub with ⟨c, hc, hxc⟩
    have h1c : (1 : GLQ n) ∈ C c := hxc ⟨1, h1i₀, inv_one⟩
    rw [huniq1 c hc h1c] at hxc
    exact fun x hx => hxc ⟨x, hx, rfl⟩
  let K₀ : Subgroup (GLQ n) :=
    { carrier := C i₀
      one_mem' := h1i₀
      mul_mem' := fun hx hy => hmul₀ _ hx _ hy
      inv_mem' := fun hx => hinv₀ _ hx }
  refine ⟨K₀, fun x hx => by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion hi₀ hx,
    hCc i₀, (hCi i₀).2, ?_, ?_, ?_⟩
  · refine ⟨⋃ j ∈ keep.erase i₀, C j,
      isGLZariskiClosed_biUnion_finset _ C (fun j _ => hCc j), ?_, ?_⟩
    · rw [Set.mem_iUnion₂]; rintro ⟨j, hj, h1j⟩
      exact (Finset.mem_erase.mp hj).1 (huniq1 j (Finset.mem_of_mem_erase hj) h1j)
    · ext x; rw [hKkeep]; simp only [Set.mem_union, Set.mem_iUnion₂]
      constructor
      · rintro ⟨j, hj, hxj⟩
        by_cases hji : j = i₀
        · subst hji; exact Or.inl hxj
        · exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩
      · rintro (hx | ⟨j, hj, hxj⟩)
        · exact ⟨i₀, hi₀, hx⟩
        · exact ⟨j, Finset.mem_of_mem_erase hj, hxj⟩
  · intro h hnorm
    have hI : IsGLIrred ((fun u => h * u * h⁻¹) '' C i₀) :=
      isGLIrred_image (hCi i₀) _ (fun _ hZ => isGLZariskiClosed_conj_preimage h hZ)
    have hsub : (fun u => h * u * h⁻¹) '' C i₀ ⊆ (K : Set (GLQ n)) := by
      rintro _ ⟨u, hu, rfl⟩
      exact hnorm u (by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion hi₀ hu)
    rcases habsorb _ hI hsub with ⟨c, hc, huc⟩
    have h1c : (1 : GLQ n) ∈ C c := huc ⟨1, h1i₀, by simp⟩
    rw [huniq1 c hc h1c] at huc
    exact fun u hu => huc ⟨u, hu, rfl⟩
  · intro hbot
    have hC0 : C i₀ = {1} := by
      ext x; change x ∈ K₀ ↔ x = 1; rw [hbot]; exact Subgroup.mem_bot
    have hsing : ∀ j ∈ keep, (C j).Finite := by
      intro j hj
      rcases (hCi j).1 with ⟨x, hx⟩
      have hxK : x ∈ K := by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion hj hx
      have hI : IsGLIrred ((x⁻¹ * ·) '' C j) :=
        isGLIrred_image (hCi j) (x⁻¹ * ·) (fun _ hZ => isGLZariskiClosed_leftMul_preimage x⁻¹ hZ)
      have hsub : (x⁻¹ * ·) '' C j ⊆ (K : Set (GLQ n)) := by
        rintro _ ⟨y, hy, rfl⟩
        exact K.mul_mem (K.inv_mem hxK)
          (by rw [← SetLike.mem_coe, hKkeep]; exact Set.mem_biUnion hj hy)
      rcases habsorb _ hI hsub with ⟨c, hc, hxc⟩
      have h1c : (1 : GLQ n) ∈ C c := hxc ⟨x, hx, inv_mul_cancel x⟩
      rw [huniq1 c hc h1c, hC0] at hxc
      refine (Set.finite_singleton x).subset fun y hy => ?_
      have : x⁻¹ * y = 1 := Set.mem_singleton_iff.mp (hxc ⟨y, hy, rfl⟩)
      exact Set.mem_singleton_iff.mpr (inv_mul_eq_one.mp this).symm
    rw [hKkeep]
    exact keep.finite_toSet.biUnion hsing

/-! ### 3. Zariski tangent space (Lie algebra) and Cartier's intersection theorem -/

noncomputable def polyDiffAt {n : ℕ} (g : GLQ n) (p : Poly n) (X : MatQ n) : Qbar :=
  ∑ ij : Fin n × Fin n, eval (glEntry g) (pderiv ij p) * X ij.1 ij.2

lemma polyDiffAt_C {n : ℕ} (g : GLQ n) (c : Qbar) (X : MatQ n) :
    polyDiffAt g (C c) X = 0 := by simp [polyDiffAt]

lemma polyDiffAt_X {n : ℕ} (g : GLQ n) (ij : Fin n × Fin n) (X : MatQ n) :
    polyDiffAt g (MvPolynomial.X ij) X = X ij.1 ij.2 := by
  classical
  simp [polyDiffAt, Pi.single_apply]

lemma polyDiffAt_add {n : ℕ} (g : GLQ n) (p q : Poly n) (X : MatQ n) :
    polyDiffAt g (p + q) X = polyDiffAt g p X + polyDiffAt g q X := by
  simp [polyDiffAt, add_mul, Finset.sum_add_distrib]

lemma polyDiffAt_mul {n : ℕ} (g : GLQ n) (p q : Poly n) (X : MatQ n) :
    polyDiffAt g (p * q) X =
      eval (glEntry g) p * polyDiffAt g q X + eval (glEntry g) q * polyDiffAt g p X := by
  simp only [polyDiffAt, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma polyDiffAt_comp {n : ℕ} (g₁ g₂ : GLQ n) (F : Fin n × Fin n → Poly n)
    (hF : ∀ ij, eval (glEntry g₁) (F ij) = glEntry g₂ ij)
    (p : Poly n) (X : MatQ n) :
    polyDiffAt g₁ (eval₂Hom C F p) X =
      polyDiffAt g₂ p (Matrix.of fun i j => polyDiffAt g₁ (F (i, j)) X) := by
  have hev : ∀ q : Poly n, eval (glEntry g₁) (eval₂Hom C F q) = eval (glEntry g₂) q := by
    intro q; rw [eval_eval₂Hom_C, show (fun ij => eval (glEntry g₁) (F ij)) = glEntry g₂ from
      funext hF]
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyDiffAt_C]
  | add p q hp hq =>
    rw [map_add, polyDiffAt_add, hp, hq, ← polyDiffAt_add]
  | mul_X p ij hp =>
    rw [map_mul, eval₂Hom_X', polyDiffAt_mul, polyDiffAt_mul, hev p, hF ij, hp,
      polyDiffAt_X, eval_X, of_apply]

lemma polyDiffAt_leftMul {n : ℕ} (h g : GLQ n) (p : Poly n) (X : MatQ n) :
    polyDiffAt g (eval₂Hom C (leftMulPoly h) p) X =
      polyDiffAt (h * g) p ((h : MatQ n) * X) := by
  rw [polyDiffAt_comp g (h * g) (leftMulPoly h) (fun ij => (eval_leftMulPoly h g ij).symm)]
  congr 1; ext i j
  simp only [of_apply, leftMulPoly, Matrix.mul_apply]
  have : ∀ s : Finset (Fin n),
      polyDiffAt g (∑ l ∈ s, C ((h : MatQ n) i l) * MvPolynomial.X (l, j)) X =
      ∑ l ∈ s, (h : MatQ n) i l * X l j := by
    intro s; induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; simpa using polyDiffAt_C g 0 X
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, polyDiffAt_add, ih,
        polyDiffAt_mul, polyDiffAt_X, polyDiffAt_C]
      simp
  exact this Finset.univ

noncomputable def glTangent {n : ℕ} (K : Subgroup (GLQ n)) (g : GLQ n) :
    Submodule Qbar (MatQ n) where
  carrier := {X | ∀ p ∈ glIdeal (K : Set (GLQ n)), polyDiffAt g p X = 0}
  add_mem' {A B} ha hb p hp := by
    change polyDiffAt g p (A + B) = 0
    have : polyDiffAt g p (A + B) = polyDiffAt g p A + polyDiffAt g p B := by
      simp [polyDiffAt, mul_add, Finset.sum_add_distrib]
    rw [this, ha p hp, hb p hp, add_zero]
  zero_mem' p _ := by simp [polyDiffAt]
  smul_mem' c X hX p hp := by
    have h1 : polyDiffAt g p (c • X) = c * polyDiffAt g p X := by
      simp only [polyDiffAt, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change polyDiffAt g p (c • X) = 0
    rw [h1, hX p hp, mul_zero]

noncomputable abbrev glLie {n : ℕ} (K : Subgroup (GLQ n)) : Submodule Qbar (MatQ n) :=
  glTangent K 1

lemma glLie_mono {n : ℕ} {K₁ K₂ : Subgroup (GLQ n)} (h : K₁ ≤ K₂) :
    glLie K₁ ≤ glLie K₂ :=
  fun _ hX p hp => hX p (glIdeal_anti h hp)

lemma finrank_glTangent_eq {n : ℕ} (K : Subgroup (GLQ n)) {h : GLQ n} (hh : h ∈ K) :
    Module.finrank Qbar (glLie K) = Module.finrank Qbar (glTangent K h) := by
  have hfwd : ∀ X ∈ glLie K, (h : MatQ n) * X ∈ glTangent K h := by
    intro X hX p hp
    have hq : eval₂Hom C (leftMulPoly h) p ∈ glIdeal (K : Set (GLQ n)) := by
      intro g hg
      rw [eval_eval₂Hom_C, show (fun ij => eval (glEntry g) (leftMulPoly h ij)) =
        glEntry (h * g) from funext fun ij => (eval_leftMulPoly h g ij).symm]
      exact hp (h * g) (K.mul_mem hh hg)
    have := hX _ hq
    rwa [polyDiffAt_leftMul, mul_one] at this
  have hbwd : ∀ Y ∈ glTangent K h, ((h⁻¹ : GLQ n) : MatQ n) * Y ∈ glLie K := by
    intro Y hY p hp
    have hq : eval₂Hom C (leftMulPoly h⁻¹) p ∈ glIdeal (K : Set (GLQ n)) := by
      intro g hg
      rw [eval_eval₂Hom_C, show (fun ij => eval (glEntry g) (leftMulPoly h⁻¹ ij)) =
        glEntry (h⁻¹ * g) from funext fun ij => (eval_leftMulPoly h⁻¹ g ij).symm]
      exact hp (h⁻¹ * g) (K.mul_mem (K.inv_mem hh) hg)
    have := hY _ hq
    rwa [polyDiffAt_leftMul, inv_mul_cancel] at this
  let e : glLie K ≃ₗ[Qbar] glTangent K h :=
    { toFun := fun x => ⟨(h : MatQ n) * x.1, hfwd x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (Matrix.mul_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (Matrix.mul_smul _ c x.1)
      invFun := fun y => ⟨((h⁻¹ : GLQ n) : MatQ n) * y.1, hbwd y.1 y.2⟩
      left_inv := fun x => Subtype.ext (by
        change ((h⁻¹ : GLQ n) : MatQ n) * ((h : MatQ n) * x.1) = x.1
        rw [← Matrix.mul_assoc, show ((h⁻¹ : GLQ n) : MatQ n) * (h : MatQ n) = 1 from
          Units.inv_mul h, Matrix.one_mul])
      right_inv := fun y => Subtype.ext (by
        change (h : MatQ n) * (((h⁻¹ : GLQ n) : MatQ n) * y.1) = y.1
        rw [← Matrix.mul_assoc, show (h : MatQ n) * ((h⁻¹ : GLQ n) : MatQ n) = 1 from
          Units.mul_inv h, Matrix.one_mul]) }
  exact LinearEquiv.finrank_eq e

lemma glLie_eq_of_union {n : ℕ} {K₀ K : Subgroup (GLQ n)} (hle : K₀ ≤ K)
    {Z' : Set (GLQ n)} (hZ' : IsGLZariskiClosed Z') (h1 : (1 : GLQ n) ∉ Z')
    (hu : (K : Set (GLQ n)) = (K₀ : Set (GLQ n)) ∪ Z') :
    glLie K₀ = glLie K := by
  refine le_antisymm (glLie_mono hle) fun X hX p hp => ?_
  rcases hZ' with ⟨S, rfl⟩
  simp only [Set.mem_ofPred, not_forall] at h1
  rcases h1 with ⟨s, hs, hs1⟩
  have hsp : s * p ∈ glIdeal (K : Set (GLQ n)) := by
    intro g hg; rw [hu] at hg
    rcases hg with hg0 | hgZ
    · simp [hp g hg0]
    · simp [hgZ s hs]
  have h0 := hX (s * p) hsp
  rw [polyDiffAt_mul, hp 1 K₀.one_mem, zero_mul, add_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left hs1

/-- Left-invariant derivation on `Poly n` attached to `X ∈ MatQ n`. -/
noncomputable def leftInvDeriv {n : ℕ} (X : MatQ n) : Derivation Qbar (Poly n) (Poly n) where
  toFun p := ∑ ij : Fin n × Fin n,
    (∑ l : Fin n, MvPolynomial.X (ij.1, l) * C (X l ij.2)) * pderiv ij p
  map_add' p q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [(pderiv ij).map_smul, mul_smul_comm]
  map_one_eq_zero' := by simp
  leibniz' p q := by
    have hl : ∀ ij : Fin n × Fin n, pderiv ij (p * q) =
        p * pderiv ij q + q * pderiv ij p := fun ij => by simp [smul_eq_mul]
    change (∑ ij : Fin n × Fin n,
        (∑ l : Fin n, MvPolynomial.X (ij.1, l) * C (X l ij.2)) * pderiv ij (p * q)) =
      p * (∑ ij : Fin n × Fin n,
        (∑ l : Fin n, MvPolynomial.X (ij.1, l) * C (X l ij.2)) * pderiv ij q) +
      q * (∑ ij : Fin n × Fin n,
        (∑ l : Fin n, MvPolynomial.X (ij.1, l) * C (X l ij.2)) * pderiv ij p)
    simp only [hl, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma eval_leftInvDeriv {n : ℕ} (X : MatQ n) (g : GLQ n) (p : Poly n) :
    eval (glEntry g) (leftInvDeriv X p) = polyDiffAt g p ((g : MatQ n) * X) := by
  change eval (glEntry g) (∑ ij : Fin n × Fin n,
    (∑ l : Fin n, MvPolynomial.X (ij.1, l) * C (X l ij.2)) * pderiv ij p) = _
  simp only [polyDiffAt, map_sum, map_mul, eval_X, eval_C, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ij _ => mul_comm _ _

lemma eval_one_leftInvDeriv {n : ℕ} (X : MatQ n) (p : Poly n) :
    eval (glEntry (1 : GLQ n)) (leftInvDeriv X p) = polyDiffAt 1 p X := by
  rw [eval_leftInvDeriv]; simp

lemma leftInvDeriv_mem_glIdeal {n : ℕ} {K : Subgroup (GLQ n)} {X : MatQ n}
    (hX : X ∈ glLie K) {p : Poly n} (hp : p ∈ glIdeal (K : Set (GLQ n))) :
    leftInvDeriv X p ∈ glIdeal (K : Set (GLQ n)) := by
  intro h hh
  have h1 := polyDiffAt_leftMul h 1 p X
  rw [mul_one] at h1
  rw [eval_leftInvDeriv, ← h1]
  refine hX _ fun g hg => ?_
  rw [eval_eval₂Hom_C, show (fun ij => eval (glEntry g) (leftMulPoly h ij)) =
    glEntry (h * g) from funext fun ij => (eval_leftMulPoly h g ij).symm]
  exact hp (h * g) (K.mul_mem hh hg)

lemma deriv_iter_mul {R : Type*} [CommRing R] [Algebra Qbar R] (D : Derivation Qbar R R) :
    ∀ (k : ℕ) (a b : R),
      (D^[k]) (a * b) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * ((D^[j]) a * (D^[k - j]) b)
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [Function.iterate_succ_apply', deriv_iter_mul D k a b, map_sum]
    have hstep : ∀ j ∈ Finset.range (k + 1),
        D ((k.choose j : R) * ((D^[j]) a * (D^[k - j]) b)) =
          (k.choose j : R) * ((D^[j + 1]) a * (D^[k - j]) b) +
          (k.choose j : R) * ((D^[j]) a * (D^[k - j + 1]) b) := by
      intro j _
      have hcast : (k.choose j : R) = algebraMap Qbar R (k.choose j : Qbar) := by simp
      rw [hcast, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, ← hcast,
        D.leibniz, smul_eq_mul, smul_eq_mul, Function.iterate_succ_apply',
        Function.iterate_succ_apply', mul_add]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (k + 1)]
    rw [Finset.sum_range_succ (fun j => (k.choose j : R) * ((D^[j + 1]) a * (D^[k - j]) b)) k]
    rw [Finset.sum_range_succ' (fun j => (k.choose j : R) * ((D^[j]) a * (D^[k - j + 1]) b)) k]
    rw [Finset.sum_range_succ _ k]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Function.iterate_zero_apply,
      Nat.choose_zero_right, Nat.sub_zero]
    have hmid : ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : R) * ((D^[j + 1]) a * (D^[k + 1 - (j + 1)]) b) =
        (∑ j ∈ Finset.range k, (k.choose j : R) * ((D^[j + 1]) a * (D^[k - j]) b)) +
        (∑ j ∈ Finset.range k, (k.choose (j + 1) : R) *
          ((D^[j + 1]) a * (D^[k - (j + 1) + 1]) b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
      have hs1 : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ k j
      have hs2 : k - (j + 1) + 1 = k - j := by omega
      rw [hs1, hs2, Nat.choose_succ_succ, Nat.cast_add, add_mul]
    rw [hmid]; ring

lemma deriv_iter_pow_eval {R : Type*} [CommRing R] [Algebra Qbar R] (D : Derivation Qbar R R)
    (ε : R →+* Qbar) (f : R) (hf : ε f = 0) :
    ∀ (m : ℕ), (∀ k < m, ε ((D^[k]) (f ^ m)) = 0) ∧
      ε ((D^[m]) (f ^ m)) = (m.factorial : Qbar) * (ε (D f)) ^ m
  | 0 => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), by simp⟩
  | m + 1 => by
    rcases deriv_iter_pow_eval D ε f hf m with ⟨hless, heq⟩
    have hexpand : ∀ k, ε ((D^[k]) (f ^ (m + 1))) =
        ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : Qbar) * (ε ((D^[j + 1]) f) * ε ((D^[k - (j + 1)]) (f ^ m))) := by
      intro k
      rw [pow_succ', deriv_iter_mul, map_sum, Finset.sum_range_succ']
      simp [hf]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hexpand]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hsub : k - (j + 1) < m := by have := Finset.mem_range.mp hj; omega
      simp [hless _ hsub]
    · rw [hexpand, Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range m,
          ((m + 1).choose (j + 1 + 1) : Qbar) *
            (ε ((D^[j + 1 + 1]) f) * ε ((D^[m + 1 - (j + 1 + 1)]) (f ^ m))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hsub : m + 1 - (j + 1 + 1) < m := by omega
        rw [hless _ hsub, mul_zero, mul_zero]
      rw [hrest, zero_add, Nat.choose_one_right, Nat.add_sub_cancel, Function.iterate_one,
        heq, Nat.factorial_succ, Nat.cast_mul, pow_succ']
      ring

/-- Cartier's intersection theorem in characteristic `0`:
for any two closed subgroups `H, B ≤ GL_n(ℚ̄)`, `Lie(H ∩ B) = Lie(H) ∩ Lie(B)`. -/
lemma glLie_inf {n : ℕ} (H B : Subgroup (GLQ n))
    (hH : IsGLZariskiClosed (H : Set (GLQ n)))
    (hB : IsGLZariskiClosed (B : Set (GLQ n))) :
    glLie (H ⊓ B) = glLie H ⊓ glLie B := by
  refine le_antisymm (le_inf (glLie_mono inf_le_left) (glLie_mono inf_le_right)) ?_
  rintro X ⟨hXH, hXB⟩ f hf
  let J : Ideal (Poly n) := glIdeal (H : Set (GLQ n)) ⊔ glIdeal (B : Set (GLQ n))
  have hvan : detPoly n * f ∈
      MvPolynomial.vanishingIdeal Qbar (MvPolynomial.zeroLocus Qbar J) := by
    intro x hx
    rw [map_mul]
    by_cases hdet : eval x (detPoly n) = 0
    · simp [hdet]
    · let M : MatQ n := Matrix.of fun i j => x (i, j)
      have hxM : x = fun ij => M ij.1 ij.2 := funext fun _ => rfl
      rw [hxM, eval_detPoly_mat] at hdet
      let g : GLQ n := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hdet)
      have hxg : x = glEntry g := rfl
      have hxe : ∀ q : Poly n, eval (glEntry g) q = aeval x q := fun _ => rfl
      have hgH : g ∈ H := by
        rw [← SetLike.mem_coe, ← glZero_glIdeal hH]
        exact fun p hp => (hxe p).trans (hx p (Submodule.mem_sup_left hp))
      have hgB : g ∈ B := by
        rw [← SetLike.mem_coe, ← glZero_glIdeal hB]
        exact fun p hp => (hxe p).trans (hx p (Submodule.mem_sup_right hp))
      have hfx : aeval x f = 0 := (hxe f).symm.trans (hf g ⟨hgH, hgB⟩)
      change eval x (detPoly n) * aeval x f = 0
      rw [hfx, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  rcases hvan with ⟨N, hN⟩
  have hJ1 : ∀ p ∈ J, eval (glEntry (1 : GLQ n)) p = 0 := by
    intro p hp
    rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, ha 1 H.one_mem, hb 1 B.one_mem, add_zero]
  let D := leftInvDeriv X
  have hDJ : ∀ k, ∀ p ∈ J, (D^[k]) p ∈ J := by
    intro k
    induction k with
    | zero => intro p hp; exact hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      rcases Submodule.mem_sup.mp (ih p hp) with ⟨a, ha, b, hb, hab⟩
      rw [← hab, map_add]
      exact J.add_mem (Submodule.mem_sup_left (leftInvDeriv_mem_glIdeal hXH ha))
        (Submodule.mem_sup_right (leftInvDeriv_mem_glIdeal hXB hb))
  have h0 : eval (glEntry (1 : GLQ n)) ((D^[N]) (detPoly n ^ N * f ^ N)) = 0 := by
    rw [← mul_pow]; exact hJ1 _ (hDJ N _ hN)
  have hf1 : eval (glEntry (1 : GLQ n)) f = 0 := hf 1 ⟨H.one_mem, B.one_mem⟩
  rcases deriv_iter_pow_eval D (eval (glEntry (1 : GLQ n))) f hf1 N with ⟨hless, heq⟩
  rw [deriv_iter_mul, map_sum, Finset.sum_range_succ'] at h0
  have hrest : ∑ j ∈ Finset.range N,
      eval (glEntry (1 : GLQ n))
        ((N.choose (j + 1) : Poly n) *
          ((D^[j + 1]) (detPoly n ^ N) * (D^[N - (j + 1)]) (f ^ N))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hsub : N - (j + 1) < N := by have := Finset.mem_range.mp hj; omega
    simp [hless _ hsub]
  rw [hrest, zero_add] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply,
    Nat.sub_zero, map_mul, map_pow, eval_detPoly_one, one_pow, heq] at h0
  have hfac : (N.factorial : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hpow0 : eval (glEntry (1 : GLQ n)) (D f) ^ N = 0 := (mul_eq_zero.mp h0).resolve_left hfac
  have hdf := eq_zero_of_pow_eq_zero hpow0
  rwa [eval_one_leftInvDeriv] at hdf

/-! ### 4. Dimension theorem `finrank (glLie H) = primeTrdeg (glIdeal H)` in characteristic `0` -/

lemma glIdeal_isPrime {n : ℕ} (H : Subgroup (GLQ n)) (hH : IsGLConnected H) :
    (glIdeal (H : Set (GLQ n))).IsPrime := by
  refine ⟨fun htop => ?_, fun {p q} hpq => ?_⟩
  · have : (1 : Poly n) ∈ glIdeal (H : Set (GLQ n)) := htop ▸ Submodule.mem_top
    have h1 : eval (glEntry (1 : GLQ n)) (1 : Poly n) = 0 := this 1 H.one_mem
    rw [map_one] at h1; exact one_ne_zero h1
  · have hsub : (H : Set (GLQ n)) ⊆ glZero {p} ∪ glZero {q} := by
      intro g hg
      have := hpq g hg; rw [map_mul] at this
      exact (mul_eq_zero.mp this).imp (fun h _ h' => by rwa [Set.mem_singleton_iff.mp h'])
        (fun h _ h' => by rwa [Set.mem_singleton_iff.mp h'])
    rcases hH _ _ ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hsub with h | h
    · exact Or.inl fun g hg => h hg p rfl
    · exact Or.inr fun g hg => h hg q rfl

section PrimeDim

variable {σ : Type} [Fintype σ] [DecidableEq σ]

abbrev QuotDom (P : Ideal (MvPolynomial σ Qbar)) := MvPolynomial σ Qbar ⧸ P
abbrev FracDom (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] := FractionRing (QuotDom P)

noncomputable def toFrac (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] :
    MvPolynomial σ Qbar →+* FracDom P :=
  (algebraMap (QuotDom P) (FracDom P)).comp (Ideal.Quotient.mk P)

omit [Fintype σ] [DecidableEq σ] in
lemma toFrac_eq_zero_iff (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime]
    (p : MvPolynomial σ Qbar) : toFrac P p = 0 ↔ p ∈ P := by
  simp only [toFrac, RingHom.comp_apply]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The generic tangent space `{v ∈ L^σ | ∀ f ∈ P, ∑ i, π(∂_i f) * v i = 0}`. -/
noncomputable def genTangent (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] :
    Submodule (FracDom P) (σ → FracDom P) where
  carrier := {v | ∀ f ∈ P, ∑ i : σ, toFrac P (pderiv i f) * v i = 0}
  add_mem' ha hb f hf := by simp [mul_add, Finset.sum_add_distrib, ha f hf, hb f hf]
  zero_mem' _ _ := by simp
  smul_mem' c v hv f hf := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ i : σ, toFrac P (pderiv i f) * (c * v i) =
        c * ∑ i : σ, toFrac P (pderiv i f) * v i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hv f hf, mul_zero]

/-- Extend a `Qbar`-derivation on a subfield `F ≤ E` (`CharZero E`) by a single algebraic element
`y ∈ E`. -/
lemma extend_derivation_simple {E : Type} [Field E] [Algebra Qbar E]
    (F : Subfield E) (hQ : ∀ c : Qbar, algebraMap Qbar E c ∈ F)
    (d : F → E)
    (hd_add : ∀ a b : F, d (a + b) = d a + d b)
    (hd_mul : ∀ a b : F, d (a * b) = (a : E) * d b + (b : E) * d a)
    (_hd_q : ∀ c : Qbar, d ⟨algebraMap Qbar E c, hQ c⟩ = 0)
    (y : E) (hy : IsAlgebraic F y) :
    ∃ d' : IntermediateField.adjoin F ({y} : Set E) → E,
      (∀ a b, d' (a + b) = d' a + d' b) ∧
      (∀ a b, d' (a * b) = (a : E) * d' b + (b : E) * d' a) ∧
      (∀ a : F, d' ⟨a.1,
        (IntermediateField.adjoin F ({y} : Set E)).algebraMap_mem a⟩ = d a) := by
  classical
  have hint : IsIntegral F y := hy.isIntegral
  let μ : Polynomial F := minpoly F y
  have hμ_irr : Irreducible μ := minpoly.irreducible hint
  have hμ_eval : Polynomial.aeval y μ = 0 := minpoly.aeval F y
  -- `eval y (derivative μ) ≠ 0` since `CharZero F` and `μ` is irreducible.
  have hczE : CharZero E := charZero_of_injective_algebraMap (algebraMap Qbar E).injective
  have hczF : CharZero F := ⟨fun a b h => by
    have hE : (a : E) = (b : E) := by exact_mod_cast congr_arg Subtype.val h
    exact @Nat.cast_injective E _ hczE a b hE⟩
  have hμ'_ne : Polynomial.aeval y (Polynomial.derivative μ) ≠ 0 := by
    intro h0
    have hdvd : μ ∣ Polynomial.derivative μ := minpoly.dvd F y h0
    have hdeg_pos : 0 < μ.natDegree := minpoly.natDegree_pos hint
    have hder_ne : Polynomial.derivative μ ≠ 0 := by
      intro hdz
      have hlc : μ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hμ_irr.ne_zero
      have hc := congr_arg (fun q : Polynomial F => q.coeff (μ.natDegree - 1)) hdz
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel hdeg_pos, Polynomial.coeff_natDegree] at hc
      have hcast : ((μ.natDegree - 1 : ℕ) : F) + 1 = (μ.natDegree : F) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hdeg_pos]
      rw [hcast] at hc
      exact mul_ne_zero hlc ((@Nat.cast_ne_zero F _ hczF _).mpr hdeg_pos.ne') hc
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hder_ne)
      (Polynomial.natDegree_derivative_lt hdeg_pos.ne')
  -- Apply `d` to coefficients of any polynomial `p : Polynomial F` and evaluate at `y`.
  let coeffD : Polynomial F → E := fun p => p.sum fun k a => d a * y ^ k
  have hd0 : d 0 = 0 := by simpa using hd_add 0 0
  have hcoeffD_add : ∀ p q, coeffD (p + q) = coeffD p + coeffD q := fun p q =>
    Polynomial.sum_add_index p q _ (fun _ => by rw [hd0, zero_mul])
      (fun _ _ _ => by rw [hd_add, add_mul])
  have hcoeffD_mul : ∀ p q, coeffD (p * q) =
      Polynomial.aeval y p * coeffD q + Polynomial.aeval y q * coeffD p := by
    intro p
    refine Polynomial.induction_on' p (fun p₁ p₂ h₁ h₂ q => ?_) (fun k a q => ?_)
    · rw [add_mul, hcoeffD_add, h₁, h₂, map_add, hcoeffD_add]; ring
    · refine Polynomial.induction_on' q (fun q₁ q₂ h₁ h₂ => ?_) (fun m b => ?_)
      · rw [mul_add, hcoeffD_add, h₁, h₂, map_add, hcoeffD_add]; ring
      · have hmon : ∀ (n : ℕ) (c : F), coeffD (Polynomial.monomial n c) = d c * y ^ n := fun _ _ =>
          Polynomial.sum_monomial_index _ _ (by rw [hd0, zero_mul])
        rw [Polynomial.monomial_mul_monomial, hmon, hmon, hmon, hd_mul,
          Polynomial.aeval_monomial, Polynomial.aeval_monomial, pow_add]
        change ((a : E) * d b + (b : E) * d a) * (y ^ k * y ^ m) =
          (a : E) * y ^ k * (d b * y ^ m) + (b : E) * y ^ m * (d a * y ^ k)
        ring
  let w : E := -(coeffD μ) / Polynomial.aeval y (Polynomial.derivative μ)
  let polyD : Polynomial F → E := fun p =>
    coeffD p + Polynomial.aeval y (Polynomial.derivative p) * w
  have hpolyD_add : ∀ p q, polyD (p + q) = polyD p + polyD q := by
    intro p q; simp only [polyD, hcoeffD_add, map_add]; ring
  have hpolyD_mul : ∀ p q, polyD (p * q) =
      Polynomial.aeval y p * polyD q + Polynomial.aeval y q * polyD p := by
    intro p q
    simp only [polyD, hcoeffD_mul, Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hpolyD_μ : polyD μ = 0 := by
    simp only [polyD, w]; rw [mul_div_cancel₀ _ hμ'_ne, add_neg_cancel]
  have hpolyD_ker : ∀ p : Polynomial F, Polynomial.aeval y p = 0 → polyD p = 0 := by
    intro p hp
    rcases minpoly.dvd F y hp with ⟨q, rfl⟩
    rw [hpolyD_mul, hμ_eval, hpolyD_μ, mul_zero, zero_mul, add_zero]
  have hsurj : ∀ z : IntermediateField.adjoin F ({y} : Set E),
      ∃ p : Polynomial F, Polynomial.aeval y p = z.1 := by
    intro z
    have hz : z.1 ∈ (Algebra.adjoin F ({y} : Set E) : Set E) := by
      have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy
      rw [← heq]; exact z.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    rcases hz with ⟨p, hp⟩; exact ⟨p, hp⟩
  let d' : IntermediateField.adjoin F ({y} : Set E) → E :=
    fun z => polyD (hsurj z).choose
  have hd'_eq : ∀ (z : IntermediateField.adjoin F ({y} : Set E)) (p : Polynomial F),
      Polynomial.aeval y p = z.1 → d' z = polyD p := by
    intro z p hp
    have hsub : Polynomial.aeval y ((hsurj z).choose - p) = 0 := by
      rw [map_sub, (hsurj z).choose_spec, hp, sub_self]
    have h0 := hpolyD_ker _ hsub
    have hadd := hpolyD_add ((hsurj z).choose - p) p
    rw [sub_add_cancel, h0, zero_add] at hadd
    exact hadd
  refine ⟨d', fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · rcases hsurj a with ⟨p, hp⟩; rcases hsurj b with ⟨q, hq⟩
    rw [hd'_eq a p hp, hd'_eq b q hq,
      hd'_eq (a + b) (p + q) (by rw [map_add, hp, hq]; rfl), hpolyD_add]
  · rcases hsurj a with ⟨p, hp⟩; rcases hsurj b with ⟨q, hq⟩
    rw [hd'_eq a p hp, hd'_eq b q hq,
      hd'_eq (a * b) (p * q) (by rw [map_mul, hp, hq]; rfl), hpolyD_mul, hp, hq]
  · rw [hd'_eq _ (Polynomial.C a) (by rw [Polynomial.aeval_C]; rfl)]
    simp only [polyD, Polynomial.derivative_C, map_zero, zero_mul, add_zero, coeffD]
    rw [← Polynomial.monomial_zero_left,
      Polynomial.sum_monomial_index _ _ (by rw [hd0, zero_mul]), pow_zero, mul_one]

/-- Extend a derivation on a subfield `F ≤ E` across finitely many algebraic elements. -/
lemma extend_derivation_finset {E : Type} [Field E] [Algebra Qbar E]
    {F : Subfield E} (hQ : ∀ c : Qbar, algebraMap Qbar E c ∈ F)
    (d : F → E)
    (hd_add : ∀ a b : F, d (a + b) = d a + d b)
    (hd_mul : ∀ a b : F, d (a * b) = (a : E) * d b + (b : E) * d a)
    (hd_q : ∀ c : Qbar, d ⟨algebraMap Qbar E c, hQ c⟩ = 0) :
    ∀ (s : Finset E), (∀ y ∈ s, IsAlgebraic F y) →
      ∃ (F' : Subfield E) (hFF' : F ≤ F') (d' : F' → E),
        (s : Set E) ⊆ F' ∧
        (∀ a b : F', d' (a + b) = d' a + d' b) ∧
        (∀ a b : F', d' (a * b) = (a : E) * d' b + (b : E) * d' a) ∧
        (∀ a : F, d' ⟨a.1, hFF' a.2⟩ = d a) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨F, le_rfl, d, by simp, hd_add, hd_mul, fun _ => rfl⟩
  | @insert y s _ ih =>
    intro halg
    rcases ih (fun z hz => halg z (Finset.mem_insert_of_mem hz)) with
      ⟨F₁, hFF₁, d₁, hs₁, hadd₁, hmul₁, hext₁⟩
    have hQ₁ : ∀ c : Qbar, algebraMap Qbar E c ∈ F₁ := fun c => hFF₁ (hQ c)
    have hd₁_q : ∀ c : Qbar, d₁ ⟨algebraMap Qbar E c, hQ₁ c⟩ = 0 := by
      intro c; rw [hext₁ ⟨algebraMap Qbar E c, hQ c⟩]; exact hd_q c
    have hy₁ : IsAlgebraic F₁ y := by
      rcases halg y (Finset.mem_insert_self y s) with ⟨p, hpne, hp0⟩
      let incl : F →+* F₁ :=
        { toFun := fun a => ⟨a.1, hFF₁ a.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hinj : Function.Injective incl := fun _ _ h =>
        Subtype.ext (congr_arg Subtype.val h : _)
      refine ⟨p.map incl, (Polynomial.map_ne_zero_iff hinj).mpr hpne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap F₁ E).comp incl = algebraMap F E := RingHom.ext fun _ => rfl
      rw [hcomp]; exact hp0
    rcases extend_derivation_simple F₁ hQ₁ d₁ hadd₁ hmul₁ hd₁_q y hy₁ with
      ⟨d₂, hadd₂, hmul₂, hext₂⟩
    let F₂ : Subfield E := (IntermediateField.adjoin F₁ ({y} : Set E)).toSubfield
    have hF₁₂ : F₁ ≤ F₂ := fun z hz =>
      (IntermediateField.adjoin F₁ ({y} : Set E)).algebraMap_mem ⟨z, hz⟩
    refine ⟨F₂, hFF₁.trans hF₁₂, d₂, ?_, hadd₂, hmul₂, fun a => ?_⟩
    · rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨IntermediateField.mem_adjoin_simple_self F₁ y, hs₁.trans hF₁₂⟩
    · exact (hext₂ ⟨a.1, hFF₁ a.2⟩).trans (hext₁ a)

omit [Fintype σ] [DecidableEq σ] in
lemma algIndep_iff_zero {B : Finset σ} (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] :
    AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)) ↔
      ∀ q : MvPolynomial B Qbar, eval₂Hom C (fun i : B => X i.1) q ∈ P → q = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun q => ?_
  have heq : aeval (fun i : B => toFrac P (X i.1)) q =
      toFrac P (eval₂Hom C (fun i : B => X i.1) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => rw [aeval_C, eval₂Hom_C]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, aeval_X, eval₂Hom_X', ha]
  rw [heq, toFrac_eq_zero_iff]

omit [Fintype σ] in
lemma isAlgebraic_of_insert_dep {B : Finset σ} (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime]
    (hB : AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)))
    (F₀ : Subfield (FracDom P))
    (hQ : ∀ c : Qbar, algebraMap Qbar (FracDom P) c ∈ F₀)
    (hXB : ∀ i : B, toFrac P (X i.1) ∈ F₀)
    {j : σ} (hnot : ¬ AlgebraicIndependent Qbar
      (fun i : (insert j B : Finset σ) => toFrac P (X i.1))) :
    IsAlgebraic F₀ (toFrac P (X j)) := by
  by_cases hjB : j ∈ B
  · refine ⟨Polynomial.X - Polynomial.C ⟨toFrac P (X j), hXB ⟨j, hjB⟩⟩,
      Polynomial.X_sub_C_ne_zero _, ?_⟩
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
  · rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨q, hq0, hqne⟩
    -- Rewrite `q : MvPolynomial (insert j B) Qbar` as a univariate polynomial in `j`.
    let e : (insert j B : Finset σ) ≃ Option B :=
      { toFun := fun i => if h : i.1 = j then none else
          some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun o => match o with
          | none => ⟨j, Finset.mem_insert_self j B⟩
          | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        left_inv := fun i => by dsimp; split_ifs with h <;> exact Subtype.ext (by simp [h])
        right_inv := fun o => by
          cases o with
          | none => simp
          | some i =>
            have hne : i.1 ≠ j := fun h => hjB (h ▸ i.2)
            simp [hne] }
    let r : Polynomial (MvPolynomial B Qbar) :=
      (MvPolynomial.optionEquivLeft Qbar B) (MvPolynomial.rename e q)
    have hrne : r ≠ 0 := by
      intro hr0; apply hqne
      have h1 : MvPolynomial.rename e q = 0 := (MvPolynomial.optionEquivLeft Qbar B).injective
        (hr0.trans (map_zero _).symm)
      exact MvPolynomial.rename_injective e e.injective (h1.trans (map_zero _).symm)
    let evB : MvPolynomial B Qbar →+* F₀ :=
      eval₂Hom
        { toFun := fun c => ⟨algebraMap Qbar (FracDom P) c, hQ c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
        (fun i => ⟨toFrac P (X i.1), hXB i⟩)
    have hevB_val : ∀ a : MvPolynomial B Qbar,
        (evB a : FracDom P) = aeval (fun i : B => toFrac P (X i.1)) a := by
      intro a; induction a using MvPolynomial.induction_on with
      | C c => rw [eval₂Hom_C, aeval_C]; rfl
      | add a b ha hb => rw [map_add, map_add, Subfield.coe_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, Subfield.coe_mul, ha, eval₂Hom_X', aeval_X]
    have hevB_inj : Function.Injective evB := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have : aeval (fun i : B => toFrac P (X i.1)) a = 0 := by
        rw [← hevB_val a, ha]; rfl
      exact algebraicIndependent_iff.mp hB a this
    refine ⟨r.map evB, (Polynomial.map_ne_zero_iff hevB_inj).mpr hrne, ?_⟩
    -- Show `aeval (toFrac P (X j)) (r.map evB) = aeval ... q = 0`.
    have heval : ∀ u : MvPolynomial (Option B) Qbar,
        Polynomial.aeval (toFrac P (X j))
          (((MvPolynomial.optionEquivLeft Qbar B) u).map evB) =
        aeval (fun o : Option B => Option.casesOn o (toFrac P (X j))
          (fun i => toFrac P (X i.1))) u := by
      intro u; induction u using MvPolynomial.induction_on with
      | C c =>
        have h1 : (MvPolynomial.optionEquivLeft Qbar B) (C c) = Polynomial.C (C c) :=
          (MvPolynomial.optionEquivLeft Qbar B).commutes c
        rw [h1, Polynomial.map_C, Polynomial.aeval_C, aeval_C]
        exact (hevB_val (C c)).trans (aeval_C _ c)
      | add a b ha hb => simp [ha, hb]
      | mul_X a o ha =>
        rw [map_mul, Polynomial.map_mul, map_mul, ha, map_mul, aeval_X]
        cases o with
        | none => simp [MvPolynomial.optionEquivLeft_X_none]
        | some i =>
          simp only [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
          exact congrArg _ ((hevB_val (X i)).trans (aeval_X _ i))
    rw [heval, aeval_rename]
    have hfn : (fun o : Option B => Option.casesOn o (toFrac P (X j))
        (fun i => toFrac P (X i.1))) ∘ e =
        (fun i : (insert j B : Finset σ) => toFrac P (X i.1)) := by
      ext i; simp only [Function.comp_apply, e]; dsimp
      split_ifs with h
      · simp [h]
      · rfl
    rwa [hfn]

omit [DecidableEq σ] in
lemma exists_max_algIndep (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] :
    ∃ B : Finset σ,
      AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)) ∧
      ∀ B' : Finset σ, AlgebraicIndependent Qbar (fun i : B' => toFrac P (X i.1)) →
        B'.card ≤ B.card := by
  classical
  let S : Finset (Finset σ) := Finset.univ.filter fun B =>
    AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1))
  have h0 : (∅ : Finset σ) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
  rcases S.exists_max_image Finset.card ⟨∅, h0⟩ with ⟨B, hBS, hmax⟩
  exact ⟨B, (Finset.mem_filter.mp hBS).2,
    fun B' hB' => hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ B', hB'⟩)⟩

/-- For any maximal algebraically independent coordinate set `B`,
`finrank_L (genTangent P) = |B|`. -/
lemma genTangent_exists_dual (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime]
    (B : Finset σ)
    (hB : AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)))
    (F₀ : Subfield (FracDom P))
    (hF₀ : F₀ = Subfield.closure (Set.range (algebraMap Qbar (FracDom P)) ∪
      Set.range (fun i : B => toFrac P (X i.1))))
    (hQ : ∀ c : Qbar, algebraMap Qbar (FracDom P) c ∈ F₀)
    (hXB : ∀ i : B, toFrac P (X i.1) ∈ F₀)
    (halg_all : ∀ j : σ, IsAlgebraic F₀ (toFrac P (X j)))
    (i₀ : B) :
    ∃ v ∈ genTangent P, ∀ i : B, v i.1 = if i = i₀ then 1 else 0 := by
  let L := FracDom P
  -- Coordinate derivative `pderiv i₀` on `MvPolynomial B Qbar`, extended to `F₀` on fractions.
  let evB : MvPolynomial B Qbar →+* L := eval₂Hom (algebraMap Qbar L)
    (fun i : B => toFrac P (X i.1))
  have hevB_inj : Function.Injective evB := by
    rw [injective_iff_map_eq_zero]
    exact fun q hq => algebraicIndependent_iff.mp hB q hq
  -- Every `z ∈ F₀` is a ratio `evB a / evB b` with `b ≠ 0`.
  let FracB : Subfield L :=
    { carrier := {z | ∃ a b : MvPolynomial B Qbar, b ≠ 0 ∧ z * evB b = evB a}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨a, b, hb, h⟩ => ⟨-a, b, hb, by rw [map_neg, neg_mul, h]⟩
      add_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ =>
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          rw [map_mul, map_add, map_mul, map_mul]
          linear_combination evB b₂ * h₁ + evB b₁ * h₂⟩
      mul_mem' := fun {z₁ z₂} ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ =>
        ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          rw [map_mul, map_mul]
          calc z₁ * z₂ * (evB b₁ * evB b₂) = (z₁ * evB b₁) * (z₂ * evB b₂) := by ring
            _ = _ := by rw [h₁, h₂]⟩
      inv_mem' := fun {z} ⟨a, b, hb, h⟩ => by
        by_cases hz : z = 0
        · subst hz; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : a ≠ 0 := by
            rintro rfl; rw [map_zero] at h
            exact mul_ne_zero hz (fun hb0 => hb (hevB_inj (hb0.trans (map_zero evB).symm))) h
          refine ⟨b, a, ha, ?_⟩
          rw [← h, inv_mul_cancel_left₀ hz] }
  have hF₀_sub : F₀ ≤ FracB := by
    rw [hF₀, Subfield.closure_le]
    intro z hz
    rcases hz with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨C c, 1, one_ne_zero, by rw [map_one, mul_one]; simp [evB]; rfl⟩
    · exact ⟨X i, 1, one_ne_zero, by rw [map_one, mul_one]; simp [evB]⟩
  let dpB : MvPolynomial B Qbar → L := fun q => evB (pderiv i₀ q)
  have hrep0 : ∀ z : F₀, ∃ a b : MvPolynomial B Qbar, b ≠ 0 ∧ z.1 * evB b = evB a :=
    fun z => hF₀_sub z.2
  have hbnz : ∀ {b : MvPolynomial B Qbar}, b ≠ 0 → evB b ≠ 0 :=
    fun hb h0 => hb (hevB_inj (h0.trans (map_zero evB).symm))
  let d₀ : F₀ → L := fun z =>
    let a := (hrep0 z).choose
    let b := (hrep0 z).choose_spec.choose
    (dpB a * evB b - evB a * dpB b) / (evB b) ^ 2
  have hd₀_eq : ∀ (z : F₀) (a b : MvPolynomial B Qbar) (hb : b ≠ 0),
      z.1 * evB b = evB a →
      d₀ z = (dpB a * evB b - evB a * dpB b) / (evB b) ^ 2 := by
    intro z a b hb hzb
    let a₀ := (hrep0 z).choose
    let b₀ := (hrep0 z).choose_spec.choose
    have hb₀ : b₀ ≠ 0 := (hrep0 z).choose_spec.choose_spec.1
    have hzb₀ : z.1 * evB b₀ = evB a₀ := (hrep0 z).choose_spec.choose_spec.2
    have hcrL : evB (a₀ * b) = evB (a * b₀) := by
      rw [map_mul, map_mul, ← hzb₀, ← hzb]; ring
    have hcr : a₀ * b = a * b₀ := hevB_inj hcrL
    have hdcr : dpB (a₀ * b) = dpB (a * b₀) := congr_arg dpB hcr
    have hl0 : ∀ u w, dpB (u * w) = evB u * dpB w + evB w * dpB u := fun u w => by
      simp only [dpB]; rw [show pderiv i₀ (u * w) = u * pderiv i₀ w + w * pderiv i₀ u from
        by simp [smul_eq_mul], map_add, map_mul, map_mul]
    rw [hl0, hl0] at hdcr
    change (evB (pderiv i₀ a₀) * evB b₀ - evB a₀ * evB (pderiv i₀ b₀)) / (evB b₀) ^ 2 =
      (evB (pderiv i₀ a) * evB b - evB a * evB (pderiv i₀ b)) / (evB b) ^ 2
    rw [div_eq_div_iff (pow_ne_zero 2 (hbnz hb₀)) (pow_ne_zero 2 (hbnz hb))]
    have hab : evB a₀ * evB b = evB a * evB b₀ := by simpa [map_mul] using hcrL
    linear_combination
      (evB b₀ * evB b) * hdcr -
      (evB (pderiv i₀ b₀) * evB b + evB (pderiv i₀ b) * evB b₀) * hab
  have hd₀_add : ∀ x y : F₀, d₀ (x + y) = d₀ x + d₀ y := by
    intro x y
    rcases hrep0 x with ⟨a₁, b₁, hb₁, h₁⟩; rcases hrep0 y with ⟨a₂, b₂, hb₂, h₂⟩
    rw [hd₀_eq x a₁ b₁ hb₁ h₁, hd₀_eq y a₂ b₂ hb₂ h₂,
      hd₀_eq (x + y) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) (by
        change (x.1 + y.1) * evB (b₁ * b₂) = _
        rw [map_mul, map_add, map_mul, map_mul]; linear_combination evB b₂ * h₁ + evB b₁ * h₂)]
    have hl : ∀ u w, dpB (u * w) = evB u * dpB w + evB w * dpB u := fun u w => by
      simp only [dpB]; rw [show pderiv i₀ (u * w) = u * pderiv i₀ w + w * pderiv i₀ u from
        by simp [smul_eq_mul], map_add, map_mul, map_mul]
    have hda : dpB (a₁ * b₂ + a₂ * b₁) = dpB (a₁ * b₂) + dpB (a₂ * b₁) := by
      simp only [dpB, map_add]
    rw [hda, hl, hl, hl, map_add, map_mul, map_mul, map_mul]
    have e1 := hbnz hb₁; have e2 := hbnz hb₂
    rw [div_add_div _ _ (pow_ne_zero 2 e1) (pow_ne_zero 2 e2),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero e1 e2))
        (mul_ne_zero (pow_ne_zero 2 e1) (pow_ne_zero 2 e2))]
    ring
  have hd₀_mul : ∀ x y : F₀, d₀ (x * y) = (x : L) * d₀ y + (y : L) * d₀ x := by
    intro x y
    rcases hrep0 x with ⟨a₁, b₁, hb₁, h₁⟩; rcases hrep0 y with ⟨a₂, b₂, hb₂, h₂⟩
    have hx : (x : L) = evB a₁ / evB b₁ := (eq_div_iff (hbnz hb₁)).mpr h₁
    have hy : (y : L) = evB a₂ / evB b₂ := (eq_div_iff (hbnz hb₂)).mpr h₂
    rw [hd₀_eq x a₁ b₁ hb₁ h₁, hd₀_eq y a₂ b₂ hb₂ h₂,
      hd₀_eq (x * y) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) (by
        change x.1 * y.1 * evB (b₁ * b₂) = _
        rw [map_mul, map_mul]
        calc x.1 * y.1 * (evB b₁ * evB b₂) = (x.1 * evB b₁) * (y.1 * evB b₂) := by ring
          _ = _ := by rw [h₁, h₂]), hx, hy]
    have hl : ∀ u w, dpB (u * w) = evB u * dpB w + evB w * dpB u := fun u w => by
      simp only [dpB]; rw [show pderiv i₀ (u * w) = u * pderiv i₀ w + w * pderiv i₀ u from
        by simp [smul_eq_mul], map_add, map_mul, map_mul]
    rw [hl, hl, map_mul, map_mul]
    have e1 := hbnz hb₁; have e2 := hbnz hb₂
    rw [div_mul_div_comm, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero e1 (pow_ne_zero 2 e2))
        (mul_ne_zero e2 (pow_ne_zero 2 e1)),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero e1 e2))
        (mul_ne_zero (mul_ne_zero e1 (pow_ne_zero 2 e2))
          (mul_ne_zero e2 (pow_ne_zero 2 e1)))]
    ring
  have hd₀_q : ∀ c : Qbar, d₀ ⟨algebraMap Qbar L c, hQ c⟩ = 0 := by
    intro c
    rw [hd₀_eq _ (C c) 1 one_ne_zero (by simp [evB])]
    simp [dpB]
  classical
  let allX : Finset L := Finset.univ.image fun j : σ => toFrac P (X j)
  rcases extend_derivation_finset hQ d₀ hd₀_add hd₀_mul hd₀_q allX
    (by intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact halg_all j)
    with ⟨F', hFF', d', hallX, hadd', hmul', hext'⟩
  have hXmem : ∀ j : σ, toFrac P (X j) ∈ F' :=
    fun j => hallX (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpmem : ∀ p : MvPolynomial σ Qbar, toFrac P p ∈ F' := by
    intro p; induction p using MvPolynomial.induction_on with
    | C c =>
      have : toFrac P (C c) = algebraMap Qbar L c := rfl
      rw [this]; exact hFF' (hQ c)
    | add a b ha hb => rw [map_add]; exact F'.add_mem ha hb
    | mul_X a j ha => rw [map_mul]; exact F'.mul_mem ha (hXmem j)
  let v : σ → L := fun j => d' ⟨toFrac P (X j), hXmem j⟩
  have hchain : ∀ p : MvPolynomial σ Qbar,
      d' ⟨toFrac P p, hpmem p⟩ = ∑ j : σ, toFrac P (pderiv j p) * v j := by
    intro p; induction p using MvPolynomial.induction_on with
    | C c =>
      have hp0 : ∀ j : σ, pderiv j (C c : MvPolynomial σ Qbar) = 0 :=
        fun j => Derivation.map_algebraMap _ c
      simp only [hp0, map_zero, zero_mul, Finset.sum_const_zero]
      exact (hext' ⟨algebraMap Qbar L c, hQ c⟩).trans (hd₀_q c)
    | add a b ha hb =>
      have : (⟨toFrac P (a + b), hpmem (a + b)⟩ : F') =
          ⟨toFrac P a, hpmem a⟩ + ⟨toFrac P b, hpmem b⟩ := Subtype.ext (map_add _ a b)
      rw [this, hadd', ha, hb]; simp [add_mul, Finset.sum_add_distrib]
    | mul_X a i ha =>
      have : (⟨toFrac P (a * X i), hpmem (a * X i)⟩ : F') =
          ⟨toFrac P a, hpmem a⟩ * ⟨toFrac P (X i), hXmem i⟩ := Subtype.ext (map_mul _ a _)
      rw [this, hmul', ha]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, pderiv_X, Pi.single_apply, apply_ite (toFrac P),
        map_one, map_zero, Finset.mul_sum]
      have hsum_i : (∑ j : σ, toFrac P a * (if i = j then (1 : L) else 0) * v j) =
          toFrac P a * v i := by simp
      rw [hsum_i]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨v, fun f hf => ?_, fun i => ?_⟩
  · rw [← hchain f]
    have hf0 : (⟨toFrac P f, hpmem f⟩ : F') = 0 := Subtype.ext ((toFrac_eq_zero_iff P f).mpr hf)
    rw [hf0]; exact (hext' 0).trans (by simpa using hd₀_q 0)
  · dsimp only [v]
    rw [hext' ⟨toFrac P (X i.1), hXB i⟩,
      hd₀_eq _ (X i) 1 one_ne_zero (by simp [evB])]
    simp [dpB, pderiv_X, Pi.single_apply, eq_comm]

omit [Fintype σ] [DecidableEq σ] in
lemma derivation_eq_zero_of_isAlgebraic {E : Type} [Field E] [CharZero E]
    (dL : E → E) (hdL_add : ∀ x y, dL (x + y) = dL x + dL y)
    (hdL_mul : ∀ x y, dL (x * y) = x * dL y + y * dL x)
    (F₀ : Subfield E) (hF₀ : ∀ a : F₀, dL a.1 = 0)
    (y : E) (hy : IsAlgebraic F₀ y) : dL y = 0 := by
  have hdL_zero : dL 0 = 0 := by simpa using hdL_add 0 0
  have hdL_one : dL 1 = 0 := hF₀ 1
  have hdL_pow : ∀ k : ℕ, dL (y ^ k) = (k : E) * y ^ (k - 1) * dL y := by
    intro k; induction k with
    | zero => rw [pow_zero, hdL_one, Nat.cast_zero, zero_mul, zero_mul]
    | succ k ih =>
      cases k with
      | zero => rw [pow_one, Nat.cast_one, one_mul, pow_zero, one_mul]
      | succ k =>
        rw [pow_succ, hdL_mul, ih, Nat.add_sub_cancel, Nat.add_sub_cancel,
          show y ^ (k + 1) = y ^ k * y from pow_succ y k]
        push_cast; ring
  have hdpoly : ∀ q : Polynomial F₀,
      dL (Polynomial.aeval y q) = Polynomial.aeval y (Polynomial.derivative q) * dL y := by
    intro q
    refine Polynomial.induction_on' q (fun a b ha hb => ?_) (fun k a => ?_)
    · rw [map_add, hdL_add, ha, hb, map_add, map_add, add_mul]
    · rw [Polynomial.aeval_monomial, hdL_mul,
        show dL (algebraMap (↥F₀) E a) = 0 from hF₀ a, mul_zero, add_zero, hdL_pow,
        Polynomial.derivative_monomial]
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, Polynomial.aeval_monomial, map_mul, map_natCast]
        ring
  have hint : IsIntegral F₀ y := hy.isIntegral
  let μ := minpoly F₀ y
  have hdμ := hdpoly μ
  rw [minpoly.aeval F₀ y, hdL_zero] at hdμ
  have hμ'_ne : Polynomial.aeval y (Polynomial.derivative μ) ≠ 0 := by
    intro h0
    have hdvd := minpoly.dvd F₀ y h0
    have hpos := minpoly.natDegree_pos hint
    have hne : Polynomial.derivative μ ≠ 0 := by
      intro hdz
      have hc := congr_arg (fun q : Polynomial F₀ => q.coeff (μ.natDegree - 1)) hdz
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel hpos, Polynomial.coeff_natDegree] at hc
      have hkne : ((μ.natDegree - 1 : ℕ) : E) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (μ.natDegree - 1)
      refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero hint))
        (fun hk => hkne ?_) hc
      have hkE : (((((μ.natDegree - 1 : ℕ) : F₀) + 1 : F₀) : E)) = 0 := by rw [hk]; rfl
      simpa using hkE
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hne)
      (Polynomial.natDegree_derivative_lt hpos.ne')
  exact (mul_eq_zero.mp hdμ.symm).resolve_left hμ'_ne

lemma genTangent_eq_zero_of_eq_zero_on (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime]
    (B : Finset σ) (F₀ : Subfield (FracDom P))
    (hF₀ : F₀ = Subfield.closure (Set.range (algebraMap Qbar (FracDom P)) ∪
      Set.range (fun i : B => toFrac P (X i.1))))
    (halg_all : ∀ j : σ, IsAlgebraic F₀ (toFrac P (X j)))
    (v : σ → FracDom P) (hv : v ∈ genTangent P) (hvB : ∀ i : B, v i.1 = 0) :
    v = 0 := by
  let L := FracDom P
  let dp : MvPolynomial σ Qbar → L := fun p => ∑ i : σ, toFrac P (pderiv i p) * v i
  have hdp_add : ∀ a b, dp (a + b) = dp a + dp b := by
    intro a b; simp [dp, add_mul, Finset.sum_add_distrib]
  have hdp_mul : ∀ a b, dp (a * b) = toFrac P a * dp b + toFrac P b * dp a := by
    intro a b
    have hl : ∀ i : σ, pderiv i (a * b) = a * pderiv i b + b * pderiv i a := fun i => by
      simp [smul_eq_mul]
    simp only [dp, hl, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  have hdp_C : ∀ c : Qbar, dp (C c) = 0 := fun c => by simp [dp]
  have hdp_X : ∀ i : σ, dp (X i) = v i := fun i => by simp [dp, Pi.single_apply]
  let dq : QuotDom P → L := fun q =>
    Quotient.liftOn' q dp fun a b hab => by
      have hmem : a - b ∈ P := by
        have hsub : -a + b ∈ P := QuotientAddGroup.leftRel_apply.mp hab
        simpa [sub_eq_add_neg, add_comm] using P.neg_mem hsub
      have ha := hdp_add (a - b) b
      have h0 : dp (a - b) = 0 := hv (a - b) hmem
      rw [sub_add_cancel, h0, zero_add] at ha
      exact ha
  have hdq_mk : ∀ p, dq (Ideal.Quotient.mk P p) = dp p := fun _ => rfl
  have hdq_add : ∀ a b, dq (a + b) = dq a + dq b := fun a b => by
    rcases Ideal.Quotient.mk_surjective a with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨b, rfl⟩
    exact hdp_add a b
  have hdq_mul : ∀ a b, dq (a * b) =
      algebraMap (QuotDom P) L a * dq b + algebraMap (QuotDom P) L b * dq a := fun a b => by
    rcases Ideal.Quotient.mk_surjective a with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨b, rfl⟩
    exact hdp_mul a b
  have hrep : ∀ z : L, ∃ (a : QuotDom P) (b : nonZeroDivisors (QuotDom P)),
      z * algebraMap (QuotDom P) L b.1 = algebraMap (QuotDom P) L a := by
    intro z
    rcases IsFractionRing.div_surjective (A := QuotDom P) z with ⟨a, b, hb, rfl⟩
    have hbnz0 : algebraMap (QuotDom P) L b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨a, ⟨b, hb⟩, div_mul_cancel₀ _ hbnz0⟩
  let dL : L → L := fun z =>
    let a := (hrep z).choose
    let b := (hrep z).choose_spec.choose
    (dq a * algebraMap (QuotDom P) L b.1 - algebraMap (QuotDom P) L a * dq b.1) /
      (algebraMap (QuotDom P) L b.1) ^ 2
  have hbnz : ∀ b : nonZeroDivisors (QuotDom P), algebraMap (QuotDom P) L b.1 ≠ 0 :=
    fun b => IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hdL_eq : ∀ (z : L) (a : QuotDom P) (b : nonZeroDivisors (QuotDom P)),
      z * algebraMap (QuotDom P) L b.1 = algebraMap (QuotDom P) L a →
      dL z = (dq a * algebraMap (QuotDom P) L b.1 - algebraMap (QuotDom P) L a * dq b.1) /
        (algebraMap (QuotDom P) L b.1) ^ 2 := by
    intro z a b hzb
    let a₀ := (hrep z).choose
    let b₀ := (hrep z).choose_spec.choose
    have hzb₀ : z * algebraMap (QuotDom P) L b₀.1 = algebraMap (QuotDom P) L a₀ :=
      (hrep z).choose_spec.choose_spec
    have hcrossL : algebraMap (QuotDom P) L (a₀ * b.1) =
        algebraMap (QuotDom P) L (a * b₀.1) := by
      rw [map_mul, map_mul, ← hzb₀, ← hzb]; ring
    have hcross : a₀ * b.1 = a * b₀.1 := IsFractionRing.injective _ _ hcrossL
    have hdcr := congr_arg dq hcross
    rw [hdq_mul, hdq_mul] at hdcr
    have hb0 := hbnz b₀; have hb1 := hbnz b
    change (dq a₀ * algebraMap (QuotDom P) L b₀.1 -
        algebraMap (QuotDom P) L a₀ * dq b₀.1) / (algebraMap (QuotDom P) L b₀.1) ^ 2 = _
    rw [div_eq_div_iff (pow_ne_zero 2 hb0) (pow_ne_zero 2 hb1)]
    have hmul_ab : algebraMap (QuotDom P) L a₀ * algebraMap (QuotDom P) L b.1 =
        algebraMap (QuotDom P) L a * algebraMap (QuotDom P) L b₀.1 := by
      simpa [map_mul] using hcrossL
    linear_combination
      (algebraMap (QuotDom P) L b₀.1 * algebraMap (QuotDom P) L b.1) * hdcr -
      (dq b₀.1 * algebraMap (QuotDom P) L b.1 + dq b.1 * algebraMap (QuotDom P) L b₀.1) * hmul_ab
  have hdL_q : ∀ a : QuotDom P, dL (algebraMap (QuotDom P) L a) = dq a := by
    intro a
    rw [hdL_eq _ a 1 (by simp)]
    have hd1 : dq 1 = 0 := hdq_mk 1 ▸ hdp_C 1
    simp [hd1]
  have hdL_add : ∀ x y : L, dL (x + y) = dL x + dL y := by
    intro x y
    rcases hrep x with ⟨a₁, b₁, h₁⟩; rcases hrep y with ⟨a₂, b₂, h₂⟩
    rw [hdL_eq x a₁ b₁ h₁, hdL_eq y a₂ b₂ h₂,
      hdL_eq (x + y) (a₁ * b₂.1 + a₂ * b₁.1) (b₁ * b₂) (by
        simp only [Submonoid.coe_mul, map_mul, map_add]
        calc (x + y) * (algebraMap (QuotDom P) L b₁.1 * algebraMap (QuotDom P) L b₂.1)
            = x * algebraMap (QuotDom P) L b₁.1 * algebraMap (QuotDom P) L b₂.1 +
              y * algebraMap (QuotDom P) L b₂.1 * algebraMap (QuotDom P) L b₁.1 := by ring
          _ = _ := by rw [h₁, h₂])]
    simp only [Submonoid.coe_mul, hdq_add, hdq_mul, map_add, map_mul]
    have h1 := hbnz b₁; have h2 := hbnz b₂
    rw [div_add_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h1 h2))
        (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))]
    ring
  have hdL_mul : ∀ x y : L, dL (x * y) = x * dL y + y * dL x := by
    intro x y
    rcases hrep x with ⟨a₁, b₁, h₁⟩; rcases hrep y with ⟨a₂, b₂, h₂⟩
    have hx : x = algebraMap (QuotDom P) L a₁ / algebraMap (QuotDom P) L b₁.1 :=
      (eq_div_iff (hbnz b₁)).mpr h₁
    have hy : y = algebraMap (QuotDom P) L a₂ / algebraMap (QuotDom P) L b₂.1 :=
      (eq_div_iff (hbnz b₂)).mpr h₂
    rw [hdL_eq x a₁ b₁ h₁, hdL_eq y a₂ b₂ h₂,
      hdL_eq (x * y) (a₁ * a₂) (b₁ * b₂) (by
        simp only [Submonoid.coe_mul, map_mul]
        calc x * y * (algebraMap (QuotDom P) L b₁.1 * algebraMap (QuotDom P) L b₂.1)
            = (x * algebraMap (QuotDom P) L b₁.1) * (y * algebraMap (QuotDom P) L b₂.1) := by ring
          _ = _ := by rw [h₁, h₂]), hx, hy]
    simp only [Submonoid.coe_mul, hdq_mul, map_mul]
    have h1 := hbnz b₁; have h2 := hbnz b₂
    rw [div_mul_div_comm, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero h1 (pow_ne_zero 2 h2))
        (mul_ne_zero h2 (pow_ne_zero 2 h1)),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h1 h2))
        (mul_ne_zero (mul_ne_zero h1 (pow_ne_zero 2 h2))
          (mul_ne_zero h2 (pow_ne_zero 2 h1)))]
    ring
  have hdL_zero : dL 0 = 0 := by simpa using hdL_add 0 0
  have hdL_one : dL 1 = 0 := by
    rw [← map_one (algebraMap (QuotDom P) L), hdL_q]; exact hdq_mk 1 ▸ hdp_C 1
  have hdL_neg : ∀ x, dL (-x) = -dL x := fun x =>
    eq_neg_of_add_eq_zero_left (by rw [← hdL_add, neg_add_cancel, hdL_zero])
  have hdL_inv : ∀ x : L, dL x = 0 → dL x⁻¹ = 0 := fun x hx => by
    by_cases hx0 : x = 0
    · simp [hx0, hdL_zero]
    · have h1 := hdL_mul x x⁻¹
      rw [mul_inv_cancel₀ hx0, hdL_one, hx, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hx0
  let Kker : Subfield L :=
    { carrier := {z | dL z = 0}
      mul_mem' := fun {a b} (ha : dL a = 0) (hb : dL b = 0) => by
        show dL (a * b) = 0; rw [hdL_mul, ha, hb, mul_zero, mul_zero, add_zero]
      one_mem' := hdL_one
      add_mem' := fun {a b} (ha : dL a = 0) (hb : dL b = 0) => by
        show dL (a + b) = 0; rw [hdL_add, ha, hb, add_zero]
      zero_mem' := hdL_zero
      neg_mem' := fun {a} (ha : dL a = 0) => by
        show dL (-a) = 0; rw [hdL_neg, ha, neg_zero]
      inv_mem' := fun {a} ha => hdL_inv a ha }
  have hF₀_ker : ∀ a : F₀, dL a.1 = 0 := by
    have hle : F₀ ≤ Kker := hF₀ ▸ Subfield.closure_le.mpr (by
      rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · change dL (toFrac P (C c)) = 0
        rw [toFrac, RingHom.comp_apply, hdL_q, hdq_mk, hdp_C]
      · change dL (toFrac P (X i.1)) = 0
        rw [toFrac, RingHom.comp_apply, hdL_q, hdq_mk, hdp_X, hvB i])
    exact fun a => hle a.2
  have hczL : CharZero L := charZero_of_injective_algebraMap (algebraMap Qbar L).injective
  ext j
  change v j = 0
  rw [← hdp_X j, ← hdq_mk, ← hdL_q]
  exact @derivation_eq_zero_of_isAlgebraic L _ hczL dL hdL_add hdL_mul F₀ hF₀_ker
    (toFrac P (X j)) (halg_all j)

lemma finrank_genTangent_eq_card (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime]
    (B : Finset σ)
    (hB : AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)))
    (hmax : ∀ j : σ, j ∉ B → ¬ AlgebraicIndependent Qbar
      (fun i : (insert j B : Finset σ) => toFrac P (X i.1))) :
    Module.finrank (FracDom P) (genTangent P) = B.card := by
  let L := FracDom P
  let F₀ : Subfield L := Subfield.closure
    (Set.range (algebraMap Qbar L) ∪ Set.range (fun i : B => toFrac P (X i.1)))
  have hQ : ∀ c : Qbar, algebraMap Qbar L c ∈ F₀ :=
    fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hXB : ∀ i : B, toFrac P (X i.1) ∈ F₀ :=
    fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have halg_all : ∀ j : σ, IsAlgebraic F₀ (toFrac P (X j)) := by
    intro j
    by_cases hj : j ∈ B
    · refine ⟨Polynomial.X - Polynomial.C ⟨toFrac P (X j), hXB ⟨j, hj⟩⟩,
        Polynomial.X_sub_C_ne_zero _, by
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _⟩
    · exact isAlgebraic_of_insert_dep P hB F₀ hQ hXB (hmax j hj)
  have hinj : ∀ v ∈ genTangent P, (∀ i : B, v i.1 = 0) → v = 0 :=
    genTangent_eq_zero_of_eq_zero_on P B F₀ rfl halg_all
  have hsurj : ∀ i₀ : B, ∃ v ∈ genTangent P, ∀ i : B, v i.1 = if i = i₀ then 1 else 0 :=
    genTangent_exists_dual P B hB F₀ rfl hQ hXB halg_all
  -- Assemble the `L`-linear equivalence `genTangent P ≃ₗ[L] (B → L)`.
  let res : genTangent P →ₗ[L] (B → L) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective res := by
    refine ⟨fun u w h => Subtype.ext ?_, fun g => ?_⟩
    · have h0 := hinj (u.1 - w.1) ((genTangent P).sub_mem u.2 w.2)
        (fun i => sub_eq_zero.mpr (congr_fun h i))
      exact sub_eq_zero.mp h0
    · choose vec hvec_mem hvec_val using hsurj
      refine ⟨⟨∑ i : B, g i • vec i,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvec_mem i)⟩, ?_⟩
      ext j
      simp [res, Finset.sum_apply, hvec_val]
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective res hbij), Module.finrank_pi,
    Fintype.card_coe]

noncomputable def primeTrdeg (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] : ℕ :=
  Module.finrank (FracDom P) (genTangent P)

lemma primeTrdeg_eq_max_card (P : Ideal (MvPolynomial σ Qbar)) [P.IsPrime]
    {B : Finset σ}
    (hB : AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)))
    (hmax : ∀ B' : Finset σ, AlgebraicIndependent Qbar (fun i : B' => toFrac P (X i.1)) →
      B'.card ≤ B.card) :
    primeTrdeg P = B.card :=
  finrank_genTangent_eq_card P B hB fun j hj hI =>
    absurd (hmax _ hI) (by simp [Finset.card_insert_of_notMem hj])

/-- Strict monotonicity of `primeTrdeg`: if `P ≤ Q` are prime ideals with equal `primeTrdeg`,
then `P = Q`. -/
lemma eq_of_le_of_primeTrdeg_eq (P Q : Ideal (MvPolynomial σ Qbar)) [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) (hdeg : primeTrdeg Q = primeTrdeg P) : P = Q := by
  rcases exists_max_algIndep Q with ⟨B, hBQ, hmaxQ⟩
  rcases exists_max_algIndep P with ⟨BP, hBP, hmaxP⟩
  have hBP_on_B : AlgebraicIndependent Qbar (fun i : B => toFrac P (X i.1)) :=
    (algIndep_iff_zero P).mpr fun q hq => (algIndep_iff_zero Q).mp hBQ q (hPQ hq)
  have hcard : B.card = BP.card := by
    rw [← primeTrdeg_eq_max_card Q hBQ hmaxQ, ← primeTrdeg_eq_max_card P hBP hmaxP, hdeg]
  have hmaxB_P : ∀ j : σ, j ∉ B → ¬ AlgebraicIndependent Qbar
      (fun i : (insert j B : Finset σ) => toFrac P (X i.1)) := fun j hj hI =>
    absurd (hmaxP _ hI) (by rw [← hcard, Finset.card_insert_of_notMem hj]; omega)
  -- Build the subfield `F₀ = Qbar(X_B) ≤ FracDom P`; every `toFrac P f` is algebraic over `F₀`.
  let L := FracDom P
  let F₀ : Subfield L := Subfield.closure
    (Set.range (algebraMap Qbar L) ∪ Set.range (fun i : B => toFrac P (X i.1)))
  have hQ0 : ∀ c : Qbar, algebraMap Qbar L c ∈ F₀ :=
    fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hXB : ∀ i : B, toFrac P (X i.1) ∈ F₀ :=
    fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have halgX : ∀ j : σ, IsAlgebraic F₀ (toFrac P (X j)) := fun j =>
    if hj : j ∈ B then
      ⟨Polynomial.X - Polynomial.C ⟨toFrac P (X j), hXB ⟨j, hj⟩⟩,
        Polynomial.X_sub_C_ne_zero _, by
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _⟩
    else isAlgebraic_of_insert_dep P hBP_on_B F₀ hQ0 hXB (hmaxB_P j hj)
  have halg_all : ∀ f : MvPolynomial σ Qbar, IsAlgebraic F₀ (toFrac P f) := by
    intro f; induction f using MvPolynomial.induction_on with
    | C c =>
      change IsAlgebraic F₀ (algebraMap F₀ L ⟨algebraMap Qbar L c, hQ0 c⟩)
      exact isAlgebraic_algebraMap _
    | add a b ha hb => rw [map_add]; exact (ha.isIntegral.add hb.isIntegral).isAlgebraic
    | mul_X a j ha => rw [map_mul]; exact (ha.isIntegral.mul (halgX j).isIntegral).isAlgebraic
  refine le_antisymm hPQ fun f hfQ => ?_
  by_contra hfP
  have hfne : toFrac P f ≠ 0 := fun h => hfP ((toFrac_eq_zero_iff P f).mp h)
  -- Clear denominators in `F₀`: every element of `F₀` is `toFrac P (emb a) / toFrac P (emb b)`.
  let emb : MvPolynomial B Qbar →+* MvPolynomial σ Qbar := eval₂Hom C (fun i : B => X i.1)
  have hbnz : ∀ {b : MvPolynomial B Qbar}, b ≠ 0 → toFrac P (emb b) ≠ 0 := fun {b} hb h0 =>
    hb ((algIndep_iff_zero P).mp hBP_on_B b ((toFrac_eq_zero_iff P _).mp h0))
  let FracB : Subfield L :=
    { carrier := {z | ∃ a b : MvPolynomial B Qbar, b ≠ 0 ∧
        z * toFrac P (emb b) = toFrac P (emb a)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨a, b, hb, h⟩ => ⟨-a, b, hb, by rw [map_neg, map_neg, neg_mul, h]⟩
      add_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ =>
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          simp only [map_mul, map_add]; linear_combination toFrac P (emb b₂) * h₁ +
            toFrac P (emb b₁) * h₂⟩
      mul_mem' := fun {z₁ z₂} ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ =>
        ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          simp only [map_mul]
          calc z₁ * z₂ * (toFrac P (emb b₁) * toFrac P (emb b₂))
              = (z₁ * toFrac P (emb b₁)) * (z₂ * toFrac P (emb b₂)) := by ring
            _ = _ := by rw [h₁, h₂]⟩
      inv_mem' := fun {z} ⟨a, b, hb, h⟩ => by
        by_cases hz : z = 0
        · subst hz; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : a ≠ 0 := by
            rintro rfl; simp only [map_zero] at h; exact mul_ne_zero hz (hbnz hb) h
          exact ⟨b, a, ha, by rw [← h, inv_mul_cancel_left₀ hz]⟩ }
  have hF₀_sub : F₀ ≤ FracB := Subfield.closure_le.mpr (Set.union_subset
    (by rintro _ ⟨c, rfl⟩; exact ⟨C c, 1, one_ne_zero, by
          rw [map_one, map_one, mul_one, eval₂Hom_C]; rfl⟩)
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, 1, one_ne_zero, by simp [emb]⟩))
  let μ := minpoly F₀ (toFrac P f)
  have hμ0 : μ.coeff 0 ≠ 0 := by
    intro hc0
    have hdvd : Polynomial.X ∣ μ := Polynomial.X_dvd_iff.mpr hc0
    have hX : μ ∣ Polynomial.X := Polynomial.irreducible_X.dvd_symm
      (minpoly.irreducible (halg_all f).isIntegral) hdvd
    have hev : Polynomial.aeval (toFrac P f) μ = 0 := minpoly.aeval F₀ (toFrac P f)
    rcases hdvd with ⟨q, hq⟩
    rcases hX with ⟨r, hr⟩
    have hqr : q * r = 1 := mul_left_cancel₀ Polynomial.X_ne_zero
      (by rw [← mul_assoc, ← hq, ← hr, mul_one])
    have hq_unit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨r, hqr⟩
    rcases Polynomial.isUnit_iff.mp hq_unit with ⟨c, hcu, hcq⟩
    rw [hq, ← hcq, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    have hc_ne : (algebraMap F₀ L c) ≠ 0 := fun h0 =>
      hcu.ne_zero (Subtype.ext h0)
    exact mul_ne_zero hfne hc_ne hev
  -- Multiply `∑_{k ≤ d} (a_k / b_k) f^k = 0` by `∏_{k ≤ d} b_k`.
  let rng := Finset.range (μ.natDegree + 1)
  have hrep : ∀ k : ℕ, ∃ a b : MvPolynomial B Qbar, b ≠ 0 ∧
      (μ.coeff k : L) * toFrac P (emb b) = toFrac P (emb a) :=
    fun k => hF₀_sub (μ.coeff k).2
  choose a b hb hab using hrep
  let D : MvPolynomial B Qbar := ∏ k ∈ rng, b k
  let c : ℕ → MvPolynomial B Qbar := fun k => a k * ∏ m ∈ rng.erase k, b m
  have hc_rel : ∀ k ∈ rng, toFrac P (emb (c k)) = (μ.coeff k : L) * toFrac P (emb D) := by
    intro k hk
    have hD : D = b k * ∏ m ∈ rng.erase k, b m := (Finset.mul_prod_erase rng b hk).symm
    simp only [c, hD, map_mul, ← hab k]; ring
  have hsum0 : toFrac P (∑ k ∈ rng, emb (c k) * f ^ k) = 0 := by
    rw [map_sum]
    have : ∑ k ∈ rng, toFrac P (emb (c k) * f ^ k) =
        Polynomial.aeval (toFrac P f) μ * toFrac P (emb D) := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_mul, map_pow, hc_rel k hk, Algebra.smul_def]
      change (μ.coeff k : L) * toFrac P (emb D) * toFrac P f ^ k =
        (μ.coeff k : L) * toFrac P f ^ k * toFrac P (emb D)
      ring
    rw [this, minpoly.aeval F₀ (toFrac P f), zero_mul]
  have hmemQ : ∑ k ∈ rng, emb (c k) * f ^ k ∈ Q := hPQ ((toFrac_eq_zero_iff P _).mp hsum0)
  rw [Finset.sum_range_succ'] at hmemQ
  have htailQ : ∑ k ∈ Finset.range μ.natDegree, emb (c (k + 1)) * f ^ (k + 1) ∈ Q :=
    Ideal.sum_mem Q fun k _ => Q.mul_mem_left _ (Q.pow_mem_of_mem hfQ (k + 1) (Nat.succ_pos k))
  have hc0Q : emb (c 0) ∈ Q := by
    simpa [pow_zero, mul_one] using Q.sub_mem hmemQ htailQ
  have hc0_zero : c 0 = 0 := (algIndep_iff_zero Q).mp hBQ (c 0) hc0Q
  have hc0_ne : c 0 ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m _ => hb m)
    intro ha0
    have := hab 0; rw [ha0, map_zero, map_zero] at this
    exact mul_ne_zero (show (μ.coeff 0 : L) ≠ 0 from fun h => hμ0 (Subtype.ext h))
      (hbnz (hb 0)) this
  exact hc0_ne hc0_zero

/-- Orthogonal-complement dimension formula in `F^σ` (`[Field F]`, `[Fintype σ]`). -/
lemma finrank_orth_add {F : Type*} [Field F] (S : Set (σ → F)) :
    Module.finrank F
      ({ carrier := {v : σ → F | ∀ w ∈ S, ∑ i : σ, w i * v i = 0}
         add_mem' := fun ha hb w hw => by simp [mul_add, Finset.sum_add_distrib, ha w hw, hb w hw]
         zero_mem' := fun _ _ => by simp
         smul_mem' := fun c v hv w hw => by
           simp only [Pi.smul_apply, smul_eq_mul]
           have : ∑ i, w i * (c * v i) = c * ∑ i, w i * v i := by
             rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
           rw [this, hv w hw, mul_zero] } : Submodule F (σ → F)) +
      Module.finrank F (Submodule.span F S) = Fintype.card σ := by
  let W := Submodule.span F S
  let U : Submodule F (σ → F) :=
    { carrier := {v : σ → F | ∀ w ∈ S, ∑ i : σ, w i * v i = 0}
      add_mem' := fun ha hb w hw => by simp [mul_add, Finset.sum_add_distrib, ha w hw, hb w hw]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c v hv w hw => by
        simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ i, w i * (c * v i) = c * ∑ i, w i * v i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hv w hw, mul_zero] }
  -- Map `v : σ → F` to the linear functional `w ↦ ∑ i, w.1 i * v i` on `W`.
  let φ : (σ → F) →ₗ[F] Module.Dual F W :=
    { toFun := fun v =>
        { toFun := fun w => ∑ i : σ, w.1 i * v i
          map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => by simp [mul_assoc, Finset.mul_sum] }
      map_add' := fun u v => LinearMap.ext fun w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => LinearMap.ext fun w => by
        simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hker : LinearMap.ker φ = U := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, φ,
      LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall]
    refine ⟨fun h w hw => h w (Submodule.subset_span hw), fun h w hw => ?_⟩
    refine Submodule.span_induction (p := fun w _ => ∑ i, w i * v i = 0)
      (fun x hx => h x hx) (by simp)
      (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
      (fun c a _ ha => by simp [mul_assoc, ← Finset.mul_sum, ha]) hw
  have hsurj : Function.Surjective φ := by
    intro α
    rcases W.subtype.exists_leftInverse_of_injective (by simp [W.ker_subtype]) with ⟨ret, hret⟩
    let β : (σ → F) →ₗ[F] F := α.comp ret
    refine ⟨fun i => β (Pi.single i 1), LinearMap.ext fun w => ?_⟩
    have hw : w.1 = ∑ i : σ, w.1 i • Pi.single i (1 : F) := by
      ext j; simp [Pi.single_apply]
    have hβw : β w.1 = α w := by
      simp only [β, LinearMap.comp_apply]
      exact congrArg α (LinearMap.congr_fun hret w)
    rw [← hβw]
    conv_rhs => rw [hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Subspace.dual_finrank_eq, Module.finrank_pi, add_comm] at hrn
  exact hrn

omit [Fintype σ] [DecidableEq σ] in
/-- If `r` vectors in `F^σ` are linearly independent, some `r × r` minor is nonzero. -/
lemma exists_nonzero_minor {F : Type*} [Field F] {r : ℕ} (v : Fin r → σ → F)
    (hli : LinearIndependent F v) :
    ∃ cols : Fin r → σ, (Matrix.of fun a b : Fin r => v a (cols b)).det ≠ 0 := by
  -- The columns span `Fin r → F` because the rows are linearly independent.
  let colVec : σ → (Fin r → F) := fun j a => v a j
  have hspan : Submodule.span F (Set.range colVec) = ⊤ := by
    by_contra hne
    -- Pick a nonzero functional on `(Fin r → F) / span`, giving nonzero `c` killing all columns.
    let Q := (Fin r → F) ⧸ Submodule.span F (Set.range colVec)
    have hQne : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    rcases exists_ne (0 : Q) with ⟨q₀, hq₀⟩
    rcases Module.Basis.exists_basis F Q with ⟨ι, ⟨bQ⟩⟩
    have hne_coord : ∃ i : ι, bQ.repr q₀ i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq₀ (bQ.repr.injective (by ext i; simp [hall i]))
    rcases hne_coord with ⟨i₀, hi₀⟩
    let μ : (Fin r → F) →ₗ[F] F :=
      ((Finsupp.lapply i₀).comp bQ.repr.toLinearMap).comp (Submodule.mkQ _)
    let c : Fin r → F := fun a => μ (Pi.single a 1)
    have hc_eval : ∀ u : Fin r → F, ∑ a : Fin r, c a * u a = μ u := by
      intro u
      have hu : u = ∑ a : Fin r, u a • Pi.single a (1 : F) := by ext a; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      exact Finset.sum_congr rfl fun a _ => by simp [c, smul_eq_mul, mul_comm]
    have hcomb : ∑ a : Fin r, c a • v a = 0 := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hc_eval (colVec j)]
      have hmk : Submodule.mkQ (Submodule.span F (Set.range colVec)) (colVec j) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨j, rfl⟩)
      simp [μ, hmk]
    have hc0 : ∀ a, c a = 0 := fun a =>
      congr_fun (Fintype.linearIndependent_iff.mp hli c hcomb |> fun _ =>
        funext (Fintype.linearIndependent_iff.mp hli c hcomb)) a
    rcases Submodule.mkQ_surjective _ q₀ with ⟨u₀, rfl⟩
    have hμ0 : μ u₀ = 0 := by rw [← hc_eval]; simp [hc0]
    exact hi₀ hμ0
  -- Extract a basis of `Fin r → F` from `Set.range colVec`.
  rcases exists_linearIndependent F (Set.range colVec) with ⟨B, hBsub, hBspan, hBli⟩
  have hBtop : Submodule.span F B = ⊤ := by rw [hBspan, hspan]
  let bas : Module.Basis B F (Fin r → F) :=
    (Module.Basis.span hBli).map (LinearEquiv.ofTop _ (by rwa [Subtype.range_coe]))
  let _ : Fintype B := Set.Finite.fintype (Module.Finite.finite_basis bas)
  have hcard : r = Fintype.card B := by
    have hfr := Module.finrank_eq_card_basis bas
    rwa [Module.finrank_fin_fun] at hfr
  let e : Fin r ≃ B := (Equiv.cast (congrArg Fin hcard)).trans (Fintype.equivFin B).symm
  have hcol : ∀ k : Fin r, ∃ j : σ, colVec j = (e k).1 := fun k => hBsub (e k).2
  choose cols hcols using hcol
  refine ⟨cols, fun hdet0 => ?_⟩
  let M : Matrix (Fin r) (Fin r) F := Matrix.of fun a b => v a (cols b)
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨c, hcne, hMc⟩
  have hcomb : ∑ b : Fin r, c b • (e b).1 = 0 := by
    ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have ha := congr_fun hMc a
    simp only [Matrix.mulVec, dotProduct, of_apply, Pi.zero_apply] at ha
    rw [← ha]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← congr_fun (hcols b) a, mul_comm]
  have hli' : LinearIndependent F (fun b : Fin r => (e b).1) := hBli.comp e e.injective
  exact hcne (funext (Fintype.linearIndependent_iff.mp hli' c hcomb))

omit [Fintype σ] [DecidableEq σ] in
/-- Conversely, if an `r × r` minor of `v : Fin r → σ → F` is nonzero, `v` is independent. -/
lemma linearIndependent_of_nonzero_minor {F : Type*} [Field F] {r : ℕ} (v : Fin r → σ → F)
    (cols : Fin r → σ) (hdet : (Matrix.of fun a b : Fin r => v a (cols b)).det ≠ 0) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin r) (Fin r) F := Matrix.of fun a b => v a (cols b)
  have hvec : Mᵀ.mulVec c = 0 := by
    ext b
    have hb := congr_fun hc (cols b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hb
  have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  intro a; by_contra hca
  exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h0 => hca (congr_fun h0 a), hvec⟩)

end PrimeDim

/-- For every Zariski-closed connected subgroup `H ≤ GL_n(ℚ̄)`,
`finrank ℚ̄ (glLie H) = primeTrdeg (glIdeal H)`. -/
lemma finrank_glLie_eq_primeTrdeg {n : ℕ} (H : Subgroup (GLQ n))
    (hHc : IsGLZariskiClosed (H : Set (GLQ n))) (hHconn : IsGLConnected H) :
    Module.finrank Qbar (glLie H) =
      @primeTrdeg (Fin n × Fin n) _ (glIdeal (H : Set (GLQ n))) (glIdeal_isPrime H hHconn) := by
  let _ := hHc
  classical
  let P := glIdeal (H : Set (GLQ n))
  have hPprime : P.IsPrime := glIdeal_isPrime H hHconn
  let L := FracDom P
  let idx := Fin n × Fin n
  let gradAt : GLQ n → Poly n → (idx → Qbar) := fun g p ij => eval (glEntry g) (pderiv ij p)
  let gradGen : Poly n → (idx → L) := fun p ij => toFrac P (pderiv ij p)
  let SAt : GLQ n → Set (idx → Qbar) := fun g => gradAt g '' (P : Set (Poly n))
  let SGen : Set (idx → L) := gradGen '' (P : Set (Poly n))
  have htan_dim : ∀ g : GLQ n,
      Module.finrank Qbar (glTangent H g) +
        Module.finrank Qbar (Submodule.span Qbar (SAt g)) = n * n := by
    intro g
    have horth := finrank_orth_add (σ := idx) (SAt g)
    let U : Submodule Qbar (idx → Qbar) :=
      { carrier := {v | ∀ w ∈ SAt g, ∑ ij : idx, w ij * v ij = 0}
        add_mem' := fun ha hb w hw => by simp [mul_add, Finset.sum_add_distrib, ha w hw, hb w hw]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c v hv w hw => by
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ ij, w ij * (c * v ij) = c * ∑ ij, w ij * v ij := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this, hv w hw, mul_zero] }
    let e : glTangent H g ≃ₗ[Qbar] U :=
      { toFun := fun X => ⟨fun ij => X.1 ij.1 ij.2, by
          rintro _ ⟨p, hp, rfl⟩; exact X.2 p hp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨Matrix.of fun i j => v.1 (i, j), fun p hp => v.2 _ ⟨p, hp, rfl⟩⟩
        left_inv := fun X => Subtype.ext (Matrix.ext fun _ _ => rfl)
        right_inv := fun v => Subtype.ext (funext fun _ => rfl) }
    rw [LinearEquiv.finrank_eq e]
    have hc : Fintype.card idx = n * n := by simp [idx]
    rw [← hc]; exact horth
  have hgen_dim : primeTrdeg P + Module.finrank L (Submodule.span L SGen) = n * n := by
    have horth := finrank_orth_add (σ := idx) SGen
    let UG : Submodule L (idx → L) :=
      { carrier := {v : idx → L | ∀ w ∈ SGen, ∑ ij : idx, w ij * v ij = 0}
        add_mem' := fun ha hb w hw => by simp [mul_add, Finset.sum_add_distrib, ha w hw, hb w hw]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c v hv w hw => by
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ ij, w ij * (c * v ij) = c * ∑ ij, w ij * v ij := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this, hv w hw, mul_zero] }
    have hU : UG = genTangent P := by
      ext v; change (∀ w ∈ SGen, ∑ ij, w ij * v ij = 0) ↔
        ∀ f ∈ P, ∑ ij, toFrac P (pderiv ij f) * v ij = 0
      constructor
      · intro h f hf; exact h (gradGen f) ⟨f, hf, rfl⟩
      · rintro h _ ⟨f, hf, rfl⟩; exact h f hf
    have horth' : Module.finrank L UG + Module.finrank L (Submodule.span L SGen) =
        Fintype.card idx := horth
    rw [hU, show Fintype.card idx = n * n from by simp [idx]] at horth'
    exact horth'
  -- Helper: extract `r` linearly independent vectors from `S`.
  have hextract : ∀ {F : Type} [Field F] (S : Set (idx → F)),
      let r := Module.finrank F (Submodule.span F S)
      ∃ w : Fin r → idx → F, (∀ a, w a ∈ S) ∧ LinearIndependent F w := by
    intro F _ S
    rcases exists_linearIndependent F S with ⟨B, hBS, hBspan, hBli⟩
    let bas : Module.Basis B F (Submodule.span F S) :=
      (Module.Basis.span hBli).map (LinearEquiv.ofEq _ _ (by rwa [Subtype.range_coe]))
    let _ : Fintype B := Set.Finite.fintype (Module.Finite.finite_basis bas)
    have hcard : Module.finrank F (Submodule.span F S) = Fintype.card B :=
      Module.finrank_eq_card_basis bas
    let e : Fin (Module.finrank F (Submodule.span F S)) ≃ B :=
      (Equiv.cast (congrArg Fin hcard)).trans (Fintype.equivFin B).symm
    exact ⟨fun a => (e a).1, fun a => hBS (e a).2, hBli.comp e e.injective⟩
  -- (1) `primeTrdeg P ≤ finrank (glLie H)` via a nonzero minor at `1 ∈ H`.
  have hle₁ : Module.finrank Qbar (Submodule.span Qbar (SAt 1)) ≤
      Module.finrank L (Submodule.span L SGen) := by
    let r := Module.finrank Qbar (Submodule.span Qbar (SAt 1))
    rcases hextract (SAt 1) with ⟨w, hwS, hwli⟩
    have hp : ∀ a : Fin r, ∃ p ∈ P, gradAt 1 p = w a := fun a => hwS a
    choose f hfP hfw using hp
    rcases exists_nonzero_minor w hwli with ⟨cols, hdet⟩
    let Mpoly : Matrix (Fin r) (Fin r) (Poly n) :=
      Matrix.of fun a b => pderiv (cols b) (f a)
    have hdet1 : eval (glEntry (1 : GLQ n)) Mpoly.det ≠ 0 := by
      rw [RingHom.map_det (eval (glEntry (1 : GLQ n)))]
      have hm : (eval (glEntry (1 : GLQ n))).mapMatrix Mpoly =
          Matrix.of fun a b => w a (cols b) := by
        ext a b; simp [Mpoly, ← hfw a, gradAt]
      rwa [hm]
    have hdet_notP : Mpoly.det ∉ P := fun hmem => hdet1 (hmem 1 H.one_mem)
    have hdetL : (Matrix.of fun a b => gradGen (f a) (cols b)).det ≠ 0 := by
      have hm : (Matrix.of fun a b => gradGen (f a) (cols b)) =
          (toFrac P).mapMatrix Mpoly := by
        ext a b; simp [Mpoly, gradGen]
      rw [hm, ← RingHom.map_det]
      exact fun h0 => hdet_notP ((toFrac_eq_zero_iff P _).mp h0)
    have hliL := linearIndependent_of_nonzero_minor (fun a => gradGen (f a)) cols hdetL
    let liftW : Fin r → Submodule.span L SGen :=
      fun a => ⟨gradGen (f a), Submodule.subset_span ⟨f a, hfP a, rfl⟩⟩
    have hliW : LinearIndependent L liftW :=
      hliL.of_comp (Submodule.subtype _)
    simpa [Fintype.card_fin] using hliW.fintype_card_le_finrank
  -- (2) `finrank (glLie H) ≤ primeTrdeg P` via a nonzero minor in `L`, evaluated at some `h₀ ∈ H`.
  have hle₂' : ∃ h₀ ∈ H, Module.finrank L (Submodule.span L SGen) ≤
      Module.finrank Qbar (Submodule.span Qbar (SAt h₀)) := by
    let r := Module.finrank L (Submodule.span L SGen)
    rcases hextract SGen with ⟨w, hwS, hwli⟩
    have hp : ∀ a : Fin r, ∃ p ∈ P, gradGen p = w a := fun a => hwS a
    choose f hfP hfw using hp
    rcases exists_nonzero_minor w hwli with ⟨cols, hdet⟩
    let Mpoly : Matrix (Fin r) (Fin r) (Poly n) :=
      Matrix.of fun a b => pderiv (cols b) (f a)
    have hdet_notP : Mpoly.det ∉ P := by
      intro hmem
      apply hdet
      have hm : (Matrix.of fun a b => w a (cols b)) = (toFrac P).mapMatrix Mpoly := by
        ext a b; simp [Mpoly, ← hfw a, gradGen]
      rw [hm, ← RingHom.map_det, (toFrac_eq_zero_iff P _).mpr hmem]
    change ¬ (∀ g ∈ H, eval (glEntry g) Mpoly.det = 0) at hdet_notP
    push Not at hdet_notP
    rcases hdet_notP with ⟨h₀, hh₀, hdet0⟩
    refine ⟨h₀, hh₀, ?_⟩
    have hdet_h₀ : (Matrix.of fun a b => gradAt h₀ (f a) (cols b)).det ≠ 0 := by
      have hm : (Matrix.of fun a b => gradAt h₀ (f a) (cols b)) =
          (eval (glEntry h₀)).mapMatrix Mpoly := by ext a b; simp [Mpoly, gradAt]
      rwa [hm, ← RingHom.map_det]
    have hli0 := linearIndependent_of_nonzero_minor (fun a => gradAt h₀ (f a)) cols hdet_h₀
    let liftW : Fin r → Submodule.span Qbar (SAt h₀) :=
      fun a => ⟨gradAt h₀ (f a), Submodule.subset_span ⟨f a, hfP a, rfl⟩⟩
    have hliW : LinearIndependent Qbar liftW := hli0.of_comp (Submodule.subtype _)
    simpa [Fintype.card_fin] using hliW.fintype_card_le_finrank
  rcases hle₂' with ⟨h₀, hh₀, h2⟩
  have ht1 : Module.finrank Qbar (glLie H) +
      Module.finrank Qbar (Submodule.span Qbar (SAt 1)) = n * n := htan_dim 1
  have ht0 := htan_dim h₀
  rw [← finrank_glTangent_eq H hh₀] at ht0
  change @primeTrdeg idx _ P hPprime + Module.finrank L (Submodule.span L SGen) = n * n at hgen_dim
  linarith

/-- Fundamental inclusion theorem in characteristic `0`: if `H, B ≤ GL_n(ℚ̄)` are Zariski-closed
subgroups, `H` is connected, and `Lie(H) ≤ Lie(B)`, then `H ≤ B`. -/
lemma subgroup_le_of_glLie_le {n : ℕ} (H B : Subgroup (GLQ n))
    (hHc : IsGLZariskiClosed (H : Set (GLQ n))) (hHconn : IsGLConnected H)
    (hBc : IsGLZariskiClosed (B : Set (GLQ n)))
    (hlie : glLie H ≤ glLie B) : H ≤ B := by
  let K : Subgroup (GLQ n) := H ⊓ B
  have hKc : IsGLZariskiClosed (K : Set (GLQ n)) := isGLZariskiClosed_inter hHc hBc
  rcases exists_identity_component K hKc with ⟨K₀, hK₀K, hK₀c, hK₀conn, ⟨Z', hZ'c, h1Z', hKu⟩, _, _⟩
  have hK₀H : K₀ ≤ H := hK₀K.trans inf_le_left
  have hlie_K₀ : glLie K₀ = glLie H := by
    rw [glLie_eq_of_union hK₀K hZ'c h1Z' hKu, glLie_inf H B hHc hBc, inf_eq_left.mpr hlie]
  have hPH : (glIdeal (H : Set (GLQ n))).IsPrime := glIdeal_isPrime H hHconn
  have hPK : (glIdeal (K₀ : Set (GLQ n))).IsPrime := glIdeal_isPrime K₀ hK₀conn
  have hdeg : @primeTrdeg (Fin n × Fin n) _ (glIdeal (K₀ : Set (GLQ n))) hPK =
      @primeTrdeg (Fin n × Fin n) _ (glIdeal (H : Set (GLQ n))) hPH := by
    rw [← finrank_glLie_eq_primeTrdeg K₀ hK₀c hK₀conn,
        ← finrank_glLie_eq_primeTrdeg H hHc hHconn, hlie_K₀]
  have hIeq := @eq_of_le_of_primeTrdeg_eq (Fin n × Fin n) _ _ _ _ hPH hPK
    (glIdeal_anti hK₀H) hdeg
  have hSetEq := eq_of_glIdeal_eq hHc hK₀c hIeq
  intro h hh
  have : h ∈ (K₀ : Set (GLQ n)) := hSetEq ▸ hh
  exact (hK₀K this).2

/-! ### 5. Finite unipotent groups in char `0` and reductive subgroups of solvable groups -/

lemma unipotent_torsion_free {n : ℕ} (u : GLQ n) (hu : IsNilpotent ((u : MatQ n) - 1))
    {m : ℕ} (hm : 0 < m) (hpow : u ^ m = 1) : u = 1 := by
  by_contra hne
  let N : MatQ n := (u : MatQ n) - 1
  have hN0 : N ≠ 0 := sub_ne_zero.mpr fun h => hne (Units.ext h)
  rcases hu with ⟨k, hk⟩
  -- Pick minimal `r ≥ 1` with `N ^ (r + 1) = 0` and `N ^ r ≠ 0`.
  have hex : ∃ r : ℕ, N ^ (r + 1) = 0 := by
    cases k with
    | zero => exact ⟨0, by rw [pow_zero] at hk; rw [pow_one, ← mul_one N, hk, mul_zero]⟩
    | succ r => exact ⟨r, hk⟩
  classical
  let r := Nat.find hex
  have hr_zero : N ^ (r + 1) = 0 := Nat.find_spec hex
  have hr_pos : 0 < r := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    exact hN0 (by simpa [h0] using hr_zero)
  have hr_ne : N ^ r ≠ 0 := by
    have hlt : r - 1 < r := Nat.sub_lt hr_pos Nat.one_pos
    have hmin := Nat.find_min hex hlt
    rwa [Nat.sub_add_cancel hr_pos] at hmin
  have huN : (N + 1) ^ m = 1 := by
    have h1 : N + 1 = (u : MatQ n) := sub_add_cancel _ _
    rw [h1, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hbin := (Commute.one_right N).add_pow m
  rw [huN] at hbin
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hbin
  simp only [zero_add, one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    pow_one, Nat.choose_one_right, Nat.add_sub_cancel] at hbin
  have hsum : (∑ j ∈ Finset.range m',
      N ^ (j + 2) * (((m' + 1).choose (j + 2) : ℕ) : MatQ n)) +
      N * ((m' + 1 : ℕ) : MatQ n) = 0 := by
    have h1 : (∑ j ∈ Finset.range m',
        N ^ (j + 2) * (((m' + 1).choose (j + 2) : ℕ) : MatQ n) +
        N * ((m' + 1 : ℕ) : MatQ n)) + 1 = 0 + 1 := by
      rw [zero_add]; exact hbin.symm
    exact add_right_cancel h1
  have hmul := congr_arg (· * N ^ (r - 1)) hsum
  simp only [add_mul, Finset.sum_mul, zero_mul] at hmul
  have hkill : ∑ j ∈ Finset.range m',
      N ^ (j + 2) * (((m' + 1).choose (j + 2) : ℕ) : MatQ n) * N ^ (r - 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hcomm : (((m' + 1).choose (j + 2) : ℕ) : MatQ n) * N ^ (r - 1) =
        N ^ (r - 1) * (((m' + 1).choose (j + 2) : ℕ) : MatQ n) :=
      (Nat.cast_commute _ _).eq
    rw [mul_assoc, hcomm, ← mul_assoc, ← pow_add]
    have hge : r + 1 ≤ j + 2 + (r - 1) := by omega
    rw [pow_eq_zero_of_le hge hr_zero, zero_mul]
  rw [hkill, zero_add] at hmul
  have hcomm : ((m' + 1 : ℕ) : MatQ n) * N ^ (r - 1) =
      N ^ (r - 1) * ((m' + 1 : ℕ) : MatQ n) := (Nat.cast_commute _ _).eq
  rw [mul_assoc, hcomm, ← mul_assoc, ← pow_succ', show r - 1 + 1 = r from by omega] at hmul
  have hsmul : ((m' + 1 : ℕ) : Qbar) • N ^ r = 0 := by
    have : N ^ r * ((m' + 1 : ℕ) : MatQ n) = ((m' + 1 : ℕ) : Qbar) • N ^ r := by
      rw [← (Nat.cast_commute (m' + 1) (N ^ r)).eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul Qbar]
    rwa [← this]
  exact hr_ne ((smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))

lemma finite_unipotent_eq_bot {n : ℕ} (V : Subgroup (GLQ n))
    (hfin : (V : Set (GLQ n)).Finite) (huni : IsUnipotentSubgroup V) : V = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hrange : (Set.range fun k : ℕ => v ^ k).Finite :=
    hfin.subset (by rintro _ ⟨k, rfl⟩; exact V.pow_mem hv k)
  have hnot_inj : ¬ Function.Injective (fun k : ℕ => v ^ k) := fun hinj => by
    let _ : Finite (Set.range fun k : ℕ => v ^ k) := hrange.to_subtype
    let fn : ℕ → Set.range (fun k : ℕ => v ^ k) := fun k => ⟨v ^ k, ⟨k, rfl⟩⟩
    have hfn : Function.Injective fn := fun _ _ h => hinj (congr_arg Subtype.val h)
    exact @not_finite ℕ _ (Finite.of_injective fn hfn)
  simp only [Function.Injective, not_forall] at hnot_inj
  rcases hnot_inj with ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hpow : v ^ (b - a) = 1 := by
    have : v ^ a * v ^ (b - a) = v ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, hab, mul_one]
    exact mul_left_cancel this
  exact Subgroup.mem_bot.mpr (unipotent_torsion_free v (huni v hv) (Nat.sub_pos_of_lt hlt) hpow)

/-- If `H ≤ B` is reductive (no non-trivial closed connected normal unipotent subgroup) and
`U ≤ GL_n(ℚ̄)` is a closed unipotent subgroup containing all commutators of `B` and normalized by
`B`, then `H` is commutative. -/
lemma comm_of_reductive_le_borel {n : ℕ} (H B U : Subgroup (GLQ n))
    (hHc : IsGLZariskiClosed (H : Set (GLQ n)))
    (hHred : ∀ V : Subgroup (GLQ n), IsGLZariskiClosed (V : Set (GLQ n)) →
      IsGLConnected V → IsNormalSubgroupOf V H → IsUnipotentSubgroup V → V = ⊥)
    (hUc : IsGLZariskiClosed (U : Set (GLQ n)))
    (hUuni : IsUnipotentSubgroup U)
    (hUnorm : ∀ b ∈ B, ∀ u ∈ U, b * u * b⁻¹ ∈ U)
    (hBcomm : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ * b₂ * b₁⁻¹ * b₂⁻¹ ∈ U)
    (hHB : H ≤ B) :
    ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ = h₂ * h₁ := by
  let V : Subgroup (GLQ n) := H ⊓ U
  have hVc : IsGLZariskiClosed (V : Set (GLQ n)) := isGLZariskiClosed_inter hHc hUc
  have hVuni : IsUnipotentSubgroup V := fun v hv => hUuni v hv.2
  rcases exists_identity_component V hVc with ⟨V₀, hV₀V, hV₀c, hV₀conn, _, hV₀norm, hV₀fin⟩
  have hVnorm : ∀ h ∈ H, ∀ v ∈ V, h * v * h⁻¹ ∈ V := fun h hh v hv =>
    ⟨H.mul_mem (H.mul_mem hh hv.1) (H.inv_mem hh), hUnorm h (hHB hh) v hv.2⟩
  have hV₀bot : V₀ = ⊥ := hHred V₀ hV₀c hV₀conn
    ⟨hV₀V.trans inf_le_left, fun h hh v hv => hV₀norm h (hVnorm h hh) v hv⟩
    (fun v hv => hVuni v (hV₀V hv))
  have hVbot : V = ⊥ := finite_unipotent_eq_bot V (hV₀fin hV₀bot) hVuni
  intro h₁ hh₁ h₂ hh₂
  have hmem : h₁ * h₂ * h₁⁻¹ * h₂⁻¹ ∈ V :=
    ⟨H.mul_mem (H.mul_mem (H.mul_mem hh₁ hh₂) (H.inv_mem hh₁)) (H.inv_mem hh₂),
     hBcomm h₁ (hHB hh₁) h₂ (hHB hh₂)⟩
  rw [hVbot, Subgroup.mem_bot] at hmem
  calc h₁ * h₂ = (h₁ * h₂ * h₁⁻¹ * h₂⁻¹) * (h₂ * h₁) := by group
    _ = h₂ * h₁ := by rw [hmem, one_mul]

-- Part 2 of mo-146165: PGL_4 over Q, the Q-anisotropic 1-torus T, and the disproof.

section LieExtras

lemma polyDiffAt_sum {ι : Type*} {n : ℕ} (g : GLQ n) (s : Finset ι) (f : ι → Poly n)
    (X : MatQ n) :
    polyDiffAt g (∑ i ∈ s, f i) X = ∑ i ∈ s, polyDiffAt g (f i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyDiffAt]
  | insert a s ha ih => rw [Finset.sum_insert ha, polyDiffAt_add, ih, Finset.sum_insert ha]

lemma polyDiffAt_sub {n : ℕ} (g : GLQ n) (p q : Poly n) (X : MatQ n) :
    polyDiffAt g (p - q) X = polyDiffAt g p X - polyDiffAt g q X := by
  simp [polyDiffAt, sub_mul, Finset.sum_sub_distrib]

lemma glLie_conj_mem {n : ℕ} {K : Subgroup (GLQ n)} {X : MatQ n} (hX : X ∈ glLie K)
    {g : GLQ n} (hg : g ∈ K) :
    (g : MatQ n) * X * ((g⁻¹ : GLQ n) : MatQ n) ∈ glLie K := by
  intro p hp
  have hq : eval₂Hom C (conjPoly g) p ∈ glIdeal (K : Set (GLQ n)) := fun k hk => by
    rw [eval_eval₂Hom_C]
    have heq : (fun ij => eval (glEntry k) (conjPoly g ij)) = glEntry (g * k * g⁻¹) :=
      funext fun ij => (eval_conjPoly g k ij).symm
    rw [heq]; exact hp _ (K.mul_mem (K.mul_mem hg hk) (K.inv_mem hg))
  have h0 := hX _ hq
  have hF1 : ∀ ij, eval (glEntry (1 : GLQ n)) (conjPoly g ij) = glEntry (1 : GLQ n) ij :=
    fun ij => by rw [← eval_conjPoly, mul_one, mul_inv_cancel]
  rw [polyDiffAt_comp 1 1 (conjPoly g) hF1 p X] at h0
  have hd : (Matrix.of fun i j => polyDiffAt 1 (conjPoly g (i, j)) X) =
      (g : MatQ n) * X * ((g⁻¹ : GLQ n) : MatQ n) := by
    ext i j
    simp only [conjPoly, of_apply, Matrix.mul_apply, Finset.sum_mul, polyDiffAt_sum,
      polyDiffAt_mul, polyDiffAt_C, polyDiffAt_X, eval_C, mul_zero, zero_add, add_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rwa [hd] at h0

lemma leftInvDeriv_comm {n : ℕ} (X Y : MatQ n) (p : Poly n) :
    leftInvDeriv X (leftInvDeriv Y p) - leftInvDeriv Y (leftInvDeriv X p) =
      leftInvDeriv (X * Y - Y * X) p := by
  have hstep : ∀ Z : MatQ n, ∀ ab : Fin n × Fin n,
      leftInvDeriv Z (MvPolynomial.X ab) =
        ∑ k : Fin n, MvPolynomial.X (ab.1, k) * C (Z k ab.2) := fun Z ab => by
    have : leftInvDeriv Z (MvPolynomial.X ab) =
        ((genericMat n * Z.map C : Matrix (Fin n) (Fin n) (Poly n)) ab.1 ab.2) := by
      simp [leftInvDeriv, Pi.single_apply, genericMat, Matrix.mul_apply]
    rw [this]; simp [genericMat, Matrix.mul_apply]
  have hC0 : ∀ (Z : MatQ n) (c : Qbar), leftInvDeriv Z (C c) = 0 :=
    fun Z c => (leftInvDeriv Z).map_algebraMap c
  have hgen : ∀ ij : Fin n × Fin n,
      leftInvDeriv X (leftInvDeriv Y (MvPolynomial.X ij)) -
        leftInvDeriv Y (leftInvDeriv X (MvPolynomial.X ij)) =
      leftInvDeriv (X * Y - Y * X) (MvPolynomial.X ij) := fun ij => by
    have hpair : ∀ U V : MatQ n,
        leftInvDeriv U (leftInvDeriv V (MvPolynomial.X ij)) =
          ∑ l : Fin n, MvPolynomial.X (ij.1, l) *
            C (∑ k : Fin n, U l k * V k ij.2) := fun U V => by
      rw [hstep V ij, map_sum]
      have ht : ∀ k : Fin n,
          leftInvDeriv U (MvPolynomial.X (ij.1, k) * C (V k ij.2)) =
            ∑ l : Fin n, MvPolynomial.X (ij.1, l) * (C (U l k) * C (V k ij.2)) := fun k => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hC0, mul_zero, zero_add,
          hstep U (ij.1, k), Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [ht, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hpair X Y, hpair Y X, hstep (X * Y - Y * X) ij, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub]; ring
  induction p using MvPolynomial.induction_on with
  | C c => simp only [hC0, map_zero, sub_self]
  | add a b ha hb => simp only [map_add, ← ha, ← hb]; ring
  | mul_X a ij ha =>
    have hleib : ∀ Z : MatQ n, ∀ u v : Poly n,
        leftInvDeriv Z (u * v) = u * leftInvDeriv Z v + v * leftInvDeriv Z u :=
      fun Z u v => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [hleib, map_add, ← ha, ← hgen ij]; ring

lemma glLie_bracket_mem {n : ℕ} {K : Subgroup (GLQ n)} {X Y : MatQ n}
    (hX : X ∈ glLie K) (hY : Y ∈ glLie K) :
    X * Y - Y * X ∈ glLie K := by
  intro p hp
  rw [← eval_one_leftInvDeriv, ← leftInvDeriv_comm, map_sub,
    leftInvDeriv_mem_glIdeal hX (leftInvDeriv_mem_glIdeal hY hp) 1 K.one_mem,
    leftInvDeriv_mem_glIdeal hY (leftInvDeriv_mem_glIdeal hX hp) 1 K.one_mem, sub_self]

lemma isGLIrred_univ (n : ℕ) : IsGLIrred (Set.univ : Set (GLQ n)) := by
  refine ⟨⟨1, Set.mem_univ 1⟩, fun Z₁ Z₂ h₁ h₂ hsub => ?_⟩
  by_cases h : (Set.univ : Set (GLQ n)) ⊆ Z₁
  · exact Or.inl h
  · refine Or.inr ?_
    rcases h₁ with ⟨S₁, rfl⟩; rcases h₂ with ⟨S₂, rfl⟩
    have hex : ∃ g₁ : GLQ n, ∃ p₁ ∈ S₁, eval (glEntry g₁) p₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact h fun g _ p hp => hall g p hp
    rcases hex with ⟨g₁, p₁, hp₁S, hp₁ne⟩
    have hp₁0 : p₁ ≠ 0 := fun h0 => hp₁ne (by simp [h0])
    have hdet0 : detPoly n ≠ 0 := fun h0 => by
      have := eval_detPoly_one (n := n); simp [h0] at this
    intro g _ p₂ hp₂S
    have hprod : p₁ * p₂ * detPoly n = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_zero]
      let M : MatQ n := Matrix.of fun i j => x (i, j)
      have hx : x = fun ij : Fin n × Fin n => M ij.1 ij.2 := funext fun ⟨_, _⟩ => rfl
      by_cases hd : M.det = 0
      · rw [hx, eval_detPoly_mat, hd, mul_zero]
      · let u : GLQ n := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hd)
        rcases hsub (Set.mem_univ u) with hu₁ | hu₂
        · have : eval x p₁ = 0 := hu₁ p₁ hp₁S
          rw [this, zero_mul, zero_mul]
        · have : eval x p₂ = 0 := hu₂ p₂ hp₂S
          rw [this, mul_zero, zero_mul]
    have hp₁₂ : p₁ * p₂ = 0 := (mul_eq_zero.mp hprod).resolve_right hdet0
    have hp₂0 : p₂ = 0 := (mul_eq_zero.mp hp₁₂).resolve_left hp₁0
    simp [hp₂0]

lemma isGLConnected_of_isGLIrred {n : ℕ} {K : Subgroup (GLQ n)}
    (h : IsGLIrred (K : Set (GLQ n))) : IsGLConnected K := h.2

/-- Zariski closure of any subgroup of `GL_n(ℚ̄)` is a Zariski-closed subgroup. -/
noncomputable def glClosureSubgroup {n : ℕ} (K : Subgroup (GLQ n)) : Subgroup (GLQ n) where
  carrier := glZero (glIdeal (K : Set (GLQ n)) : Set (Poly n))
  one_mem' := fun _ hp => hp 1 K.one_mem
  inv_mem' := by
    intro x hx
    let Z₀ : Set (GLQ n) := glZero (glIdeal (K : Set (GLQ n)) : Set (Poly n))
    have hcl : ∀ {Z : Set (GLQ n)}, IsGLZariskiClosed Z → (K : Set (GLQ n)) ⊆ Z → Z₀ ⊆ Z := by
      rintro Z ⟨S, rfl⟩ hsub g hg p hp
      exact hg p fun k hk => hsub hk p hp
    exact hcl (isGLZariskiClosed_inv_preimage ⟨(glIdeal (K : Set (GLQ n)) : Set (Poly n)), rfl⟩)
      (fun k hk (p : Poly n) (hp : p ∈ glIdeal (K : Set (GLQ n))) => hp k⁻¹ (K.inv_mem hk)) hx
  mul_mem' := by
    intro x y hx hy
    let Z₀ : Set (GLQ n) := glZero (glIdeal (K : Set (GLQ n)) : Set (Poly n))
    have hZ₀ : IsGLZariskiClosed Z₀ := ⟨(glIdeal (K : Set (GLQ n)) : Set (Poly n)), rfl⟩
    have hcl : ∀ {Z : Set (GLQ n)}, IsGLZariskiClosed Z → (K : Set (GLQ n)) ⊆ Z → Z₀ ⊆ Z := by
      rintro Z ⟨S, rfl⟩ hsub g hg p hp
      exact hg p fun k hk => hsub hk p hp
    have hstep1 : (K : Set (GLQ n)) ⊆ (· * y) ⁻¹' Z₀ := fun k hk =>
      hcl (isGLZariskiClosed_leftMul_preimage k hZ₀)
        (fun k' hk' (p : Poly n) (hp : p ∈ glIdeal (K : Set (GLQ n))) =>
          hp (k * k') (K.mul_mem hk hk')) hy
    exact hcl (isGLZariskiClosed_rightMul_preimage y hZ₀) hstep1 hx

lemma isGLZariskiClosed_glClosureSubgroup {n : ℕ} (K : Subgroup (GLQ n)) :
    IsGLZariskiClosed (glClosureSubgroup K : Set (GLQ n)) := ⟨_, rfl⟩

lemma le_glClosureSubgroup {n : ℕ} (K : Subgroup (GLQ n)) : K ≤ glClosureSubgroup K :=
  fun k hk _ hp => hp k hk

lemma glClosureSubgroup_le {n : ℕ} {K L : Subgroup (GLQ n)}
    (hL : IsGLZariskiClosed (L : Set (GLQ n))) (h : K ≤ L) :
    glClosureSubgroup K ≤ L := by
  rcases hL with ⟨S, hS⟩
  intro g hg
  change g ∈ (L : Set (GLQ n)); rw [hS]
  intro p hp; exact hg p fun k hk => by
    have : k ∈ {u : GLQ n | ∀ q ∈ S, eval (glEntry u) q = 0} := hS ▸ h hk
    exact this p hp

lemma isGLConnected_glClosureSubgroup {n : ℕ} {K : Subgroup (GLQ n)}
    (h : IsGLIrred (K : Set (GLQ n))) : IsGLConnected (glClosureSubgroup K) := by
  intro Z₁ Z₂ h₁ h₂ hsub
  have hsubK : (K : Set (GLQ n)) ⊆ Z₁ ∪ Z₂ := fun k hk => hsub (le_glClosureSubgroup K hk)
  have hcl : ∀ {Z : Set (GLQ n)}, IsGLZariskiClosed Z → (K : Set (GLQ n)) ⊆ Z →
      (glClosureSubgroup K : Set (GLQ n)) ⊆ Z := by
    rintro Z ⟨S, rfl⟩ hs g hg p hp; exact hg p fun k hk => hs hk p hp
  exact (h.2 Z₁ Z₂ h₁ h₂ hsubK).imp (hcl h₁) (hcl h₂)

/-- Borel, *Linear Algebraic Groups*, Prop. 8.2(c): every polynomial vanishing on a subgroup `M`
of `(ℚ̄ˣ)³` vanishes on all `c ∈ (ℚ̄ˣ)³` annihilated by the character lattice of `M`. -/
noncomputable def charEval3 (a : Fin 3 → ℤ) (c : Fin 3 → Qbarˣ) : Qbarˣ :=
  ∏ i : Fin 3, c i ^ a i

def charLat3 (M : Subgroup (Fin 3 → Qbarˣ)) : Set (Fin 3 → ℤ) :=
  {a | ∀ c ∈ M, charEval3 a c = 1}

lemma eval_eq_zero_of_charLat3 (M : Subgroup (Fin 3 → Qbarˣ)) :
    ∀ (k : ℕ) (p : MvPolynomial (Fin 3) Qbar),
      p.support.card ≤ k →
      (∀ d ∈ M, eval (fun i => (d i).1) p = 0) →
      ∀ c : Fin 3 → Qbarˣ, (∀ a ∈ charLat3 M, charEval3 a c = 1) →
        eval (fun i => (c i).1) p = 0
  | 0, p, hk, _, _, _ => by
    have hp : p = 0 := MvPolynomial.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hk))
    simp [hp]
  | k + 1, p, hk, hpM, c, hc => by
    by_cases h0 : p.support.card ≤ k
    · exact eval_eq_zero_of_charLat3 M k p h0 hpM c hc
    have hcard : p.support.card = k + 1 := by omega
    have hne : p.support.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨m₀, hm₀⟩
    let monVal : (Fin 3 →₀ ℕ) → (Fin 3 → Qbarˣ) → Qbar :=
      fun m d => ∏ i : Fin 3, (d i).1 ^ m i
    have hshift : ∀ (m : Fin 3 →₀ ℕ) (d : Fin 3 → Qbarˣ),
        m ∈ p.support → d ∈ M →
        eval (fun i => (c i).1) p * monVal m d =
          eval (fun i => (d i).1 * (c i).1) p := by
      intro m d hm hd
      let q : MvPolynomial (Fin 3) Qbar :=
        C (monVal m d) * p - eval₂Hom C (fun i => C (d i).1 * MvPolynomial.X i) p
      have hq_supp : q.support ⊆ p.support.erase m := by
        intro s hs
        have hcoeff : q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
        have hscale : (eval₂Hom C (fun i : Fin 3 => C (d i).1 * MvPolynomial.X i) p).coeff s =
            p.coeff s * monVal s d := by
          conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
          have hterm : ∀ t : Fin 3 →₀ ℕ,
              (eval₂Hom C (fun i : Fin 3 => C (d i).1 * MvPolynomial.X i)
                (MvPolynomial.monomial t (p.coeff t))).coeff s =
              if t = s then p.coeff t * monVal t d else 0 := by
            intro t
            rw [MvPolynomial.eval₂Hom_monomial]
            have hprod : (t.prod fun i e => (C (d i).1 * MvPolynomial.X i :
                MvPolynomial (Fin 3) Qbar) ^ e) =
                C (monVal t d) * MvPolynomial.monomial t 1 := by
              rw [Finsupp.prod_of_support_subset t (Finset.subset_univ _) _
                (fun _ _ => pow_zero _), MvPolynomial.monomial_eq, map_one, one_mul,
                Finsupp.prod_of_support_subset t (Finset.subset_univ _) _
                (fun _ _ => pow_zero _)]
              simp only [mul_pow, Finset.prod_mul_distrib, monVal, map_prod, map_pow]
            rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial]
          simp only [hterm]
          by_cases hsP : s ∈ p.support
          · rw [Finset.sum_ite_eq' p.support s, if_pos hsP]
          · rw [Finset.sum_ite_eq' p.support s, if_neg hsP,
              MvPolynomial.notMem_support_iff.mp hsP, zero_mul]
        have hqc : q.coeff s = p.coeff s * (monVal m d - monVal s d) := by
          simp only [q, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hscale]; ring
        rw [hqc] at hcoeff
        refine Finset.mem_erase.mpr ⟨fun hsm => hcoeff (by rw [hsm, sub_self, mul_zero]),
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)⟩
      have hq_card : q.support.card ≤ k := by
        have := Finset.card_le_card hq_supp
        rw [Finset.card_erase_of_mem hm, hcard] at this; omega
      have hqM : ∀ u ∈ M, eval (fun i => (u i).1) q = 0 := fun u hu => by
        simp only [q, map_sub, map_mul, eval_C, eval_eval₂Hom_C, eval_X]
        have hdu : (fun i : Fin 3 => (d i).1 * (u i).1) = fun i => ((d * u) i).1 := rfl
        rw [hdu, hpM u hu, hpM (d * u) (M.mul_mem hd hu), mul_zero, sub_self]
      have hqc0 := eval_eq_zero_of_charLat3 M k q hq_card hqM c hc
      simp only [q, map_sub, map_mul, eval_C, eval_eval₂Hom_C, eval_X] at hqc0
      simpa [mul_comm] using sub_eq_zero.mp hqc0
    by_cases hall : ∀ m ∈ p.support, ∀ d ∈ M, monVal m d = monVal m₀ d
    · have hval_char : ∀ (a : Fin 3 → ℤ) (u : Fin 3 → Qbarˣ),
          (charEval3 a u).1 = ∏ i : Fin 3, (u i).1 ^ a i := fun a u => by
        change (Units.coeHom Qbar) (∏ i : Fin 3, u i ^ a i) = _
        simp [map_prod]
      have hpr_mul : ∀ (m : Fin 3 →₀ ℕ) (u : Fin 3 → Qbarˣ),
          (∏ i : Fin 3, (u i).1 ^ ((m i : ℤ) - (m₀ i : ℤ))) * monVal m₀ u = monVal m u :=
        fun m u => by
          simp only [monVal, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by
            rw [zpow_sub₀ (u i).ne_zero, zpow_natCast, zpow_natCast,
              div_mul_cancel₀ _ (pow_ne_zero _ (u i).ne_zero)]
      have hchar : ∀ m ∈ p.support, (fun i : Fin 3 => (m i : ℤ) - (m₀ i : ℤ)) ∈ charLat3 M := by
        intro m hm d hd
        apply Units.ext
        rw [hval_char, Units.val_one]
        have hnz : monVal m₀ d ≠ 0 := Finset.prod_ne_zero_iff.mpr
          fun i _ => pow_ne_zero _ (d i).ne_zero
        exact mul_right_cancel₀ hnz (by rw [hpr_mul, one_mul, hall m hm d hd])
      have hc_eq : ∀ m ∈ p.support, monVal m c = monVal m₀ c := by
        intro m hm
        have h1 := congr_arg Units.val (hc _ (hchar m hm))
        rw [hval_char, Units.val_one] at h1
        rw [← hpr_mul m c, h1, one_mul]
      rw [MvPolynomial.eval_eq']
      have hsum : (∑ m ∈ p.support, p.coeff m * ∏ i, (c i).1 ^ m i) =
          (∑ m ∈ p.support, p.coeff m) * monVal m₀ c := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m hm => by rw [← hc_eq m hm]
      rw [hsum]
      have h1M := hpM 1 M.one_mem
      rw [MvPolynomial.eval_eq'] at h1M
      simp only [Pi.one_apply, Units.val_one, one_pow, Finset.prod_const_one, mul_one] at h1M
      rw [h1M, zero_mul]
    · push Not at hall
      rcases hall with ⟨m₁, hm₁, d₀, hd₀, hne_val⟩
      have hsub : eval (fun i => (c i).1) p * (monVal m₁ d₀ - monVal m₀ d₀) = 0 := by
        rw [mul_sub, hshift m₁ d₀ hm₁ hd₀, hshift m₀ d₀ hm₀ hd₀, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne_val)

end LieExtras

section PGL4

def e16 : Fin 16 ≃ Fin 4 × Fin 4 :=
  (finCongr (show 16 = 4 * 4 by norm_num)).trans finProdFinEquiv.symm

def idx16 (a b : Fin 4) : Fin 16 := e16.symm (a, b)

lemma idx16_inj {a₁ b₁ a₂ b₂ : Fin 4} (h : idx16 a₁ b₁ = idx16 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  Prod.mk.inj (e16.symm.injective h)

noncomputable def eMat (i j : Fin 4) : MatQ 4 :=
  Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

lemma eMat_apply (i j r s : Fin 4) :
    eMat i j r s = if r = i ∧ s = j then 1 else 0 := rfl

lemma eMat_mul (i j k l : Fin 4) :
    eMat i j * eMat k l = if j = k then eMat i l else 0 := by
  ext r s
  simp only [Matrix.mul_apply, eMat_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, eMat_apply]
    by_cases hr : r = i <;> by_cases hs : s = l <;> simp [hr, hs]
  · rw [if_neg hjk, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t = j
    · subst ht; simp [hjk]
    · simp [ht]

lemma mat4_expand (M : MatQ 4) :
    M = ∑ i : Fin 4, ∑ j : Fin 4, M i j • eMat i j := by
  ext r s
  simp only [Matrix.sum_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases s <;> simp [eMat_apply]

lemma one_eq_sum_eMat : (1 : MatQ 4) = ∑ i : Fin 4, eMat i i := by
  ext r s
  simp only [Matrix.one_apply, Matrix.sum_apply, eMat_apply]
  by_cases h : r = s
  · subst h; simp
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun ⟨h1, h2⟩ => h (h1.trans h2.symm)).symm

noncomputable def actMat (g : MatQ 16) (M : MatQ 4) : MatQ 4 :=
  Matrix.of fun a b => ∑ c : Fin 4, ∑ d : Fin 4, g (idx16 a b) (idx16 c d) * M c d

lemma actMat_eMat (g : MatQ 16) (c d a b : Fin 4) :
    actMat g (eMat c d) a b = g (idx16 a b) (idx16 c d) := by
  simp only [actMat, of_apply, eMat_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single c (fun c' _ hc' => Finset.sum_eq_zero fun d' _ =>
      if_neg fun h => hc' h.1) (fun hc => absurd (Finset.mem_univ c) hc),
    Finset.sum_eq_single d (fun d' _ hd' => if_neg fun h => hd' h.2)
      (fun hd => absurd (Finset.mem_univ d) hd), if_pos ⟨rfl, rfl⟩]

lemma mat16_ext_actMat {g₁ g₂ : MatQ 16} (h : ∀ M : MatQ 4, actMat g₁ M = actMat g₂ M) :
    g₁ = g₂ := by
  ext p q
  have h1 := actMat_eMat g₁ (e16 q).1 (e16 q).2 (e16 p).1 (e16 p).2
  have h2 := actMat_eMat g₂ (e16 q).1 (e16 q).2 (e16 p).1 (e16 p).2
  have hp : idx16 (e16 p).1 (e16 p).2 = p := e16.symm_apply_apply p
  have hq : idx16 (e16 q).1 (e16 q).2 = q := e16.symm_apply_apply q
  rw [hp, hq] at h1 h2
  rw [← h1, ← h2, h]

lemma actMat_add_right (g : MatQ 16) (M N : MatQ 4) :
    actMat g (M + N) = actMat g M + actMat g N := by
  ext a b; simp [actMat, mul_add, Finset.sum_add_distrib]

lemma actMat_smul_right (g : MatQ 16) (c : Qbar) (M : MatQ 4) :
    actMat g (c • M) = c • actMat g M := by
  ext a b
  simp only [actMat, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma actMat_sub_right (g : MatQ 16) (M N : MatQ 4) :
    actMat g (M - N) = actMat g M - actMat g N := by
  rw [sub_eq_add_neg, ← neg_one_smul Qbar N, actMat_add_right, actMat_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

lemma actMat_sum_right {ι : Type*} (g : MatQ 16) (s : Finset ι) (f : ι → MatQ 4) :
    actMat g (∑ i ∈ s, f i) = ∑ i ∈ s, actMat g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a b; simp [actMat]
  | insert i s hi ih => rw [Finset.sum_insert hi, actMat_add_right, ih, Finset.sum_insert hi]

lemma actMat_add_left (g₁ g₂ : MatQ 16) (M : MatQ 4) :
    actMat (g₁ + g₂) M = actMat g₁ M + actMat g₂ M := by
  ext a b; simp [actMat, add_mul, Finset.sum_add_distrib]

lemma actMat_sub_left (g₁ g₂ : MatQ 16) (M : MatQ 4) :
    actMat (g₁ - g₂) M = actMat g₁ M - actMat g₂ M := by
  ext a b; simp [actMat, sub_mul, Finset.sum_sub_distrib]

lemma actMat_smul_left (c : Qbar) (g : MatQ 16) (M : MatQ 4) :
    actMat (c • g) M = c • actMat g M := by
  ext a b
  simp only [actMat, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma actMat_zero_left (M : MatQ 4) : actMat 0 M = 0 := by
  ext a b; simp [actMat]

lemma actMat_one (M : MatQ 4) : actMat 1 M = M := by
  ext a b
  change (∑ c : Fin 4, ∑ d : Fin 4, (1 : MatQ 16) (idx16 a b) (idx16 c d) * M c d) = M a b
  have hiff : ∀ c d, (1 : MatQ 16) (idx16 a b) (idx16 c d) * M c d =
      if a = c ∧ b = d then M c d else 0 := fun c d => by
    rw [Matrix.one_apply]
    by_cases h : a = c ∧ b = d
    · rw [if_pos h, if_pos (by rw [h.1, h.2]), one_mul]
    · rw [if_neg h, if_neg (fun e => h (idx16_inj e)), zero_mul]
  simp only [hiff, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp

lemma actMat_mul (g₁ g₂ : MatQ 16) (M : MatQ 4) :
    actMat (g₁ * g₂) M = actMat g₁ (actMat g₂ M) := by
  conv_lhs => rw [mat4_expand M]
  conv_rhs => rw [mat4_expand M]
  simp only [actMat_sum_right, actMat_smul_right]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1; ext a b
  rw [actMat_eMat, Matrix.mul_apply]
  have heq : (∑ j : Fin 16, g₁ (idx16 a b) j * g₂ j (idx16 c d)) =
      ∑ uv : Fin 4 × Fin 4, g₁ (idx16 a b) (idx16 uv.1 uv.2) *
        g₂ (idx16 uv.1 uv.2) (idx16 c d) :=
    Fintype.sum_equiv e16 _ _ fun k => by simp [idx16]
  rw [heq, Fintype.sum_prod_type' (fun u v =>
    g₁ (idx16 a b) (idx16 u v) * g₂ (idx16 u v) (idx16 c d))]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact congr_arg (g₁ (idx16 a b) (idx16 u v) * ·) (actMat_eMat g₂ c d u v).symm

noncomputable def conjMat (A B : MatQ 4) : MatQ 16 :=
  Matrix.of fun p q => A (e16 p).1 (e16 q).1 * B (e16 q).2 (e16 p).2

lemma actMat_conjMat (A B M : MatQ 4) : actMat (conjMat A B) M = A * M * B := by
  ext a b
  simp only [actMat, conjMat, of_apply, idx16, Equiv.apply_symm_apply, Matrix.mul_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

noncomputable def conjGL : GLQ 4 →* GLQ 16 where
  toFun A :=
    { val := conjMat (A : MatQ 4) ((A⁻¹ : GLQ 4) : MatQ 4)
      inv := conjMat ((A⁻¹ : GLQ 4) : MatQ 4) (A : MatQ 4)
      val_inv := mat16_ext_actMat fun M => by
        have hAA : (A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4) = 1 := by
          change (A * A⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl
        have hA'A : ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 := by
          change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl
        rw [actMat_mul, actMat_conjMat, actMat_conjMat, actMat_one]
        calc (A : MatQ 4) * (((A⁻¹ : GLQ 4) : MatQ 4) * M * (A : MatQ 4)) *
              ((A⁻¹ : GLQ 4) : MatQ 4)
            = ((A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4)) * M *
              ((A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4)) := by simp only [mul_assoc]
          _ = M := by rw [hAA, one_mul, mul_one]
      inv_val := mat16_ext_actMat fun M => by
        have hA'A : ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 := by
          change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl
        rw [actMat_mul, actMat_conjMat, actMat_conjMat, actMat_one]
        calc ((A⁻¹ : GLQ 4) : MatQ 4) * ((A : MatQ 4) * M * ((A⁻¹ : GLQ 4) : MatQ 4)) *
              (A : MatQ 4)
            = (((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4)) * M *
              (((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4)) := by simp only [mul_assoc]
          _ = M := by rw [hA'A, one_mul, mul_one] }
  map_one' := Units.ext (mat16_ext_actMat fun M => by
    change actMat (conjMat 1 1) M = actMat 1 M
    rw [actMat_conjMat, actMat_one, one_mul, mul_one])
  map_mul' A B := Units.ext (mat16_ext_actMat fun M => by
    change actMat (conjMat (A * B : GLQ 4).1 ((A * B)⁻¹ : GLQ 4).1) M =
      actMat ((conjMat A.1 (A⁻¹ : GLQ 4).1) * (conjMat B.1 (B⁻¹ : GLQ 4).1)) M
    rw [actMat_mul, actMat_conjMat, actMat_conjMat, actMat_conjMat, _root_.mul_inv_rev,
      Units.val_mul, Units.val_mul]
    simp only [mul_assoc])

lemma actMat_conjGL (A : GLQ 4) (M : MatQ 4) :
    actMat (conjGL A : MatQ 16) M = (A : MatQ 4) * M * ((A⁻¹ : GLQ 4) : MatQ 4) :=
  actMat_conjMat _ _ M

lemma conjGL_entry (A : GLQ 4) (a b c d : Fin 4) :
    (conjGL A : MatQ 16) (idx16 a b) (idx16 c d) =
      (A : MatQ 4) a c * ((A⁻¹ : GLQ 4) : MatQ 4) d b := by
  change conjMat (A : MatQ 4) ((A⁻¹ : GLQ 4) : MatQ 4) (e16.symm (a, b)) (e16.symm (c, d)) = _
  simp [conjMat]

lemma isGLZariskiClosed_preimage_conjGL {Z : Set (GLQ 16)} (hZ : IsGLZariskiClosed Z) :
    IsGLZariskiClosed (conjGL ⁻¹' Z) := by
  let adjP : Matrix (Fin 4) (Fin 4) (Poly 4) := (genericMat 4).adjugate
  let F : Fin 16 × Fin 16 → Poly 4 := fun pq =>
    MvPolynomial.X ((e16 pq.1).1, (e16 pq.2).1) * adjP (e16 pq.2).2 (e16 pq.1).2
  refine isGLZariskiClosed_preimage_rat conjGL (detPoly 4) F eval_detPoly_ne_zero
    (fun A pq => ?_) hZ
  have hdetA : (A : MatQ 4).det ≠ 0 := by simpa [eval_detPoly_mat] using eval_detPoly_ne_zero A
  have hinv : ((A⁻¹ : GLQ 4) : MatQ 4) = (A : MatQ 4).det⁻¹ • (A : MatQ 4).adjugate := by
    have hmul : (A : MatQ 4) * ((A : MatQ 4).det⁻¹ • (A : MatQ 4).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdetA, one_smul]
    calc ((A⁻¹ : GLQ 4) : MatQ 4)
        = ((A⁻¹ : GLQ 4) : MatQ 4) *
            ((A : MatQ 4) * ((A : MatQ 4).det⁻¹ • (A : MatQ 4).adjugate)) :=
          by rw [hmul, mul_one]
      _ = (A : MatQ 4).det⁻¹ • (A : MatQ 4).adjugate := by
          rw [← mul_assoc]; change (A⁻¹ * A : GLQ 4).1 * _ = _; rw [inv_mul_cancel]; simp
  have hadj : ∀ i j, eval (glEntry A) (adjP i j) = (A : MatQ 4).adjugate i j := fun i j => by
    have hmap := RingHom.map_adjugate (MvPolynomial.eval (glEntry A)) (genericMat 4)
    have hgm : (MvPolynomial.eval (glEntry A)).mapMatrix (genericMat 4) = (A : MatQ 4) := by
      ext r s; simp [genericMat, glEntry]
    rw [hgm] at hmap
    exact congr_fun (congr_fun hmap i) j
  change conjMat (A : MatQ 4) ((A⁻¹ : GLQ 4) : MatQ 4) pq.1 pq.2 = _
  simp only [conjMat, of_apply, F, map_mul, eval_X, hadj, hinv, Matrix.smul_apply, smul_eq_mul,
    eval_detPoly_mat, glEntry, div_eq_mul_inv]
  ring

noncomputable def adMat (Y : MatQ 4) : MatQ 16 :=
  Matrix.of fun p q =>
    (Y * eMat (e16 q).1 (e16 q).2 - eMat (e16 q).1 (e16 q).2 * Y) (e16 p).1 (e16 p).2

lemma actMat_adMat (Y M : MatQ 4) : actMat (adMat Y) M = Y * M - M * Y := by
  conv_lhs => rw [mat4_expand M]
  conv_rhs => rw [mat4_expand M]
  simp only [actMat_sum_right, actMat_smul_right, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← smul_sub (M c d)]; congr 1; ext a b
  rw [actMat_eMat]; simp [adMat, idx16]

lemma adMat_add (Y₁ Y₂ : MatQ 4) : adMat (Y₁ + Y₂) = adMat Y₁ + adMat Y₂ :=
  mat16_ext_actMat fun M => by
    rw [actMat_add_left, actMat_adMat, actMat_adMat, actMat_adMat, add_mul, mul_add]; abel

lemma adMat_smul (c : Qbar) (Y : MatQ 4) : adMat (c • Y) = c • adMat Y :=
  mat16_ext_actMat fun M => by
    rw [actMat_smul_left, actMat_adMat, actMat_adMat, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma adMat_bracket (Y₁ Y₂ : MatQ 4) :
    adMat (Y₁ * Y₂ - Y₂ * Y₁) = adMat Y₁ * adMat Y₂ - adMat Y₂ * adMat Y₁ :=
  mat16_ext_actMat fun M => by
    simp only [actMat_sub_left, actMat_mul, actMat_adMat, mul_sub, sub_mul, mul_assoc]; abel

lemma conjGL_adMat (A : GLQ 4) (Y : MatQ 4) :
    (conjGL A : MatQ 16) * adMat Y * (((conjGL A)⁻¹ : GLQ 16) : MatQ 16) =
      adMat ((A : MatQ 4) * Y * ((A⁻¹ : GLQ 4) : MatQ 4)) :=
  mat16_ext_actMat fun M => by
    have hAA : (A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4) = 1 := by
      change (A * A⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl
    rw [actMat_mul, actMat_mul, ← map_inv, actMat_conjGL, actMat_adMat, actMat_conjGL,
      actMat_adMat, inv_inv, mul_sub, sub_mul]
    simp only [mul_assoc, hAA, mul_one]
    rw [← mul_assoc (A : MatQ 4) ((A⁻¹ : GLQ 4) : MatQ 4), hAA, one_mul]

/-- The group `G = PGL_4` defined over `ℚ`, realized in `GL_{16}` as `Aut_alg(M_4)`. -/
noncomputable def pgl4Subgroup : Subgroup (GLQ 16) where
  carrier := {g | actMat (g : MatQ 16) 1 = 1 ∧
    ∀ M N : MatQ 4, actMat (g : MatQ 16) (M * N) =
      actMat (g : MatQ 16) M * actMat (g : MatQ 16) N}
  one_mem' := ⟨actMat_one 1, fun M N => by simp [actMat_one]⟩
  mul_mem' := fun {g₁ g₂} h₁ h₂ =>
    ⟨by change actMat ((g₁ : MatQ 16) * (g₂ : MatQ 16)) 1 = 1
        rw [actMat_mul, h₂.1, h₁.1],
     fun M N => by
        change actMat ((g₁ : MatQ 16) * (g₂ : MatQ 16)) (M * N) = _
        rw [actMat_mul, h₂.2, h₁.2, ← actMat_mul, ← actMat_mul]; rfl⟩
  inv_mem' := fun {g} hg => by
    have hlinv : ∀ M, actMat ((g⁻¹ : GLQ 16) : MatQ 16) (actMat (g : MatQ 16) M) = M := fun M => by
      rw [← actMat_mul]; change actMat (g⁻¹ * g : GLQ 16).1 M = M
      rw [inv_mul_cancel]; exact actMat_one M
    have hrinv : ∀ M, actMat (g : MatQ 16) (actMat ((g⁻¹ : GLQ 16) : MatQ 16) M) = M := fun M => by
      rw [← actMat_mul]; change actMat (g * g⁻¹ : GLQ 16).1 M = M
      rw [mul_inv_cancel]; exact actMat_one M
    refine ⟨by have := hlinv 1; rwa [hg.1] at this, fun M N => ?_⟩
    have := hlinv (actMat ((g⁻¹ : GLQ 16) : MatQ 16) M * actMat ((g⁻¹ : GLQ 16) : MatQ 16) N)
    rw [hg.2, hrinv, hrinv] at this
    exact this

noncomputable def pgl4UnitPolyQ (a b : Fin 4) : MvPolynomial (Fin 16 × Fin 16) ℚ :=
  (∑ c : Fin 4, MvPolynomial.X (idx16 a b, idx16 c c)) -
    (if a = b then 1 else 0)

noncomputable def pgl4MulPolyQ (a b c₁ d₁ c₂ d₂ : Fin 4) : MvPolynomial (Fin 16 × Fin 16) ℚ :=
  (if d₁ = c₂ then MvPolynomial.X (idx16 a b, idx16 c₁ d₂) else 0) -
    ∑ k : Fin 4, MvPolynomial.X (idx16 a k, idx16 c₁ d₁) *
      MvPolynomial.X (idx16 k b, idx16 c₂ d₂)

noncomputable def pgl4 : LinearAlgGroupQ 16 where
  carrier := pgl4Subgroup
  definedOverQ := by
    refine ⟨(Set.range fun ab : Fin 4 × Fin 4 => pgl4UnitPolyQ ab.1 ab.2) ∪
      (Set.range fun t : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
        pgl4MulPolyQ t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2), fun g => ?_⟩
    have hunit : (∀ a b, MvPolynomial.aeval (glEntry g) (pgl4UnitPolyQ a b) = 0) ↔
        actMat (g : MatQ 16) 1 = 1 := by
      rw [← Matrix.ext_iff]
      refine forall₂_congr fun a b => ?_
      simp only [pgl4UnitPolyQ, map_sub, map_sum, aeval_X,
        apply_ite (MvPolynomial.aeval (glEntry g)), map_one, map_zero, sub_eq_zero, glEntry]
      rw [one_eq_sum_eMat, actMat_sum_right, Matrix.sum_apply, Matrix.sum_apply]
      simp only [actMat_eMat, eMat_apply]
      have hrhs : (∑ c : Fin 4, if a = c ∧ b = c then (1 : Qbar) else 0) =
          if a = b then 1 else 0 := by
        by_cases h : a = b
        · subst h; simp
        · rw [if_neg h]
          exact Finset.sum_eq_zero fun c _ => if_neg fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
      rw [hrhs]
    have hmul : (∀ a b c₁ d₁ c₂ d₂,
        MvPolynomial.aeval (glEntry g) (pgl4MulPolyQ a b c₁ d₁ c₂ d₂) = 0) ↔
        ∀ M N : MatQ 4, actMat (g : MatQ 16) (M * N) =
          actMat (g : MatQ 16) M * actMat (g : MatQ 16) N := by
      have hbasis : (∀ a b c₁ d₁ c₂ d₂,
          MvPolynomial.aeval (glEntry g) (pgl4MulPolyQ a b c₁ d₁ c₂ d₂) = 0) ↔
          ∀ c₁ d₁ c₂ d₂, actMat (g : MatQ 16) (eMat c₁ d₁ * eMat c₂ d₂) =
            actMat (g : MatQ 16) (eMat c₁ d₁) * actMat (g : MatQ 16) (eMat c₂ d₂) := by
        constructor
        · intro h c₁ d₁ c₂ d₂; ext a b
          have hab := h a b c₁ d₁ c₂ d₂
          simp only [pgl4MulPolyQ, map_sub, map_sum, map_mul, aeval_X, glEntry,
            apply_ite (MvPolynomial.aeval (glEntry g)), map_zero, sub_eq_zero] at hab
          rw [eMat_mul, Matrix.mul_apply]
          by_cases hd : d₁ = c₂
          · simp only [if_pos hd, actMat_eMat] at hab ⊢; exact hab
          · simp only [if_neg hd, actMat_eMat] at hab ⊢
            rw [show actMat (g : MatQ 16) 0 a b = 0 from by simp [actMat]]; exact hab
        · intro h a b c₁ d₁ c₂ d₂
          have hab := congr_fun (congr_fun (h c₁ d₁ c₂ d₂) a) b
          rw [eMat_mul, Matrix.mul_apply] at hab
          simp only [pgl4MulPolyQ, map_sub, map_sum, map_mul, aeval_X, glEntry,
            apply_ite (MvPolynomial.aeval (glEntry g)), map_zero, sub_eq_zero]
          by_cases hd : d₁ = c₂
          · simp only [if_pos hd, actMat_eMat] at hab ⊢; exact hab
          · simp only [if_neg hd, actMat_eMat] at hab ⊢
            rwa [show actMat (g : MatQ 16) 0 a b = 0 from by simp [actMat]] at hab
      rw [hbasis]
      refine ⟨fun hb M N => ?_, fun h c₁ d₁ c₂ d₂ => h _ _⟩
      conv_lhs => rw [mat4_expand M, mat4_expand N]
      conv_rhs => rw [mat4_expand M, mat4_expand N]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        actMat_sum_right, actMat_smul_right, hb]
    constructor
    · rintro ⟨hu, hm⟩ p (⟨⟨a, b⟩, rfl⟩ | ⟨t, rfl⟩)
      · exact hunit.mpr hu a b
      · exact hmul.mpr hm t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
    · intro h
      exact ⟨hunit.mp fun a b => h _ (Or.inl ⟨(a, b), rfl⟩),
        hmul.mp fun a b c₁ d₁ c₂ d₂ =>
          h _ (Or.inr ⟨((a, b), (c₁, d₁), (c₂, d₂)), rfl⟩)⟩

lemma isGLZariskiClosed_pgl4 : IsGLZariskiClosed (pgl4.carrier : Set (GLQ 16)) :=
  isGLZariskiClosed_of_qPoly pgl4.definedOverQ

/-- Skolem-Noether for `M_4(ℚ̄)`: `pgl4.carrier = range conjGL`. -/
lemma mem_pgl4_iff (g : GLQ 16) : g ∈ pgl4.carrier ↔ ∃ A : GLQ 4, g = conjGL A := by
  constructor
  · rintro ⟨_, hmul⟩
    have hne : actMat (g : MatQ 16) (eMat 0 0) ≠ 0 := by
      intro h0
      have : actMat ((g⁻¹ : GLQ 16) : MatQ 16) (actMat (g : MatQ 16) (eMat 0 0)) = eMat 0 0 := by
        rw [← actMat_mul]; change actMat (g⁻¹ * g : GLQ 16).1 _ = _
        rw [inv_mul_cancel]; exact actMat_one _
      rw [h0, show actMat ((g⁻¹ : GLQ 16) : MatQ 16) 0 = 0 from by ext; simp [actMat]] at this
      have h10 := congr_fun (congr_fun this.symm 0) 0
      simp [eMat_apply] at h10
    have hex : ∃ r₀ c₀ : Fin 4, actMat (g : MatQ 16) (eMat 0 0) r₀ c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
    rcases hex with ⟨r₀, c₀, hrc⟩
    let A : MatQ 4 := Matrix.of fun r j => actMat (g : MatQ 16) (eMat j 0) r c₀
    let B : MatQ 4 := (actMat (g : MatQ 16) (eMat 0 0) r₀ c₀)⁻¹ •
      Matrix.of fun i s => actMat (g : MatQ 16) (eMat 0 i) r₀ s
    have hBA : B * A = 1 := by
      ext i j
      simp only [B, A, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [Matrix.mul_apply]
      simp only [of_apply]
      have hprod := congr_fun (congr_fun (hmul (eMat 0 i) (eMat j 0)) r₀) c₀
      rw [Matrix.mul_apply] at hprod
      rw [← hprod, eMat_mul]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ hrc]
      · simp [hij, show actMat (g : MatQ 16) 0 r₀ c₀ = 0 from by simp [actMat]]
    have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
    let uA : GLQ 4 := ⟨A, B, hAB, hBA⟩
    refine ⟨uA, Units.ext (mat16_ext_actMat fun M => ?_)⟩
    have hinter : ∀ i j : Fin 4, actMat (g : MatQ 16) (eMat i j) * A = A * eMat i j := by
      intro i j; ext r s
      simp only [A, Matrix.mul_apply, of_apply, eMat_apply]
      have hprod := congr_fun (congr_fun (hmul (eMat i j) (eMat s 0)) r) c₀
      rw [Matrix.mul_apply] at hprod
      rw [← hprod, eMat_mul]
      by_cases hjs : j = s
      · subst hjs; simp
      · rw [if_neg hjs, show actMat (g : MatQ 16) 0 r c₀ = 0 from by simp [actMat]]
        symm; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hjs]
    have hinterM : actMat (g : MatQ 16) M * A = A * M := by
      conv_lhs => rw [mat4_expand M]
      conv_rhs => rw [mat4_expand M]
      simp [actMat_sum_right, actMat_smul_right, Finset.sum_mul, Finset.mul_sum, hinter]
    change actMat (g : MatQ 16) M = actMat (conjGL uA : MatQ 16) M
    rw [actMat_conjGL]
    change actMat (g : MatQ 16) M = A * M * B
    rw [← hinterM, mul_assoc, hAB, mul_one]
  · rintro ⟨A, rfl⟩
    refine ⟨?_, fun M N => ?_⟩
    · rw [actMat_conjGL, mul_one]; change (A * A⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl
    · simp only [actMat_conjGL, mul_assoc]
      congr 2
      have hA'A : ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 := by
        change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl
      rw [← mul_assoc ((A⁻¹ : GLQ 4) : MatQ 4), hA'A, one_mul]

lemma conjGL_eq_one_iff (A : GLQ 4) :
    conjGL A = 1 ↔ ∃ c : Qbarˣ, (A : MatQ 4) = c.1 • (1 : MatQ 4) := by
  constructor
  · intro h
    have hcomm : ∀ M : MatQ 4, (A : MatQ 4) * M = M * (A : MatQ 4) := fun M => by
      have hM : actMat (conjGL A : MatQ 16) M = actMat 1 M := by rw [h, Units.val_one]
      rw [actMat_conjGL, actMat_one] at hM
      calc (A : MatQ 4) * M
          = (A : MatQ 4) * M * (((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4)) := by
            have : ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 := by
              change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl
            rw [this, mul_one]
        _ = M * (A : MatQ 4) := by rw [← mul_assoc, hM]
    have hmat : (A : MatQ 4) = (A : MatQ 4) 0 0 • (1 : MatQ 4) := by
      ext r s
      have he := congr_fun (congr_fun (hcomm (eMat s 0)) r) 0
      simp only [Matrix.mul_apply, eMat_apply, mul_ite, ite_mul, mul_one, one_mul,
        mul_zero, zero_mul, and_true] at he
      rw [Finset.sum_eq_single s (fun k _ hk => if_neg hk) (by simp), if_pos rfl] at he
      by_cases hrs : r = s
      · subst hrs; simp [he]
      · simp [hrs] at he ⊢; exact he
    have hc : (A : MatQ 4) 0 0 ≠ 0 := fun h0 => by
      have hd : (A : MatQ 4).det = 0 := by rw [hmat, h0, zero_smul, Matrix.det_zero]
      exact eval_detPoly_ne_zero A (by rw [eval_detPoly_mat, hd])
    exact ⟨Units.mk0 _ hc, hmat⟩
  · rintro ⟨c, hc⟩
    apply Units.ext; apply mat16_ext_actMat; intro M
    change actMat (conjGL A : MatQ 16) M = actMat 1 M
    have hinv : ((A⁻¹ : GLQ 4) : MatQ 4) = c⁻¹.1 • (1 : MatQ 4) := by
      have : ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 := by
        change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl
      rw [hc, Matrix.mul_smul, mul_one] at this
      calc ((A⁻¹ : GLQ 4) : MatQ 4) = c⁻¹.1 • (c.1 • ((A⁻¹ : GLQ 4) : MatQ 4)) := by
            rw [smul_smul, Units.inv_mul, one_smul]
        _ = c⁻¹.1 • 1 := by rw [this]
    rw [actMat_conjGL, actMat_one, hc, hinv]
    simp [smul_smul]

noncomputable def scalarGL4 (c : Qbarˣ) : GLQ 4 where
  val := c.1 • (1 : MatQ 4)
  inv := c⁻¹.1 • (1 : MatQ 4)
  val_inv := by simp [smul_smul]
  inv_val := by simp [smul_smul]

noncomputable def diagGL4 (d : Fin 4 → Qbarˣ) : GLQ 4 where
  val := Matrix.diagonal fun i => (d i).1
  inv := Matrix.diagonal fun i => (d i)⁻¹.1
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

noncomputable def transv (i j : Fin 4) (hij : i ≠ j) (c : Qbar) : GLQ 4 where
  val := 1 + c • eMat i j
  inv := 1 + (-c) • eMat i j
  val_inv := by
    have h0 : eMat i j * eMat i j = 0 := by rw [eMat_mul, if_neg hij.symm]
    rw [add_mul, mul_add, mul_add, mul_one, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      h0, smul_zero, smul_zero, add_zero, neg_smul, neg_add_cancel_right]
  inv_val := by
    have h0 : eMat i j * eMat i j = 0 := by rw [eMat_mul, if_neg hij.symm]
    rw [add_mul, mul_add, mul_add, mul_one, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      h0, smul_zero, smul_zero, add_zero, neg_smul, add_neg_cancel_right]

lemma transv_comm (i l j : Fin 4) (hil : i ≠ l) (hlj : l ≠ j) (hij : i ≠ j) (x y : Qbar) :
    transv i l hil x * transv l j hlj y * (transv i l hil x)⁻¹ * (transv l j hlj y)⁻¹ =
      transv i j hij (x * y) := by
  apply Units.ext
  change (1 + x • eMat i l) * (1 + y • eMat l j) *
      (1 + (-x) • eMat i l) * (1 + (-y) • eMat l j) = 1 + (x * y) • eMat i j
  have h1 : eMat i l * eMat l j = eMat i j := by rw [eMat_mul, if_pos rfl]
  have h2 : eMat l j * eMat i l = 0 := by rw [eMat_mul, if_neg hij.symm]
  have h3 : eMat i l * eMat i l = 0 := by rw [eMat_mul, if_neg hil.symm]
  have h4 : eMat l j * eMat l j = 0 := by rw [eMat_mul, if_neg hlj.symm]
  have h5 : eMat i j * eMat i l = 0 := by rw [eMat_mul, if_neg hij.symm]
  have h6 : eMat i j * eMat l j = 0 := by rw [eMat_mul, if_neg hlj.symm]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h1, h2, h3, h4, h5, h6, smul_zero, add_zero]
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma comm_with_transv_eq_one {A : GLQ 4} {i j : Fin 4} (hij : i ≠ j)
    (h : conjGL A * conjGL (transv i j hij 1) = conjGL (transv i j hij 1) * conjGL A) :
    (A : MatQ 4) * eMat i j = eMat i j * (A : MatQ 4) := by
  have h1 : conjGL (A * transv i j hij 1 * A⁻¹ * (transv i j hij 1)⁻¹) = 1 := by
    simp only [map_mul, map_inv, h, mul_inv_cancel_right, mul_inv_cancel]
  rcases (conjGL_eq_one_iff _).mp h1 with ⟨c, hc⟩
  have heq : (A : MatQ 4) * (1 + eMat i j) * ((A⁻¹ : GLQ 4) : MatQ 4) =
      c.1 • (1 + eMat i j) := by
    have : ((A * transv i j hij 1 * A⁻¹ * (transv i j hij 1)⁻¹ : GLQ 4) : MatQ 4) *
        (transv i j hij 1 : MatQ 4) = (c.1 • (1 : MatQ 4)) * (transv i j hij 1 : MatQ 4) := by
      rw [hc]
    rw [show ((A * transv i j hij 1 * A⁻¹ * (transv i j hij 1)⁻¹ : GLQ 4) : MatQ 4) *
        (transv i j hij 1 : MatQ 4) =
        ((A * transv i j hij 1 * A⁻¹ : GLQ 4) : MatQ 4) from by
          change ((A * transv i j hij 1 * A⁻¹ * (transv i j hij 1)⁻¹ *
            transv i j hij 1 : GLQ 4) : MatQ 4) = _; rw [inv_mul_cancel_right]] at this
    simpa [transv, Matrix.smul_mul] using this
  have htr := congr_arg Matrix.trace heq
  have htrE : (eMat i j).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, eMat_apply, hij]
  have htrL : ((A : MatQ 4) * (1 + eMat i j) * ((A⁻¹ : GLQ 4) : MatQ 4)).trace = 4 := by
    rw [Matrix.trace_mul_cycle,
      show ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 from by
        change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl,
      one_mul, Matrix.trace_add, htrE, add_zero, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htrR : (c.1 • (1 + eMat i j)).trace = c.1 * 4 := by
    rw [Matrix.trace_smul, Matrix.trace_add, htrE, add_zero, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    norm_num
  rw [htrL, htrR] at htr
  have hc1 : c.1 = 1 := mul_right_cancel₀ (by norm_num : (4 : Qbar) ≠ 0) (by simpa using htr.symm)
  rw [hc1, one_smul] at heq
  have hmul : (A : MatQ 4) * (1 + eMat i j) = (1 + eMat i j) * (A : MatQ 4) := by
    calc (A : MatQ 4) * (1 + eMat i j)
        = (A : MatQ 4) * (1 + eMat i j) * ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) := by
          rw [mul_assoc, show ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 from by
            change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl, mul_one]
      _ = (1 + eMat i j) * (A : MatQ 4) := by rw [heq]
  simpa [mul_add, add_mul] using hmul

lemma pgl4_center_trivial :
    ∀ z ∈ pgl4.carrier, (∀ g ∈ pgl4.carrier, g * z = z * g) → z = 1 := by
  intro z hz hcomm
  rcases (mem_pgl4_iff z).mp hz with ⟨A, rfl⟩
  have hE : ∀ i j : Fin 4, i ≠ j → (A : MatQ 4) * eMat i j = eMat i j * (A : MatQ 4) :=
    fun i j hij => comm_with_transv_eq_one hij
      (hcomm _ ((mem_pgl4_iff _).mpr ⟨transv i j hij 1, rfl⟩)).symm
  have h01 : (0 : Fin 4) ≠ 1 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
  have hscalar : (A : MatQ 4) = (A : MatQ 4) 0 0 • (1 : MatQ 4) := by
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.smul_apply, Matrix.one_apply, reduceIte, smul_eq_mul, mul_one]
      by_cases hr0 : r = 0
      · subst hr0; rfl
      · have h := congr_fun (congr_fun (hE 0 r (Ne.symm hr0)) 0) r
        simp [Matrix.mul_apply, eMat_apply] at h; exact h.symm
    · simp only [Matrix.smul_apply, Matrix.one_apply, if_neg hrs, smul_eq_mul, mul_zero]
      have h := congr_fun (congr_fun (hE s r (Ne.symm hrs)) r) r
      simp [Matrix.mul_apply, eMat_apply, hrs] at h; exact h
  have hc : (A : MatQ 4) 0 0 ≠ 0 := fun h0 =>
    eval_detPoly_ne_zero A (by rw [eval_detPoly_mat, hscalar, h0, zero_smul, Matrix.det_zero])
  have _ := h01
  exact (conjGL_eq_one_iff A).mpr ⟨Units.mk0 _ hc, hscalar⟩

/-- Extend two linearly independent vectors `v, w ∈ ℚ̄⁴` to the first two columns of `P ∈ GL_4`. -/
lemma exists_gl4_col01 (v w : Fin 4 → Qbar) (hli : LinearIndependent Qbar ![v, w]) :
    ∃ P : GLQ 4, (∀ r, (P : MatQ 4) r 0 = v r) ∧ (∀ r, (P : MatQ 4) r 1 = w r) := by
  have hex_not : ∀ {m : ℕ} (f : Fin m → Fin 4 → Qbar), m < 4 →
      ∃ u : Fin 4 → Qbar, u ∉ Submodule.span Qbar (Set.range f) := fun {m} f hm => by
    classical
    have hne : Submodule.span Qbar (Set.range f) ≠ ⊤ := fun htop => by
      have hle : Module.finrank Qbar (Fin 4 → Qbar) ≤ m := by
        rw [← finrank_top, ← htop]
        exact (finrank_span_le_card (Set.range f)).trans
          ((Set.toFinset_range f ▸ Finset.card_image_le).trans (by simp))
      rw [Module.finrank_pi, Fintype.card_fin] at hle; omega
    by_contra hall; push Not at hall
    exact hne (eq_top_iff.mpr fun u _ => hall u)
  rcases hex_not ![v, w] (by norm_num) with ⟨u₂, hu₂⟩
  rcases hex_not ![v, w, u₂] (by norm_num) with ⟨u₃, hu₃⟩
  let cols : Fin 4 → Fin 4 → Qbar := ![v, w, u₂, u₃]
  have hcli : LinearIndependent Qbar cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v + c 1 • w + c 2 • u₂ + c 3 • u₃ = 0 := by
      simpa [cols, Fin.sum_univ_four, add_assoc] using hc
    have hc3 : c 3 = 0 := by
      by_contra h3
      have hmem : u₃ = (-(c 3)⁻¹ * c 0) • v + (-(c 3)⁻¹ * c 1) • w + (-(c 3)⁻¹ * c 2) • u₂ := by
        ext r
        have hr := congr_fun hsum r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
        field_simp [h3]; linear_combination hr
      refine hu₃ (hmem ▸ Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
    rw [hc3, zero_smul, add_zero] at hsum
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hmem : u₂ = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • w := by
        ext r
        have hr := congr_fun hsum r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
        field_simp [h2]; linear_combination hr
      refine hu₂ (hmem ▸ Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    rw [hc2, zero_smul, add_zero] at hsum
    have h01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] (by simpa [Fin.sum_univ_two])
    have hc0 : c 0 = 0 := h01 0
    have hc1 : c 1 = 0 := h01 1
    intro k; fin_cases k <;> assumption
  let M : MatQ 4 := Matrix.of fun r j => cols j r
  have hdet : M.det ≠ 0 := fun hd => by
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hd with ⟨c, hcne, hMc⟩
    refine hcne (funext (Fintype.linearIndependent_iff.mp hcli c ?_))
    ext r
    simpa [M, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using congr_fun hMc r
  exact ⟨Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hdet),
    fun _ => rfl, fun _ => rfl⟩

/-- Any normal subgroup of `GL_4(ℚ̄)` containing the scalars and a non-scalar matrix contains
every elementary transvection `transv r s hrs d`. -/
lemma normal_gl4_exists_col0 (N : Subgroup (GLQ 4))
    (hnorm : ∀ g u : GLQ 4, u ∈ N → g * u * g⁻¹ ∈ N)
    (A : GLQ 4) (hAN : A ∈ N) (hnsc : ¬ ∃ c : Qbarˣ, (A : MatQ 4) = c.1 • (1 : MatQ 4)) :
    ∃ A₁ ∈ N, ∀ r : Fin 4, (A₁ : MatQ 4) r 0 = if r = 1 then 1 else 0 := by
  -- Step 1: find `v : Fin 4 → Qbar` with `v` and `A.mulVec v` linearly independent.
  have hex_v : ∃ v : Fin 4 → Qbar, LinearIndependent Qbar ![v, (A : MatQ 4).mulVec v] := by
    let std : Fin 4 → Fin 4 → Qbar := fun i j => if j = i then 1 else 0
    by_cases hdiag : ∀ i : Fin 4, (A : MatQ 4).mulVec (std i) = (A : MatQ 4) i i • std i
    · have hmat : (A : MatQ 4) = Matrix.diagonal fun i => (A : MatQ 4) i i := by
        ext r i
        have := congr_fun (hdiag i) r
        simp only [Matrix.mulVec, dotProduct, std, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, reduceIte, Pi.smul_apply, smul_eq_mul] at this
        rw [Matrix.diagonal_apply]
        by_cases h : r = i <;> simp_all
      have hne_d : ∃ i : Fin 4, (A : MatQ 4) i i ≠ (A : MatQ 4) 0 0 := by
        by_contra hall; push Not at hall
        let a0 : Qbar := (A : MatQ 4) 0 0
        have hc : a0 ≠ 0 := fun h0 =>
          eval_detPoly_ne_zero A (by
            rw [eval_detPoly_mat, hmat, Matrix.det_diagonal]
            exact Finset.prod_eq_zero (Finset.mem_univ 0) h0)
        refine hnsc ⟨Units.mk0 a0 hc, ?_⟩
        ext r s
        have hArs : (A : MatQ 4) r s = Matrix.diagonal (fun i => (A : MatQ 4) i i) r s := by
          rw [← hmat]
        rw [hArs]
        by_cases hrs : r = s
        · subst hrs; simp [a0, hall r]
        · simp [hrs]
      rcases hne_d with ⟨i, hi⟩
      have hi0 : i ≠ 0 := fun h => hi (h ▸ rfl)
      refine ⟨std 0 + std i, Fintype.linearIndependent_iff.mpr fun c hc => ?_⟩
      have hmv : (A : MatQ 4).mulVec (std 0 + std i) =
          (A : MatQ 4) 0 0 • std 0 + (A : MatQ 4) i i • std i := by
        rw [Matrix.mulVec_add, hdiag 0, hdiag i]
      have h0 : c 0 + c 1 * (A : MatQ 4) 0 0 = 0 := by
        simpa [Fin.sum_univ_two, hmv, std, hi0.symm] using congr_fun hc 0
      have h1 : c 0 + c 1 * (A : MatQ 4) i i = 0 := by
        simpa [Fin.sum_univ_two, hmv, std, hi0] using congr_fun hc i
      have hc1 : c 1 = 0 := by
        have : c 1 * ((A : MatQ 4) i i - (A : MatQ 4) 0 0) = 0 := by linear_combination h1 - h0
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hi)
      have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at h0; exact h0
      intro k; fin_cases k <;> assumption
    · push Not at hdiag
      rcases hdiag with ⟨i, hi⟩
      have hne_off : ∃ r : Fin 4, r ≠ i ∧ (A : MatQ 4) r i ≠ 0 := by
        by_contra hall; push Not at hall
        refine hi (funext fun r => ?_)
        simp only [Matrix.mulVec, dotProduct, std, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, reduceIte, Pi.smul_apply, smul_eq_mul]
        by_cases hri : r = i
        · subst hri; simp
        · simp [hri, hall r hri]
      rcases hne_off with ⟨r, hri, hAri⟩
      refine ⟨std i, Fintype.linearIndependent_iff.mpr fun c hc => ?_⟩
      have hr : c 1 * (A : MatQ 4) r i = 0 := by
        simpa [Fin.sum_univ_two, std, Matrix.mulVec, dotProduct, hri] using congr_fun hc r
      have hii : c 0 + c 1 * (A : MatQ 4) i i = 0 := by
        simpa [Fin.sum_univ_two, std, Matrix.mulVec, dotProduct] using congr_fun hc i
      have hc1 : c 1 = 0 := (mul_eq_zero.mp hr).resolve_right hAri
      have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at hii; exact hii
      intro k; fin_cases k <;> assumption
  rcases hex_v with ⟨v, hli⟩
  rcases exists_gl4_col01 v ((A : MatQ 4).mulVec v) hli with ⟨P, hP0, hP1⟩
  let A₁ : GLQ 4 := P⁻¹ * A * P
  have hA₁N : A₁ ∈ N := by
    simpa [A₁, mul_assoc] using hnorm P⁻¹ A hAN
  have hA₁_col0 : ∀ r : Fin 4, (A₁ : MatQ 4) r 0 = if r = 1 then 1 else 0 := by
    have hmul : (P : MatQ 4) * (A₁ : MatQ 4) = (A : MatQ 4) * (P : MatQ 4) := by
      change (P * (P⁻¹ * A * P) : GLQ 4).1 = (A * P : GLQ 4).1
      simp [← mul_assoc]
    have hcol : ∀ r, ((P : MatQ 4) * (A₁ : MatQ 4)) r 0 = (P : MatQ 4) r 1 := fun r => by
      rw [hmul, hP1 r]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hP0]
    let B : MatQ 4 := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
    have hcol' : ∀ r, ((P : MatQ 4) * ((A₁ : MatQ 4) - eMat 1 0)) r 0 = 0 := fun r => by
      rw [mul_sub, Matrix.sub_apply, hcol r]
      simp [Matrix.mul_apply, eMat_apply]
    have _ := B
    intro r
    have hinv : (A₁ : MatQ 4) - eMat 1 0 =
        ((P⁻¹ : GLQ 4) : MatQ 4) * ((P : MatQ 4) * ((A₁ : MatQ 4) - eMat 1 0)) := by
      rw [← mul_assoc, show ((P⁻¹ : GLQ 4) : MatQ 4) * (P : MatQ 4) = 1 from by
        change (P⁻¹ * P : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl, one_mul]
    have h0 := congr_fun (congr_fun hinv r) 0
    simp only [Matrix.sub_apply, eMat_apply, and_true, Matrix.mul_apply, hcol', mul_zero,
      Finset.sum_const_zero, sub_eq_zero] at h0
    exact h0
  exact ⟨A₁, hA₁N, hA₁_col0⟩

lemma comm_eigvec_transv (C : GLQ 4) (α : Qbar)
    (hC1 : ∀ r : Fin 4, (C : MatQ 4) r 1 = if r = 1 then α else 0)
    (hCi1 : ∀ r : Fin 4, ((C⁻¹ : GLQ 4) : MatQ 4) r 1 = if r = 1 then α⁻¹ else 0)
    (j : Fin 4) (hj1 : j ≠ 1) :
    ((C * transv 1 j hj1.symm 1 * C⁻¹ * (transv 1 j hj1.symm 1)⁻¹ : GLQ 4) : MatQ 4) =
      1 + Matrix.of (fun r t => if r = 1 then
        α * ((C⁻¹ : GLQ 4) : MatQ 4) j t - (if t = j then 1 else 0) else 0) := by
  have hCC : (C : MatQ 4) * ((C⁻¹ : GLQ 4) : MatQ 4) = 1 := by
    change (C * C⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl
  let M : MatQ 4 := Matrix.of fun r t => if r = 1 then α * ((C⁻¹ : GLQ 4) : MatQ 4) j t else 0
  have hM : (C : MatQ 4) * eMat 1 j * ((C⁻¹ : GLQ 4) : MatQ 4) = M := by
    ext r t
    have hCE : ∀ a b : Fin 4, ((C : MatQ 4) * eMat 1 j) a b =
        if a = 1 ∧ b = j then α else 0 := fun a b => by
      rw [Matrix.mul_apply, Finset.sum_eq_single 1
        (fun k _ hk => by simp [eMat_apply, hk]) (by simp)]
      simp only [hC1 a, eMat_apply, true_and]
      by_cases ha : a = 1 <;> by_cases hb : b = j <;> simp [ha, hb]
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun k _ hk => by rw [hCE r k, if_neg (fun h => hk h.2), zero_mul]) (by simp), hCE r j]
    by_cases hr : r = 1 <;> simp [M, hr]
  have hkill : M * eMat 1 j = 0 := by
    ext r t; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 1
    · subst hk; simp only [M, of_apply, hCi1 j, if_neg hj1, mul_zero, ite_self, zero_mul]
    · simp [eMat_apply, hk]
  change (C : MatQ 4) * (1 + (1 : Qbar) • eMat 1 j) * ((C⁻¹ : GLQ 4) : MatQ 4) *
    (1 + (-(1 : Qbar)) • eMat 1 j) = _
  have hL : (C : MatQ 4) * (1 + (1 : Qbar) • eMat 1 j) * ((C⁻¹ : GLQ 4) : MatQ 4) = 1 + M := by
    rw [one_smul, mul_add, add_mul, mul_one, hCC, hM]
  rw [hL, neg_smul, one_smul, add_mul, mul_add, mul_add, mul_one, mul_one, one_mul, mul_neg,
    hkill, neg_zero, add_zero]
  ext r t; simp only [M, Matrix.add_apply, Matrix.neg_apply, of_apply, eMat_apply]
  by_cases hr : r = 1
  · subst hr; simp only [reduceIte, true_and, sub_eq_add_neg]; ring
  · have hne : ¬ (r = 1 ∧ t = j) := fun h => hr h.1
    rw [if_neg hr, if_neg hne, if_neg hr, neg_zero, add_zero, add_zero]

lemma normal_gl4_exists_row1 (N : Subgroup (GLQ 4))
    (hnorm : ∀ g u : GLQ 4, u ∈ N → g * u * g⁻¹ ∈ N)
    (hscal : ∀ c : Qbarˣ, scalarGL4 c ∈ N)
    (A : GLQ 4) (hAN : A ∈ N) (hnsc : ¬ ∃ c : Qbarˣ, (A : MatQ 4) = c.1 • (1 : MatQ 4)) :
    ∃ (T₀ : GLQ 4) (w : Fin 4 → Qbar) (j₀ : Fin 4),
      T₀ ∈ N ∧ w 1 = 0 ∧ j₀ ≠ 1 ∧ w j₀ ≠ 0 ∧
      (T₀ : MatQ 4) = 1 + Matrix.of (fun r s => if r = 1 then w s else 0) := by
  have hcommN : ∀ u ∈ N, ∀ g : GLQ 4, u * g * u⁻¹ * g⁻¹ ∈ N := fun u hu g => by
    have hg : g * u⁻¹ * g⁻¹ ∈ N := hnorm g u⁻¹ (N.inv_mem hu)
    simpa [mul_assoc] using N.mul_mem hu hg
  rcases normal_gl4_exists_col0 N hnorm A hAN hnsc with ⟨A₁, hA₁N, hA₁_col0⟩
  have h02 : (0 : Fin 4) ≠ 2 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
  let C : GLQ 4 := A₁ * transv 0 2 h02 1 * A₁⁻¹ * (transv 0 2 h02 1)⁻¹
  have hCN : C ∈ N := hcommN A₁ hA₁N (transv 0 2 h02 1)
  have hC_nsc : ¬ ∃ c : Qbarˣ, (C : MatQ 4) = c.1 • (1 : MatQ 4) := by
    intro hsc
    have h1 : conjGL C = 1 := (conjGL_eq_one_iff C).mpr hsc
    have hcomm : conjGL A₁ * conjGL (transv 0 2 h02 1) =
        conjGL (transv 0 2 h02 1) * conjGL A₁ := by
      simp only [C, map_mul, map_inv] at h1
      calc conjGL A₁ * conjGL (transv 0 2 h02 1)
          = (conjGL A₁ * conjGL (transv 0 2 h02 1) * (conjGL A₁)⁻¹ *
              (conjGL (transv 0 2 h02 1))⁻¹) *
              (conjGL (transv 0 2 h02 1) * conjGL A₁) := by group
        _ = conjGL (transv 0 2 h02 1) * conjGL A₁ := by rw [h1, one_mul]
    have hE := congr_fun (congr_fun (comm_with_transv_eq_one h02 hcomm) 1) 2
    simp only [Matrix.mul_apply, eMat_apply, Fin.sum_univ_four, hA₁_col0] at hE
    simp [show (1 : Fin 4) ≠ 0 from fun h => absurd (congr_arg Fin.val h) (by norm_num),
      show (1 : Fin 4) ≠ 2 from fun h => absurd (congr_arg Fin.val h) (by norm_num)] at hE
  let α : Qbar := 1 + ((A₁⁻¹ : GLQ 4) : MatQ 4) 2 1
  have hC_col1 : ∀ r : Fin 4, (C : MatQ 4) r 1 = if r = 1 then α else 0 := by
    intro r
    have hprod : (C : MatQ 4) =
        (1 + (A₁ : MatQ 4) * eMat 0 2 * ((A₁⁻¹ : GLQ 4) : MatQ 4)) * (1 - eMat 0 2) := by
      change (A₁ : MatQ 4) * (1 + (1 : Qbar) • eMat 0 2) * ((A₁⁻¹ : GLQ 4) : MatQ 4) *
        (1 + (-(1 : Qbar)) • eMat 0 2) = _
      have hAA : (A₁ : MatQ 4) * ((A₁⁻¹ : GLQ 4) : MatQ 4) = 1 := by
        change (A₁ * A₁⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl
      rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, mul_add, add_mul, mul_one, hAA]
    have hcol : ∀ k, (1 - eMat 0 2 : MatQ 4) k 1 = if k = 1 then 1 else 0 := fun k => by
      simp only [Matrix.sub_apply, Matrix.one_apply, eMat_apply]
      have h12 : (1 : Fin 4) ≠ 2 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
      simp [h12]
    rw [hprod, Matrix.mul_apply]
    simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte,
      Matrix.add_apply, Matrix.one_apply]
    have hent : ((A₁ : MatQ 4) * eMat 0 2 * ((A₁⁻¹ : GLQ 4) : MatQ 4)) r 1 =
        (if r = 1 then 1 else 0) * ((A₁⁻¹ : GLQ 4) : MatQ 4) 2 1 := by
      simp only [Matrix.mul_apply, eMat_apply, Fin.sum_univ_four, hA₁_col0]
      simp
    rw [hent]
    by_cases hr : r = 1 <;> simp [hr, α]
  have hα : α ≠ 0 := fun h0 => by
    have : ∀ r, (C : MatQ 4) r 1 = 0 := fun r => by simp [hC_col1 r, h0]
    have h1 := congr_fun (congr_fun (show ((C⁻¹ : GLQ 4) : MatQ 4) * (C : MatQ 4) = 1 from by
      change (C⁻¹ * C : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl) 1) 1
    simp [Matrix.mul_apply, this] at h1
  have hCinv_col1 : ∀ r : Fin 4, ((C⁻¹ : GLQ 4) : MatQ 4) r 1 = if r = 1 then α⁻¹ else 0 := by
    intro r
    have h1 := congr_fun (congr_fun (show ((C⁻¹ : GLQ 4) : MatQ 4) * (C : MatQ 4) = 1 from by
      change (C⁻¹ * C : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl) r) 1
    simp only [Matrix.mul_apply, hC_col1, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, reduceIte, Matrix.one_apply] at h1
    by_cases hr : r = 1
    · subst hr; rw [if_pos rfl] at h1 ⊢; exact eq_inv_of_mul_eq_one_left h1
    · rw [if_neg hr] at h1 ⊢; exact (mul_eq_zero.mp h1).resolve_right hα
  -- Step 3: get `T₀ ∈ N` of the form `1 + e_1 wᵀ` with `w 1 = 0` and some `w j₀ ≠ 0` (`j₀ ≠ 1`).
  have hex_T : ∃ (T₀ : GLQ 4) (w : Fin 4 → Qbar) (j₀ : Fin 4),
      T₀ ∈ N ∧ w 1 = 0 ∧ j₀ ≠ 1 ∧ w j₀ ≠ 0 ∧
      (T₀ : MatQ 4) = 1 + Matrix.of (fun r s => if r = 1 then w s else 0) := by
    by_cases hex_j : ∃ (j : Fin 4) (_ : j ≠ 1) (s : Fin 4),
        α * ((C⁻¹ : GLQ 4) : MatQ 4) j s - (if s = j then 1 else 0) ≠ 0
    · rcases hex_j with ⟨j, hj1, s, hne_w⟩
      let w : Fin 4 → Qbar := fun t => α * ((C⁻¹ : GLQ 4) : MatQ 4) j t - (if t = j then 1 else 0)
      have hw1 : w 1 = 0 := by
        simp only [w, hCinv_col1 j, if_neg hj1, if_neg hj1.symm, mul_zero, sub_self]
      have hs1 : s ≠ 1 := fun hs => hne_w (hs ▸ hw1)
      let F : GLQ 4 := C * transv 1 j hj1.symm 1 * C⁻¹ * (transv 1 j hj1.symm 1)⁻¹
      exact ⟨F, w, s, hcommN C hCN _, hw1, hs1, hne_w,
        comm_eigvec_transv C α hC_col1 hCinv_col1 j hj1⟩
    · push Not at hex_j
      let T₀ : GLQ 4 := scalarGL4 (Units.mk0 α hα) * C⁻¹
      have hT₀N : T₀ ∈ N := N.mul_mem (hscal _) (N.inv_mem hCN)
      let w : Fin 4 → Qbar := fun t => α * ((C⁻¹ : GLQ 4) : MatQ 4) 1 t - (if t = 1 then 1 else 0)
      have hw1 : w 1 = 0 := by simp only [w, hCinv_col1 1, reduceIte, mul_inv_cancel₀ hα, sub_self]
      have hT₀_eq : (T₀ : MatQ 4) = 1 + Matrix.of (fun r t => if r = 1 then w t else 0) := by
        ext r t
        change (α • (1 : MatQ 4) * ((C⁻¹ : GLQ 4) : MatQ 4)) r t = _
        rw [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
          Matrix.one_apply, of_apply]
        by_cases hr : r = 1
        · subst hr; simp only [w, reduceIte]; by_cases ht : t = 1 <;> simp [ht, eq_comm]
        · rw [if_neg hr, add_zero]
          have := sub_eq_zero.mp (hex_j r hr t)
          rw [this]; simp [eq_comm]
      have hex_s : ∃ s : Fin 4, w s ≠ 0 := by
        by_contra hall; push Not at hall
        have hT1 : (T₀ : MatQ 4) = 1 := by
          rw [hT₀_eq]; ext r t; simp [hall t]
        have hCsc : (C : MatQ 4) = α • (1 : MatQ 4) := by
          have : (scalarGL4 (Units.mk0 α hα) : MatQ 4) = (T₀ : MatQ 4) * (C : MatQ 4) := by
            change (scalarGL4 (Units.mk0 α hα) : MatQ 4) =
              (scalarGL4 (Units.mk0 α hα) * C⁻¹ * C : GLQ 4).1
            rw [inv_mul_cancel_right]
          rw [hT1, one_mul] at this; exact this.symm
        exact hC_nsc ⟨Units.mk0 α hα, hCsc⟩
      rcases hex_s with ⟨s, hws⟩
      exact ⟨T₀, w, s, hT₀N, hw1, fun hs => hws (hs ▸ hw1), hws, hT₀_eq⟩
  exact hex_T

lemma normal_gl4_contains_transv (N : Subgroup (GLQ 4))
    (hnorm : ∀ g u : GLQ 4, u ∈ N → g * u * g⁻¹ ∈ N)
    (hscal : ∀ c : Qbarˣ, scalarGL4 c ∈ N)
    (A : GLQ 4) (hAN : A ∈ N) (hnsc : ¬ ∃ c : Qbarˣ, (A : MatQ 4) = c.1 • (1 : MatQ 4)) :
    ∀ (r s : Fin 4) (hrs : r ≠ s) (d : Qbar), transv r s hrs d ∈ N := by
  have hcommN : ∀ u ∈ N, ∀ g : GLQ 4, u * g * u⁻¹ * g⁻¹ ∈ N := fun u hu g => by
    have hg : g * u⁻¹ * g⁻¹ ∈ N := hnorm g u⁻¹ (N.inv_mem hu)
    simpa [mul_assoc] using N.mul_mem hu hg
  rcases normal_gl4_exists_row1 N hnorm hscal A hAN hnsc with
    ⟨T₀, w, j₀, hT₀N, hw1, hj₀1, hwj₀, hT₀_eq⟩
  have hfin_ne : ∀ {x y : Fin 4}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congr_arg Fin.val e)
  have hex_k : ∃ k₀ : Fin 4, k₀ ≠ 1 ∧ k₀ ≠ j₀ := by
    fin_cases j₀
    · exact ⟨2, hfin_ne (by norm_num), hfin_ne (by norm_num)⟩
    · exact absurd rfl hj₀1
    · exact ⟨0, hfin_ne (by norm_num), hfin_ne (by norm_num)⟩
    · exact ⟨0, hfin_ne (by norm_num), hfin_ne (by norm_num)⟩
  rcases hex_k with ⟨k₀, hk₀1, hk₀j⟩
  have h1transv : transv 1 k₀ hk₀1.symm (w j₀) ∈ N := by
    have heq : T₀ * transv j₀ k₀ hk₀j.symm 1 * T₀⁻¹ * (transv j₀ k₀ hk₀j.symm 1)⁻¹ =
        transv 1 k₀ hk₀1.symm (w j₀) := by
      apply Units.ext
      let R : MatQ 4 := Matrix.of fun r s => if r = 1 then w s else 0
      have hR2 : R * R = 0 := by
        ext r s; simp only [R, Matrix.mul_apply, of_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t = 1
        · subst ht; simp [hw1]
        · simp [ht]
      have hTinv : ((T₀⁻¹ : GLQ 4) : MatQ 4) = 1 - R := by
        have hmul : (T₀ : MatQ 4) * (1 - R) = 1 := by
          rw [hT₀_eq]; change (1 + R) * (1 - R) = 1
          rw [add_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one, hR2, sub_zero, sub_add_cancel]
        calc ((T₀⁻¹ : GLQ 4) : MatQ 4) = ((T₀⁻¹ : GLQ 4) : MatQ 4) * ((T₀ : MatQ 4) * (1 - R)) :=
              by rw [hmul, mul_one]
          _ = 1 - R := by
              rw [← mul_assoc, show ((T₀⁻¹ : GLQ 4) : MatQ 4) * (T₀ : MatQ 4) = 1 from by
                change (T₀⁻¹ * T₀ : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl, one_mul]
      have hRE : R * eMat j₀ k₀ = w j₀ • eMat 1 k₀ := by
        ext r s; simp only [R, Matrix.mul_apply, of_apply, eMat_apply, Matrix.smul_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hr : r = 1 <;> by_cases hs : s = k₀ <;> simp [hr, hs]
      have hER : eMat j₀ k₀ * R = 0 := by
        ext r s; simp [R, Matrix.mul_apply, eMat_apply, hk₀1.symm]
      have hEE : eMat 1 k₀ * R = 0 := by
        ext r s; simp [R, Matrix.mul_apply, eMat_apply, hk₀1.symm]
      have hE2 : eMat j₀ k₀ * eMat j₀ k₀ = 0 := by rw [eMat_mul, if_neg hk₀j]
      have hE1j : eMat 1 k₀ * eMat j₀ k₀ = 0 := by rw [eMat_mul, if_neg hk₀j]
      change (T₀ : MatQ 4) * (1 + (1 : Qbar) • eMat j₀ k₀) * ((T₀⁻¹ : GLQ 4) : MatQ 4) *
        (1 + (-(1 : Qbar)) • eMat j₀ k₀) = 1 + w j₀ • eMat 1 k₀
      rw [hT₀_eq, hTinv]
      change (1 + R) * (1 + (1 : Qbar) • eMat j₀ k₀) * (1 - R) *
        (1 + (-(1 : Qbar)) • eMat j₀ k₀) = 1 + w j₀ • eMat 1 k₀
      simp only [one_smul, neg_smul, sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
        mul_neg, neg_mul, Matrix.smul_mul, hR2, hRE, hER, hEE, hE2, hE1j,
        smul_zero, add_zero]
      abel
    rw [← heq]; exact hcommN T₀ hT₀N _
  -- Step 5: propagate from `(1, k₀)` to all `(r, s)` with `r ≠ s`.
  have hstepR : ∀ {a b : Fin 4} (hab : a ≠ b) {c : Qbar}, c ≠ 0 → transv a b hab c ∈ N →
      ∀ (j : Fin 4) (haj : a ≠ j), j ≠ b → ∀ d : Qbar, transv a j haj d ∈ N := by
    intro a b hab c hc hmem j haj hjb d
    have := transv_comm a b j hab hjb.symm haj c (c⁻¹ * d)
    rw [mul_inv_cancel_left₀ hc] at this
    rw [← this]; exact hcommN _ hmem _
  have hstepL : ∀ {a b : Fin 4} (hab : a ≠ b) {c : Qbar}, c ≠ 0 → transv a b hab c ∈ N →
      ∀ (i : Fin 4) (hib : i ≠ b), i ≠ a → ∀ d : Qbar, transv i b hib d ∈ N := by
    intro a b hab c hc hmem i hib hia d
    have hcomm := transv_comm i a b hia hab hib (d * c⁻¹) c
    rw [inv_mul_cancel_right₀ hc] at hcomm
    rw [← hcomm]
    have hg : transv i a hia (d * c⁻¹) * transv a b hab c * (transv i a hia (d * c⁻¹))⁻¹ ∈ N :=
      hnorm _ _ hmem
    simpa [mul_assoc] using N.mul_mem hg (N.inv_mem hmem)
  have hex_other : ∀ x y z : Fin 4, ∃ l : Fin 4, l ≠ x ∧ l ≠ y ∧ l ≠ z := by
    intro x y z
    have hlt : ({x, y, z} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      calc ({x, y, z} : Finset (Fin 4)).card
          ≤ ({y, z} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({z} : Finset (Fin 4)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
        _ < 4 := by norm_num
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨l, _, hl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact ⟨l, hl.1, hl.2.1, hl.2.2⟩
  intro r s hrs d
  have h1all : ∀ (j : Fin 4) (h1j : (1 : Fin 4) ≠ j) (x : Qbar), transv 1 j h1j x ∈ N := by
    intro j h1j x
    by_cases hjk : j = k₀
    · subst hjk
      rcases hex_other 1 j j with ⟨l, hl1, hlj, _⟩
      have h1l := hstepR hk₀1.symm hwj₀ h1transv l hl1.symm hlj 1
      exact hstepR hl1.symm one_ne_zero h1l j h1j hlj.symm x
    · exact hstepR hk₀1.symm hwj₀ h1transv j h1j hjk x
  by_cases hr1 : r = 1
  · subst hr1; exact h1all s hrs d
  · by_cases hs1 : s = 1
    · subst hs1
      rcases hex_other 1 r r with ⟨l, hl1, hlr, _⟩
      have h1l := h1all l hl1.symm 1
      have hrl := hstepL hl1.symm one_ne_zero h1l r hlr.symm hr1 1
      exact hstepR hlr.symm one_ne_zero hrl 1 hrs hl1.symm d
    · have h1s := h1all s (Ne.symm hs1) 1
      exact hstepL (Ne.symm hs1) one_ne_zero h1s r hrs hr1 d

lemma isSemisimpleAdjoint_pgl4 : IsSemisimpleAdjoint pgl4 := by
  have hconn : IsGLConnected pgl4.carrier := by
    have hrange : (pgl4.carrier : Set (GLQ 16)) = conjGL '' (Set.univ : Set (GLQ 4)) := by
      ext g; simp [mem_pgl4_iff, eq_comm]
    have hirr : IsGLIrred (pgl4.carrier : Set (GLQ 16)) := by
      rw [hrange]
      exact isGLIrred_image (isGLIrred_univ 4) conjGL fun _ hZ =>
        isGLZariskiClosed_preimage_conjGL hZ
    exact hirr.2
  have hne : pgl4.carrier ≠ ⊥ := by
    intro hbot
    let d : Fin 4 → Qbarˣ := ![Units.mk0 2 (by norm_num), 1, 1, 1]
    have hmem : conjGL (diagGL4 d) ∈ pgl4.carrier := (mem_pgl4_iff _).mpr ⟨_, rfl⟩
    rw [hbot, Subgroup.mem_bot, conjGL_eq_one_iff] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congr_fun (congr_fun hc 0) 0
    have h1 := congr_fun (congr_fun hc 1) 1
    simp [diagGL4, d] at h0 h1
    norm_num [← h1] at h0
  refine ⟨⟨hconn, hne, fun R _ _ hRnorm hRsolv => ?_⟩, pgl4_center_trivial⟩
  by_contra hRne
  have hex : ∃ g ∈ R, g ≠ (1 : GLQ 16) := by
    by_contra hall; push Not at hall
    exact hRne (eq_bot_iff.mpr fun g hg => hall g hg)
  rcases hex with ⟨g₀, hg₀R, hg₀1⟩
  rcases (mem_pgl4_iff g₀).mp (hRnorm.1 hg₀R) with ⟨A₀, rfl⟩
  let N : Subgroup (GLQ 4) := R.comap conjGL
  have hNnorm : ∀ g u : GLQ 4, u ∈ N → g * u * g⁻¹ ∈ N := fun g u hu => by
    change conjGL (g * u * g⁻¹) ∈ R
    rw [map_mul, map_mul, map_inv]
    exact hRnorm.2 _ ((mem_pgl4_iff _).mpr ⟨g, rfl⟩) _ hu
  have hNscal : ∀ c : Qbarˣ, scalarGL4 c ∈ N := fun c => by
    change conjGL (scalarGL4 c) ∈ R
    rw [(conjGL_eq_one_iff _).mpr ⟨c, rfl⟩]; exact R.one_mem
  have hallT : ∀ (r s : Fin 4) (hrs : r ≠ s), conjGL (transv r s hrs 1) ∈ R := fun r s hrs =>
    normal_gl4_contains_transv N hNnorm hNscal A₀ hg₀R
      (fun hsc => hg₀1 ((conjGL_eq_one_iff A₀).mpr hsc)) r s hrs 1
  have hder : ∀ (m : ℕ) (r s : Fin 4) (hrs : r ≠ s),
      (⟨conjGL (transv r s hrs 1), hallT r s hrs⟩ : R) ∈ derivedSeries R m := by
    intro m; induction m with
    | zero => intro _ _ _; exact Subgroup.mem_top _
    | succ m ih =>
      intro r s hrs
      have hex_l : ∃ l : Fin 4, l ≠ r ∧ l ≠ s := by
        have hlt : ({r, s} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card :=
          calc ({r, s} : Finset (Fin 4)).card ≤ ({s} : Finset (Fin 4)).card + 1 :=
                Finset.card_insert_le _ _
            _ = 2 := by simp
            _ < 4 := by norm_num
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨l, _, hl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        exact ⟨l, hl.1, hl.2⟩
      rcases hex_l with ⟨l, hlr, hls⟩
      let u : R := ⟨conjGL (transv r l hlr.symm 1), hallT r l hlr.symm⟩
      let v : R := ⟨conjGL (transv l s hls 1), hallT l s hls⟩
      have hcomm : u * v * u⁻¹ * v⁻¹ = ⟨conjGL (transv r s hrs 1), hallT r s hrs⟩ := by
        apply Subtype.ext
        change conjGL (transv r l hlr.symm 1) * conjGL (transv l s hls 1) *
          (conjGL (transv r l hlr.symm 1))⁻¹ * (conjGL (transv l s hls 1))⁻¹ = _
        simp only [← map_inv, ← map_mul]
        rw [transv_comm r l s hlr.symm hls hrs 1 1, mul_one]
      rw [← hcomm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (ih r l hlr.symm) (ih l s hls)
  rcases hRsolv with ⟨m, hm⟩
  have h01 : (0 : Fin 4) ≠ 1 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
  have hmem := hder m 0 1 h01
  rw [hm, Subgroup.mem_bot] at hmem
  have h1 : conjGL (transv 0 1 h01 1) = 1 := congr_arg Subtype.val hmem
  rcases (conjGL_eq_one_iff _).mp h1 with ⟨c, hc⟩
  have := congr_fun (congr_fun hc 0) 1
  simp [transv, eMat_apply] at this

/-- The Lie algebra of `pgl4` consists of `adMat Y` for traceless `Y ∈ sl_4(ℚ̄)`. -/
lemma mem_glLie_pgl4 (X : MatQ 16) (hX : X ∈ glLie pgl4.carrier) :
    ∃ Y : MatQ 4, Y.trace = 0 ∧ X = adMat Y := by
  have hder_e : ∀ c₁ d₁ c₂ d₂ : Fin 4,
      actMat X (eMat c₁ d₁ * eMat c₂ d₂) =
        actMat X (eMat c₁ d₁) * eMat c₂ d₂ + eMat c₁ d₁ * actMat X (eMat c₂ d₂) := by
    intro c₁ d₁ c₂ d₂; ext a b
    let p : Poly 16 := MvPolynomial.map (algebraMap ℚ Qbar) (pgl4MulPolyQ a b c₁ d₁ c₂ d₂)
    have hp : p ∈ glIdeal (pgl4.carrier : Set (GLQ 16)) := fun g hg => by
      have hq : MvPolynomial.aeval (glEntry g) (pgl4MulPolyQ a b c₁ d₁ c₂ d₂) = 0 := by
        have hab := congr_fun (congr_fun (hg.2 (eMat c₁ d₁) (eMat c₂ d₂)) a) b
        rw [eMat_mul, Matrix.mul_apply] at hab
        simp only [pgl4MulPolyQ, map_sub, map_sum, map_mul, aeval_X, glEntry,
          apply_ite (MvPolynomial.aeval (glEntry g)), map_zero, sub_eq_zero]
        by_cases hd : d₁ = c₂
        · simp only [if_pos hd, actMat_eMat] at hab ⊢; exact hab
        · simp only [if_neg hd, actMat_eMat, show actMat (g : MatQ 16) 0 a b = 0 from by
            simp [actMat]] at hab ⊢
          exact hab
      simpa [p, MvPolynomial.eval_map, MvPolynomial.aeval_def] using hq
    have hd0 := hX p hp
    simp only [p, pgl4MulPolyQ, map_sub, map_sum, map_mul, MvPolynomial.map_X,
      apply_ite (MvPolynomial.map (algebraMap ℚ Qbar)), map_zero,
      polyDiffAt_sub, polyDiffAt_sum, polyDiffAt_mul, polyDiffAt_X, eval_X, sub_eq_zero] at hd0
    have hlhs : polyDiffAt 1 (if d₁ = c₂ then (MvPolynomial.X (idx16 a b, idx16 c₁ d₂) : Poly 16)
        else 0) X = actMat X (eMat c₁ d₁ * eMat c₂ d₂) a b := by
      rw [eMat_mul]
      by_cases hd : d₁ = c₂
      · simp [hd, polyDiffAt_X, actMat_eMat]
      · simp [hd, polyDiffAt, actMat]
    rw [hlhs] at hd0; rw [hd0]
    simp only [Matrix.add_apply, Matrix.mul_apply, actMat_eMat, eMat_apply,
      Finset.sum_add_distrib]
    have h1eq : ∀ p q : Fin 16, glEntry (1 : GLQ 16) (p, q) = if p = q then 1 else 0 :=
      fun p q => by simp [glEntry, Matrix.one_apply]
    simp only [h1eq]
    rw [add_comm]; congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
    · by_cases h : k = c₂ ∧ b = d₂
      · rcases h with ⟨rfl, rfl⟩; simp [mul_comm]
      · have hne : idx16 k b ≠ idx16 c₂ d₂ := fun e => h (idx16_inj e)
        simp only [if_neg hne, if_neg h, mul_zero, zero_mul]
    · by_cases h : a = c₁ ∧ k = d₁
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : idx16 a k ≠ idx16 c₁ d₁ := fun e => h (idx16_inj e)
        simp only [if_neg hne, if_neg h, zero_mul]
  let Y₀ : MatQ 4 := ∑ k : Fin 4, actMat X (eMat k 0) * eMat 0 k
  have hY₀ : ∀ i j : Fin 4, Y₀ * eMat i j - eMat i j * Y₀ = actMat X (eMat i j) := by
    intro i j
    have hL : Y₀ * eMat i j = actMat X (eMat i 0) * eMat 0 j := by
      simp [Y₀, Finset.sum_mul, mul_assoc, eMat_mul]
    have hR : eMat i j * Y₀ = actMat X (eMat i 0) * eMat 0 j - actMat X (eMat i j) := by
      have hterm : ∀ k : Fin 4, eMat i j * (actMat X (eMat k 0) * eMat 0 k) =
          actMat X (eMat i j * eMat k 0) * eMat 0 k -
            actMat X (eMat i j) * eMat k k := fun k => by
        have hsub : eMat i j * actMat X (eMat k 0) =
            actMat X (eMat i j * eMat k 0) - actMat X (eMat i j) * eMat k 0 :=
          eq_sub_of_add_eq' (hder_e i j k 0).symm
        have hkk : eMat k 0 * eMat 0 k = eMat k k := by rw [eMat_mul, if_pos rfl]
        rw [← mul_assoc, hsub, sub_mul, mul_assoc, hkk]
      rw [Finset.mul_sum]
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← one_eq_sum_eMat, mul_one]
      congr 1
      rw [Finset.sum_eq_single j _ (by simp)]
      · rw [eMat_mul, if_pos rfl]
      · intro k _ hkj
        rw [eMat_mul, if_neg hkj.symm, show actMat X 0 = 0 from by ext; simp [actMat], zero_mul]
    rw [hL, hR]; abel
  let Y : MatQ 4 := Y₀ - ((4 : Qbar)⁻¹ * Y₀.trace) • (1 : MatQ 4)
  refine ⟨Y, ?_, mat16_ext_actMat fun M => ?_⟩
  · simp only [Y, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    have h4 : (4 : Qbar) ≠ 0 := by norm_num
    rw [show ((Nat.cast 4 : Qbar)) = 4 from by norm_num, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ h4, one_mul, sub_self]
  · rw [actMat_adMat]
    have hYM : Y * M - M * Y = Y₀ * M - M * Y₀ := by
      simp [Y, sub_mul, mul_sub]
    rw [hYM]
    conv_lhs => rw [mat4_expand M]
    conv_rhs => rw [mat4_expand M]
    simp only [actMat_sum_right, actMat_smul_right, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [← smul_sub (M c d), hY₀]

/-! ### The `ℚ`-anisotropic 1-dimensional torus `T ≤ PGL_4` -/

def re4 {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4

def im4 {R : Type*} [CommRing R] (a b : R) : R :=
  4 * a ^ 3 * b - 4 * a * b ^ 3

def torMatGen {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 4) (Fin 4) R :=
  !![re4 a b, -im4 a b, 0, 0;
     im4 a b, re4 a b, 0, 0;
     0, 0, a, -b;
     0, 0, b, a]

lemma torMatGen_mul_flip {R : Type*} [CommRing R] {a b : R} (h : a ^ 2 + b ^ 2 = 1) :
    torMatGen a b * torMatGen a (-b) = 1 := by
  have hnorm4 : re4 a b ^ 2 + im4 a b ^ 2 = 1 := by
    calc re4 a b ^ 2 + im4 a b ^ 2 = (a ^ 2 + b ^ 2) ^ 4 := by simp only [re4, im4]; ring
      _ = 1 := by rw [h, one_pow]
  have hre : re4 a (-b) = re4 a b := by simp only [re4]; ring
  have him : im4 a (-b) = -im4 a b := by simp only [im4]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torMatGen, Matrix.mul_apply, Fin.sum_univ_four, hre, him, ← sq, h, hnorm4]
  all_goals first
    | (rw [add_comm]; exact hnorm4)
    | (rw [add_comm]; exact h)
    | ring

noncomputable def torGL (a b : Qbar) (h : a ^ 2 + b ^ 2 = 1) : GLQ 4 where
  val := torMatGen a b
  inv := torMatGen a (-b)
  val_inv := torMatGen_mul_flip h
  inv_val := by
    have h' : a ^ 2 + (-b) ^ 2 = 1 := by simpa using h
    simpa using torMatGen_mul_flip h'

def torConjGen {R : Type*} [CommRing R] (a b : R) (p q : Fin 16) : R :=
  torMatGen a b (e16 p).1 (e16 q).1 * torMatGen a (-b) (e16 q).2 (e16 p).2

lemma torGL_conj_entry (a b : Qbar) (h : a ^ 2 + b ^ 2 = 1) (p q : Fin 16) :
    (conjGL (torGL a b h) : MatQ 16) p q = torConjGen a b p q := rfl

lemma torGL_mul (a₁ b₁ a₂ b₂ : Qbar) (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    torGL a₁ b₁ h₁ * torGL a₂ b₂ h₂ =
      torGL (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂)
        (by calc (a₁ * a₂ - b₁ * b₂) ^ 2 + (a₁ * b₂ + b₁ * a₂) ^ 2
                = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
              _ = 1 := by rw [h₁, h₂, mul_one]) := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torGL, torMatGen, re4, im4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

noncomputable def torSubgroup : Subgroup (GLQ 16) where
  carrier := {g | ∃ (a b : Qbar) (h : a ^ 2 + b ^ 2 = 1), g = conjGL (torGL a b h)}
  one_mem' := ⟨1, 0, by norm_num, by
    rw [← conjGL.map_one]; congr 1; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [torGL, torMatGen, re4, im4]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁, rfl⟩ ⟨a₂, b₂, h₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂,
      by linear_combination (a₂ ^ 2 + b₂ ^ 2) * h₁ + h₂, ?_⟩
    rw [← map_mul, torGL_mul]
  inv_mem' := by
    rintro _ ⟨a, b, h, rfl⟩
    refine ⟨a, -b, by simpa using h, ?_⟩
    rw [← map_inv]; congr 1; exact Units.ext rfl

noncomputable def torQ : LinearAlgGroupQ 16 where
  carrier := torSubgroup
  definedOverQ := by
    let c2 : MvPolynomial (Fin 16 × Fin 16) ℚ :=
      MvPolynomial.X (idx16 2 2, idx16 2 2) - MvPolynomial.X (idx16 2 2, idx16 3 3)
    let s2 : MvPolynomial (Fin 16 × Fin 16) ℚ :=
      MvPolynomial.X (idx16 3 2, idx16 2 2) - MvPolynomial.X (idx16 3 2, idx16 3 3)
    let c3 : MvPolynomial (Fin 16 × Fin 16) ℚ :=
      MvPolynomial.X (idx16 0 2, idx16 0 2) - MvPolynomial.X (idx16 0 3, idx16 1 2)
    let s3 : MvPolynomial (Fin 16 × Fin 16) ℚ :=
      MvPolynomial.X (idx16 1 2, idx16 0 2) - MvPolynomial.X (idx16 0 3, idx16 0 2)
    let aP : MvPolynomial (Fin 16 × Fin 16) ℚ := c3 * c2 + s3 * s2
    let bP : MvPolynomial (Fin 16 × Fin 16) ℚ := s3 * c2 - c3 * s2
    let normP : MvPolynomial (Fin 16 × Fin 16) ℚ := aP ^ 2 + bP ^ 2 - 1
    let entP : Fin 16 × Fin 16 → MvPolynomial (Fin 16 × Fin 16) ℚ := fun pq =>
      MvPolynomial.X pq - torConjGen aP bP pq.1 pq.2
    refine ⟨insert normP (Set.range entP), fun g => ?_⟩
    have hmap_mat : ∀ (u v : MvPolynomial (Fin 16 × Fin 16) ℚ) (i j : Fin 4),
        MvPolynomial.aeval (glEntry g) (torMatGen u v i j) =
          torMatGen (MvPolynomial.aeval (glEntry g) u)
            (MvPolynomial.aeval (glEntry g) v) i j := fun u v i j => by
      fin_cases i <;> fin_cases j <;> simp [torMatGen, re4, im4]
    have hmap_tor : ∀ (p q : Fin 16),
        MvPolynomial.aeval (glEntry g) (torConjGen aP bP p q) =
          torConjGen (MvPolynomial.aeval (glEntry g) aP)
            (MvPolynomial.aeval (glEntry g) bP) p q := fun p q => by
      simp only [torConjGen, map_mul, hmap_mat, map_neg]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      have haP : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) aP = a := by
        have hc2 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) c2 = a ^ 2 - b ^ 2 := by
          simp [c2, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]; ring
        have hs2 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) s2 = 2 * a * b := by
          simp [s2, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]; ring
        have hc3 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) c3 =
            re4 a b * a + im4 a b * b := by
          simp [c3, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]
        have hs3 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) s3 =
            im4 a b * a - re4 a b * b := by
          simp [s3, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]
        have hcalc : (re4 a b * a + im4 a b * b) * (a ^ 2 - b ^ 2) +
            (im4 a b * a - re4 a b * b) * (2 * a * b) = a * (a ^ 2 + b ^ 2) ^ 3 := by
          simp only [re4, im4]; ring
        simp only [aP, map_add, map_mul, hc2, hs2, hc3, hs3, hcalc, hab, one_pow, mul_one]
      have hbP : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) bP = b := by
        have hc2 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) c2 = a ^ 2 - b ^ 2 := by
          simp [c2, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]; ring
        have hs2 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) s2 = 2 * a * b := by
          simp [s2, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]; ring
        have hc3 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) c3 =
            re4 a b * a + im4 a b * b := by
          simp [c3, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]
        have hs3 : MvPolynomial.aeval (glEntry (conjGL (torGL a b hab))) s3 =
            im4 a b * a - re4 a b * b := by
          simp [s3, glEntry, torGL_conj_entry, torConjGen, idx16, torMatGen]
        have hcalc : (im4 a b * a - re4 a b * b) * (a ^ 2 - b ^ 2) -
            (re4 a b * a + im4 a b * b) * (2 * a * b) = b * (a ^ 2 + b ^ 2) ^ 3 := by
          simp only [re4, im4]; ring
        simp only [bP, map_sub, map_mul, hc2, hs2, hc3, hs3, hcalc, hab, one_pow, mul_one]
      rintro _ (rfl | ⟨⟨p, q⟩, rfl⟩)
      · simp [normP, haP, hbP, hab]
      · simp [entP, hmap_tor, haP, hbP, glEntry, torGL_conj_entry]
    · intro h
      let a := MvPolynomial.aeval (glEntry g) aP
      let b := MvPolynomial.aeval (glEntry g) bP
      have hab : a ^ 2 + b ^ 2 = 1 := by
        have := h normP (Set.mem_insert _ _)
        simp only [normP, map_sub, map_add, map_pow, map_one, sub_eq_zero] at this
        exact this
      refine ⟨a, b, hab, Units.ext (Matrix.ext fun p q => ?_)⟩
      have hpq := h (entP (p, q)) (Set.mem_insert_of_mem _ ⟨(p, q), rfl⟩)
      simp only [entP, map_sub, aeval_X, hmap_tor, sub_eq_zero] at hpq
      exact hpq

lemma torQ_le_pgl4 : torQ.carrier ≤ pgl4.carrier := by
  rintro _ ⟨a, b, h, rfl⟩; exact (mem_pgl4_iff _).mpr ⟨_, rfl⟩

lemma torQ_ne_bot : torQ.carrier ≠ ⊥ := by
  intro hbot
  have h01 : (0 : Qbar) ^ 2 + 1 ^ 2 = 1 := by norm_num
  have hmem : conjGL (torGL 0 1 h01) ∈ torQ.carrier := ⟨0, 1, h01, rfl⟩
  rw [hbot, Subgroup.mem_bot, conjGL_eq_one_iff] at hmem
  rcases hmem with ⟨c, hc⟩
  have := congr_fun (congr_fun hc 2) 3
  simp [torGL, torMatGen] at this

/-! ### Diagonalization of `T` over `ℚ̄` with weights `(4, -4, 1, -1)` -/

noncomputable def imI : Qbar :=
  (IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial Qbar) (by
    rw [Polynomial.degree_X_pow_add_C (by norm_num)]; norm_num)).choose

lemma imI_sq : imI ^ 2 = -1 := by
  have h := (IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial Qbar) (by
    rw [Polynomial.degree_X_pow_add_C (by norm_num)]; norm_num)).choose_spec
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at h
  exact eq_neg_of_add_eq_zero_left h

noncomputable def diagBasisGL : GLQ 4 where
  val := !![1, 1, 0, 0; -imI, imI, 0, 0; 0, 0, 1, 1; 0, 0, -imI, imI]
  inv := (2 : Qbar)⁻¹ • !![1, imI, 0, 0; 1, -imI, 0, 0; 0, 0, 1, imI; 0, 0, 1, -imI]
  val_inv := by
    have hii : imI * imI = -1 := by simpa [sq] using imI_sq
    ext i j; rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [hii] <;> norm_num
  inv_val := by
    have hii : imI * imI = -1 := by simpa [sq] using imI_sq
    ext i j; rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [hii] <;> norm_num

def wtVec : Fin 4 → ℤ := ![4, -4, 1, -1]

noncomputable def splitTorGL (z : Qbarˣ) : GLQ 4 :=
  diagGL4 fun i => z ^ wtVec i

lemma diagBasis_conj_torGL (a b : Qbar) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ z : Qbarˣ, z.1 = a + imI * b ∧
      diagBasisGL⁻¹ * torGL a b hab * diagBasisGL = splitTorGL z := by
  have hprod : (a + imI * b) * (a - imI * b) = 1 := by
    calc (a + imI * b) * (a - imI * b) = a ^ 2 - imI ^ 2 * b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [imI_sq]; ring
      _ = 1 := hab
  let z : Qbarˣ := ⟨a + imI * b, a - imI * b, hprod, by rw [mul_comm]; exact hprod⟩
  refine ⟨z, rfl, ?_⟩
  have hz1 : (z ^ (1 : ℤ)).1 = a + imI * b := by simp [z]
  have hzm1 : (z ^ (-1 : ℤ)).1 = a - imI * b := by rw [zpow_neg_one]; rfl
  have hz4 : (z ^ (4 : ℤ)).1 = re4 a b + imI * im4 a b := by
    change (a + imI * b) ^ 4 = re4 a b + imI * im4 a b
    have h4 : imI ^ 4 = 1 := by calc imI ^ 4 = (imI ^ 2) ^ 2 := by ring
      _ = 1 := by rw [imI_sq]; norm_num
    have h3 : imI ^ 3 = -imI := by calc imI ^ 3 = imI ^ 2 * imI := by ring
      _ = -imI := by rw [imI_sq]; ring
    simp only [re4, im4]
    calc (a + imI * b) ^ 4
        = a ^ 4 + 4 * a ^ 3 * b * imI + 6 * a ^ 2 * b ^ 2 * imI ^ 2 +
          4 * a * b ^ 3 * imI ^ 3 + b ^ 4 * imI ^ 4 := by ring
      _ = _ := by rw [imI_sq, h3, h4]; ring
  have hzm4 : (z ^ (-4 : ℤ)).1 = re4 a b - imI * im4 a b := by
    change (a - imI * b) ^ 4 = re4 a b - imI * im4 a b
    have h4 : imI ^ 4 = 1 := by calc imI ^ 4 = (imI ^ 2) ^ 2 := by ring
      _ = 1 := by rw [imI_sq]; norm_num
    have h3 : imI ^ 3 = -imI := by calc imI ^ 3 = imI ^ 2 * imI := by ring
      _ = -imI := by rw [imI_sq]; ring
    simp only [re4, im4]
    calc (a - imI * b) ^ 4
        = a ^ 4 - 4 * a ^ 3 * b * imI + 6 * a ^ 2 * b ^ 2 * imI ^ 2 -
          4 * a * b ^ 3 * imI ^ 3 + b ^ 4 * imI ^ 4 := by ring
      _ = _ := by rw [imI_sq, h3, h4]; ring
  have hz_val : z.1 = a + imI * b := rfl
  have hz_inv : (z.1)⁻¹ = a - imI * b := by rw [← Units.val_inv_eq_inv_val]; rfl
  have hz4' : z.1 ^ (4 : ℕ) = re4 a b + imI * im4 a b := hz4
  have hzm4' : (z.1 ^ (4 : ℕ))⁻¹ = re4 a b - imI * im4 a b := by simpa [zpow_neg] using hzm4
  have _ := hz1; have _ := hzm1
  have hmul : (torGL a b hab : MatQ 4) * (diagBasisGL : MatQ 4) =
      (diagBasisGL : MatQ 4) * (splitTorGL z : MatQ 4) := by
    have hd0 : (z ^ wtVec 0).1 = re4 a b + imI * im4 a b := hz4
    have hd1 : (z ^ wtVec 1).1 = re4 a b - imI * im4 a b := hzm4
    have hd2 : (z ^ wtVec 2).1 = a + imI * b := hz1
    have hd3 : (z ^ wtVec 3).1 = a - imI * b := hzm1
    have _ := hz_val; have _ := hz_inv; have _ := hz4'; have _ := hzm4'
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [splitTorGL, diagGL4, Matrix.diagonal_apply, hd0, hd1, hd2, hd3]
    fin_cases i <;> fin_cases j <;> simp [torGL, diagBasisGL, torMatGen]
    all_goals first | (ring_nf; rw [imI_sq]; ring) | ring
  apply Units.ext
  change ((diagBasisGL⁻¹ : GLQ 4) : MatQ 4) * (torGL a b hab : MatQ 4) *
    (diagBasisGL : MatQ 4) = (splitTorGL z : MatQ 4)
  rw [mul_assoc, hmul, ← mul_assoc,
    show ((diagBasisGL⁻¹ : GLQ 4) : MatQ 4) * (diagBasisGL : MatQ 4) = 1 from by
      change (diagBasisGL⁻¹ * diagBasisGL : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl, one_mul]

lemma splitTorGL_in_conj_tor (z : Qbarˣ) :
    ∃ (a b : Qbar) (hab : a ^ 2 + b ^ 2 = 1),
      diagBasisGL⁻¹ * torGL a b hab * diagBasisGL = splitTorGL z := by
  let a : Qbar := (2 : Qbar)⁻¹ * (z.1 + (z⁻¹ : Qbarˣ).1)
  let b : Qbar := -(2 : Qbar)⁻¹ * imI * (z.1 - (z⁻¹ : Qbarˣ).1)
  have h2 : (2 : Qbar) ≠ 0 := by norm_num
  have hzz : z.1 * (z⁻¹ : Qbarˣ).1 = 1 := z.val_inv
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b]; field_simp [h2]
    linear_combination (z.1 - (z⁻¹ : Qbarˣ).1) ^ 2 * imI_sq + 4 * hzz
  rcases diagBasis_conj_torGL a b hab with ⟨z', hz', heq⟩
  have hzz' : z' = z := Units.ext (by
    rw [hz']; simp only [a, b]; field_simp [h2]
    linear_combination -(z.1 - (z⁻¹ : Qbarˣ).1) * imI_sq)
  rw [hzz'] at heq
  exact ⟨a, b, hab, heq⟩

noncomputable def splitTorSubgroup : Subgroup (GLQ 16) :=
  Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj (conjGL diagBasisGL)⁻¹)) torQ.carrier

lemma mem_splitTorSubgroup_iff (g : GLQ 16) :
    g ∈ splitTorSubgroup ↔ ∃ z : Qbarˣ, g = conjGL (splitTorGL z) := by
  constructor
  · rintro ⟨t, ⟨a, b, hab, rfl⟩, rfl⟩
    rcases diagBasis_conj_torGL a b hab with ⟨z, _, heq⟩
    refine ⟨z, ?_⟩
    change (conjGL diagBasisGL)⁻¹ * conjGL (torGL a b hab) * conjGL diagBasisGL = _
    rw [← map_inv, ← map_mul, ← map_mul, heq]
  · rintro ⟨z, rfl⟩
    rcases splitTorGL_in_conj_tor z with ⟨a, b, hab, heq⟩
    refine ⟨conjGL (torGL a b hab), ⟨a, b, hab, rfl⟩, ?_⟩
    change (conjGL diagBasisGL)⁻¹ * conjGL (torGL a b hab) * conjGL diagBasisGL = _
    rw [← map_inv, ← map_mul, ← map_mul, heq]

lemma isGLIrred_splitTor : IsGLIrred (splitTorSubgroup : Set (GLQ 16)) := by
  let f : GLQ 1 → GLQ 16 := fun u =>
    conjGL (splitTorGL (Units.mk0 ((u : MatQ 1) 0 0) (by
      have := eval_detPoly_ne_zero u
      rwa [eval_detPoly_mat, Matrix.det_fin_one] at this)))
  have hrange : (splitTorSubgroup : Set (GLQ 16)) = f '' (Set.univ : Set (GLQ 1)) := by
    ext g; change g ∈ splitTorSubgroup ↔ _; rw [mem_splitTorSubgroup_iff]; constructor
    · rintro ⟨z, rfl⟩
      let u : GLQ 1 :=
        { val := Matrix.of fun _ _ => z.1
          inv := Matrix.of fun _ _ => (z⁻¹ : Qbarˣ).1
          val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
          inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
      exact ⟨u, Set.mem_univ u, by simp [f, u]⟩
    · rintro ⟨u, _, rfl⟩; exact ⟨_, rfl⟩
  rw [hrange]
  refine isGLIrred_image (isGLIrred_univ 1) f fun Z hZ => ?_
  let D : Poly 1 := MvPolynomial.X (0, 0) ^ 8
  let F : Fin 16 × Fin 16 → Poly 1 := fun pq =>
    if (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2 then
      MvPolynomial.X (0, 0) ^ (8 + wtVec (e16 pq.1).1 - wtVec (e16 pq.1).2).toNat
    else 0
  refine isGLZariskiClosed_preimage_rat f D F
    (fun u => by
      have hu0 : (u : MatQ 1) 0 0 ≠ 0 := by
        have := eval_detPoly_ne_zero u; rwa [eval_detPoly_mat, Matrix.det_fin_one] at this
      simpa [D, glEntry] using pow_ne_zero 8 hu0)
    (fun u pq => ?_) hZ
  have hu : (u : MatQ 1) 0 0 ≠ 0 := by
    have := eval_detPoly_ne_zero u; rwa [eval_detPoly_mat, Matrix.det_fin_one] at this
  let z : Qbarˣ := Units.mk0 ((u : MatQ 1) 0 0) hu
  change conjMat (Matrix.diagonal fun i => (z ^ wtVec i).1)
      (Matrix.diagonal fun i => ((z ^ wtVec i)⁻¹).1) pq.1 pq.2 =
    eval (glEntry u) (F pq) / eval (glEntry u) D
  simp only [conjMat, of_apply, Matrix.diagonal, F, D, map_pow, eval_X, glEntry]
  by_cases h : (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2
  · rw [if_pos h, if_pos h.1, if_pos h.2, map_pow, eval_X, glEntry]
    have hnn : 0 ≤ 8 + wtVec (e16 pq.1).1 - wtVec (e16 pq.1).2 := by
      rcases e16 pq.1 with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [wtVec]
    rw [eq_div_iff (pow_ne_zero 8 hu)]
    rw [h.2]
    have hzu : (u : MatQ 1) 0 0 = z.1 := rfl
    simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, hzu]
    rw [← zpow_neg, ← zpow_add₀ z.ne_zero, ← zpow_natCast, ← zpow_add₀ z.ne_zero,
      ← zpow_natCast, Int.toNat_of_nonneg hnn]
    congr 1; push_cast; ring
  · rw [if_neg h, map_zero, zero_div]
    by_cases h1 : (e16 pq.1).1 = (e16 pq.2).1
    · have h2 : (e16 pq.2).2 ≠ (e16 pq.1).2 := fun h2 => h ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

lemma isTorus_torQ : IsTorus torQ := by
  have hcl : IsGLZariskiClosed (torQ.carrier : Set (GLQ 16)) :=
    isGLZariskiClosed_of_qPoly torQ.definedOverQ
  have hconn : IsGLConnected torQ.carrier := by
    have himg : (torQ.carrier : Set (GLQ 16)) =
        (fun g => conjGL diagBasisGL * g * (conjGL diagBasisGL)⁻¹) ''
          (splitTorSubgroup : Set (GLQ 16)) := by
      ext g
      constructor
      · intro hg
        refine ⟨(conjGL diagBasisGL)⁻¹ * g * conjGL diagBasisGL,
          ⟨g, hg, by change (conjGL diagBasisGL)⁻¹ * g * ((conjGL diagBasisGL)⁻¹)⁻¹ = _; group⟩,
          by group⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have heq : conjGL diagBasisGL *
            (MulEquiv.toMonoidHom (MulAut.conj (conjGL diagBasisGL)⁻¹) t) *
            (conjGL diagBasisGL)⁻¹ = t := by
          change conjGL diagBasisGL *
            ((conjGL diagBasisGL)⁻¹ * t * ((conjGL diagBasisGL)⁻¹)⁻¹) *
            (conjGL diagBasisGL)⁻¹ = t
          group
        dsimp only; rwa [heq]
    have hirr : IsGLIrred (torQ.carrier : Set (GLQ 16)) := by
      rw [himg]
      exact isGLIrred_image isGLIrred_splitTor _ fun _ hZ =>
        isGLZariskiClosed_conj_preimage (conjGL diagBasisGL) hZ
    exact hirr.2
  have hcomm : ∀ a ∈ torQ.carrier, ∀ b ∈ torQ.carrier, a * b = b * a := by
    rintro _ ⟨a₁, b₁, h₁, rfl⟩ _ ⟨a₂, b₂, h₂, rfl⟩
    rw [← map_mul, ← map_mul, torGL_mul, torGL_mul]
    congr 2 <;> ring
  refine ⟨hcl, hconn, hcomm, conjGL diagBasisGL, ?_⟩
  rintro _ ⟨a, b, hab, rfl⟩ p q hpq
  rcases diagBasis_conj_torGL a b hab with ⟨z, _, heq⟩
  have hconj : (conjGL diagBasisGL)⁻¹ * conjGL (torGL a b hab) * conjGL diagBasisGL =
      conjGL (splitTorGL z) := by
    rw [← map_inv, ← map_mul, ← map_mul, heq]
  rw [hconj]
  change conjMat (Matrix.diagonal fun i => (z ^ wtVec i).1)
    (Matrix.diagonal fun i => ((z ^ wtVec i)⁻¹).1) p q = 0
  simp only [conjMat, of_apply, Matrix.diagonal]
  have hne : (e16 p).1 ≠ (e16 q).1 ∨ (e16 q).2 ≠ (e16 p).2 := by
    by_contra hall; push Not at hall
    exact hpq (e16.injective (Prod.ext hall.1 hall.2.symm))
  rcases hne with h1 | h2
  · rw [if_neg h1, zero_mul]
  · rw [if_neg h2, mul_zero]

/-! ### The diagonal maximal torus of `PGL_4` and diagonal part of `Lie(H')` -/

noncomputable def diagPGLSubgroup : Subgroup (GLQ 16) where
  carrier := {g | g ∈ pgl4.carrier ∧ ∀ p q : Fin 16, p ≠ q → (g : MatQ 16) p q = 0}
  one_mem' := ⟨pgl4.carrier.one_mem, fun p q hpq => Matrix.one_apply_ne hpq⟩
  mul_mem' := fun {g₁ g₂} h₁ h₂ =>
    ⟨pgl4.carrier.mul_mem h₁.1 h₂.1, fun p q hpq => by
      change ((g₁ : MatQ 16) * (g₂ : MatQ 16)) p q = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hpk : p = k
      · subst hpk; rw [h₂.2 p q hpq, mul_zero]
      · rw [h₁.2 p k hpk, zero_mul]⟩
  inv_mem' := fun {g} hg => by
    refine ⟨pgl4.carrier.inv_mem hg.1, fun p q hpq => ?_⟩
    have hdiag : (g : MatQ 16) = Matrix.diagonal fun i => (g : MatQ 16) i i := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, hg.2 i j h]
    have hnz : ∀ i, (g : MatQ 16) i i ≠ 0 := fun i h0 =>
      eval_detPoly_ne_zero g (by
        rw [eval_detPoly_mat, hdiag, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hinv : ((g⁻¹ : GLQ 16) : MatQ 16) = Matrix.diagonal fun i => ((g : MatQ 16) i i)⁻¹ := by
      have hmul : (g : MatQ 16) * Matrix.diagonal (fun i => ((g : MatQ 16) i i)⁻¹) = 1 := by
        conv_lhs => rw [hdiag]
        simp [Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (hnz _)]
      calc ((g⁻¹ : GLQ 16) : MatQ 16) =
            ((g⁻¹ : GLQ 16) : MatQ 16) * ((g : MatQ 16) *
              Matrix.diagonal fun i => ((g : MatQ 16) i i)⁻¹) := by rw [hmul, mul_one]
        _ = _ := by
            rw [← mul_assoc, show ((g⁻¹ : GLQ 16) : MatQ 16) * (g : MatQ 16) = 1 from by
              change (g⁻¹ * g : GLQ 16).1 = 1; rw [inv_mul_cancel]; rfl, one_mul]
    rw [hinv, Matrix.diagonal_apply_ne _ hpq]

lemma isGLZariskiClosed_diagPGL : IsGLZariskiClosed (diagPGLSubgroup : Set (GLQ 16)) := by
  refine isGLZariskiClosed_inter isGLZariskiClosed_pgl4
    ⟨{f | ∃ p q : Fin 16, p ≠ q ∧ f = MvPolynomial.X (p, q)}, ?_⟩
  ext g; constructor
  · rintro hg _ ⟨p, q, hpq, rfl⟩; simpa [glEntry] using hg p q hpq
  · intro hg p q hpq; simpa [glEntry] using hg _ ⟨p, q, hpq, rfl⟩

noncomputable def vec4u (c : Fin 3 → Qbarˣ) : Fin 4 → Qbarˣ := ![c 0, c 1, c 2, 1]

noncomputable def dgEmbed : (Fin 3 → Qbarˣ) →* GLQ 16 where
  toFun c := conjGL (diagGL4 (vec4u c))
  map_one' := by
    rw [← conjGL.map_one]; congr 1; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL4, vec4u]
  map_mul' c₁ c₂ := by
    rw [← map_mul]; congr 1; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL4, vec4u]

lemma mem_diagPGL_iff (g : GLQ 16) :
    g ∈ diagPGLSubgroup ↔ ∃ c : Fin 3 → Qbarˣ, g = dgEmbed c := by
  constructor
  · rintro ⟨hgP, hdiag⟩
    rcases (mem_pgl4_iff g).mp hgP with ⟨A, rfl⟩
    have hAdiag : ∀ i j : Fin 4, i ≠ j → (A : MatQ 4) i j = 0 := by
      intro i j hij
      have hcomm : (A : MatQ 4) * eMat j j * ((A⁻¹ : GLQ 4) : MatQ 4) =
          (actMat (conjGL A : MatQ 16) (eMat j j) j j) • eMat j j := by
        rw [← actMat_conjGL]; ext r s
        rw [actMat_eMat, Matrix.smul_apply, eMat_apply, smul_eq_mul]
        by_cases hrs : r = j ∧ s = j
        · rcases hrs with ⟨rfl, rfl⟩; simp [actMat_eMat]
        · rw [if_neg hrs, mul_zero]
          exact hdiag _ _ fun h => hrs (idx16_inj h)
      have htr := congr_arg Matrix.trace hcomm
      rw [Matrix.trace_mul_cycle,
        show ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 from by
          change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl,
        one_mul, Matrix.trace_smul, smul_eq_mul] at htr
      have htr1 : (eMat j j).trace = 1 := by simp [Matrix.trace, Matrix.diag, eMat_apply]
      rw [htr1, mul_one] at htr
      rw [← htr, one_smul] at hcomm
      have hmul : (A : MatQ 4) * eMat j j = eMat j j * (A : MatQ 4) := by
        calc (A : MatQ 4) * eMat j j =
              (A : MatQ 4) * eMat j j * ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) := by
              rw [mul_assoc, show ((A⁻¹ : GLQ 4) : MatQ 4) * (A : MatQ 4) = 1 from by
                change (A⁻¹ * A : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl, mul_one]
          _ = eMat j j * (A : MatQ 4) := by rw [hcomm]
      have := congr_fun (congr_fun hmul i) j
      simp [Matrix.mul_apply, eMat_apply, hij] at this; exact this
    have hAeq : (A : MatQ 4) = Matrix.diagonal fun i => (A : MatQ 4) i i := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, hAdiag i j h]
    have hnz : ∀ i, (A : MatQ 4) i i ≠ 0 := fun i h0 =>
      eval_detPoly_ne_zero A (by
        rw [eval_detPoly_mat, hAeq, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    let d : Fin 4 → Qbarˣ := fun i => Units.mk0 ((A : MatQ 4) i i) (hnz i)
    let c : Fin 3 → Qbarˣ := fun i => d i.castSucc * (d 3)⁻¹
    refine ⟨c, ?_⟩
    have hrel : A = diagGL4 (vec4u c) * scalarGL4 (d 3) := by
      apply Units.ext; rw [hAeq]; ext i j
      change (Matrix.diagonal fun k => (d k).1) i j =
        ((Matrix.diagonal fun k => (vec4u c k).1) * ((d 3).1 • (1 : MatQ 4))) i j
      rw [Matrix.mul_smul, mul_one]
      have hd3 := (d 3).ne_zero
      fin_cases i <;> fin_cases j <;> simp [vec4u, c] <;> field_simp [hd3]
    rw [hrel, map_mul, (conjGL_eq_one_iff (scalarGL4 (d 3))).mpr ⟨d 3, rfl⟩, mul_one]; rfl
  · rintro ⟨c, rfl⟩
    refine ⟨(mem_pgl4_iff _).mpr ⟨_, rfl⟩, fun p q hpq => ?_⟩
    change (if (e16 p).1 = (e16 q).1 then (vec4u c (e16 p).1).1 else 0) *
      (if (e16 q).2 = (e16 p).2 then (vec4u c (e16 q).2)⁻¹.1 else 0) = 0
    by_cases h1 : (e16 p).1 = (e16 q).1
    · have h2 : (e16 q).2 ≠ (e16 p).2 := fun h2 => hpq (e16.injective (Prod.ext h1 h2.symm))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma dgEmbed_entry_diag (c : Fin 3 → Qbarˣ) (i : Fin 3) :
    (dgEmbed c : MatQ 16) (idx16 i.castSucc 3) (idx16 i.castSucc 3) = (c i).1 := by
  change conjMat (Matrix.diagonal fun k => (vec4u c k).1)
    (Matrix.diagonal fun k => (vec4u c k)⁻¹.1)
    (idx16 i.castSucc 3) (idx16 i.castSucc 3) = (c i).1
  fin_cases i <;> simp [conjMat, idx16, vec4u]

lemma splitTor_eq_dgEmbed (z : Qbarˣ) :
    conjGL (splitTorGL z) = dgEmbed ![z ^ (5 : ℤ), z ^ (-3 : ℤ), z ^ (2 : ℤ)] := by
  have hrel : splitTorGL z =
      diagGL4 (vec4u ![z ^ (5 : ℤ), z ^ (-3 : ℤ), z ^ (2 : ℤ)]) * scalarGL4 (z ^ (-1 : ℤ)) := by
    apply Units.ext
    change (Matrix.diagonal fun i => (z ^ wtVec i).1) =
      (Matrix.diagonal fun i =>
        (vec4u ![z ^ (5 : ℤ), z ^ (-3 : ℤ), z ^ (2 : ℤ)] i).1) *
        ((z ^ (-1 : ℤ)).1 • 1)
    rw [Matrix.mul_smul, mul_one]
    ext i j
    have hz := z.ne_zero
    fin_cases i <;> fin_cases j <;> simp [vec4u, wtVec] <;> field_simp [hz]
  rw [hrel, map_mul,
    (conjGL_eq_one_iff (scalarGL4 (z ^ (-1 : ℤ)))).mpr ⟨z ^ (-1 : ℤ), rfl⟩, mul_one]
  rfl

lemma closed_comap_dgEmbed {K : Subgroup (GLQ 16)} (hK : IsGLZariskiClosed (K : Set (GLQ 16)))
    (c : Fin 3 → Qbarˣ)
    (hc : ∀ a ∈ charLat3 (K.comap dgEmbed), charEval3 a c = 1) :
    dgEmbed c ∈ K := by
  rcases hK with ⟨S, hS⟩
  change dgEmbed c ∈ (K : Set (GLQ 16)); rw [hS]
  intro p hp
  let D : MvPolynomial (Fin 3) Qbar :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  let varOrOne : Fin 4 → MvPolynomial (Fin 3) Qbar :=
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1]
  let invMulD : Fin 4 → MvPolynomial (Fin 3) Qbar :=
    ![MvPolynomial.X 1 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 1,
      D]
  let F : Fin 16 × Fin 16 → MvPolynomial (Fin 3) Qbar := fun pq =>
    if (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2 then
      varOrOne (e16 pq.1).1 * invMulD (e16 pq.1).2
    else 0
  let q : MvPolynomial (Fin 3) Qbar :=
    ∑ m ∈ p.support, C (p.coeff m) *
      (D ^ (p.totalDegree - m.sum fun _ e => e) * ∏ ij ∈ m.support, F ij ^ m ij)
  have heval_q : ∀ d : Fin 3 → Qbarˣ,
      eval (fun i => (d i).1) q =
        (eval (fun i => (d i).1) D) ^ p.totalDegree * eval (glEntry (dgEmbed d)) p := by
    intro d
    have hDnz : eval (fun i => (d i).1) D ≠ 0 := by
      simp only [D, map_mul, eval_X]
      exact mul_ne_zero (mul_ne_zero (d 0).ne_zero (d 1).ne_zero) (d 2).ne_zero
    have hFd : ∀ pq, eval (fun i => (d i).1) (F pq) =
        glEntry (dgEmbed d) pq * eval (fun i => (d i).1) D := fun pq => by
      change eval (fun i => (d i).1) (F pq) =
        conjMat (Matrix.diagonal fun k => (vec4u d k).1)
          (Matrix.diagonal fun k => (vec4u d k)⁻¹.1) pq.1 pq.2 * _
      simp only [F, conjMat, of_apply, Matrix.diagonal]
      by_cases h : (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2
      · rw [if_pos h, if_pos h.1, if_pos h.2, map_mul]
        rw [h.2]
        generalize e16 pq.1 = ab; rcases ab with ⟨a, b⟩
        have ha : eval (fun i => (d i).1) (varOrOne a) = (vec4u d a).1 := by
          fin_cases a <;> simp [varOrOne, vec4u]
        have hb : eval (fun i => (d i).1) (invMulD b) =
            (vec4u d b)⁻¹.1 * eval (fun i => (d i).1) D := by
          have h0 := (d 0).ne_zero; have h1 := (d 1).ne_zero; have h2 := (d 2).ne_zero
          fin_cases b <;> simp [invMulD, D, vec4u] <;> field_simp [h0, h1, h2]
        rw [ha, hb, mul_assoc]
      · rw [if_neg h, map_zero]
        by_cases h1 : (e16 pq.1).1 = (e16 pq.2).1
        · simp [show (e16 pq.2).2 ≠ (e16 pq.1).2 from fun h2 => h ⟨h1, h2⟩]
        · simp [h1]
    simp only [q, map_sum, map_mul, eval_C, map_pow, map_prod, hFd]
    have hev := MvPolynomial.eval_eq' (glEntry (dgEmbed d)) p
    rw [hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : (m.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    have hsplit : (∏ ij ∈ m.support, (glEntry (dgEmbed d) ij * eval (fun i => (d i).1) D) ^ m ij) =
        (∏ ij ∈ m.support, glEntry (dgEmbed d) ij ^ m ij) *
          eval (fun i => (d i).1) D ^ (m.sum fun _ e => e) := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    have hfull : (∏ ij ∈ m.support, glEntry (dgEmbed d) ij ^ m ij) =
        ∏ ij : Fin 16 × Fin 16, glEntry (dgEmbed d) ij ^ m ij :=
      Finset.prod_subset (Finset.subset_univ _) fun ij _ hij => by
        rw [Finsupp.notMem_support_iff.mp hij, pow_zero]
    rw [hsplit, hfull, ← mul_assoc (eval (fun i => (d i).1) D ^ _),
      mul_comm (eval (fun i => (d i).1) D ^ _) (∏ ij, _), mul_assoc (∏ ij, _),
      ← pow_add, Nat.sub_add_cancel hle]
    have _ := hDnz; ring
  have hqM : ∀ d ∈ K.comap dgEmbed, eval (fun i => (d i).1) q = 0 := fun d hd => by
    have hdK : dgEmbed d ∈ {g : GLQ 16 | ∀ f ∈ S, eval (glEntry g) f = 0} := hS ▸ hd
    rw [heval_q, hdK p hp, mul_zero]
  have hqc := eval_eq_zero_of_charLat3 (K.comap dgEmbed) q.support.card q le_rfl hqM c hc
  rw [heval_q] at hqc
  have hDc : eval (fun i => (c i).1) D ≠ 0 := by
    simp only [D, map_mul, eval_X]
    exact mul_ne_zero (mul_ne_zero (c 0).ne_zero (c 1).ne_zero) (c 2).ne_zero
  exact (mul_eq_zero.mp hqc).resolve_left (pow_ne_zero _ hDc)

lemma two_unit_zpow_eq_one {k : ℤ} (h : (Units.mk0 (2 : Qbar) (by norm_num)) ^ k = 1) :
    k = 0 := by
  have hv : (2 : Qbar) ^ k = 1 := by simpa using congr_arg Units.val h
  have hq : (2 : ℚ) ^ k = 1 := by
    apply (algebraMap ℚ Qbar).injective
    simpa [map_zpow₀] using hv
  by_cases hk : 0 < k
  · lift k to ℕ using hk.le
    rw [zpow_natCast] at hq
    have hgt : (1 : ℚ) < (2 : ℚ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  · by_cases hk0 : k = 0
    · exact hk0
    · have hneg : 0 < -k := by omega
      have hinv : (2 : ℚ) ^ (-k) = 1 := by rw [zpow_neg, hq, inv_one]
      lift -k to ℕ using hneg.le with m hm
      rw [zpow_natCast] at hinv
      have hgt : (1 : ℚ) < (2 : ℚ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
      linarith

/-- Irreducibility of the 2-dimensional diagonal torus `D₂ ≤ GL_2(ℚ̄)`. -/
lemma isGLIrred_diag2 :
    IsGLIrred {g : GLQ 2 | (g : MatQ 2) 0 1 = 0 ∧ (g : MatQ 2) 1 0 = 0} := by
  let D₂ : Set (GLQ 2) := {g | (g : MatQ 2) 0 1 = 0 ∧ (g : MatQ 2) 1 0 = 0}
  refine ⟨⟨1, ⟨rfl, rfl⟩⟩, fun Z₁ Z₂ h₁ h₂ hsub => ?_⟩
  by_cases h : D₂ ⊆ Z₁
  · exact Or.inl h
  · refine Or.inr ?_
    rcases h₁ with ⟨S₁, rfl⟩; rcases h₂ with ⟨S₂, rfl⟩
    have hex : ∃ g₁ ∈ D₂, ∃ p₁ ∈ S₁, eval (glEntry g₁) p₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact h fun g hg p hp => hall g hg p hp
    rcases hex with ⟨g₁, hg₁, p₁, hp₁S, hp₁ne⟩
    let res : Poly 2 →+* MvPolynomial (Fin 2) Qbar :=
      eval₂Hom C fun ij =>
        if ij = (0, 0) then MvPolynomial.X 0
        else if ij = (1, 1) then MvPolynomial.X 1
        else 0
    have hres_eval : ∀ g ∈ D₂, ∀ p : Poly 2,
        eval ![(g : MatQ 2) 0 0, (g : MatQ 2) 1 1] (res p) = eval (glEntry g) p := by
      intro g hg p
      rw [eval_eval₂Hom_C]
      refine congr_arg (eval · p) (funext fun ij => ?_)
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [glEntry, hg.1, hg.2]
    have hq₁ : res p₁ ≠ 0 := fun h0 => hp₁ne (by rw [← hres_eval g₁ hg₁ p₁, h0, map_zero])
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Qbar) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Qbar) ≠ 0 := MvPolynomial.X_ne_zero 1
    intro g hg p₂ hp₂S
    rw [← hres_eval g hg p₂]
    have hprod : res p₁ * res p₂ * MvPolynomial.X 0 * MvPolynomial.X 1 = 0 := by
      apply MvPolynomial.funext; intro x
      simp only [map_mul, eval_X, map_zero]
      by_cases hx0 : x 0 = 0
      · simp [hx0]
      · by_cases hx1 : x 1 = 0
        · simp [hx1]
        · let u : GLQ 2 :=
            { val := !![x 0, 0; 0, x 1]
              inv := !![(x 0)⁻¹, 0; 0, (x 1)⁻¹]
              val_inv := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Matrix.mul_apply, mul_inv_cancel₀ hx0, mul_inv_cancel₀ hx1]
              inv_val := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Matrix.mul_apply, inv_mul_cancel₀ hx0, inv_mul_cancel₀ hx1] }
          have huD : u ∈ D₂ := ⟨rfl, rfl⟩
          have hx_eq : x = ![(u : MatQ 2) 0 0, (u : MatQ 2) 1 1] := by
            ext k; fin_cases k <;> rfl
          rcases hsub huD with hu₁ | hu₂
          · rw [hx_eq, hres_eval u huD p₁, hu₁ p₁ hp₁S]; simp
          · rw [hx_eq, hres_eval u huD p₂, hu₂ p₂ hp₂S]; simp
    have h12 := ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hX1)).resolve_right hX0)
    rw [(mul_eq_zero.mp h12).resolve_left hq₁, map_zero]

/-- Using maximality of `splitTorSubgroup` in `H'` and Borel Prop. 8.2(c), construct a 2-torus
in `H'` if `charLat3 ((H' ⊓ diagPGLSubgroup).comap dgEmbed)` has rank `< 2`, contradiction;
then apply Cartier's intersection theorem `glLie_inf` to conclude the diagonal part of `𝔥` is
`ℚ̄ • diag(4, -4, 1, -1)`. -/
lemma isGLIrred_twoParamDiag (u : Fin 3 → ℤ) :
    IsGLIrred (Set.range fun zw : Qbarˣ × Qbarˣ =>
      dgEmbed ![zw.1 ^ (5 : ℤ) * zw.2 ^ u 0,
        zw.1 ^ (-3 : ℤ) * zw.2 ^ u 1,
        zw.1 ^ (2 : ℤ) * zw.2 ^ u 2]) := by
  let phi : Qbarˣ → Qbarˣ → GLQ 16 := fun z w =>
    dgEmbed ![z ^ (5 : ℤ) * w ^ u 0, z ^ (-3 : ℤ) * w ^ u 1, z ^ (2 : ℤ) * w ^ u 2]
  let D₂ : Set (GLQ 2) := {g | (g : MatQ 2) 0 1 = 0 ∧ (g : MatQ 2) 1 0 = 0}
  classical
  let f : GLQ 2 → GLQ 16 := fun g =>
    if h : (g : MatQ 2) 0 0 ≠ 0 ∧ (g : MatQ 2) 1 1 ≠ 0 then
      phi (Units.mk0 _ h.1) (Units.mk0 _ h.2)
    else 1
  have hD₂_nz : ∀ g ∈ D₂, (g : MatQ 2) 0 0 ≠ 0 ∧ (g : MatQ 2) 1 1 ≠ 0 := fun g hg => by
    have hd : (g : MatQ 2) 0 0 * (g : MatQ 2) 1 1 ≠ 0 := by
      have hne := eval_detPoly_ne_zero g
      rwa [eval_detPoly_mat, Matrix.det_fin_two, hg.1, hg.2, mul_zero, sub_zero] at hne
    exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  have hrange : (Set.range fun zw : Qbarˣ × Qbarˣ => phi zw.1 zw.2) = f '' D₂ := by
    ext x; constructor
    · rintro ⟨⟨z, w⟩, rfl⟩
      let g : GLQ 2 :=
        { val := !![z.1, 0; 0, w.1]
          inv := !![(z⁻¹ : Qbarˣ).1, 0; 0, (w⁻¹ : Qbarˣ).1]
          val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
          inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
      exact ⟨g, ⟨rfl, rfl⟩, by simp [f, g, z.ne_zero, w.ne_zero]⟩
    · rintro ⟨g, hg, rfl⟩
      have h := hD₂_nz g hg
      refine ⟨⟨Units.mk0 _ h.1, Units.mk0 _ h.2⟩, ?_⟩
      dsimp only [f]; rw [dif_pos h]
  rw [hrange]
  refine ⟨isGLIrred_diag2.1.image f, fun Z₁ Z₂ h₁ h₂ hsub => ?_⟩
  let M : ℕ := 5 + (u 0).natAbs + (u 1).natAbs + (u 2).natAbs
  let Nexp : ℕ := 2 * M
  let eZ : Fin 4 → ℤ := ![5, -3, 2, 0]
  let eW : Fin 4 → ℤ := ![u 0, u 1, u 2, 0]
  have hZbd : ∀ k : Fin 4, -(M : ℤ) ≤ eZ k ∧ eZ k ≤ (M : ℤ) := fun k => by
    have hle : (eZ k).natAbs ≤ M := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
        rfl | rfl | rfl | rfl
      · change (5 : ℤ).natAbs ≤ M; simp only [M]; omega
      · change (-3 : ℤ).natAbs ≤ M; simp only [M]; omega
      · change (2 : ℤ).natAbs ≤ M; simp only [M]; omega
      · change (0 : ℤ).natAbs ≤ M; simp only [M]; omega
    exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hle)
  have hWbd : ∀ k : Fin 4, -(M : ℤ) ≤ eW k ∧ eW k ≤ (M : ℤ) := fun k => by
    have hle : (eW k).natAbs ≤ M := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
        rfl | rfl | rfl | rfl
      · change (u 0).natAbs ≤ M; simp only [M]; omega
      · change (u 1).natAbs ≤ M; simp only [M]; omega
      · change (u 2).natAbs ≤ M; simp only [M]; omega
      · change (0 : ℤ).natAbs ≤ M; simp only [M]; omega
    have habs : |eW k| ≤ (M : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle
    exact abs_le.mp habs
  have hnnZ : ∀ a b : Fin 4, 0 ≤ (Nexp : ℤ) + eZ a - eZ b := fun a b => by
    have hN : (Nexp : ℤ) = 2 * (M : ℤ) := by simp [Nexp]
    have ha := (hZbd a).1; have hb := (hZbd b).2; linarith
  have hnnW : ∀ a b : Fin 4, 0 ≤ (Nexp : ℤ) + eW a - eW b := fun a b => by
    have hN : (Nexp : ℤ) = 2 * (M : ℤ) := by simp [Nexp]
    have ha := (hWbd a).1; have hb := (hWbd b).2; linarith
  let Dp : Poly 2 := (detPoly 2) ^ Nexp
  let Fp : Fin 16 × Fin 16 → Poly 2 := fun pq =>
    if (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2 then
      MvPolynomial.X (0, 0) ^ ((Nexp : ℤ) + eZ (e16 pq.1).1 - eZ (e16 pq.1).2).toNat *
      MvPolynomial.X (1, 1) ^ ((Nexp : ℤ) + eW (e16 pq.1).1 - eW (e16 pq.1).2).toNat
    else 0
  have hpull : ∀ {W : Set (GLQ 16)}, IsGLZariskiClosed W →
      ∃ Z : Set (GLQ 2), IsGLZariskiClosed Z ∧ ∀ g ∈ D₂, g ∈ Z ↔ f g ∈ W := by
    intro W hW
    refine ⟨{g : GLQ 2 | ∀ q ∈ homogenizeNum Dp Fp '' (glIdeal W : Set (Poly 16)),
        eval (glEntry g) q = 0}, ⟨_, rfl⟩, fun g hg => ?_⟩
    have hnz := hD₂_nz g hg
    have hDnz : eval (glEntry g) Dp ≠ 0 := by
      simpa [Dp] using pow_ne_zero Nexp (eval_detPoly_ne_zero g)
    have hdet_g : eval (glEntry g) (detPoly 2) = (g : MatQ 2) 0 0 * (g : MatQ 2) 1 1 := by
      rw [eval_detPoly_mat, Matrix.det_fin_two, hg.1, hg.2, mul_zero, sub_zero]
    have hFg : (fun pq => eval (glEntry g) (Fp pq) / eval (glEntry g) Dp) = glEntry (f g) := by
      ext pq
      have hfg : f g = phi (Units.mk0 _ hnz.1) (Units.mk0 _ hnz.2) := dif_pos hnz
      let d4 := vec4u ![(Units.mk0 _ hnz.1) ^ (5 : ℤ) * (Units.mk0 _ hnz.2) ^ u 0,
        (Units.mk0 _ hnz.1) ^ (-3 : ℤ) * (Units.mk0 _ hnz.2) ^ u 1,
        (Units.mk0 _ hnz.1) ^ (2 : ℤ) * (Units.mk0 _ hnz.2) ^ u 2]
      have hsnoc : ∀ k : Fin 4,
          (d4 k).1 = (g : MatQ 2) 0 0 ^ eZ k * (g : MatQ 2) 1 1 ^ eW k := fun k => by
        fin_cases k <;> simp [d4, vec4u, eZ, eW]
      have hrhs : glEntry (f g) pq =
          (if (e16 pq.1).1 = (e16 pq.2).1 then (d4 (e16 pq.1).1).1 else 0) *
          (if (e16 pq.2).2 = (e16 pq.1).2 then (d4 (e16 pq.2).2)⁻¹.1 else 0) := by
        rw [hfg]; rfl
      have hDp_ev : eval (glEntry g) Dp = (g : MatQ 2) 0 0 ^ Nexp * (g : MatQ 2) 1 1 ^ Nexp := by
        simp only [Dp, map_pow, hdet_g, mul_pow]
      rw [hrhs, hDp_ev]; dsimp only [Fp]
      by_cases h : (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2
      · rw [if_pos h, if_pos h.1, if_pos h.2, map_mul, map_pow, map_pow, eval_X, eval_X,
          div_eq_iff (mul_ne_zero (pow_ne_zero _ hnz.1) (pow_ne_zero _ hnz.2))]
        change (g : MatQ 2) 0 0 ^ _ * (g : MatQ 2) 1 1 ^ _ = _
        rw [h.2]
        set a := (e16 pq.1).1
        set b := (e16 pq.1).2
        have hz1 : (g : MatQ 2) 0 0 ^ ((Nexp : ℤ) + eZ a - eZ b).toNat =
            (g : MatQ 2) 0 0 ^ eZ a * ((g : MatQ 2) 0 0 ^ eZ b)⁻¹ * (g : MatQ 2) 0 0 ^ Nexp := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (hnnZ a b), ← zpow_neg, ← zpow_add₀ hnz.1,
            ← zpow_natCast, ← zpow_add₀ hnz.1]
          exact congr_arg _ (by ring)
        have hw1 : (g : MatQ 2) 1 1 ^ ((Nexp : ℤ) + eW a - eW b).toNat =
            (g : MatQ 2) 1 1 ^ eW a * ((g : MatQ 2) 1 1 ^ eW b)⁻¹ * (g : MatQ 2) 1 1 ^ Nexp := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (hnnW a b), ← zpow_neg, ← zpow_add₀ hnz.2,
            ← zpow_natCast, ← zpow_add₀ hnz.2]
          exact congr_arg _ (by ring)
        rw [hz1, hw1, Units.val_inv_eq_inv_val, hsnoc a, hsnoc b, mul_inv]; ring
      · rw [if_neg h, map_zero, zero_div]
        by_cases h1 : (e16 pq.1).1 = (e16 pq.2).1
        · rw [if_neg (show (e16 pq.2).2 ≠ (e16 pq.1).2 from fun h2 => h ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    have hiffW : f g ∈ W ↔ ∀ p ∈ glIdeal W, eval (glEntry (f g)) p = 0 := by
      conv_lhs => rw [← glZero_glIdeal hW]
      rfl
    rw [hiffW]
    constructor
    · intro h p hp
      have h0 := h (homogenizeNum Dp Fp p) ⟨p, hp, rfl⟩
      rw [eval_homogenizeNum Dp Fp p (glEntry g) hDnz, hFg] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hDnz)
    · rintro h _ ⟨p, hp, rfl⟩
      rw [eval_homogenizeNum Dp Fp p (glEntry g) hDnz, hFg, h p hp, mul_zero]
  rcases hpull h₁ with ⟨_, hW₁c, hW₁⟩
  rcases hpull h₂ with ⟨_, hW₂c, hW₂⟩
  exact (isGLIrred_diag2.2 _ _ hW₁c hW₂c fun g hg =>
    (hsub ⟨g, hg, rfl⟩).imp (hW₁ g hg).mpr (hW₂ g hg).mpr).imp
    (by rintro h _ ⟨g, hg, rfl⟩; exact (hW₁ g hg).mp (h hg))
    (by rintro h _ ⟨g, hg, rfl⟩; exact (hW₂ g hg).mp (h hg))

lemma exists_two_indep_charLat3 (H' : Subgroup (GLQ 16))
    (hH'c : IsGLZariskiClosed (H' : Set (GLQ 16)))
    (hTH' : splitTorSubgroup ≤ H')
    (hTmax : ∀ S : Subgroup (GLQ 16), IsGeomTorus S → splitTorSubgroup ≤ S → S ≤ H' →
      S = splitTorSubgroup) :
    let M : Subgroup (Fin 3 → Qbarˣ) := (H' ⊓ diagPGLSubgroup).comap dgEmbed
    ∃ a ∈ charLat3 M, ∃ b ∈ charLat3 M, a 0 * b 1 - a 1 * b 0 ≠ 0 := by
  let M : Subgroup (Fin 3 → Qbarˣ) := (H' ⊓ diagPGLSubgroup).comap dgEmbed
  have hM_orth : ∀ a ∈ charLat3 M, 5 * a 0 - 3 * a 1 + 2 * a 2 = 0 := by
    intro a ha
    let u2 : Qbarˣ := Units.mk0 2 (by norm_num)
    have hmem : ![u2 ^ (5 : ℤ), u2 ^ (-3 : ℤ), u2 ^ (2 : ℤ)] ∈ M := by
      change dgEmbed _ ∈ H' ⊓ diagPGLSubgroup
      rw [← splitTor_eq_dgEmbed u2]
      exact ⟨hTH' ((mem_splitTorSubgroup_iff _).mpr ⟨u2, rfl⟩),
        (mem_diagPGL_iff _).mpr ⟨_, splitTor_eq_dgEmbed u2⟩⟩
    have h1 := ha _ hmem
    have h1' : u2 ^ (5 * a 0 + -3 * a 1 + 2 * a 2) = 1 := by
      simpa only [charEval3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        show ![u2 ^ (5 : ℤ), u2 ^ (-3 : ℤ), u2 ^ (2 : ℤ)] 2 = u2 ^ (2 : ℤ) from rfl,
        ← zpow_mul, ← zpow_add] using h1
    have h0 := two_unit_zpow_eq_one h1'
    omega
  -- Show `charLat3 M` contains two linearly independent vectors `a, b`.
  have hex_ab : ∃ a ∈ charLat3 M, ∃ b ∈ charLat3 M, a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra hnot; push Not at hnot
    -- Construct `u : Fin 3 → ℤ` with `u 2 = 0`, `(u 0, u 1) ≠ (0, 0)`, orthogonal to `charLat3 M`.
    have hex_u : ∃ u : Fin 3 → ℤ, u 2 = 0 ∧ (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧
        ∀ a ∈ charLat3 M, u 0 * a 0 + u 1 * a 1 + u 2 * a 2 = 0 := by
      by_cases hall0 : ∀ a ∈ charLat3 M, a = 0
      · refine ⟨![1, 0, 0], rfl, Or.inl (by norm_num), fun a ha => by simp [hall0 a ha]⟩
      · push Not at hall0
        rcases hall0 with ⟨a₀, ha₀, ha₀ne⟩
        have h01 : a₀ 0 ≠ 0 ∨ a₀ 1 ≠ 0 := by
          by_contra h0; push Not at h0
          have h2 : a₀ 2 = 0 := by have := hM_orth a₀ ha₀; omega
          exact ha₀ne (funext fun i => by fin_cases i; exact h0.1; exact h0.2; exact h2)
        refine ⟨![a₀ 1, -a₀ 0, 0], rfl, ?_, fun b hb => ?_⟩
        · rcases h01 with h | h
          · exact Or.inr (neg_ne_zero.mpr h)
          · exact Or.inl h
        · change a₀ 1 * b 0 + -a₀ 0 * b 1 + 0 * b 2 = 0
          have := hnot a₀ ha₀ b hb; linarith
    rcases hex_u with ⟨u, hu2, hu01, hu_orth⟩
    -- Embed `(z, w) ↦ dgEmbed ![z^5 * w^(u 0), z^(-3) * w^(u 1), z^2 * w^(u 2)]` into `H' ⊓ DG`.
    let phi : Qbarˣ → Qbarˣ → GLQ 16 := fun z w =>
      dgEmbed ![z ^ (5 : ℤ) * w ^ u 0, z ^ (-3 : ℤ) * w ^ u 1, z ^ (2 : ℤ) * w ^ u 2]
    let K₀ : Subgroup (GLQ 16) :=
      { carrier := {g | ∃ z w : Qbarˣ, g = phi z w}
        one_mem' := ⟨1, 1, by
          simp only [phi]; rw [← dgEmbed.map_one]; congr 1; ext i; fin_cases i <;> simp⟩
        mul_mem' := by
          rintro _ _ ⟨z₁, w₁, rfl⟩ ⟨z₂, w₂, rfl⟩
          refine ⟨z₁ * z₂, w₁ * w₂, ?_⟩
          simp only [phi, ← dgEmbed.map_mul]; congr 1; funext i
          fin_cases i <;> apply Units.ext <;> simp [mul_zpow] <;> ring
        inv_mem' := by
          rintro _ ⟨z, w, rfl⟩
          refine ⟨z⁻¹, w⁻¹, ?_⟩
          simp only [phi, ← dgEmbed.map_inv]; congr 1; funext i
          fin_cases i <;> apply Units.ext <;> simp [mul_comm] }
    have hK₀_le : K₀ ≤ H' ⊓ diagPGLSubgroup := by
      rintro _ ⟨z, w, rfl⟩
      refine closed_comap_dgEmbed (isGLZariskiClosed_inter hH'c isGLZariskiClosed_diagPGL) _ ?_
      intro a ha
      have hpr : charEval3 a ![z ^ (5 : ℤ) * w ^ u 0, z ^ (-3 : ℤ) * w ^ u 1,
          z ^ (2 : ℤ) * w ^ u 2] =
          z ^ (5 * a 0 - 3 * a 1 + 2 * a 2) * w ^ (u 0 * a 0 + u 1 * a 1 + u 2 * a 2) := by
        simp only [charEval3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          show ![z ^ (5 : ℤ) * w ^ u 0, z ^ (-3 : ℤ) * w ^ u 1, z ^ (2 : ℤ) * w ^ u 2] 2 =
            z ^ (2 : ℤ) * w ^ u 2 from rfl, mul_zpow, ← zpow_mul]
        have heq : z ^ (5 * a 0) * w ^ (u 0 * a 0) * (z ^ (-3 * a 1) * w ^ (u 1 * a 1)) *
            (z ^ (2 * a 2) * w ^ (u 2 * a 2)) =
            (z ^ (5 * a 0) * z ^ (-3 * a 1) * z ^ (2 * a 2)) *
            (w ^ (u 0 * a 0) * w ^ (u 1 * a 1) * w ^ (u 2 * a 2)) := by
          simp only [mul_assoc, mul_left_comm]
        rw [heq, ← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add,
          show 5 * a 0 + -3 * a 1 + 2 * a 2 = 5 * a 0 - 3 * a 1 + 2 * a 2 by ring,
          show u 0 * a 0 + u 1 * a 1 + u 2 * a 2 = a 0 * u 0 + a 1 * u 1 + a 2 * u 2 by ring]
      rw [hpr, hM_orth a ha, hu_orth a ha, zpow_zero, zpow_zero, mul_one]
    have hK₀_irr : IsGLIrred (K₀ : Set (GLQ 16)) := by
      have hset : (K₀ : Set (GLQ 16)) = Set.range fun zw : Qbarˣ × Qbarˣ => phi zw.1 zw.2 := by
        ext x; exact ⟨fun ⟨z, w, h⟩ => ⟨⟨z, w⟩, h.symm⟩, fun ⟨⟨z, w⟩, h⟩ => ⟨z, w, h.symm⟩⟩
      rw [hset]; exact isGLIrred_twoParamDiag u
    let S : Subgroup (GLQ 16) := glClosureSubgroup K₀
    have hS_le_H' : S ≤ H' :=
      glClosureSubgroup_le hH'c (hK₀_le.trans inf_le_left)
    have hS_le_DG : S ≤ diagPGLSubgroup :=
      glClosureSubgroup_le isGLZariskiClosed_diagPGL (hK₀_le.trans inf_le_right)
    have hS_tor : IsGeomTorus S := by
      refine ⟨isGLZariskiClosed_glClosureSubgroup K₀, isGLConnected_glClosureSubgroup hK₀_irr,
        ?_, 1, ?_⟩
      · intro a ha b hb
        rcases (mem_diagPGL_iff a).mp (hS_le_DG ha) with ⟨ca, rfl⟩
        rcases (mem_diagPGL_iff b).mp (hS_le_DG hb) with ⟨cb, rfl⟩
        rw [← map_mul, ← map_mul, mul_comm]
      · intro s hs p q hpq
        rw [inv_one, one_mul, mul_one]
        exact (hS_le_DG hs).2 p q hpq
    have hT_le_S : splitTorSubgroup ≤ S := by
      intro g hg
      rcases (mem_splitTorSubgroup_iff g).mp hg with ⟨z, rfl⟩
      refine le_glClosureSubgroup K₀ ⟨z, 1, ?_⟩
      rw [splitTor_eq_dgEmbed]; simp [phi]
    have hST := hTmax S hS_tor hT_le_S hS_le_H'
    let u2 : Qbarˣ := Units.mk0 2 (by norm_num)
    have hpt : phi 1 u2 ∈ splitTorSubgroup := hST ▸ le_glClosureSubgroup K₀ ⟨1, u2, rfl⟩
    rcases (mem_splitTorSubgroup_iff _).mp hpt with ⟨z, hz⟩
    rw [splitTor_eq_dgEmbed] at hz
    have he0 : (u2 ^ u 0).1 = (z ^ (5 : ℤ)).1 := by
      have h := congr_arg (fun g : GLQ 16 => (g : MatQ 16) (idx16 (0 : Fin 3).castSucc 3)
        (idx16 (0 : Fin 3).castSucc 3)) hz
      simp only [phi, dgEmbed_entry_diag] at h
      simpa using h
    have he1 : (u2 ^ u 1).1 = (z ^ (-3 : ℤ)).1 := by
      have h := congr_arg (fun g : GLQ 16 => (g : MatQ 16) (idx16 (1 : Fin 3).castSucc 3)
        (idx16 (1 : Fin 3).castSucc 3)) hz
      simp only [phi, dgEmbed_entry_diag] at h
      simpa using h
    have he2 : (1 : Qbar) = (z ^ (2 : ℤ)).1 := by
      have h := congr_arg (fun g : GLQ 16 => (g : MatQ 16) (idx16 (2 : Fin 3).castSucc 3)
        (idx16 (2 : Fin 3).castSucc 3)) hz
      simp only [phi, dgEmbed_entry_diag] at h
      simpa [hu2] using h
    have hz2 : z.1 ^ (2 : ℤ) = 1 := by simpa using he2.symm
    have h0sq : u2 ^ (2 * u 0) = 1 := Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, Units.val_one, mul_comm, zpow_mul,
        show u2.1 ^ u 0 = z.1 ^ (5 : ℤ) from by simpa using he0,
        ← zpow_mul, show (5 : ℤ) * 2 = 2 * 5 from by norm_num, zpow_mul, hz2, one_zpow])
    have h1sq : u2 ^ (2 * u 1) = 1 := Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, Units.val_one, mul_comm, zpow_mul,
        show u2.1 ^ u 1 = z.1 ^ (-3 : ℤ) from by simpa using he1,
        ← zpow_mul, show (-3 : ℤ) * 2 = 2 * (-3) from by norm_num, zpow_mul, hz2, one_zpow])
    have hu0 : u 0 = 0 := by have := two_unit_zpow_eq_one h0sq; omega
    have hu1 : u 1 = 0 := by have := two_unit_zpow_eq_one h1sq; omega
    exact hu01.elim (fun h => h hu0) (fun h => h hu1)
  rcases hex_ab with ⟨a, ha, b, hb, hdet_ab⟩
  exact ⟨a, ha, b, hb, hdet_ab⟩

lemma polyDiffAt_one_eq_support (p : Poly 16) (X : MatQ 16) :
    polyDiffAt 1 p X =
      ∑ m ∈ p.support, p.coeff m *
        ∑ ij ∈ m.support, (∏ kl ∈ m.support.erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
          ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * X ij.1 ij.2) := by
  simp only [polyDiffAt]
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  calc ∑ x : Fin 16 × Fin 16, eval (glEntry 1) (pderiv x (monomial m (p.coeff m))) * X x.1 x.2
      = ∑ x ∈ m.support, eval (glEntry 1) (pderiv x (monomial m (p.coeff m))) * X x.1 x.2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        rw [pderiv_monomial, Finsupp.notMem_support_iff.mp hx]; simp
    _ = _ := Finset.sum_congr rfl fun ij hij => by
        rw [pderiv_monomial, eval_monomial]
        have hpr : (∏ kl ∈ m.support.erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
            glEntry (1 : GLQ 16) ij ^ (m ij - 1) =
            (m - Finsupp.single ij 1).prod fun kl e => glEntry (1 : GLQ 16) kl ^ e := by
          rw [Finsupp.prod_of_support_subset _ (s := m.support)
            (fun kl hkl => Finsupp.mem_support_iff.mpr fun h0 =>
              Finsupp.mem_support_iff.mp hkl (by simp [h0])) _ (fun _ _ => pow_zero _),
            ← Finset.prod_erase_mul _ _ hij]
          congr 1
          · refine Finset.prod_congr rfl fun kl hkl => ?_
            rw [Finsupp.tsub_apply, Finsupp.single_apply,
              if_neg (Finset.ne_of_mem_erase hkl).symm, Nat.sub_zero]
          · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        rw [← hpr]; ring

lemma eval_derivation_prod (e3 v : Fin 3 → Qbar)
    (Gp : Fin 16 × Fin 16 → MvPolynomial (Fin 3) Qbar) (D : MvPolynomial (Fin 3) Qbar)
    (X : Fin 16 × Fin 16 → Qbar)
    (hδG_ev : ∀ pq, eval e3 (Gp pq) = glEntry (1 : GLQ 16) pq)
    (hδG : ∀ pq, (∑ i : Fin 3, eval e3 (pderiv i (Gp pq)) * v i) =
      glEntry (1 : GLQ 16) pq * (∑ i : Fin 3, eval e3 (pderiv i D) * v i) + X pq)
    (s : Finset (Fin 16 × Fin 16)) (m : Fin 16 × Fin 16 →₀ ℕ) :
    let δ : MvPolynomial (Fin 3) Qbar → Qbar := fun f => ∑ i : Fin 3, eval e3 (pderiv i f) * v i
    δ (∏ ij ∈ s, Gp ij ^ m ij) =
      ((s.sum fun ij => m ij : ℕ) : Qbar) * (∏ ij ∈ s, glEntry (1 : GLQ 16) ij ^ m ij) * δ D +
      ∑ ij ∈ s, (∏ kl ∈ s.erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
        ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * X ij) := by
  intro δ
  have hδ_one : δ 1 = 0 := by simp [δ]
  have hδ_mul : ∀ f g, δ (f * g) = eval e3 f * δ g + eval e3 g * δ f := fun f g => by
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hδpow : ∀ (f : MvPolynomial (Fin 3) Qbar) (k : ℕ),
      δ (f ^ k) = (k : Qbar) * eval e3 f ^ (k - 1) * δ f := fun f k => by
    induction k with
    | zero => simp [hδ_one]
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, hδ_mul, ih, Nat.add_sub_cancel, Nat.add_sub_cancel,
          map_pow, pow_succ (eval e3 f) k]
        push_cast; ring
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hδ_mul, ih, hδpow (Gp a) (m a), map_pow (eval e3) (Gp a) (m a),
      hδG_ev a, show δ (Gp a) = glEntry (1 : GLQ 16) a * δ D + X a from hδG a, map_prod]
    have hpr_s : (∏ x ∈ s, eval e3 (Gp x ^ m x)) = ∏ x ∈ s, glEntry (1 : GLQ 16) x ^ m x :=
      Finset.prod_congr rfl fun x _ => by rw [map_pow, hδG_ev]
    rw [hpr_s, Finset.sum_insert ha, Finset.prod_insert ha,
      Finset.sum_insert (f := fun ij => (∏ kl ∈ (insert a s).erase ij,
        glEntry (1 : GLQ 16) kl ^ m kl) *
        ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * X ij)) ha,
      Finset.erase_insert ha, Nat.cast_add]
    have hterm : (m a : Qbar) * glEntry (1 : GLQ 16) a ^ (m a - 1) *
        (glEntry (1 : GLQ 16) a * δ D) =
        (m a : Qbar) * glEntry (1 : GLQ 16) a ^ m a * δ D := by
      cases m a with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    have hsum_er : glEntry (1 : GLQ 16) a ^ m a *
        (∑ ij ∈ s, (∏ kl ∈ s.erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
          ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * X ij)) =
        ∑ ij ∈ s, (∏ kl ∈ (insert a s).erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
          ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * X ij) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hij),
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    linear_combination hsum_er + (∏ x ∈ s, glEntry (1 : GLQ 16) x ^ m x) * hterm

lemma adMat_diag_mem_glLie_diagPGL (y : Fin 4 → Qbar) :
  adMat (Matrix.diagonal y) ∈ glLie diagPGLSubgroup := by
  intro p hp
  let v : Fin 3 → Qbar := fun i => y i.castSucc - y 3
  -- Evaluate `p(diag_{r,s} (x_r / x_s))` cleared by `(x_0 x_1 x_2)^d`: vanishes identically!
  let D : MvPolynomial (Fin 3) Qbar :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  let e3 : Fin 3 → Qbar := fun _ => 1
  let wP : Fin 4 → MvPolynomial (Fin 3) Qbar :=
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1]
  let iP : Fin 4 → MvPolynomial (Fin 3) Qbar :=
    ![MvPolynomial.X 1 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 1, D]
  let Gp : Fin 16 × Fin 16 → MvPolynomial (Fin 3) Qbar := fun pq =>
    if (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2 then
      wP (e16 pq.1).1 * iP (e16 pq.1).2
    else 0
  let q : MvPolynomial (Fin 3) Qbar :=
    ∑ m ∈ p.support, C (p.coeff m) *
      (D ^ (p.totalDegree - m.sum fun _ e => e) * ∏ ij ∈ m.support, Gp ij ^ m ij)
  have hq0 : q = 0 := by
    have hprod : q * D = 0 := by
      apply MvPolynomial.funext; intro x
      simp only [map_mul, map_zero]
      by_cases hDx : eval x D = 0
      · rw [hDx, mul_zero]
      · have hx : ∀ i : Fin 3, x i ≠ 0 := by
          simp only [D, map_mul, eval_X] at hDx
          intro i; fin_cases i
          · exact left_ne_zero_of_mul (left_ne_zero_of_mul hDx)
          · exact right_ne_zero_of_mul (left_ne_zero_of_mul hDx)
          · exact right_ne_zero_of_mul hDx
        let c : Fin 3 → Qbarˣ := fun i => Units.mk0 (x i) (hx i)
        have hGc : ∀ pq, eval x (Gp pq) = glEntry (dgEmbed c) pq * eval x D := fun pq => by
          change _ = conjMat (Matrix.diagonal fun k => (vec4u c k).1)
            (Matrix.diagonal fun k => (vec4u c k)⁻¹.1) pq.1 pq.2 * _
          simp only [Gp, conjMat, of_apply, Matrix.diagonal]
          by_cases h : (e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2
          · rw [if_pos h, if_pos h.1, if_pos h.2, map_mul]
            rw [h.2]
            generalize e16 pq.1 = rs; rcases rs with ⟨r, s⟩
            have hr : eval x (wP r) = (vec4u c r).1 := by
              fin_cases r <;> simp [wP, vec4u, c]
            have hs : eval x (iP s) = (vec4u c s)⁻¹.1 * eval x D := by
              have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
              fin_cases s <;> simp [iP, D, vec4u, c] <;> field_simp [h0, h1, h2]
            rw [hr, hs, mul_assoc]
          · rw [if_neg h, map_zero]
            by_cases h1 : (e16 pq.1).1 = (e16 pq.2).1
            · simp [show (e16 pq.2).2 ≠ (e16 pq.1).2 from fun h2 => h ⟨h1, h2⟩]
            · simp [h1]
        have hqval : eval x q = (eval x D) ^ p.totalDegree * eval (glEntry (dgEmbed c)) p := by
          simp only [q, map_sum, map_mul, eval_C, map_pow, map_prod, hGc]
          have hev := MvPolynomial.eval_eq' (glEntry (dgEmbed c)) p
          rw [hev, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hle := MvPolynomial.le_totalDegree hm
          have hsp : (∏ ij ∈ m.support, (glEntry (dgEmbed c) ij * eval x D) ^ m ij) =
              (∏ ij : Fin 16 × Fin 16, glEntry (dgEmbed c) ij ^ m ij) *
                eval x D ^ (m.sum fun _ e => e) := by
            simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
            congr 1
            exact Finset.prod_subset (Finset.subset_univ _) fun ij _ hij => by
              rw [Finsupp.notMem_support_iff.mp hij, pow_zero]
          rw [hsp, ← mul_assoc (eval x D ^ _), mul_comm (eval x D ^ _) (∏ ij, _),
            mul_assoc (∏ ij, _), ← pow_add, Nat.sub_add_cancel hle]; ring
        rw [hqval, hp _ ((mem_diagPGL_iff _).mpr ⟨c, rfl⟩), mul_zero, zero_mul]
    have hDne : D ≠ 0 := fun h0 => by
      have : eval e3 D = 1 := by simp [D, e3]
      simp [h0] at this
    exact (mul_eq_zero.mp hprod).resolve_right hDne
  -- Differentiate `q` at `e3 = (1, 1, 1)` along `v = (y 0 - y 3, y 1 - y 3, y 2 - y 3)`.
  let δ : MvPolynomial (Fin 3) Qbar → Qbar :=
    fun f => ∑ i : Fin 3, eval e3 (pderiv i f) * v i
  have hδ_zero : δ 0 = 0 := by simp [δ]
  have hδ_one : δ 1 = 0 := by simp [δ]
  have hδ_C : ∀ r : Qbar, δ (C r) = 0 := fun r => by
    simp only [δ, show ∀ i : Fin 3, pderiv i (C r : MvPolynomial (Fin 3) Qbar) = 0 from
      fun i => Derivation.map_algebraMap _ r, map_zero, zero_mul, Finset.sum_const_zero]
  have hδ_add : ∀ f g, δ (f + g) = δ f + δ g := fun f g => by
    simp [δ, add_mul, Finset.sum_add_distrib]
  have hδ_sum : ∀ {ι : Type} (s : Finset ι) (fn : ι → MvPolynomial (Fin 3) Qbar),
      δ (∑ a ∈ s, fn a) = ∑ a ∈ s, δ (fn a) := by
    intro ι s fn; classical
    induction s using Finset.induction_on with
    | empty => exact hδ_zero
    | insert a s ha ih => rw [Finset.sum_insert ha, hδ_add, ih, Finset.sum_insert ha]
  have hδ_mul : ∀ f g, δ (f * g) = eval e3 f * δ g + eval e3 g * δ f := fun f g => by
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hδD : eval e3 D = 1 := by simp [D, e3]
  have hδX : ∀ i : Fin 3, δ (MvPolynomial.X i) = v i := fun i => by
    change ∑ j : Fin 3, eval e3 (pderiv j (MvPolynomial.X i)) * v j = v i
    simp [pderiv_X, Pi.single_apply]
  have h1gl : ∀ pq : Fin 16 × Fin 16, glEntry (1 : GLQ 16) pq = if pq.1 = pq.2 then 1 else 0 :=
    fun pq => Matrix.one_apply
  have hδG_ev : ∀ pq, eval e3 (Gp pq) = glEntry (1 : GLQ 16) pq := fun pq => by
    rw [h1gl]; dsimp only [Gp]
    have hiff : ((e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2) ↔ pq.1 = pq.2 :=
      ⟨fun ⟨h1, h2⟩ => e16.injective (Prod.ext h1 h2.symm),
       fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    by_cases h : pq.1 = pq.2
    · rw [if_pos (hiff.mpr h), if_pos h, map_mul]
      rcases e16 pq.1 with ⟨r, s⟩
      fin_cases r <;> fin_cases s <;> simp [wP, iP, D, e3]
    · rw [if_neg (mt hiff.mp h), if_neg h, map_zero]
  have hδG : ∀ pq, δ (Gp pq) =
      glEntry (1 : GLQ 16) pq * δ D + adMat (Matrix.diagonal y) pq.1 pq.2 := fun pq => by
    have had : adMat (Matrix.diagonal y) pq.1 pq.2 =
        if pq.1 = pq.2 then y (e16 pq.1).1 - y (e16 pq.1).2 else 0 := by
      have hae := actMat_eMat (adMat (Matrix.diagonal y))
        (e16 pq.2).1 (e16 pq.2).2 (e16 pq.1).1 (e16 pq.1).2
      rw [show idx16 (e16 pq.1).1 (e16 pq.1).2 = pq.1 from e16.symm_apply_apply pq.1,
        show idx16 (e16 pq.2).1 (e16 pq.2).2 = pq.2 from e16.symm_apply_apply pq.2] at hae
      rw [← hae, actMat_adMat]
      have hent : (Matrix.diagonal y * eMat (e16 pq.2).1 (e16 pq.2).2 -
          eMat (e16 pq.2).1 (e16 pq.2).2 * Matrix.diagonal y) (e16 pq.1).1 (e16 pq.1).2 =
          (y (e16 pq.1).1 - y (e16 pq.1).2) *
            eMat (e16 pq.2).1 (e16 pq.2).2 (e16 pq.1).1 (e16 pq.1).2 := by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      rw [hent, eMat_apply]
      by_cases h : pq.1 = pq.2
      · rw [h]; simp
      · have hne : ¬ ((e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.1).2 = (e16 pq.2).2) :=
          fun ⟨h1, h2⟩ => h (e16.injective (Prod.ext h1 h2))
        rw [if_neg h, if_neg hne, mul_zero]
    have hδD_val : δ D = v 0 + v 1 + v 2 := by
      simp only [D, hδ_mul, map_mul, eval_X, e3, hδX, one_mul]; ring
    rw [had, hδD_val, h1gl]; dsimp only [Gp]
    have hiff : ((e16 pq.1).1 = (e16 pq.2).1 ∧ (e16 pq.2).2 = (e16 pq.1).2) ↔ pq.1 = pq.2 :=
      ⟨fun ⟨h1, h2⟩ => e16.injective (Prod.ext h1 h2.symm),
       fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    by_cases h : pq.1 = pq.2
    · rw [if_pos (hiff.mpr h), if_pos h, if_pos h, one_mul, hδ_mul]
      rcases e16 pq.1 with ⟨r, s⟩
      have hw_ev : ∀ a : Fin 4, eval e3 (wP a) = 1 := fun a => by fin_cases a <;> simp [wP, e3]
      have hi_ev : ∀ a : Fin 4, eval e3 (iP a) = 1 := fun a => by fin_cases a <;> simp [iP, D, e3]
      have hw_d : ∀ a : Fin 4, δ (wP a) = y a - y 3 := fun a => by
        fin_cases a <;> simp [wP, hδX, hδ_one, v]
      have hi_d : ∀ a : Fin 4, δ (iP a) = v 0 + v 1 + v 2 - (y a - y 3) := fun a => by
        fin_cases a <;> simp [iP, D, hδ_mul, e3, hδX, v] <;> ring
      rw [hw_ev, hi_ev, one_mul, one_mul, hw_d, hi_d]; ring
    · rw [if_neg (mt hiff.mp h), if_neg h, if_neg h, hδ_zero, zero_mul, add_zero]
  have hδpow : ∀ (f : MvPolynomial (Fin 3) Qbar) (k : ℕ),
      δ (f ^ k) = (k : Qbar) * eval e3 f ^ (k - 1) * δ f := fun f k => by
    induction k with
    | zero => simp [hδ_one]
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, hδ_mul, ih, Nat.add_sub_cancel, Nat.add_sub_cancel,
          map_pow, pow_succ (eval e3 f) k]
        push_cast; ring
  have hδprod := eval_derivation_prod e3 v Gp D
    (fun ij => adMat (Matrix.diagonal y) ij.1 ij.2) hδG_ev hδG
  have hq_exp : ∀ Xd : Fin 16 × Fin 16 → Qbar,
      (∀ m ∈ p.support, δ (∏ ij ∈ m.support, Gp ij ^ m ij) =
        ((m.support.sum fun ij => m ij : ℕ) : Qbar) *
          (∏ ij ∈ m.support, glEntry (1 : GLQ 16) ij ^ m ij) * δ D +
        ∑ ij ∈ m.support, (∏ kl ∈ m.support.erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
          ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * Xd ij)) →
      δ q = (p.totalDegree : Qbar) * eval (glEntry (1 : GLQ 16)) p * δ D +
        ∑ m ∈ p.support, p.coeff m *
          ∑ ij ∈ m.support, (∏ kl ∈ m.support.erase ij, glEntry (1 : GLQ 16) kl ^ m kl) *
            ((m ij : Qbar) * glEntry (1 : GLQ 16) ij ^ (m ij - 1) * Xd ij) := by
    intro Xd hdm_all
    have hfirst : (∑ m ∈ p.support, p.coeff m *
        ∏ ij ∈ m.support, glEntry (1 : GLQ 16) ij ^ m ij) = eval (glEntry (1 : GLQ 16)) p := by
      rw [MvPolynomial.eval_eq' (glEntry (1 : GLQ 16)) p]
      exact Finset.sum_congr rfl fun m _ => congr_arg (p.coeff m * ·)
        (Finset.prod_subset (Finset.subset_univ _) fun ij _ hij => by
          rw [Finsupp.notMem_support_iff.mp hij, pow_zero])
    rw [← hfirst, Finset.mul_sum p.support _ (p.totalDegree : Qbar),
      Finset.sum_mul p.support _ (δ D), ← Finset.sum_add_distrib]
    refine (hδ_sum p.support (fun m => C (p.coeff m) *
      (D ^ (p.totalDegree - m.sum fun _ e => e) * ∏ ij ∈ m.support, Gp ij ^ m ij))).trans ?_
    refine Finset.sum_congr rfl fun m hm => ?_
    have hpr1 : eval e3 (∏ ij ∈ m.support, Gp ij ^ m ij) =
        ∏ ij ∈ m.support, glEntry (1 : GLQ 16) ij ^ m ij := by
      rw [map_prod]; exact Finset.prod_congr rfl fun ij _ => by rw [map_pow, hδG_ev]
    rw [hδ_mul, eval_C, hδ_C, mul_zero, add_zero, hδ_mul, map_pow, hδD, one_pow, one_mul,
      hpr1, hδpow D, hδD, one_pow, mul_one, hdm_all m hm]
    have hsub : ((p.totalDegree - m.sum fun _ e => e : ℕ) : Qbar) +
        ((m.support.sum fun ij => m ij : ℕ) : Qbar) = (p.totalDegree : Qbar) := by
      rw [← Nat.cast_add]
      exact congr_arg Nat.cast (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm))
    linear_combination p.coeff m * (∏ ij ∈ m.support, glEntry (1 : GLQ 16) ij ^ m ij) * δ D * hsub
  have hδq := hq_exp (fun ij => adMat (Matrix.diagonal y) ij.1 ij.2)
    (fun m _ => hδprod m.support m)
  rw [hq0, hδ_zero, hp 1 diagPGLSubgroup.one_mem, mul_zero, zero_mul, zero_add] at hδq
  exact (polyDiffAt_one_eq_support p (adMat (Matrix.diagonal y))).trans hδq.symm

lemma diag_lie_eq_span_wt (H' : Subgroup (GLQ 16))
    (hH'c : IsGLZariskiClosed (H' : Set (GLQ 16)))
    (hTH' : splitTorSubgroup ≤ H')
    (hTmax : ∀ S : Subgroup (GLQ 16), IsGeomTorus S → splitTorSubgroup ≤ S → S ≤ H' →
      S = splitTorSubgroup)
    (y : Fin 4 → Qbar) (htr : (Matrix.diagonal y).trace = 0)
    (hlie : adMat (Matrix.diagonal y) ∈ glLie H') :
    ∃ t : Qbar, ∀ i : Fin 4, y i = t * (wtVec i : Qbar) := by
  let M : Subgroup (Fin 3 → Qbarˣ) := (H' ⊓ diagPGLSubgroup).comap dgEmbed
  have hM_orth : ∀ a ∈ charLat3 M, 5 * a 0 - 3 * a 1 + 2 * a 2 = 0 := by
    intro a ha
    let u2 : Qbarˣ := Units.mk0 2 (by norm_num)
    have hmem : ![u2 ^ (5 : ℤ), u2 ^ (-3 : ℤ), u2 ^ (2 : ℤ)] ∈ M := by
      change dgEmbed _ ∈ H' ⊓ diagPGLSubgroup
      rw [← splitTor_eq_dgEmbed u2]
      exact ⟨hTH' ((mem_splitTorSubgroup_iff _).mpr ⟨u2, rfl⟩),
        (mem_diagPGL_iff _).mpr ⟨_, splitTor_eq_dgEmbed u2⟩⟩
    have h1 := ha _ hmem
    have h1' : u2 ^ (5 * a 0 + -3 * a 1 + 2 * a 2) = 1 := by
      simpa only [charEval3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        show ![u2 ^ (5 : ℤ), u2 ^ (-3 : ℤ), u2 ^ (2 : ℤ)] 2 = u2 ^ (2 : ℤ) from rfl,
        ← zpow_mul, ← zpow_add] using h1
    have h0 := two_unit_zpow_eq_one h1'
    omega
  rcases exists_two_indep_charLat3 H' hH'c hTH' hTmax with ⟨a, ha, b, hb, hdet_ab⟩
  have hlie_inf : adMat (Matrix.diagonal y) ∈ glLie (H' ⊓ diagPGLSubgroup) := by
    rw [glLie_inf H' diagPGLSubgroup hH'c isGLZariskiClosed_diagPGL]
    exact ⟨hlie, adMat_diag_mem_glLie_diagPGL y⟩
  -- Differentiate `charEval3 c = 1` for any `c ∈ charLat3 M`.
  have hdiff_char : ∀ c ∈ charLat3 M,
      (c 0 : Qbar) * (y 0 - y 3) + (c 1 : Qbar) * (y 1 - y 3) +
        (c 2 : Qbar) * (y 2 - y 3) = 0 := by
    intro c hc
    let xP : Fin 3 → Poly 16 := fun i =>
      MvPolynomial.X (idx16 i.castSucc 3, idx16 i.castSucc 3)
    let p : Poly 16 :=
      (∏ i : Fin 3, xP i ^ (c i).toNat) - (∏ i : Fin 3, xP i ^ (-c i).toNat)
    have hp : p ∈ glIdeal ((H' ⊓ diagPGLSubgroup : Subgroup (GLQ 16)) : Set (GLQ 16)) := by
      intro g hg
      rcases (mem_diagPGL_iff g).mp hg.2 with ⟨d, rfl⟩
      have hd1 := congr_arg Units.val (hc d hg)
      change (Units.coeHom Qbar) (∏ i : Fin 3, d i ^ c i) = 1 at hd1
      simp only [map_prod, Units.coeHom_apply, Units.val_zpow_eq_zpow_val] at hd1
      have hpos_neg : ∀ i : Fin 3, (d i).1 ^ (c i).toNat =
          (d i).1 ^ c i * (d i).1 ^ (-c i).toNat := fun i => by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (d i).ne_zero]
        congr 1; omega
      simp only [p, xP, map_sub, map_prod, map_pow, eval_X, glEntry, dgEmbed_entry_diag,
        hpos_neg, Finset.prod_mul_distrib, hd1, one_mul, sub_self]
    have h0 := hlie_inf p hp
    have hpow : ∀ (i : Fin 3) (k : ℕ),
        polyDiffAt 1 (xP i ^ k) (adMat (Matrix.diagonal y)) =
          (k : Qbar) * (y i.castSucc - y 3) := by
      intro i k
      have hx1 : eval (glEntry (1 : GLQ 16)) (xP i) = 1 := by simp [xP, glEntry]
      have hdx : polyDiffAt 1 (xP i) (adMat (Matrix.diagonal y)) = y i.castSucc - y 3 := by
        rw [polyDiffAt_X, ← actMat_eMat (adMat (Matrix.diagonal y)), actMat_adMat]
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, eMat_apply]
      induction k with
      | zero => simp [polyDiffAt]
      | succ k ih =>
        rw [pow_succ, polyDiffAt_mul, hx1, map_pow, hx1, one_pow, one_mul, one_mul, ih, hdx]
        push_cast; ring
    have hprod3 : ∀ e : Fin 3 → ℕ,
        polyDiffAt 1 (∏ i : Fin 3, xP i ^ e i) (adMat (Matrix.diagonal y)) =
          (e 0 : Qbar) * (y 0 - y 3) + (e 1 : Qbar) * (y 1 - y 3) +
            (e 2 : Qbar) * (y 2 - y 3) := fun e => by
      have hx1 : ∀ i, eval (glEntry (1 : GLQ 16)) (xP i) = 1 := fun i => by simp [xP, glEntry]
      rw [Fin.prod_univ_three, polyDiffAt_mul, polyDiffAt_mul]
      simp only [map_mul, map_pow, hx1, one_pow, one_mul, hpow, Fin.castSucc_zero,
        Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
      ring
    have hsub : polyDiffAt 1 p (adMat (Matrix.diagonal y)) =
        polyDiffAt 1 (∏ i : Fin 3, xP i ^ (c i).toNat) (adMat (Matrix.diagonal y)) -
        polyDiffAt 1 (∏ i : Fin 3, xP i ^ (-c i).toNat) (adMat (Matrix.diagonal y)) := by
      simp [p, polyDiffAt, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hprod3, hprod3] at h0
    have hint : ∀ z : ℤ, ((z.toNat : ℕ) : Qbar) - (((-z).toNat : ℕ) : Qbar) = (z : Qbar) := by
      intro z
      have hz : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
      exact_mod_cast hz
    linear_combination h0 - (y 0 - y 3) * hint (c 0) - (y 1 - y 3) * hint (c 1) -
      (y 2 - y 3) * hint (c 2)
  have heqA := hdiff_char a ha
  have heqB := hdiff_char b hb
  have horA : (5 : Qbar) * (a 0 : Qbar) - 3 * (a 1 : Qbar) + 2 * (a 2 : Qbar) = 0 := by
    exact_mod_cast hM_orth a ha
  have horB : (5 : Qbar) * (b 0 : Qbar) - 3 * (b 1 : Qbar) + 2 * (b 2 : Qbar) = 0 := by
    exact_mod_cast hM_orth b hb
  have hdetQ : (a 0 : Qbar) * (b 1 : Qbar) - (a 1 : Qbar) * (b 0 : Qbar) ≠ 0 := by
    exact_mod_cast hdet_ab
  let t : Qbar := (2 : Qbar)⁻¹ * (y 2 - y 3)
  have hv2 : y 2 - y 3 = 2 * t := by simp only [t]; ring
  have hv0 : y 0 - y 3 = 5 * t := by
    apply mul_left_cancel₀ hdetQ
    linear_combination (b 1 : Qbar) * heqA - (a 1 : Qbar) * heqB +
      t * ((a 1 : Qbar) * horB - (b 1 : Qbar) * horA) +
      ((a 1 : Qbar) * (b 2 : Qbar) - (b 1 : Qbar) * (a 2 : Qbar)) * hv2
  have hv1 : y 1 - y 3 = -3 * t := by
    apply mul_left_cancel₀ hdetQ
    linear_combination -(b 0 : Qbar) * heqA + (a 0 : Qbar) * heqB +
      t * ((b 0 : Qbar) * horA - (a 0 : Qbar) * horB) +
      ((b 0 : Qbar) * (a 2 : Qbar) - (a 0 : Qbar) * (b 2 : Qbar)) * hv2
  have hsum : y 0 + y 1 + y 2 + y 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four, add_assoc] using htr
  have hy3 : y 3 = -t := by
    have h4 : (4 : Qbar) * (y 3 + t) = 0 := by
      linear_combination hsum - hv0 - hv1 - hv2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  refine ⟨t, fun i => ?_⟩
  have hw0 : (wtVec 0 : Qbar) = 4 := by norm_num [wtVec]
  have hw1 : (wtVec 1 : Qbar) = -4 := by norm_num [wtVec]
  have hw2 : (wtVec 2 : Qbar) = 1 := by rw [show wtVec 2 = 1 from rfl]; norm_num
  have hw3 : (wtVec 3 : Qbar) = -1 := by rw [show wtVec 3 = -1 from rfl]; norm_num
  fin_cases i
  · rw [Fin.zero_eta, hw0]; linear_combination hv0 + hy3
  · rw [Fin.mk_one, hw1]; linear_combination hv1 + hy3
  · change y 2 = t * (wtVec 2 : Qbar); rw [hw2]; linear_combination hv2 + hy3
  · change y 3 = t * (wtVec 3 : Qbar); rw [hw3]; linear_combination hy3

/-! ### Weight decomposition, support DAG, and Borel containment -/

noncomputable def wtAct2 (Y : MatQ 4) : MatQ 4 :=
  Matrix.of fun r s => (2 : Qbar) ^ (wtVec r - wtVec s) * Y r s

lemma wtAct2_eq_conj (Y : MatQ 4) :
    let u2 : Qbarˣ := Units.mk0 2 (by norm_num)
    (splitTorGL u2 : MatQ 4) * Y * (((splitTorGL u2)⁻¹ : GLQ 4) : MatQ 4) = wtAct2 Y := by
  intro u2; ext r s
  change ((Matrix.diagonal fun i => (u2 ^ wtVec i).1) * Y *
    (Matrix.diagonal fun i => ((u2 ^ wtVec i)⁻¹).1)) r s = _
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, wtAct2, of_apply,
    Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, u2, Units.val_mk0,
    zpow_sub₀ (by norm_num : (2 : Qbar) ≠ 0), div_eq_mul_inv]
  ring

def allWeights : Finset ℤ := {0, 2, -2, 3, -3, 5, -5, 8, -8}

lemma wt_diff_mem (r s : Fin 4) : wtVec r - wtVec s ∈ allWeights := by
  fin_cases r <;> fin_cases s <;> simp [wtVec, allWeights]

lemma two_zpow_ne {α β : ℤ} (h : α ≠ β) : (2 : Qbar) ^ α ≠ (2 : Qbar) ^ β := by
  intro heq
  let u2 : Qbarˣ := Units.mk0 2 (by norm_num)
  have h1 : u2 ^ (α - β) = 1 := Units.ext (by
    rw [Units.val_zpow_eq_zpow_val, Units.val_one]
    change (2 : Qbar) ^ (α - β) = 1
    rw [zpow_sub₀ (by norm_num), heq, div_self (zpow_ne_zero _ (by norm_num))])
  exact h (sub_eq_zero.mp (two_unit_zpow_eq_one h1))

lemma exists_wtProj (𝔥 : Set (MatQ 4))
    (hadd : ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A + B ∈ 𝔥)
    (hsmul : ∀ (c : Qbar), ∀ A ∈ 𝔥, c • A ∈ 𝔥)
    (hact : ∀ A ∈ 𝔥, wtAct2 A ∈ 𝔥)
    (Y : MatQ 4) (hY : Y ∈ 𝔥) (α : ℤ) :
    ∃ A ∈ 𝔥, ∀ r s : Fin 4, A r s = if wtVec r - wtVec s = α then Y r s else 0 := by
  have hstep : ∀ (S : Finset ℤ), α ∉ S →
      ∃ A ∈ 𝔥, ∀ r s : Fin 4,
        A r s = (∏ β ∈ S, (((2 : Qbar) ^ α - (2 : Qbar) ^ β)⁻¹ *
          ((2 : Qbar) ^ (wtVec r - wtVec s) - (2 : Qbar) ^ β))) * Y r s := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨Y, hY, fun r s => by simp⟩
    | insert β S hβS ih =>
      intro hα
      have hαβ : α ≠ β := fun h => hα (h ▸ Finset.mem_insert_self β S)
      have hαS : α ∉ S := fun h => hα (Finset.mem_insert_of_mem h)
      rcases ih hαS with ⟨A, hA, hAeq⟩
      let c : Qbar := ((2 : Qbar) ^ α - (2 : Qbar) ^ β)⁻¹
      let B : MatQ 4 := c • (wtAct2 A + (-(2 : Qbar) ^ β) • A)
      have hB : B ∈ 𝔥 := hsmul c _ (hadd _ (hact A hA) _ (hsmul _ A hA))
      refine ⟨B, hB, fun r s => ?_⟩
      simp only [B, c, wtAct2, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul,
        hAeq r s, Finset.prod_insert hβS]
      ring
  rcases hstep (allWeights.erase α) (Finset.notMem_erase α _) with ⟨A, hA, hAeq⟩
  refine ⟨A, hA, fun r s => ?_⟩
  rw [hAeq r s]
  by_cases h : wtVec r - wtVec s = α
  · rw [if_pos h, h, Finset.prod_eq_one fun β hβ => inv_mul_cancel₀
      (sub_ne_zero.mpr (two_zpow_ne (Finset.ne_of_mem_erase hβ).symm)), one_mul]
  · rw [if_neg h, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, wt_diff_mem r s⟩)
      (by rw [sub_self, mul_zero]), zero_mul]

/-- Acyclicity of the off-diagonal support of `𝔥` and resulting permutation `σ : Perm (Fin 4)`
putting every matrix in `𝔥` into `σ`-upper-triangular form. -/
lemma perm_of_no_234_cycle (Edge : Fin 4 → Fin 4 → Prop)
    (hirr : ∀ a, ¬ Edge a a)
    (hno2 : ∀ a b, Edge a b → ¬ Edge b a)
    (hno3 : ∀ a b c, Edge a b → Edge b c → Edge c a → False)
    (hno4 : ∀ a b c d, Edge a b → Edge b c → Edge c d → Edge d a → False) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4, j < i → ¬ Edge (σ i) (σ j) := by
  have hsink : ∀ S : Finset (Fin 4), S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ Edge x y := by
    intro S hSne
    by_contra hall; push Not at hall
    rcases hSne with ⟨x₀, hx₀⟩
    classical
    let nxt : Fin 4 → Fin 4 := fun x => if hx : x ∈ S then (hall x hx).choose else x₀
    have hnxtS : ∀ x ∈ S, nxt x ∈ S := fun x hx => by
      simp only [nxt, dif_pos hx]; exact (hall x hx).choose_spec.1
    have hnxtE : ∀ x ∈ S, Edge x (nxt x) := fun x hx => by
      simp only [nxt, dif_pos hx]; exact (hall x hx).choose_spec.2
    let seq : ℕ → Fin 4 := fun m => (nxt^[m]) x₀
    have hseq : ∀ m, seq (m + 1) = nxt (seq m) := fun m =>
      Function.iterate_succ_apply' nxt m x₀
    have hmem : ∀ m, seq m ∈ S := fun m => by
      induction m with
      | zero => exact hx₀
      | succ m ih => rw [hseq]; exact hnxtS _ ih
    have hedge : ∀ m, Edge (seq m) (seq (m + 1)) := fun m => by
      rw [hseq]; exact hnxtE _ (hmem m)
    have hnot_inj : ¬ Function.Injective (fun i : Fin 5 => seq i.1) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    simp only [Function.Injective, not_forall] at hnot_inj
    rcases hnot_inj with ⟨i, j, hij, hne⟩
    have hex_pair : ∃ a b : Fin 5, a.1 < b.1 ∧ seq a.1 = seq b.1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    rcases hex_pair with ⟨a, b, hlt, heq⟩
    have hd : b.1 - a.1 = 1 ∨ b.1 - a.1 = 2 ∨ b.1 - a.1 = 3 ∨ b.1 - a.1 = 4 := by omega
    rcases hd with h1 | h2 | h3 | h4
    · have hb : b.1 = a.1 + 1 := by omega
      have he := hedge a.1; rw [← hb, ← heq] at he; exact hirr _ he
    · have hb : b.1 = a.1 + 2 := by omega
      have e1 := hedge a.1; have e2 := hedge (a.1 + 1)
      rw [show a.1 + 1 + 1 = b.1 from by omega, ← heq] at e2
      exact hno2 _ _ e1 e2
    · have e1 := hedge a.1; have e2 := hedge (a.1 + 1); have e3 := hedge (a.1 + 2)
      rw [show a.1 + 2 + 1 = b.1 from by omega, ← heq] at e3
      exact hno3 _ _ _ e1 e2 e3
    · have e1 := hedge a.1; have e2 := hedge (a.1 + 1)
      have e3 := hedge (a.1 + 2); have e4 := hedge (a.1 + 3)
      rw [show a.1 + 3 + 1 = b.1 from by omega, ← heq] at e4
      exact hno4 _ _ _ _ e1 e2 e3 e4
  -- 6. Build the topological ordering `σ : Perm (Fin 4)` (choosing sinks from index 3 down to 0).
  rcases hsink Finset.univ Finset.univ_nonempty with ⟨v₃, _, hv₃⟩
  let S₃ := (Finset.univ : Finset (Fin 4)).erase v₃
  have hS₃ : S₃.card = 3 := by simp [S₃]
  rcases hsink S₃ (Finset.card_pos.mp (by omega)) with ⟨v₂, hv₂S, hv₂⟩
  let S₂ := S₃.erase v₂
  have hS₂ : S₂.card = 2 := by rw [Finset.card_erase_of_mem hv₂S, hS₃]
  rcases hsink S₂ (Finset.card_pos.mp (by omega)) with ⟨v₁, hv₁S, hv₁⟩
  let S₁ := S₂.erase v₁
  have hS₁ : S₁.card = 1 := by rw [Finset.card_erase_of_mem hv₁S, hS₂]
  rcases Finset.card_eq_one.mp hS₁ with ⟨v₀, hv₀eq⟩
  have hv₀S : v₀ ∈ S₁ := by rw [hv₀eq]; exact Finset.mem_singleton_self v₀
  let f : Fin 4 → Fin 4 := ![v₀, v₁, v₂, v₃]
  have hv₂3 : v₂ ≠ v₃ := Finset.ne_of_mem_erase hv₂S
  have hv₁2 : v₁ ≠ v₂ := Finset.ne_of_mem_erase hv₁S
  have hv₁3 : v₁ ≠ v₃ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₁S)
  have hv₀1 : v₀ ≠ v₁ := Finset.ne_of_mem_erase hv₀S
  have hv₀2 : v₀ ≠ v₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₀S)
  have hv₀3 : v₀ ≠ v₃ :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₀S))
  have hfinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hv₂3, Ne.symm hv₁2, Ne.symm hv₁3,
      Ne.symm hv₀1, Ne.symm hv₀2, Ne.symm hv₀3]
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, fun i j hji he => ?_⟩
  have hef : Edge (f i) (f j) := he
  have hv₀S₂ : v₀ ∈ S₂ := Finset.mem_of_mem_erase hv₀S
  have hv₀S₃ : v₀ ∈ S₃ := Finset.mem_of_mem_erase hv₀S₂
  have hv₁S₃ : v₁ ∈ S₃ := Finset.mem_of_mem_erase hv₁S
  have hcases : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by
    have := i.2; have := j.2; have := Fin.lt_def.mp hji
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv₁ v₀ hv₀S₂ hef
  · exact hv₂ v₀ hv₀S₃ hef
  · exact hv₂ v₁ hv₁S₃ hef
  · exact hv₃ v₀ (Finset.mem_univ _) hef
  · exact hv₃ v₁ (Finset.mem_univ _) hef
  · exact hv₃ v₂ (Finset.mem_univ _) hef

lemma wtVec_injective : Function.Injective wtVec := fun a b h => by
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [wtVec] at h)

lemma wtVec_add_eq_add (r s t k : Fin 4) (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hsum : wtVec r + wtVec t = wtVec s + wtVec k) :
    ((r = 0 ∧ t = 1 ∨ r = 1 ∧ t = 0) ∨ (r = 2 ∧ t = 3 ∨ r = 3 ∧ t = 2)) ∧
    k ≠ r ∧ k ≠ s ∧ k ≠ t := by
  have hwi : ∀ i : Fin 4, wtVec i =
      if i.1 = 0 then 4 else if i.1 = 1 then -4 else if i.1 = 2 then 1 else -1 := fun i => by
    fin_cases i <;> rfl
  rw [hwi r, hwi s, hwi t, hwi k] at hsum
  have hr2 := r.2; have hs2 := s.2; have ht2 := t.2; have hk2 := k.2
  have hrs' := Fin.val_ne_of_ne hrs
  have hst' := Fin.val_ne_of_ne hst
  have hrt' := Fin.val_ne_of_ne hrt
  have hkn : k.1 ≠ r.1 ∧ k.1 ≠ s.1 ∧ k.1 ≠ t.1 := by omega
  have hrt0 : (r.1 = 0 ∧ t.1 = 1) ∨ (r.1 = 1 ∧ t.1 = 0) ∨
      (r.1 = 2 ∧ t.1 = 3) ∨ (r.1 = 3 ∧ t.1 = 2) := by
    by_contra hbad; omega
  refine ⟨?_, fun e => hkn.1 (congr_arg Fin.val e), fun e => hkn.2.1 (congr_arg Fin.val e),
    fun e => hkn.2.2 (congr_arg Fin.val e)⟩
  rcases hrt0 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
  · exact Or.inl (Or.inr ⟨Fin.ext a, Fin.ext b⟩)
  · exact Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext a, Fin.ext b⟩)

lemma exists_upper_tri_perm (𝔥 : Set (MatQ 4))
    (hadd : ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A + B ∈ 𝔥)
    (hsmul : ∀ (c : Qbar), ∀ A ∈ 𝔥, c • A ∈ 𝔥)
    (hbr : ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ 𝔥)
    (hact : ∀ A ∈ 𝔥, wtAct2 A ∈ 𝔥)
    (hdiag : ∀ A ∈ 𝔥, (∀ r s, r ≠ s → A r s = 0) →
      ∃ t : Qbar, ∀ i : Fin 4, A i i = t * (wtVec i : Qbar)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ Y ∈ 𝔥, ∀ i j : Fin 4, j < i → Y (σ i) (σ j) = 0 := by
  let Edge : Fin 4 → Fin 4 → Prop := fun r s => r ≠ s ∧ ∃ Y ∈ 𝔥, Y r s ≠ 0
  -- 1. No 2-cycles: `Edge r s → ¬ Edge s r`.
  have hno2 : ∀ r s : Fin 4, Edge r s → ¬ Edge s r := by
    rintro r s ⟨hrs, Y, hY, hYrs⟩ ⟨_, Z, hZ, hZsr⟩
    let α : ℤ := wtVec r - wtVec s
    rcases exists_wtProj 𝔥 hadd hsmul hact Y hY α with ⟨A, hA, hAeq⟩
    rcases exists_wtProj 𝔥 hadd hsmul hact Z hZ (-α) with ⟨B, hB, hBeq⟩
    have hAB_diag : ∀ i j : Fin 4, i ≠ j → (A * B - B * A) i j = 0 := by
      intro i j hij
      have hne : wtVec i ≠ wtVec j := by
        fin_cases i <;> fin_cases j <;> simp_all [wtVec]
      simp only [Matrix.sub_apply, Matrix.mul_apply, hAeq, hBeq]
      refine sub_eq_zero.mpr ((Finset.sum_eq_zero fun k _ => ?_).trans
        (Finset.sum_eq_zero fun k _ => ?_).symm)
      · by_cases h1 : wtVec i - wtVec k = α
        · have h2 : wtVec k - wtVec j ≠ -α := fun h2 => hne (by linarith)
          simp [h2]
        · simp [h1]
      · by_cases h1 : wtVec i - wtVec k = -α
        · have h2 : wtVec k - wtVec j ≠ α := fun h2 => hne (by linarith)
          simp [h2]
        · simp [h1]
    rcases hdiag _ (hbr A hA B hB) hAB_diag with ⟨t, ht⟩
    have hprod : Y r s * Z s r ≠ 0 := mul_ne_zero hYrs hZsr
    have hdiag_val : ∀ i : Fin 4,
        (∑ k : Fin 4, if wtVec i - wtVec k = α then Y i k * Z k i else 0) -
        (∑ k : Fin 4, if wtVec k - wtVec i = α then Z i k * Y k i else 0) =
        t * (wtVec i : Qbar) := fun i => by
      rw [← ht i, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [hAeq, hBeq]
        by_cases h : wtVec i - wtVec k = α
        · have h' : wtVec k - wtVec i = -α := by omega
          simp only [if_pos h, if_pos h']
        · simp only [if_neg h, zero_mul]
      · rw [hBeq, hAeq]
        by_cases h : wtVec k - wtVec i = α
        · have h' : wtVec i - wtVec k = -α := by omega
          simp only [if_pos h, if_pos h']
        · have h' : wtVec i - wtVec k ≠ -α := by omega
          simp only [if_neg h, if_neg h', zero_mul]
    have hwi : ∀ i : Fin 4, wtVec i =
        if i.1 = 0 then 4 else if i.1 = 1 then -4 else if i.1 = 2 then 1 else -1 := fun i => by
      fin_cases i <;> rfl
    have hwinj : Function.Injective wtVec := fun a b h => by
      rw [hwi a, hwi b] at h; have := a.2; have := b.2; apply Fin.ext; omega
    have hα_cases : α = 8 ∨ α = -8 ∨ α = 2 ∨ α = -2 ∨ α = 5 ∨ α = -5 ∨ α = 3 ∨ α = -3 := by
      have hαeq : α = wtVec r - wtVec s := rfl
      rw [hwi r, hwi s] at hαeq
      have := r.2; have := s.2; have := Fin.val_ne_of_ne hrs; omega
    have ht0 : t = 0 := by
      have h0 := hdiag_val 0; have h2 := hdiag_val 2; have h3 := hdiag_val 3
      have hw0 : wtVec 0 = 4 := rfl; have hw1 : wtVec 1 = -4 := rfl
      have hw2 : wtVec 2 = 1 := rfl; have hw3 : wtVec 3 = -1 := rfl
      simp only [Fin.sum_univ_four, hw0, hw1, hw2, hw3] at h0 h2 h3
      rcases hα_cases with hα | hα | hα | hα | hα | hα | hα | hα
      · rw [hα] at h2; norm_num at h2; exact h2.symm
      · rw [hα] at h2; norm_num at h2; exact h2.symm
      · rw [hα] at h0; norm_num at h0; exact h0
      · rw [hα] at h0; norm_num at h0; exact h0
      · rw [hα] at h0 h3; norm_num at h0 h3
        exact mul_left_cancel₀ (by norm_num : (3 : Qbar) ≠ 0) (by linear_combination h3 - h0)
      · rw [hα] at h0 h3; norm_num at h0 h3
        exact mul_left_cancel₀ (by norm_num : (3 : Qbar) ≠ 0) (by linear_combination -h0 - h3)
      · rw [hα] at h0 h2; norm_num at h0 h2
        exact mul_left_cancel₀ (by norm_num : (5 : Qbar) ≠ 0) (by linear_combination -h0 - h2)
      · rw [hα] at h0 h2; norm_num at h0 h2
        exact mul_left_cancel₀ (by norm_num : (5 : Qbar) ≠ 0) (by linear_combination -h0 - h2)
    have hr := hdiag_val r
    rw [ht0, zero_mul] at hr
    have h1s : (∑ k : Fin 4, if wtVec r - wtVec k = α then Y r k * Z k r else 0) =
        Y r s * Z s r := by
      rw [Finset.sum_eq_single s _ (by simp)]
      · exact if_pos rfl
      · intro k _ hks; refine if_neg fun h => hks (hwinj (by simp only [α] at h; omega))
    have h2s : (∑ k : Fin 4, if wtVec k - wtVec r = α then Z r k * Y k r else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => if_neg fun h => by
        have h2w : wtVec k + wtVec s = 2 * wtVec r := by simp only [α] at h; omega
        rw [hwi k, hwi s, hwi r] at h2w
        have := k.2; have := s.2; have := r.2; have := Fin.val_ne_of_ne hrs; omega
    rw [h1s, h2s, sub_zero] at hr
    exact hprod hr
  -- 2. Bracket composition: `Edge r s → Edge s t → r ≠ t` gives `Edge r t` whenever no
  --    canceling fourth vertex `k` has both `wtVec r + wtVec t = wtVec s + wtVec k` and `Edge k t`.
  have hcomp : ∀ r s t : Fin 4, Edge r s → Edge s t → r ≠ t →
      (∀ k : Fin 4, wtVec r + wtVec t = wtVec s + wtVec k → ¬ Edge k t) → Edge r t := by
    rintro r s t ⟨hrs, Y, hY, hYrs⟩ ⟨hst, Z, hZ, hZst⟩ hrt hnok
    let α := wtVec r - wtVec s
    let β := wtVec s - wtVec t
    rcases exists_wtProj 𝔥 hadd hsmul hact Y hY α with ⟨A, hA, hAeq⟩
    rcases exists_wtProj 𝔥 hadd hsmul hact Z hZ β with ⟨B, hB, hBeq⟩
    refine ⟨hrt, A * B - B * A, hbr A hA B hB, ?_⟩
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hfirst : ∑ k : Fin 4, A r k * B k t = Y r s * Z s t := by
      rw [Finset.sum_eq_single s _ (by simp)]
      · simp [hAeq, hBeq, α, β]
      · intro k _ hks
        rw [hAeq]
        have hne : wtVec r - wtVec k ≠ α := by
          simp only [α]; intro h
          exact hks (wtVec_injective (by omega))
        rw [if_neg hne, zero_mul]
    have hsecond : ∑ k : Fin 4, B r k * A k t = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [hBeq, hAeq]
        by_cases h1 : wtVec r - wtVec k = β
        · have hsum : wtVec r + wtVec t = wtVec s + wtVec k := by simp only [β] at h1; linarith
          have h2 : wtVec k - wtVec t = α := by simp only [α]; linarith
          have hkt : k ≠ t := fun h => by
            subst h; exact hrs (wtVec_injective (by omega)).symm
          have hYkt : Y k t = 0 := by
            by_contra hne; exact hnok k hsum ⟨hkt, Y, hY, hne⟩
          simp [h1, h2, hYkt]
        · simp [h1]
    rw [hfirst, hsecond, sub_zero]
    exact mul_ne_zero hYrs hZst
  have hwt_sum := wtVec_add_eq_add
  -- 3. No 3-cycles.
  have hno3 : ∀ a b c : Fin 4, Edge a b → Edge b c → Edge c a → False := by
    intro a b c hab hbc hca
    have hab' := hab.1; have hbc' := hbc.1; have hca' := hca.1
    let isOpp : Fin 4 → Fin 4 → Prop := fun x y =>
      (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3 ∨ x = 3 ∧ y = 2)
    have hnotall : ¬ (isOpp a c ∧ isOpp b a ∧ isOpp c b) := by
      have := a.2; have := b.2; have := c.2
      simp only [isOpp, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
      omega
    by_cases h1 : ¬ isOpp a c
    · exact hno2 a c (hcomp a b c hab hbc hca'.symm fun k hk _ =>
        h1 (hwt_sum a b c k hab' hbc' hca'.symm hk).1) hca
    · by_cases h2 : ¬ isOpp b a
      · exact hno2 b a (hcomp b c a hbc hca hab'.symm fun k hk _ =>
          h2 (hwt_sum b c a k hbc' hca' hab'.symm hk).1) hab
      · have h3 : ¬ isOpp c b := fun h3 => hnotall ⟨not_not.mp h1, not_not.mp h2, h3⟩
        exact hno2 c b (hcomp c a b hca hab hbc'.symm fun k hk _ =>
          h3 (hwt_sum c a b k hca' hab' hbc'.symm hk).1) hbc
  -- 4. No 4-cycles (with pairwise distinct vertices, and hence any 4-cycle since no 2-cycles).
  have hno4 : ∀ a b c d : Fin 4, Edge a b → Edge b c → Edge c d → Edge d a → False := by
    intro a b c d hab hbc hcd hda
    by_cases hac : a = c
    · subst hac; exact hno2 a b hab hbc
    by_cases hbd : b = d
    · subst hbd; exact hno2 b c hbc hcd
    have h4th : ∀ x y z w k : Fin 4,
        x ≠ y → y ≠ z → z ≠ w → w ≠ x → x ≠ z → y ≠ w →
        k ≠ x → k ≠ y → k ≠ z → k = w := by
      intro x y z w k h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp only [ne_eq, Fin.ext_iff] at *; omega
    have he_ac : Edge a c := hcomp a b c hab hbc hac fun k hk => by
      rcases hwt_sum a b c k hab.1 hbc.1 hac hk with ⟨_, hka, hkb, hkc⟩
      rw [h4th a b c d k hab.1 hbc.1 hcd.1 hda.1 hac hbd hka hkb hkc]; exact hno2 c d hcd
    have he_ca : Edge c a := hcomp c d a hcd hda (Ne.symm hac) fun k hk => by
      rcases hwt_sum c d a k hcd.1 hda.1 (Ne.symm hac) hk with ⟨_, hkc, hkd, hka⟩
      rw [h4th c d a b k hcd.1 hda.1 hab.1 hbc.1 (Ne.symm hac) (Ne.symm hbd) hkc hkd hka]
      exact hno2 a b hab
    exact hno2 a c he_ac he_ca
  rcases perm_of_no_234_cycle Edge (fun a h => h.1 rfl) hno2 hno3 hno4 with ⟨σ, hσ⟩
  refine ⟨σ, fun Y hY i j hji => ?_⟩
  by_contra hne
  exact hσ i j hji ⟨σ.injective.ne hji.ne', Y, hY, hne⟩

/-! ### Flag Borel subgroup `B_σ` and its unipotent radical `U_σ` in `PGL_4` -/

def IsUpperTri (σ : Equiv.Perm (Fin 4)) (M : MatQ 4) : Prop :=
  ∀ i j : Fin 4, j < i → M (σ i) (σ j) = 0

lemma isUpperTri_mul (σ : Equiv.Perm (Fin 4)) {M N : MatQ 4}
    (hM : IsUpperTri σ M) (hN : IsUpperTri σ N) : IsUpperTri σ (M * N) := by
  intro i j hji
  rw [Matrix.mul_apply]
  have hbij : ∀ f : Fin 4 → Qbar, ∑ k, f k = ∑ k, f (σ k) := fun f =>
    (Equiv.sum_comp σ f).symm
  rw [hbij]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [hM i k hki, zero_mul]
  · rw [hN k j (by omega), mul_zero]

lemma upperTri_mul_diag (σ : Equiv.Perm (Fin 4)) {M N : MatQ 4}
    (hM : IsUpperTri σ M) (hN : IsUpperTri σ N) (i : Fin 4) :
    (M * N) (σ i) (σ i) = M (σ i) (σ i) * N (σ i) (σ i) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp σ]
  rw [Finset.sum_eq_single i _ (by simp)]
  intro k _ hki
  rcases lt_or_gt_of_ne hki with h | h
  · rw [hM i k h, zero_mul]
  · rw [hN k i h, mul_zero]

lemma isUpperTri_inv (σ : Equiv.Perm (Fin 4)) {A : GLQ 4} (hA : IsUpperTri σ (A : MatQ 4)) :
    IsUpperTri σ ((A⁻¹ : GLQ 4) : MatQ 4) := by
  have hdiag_nz : ∀ i : Fin 4, (A : MatQ 4) (σ i) (σ i) ≠ 0 := by
    intro i h0
    -- Column `σ i` of `A` lies in `span{e_{σ k} | k < i}`, giving a nontrivial kernel by induction.
    let Pmat : MatQ 4 := Matrix.of fun r s => (A : MatQ 4) (σ r) (σ s)
    have hPtri : Matrix.BlockTriangular Pmat id := fun r s hrs => hA r s hrs
    have hdetP : Pmat.det = ∏ k : Fin 4, (A : MatQ 4) (σ k) (σ k) :=
      Matrix.det_of_isUpperTriangular hPtri
    have hdetP0 : Pmat.det = 0 :=
      hdetP.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hPsub : Pmat = Matrix.reindex σ.symm σ.symm (A : MatQ 4) := by
      ext r s; simp [Pmat, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hreindex : Pmat.det = (A : MatQ 4).det := by
      rw [hPsub, Matrix.det_reindex_self]
    exact eval_detPoly_ne_zero A (by rw [eval_detPoly_mat, ← hreindex, hdetP0])
  have hAA : (A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4) = 1 := by
    change (A * A⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl
  -- Downward induction on `i : Fin 4` (`3, 2, 1, 0`).
  intro i j hji
  have hdown : ∀ (d : ℕ) (r : Fin 4), 3 - r.1 ≤ d → j < r →
      ((A⁻¹ : GLQ 4) : MatQ 4) (σ r) (σ j) = 0 := by
    intro d; induction d with
    | zero =>
      intro r hr hjr
      have hr3 : r = 3 := Fin.ext (by omega)
      subst hr3
      have h1 := congr_fun (congr_fun hAA (σ 3)) (σ j)
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ, Matrix.one_apply_ne (σ.injective.ne hjr.ne')] at h1
      rw [Finset.sum_eq_single 3
        (fun k _ hk => by rw [hA 3 k (by omega), zero_mul]) (by simp)] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hdiag_nz 3)
    | succ d ih =>
      intro r hr hjr
      by_cases hle : 3 - r.1 ≤ d
      · exact ih r hle hjr
      have h1 := congr_fun (congr_fun hAA (σ r)) (σ j)
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ, Matrix.one_apply_ne (σ.injective.ne hjr.ne')] at h1
      rw [Finset.sum_eq_single r (fun k _ hk => by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · rw [hA r k hlt, zero_mul]
        · rw [ih k (by omega) (lt_trans hjr hgt), mul_zero]) (by simp)] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hdiag_nz r)
  exact hdown (3 - i.1) i le_rfl hji

lemma strict_upperTri_pow4 (σ : Equiv.Perm (Fin 4)) {N : MatQ 4}
    (hN : ∀ i j : Fin 4, j ≤ i → N (σ i) (σ j) = 0) : N ^ 4 = 0 := by
  have hpow : ∀ (m : ℕ) (i j : Fin 4), j.1 < i.1 + m → (N ^ m) (σ i) (σ j) = 0 := by
    intro m; induction m with
    | zero =>
      intro i j h
      exact Matrix.one_apply_ne (σ.injective.ne (Fin.ne_of_val_ne (by omega)))
    | succ m ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply, ← Equiv.sum_comp σ]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkm : k.1 < i.1 + m
      · rw [ih i k hkm, zero_mul]
      · rw [hN k j (Fin.le_def.mpr (by omega)), mul_zero]
  ext r s
  rw [← σ.apply_symm_apply r, ← σ.apply_symm_apply s]
  exact hpow 4 (σ.symm r) (σ.symm s) (by omega)

noncomputable def borelPGL (σ : Equiv.Perm (Fin 4)) : Subgroup (GLQ 16) where
  carrier := {g | g ∈ pgl4.carrier ∧
    ∀ (i r s j : Fin 4), r < i → (g : MatQ 16) (idx16 (σ i) (σ j)) (idx16 (σ r) (σ s)) = 0}
  one_mem' := ⟨pgl4.carrier.one_mem, fun i r s j hri =>
    Matrix.one_apply_ne fun h => hri.ne' (σ.injective (idx16_inj h).1)⟩
  mul_mem' := fun {g₁ g₂} h₁ h₂ =>
    ⟨pgl4.carrier.mul_mem h₁.1 h₂.1, fun i r s j hri => by
      change ((g₁ : MatQ 16) * (g₂ : MatQ 16)) _ _ = 0
      rw [Matrix.mul_apply]
      have hbij : ∀ f : Fin 16 → Qbar, ∑ k, f k = ∑ a : Fin 4, ∑ b : Fin 4, f (idx16 (σ a) (σ b)) :=
        fun f => by
          rw [← Fintype.sum_prod_type']
          let eqv : Fin 16 ≃ Fin 4 × Fin 4 := e16.trans (Equiv.prodCongr σ.symm σ.symm)
          exact Fintype.sum_equiv eqv f (fun ab => f (idx16 (σ ab.1) (σ ab.2)))
            fun k => congr_arg f (by simp [eqv, idx16])
      rw [hbij]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hai : a < i
      · rw [h₁.2 i a b j hai, zero_mul]
      · rw [h₂.2 a r s b (lt_of_lt_of_le hri (not_lt.mp hai)), mul_zero]⟩
  inv_mem' := fun {g} hg => by
    refine ⟨pgl4.carrier.inv_mem hg.1, ?_⟩
    rcases (mem_pgl4_iff g).mp hg.1 with ⟨A, rfl⟩
    have hAtri : IsUpperTri σ (A : MatQ 4) := by
      intro i r hri
      have hex_s : ∃ s : Fin 4, ((A⁻¹ : GLQ 4) : MatQ 4) (σ s) (σ 0) ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := congr_fun (congr_fun (show (A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4) = 1 from by
          change (A * A⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl) (σ 0)) (σ 0)
        rw [Matrix.mul_apply, ← Equiv.sum_comp σ] at h1
        simp [hall] at h1
      rcases hex_s with ⟨s, hs⟩
      have h0 := hg.2 i r s 0 hri
      rw [conjGL_entry] at h0
      exact (mul_eq_zero.mp h0).resolve_right hs
    have hA'tri := isUpperTri_inv σ hAtri
    intro i r s j hri
    rw [← map_inv, conjGL_entry, inv_inv]
    rw [hA'tri i r hri, zero_mul]

lemma mem_borelPGL_iff (σ : Equiv.Perm (Fin 4)) (g : GLQ 16) :
    g ∈ borelPGL σ ↔ ∃ A : GLQ 4, IsUpperTri σ (A : MatQ 4) ∧ g = conjGL A := by
  constructor
  · rintro ⟨hgP, hfl⟩
    rcases (mem_pgl4_iff g).mp hgP with ⟨A, rfl⟩
    refine ⟨A, fun i r hri => ?_, rfl⟩
    have hex_s : ∃ s : Fin 4, ((A⁻¹ : GLQ 4) : MatQ 4) (σ s) (σ 0) ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := congr_fun (congr_fun (show (A : MatQ 4) * ((A⁻¹ : GLQ 4) : MatQ 4) = 1 from by
        change (A * A⁻¹ : GLQ 4).1 = 1; rw [mul_inv_cancel]; rfl) (σ 0)) (σ 0)
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ] at h1
      simp [hall] at h1
    rcases hex_s with ⟨s, hs⟩
    have h0 := hfl i r s 0 hri
    rw [conjGL_entry] at h0
    exact (mul_eq_zero.mp h0).resolve_right hs
  · rintro ⟨A, hA, rfl⟩
    refine ⟨(mem_pgl4_iff _).mpr ⟨A, rfl⟩, fun i r s j hri => ?_⟩
    rw [conjGL_entry]
    rw [hA i r hri, zero_mul]

lemma isGLZariskiClosed_borelPGL (σ : Equiv.Perm (Fin 4)) :
    IsGLZariskiClosed (borelPGL σ : Set (GLQ 16)) := by
  refine isGLZariskiClosed_inter isGLZariskiClosed_pgl4
    ⟨{p | ∃ i r s j : Fin 4, r < i ∧
      p = MvPolynomial.X (idx16 (σ i) (σ j), idx16 (σ r) (σ s))}, ?_⟩
  ext g; constructor
  · rintro hg _ ⟨i, r, s, j, hri, rfl⟩; simpa [glEntry] using hg i r s j hri
  · intro hg i r s j hri; simpa [glEntry] using hg _ ⟨i, r, s, j, hri, rfl⟩

noncomputable def unipPGL (σ : Equiv.Perm (Fin 4)) : Subgroup (GLQ 16) where
  carrier := {g | g ∈ borelPGL σ ∧
    ∀ i : Fin 4, (g : MatQ 16) (idx16 (σ 0) (σ i)) (idx16 (σ 0) (σ i)) = 1}
  one_mem' := ⟨(borelPGL σ).one_mem, fun _ => Matrix.one_apply_eq _⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hb₁, hu₁⟩ ⟨hb₂, hu₂⟩
    rcases (mem_borelPGL_iff σ g₁).mp hb₁ with ⟨A₁, hA₁, rfl⟩
    rcases (mem_borelPGL_iff σ g₂).mp hb₂ with ⟨A₂, hA₂, rfl⟩
    have hd : ∀ (A : GLQ 4),
        (∀ i, (conjGL A : MatQ 16) (idx16 (σ 0) (σ i)) (idx16 (σ 0) (σ i)) = 1) →
        ∀ i, (A : MatQ 4) (σ 0) (σ 0) * ((A⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 :=
      fun A h i => by simpa only [conjGL_entry] using h i
    refine ⟨(borelPGL σ).mul_mem hb₁ hb₂, fun i => ?_⟩
    rw [← map_mul, conjGL_entry]
    rw [_root_.mul_inv_rev]
    change ((A₁ : MatQ 4) * (A₂ : MatQ 4)) (σ 0) (σ 0) *
      (((A₂⁻¹ : GLQ 4) : MatQ 4) * ((A₁⁻¹ : GLQ 4) : MatQ 4)) (σ i) (σ i) = 1
    rw [upperTri_mul_diag σ hA₁ hA₂ 0,
      upperTri_mul_diag σ (isUpperTri_inv σ hA₂) (isUpperTri_inv σ hA₁) i]
    linear_combination (A₁ : MatQ 4) (σ 0) (σ 0) * ((A₁⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) *
      hd A₂ hu₂ i + hd A₁ hu₁ i
  inv_mem' := by
    rintro g ⟨hb, hu⟩
    rcases (mem_borelPGL_iff σ g).mp hb with ⟨A, hA, rfl⟩
    refine ⟨(borelPGL σ).inv_mem hb, fun i => ?_⟩
    rw [← map_inv, conjGL_entry, inv_inv]
    have h0 : (A : MatQ 4) (σ 0) (σ 0) * ((A⁻¹ : GLQ 4) : MatQ 4) (σ 0) (σ 0) = 1 := by
      rw [← upperTri_mul_diag σ hA (isUpperTri_inv σ hA) 0]
      change (A * A⁻¹ : GLQ 4).1 (σ 0) (σ 0) = 1; rw [mul_inv_cancel]; exact Matrix.one_apply_eq _
    have hi : (A : MatQ 4) (σ i) (σ i) * ((A⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 := by
      rw [← upperTri_mul_diag σ hA (isUpperTri_inv σ hA) i]
      change (A * A⁻¹ : GLQ 4).1 (σ i) (σ i) = 1; rw [mul_inv_cancel]; exact Matrix.one_apply_eq _
    have hui : (A : MatQ 4) (σ 0) (σ 0) * ((A⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 := by
      simpa only [conjGL_entry] using hu i
    have hAi : (A : MatQ 4) (σ i) (σ i) = (A : MatQ 4) (σ 0) (σ 0) :=
      mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hi) (hi.trans hui.symm)
    rw [hAi, mul_comm]; exact h0

lemma isGLZariskiClosed_unipPGL (σ : Equiv.Perm (Fin 4)) :
    IsGLZariskiClosed (unipPGL σ : Set (GLQ 16)) := by
  refine isGLZariskiClosed_inter (isGLZariskiClosed_borelPGL σ)
    ⟨Set.range fun i : Fin 4 =>
      (MvPolynomial.X (idx16 (σ 0) (σ i), idx16 (σ 0) (σ i)) - 1 : Poly 16), ?_⟩
  ext g; constructor
  · rintro hg _ ⟨i, rfl⟩; simp [glEntry, hg i]
  · intro hg i; exact sub_eq_zero.mp (by simpa [glEntry] using hg _ ⟨i, rfl⟩)

lemma isUnipotent_unipPGL (σ : Equiv.Perm (Fin 4)) : IsUnipotentSubgroup (unipPGL σ) := by
  rintro g ⟨hb, hu⟩
  rcases (mem_borelPGL_iff σ g).mp hb with ⟨A, hA, rfl⟩
  have hdiag_inv : ∀ i, (A : MatQ 4) (σ i) (σ i) * ((A⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 :=
    fun i => by
      rw [← upperTri_mul_diag σ hA (isUpperTri_inv σ hA) i]
      change (A * A⁻¹ : GLQ 4).1 (σ i) (σ i) = 1; rw [mul_inv_cancel]; exact Matrix.one_apply_eq _
  let c : Qbarˣ := Units.mk0 ((A : MatQ 4) (σ 0) (σ 0)) (left_ne_zero_of_mul_eq_one (hdiag_inv 0))
  have hA_diag : ∀ i, (A : MatQ 4) (σ i) (σ i) = c.1 := fun i =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (hdiag_inv i))
      ((hdiag_inv i).trans ((hu i).symm.trans (conjGL_entry A (σ 0) (σ i) (σ 0) (σ i))))
  let U : GLQ 4 := A * scalarGL4 c⁻¹
  have hconj : conjGL A = conjGL U := by
    have hc1 : conjGL (scalarGL4 c⁻¹) = 1 := (conjGL_eq_one_iff (scalarGL4 c⁻¹)).mpr ⟨c⁻¹, rfl⟩
    rw [show U = A * scalarGL4 c⁻¹ from rfl, map_mul, hc1, mul_one]
  rw [hconj]
  have hUtri : IsUpperTri σ (U : MatQ 4) := fun i j hji => by
    change ((A : MatQ 4) * (c⁻¹.1 • 1)) (σ i) (σ j) = 0
    rw [Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, hA i j hji, mul_zero]
  have hUdiag : ∀ i, (U : MatQ 4) (σ i) (σ i) = 1 := fun i => by
    change ((A : MatQ 4) * (c⁻¹.1 • 1)) (σ i) (σ i) = 1
    rw [Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, hA_diag i, Units.inv_mul]
  have hU'diag : ∀ i, ((U⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 := fun i => by
    have := upperTri_mul_diag σ hUtri (isUpperTri_inv σ hUtri) i
    rw [hUdiag i, one_mul, show ((U : MatQ 4) * ((U⁻¹ : GLQ 4) : MatQ 4)) (σ i) (σ i) = 1 from by
      change (U * U⁻¹ : GLQ 4).1 (σ i) (σ i) = 1
      rw [mul_inv_cancel]; exact Matrix.one_apply_eq _] at this
    exact this.symm
  let N₁ : MatQ 4 := (U : MatQ 4) - 1
  let N₂ : MatQ 4 := ((U⁻¹ : GLQ 4) : MatQ 4) - 1
  have hN₁ : N₁ ^ 4 = 0 := strict_upperTri_pow4 σ fun i j hji => by
    dsimp only [N₁]
    rcases lt_or_eq_of_le hji with h | rfl
    · rw [Matrix.sub_apply, hUtri i j h, Matrix.one_apply_ne (σ.injective.ne h.ne'), sub_zero]
    · rw [Matrix.sub_apply, hUdiag j, Matrix.one_apply_eq, sub_self]
  have hN₂ : N₂ ^ 4 = 0 := strict_upperTri_pow4 σ fun i j hji => by
    dsimp only [N₂]
    rcases lt_or_eq_of_le hji with h | rfl
    · have h0 : ((U⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ j) = 0 := isUpperTri_inv σ hUtri i j h
      rw [Matrix.sub_apply, h0, Matrix.one_apply_ne (σ.injective.ne h.ne'), sub_zero]
    · rw [Matrix.sub_apply, hU'diag j, Matrix.one_apply_eq, sub_self]
  let L : MatQ 16 := conjMat N₁ ((U⁻¹ : GLQ 4) : MatQ 4)
  let R : MatQ 16 := conjMat 1 N₂
  have hsplit : (conjGL U : MatQ 16) - 1 = L + R := mat16_ext_actMat fun M => by
    rw [actMat_sub_left, actMat_add_left, actMat_conjGL, actMat_one, actMat_conjMat,
      actMat_conjMat]
    simp only [N₁, N₂, sub_mul, mul_sub, one_mul, mul_one]; abel
  have hcomm : Commute L R := mat16_ext_actMat fun M => by
    change actMat (L * R) M = actMat (R * L) M
    simp only [L, R, actMat_mul, actMat_conjMat, one_mul, mul_assoc]
    congr 1
    have hUN₂ : ((U⁻¹ : GLQ 4) : MatQ 4) * N₂ = N₂ * ((U⁻¹ : GLQ 4) : MatQ 4) := by
      simp [N₂, mul_sub, sub_mul]
    rw [← mul_assoc, hUN₂, mul_assoc]
  have hLpow : ∀ k, L ^ k = conjMat (N₁ ^ k) (((U⁻¹ : GLQ 4) : MatQ 4) ^ k) := fun k => by
    induction k with
    | zero => exact mat16_ext_actMat fun M => by simp [actMat_one, actMat_conjMat]
    | succ k ih =>
      exact mat16_ext_actMat fun M => by
        rw [pow_succ, actMat_mul, actMat_conjMat, ih, actMat_conjMat, actMat_conjMat,
          pow_succ, pow_succ']
        simp only [mul_assoc]
  have hRpow : ∀ k, R ^ k = conjMat 1 (N₂ ^ k) := fun k => by
    induction k with
    | zero => exact mat16_ext_actMat fun M => by simp [actMat_one, actMat_conjMat]
    | succ k ih =>
      exact mat16_ext_actMat fun M => by
        rw [pow_succ, actMat_mul, actMat_conjMat, ih, actMat_conjMat, actMat_conjMat,
          pow_succ', one_mul, mul_assoc]
  have hLnil : IsNilpotent L := ⟨4, by rw [hLpow, hN₁]; ext; simp [conjMat]⟩
  have hRnil : IsNilpotent R := ⟨4, by rw [hRpow, hN₂]; ext; simp [conjMat]⟩
  rw [hsplit]; exact hcomm.isNilpotent_add hLnil hRnil

lemma borelPGL_norm_unipPGL (σ : Equiv.Perm (Fin 4)) :
    ∀ b ∈ borelPGL σ, ∀ u ∈ unipPGL σ, b * u * b⁻¹ ∈ unipPGL σ := by
  rintro b hb u ⟨huB, hu1⟩
  refine ⟨(borelPGL σ).mul_mem ((borelPGL σ).mul_mem hb huB) ((borelPGL σ).inv_mem hb), ?_⟩
  rcases (mem_borelPGL_iff σ b).mp hb with ⟨B, hB, rfl⟩
  rcases (mem_borelPGL_iff σ u).mp huB with ⟨U, hU, rfl⟩
  have hB' := isUpperTri_inv σ hB; have hU' := isUpperTri_inv σ hU
  have hBB : ∀ k, (B : MatQ 4) (σ k) (σ k) * ((B⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k) = 1 := fun k => by
    rw [← upperTri_mul_diag σ hB hB' k]; change (B * B⁻¹ : GLQ 4).1 (σ k) (σ k) = 1
    rw [mul_inv_cancel]; exact Matrix.one_apply_eq _
  intro i
  rw [← map_inv, ← map_mul, ← map_mul, conjGL_entry]
  have hinv_eq : (B * U * B⁻¹)⁻¹ = B * U⁻¹ * B⁻¹ := by group
  rw [hinv_eq]
  change ((B : MatQ 4) * (U : MatQ 4) * ((B⁻¹ : GLQ 4) : MatQ 4)) (σ 0) (σ 0) *
    ((B : MatQ 4) * ((U⁻¹ : GLQ 4) : MatQ 4) * ((B⁻¹ : GLQ 4) : MatQ 4)) (σ i) (σ i) = 1
  rw [upperTri_mul_diag σ (isUpperTri_mul σ hB hU) hB' 0, upperTri_mul_diag σ hB hU 0,
    upperTri_mul_diag σ (isUpperTri_mul σ hB hU') hB' i, upperTri_mul_diag σ hB hU' i]
  have hui : (U : MatQ 4) (σ 0) (σ 0) * ((U⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 := by
    simpa only [conjGL_entry] using hu1 i
  calc (B : MatQ 4) (σ 0) (σ 0) * (U : MatQ 4) (σ 0) (σ 0) * ((B⁻¹ : GLQ 4) : MatQ 4) (σ 0) (σ 0) *
        ((B : MatQ 4) (σ i) (σ i) * ((U⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) *
          ((B⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i))
      = ((B : MatQ 4) (σ 0) (σ 0) * ((B⁻¹ : GLQ 4) : MatQ 4) (σ 0) (σ 0)) *
        ((B : MatQ 4) (σ i) (σ i) * ((B⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i)) *
        ((U : MatQ 4) (σ 0) (σ 0) * ((U⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i)) := by ring
    _ = 1 := by rw [hBB 0, hBB i, hui, mul_one, mul_one]

lemma borelPGL_comm_mem_unipPGL (σ : Equiv.Perm (Fin 4)) :
    ∀ b₁ ∈ borelPGL σ, ∀ b₂ ∈ borelPGL σ, b₁ * b₂ * b₁⁻¹ * b₂⁻¹ ∈ unipPGL σ := by
  intro b₁ hb₁ b₂ hb₂
  refine ⟨(borelPGL σ).mul_mem ((borelPGL σ).mul_mem ((borelPGL σ).mul_mem hb₁ hb₂)
    ((borelPGL σ).inv_mem hb₁)) ((borelPGL σ).inv_mem hb₂), ?_⟩
  rcases (mem_borelPGL_iff σ b₁).mp hb₁ with ⟨A₁, hA₁, rfl⟩
  rcases (mem_borelPGL_iff σ b₂).mp hb₂ with ⟨A₂, hA₂, rfl⟩
  have hA₁' := isUpperTri_inv σ hA₁; have hA₂' := isUpperTri_inv σ hA₂
  have hdiag1 : ∀ k, ((A₁ * A₂ * A₁⁻¹ * A₂⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k) = 1 := fun k => by
    change ((A₁ : MatQ 4) * (A₂ : MatQ 4) * ((A₁⁻¹ : GLQ 4) : MatQ 4) *
      ((A₂⁻¹ : GLQ 4) : MatQ 4)) (σ k) (σ k) = 1
    rw [upperTri_mul_diag σ (isUpperTri_mul σ (isUpperTri_mul σ hA₁ hA₂) hA₁') hA₂' k,
      upperTri_mul_diag σ (isUpperTri_mul σ hA₁ hA₂) hA₁' k,
      upperTri_mul_diag σ hA₁ hA₂ k]
    have h1 : (A₁ : MatQ 4) (σ k) (σ k) * ((A₁⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k) = 1 := by
      rw [← upperTri_mul_diag σ hA₁ hA₁' k]; change (A₁ * A₁⁻¹ : GLQ 4).1 (σ k) (σ k) = 1
      rw [mul_inv_cancel]; exact Matrix.one_apply_eq _
    have h2 : (A₂ : MatQ 4) (σ k) (σ k) * ((A₂⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k) = 1 := by
      rw [← upperTri_mul_diag σ hA₂ hA₂' k]; change (A₂ * A₂⁻¹ : GLQ 4).1 (σ k) (σ k) = 1
      rw [mul_inv_cancel]; exact Matrix.one_apply_eq _
    calc (A₁ : MatQ 4) (σ k) (σ k) * (A₂ : MatQ 4) (σ k) (σ k) *
          ((A₁⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k) * ((A₂⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k)
        = ((A₁ : MatQ 4) (σ k) (σ k) * ((A₁⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k)) *
          ((A₂ : MatQ 4) (σ k) (σ k) * ((A₂⁻¹ : GLQ 4) : MatQ 4) (σ k) (σ k)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  intro i
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  let C : GLQ 4 := A₁ * A₂ * A₁⁻¹ * A₂⁻¹
  have hC : IsUpperTri σ (C : MatQ 4) :=
    isUpperTri_mul σ (isUpperTri_mul σ (isUpperTri_mul σ hA₁ hA₂) hA₁') hA₂'
  have hCi : ((C⁻¹ : GLQ 4) : MatQ 4) (σ i) (σ i) = 1 := by
    have := upperTri_mul_diag σ hC (isUpperTri_inv σ hC) i
    rw [hdiag1 i, one_mul, show ((C : MatQ 4) * ((C⁻¹ : GLQ 4) : MatQ 4)) (σ i) (σ i) = 1 from by
      change (C * C⁻¹ : GLQ 4).1 (σ i) (σ i) = 1
      rw [mul_inv_cancel]; exact Matrix.one_apply_eq _] at this
    exact this.symm
  rw [conjGL_entry]
  rw [hdiag1 0, hCi, mul_one]

lemma adMat_mem_glLie_borelPGL (σ : Equiv.Perm (Fin 4)) {Y : MatQ 4}
    (hYG : adMat Y ∈ glLie pgl4.carrier) (hYtri : IsUpperTri σ Y) :
    adMat Y ∈ glLie (borelPGL σ) := by
  have hclosed_flag : ∀ i r s j : Fin 4, r < i →
      adMat Y (idx16 (σ i) (σ j)) (idx16 (σ r) (σ s)) = 0 := by
    intro i r s j hri
    rw [← actMat_eMat (adMat Y), actMat_adMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [eMat_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
    have h1 : (∑ k : Fin 4, if k = σ r ∧ σ j = σ s then Y (σ i) k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases h : k = σ r ∧ σ j = σ s
        · rw [if_pos h, h.1, hYtri i r hri]
        · rw [if_neg h]
    have h2 : (∑ k : Fin 4, if σ i = σ r ∧ k = σ s then Y k (σ j) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => if_neg fun h => hri.ne' (σ.injective h.1)
    rw [h1, h2, sub_self]
  -- Check that `glIdeal (borelPGL σ)` is contained in `radical (glIdeal pgl4 + flagIdeal)`!
  -- By Nullstellensatz (using `detPoly 16`), for every `p ∈ glIdeal (borelPGL σ)` there exists
  -- `m : ℕ` and `d : ℕ` with `(detPoly 16)^d * p^m ∈ glIdeal pgl4 + flagIdeal`; differentiate!
  intro p hp
  let flagSet : Set (Poly 16) :=
    {f | ∃ i r s j : Fin 4, r < i ∧
      f = MvPolynomial.X (idx16 (σ i) (σ j), idx16 (σ r) (σ s))}
  let J : Ideal (Poly 16) := glIdeal (pgl4.carrier : Set (GLQ 16)) ⊔ Ideal.span flagSet
  have hzero : p * detPoly 16 ∈
      MvPolynomial.vanishingIdeal Qbar (MvPolynomial.zeroLocus Qbar J) := by
    intro x hx
    simp only [map_mul, MvPolynomial.aeval_eq_eval]
    let M : MatQ 16 := Matrix.of fun a b => x (a, b)
    have hxM : x = fun ab : Fin 16 × Fin 16 => M ab.1 ab.2 := funext fun ⟨_, _⟩ => rfl
    by_cases hd : M.det = 0
    · rw [hxM, eval_detPoly_mat, hd, mul_zero]
    · let g : GLQ 16 := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hd)
      have hgP : g ∈ pgl4.carrier := by
        rw [← SetLike.mem_coe, ← glZero_glIdeal isGLZariskiClosed_pgl4]
        intro f hf
        have hgx : glEntry g = x := funext fun ⟨_, _⟩ => rfl
        rw [hgx]
        simpa only [MvPolynomial.aeval_eq_eval] using hx f (Ideal.mem_sup_left hf)
      have hgB : g ∈ borelPGL σ := ⟨hgP, fun i r s j hri => by
        have h0 := hx (MvPolynomial.X (idx16 (σ i) (σ j), idx16 (σ r) (σ s)))
          (Ideal.mem_sup_right (Ideal.subset_span ⟨i, r, s, j, hri, rfl⟩))
        change x (idx16 (σ i) (σ j), idx16 (σ r) (σ s)) = 0
        simpa only [MvPolynomial.aeval_eq_eval, eval_X] using h0⟩
      have hpg : eval x p = 0 := hp g hgB
      rw [hpg, zero_mul]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hzero
  rcases hzero with ⟨m, hm⟩
  -- Every element of `J` vanishes at the identity `1 ∈ GL_16(ℚ̄)`.
  have hJ0 : ∀ f ∈ J, eval (glEntry (1 : GLQ 16)) f = 0 := by
    intro f hf
    rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [map_add, hf₁ 1 pgl4.carrier.one_mem, zero_add]
    refine Submodule.span_induction (p := fun q _ => eval (glEntry (1 : GLQ 16)) q = 0)
      (fun q hq => ?_) (map_zero _)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ hq => by rw [smul_eq_mul, map_mul, hq, mul_zero]) hf₂
    rcases hq with ⟨i, r, s, j, hri, rfl⟩
    rw [eval_X]
    exact Matrix.one_apply_ne fun h => hri.ne' (σ.injective (idx16_inj h).1)
  -- `leftInvDeriv (adMat Y)` preserves `J`, so `deriv_iter_pow_eval` kills `polyDiffAt 1 p`.
  have hDJ : ∀ f ∈ J, leftInvDeriv (adMat Y) f ∈ J := by
    intro f hf
    rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [map_add]
    refine J.add_mem (Ideal.mem_sup_left (leftInvDeriv_mem_glIdeal hYG hf₁)) ?_
    refine Submodule.span_induction (p := fun q _ => leftInvDeriv (adMat Y) q ∈ J)
      (fun q hq => ?_) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact J.add_mem ha hb)
      (fun a q hq hDq => by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact J.add_mem (J.mul_mem_left a hDq)
          (J.mul_mem_right _ (Ideal.mem_sup_right hq))) hf₂
    rcases hq with ⟨i, r, s, j, hri, rfl⟩
    have hDX : leftInvDeriv (adMat Y)
        (MvPolynomial.X (idx16 (σ i) (σ j), idx16 (σ r) (σ s))) =
        ∑ k : Fin 16, MvPolynomial.X (idx16 (σ i) (σ j), k) *
          C (adMat Y k (idx16 (σ r) (σ s))) := by
      change (∑ ab : Fin 16 × Fin 16,
        (∑ k : Fin 16, MvPolynomial.X (ab.1, k) * C (adMat Y k ab.2)) *
          pderiv ab (MvPolynomial.X (idx16 (σ i) (σ j), idx16 (σ r) (σ s)))) = _
      rw [Finset.sum_eq_single (idx16 (σ i) (σ j), idx16 (σ r) (σ s))
        (fun ab _ hne => by rw [MvPolynomial.pderiv_X_of_ne hne.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), MvPolynomial.pderiv_X_self, mul_one]
    rw [hDX]
    refine Ideal.mem_sup_right (Submodule.sum_mem _ fun k _ => ?_)
    have hk : k = idx16 (σ (σ.symm (e16 k).1)) (σ (σ.symm (e16 k).2)) := by simp [idx16]
    rw [hk]
    let a := σ.symm (e16 k).1
    let b := σ.symm (e16 k).2
    by_cases hai : a < i
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, a, b, j, hai, rfl⟩)
    · have hra : r < a := lt_of_lt_of_le hri (not_lt.mp hai)
      rw [hclosed_flag a r s b hra, map_zero, mul_zero]; exact Submodule.zero_mem _
  have hiter : ∀ k, ((leftInvDeriv (adMat Y))^[k]) ((p * detPoly 16) ^ m) ∈ J := fun k => by
    induction k with
    | zero => exact hm
    | succ k ih => rw [Function.iterate_succ_apply']; exact hDJ _ ih
  have hp0 : eval (glEntry (1 : GLQ 16)) (p * detPoly 16) = 0 := by
    rw [map_mul, hp 1 (borelPGL σ).one_mem, zero_mul]
  have hdm := (deriv_iter_pow_eval (leftInvDeriv (adMat Y)) (eval (glEntry (1 : GLQ 16)))
    (p * detPoly 16) hp0 m).2
  rw [hJ0 _ (hiter m)] at hdm
  have hfac : (m.factorial : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpow0 : eval (glEntry (1 : GLQ 16)) (leftInvDeriv (adMat Y) (p * detPoly 16)) ^ m = 0 :=
    (mul_eq_zero.mp hdm.symm).resolve_left hfac
  have hd1 : polyDiffAt 1 (p * detPoly 16) (adMat Y) = 0 := by
    rw [← eval_one_leftInvDeriv]; exact eq_zero_of_pow_eq_zero hpow0
  rw [polyDiffAt_mul, hp 1 (borelPGL σ).one_mem, zero_mul, zero_add, eval_detPoly_one,
    one_mul] at hd1
  exact hd1

/-! ### Putting everything together: `pgl4` and `torQ` disprove `main` -/

lemma comm_of_splitTor_max (H' : Subgroup (GLQ 16))
    (hH'c : IsGLZariskiClosed (H' : Set (GLQ 16)))
    (hH'conn : IsGLConnected H')
    (hH'G : H' ≤ pgl4.carrier)
    (hTH' : splitTorSubgroup ≤ H')
    (hH'red : ∀ V : Subgroup (GLQ 16), IsGLZariskiClosed (V : Set (GLQ 16)) →
      IsGLConnected V → IsNormalSubgroupOf V H' → IsUnipotentSubgroup V → V = ⊥)
    (hT'max : ∀ S : Subgroup (GLQ 16), IsGeomTorus S → splitTorSubgroup ≤ S → S ≤ H' →
      S = splitTorSubgroup) :
    ∀ a ∈ H', ∀ b ∈ H', a * b = b * a := by
  -- Form `𝔥 = {Y ∈ sl_4(ℚ̄) | adMat Y ∈ glLie H'}` and extract the flag permutation `σ`.
  let 𝔥 : Set (MatQ 4) := {Y | Y.trace = 0 ∧ adMat Y ∈ glLie H'}
  have h𝔥_add : ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A + B ∈ 𝔥 := fun A hA B hB =>
    ⟨by rw [Matrix.trace_add, hA.1, hB.1, add_zero],
     by rw [adMat_add]; exact (glLie H').add_mem hA.2 hB.2⟩
  have h𝔥_smul : ∀ (c : Qbar), ∀ A ∈ 𝔥, c • A ∈ 𝔥 := fun c A hA =>
    ⟨by rw [Matrix.trace_smul, hA.1, smul_zero],
     by rw [adMat_smul]; exact (glLie H').smul_mem c hA.2⟩
  have h𝔥_br : ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ 𝔥 := fun A hA B hB =>
    ⟨by rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self],
     by rw [adMat_bracket]; exact glLie_bracket_mem hA.2 hB.2⟩
  have h𝔥_act : ∀ A ∈ 𝔥, wtAct2 A ∈ 𝔥 := fun A hA => by
    let u2 : Qbarˣ := Units.mk0 2 (by norm_num)
    have heq := wtAct2_eq_conj A
    refine ⟨?_, ?_⟩
    · rw [← heq, Matrix.trace_mul_cycle,
        show (((splitTorGL u2)⁻¹ : GLQ 4) : MatQ 4) * (splitTorGL u2 : MatQ 4) = 1 from by
          change ((splitTorGL u2)⁻¹ * splitTorGL u2 : GLQ 4).1 = 1; rw [inv_mul_cancel]; rfl,
        one_mul, hA.1]
    · rw [← heq, ← conjGL_adMat]
      exact glLie_conj_mem hA.2 (hTH' ((mem_splitTorSubgroup_iff _).mpr ⟨u2, rfl⟩))
  have h𝔥_diag : ∀ A ∈ 𝔥, (∀ r s, r ≠ s → A r s = 0) →
      ∃ t : Qbar, ∀ i : Fin 4, A i i = t * (wtVec i : Qbar) := fun A hA hAd => by
    have hAeq : A = Matrix.diagonal fun i => A i i := by
      ext r s; by_cases h : r = s
      · subst h; simp
      · simp [h, hAd r s h]
    exact diag_lie_eq_span_wt H' hH'c hTH' hT'max (fun i => A i i)
      (hAeq ▸ hA.1) (hAeq ▸ hA.2)
  rcases exists_upper_tri_perm 𝔥 h𝔥_add h𝔥_smul h𝔥_br h𝔥_act h𝔥_diag with ⟨σ, hσ⟩
  -- Every element of `glLie H'` lies in `glLie (borelPGL σ)`.
  have hlie_le : glLie H' ≤ glLie (borelPGL σ) := by
    intro X hX
    have hXG : X ∈ glLie pgl4.carrier := glLie_mono hH'G hX
    rcases mem_glLie_pgl4 X hXG with ⟨Y, hYtr, rfl⟩
    exact adMat_mem_glLie_borelPGL σ hXG (hσ Y ⟨hYtr, hX⟩)
  -- Hence `H' ≤ borelPGL σ`, and since `H'` is reductive, `H'` is commutative!
  have hH'B : H' ≤ borelPGL σ :=
    subgroup_le_of_glLie_le H' (borelPGL σ) hH'c hH'conn (isGLZariskiClosed_borelPGL σ) hlie_le
  have hH'comm : ∀ a ∈ H', ∀ b ∈ H', a * b = b * a :=
    comm_of_reductive_le_borel H' (borelPGL σ) (unipPGL σ) hH'c hH'red
      (isGLZariskiClosed_unipPGL σ) (isUnipotent_unipPGL σ)
      (borelPGL_norm_unipPGL σ) (borelPGL_comm_mem_unipPGL σ) hH'B
  exact hH'comm

lemma no_reductive_subgroup_for_pgl4_torQ :
    ¬ ∃ H : LinearAlgGroupQ 16,
        H.carrier ≤ pgl4.carrier ∧
        IsReductive H ∧
        IsMaximalTorus H torQ ∧
        ¬ IsCentralIn torQ H := by
  rintro ⟨H, hHG, ⟨hHconn, hHred⟩, ⟨hTH, _, hTmax⟩, hnotCent⟩
  have hHc : IsGLZariskiClosed (H.carrier : Set (GLQ 16)) :=
    isGLZariskiClosed_of_qPoly H.definedOverQ
  -- Conjugate `H` and `torQ` by `g₀⁻¹` where `g₀ = conjGL diagBasisGL ∈ pgl4.carrier`.
  let g₀ : GLQ 16 := conjGL diagBasisGL
  have hg₀G : g₀ ∈ pgl4.carrier := (mem_pgl4_iff g₀).mpr ⟨diagBasisGL, rfl⟩
  let conjAut : GLQ 16 ≃* GLQ 16 := MulAut.conj g₀⁻¹
  let H' : Subgroup (GLQ 16) := Subgroup.map conjAut.toMonoidHom H.carrier
  have hH'_eq : (H' : Set (GLQ 16)) =
      (fun g => g₀⁻¹ * g * (g₀⁻¹)⁻¹) '' (H.carrier : Set (GLQ 16)) := by
    ext x; simp [H', conjAut]
  have hH'c : IsGLZariskiClosed (H' : Set (GLQ 16)) := by
    rw [hH'_eq]; exact isGLZariskiClosed_conj g₀⁻¹ hHc
  have hH'conn : IsGLConnected H' := by
    intro Z₁ Z₂ h₁ h₂ hsub
    have hsubH : (H.carrier : Set (GLQ 16)) ⊆
        (fun g => g₀⁻¹ * g * (g₀⁻¹)⁻¹) ⁻¹' Z₁ ∪ (fun g => g₀⁻¹ * g * (g₀⁻¹)⁻¹) ⁻¹' Z₂ :=
      fun h hh => hsub ⟨h, hh, by simp [conjAut]⟩
    rcases hHconn _ _ (isGLZariskiClosed_conj_preimage g₀⁻¹ h₁)
      (isGLZariskiClosed_conj_preimage g₀⁻¹ h₂) hsubH with hL | hR
    · refine Or.inl ?_; rintro _ ⟨h, hh, rfl⟩; simpa [conjAut] using hL hh
    · refine Or.inr ?_; rintro _ ⟨h, hh, rfl⟩; simpa [conjAut] using hR hh
  have hH'G : H' ≤ pgl4.carrier := by
    rintro _ ⟨h, hh, rfl⟩
    exact pgl4.carrier.mul_mem
      (pgl4.carrier.mul_mem (pgl4.carrier.inv_mem hg₀G) (hHG hh)) hg₀G
  have hTH' : splitTorSubgroup ≤ H' := Subgroup.map_mono hTH
  have hH'red : ∀ V : Subgroup (GLQ 16), IsGLZariskiClosed (V : Set (GLQ 16)) →
      IsGLConnected V → IsNormalSubgroupOf V H' → IsUnipotentSubgroup V → V = ⊥ := by
    intro V hVc hVconn hVnorm hVuni
    let W : Subgroup (GLQ 16) := Subgroup.map conjAut.symm.toMonoidHom V
    have hWc : IsGLZariskiClosed (W : Set (GLQ 16)) := by
      have : (W : Set (GLQ 16)) = (fun g => g₀ * g * g₀⁻¹) '' (V : Set (GLQ 16)) := by
        ext x; simp [W, conjAut]
      rw [this]; exact isGLZariskiClosed_conj g₀ hVc
    have hWconn : IsGLConnected W := by
      intro Z₁ Z₂ h₁ h₂ hsub
      rcases hVconn _ _ (isGLZariskiClosed_conj_preimage g₀ h₁)
        (isGLZariskiClosed_conj_preimage g₀ h₂)
        (fun v hv => hsub ⟨v, hv, by simp [conjAut]⟩) with hL | hR
      · refine Or.inl ?_; rintro _ ⟨v, hv, rfl⟩; simpa [conjAut] using hL hv
      · refine Or.inr ?_; rintro _ ⟨v, hv, rfl⟩; simpa [conjAut] using hR hv
    have hWnorm : IsNormalSubgroupOf W H.carrier := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        rcases hVnorm.1 hv with ⟨h, hh, hvh⟩
        have : conjAut.symm v = h := by rw [← hvh]; exact conjAut.symm_apply_apply h
        exact this ▸ hh
      · rintro h hh _ ⟨v, hv, rfl⟩
        refine ⟨conjAut h * v * (conjAut h)⁻¹, hVnorm.2 _ ⟨h, hh, rfl⟩ v hv, ?_⟩
        simp [map_mul, map_inv]
    have hWuni : IsUnipotentSubgroup W := by
      rintro _ ⟨v, hv, rfl⟩
      rcases hVuni v hv with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hsub : ((conjAut.symm v : GLQ 16) : MatQ 16) - 1 =
          (g₀ : MatQ 16) * ((v : MatQ 16) - 1) * ((g₀⁻¹ : GLQ 16) : MatQ 16) := by
        change (g₀ : MatQ 16) * (v : MatQ 16) * ((g₀⁻¹ : GLQ 16) : MatQ 16) - 1 = _
        have hgg : (g₀ : MatQ 16) * ((g₀⁻¹ : GLQ 16) : MatQ 16) = 1 := by
          change (g₀ * g₀⁻¹ : GLQ 16).1 = 1; rw [mul_inv_cancel]; rfl
        simp only [mul_sub, sub_mul, mul_one, hgg]
      have hpow : ∀ m, ((g₀ : MatQ 16) * ((v : MatQ 16) - 1) * ((g₀⁻¹ : GLQ 16) : MatQ 16)) ^ m =
          (g₀ : MatQ 16) * ((v : MatQ 16) - 1) ^ m * ((g₀⁻¹ : GLQ 16) : MatQ 16) := fun m => by
        have hg'g : ((g₀⁻¹ : GLQ 16) : MatQ 16) * (g₀ : MatQ 16) = 1 := by
          change (g₀⁻¹ * g₀ : GLQ 16).1 = 1; rw [inv_mul_cancel]; rfl
        induction m with
        | zero =>
          simp only [pow_zero, mul_one]
          change 1 = (g₀ * g₀⁻¹ : GLQ 16).1; rw [mul_inv_cancel]; rfl
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          calc (g₀ : MatQ 16) * ((v : MatQ 16) - 1) ^ m * ((g₀⁻¹ : GLQ 16) : MatQ 16) *
                ((g₀ : MatQ 16) * ((v : MatQ 16) - 1) * ((g₀⁻¹ : GLQ 16) : MatQ 16))
              = (g₀ : MatQ 16) * ((v : MatQ 16) - 1) ^ m *
                (((g₀⁻¹ : GLQ 16) : MatQ 16) * (g₀ : MatQ 16)) *
                ((v : MatQ 16) - 1) * ((g₀⁻¹ : GLQ 16) : MatQ 16) := by simp only [mul_assoc]
            _ = _ := by rw [hg'g, mul_one]; simp only [mul_assoc]
      change (((conjAut.symm v : GLQ 16) : MatQ 16) - 1) ^ k = 0
      rw [hsub, hpow, hk, mul_zero, zero_mul]
    have hWbot := hHred W hWc hWconn hWnorm hWuni
    rw [eq_bot_iff]; intro v hv
    have : conjAut.symm v ∈ W := ⟨v, hv, rfl⟩
    rw [hWbot, Subgroup.mem_bot] at this
    exact (map_eq_one_iff conjAut.symm conjAut.symm.injective).mp this
  have hT'max : ∀ S : Subgroup (GLQ 16), IsGeomTorus S → splitTorSubgroup ≤ S → S ≤ H' →
      S = splitTorSubgroup := by
    intro S ⟨hSc, hSconn, hScomm, P, hSdiag⟩ hTS hSH'
    let S₀ : Subgroup (GLQ 16) := Subgroup.map conjAut.symm.toMonoidHom S
    have hS₀_tor : IsGeomTorus S₀ := by
      refine ⟨?_, ?_, ?_, g₀ * P, ?_⟩
      · have : (S₀ : Set (GLQ 16)) = (fun g => g₀ * g * g₀⁻¹) '' (S : Set (GLQ 16)) := by
          ext x; simp [S₀, conjAut]
        rw [this]; exact isGLZariskiClosed_conj g₀ hSc
      · intro Z₁ Z₂ h₁ h₂ hsub
        rcases hSconn _ _ (isGLZariskiClosed_conj_preimage g₀ h₁)
          (isGLZariskiClosed_conj_preimage g₀ h₂)
          (fun s hs => hsub ⟨s, hs, by simp [conjAut]⟩) with hL | hR
        · refine Or.inl ?_; rintro _ ⟨s, hs, rfl⟩
          simpa [conjAut] using hL hs
        · refine Or.inr ?_; rintro _ ⟨s, hs, rfl⟩
          simpa [conjAut] using hR hs
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [← map_mul, ← map_mul, hScomm a ha b hb]
      · rintro _ ⟨s, hs, rfl⟩ i j hij
        have heq : (g₀ * P)⁻¹ * conjAut.symm.toMonoidHom s * (g₀ * P) = P⁻¹ * s * P := by
          change (g₀ * P)⁻¹ * (g₀ * s * g₀⁻¹) * (g₀ * P) = P⁻¹ * s * P
          rw [_root_.mul_inv_rev]; simp only [mul_assoc, inv_mul_cancel_left]
        exact (congr_arg (fun g : GLQ 16 => (g : MatQ 16) i j) heq).trans (hSdiag s hs i j hij)
    have hT_le : torQ.carrier ≤ S₀ := fun t ht =>
      ⟨conjAut t, hTS ⟨t, ht, rfl⟩, conjAut.symm_apply_apply t⟩
    have hS₀_le : S₀ ≤ H.carrier := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hSH' hs with ⟨h, hh, hsh⟩
      have : conjAut.symm s = h := by rw [← hsh]; exact conjAut.symm_apply_apply h
      exact this ▸ hh
    have heq := hTmax S₀ hS₀_tor hT_le hS₀_le
    ext x; constructor
    · intro hx
      have : conjAut.symm x ∈ torQ.carrier := heq ▸ ⟨x, hx, rfl⟩
      exact ⟨conjAut.symm x, this, conjAut.apply_symm_apply x⟩
    · exact fun hx => hTS hx
  have hH'comm := comm_of_splitTor_max H' hH'c hH'conn hH'G hTH' hH'red hT'max
  refine hnotCent fun t ht h hh => ?_
  have heq := hH'comm (conjAut h) ⟨h, hh, rfl⟩ (conjAut t) ⟨t, hTH ht, rfl⟩
  rw [← map_mul, ← map_mul] at heq
  exact conjAut.injective heq

end PGL4

end Mo146165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146165.main) := by
  intro h
  exact Mo146165.no_reductive_subgroup_for_pgl4_torQ
    (h 16 Mo146165.pgl4 Mo146165.torQ Mo146165.isSemisimpleAdjoint_pgl4
      Mo146165.torQ_le_pgl4 Mo146165.isTorus_torQ Mo146165.torQ_ne_bot)
