import OMAStatements.S_mo_104683

/-!
# Sparse orthogonal complements with unbounded projections

Use one block for each depth of a complete binary tree (with an extra root).
The grounded difference matrix D and its transpose have uniformly bounded
support. Pairing two matrix coordinates gives the complementary ranges
(D F, F D) and (-G Dᵀ, Dᵀ G).

The all-ones vector and the normalized subtree masses give two vectors in
these ranges whose second coordinates agree. Their second coordinate is the
constant 1/N on N² entries, while the sum of absolute values of the difference
is at most twice the depth plus two. These two scales rule out a uniform
bounded splitting in every ℓᵖ other than ℓ².
-/

-- Problem: Complemented Subspaces and Riesz-Thorin interpolation
-- Credit: @UlteriorAI

open scoped Matrix ENNReal BigOperators
open Finset Matrix

noncomputable section

namespace Mo104683SparseSpans

abbrev I (n : ℕ) := Fin (2 ^ n)
abbrev M (n : ℕ) := Matrix (I n) (I n) ℝ

def parent {n : ℕ} (i : I n) : I n := ⟨i.val / 2, (Nat.div_le_self ..).trans_lt i.isLt⟩

def shift (n : ℕ) : M n := fun i j => if i ≠ 0 ∧ parent i = j then 1 else 0

def D (n : ℕ) : M n := 1 - shift n

def inverseD (n : ℕ) : M n := ∑ k ∈ range (n + 1), shift n ^ k

def ones (n : ℕ) : I n → ℝ := fun _ => 1

def root (n : ℕ) : I n → ℝ := fun i => if i = 0 then 1 else 0

def mass (n : ℕ) : I n → ℝ :=
  (2 ^ n : ℝ)⁻¹ • ((inverseD n)ᵀ *ᵥ ones n)

lemma shift_mulVec {n : ℕ} (x : I n → ℝ) (i : I n) :
    (shift n *ᵥ x) i = if i = 0 then 0 else x (parent i) := by
  classical
  by_cases h : i = 0
  · simp [shift, Matrix.mulVec, dotProduct, h]
  · simp [shift, Matrix.mulVec, dotProduct, h, ite_mul]

lemma shift_power_zero_at {n : ℕ} (k : ℕ) (x : I n → ℝ) (i : I n)
    (hi : i.val < 2 ^ k) : ((shift n ^ (k + 1)) *ᵥ x) i = 0 := by
  induction k generalizing i with
  | zero =>
    have h : i = 0 := Fin.ext (by simpa using hi)
    simp [pow_one, shift_mulVec, h]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shift_mulVec]
    split
    · rfl
    · apply ih
      change i.val / 2 < _
      rw [pow_succ] at hi
      omega

lemma shift_power_zero (n : ℕ) : shift n ^ (n + 1) = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  funext i
  rw [shift_power_zero_at n x i i.isLt, Matrix.zero_mulVec]
  rfl

lemma inverseD_mul_D (n : ℕ) : inverseD n * D n = 1 := by
  simp [inverseD, D, geom_sum_mul_neg, shift_power_zero]

lemma D_mul_inverseD (n : ℕ) : D n * inverseD n = 1 := by
  simp [inverseD, D, mul_neg_geom_sum, shift_power_zero]

lemma D_ones (n : ℕ) : D n *ᵥ ones n = root n := by
  funext i
  simp only [D, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, shift_mulVec]
  split <;> simp_all [ones, root]

lemma D_transpose_mass (n : ℕ) :
    (D n)ᵀ *ᵥ mass n = (2 ^ n : ℝ)⁻¹ • ones n := by
  rw [mass, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    inverseD_mul_D, Matrix.transpose_one, Matrix.one_mulVec]

lemma shift_pow_mulVec_ones_bounds (n k : ℕ) (i : I n) :
    0 ≤ ((shift n ^ k) *ᵥ ones n) i ∧ ((shift n ^ k) *ᵥ ones n) i ≤ 1 := by
  induction k generalizing i with
  | zero => simp [ones]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shift_mulVec]
    split
    · norm_num
    · exact ih _

lemma shift_nonneg (n k : ℕ) (i j : I n) : 0 ≤ (shift n ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (by by_cases h : i ≠ 0 ∧ parent i = l <;> simp [shift, h]) (ih l j)

lemma mass_nonneg (n : ℕ) (i : I n) : 0 ≤ mass n i := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    ones, mul_one, inverseD, Matrix.sum_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => shift_nonneg n k j i)

lemma sum_mass_le (n : ℕ) : ∑ i, mass n i ≤ n + 1 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  simp only [mass, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    ones, mul_one, inverseD, Matrix.sum_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (I n))) (t := range (n + 1))]
  rw [← div_eq_inv_mul, div_le_iff₀ hN]
  calc
    ∑ y ∈ range (n + 1), ∑ x : I n, ∑ x_1 : I n, (shift n ^ y) x x_1
      = ∑ y ∈ range (n + 1), ∑ x : I n, ((shift n ^ y) *ᵥ ones n) x := by
        simp [Matrix.mulVec, dotProduct, ones]
    _ ≤ ∑ _y ∈ range (n + 1), ∑ _x : I n, (1 : ℝ) := by
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
        (shift_pow_mulVec_ones_bounds n k i).2
    _ = (↑n + 1) * 2 ^ n := by simp [I]


abbrev C (n : ℕ) := Bool × (I n × I n)
abbrev E (n : ℕ) := M n × M n

def A (n : ℕ) : M n →ₗ[ℝ] E n where
  toFun F := (D n * F, F * D n)
  map_add' F G := by simp [mul_add, add_mul]
  map_smul' r F := by simp

def B (n : ℕ) : M n →ₗ[ℝ] E n where
  toFun G := (-(G * (D n)ᵀ), (D n)ᵀ * G)
  map_add' F G := by simp [mul_add, add_mul, add_comm]
  map_smul' r F := by simp [smul_neg]

def flat (n : ℕ) : E n →ₗ[ℝ] (C n → ℝ) where
  toFun X i := if i.1 then X.2 i.2.1 i.2.2 else X.1 i.2.1 i.2.2
  map_add' X Y := by ext ⟨b, i, j⟩; cases b <;> rfl
  map_smul' r X := by ext ⟨b, i, j⟩; cases b <;> rfl

@[simp] lemma flat_false {n} (X : E n) (i j : I n) : flat n X (false,i,j) = X.1 i j := rfl
@[simp] lemma flat_true {n} (X : E n) (i j : I n) : flat n X (true,i,j) = X.2 i j := rfl

lemma flat_injective (n : ℕ) : Function.Injective (flat n) := by
  intro X Y h
  apply Prod.ext
  · ext i j; exact congrFun h (false,i,j)
  · ext i j; exact congrFun h (true,i,j)

lemma flat_surjective (n : ℕ) : Function.Surjective (flat n) := by
  intro f
  refine ⟨(fun i j => f (false,i,j), fun i j => f (true,i,j)), ?_⟩
  funext ⟨b,i,j⟩
  cases b <;> rfl

lemma flat_pair {n} (X Y : E n) :
    dotProduct (flat n X) (flat n Y) =
      Matrix.trace (X.1ᵀ * Y.1) + Matrix.trace (X.2ᵀ * Y.2) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, flat_true, flat_false,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun i j => X.1 j i * Y.1 j i)]
  rw [Finset.sum_comm (f := fun i j => X.2 j i * Y.2 j i), add_comm]

lemma A_B_pair (n : ℕ) (F G : M n) :
    dotProduct (flat n (A n F)) (flat n (B n G)) = 0 := by
  rw [flat_pair]
  change Matrix.trace ((D n * F)ᵀ * -(G * (D n)ᵀ)) +
    Matrix.trace ((F * D n)ᵀ * ((D n)ᵀ * G)) = 0
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_neg, Matrix.trace_neg]
  have h : Matrix.trace (Fᵀ * (D n)ᵀ * (G * (D n)ᵀ)) =
      Matrix.trace ((D n)ᵀ * Fᵀ * ((D n)ᵀ * G)) := by
    calc
      _ = Matrix.trace ((Fᵀ * ((D n)ᵀ * G)) * (D n)ᵀ) := by simp only [mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm, mul_assoc]
  rw [h, neg_add_cancel]

lemma A_injective (n : ℕ) : Function.Injective (A n) := by
  intro F G h
  have h' : D n * F = D n * G := congrArg Prod.fst h
  have hh := congrArg (inverseD n * ·) h'
  simpa only [← mul_assoc, inverseD_mul_D, one_mul] using hh

lemma B_injective (n : ℕ) : Function.Injective (B n) := by
  intro F G h
  have h' : (D n)ᵀ * F = (D n)ᵀ * G := congrArg Prod.snd h
  have hh := congrArg ((inverseD n)ᵀ * ·) h'
  simpa only [← mul_assoc, ← Matrix.transpose_mul, D_mul_inverseD,
    Matrix.transpose_one, one_mul] using hh

def splitMap (n : ℕ) : E n →ₗ[ℝ] E n :=
  (A n).comp (LinearMap.fst ℝ _ _) + (B n).comp (LinearMap.snd ℝ _ _)

lemma splitMap_surjective (n : ℕ) : Function.Surjective (splitMap n) := by
  apply LinearMap.injective_iff_surjective.mp
  apply (LinearMap.ker_eq_bot).mp
  apply bot_unique
  intro ⟨F,G⟩ h
  have hab : A n F + B n G = 0 := h
  have hf : flat n (A n F) = -flat n (B n G) := by
    simpa using congrArg (flat n) (eq_neg_of_add_eq_zero_left hab)
  have hzero : dotProduct (flat n (A n F)) (flat n (A n F)) = 0 := by
    nth_rw 2 [hf]
    rw [dotProduct_neg, A_B_pair, neg_zero]
  have ha : flat n (A n F) = 0 := by
    funext i
    have hi := Finset.single_le_sum
      (f := fun j => flat n (A n F) j * flat n (A n F) j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
    change _ ≤ dotProduct (flat n (A n F)) (flat n (A n F)) at hi
    rw [hzero] at hi
    change flat n (A n F) i = 0
    nlinarith
  have hF : F = 0 := A_injective n (flat_injective n (by simpa using ha))
  have hG : G = 0 := B_injective n (by simpa [hF] using hab)
  simp [hF,hG]


open OMA.S_mo_104683

abbrev Positions := Σ n : ℕ, C n

instance : Infinite Positions :=
  Infinite.of_injective (fun n : ℕ => (⟨n,false,0,0⟩ : Positions)) fun _ _ h =>
    congrArg Sigma.fst h

def enumerate : ℕ ≃ Positions := Classical.choice nonempty_equiv_of_countable

def place (n : ℕ) : C n ↪ ℕ where
  toFun i := enumerate.symm ⟨n,i⟩
  inj' i j h := by simpa using enumerate.symm.injective h

lemma place_eq_depth {n m : ℕ} {i : C n} {j : C m} (h : place n i = place m j) : n = m :=
  congrArg Sigma.fst (enumerate.symm.injective h)

abbrev LP (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

def put (p : ℝ≥0∞) (n : ℕ) : (C n → ℝ) →ₗ[ℝ] LP p where
  toFun f := ∑ i, lp.single (E := fun _ : ℕ => ℝ) p (place n i) (f i)
  map_add' f g := by simp [lp.single_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact lp.single_smul (E := fun _ : ℕ => ℝ) p (place n i) r (f i)

@[simp] lemma put_apply {p n} (f : C n → ℝ) (i : C n) : put p n f (place n i) = f i := by
  change (∑ j, lp.single (E := fun _ : ℕ => ℝ) p (place n j) (f j)) (place n i) = f i
  rw [lp.coeFn_sum, Finset.sum_apply]
  calc
    _ = lp.single (E := fun _ : ℕ => ℝ) p (place n i) (f i) (place n i) := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact lp.single_apply_ne _ _ _ (fun h => hj ((place n).injective h).symm)
      · simp
    _ = _ := lp.single_apply_self (E := fun _ : ℕ => ℝ) p (place n i) (f i)

lemma put_apply_off {p n} (f : C n → ℝ) {j : ℕ} (h : j ∉ Set.range (place n)) :
    put p n f j = 0 := by
  change (∑ i, lp.single (E := fun _ : ℕ => ℝ) p (place n i) (f i)) j = 0
  simp only [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact lp.single_apply_ne _ _ _ (fun he => h ⟨i,he.symm⟩)

def restrictBlock (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : LP p →L[ℝ] (C n → ℝ) :=
  ContinuousLinearMap.pi fun i => lp.evalCLM ℝ _ p (place n i)

@[simp] lemma local_apply {p} [Fact (1 ≤ p)] {n} (x : LP p) (i : C n) :
    restrictBlock p n x i = x (place n i) := rfl

@[simp] lemma enumerate_place (n : ℕ) (i : C n) : enumerate (place n i) = ⟨n,i⟩ :=
  enumerate.apply_symm_apply _

def col (s : Bool) (n : ℕ) : M n →ₗ[ℝ] (C n → ℝ) :=
  (flat n).comp (if s then A n else B n)

def basisMat {n} (i : C n) : M n := if i.1 then 0 else Matrix.single i.2.1 i.2.2 1

def packed (s : Bool) (k : Positions) : LP 2 := put 2 k.1 (col s k.1 (basisMat k.2))

def family (s : Bool) (j : ℕ) : ℕ → ℝ := packed s (enumerate j)

lemma family_eq_of_enumerate {j n : ℕ} {i : C n} (s : Bool)
    (h : enumerate j = ⟨n,i⟩) :
    family s j = (put 2 n (col s n (basisMat i)) : ℕ → ℝ) := by
  unfold family
  rw [h]
  rfl

def spanP (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Bool) := spanClosure p (family s)

lemma put_col_mem {p} [Fact (1 ≤ p)] (s : Bool) (n : ℕ) (F : M n) :
    put p n (col s n F) ∈ spanP p s := by
  classical
  rw [Matrix.matrix_eq_sum_single F]
  simp only [map_sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  have h : Matrix.single i j (F i j) = F i j • Matrix.single i j (1 : ℝ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul]
  apply Submodule.smul_mem
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨place n (false,i,j), fun k => ?_⟩
  rw [family_eq_of_enumerate s (enumerate_place n (false,i,j))]
  by_cases hk : k ∈ Set.range (place n)
  · obtain ⟨l,rfl⟩ := hk
    simp [basisMat]
  · rw [put_apply_off _ hk, put_apply_off _ hk]

lemma local_col_mem {p} [Fact (1 ≤ p)] (s : Bool) (n : ℕ) {x : LP p}
    (hx : x ∈ spanP p s) : restrictBlock p n x ∈ LinearMap.range (col s n) := by
  apply (Submodule.topologicalClosure_minimal (s := Submodule.span ℝ _)
    (t := (LinearMap.range (col s n)).comap (restrictBlock p n).toLinearMap) ?_ ?_) hx
  · apply Submodule.span_le.mpr
    rintro y ⟨j,hj⟩
    change restrictBlock p n y ∈ LinearMap.range (col s n)
    cases heq : enumerate j with
    | mk m k =>
      have hh (i : C n) : y (place n i) = put 2 m (col s m (basisMat k)) (place n i) := by
        exact (hj _).trans (congrFun (family_eq_of_enumerate s heq) _)
      by_cases hnm : n = m
      · subst m
        refine ⟨basisMat k, ?_⟩
        funext i
        rw [local_apply, hh, put_apply]
      · have hz : restrictBlock p n y = 0 := by
          funext i
          rw [local_apply, hh, put_apply_off (n := m)]
          rfl
          rintro ⟨l,hl⟩
          exact hnm (place_eq_depth hl.symm)
        rw [hz]
        exact Submodule.zero_mem _
  · change IsClosed ((restrictBlock p n) ⁻¹' ((col s n).range : Set (C n → ℝ)))
    exact (Submodule.closed_of_finiteDimensional _).preimage (restrictBlock p n).continuous

lemma local_put {p} [Fact (1 ≤ p)] (n : ℕ) (f : C n → ℝ) :
    restrictBlock p n (put p n f) = f := by ext i; simp


lemma block_inner_eq {n m : ℕ} (f : C n → ℝ) (g : C m → ℝ) (hnm : n ≠ m) :
    inner ℝ (put 2 n f) (put 2 m g) = 0 := by
  rw [lp.inner_eq_tsum]
  calc
    _ = ∑' (_ : ℕ), (0 : ℝ) := ?_
    _ = 0 := tsum_zero
  apply tsum_congr
  intro i
  by_cases hi : i ∈ Set.range (place n)
  · obtain ⟨j,rfl⟩ := hi
    rw [put_apply_off (n := m) g]
    · simp
    · rintro ⟨k,hk⟩
      exact hnm (place_eq_depth hk.symm)
  · rw [put_apply_off _ hi]
    simp

lemma block_inner_same {n : ℕ} (f g : C n → ℝ) :
    inner ℝ (put 2 n f) (put 2 n g) = dotProduct f g := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := univ.map (place n))]
  · simp [dotProduct, mul_comm]
  · intro i hi
    rw [put_apply_off _ (by simpa using hi)]
    simp

lemma spanP_two_orthogonal : spanP 2 true ≤ (spanP 2 false)ᗮ := by
  apply Submodule.topologicalClosure_minimal (ht := Submodule.isClosed_orthogonal _)
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi⟩
  let s := enumerate i
  have hx : x = put 2 s.1 (col true s.1 (basisMat s.2)) := lp.ext (funext hi)
  have hle : spanP 2 false ≤ (ℝ ∙ x)ᗮ := by
    apply Submodule.topologicalClosure_minimal (ht := Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro y ⟨j,hj⟩
    let t := enumerate j
    have hy : y = put 2 t.1 (col false t.1 (basisMat t.2)) := lp.ext (funext hj)
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
    rw [hx, hy]
    by_cases h : s.1 = t.1
    · rcases s with ⟨n,a⟩
      rcases t with ⟨m,b⟩
      change n = m at h
      subst m
      rw [block_inner_same]
      exact A_B_pair n (basisMat a) (basisMat b)
    · exact block_inner_eq _ _ h
  exact Submodule.orthogonal_le hle (Submodule.le_orthogonal_orthogonal _
    (Submodule.mem_span_singleton_self x))

lemma single_mem_sup (i : ℕ) :
    lp.single (E := fun _ : ℕ => ℝ) 2 i 1 ∈ spanP 2 true ⊔ spanP 2 false := by
  classical
  cases hi : enumerate i with
  | mk n k =>
    have hei : place n k = i := enumerate.injective ((enumerate_place _ _).trans hi.symm)
    obtain ⟨Z,hZ⟩ := flat_surjective n (Pi.single (M := fun _ : C n => ℝ) k (1 : ℝ))
    obtain ⟨⟨F,G⟩,hFG⟩ := splitMap_surjective n Z
    have h : put 2 n (col true n F) + put 2 n (col false n G) =
        lp.single (E := fun _ : ℕ => ℝ) 2 i 1 := by
      calc
        _ = put 2 n (flat n (splitMap n (F,G))) := by
          simp [splitMap, col]
        _ = put 2 n (Pi.single (M := fun _ : C n => ℝ) k (1 : ℝ)) := by rw [hFG,hZ]
        _ = _ := by
          change (∑ j, lp.single (E := fun _ : ℕ => ℝ) 2 (place n j) (Pi.single (M := fun _ : C n => ℝ) k (1 : ℝ) j)) = _
          simp only [Pi.single_apply]
          calc
            _ = lp.single (E := fun _ : ℕ => ℝ) 2 (place n k) 1 := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hl
                simp [hl]
              · simp
            _ = _ := by rw [hei]
    exact Submodule.mem_sup.mpr ⟨_, put_col_mem true n F, _, put_col_mem false n G, h⟩

lemma spanP_two_eq : spanP 2 true = (spanP 2 false)ᗮ := by
  let A0 := spanP 2 true
  let B0 := spanP 2 false
  have hAclosed : IsClosed (A0 : Set (LP 2)) := Submodule.isClosed_topologicalClosure _
  letI := hAclosed.completeSpace_coe
  have hsup : (A0 ⊔ B0)ᗮ = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    apply lp.ext
    funext i
    have h := (Submodule.mem_orthogonal' _ _).mp hx _ (single_mem_sup i)
    rw [lp.inner_eq_tsum] at h
    simpa [lp.single_apply, Real.inner_apply, Pi.single_apply, ite_mul] using h
  apply le_antisymm spanP_two_orthogonal
  intro x hx
  have hp := A0.sub_starProjection_mem_orthogonal x
  have hPA := A0.starProjection_apply_mem x
  have hz : x - A0.starProjection x ∈ (A0 ⊔ B0)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal ha hp,
      Submodule.inner_right_of_mem_orthogonal hb
        (B0ᗮ.sub_mem hx (spanP_two_orthogonal hPA)), add_zero]
  have he : x - A0.starProjection x = 0 := by simpa [hsup] using hz
  rwa [sub_eq_zero.mp he]


def child {n : ℕ} (i : I n) (d : ℕ) : I n :=
  ⟨(2 * i.val + d) % (2 ^ n), Nat.mod_lt _ (by positivity)⟩

def near {n : ℕ} (i : I n) : Finset (I n) := {i, parent i, child i 0, child i 1}

lemma near_card {n} (i : I n) : (near i).card ≤ 4 := by
  calc
    _ ≤ ({parent i, child i 0, child i 1} : Finset (I n)).card + 1 := card_insert_le _ _
    _ ≤ ({child i 0, child i 1} : Finset (I n)).card + 1 + 1 :=
      Nat.add_le_add_right (card_insert_le _ _) _
    _ ≤ 4 := by
      have := card_insert_le (child i 0) {child i 1}
      simp only [card_singleton] at this
      omega

lemma parent_child {n} {i j : I n} (h : parent i = j) :
    i = child j 0 ∨ i = child j 1 := by
  have hh : i.val / 2 = j.val := congrArg Fin.val h
  by_cases hm : i.val % 2 = 0
  · left
    apply Fin.ext
    have hv : 2 * j.val + 0 = i.val := by omega
    simp [child, hv, Nat.mod_eq_of_lt i.isLt]
  · right
    apply Fin.ext
    have hv : 2 * j.val + 1 = i.val := by omega
    simp [child, hv, Nat.mod_eq_of_lt i.isLt]

lemma D_entry {n} (i j : I n) :
    D n i j = 0 ∨ D n i j = 1 ∨ D n i j = -1 := by
  change ((1 : M n) i j - shift n i j = 0) ∨ _ ∨ _
  by_cases h₁ : i = j
  · subst j
    by_cases h₂ : i ≠ 0 ∧ parent i = i <;> simp [D,shift,h₂]
  · by_cases h₂ : i ≠ 0 ∧ parent i = j <;> simp [D,shift,h₁,h₂]

lemma D_nonzero_near {n} (i j : I n) (h : D n i j ≠ 0) :
    j ∈ near i ∧ i ∈ near j := by
  by_cases hij : i = j
  · subst j
    simp [near]
  · have hpar : parent i = j := by
      by_contra hn
      exact h (by simp [D, shift, hij, hn])
    constructor
    · simp [near, hpar]
    · rcases parent_child hpar with hp | hp <;> simp [near, hp]

lemma col_false_false {n} (x y u v : I n) :
    col false n (basisMat (false,u,v)) (false,x,y) =
      if x = u then -D n y v else 0 := by
  by_cases h : x = u
  · subst x
    simp [col, basisMat, B, Matrix.single_mul_apply_same]
  · simp [col, basisMat, B, h, Matrix.single_mul_apply_of_ne]

lemma col_false_true {n} (x y u v : I n) :
    col false n (basisMat (false,u,v)) (true,x,y) =
      if y = v then D n u x else 0 := by
  by_cases h : y = v
  · subst y
    simp [col, basisMat, B, Matrix.mul_single_apply_same]
  · simp [col, basisMat, B, h, Matrix.mul_single_apply_of_ne]

lemma col_true_false {n} (x y u v : I n) :
    col true n (basisMat (false,u,v)) (false,x,y) =
      if y = v then D n x u else 0 := by
  by_cases h : y = v
  · subst y
    simp [col, basisMat, A, Matrix.mul_single_apply_same]
  · simp [col, basisMat, A, h, Matrix.mul_single_apply_of_ne]

lemma col_true_true {n} (x y u v : I n) :
    col true n (basisMat (false,u,v)) (true,x,y) =
      if x = u then D n v y else 0 := by
  by_cases h : x = u
  · subst x
    simp [col, basisMat, A, Matrix.single_mul_apply_same]
  · simp [col, basisMat, A, h, Matrix.single_mul_apply_of_ne]


lemma col_values {n} (s : Bool) (i j : C n) :
    let z := col s n (basisMat i) j
    z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨b,u,v⟩ := i
  obtain ⟨c,x,y⟩ := j
  cases b
  · cases c <;> cases s <;> simp only [col_false_false, col_false_true, col_true_false, col_true_true]
    all_goals
      split <;> rename_i h
      · first | exact D_entry .. | rcases D_entry y v with h0 | h1 | h2 <;> simp [*]
      · exact Or.inl rfl
  · simp [basisMat]

def box {n} (x y : I n) : Finset (C n) :=
  (univ : Finset Bool) ×ˢ (near x ×ˢ near y)

lemma box_card {n} (x y : I n) : (box x y).card ≤ 32 := by
  simpa [box, card_product] using
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul (near_card x) (near_card y))

lemma col_nonzero_boxes {n} (s : Bool) (i j : C n) (h : col s n (basisMat i) j ≠ 0) :
    j ∈ box i.2.1 i.2.2 ∧ i ∈ box j.2.1 j.2.2 := by
  obtain ⟨b,u,v⟩ := i
  obtain ⟨c,x,y⟩ := j
  cases b
  · cases c <;> cases s <;> simp only [col_false_false, col_false_true, col_true_false, col_true_true] at h
    all_goals
      split at h <;> rename_i he
      · subst_vars
        have hn := D_nonzero_near _ _ (by simpa only [neg_ne_zero] using h)
        simpa [box, near, and_comm, or_comm, or_left_comm] using hn
      · exact (h rfl).elim
  · simp [basisMat] at h

lemma family_nz {s : Bool} {i j : ℕ} (h : family s i j ≠ 0) :
    ∃ (k : C (enumerate i).1), j = place (enumerate i).1 k ∧
      col s (enumerate i).1 (basisMat (enumerate i).2) k ≠ 0 := by
  by_cases hj : j ∈ Set.range (place (enumerate i).1)
  · obtain ⟨k,rfl⟩ := hj
    exact ⟨k,rfl,by simpa [family, packed] using h⟩
  · exact (h (put_apply_off _ hj)).elim

lemma generator_sparse (s : Bool) (i : ℕ) :
    ∃ S T : Finset ℕ, (S.card : ℝ) < 33 ∧ (T.card : ℝ) < 33 ∧
      family s i = fun j => (S : Set ℕ).indicator (fun _ => (1 : ℝ)) j -
        (T : Set ℕ).indicator (fun _ => (1 : ℝ)) j := by
  classical
  let k := enumerate i
  let W := (box k.2.2.1 k.2.2.2).map (place k.1)
  let S := W.filter fun j => family s i j = 1
  let T := W.filter fun j => family s i j = -1
  have hW : W.card ≤ 32 := by simpa [W] using box_card k.2.2.1 k.2.2.2
  have hS : S.card ≤ 32 := (card_filter_le W (fun j => family s i j = 1)).trans hW
  have hT : T.card ≤ 32 := (card_filter_le W (fun j => family s i j = -1)).trans hW
  refine ⟨S,T,by exact_mod_cast (show S.card < 33 by omega),
    by exact_mod_cast (show T.card < 33 by omega),?_⟩
  funext j
  by_cases hj : family s i j = 0
  · simp [S,T,hj]
  · obtain ⟨m,rfl,hm⟩ := family_nz hj
    have hw : place (enumerate i).1 m ∈ W := mem_map.mpr ⟨m,(col_nonzero_boxes s k.2 m hm).1,rfl⟩
    obtain hv | hv | hv := col_values s k.2 m
    · exact (hm hv).elim
    · have h : family s i (place (enumerate i).1 m) = 1 := by simpa [family,packed,k] using hv
      norm_num [Set.indicator_apply,S,T,hw,h]
    · have h : family s i (place (enumerate i).1 m) = -1 := by simpa [family,packed,k] using hv
      norm_num [Set.indicator_apply,S,T,hw,h]

lemma active_sparse (j : ℕ) :
    {i | family true i j ≠ 0 ∨ family false i j ≠ 0}.Finite ∧
      (({i | family true i j ≠ 0 ∨ family false i j ≠ 0} : Set ℕ).ncard : ℝ) < 33 := by
  classical
  let k := enumerate j
  let W := (box k.2.2.1 k.2.2.2).map (place k.1)
  have hs : {i | family true i j ≠ 0 ∨ family false i j ≠ 0} ⊆ (W : Set ℕ) := by
    have aux (s : Bool) (i : ℕ) (h : family s i j ≠ 0) : i ∈ W := by
      obtain ⟨m,hmj,hm⟩ := family_nz h
      have hk : k = ⟨(enumerate i).1,m⟩ := by
        change enumerate j = _
        rw [hmj, enumerate_place]
      have hi : i = place (enumerate i).1 (enumerate i).2 := enumerate.symm_apply_apply i |>.symm
      rw [hi]
      unfold W
      rw [hk]
      exact mem_map.mpr ⟨_,(col_nonzero_boxes s _ _ hm).2,rfl⟩
    rintro i (h | h)
    · exact aux true i h
    · exact aux false i h
  have hc : W.card ≤ 32 := by simpa [W] using box_card k.2.2.1 k.2.2.2
  refine ⟨W.finite_toSet.subset hs,?_⟩
  have hn := Set.ncard_le_ncard hs W.finite_toSet
  rw [Set.ncard_coe_finset] at hn
  exact_mod_cast (lt_of_le_of_lt (hn.trans hc) (by decide : 32 < 33))


def amp (n : ℕ) : ℝ := (2 ^ n : ℝ)⁻¹

def spread (n : ℕ) : C n → ℝ := flat n (0, fun _ _ => amp n)

def spikeA (n : ℕ) : C n → ℝ := col true n (vecMulVec (ones n) (mass n))

def spikeB (n : ℕ) : C n → ℝ := col false n (vecMulVec (mass n) (ones n))

def light (n : ℕ) := spikeA n - spikeB n

lemma spikeA_parts (n : ℕ) :
    spikeA n = flat n (vecMulVec (root n) (mass n), fun _ _ => amp n) := by
  change flat n (D n * vecMulVec _ _, vecMulVec _ _ * D n) = _
  have hh : mass n ᵥ* D n = (2 ^ n : ℝ)⁻¹ • ones n := by
    simpa only [Matrix.transpose_transpose] using
      (Matrix.vecMul_transpose (D n)ᵀ (mass n)).trans (D_transpose_mass n)
  rw [Matrix.mul_vecMulVec, D_ones, Matrix.vecMulVec_mul, hh]
  apply congrArg (fun X : M n => flat n (vecMulVec (root n) (mass n), X))
  ext i j
  simp [Matrix.vecMulVec_apply,ones,amp]

lemma spikeB_parts (n : ℕ) :
    spikeB n = flat n (-vecMulVec (mass n) (root n), fun _ _ => amp n) := by
  change flat n (-(vecMulVec _ _ * (D n)ᵀ), (D n)ᵀ * vecMulVec _ _) = _
  rw [Matrix.vecMulVec_mul, Matrix.vecMul_transpose, D_ones,
    Matrix.mul_vecMulVec, D_transpose_mass]
  apply congrArg (fun X : M n => flat n (-vecMulVec (mass n) (root n), X))
  ext i j
  simp [Matrix.vecMulVec_apply,ones,amp]

lemma sum_norm_light_le (n : ℕ) : (∑ i : C n, ‖light n i‖) ≤ 2 * (n + 1) := by
  have hr0 (i : I n) : 0 ≤ root n i := by
    unfold root
    split <;> positivity
  have hn (i j : I n) : 0 ≤ root n i * mass n j + mass n i * root n j :=
    add_nonneg (mul_nonneg (hr0 i) (mass_nonneg n j)) (mul_nonneg (mass_nonneg n i) (hr0 j))
  have hr : ∑ i, root n i = 1 := by simp [root]
  have hf (i j : I n) : ‖light n (false,i,j)‖ = root n i * mass n j + mass n i * root n j := by
    simp only [light, spikeA_parts, spikeB_parts, Pi.sub_apply, flat_false,
      Matrix.neg_apply, Matrix.vecMulVec_apply, sub_neg_eq_add, Real.norm_eq_abs]
    exact abs_of_nonneg (hn i j)
  have ht (i j : I n) : ‖light n (true,i,j)‖ = 0 := by
    simp [light, spikeA_parts, spikeB_parts]
  have h1 : (∑ i : I n, ∑ j : I n, root n i * mass n j) = ∑ j, mass n j := by
    simp_rw [← mul_sum, ← sum_mul, hr, one_mul]
  have h2 : (∑ i : I n, ∑ j : I n, mass n i * root n j) = ∑ i, mass n i := by
    simp_rw [← mul_sum, hr, mul_one]
  have he : (∑ i : C n, ‖light n i‖) = 2 * ∑ i, mass n i := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hf, ht]
    simp only [sum_const_zero, zero_add, sum_add_distrib, h1,h2,two_mul]
  rw [he]
  gcongr
  exact sum_mass_le n

lemma norm_light_le {p} [Fact (1 ≤ p)] (n : ℕ) :
    ‖put p n (light n)‖ ≤ 2 * (n + 1) := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  change ‖∑ i : C n, lp.single (E := fun _ : ℕ => ℝ) p (place n i) (light n i)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  simp_rw [lp.norm_single (E := fun _ : ℕ => ℝ) hp]
  exact sum_norm_light_le n

lemma spread_pair (n : ℕ) : dotProduct (spread n) (spikeA n) = 1 := by
  simp [spread, spikeA_parts, dotProduct, Fintype.sum_prod_type, amp, I,
    pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]

lemma amp_pos (n : ℕ) : 0 < amp n := by unfold amp; positivity

lemma spread_norm_finite {p} [Fact (1 ≤ p)] (hp : 0 < p.toReal) (n : ℕ) :
    ‖put p n (spread n)‖ = (2 ^ n : ℝ) ^ (2 / p.toReal - 1) := by
  rw [lp.norm_eq_tsum_rpow hp, tsum_eq_sum (s := univ.map (place n))]
  · have hN : 0 < (2 ^ n : ℝ) := by positivity
    simp only [Finset.sum_map, put_apply, spread, Fintype.sum_prod_type, Fintype.sum_bool,
      flat_true, flat_false, Matrix.zero_apply, Real.norm_eq_abs, abs_zero, Real.zero_rpow hp.ne',
      sum_const_zero, add_zero, abs_of_pos (amp_pos n), sum_const, card_univ,
      nsmul_eq_mul, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [amp, Real.inv_rpow hN.le, ← mul_assoc, ← pow_two,
      ← Real.rpow_natCast, ← div_eq_mul_inv, ← Real.rpow_sub hN, ← Real.rpow_mul hN.le]
    congr 1
    norm_num
    field_simp
  · intro i hi
    rw [put_apply_off _ (by simpa using hi), norm_zero, Real.zero_rpow hp.ne']

lemma spread_norm_infty (n : ℕ) : ‖put ⊤ n (spread n)‖ ≤ amp n := by
  apply lp.norm_le_of_forall_le (amp_pos n).le
  intro i
  by_cases hi : i ∈ Set.range (place n)
  · obtain ⟨⟨b,x,y⟩,rfl⟩ := hi
    rw [put_apply]
    cases b <;> simp [spread, Real.norm_eq_abs, abs_of_pos (amp_pos n), (amp_pos n).le]
  · rw [put_apply_off _ hi, norm_zero]
    exact (amp_pos n).le

lemma open_sum_bound {p} [Fact (1 ≤ p)] (h : spanP p true ⊔ spanP p false = ⊤) :
    ∃ K > (0 : ℝ), ∀ x : LP p,
      ∃ a ∈ spanP p true, ∃ b ∈ spanP p false, a+b=x ∧ ‖a‖ ≤ K * ‖x‖ := by
  let U := spanP p true
  let V := spanP p false
  haveI : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let T : (U × V) →L[ℝ] LP p :=
    U.subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) +
      V.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hT : Function.Surjective T := by
    intro x
    have hx : x ∈ U ⊔ V := by simp [U,V,h]
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),hab⟩
  obtain ⟨K,hK,hT'⟩ := T.exists_preimage_norm_le hT
  refine ⟨K,hK,fun x => ?_⟩
  obtain ⟨⟨a,b⟩,h1,h2⟩ := hT' x
  exact ⟨a,a.2,b,b.2,h1,(norm_fst_le (a,b)).trans h2⟩

open Filter Topology in
lemma exp_not_bounded_by_linear {r : ℝ} (hr : 1 < r) (K : ℝ) :
    ¬ ∀ n : ℕ, r ^ n ≤ K * (n + 1) := by
  intro h
  have h0 : ∀ n : ℕ, 0 < r ^ n := fun _ => pow_pos (by linarith) _
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / r ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h2 : Tendsto (fun n : ℕ => 1 / r ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have hl : Tendsto (fun n : ℕ => K * ((n : ℝ) / r ^ n + 1 / r ^ n)) atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul K
  have he : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ K * ((n : ℝ) / r ^ n + 1 / r ^ n) := by
    apply Eventually.of_forall
    intro n
    rw [← add_div, ← mul_div_assoc, le_div_iff₀ (h0 n), one_mul]
    exact h n
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (le_of_tendsto_of_tendsto tendsto_const_nhds hl he)


lemma split_to_block {p} [Fact (1 ≤ p)] (n : ℕ) (f : C n → ℝ)
    {a b : LP p} (ha : a ∈ spanP p true) (hb : b ∈ spanP p false) (h : a+b=put p n f) :
    ∃ F G : M n, restrictBlock p n a = col true n F ∧
      restrictBlock p n b = col false n G ∧ col true n F + col false n G = f := by
  obtain ⟨F,hF⟩ := local_col_mem true n ha
  obtain ⟨G,hG⟩ := local_col_mem false n hb
  refine ⟨F,G,hF.symm,hG.symm,?_⟩
  rw [hF,hG,← map_add,h,local_put]

lemma low_estimate {p} [Fact (1 ≤ p)] (n : ℕ) {a b : LP p}
    (ha : a ∈ spanP p true) (hb : b ∈ spanP p false)
    (h : a+b=put p n (light n)) : ‖put p n (spread n)‖ ≤ ‖a‖ := by
  obtain ⟨F,G,hF,_,hFG⟩ := split_to_block n (light n) ha hb h
  have hinj := LinearMap.injective_iff_surjective.mpr (splitMap_surjective n)
  have hsame : (F,G) = (vecMulVec (ones n) (mass n), -vecMulVec (mass n) (ones n)) := by
    apply hinj
    apply flat_injective n
    simpa [splitMap, col, light, spikeA, spikeB, sub_eq_add_neg] using hFG
  have hFs : F = vecMulVec (ones n) (mass n) := congrArg Prod.fst hsame
  rw [hFs] at hF
  change restrictBlock p n a = spikeA n at hF
  apply lp.norm_mono (p := p) (ne_of_gt (zero_lt_one.trans_le Fact.out))
  intro j
  by_cases hj : j ∈ Set.range (place n)
  · obtain ⟨⟨t,i,k⟩,rfl⟩ := hj
    rw [put_apply]
    have hv := congrFun hF (t,i,k)
    rw [local_apply] at hv
    rw [hv, spikeA_parts]
    cases t <;> simp [spread]
  · simp [put_apply_off _ hj]

lemma high_estimate {p} [Fact (1 ≤ p)] (n : ℕ) {a b : LP p}
    (ha : a ∈ spanP p true) (hb : b ∈ spanP p false)
    (h : a+b=put p n (spread n)) : 1 ≤ (2 * (n + 1)) * ‖a‖ := by
  obtain ⟨F,G,hF,hG,hFG⟩ := split_to_block n (spread n) ha hb h
  have hAB : dotProduct (restrictBlock p n a) (spikeB n) = 0 := by
    rw [hF]
    exact A_B_pair n F _
  have hBA : dotProduct (col false n G) (spikeA n) = 0 := by
    rw [dotProduct_comm]
    exact A_B_pair n _ G
  have haA : dotProduct (restrictBlock p n a) (spikeA n) = 1 := by
    have ht := spread_pair n
    rw [← hFG, add_dotProduct, hBA, add_zero, ← hF] at ht
    exact ht
  have hpair : dotProduct (restrictBlock p n a) (light n) = 1 := by
    rw [light, dotProduct_sub, haA,hAB,sub_zero]
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  calc
    1 = |dotProduct (restrictBlock p n a) (light n)| := by simp [hpair]
    _ ≤ ∑ i, ‖a (place n i)‖ * ‖light n i‖ := by
      simp only [dotProduct, local_apply, Real.norm_eq_abs, ← abs_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖a‖ * ‖light n i‖ := by
      gcongr with i _
      exact lp.norm_apply_le_norm hp a _
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm ‖a‖]
      gcongr
      exact sum_norm_light_le n

lemma nat_rpow_scale (n : ℕ) (e : ℝ) : (2 ^ n : ℝ) ^ e = ((2 : ℝ) ^ e) ^ n := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

lemma no_sum (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : p ≠ 2) :
    spanP p true ⊔ spanP p false ≠ ⊤ := by
  intro h
  obtain ⟨K,hK,hbound⟩ := open_sum_bound h
  by_cases htop : p = ⊤
  · subst p
    apply exp_not_bounded_by_linear (by norm_num : (1 : ℝ) < 2) (2*K)
    intro n
    obtain ⟨a,ha,b,hb,hx,hn⟩ := hbound (put ⊤ n (spread n))
    have high := high_estimate n ha hb hx
    have hw := spread_norm_infty n
    have hh : 1 ≤ (2*K*(n+1)) * (2^n : ℝ)⁻¹ := by
      calc
        1 ≤ (2 * (n + 1)) * ‖a‖ := high
        _ ≤ (2 * (n + 1)) * (K * amp n) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hw hK.le)) (by positivity)
        _ = _ := by rw [amp]; ring
    rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at hh
  · have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) htop
    let e : ℝ := 2 / p.toReal - 1
    have hep : e ≠ 0 := by
      intro he
      have hq : p.toReal = 2 := by
        dsimp [e] at he
        have hz : 2 / p.toReal = 1 := by linarith
        have := (div_eq_iff hp.ne').mp hz
        linarith
      apply hp2
      rw [← ENNReal.ofReal_toReal htop, hq]
      norm_num
    obtain he | he := lt_or_gt_of_ne hep
    · have hbase : (1 : ℝ) < (2 : ℝ) ^ (-e) :=
        Real.one_lt_rpow (by norm_num) (by linarith)
      apply exp_not_bounded_by_linear hbase (2*K)
      intro n
      obtain ⟨a,ha,b,hb,hx,hn⟩ := hbound (put p n (spread n))
      have high := high_estimate n ha hb hx
      have hh : 1 ≤ (2*K*(n+1)) * (2^n : ℝ)^e := by
        calc
          1 ≤ (2 * (n + 1)) * ‖a‖ := high
          _ ≤ (2 * (n + 1)) * (K * ‖put p n (spread n)‖) := by gcongr
          _ = _ := by rw [spread_norm_finite hp]; dsimp [e]; ring
      rw [← nat_rpow_scale, Real.rpow_neg (by positivity)]
      exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < (2 ^ n : ℝ) ^ e)).mpr hh
    · have hbase : (1 : ℝ) < (2 : ℝ) ^ e := Real.one_lt_rpow (by norm_num) he
      apply exp_not_bounded_by_linear hbase (2*K)
      intro n
      obtain ⟨a,ha,b,hb,hx,hn⟩ := hbound (put p n (light n))
      have low := low_estimate n ha hb hx
      calc
        _ = ‖put p n (spread n)‖ := by rw [spread_norm_finite hp]; exact (nat_rpow_scale n e).symm
        _ ≤ ‖a‖ := low
        _ ≤ K * ‖put p n (light n)‖ := hn
        _ ≤ K * (2 * (n + 1)) := by gcongr; exact norm_light_le n
        _ = _ := by ring

theorem refutation : ¬ (type_of% @OMA.S_mo_104683.main) := by
  intro h
  obtain ⟨p,hp,hp2,h⟩ := h 33 (by norm_num)
  letI := hp
  apply no_sum p hp2
  apply h (family true) (family false) _ active_sparse spanP_two_eq
  intro v hv i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact generator_sparse true i
  · exact generator_sparse false i

end Mo104683SparseSpans

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104683.main) := Mo104683SparseSpans.refutation
