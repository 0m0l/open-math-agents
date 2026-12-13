import OMAStatements.S_mo_408024

open OMA.S_mo_408024

namespace OMA.P_mo_408024

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ### Part 1: Basic algebra and measure properties of `FinitelyAdditiveIsoProb` -/

lemma inter_mem (P : FinitelyAdditiveIsoProb) {A B : Set E3}
    (hA : A ∈ P.domain) (hB : B ∈ P.domain) : A ∩ B ∈ P.domain := by
  have h1 : unitCube \ A ∈ P.domain := P.sdiff_mem A hA
  have h2 : unitCube \ B ∈ P.domain := P.sdiff_mem B hB
  have h3 : unitCube \ ((unitCube \ A) ∪ (unitCube \ B)) ∈ P.domain :=
    P.sdiff_mem _ (P.union_mem _ h1 _ h2)
  have heq : A ∩ B = unitCube \ ((unitCube \ A) ∪ (unitCube \ B)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_union]
    constructor
    · rintro ⟨hxA, hxB⟩
      exact ⟨P.subset_cube A hA hxA, by tauto⟩
    · rintro ⟨hxC, hnot⟩
      tauto
  rwa [heq]

lemma diff_mem (P : FinitelyAdditiveIsoProb) {A B : Set E3}
    (hA : A ∈ P.domain) (hB : B ∈ P.domain) : A \ B ∈ P.domain := by
  have h : A \ B = A ∩ (unitCube \ B) := by
    ext x
    simp only [Set.mem_diff, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxA, hxB⟩
      exact ⟨hxA, P.subset_cube A hA hxA, hxB⟩
    · rintro ⟨hxA, _, hxB⟩
      exact ⟨hxA, hxB⟩
  rw [h]
  exact inter_mem P hA (P.sdiff_mem B hB)

lemma val_mono (P : FinitelyAdditiveIsoProb) {A B : Set E3}
    (hA : A ∈ P.domain) (hB : B ∈ P.domain) (hAB : A ⊆ B) : P.val A ≤ P.val B := by
  have hdiff : B \ A ∈ P.domain := diff_mem P hB hA
  have hunion : A ∪ (B \ A) = B := Set.union_diff_cancel hAB
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hadd := P.add_disjoint A hA (B \ A) hdiff hdisj
  rw [hunion] at hadd
  have hnn := P.nonneg (B \ A) hdiff
  linarith

lemma val_union_le (P : FinitelyAdditiveIsoProb) {A B : Set E3}
    (hA : A ∈ P.domain) (hB : B ∈ P.domain) : P.val (A ∪ B) ≤ P.val A + P.val B := by
  have hdiff : B \ A ∈ P.domain := diff_mem P hB hA
  have hunion : A ∪ (B \ A) = A ∪ B := Set.union_diff_self
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hadd := P.add_disjoint A hA (B \ A) hdiff hdisj
  rw [hunion] at hadd
  have hle : P.val (B \ A) ≤ P.val B := val_mono P hdiff hB Set.diff_subset
  linarith

lemma finset_biUnion_mem {ι : Type*} (P : FinitelyAdditiveIsoProb)
    (s : Finset ι) (f : ι → Set E3) (hf : ∀ i ∈ s, f i ∈ P.domain) :
    (⋃ i ∈ s, f i) ∈ P.domain := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using P.empty_mem
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact P.union_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma val_finset_biUnion_le {ι : Type*} (P : FinitelyAdditiveIsoProb)
    (s : Finset ι) (f : ι → Set E3) (hf : ∀ i ∈ s, f i ∈ P.domain) :
    P.val (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [P.val_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := val_union_le P (hf a (Finset.mem_insert_self a s))
      (finset_biUnion_mem P s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    linarith

/-! ### Part 2: `SO(3)` matrices and two rotations generating `FreeGroup Bool` -/

structure SO3 where
  val : M3
  orth : val * val.transpose = 1
  det_one : val.det = 1

lemma SO3.ext {A B : SO3} (h : A.val = B.val) : A = B := by
  cases A; cases B; simp only [SO3.mk.injEq]; exact h

lemma SO3.orth_left (A : SO3) : A.val.transpose * A.val = 1 := by
  have hinv : A.val⁻¹ * A.val = 1 :=
    Matrix.nonsing_inv_mul A.val (by rw [A.det_one]; exact isUnit_one)
  have heq : A.val.transpose = A.val⁻¹ := by
    calc A.val.transpose = 1 * A.val.transpose := (Matrix.one_mul _).symm
      _ = (A.val⁻¹ * A.val) * A.val.transpose := by rw [hinv]
      _ = A.val⁻¹ * (A.val * A.val.transpose) := Matrix.mul_assoc _ _ _
      _ = A.val⁻¹ * 1 := by rw [A.orth]
      _ = A.val⁻¹ := Matrix.mul_one _
  rw [heq, hinv]

instance : One SO3 where
  one := ⟨1, by simp, by simp⟩

instance : Mul SO3 where
  mul A B := ⟨A.val * B.val, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.val, B.orth,
      Matrix.one_mul, A.orth], by
    rw [Matrix.det_mul, A.det_one, B.det_one, mul_one]⟩

instance : Inv SO3 where
  inv A := ⟨A.val.transpose, by
    rw [Matrix.transpose_transpose]
    exact A.orth_left, by
    rw [Matrix.det_transpose, A.det_one]⟩

instance : Group SO3 where
  mul_assoc A B C := SO3.ext (Matrix.mul_assoc A.val B.val C.val)
  one_mul A := SO3.ext (Matrix.one_mul A.val)
  mul_one A := SO3.ext (Matrix.mul_one A.val)
  inv_mul_cancel A := SO3.ext A.orth_left

noncomputable def matA : SO3 where
  val := !![1, 0, 0; 0, (3 : ℝ) / 5, -(4 : ℝ) / 5; 0, (4 : ℝ) / 5, (3 : ℝ) / 5]
  orth := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  det_one := by
    simp [Matrix.det_fin_three]
    norm_num

noncomputable def matB : SO3 where
  val := !![(3 : ℝ) / 5, -(4 : ℝ) / 5, 0; (4 : ℝ) / 5, (3 : ℝ) / 5, 0; 0, 0, 1]
  orth := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  det_one := by
    simp [Matrix.det_fin_three]
    norm_num

noncomputable def rhoSO3 : FreeGroup Bool →* SO3 :=
  FreeGroup.lift fun b => if b then matA else matB

def stepInt (letter : Bool × Bool) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (x, y, z) := v
  match letter with
  | (true, true)   => (5 * x, 3 * y - 4 * z, 4 * y + 3 * z)
  | (true, false)  => (5 * x, 3 * y + 4 * z, -4 * y + 3 * z)
  | (false, true)  => (3 * x - 4 * y, 4 * x + 3 * y, 5 * z)
  | (false, false) => (3 * x + 4 * y, -4 * x + 3 * y, 5 * z)

def stepZ5 (letter : Bool × Bool) (v : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  let (x, y, z) := v
  match letter with
  | (true, true)   => (5 * x, 3 * y - 4 * z, 4 * y + 3 * z)
  | (true, false)  => (5 * x, 3 * y + 4 * z, -4 * y + 3 * z)
  | (false, true)  => (3 * x - 4 * y, 4 * x + 3 * y, 5 * z)
  | (false, false) => (3 * x + 4 * y, -4 * x + 3 * y, 5 * z)

def castZ5 (v : ℤ × ℤ × ℤ) : ZMod 5 × ZMod 5 × ZMod 5 :=
  ((v.1 : ZMod 5), (v.2.1 : ZMod 5), (v.2.2 : ZMod 5))

lemma castZ5_stepInt (l : Bool × Bool) (v : ℤ × ℤ × ℤ) :
    castZ5 (stepInt l v) = stepZ5 l (castZ5 v) := by
  rcases l with ⟨b, s⟩
  rcases v with ⟨x, y, z⟩
  cases b <;> cases s <;> simp [castZ5, stepInt, stepZ5]

def evalWordInt : List (Bool × Bool) → ℤ × ℤ × ℤ
  | [] => (0, 1, 0)
  | l :: rest => stepInt l (evalWordInt rest)

noncomputable def toR3Vec (v : ℤ × ℤ × ℤ) : Fin 3 → ℝ :=
  ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)]

lemma stepInt_spec (l : Bool × Bool) (v : ℤ × ℤ × ℤ) :
    ((if l.2 then (if l.1 then matA else matB) else (if l.1 then matA else matB)⁻¹).val).mulVec
      (toR3Vec v) = ((1 : ℝ) / 5) • toR3Vec (stepInt l v) := by
  have hAinv : matA⁻¹.val = matA.val.transpose := rfl
  have hBinv : matB⁻¹.val = matB.val.transpose := rfl
  rcases l with ⟨b, s⟩
  rcases v with ⟨x, y, z⟩
  cases b <;> cases s <;>
  · dsimp only
    simp only [Bool.false_eq_true, ite_true, ite_false]
    try rw [hAinv]
    try rw [hBinv]
    ext i
    fin_cases i <;>
      simp [matA, matB, stepInt, toR3Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring

lemma evalWordInt_spec (L : List (Bool × Bool)) :
    (rhoSO3 (FreeGroup.mk L)).val.mulVec ![0, 1, 0] =
      ((1 : ℝ) / 5) ^ L.length • toR3Vec (evalWordInt L) := by
  induction L with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Bool × Bool)) = 1 := rfl
    have h1v : (1 : SO3).val = 1 := rfl
    rw [h1, map_one, h1v, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [evalWordInt, toR3Vec]
  | cons l rest ih =>
    have hcons : FreeGroup.mk (l :: rest) = FreeGroup.mk [l] * FreeGroup.mk rest := rfl
    rw [hcons, map_mul]
    have hmul : (rhoSO3 (FreeGroup.mk [l]) * rhoSO3 (FreeGroup.mk rest)).val =
        (rhoSO3 (FreeGroup.mk [l])).val * (rhoSO3 (FreeGroup.mk rest)).val := rfl
    rw [hmul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    have hsingle : rhoSO3 (FreeGroup.mk [l]) =
        if l.2 then (if l.1 then matA else matB) else (if l.1 then matA else matB)⁻¹ := by
      rcases l with ⟨b, s⟩
      cases s
      · have : FreeGroup.mk [(b, false)] = (FreeGroup.of b)⁻¹ := rfl
        rw [this, map_inv]
        simp [rhoSO3]
      · have : FreeGroup.mk [(b, true)] = FreeGroup.of b := rfl
        rw [this]
        simp [rhoSO3]
    rw [hsingle, stepInt_spec, smul_smul]
    simp [evalWordInt, pow_succ, mul_comm]

def wordInv5 (l : Bool × Bool) (v : ZMod 5 × ZMod 5 × ZMod 5) : Prop :=
  let (x, y, z) := v
  y ≠ 0 ∧
  match l with
  | (true, true)   => x = 0 ∧ z = -2 * y
  | (true, false)  => x = 0 ∧ z = 2 * y
  | (false, true)  => z = 0 ∧ x = 2 * y
  | (false, false) => z = 0 ∧ x = -2 * y

instance (l : Bool × Bool) (v : ZMod 5 × ZMod 5 × ZMod 5) : Decidable (wordInv5 l v) := by
  unfold wordInv5
  rcases l with ⟨b, s⟩
  rcases v with ⟨x, y, z⟩
  cases b <;> cases s <;> infer_instance

lemma stepZ5_base : ∀ l : Bool × Bool, wordInv5 l (stepZ5 l (0, 1, 0)) := by decide

lemma stepZ5_step :
    ∀ l₁ l₂ : Bool × Bool, ¬ (l₁.1 = l₂.1 ∧ l₁.2 = !l₂.2) →
      ∀ x y z : ZMod 5, wordInv5 l₂ (x, y, z) → wordInv5 l₁ (stepZ5 l₁ (x, y, z)) := by
  decide

lemma evalWordInt_inv_of_isReduced :
    ∀ (l : Bool × Bool) (rest : List (Bool × Bool)),
      FreeGroup.IsReduced (l :: rest) → wordInv5 l (castZ5 (evalWordInt (l :: rest))) := by
  intro l rest
  induction rest generalizing l with
  | nil =>
    intro _
    change wordInv5 l (castZ5 (stepInt l (0, 1, 0)))
    rw [castZ5_stepInt]
    exact stepZ5_base l
  | cons l₂ rest₂ ih =>
    intro hred
    have hpair : ¬ (l.1 = l₂.1 ∧ l.2 = !l₂.2) := by
      have h0 := List.isChain_cons_cons.mp hred
      intro ⟨hb, hs⟩
      have heq := h0.1 hb
      rw [heq] at hs
      cases l₂.2 <;> simp at hs
    have hrest : FreeGroup.IsReduced (l₂ :: rest₂) := (List.isChain_cons_cons.mp hred).2
    have hih := ih l₂ hrest
    change wordInv5 l (castZ5 (stepInt l (evalWordInt (l₂ :: rest₂))))
    rw [castZ5_stepInt]
    exact stepZ5_step l l₂ hpair _ _ _ hih

lemma rhoSO3_injective : Function.Injective rhoSO3 := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  have hnil : w.toWord ≠ [] := by
    intro h
    exact hne (FreeGroup.toWord_eq_nil_iff.mp h)
  cases hword : w.toWord with
  | nil => exact hnil hword
  | cons l rest =>
    have hred : FreeGroup.IsReduced (l :: rest) := hword ▸ FreeGroup.isReduced_toWord
    have hinv := evalWordInt_inv_of_isReduced l rest hred
    have hspec := evalWordInt_spec (l :: rest)
    rw [← hword, FreeGroup.mk_toWord, hw, hword] at hspec
    have hone : (1 : SO3).val.mulVec ![0, 1, 0] = ![0, 1, 0] := by
      have h1 : (1 : SO3).val = 1 := rfl
      rw [h1, Matrix.one_mulVec]
    rw [hone] at hspec
    have hy_eq : (1 : ℝ) = ((1 : ℝ) / 5) ^ (l :: rest).length * ((evalWordInt (l :: rest)).2.1 : ℝ) := by
      have := congr_fun hspec 1
      simpa [toR3Vec] using this
    have h5pow : ((evalWordInt (l :: rest)).2.1 : ℝ) = ((5 ^ (l :: rest).length : ℤ) : ℝ) := by
      have hpos : ((5 : ℝ) ^ (l :: rest).length) ≠ 0 := by positivity
      have : (1 : ℝ) * (5 : ℝ) ^ (l :: rest).length =
          (((1 : ℝ) / 5) ^ (l :: rest).length * ((evalWordInt (l :: rest)).2.1 : ℝ)) *
            (5 : ℝ) ^ (l :: rest).length := by
        rw [← hy_eq]
      have hmul5 : ((1 : ℝ) / 5) ^ (l :: rest).length * (5 : ℝ) ^ (l :: rest).length = 1 := by
        rw [← mul_pow]; norm_num
      push_cast
      linarith [show (((1 : ℝ) / 5) ^ (l :: rest).length *
          ((evalWordInt (l :: rest)).2.1 : ℝ)) * (5 : ℝ) ^ (l :: rest).length =
          ((evalWordInt (l :: rest)).2.1 : ℝ) by
        calc _ = (((1 : ℝ) / 5) ^ (l :: rest).length * (5 : ℝ) ^ (l :: rest).length) *
              ((evalWordInt (l :: rest)).2.1 : ℝ) := by ring
          _ = _ := by rw [hmul5, one_mul]]
    have hint : (evalWordInt (l :: rest)).2.1 = (5 : ℤ) ^ (l :: rest).length :=
      Int.cast_injective h5pow
    have hmod : ((evalWordInt (l :: rest)).2.1 : ZMod 5) = 0 := by
      rw [hint]
      simp only [List.length_cons, pow_succ, Int.cast_mul, Int.cast_ofNat]
      have h5z : (5 : ZMod 5) = 0 := by decide
      simp [h5z]
    exact hinv.1 hmod

/-! ### Part 3: Cross product and 1-dimensional fixed-point subspaces in `SO(3)` -/

noncomputable def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

noncomputable def cofactor3 (M : M3) : M3 :=
  !![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 1 2 * M 2 0 - M 1 0 * M 2 2, M 1 0 * M 2 1 - M 1 1 * M 2 0;
     M 2 1 * M 0 2 - M 2 2 * M 0 1, M 2 2 * M 0 0 - M 2 0 * M 0 2, M 2 0 * M 0 1 - M 2 1 * M 0 0;
     M 0 1 * M 1 2 - M 0 2 * M 1 1, M 0 2 * M 1 0 - M 0 0 * M 1 2, M 0 0 * M 1 1 - M 0 1 * M 1 0]

lemma mul_cofactor3_transpose (M : M3) : M * (cofactor3 M).transpose = M.det • (1 : M3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cofactor3, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma SO3.cofactor3_eq (M : SO3) : cofactor3 M.val = M.val := by
  have h1 : M.val * (cofactor3 M.val).transpose = 1 := by
    rw [mul_cofactor3_transpose, M.det_one, one_smul]
  have h2 : (cofactor3 M.val).transpose = M.val.transpose := by
    calc (cofactor3 M.val).transpose = 1 * (cofactor3 M.val).transpose := (Matrix.one_mul _).symm
      _ = (M.val.transpose * M.val) * (cofactor3 M.val).transpose := by rw [M.orth_left]
      _ = M.val.transpose * (M.val * (cofactor3 M.val).transpose) := Matrix.mul_assoc _ _ _
      _ = M.val.transpose * 1 := by rw [h1]
      _ = M.val.transpose := Matrix.mul_one _
  calc cofactor3 M.val = (cofactor3 M.val).transpose.transpose := (Matrix.transpose_transpose _).symm
    _ = M.val.transpose.transpose := by rw [h2]
    _ = M.val := Matrix.transpose_transpose _

lemma SO3.mulVec_cross (M : SO3) (a b : Fin 3 → ℝ) :
    M.val.mulVec (cross a b) = cross (M.val.mulVec a) (M.val.mulVec b) := by
  conv_lhs => rw [← M.cofactor3_eq]
  ext i
  fin_cases i <;>
    simp [cross, cofactor3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma SO3.fix_cross_eq_zero (M : SO3) (hM : M ≠ 1) {a b : Fin 3 → ℝ}
    (ha : M.val.mulVec a = a) (hb : M.val.mulVec b = b) : cross a b = 0 := by
  by_contra hw
  set w := cross a b
  have hMw : M.val.mulVec w = w := by
    change M.val.mulVec (cross a b) = cross a b
    rw [M.mulVec_cross, ha, hb]
  let P : M3 := Matrix.transpose (Matrix.of ![a, b, w])
  have hMP : M.val * P = P := by
    ext i j
    fin_cases j
    · have := congr_fun ha i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    · have := congr_fun hb i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    · have := congr_fun hMw i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hdet : P.det = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    simp [P, w, cross, Matrix.det_fin_three]
    ring
  have hdet_ne : P.det ≠ 0 := by
    rw [hdet]
    intro h0
    apply hw
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hdet_ne)
  have hM1 : M.val = 1 := by
    calc M.val = M.val * 1 := (Matrix.mul_one _).symm
      _ = M.val * (P * P⁻¹) := by rw [hPinv]
      _ = (M.val * P) * P⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = P * P⁻¹ := by rw [hMP]
      _ = 1 := hPinv
  exact hM (SO3.ext hM1)

lemma smul_of_cross_eq_zero {x u : Fin 3 → ℝ} (hu : u ≠ 0) (h : cross x u = 0) :
    ∃ c : ℝ, x = c • u := by
  have h0 : x 1 * u 2 - x 2 * u 1 = 0 := congr_fun h 0
  have h1 : x 2 * u 0 - x 0 * u 2 = 0 := congr_fun h 1
  have h2 : x 0 * u 1 - x 1 * u 0 = 0 := congr_fun h 2
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨x 0 / u 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linarith
    · simp; field_simp; linarith
  · by_cases hu1 : u 1 ≠ 0
    · refine ⟨x 1 / u 1, ?_⟩
      ext i; fin_cases i
      · simp; field_simp; linarith
      · simp; field_simp
      · simp; field_simp; linarith
    · have hu2 : u 2 ≠ 0 := by
        intro h2z; apply hu; ext i; fin_cases i <;> simp_all
      refine ⟨x 2 / u 2, ?_⟩
      ext i; fin_cases i
      · simp; field_simp; linarith
      · simp; field_simp; linarith
      · simp; field_simp

lemma exists_orth_vec (u : Fin 3 → ℝ) : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ w ⬝ᵥ u = 0 := by
  by_cases h0 : u 0 ≠ 0
  · refine ⟨![-u 1, u 0, 0], ?_, ?_⟩
    · intro hw; exact h0 (by simpa using congr_fun hw 1)
    · simp [dotProduct, Fin.sum_univ_three]; ring
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro hw; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun hw 0)
    · push_neg at h0; simp [dotProduct, Fin.sum_univ_three, h0]

lemma exists_orth_to_two_fixes (M₁ M₂ : SO3) (h₁ : M₁ ≠ 1) (h₂ : M₂ ≠ 1) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
      (∀ x, M₁.val.mulVec x = x → w ⬝ᵥ x = 0) ∧
      (∀ y, M₂.val.mulVec y = y → w ⬝ᵥ y = 0) := by
  classical
  have get_gen : ∀ (M : SO3), M ≠ 1 →
      ∃ u : Fin 3 → ℝ, ∀ x, M.val.mulVec x = x → ∃ c : ℝ, x = c • u := by
    intro M hM
    by_cases hex : ∃ u : Fin 3 → ℝ, u ≠ 0 ∧ M.val.mulVec u = u
    · rcases hex with ⟨u, hu, hMu⟩
      exact ⟨u, fun x hx => smul_of_cross_eq_zero hu (M.fix_cross_eq_zero hM hx hMu)⟩
    · push_neg at hex
      refine ⟨0, fun x hx => ⟨0, ?_⟩⟩
      by_contra hx0
      exact hex x (by simpa using hx0) hx
  rcases get_gen M₁ h₁ with ⟨u₁, hu₁⟩
  rcases get_gen M₂ h₂ with ⟨u₂, hu₂⟩
  have hlin : ∀ (w : Fin 3 → ℝ), w ⬝ᵥ u₁ = 0 → w ⬝ᵥ u₂ = 0 →
      (∀ x, M₁.val.mulVec x = x → w ⬝ᵥ x = 0) ∧
      (∀ y, M₂.val.mulVec y = y → w ⬝ᵥ y = 0) := by
    intro w hw1 hw2
    constructor
    · intro x hx
      rcases hu₁ x hx with ⟨c, rfl⟩
      simp [dotProduct_smul, hw1]
    · intro y hy
      rcases hu₂ y hy with ⟨c, rfl⟩
      simp [dotProduct_smul, hw2]
  by_cases hcr : cross u₁ u₂ ≠ 0
  · refine ⟨cross u₁ u₂, hcr, hlin (cross u₁ u₂) ?_ ?_⟩
    · simp [cross, dotProduct, Fin.sum_univ_three]; ring
    · simp [cross, dotProduct, Fin.sum_univ_three]; ring
  · push_neg at hcr
    by_cases hne1 : u₁ ≠ 0
    · have hcr' : cross u₂ u₁ = 0 := by
        ext i
        have hi := congr_fun hcr i
        fin_cases i <;> simp [cross] at hi ⊢ <;> linarith
      rcases smul_of_cross_eq_zero hne1 hcr' with ⟨c, rfl⟩
      rcases exists_orth_vec u₁ with ⟨w, hw, hwu⟩
      exact ⟨w, hw, hlin w hwu (by simp [dotProduct_smul, hwu])⟩
    · push_neg at hne1
      rcases exists_orth_vec u₂ with ⟨w, hw, hwu⟩
      exact ⟨w, hw, hlin w (by simp [hne1]) hwu⟩

/-! ### Part 4: `IsometryEquiv` constructions and geometry on `EuclideanSpace ℝ (Fin 3)` -/

noncomputable def center : E3 := WithLp.toLp 2 ![(3 : ℝ) / 4, 1 / 2, 1 / 2]

def ball8 : Set E3 := {x | ‖x - center‖ ≤ 1 / 8}
def ball16 : Set E3 := {x | ‖x - center‖ ≤ 1 / 16}

def smallCube : Set E3 :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc ((15 : ℝ) / 32) (17 / 32)}

lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

lemma abs_coord_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h1 : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_E3]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [abs_nonneg (x i), norm_nonneg x]

lemma ball8_subset_unitCube : ball8 ⊆ unitCube := by
  intro x hx i
  have hcoord : |x i - center i| ≤ 1 / 8 := by
    have := abs_coord_le_norm (x - center) i
    simpa using this.trans hx
  rw [abs_le] at hcoord
  fin_cases i <;> simp [center] at hcoord ⊢ <;> constructor <;> linarith

lemma smallCube_subset_unitCube : smallCube ⊆ unitCube := by
  intro x hx i
  have := hx i
  constructor <;> linarith [this.1, this.2]

noncomputable def linIsoOfSO3 (M : SO3) : E3 ≃ᵢ E3 where
  toFun x := WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp x))
  invFun x := WithLp.toLp 2 ((Matrix.transpose M.val).mulVec (WithLp.ofLp x))
  left_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, M.orth_left]
  right_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, M.orth]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp x)) -
        WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp y)) =
        WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp (x - y))) := by
      ext i; simp [Matrix.mulVec_sub]
    rw [hsub]
    have hsq : ‖WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp (x - y)))‖ ^ 2 = ‖x - y‖ ^ 2 := by
      have hdot : (M.val.mulVec (WithLp.ofLp (x - y))) ⬝ᵥ (M.val.mulVec (WithLp.ofLp (x - y))) =
          (WithLp.ofLp (x - y)) ⬝ᵥ (WithLp.ofLp (x - y)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          M.orth_left, Matrix.one_mulVec]
      rw [norm_sq_E3, norm_sq_E3]
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
    nlinarith [norm_nonneg (WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp (x - y)))),
      norm_nonneg (x - y)]

noncomputable def isoOfSO3 (M : SO3) : E3 ≃ᵢ E3 :=
  ((IsometryEquiv.addRight (-center)).trans (linIsoOfSO3 M)).trans (IsometryEquiv.addRight center)

lemma isoOfSO3_apply (M : SO3) (x : E3) :
    isoOfSO3 M x = WithLp.toLp 2 (M.val.mulVec (WithLp.ofLp (x - center))) + center := by
  simp [isoOfSO3, linIsoOfSO3, sub_eq_add_neg]

lemma isoOfSO3_one (x : E3) : isoOfSO3 1 x = x := by
  have h1 : (1 : SO3).val = 1 := rfl
  rw [isoOfSO3_apply, h1, Matrix.one_mulVec]
  simp

lemma isoOfSO3_mul (M N : SO3) (x : E3) : isoOfSO3 (M * N) x = isoOfSO3 M (isoOfSO3 N x) := by
  rw [isoOfSO3_apply, isoOfSO3_apply, isoOfSO3_apply]
  have hmul : (M * N).val = M.val * N.val := rfl
  ext i
  simp [hmul, Matrix.mulVec_mulVec]

lemma isoOfSO3_inv (M : SO3) : isoOfSO3 M⁻¹ = (isoOfSO3 M).symm := by
  refine IsometryEquiv.ext fun x => ?_
  apply (isoOfSO3 M).injective
  rw [IsometryEquiv.apply_symm_apply, ← isoOfSO3_mul, mul_inv_cancel, isoOfSO3_one]

lemma isoOfSO3_mem_ball8 (M : SO3) {x : E3} (hx : x ∈ ball8) : isoOfSO3 M x ∈ ball8 := by
  show ‖isoOfSO3 M x - center‖ ≤ 1 / 8
  rw [isoOfSO3_apply, add_sub_cancel_right]
  have h1 : ‖linIsoOfSO3 M (x - center)‖ = ‖x - center‖ := by
    have h0 : linIsoOfSO3 M 0 = 0 := by ext i; simp [linIsoOfSO3]
    have := (linIsoOfSO3 M).dist_eq (x - center) 0
    simpa [dist_eq_norm, h0] using this
  simpa [linIsoOfSO3] using h1.le.trans hx

noncomputable def rho (g : FreeGroup Bool) : E3 ≃ᵢ E3 := isoOfSO3 (rhoSO3 g)

lemma rho_one (x : E3) : rho 1 x = x := by
  simp [rho, isoOfSO3_one]

lemma rho_mul (g h : FreeGroup Bool) (x : E3) : rho (g * h) x = rho g (rho h x) := by
  simp [rho, isoOfSO3_mul]

lemma rho_inv (g : FreeGroup Bool) : rho g⁻¹ = (rho g).symm := by
  simp [rho, isoOfSO3_inv]

lemma rho_mapsTo_ball8 (g : FreeGroup Bool) {x : E3} (hx : x ∈ ball8) : rho g x ∈ ball8 :=
  isoOfSO3_mem_ball8 (rhoSO3 g) hx

def badSet : Set E3 :=
  {x ∈ ball8 | ∃ g : FreeGroup Bool, g ≠ 1 ∧ rho g x = x}

lemma rho_mem_badSet_iff (g : FreeGroup Bool) {x : E3} (hx : x ∈ ball8) :
    rho g x ∈ badSet ↔ x ∈ badSet := by
  constructor
  · rintro ⟨_, h, hne, hfix⟩
    refine ⟨hx, g⁻¹ * h * g, ?_, ?_⟩
    · intro h1
      apply hne
      calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h1]
        _ = 1 := by group
    · rw [rho_mul, rho_mul, hfix, ← rho_mul, inv_mul_cancel, rho_one]
  · rintro ⟨_, h, hne, hfix⟩
    refine ⟨rho_mapsTo_ball8 g hx, g * h * g⁻¹, ?_, ?_⟩
    · intro h1
      apply hne
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [h1]
        _ = 1 := by group
    · rw [rho_mul, rho_mul, ← rho_mul g⁻¹ g, inv_mul_cancel, rho_one, hfix]

/-! ### Part 5: Tiny translation `v` separating `badSet` from `badSet + v` -/

lemma countable_quad_roots (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    {t : ℝ | 0 < t ∧ w 0 * t + w 1 * t ^ 2 + w 2 * t ^ 3 = 0}.Countable := by
  set S : Set ℝ := {t : ℝ | 0 < t ∧ w 0 * t + w 1 * t ^ 2 + w 2 * t ^ 3 = 0}
  have hsub : ∃ t₁ t₂ : ℝ, S ⊆ {t₁, t₂} := by
    by_cases h1 : S.Nonempty
    · rcases h1 with ⟨t₁, ht₁⟩
      by_cases h2 : ∃ t₂ ∈ S, t₂ ≠ t₁
      · rcases h2 with ⟨t₂, ht₂, hne12⟩
        refine ⟨t₁, t₂, fun t₃ ht₃ => ?_⟩
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        rcases hnot with ⟨hne31, hne32⟩
        have eq1 : w 0 + w 1 * t₁ + w 2 * t₁ ^ 2 = 0 := by nlinarith [ht₁.1, ht₁.2]
        have eq2 : w 0 + w 1 * t₂ + w 2 * t₂ ^ 2 = 0 := by nlinarith [ht₂.1, ht₂.2]
        have eq3 : w 0 + w 1 * t₃ + w 2 * t₃ ^ 2 = 0 := by nlinarith [ht₃.1, ht₃.2]
        have d12 : w 1 + w 2 * (t₁ + t₂) = 0 := by
          have : (t₁ - t₂) * (w 1 + w 2 * (t₁ + t₂)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne12.symm)
        have d13 : w 1 + w 2 * (t₁ + t₃) = 0 := by
          have : (t₁ - t₃) * (w 1 + w 2 * (t₁ + t₃)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne31))
        have hw2 : w 2 = 0 := by
          have : w 2 * (t₂ - t₃) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hne32))
        have hw1 : w 1 = 0 := by rw [hw2] at d12; linarith
        have hw0 : w 0 = 0 := by rw [hw1, hw2] at eq1; linarith
        apply hw
        ext i; fin_cases i <;> assumption
      · push_neg at h2
        exact ⟨t₁, t₁, fun t ht => Set.mem_insert_of_mem t₁ (h2 t ht)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      exact ⟨0, 0, by simp [h1]⟩
  rcases hsub with ⟨t₁, t₂, hsub⟩
  exact ((Set.countable_singleton t₂).insert t₁).mono hsub

lemma exists_good_shift :
    ∃ v : E3, ‖v‖ < 1 / 16 ∧ ∀ x ∈ badSet, x - v ∉ badSet := by
  have hcountFG : Countable (FreeGroup Bool) :=
    Function.Injective.countable FreeGroup.toWord_injective
  let N := {g : FreeGroup Bool // g ≠ 1}
  have hpair : ∀ p : N × N, ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
      (∀ x, (rhoSO3 p.1.1).val.mulVec x = x → w ⬝ᵥ x = 0) ∧
      (∀ y, (rhoSO3 p.2.1).val.mulVec y = y → w ⬝ᵥ y = 0) := by
    intro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
    exact exists_orth_to_two_fixes (rhoSO3 g₁) (rhoSO3 g₂)
      (fun h => h₁ (rhoSO3_injective (by simpa using h)))
      (fun h => h₂ (rhoSO3_injective (by simpa using h)))
  choose w hw_ne hw1 hw2 using hpair
  let badT : Set ℝ :=
    ⋃ p : N × N, {t : ℝ | 0 < t ∧ w p 0 * t + w p 1 * t ^ 2 + w p 2 * t ^ 3 = 0}
  have hcount : badT.Countable :=
    Set.countable_iUnion fun p => countable_quad_roots (w p) (hw_ne p)
  have hnot : ¬ (Set.Ioo (0 : ℝ) (1 / 100)).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by norm_num), not_le]
    exact Cardinal.aleph0_lt_continuum
  have hex : ∃ t ∈ Set.Ioo (0 : ℝ) (1 / 100), t ∉ badT := by
    by_contra hall
    push_neg at hall
    exact hnot (hcount.mono hall)
  rcases hex with ⟨t, ⟨ht0, ht1⟩, htbad⟩
  refine ⟨WithLp.toLp 2 ![t, t ^ 2, t ^ 3], ?_, ?_⟩
  · have hsq : ‖WithLp.toLp 2 ![t, t ^ 2, t ^ 3]‖ ^ 2 < (1 / 16 : ℝ) ^ 2 := by
      rw [norm_sq_E3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h2v : (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) 2 = t ^ 3 := rfl
      rw [h2v]
      have ht2 : t ^ 2 < (1 / 100 : ℝ) ^ 2 := by nlinarith
      have ht4 : (t ^ 2) ^ 2 < (1 / 100 : ℝ) ^ 2 := by nlinarith
      have ht6 : (t ^ 3) ^ 2 < (1 / 100 : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![t, t ^ 2, t ^ 3])]
  · intro x hx hxv
    rcases hx with ⟨_, g₁, hg₁, hfix₁⟩
    rcases hxv with ⟨_, g₂, hg₂, hfix₂⟩
    have hfx₁ : (rhoSO3 g₁).val.mulVec (WithLp.ofLp (x - center)) = WithLp.ofLp (x - center) := by
      have := congr_arg (fun z => WithLp.ofLp (z - center)) hfix₁
      simpa [rho, isoOfSO3_apply] using this
    have hfx₂ : (rhoSO3 g₂).val.mulVec (WithLp.ofLp ((x - WithLp.toLp 2 ![t, t ^ 2, t ^ 3]) - center)) =
        WithLp.ofLp ((x - WithLp.toLp 2 ![t, t ^ 2, t ^ 3]) - center) := by
      have := congr_arg (fun z => WithLp.ofLp (z - center)) hfix₂
      simpa [rho, isoOfSO3_apply] using this
    let p : N × N := (⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩)
    have hd1 : w p ⬝ᵥ WithLp.ofLp (x - center) = 0 := hw1 p _ hfx₁
    have hd2 : w p ⬝ᵥ WithLp.ofLp ((x - WithLp.toLp 2 ![t, t ^ 2, t ^ 3]) - center) = 0 :=
      hw2 p _ hfx₂
    have hdv : w p ⬝ᵥ ![t, t ^ 2, t ^ 3] = 0 := by
      have hdiffE : WithLp.toLp 2 ![t, t ^ 2, t ^ 3] =
          (x - center) - ((x - WithLp.toLp 2 ![t, t ^ 2, t ^ 3]) - center) := by abel
      have hdiff : (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) =
          WithLp.ofLp (x - center) - WithLp.ofLp ((x - WithLp.toLp 2 ![t, t ^ 2, t ^ 3]) - center) :=
        congr_arg WithLp.ofLp hdiffE
      rw [hdiff, dotProduct_sub, hd1, hd2, sub_zero]
    apply htbad
    refine Set.mem_iUnion.mpr ⟨p, ht0, ?_⟩
    simpa [dotProduct, Fin.sum_univ_three] using hdv

/-! ### Part 6: Paradoxical subset `A` of `ball8 \ badSet` -/

def genA : FreeGroup Bool := FreeGroup.of true
def genB : FreeGroup Bool := FreeGroup.of false

def U : Set (FreeGroup Bool) :=
  {w | w.toWord.head? = some (true, true)}

lemma toWord_of_mul (b : Bool) (w : FreeGroup Bool) :
    (FreeGroup.of b * w).toWord =
      match w.toWord with
      | (b', false) :: rest => if b = b' then rest else (b, true) :: (b', false) :: rest
      | L => (b, true) :: L := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append, FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord]
  cases w.toWord with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨b', s⟩
    cases s <;> simp

lemma head_mul_a_of_mem_U {u : FreeGroup Bool} (hu : u ∈ U) :
    (genA * u).toWord.head? = some (true, true) := by
  simp only [U, Set.mem_setOf_eq] at hu
  cases hw : u.toWord with
  | nil => simp [hw] at hu
  | cons hd tl =>
    rw [hw] at hu
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    simp [genA, toWord_of_mul, hw]

lemma head_mul_b_of_mem_U {u : FreeGroup Bool} (hu : u ∈ U) :
    (genB * u).toWord.head? = some (false, true) := by
  simp only [U, Set.mem_setOf_eq] at hu
  cases hw : u.toWord with
  | nil => simp [hw] at hu
  | cons hd tl =>
    rw [hw] at hu
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    simp [genB, toWord_of_mul, hw]

lemma a_mul_a_mem_U {u : FreeGroup Bool} (hu : u ∈ U) : genA * (genA * u) ∈ U :=
  head_mul_a_of_mem_U (head_mul_a_of_mem_U hu)

lemma a_mul_b_mem_U {u : FreeGroup Bool} (hu : u ∈ U) : genA * (genB * u) ∈ U := by
  have hb := head_mul_b_of_mem_U hu
  cases hw : (genB * u).toWord with
  | nil => simp [hw] at hb
  | cons hd tl =>
    rw [hw] at hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    simp [U, genA, toWord_of_mul, hw]

lemma cover_U (w : FreeGroup Bool) : genA * w ∈ U ∨ genA * (genB * w) ∈ U := by
  cases hw : w.toWord with
  | nil =>
    left
    simp [U, genA, toWord_of_mul, hw]
  | cons hd tl =>
    rcases hd with ⟨b, s⟩
    cases b <;> cases s
    · left; simp [U, genA, toWord_of_mul, hw]
    · left; simp [U, genA, toWord_of_mul, hw]
    · right
      have hbw : (genB * w).toWord = (false, true) :: (true, false) :: tl := by
        simp [genB, toWord_of_mul, hw]
      simp [U, genA, toWord_of_mul, hbw]
    · left; simp [U, genA, toWord_of_mul, hw]

def orbitSetoid : Setoid E3 where
  r x y := ∃ g : FreeGroup Bool, rho g x = y
  iseqv :=
    ⟨fun x => ⟨1, rho_one x⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← rho_mul, inv_mul_cancel, rho_one]⟩,
     fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [rho_mul, hg, hh]⟩⟩

noncomputable def rep (x : E3) : E3 :=
  Quotient.out (Quotient.mk orbitSetoid x)

lemma rep_eq_of_rho (g : FreeGroup Bool) (x : E3) : rep (rho g x) = rep x := by
  unfold rep
  congr 1
  exact Quotient.sound ⟨g⁻¹, by rw [← rho_mul, inv_mul_cancel, rho_one]⟩

lemma exists_rho_rep (x : E3) : ∃ g : FreeGroup Bool, rho g (rep x) = x :=
  @Quotient.exact E3 orbitSetoid (rep x) x
    (@Quotient.out_eq E3 orbitSetoid (Quotient.mk orbitSetoid x))

lemma rho_unique_on_good {x : E3} (hx : x ∈ ball8 \ badSet) {g₁ g₂ : FreeGroup Bool}
    (h1 : rho g₁ (rep x) = x) (h2 : rho g₂ (rep x) = x) : g₁ = g₂ := by
  by_contra hne
  apply hx.2
  refine ⟨hx.1, g₂ * g₁⁻¹, ?_, ?_⟩
  · intro h
    apply hne
    calc g₁ = 1 * g₁ := (one_mul _).symm
      _ = (g₂ * g₁⁻¹) * g₁ := by rw [h]
      _ = g₂ := by group
  · calc rho (g₂ * g₁⁻¹) x = rho (g₂ * g₁⁻¹) (rho g₁ (rep x)) := by rw [h1]
      _ = rho (g₂ * g₁⁻¹ * g₁) (rep x) := (rho_mul _ _ _).symm
      _ = rho g₂ (rep x) := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = x := h2

def paraA : Set E3 :=
  {x ∈ ball8 \ badSet | ∃ u ∈ U, rho u (rep x) = x}

lemma paraA_subset_ball8 : paraA ⊆ ball8 := fun _ hx => hx.1.1

lemma mem_rho_paraA_iff (g : FreeGroup Bool) {x : E3} :
    x ∈ rho g '' paraA ↔ x ∈ ball8 \ badSet ∧ ∃ u ∈ U, rho (g * u) (rep x) = x := by
  constructor
  · rintro ⟨y, ⟨⟨hyB, hyD⟩, u, huU, hrep⟩, rfl⟩
    have hxB : rho g y ∈ ball8 := rho_mapsTo_ball8 g hyB
    have hxD : rho g y ∉ badSet := by
      intro h; exact hyD ((rho_mem_badSet_iff g hyB).mp h)
    refine ⟨⟨hxB, hxD⟩, u, huU, ?_⟩
    rw [rep_eq_of_rho, rho_mul, hrep]
  · rintro ⟨⟨hxB, hxD⟩, u, huU, hrep⟩
    refine ⟨rho g⁻¹ x, ⟨⟨rho_mapsTo_ball8 g⁻¹ hxB, ?_⟩, u, huU, ?_⟩, ?_⟩
    · intro h
      exact hxD ((rho_mem_badSet_iff g⁻¹ hxB).mp h)
    · rw [rep_eq_of_rho]
      calc rho u (rep x) = rho (g⁻¹ * (g * u)) (rep x) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = rho g⁻¹ (rho (g * u) (rep x)) := rho_mul _ _ _
        _ = rho g⁻¹ x := by rw [hrep]
    · rw [← rho_mul, mul_inv_cancel, rho_one]

lemma paraA_disjoint : Disjoint (rho genA '' paraA) (rho genB '' paraA) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  rw [mem_rho_paraA_iff] at hxA hxB
  rcases hxA with ⟨hx, u₁, hu₁, h1⟩
  rcases hxB with ⟨_, u₂, hu₂, h2⟩
  have heq : genA * u₁ = genB * u₂ := rho_unique_on_good hx h1 h2
  have hhead1 := head_mul_a_of_mem_U hu₁
  have hhead2 := head_mul_b_of_mem_U hu₂
  rw [heq] at hhead1
  rw [hhead1] at hhead2
  simp at hhead2

lemma paraA_sub_a : rho genA '' paraA ⊆ rho genA⁻¹ '' paraA := by
  intro x hx
  rw [mem_rho_paraA_iff] at hx ⊢
  rcases hx with ⟨hgood, u, hu, hrep⟩
  refine ⟨hgood, genA * (genA * u), a_mul_a_mem_U hu, ?_⟩
  simpa [mul_assoc] using hrep

lemma paraA_sub_b : rho genB '' paraA ⊆ rho genA⁻¹ '' paraA := by
  intro x hx
  rw [mem_rho_paraA_iff] at hx ⊢
  rcases hx with ⟨hgood, u, hu, hrep⟩
  refine ⟨hgood, genA * (genB * u), a_mul_b_mem_U hu, ?_⟩
  simpa [mul_assoc] using hrep

lemma paraA_cover :
    rho genA⁻¹ '' paraA ∪ rho (genB⁻¹ * genA⁻¹) '' paraA = ball8 \ badSet := by
  ext x
  simp only [Set.mem_union, mem_rho_paraA_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hgood
    rcases exists_rho_rep x with ⟨w, hw⟩
    rcases cover_U w with h1 | h2
    · left
      refine ⟨hgood, genA * w, h1, ?_⟩
      simpa [mul_assoc] using hw
    · right
      refine ⟨hgood, genA * (genB * w), h2, ?_⟩
      simpa [mul_assoc] using hw

/-! ### Part 7: Separating `smallCube` from `paraA` and finishing the proof -/

noncomputable def invertIso : E3 ≃ᵢ E3 :=
  (LinearIsometryEquiv.neg ℝ).toIsometryEquiv.trans
    (IsometryEquiv.addRight (WithLp.toLp 2 ![(1 : ℝ), 1, 1]))

lemma invertIso_apply (x : E3) (i : Fin 3) : (invertIso x) i = 1 - x i := by
  simp [invertIso, sub_eq_add_neg, add_comm]
  fin_cases i <;> simp

lemma invertIso_mapsTo_unitCube : invertIso '' unitCube ⊆ unitCube := by
  rintro _ ⟨x, hx, rfl⟩ i
  rw [invertIso_apply]
  have := hx i
  constructor <;> linarith [this.1, this.2]

lemma invertIso_smallCube : invertIso '' smallCube = smallCube := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [invertIso_apply]
    have := hx i
    constructor <;> linarith [this.1, this.2]
  · intro hy
    refine ⟨invertIso y, ?_, ?_⟩
    · intro i
      rw [invertIso_apply]
      have := hy i
      constructor <;> linarith [this.1, this.2]
    · ext i
      rw [invertIso_apply, invertIso_apply]
      ring

lemma paraA_x0_ge {x : E3} (hx : x ∈ paraA) : (5 : ℝ) / 8 ≤ x 0 := by
  have h := abs_coord_le_norm (x - center) 0
  have hle : |x 0 - 3 / 4| ≤ 1 / 8 := by
    simpa [center] using h.trans (paraA_subset_ball8 hx)
  linarith [(abs_le.mp hle).1]

lemma target_inter_eq : (smallCube ∪ paraA) ∩ invertIso '' (smallCube ∪ paraA) = smallCube := by
  rw [Set.image_union, invertIso_smallCube]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨hQ | hA, hQ' | ⟨y, hyA, rfl⟩⟩
    · exact hQ
    · exact hQ
    · exact hQ'
    · have h1 := paraA_x0_ge hA
      have h2 := paraA_x0_ge hyA
      rw [invertIso_apply] at h1
      linarith
  · intro hQ
    exact ⟨Or.inl hQ, Or.inl hQ⟩

lemma target_diff_eq : (smallCube ∪ paraA) \ smallCube = paraA := by
  ext x
  simp only [Set.mem_diff, Set.mem_union]
  constructor
  · rintro ⟨hQ | hA, hnotQ⟩
    · exact absurd hQ hnotQ
    · exact hA
  · intro hA
    refine ⟨Or.inr hA, fun hQ => ?_⟩
    have h1 := paraA_x0_ge hA
    have h2 := (hQ 0).2
    linarith

noncomputable def shiftVec (k : Fin 16 × Fin 16 × Fin 16) : E3 :=
  WithLp.toLp 2 ![((k.1 : ℝ) / 16 - 15 / 32), ((k.2.1 : ℝ) / 16 - 15 / 32),
    ((k.2.2 : ℝ) / 16 - 15 / 32)]

lemma shift_smallCube_sub (k : Fin 16 × Fin 16 × Fin 16) :
    IsometryEquiv.addRight (shiftVec k) '' smallCube ⊆ unitCube := by
  rintro _ ⟨x, hx, rfl⟩ i
  have hxi := hx i
  have h0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (k.2.1 : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (k.2.2 : ℝ) := Nat.cast_nonneg _
  have h0' : (k.1 : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.1.isLt
  have h1' : (k.2.1 : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.2.1.isLt
  have h2' : (k.2.2 : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.2.2.isLt
  fin_cases i <;>
  · simp [shiftVec, Set.mem_Icc] at hxi ⊢
    constructor <;> linarith [hxi.1, hxi.2]

lemma unitCube_eq_biUnion_shifts :
    unitCube = ⋃ k ∈ (Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)),
      IsometryEquiv.addRight (shiftVec k) '' smallCube := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · intro hy
    have pick : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
        ∃ k : Fin 16, r - ((k : ℝ) / 16 - 15 / 32) ∈ Set.Icc ((15 : ℝ) / 32) (17 / 32) := by
      intro r hr
      by_cases h1 : r = 1
      · refine ⟨⟨15, by omega⟩, ?_⟩
        rw [h1]; norm_num
      · have hlt : r < 1 := lt_of_le_of_ne hr.2 h1
        have hfl : ⌊16 * r⌋₊ < 16 := by
          rw [Nat.floor_lt (by linarith [hr.1])]
          push_cast
          linarith
        refine ⟨⟨⌊16 * r⌋₊, hfl⟩, ?_⟩
        have hlo : (⌊16 * r⌋₊ : ℝ) ≤ 16 * r := Nat.floor_le (by linarith [hr.1])
        have hhi : 16 * r < (⌊16 * r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (16 * r)
        constructor <;> linarith
    rcases pick (y 0) (hy 0) with ⟨k0, hk0⟩
    rcases pick (y 1) (hy 1) with ⟨k1, hk1⟩
    rcases pick (y 2) (hy 2) with ⟨k2, hk2⟩
    refine ⟨(k0, k1, k2), y - shiftVec (k0, k1, k2), ?_, by simp⟩
    intro i
    fin_cases i
    · simpa [shiftVec] using hk0
    · simpa [shiftVec] using hk1
    · simpa [shiftVec] using hk2
  · rintro ⟨k, hk⟩
    exact shift_smallCube_sub k hk

end OMA.P_mo_408024

theorem OMA.solution : type_of% @OMA.S_mo_408024.main := by
  open OMA.P_mo_408024 in
  refine ⟨smallCube ∪ paraA,
    Set.union_subset smallCube_subset_unitCube (paraA_subset_ball8.trans ball8_subset_unitCube),
    fun P hX => ?_⟩
  have hXsub : smallCube ∪ paraA ⊆ unitCube :=
    Set.union_subset smallCube_subset_unitCube (paraA_subset_ball8.trans ball8_subset_unitCube)
  have hinv_sub : invertIso '' (smallCube ∪ paraA) ⊆ unitCube :=
    (Set.image_mono hXsub).trans invertIso_mapsTo_unitCube
  have hinv_mem : invertIso '' (smallCube ∪ paraA) ∈ P.domain :=
    P.iso_mem invertIso _ hX hinv_sub
  have hQ_mem : smallCube ∈ P.domain := by
    rw [← target_inter_eq]
    exact inter_mem P hX hinv_mem
  have hA_mem : paraA ∈ P.domain := by
    rw [← target_diff_eq]
    exact diff_mem P hX hQ_mem
  -- Step 1: P.val smallCube > 0
  have hQ_pos : 0 < P.val smallCube := by
    have hcov := val_finset_biUnion_le P (Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16))
      (fun k => IsometryEquiv.addRight (shiftVec k) '' smallCube)
      (fun k _ => P.iso_mem _ smallCube hQ_mem (shift_smallCube_sub k))
    rw [← unitCube_eq_biUnion_shifts, P.val_cube] at hcov
    have hsum : ∑ k ∈ (Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)),
        P.val (IsometryEquiv.addRight (shiftVec k) '' smallCube) =
        4096 * P.val smallCube := by
      have hterm : ∀ k : Fin 16 × Fin 16 × Fin 16,
          P.val (IsometryEquiv.addRight (shiftVec k) '' smallCube) = P.val smallCube :=
        fun k => P.iso_val _ smallCube hQ_mem (shift_smallCube_sub k)
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      simp
    linarith
  -- Step 2: P.val paraA = 0
  have hrho_sub : ∀ g : FreeGroup Bool, rho g '' paraA ⊆ unitCube := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ball8_subset_unitCube (rho_mapsTo_ball8 g (paraA_subset_ball8 hx))
  have hrho_mem : ∀ g : FreeGroup Bool, rho g '' paraA ∈ P.domain :=
    fun g => P.iso_mem (rho g) paraA hA_mem (hrho_sub g)
  have hrho_val : ∀ g : FreeGroup Bool, P.val (rho g '' paraA) = P.val paraA :=
    fun g => P.iso_val (rho g) paraA hA_mem (hrho_sub g)
  have hA_zero : P.val paraA = 0 := by
    have hle : P.val (rho genA '' paraA ∪ rho genB '' paraA) ≤ P.val (rho genA⁻¹ '' paraA) :=
      val_mono P (P.union_mem _ (hrho_mem genA) _ (hrho_mem genB)) (hrho_mem genA⁻¹)
        (Set.union_subset paraA_sub_a paraA_sub_b)
    rw [P.add_disjoint _ (hrho_mem genA) _ (hrho_mem genB) paraA_disjoint,
      hrho_val genA, hrho_val genB, hrho_val genA⁻¹] at hle
    have hnn := P.nonneg paraA hA_mem
    linarith
  -- Step 3: P.val (ball8 \ badSet) = 0
  have hgood_mem : ball8 \ badSet ∈ P.domain := by
    rw [← paraA_cover]
    exact P.union_mem _ (hrho_mem genA⁻¹) _ (hrho_mem (genB⁻¹ * genA⁻¹))
  have hgood_val : P.val (ball8 \ badSet) ≤ 0 := by
    rw [← paraA_cover]
    have hle := val_union_le P (hrho_mem genA⁻¹) (hrho_mem (genB⁻¹ * genA⁻¹))
    rw [hrho_val genA⁻¹, hrho_val (genB⁻¹ * genA⁻¹), hA_zero] at hle
    linarith
  -- Step 4: Cover ball16 with (ball8 \ badSet) ∪ ((ball8 \ badSet) + v)
  rcases exists_good_shift with ⟨v, hv_norm, hv_disj⟩
  have hshift_sub : IsometryEquiv.addRight v '' (ball8 \ badSet) ⊆ unitCube := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hx8 : ‖x - center‖ ≤ 1 / 8 := hx.1
    have hnorm : ‖(x + v) - center‖ ≤ 3 / 16 := by
      have : (x + v) - center = (x - center) + v := by abel
      rw [this]
      calc ‖(x - center) + v‖ ≤ ‖x - center‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 16 := by linarith [hx8, hv_norm]
        _ = 3 / 16 := by norm_num
    have hcoord : |(x + v) i - center i| ≤ 3 / 16 := by
      have := abs_coord_le_norm ((x + v) - center) i
      simpa using this.trans hnorm
    rw [abs_le] at hcoord
    fin_cases i <;> simp [center] at hcoord ⊢ <;> constructor <;> linarith
  have hshift_mem : IsometryEquiv.addRight v '' (ball8 \ badSet) ∈ P.domain :=
    P.iso_mem _ _ hgood_mem hshift_sub
  let Y : Set E3 := (ball8 \ badSet) ∪ IsometryEquiv.addRight v '' (ball8 \ badSet)
  have hY_mem : Y ∈ P.domain := P.union_mem _ hgood_mem _ hshift_mem
  have hY_val : P.val Y ≤ 0 := by
    have hle := val_union_le P hgood_mem hshift_mem
    rw [P.iso_val _ _ hgood_mem hshift_sub] at hle
    linarith
  have hball16_sub_Y : ball16 ⊆ Y := by
    intro x hx
    have hx16 : ‖x - center‖ ≤ 1 / 16 := hx
    by_cases hbad : x ∈ badSet
    · right
      refine ⟨x - v, ⟨?_, hv_disj x hbad⟩, by simp⟩
      show ‖(x - v) - center‖ ≤ 1 / 8
      have : (x - v) - center = (x - center) - v := by abel
      rw [this]
      calc ‖(x - center) - v‖ ≤ ‖x - center‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ 1 / 16 + 1 / 16 := by linarith [hx16, hv_norm]
        _ = 1 / 8 := by norm_num
    · left
      exact ⟨by show ‖x - center‖ ≤ 1 / 8; linarith [hx16], hbad⟩
  -- Step 5: Translate smallCube into ball16 ⊆ Y
  let tQ : E3 := WithLp.toLp 2 ![(1 : ℝ) / 4, 0, 0]
  have htQ_sub_ball16 : IsometryEquiv.addRight tQ '' smallCube ⊆ ball16 := by
    rintro _ ⟨x, hx, rfl⟩
    show ‖(x + tQ) - center‖ ≤ 1 / 16
    have hsq : ‖(x + tQ) - center‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [norm_sq_E3]
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      have d0 : ((x + tQ) - center) 0 = x 0 - 1 / 2 := by
        simp [tQ, center]; ring
      have d1 : ((x + tQ) - center) 1 = x 1 - 1 / 2 := by
        simp [tQ, center]
      have d2 : ((x + tQ) - center) 2 = x 2 - 1 / 2 := by
        simp [tQ, center]
      rw [d0, d1, d2]
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    nlinarith [norm_nonneg ((x + tQ) - center)]
  have htQ_sub_cube : IsometryEquiv.addRight tQ '' smallCube ⊆ unitCube :=
    htQ_sub_ball16.trans (hball16_sub_Y.trans (P.subset_cube Y hY_mem))
  have htQ_mem : IsometryEquiv.addRight tQ '' smallCube ∈ P.domain :=
    P.iso_mem _ smallCube hQ_mem htQ_sub_cube
  have hQ_le_Y : P.val smallCube ≤ P.val Y := by
    rw [← P.iso_val (IsometryEquiv.addRight tQ) smallCube hQ_mem htQ_sub_cube]
    exact val_mono P htQ_mem hY_mem (htQ_sub_ball16.trans hball16_sub_Y)
  linarith
