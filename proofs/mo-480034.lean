import OMAStatements.S_mo_480034

/-!
# Limiting block Gram moments for uniformly random two-regular graphs

We prove the positive normalized trace-moment convergence for the top-left
`k × m` block of any decreasingly ordered adjacency eigenbasis of a uniformly
random 2-regular graph on `Fin n` with `k / n → κ` and `m / n → λ` (`κ, λ ∈ (0, 1)`),
matching the limiting normalized trace moments of the Bernoulli-masked
arc-kernel Toeplitz model and yielding compactly supported probability
measures `μcol` and `μrow` on `[0, 1]`.
-/

open Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace Mo480034Proof

lemma finset_sum_le_of_inj {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (e : α → β) (hmaps : Set.MapsTo e s t) (hinj : Set.InjOn e s)
    (hg : ∀ b ∈ t, b ∉ s.image e → 0 ≤ g b) (hfg : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hfg
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun a ha => hmaps ha) hg


/-! ### Section 1: Symmetric matrix Frobenius, operator, and trace-power inequalities -/

def frobSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (A i j) ^ 2

lemma frobSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobSq A.transpose = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

def maskMat {ι : Type*} (p : ι → Prop) [DecidablePred p] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if p i ∧ p j then A i j else 0

lemma maskMat_isSymm {ι : Type*} (p : ι → Prop) [DecidablePred p] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : (maskMat p A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, maskMat]
  by_cases h : p j ∧ p i
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hA.apply j i]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

lemma maskMat_sub {ι : Type*} (p : ι → Prop) [DecidablePred p] (A B : Matrix ι ι ℝ) :
    maskMat p (A - B) = maskMat p A - maskMat p B := by
  ext i j
  simp only [maskMat, Matrix.sub_apply]
  split_ifs <;> ring

lemma frobSq_maskMat_le {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (A : Matrix ι ι ℝ) : frobSq (maskMat p A) ≤ frobSq A := by
  apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [maskMat]
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (A i j)

def OpLe {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (M : ℝ) : Prop :=
  A.IsSymm ∧ 0 ≤ M ∧ ∀ x : ι → ℝ, ∑ i, (A.mulVec x i) ^ 2 ≤ M ^ 2 * ∑ i, (x i) ^ 2

lemma opLe_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {M₁ M₂ : ℝ}
    (h : OpLe A M₁) (hle : M₁ ≤ M₂) : OpLe A M₂ := by
  refine ⟨h.1, le_trans h.2.1 hle, fun x => le_trans (h.2.2 x) ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact pow_le_pow_left₀ h.2.1 hle 2

lemma opLe_of_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {M : ℝ}
    (hA : A.IsSymm) (hM : 0 ≤ M)
    (hq : ∀ x : ι → ℝ, |dotProduct x (A.mulVec x)| ≤ M * ∑ i, (x i) ^ 2) :
    OpLe A M := by
  refine ⟨hA, hM, fun x => ?_⟩
  have hAh : A.IsHermitian := by simpa [Matrix.IsHermitian] using hA.eq
  let b := hAh.eigenvectorBasis
  let ev := hAh.eigenvalues
  have hev : ∀ k : ι, |ev k| ≤ M := by
    intro k
    let v : ι → ℝ := fun i => (b k).ofLp i
    have hmul : A.mulVec v = ev k • v := hAh.mulVec_eigenvectorBasis k
    have hnorm : ∑ i, (v i) ^ 2 = 1 := by
      have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
      have h2 : ‖b k‖ ^ 2 = ∑ i, (v i) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [v]
      nlinarith
    have hdot : dotProduct v (A.mulVec v) = ev k := by
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have : dotProduct v v = ∑ i, (v i) ^ 2 := by
        simp [dotProduct, sq]
      rw [this, hnorm, mul_one]
    have := hq v
    rwa [hdot, hnorm, mul_one] at this
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hparseval_x : ∑ i, (x i) ^ 2 = ∑ k, (b.repr xE k) ^ 2 := by
    have h1 : ‖xE‖ ^ 2 = ‖b.repr xE‖ ^ 2 := by rw [b.repr.norm_map]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    simpa [xE] using h1
  let yE : EuclideanSpace ℝ ι := WithLp.toLp 2 (A.mulVec x)
  have hrepr_y : ∀ k, b.repr yE k = ev k * b.repr xE k := by
    intro k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, yE, xE]
    change dotProduct (A.mulVec x) (fun i => (b k).ofLp i) =
      ev k * dotProduct x (fun i => (b k).ofLp i)
    have hsym : dotProduct (A.mulVec x) (fun i => (b k).ofLp i) = dotProduct x (A.mulVec (fun i => (b k).ofLp i)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← hA.apply i j]; ring
    rw [hsym, hAh.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
  have hparseval_y : ∑ i, (A.mulVec x i) ^ 2 = ∑ k, (ev k * b.repr xE k) ^ 2 := by
    have h1 : ‖yE‖ ^ 2 = ‖b.repr yE‖ ^ 2 := by rw [b.repr.norm_map]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    simp only [Real.norm_eq_abs, sq_abs, yE] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => by rw [hrepr_y k]
  rw [hparseval_y, hparseval_x, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hev k)

lemma opLe_maskMat {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {A : Matrix ι ι ℝ} {M : ℝ} (h : OpLe A M) : OpLe (maskMat p A) M := by
  refine ⟨maskMat_isSymm p h.1, h.2.1, fun x => ?_⟩
  let y : ι → ℝ := fun i => if p i then x i else 0
  have hmul : ∀ i, (maskMat p A).mulVec x i = if p i then A.mulVec y i else 0 := by
    intro i
    by_cases hi : p i
    · rw [if_pos hi]
      simp only [Matrix.mulVec, dotProduct, maskMat, y]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : p j <;> simp [hi, hj]
    · rw [if_neg hi]
      simp [Matrix.mulVec, dotProduct, maskMat, hi]
  calc ∑ i, ((maskMat p A).mulVec x i) ^ 2
      = ∑ i, (if p i then (A.mulVec y i) ^ 2 else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [hmul i]; split_ifs <;> simp
    _ ≤ ∑ i, (A.mulVec y i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact sq_nonneg _
    _ ≤ M ^ 2 * ∑ i, (y i) ^ 2 := h.2.2 y
    _ ≤ M ^ 2 * ∑ i, (x i) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [y]; split_ifs; exact le_rfl; simpa using sq_nonneg (x i)

lemma opLe_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {M : ℝ}
    (h : OpLe A M) : ∀ r : ℕ, OpLe (A ^ r) (M ^ r)
  | 0 => ⟨Matrix.isSymm_one, by positivity, fun x => by simp⟩
  | r + 1 => by
    have hr := opLe_pow h r
    refine ⟨h.1.pow (r + 1), pow_nonneg h.2.1 _, fun x => ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc ∑ i, (A.mulVec ((A ^ r).mulVec x) i) ^ 2
        ≤ M ^ 2 * ∑ i, ((A ^ r).mulVec x i) ^ 2 := h.2.2 _
      _ ≤ M ^ 2 * ((M ^ r) ^ 2 * ∑ i, (x i) ^ 2) :=
          mul_le_mul_of_nonneg_left (hr.2.2 x) (sq_nonneg _)
      _ = (M ^ (r + 1)) ^ 2 * ∑ i, (x i) ^ 2 := by ring

lemma frobSq_mul_le_left {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {M : ℝ}
    (hA : OpLe A M) : frobSq (A * B) ≤ M ^ 2 * frobSq B := by
  unfold frobSq
  rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hA.2.2 (fun i => B i j)

lemma frobSq_mul_le_right {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {M : ℝ}
    (hB : OpLe B M) : frobSq (A * B) ≤ M ^ 2 * frobSq A := by
  rw [← frobSq_transpose (A * B), Matrix.transpose_mul, hB.1.eq, ← frobSq_transpose A]
  exact frobSq_mul_le_left hB

lemma abs_dotProduct_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |dotProduct x y| ≤ Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2) := by
  calc |dotProduct x y|
      ≤ ∑ i, |x i| * |y i| := by
        simpa [dotProduct, abs_mul] using Finset.abs_sum_le_sum_abs (fun i => x i * y i) Finset.univ
    _ ≤ Real.sqrt (∑ i, |x i| ^ 2) * Real.sqrt (∑ i, |y i| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)
    _ = Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2) := by simp [sq_abs]

lemma abs_trace_mul_le_frob {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    |(A * B).trace| ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  have h1 : (A * B).trace = ∑ p : ι × ι, A p.1 p.2 * B p.2 p.1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [h1]
  have h2 := abs_dotProduct_le (fun p : ι × ι => A p.1 p.2) (fun p : ι × ι => B p.2 p.1)
  have ha : ∑ p : ι × ι, (A p.1 p.2) ^ 2 = frobSq A := by
    simp [frobSq, Fintype.sum_prod_type]
  have hb : ∑ p : ι × ι, (B p.2 p.1) ^ 2 = frobSq B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  simpa [dotProduct, ha, hb] using h2

lemma matrix_pow_sub_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    ∀ j : ℕ, A ^ j - B ^ j = ∑ r ∈ Finset.range j, A ^ r * (A - B) * B ^ (j - 1 - r)
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    have hsum : ∑ r ∈ Finset.range j, A ^ r * (A - B) * B ^ (j - r) =
        (∑ r ∈ Finset.range j, A ^ r * (A - B) * B ^ (j - 1 - r)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r < j := Finset.mem_range.mp hr
      have hexp : j - r = (j - 1 - r) + 1 := by omega
      simp only [hexp, pow_succ, Matrix.mul_assoc]
    rw [hsum, ← matrix_pow_sub_pow A B j]
    simp [pow_succ, Matrix.sub_mul, Matrix.mul_sub]

lemma trace_pow_sub_le_frob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {M : ℝ} (hA : OpLe A M) (hB : OpLe B M) (hM : 1 ≤ M)
    {j : ℕ} (hj : 2 ≤ j) :
    |(A ^ j).trace - (B ^ j).trace| ≤
      (j : ℝ) * M ^ (j - 2) * Real.sqrt (frobSq (A - B)) *
        (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) := by
  have hM0 : 0 ≤ M := by linarith
  rw [← Matrix.trace_sub, matrix_pow_sub_pow, Matrix.trace_sum]
  calc |∑ r ∈ Finset.range j, (A ^ r * (A - B) * B ^ (j - 1 - r)).trace|
      ≤ ∑ r ∈ Finset.range j, |(A ^ r * (A - B) * B ^ (j - 1 - r)).trace| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range j,
        M ^ (j - 2) * Real.sqrt (frobSq (A - B)) *
          (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hlt : r < j := Finset.mem_range.mp hr
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp only [pow_zero, Matrix.one_mul, Nat.sub_zero]
          have h1 : |( (A - B) * B ^ (j - 1) ).trace| ≤
              Real.sqrt (frobSq (A - B)) * Real.sqrt (frobSq (B ^ (j - 1))) :=
            abs_trace_mul_le_frob _ _
          have h2 : frobSq (B ^ (j - 1)) ≤ (M ^ (j - 2)) ^ 2 * frobSq B := by
            have hexp : j - 1 = (j - 2) + 1 := by omega
            rw [hexp, pow_succ]
            exact frobSq_mul_le_left (opLe_pow hB (j - 2))
          have h3 : Real.sqrt (frobSq (B ^ (j - 1))) ≤
              M ^ (j - 2) * Real.sqrt (frobSq B) := by
            calc Real.sqrt (frobSq (B ^ (j - 1)))
                ≤ Real.sqrt ((M ^ (j - 2)) ^ 2 * frobSq B) := Real.sqrt_le_sqrt h2
              _ = M ^ (j - 2) * Real.sqrt (frobSq B) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hM0 _)]
          have hfa : 0 ≤ Real.sqrt (frobSq A) := Real.sqrt_nonneg _
          have hfd : 0 ≤ Real.sqrt (frobSq (A - B)) := Real.sqrt_nonneg _
          have hmp : 0 ≤ M ^ (j - 2) := pow_nonneg hM0 _
          have h4 := mul_le_mul_of_nonneg_left h3 hfd
          have : 0 ≤ M ^ (j - 2) * Real.sqrt (frobSq (A - B)) * Real.sqrt (frobSq A) := by positivity
          linarith
        · rw [Matrix.mul_assoc]
          have h1 := abs_trace_mul_le_frob (A ^ r) ((A - B) * B ^ (j - 1 - r))
          have h2 : frobSq (A ^ r) ≤ (M ^ (r - 1)) ^ 2 * frobSq A := by
            have hexp : r = (r - 1) + 1 := by omega
            conv_lhs => rw [hexp, pow_succ]
            exact frobSq_mul_le_left (opLe_pow hA (r - 1))
          have h3 : frobSq ((A - B) * B ^ (j - 1 - r)) ≤
              (M ^ (j - 1 - r)) ^ 2 * frobSq (A - B) :=
            frobSq_mul_le_right (opLe_pow hB (j - 1 - r))
          have h2' : Real.sqrt (frobSq (A ^ r)) ≤ M ^ (r - 1) * Real.sqrt (frobSq A) := by
            calc Real.sqrt (frobSq (A ^ r))
                ≤ Real.sqrt ((M ^ (r - 1)) ^ 2 * frobSq A) := Real.sqrt_le_sqrt h2
              _ = M ^ (r - 1) * Real.sqrt (frobSq A) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hM0 _)]
          have h3' : Real.sqrt (frobSq ((A - B) * B ^ (j - 1 - r))) ≤
              M ^ (j - 1 - r) * Real.sqrt (frobSq (A - B)) := by
            calc Real.sqrt (frobSq ((A - B) * B ^ (j - 1 - r)))
                ≤ Real.sqrt ((M ^ (j - 1 - r)) ^ 2 * frobSq (A - B)) := Real.sqrt_le_sqrt h3
              _ = M ^ (j - 1 - r) * Real.sqrt (frobSq (A - B)) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hM0 _)]
          have hcomb : M ^ (r - 1) * M ^ (j - 1 - r) = M ^ (j - 2) := by
            rw [← pow_add]; congr 1; omega
          have hprod : Real.sqrt (frobSq (A ^ r)) *
              Real.sqrt (frobSq ((A - B) * B ^ (j - 1 - r))) ≤
              M ^ (j - 2) * Real.sqrt (frobSq (A - B)) * Real.sqrt (frobSq A) := by
            calc _ ≤ (M ^ (r - 1) * Real.sqrt (frobSq A)) *
                  (M ^ (j - 1 - r) * Real.sqrt (frobSq (A - B))) :=
                mul_le_mul h2' h3' (Real.sqrt_nonneg _) (by positivity)
              _ = (M ^ (r - 1) * M ^ (j - 1 - r)) * Real.sqrt (frobSq (A - B)) *
                  Real.sqrt (frobSq A) := by ring
              _ = _ := by rw [hcomb]
          have hfb : 0 ≤ Real.sqrt (frobSq B) := Real.sqrt_nonneg _
          have hfd : 0 ≤ Real.sqrt (frobSq (A - B)) := Real.sqrt_nonneg _
          have : 0 ≤ M ^ (j - 2) * Real.sqrt (frobSq (A - B)) * Real.sqrt (frobSq B) := by positivity
          linarith
    _ = _ := by simp [mul_assoc]

/-- Low-rank PSD perturbation of trace powers of contractions. -/
def IsPsd {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) : Prop :=
  D.IsSymm ∧ ∀ x : ι → ℝ, 0 ≤ dotProduct x (D.mulVec x)

lemma isPsd_maskMat {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {D : Matrix ι ι ℝ} (hD : IsPsd D) : IsPsd (maskMat p D) := by
  refine ⟨maskMat_isSymm p hD.1, fun x => ?_⟩
  let y : ι → ℝ := fun i => if p i then x i else 0
  have : dotProduct x ((maskMat p D).mulVec x) = dotProduct y (D.mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, maskMat, y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]
  rw [this]
  exact hD.2 y

lemma trace_maskMat_le_of_isPsd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] {D : Matrix ι ι ℝ} (hD : IsPsd D) :
    (maskMat p D).trace ≤ D.trace := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hdiag : 0 ≤ D i i := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hD.2 (Pi.single i 1)
  simp only [Matrix.diag, maskMat]
  split_ifs
  · exact le_rfl
  · exact hdiag

lemma abs_trace_mul_psd_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V D : Matrix ι ι ℝ} (hU : OpLe U 1) (hV : OpLe V 1) (hD : IsPsd D) :
    |(U * D * V).trace| ≤ D.trace := by
  rw [Matrix.trace_mul_comm (U * D) V, ← Matrix.mul_assoc, Matrix.trace_mul_comm (V * U) D]
  have hDh : D.IsHermitian := by simpa [Matrix.IsHermitian] using hD.1.eq
  let b := hDh.eigenvectorBasis
  let ev := hDh.eigenvalues
  have hev_nn : ∀ k : ι, 0 ≤ ev k := by
    intro k
    let v : ι → ℝ := fun i => (b k).ofLp i
    have hnorm : dotProduct v v = 1 := by
      have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
      have h2 : ‖b k‖ ^ 2 = dotProduct v v := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [v, dotProduct, sq]
      nlinarith
    have := hD.2 v
    rw [hDh.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at this
    exact this
  have htrD : D.trace = ∑ k, ev k := hDh.trace_eq_sum_eigenvalues
  have htrM : (D * (V * U)).trace =
      ∑ k, ev k * dotProduct (U.mulVec (fun i => (b k).ofLp i))
        (V.mulVec (fun i => (b k).ofLp i)) := by
    have horth : ∀ i j : ι, ∑ k : ι, (b k).ofLp i * (b k).ofLp j = if i = j then 1 else 0 := by
      intro i j
      let ei := EuclideanSpace.single i (1 : ℝ)
      have h1 : ∑ k, b.repr ei k * (b k).ofLp j = ei.ofLp j := by
        have := congrArg (fun w : EuclideanSpace ℝ ι => w.ofLp j) (b.sum_repr ei)
        simpa using this
      have hrepr : ∀ k, b.repr ei k = (b k).ofLp i := by
        intro k
        rw [b.repr_apply_apply]
        simp [ei, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp_rw [hrepr] at h1
      simpa [ei, PiLp.single_apply, eq_comm] using h1
    have hD_decomp : ∀ i j, D i j = ∑ k, ev k * (b k).ofLp i * (b k).ofLp j := by
      intro i j
      have h1 : D i j = ∑ l, D i l * (if l = j then 1 else 0) := by simp
      rw [h1]
      simp_rw [← horth]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmv := congrFun (hDh.mulVec_eigenvectorBasis k) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
      calc ∑ l, D i l * ((b k).ofLp l * (b k).ofLp j)
          = (∑ l, D i l * (b k).ofLp l) * (b k).ofLp j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ev k * (b k).ofLp i * (b k).ofLp j := by rw [hmv]
    calc (D * (V * U)).trace
        = ∑ i, ∑ j, D i j * (V * U) j i := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ k, ev k * ∑ i, ∑ j, (b k).ofLp i * (V * U) j i * (b k).ofLp j := by
          have step1 : ∀ i, ∑ j, D i j * (V * U) j i = ∑ k, ∑ j, ev k * ((b k).ofLp i * (V * U) j i * (b k).ofLp j) := by
            intro i; simp_rw [hD_decomp, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          simp_rw [step1]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hv : ∀ m j, V j m = V m j := fun m j => hV.1.apply m j
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          calc ∑ i, ∑ j, ∑ m, (b k).ofLp i * (V j m * U m i) * (b k).ofLp j
              = ∑ m, ∑ i, ∑ j, (b k).ofLp i * (V j m * U m i) * (b k).ofLp j := by
                rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, U m i * (b k).ofLp i * (V m j * (b k).ofLp j) :=
                Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by rw [hv m j]; ring
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
  rw [htrM, htrD]
  calc |∑ k, ev k * dotProduct (U.mulVec (fun i => (b k).ofLp i))
          (V.mulVec (fun i => (b k).ofLp i))|
      ≤ ∑ k, |ev k * dotProduct (U.mulVec (fun i => (b k).ofLp i))
          (V.mulVec (fun i => (b k).ofLp i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ev k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hev_nn k)]
        suffices |dotProduct (U.mulVec (fun i => (b k).ofLp i))
            (V.mulVec (fun i => (b k).ofLp i))| ≤ 1 by nlinarith [hev_nn k]
        let v : ι → ℝ := fun i => (b k).ofLp i
        have hv : ∑ i, (v i) ^ 2 = 1 := by
          have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
          have h2 : ‖b k‖ ^ 2 = ∑ i, (v i) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            simp [v]
          nlinarith
        have hu : Real.sqrt (∑ i, (U.mulVec v i) ^ 2) ≤ 1 := by
          have := hU.2.2 v; rw [hv, one_pow, one_mul] at this
          exact Real.sqrt_le_one.mpr this
        have hvv : Real.sqrt (∑ i, (V.mulVec v i) ^ 2) ≤ 1 := by
          have := hV.2.2 v; rw [hv, one_pow, one_mul] at this
          exact Real.sqrt_le_one.mpr this
        exact le_trans (abs_dotProduct_le _ _)
          (by simpa using mul_le_mul hu hvv (Real.sqrt_nonneg _) zero_le_one)

lemma trace_pow_mask_sub_of_psd_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] {P Q D₁ D₂ : Matrix ι ι ℝ}
    (hP : OpLe P 1) (hQ : OpLe Q 1) (hD₁ : IsPsd D₁) (hD₂ : IsPsd D₂)
    (hdiff : P - Q = D₁ - D₂) (j : ℕ) :
    |((maskMat p P) ^ j).trace - ((maskMat p Q) ^ j).trace| ≤
      (j : ℝ) * (D₁.trace + D₂.trace) := by
  have hPm := opLe_maskMat p hP
  have hQm := opLe_maskMat p hQ
  have hDm : maskMat p P - maskMat p Q = maskMat p D₁ - maskMat p D₂ := by
    rw [← maskMat_sub, hdiff, maskMat_sub]
  rw [← Matrix.trace_sub, matrix_pow_sub_pow, Matrix.trace_sum]
  calc |∑ r ∈ Finset.range j,
          ((maskMat p P) ^ r * (maskMat p P - maskMat p Q) * (maskMat p Q) ^ (j - 1 - r)).trace|
      ≤ ∑ r ∈ Finset.range j,
          |((maskMat p P) ^ r * (maskMat p P - maskMat p Q) * (maskMat p Q) ^ (j - 1 - r)).trace| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range j, (D₁.trace + D₂.trace) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [hDm, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
        have hU : OpLe ((maskMat p P) ^ r) 1 := by simpa using opLe_pow hPm r
        have hV : OpLe ((maskMat p Q) ^ (j - 1 - r)) 1 := by simpa using opLe_pow hQm (j - 1 - r)
        have h1 := abs_trace_mul_psd_le hU hV (isPsd_maskMat p hD₁)
        have h2 := abs_trace_mul_psd_le hU hV (isPsd_maskMat p hD₂)
        have ht1 := trace_maskMat_le_of_isPsd p hD₁
        have ht2 := trace_maskMat_le_of_isPsd p hD₂
        have habs : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
          simpa [sub_eq_add_neg] using abs_add_le a (-b)
        linarith [habs ((maskMat p P) ^ r * maskMat p D₁ * (maskMat p Q) ^ (j - 1 - r)).trace
          ((maskMat p P) ^ r * maskMat p D₂ * (maskMat p Q) ^ (j - 1 - r)).trace]
    _ = _ := by simp [mul_add]

/-! ### Section 2: Uniform Gibbs sine-sum bound and arc-kernel bounds -/

lemma abs_sum_sin_Icc_le {α : ℝ} (h0 : 0 < α) (hpi : α ≤ Real.pi) (a b : ℕ) :
    |∑ r ∈ Finset.Icc a b, Real.sin ((r : ℝ) * α)| ≤ 1 / Real.sin (α / 2) := by
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  by_cases hab : a ≤ b
  · have htel : (∑ r ∈ Finset.Icc a b, Real.sin ((r : ℝ) * α)) * (2 * Real.sin (α / 2)) =
        Real.cos (((a : ℝ) - 1 / 2) * α) - Real.cos (((b : ℝ) + 1 / 2) * α) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
        have h1 : ((a : ℝ) - 1 / 2) * α = (a : ℝ) * α - α / 2 := by ring
        have h2 : ((a : ℝ) + 1 / 2) * α = (a : ℝ) * α + α / 2 := by ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      | succ d ih =>
        have hle : a ≤ a + d := Nat.le_add_right a d
        have hsplit : Finset.Icc a (a + (d + 1)) = insert (a + d + 1) (Finset.Icc a (a + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), add_mul, ih hle]
        push_cast
        have h1 : ((a : ℝ) + (d : ℝ) + 1 / 2) * α = ((a : ℝ) + (d : ℝ) + 1) * α - α / 2 := by ring
        have h2 : ((a : ℝ) + ((d : ℝ) + 1) + 1 / 2) * α =
            ((a : ℝ) + (d : ℝ) + 1) * α + α / 2 := by ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    have habs2 : |(∑ r ∈ Finset.Icc a b, Real.sin ((r : ℝ) * α))| * (2 * Real.sin (α / 2)) ≤ 2 := by
      rw [← abs_of_pos (by positivity : 0 < 2 * Real.sin (α / 2)), ← abs_mul, htel]
      have h1 := Real.abs_cos_le_one (((a : ℝ) - 1 / 2) * α)
      have h2 := Real.abs_cos_le_one (((b : ℝ) + 1 / 2) * α)
      have h3 := abs_sub_le (Real.cos (((a : ℝ) - 1 / 2) * α)) 0 (Real.cos (((b : ℝ) + 1 / 2) * α))
      simp only [sub_zero, zero_sub, abs_neg] at h3
      linarith
    rw [le_div_iff₀ hsin_pos]
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, abs_zero]
    positivity

lemma abel_sum_div_le (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (hS : ∀ m, N + 1 ≤ m → |∑ r ∈ Finset.Icc (N + 1) m, f r| ≤ B) (R : ℕ) :
    |∑ r ∈ Finset.Icc (N + 1) R, f r / (r : ℝ)| ≤ B / ((N : ℝ) + 1) := by
  by_cases hNR : N + 1 ≤ R
  · let S : ℕ → ℝ := fun m => ∑ r ∈ Finset.Icc (N + 1) m, f r
    have hident : ∀ M, N + 1 ≤ M →
        ∑ r ∈ Finset.Icc (N + 1) M, f r / (r : ℝ) =
          S M / (M : ℝ) +
            ∑ m ∈ Finset.Ico (N + 1) M, S m * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
      intro M hM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
      induction d with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, S]
      | succ d ih =>
        have hle : N + 1 ≤ N + 1 + d := Nat.le_add_right _ _
        have h1 : Finset.Icc (N + 1) (N + 1 + (d + 1)) =
            insert (N + 1 + d + 1) (Finset.Icc (N + 1) (N + 1 + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : S (N + 1 + (d + 1)) = S (N + 1 + d) + f (N + 1 + d + 1) := by
          change ∑ r ∈ Finset.Icc (N + 1) (N + 1 + (d + 1)), f r = _
          rw [h1, Finset.sum_insert (by simp)]; ring
        rw [h1, Finset.sum_insert (by simp), ih hle,
          show N + 1 + (d + 1) = (N + 1 + d) + 1 by omega, Finset.sum_Ico_succ_top hle]
        rw [show S (N + 1 + d + 1) = S (N + 1 + d) + f (N + 1 + d + 1) from h2]
        have hm1 : ((N + 1 + d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm0 : ((N + 1 + d : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hm1 hm0 ⊢
        field_simp
        ring
    have htel : ∀ M, N + 1 ≤ M →
        ∑ m ∈ Finset.Ico (N + 1) M, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
          1 / ((N : ℝ) + 1) - 1 / (M : ℝ) := by
      intro M hM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
      induction d with
      | zero => simp only [add_zero, Finset.Ico_self, Finset.sum_empty]; push_cast; ring
      | succ d ih =>
        rw [show N + 1 + (d + 1) = (N + 1 + d) + 1 by omega,
          Finset.sum_Ico_succ_top (Nat.le_add_right _ _), ih (Nat.le_add_right _ _)]
        push_cast; ring
    rw [hident R hNR]
    calc |S R / (R : ℝ) + ∑ m ∈ Finset.Ico (N + 1) R, S m * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1))|
        ≤ |S R / (R : ℝ)| +
            ∑ m ∈ Finset.Ico (N + 1) R, |S m * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1))| :=
          le_trans (abs_add_le _ _)
            (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ ≤ B / (R : ℝ) +
            ∑ m ∈ Finset.Ico (N + 1) R, B * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
          apply add_le_add
          · have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
            rw [abs_div, abs_of_pos hRp]
            exact div_le_div_of_nonneg_right (hS R hNR) hRp.le
          · refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
            have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
            have hdiff_nn : 0 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
              rw [sub_nonneg]; exact one_div_le_one_div_of_le hmp (by linarith)
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hS m (Finset.mem_Ico.mp hm).1) hdiff_nn
      _ = B / ((N : ℝ) + 1) := by
          rw [← Finset.mul_sum, htel R hNR]; ring
  · rw [Finset.Icc_eq_empty hNR, Finset.sum_empty, abs_zero]
    positivity

lemma gibbs_sin_sum_le_aux {α : ℝ} (h0 : 0 < α) (hpi : α ≤ Real.pi) (R : ℕ) :
    |∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * α) / (r : ℝ)| ≤ Real.pi + 1 := by
  let N := Nat.floor (1 / α)
  have hsplit : ∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * α) / (r : ℝ) =
      (∑ r ∈ Finset.Icc 1 (min R N), Real.sin ((r : ℝ) * α) / (r : ℝ)) +
      (∑ r ∈ Finset.Icc (N + 1) R, Real.sin ((r : ℝ) * α) / (r : ℝ)) := by
    rcases le_total R N with hRN | hNR
    · rw [min_eq_left hRN, Finset.Icc_eq_empty (show ¬ (N + 1 ≤ R) by omega), Finset.sum_empty, add_zero]
    · rw [min_eq_right hNR]
      have hunion : Finset.Icc 1 R = Finset.Icc 1 N ∪ Finset.Icc (N + 1) R := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) R) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hunion, Finset.sum_union hdisj]
  have hpart1 : |∑ r ∈ Finset.Icc 1 (min R N), Real.sin ((r : ℝ) * α) / (r : ℝ)| ≤ 1 := by
    calc |∑ r ∈ Finset.Icc 1 (min R N), Real.sin ((r : ℝ) * α) / (r : ℝ)|
        ≤ ∑ r ∈ Finset.Icc 1 (min R N), |Real.sin ((r : ℝ) * α) / (r : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 (min R N), α := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : (0 : ℝ) < r := by
            exact Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
          rw [abs_div, abs_of_pos hr1, div_le_iff₀ hr1, mul_comm α (r : ℝ)]
          exact le_trans Real.abs_sin_le_abs (le_of_eq (abs_of_pos (mul_pos hr1 h0)))
      _ ≤ (N : ℝ) * α := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ h0.le
          exact_mod_cast (show min R N + 1 - 1 ≤ N by omega)
      _ ≤ 1 := by
          have hN : (N : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
          exact (le_div_iff₀ h0).mp hN
  have hsin_lb : α / Real.pi ≤ Real.sin (α / 2) := by
    have := Real.mul_le_sin (by linarith : 0 ≤ α / 2) (by linarith : α / 2 ≤ Real.pi / 2)
    calc α / Real.pi = 2 / Real.pi * (α / 2) := by ring
      _ ≤ Real.sin (α / 2) := this
  have hsin_pos : 0 < Real.sin (α / 2) :=
    lt_of_lt_of_le (div_pos h0 Real.pi_pos) hsin_lb
  have hpart2 : |∑ r ∈ Finset.Icc (N + 1) R, Real.sin ((r : ℝ) * α) / (r : ℝ)| ≤ Real.pi := by
    have hab := abel_sum_div_le (fun r => Real.sin ((r : ℝ) * α)) (by positivity) N
      (fun m _ => abs_sum_sin_Icc_le h0 hpi (N + 1) m) R
    refine le_trans hab ?_
    have hN1 : 1 / α < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
    have h1 : 1 / Real.sin (α / 2) ≤ Real.pi / α := by
      rw [div_le_div_iff₀ hsin_pos h0]; have := (div_le_iff₀ Real.pi_pos).mp hsin_lb; linarith
    have h2 : (1 : ℝ) / ((N : ℝ) + 1) ≤ α := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ h0).mp hN1
      linarith
    calc (1 / Real.sin (α / 2)) / ((N : ℝ) + 1)
        = (1 / Real.sin (α / 2)) * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ (Real.pi / α) * α := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.pi := div_mul_cancel₀ _ h0.ne'
  rw [hsplit]
  linarith [abs_add_le (∑ r ∈ Finset.Icc 1 (min R N), Real.sin ((r : ℝ) * α) / (r : ℝ))
    (∑ r ∈ Finset.Icc (N + 1) R, Real.sin ((r : ℝ) * α) / (r : ℝ))]

lemma gibbs_sin_sum_le (α : ℝ) (R : ℕ) :
    |∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * α) / (r : ℝ)| ≤ Real.pi + 1 := by
  have htp : 0 < 2 * Real.pi := by positivity
  let k : ℤ := Int.floor (α / (2 * Real.pi))
  let β : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have hβ0 : 0 ≤ β := by
    simp only [β, sub_nonneg]
    exact (le_div_iff₀ htp).mp (Int.floor_le _)
  have hβ2 : β < 2 * Real.pi := by
    simp only [β, sub_lt_iff_lt_add']
    have := (div_lt_iff₀ htp).mp (Int.lt_floor_add_one (α / (2 * Real.pi)))
    linarith
  have heq : ∀ r : ℕ, Real.sin ((r : ℝ) * α) = Real.sin ((r : ℝ) * β) := by
    intro r
    have : (r : ℝ) * α = (r : ℝ) * β + ((r : ℤ) * k : ℤ) * (2 * Real.pi) := by
      push_cast; simp only [β]; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  simp_rw [heq]
  rcases eq_or_lt_of_le hβ0 with h0 | h0
  · simp [← h0]; positivity
  · rcases le_or_gt β Real.pi with hle | hgt
    · exact gibbs_sin_sum_le_aux h0 hle R
    · have heq2 : ∀ r : ℕ,
          Real.sin ((r : ℝ) * β) / (r : ℝ) = -(Real.sin ((r : ℝ) * (2 * Real.pi - β)) / (r : ℝ)) := by
        intro r
        have : (r : ℝ) * (2 * Real.pi - β) = -((r : ℝ) * β) + ((r : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_div, neg_neg]
      simp_rw [heq2, Finset.sum_neg_distrib, abs_neg]
      exact gibbs_sin_sum_le_aux (by linarith) (by linarith) R

lemma sum_inv_sq_tail_le (R N : ℕ) (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc (R + 1) N, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / (R : ℝ) := by
  by_cases h : R + 1 ≤ N
  · calc ∑ r ∈ Finset.Icc (R + 1) N, (1 : ℝ) / ((r : ℝ) ^ 2)
        ≤ ∑ r ∈ Finset.Icc (R + 1) N, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : (2 : ℝ) ≤ r := by
            have := (Finset.mem_Icc.mp hr).1; exact_mod_cast (show 2 ≤ r by omega)
          have h1 : (1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / (((r : ℝ) - 1) * (r : ℝ)) := by
            have : (r : ℝ) - 1 ≠ 0 := by linarith
            have : (r : ℝ) ≠ 0 := by linarith
            field_simp; ring
          rw [h1]
          apply one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      _ = 1 / (R : ℝ) - 1 / (N : ℝ) := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          induction d with
          | zero => simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]; push_cast; ring
          | succ d ih =>
            have h1 : Finset.Icc (R + 1) (R + 1 + (d + 1)) =
                insert (R + 1 + d + 1) (Finset.Icc (R + 1) (R + 1 + d)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp), ih (Nat.le_add_right _ _)]
            push_cast; ring
      _ ≤ 1 / (R : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty]; positivity

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 2 := by
  rcases N with _ | N
  · simp
  · have h1 : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    have := sum_inv_sq_tail_le 1 (N + 1) le_rfl
    norm_num at this ⊢
    linarith

/-! ### Section 3: Fourier representation and bounds for arcKernel & truncated arcKernel -/

noncomputable def arcK (lam : ℝ) (z : ℤ) : ℝ :=
  if z = 0 then lam else Real.sin (Real.pi * lam * (z : ℝ)) / (Real.pi * (z : ℝ))

lemma arcK_even (lam : ℝ) (z : ℤ) : arcK lam (-z) = arcK lam z := by
  unfold arcK
  by_cases hz : z = 0
  · simp [hz]
  · simp only [neg_eq_zero, hz, ↓reduceIte, Int.cast_neg, mul_neg, Real.sin_neg, neg_div_neg_eq]

lemma abs_arcK_le_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (z : ℤ) :
    |arcK lam z| ≤ 1 := by
  unfold arcK
  split_ifs with hz
  · rw [abs_of_pos h0]; exact h1.le
  · have hden : Real.pi * (z : ℝ) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (Int.cast_ne_zero.mpr hz)
    rw [abs_div, div_le_one (abs_pos.mpr hden)]
    refine le_trans Real.abs_sin_le_abs ?_
    rw [abs_mul (Real.pi * lam), abs_mul Real.pi lam, abs_mul Real.pi (z : ℝ), abs_of_pos Real.pi_pos, abs_of_pos h0]
    have : 0 ≤ Real.pi * |(z : ℝ)| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    nlinarith

lemma abs_arcK_le_inv {lam : ℝ} (z : ℤ) (hz : z ≠ 0) :
    |arcK lam z| ≤ 1 / (Real.pi * |(z : ℝ)|) := by
  simp only [arcK, hz, ↓reduceIte, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

lemma integral_cos_two_pi_int (z : ℤ) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * (z : ℝ) * θ) =
      if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst hz; simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  · rw [if_neg hz]
    have hc : 2 * Real.pi * (z : ℝ) ≠ 0 := by
      exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hz)
    have hderiv : ∀ θ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t => Real.sin (2 * Real.pi * (z : ℝ) * t) / (2 * Real.pi * (z : ℝ)))
          (Real.cos (2 * Real.pi * (z : ℝ) * θ)) θ := by
      intro θ _
      have h1 := (hasDerivAt_id θ).const_mul (2 * Real.pi * (z : ℝ))
      have h2 := h1.sin.div_const (2 * Real.pi * (z : ℝ))
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hs1 : Real.sin (2 * Real.pi * (z : ℝ) * (1 / 2)) = 0 := by
      have : 2 * Real.pi * (z : ℝ) * (1 / 2) = (z : ℝ) * Real.pi := by ring
      rw [this, Real.sin_int_mul_pi]
    have hs2 : Real.sin (2 * Real.pi * (z : ℝ) * (-1 / 2)) = 0 := by
      have : 2 * Real.pi * (z : ℝ) * (-1 / 2) = ((-z : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    rw [hs1, hs2]; simp

lemma arcK_eq_integral (lam : ℝ) (z : ℤ) :
    arcK lam z =
      ∫ θ in (-lam / 2)..(lam / 2), Real.cos (2 * Real.pi * (z : ℝ) * θ) := by
  unfold arcK
  by_cases hz : z = 0
  · subst hz; simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [if_neg hz]
    have hc : 2 * Real.pi * (z : ℝ) ≠ 0 :=
      mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hz)
    have hderiv : ∀ θ ∈ Set.uIcc (-lam / 2) (lam / 2),
        HasDerivAt (fun t => Real.sin (2 * Real.pi * (z : ℝ) * t) / (2 * Real.pi * (z : ℝ)))
          (Real.cos (2 * Real.pi * (z : ℝ) * θ)) θ := by
      intro θ _
      simpa [mul_div_cancel_right₀ _ hc] using ((hasDerivAt_id θ).const_mul (2 * Real.pi * (z : ℝ))).sin.div_const (2 * Real.pi * (z : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h1 : 2 * Real.pi * (z : ℝ) * (lam / 2) = Real.pi * lam * (z : ℝ) := by ring
    have h2 : 2 * Real.pi * (z : ℝ) * (-lam / 2) = -(Real.pi * lam * (z : ℝ)) := by ring
    rw [h1, h2, Real.sin_neg]
    have hpi : Real.pi * (z : ℝ) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (Int.cast_ne_zero.mpr hz)
    field_simp
    ring

lemma trig_poly_sq_identity {L : ℕ} (x : Fin L → ℝ) (θ : ℝ) :
    (∑ i : Fin L, x i * Real.cos (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2 +
    (∑ i : Fin L, x i * Real.sin (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2 =
      ∑ i : Fin L, ∑ j : Fin L,
        x i * x j * Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) * θ) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : 2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) * θ =
      2 * Real.pi * (i.val : ℝ) * θ - 2 * Real.pi * (j.val : ℝ) * θ := by ring
  rw [this, Real.cos_sub]
  ring

lemma integral_trig_poly_sq {L : ℕ} (x : Fin L → ℝ) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((∑ i : Fin L, x i * Real.cos (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2 +
       (∑ i : Fin L, x i * Real.sin (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2) =
      ∑ i : Fin L, (x i) ^ 2 := by
  simp_rw [trig_poly_sq_identity]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · have : ∀ j : Fin L,
          ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            x i * x j * Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) * θ) =
            if i = j then (x i) ^ 2 else 0 := by
        intro j
        rw [intervalIntegral.integral_const_mul]
        have hcast : (fun θ : ℝ => Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) * θ)) = (fun θ : ℝ => Real.cos (2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * θ)) := by ext θ; push_cast; rfl
        rw [hcast, integral_cos_two_pi_int]
        by_cases hij : i = j
        · subst hij; simp [sq]
        · have hne : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
            intro h; apply hij; exact Fin.ext (by omega)
          simp [hij, hne]
      simp_rw [this]
      simp
    · intro j _
      exact (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · intro i _
    exact Continuous.intervalIntegrable (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _

noncomputable def toeplitzArc (lam : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  fun i j => arcK lam ((i.val : ℤ) - (j.val : ℤ))

noncomputable def arcTrunc (lam : ℝ) (R : ℕ) (z : ℤ) : ℝ :=
  if z.natAbs ≤ R then arcK lam z else 0

noncomputable def toeplitzArcTrunc (lam : ℝ) (R L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  fun i j => arcTrunc lam R ((i.val : ℤ) - (j.val : ℤ))

lemma opLe_toeplitzArc {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (L : ℕ) :
    OpLe (toeplitzArc lam L) 1 := by
  have hsymm : (toeplitzArc lam L).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, toeplitzArc]
    rw [← arcK_even]; congr 1; omega
  refine opLe_of_quad_le hsymm zero_le_one fun x => ?_
  let F : ℝ → ℝ := fun θ =>
    (∑ i : Fin L, x i * Real.cos (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2 +
    (∑ i : Fin L, x i * Real.sin (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2
  have hF_cont : Continuous F := by
    refine Continuous.add (Continuous.pow ?_ 2) (Continuous.pow ?_ 2) <;>
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (by fun_prop)
  have hF_nn : ∀ θ, 0 ≤ F θ := fun θ => by dsimp [F]; positivity
  have hquad : dotProduct x ((toeplitzArc lam L).mulVec x) =
      ∫ θ in (-lam / 2)..(lam / 2), F θ := by
    have hrew : ∫ θ in (-lam / 2)..(lam / 2), F θ =
        ∑ i : Fin L, ∑ j : Fin L,
          x i * x j * arcK lam ((i.val : ℤ) - (j.val : ℤ)) := by
      simp_rw [F, trig_poly_sq_identity]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul, arcK_eq_integral]
          push_cast; rfl
        · intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · intro i _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [hrew]
    simp only [dotProduct, Matrix.mulVec, toeplitzArc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad, one_mul]
  have hnn : 0 ≤ ∫ θ in (-lam / 2)..(lam / 2), F θ :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => hF_nn θ)
  rw [abs_of_nonneg hnn, ← integral_trig_poly_sq x]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Eventually.of_forall hF_nn) (hF_cont.intervalIntegrable _ _)

lemma opLe_toeplitzArcTrunc {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (R L : ℕ) :
    OpLe (toeplitzArcTrunc lam R L) 10 := by
  have hsymm : (toeplitzArcTrunc lam R L).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, toeplitzArcTrunc, arcTrunc]
    have hna : ((j.val : ℤ) - (i.val : ℤ)).natAbs = ((i.val : ℤ) - (j.val : ℤ)).natAbs := by
      rw [show (j.val : ℤ) - (i.val : ℤ) = -((i.val : ℤ) - (j.val : ℤ)) by ring, Int.natAbs_neg]
    rw [hna, show (j.val : ℤ) - (i.val : ℤ) = -((i.val : ℤ) - (j.val : ℤ)) by ring, arcK_even]
  refine opLe_of_quad_le hsymm (by norm_num) fun x => ?_
  let D : ℝ → ℝ := fun θ =>
    lam + 2 * ∑ r ∈ Finset.Icc 1 R, arcK lam (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * θ)
  have hD_cont : Continuous D := by
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun r _ => ?_))
    exact continuous_const.mul (by fun_prop)
  have hD_bd : ∀ θ : ℝ, |D θ| ≤ 10 := by
    intro θ
    have hrew : 2 * ∑ r ∈ Finset.Icc 1 R, arcK lam (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * θ) =
        (1 / Real.pi) *
          ((∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * (Real.pi * (lam + 2 * θ))) / (r : ℝ)) +
           (∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * (Real.pi * (lam - 2 * θ))) / (r : ℝ))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : (r : ℤ) ≠ 0 := by
        exact_mod_cast (show 0 < r by have := (Finset.mem_Icc.mp hr).1; omega).ne'
      simp only [arcK, hr0, ↓reduceIte, Int.cast_natCast]
      have hprod : 2 * Real.sin (Real.pi * lam * (r : ℝ)) * Real.cos (2 * Real.pi * (r : ℝ) * θ) =
          Real.sin ((r : ℝ) * (Real.pi * (lam + 2 * θ))) +
          Real.sin ((r : ℝ) * (Real.pi * (lam - 2 * θ))) := by
        have ha : (r : ℝ) * (Real.pi * (lam + 2 * θ)) =
            Real.pi * lam * (r : ℝ) + 2 * Real.pi * (r : ℝ) * θ := by ring
        have hb : (r : ℝ) * (Real.pi * (lam - 2 * θ)) =
            Real.pi * lam * (r : ℝ) - 2 * Real.pi * (r : ℝ) * θ := by ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show 0 < r by have := (Finset.mem_Icc.mp hr).1; omega).ne'
      calc 2 * (Real.sin (Real.pi * lam * (r : ℝ)) / (Real.pi * (r : ℝ)) *
              Real.cos (2 * Real.pi * (r : ℝ) * θ))
          = (2 * Real.sin (Real.pi * lam * (r : ℝ)) * Real.cos (2 * Real.pi * (r : ℝ) * θ)) /
              (Real.pi * (r : ℝ)) := by ring
        _ = _ := by rw [hprod]; field_simp
    dsimp only [D]
    rw [hrew]
    have hg1 := gibbs_sin_sum_le (Real.pi * (lam + 2 * θ)) R
    have hg2 := gibbs_sin_sum_le (Real.pi * (lam - 2 * θ)) R
    have hsum_bd : |(1 / Real.pi) *
        ((∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * (Real.pi * (lam + 2 * θ))) / (r : ℝ)) +
         (∑ r ∈ Finset.Icc 1 R, Real.sin ((r : ℝ) * (Real.pi * (lam - 2 * θ))) / (r : ℝ)))| ≤
        2 * (Real.pi + 1) / Real.pi := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
      have := le_trans (abs_add_le _ _) (add_le_add hg1 hg2)
      calc 1 / Real.pi * _ ≤ 1 / Real.pi * (2 * (Real.pi + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ = 2 * (Real.pi + 1) / Real.pi := by ring
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hfrac : 2 * (Real.pi + 1) / Real.pi ≤ 3 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith
    have habs_lam : |lam| ≤ 1 := by rw [abs_of_pos h0]; exact h1.le
    exact le_trans (abs_add_le _ _) (by linarith)
  have hcoeff : ∀ z : ℤ,
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), D θ * Real.cos (2 * Real.pi * (z : ℝ) * θ) =
        arcTrunc lam R z := by
    intro z
    have hexp : ∀ θ : ℝ, D θ * Real.cos (2 * Real.pi * (z : ℝ) * θ) =
        lam * Real.cos (2 * Real.pi * (z : ℝ) * θ) +
        ∑ r ∈ Finset.Icc 1 R, arcK lam (r : ℤ) *
          (Real.cos (2 * Real.pi * (((r : ℤ) + z : ℤ) : ℝ) * θ) +
           Real.cos (2 * Real.pi * (((r : ℤ) - z : ℤ) : ℝ) * θ)) := by
      intro θ
      simp only [D, add_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      have ha : 2 * Real.pi * ((r : ℝ) + (z : ℝ)) * θ =
          2 * Real.pi * (r : ℝ) * θ + 2 * Real.pi * (z : ℝ) * θ := by ring
      have hb : 2 * Real.pi * ((r : ℝ) - (z : ℝ)) * θ =
          2 * Real.pi * (r : ℝ) * θ - 2 * Real.pi * (z : ℝ) * θ := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    simp_rw [hexp]
    have hi1 : IntervalIntegrable (fun θ => lam * Real.cos (2 * Real.pi * (z : ℝ) * θ)) volume (-1 / 2) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : ∀ r ∈ Finset.Icc 1 R, IntervalIntegrable (fun θ => arcK lam (r : ℤ) * (Real.cos (2 * Real.pi * (((r : ℤ) + z : ℤ) : ℝ) * θ) + Real.cos (2 * Real.pi * (((r : ℤ) - z : ℤ) : ℝ) * θ))) volume (-1 / 2) (1 / 2) := fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2' : IntervalIntegrable (fun θ => ∑ r ∈ Finset.Icc 1 R, arcK lam (r : ℤ) * (Real.cos (2 * Real.pi * (((r : ℤ) + z : ℤ) : ℝ) * θ) + Real.cos (2 * Real.pi * (((r : ℤ) - z : ℤ) : ℝ) * θ))) volume (-1 / 2) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2',
      intervalIntegral.integral_const_mul, integral_cos_two_pi_int,
      intervalIntegral.integral_finsetSum hi2]
    have hterm : ∀ r ∈ Finset.Icc 1 R,
        ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), arcK lam (r : ℤ) *
          (Real.cos (2 * Real.pi * (((r : ℤ) + z : ℤ) : ℝ) * θ) +
           Real.cos (2 * Real.pi * (((r : ℤ) - z : ℤ) : ℝ) * θ)) =
          if r = z.natAbs then arcK lam z else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        integral_cos_two_pi_int, integral_cos_two_pi_int]
      by_cases hrz : r = z.natAbs
      · rw [if_pos hrz]
        rcases Int.natAbs_eq z with hz' | hz'
        · have h1 : (r : ℤ) - z = 0 := by omega
          have h2 : (r : ℤ) + z ≠ 0 := by omega
          rw [if_neg h2, if_pos h1, zero_add, mul_one]
          congr 1; omega
        · have h1 : (r : ℤ) + z = 0 := by omega
          have h2 : (r : ℤ) - z ≠ 0 := by omega
          rw [if_pos h1, if_neg h2, add_zero, mul_one,
            show z = -(r : ℤ) by omega, arcK_even]
      · have h1 : (r : ℤ) + z ≠ 0 := by omega
        have h2 : (r : ℤ) - z ≠ 0 := by omega
        simp [hrz, h1, h2]
    rw [Finset.sum_congr rfl hterm]
    unfold arcTrunc
    by_cases hz : z = 0
    · subst hz; simp [arcK]
    · rw [if_neg hz, mul_zero, zero_add]
      have hpos : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz
      by_cases hle : z.natAbs ≤ R
      · simp [hle, Finset.mem_Icc, hpos]
      · simp [hle, Finset.mem_Icc]
  let F : ℝ → ℝ := fun θ =>
    (∑ i : Fin L, x i * Real.cos (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2 +
    (∑ i : Fin L, x i * Real.sin (2 * Real.pi * (i.val : ℝ) * θ)) ^ 2
  have hF_cont : Continuous F := by
    refine Continuous.add (Continuous.pow ?_ 2) (Continuous.pow ?_ 2) <;>
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (by fun_prop)
  have hF_nn : ∀ θ, 0 ≤ F θ := fun θ => by dsimp [F]; positivity
  have hquad : dotProduct x ((toeplitzArcTrunc lam R L).mulVec x) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), D θ * F θ := by
    have hrew : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), D θ * F θ =
        ∑ i : Fin L, ∑ j : Fin L,
          x i * x j * arcTrunc lam R ((i.val : ℤ) - (j.val : ℤ)) := by
      have hexp : ∀ θ, D θ * F θ = ∑ i : Fin L, ∑ j : Fin L,
          (x i * x j) * (D θ * Real.cos (2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ)) : ℝ) * θ)) := by
        intro θ
        simp only [F, trig_poly_sq_identity, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul]
          rw [← hcoeff ((i.val : ℤ) - (j.val : ℤ))]
          congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_; push_cast; rfl
        · intro j _; exact (continuous_const.mul (hD_cont.mul (by fun_prop))).intervalIntegrable _ _
      · intro i _
        exact (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hD_cont.mul (by fun_prop))).intervalIntegrable _ _
    rw [hrew]
    simp only [dotProduct, Matrix.mulVec, toeplitzArcTrunc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad, ← integral_trig_poly_sq x, ← intervalIntegral.integral_const_mul]
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hD_cont.mul hF_cont).abs.intervalIntegrable _ _)
    ((continuous_const.mul hF_cont).intervalIntegrable _ _) fun θ _ => ?_
  rw [abs_mul, abs_of_nonneg (hF_nn θ)]
  exact mul_le_mul_of_nonneg_right (hD_bd θ) (hF_nn θ)

lemma frobSq_toeplitzArc_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (L : ℕ) :
    frobSq (toeplitzArc lam L) ≤ 5 * (L : ℝ) := by
  unfold frobSq toeplitzArc
  calc ∑ i : Fin L, ∑ j : Fin L, (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2
      ≤ ∑ _i : Fin L, (5 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsplit : ∑ j : Fin L, (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2 =
            (arcK lam 0) ^ 2 +
            (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val),
              (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val < j.val),
              (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2) := by
          have h1 : (arcK lam 0) ^ 2 =
              ∑ j ∈ ({i} : Finset (Fin L)), (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2 := by simp
          rw [h1, ← Finset.sum_union, ← Finset.sum_union]
          · congr 1; ext j
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              true_and]
            refine ⟨fun _ => ?_, fun _ => trivial⟩
            rcases lt_trichotomy j.val i.val with h | h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (Fin.ext h))
            · exact Or.inr h
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hj1 hj2
            rcases hj1 with rfl | hj1 <;> omega
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_singleton, Finset.mem_filter] at hj1 hj2
            subst hj1; omega
        have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val),
            (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2 ≤ 2 := by
          refine le_trans ?_ (sum_inv_sq_le_two L)
          refine finset_sum_le_of_inj (fun j : Fin L => i.val - j.val) ?_ ?_ (fun _ _ _ => by positivity) ?_
          · intro j hj
            have hlt : j.val < i.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by dsimp only; omega))
          · intro j₁ hj₁ j₂ hj₂ _
            have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
            have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
            exact Fin.ext (by dsimp only at *; omega)
          · intro j hj
            have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
            have hz : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by omega
            have hab := abs_arcK_le_inv (lam := lam) ((i.val : ℤ) - (j.val : ℤ)) hz
            have hval : |(((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ)| = ((i.val - j.val : ℕ) : ℝ) := by
              have : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) = ((i.val - j.val : ℕ) : ℝ) := by push_cast [hlt.le]; rfl
              rw [this]; exact abs_of_nonneg (Nat.cast_nonneg _)
            rw [hval] at hab
            have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
            have hrp : (0 : ℝ) < (i.val - j.val : ℕ) := by
              exact Nat.cast_pos.mpr (by omega)
            have hab' : |arcK lam ((i.val : ℤ) - (j.val : ℤ))| ≤ 1 / ((i.val - j.val : ℕ) : ℝ) :=
              le_trans hab (one_div_le_one_div_of_le hrp (by nlinarith))
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hab' 2) (by ring_nf; exact le_rfl)
        have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val < j.val),
            (arcK lam ((i.val : ℤ) - (j.val : ℤ))) ^ 2 ≤ 2 := by
          refine le_trans ?_ (sum_inv_sq_le_two L)
          refine finset_sum_le_of_inj (fun j : Fin L => j.val - i.val) ?_ ?_ (fun _ _ _ => by positivity) ?_
          · intro j hj
            have hlt : i.val < j.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by dsimp only; omega))
          · intro j₁ hj₁ j₂ hj₂ _
            have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
            have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
            exact Fin.ext (by dsimp only at *; omega)
          · intro j hj
            have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
            have hz : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by omega
            have hab := abs_arcK_le_inv (lam := lam) ((j.val : ℤ) - (i.val : ℤ)) hz
            have hval : |(((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ)| = ((j.val - i.val : ℕ) : ℝ) := by
              have : (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) = ((j.val - i.val : ℕ) : ℝ) := by push_cast [hlt.le]; rfl
              rw [this]; exact abs_of_nonneg (Nat.cast_nonneg _)
            rw [hval] at hab
            have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
            have hrp : (0 : ℝ) < (j.val - i.val : ℕ) := Nat.cast_pos.mpr (by omega)
            have hab' : |arcK lam ((i.val : ℤ) - (j.val : ℤ))| ≤ 1 / ((j.val - i.val : ℕ) : ℝ) := by
              rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val : ℤ) - (i.val : ℤ)) by ring, arcK_even]
              exact le_trans hab (one_div_le_one_div_of_le hrp (by nlinarith))
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hab' 2) (by ring_nf; exact le_rfl)
        have h0' : (arcK lam 0) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_arcK_le_one h0 h1 0)
        linarith
    _ = 5 * (L : ℝ) := by simp [mul_comm]

lemma frobSq_toeplitzArcTrunc_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (R L : ℕ) :
    frobSq (toeplitzArcTrunc lam R L) ≤ 5 * (L : ℝ) := by
  refine le_trans ?_ (frobSq_toeplitzArc_le h0 h1 L)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [toeplitzArcTrunc, toeplitzArc, arcTrunc]
  split_ifs; exact le_rfl; simpa using sq_nonneg _

lemma frobSq_toeplitzArc_sub_trunc_le (lam : ℝ) {R : ℕ} (hR : 1 ≤ R) (L : ℕ) :
    frobSq (toeplitzArc lam L - toeplitzArcTrunc lam R L) ≤ 2 * (L : ℝ) / (R : ℝ) := by
  unfold frobSq
  calc ∑ i : Fin L, ∑ j : Fin L,
        ((toeplitzArc lam L - toeplitzArcTrunc lam R L) i j) ^ 2
      ≤ ∑ _i : Fin L, (2 / (R : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hentry : ∀ j : Fin L,
            ((toeplitzArc lam L - toeplitzArcTrunc lam R L) i j) ^ 2 ≤
              if R < ((i.val : ℤ) - (j.val : ℤ)).natAbs then
                1 / ((((i.val : ℤ) - (j.val : ℤ)).natAbs : ℝ) ^ 2)
              else 0 := by
          intro j
          simp only [Matrix.sub_apply, toeplitzArc, toeplitzArcTrunc, arcTrunc]
          by_cases hle : ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ R
          · have hng : ¬ R < ((i.val : ℤ) - (j.val : ℤ)).natAbs := by omega
            simp [hle, hng]
          · have hgt : R < ((i.val : ℤ) - (j.val : ℤ)).natAbs := by omega
            simp only [hle, ↓reduceIte, sub_zero, hgt]
            have hz : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by omega
            have hab := abs_arcK_le_inv (lam := lam) ((i.val : ℤ) - (j.val : ℤ)) hz
            have hna : |(((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ)| =
                (((i.val : ℤ) - (j.val : ℤ)).natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hna] at hab
            have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
            have hrp : (0 : ℝ) < ((i.val : ℤ) - (j.val : ℤ)).natAbs :=
              Nat.cast_pos.mpr (by omega)
            have hab' : |arcK lam ((i.val : ℤ) - (j.val : ℤ))| ≤
                1 / (((i.val : ℤ) - (j.val : ℤ)).natAbs : ℝ) :=
              le_trans hab (one_div_le_one_div_of_le hrp (by nlinarith))
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hab' 2) (by ring_nf; exact le_rfl)
        refine le_trans (Finset.sum_le_sum fun j _ => hentry j) ?_
        have hsplit : ∑ j : Fin L,
            (if R < ((i.val : ℤ) - (j.val : ℤ)).natAbs then
              (1 : ℝ) / ((((i.val : ℤ) - (j.val : ℤ)).natAbs : ℝ) ^ 2) else 0) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val + R < i.val),
              (1 : ℝ) / (((i.val - j.val : ℕ) : ℝ) ^ 2)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val + R < j.val),
              (1 : ℝ) / (((j.val - i.val : ℕ) : ℝ) ^ 2)) := by
          rw [← Finset.sum_filter]
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin L => j.val + R < i.val))
              (Finset.univ.filter (fun j : Fin L => i.val + R < j.val)) := by
            rw [Finset.disjoint_left]; intro j h1' h2'
            simp only [Finset.mem_filter] at h1' h2'; omega
          have hunion : Finset.univ.filter
              (fun j : Fin L => R < ((i.val : ℤ) - (j.val : ℤ)).natAbs) =
              Finset.univ.filter (fun j : Fin L => j.val + R < i.val) ∪
              Finset.univ.filter (fun j : Fin L => i.val + R < j.val) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            have := (Finset.mem_filter.mp hj).2
            congr 3; omega
          · refine Finset.sum_congr rfl fun j hj => ?_
            have := (Finset.mem_filter.mp hj).2
            congr 3; omega
        rw [hsplit]
        have hl : ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val + R < i.val),
            (1 : ℝ) / (((i.val - j.val : ℕ) : ℝ) ^ 2) ≤ 1 / (R : ℝ) := by
          refine le_trans ?_ (sum_inv_sq_tail_le R L hR)
          refine finset_sum_le_of_inj (fun j : Fin L => i.val - j.val) ?_ ?_ (fun _ _ _ => by positivity) (fun _ _ => le_rfl)
          · intro j hj; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by dsimp only; omega))
          · intro j₁ hj₁ j₂ hj₂ _
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
            exact Fin.ext (by dsimp only at *; omega)
        have hr : ∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val + R < j.val),
            (1 : ℝ) / (((j.val - i.val : ℕ) : ℝ) ^ 2) ≤ 1 / (R : ℝ) := by
          refine le_trans ?_ (sum_inv_sq_tail_le R L hR)
          refine finset_sum_le_of_inj (fun j : Fin L => j.val - i.val) ?_ ?_ (fun _ _ _ => by positivity) (fun _ _ => le_rfl)
          · intro j hj; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by dsimp only; omega))
          · intro j₁ hj₁ j₂ hj₂ _
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
            exact Fin.ext (by dsimp only at *; omega)
        have : 1 / (R : ℝ) + 1 / (R : ℝ) = 2 / (R : ℝ) := by ring
        linarith
    _ = 2 * (L : ℝ) / (R : ℝ) := by simp; ring


def TwoRegular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 2

lemma degree_eq_two {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : TwoRegular G) (v : Fin n) : (G.neighborFinset v).card = 2 := by
  have := hG v
  rwa [← G.coe_neighborFinset v, Set.ncard_coe_finset] at this

/-! ### Section 4: Cycle decomposition of 2-regular graphs -/

structure CyclePiece (n : ℕ) where
  len : ℕ
  hlen : 3 ≤ len
  emb : Fin len ↪ Fin n

def CyclePiece.IsCycleOf {n : ℕ} (G : SimpleGraph (Fin n)) (c : CyclePiece n) : Prop :=
  ∀ (u : Fin c.len) (w : Fin n),
    G.Adj (c.emb u) w ↔
      w = c.emb ⟨(u.val + 1) % c.len, Nat.mod_lt _ (by have := c.hlen; omega)⟩ ∨
      w = c.emb ⟨(u.val + c.len - 1) % c.len, Nat.mod_lt _ (by have := c.hlen; omega)⟩

def CyclePiece.verts {n : ℕ} (c : CyclePiece n) : Finset (Fin n) :=
  Finset.univ.map c.emb

lemma CyclePiece.card_verts {n : ℕ} (c : CyclePiece n) : c.verts.card = c.len := by
  simp [CyclePiece.verts]

lemma extract_one_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (hG : TwoRegular G)
    {S : Finset (Fin n)} (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (v₀ : Fin n)
    (hv₀ : v₀ ∈ S) :
    ∃ c : CyclePiece n, c.IsCycleOf G ∧ c.verts ⊆ S ∧ v₀ ∈ c.verts := by
  classical
  have hpair : ∀ u : Fin n, ∀ x : Fin n, G.Adj u x →
      ∃ y : Fin n, y ≠ x ∧ ∀ w : Fin n, G.Adj u w ↔ w = x ∨ w = y := by
    intro u x hux
    have hcard := degree_eq_two hG u
    rw [Finset.card_eq_two] at hcard
    obtain ⟨a, b, hab, heq⟩ := hcard
    have hx : x ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hux
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨b, hab.symm, fun w => ?_⟩
      rw [← G.mem_neighborFinset u w, heq, Finset.mem_insert, Finset.mem_singleton]
    · refine ⟨a, hab, fun w => ?_⟩
      rw [← G.mem_neighborFinset u w, heq, Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hv₀_deg := degree_eq_two hG v₀
  obtain ⟨v₁, hv₁_mem⟩ : (G.neighborFinset v₀).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hadj01 : G.Adj v₀ v₁ := (G.mem_neighborFinset _ _).mp hv₁_mem
  let step : Fin n × Fin n → Fin n × Fin n := fun p =>
    if h : G.Adj p.2 p.1 then (p.2, Classical.choose (hpair p.2 p.1 h)) else p
  let state : ℕ → Fin n × Fin n := fun k => step^[k] (v₀, v₁)
  have hstate : ∀ k, G.Adj (state k).1 (state k).2 := by
    intro k
    induction k with
    | zero => exact hadj01
    | succ k ih =>
      have hst : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k (v₀, v₁)
      rw [hst]
      have hsym : G.Adj (state k).2 (state k).1 := SimpleGraph.adj_symm G ih
      simp only [step, dif_pos hsym]
      have hspec := Classical.choose_spec (hpair (state k).2 (state k).1 hsym)
      exact (hspec.2 _).mpr (Or.inr rfl)
  let seq : ℕ → Fin n := fun k => (state k).1
  have hseq_succ : ∀ k, (state k).2 = seq (k + 1) := by
    intro k
    have hst : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k (v₀, v₁)
    have hsym : G.Adj (state k).2 (state k).1 := SimpleGraph.adj_symm G (hstate k)
    simp only [seq, hst, step, dif_pos hsym]
  have hseq_adj : ∀ k, G.Adj (seq k) (seq (k + 1)) := by
    intro k; rw [← hseq_succ k]; exact hstate k
  have hseq_ne : ∀ k, seq (k + 2) ≠ seq k := by
    intro k
    have hst : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k (v₀, v₁)
    have hsym : G.Adj (state k).2 (state k).1 := SimpleGraph.adj_symm G (hstate k)
    have h2 : seq (k + 2) = Classical.choose (hpair (state k).2 (state k).1 hsym) := by
      rw [← hseq_succ (k + 1), hst]; simp [step, dif_pos hsym]
    rw [h2]
    exact (Classical.choose_spec (hpair (state k).2 (state k).1 hsym)).1
  have hseq_nbhd : ∀ k w, G.Adj (seq (k + 1)) w ↔ w = seq k ∨ w = seq (k + 2) := by
    intro k w
    have hst : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k (v₀, v₁)
    have hsym : G.Adj (state k).2 (state k).1 := SimpleGraph.adj_symm G (hstate k)
    have h2 : seq (k + 2) = Classical.choose (hpair (state k).2 (state k).1 hsym) := by
      rw [← hseq_succ (k + 1), hst]; simp [step, dif_pos hsym]
    rw [← hseq_succ k, h2]
    exact (Classical.choose_spec (hpair (state k).2 (state k).1 hsym)).2 w
  have hex_rep : ∃ m : ℕ, ∃ i < m, seq i = seq m := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun k : Fin (n + 1) => seq k.val) := by
      intro a b hab
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact absurd hab (hall b.val a.val h)
      · exact Fin.ext h
      · exact absurd hab.symm (hall a.val b.val h)
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  let m := Nat.find hex_rep
  have hm_spec : ∃ i < m, seq i = seq m := Nat.find_spec hex_rep
  have hm_min : ∀ k < m, ∀ i < k, seq i ≠ seq k := by
    intro k hk i hi heq
    exact Nat.find_min hex_rep hk ⟨i, hi, heq⟩
  obtain ⟨i, him, hi_eq⟩ := hm_spec
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with hm0 | hm1 | hm2
    · omega
    · have hi0' : i = 0 := by omega
      rw [hi0', hm1] at hi_eq
      exact G.ne_of_adj (hseq_adj 0) hi_eq
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with hi0' | hi1'
      · rw [hi0', hm2] at hi_eq; exact hseq_ne 0 hi_eq.symm
      · rw [hi1', hm2] at hi_eq; exact G.ne_of_adj (hseq_adj 1) hi_eq
  have hi0 : i = 0 := by
    by_contra hne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hadj : G.Adj (seq (j + 1)) (seq m') := by
      rw [hi_eq, hm']; exact SimpleGraph.adj_symm G (hseq_adj m')
    rw [hseq_nbhd j] at hadj
    rcases hadj with h1 | h2
    · exact hm_min m' (by omega) j (by omega) h1.symm
    · rcases lt_trichotomy (j + 2) m' with hlt | heq | hgt
      · exact hm_min m' (by omega) (j + 2) hlt h2.symm
      · subst heq; exact hseq_ne (j + 1) (by rw [← hm', hi_eq])
      · have : m' = j + 1 := by omega
        rw [this] at h2; exact G.ne_of_adj (hseq_adj (j + 1)) h2
  subst hi0
  have hnbhd0 : ∀ w, G.Adj (seq 0) w ↔ w = seq (m - 1) ∨ w = seq 1 := by
    intro w
    have h1 : G.Adj (seq 0) (seq (m - 1)) := by
      rw [hi_eq]
      have := SimpleGraph.adj_symm G (hseq_adj (m - 1))
      rwa [show m - 1 + 1 = m by omega] at this
    have h2 : G.Adj (seq 0) (seq 1) := hseq_adj 0
    have hne1 : seq 1 ≠ seq (m - 1) := hm_min (m - 1) (by omega) 1 (by omega)
    obtain ⟨y, hy_ne, hy_iff⟩ := hpair (seq 0) (seq (m - 1)) h1
    have : seq 1 = y := ((hy_iff (seq 1)).mp h2).resolve_left hne1
    subst this
    exact hy_iff w
  have hinj : Function.Injective (fun u : Fin m => seq u.val) := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd hab (hm_min b.val b.isLt a.val h)
    · exact Fin.ext h
    · exact absurd hab.symm (hm_min a.val a.isLt b.val h)
  have hseq_S : ∀ k, seq k ∈ S := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih => exact hclosed _ ih _ (hseq_adj k)
  let c : CyclePiece n := ⟨m, hm3, ⟨fun u => seq u.val, hinj⟩⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u w
    change G.Adj (seq u.val) w ↔ w = seq ((u.val + 1) % m) ∨ w = seq ((u.val + m - 1) % m)
    rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
    · rw [hu0, hnbhd0, or_comm]
      simp only [zero_add, Nat.mod_eq_of_lt (show 1 < m by omega),
        Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hupos.ne'
      rw [hk, hseq_nbhd k, or_comm]
      have hult : u.val < m := u.isLt
      have hprev : (k + 1 + m - 1) % m = k := by
        rw [show k + 1 + m - 1 = k + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      by_cases hlast : k + 2 = m
      · rw [show k + 1 + 1 = m by omega, Nat.mod_self, hi_eq, ← hlast]
      · rw [show k + 1 + 1 = k + 2 by omega,
          Nat.mod_eq_of_lt (by omega)]
  · intro w hw
    simp only [CyclePiece.verts, Finset.mem_map, Finset.mem_univ, true_and] at hw
    obtain ⟨u, rfl⟩ := hw
    exact hseq_S u.val
  · simp only [CyclePiece.verts, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨⟨0, by omega⟩, rfl⟩

lemma cycle_decomp_aux {n : ℕ} (G : SimpleGraph (Fin n)) (hG : TwoRegular G) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      (∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) →
      ∃ cs : List (CyclePiece n),
        (∀ c ∈ cs, c.IsCycleOf G) ∧
        cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) ∧
        ∀ v : Fin n, v ∈ S ↔ ∃ c ∈ cs, v ∈ c.verts := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hclosed
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
    · obtain ⟨c, hc_cyc, hc_sub, hv₀_c⟩ := extract_one_cycle G hG hclosed v₀ hv₀
      let S' := S \ c.verts
      have hcard' : S'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hc_sub ⟨v₀, hv₀_c⟩)
      have hclosed' : ∀ u ∈ S', ∀ v, G.Adj u v → v ∈ S' := by
        intro u hu v huv
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨hclosed u hu.1 v huv, fun hvc => hu.2 ?_⟩
        simp only [CyclePiece.verts, Finset.mem_map, Finset.mem_univ, true_and] at hvc ⊢
        obtain ⟨idx, rfl⟩ := hvc
        rcases (hc_cyc idx u).mp (SimpleGraph.adj_symm G huv) with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨cs, hcs_cyc, hcs_pw, hcs_mem⟩ := ih S'.card hcard' S' rfl hclosed'
      refine ⟨c :: cs, ?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hc_cyc
        · exact hcs_cyc c' hc'
      · refine List.Pairwise.cons ?_ hcs_pw
        intro c' hc'
        rw [Finset.disjoint_left]
        intro v hvc hvc'
        have hvS' : v ∈ S' := (hcs_mem v).mpr ⟨c', hc', hvc'⟩
        exact (Finset.mem_sdiff.mp hvS').2 hvc
      · intro v
        simp only [List.mem_cons, exists_eq_or_imp, ← hcs_mem v, S', Finset.mem_sdiff]
        by_cases hvc : v ∈ c.verts
        · simp [hvc, hc_sub hvc]
        · simp [hvc]

lemma cycle_decomp {n : ℕ} (G : SimpleGraph (Fin n)) (hG : TwoRegular G) :
    ∃ cs : List (CyclePiece n),
      (∀ c ∈ cs, c.IsCycleOf G) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) ∧
      ∀ v : Fin n, ∃ c ∈ cs, v ∈ c.verts := by
  obtain ⟨cs, h1, h2, h3⟩ := cycle_decomp_aux G hG (Finset.univ : Finset (Fin n)).card
    Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨cs, h1, h2, fun v => (h3 v).mp (Finset.mem_univ v)⟩

lemma cycle_decomp_sum_len {n : ℕ} {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ v : Fin n, ∃ c ∈ cs, v ∈ c.verts) :
    (cs.map CyclePiece.len).sum = n := by
  suffices ∀ (l : List (CyclePiece n)),
      l.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) →
      (l.map CyclePiece.len).sum = (l.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅).card by
    rw [this cs hpw]
    have huniv : cs.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅ = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      obtain ⟨c, hc, hv⟩ := hcov v
      clear hpw hcov this
      induction cs with
      | nil => cases hc
      | cons hd tl ih =>
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Finset.mem_union_left _ hv
        · exact Finset.mem_union_right _ (ih hc)
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  intro l hl
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have hdisj : Disjoint hd.verts (tl.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅) := by
      have h1 := hl.1
      clear hl ih
      induction tl with
      | nil => simp
      | cons a t iht =>
        simp only [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨h1 a List.mem_cons_self, iht (fun x hx => h1 x (List.mem_cons_of_mem _ hx))⟩
    rw [Finset.card_union_of_disjoint hdisj, hd.card_verts, ih hl.2]

lemma cycle_unique_of_decomp {n : ℕ} {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    {c₁ c₂ : CyclePiece n} (h1 : c₁ ∈ cs) (h2 : c₂ ∈ cs) {v : Fin n}
    (hv1 : v ∈ c₁.verts) (hv2 : v ∈ c₂.verts) : c₁ = c₂ := by
  induction cs with
  | nil => cases h1
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd hv2 (Finset.disjoint_left.mp (hpw.1 c₂ h2') hv1)
    · exact absurd hv1 (Finset.disjoint_left.mp (hpw.1 c₁ h1') hv2)
    · exact ih hpw.2 h1' h2'

lemma cycle_verts_eq_of_isCycle {n : ℕ} {G : SimpleGraph (Fin n)} {c₁ c₂ : CyclePiece n}
    (h1 : c₁.IsCycleOf G) (h2 : c₂.IsCycleOf G) {v : Fin n}
    (hv1 : v ∈ c₁.verts) (hv2 : v ∈ c₂.verts) : c₁.verts = c₂.verts := by
  have hsub : ∀ {a b : CyclePiece n}, a.IsCycleOf G → b.IsCycleOf G →
      v ∈ a.verts → v ∈ b.verts → a.verts ⊆ b.verts := by
    intro a b ha hb hva hvb w hwa
    simp only [CyclePiece.verts, Finset.mem_map, Finset.mem_univ, true_and] at hva hwa
    obtain ⟨u₀, rfl⟩ := hva
    obtain ⟨u₁, rfl⟩ := hwa
    have hstep : ∀ d : ℕ, a.emb ⟨(u₀.val + d) % a.len,
        Nat.mod_lt _ (by have := a.hlen; omega)⟩ ∈ b.verts := by
      intro d
      induction d with
      | zero =>
        simpa [Nat.mod_eq_of_lt u₀.isLt] using hvb
      | succ d ih =>
        let cur : Fin a.len := ⟨(u₀.val + d) % a.len, Nat.mod_lt _ (by have := a.hlen; omega)⟩
        let nxt : Fin a.len := ⟨(u₀.val + (d + 1)) % a.len, Nat.mod_lt _ (by have := a.hlen; omega)⟩
        have hadj : G.Adj (a.emb cur) (a.emb nxt) := by
          rw [ha cur (a.emb nxt)]; left; congr 1; apply Fin.ext
          simp [cur, nxt, ← Nat.add_assoc, Nat.add_mod]
        simp only [CyclePiece.verts, Finset.mem_map, Finset.mem_univ, true_and] at ih ⊢
        obtain ⟨bu, hbu⟩ := ih
        rw [← hbu] at hadj
        have hcases := (hb bu (a.emb nxt)).mp hadj
        rcases hcases with h | h
        · exact ⟨_, Eq.symm h⟩
        · exact ⟨_, Eq.symm h⟩
    have := hstep (u₁.val + a.len - u₀.val)
    have hu0lt := u₀.isLt
    have hmod : (u₀.val + (u₁.val + a.len - u₀.val)) % a.len = u₁.val := by
      rw [show u₀.val + (u₁.val + a.len - u₀.val) = u₁.val + a.len by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt u₁.isLt]
    simpa [hmod] using this
  exact Finset.Subset.antisymm (hsub h1 h2 hv1 hv2) (hsub h2 h1 hv2 hv1)

/-! ### Section 5: Counting 2-regular graphs, short cycles, and cycle number -/

noncomputable def graphsFinset (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  letI := Fintype.ofFinite (SimpleGraph (Fin n))
  exact Finset.univ.filter (fun G : SimpleGraph (Fin n) => TwoRegular G)

def stdCycleGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj i j := (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by
    rcases h with h | h <;> {
      by_cases hlast : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at h; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at h; omega }⟩

lemma stdCycleGraph_twoRegular {n : ℕ} (hn : 3 ≤ n) : TwoRegular (stdCycleGraph n hn) := by
  intro v
  let a : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let b : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp only [a, b] at hv
    have h1 : ((v.val + 1) % n + 1) % n = ((v.val + n - 1) % n + 1) % n := by rw [hv]
    have hr : ((v.val + n - 1) % n + 1) % n = v.val := by
      rw [Nat.mod_add_mod, show v.val + n - 1 + 1 = v.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have hl : ((v.val + 1) % n + 1) % n = (v.val + 2) % n := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hl, hr] at h1
    by_cases hc : v.val + 2 < n
    · rw [Nat.mod_eq_of_lt hc] at h1; omega
    · have : (v.val + 2) % n = v.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1; omega
  have hset : (stdCycleGraph n hn).neighborSet v = {a, b} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, stdCycleGraph, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h.symm
      · right; apply Fin.ext
        change w.val = (v.val + n - 1) % n
        rw [← h]
        by_cases hw : w.val + 1 < n
        · rw [Nat.mod_eq_of_lt hw, show w.val + 1 + n - 1 = w.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
        · have hwn : w.val + 1 = n := by omega
          rw [hwn, Nat.mod_self, zero_add, show n - 1 = w.val by omega, Nat.mod_eq_of_lt w.isLt]
    · rintro (rfl | rfl)
      · left; rfl
      · right
        simp only [b]
        rw [Nat.mod_add_mod, show v.val + n - 1 + 1 = v.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  rw [hset, Set.ncard_pair hab]

lemma graphsFinset_card_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (graphsFinset n).card := by
  classical
  refine Finset.card_pos.mpr ⟨stdCycleGraph n hn, ?_⟩
  simp [graphsFinset, stdCycleGraph_twoRegular hn]

def subdivideGraph {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    SimpleGraph (Fin (n + 1)) where
  Adj x y :=
    if hx : x.val < n then
      if hy : y.val < n then
        G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ ∧
          ¬((⟨x.val, hx⟩ = u ∧ ⟨y.val, hy⟩ = v) ∨ (⟨x.val, hx⟩ = v ∧ ⟨y.val, hy⟩ = u))
      else ⟨x.val, hx⟩ = u ∨ ⟨x.val, hx⟩ = v
    else
      if hy : y.val < n then ⟨y.val, hy⟩ = u ∨ ⟨y.val, hy⟩ = v else False
  symm := ⟨fun x y h => by
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [dif_pos hx, dif_pos hy] at h ⊢; exact ⟨SimpleGraph.adj_symm G h.1, by tauto⟩
    · simp only [dif_pos hx, dif_neg hy] at h ⊢; exact h
    · simp only [dif_neg hx, dif_pos hy] at h ⊢; exact h
    · simp only [dif_neg hx, dif_neg hy] at h⟩
  loopless := ⟨fun x h => by
    by_cases hx : x.val < n
    · simp only [dif_pos hx] at h; exact G.loopless.irrefl _ h.1
    · simp only [dif_neg hx] at h⟩

lemma subdivideGraph_twoRegular {n : ℕ} {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    {u v : Fin n} (huv : G.Adj u v) : TwoRegular (subdivideGraph G u v) := by
  have hne : u ≠ v := G.ne_of_adj huv
  intro x
  by_cases hx : x.val < n
  · let x₀ : Fin n := ⟨x.val, hx⟩
    by_cases hxu : x₀ = u
    · have hset : (subdivideGraph G u v).neighborSet x =
          insert (Fin.last n) ((Fin.castSucc '' (G.neighborSet u \ {v}))) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, subdivideGraph, Set.mem_insert_iff,
          Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        rw [dif_pos hx]
        change (if hy : y.val < n then G.Adj x₀ ⟨y.val, hy⟩ ∧
            ¬((x₀ = u ∧ ⟨y.val, hy⟩ = v) ∨ (x₀ = v ∧ ⟨y.val, hy⟩ = u))
          else x₀ = u ∨ x₀ = v) ↔ _
        rw [hxu]
        by_cases hy : y.val < n
        · rw [dif_pos hy]
          have hyl : y ≠ Fin.last n := fun h => by simp [h] at hy
          simp only [hyl, false_or]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨y.val, hy⟩, ⟨h1, fun h => h2 (Or.inl ⟨trivial, h⟩)⟩, Fin.ext rfl⟩
          · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
            exact ⟨h1, by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h2 h; exact hne h⟩
        · rw [dif_neg hy]
          have hyl : y = Fin.last n := Fin.ext (by simp; omega)
          simp [hyl]
      have hdiff_card : (G.neighborSet u \ {v}).ncard = 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem (show v ∈ G.neighborSet u from huv), hG u]
      have hnotmem : Fin.last n ∉ Fin.castSucc '' (G.neighborSet u \ {v}) := by
        rintro ⟨z, _, hz⟩
        have := congrArg Fin.val hz; simp at this; omega
      rw [hset, Set.ncard_insert_of_notMem hnotmem,
        Set.ncard_image_of_injective _ (Fin.castSucc_injective n), hdiff_card]
    · by_cases hxv : x₀ = v
      · have hset : (subdivideGraph G u v).neighborSet x =
            insert (Fin.last n) ((Fin.castSucc '' (G.neighborSet v \ {u}))) := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, subdivideGraph, Set.mem_insert_iff,
            Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          rw [dif_pos hx]
          change (if hy : y.val < n then G.Adj x₀ ⟨y.val, hy⟩ ∧
              ¬((x₀ = u ∧ ⟨y.val, hy⟩ = v) ∨ (x₀ = v ∧ ⟨y.val, hy⟩ = u))
            else x₀ = u ∨ x₀ = v) ↔ _
          rw [hxv]
          by_cases hy : y.val < n
          · rw [dif_pos hy]
            have hyl : y ≠ Fin.last n := fun h => by simp [h] at hy
            simp only [hyl, false_or]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨⟨y.val, hy⟩, ⟨h1, fun h => h2 (Or.inr ⟨trivial, h⟩)⟩, Fin.ext rfl⟩
            · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
              exact ⟨h1, by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hne h.symm; exact h2 h⟩
          · rw [dif_neg hy]
            have hyl : y = Fin.last n := Fin.ext (by simp; omega)
            simp [hyl]
        have hdiff_card : (G.neighborSet v \ {u}).ncard = 1 := by
          rw [Set.ncard_sdiff_singleton_of_mem (show u ∈ G.neighborSet v from SimpleGraph.adj_symm G huv), hG v]
        have hnotmem : Fin.last n ∉ Fin.castSucc '' (G.neighborSet v \ {u}) := by
          rintro ⟨z, _, hz⟩; have := congrArg Fin.val hz; simp at this; omega
        rw [hset, Set.ncard_insert_of_notMem hnotmem,
          Set.ncard_image_of_injective _ (Fin.castSucc_injective n), hdiff_card]
      · have hset : (subdivideGraph G u v).neighborSet x = Fin.castSucc '' G.neighborSet x₀ := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, subdivideGraph, Set.mem_image]
          rw [dif_pos hx]
          change (if hy : y.val < n then G.Adj x₀ ⟨y.val, hy⟩ ∧
              ¬((x₀ = u ∧ ⟨y.val, hy⟩ = v) ∨ (x₀ = v ∧ ⟨y.val, hy⟩ = u))
            else x₀ = u ∨ x₀ = v) ↔ _
          by_cases hy : y.val < n
          · rw [dif_pos hy]
            simp only [hxu, hxv, false_and, or_self, not_false_eq_true, and_true]
            exact ⟨fun h => ⟨⟨y.val, hy⟩, h, Fin.ext rfl⟩, fun ⟨z, h, hz⟩ => by subst hz; exact h⟩
          · rw [dif_neg hy]
            simp only [hxu, hxv, or_self, false_iff]
            rintro ⟨z, _, rfl⟩; exact hy z.isLt
        rw [hset, Set.ncard_image_of_injective _ (Fin.castSucc_injective n), hG x₀]
  · have hset : (subdivideGraph G u v).neighborSet x = {u.castSucc, v.castSucc} := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, subdivideGraph,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [dif_neg hx]
      by_cases hy : y.val < n
      · rw [dif_pos hy]
        constructor
        · rintro (h | h)
          · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
          · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
        · rintro (rfl | rfl)
          · exact Or.inl (Fin.ext rfl)
          · exact Or.inr (Fin.ext rfl)
      · rw [dif_neg hy]
        simp only [false_iff, not_or]
        exact ⟨fun h => hy (h ▸ u.isLt), fun h => hy (h ▸ v.isLt)⟩
    rw [hset, Set.ncard_pair (fun h => hne (Fin.castSucc_injective n h))]

lemma graphsFinset_step (n : ℕ) :
    n * (graphsFinset n).card ≤ (graphsFinset (n + 1)).card := by
  classical
  have hdouble : 2 * (n * (graphsFinset n).card) ≤ 2 * (graphsFinset (n + 1)).card := by
    let pairs : Finset (SimpleGraph (Fin n) × Fin n × Fin n) :=
      (graphsFinset n).biUnion fun G =>
        (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).map
          ⟨fun p => (G, p), fun _ _ h => (Prod.mk.inj h).2⟩
    have hpairs_card : pairs.card = 2 * n * (graphsFinset n).card := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ G ∈ graphsFinset n,
            ((Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).map
              ⟨fun p => (G, p), fun _ _ h => (Prod.mk.inj h).2⟩).card = 2 * n := by
          intro G hG
          have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
          rw [Finset.card_map]
          have : (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
              ∑ u : Fin n, (G.neighborFinset u).card := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
          rw [this]
          simp [degree_eq_two hGr, mul_comm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
      · intro G₁ _ G₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1
        obtain ⟨_, _, h⟩ := hx2
        exact hne (Prod.mk.inj h).1.symm
    let target : Finset (SimpleGraph (Fin (n + 1)) × Bool) :=
      (graphsFinset (n + 1)) ×ˢ Finset.univ
    have htarget_card : target.card = 2 * (graphsFinset (n + 1)).card := by
      simp [target, mul_comm]
    rw [show 2 * (n * (graphsFinset n).card) = pairs.card by rw [hpairs_card]; ring,
      ← htarget_card]
    let f : SimpleGraph (Fin n) × Fin n × Fin n → SimpleGraph (Fin (n + 1)) × Bool :=
      fun t => (subdivideGraph t.1 t.2.1 t.2.2, decide (t.2.1.val < t.2.2.val))
    have hmem_unpack : ∀ {G u v}, (G, u, v) ∈ pairs → G ∈ graphsFinset n ∧ G.Adj u v := by
      intro G u v hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨G', hG', hm⟩ := hm
      rw [Finset.mem_map] at hm
      obtain ⟨⟨u', v'⟩, hadj, heq⟩ := hm
      have hadj' : G'.Adj u' v' := (Finset.mem_filter.mp hadj).2
      rcases Prod.mk.inj heq with ⟨rfl, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨hG', hadj'⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨G, u, v⟩ hmem
      obtain ⟨hG', hadj⟩ := hmem_unpack (Finset.mem_coe.mp hmem)
      have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG'; exact hG'.2
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact subdivideGraph_twoRegular hGr hadj
    · rintro ⟨G₁, u₁, v₁⟩ h1 ⟨G₂, u₂, v₂⟩ h2 hfeq
      have hadj1 := (hmem_unpack (Finset.mem_coe.mp h1)).2
      have hadj2 := (hmem_unpack (Finset.mem_coe.mp h2)).2
      rcases Prod.mk.inj hfeq with ⟨hGeq, hbeq⟩
      have hpair_eq : ({u₁, v₁} : Set (Fin n)) = {u₂, v₂} := by
        ext w
        have := congrArg (fun H : SimpleGraph (Fin (n + 1)) => H.Adj (Fin.last n) w.castSucc) hGeq
        simpa [subdivideGraph, w.isLt] using this
      have huv : u₁ = u₂ ∧ v₁ = v₂ := by
        have hu1 : u₁ = u₂ ∨ u₁ = v₂ := by
          have : u₁ ∈ ({u₂, v₂} : Set (Fin n)) := hpair_eq ▸ Set.mem_insert u₁ {v₁}
          simpa using this
        have hv1 : v₁ = u₂ ∨ v₁ = v₂ := by
          have : v₁ ∈ ({u₂, v₂} : Set (Fin n)) :=
            hpair_eq ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton v₁)
          simpa using this
        have hne1 : u₁ ≠ v₁ := G₁.ne_of_adj hadj1
        have hne2 : u₂ ≠ v₂ := G₂.ne_of_adj hadj2
        rcases hu1 with rfl | rfl
        · exact ⟨rfl, hv1.resolve_left hne1.symm⟩
        · have hv : v₁ = u₂ := hv1.resolve_right hne1.symm
          subst hv
          simp only [decide_eq_decide] at hbeq
          exfalso
          rcases lt_trichotomy v₁.val u₁.val with h | h | h
          · exact Nat.lt_asymm h (hbeq.mpr h)
          · exact hne2 (Fin.ext h)
          · exact Nat.lt_asymm h (hbeq.mp h)
      rcases huv with ⟨rfl, rfl⟩
      have hG12 : G₁ = G₂ := by
        ext x y
        by_cases hxy : (x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁)
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hadj1, hadj2]
          · have h1' := SimpleGraph.adj_symm G₁ hadj1; have h2' := SimpleGraph.adj_symm G₂ hadj2; simp [h1', h2']
        · have := congrArg (fun H : SimpleGraph (Fin (n + 1)) => H.Adj x.castSucc y.castSucc) hGeq
          dsimp only [subdivideGraph, Fin.val_castSucc] at this
          rw [dif_pos x.isLt, dif_pos y.isLt] at this
          have hxy' : ¬((⟨x.val, x.isLt⟩ = u₁ ∧ ⟨y.val, y.isLt⟩ = v₁) ∨ (⟨x.val, x.isLt⟩ = v₁ ∧ ⟨y.val, y.isLt⟩ = u₁)) := hxy
          simpa [hxy'] using this
      subst hG12; rfl
  omega

lemma graphsFinset_iter (m d : ℕ) :
    (∏ i ∈ Finset.range d, (m + i)) * (graphsFinset m).card ≤ (graphsFinset (m + d)).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range d, (m + i)), mul_assoc]
    rw [show m + (d + 1) = m + d + 1 by omega]; exact le_trans (Nat.mul_le_mul_left _ ih) (graphsFinset_step (m + d))

/-- Length of the unique cycle containing `v` in a 2-regular graph `G` (or 0 if not 2-regular). -/
noncomputable def cycleLenOf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact if h : ∃ c : CyclePiece n, c.IsCycleOf G ∧ v ∈ c.verts then
    (Classical.choose h).len else 0

lemma cycleLenOf_eq {n : ℕ} {G : SimpleGraph (Fin n)} {c : CyclePiece n}
    (hc : c.IsCycleOf G) {v : Fin n} (hv : v ∈ c.verts) :
    cycleLenOf G v = c.len := by
  classical
  have hex : ∃ c' : CyclePiece n, c'.IsCycleOf G ∧ v ∈ c'.verts := ⟨c, hc, hv⟩
  simp only [cycleLenOf, dif_pos hex]
  obtain ⟨hc', hv'⟩ := Classical.choose_spec hex
  rw [← c.card_verts, ← (Classical.choose hex).card_verts,
    cycle_verts_eq_of_isCycle hc' hc hv' hv]

lemma sum_cycleLen_eq_le {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∑ G ∈ graphsFinset n,
      (Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card ≤
      (∏ i ∈ Finset.range ℓ, (n - i)) * (graphsFinset (n - ℓ)).card := by
  classical
  let lhsSet : Finset (SimpleGraph (Fin n) × Fin n) :=
    (graphsFinset n).biUnion fun G =>
      (Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).map
        ⟨fun v => (G, v), fun _ _ h => (Prod.mk.inj h).2⟩
  have hlhs : lhsSet.card = ∑ G ∈ graphsFinset n,
      (Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun G _ => Finset.card_map _
    · intro G₁ _ G₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
      exact hne (Prod.mk.inj h).1.symm
  let embSet : Finset (Fin ℓ ↪ Fin n) := Finset.univ
  have hemb_card : embSet.card = ∏ i ∈ Finset.range ℓ, (n - i) := by
    simp only [embSet, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_eq_prod_range]
  let rhsSet : Finset ((Fin ℓ ↪ Fin n) × SimpleGraph (Fin (n - ℓ))) :=
    embSet ×ˢ graphsFinset (n - ℓ)
  have hrhs : rhsSet.card = (∏ i ∈ Finset.range ℓ, (n - i)) * (graphsFinset (n - ℓ)).card := by
    rw [Finset.card_product, hemb_card]
  rw [← hlhs, ← hrhs]
  have hbuild : ∀ p : SimpleGraph (Fin n) × Fin n, p ∈ lhsSet →
      ∃ q ∈ rhsSet, p.2 = q.1 ⟨0, by omega⟩ ∧
        (CyclePiece.mk ℓ hℓ q.1).IsCycleOf p.1 ∧
        let rem : Finset (Fin n) := Finset.univ \ (Finset.univ.map q.1)
        ∃ hcard : rem.card = n - ℓ,
          ∀ a b : Fin (n - ℓ), q.2.Adj a b ↔
            p.1.Adj (rem.orderEmbOfFin hcard a) (rem.orderEmbOfFin hcard b) := by
    rintro ⟨G, v⟩ hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨G', hG', hp⟩ := hp
    rw [Finset.mem_map] at hp
    obtain ⟨v', hv', heq⟩ := hp
    have hlen : cycleLenOf G' v' = ℓ := (Finset.mem_filter.mp hv').2
    have hGG : G' = G := (Prod.mk.inj heq).1
    have hvv : v' = v := (Prod.mk.inj heq).2
    subst hGG; subst hvv
    have hGr : TwoRegular G' := by simp only [graphsFinset, Finset.mem_filter] at hG'; exact hG'.2
    let G := G'; let v := v'
    obtain ⟨c, hc_cyc, _, hvc⟩ :=
      extract_one_cycle G hGr (fun _ _ _ _ => Finset.mem_univ _) v (Finset.mem_univ v)
    have hclen : c.len = ℓ := by rw [← cycleLenOf_eq hc_cyc hvc, hlen]
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin c.len, c.emb u₀ = v := by
      simpa [CyclePiece.verts] using hvc
    let shift : Fin ℓ ↪ Fin c.len :=
      ⟨fun i => ⟨(u₀.val + i.val) % c.len, Nat.mod_lt _ (by omega)⟩, by
        intro i j hij
        have hval := congrArg Fin.val hij
        dsimp only at hval
        apply Fin.ext
        have hi : i.val < c.len := by omega
        have hj : j.val < c.len := by omega
        by_cases h1 : u₀.val + i.val < c.len <;> by_cases h2 : u₀.val + j.val < c.len
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by have := u₀.isLt; omega)] at hval; have := u₀.isLt; omega
        · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by have := u₀.isLt; omega)] at hval; have := u₀.isLt; omega
        · have := u₀.isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega⟩
    let emb : Fin ℓ ↪ Fin n := shift.trans c.emb
    have hemb0 : v = emb ⟨0, by omega⟩ := by
      rw [← hu₀]; change c.emb u₀ = c.emb (shift ⟨0, by omega⟩)
      congr 1; apply Fin.ext; change u₀.val = (u₀.val + 0) % c.len; rw [add_zero, Nat.mod_eq_of_lt u₀.isLt]
    have hcyc' : (CyclePiece.mk ℓ hℓ emb).IsCycleOf G := by
      intro i w
      rw [show emb i = c.emb (shift i) from rfl, hc_cyc (shift i) w]
      have h1 : (⟨((shift i).val + 1) % c.len, Nat.mod_lt _ (by omega)⟩ : Fin c.len) =
          shift ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp only [shift, Function.Embedding.coeFn_mk, hclen]
        rw [Nat.mod_add_mod, Nat.add_mod u₀.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have h2 : (⟨((shift i).val + c.len - 1) % c.len, Nat.mod_lt _ (by omega)⟩ : Fin c.len) =
          shift ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp only [shift, Function.Embedding.coeFn_mk, hclen]
        have ha : (u₀.val + i.val) % ℓ + ℓ - 1 = (u₀.val + i.val) % ℓ + (ℓ - 1) := by omega
        have hb : i.val + ℓ - 1 = i.val + (ℓ - 1) := by omega
        rw [ha, hb, Nat.mod_add_mod, Nat.add_mod u₀.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [h1, h2]; rfl
    let rem : Finset (Fin n) := Finset.univ \ (Finset.univ.map emb)
    have hcard : rem.card = n - ℓ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let iso := rem.orderEmbOfFin hcard
    let H : SimpleGraph (Fin (n - ℓ)) := SimpleGraph.comap iso G
    have hHr : TwoRegular H := by
      intro a
      have hrem_closed : ∀ y, G.Adj (iso a) y → y ∈ rem := by
        intro y hay
        have ha_mem : iso a ∈ rem := Finset.orderEmbOfFin_mem rem hcard a
        rw [Finset.mem_sdiff] at ha_mem ⊢
        refine ⟨Finset.mem_univ _, fun hy => ha_mem.2 ?_⟩
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at hy ⊢
        obtain ⟨idx, rfl⟩ := hy
        rcases (hcyc' idx (iso a)).mp (SimpleGraph.adj_symm G hay) with h | h <;> exact ⟨_, h.symm⟩
      have himg : iso '' H.neighborSet a = G.neighborSet (iso a) := by
        ext y
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj]
        constructor
        · rintro ⟨b, h, rfl⟩; exact h
        · intro h
          have hy : y ∈ rem := hrem_closed y h
          obtain ⟨b, hb⟩ : ∃ b, iso b = y := by
            have : y ∈ Set.range iso := by
              rw [Finset.range_orderEmbOfFin]; exact hy
            exact this
          exact ⟨b, hb.symm ▸ h, hb⟩
      rw [← Set.ncard_image_of_injective _ iso.injective, himg, hGr (iso a)]
    refine ⟨(emb, H), ?_, hemb0, hcyc', hcard, fun _ _ => Iff.rfl⟩
    simp [rhsSet, embSet, graphsFinset, hHr]
  let f : SimpleGraph (Fin n) × Fin n → (Fin ℓ ↪ Fin n) × SimpleGraph (Fin (n - ℓ)) :=
    fun p => if hp : p ∈ lhsSet then Classical.choose (hbuild p hp) else
      (⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩, ⊥)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hp' : p ∈ lhsSet := Finset.mem_coe.mp hp
    dsimp only [f]; rw [dif_pos hp']
    exact Finset.mem_coe.mpr (Classical.choose_spec (hbuild p hp')).1
  · rintro ⟨G₁, v₁⟩ h1 ⟨G₂, v₂⟩ h2 hfeq
    have h1' : (G₁, v₁) ∈ lhsSet := Finset.mem_coe.mp h1
    have h2' : (G₂, v₂) ∈ lhsSet := Finset.mem_coe.mp h2
    dsimp only [f] at hfeq
    rw [dif_pos h1', dif_pos h2'] at hfeq
    have hs1 := Classical.choose_spec (hbuild (G₁, v₁) h1')
    have hs2 := Classical.choose_spec (hbuild (G₂, v₂) h2')
    rw [← hfeq] at hs2
    set q := Classical.choose (hbuild (G₁, v₁) h1')
    obtain ⟨_, hv1, hcyc1, hcard1, hH1⟩ := hs1
    obtain ⟨_, hv2, hcyc2, hcard2, hH2⟩ := hs2
    have hv : v₁ = v₂ := hv1.trans hv2.symm
    subst hv
    suffices G₁ = G₂ by subst this; rfl
    ext x y
    by_cases hx : x ∈ Finset.univ.map q.1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      rw [hcyc1 i y, hcyc2 i y]
    · by_cases hy : y ∈ Finset.univ.map q.1
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
        rw [G₁.adj_comm, G₂.adj_comm, hcyc1 j x, hcyc2 j x]
      · let rem : Finset (Fin n) := Finset.univ \ Finset.univ.map q.1
        have hxr : x ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        have hyr : y ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
        obtain ⟨a, rfl⟩ : ∃ a, rem.orderEmbOfFin hcard1 a = x := by
          have : x ∈ Set.range (rem.orderEmbOfFin hcard1) := by
            rw [Finset.range_orderEmbOfFin]; exact hxr
          exact this
        obtain ⟨b, rfl⟩ : ∃ b, rem.orderEmbOfFin hcard1 b = y := by
          have : y ∈ Set.range (rem.orderEmbOfFin hcard1) := by
            rw [Finset.range_orderEmbOfFin]; exact hyr
          exact this
        have hproof : hcard1 = hcard2 := Subsingleton.elim _ _
        subst hproof
        rw [← hH1 a b, hH2 a b]

lemma prod_desc_eq_ratio {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) :
    (n - ℓ) * ∏ i ∈ Finset.range ℓ, (n - i) =
      n * ∏ i ∈ Finset.range ℓ, (n - ℓ + i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have h1 : ∏ i ∈ Finset.range (k + 1), (n - i) = n * ∏ i ∈ Finset.range k, (n - 1 - i) := by
    rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun i _ => by omega
  have h2 : ∏ i ∈ Finset.range (k + 1), (n - (k + 1) + i) =
      (n - (k + 1)) * ∏ i ∈ Finset.range k, (n - k + i) := by
    rw [Finset.prod_range_succ', add_zero, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun i _ => by omega
  have hrev : ∏ i ∈ Finset.range k, (n - k + i) = ∏ i ∈ Finset.range k, (n - 1 - i) := by
    rw [← Finset.prod_range_reflect (fun i => n - k + i) k]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi; omega
  rw [h1, h2, hrev]; ring

lemma mean_cycleLen_eq_le {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hn : ℓ + 3 ≤ n) :
    (∑ G ∈ graphsFinset n,
      ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ)) /
      ((graphsFinset n).card : ℝ) ≤ (n : ℝ) / ((n - ℓ : ℕ) : ℝ) := by
  have hgpos : (0 : ℝ) < (graphsFinset n).card :=
    Nat.cast_pos.mpr (graphsFinset_card_pos (by omega))
  have hsubpos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hgpos hsubpos]
  have h1 := sum_cycleLen_eq_le (n := n) (ℓ := ℓ) hℓ (by omega)
  have h2 := graphsFinset_iter (n - ℓ) ℓ
  rw [show n - ℓ + ℓ = n by omega] at h2
  have hnat : (∑ G ∈ graphsFinset n,
      (Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card) * (n - ℓ) ≤
      n * (graphsFinset n).card := by
    calc _ ≤ ((∏ i ∈ Finset.range ℓ, (n - i)) * (graphsFinset (n - ℓ)).card) * (n - ℓ) :=
          Nat.mul_le_mul_right _ h1
      _ = ((n - ℓ) * ∏ i ∈ Finset.range ℓ, (n - i)) * (graphsFinset (n - ℓ)).card := by ring
      _ = n * ((∏ i ∈ Finset.range ℓ, (n - ℓ + i)) * (graphsFinset (n - ℓ)).card) := by
          rw [prod_desc_eq_ratio (by omega) (by omega)]; ring
      _ ≤ n * (graphsFinset n).card := Nat.mul_le_mul_left _ h2
  exact_mod_cast hnat

lemma mean_short_cycles_le (L₀ : ℕ) {n : ℕ} (hn : L₀ + 3 ≤ n) :
    (∑ G ∈ graphsFinset n,
      ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ)) /
      ((graphsFinset n).card : ℝ) ≤ (L₀ : ℝ) * (n : ℝ) / ((n - L₀ : ℕ) : ℝ) := by
  have hpart : ∀ G ∈ graphsFinset n,
      ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ) =
        ∑ ℓ ∈ Finset.Icc 3 L₀,
          ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ) := by
    intro G hG
    have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro hle
        obtain ⟨c, hc, _, hv⟩ :=
          extract_one_cycle G hGr (fun _ _ _ _ => Finset.mem_univ _) v (Finset.mem_univ v)
        have h3 : 3 ≤ cycleLenOf G v := by rw [cycleLenOf_eq hc hv]; exact c.hlen
        exact ⟨cycleLenOf G v, ⟨h3, hle⟩, rfl⟩
      · rintro ⟨ℓ, ⟨_, hle⟩, rfl⟩; exact hle
    · intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  rw [Finset.sum_congr rfl hpart, Finset.sum_comm, Finset.sum_div]
  calc ∑ ℓ ∈ Finset.Icc 3 L₀,
        (∑ G ∈ graphsFinset n,
          ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ)) /
          ((graphsFinset n).card : ℝ)
      ≤ ∑ _ℓ ∈ Finset.Icc 3 L₀, (n : ℝ) / ((n - L₀ : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have ⟨h3, hle⟩ := Finset.mem_Icc.mp hℓ
        refine le_trans (mean_cycleLen_eq_le h3 (by omega)) ?_
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg n)
          (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show n - L₀ ≤ n - ℓ by omega))
    _ ≤ (L₀ : ℝ) * ((n : ℝ) / ((n - L₀ : ℕ) : ℝ)) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show L₀ + 1 - 3 ≤ L₀ by omega)
    _ = _ := by ring

lemma sum_harmonic_le_two_sqrt (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    have hstep : 2 * Real.sqrt (n : ℝ) + 1 / ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le hs1
        have : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
        nlinarith
      have hdiff : 1 / Real.sqrt ((n : ℝ) + 1) ≤
          2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
        rw [div_le_iff₀ hs1]
        have hsq1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hprod : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 / 2 := by
          have hnn : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
          rw [← Real.sqrt_mul (Nat.cast_nonneg n), ← Real.sqrt_sq hnn]
          apply Real.sqrt_le_sqrt; nlinarith
        nlinarith
      linarith
    push_cast at ih ⊢
    linarith

lemma cycle_count_eq_sum_inv {n : ℕ} {G : SimpleGraph (Fin n)} {cs : List (CyclePiece n)}
    (hcyc : ∀ c ∈ cs, c.IsCycleOf G)
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ v : Fin n, ∃ c ∈ cs, v ∈ c.verts) :
    (cs.length : ℝ) = ∑ v : Fin n, (1 : ℝ) / (cycleLenOf G v : ℝ) := by
  have hper : ∀ c ∈ cs, ∑ v ∈ c.verts, (1 : ℝ) / (cycleLenOf G v : ℝ) = 1 := by
    intro c hc
    have : ∀ v ∈ c.verts, (1 : ℝ) / (cycleLenOf G v : ℝ) = 1 / (c.len : ℝ) :=
      fun v hv => by rw [cycleLenOf_eq (hcyc c hc) hv]
    rw [Finset.sum_congr rfl this, Finset.sum_const, c.card_verts, nsmul_eq_mul]
    have hpos : (c.len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := c.hlen; omega)
    exact mul_one_div_cancel hpos
  have hfold : ∀ (l : List (CyclePiece n)),
      (∀ c ∈ l, ∑ v ∈ c.verts, (1 : ℝ) / (cycleLenOf G v : ℝ) = 1) →
      l.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) →
      (l.length : ℝ) =
        ∑ v ∈ l.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅, (1 : ℝ) / (cycleLenOf G v : ℝ) := by
    intro l h1 h2
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.pairwise_cons] at h2
      have hdisj : Disjoint hd.verts (tl.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅) := by
        have hp := h2.1; clear h1 h2 ih
        induction tl with
        | nil => simp
        | cons a t iht =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hp a List.mem_cons_self, iht (fun x hx => hp x (List.mem_cons_of_mem _ hx))⟩
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.foldr_cons,
        Finset.sum_union hdisj]
      rw [h1 hd List.mem_cons_self, ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) h2.2,
        add_comm]
  rw [hfold cs hper hpw]
  congr 1
  ext v; simp only [Finset.mem_univ, iff_true]
  obtain ⟨c, hc, hv⟩ := hcov v
  clear hcyc hpw hcov hper hfold
  induction cs with
  | nil => cases hc
  | cons hd tl ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (ih hc)

lemma mean_cycle_count_le {n : ℕ} (hn : 6 ≤ n) :
    (∑ G ∈ graphsFinset n, ∑ v : Fin n, (1 : ℝ) / (cycleLenOf G v : ℝ)) /
      ((graphsFinset n).card : ℝ) ≤ 1 + 4 * Real.sqrt (n : ℝ) := by
  have hperG : ∀ G ∈ graphsFinset n,
      ∑ v : Fin n, (1 : ℝ) / (cycleLenOf G v : ℝ) ≤
        1 + ∑ ℓ ∈ Finset.Icc 3 (n - 3),
          ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ) / (ℓ : ℝ) := by
    intro G hG
    have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
    have hsplit : ∑ v : Fin n, (1 : ℝ) / (cycleLenOf G v : ℝ) =
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => n - 3 < cycleLenOf G v),
          (1 : ℝ) / (cycleLenOf G v : ℝ)) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ n - 3),
          (1 : ℝ) / (cycleLenOf G v : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : Fin n => n - 3 < cycleLenOf G v)]
      congr 2; ext v; simp
    rw [hsplit]
    apply add_le_add
    · calc ∑ v ∈ Finset.univ.filter (fun v : Fin n => n - 3 < cycleLenOf G v),
            (1 : ℝ) / (cycleLenOf G v : ℝ)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin n => n - 3 < cycleLenOf G v),
            (1 : ℝ) / (n : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hgt : n - 3 < cycleLenOf G v := (Finset.mem_filter.mp hv).2
            obtain ⟨cs, hcyc, hpw, hcov⟩ := cycle_decomp G hGr
            obtain ⟨c, hc, hvc⟩ := hcov v
            have hcl : c.len = cycleLenOf G v := (cycleLenOf_eq (hcyc c hc) hvc).symm
            have hcn : c.len = n := by
              have hsum := cycle_decomp_sum_len hpw hcov
              by_contra hne
              obtain ⟨c', hc', hne_c⟩ : ∃ c' ∈ cs, c' ≠ c := by
                by_contra hall; push Not at hall
                have : ∀ x ∈ cs, x = c := hall
                have hsub : c.verts = Finset.univ := by
                  ext w; simp only [Finset.mem_univ, iff_true]
                  obtain ⟨cw, hcw, hvw⟩ := hcov w
                  rwa [this cw hcw] at hvw
                have := congrArg Finset.card hsub
                rw [c.card_verts, Finset.card_univ, Fintype.card_fin] at this
                exact hne this
              have h3' : 3 ≤ c'.len := c'.hlen
              have hle_sum : c.len + c'.len ≤ (cs.map CyclePiece.len).sum := by
                clear hsum hcov hcyc hcl
                induction cs with
                | nil => cases hc
                | cons hd tl ih =>
                  rw [List.pairwise_cons] at hpw
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hc with rfl | hc1 <;>
                    rcases List.mem_cons.mp hc' with rfl | hc2
                  · exact absurd rfl hne_c
                  · have hmem' : c'.len ∈ List.map CyclePiece.len tl := List.mem_map_of_mem hc2
                    exact Nat.add_le_add_left (List.single_le_sum (fun _ _ => Nat.zero_le _) c'.len hmem') _
                  · have hmem' : c.len ∈ List.map CyclePiece.len tl := List.mem_map_of_mem hc1
                    have := List.single_le_sum (fun _ _ => Nat.zero_le _) c.len hmem'
                    omega
                  · exact le_trans (ih hpw.2 hc1 hc2) (Nat.le_add_left _ _)
              omega
            rw [← hcl, hcn]
        _ ≤ 1 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < n)]
            exact_mod_cast (show (Finset.univ.filter (fun v : Fin n => n - 3 < cycleLenOf G v)).card ≤ n by simpa using Finset.card_le_univ (Finset.univ.filter (fun v : Fin n => n - 3 < cycleLenOf G v)))
    · have hfib : ∑ v ∈ Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ n - 3),
          (1 : ℝ) / (cycleLenOf G v : ℝ) =
          ∑ ℓ ∈ Finset.Icc 3 (n - 3),
            ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ) / (ℓ : ℝ) := by
        have hbi : Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ n - 3) =
            (Finset.Icc 3 (n - 3)).biUnion
              (fun ℓ => Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc]
          constructor
          · intro hle
            obtain ⟨c, hc, _, hv⟩ :=
              extract_one_cycle G hGr (fun _ _ _ _ => Finset.mem_univ _) v (Finset.mem_univ v)
            exact ⟨cycleLenOf G v, ⟨by rw [cycleLenOf_eq hc hv]; exact c.hlen, hle⟩, rfl⟩
          · rintro ⟨ℓ, ⟨_, hle⟩, rfl⟩; exact hle
        rw [hbi, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ℓ _ => ?_
          have : ∀ v ∈ Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ),
              (1 : ℝ) / (cycleLenOf G v : ℝ) = 1 / (ℓ : ℝ) :=
            fun v hv => by rw [(Finset.mem_filter.mp hv).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        · intro ℓ₁ _ ℓ₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
      exact hfib.le
  have hgpos : (0 : ℝ) < (graphsFinset n).card :=
    Nat.cast_pos.mpr (graphsFinset_card_pos (by omega))
  calc (∑ G ∈ graphsFinset n, ∑ v : Fin n, (1 : ℝ) / (cycleLenOf G v : ℝ)) /
        ((graphsFinset n).card : ℝ)
      ≤ (∑ G ∈ graphsFinset n,
          (1 + ∑ ℓ ∈ Finset.Icc 3 (n - 3),
            ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ) / (ℓ : ℝ))) /
          ((graphsFinset n).card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hperG) hgpos.le
    _ = 1 + ∑ ℓ ∈ Finset.Icc 3 (n - 3),
          ((∑ G ∈ graphsFinset n,
            ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v = ℓ)).card : ℝ)) /
            ((graphsFinset n).card : ℝ)) / (ℓ : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, add_div,
          div_self hgpos.ne', Finset.sum_comm, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← Finset.sum_div, div_div, mul_comm ((ℓ : ℝ)), ← div_div]
    _ ≤ 1 + ∑ ℓ ∈ Finset.Icc 3 (n - 3), (1 / (ℓ : ℝ) + 1 / ((n - ℓ : ℕ) : ℝ)) := by
        apply add_le_add_right
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have ⟨h3, hle⟩ := Finset.mem_Icc.mp hℓ
        have hm := mean_cycleLen_eq_le (n := n) (ℓ := ℓ) h3 (by omega)
        have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
        have hsp : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        refine le_trans (div_le_div_of_nonneg_right hm hℓp.le) ?_
        have hadd : (ℓ : ℝ) + ((n - ℓ : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : ℓ + (n - ℓ) = n)
        rw [div_div, ← hadd]
        field_simp
        linarith
    _ ≤ 1 + 4 * Real.sqrt (n : ℝ) := by
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ ℓ ∈ Finset.Icc 3 (n - 3), (1 : ℝ) / (ℓ : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          refine le_trans ?_ (sum_harmonic_le_two_sqrt n)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hℓ).1; omega,
              by have := (Finset.mem_Icc.mp hℓ).2; omega⟩)
            (fun _ _ _ => by positivity)
        have hs2 : ∑ ℓ ∈ Finset.Icc 3 (n - 3), (1 : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤
            2 * Real.sqrt (n : ℝ) := by
          refine le_trans ?_ (sum_harmonic_le_two_sqrt n)
          refine finset_sum_le_of_inj (fun ℓ : ℕ => n - ℓ) ?_ ?_ (fun _ _ _ => by positivity) (fun _ _ => le_rfl)
          · intro ℓ hℓ
            have ⟨h3, hle⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hℓ)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by dsimp only; omega))
          · intro ℓ₁ h1 ℓ₂ h2 heq
            have := (Finset.mem_Icc.mp (Finset.mem_coe.mp h1)).2
            have := (Finset.mem_Icc.mp (Finset.mem_coe.mp h2)).2
            dsimp only at heq; omega
        linarith


/-! ### Section 6: Discrete cycle Fourier projection and its truncation -/

noncomputable def cycFreq (lam : ℝ) (ℓ : ℕ) : ℕ :=
  (Finset.Icc 1 ℓ).filter (fun a : ℕ => (2 * (a : ℝ)) < lam * (ℓ : ℝ)) |>.card

lemma cycFreq_spec {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    2 * cycFreq lam ℓ < ℓ ∧
    (∀ a : ℕ, 1 ≤ a → (a ≤ cycFreq lam ℓ ↔ (2 * (a : ℝ)) < lam * (ℓ : ℝ))) ∧
    |((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) - lam * (ℓ : ℝ)| ≤ 1 := by
  have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hset : (Finset.Icc 1 ℓ).filter (fun a : ℕ => (2 * (a : ℝ)) < lam * (ℓ : ℝ)) =
      Finset.Icc 1 (Nat.ceil (lam * (ℓ : ℝ) / 2) - 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    let c := Nat.ceil (lam * (ℓ : ℝ) / 2)
    have hcpos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by positivity)).ne'
    have hiff : (2 * (a : ℝ)) < lam * (ℓ : ℝ) ↔ a < c := by
      have : (2 * (a : ℝ)) < lam * (ℓ : ℝ) ↔ (a : ℝ) < lam * (ℓ : ℝ) / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
      rw [this, Nat.lt_ceil]
    have hcle : c - 1 ≤ ℓ := by
      have : c ≤ ℓ := Nat.ceil_le.mpr (by nlinarith)
      omega
    rw [hiff]
    omega
  have heq : cycFreq lam ℓ = Nat.ceil (lam * (ℓ : ℝ) / 2) - 1 := by
    simp only [cycFreq, hset, Nat.card_Icc]; omega
  let c := Nat.ceil (lam * (ℓ : ℝ) / 2)
  have hcpos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hiff : ∀ a : ℕ, 1 ≤ a → (a ≤ cycFreq lam ℓ ↔ (2 * (a : ℝ)) < lam * (ℓ : ℝ)) := by
    intro a _
    have hltc : (a : ℝ) < lam * (ℓ : ℝ) / 2 ↔ a < c := Nat.lt_ceil.symm
    rw [heq, show (a ≤ c - 1) ↔ a < c by omega, ← hltc]
    constructor <;> intro h <;> linarith
  have h2lt : 2 * cycFreq lam ℓ < ℓ := by
    rcases Nat.eq_zero_or_pos (cycFreq lam ℓ) with hz | hp
    · omega
    · have := (hiff (cycFreq lam ℓ) hp).mp le_rfl
      have hlt : (2 * (cycFreq lam ℓ : ℝ)) < (ℓ : ℝ) := by nlinarith
      exact_mod_cast hlt
  have hub : ((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) - lam * (ℓ : ℝ) ≤ 1 := by
    push_cast
    rcases Nat.eq_zero_or_pos (cycFreq lam ℓ) with hz | hp
    · simp [hz]; nlinarith
    · have := (hiff (cycFreq lam ℓ) hp).mp le_rfl; linarith
  have hlb : -1 ≤ ((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) - lam * (ℓ : ℝ) := by
    push_cast
    have hnot : ¬ (2 * ((cycFreq lam ℓ + 1 : ℕ) : ℝ)) < lam * (ℓ : ℝ) := by
      rw [← hiff (cycFreq lam ℓ + 1) (by omega)]; omega
    push_cast at hnot; linarith
  exact ⟨h2lt, hiff, abs_le.mpr ⟨hlb, hub⟩⟩

noncomputable def cycMode (ℓ : ℕ) (a : ℤ) (u : Fin ℓ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (u.val : ℂ) / (ℓ : ℂ))

lemma sum_cycMode_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (d : ℤ) :
    ∑ u : Fin ℓ, cycMode ℓ d u = if (ℓ : ℤ) ∣ d then (ℓ : ℂ) else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (ℓ : ℂ))
  have hpow : ∀ k : ℕ, q ^ k =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (k : ℂ) / (ℓ : ℂ)) := by
    intro k
    simp only [q, ← Complex.exp_nat_mul]
    congr 1; ring
  have hsum : ∑ u : Fin ℓ, cycMode ℓ d u = ∑ k ∈ Finset.range ℓ, q ^ k := by
    unfold cycMode
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (k : ℂ) / (ℓ : ℂ)))]
    exact Finset.sum_congr rfl fun k _ => (hpow k).symm
  rw [hsum]
  by_cases hdvd : (ℓ : ℤ) ∣ d
  · rw [if_pos hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hq1 : q = 1 := by
      simp only [q, Int.cast_mul, Int.cast_natCast]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((ℓ : ℂ) * (m : ℂ)) / (ℓ : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hq1]
  · rw [if_neg hdvd]
    have hqne : q ≠ 1 := by
      intro hq1
      rw [Complex.exp_eq_one_iff] at hq1
      obtain ⟨m, hm⟩ := hq1
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      have hdeq : (d : ℂ) = (ℓ : ℂ) * (m : ℂ) := by
        have hm' : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((ℓ : ℂ) * (m : ℂ)) := by
          have := congrArg (· * (ℓ : ℂ)) hm
          rw [div_mul_cancel₀ _ hℓ0] at this
          linear_combination this
        exact mul_left_cancel₀ h2pi hm'
      have : d = (ℓ : ℤ) * m := by exact_mod_cast hdeq
      exact hdvd ⟨m, this⟩
    rw [geom_sum_eq hqne, hpow ℓ]
    have : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (ℓ : ℂ) / (ℓ : ℂ) =
        (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

lemma cycMode_mul_star {ℓ : ℕ} (a b : ℤ) (u : Fin ℓ) :
    cycMode ℓ a u * star (cycMode ℓ b u) = cycMode ℓ (a - b) u := by
  simp only [cycMode, RCLike.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ)
      (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (u.val : ℂ) / (ℓ : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (u.val : ℂ) / (ℓ : ℂ)) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_div]
  rw [hconj, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma cycMode_orthog {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b : ℤ) (hab : (a - b).natAbs < ℓ) :
    ∑ u : Fin ℓ, cycMode ℓ a u * star (cycMode ℓ b u) =
      if a = b then (ℓ : ℂ) else 0 := by
  have : ∀ u, cycMode ℓ a u * star (cycMode ℓ b u) = cycMode ℓ (a - b) u :=
    cycMode_mul_star a b
  simp_rw [this, sum_cycMode_eq hℓ]
  by_cases h : a = b
  · subst h; simp
  · have hnd : ¬ ((ℓ : ℤ) ∣ (a - b)) := by
      rintro ⟨m, hm⟩
      have hna : (a - b).natAbs = ℓ * m.natAbs := by
        rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
      have hm0 : m ≠ 0 := fun hm0 => h (sub_eq_zero.mp (by simp [hm, hm0]))
      have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
      nlinarith
    simp [h, hnd]

lemma cycMode_completeness {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : ℤ) (u v : Fin ℓ) :
    (1 / (ℓ : ℂ)) * ∑ a ∈ Finset.Ico s (s + (ℓ : ℤ)),
      cycMode ℓ a u * star (cycMode ℓ a v) = if u = v then 1 else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ a : ℤ, cycMode ℓ a u * star (cycMode ℓ a v) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) *
        (((u.val : ℤ) - (v.val : ℤ)) : ℂ) / (ℓ : ℂ)) := by
    intro a
    simp only [cycMode, RCLike.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ)
        (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (v.val : ℂ) / (ℓ : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (v.val : ℂ) / (ℓ : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_div]
    rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm]
  have hbij : ∑ a ∈ Finset.Ico s (s + (ℓ : ℤ)),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) *
        (((u.val : ℤ) - (v.val : ℤ)) : ℂ) / (ℓ : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
        (((u.val : ℤ) - (v.val : ℤ)) : ℂ) / (ℓ : ℂ)) *
        ∑ k : Fin ℓ, cycMode ℓ ((u.val : ℤ) - (v.val : ℤ)) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a ha => (⟨(a - s).toNat, by have := Finset.mem_Ico.mp ha; omega⟩ : Fin ℓ)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ h1 a₂ h2 heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
    · intro k _
      refine ⟨s + (k.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by have := k.isLt; omega⟩, ?_⟩
      apply Fin.ext; dsimp only; omega
    · intro a ha
      have ha' := Finset.mem_Ico.mp ha
      have hk : (((a - s).toNat : ℕ) : ℂ) = (a : ℂ) - (s : ℂ) := by
        have : (((a - s).toNat : ℕ) : ℤ) = a - s := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      simp only [cycMode, hk, ← Complex.exp_add]
      congr 1; push_cast; ring
  rw [hbij, sum_cycMode_eq hℓ]
  by_cases huv : u = v
  · subst huv; simp [hℓ0]
  · have hnd : ¬ ((ℓ : ℤ) ∣ ((u.val : ℤ) - (v.val : ℤ))) := by
      rintro ⟨m, hm⟩
      have h0 : (u.val : ℤ) - (v.val : ℤ) ≠ 0 := fun h => huv (Fin.ext (by omega))
      have hm0 : m ≠ 0 := fun h => h0 (by simp [hm, h])
      have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
      have hna : ((u.val : ℤ) - (v.val : ℤ)).natAbs = ℓ * m.natAbs := by
        rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
      have hlt : ((u.val : ℤ) - (v.val : ℤ)).natAbs < ℓ := by omega
      nlinarith
    simp [huv, hnd]

noncomputable def cycKernel (ℓ h : ℕ) (z : ℤ) : ℝ :=
  (1 / (ℓ : ℝ)) *
    ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      Real.cos (2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ))

lemma cycKernel_even (ℓ h : ℕ) (z : ℤ) : cycKernel ℓ h (-z) = cycKernel ℓ h z := by
  unfold cycKernel
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.cast_neg,
    show 2 * Real.pi * (a : ℝ) * -(z : ℝ) / (ℓ : ℝ) =
      -(2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ)) by ring,
    Real.cos_neg]

lemma cycKernel_period {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : ℕ) (z : ℤ) :
    cycKernel ℓ h (z + (ℓ : ℤ)) = cycKernel ℓ h z := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold cycKernel
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  have : 2 * Real.pi * (a : ℝ) * ((z : ℝ) + (ℓ : ℝ)) / (ℓ : ℝ) =
      2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ) + (a : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [this, Real.cos_add_int_mul_two_pi]

lemma dirichlet_cos_mul_sin (h : ℕ) (θ : ℝ) :
    (∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), Real.cos (2 * (a : ℝ) * θ)) * Real.sin θ =
      Real.sin ((2 * (h : ℝ) + 1) * θ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hset : Finset.Icc (-(((h + 1 : ℕ) : ℤ))) ((h + 1 : ℕ) : ℤ) =
        insert ((h + 1 : ℕ) : ℤ)
          (insert (-((h + 1 : ℕ) : ℤ)) (Finset.Icc (-(h : ℤ)) (h : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [add_mul, add_mul, ih]
    push_cast
    have hc : Real.cos (2 * -((h : ℝ) + 1) * θ) = Real.cos (2 * ((h : ℝ) + 1) * θ) := by
      rw [show 2 * -((h : ℝ) + 1) * θ = -(2 * ((h : ℝ) + 1) * θ) by ring, Real.cos_neg]
    rw [hc]
    have h1 : (2 * ((h : ℝ) + 1) + 1) * θ = 2 * ((h : ℝ) + 1) * θ + θ := by ring
    have h2 : (2 * (h : ℝ) + 1) * θ = 2 * ((h : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

lemma cycKernel_eq_dirichlet {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : ℕ) {z : ℤ}
    (hsin : Real.sin (Real.pi * (z : ℝ) / (ℓ : ℝ)) ≠ 0) :
    cycKernel ℓ h z =
      Real.sin (Real.pi * ((2 * h + 1 : ℕ) : ℝ) * (z : ℝ) / (ℓ : ℝ)) /
        ((ℓ : ℝ) * Real.sin (Real.pi * (z : ℝ) / (ℓ : ℝ))) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd := dirichlet_cos_mul_sin h (Real.pi * (z : ℝ) / (ℓ : ℝ))
  have hsum : ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      Real.cos (2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ)) =
      ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        Real.cos (2 * (a : ℝ) * (Real.pi * (z : ℝ) / (ℓ : ℝ))) :=
    Finset.sum_congr rfl fun a _ => by congr 1; ring
  have harg : (2 * (h : ℝ) + 1) * (Real.pi * (z : ℝ) / (ℓ : ℝ)) =
      Real.pi * ((2 * h + 1 : ℕ) : ℝ) * (z : ℝ) / (ℓ : ℝ) := by push_cast; ring
  rw [← hsum, harg] at hd
  unfold cycKernel
  rw [eq_div_iff (mul_ne_zero hℓ0 hsin)]
  calc 1 / (ℓ : ℝ) * (∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          Real.cos (2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ))) *
          ((ℓ : ℝ) * Real.sin (Real.pi * (z : ℝ) / (ℓ : ℝ)))
      = (∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          Real.cos (2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ))) *
          Real.sin (Real.pi * (z : ℝ) / (ℓ : ℝ)) := by
        set S := ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), Real.cos (2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ))
        field_simp
    _ = _ := hd

lemma cycKernel_zero {ℓ : ℕ} (h : ℕ) :
    cycKernel ℓ h 0 = ((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
  unfold cycKernel
  simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, Int.card_Icc,
    nsmul_eq_mul, mul_one]
  have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [this]; ring

lemma abs_cycKernel_le_one {ℓ h : ℕ} (h2 : 2 * h < ℓ) (z : ℤ) :
    |cycKernel ℓ h z| ≤ 1 := by
  have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  unfold cycKernel
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (ℓ : ℝ))]
  calc 1 / (ℓ : ℝ) * |∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          Real.cos (2 * Real.pi * (a : ℝ) * (z : ℝ) / (ℓ : ℝ))|
      ≤ 1 / (ℓ : ℝ) * ∑ _a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun a _ => Real.abs_cos_le_one _)
    _ = ((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
        simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
        rw [this]; ring
    _ ≤ 1 := by
        rw [div_le_one hℓp]; exact_mod_cast (show 2 * h + 1 ≤ ℓ by omega)

noncomputable def cycProj (ℓ h : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  fun u v => cycKernel ℓ h ((u.val : ℤ) - (v.val : ℤ))

lemma cycProj_ofReal (ℓ h : ℕ) (u v : Fin ℓ) :
    (cycProj ℓ h u v : ℂ) =
      (1 / (ℓ : ℂ)) * ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        cycMode ℓ a u * star (cycMode ℓ a v) := by
  simp only [cycProj, cycKernel, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  have hterm : ∀ a : ℤ, cycMode ℓ a u * star (cycMode ℓ a v) =
      (Real.cos (2 * Real.pi * (a : ℝ) * (((u.val : ℤ) - (v.val : ℤ)) : ℝ) / (ℓ : ℝ)) : ℂ) +
      (Real.sin (2 * Real.pi * (a : ℝ) * (((u.val : ℤ) - (v.val : ℤ)) : ℝ) / (ℓ : ℝ)) : ℂ) *
        Complex.I := by
    intro a
    let θ : ℝ := 2 * Real.pi * (a : ℝ) * (((u.val : ℤ) - (v.val : ℤ)) : ℝ) / (ℓ : ℝ)
    have hexp : cycMode ℓ a u * star (cycMode ℓ a v) = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [cycMode, RCLike.star_def, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ)
          (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (v.val : ℂ) / (ℓ : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (v.val : ℂ) / (ℓ : ℂ)) := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_div]
      rw [hconj, ← Complex.exp_add]; congr 1
      simp only [θ]; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hneg : ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      Real.sin (2 * Real.pi * (a : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / (ℓ : ℝ)) = 0 := by
    have hself : ∀ S : ℝ, S = -S → S = 0 := fun _ h => by linarith
    apply hself
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro _ _ _ _ h; exact neg_inj.mp h
    · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
    · intro a _
      rw [Int.cast_neg,
        show 2 * Real.pi * -(a : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / (ℓ : ℝ) =
          -(2 * Real.pi * (a : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / (ℓ : ℝ)) by ring,
        Real.sin_neg, neg_neg]
  have hnegC : ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (Real.sin (2 * Real.pi * (a : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / (ℓ : ℝ)) : ℂ) = 0 := by
    exact_mod_cast hneg
  push_cast at hnegC ⊢
  rw [hnegC, zero_mul, add_zero]

lemma cycProj_isSymm (ℓ h : ℕ) : (cycProj ℓ h).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, cycProj]
  rw [show (v.val : ℤ) - (u.val : ℤ) = -((u.val : ℤ) - (v.val : ℤ)) by ring, cycKernel_even]

lemma cycProj_mul_self {ℓ h : ℕ} (h2 : 2 * h < ℓ) :
    cycProj ℓ h * cycProj ℓ h = cycProj ℓ h := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext u v
  apply Complex.ofReal_injective
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, cycProj_ofReal]
  calc ∑ w : Fin ℓ,
        (1 / (ℓ : ℂ)) * (∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          cycMode ℓ a u * star (cycMode ℓ a w)) *
        ((1 / (ℓ : ℂ)) * (∑ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          cycMode ℓ b w * star (cycMode ℓ b v)))
      = (1 / (ℓ : ℂ)) ^ 2 * ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          ∑ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
            cycMode ℓ a u * star (cycMode ℓ b v) *
              ∑ w : Fin ℓ, cycMode ℓ b w * star (cycMode ℓ a w) := by
        have hw : ∀ w : Fin ℓ, (1 / (ℓ : ℂ)) * (∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ a u * star (cycMode ℓ a w)) * ((1 / (ℓ : ℂ)) * (∑ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ b w * star (cycMode ℓ b v))) = ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), ∑ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (1 / (ℓ : ℂ)) ^ 2 * (cycMode ℓ a u * star (cycMode ℓ b v) * (cycMode ℓ b w * star (cycMode ℓ a w))) := by
          intro w
          calc _ = (1 / (ℓ : ℂ)) ^ 2 * ((∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ a u * star (cycMode ℓ a w)) * (∑ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ b w * star (cycMode ℓ b v))) := by ring
            _ = _ := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hw]; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = _ := by
        have hinner : ∀ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
            ∑ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
              cycMode ℓ a u * star (cycMode ℓ b v) *
                ∑ w : Fin ℓ, cycMode ℓ b w * star (cycMode ℓ a w) =
              (ℓ : ℂ) * (cycMode ℓ a u * star (cycMode ℓ a v)) := by
          intro a ha
          have hterm : ∀ b ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
              cycMode ℓ a u * star (cycMode ℓ b v) *
                (∑ w : Fin ℓ, cycMode ℓ b w * star (cycMode ℓ a w)) =
              if b = a then (ℓ : ℂ) * (cycMode ℓ a u * star (cycMode ℓ a v)) else 0 := by
            intro b hb
            simp only [Finset.mem_Icc] at ha hb
            rw [cycMode_orthog hℓ1 b a (by omega)]
            split_ifs with hba
            · subst hba; ring
            · ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos ha]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        set S := ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ a u * star (cycMode ℓ a v)
        field_simp

lemma cycProj_trace {ℓ h : ℕ} (hℓ : 1 ≤ ℓ) :
    (cycProj ℓ h).trace = ((2 * h + 1 : ℕ) : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, cycProj, sub_self, cycKernel_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel₀ _ hℓ0

noncomputable def cycAdj (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  fun u v => if (u.val + 1) % ℓ = v.val ∨ (v.val + 1) % ℓ = u.val then 1 else 0

lemma cycAdj_mulVec_mode {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a : ℤ) (u : Fin ℓ) :
    ∑ v : Fin ℓ, (cycAdj ℓ u v : ℂ) * cycMode ℓ a v =
      (2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) : ℂ) * cycMode ℓ a u := by
  let v₁ : Fin ℓ := ⟨(u.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  let v₂ : Fin ℓ := ⟨(u.val + ℓ - 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hne : v₁ ≠ v₂ := by
    intro h
    have hv := congrArg Fin.val h; dsimp only [v₁, v₂] at hv
    have h1 : ((u.val + 1) % ℓ + 1) % ℓ = ((u.val + ℓ - 1) % ℓ + 1) % ℓ := by rw [hv]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show u.val + ℓ - 1 + 1 = u.val + ℓ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt, Nat.add_assoc] at h1
    by_cases hc : u.val + 2 < ℓ
    · rw [Nat.mod_eq_of_lt hc] at h1; omega
    · rw [show u.val + (1 + 1) = u.val + 2 by omega, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hadj : ∀ v : Fin ℓ, (u.val + 1) % ℓ = v.val ∨ (v.val + 1) % ℓ = u.val ↔
      v = v₁ ∨ v = v₂ := by
    intro v
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h.symm)
      · right; apply Fin.ext; dsimp only [v₂]
        rw [← h]
        by_cases hv : v.val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hv, show v.val + 1 + ℓ - 1 = v.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
        · have : v.val + 1 = ℓ := by omega
          rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; dsimp only [v₂]
        rw [Nat.mod_add_mod, show u.val + ℓ - 1 + 1 = u.val + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  have hsum : ∑ v : Fin ℓ, (cycAdj ℓ u v : ℂ) * cycMode ℓ a v =
      cycMode ℓ a v₁ + cycMode ℓ a v₂ := by
    have : ∀ v, (cycAdj ℓ u v : ℂ) * cycMode ℓ a v =
        if v ∈ ({v₁, v₂} : Finset (Fin ℓ)) then cycMode ℓ a v else 0 := by
      intro v; simp only [cycAdj, hadj, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> simp
    simp_rw [this]
    have hfeq : Finset.univ.filter (fun v : Fin ℓ => v ∈ ({v₁, v₂} : Finset (Fin ℓ))) = {v₁, v₂} := by ext v; simp
    rw [← Finset.sum_filter, hfeq, Finset.sum_pair hne]
  rw [hsum]
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : cycMode ℓ a v₁ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (ℓ : ℂ)) * cycMode ℓ a u := by
    simp only [cycMode, ← Complex.exp_add, v₁]
    by_cases hc : u.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hc]; congr 1; push_cast; ring
    · have hu : u.val + 1 = ℓ := by omega
      rw [hu, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div]
      have : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (ℓ : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (u.val : ℂ) / (ℓ : ℂ) =
          (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hu' : (u.val : ℂ) + 1 = (ℓ : ℂ) := by exact_mod_cast hu
        calc _ = 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((u.val : ℂ) + 1) / (ℓ : ℂ) := by ring
          _ = _ := by rw [hu']; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]; simp
  have hm2 : cycMode ℓ a v₂ =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (ℓ : ℂ))) * cycMode ℓ a u := by
    simp only [cycMode, ← Complex.exp_add, v₂]
    by_cases hc : u.val = 0
    · rw [hc, zero_add, Nat.mod_eq_of_lt (by omega), Nat.cast_zero, mul_zero, zero_div, add_zero]
      have hl1 : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hl1]
      have : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((ℓ : ℂ) - 1) / (ℓ : ℂ) =
          -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (ℓ : ℂ)) +
          (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · have hmod : (u.val + ℓ - 1) % ℓ = u.val - 1 := by
        rw [show u.val + ℓ - 1 = (u.val - 1) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hu1 : ((u.val - 1 : ℕ) : ℂ) = (u.val : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hu1]; congr 1; ring
  rw [hm1, hm2, ← add_mul]
  congr 1
  let θ : ℝ := 2 * Real.pi * (a : ℝ) / (ℓ : ℝ)
  have he1 : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (ℓ : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [he1, show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_cos θ]; simp only [θ]; push_cast; ring

lemma cycProj_mulVec_eigenvector {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) {v : Fin ℓ → ℝ} {μ : ℝ}
    (heig : (cycAdj ℓ).mulVec v = μ • v) :
    (cycProj ℓ (cycFreq lam ℓ)).mulVec v =
      if 2 * Real.cos (Real.pi * lam) < μ then v else 0 := by
  have ⟨h2lt, hiff, _⟩ := cycFreq_spec h0 h1 hℓ
  set h := cycFreq lam ℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  let s : ℤ := -((ℓ / 2 : ℕ) : ℤ)
  let J : Finset ℤ := Finset.Ico s (s + (ℓ : ℤ))
  have hsub : Finset.Icc (-(h : ℤ)) (h : ℤ) ⊆ J := by
    intro a ha
    simp only [Finset.mem_Icc, Finset.mem_Ico, J, s] at ha ⊢; omega
  let coeff : ℤ → ℂ := fun a => ∑ w : Fin ℓ, star (cycMode ℓ a w) * (v w : ℂ)
  have heig_coeff : ∀ a : ℤ,
      ((μ - 2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) * coeff a = 0 := by
    intro a
    have h1 : (μ : ℂ) * coeff a =
        ∑ w : Fin ℓ, star (cycMode ℓ a w) * (((cycAdj ℓ).mulVec v w : ℝ) : ℂ) := by
      simp only [coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw := congrFun heig w
      simp only [Pi.smul_apply, smul_eq_mul] at hw
      rw [hw]; push_cast; ring
    have h2 : ∑ w : Fin ℓ, star (cycMode ℓ a w) * (((cycAdj ℓ).mulVec v w : ℝ) : ℂ) =
        (2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) : ℂ) * coeff a := by
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ u : Fin ℓ, ∑ w : Fin ℓ,
            star (cycMode ℓ a w) * ((cycAdj ℓ w u : ℂ) * (v u : ℂ))
          = ∑ u : Fin ℓ,
              star (∑ w : Fin ℓ, (cycAdj ℓ u w : ℂ) * cycMode ℓ a w) * (v u : ℂ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hsym : cycAdj ℓ w u = cycAdj ℓ u w := by simp [cycAdj, or_comm]
            rw [hsym, star_mul]; simp only [RCLike.star_def, Complex.conj_ofReal]; ring
        _ = _ := by
            simp_rw [cycAdj_mulVec_mode hℓ a]
            simp only [coeff, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [star_mul]
            simp only [star_mul, RCLike.star_def, Complex.conj_ofReal, map_ofNat]; ring
    rw [Complex.ofReal_sub, sub_mul, h1, h2, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hgt_in : ∀ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      2 * Real.cos (Real.pi * lam) < 2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) := by
    intro a ha
    have hcos_abs : Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) =
        Real.cos (2 * Real.pi * (a.natAbs : ℝ) / (ℓ : ℝ)) := by
      have hca : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hca]
      rcases le_or_gt 0 (a : ℝ) with ha0 | ha0
      · rw [abs_of_nonneg ha0]
      · rw [abs_of_neg ha0, show 2 * Real.pi * -(a : ℝ) / (ℓ : ℝ) = -(2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) by ring, Real.cos_neg]
    rw [hcos_abs]
    have hlt_ang : 2 * Real.pi * (a.natAbs : ℝ) / (ℓ : ℝ) < Real.pi * lam := by
      rw [div_lt_iff₀ hℓp]
      rcases Nat.eq_zero_or_pos a.natAbs with hz | hp
      · simp [hz]; positivity
      · have hle : a.natAbs ≤ h := by simp only [Finset.mem_Icc] at ha; omega
        have := (hiff a.natAbs hp).mp hle
        nlinarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) hlt_ang
    linarith
  have hle_out : ∀ a ∈ J, a ∉ Finset.Icc (-(h : ℤ)) (h : ℤ) →
      2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) ≤ 2 * Real.cos (Real.pi * lam) := by
    intro a ha hna
    have hcos_abs : Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) =
        Real.cos (2 * Real.pi * (a.natAbs : ℝ) / (ℓ : ℝ)) := by
      have hca : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hca]
      rcases le_or_gt 0 (a : ℝ) with ha0 | ha0
      · rw [abs_of_nonneg ha0]
      · rw [abs_of_neg ha0, show 2 * Real.pi * -(a : ℝ) / (ℓ : ℝ) = -(2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) by ring, Real.cos_neg]
    rw [hcos_abs]
    simp only [Finset.mem_Ico, J, s, Finset.mem_Icc] at ha hna
    have hgt_h : h < a.natAbs := by omega
    have hle_half : 2 * a.natAbs ≤ ℓ := by omega
    have hge_lam : lam * (ℓ : ℝ) ≤ 2 * (a.natAbs : ℝ) := by
      by_contra hlt; push Not at hlt
      exact absurd ((hiff a.natAbs (by omega)).mpr hlt) (by omega)
    have h1' : Real.pi * lam ≤ 2 * Real.pi * (a.natAbs : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓp]; nlinarith [Real.pi_pos]
    have h2' : 2 * Real.pi * (a.natAbs : ℝ) / (ℓ : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hℓp]
      have : 2 * (a.natAbs : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hle_half
      nlinarith [Real.pi_pos]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2' h1'
    linarith
  have hmv : ∀ u : Fin ℓ, (((cycProj ℓ h).mulVec v u : ℝ) : ℂ) =
      (1 / (ℓ : ℂ)) * ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ a u * coeff a := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      cycProj_ofReal, coeff, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => by ring
  have hfull : ∀ u : Fin ℓ, (v u : ℂ) =
      (1 / (ℓ : ℂ)) * ∑ a ∈ J, cycMode ℓ a u * coeff a := by
    intro u
    have : (1 / (ℓ : ℂ)) * ∑ a ∈ J, cycMode ℓ a u * coeff a =
        ∑ w : Fin ℓ, ((1 / (ℓ : ℂ)) * ∑ a ∈ J, cycMode ℓ a u * star (cycMode ℓ a w)) * (v w : ℂ) := by
      simp only [coeff, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => by ring
    rw [this]
    have : ∀ w : Fin ℓ, ((1 / (ℓ : ℂ)) * ∑ a ∈ J, cycMode ℓ a u * star (cycMode ℓ a w)) * (v w : ℂ) = if u = w then (v w : ℂ) else 0 := fun w => by rw [cycMode_completeness hℓ1 s u w]; split_ifs <;> simp
    simp_rw [this]; simp
  ext u
  apply Complex.ofReal_injective
  rw [hmv u]
  split_ifs with hμ
  · rw [hfull u]
    congr 1
    refine Finset.sum_subset hsub fun a ha hna => ?_
    have hle := hle_out a ha hna
    have hne : ((μ - 2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    rw [(mul_eq_zero.mp (heig_coeff a)).resolve_left hne, mul_zero]
  · simp only [Pi.zero_apply, Complex.ofReal_zero]
    suffices ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), cycMode ℓ a u * coeff a = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hgt := hgt_in a ha
    have hne : ((μ - 2 * Real.cos (2 * Real.pi * (a : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    rw [(mul_eq_zero.mp (heig_coeff a)).resolve_left hne, mul_zero]

/-! ### Section 7: Circular distance and truncated cycle projection -/

def cycDist (ℓ : ℕ) (u v : Fin ℓ) : ℕ :=
  min ((u.val + ℓ - v.val) % ℓ) ((v.val + ℓ - u.val) % ℓ)

lemma cycDist_symm (ℓ : ℕ) (u v : Fin ℓ) : cycDist ℓ u v = cycDist ℓ v u :=
  min_comm _ _

lemma cycDist_self (ℓ : ℕ) (u : Fin ℓ) : cycDist ℓ u u = 0 := by
  simp [cycDist]

noncomputable def cycProjTrunc (ℓ h R : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  fun u v => if cycDist ℓ u v ≤ R then cycProj ℓ h u v else 0

lemma cycProjTrunc_isSymm (ℓ h R : ℕ) : (cycProjTrunc ℓ h R).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, cycProjTrunc, cycDist_symm ℓ v u,
    (cycProj_isSymm ℓ h).apply v u]

lemma cycProjTrunc_mulVec_mode {ℓ h R : ℕ} (hR : 1 ≤ R) (hℓR : 2 * R < ℓ) (b : ℤ) (u : Fin ℓ) :
    ∑ v : Fin ℓ, (cycProjTrunc ℓ h R u v : ℂ) * cycMode ℓ b v =
      (((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ) +
        2 * ∑ z ∈ Finset.Icc 1 R,
          cycKernel ℓ h (z : ℤ) * Real.cos (2 * Real.pi * (b : ℝ) * (z : ℝ) / (ℓ : ℝ)) : ℝ) *
        cycMode ℓ b u := by
  have hℓ1 : 1 ≤ ℓ := by omega
  let sh : ℤ → Fin ℓ := fun z =>
    ⟨(((u.val : ℤ) + z) % (ℓ : ℤ)).toNat, by
      have h1 := Int.emod_nonneg ((u.val : ℤ) + z) (by omega : (ℓ : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos ((u.val : ℤ) + z) (by omega : (0 : ℤ) < ℓ)
      exact (Int.toNat_lt h1).mpr h2⟩
  have hsh_inj : Set.InjOn sh (Finset.Icc (-(R : ℤ)) (R : ℤ)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hz₁ hz₂
    have hv := congrArg Fin.val heq; dsimp only [sh] at hv
    have hnn1 := Int.emod_nonneg ((u.val : ℤ) + z₁) (by omega : (ℓ : ℤ) ≠ 0)
    have hnn2 := Int.emod_nonneg ((u.val : ℤ) + z₂) (by omega : (ℓ : ℤ) ≠ 0)
    have hmod : ((u.val : ℤ) + z₁) % (ℓ : ℤ) = ((u.val : ℤ) + z₂) % (ℓ : ℤ) := by
      have e1 := Int.toNat_of_nonneg hnn1; have e2 := Int.toNat_of_nonneg hnn2; omega
    have hdvd : (ℓ : ℤ) ∣ (z₁ - z₂) := by
      have : (ℓ : ℤ) ∣ ((u.val : ℤ) + z₁) - ((u.val : ℤ) + z₂) :=
        Int.ModEq.dvd hmod.symm
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    obtain ⟨m, hm⟩ := hdvd
    have : m = 0 := by
      by_contra hm0
      have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
      have hna : (z₁ - z₂).natAbs = ℓ * m.natAbs := by
        rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
      have hlt : (z₁ - z₂).natAbs < ℓ := by omega
      nlinarith
    simp [this] at hm; omega
  have hsh_iff : ∀ v : Fin ℓ, cycDist ℓ u v ≤ R ↔
      v ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).image sh := by
    intro v
    simp only [cycDist, min_le_iff, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (h | h)
      · let r : ℕ := (u.val + ℓ - v.val) % ℓ
        have hrle : r ≤ R := h
        refine ⟨-(r : ℤ), ⟨by omega, by omega⟩, ?_⟩
        apply Fin.ext; dsimp only [sh]
        have hcong : ((u.val : ℤ) + -(r : ℤ)) % (ℓ : ℤ) = (v.val : ℤ) := by
          have hrZ : (r : ℤ) = ((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) % (ℓ : ℤ) := by
            have hc : ((u.val + ℓ - v.val : ℕ) : ℤ) = (u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ) := by have := v.isLt; omega
            rw [← hc]; exact_mod_cast (rfl : r = (u.val + ℓ - v.val) % ℓ)
          obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) - (r : ℤ)) :=
            ⟨((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) / (ℓ : ℤ), by rw [hrZ]; have := Int.ediv_mul_add_emod ((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) (ℓ : ℤ); ring_nf at this ⊢; linarith⟩
          rw [show (u.val : ℤ) + -(r : ℤ) = (v.val : ℤ) + (q - 1) * (ℓ : ℤ) by linarith,
            Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := v.isLt; omega)]
        rw [hcong]; exact Int.toNat_natCast v.val
      · let r : ℕ := (v.val + ℓ - u.val) % ℓ
        have hrle : r ≤ R := h
        refine ⟨(r : ℤ), ⟨by omega, by omega⟩, ?_⟩
        apply Fin.ext; dsimp only [sh]
        have hcong : ((u.val : ℤ) + (r : ℤ)) % (ℓ : ℤ) = (v.val : ℤ) := by
          have hrZ : (r : ℤ) = ((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) % (ℓ : ℤ) := by
            have hc : ((v.val + ℓ - u.val : ℕ) : ℤ) = (v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ) := by have := u.isLt; omega
            rw [← hc]; exact_mod_cast (rfl : r = (v.val + ℓ - u.val) % ℓ)
          obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) - (r : ℤ)) :=
            ⟨((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) / (ℓ : ℤ), by rw [hrZ]; have := Int.ediv_mul_add_emod ((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) (ℓ : ℤ); ring_nf at this ⊢; linarith⟩
          rw [show (u.val : ℤ) + (r : ℤ) = (v.val : ℤ) + (1 - q) * (ℓ : ℤ) by linarith,
            Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := v.isLt; omega)]
        rw [hcong]; exact Int.toNat_natCast v.val
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have hval : ((sh z).val : ℤ) = ((u.val : ℤ) + z) % (ℓ : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      let q : ℤ := ((u.val : ℤ) + z) / (ℓ : ℤ)
      have hdiv : ((sh z).val : ℤ) = (u.val : ℤ) + z - q * (ℓ : ℤ) := by
        rw [hval]; have := Int.ediv_mul_add_emod ((u.val : ℤ) + z) (ℓ : ℤ); linarith
      rcases le_or_gt 0 z with hzp | hzn
      · right
        have hmodZ : (((sh z).val + ℓ - u.val : ℕ) : ℤ) % (ℓ : ℤ) = z := by
          have hcast : (((sh z).val + ℓ - u.val : ℕ) : ℤ) = ((sh z).val : ℤ) + (ℓ : ℤ) - (u.val : ℤ) := by have := u.isLt; omega
          have hc : (((sh z).val + ℓ - u.val : ℕ) : ℤ) = z + (1 - q) * (ℓ : ℤ) := by rw [hcast, hdiv]; ring
          rw [hc, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hzp (by omega)]
        have hleZ : ((((sh z).val + ℓ - u.val) % ℓ : ℕ) : ℤ) ≤ (R : ℤ) := by
          rw [Int.natCast_emod, hmodZ]; exact hz2
        exact Int.ofNat_le.mp hleZ
      · left
        have hmodZ : ((u.val + ℓ - (sh z).val : ℕ) : ℤ) % (ℓ : ℤ) = -z := by
          have hcast : ((u.val + ℓ - (sh z).val : ℕ) : ℤ) = (u.val : ℤ) + (ℓ : ℤ) - ((sh z).val : ℤ) := by have := (sh z).isLt; omega
          have hc : ((u.val + ℓ - (sh z).val : ℕ) : ℤ) = -z + (1 + q) * (ℓ : ℤ) := by rw [hcast, hdiv]; ring
          rw [hc, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        have hleZ : (((u.val + ℓ - (sh z).val) % ℓ : ℕ) : ℤ) ≤ (R : ℤ) := by
          rw [Int.natCast_emod, hmodZ]; omega
        exact Int.ofNat_le.mp hleZ
  have hker_sh : ∀ z : ℤ, cycProj ℓ h u (sh z) = cycKernel ℓ h z := by
    intro z
    simp only [cycProj]
    have hval : ((sh z).val : ℤ) = ((u.val : ℤ) + z) % (ℓ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hdvd : (ℓ : ℤ) ∣ (((u.val : ℤ) - ((sh z).val : ℤ)) - (-z)) := by
      rw [hval]
      exact ⟨((u.val : ℤ) + z) / (ℓ : ℤ), by have := Int.ediv_mul_add_emod ((u.val : ℤ) + z) (ℓ : ℤ); ring_nf at this ⊢; linarith⟩
    obtain ⟨m, hm⟩ := hdvd
    have heq : (u.val : ℤ) - ((sh z).val : ℤ) = -z + m * (ℓ : ℤ) := by linarith
    rw [heq]
    have hper : ∀ k : ℤ, cycKernel ℓ h (-z + k * (ℓ : ℤ)) = cycKernel ℓ h (-z) := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [show -z + ((k : ℤ) + 1) * (ℓ : ℤ) = (-z + k * (ℓ : ℤ)) + (ℓ : ℤ) by ring,
          cycKernel_period hℓ1, ih]
      | pred k ih =>
        rw [← cycKernel_period hℓ1 h (-z + (-(k : ℤ) - 1) * (ℓ : ℤ)),
          show -z + (-(k : ℤ) - 1) * (ℓ : ℤ) + (ℓ : ℤ) = -z + -(k : ℤ) * (ℓ : ℤ) by ring, ih]
    rw [hper m, cycKernel_even]
  have hmode_sh : ∀ z : ℤ, cycMode ℓ b (sh z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (z : ℂ) / (ℓ : ℂ)) *
        cycMode ℓ b u := by
    intro z
    have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : ((sh z).val : ℤ) = ((u.val : ℤ) + z) % (ℓ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    let q : ℤ := ((u.val : ℤ) + z) / (ℓ : ℤ)
    have hrel : ((sh z).val : ℤ) = (u.val : ℤ) + z - (ℓ : ℤ) * q := by
      rw [hval]; linarith [Int.mul_ediv_add_emod ((u.val : ℤ) + z) (ℓ : ℤ)]
    have hrelC : ((sh z).val : ℂ) = (u.val : ℂ) + (z : ℂ) - (ℓ : ℂ) * (q : ℂ) := by
      exact_mod_cast hrel
    simp only [cycMode, hrelC, ← Complex.exp_add]
    have : 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) *
        ((u.val : ℂ) + (z : ℂ) - (ℓ : ℂ) * (q : ℂ)) / (ℓ : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (z : ℂ) / (ℓ : ℂ) +
         2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (u.val : ℂ) / (ℓ : ℂ)) +
        ((-b * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsum1 : ∑ v : Fin ℓ, (cycProjTrunc ℓ h R u v : ℂ) * cycMode ℓ b v =
      ∑ z ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (cycKernel ℓ h z : ℂ) * cycMode ℓ b (sh z) := by
    simp only [cycProjTrunc]
    have : ∀ v : Fin ℓ, ((if cycDist ℓ u v ≤ R then cycProj ℓ h u v else 0 : ℝ) : ℂ) *
        cycMode ℓ b v =
        if cycDist ℓ u v ≤ R then (cycProj ℓ h u v : ℂ) * cycMode ℓ b v else 0 := by
      intro v; split_ifs <;> simp
    simp_rw [this, ← Finset.sum_filter]
    have hfeq : Finset.univ.filter (fun v : Fin ℓ => cycDist ℓ u v ≤ R) =
        (Finset.Icc (-(R : ℤ)) (R : ℤ)).image sh := by
      ext v; simp [hsh_iff]
    rw [hfeq, Finset.sum_image hsh_inj]
    exact Finset.sum_congr rfl fun z _ => by rw [hker_sh z]
  rw [hsum1]
  simp_rw [hmode_sh, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hsplit : ∑ z ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (cycKernel ℓ h z : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (z : ℂ) / (ℓ : ℂ)) =
      (cycKernel ℓ h 0 : ℂ) +
      ∑ r ∈ Finset.Icc 1 R, (cycKernel ℓ h (r : ℤ) : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (r : ℂ) / (ℓ : ℂ)) +
         Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (r : ℂ) / (ℓ : ℂ)))) := by
    clear hsh_inj hsh_iff hker_sh hmode_sh hsum1 hℓR hR
    induction R with
    | zero => simp
    | succ k ih =>
      have h1 : Finset.Icc (-(((k + 1 : ℕ) : ℤ))) ((k + 1 : ℕ) : ℤ) =
          insert ((k + 1 : ℕ) : ℤ)
            (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        h2, Finset.sum_insert (by simp)]
      rw [cycKernel_even]
      have hneg_exp : 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) *
          ((-(((k + 1 : ℕ) : ℤ)) : ℤ) : ℂ) / (ℓ : ℂ) =
          -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * ((k + 1 : ℕ) : ℂ) / (ℓ : ℂ)) := by
        push_cast; ring
      rw [hneg_exp]; push_cast; ring
  rw [hsplit, cycKernel_zero]
  push_cast
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let θ : ℝ := 2 * Real.pi * (b : ℝ) * (r : ℝ) / (ℓ : ℝ)
  have he : 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (r : ℂ) / (ℓ : ℂ) =
      (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  rw [he, show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_cos θ]; simp only [θ]; push_cast; ring

/-! ### Section 8: Compactness of probability measures on `[0, 1]` -/

def SupportedProb (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0

lemma exists_supportedProb_of_finite_moments (target : ℕ → ℝ)
    (m : ℕ → ℕ) (vals : (n : ℕ) → Fin (m n) → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n)
    (hvals : ∀ᶠ n in atTop, ∀ r : Fin (m n), vals n r ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ j : ℕ, 0 < j →
      Tendsto (fun n : ℕ => (∑ r : Fin (m n), (vals n r) ^ j) / (m n : ℝ))
        atTop (𝓝 (target j))) :
    ∃ μ : Measure ℝ, SupportedProb μ ∧
      ∀ j : ℕ, 0 < j → ∫ x, x ^ j ∂μ = target j := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm.and hvals)
  let K := Set.Icc (0 : ℝ) 1
  have hzero : (0 : ℝ) ∈ K := ⟨le_rfl, zero_le_one⟩
  let νseq : ℕ → ProbabilityMeasure K := fun t =>
    let n := t + N₀
    have hpos : 0 < m n := (hN₀ n (Nat.le_add_left N₀ t)).1
    have hmem : ∀ r : Fin (m n), vals n r ∈ K := (hN₀ n (Nat.le_add_left N₀ t)).2
    let μ₀ : Measure K :=
      ((m n : ENNReal)⁻¹) • ∑ r : Fin (m n), Measure.dirac ⟨vals n r, hmem r⟩
    ⟨μ₀, ⟨by
      simp only [μ₀, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)⟩⟩
  obtain ⟨ν, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun t => Set.mem_univ (νseq t))
  let μ : Measure ℝ := (ν : Measure K).map Subtype.val
  have hmeas_val : Measurable (Subtype.val : K → ℝ) := measurable_subtype_coe
  have hprob : SupportedProb μ := by
    refine ⟨Measure.isProbabilityMeasure_map hmeas_val.aemeasurable, ?_⟩
    rw [Measure.map_apply hmeas_val isClosed_Icc.isOpen_compl.measurableSet]
    have : (Subtype.val : K → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext x; simp
    rw [this, measure_empty]
  refine ⟨μ, hprob, fun j hj => ?_⟩
  let fj : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K => (x : ℝ) ^ j, by fun_prop⟩
  have hint_tend : Tendsto (fun k => ∫ x : K, fj x ∂(νseq (φ k) : Measure K))
      atTop (𝓝 (∫ x : K, fj x ∂(ν : Measure K))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tend) fj
  have hint_eq : ∀ k : ℕ, ∫ x : K, fj x ∂(νseq (φ k) : Measure K) =
      (∑ r : Fin (m (φ k + N₀)), (vals (φ k + N₀) r) ^ j) / (m (φ k + N₀) : ℝ) := by
    intro k
    set n := φ k + N₀
    have hpos : 0 < m n := (hN₀ n (Nat.le_add_left N₀ (φ k))).1
    have hmem : ∀ r : Fin (m n), vals n r ∈ K := (hN₀ n (Nat.le_add_left N₀ (φ k))).2
    change ∫ x : K, fj x ∂(((m n : ENNReal)⁻¹) •
      ∑ r : Fin (m n), Measure.dirac (⟨vals n r, hmem r⟩ : K)) = _
    rw [integral_smul_measure, integral_finsetSum_measure
      (fun r _ => fj.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hdir : ∀ r : Fin (m n),
        ∫ x : K, fj x ∂(Measure.dirac (⟨vals n r, hmem r⟩ : K)) = (vals n r) ^ j := by
      intro r
      rw [integral_dirac]; rfl
    simp_rw [hdir]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  simp_rw [hint_eq] at hint_tend
  have hsub_tend : Tendsto
      (fun k : ℕ => (∑ r : Fin (m (φ k + N₀)), (vals (φ k + N₀) r) ^ j) / (m (φ k + N₀) : ℝ))
      atTop (𝓝 (target j)) :=
    (hmom j hj).comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
  have hlim_eq : ∫ x : K, fj x ∂(ν : Measure K) = target j :=
    tendsto_nhds_unique hint_tend hsub_tend
  have hmap_int : ∫ x : ℝ, x ^ j ∂μ = ∫ x : K, fj x ∂(ν : Measure K) := by
    rw [integral_map hmeas_val.aemeasurable
      ((continuous_pow j).aestronglyMeasurable)]
    rfl
  exact hmap_int.trans hlim_eq

/-! ### Section 9: Truncated cycle projection operator/Frobenius bounds and kernel limit -/

lemma opLe_cycProj {ℓ h : ℕ} (h2 : 2 * h < ℓ) : OpLe (cycProj ℓ h) 1 := by
  have hsym := cycProj_isSymm ℓ h
  have hidem := cycProj_mul_self h2
  refine ⟨hsym, zero_le_one, fun x => ?_⟩
  have h1 : ∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2 =
      dotProduct x ((cycProj ℓ h).mulVec x) := by
    set P := cycProj ℓ h
    have hP : ∀ u v, P u v = P v u := fun u v => hsym.apply v u
    calc ∑ u : Fin ℓ, (P.mulVec x u) ^ 2
        = ∑ u : Fin ℓ, P.mulVec x u * ∑ w : Fin ℓ, P u w * x w := by
          refine Finset.sum_congr rfl fun u _ => by rw [sq]; rfl
      _ = ∑ w : Fin ℓ, x w * ∑ u : Fin ℓ, P w u * P.mulVec x u := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ =>
            Finset.sum_congr rfl fun u _ => by rw [hP u w]; ring
      _ = dotProduct x ((P * P).mulVec x) := by
          rw [← Matrix.mulVec_mulVec]; rfl
      _ = dotProduct x (P.mulVec x) := by rw [hidem]
  have hcs := abs_dotProduct_le x ((cycProj ℓ h).mulVec x)
  have hnn : 0 ≤ ∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2 ≤
      Real.sqrt (∑ u : Fin ℓ, (x u) ^ 2) *
        Real.sqrt (∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2) := by
    calc _ = |dotProduct x ((cycProj ℓ h).mulVec x)| := by rw [← h1, abs_of_nonneg hnn]
      _ ≤ _ := hcs
  rw [one_pow, one_mul]
  by_cases hz : Real.sqrt (∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2) = 0
  · rw [(Real.sqrt_eq_zero hnn).mp hz]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hsp : 0 < Real.sqrt (∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    have hle' : Real.sqrt (∑ u : Fin ℓ, ((cycProj ℓ h).mulVec x u) ^ 2) ≤
        Real.sqrt (∑ u : Fin ℓ, (x u) ^ 2) := by
      nlinarith [Real.sq_sqrt hnn]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle' 2
    rwa [Real.sq_sqrt hnn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this

lemma frobSq_cycProj_le {ℓ h : ℕ} (h2 : 2 * h < ℓ) :
    frobSq (cycProj ℓ h) ≤ (ℓ : ℝ) := by
  have hsym := cycProj_isSymm ℓ h
  have hidem := cycProj_mul_self h2
  have heq : frobSq (cycProj ℓ h) = (cycProj ℓ h).trace := by
    calc frobSq (cycProj ℓ h)
        = ∑ u : Fin ℓ, ∑ v : Fin ℓ, cycProj ℓ h u v * cycProj ℓ h v u :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            rw [← hsym.apply u v]; ring
      _ = (cycProj ℓ h * cycProj ℓ h).trace := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = (cycProj ℓ h).trace := by rw [hidem]
  rw [heq, cycProj_trace (by omega)]
  exact_mod_cast (show 2 * h + 1 ≤ ℓ by omega)

lemma frobSq_cycProjTrunc_le {ℓ h : ℕ} (h2 : 2 * h < ℓ) (R : ℕ) :
    frobSq (cycProjTrunc ℓ h R) ≤ (ℓ : ℝ) := by
  refine le_trans ?_ (frobSq_cycProj_le h2)
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  simp only [cycProjTrunc]
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg _

lemma abs_cycKernel_le_half_inv {ℓ h r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ ℓ) :
    |cycKernel ℓ h (r : ℤ)| ≤ 1 / (2 * (r : ℝ)) := by
  have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hr2' : 2 * (r : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hr2
  let x : ℝ := Real.pi * (r : ℝ) / (ℓ : ℝ)
  have hx0 : 0 < x := by positivity
  have hxpi2 : x ≤ Real.pi / 2 := by
    dsimp only [x]; rw [div_le_iff₀ hℓp]; nlinarith [Real.pi_pos]
  have hsin_lb : 2 * (r : ℝ) / (ℓ : ℝ) ≤ Real.sin x := by
    have := Real.mul_le_sin hx0.le hxpi2
    calc 2 * (r : ℝ) / (ℓ : ℝ) = 2 / Real.pi * x := by dsimp only [x]; field_simp
      _ ≤ Real.sin x := this
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_lb
  have hdir := cycKernel_eq_dirichlet (by omega : 1 ≤ ℓ) h (z := (r : ℤ))
    (by simpa [x] using hsin_pos.ne')
  rw [hdir, Int.cast_natCast, abs_div, abs_of_pos (mul_pos hℓp hsin_pos)]
  calc |Real.sin (Real.pi * ((2 * h + 1 : ℕ) : ℝ) * (r : ℝ) / (ℓ : ℝ))| /
        ((ℓ : ℝ) * Real.sin x)
      ≤ 1 / ((ℓ : ℝ) * Real.sin x) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ 1 / (2 * (r : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc 2 * (r : ℝ) = (ℓ : ℝ) * (2 * (r : ℝ) / (ℓ : ℝ)) := by field_simp
          _ ≤ (ℓ : ℝ) * Real.sin x := mul_le_mul_of_nonneg_left hsin_lb hℓp.le

lemma frobSq_cycProj_sub_trunc_le {ℓ h R : ℕ} (hR : 1 ≤ R) (hℓ : 3 ≤ ℓ) :
    frobSq (cycProj ℓ h - cycProjTrunc ℓ h R) ≤ 2 * (ℓ : ℝ) / (R : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  unfold frobSq
  calc ∑ u : Fin ℓ, ∑ v : Fin ℓ, ((cycProj ℓ h - cycProjTrunc ℓ h R) u v) ^ 2
      ≤ ∑ _u : Fin ℓ, (2 * (1 / (R : ℝ))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hterm : ∀ v : Fin ℓ, ((cycProj ℓ h - cycProjTrunc ℓ h R) u v) ^ 2 ≤
            if R < cycDist ℓ u v then 1 / ((cycDist ℓ u v : ℝ) ^ 2) else 0 := by
          intro v
          simp only [Matrix.sub_apply, cycProjTrunc]
          by_cases hle : cycDist ℓ u v ≤ R
          · have hng : ¬ R < cycDist ℓ u v := by omega
            simp [hle, hng]
          · have hgt : R < cycDist ℓ u v := by omega
            simp only [hle, ↓reduceIte, sub_zero, hgt]
            set d := cycDist ℓ u v
            have hd1 : 1 ≤ d := by omega
            have hd2 : 2 * d ≤ ℓ := by
              rcases lt_trichotomy u.val v.val with h | h | h
              · have ha : (u.val + ℓ - v.val) % ℓ = u.val + ℓ - v.val :=
                  Nat.mod_eq_of_lt (by omega)
                have hb : (v.val + ℓ - u.val) % ℓ = v.val - u.val := by
                  rw [show v.val + ℓ - u.val = (v.val - u.val) + ℓ by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have := min_le_left ((u.val + ℓ - v.val) % ℓ) ((v.val + ℓ - u.val) % ℓ)
                have := min_le_right ((u.val + ℓ - v.val) % ℓ) ((v.val + ℓ - u.val) % ℓ)
                change d ≤ _ at *; omega
              · exfalso; have : d = 0 := by simp [Fin.ext h, d, cycDist]
                omega
              · have hb : (v.val + ℓ - u.val) % ℓ = v.val + ℓ - u.val :=
                  Nat.mod_eq_of_lt (by omega)
                have ha : (u.val + ℓ - v.val) % ℓ = u.val - v.val := by
                  rw [show u.val + ℓ - v.val = (u.val - v.val) + ℓ by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have := min_le_left ((u.val + ℓ - v.val) % ℓ) ((v.val + ℓ - u.val) % ℓ)
                have := min_le_right ((u.val + ℓ - u.val) % ℓ) ((v.val + ℓ - u.val) % ℓ)
                have h2' : d ≤ (v.val + ℓ - u.val) % ℓ := min_le_right _ _
                change d ≤ _ at *; omega
            have hkeq : |cycProj ℓ h u v| = |cycKernel ℓ h (d : ℤ)| := by
              simp only [cycProj]
              rcases lt_trichotomy u.val v.val with h | h | h
              · have ha : (u.val + ℓ - v.val) % ℓ = u.val + ℓ - v.val :=
                  Nat.mod_eq_of_lt (by omega)
                have hb : (v.val + ℓ - u.val) % ℓ = v.val - u.val := by
                  rw [show v.val + ℓ - u.val = (v.val - u.val) + ℓ by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rcases min_cases ((u.val + ℓ - v.val) % ℓ) ((v.val + ℓ - u.val) % ℓ) with
                  ⟨hm, _⟩ | ⟨hm, _⟩
                · have hd_eq : (d : ℤ) = (u.val : ℤ) - (v.val : ℤ) + (ℓ : ℤ) := by
                    change (d : ℕ) = _ at hm; rw [hm, ha]; omega
                  rw [hd_eq, cycKernel_period hℓ1]
                · have hd_eq : (d : ℤ) = -((u.val : ℤ) - (v.val : ℤ)) := by
                    change (d : ℕ) = _ at hm; rw [hm, hb]; omega
                  rw [hd_eq, cycKernel_even]
              · exfalso; have : d = 0 := by simp [Fin.ext h, d, cycDist]
                omega
              · have hb : (v.val + ℓ - u.val) % ℓ = v.val + ℓ - u.val :=
                  Nat.mod_eq_of_lt (by omega)
                have ha : (u.val + ℓ - v.val) % ℓ = u.val - v.val := by
                  rw [show u.val + ℓ - v.val = (u.val - v.val) + ℓ by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rcases min_cases ((u.val + ℓ - v.val) % ℓ) ((v.val + ℓ - u.val) % ℓ) with
                  ⟨hm, _⟩ | ⟨hm, _⟩
                · have hd_eq : (d : ℤ) = (u.val : ℤ) - (v.val : ℤ) := by
                    change (d : ℕ) = _ at hm; rw [hm, ha]; omega
                  rw [hd_eq]
                · have hd_eq : (d : ℤ) = -((u.val : ℤ) - (v.val : ℤ)) + (ℓ : ℤ) := by
                    change (d : ℕ) = _ at hm; rw [hm, hb]; omega
                  rw [hd_eq, cycKernel_period hℓ1, cycKernel_even]
            have hbd := abs_cycKernel_le_half_inv (h := h) hd1 hd2
            rw [← hkeq] at hbd
            have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
            have hbd' : |cycProj ℓ h u v| ≤ 1 / (d : ℝ) :=
              le_trans hbd (one_div_le_one_div_of_le hdp (by linarith))
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hbd' 2) (by ring_nf; exact le_rfl)
        refine le_trans (Finset.sum_le_sum fun v _ => hterm v) ?_
        rw [← Finset.sum_filter]
        have hcard2 : ∀ r ∈ Finset.Icc (R + 1) ℓ,
            (Finset.univ.filter (fun v : Fin ℓ => cycDist ℓ u v = r)).card ≤ 2 := by
          intro r hr
          by_cases hrlt : r < ℓ
          · let v₁ : Fin ℓ := ⟨(u.val + r) % ℓ, Nat.mod_lt _ (by omega)⟩
            let v₂ : Fin ℓ := ⟨(u.val + ℓ - r) % ℓ, Nat.mod_lt _ (by omega)⟩
            refine le_trans (Finset.card_le_card (s := _) (t := {v₁, v₂}) ?_) Finset.card_le_two
            intro v hv
            have hd : cycDist ℓ u v = r := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases min_eq_iff.mp hd with ⟨h1, _⟩ | ⟨h2, _⟩
            · right; apply Fin.ext; dsimp only [v₂]
              have hcong : ((u.val + ℓ - r : ℕ) : ℤ) % (ℓ : ℤ) = (v.val : ℤ) := by
                have hc1 : ((u.val + ℓ - r : ℕ) : ℤ) = (u.val : ℤ) + (ℓ : ℤ) - (r : ℤ) := by omega
                have hrZ : (r : ℤ) = ((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) % (ℓ : ℤ) := by
                  rw [← h1, Int.natCast_emod]
                  congr 1; have := v.isLt; omega
                obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) - (r : ℤ)) :=
                  ⟨((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) / (ℓ : ℤ), by
                    rw [hrZ]
                    have := Int.ediv_mul_add_emod ((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) (ℓ : ℤ)
                    ring_nf at this ⊢; linarith⟩
                rw [hc1, show (u.val : ℤ) + (ℓ : ℤ) - (r : ℤ) = (v.val : ℤ) + q * (ℓ : ℤ) by linarith,
                  Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := v.isLt; omega)]
              rw [← Int.natCast_emod] at hcong
              exact_mod_cast hcong.symm
            · left; apply Fin.ext; dsimp only [v₁]
              have hcong : ((u.val + r : ℕ) : ℤ) % (ℓ : ℤ) = (v.val : ℤ) := by
                have hc1 : ((u.val + r : ℕ) : ℤ) = (u.val : ℤ) + (r : ℤ) := by omega
                have hrZ : (r : ℤ) = ((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) % (ℓ : ℤ) := by
                  rw [← h2, Int.natCast_emod]
                  congr 1; have := u.isLt; omega
                obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) - (r : ℤ)) :=
                  ⟨((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) / (ℓ : ℤ), by
                    rw [hrZ]
                    have := Int.ediv_mul_add_emod ((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) (ℓ : ℤ)
                    ring_nf at this ⊢; linarith⟩
                rw [hc1, show (u.val : ℤ) + (r : ℤ) = (v.val : ℤ) + (1 - q) * (ℓ : ℤ) by linarith,
                  Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := v.isLt; omega)]
              rw [← Int.natCast_emod] at hcong
              exact_mod_cast hcong.symm
          · have hemp : Finset.univ.filter (fun v : Fin ℓ => cycDist ℓ u v = r) = ∅ := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              have : cycDist ℓ u v < ℓ :=
                lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ (by omega))
              omega
            rw [hemp]; simp
        calc ∑ v ∈ Finset.univ.filter (fun v : Fin ℓ => R < cycDist ℓ u v),
              (1 : ℝ) / ((cycDist ℓ u v : ℝ) ^ 2)
            = ∑ r ∈ Finset.Icc (R + 1) ℓ,
                ∑ v ∈ Finset.univ.filter (fun v : Fin ℓ => cycDist ℓ u v = r),
                  (1 : ℝ) / ((cycDist ℓ u v : ℝ) ^ 2) := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                  Finset.mem_Icc]
                refine ⟨fun h => ⟨cycDist ℓ u v, ⟨by omega,
                  (lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ (by omega))).le⟩, rfl⟩,
                  fun ⟨r, ⟨h, _⟩, he⟩ => by omega⟩
              · intro r₁ _ r₂ _ hne
                change Disjoint _ _; rw [Finset.disjoint_left]
                intro v h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
          _ ≤ ∑ r ∈ Finset.Icc (R + 1) ℓ, 2 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hcongr : ∀ v ∈ Finset.univ.filter (fun v : Fin ℓ => cycDist ℓ u v = r),
                  (1 : ℝ) / ((cycDist ℓ u v : ℝ) ^ 2) = 1 / ((r : ℝ) ^ 2) :=
                fun v hv => by rw [(Finset.mem_filter.mp hv).2]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2 r hr) (by positivity)
          _ = 2 * ∑ r ∈ Finset.Icc (R + 1) ℓ, (1 : ℝ) / ((r : ℝ) ^ 2) := by rw [Finset.mul_sum]
          _ ≤ 2 * (1 / (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le R ℓ hR) (by norm_num)
    _ = _ := by simp; ring

lemma inv_sin_sub_inv_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 4) :
    |1 / Real.sin x - 1 / x| ≤ x := by
  have hsin_lb : 2 / Real.pi * x ≤ Real.sin x :=
    Real.mul_le_sin hx0.le (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_lb
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0.le
  have hcube : x - x ^ 3 / 4 < Real.sin x := by have := Real.sin_gt_sub_cube hx0; linarith
  have heq : 1 / Real.sin x - 1 / x = (x - Real.sin x) / (x * Real.sin x) := by
    field_simp
  rw [heq, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_iff₀ (mul_pos hx0 hsin_pos)]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsin_half : x / 2 ≤ Real.sin x := by
    have : (1 : ℝ) / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith
  have : x * (x * (x / 2)) ≤ x * (x * Real.sin x) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin_half hx0.le) hx0.le
  nlinarith

lemma opLe_cycProjTrunc {ℓ h R : ℕ} (h2 : 2 * h < ℓ) (hR : 1 ≤ R) (hℓR : 4 * R ≤ ℓ) :
    OpLe (cycProjTrunc ℓ h R) 10 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hℓR' : 4 * (R : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓR
  refine opLe_of_quad_le (cycProjTrunc_isSymm ℓ h R) (by norm_num) fun x => ?_
  let ev : ℤ → ℝ := fun b =>
    ((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ) +
      2 * ∑ z ∈ Finset.Icc 1 R,
        cycKernel ℓ h (z : ℤ) * Real.cos (2 * Real.pi * (b : ℝ) * (z : ℝ) / (ℓ : ℝ))
  have hev_bd : ∀ b : ℤ, |ev b| ≤ 10 := by
    intro b
    let α₀ : ℝ := Real.pi * ((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ)
    let β : ℝ := 2 * Real.pi * (b : ℝ) / (ℓ : ℝ)
    let approx : ℕ → ℝ := fun z => Real.sin ((z : ℝ) * α₀) / (Real.pi * (z : ℝ))
    have hdiff : ∀ z ∈ Finset.Icc 1 R,
        |cycKernel ℓ h (z : ℤ) - approx z| ≤ Real.pi * (z : ℝ) / ((ℓ : ℝ) ^ 2) := by
      intro z hz
      have ⟨hz1, hzR⟩ := Finset.mem_Icc.mp hz
      have hzp : (0 : ℝ) < z := Nat.cast_pos.mpr hz1
      have hzR' : (z : ℝ) ≤ (R : ℝ) := by exact_mod_cast hzR
      let t : ℝ := Real.pi * (z : ℝ) / (ℓ : ℝ)
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ Real.pi / 4 := by
        dsimp only [t]; rw [div_le_iff₀ hℓp]; nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
      rw [cycKernel_eq_dirichlet hℓ1 h (by simpa [t] using hsin_pos.ne'), Int.cast_natCast]
      have hrew : Real.sin (Real.pi * ((2 * h + 1 : ℕ) : ℝ) * (z : ℝ) / (ℓ : ℝ)) /
          ((ℓ : ℝ) * Real.sin t) - approx z =
          Real.sin ((z : ℝ) * α₀) * ((1 / (ℓ : ℝ)) * (1 / Real.sin t - 1 / t)) := by
        have ha : Real.pi * ((2 * h + 1 : ℕ) : ℝ) * (z : ℝ) / (ℓ : ℝ) = (z : ℝ) * α₀ := by
          dsimp only [α₀]; ring
        have hlt : (ℓ : ℝ) * t = Real.pi * (z : ℝ) := by dsimp only [t]; field_simp
        dsimp only [approx]
        rw [ha, ← hlt]
        have hsne : Real.sin t ≠ 0 := hsin_pos.ne'
        have htne : t ≠ 0 := ht0.ne'
        field_simp
      change |Real.sin (Real.pi * ((2 * h + 1 : ℕ) : ℝ) * (z : ℝ) / (ℓ : ℝ)) /
        ((ℓ : ℝ) * Real.sin t) - approx z| ≤ _
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (ℓ : ℝ))]
      calc |Real.sin ((z : ℝ) * α₀)| * (1 / (ℓ : ℝ) * |1 / Real.sin t - 1 / t|)
          ≤ 1 * (1 / (ℓ : ℝ) * t) :=
            mul_le_mul (Real.abs_sin_le_one _)
              (mul_le_mul_of_nonneg_left (inv_sin_sub_inv_le ht0 ht1) (by positivity))
              (by positivity) zero_le_one
        _ = Real.pi * (z : ℝ) / ((ℓ : ℝ) ^ 2) := by dsimp only [t]; ring
    have herr_sum : |2 * ∑ z ∈ Finset.Icc 1 R,
        (cycKernel ℓ h (z : ℤ) - approx z) * Real.cos ((z : ℝ) * β)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |∑ z ∈ Finset.Icc 1 R,
              (cycKernel ℓ h (z : ℤ) - approx z) * Real.cos ((z : ℝ) * β)|
          ≤ 2 * ∑ z ∈ Finset.Icc 1 R,
              |(cycKernel ℓ h (z : ℤ) - approx z) * Real.cos ((z : ℝ) * β)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ 2 * ∑ _z ∈ Finset.Icc 1 R, Real.pi * (R : ℝ) / ((ℓ : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine Finset.sum_le_sum fun z hz => ?_
            rw [abs_mul]
            have hzR' : (z : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hz).2
            calc |cycKernel ℓ h (z : ℤ) - approx z| * |Real.cos ((z : ℝ) * β)|
                ≤ (Real.pi * (z : ℝ) / ((ℓ : ℝ) ^ 2)) * 1 :=
                  mul_le_mul (hdiff z hz) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ ≤ Real.pi * (R : ℝ) / ((ℓ : ℝ) ^ 2) := by
                  rw [mul_one]
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_left hzR' Real.pi_pos.le
        _ = 2 * Real.pi * ((R : ℝ) ^ 2) / ((ℓ : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]; ring
        _ ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have hsq : 16 * (R : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := by nlinarith
            nlinarith [Real.pi_lt_four, sq_nonneg (R : ℝ)]
    have hmain_sum : |2 * ∑ z ∈ Finset.Icc 1 R, approx z * Real.cos ((z : ℝ) * β)| ≤ 4 := by
      have hrew : 2 * ∑ z ∈ Finset.Icc 1 R, approx z * Real.cos ((z : ℝ) * β) =
          (1 / Real.pi) *
            ((∑ z ∈ Finset.Icc 1 R, Real.sin ((z : ℝ) * (α₀ + β)) / (z : ℝ)) +
             (∑ z ∈ Finset.Icc 1 R, Real.sin ((z : ℝ) * (α₀ - β)) / (z : ℝ))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        dsimp only [approx]
        have h1 : (z : ℝ) * (α₀ + β) = (z : ℝ) * α₀ + (z : ℝ) * β := by ring
        have h2 : (z : ℝ) * (α₀ - β) = (z : ℝ) * α₀ - (z : ℝ) * β := by ring
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hz0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hz).1; omega)
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        field_simp; ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
      have hg1 := gibbs_sin_sum_le (α₀ + β) R
      have hg2 := gibbs_sin_sum_le (α₀ - β) R
      have hsum := le_trans (abs_add_le _ _) (add_le_add hg1 hg2)
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith : |(∑ z ∈ Finset.Icc 1 R, Real.sin ((z : ℝ) * (α₀ + β)) / (z : ℝ)) + (∑ z ∈ Finset.Icc 1 R, Real.sin ((z : ℝ) * (α₀ - β)) / (z : ℝ))| ≤ 2 * (Real.pi + 1)) (by positivity)) ?_
      calc 1 / Real.pi * (2 * (Real.pi + 1))
          = 2 * (Real.pi + 1) / Real.pi := by ring
        _ ≤ 4 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have h0_bd : |((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hℓp]
      exact_mod_cast (show 2 * h + 1 ≤ ℓ by omega)
    have hsplit : ev b = ((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ) +
        (2 * ∑ z ∈ Finset.Icc 1 R,
          (cycKernel ℓ h (z : ℤ) - approx z) * Real.cos ((z : ℝ) * β)) +
        (2 * ∑ z ∈ Finset.Icc 1 R, approx z * Real.cos ((z : ℝ) * β)) := by
      dsimp only [ev, β]
      rw [add_assoc, ← mul_add, ← Finset.sum_add_distrib]; congr 2
      refine Finset.sum_congr rfl fun z _ => ?_
      have : 2 * Real.pi * (b : ℝ) * (z : ℝ) / (ℓ : ℝ) =
          (z : ℝ) * (2 * Real.pi * (b : ℝ) / (ℓ : ℝ)) := by ring
      rw [this]; ring
    rw [hsplit]
    have ha1 := abs_add_le
      (((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ) +
        2 * ∑ z ∈ Finset.Icc 1 R, (cycKernel ℓ h (z : ℤ) - approx z) * Real.cos ((z : ℝ) * β))
      (2 * ∑ z ∈ Finset.Icc 1 R, approx z * Real.cos ((z : ℝ) * β))
    have ha2 := abs_add_le (((2 * h + 1 : ℕ) : ℝ) / (ℓ : ℝ))
      (2 * ∑ z ∈ Finset.Icc 1 R, (cycKernel ℓ h (z : ℤ) - approx z) * Real.cos ((z : ℝ) * β))
    linarith
  -- Parseval in the complete orthogonal basis `cycMode ℓ b` for `b ∈ Ico 0 ℓ`
  let J := Finset.Ico (0 : ℤ) (0 + (ℓ : ℤ))
  let coeff : ℤ → ℂ := fun b => ∑ v : Fin ℓ, star (cycMode ℓ b v) * (x v : ℂ)
  have hparseval : (∑ u : Fin ℓ, (x u) ^ 2 : ℝ) =
      (1 / (ℓ : ℝ)) * ∑ b ∈ J, Complex.normSq (coeff b) := by
    have hC : ((∑ u : Fin ℓ, (x u) ^ 2 : ℝ) : ℂ) =
        (1 / (ℓ : ℂ)) * ∑ b ∈ J, coeff b * star (coeff b) := by
      have hrhs : (1 / (ℓ : ℂ)) * ∑ b ∈ J, coeff b * star (coeff b) =
          ∑ u : Fin ℓ, ∑ v : Fin ℓ,
            ((1 / (ℓ : ℂ)) * ∑ b ∈ J, cycMode ℓ b u * star (cycMode ℓ b v)) *
              ((x u : ℂ) * (x v : ℂ)) := by
        simp only [coeff, star_sum, star_mul, star_star]
        have hstarx : ∀ u : Fin ℓ, star (x u : ℂ) = (x u : ℂ) := fun u => Complex.conj_ofReal (x u)
        simp_rw [hstarx, mul_comm (x _ : ℂ) (cycMode ℓ _ _)]
        have hb : ∀ b ∈ J, (∑ v : Fin ℓ, star (cycMode ℓ b v) * (x v : ℂ)) *
            (∑ u : Fin ℓ, cycMode ℓ b u * (x u : ℂ)) =
            ∑ u : Fin ℓ, ∑ v : Fin ℓ,
              cycMode ℓ b u * star (cycMode ℓ b v) * ((x u : ℂ) * (x v : ℂ)) := by
          intro b _; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
        rw [Finset.sum_congr rfl hb]
        calc (1 / (ℓ : ℂ)) * ∑ b ∈ J, ∑ u : Fin ℓ, ∑ v : Fin ℓ,
                cycMode ℓ b u * star (cycMode ℓ b v) * ((x u : ℂ) * (x v : ℂ))
            = (1 / (ℓ : ℂ)) * ∑ u : Fin ℓ, ∑ v : Fin ℓ, ∑ b ∈ J,
                cycMode ℓ b u * star (cycMode ℓ b v) * ((x u : ℂ) * (x v : ℂ)) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_mul, mul_assoc]
      rw [hrhs]
      have hterm : ∀ u v : Fin ℓ,
          ((1 / (ℓ : ℂ)) * ∑ b ∈ J, cycMode ℓ b u * star (cycMode ℓ b v)) *
            ((x u : ℂ) * (x v : ℂ)) = if u = v then ((x u) ^ 2 : ℂ) else 0 := by
        intro u v; rw [cycMode_completeness hℓ1 0 u v]; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]; simp
    have := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at this
    rw [this]
    have hmul : ∀ b : ℤ, coeff b * star (coeff b) = (Complex.normSq (coeff b) : ℂ) :=
      fun b => Complex.mul_conj (coeff b)
    simp_rw [hmul]
    have : (1 / (ℓ : ℂ)) * ∑ b ∈ J, (Complex.normSq (coeff b) : ℂ) =
        (((1 / (ℓ : ℝ)) * ∑ b ∈ J, Complex.normSq (coeff b) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hquad : dotProduct x ((cycProjTrunc ℓ h R).mulVec x) =
      (1 / (ℓ : ℝ)) * ∑ b ∈ J, ev b * Complex.normSq (coeff b) := by
    have hC : ((dotProduct x ((cycProjTrunc ℓ h R).mulVec x) : ℝ) : ℂ) =
        (1 / (ℓ : ℂ)) * ∑ b ∈ J, (ev b : ℂ) * (coeff b * star (coeff b)) := by
      have hrhs : (1 / (ℓ : ℂ)) * ∑ b ∈ J, (ev b : ℂ) * (coeff b * star (coeff b)) =
          ∑ u : Fin ℓ, (x u : ℂ) *
            ∑ w : Fin ℓ, (cycProjTrunc ℓ h R u w : ℂ) *
              ∑ v : Fin ℓ,
                ((1 / (ℓ : ℂ)) * ∑ b ∈ J, cycMode ℓ b w * star (cycMode ℓ b v)) * (x v : ℂ) := by
        have hmode : ∀ b : ℤ, ∀ u : Fin ℓ, (ev b : ℂ) * cycMode ℓ b u =
            ∑ w : Fin ℓ, (cycProjTrunc ℓ h R u w : ℂ) * cycMode ℓ b w :=
          fun b u => (cycProjTrunc_mulVec_mode hR (by omega) b u).symm
        simp only [coeff, star_sum, star_mul, star_star]
        have hstarx : ∀ u : Fin ℓ, star (x u : ℂ) = (x u : ℂ) := fun u => Complex.conj_ofReal (x u)
        simp_rw [hstarx, mul_comm (x _ : ℂ) (cycMode ℓ _ _)]
        have hb : ∀ b ∈ J, (ev b : ℂ) *
            ((∑ v : Fin ℓ, star (cycMode ℓ b v) * (x v : ℂ)) *
             (∑ u : Fin ℓ, cycMode ℓ b u * (x u : ℂ))) =
            ∑ u : Fin ℓ, ∑ w : Fin ℓ, ∑ v : Fin ℓ,
              (x u : ℂ) * (cycProjTrunc ℓ h R u w : ℂ) *
                (cycMode ℓ b w * star (cycMode ℓ b v)) * (x v : ℂ) := by
          intro b _
          calc (ev b : ℂ) * ((∑ v : Fin ℓ, star (cycMode ℓ b v) * (x v : ℂ)) *
                  (∑ u : Fin ℓ, cycMode ℓ b u * (x u : ℂ)))
              = (∑ u : Fin ℓ, ((ev b : ℂ) * cycMode ℓ b u) * (x u : ℂ)) *
                  (∑ v : Fin ℓ, star (cycMode ℓ b v) * (x v : ℂ)) := by
                rw [mul_comm (∑ v : Fin ℓ, _), ← mul_assoc]
                congr 1; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ => by ring
            _ = ∑ u : Fin ℓ, ((ev b : ℂ) * cycMode ℓ b u) * (x u : ℂ) *
                  (∑ v : Fin ℓ, star (cycMode ℓ b v) * (x v : ℂ)) := Finset.sum_mul _ _ _
            _ = _ := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [hmode b u, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun v _ => by ring
        rw [Finset.sum_congr rfl hb]
        calc (1 / (ℓ : ℂ)) * ∑ b ∈ J, ∑ u : Fin ℓ, ∑ w : Fin ℓ, ∑ v : Fin ℓ,
                (x u : ℂ) * (cycProjTrunc ℓ h R u w : ℂ) *
                  (cycMode ℓ b w * star (cycMode ℓ b v)) * (x v : ℂ)
            = (1 / (ℓ : ℂ)) * ∑ u : Fin ℓ, ∑ w : Fin ℓ, ∑ v : Fin ℓ, ∑ b ∈ J,
                (x u : ℂ) * (cycProjTrunc ℓ h R u w : ℂ) *
                  (cycMode ℓ b w * star (cycMode ℓ b v)) * (x v : ℂ) := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              calc ∑ i ∈ J, (1 / (ℓ : ℂ)) *
                      ((x u : ℂ) * (cycProjTrunc ℓ h R u w : ℂ) *
                        (cycMode ℓ i w * star (cycMode ℓ i v)) * (x v : ℂ))
                  = ∑ i ∈ J, (x u : ℂ) * ((cycProjTrunc ℓ h R u w : ℂ) *
                      (((1 / (ℓ : ℂ)) * (cycMode ℓ i w * star (cycMode ℓ i v))) * (x v : ℂ))) :=
                    Finset.sum_congr rfl fun i _ => by ring
                _ = _ := by
                    rw [← Finset.mul_sum]; congr 1
                    rw [← Finset.mul_sum]; congr 1
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrhs]
      have hcomp : ∀ w : Fin ℓ,
          ∑ v : Fin ℓ, ((1 / (ℓ : ℂ)) * ∑ b ∈ J, cycMode ℓ b w * star (cycMode ℓ b v)) *
            (x v : ℂ) = (x w : ℂ) := by
        intro w
        have : ∀ v, ((1 / (ℓ : ℂ)) * ∑ b ∈ J, cycMode ℓ b w * star (cycMode ℓ b v)) * (x v : ℂ) =
            if w = v then (x v : ℂ) else 0 := fun v => by
          rw [cycMode_completeness hℓ1 0 w v]; split_ifs <;> simp
        simp_rw [this]; simp
      simp_rw [hcomp]
      simp [dotProduct, Matrix.mulVec]
    have := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at this
    rw [this]
    have hmul : ∀ b : ℤ, coeff b * star (coeff b) = (Complex.normSq (coeff b) : ℂ) :=
      fun b => Complex.mul_conj (coeff b)
    simp_rw [hmul]
    have : (1 / (ℓ : ℂ)) * ∑ b ∈ J, (ev b : ℂ) * (Complex.normSq (coeff b) : ℂ) =
        (((1 / (ℓ : ℝ)) * ∑ b ∈ J, ev b * Complex.normSq (coeff b) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hquad, hparseval, abs_mul, abs_of_pos (by positivity : 0 < 1 / (ℓ : ℝ)),
    show (10 : ℝ) * (1 / (ℓ : ℝ) * ∑ b ∈ J, Complex.normSq (coeff b)) = 1 / (ℓ : ℝ) * (10 * ∑ b ∈ J, Complex.normSq (coeff b)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hev_bd b) (Complex.normSq_nonneg _)

lemma cycKernel_tendsto_arcK {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (z : ℤ) :
    Tendsto (fun ℓ : ℕ => cycKernel ℓ (cycFreq lam ℓ) z) atTop (𝓝 (arcK lam z)) := by
  by_cases hz : z = 0
  · subst hz
    simp only [arcK, ↓reduceIte, cycKernel_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 3 (Nat.ceil (1 / ε) + 1), fun ℓ hℓ => ?_⟩
    have hℓ3 : 3 ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    have ⟨_, _, hbd⟩ := cycFreq_spec h0 h1 hℓ3
    rw [Real.dist_eq, show ((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) / (ℓ : ℝ) - lam =
      (((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) - lam * (ℓ : ℝ)) / (ℓ : ℝ) by field_simp,
      abs_div, abs_of_pos hℓp]
    calc _ ≤ 1 / (ℓ : ℝ) := div_le_div_of_nonneg_right hbd hℓp.le
      _ < ε := by
          rw [div_lt_iff₀ hℓp]
          have hgt : 1 / ε < (ℓ : ℝ) := by
            have h1' : Nat.ceil (1 / ε) < ℓ := by have := le_max_right 3 (Nat.ceil (1 / ε) + 1); omega
            exact lt_of_le_of_lt (Nat.le_ceil (1 / ε)) (Nat.cast_lt.mpr h1')
          linarith [(div_lt_iff₀ hε).mp hgt]
  · -- Reduce to `z > 0` by evenness
    suffices hpos : ∀ r : ℕ, 1 ≤ r →
        Tendsto (fun ℓ : ℕ => cycKernel ℓ (cycFreq lam ℓ) (r : ℤ)) atTop (𝓝 (arcK lam (r : ℤ))) by
      rcases Int.natAbs_eq z with he | he
      · conv => enter [1, x]; rw [he]
        conv => enter [3, 1]; rw [he]
        exact hpos z.natAbs (Int.natAbs_pos.mpr hz)
      · conv => enter [1, x]; rw [he, cycKernel_even]
        conv => enter [3, 1]; rw [he, arcK_even]
        exact hpos z.natAbs (Int.natAbs_pos.mpr hz)
    intro r hr1
    have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hratio : Tendsto (fun ℓ : ℕ => ((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) / (ℓ : ℝ))
        atTop (𝓝 lam) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 3 (Nat.ceil (1 / ε) + 1), fun ℓ hℓ => ?_⟩
      have hℓ3 : 3 ≤ ℓ := le_trans (le_max_left _ _) hℓ
      have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      have ⟨_, _, hbd⟩ := cycFreq_spec h0 h1 hℓ3
      rw [Real.dist_eq, show ((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) / (ℓ : ℝ) - lam =
        (((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) - lam * (ℓ : ℝ)) / (ℓ : ℝ) by field_simp,
        abs_div, abs_of_pos hℓp]
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right hbd hℓp.le) ?_
      rw [div_lt_iff₀ hℓp]
      have h1' : Nat.ceil (1 / ε) < ℓ := by have := le_max_right 3 (Nat.ceil (1 / ε) + 1); omega
      linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (Nat.le_ceil (1 / ε)) (Nat.cast_lt.mpr h1'))]
    have hnum : Tendsto
        (fun ℓ : ℕ => Real.sin (Real.pi * (((2 * cycFreq lam ℓ + 1 : ℕ) : ℝ) / (ℓ : ℝ)) * (r : ℝ)))
        atTop (𝓝 (Real.sin (Real.pi * lam * (r : ℝ)))) :=
      Real.continuous_sin.continuousAt.tendsto.comp
        ((hratio.const_mul Real.pi).mul_const (r : ℝ))
    have hden_inv : Tendsto
        (fun ℓ : ℕ => 1 / ((ℓ : ℝ) * Real.sin (Real.pi * (r : ℝ) / (ℓ : ℝ))))
        atTop (𝓝 (1 / (Real.pi * (r : ℝ)))) := by
      have hpir : (0 : ℝ) < Real.pi * (r : ℝ) := by positivity
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max (4 * r + 3) (Nat.ceil ((Real.pi * (r : ℝ)) / (Real.pi * (r : ℝ) * ε)) +
        Nat.ceil (1 / ε) + 1), fun ℓ hℓ => ?_⟩
      have hℓ4 : 4 * r + 3 ≤ ℓ := le_trans (le_max_left _ _) hℓ
      have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      let t : ℝ := Real.pi * (r : ℝ) / (ℓ : ℝ)
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ Real.pi / 4 := by
        dsimp only [t]; rw [div_le_iff₀ hℓp]
        have : 4 * (r : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 4 * r ≤ ℓ by omega)
        nlinarith [Real.pi_pos]
      have hdiff : |1 / ((ℓ : ℝ) * Real.sin t) - 1 / (Real.pi * (r : ℝ))| ≤
          Real.pi * (r : ℝ) / ((ℓ : ℝ) ^ 2) := by
        have hrew : 1 / ((ℓ : ℝ) * Real.sin t) - 1 / (Real.pi * (r : ℝ)) =
            (1 / (ℓ : ℝ)) * (1 / Real.sin t - 1 / t) := by
          have hlt' : (ℓ : ℝ) * t = Real.pi * (r : ℝ) := by dsimp only [t]; field_simp
          rw [← hlt']; have : (ℓ : ℝ) ≠ 0 := hℓp.ne'; have : t ≠ 0 := ht0.ne'; have : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne'; field_simp
        rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (ℓ : ℝ))]
        calc 1 / (ℓ : ℝ) * |1 / Real.sin t - 1 / t|
            ≤ 1 / (ℓ : ℝ) * t :=
              mul_le_mul_of_nonneg_left (inv_sin_sub_inv_le ht0 ht1) (by positivity)
          _ = Real.pi * (r : ℝ) / ((ℓ : ℝ) ^ 2) := by dsimp only [t]; ring
      rw [Real.dist_eq]
      refine lt_of_le_of_lt hdiff ?_
      have hle1 : Real.pi * (r : ℝ) / ((ℓ : ℝ) ^ 2) ≤ 1 / (ℓ : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hℓp]
        have : 4 * (r : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 4 * r ≤ ℓ by omega)
        have hpir_le : Real.pi * (r : ℝ) ≤ (ℓ : ℝ) := by nlinarith [Real.pi_lt_four]
        nlinarith
      refine lt_of_le_of_lt hle1 ?_
      rw [div_lt_iff₀ hℓp]
      have hgt : Nat.ceil (1 / ε) < ℓ := by
        have := le_max_right (4 * r + 3)
          (Nat.ceil ((Real.pi * (r : ℝ)) / (Real.pi * (r : ℝ) * ε)) + Nat.ceil (1 / ε) + 1)
        omega
      linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hgt))]
    have hprod := hnum.mul hden_inv
    simp only [arcK, hr0, ↓reduceIte, Int.cast_natCast]
    rw [show Real.sin (Real.pi * lam * (r : ℝ)) / (Real.pi * (r : ℝ)) =
      Real.sin (Real.pi * lam * (r : ℝ)) * (1 / (Real.pi * (r : ℝ))) by ring]
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * r + 3)] with ℓ hℓ
    have hℓp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    have hsin_pos : 0 < Real.sin (Real.pi * (r : ℝ) / (ℓ : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hℓp]
      have : (r : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show r < ℓ by omega)
      nlinarith [Real.pi_pos]
    rw [cycKernel_eq_dirichlet (by omega) _ (by simpa using hsin_pos.ne'), Int.cast_natCast]
    ring

/-! ### Section 10: Walk expansion, local moments, and Bernoulli & permutation limits -/

lemma matrix_pow_apply_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ∀ (r : ℕ) (a b : ι),
      (A ^ (r + 1)) a b =
        ∑ w : Fin r → ι,
          A a (if hr : 0 < r then w ⟨0, hr⟩ else b) *
          ∏ s : Fin r, A (w s) (if hs : s.val + 1 < r then w ⟨s.val + 1, hs⟩ else b)
  | 0, a, b => by simp
  | r + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_walks A r a]
    simp only [Finset.sum_mul]
    let term : (Fin (r + 1) → ι) → ℝ := fun w =>
      A a (if hr : 0 < r + 1 then w ⟨0, hr⟩ else b) *
        ∏ s : Fin (r + 1), A (w s) (if hs : s.val + 1 < r + 1 then w ⟨s.val + 1, hs⟩ else b)
    have hbij : ∑ f : Fin (r + 1) → ι, term f =
        ∑ q : ι × (Fin r → ι), term (Fin.snoc q.2 q.1) :=
      ((Fin.snocEquiv fun _ : Fin (r + 1) => ι).sum_comp term).symm
    symm; change ∑ f : Fin (r + 1) → ι, term f = _
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
    dsimp only [term]
    rw [Fin.prod_univ_castSucc]
    have h0 : (Fin.snoc w c : Fin (r + 1) → ι) ⟨0, Nat.zero_lt_succ r⟩ =
        if hr : 0 < r then w ⟨0, hr⟩ else c := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [Fin.snoc]
      · simp [hr, Fin.snoc]; rfl
    have hlast : (Fin.snoc w c : Fin (r + 1) → ι) (Fin.last r) = c := by simp [Fin.snoc]
    have hnl : ¬ (Fin.last r).val + 1 < r + 1 := by simp
    have hmid : ∏ s : Fin r,
        A ((Fin.snoc w c : Fin (r + 1) → ι) s.castSucc)
          (if hs : s.castSucc.val + 1 < r + 1 then (Fin.snoc w c : Fin (r + 1) → ι) ⟨s.castSucc.val + 1, hs⟩ else b) =
        ∏ s : Fin r, A (w s) (if hs : s.val + 1 < r then w ⟨s.val + 1, hs⟩ else c) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      have hlt1 : s.castSucc.val + 1 < r + 1 := by simp
      have hcs1 : (Fin.snoc w c : Fin (r + 1) → ι) s.castSucc = w s := by simp [Fin.snoc]
      rw [dif_pos hlt1, hcs1]
      rfl
    rw [dif_pos (Nat.zero_lt_succ r), h0, hmid, dif_neg hnl, hlast]
    ring

def nextFin {j : ℕ} (hj : 0 < j) (s : Fin j) : Fin j :=
  ⟨(s.val + 1) % j, Nat.mod_lt _ hj⟩

lemma trace_pow_eq_sum_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {j : ℕ} (hj : 0 < j) :
    (A ^ j).trace = ∑ w : Fin j → ι, ∏ s : Fin j, A (w s) (w (nextFin hj s)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [matrix_pow_apply_walks A r]
  rw [eq_comm, ← (Fin.consEquiv fun _ : Fin (r + 1) => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.cons_zero, nextFin, Fin.val_zero, zero_add]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [dif_pos hr]
      have hmod : 1 % (r + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have : (⟨1 % (r + 1), Nat.mod_lt _ hj⟩ : Fin (r + 1)) = (⟨0, hr⟩ : Fin r).succ :=
        Fin.ext hmod
      rw [this, Fin.cons_succ]
  · refine Finset.prod_congr rfl fun s _ => ?_
    rw [Fin.cons_succ]
    congr 1
    by_cases hs : s.val + 1 < r
    · rw [dif_pos hs]
      have : nextFin hj s.succ = (⟨s.val + 1, hs⟩ : Fin r).succ :=
        Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt (show s.val + 1 + 1 < r + 1 by omega)])
      rw [this, Fin.cons_succ]
    · rw [dif_neg hs]
      have : nextFin hj s.succ = 0 :=
        Fin.ext (by simp only [nextFin, Fin.val_succ, Fin.val_zero, show s.val + 1 + 1 = r + 1 by omega, Nat.mod_self])
      rw [this, Fin.cons_zero]

lemma trace_maskMat_pow_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (A : Matrix ι ι ℝ) {j : ℕ} (hj : 0 < j) :
    ((maskMat p A) ^ j).trace =
      ∑ w : Fin j → ι, (if ∀ s : Fin j, p (w s) then (1 : ℝ) else 0) *
        ∏ s : Fin j, A (w s) (w (nextFin hj s)) := by
  rw [trace_pow_eq_sum_walks (maskMat p A) hj]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hall : ∀ s : Fin j, p (w s)
  · rw [if_pos hall, one_mul]
    exact Finset.prod_congr rfl fun s _ => by simp [maskMat, hall s, hall (nextFin hj s)]
  · rw [if_neg hall, zero_mul]
    push Not at hall
    obtain ⟨s₀, hs₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [maskMat, hs₀])

lemma sum_bernoulli_superset {L : ℕ} (κ : ℝ) (W : Finset (Fin L)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => W ⊆ S),
      κ ^ S.card * (1 - κ) ^ (L - S.card) = κ ^ W.card := by
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => W ⊆ S),
      κ ^ S.card * (1 - κ) ^ (L - S.card) =
      κ ^ W.card * ∑ T ∈ Wᶜ.powerset, κ ^ T.card * (1 - κ) ^ (Wᶜ.card - T.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S \ W) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_compl.mpr hx.2
    · intro S₁ h1 S₂ h2 heq
      have hs1 : W ⊆ S₁ := (Finset.mem_filter.mp h1).2
      have hs2 : W ⊆ S₂ := (Finset.mem_filter.mp h2).2
      rw [← Finset.sdiff_union_of_subset hs1, heq, Finset.sdiff_union_of_subset hs2]
    · intro T hT
      have hsub : T ⊆ Wᶜ := Finset.mem_powerset.mp hT
      have hdisj : Disjoint T W := Finset.disjoint_left.mpr fun x hxT hxW =>
        (Finset.mem_compl.mp (hsub hxT)) hxW
      refine ⟨T ∪ W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
    · intro S hS
      have hsub : W ⊆ S := (Finset.mem_filter.mp hS).2
      have hcard : S.card = (S \ W).card + W.card := by
        rw [← Finset.card_sdiff_add_card_eq_card hsub]
      have hcompl : Wᶜ.card = L - W.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hsub2 : L - S.card = Wᶜ.card - (S \ W).card := by
        rw [hcompl, hcard]; omega
      rw [hsub2, hcard, pow_add]; ring
  rw [hbij]
  have hbinom : ∑ T ∈ Wᶜ.powerset, κ ^ T.card * (1 - κ) ^ (Wᶜ.card - T.card) =
      (κ + (1 - κ)) ^ Wᶜ.card := by
    rw [add_pow, Finset.sum_powerset_apply_card (fun k => κ ^ k * (1 - κ) ^ (Wᶜ.card - k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [nsmul_eq_mul, mul_comm, mul_left_comm]
  rw [hbinom, show κ + (1 - κ) = 1 by ring, one_pow, mul_one]

lemma bernoulli_matrix_expect {L : ℕ} (κ : ℝ) (A : Matrix (Fin L) (Fin L) ℝ)
    {j : ℕ} (hj : 0 < j) :
    ∑ S : Finset (Fin L),
      κ ^ S.card * (1 - κ) ^ (L - S.card) * ((maskMat (fun i => i ∈ S) A) ^ j).trace =
      ∑ w : Fin j → Fin L, κ ^ (Finset.univ.image w).card *
        ∏ s : Fin j, A (w s) (w (nextFin hj s)) := by
  simp_rw [trace_maskMat_pow_walks _ A hj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hterm : ∀ S : Finset (Fin L),
      κ ^ S.card * (1 - κ) ^ (L - S.card) *
        ((if ∀ s : Fin j, w s ∈ S then (1 : ℝ) else 0) *
          ∏ s : Fin j, A (w s) (w (nextFin hj s))) =
      (if Finset.univ.image w ⊆ S then κ ^ S.card * (1 - κ) ^ (L - S.card) else 0) *
        ∏ s : Fin j, A (w s) (w (nextFin hj s)) := by
    intro S
    have hiff : (∀ s : Fin j, w s ∈ S) ↔ Finset.univ.image w ⊆ S := by
      simp [Finset.image_subset_iff]
    by_cases h : Finset.univ.image w ⊆ S
    · rw [if_pos h, if_pos (hiff.mpr h), one_mul]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), zero_mul, mul_zero]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_filter, sum_bernoulli_superset]

noncomputable def walkBox (R j : ℕ) (hj : 0 < j) : Finset (Fin j → ℤ) :=
  (Fintype.piFinset fun _ : Fin j => Finset.Icc (-((j * R : ℕ) : ℤ)) ((j * R : ℕ) : ℤ)).filter
    fun d => d ⟨0, hj⟩ = 0 ∧ ∀ s : Fin j, (d s - d (nextFin hj s)).natAbs ≤ R

lemma walk_in_range_of_steps {R j : ℕ} (hj : 0 < j) {d : Fin j → ℤ}
    (hd0 : d ⟨0, hj⟩ = 0)
    (hstep : ∀ s : Fin j, (d s - d (nextFin hj s)).natAbs ≤ R) (s : Fin j) :
    (d s).natAbs ≤ j * R := by
  have hind : ∀ t : ℕ, (ht : t < j) → (d ⟨t, ht⟩).natAbs ≤ t * R := by
    intro t
    induction t with
    | zero => intro _; simp [hd0]
    | succ t ih =>
      intro ht
      have ht' : t < j := by omega
      have hih := ih ht'
      have hst := hstep ⟨t, ht'⟩
      have hnxt : nextFin hj ⟨t, ht'⟩ = ⟨t + 1, ht⟩ :=
        Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt ht])
      rw [hnxt] at hst
      have : (d ⟨t + 1, ht⟩).natAbs ≤ (d ⟨t, ht'⟩).natAbs + R := by omega
      calc (d ⟨t + 1, ht⟩).natAbs ≤ t * R + R := by omega
        _ = (t + 1) * R := by ring
  exact le_trans (hind s.val s.isLt) (Nat.mul_le_mul_right R s.isLt.le)

noncomputable def localMomentTrunc (κ lam : ℝ) (R j : ℕ) (hj : 0 < j) : ℝ :=
  ∑ d ∈ walkBox R j hj,
    κ ^ (Finset.univ.image d).card * ∏ s : Fin j, arcK lam (d s - d (nextFin hj s))

noncomputable def bernoulliTraceTrunc (κ lam : ℝ) (R L j : ℕ) : ℝ :=
  (∑ S : Finset (Fin L),
    κ ^ S.card * (1 - κ) ^ (L - S.card) *
      ((maskMat (fun i : Fin L => i ∈ S) (toeplitzArcTrunc lam R L)) ^ j).trace) / (L : ℝ)

lemma bernoulliTraceTrunc_tendsto {κ lam : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (R : ℕ) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun L : ℕ => bernoulliTraceTrunc κ lam R L j)
      atTop (𝓝 (localMomentTrunc κ lam R j hj)) := by
  let B : ℕ := j * R
  have hfiber : ∀ (L : ℕ) (u₀ : Fin L), B ≤ u₀.val → u₀.val + B < L →
      ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
        κ ^ (Finset.univ.image w).card *
          ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)) =
      localMomentTrunc κ lam R j hj := by
    intro L u₀ hlo hhi
    let good : Finset (Fin j → Fin L) :=
      Finset.univ.filter fun w : Fin j → Fin L =>
        w ⟨0, hj⟩ = u₀ ∧ ∀ s : Fin j, ((w s).val - (w (nextFin hj s)).val : ℤ).natAbs ≤ R
    have hrestrict : ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
        κ ^ (Finset.univ.image w).card *
          ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)) =
        ∑ w ∈ good, κ ^ (Finset.univ.image w).card *
          ∏ s : Fin j, arcK lam (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ)) := by
      rw [← Finset.sum_subset (s₁ := good)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩)]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hst := (Finset.mem_filter.mp hw).2.2
        congr 1
        exact Finset.prod_congr rfl fun s _ => by
          simp only [toeplitzArcTrunc, arcTrunc, if_pos (hst s)]
      · intro w hw hng
        have hw0 := (Finset.mem_filter.mp hw).2
        have hnot : ¬ ∀ s : Fin j, (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ)).natAbs ≤ R :=
          fun h => hng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, h⟩)
        push Not at hnot
        obtain ⟨s₀, hs₀⟩ := hnot
        have : ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s₀)
            (by simp [toeplitzArcTrunc, arcTrunc, show ¬ (((w s₀).val : ℤ) - ((w (nextFin hj s₀)).val : ℤ)).natAbs ≤ R by omega])
        rw [this, mul_zero]
    rw [hrestrict]
    unfold localMomentTrunc
    refine Finset.sum_bij (fun w _ s => ((w s).val : ℤ) - (u₀.val : ℤ)) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw0, hst⟩ := (Finset.mem_filter.mp hw).2
      have hd0 : ((w ⟨0, hj⟩).val : ℤ) - (u₀.val : ℤ) = 0 := by simp [hw0]
      have hdst : ∀ s : Fin j,
          ((((w s).val : ℤ) - (u₀.val : ℤ)) -
           (((w (nextFin hj s)).val : ℤ) - (u₀.val : ℤ))).natAbs ≤ R := by
        intro s; simpa using hst s
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s => ?_, hd0, hdst⟩
      have hna := walk_in_range_of_steps hj hd0 hdst s
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro w₁ h1 w₂ h2 heq
      ext s
      have := congrFun heq s; omega
    · intro d hd
      obtain ⟨hbox, hd0, hdst⟩ := Finset.mem_filter.mp hd
      have hbd : ∀ s : Fin j, 0 ≤ (u₀.val : ℤ) + d s ∧ (u₀.val : ℤ) + d s < (L : ℤ) := by
        intro s
        have hs := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox s)
        have : B = j * R := rfl; omega
      let w : Fin j → Fin L := fun s =>
        ⟨((u₀.val : ℤ) + d s).toNat, (Int.toNat_lt (hbd s).1).mpr (hbd s).2⟩
      have hval : ∀ s, ((w s).val : ℤ) = (u₀.val : ℤ) + d s :=
        fun s => Int.toNat_of_nonneg (hbd s).1
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · apply Fin.ext; have := hval ⟨0, hj⟩; rw [hd0, add_zero] at this; exact_mod_cast this
      · intro s; rw [hval s, hval (nextFin hj s)]
        simpa using hdst s
      · ext s; rw [hval s]; ring
    · intro w _
      congr 1
      · congr 1
        refine Finset.card_bij (fun x _ => (x.val : ℤ) - (u₀.val : ℤ)) ?_ ?_ ?_
        · intro x hx
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
        · intro x₁ _ x₂ _ h; exact Fin.ext (by omega)
        · intro z hz
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
          exact ⟨w s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, rfl⟩
      · exact Finset.prod_congr rfl fun s _ => by congr 1; ring
  -- Bound each boundary fiber `u₀` crudely by `(walkBox R j hj).card + 1`
  let M : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ j
  have hfiber_bd : ∀ (L : ℕ) (u₀ : Fin L),
      |∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
        κ ^ (Finset.univ.image w).card *
          ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))| ≤ M := by
    intro L u₀
    let good : Finset (Fin j → Fin L) :=
      Finset.univ.filter fun w : Fin j → Fin L =>
        w ⟨0, hj⟩ = u₀ ∧ ∀ s : Fin j, (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ)).natAbs ≤ R
    have hcard_good : good.card ≤ (2 * R + 1) ^ j := by
      let stepMap : (Fin j → Fin L) → (Fin j → Finset.Icc (-(R : ℤ)) (R : ℤ)) := fun w s =>
        if hs : (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ)).natAbs ≤ R then
          ⟨((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        else ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hinj : Set.InjOn stepMap good := by
        intro w₁ h1 w₂ h2 heq
        obtain ⟨hw1, hs1⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        obtain ⟨hw2, hs2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        have hind : ∀ t : ℕ, (ht : t < j) → w₁ ⟨t, ht⟩ = w₂ ⟨t, ht⟩ := by
          intro t
          induction t with
          | zero => intro _; exact hw1.trans hw2.symm
          | succ t ih =>
            intro ht
            have ht' : t < j := by omega
            have hih := ih ht'
            have hstep := congrArg Subtype.val (congrFun heq ⟨t, ht'⟩)
            simp only [stepMap, dif_pos (hs1 ⟨t, ht'⟩), dif_pos (hs2 ⟨t, ht'⟩)] at hstep
            have hnxt : nextFin hj ⟨t, ht'⟩ = ⟨t + 1, ht⟩ :=
              Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt ht])
            rw [hnxt, hih] at hstep
            exact Fin.ext (by omega)
        ext s; exact congrArg Fin.val (hind s.val s.isLt)
      calc good.card ≤ Fintype.card (Fin j → Finset.Icc (-(R : ℤ)) (R : ℤ)) :=
            Finset.card_le_card_of_injOn stepMap (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        _ = (2 * R + 1) ^ j := by
            simp only [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
            congr 1; omega
    calc |∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
            κ ^ (Finset.univ.image w).card *
              ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))|
        = |∑ w ∈ good, κ ^ (Finset.univ.image w).card *
            ∏ s : Fin j, arcK lam (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ))| := by
          congr 1
          rw [← Finset.sum_subset (s₁ := good)
            (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩)]
          · exact Finset.sum_congr rfl fun w hw => by
              congr 1; exact Finset.prod_congr rfl fun s _ => by
                simp [toeplitzArcTrunc, arcTrunc, (Finset.mem_filter.mp hw).2.2 s]
          · intro w hw hng
            have hw0 := (Finset.mem_filter.mp hw).2
            have hnot : ¬ ∀ s, (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ)).natAbs ≤ R :=
              fun h => hng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, h⟩)
            push Not at hnot; obtain ⟨s₀, hs₀⟩ := hnot
            have : ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ s₀)
                (by simp [toeplitzArcTrunc, arcTrunc, show ¬ (((w s₀).val : ℤ) - ((w (nextFin hj s₀)).val : ℤ)).natAbs ≤ R by omega])
            rw [this, mul_zero]
      _ ≤ ∑ _w ∈ good, (1 : ℝ) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
          rw [abs_mul, abs_of_pos (pow_pos hκ0 _), Finset.abs_prod]
          have hk : κ ^ (Finset.univ.image w).card ≤ 1 := pow_le_one₀ hκ0.le hκ1.le
          have hp : ∏ s : Fin j, |arcK lam (((w s).val : ℤ) - ((w (nextFin hj s)).val : ℤ))| ≤ 1 :=
            Finset.prod_le_one (fun _ _ => abs_nonneg _)
              (fun _ _ => abs_arcK_le_one hlam0 hlam1 _)
          exact le_trans (mul_le_mul hk hp (by positivity) zero_le_one) (by norm_num)
      _ ≤ M := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, M]
          exact_mod_cast hcard_good
  have hloc_bd : |localMomentTrunc κ lam R j hj| ≤ M := by
    have hL : B + B < 2 * B + 1 := by omega
    let u₀ : Fin (2 * B + 1) := ⟨B, by omega⟩
    rw [← hfiber (2 * B + 1) u₀ le_rfl hL]
    exact hfiber_bd (2 * B + 1) u₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := (2 * (B : ℝ) + 1) * (2 * M + 1)
  have hCp : 0 < C := by positivity
  refine ⟨max (2 * B + 2) (Nat.ceil (C / ε) + 1), fun L hL => ?_⟩
  have hL1 : 2 * B + 2 ≤ L := le_trans (le_max_left _ _) hL
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq]
  unfold bernoulliTraceTrunc
  rw [bernoulli_matrix_expect κ _ hj]
  have hpart : ∑ w : Fin j → Fin L,
      κ ^ (Finset.univ.image w).card *
        ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)) =
      ∑ u₀ : Fin L,
        ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
          κ ^ (Finset.univ.image w).card *
            ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro w h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  have hdiff : (∑ u₀ : Fin L,
      ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
        κ ^ (Finset.univ.image w).card *
          ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))) / (L : ℝ) -
      localMomentTrunc κ lam R j hj =
      (∑ u₀ : Fin L,
        ((∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
          κ ^ (Finset.univ.image w).card *
            ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))) -
          localMomentTrunc κ lam R j hj)) / (L : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hLp.ne']
  rw [hdiff, abs_div, abs_of_pos hLp]
  let bad : Finset (Fin L) := Finset.univ.filter fun u₀ : Fin L => ¬(B ≤ u₀.val ∧ u₀.val + B < L)
  have hbad_card : bad.card ≤ 2 * B := by
    let b1 : Finset (Fin L) := Finset.univ.filter fun u₀ : Fin L => u₀.val < B
    let b2 : Finset (Fin L) := Finset.univ.filter fun u₀ : Fin L => L - B ≤ u₀.val
    have hsub : bad ⊆ b1 ∪ b2 := by
      intro u hu; simp only [bad, b1, b2, Finset.mem_filter, Finset.mem_union,
        Finset.mem_univ, true_and] at hu ⊢; omega
    have hc1 : b1.card ≤ B := by
      calc b1.card ≤ (Finset.range B).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun u hu => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2))
              (fun _ _ _ _ => Fin.ext)
        _ = B := Finset.card_range B
    have hc2 : b2.card ≤ B := by
      calc b2.card ≤ (Finset.range B).card :=
            Finset.card_le_card_of_injOn (fun u : Fin L => u.val - (L - B))
              (fun u hu => Finset.mem_coe.mpr (Finset.mem_range.mpr (by
                have := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2; dsimp only; omega)))
              (fun u₁ h1 u₂ h2 heq => Fin.ext (by
                have := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
                have := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
                dsimp only at heq; omega))
        _ = B := Finset.card_range B
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hnum_le : |∑ u₀ : Fin L,
      ((∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
        κ ^ (Finset.univ.image w).card *
          ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))) -
        localMomentTrunc κ lam R j hj)| ≤ C := by
    calc _ ≤ ∑ u₀ : Fin L,
          |(∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
            κ ^ (Finset.univ.image w).card *
              ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))) -
            localMomentTrunc κ lam R j hj| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u₀ ∈ bad,
          |(∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
            κ ^ (Finset.univ.image w).card *
              ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s))) -
            localMomentTrunc κ lam R j hj| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u₀ _ hnb => ?_
          have hok : B ≤ u₀.val ∧ u₀.val + B < L := by
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnb
            exact hnb
          rw [hfiber L u₀ hok.1 hok.2, sub_self, abs_zero]
      _ ≤ ∑ _u₀ ∈ bad, (2 * M) := by
          refine Finset.sum_le_sum fun u₀ _ => ?_
          have h1 := hfiber_bd L u₀
          have h3 := abs_sub_le
            (∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin L => w ⟨0, hj⟩ = u₀),
              κ ^ (Finset.univ.image w).card *
                ∏ s : Fin j, toeplitzArcTrunc lam R L (w s) (w (nextFin hj s)))
            0 (localMomentTrunc κ lam R j hj)
          simp only [sub_zero, zero_sub, abs_neg] at h3
          linarith
      _ ≤ C := by
          simp only [Finset.sum_const, nsmul_eq_mul, C]
          have hbc : (bad.card : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hbad_card
          have hMnn : 0 ≤ M := by positivity
          have : (bad.card : ℝ) * (2 * M) ≤ (2 * (B : ℝ)) * (2 * M) := mul_le_mul_of_nonneg_right hbc (by positivity)
          nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum_le hLp.le) ?_
  rw [div_lt_iff₀ hLp]
  have hgt : Nat.ceil (C / ε) < L := by
    have := le_max_right (2 * B + 2) (Nat.ceil (C / ε) + 1); omega
  linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hgt))]

noncomputable def truncErrConst (j : ℕ) : ℝ :=
  10 * (j : ℝ) * (10 : ℝ) ^ (j - 2)

lemma bernoulliTrace_sub_trunc_le {κ lam : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {R L j : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hj : 0 < j) :
    |OMA.S_mo_480034.bernoulliTrace κ lam L j - bernoulliTraceTrunc κ lam R L j| ≤
      truncErrConst j / Real.sqrt (R : ℝ) := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hmask_eq : ∀ S : Finset (Fin L),
      OMA.S_mo_480034.maskedKernel lam S = maskMat (fun i => i ∈ S) (toeplitzArc lam L) := by
    intro S; ext i r; rfl
  have hperS : ∀ S : Finset (Fin L),
      |((maskMat (fun i => i ∈ S) (toeplitzArc lam L)) ^ j).trace -
       ((maskMat (fun i => i ∈ S) (toeplitzArcTrunc lam R L)) ^ j).trace| ≤
      (L : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) := by
    intro S
    by_cases hj1 : j = 1
    · subst hj1
      have hteq : (maskMat (fun i => i ∈ S) (toeplitzArc lam L)).trace =
          (maskMat (fun i => i ∈ S) (toeplitzArcTrunc lam R L)).trace :=
        Finset.sum_congr rfl fun i _ => by simp [Matrix.diag, maskMat, toeplitzArc, toeplitzArcTrunc, arcTrunc]
      simp only [pow_one, hteq, sub_self, abs_zero]
      unfold truncErrConst; positivity
    · have hj2 : 2 ≤ j := by omega
      set A := maskMat (fun i => i ∈ S) (toeplitzArc lam L)
      set B := maskMat (fun i => i ∈ S) (toeplitzArcTrunc lam R L)
      have hA : OpLe A 10 := opLe_maskMat _ (opLe_mono (opLe_toeplitzArc hlam0 hlam1 L) (by norm_num))
      have hB : OpLe B 10 := opLe_maskMat _ (opLe_toeplitzArcTrunc hlam0 hlam1 R L)
      have htr := trace_pow_sub_le_frob hA hB (by norm_num) hj2
      have hfA : Real.sqrt (frobSq A) ≤ Real.sqrt (5 * (L : ℝ)) :=
        Real.sqrt_le_sqrt (le_trans (frobSq_maskMat_le _ _) (frobSq_toeplitzArc_le hlam0 hlam1 L))
      have hfB : Real.sqrt (frobSq B) ≤ Real.sqrt (5 * (L : ℝ)) :=
        Real.sqrt_le_sqrt (le_trans (frobSq_maskMat_le _ _) (frobSq_toeplitzArcTrunc_le hlam0 hlam1 R L))
      have hfD : Real.sqrt (frobSq (A - B)) ≤ Real.sqrt (2 * (L : ℝ) / (R : ℝ)) := by
        apply Real.sqrt_le_sqrt
        rw [← maskMat_sub]
        exact le_trans (frobSq_maskMat_le _ _) (frobSq_toeplitzArc_sub_trunc_le lam hR L)
      refine le_trans htr ?_
      have hprod : Real.sqrt (frobSq (A - B)) * (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) ≤
          Real.sqrt (2 * (L : ℝ) / (R : ℝ)) * (2 * Real.sqrt (5 * (L : ℝ))) :=
        mul_le_mul hfD (by linarith) (by positivity) (by positivity)
      have hsimp : Real.sqrt (2 * (L : ℝ) / (R : ℝ)) * (2 * Real.sqrt (5 * (L : ℝ))) ≤
          10 * (L : ℝ) / Real.sqrt (R : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
        have hsqL : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLp.le
        have h25 : 2 * (Real.sqrt 2 * Real.sqrt 5) ≤ 10 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 5 = 10 by norm_num]
          have : Real.sqrt 10 ≤ 5 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; apply Real.sqrt_le_sqrt; norm_num
          linarith
        calc (Real.sqrt 2 * Real.sqrt (L : ℝ) / Real.sqrt (R : ℝ)) * (2 * (Real.sqrt 5 * Real.sqrt (L : ℝ)))
            = (2 * (Real.sqrt 2 * Real.sqrt 5)) * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) / Real.sqrt (R : ℝ) := by ring
          _ = (2 * (Real.sqrt 2 * Real.sqrt 5)) * (L : ℝ) / Real.sqrt (R : ℝ) := by rw [hsqL]
          _ ≤ 10 * (L : ℝ) / Real.sqrt (R : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h25 hLp.le) (Real.sqrt_nonneg _)
      calc (j : ℝ) * (10 : ℝ) ^ (j - 2) * Real.sqrt (frobSq (A - B)) *
              (Real.sqrt (frobSq A) + Real.sqrt (frobSq B))
          = (j : ℝ) * (10 : ℝ) ^ (j - 2) *
              (Real.sqrt (frobSq (A - B)) * (Real.sqrt (frobSq A) + Real.sqrt (frobSq B))) := by ring
        _ ≤ (j : ℝ) * (10 : ℝ) ^ (j - 2) * (10 * (L : ℝ) / Real.sqrt (R : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hprod hsimp) (by positivity)
        _ = (L : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) := by unfold truncErrConst; ring
  have hwsum : ∑ S : Finset (Fin L), κ ^ S.card * (1 - κ) ^ (L - S.card) = 1 := by
    have := sum_bernoulli_superset (L := L) κ (∅ : Finset (Fin L))
    simpa using this
  unfold OMA.S_mo_480034.bernoulliTrace bernoulliTraceTrunc
  simp_rw [hmask_eq]
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
  calc |∑ S : Finset (Fin L),
          (κ ^ S.card * (1 - κ) ^ (L - S.card) * ((maskMat (fun i => i ∈ S) (toeplitzArc lam L)) ^ j).trace -
           κ ^ S.card * (1 - κ) ^ (L - S.card) * ((maskMat (fun i => i ∈ S) (toeplitzArcTrunc lam R L)) ^ j).trace)|
      ≤ ∑ S : Finset (Fin L),
          κ ^ S.card * (1 - κ) ^ (L - S.card) *
            |((maskMat (fun i => i ∈ S) (toeplitzArc lam L)) ^ j).trace -
             ((maskMat (fun i => i ∈ S) (toeplitzArcTrunc lam R L)) ^ j).trace| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun S _ => ?_)
        have hwnn : 0 ≤ κ ^ S.card * (1 - κ) ^ (L - S.card) :=
          mul_nonneg (pow_nonneg hκ0.le _) (pow_nonneg (by linarith) _)
        rw [← mul_sub, abs_mul, abs_of_nonneg hwnn]
    _ ≤ ∑ S : Finset (Fin L),
          κ ^ S.card * (1 - κ) ^ (L - S.card) *
            ((L : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ))) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hperS S)
          (mul_nonneg (pow_nonneg hκ0.le _) (pow_nonneg (by linarith) _))
    _ = truncErrConst j / Real.sqrt (R : ℝ) * (L : ℝ) := by
        rw [← Finset.sum_mul, hwsum, one_mul, mul_comm]

lemma exists_limitMoment {κ lam : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {j : ℕ} (hj : 0 < j) :
    ∃ c : ℝ,
      (∀ R : ℕ, 1 ≤ R → |localMomentTrunc κ lam R j hj - c| ≤
        truncErrConst j / Real.sqrt (R : ℝ)) ∧
      Tendsto (fun L : ℕ => OMA.S_mo_480034.bernoulliTrace κ lam L j) atTop (𝓝 c) := by
  have hpair : ∀ R₁ R₂ : ℕ, 1 ≤ R₁ → 1 ≤ R₂ →
      |localMomentTrunc κ lam R₁ j hj - localMomentTrunc κ lam R₂ j hj| ≤
        truncErrConst j / Real.sqrt (R₁ : ℝ) + truncErrConst j / Real.sqrt (R₂ : ℝ) := by
    intro R₁ R₂ hR₁ hR₂
    apply le_of_forall_pos_lt_add
    intro δ hδ
    have ht1 := (Metric.tendsto_atTop.mp
      (bernoulliTraceTrunc_tendsto hκ0 hκ1 hlam0 hlam1 R₁ hj)) (δ / 2) (by linarith)
    have ht2 := (Metric.tendsto_atTop.mp
      (bernoulliTraceTrunc_tendsto hκ0 hκ1 hlam0 hlam1 R₂ hj)) (δ / 2) (by linarith)
    obtain ⟨L₁, hL₁⟩ := ht1
    obtain ⟨L₂, hL₂⟩ := ht2
    let L := max 1 (max L₁ L₂)
    have hd1 := hL₁ L (le_trans (le_max_left _ _) (le_max_right _ _))
    have hd2 := hL₂ L (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq] at hd1 hd2
    have hLge : 1 ≤ L := le_max_left 1 (max L₁ L₂)
    have hb1 := bernoulliTrace_sub_trunc_le hκ0 hκ1 hlam0 hlam1 hR₁ hLge hj
    have hb2 := bernoulliTrace_sub_trunc_le hκ0 hκ1 hlam0 hlam1 hR₂ hLge hj
    have htri1 := abs_sub_le (localMomentTrunc κ lam R₁ j hj)
      (bernoulliTraceTrunc κ lam R₁ L j) (localMomentTrunc κ lam R₂ j hj)
    have htri2 := abs_sub_le (bernoulliTraceTrunc κ lam R₁ L j)
      (OMA.S_mo_480034.bernoulliTrace κ lam L j) (localMomentTrunc κ lam R₂ j hj)
    have htri3 := abs_sub_le (OMA.S_mo_480034.bernoulliTrace κ lam L j)
      (bernoulliTraceTrunc κ lam R₂ L j) (localMomentTrunc κ lam R₂ j hj)
    rw [abs_sub_comm] at hd1 hb1
    linarith
  have hcauchy : CauchySeq (fun R : ℕ => localMomentTrunc κ lam R j hj) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let R₀ := max 1 (Nat.ceil ((2 * (truncErrConst j + 1) / ε) ^ 2) + 1)
    refine ⟨R₀, fun R₁ hR₁ R₂ hR₂ => ?_⟩
    have hsmall : ∀ R : ℕ, R₀ ≤ R → truncErrConst j / Real.sqrt (R : ℝ) < ε / 2 := by
      intro R hR
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have hRp : (0 : ℝ) < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR1)
      have hsq : (2 * (truncErrConst j + 1) / ε) ^ 2 < (R : ℝ) := by
        have hlt : Nat.ceil ((2 * (truncErrConst j + 1) / ε) ^ 2) < R := by
          have := le_max_right 1 (Nat.ceil ((2 * (truncErrConst j + 1) / ε) ^ 2) + 1); omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hlt)
      have htc : 0 ≤ truncErrConst j := by unfold truncErrConst; positivity
      have hrt : 2 * (truncErrConst j + 1) / ε < Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_sq (show 0 ≤ 2 * (truncErrConst j + 1) / ε by positivity)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rw [div_lt_iff₀ hRp]
      have := (div_lt_iff₀ hε).mp hrt
      nlinarith
    rw [Real.dist_eq]
    have hp := hpair R₁ R₂ (le_trans (le_max_left _ _) hR₁) (le_trans (le_max_left _ _) hR₂)
    linarith [hsmall R₁ hR₁, hsmall R₂ hR₂]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbd_c : ∀ R : ℕ, 1 ≤ R →
      |localMomentTrunc κ lam R j hj - c| ≤ truncErrConst j / Real.sqrt (R : ℝ) := by
    intro R hR
    have hlim : Tendsto (fun R₂ : ℕ => |localMomentTrunc κ lam R j hj - localMomentTrunc κ lam R₂ j hj|)
        atTop (𝓝 |localMomentTrunc κ lam R j hj - c|) :=
      (tendsto_const_nhds.sub hc).abs
    have hub : Tendsto (fun R₂ : ℕ =>
        truncErrConst j / Real.sqrt (R : ℝ) + truncErrConst j / Real.sqrt (R₂ : ℝ))
        atTop (𝓝 (truncErrConst j / Real.sqrt (R : ℝ) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hsq : Tendsto (fun R₂ : ℕ => Real.sqrt (R₂ : ℝ)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max 0 b ^ 2), fun a ha => by
          rcases le_or_gt b 0 with hb | hb
          · exact le_trans hb (Real.sqrt_nonneg _)
          · rw [← Real.sqrt_sq hb.le]; apply Real.sqrt_le_sqrt
            have : max 0 b = b := max_eq_right hb.le
            have h1 := le_trans (Nat.le_ceil (max 0 b ^ 2)) (Nat.cast_le.mpr ha)
            rwa [this] at h1⟩
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hsq.inv_tendsto_atTop
    rw [add_zero] at hub
    refine le_of_tendsto_of_tendsto hlim hub ?_
    filter_upwards [eventually_ge_atTop 1] with R₂ hR₂
    exact hpair R R₂ hR hR₂
  refine ⟨c, hbd_c, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htc : 0 ≤ truncErrConst j := by unfold truncErrConst; positivity
  let R := max 1 (Nat.ceil ((3 * (truncErrConst j + 1) / ε) ^ 2) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRerr : truncErrConst j / Real.sqrt (R : ℝ) < ε / 3 := by
    have hRp : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR1)
    have hlt : Nat.ceil ((3 * (truncErrConst j + 1) / ε) ^ 2) < R := by
      have := le_max_right 1 (Nat.ceil ((3 * (truncErrConst j + 1) / ε) ^ 2) + 1); omega
    have hsq : (3 * (truncErrConst j + 1) / ε) ^ 2 < (R : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
    have hrt : 3 * (truncErrConst j + 1) / ε < Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (truncErrConst j + 1) / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [div_lt_iff₀ hRp]
    have := (div_lt_iff₀ hε).mp hrt
    nlinarith
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp
    (bernoulliTraceTrunc_tendsto hκ0 hκ1 hlam0 hlam1 R hj)) (ε / 3) (by linarith)
  refine ⟨max 1 L₀, fun L hL => ?_⟩
  rw [Real.dist_eq]
  have h1 := bernoulliTrace_sub_trunc_le hκ0 hκ1 hlam0 hlam1 hR1 (le_trans (le_max_left _ _) hL) hj
  have h2 := hL₀ L (le_trans (le_max_right _ _) hL)
  rw [Real.dist_eq] at h2
  have h3 := hbd_c R hR1
  have ht1 := abs_sub_le (OMA.S_mo_480034.bernoulliTrace κ lam L j)
    (bernoulliTraceTrunc κ lam R L j) c
  have ht2 := abs_sub_le (bernoulliTraceTrunc κ lam R L j) (localMomentTrunc κ lam R j hj) c
  linarith

/-! ### Section 11: Canonical graph projection, permutation expectation, and `main` -/

noncomputable def fallProb (n k c : ℕ) : ℝ :=
  ∏ i ∈ Finset.range c, (((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ))

lemma perm_subset_expect {n k : ℕ} (hk : k ≤ n) (W : Finset (Fin n)) (hc : W.card ≤ k) :
    (∑ π : Equiv.Perm (Fin n), if ∀ v ∈ W, (π v).val < k then (1 : ℝ) else 0) /
      ((n.factorial : ℕ) : ℝ) = fallProb n k W.card := by
  classical
  -- Induct on `W` using Finset.induction
  have hnat : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ v ∈ W, (π v).val < k)).card *
      (∏ i ∈ Finset.range W.card, (n - i)) =
      n.factorial * (∏ i ∈ Finset.range W.card, (k - i)) := by
    have hcard : ∀ (S : Finset (Fin n)), S.card ≤ k →
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ v ∈ S, (π v).val < k)).card =
          (∏ i ∈ Finset.range S.card, (k - i)) * (n - S.card).factorial := by
      intro S hSc
      let T : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < k
      have hTcard : T.card = k := by
        have : T = (Finset.range k).attach.map
            ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩,
             fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
          ext x; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach]
          exact ⟨fun h => ⟨⟨x.val, Finset.mem_range.mpr h⟩, Fin.ext rfl⟩,
            fun ⟨a, ha⟩ => by rw [← ha]; exact Finset.mem_range.mp a.2⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      let goodEmb : Finset (S ↪ T) := Finset.univ
      have hemb_card : goodEmb.card = ∏ i ∈ Finset.range S.card, (k - i) := by
        simp only [goodEmb, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
          hTcard, Nat.descFactorial_eq_prod_range]
      -- Fiber over each embedding `e : S ↪ T` has size `(n - S.card)!`
      let restrict : (π : Equiv.Perm (Fin n)) → (∀ v ∈ S, (π v).val < k) → (S ↪ T) :=
        fun π hπ => ⟨fun v => ⟨π v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ v.1 v.2⟩⟩,
          fun a b h => Subtype.ext (π.injective (Subtype.ext_iff.mp h))⟩
      have hpart : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ v ∈ S, (π v).val < k)).card =
          ∑ e ∈ goodEmb,
            (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
              ∃ hπ : ∀ v ∈ S, (π v).val < k, restrict π hπ = e)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodEmb]
          exact ⟨fun h => ⟨restrict π h, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro π h1 h2
          obtain ⟨_, rfl⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨_, he⟩ := (Finset.mem_filter.mp h2).2
          exact hne he
      have hfib : ∀ e ∈ goodEmb,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            ∃ hπ : ∀ v ∈ S, (π v).val < k, restrict π hπ = e)).card =
          (n - S.card).factorial := by
        intro e _
        let dom : Finset (Fin n) := Sᶜ
        let cod : Finset (Fin n) := (Finset.univ.map (e.trans (Function.Embedding.subtype _)))ᶜ
        have hdom : dom.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        have hcod : cod.card = n - S.card := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_coe]
        have heq_card : Fintype.card (dom ≃ cod) = (n - S.card).factorial := by
          have hbij_dc : Nonempty (dom ≃ cod) := ⟨Fintype.equivOfCardEq (by simp [hdom, hcod])⟩
          obtain ⟨e0⟩ := hbij_dc
          have hpe : Fintype.card (dom ≃ cod) = Fintype.card (Equiv.Perm dom) :=
            Fintype.card_congr ⟨fun f => f.trans e0.symm, fun g => g.trans e0, fun f => by ext; simp, fun g => by ext; simp⟩
          rw [hpe, Fintype.card_perm, Fintype.card_coe, hdom]
        rw [← heq_card, ← Fintype.card_coe]
        symm
        let mkFn : (dom ≃ cod) → Fin n → Fin n := fun α x =>
          if hx : x ∈ S then (e ⟨x, hx⟩).1 else (α ⟨x, Finset.mem_compl.mpr hx⟩).1
        have mkFn_bij : ∀ α : dom ≃ cod, Function.Bijective (mkFn α) := fun α => by
          have hinj : Function.Injective (mkFn α) := by
            intro x y hxy
            by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
            · simp only [mkFn, dif_pos hx, dif_pos hy] at hxy
              exact Subtype.ext_iff.mp (e.injective (Subtype.ext hxy))
            · simp only [mkFn, dif_pos hx, dif_neg hy] at hxy
              have hmem := Finset.mem_compl.mp (α ⟨y, Finset.mem_compl.mpr hy⟩).2
              exfalso; apply hmem
              rw [← hxy]; exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
            · simp only [mkFn, dif_neg hx, dif_pos hy] at hxy
              have hmem := Finset.mem_compl.mp (α ⟨x, Finset.mem_compl.mpr hx⟩).2
              exfalso; apply hmem
              rw [hxy]; exact Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
            · simp only [mkFn, dif_neg hx, dif_neg hy] at hxy
              exact Subtype.ext_iff.mp (α.injective (Subtype.ext hxy))
          exact (Finite.injective_iff_bijective).mp hinj
        apply Fintype.card_congr
        refine ⟨fun α => ⟨Equiv.ofBijective (mkFn α) (mkFn_bij α), ?_⟩, fun π => ?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hπ : ∀ v ∈ S, (mkFn α v).val < k := fun v hv => by
            simp only [mkFn, dif_pos hv]
            exact (Finset.mem_filter.mp (e ⟨v, hv⟩).2).2
          refine ⟨hπ, ?_⟩
          ext v; simp [restrict, mkFn, Equiv.ofBijective_apply]
        · have hspec := (Finset.mem_filter.mp π.2).2
          have hre := Classical.choose_spec hspec
          have hmaps : ∀ x : dom, π.1 x.1 ∈ cod := by
            intro x
            rw [Finset.mem_compl]
            intro hmem
            obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hmem
            have hev : (e v).1 = π.1 v.1 := congrArg (fun f : ↥S ↪ ↥T => (f v).1) hre.symm
            have : π.1 v.1 = π.1 x.1 := by simpa [hev] using hv
            exact (Finset.mem_compl.mp x.2) (π.1.injective this ▸ v.2)
          have hinj' : Function.Injective (fun x : dom => (⟨π.1 x.1, hmaps x⟩ : cod)) :=
            fun a b h => Subtype.ext (π.1.injective (Subtype.ext_iff.mp h))
          have hbij' : Function.Bijective (fun x : dom => (⟨π.1 x.1, hmaps x⟩ : cod)) :=
            (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj', by simp [hdom, hcod]⟩
          exact Equiv.ofBijective _ hbij'
        · intro α; ext x
          simp only [Equiv.ofBijective_apply, mkFn, dif_neg (Finset.mem_compl.mp x.2)]
        · intro π; apply Subtype.ext; ext x
          simp only [Equiv.ofBijective_apply, mkFn]
          obtain ⟨hπ, hre⟩ := (Finset.mem_filter.mp π.2).2
          by_cases hx : x ∈ S
          · rw [dif_pos hx]
            exact congrArg (fun f : ↥S ↪ ↥T => (f ⟨x, hx⟩).1.val) hre.symm
          · rw [dif_neg hx]
      rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hemb_card]
    rw [hcard W hc]
    have hfac : (n - W.card).factorial * ∏ i ∈ Finset.range W.card, (n - i) = n.factorial := by
      have : W.card ≤ n := le_trans hc hk
      rw [← Nat.descFactorial_eq_prod_range]
      exact Nat.factorial_mul_descFactorial this
    calc (∏ i ∈ Finset.range W.card, (k - i)) * (n - W.card).factorial *
          ∏ i ∈ Finset.range W.card, (n - i)
        = (∏ i ∈ Finset.range W.card, (k - i)) *
            ((n - W.card).factorial * ∏ i ∈ Finset.range W.card, (n - i)) := by ring
      _ = n.factorial * ∏ i ∈ Finset.range W.card, (k - i) := by rw [hfac, mul_comm]
  have hfnz : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hpnz : (∏ i ∈ Finset.range W.card, ((n - i : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := Finset.mem_range.mp hi; exact Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ π : Equiv.Perm (Fin n), (if ∀ v ∈ W, (π v).val < k then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ v ∈ W, (π v).val < k)).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum]; unfold fallProb
  rw [Finset.prod_div_distrib, div_eq_div_iff hfnz hpnz]
  have hnatR : ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ v ∈ W, (π v).val < k)).card : ℝ) * (∏ i ∈ Finset.range W.card, ((n - i : ℕ) : ℝ)) = ((n.factorial : ℕ) : ℝ) * (∏ i ∈ Finset.range W.card, ((k - i : ℕ) : ℝ)) := by exact_mod_cast hnat
  linarith

lemma fallProb_tendsto {κ : ℝ} (hκp : 0 < κ) {k : ℕ → ℕ}
    (hk_tend : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ)) (c : ℕ) :
    Tendsto (fun n : ℕ => fallProb n (k n) c) atTop (𝓝 (κ ^ c)) := by
  unfold fallProb
  have : κ ^ c = ∏ _i ∈ Finset.range c, κ := by simp
  rw [this]
  refine tendsto_finsetProd (Finset.range c) fun i _ => ?_
  have hnum : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ)) atTop (𝓝 (κ - 0)) :=
    hk_tend.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun n : ℕ => (1 : ℝ) - (i : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at hnum hden
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  have hklarge : ∀ᶠ n in atTop, i ≤ k n := by
    have hev : ∀ᶠ n in atTop, κ / 2 < (k n : ℝ) / (n : ℝ) :=
      hk_tend.eventually (lt_mem_nhds (show κ / 2 < κ by linarith))
    filter_upwards [hev, eventually_ge_atTop (Nat.ceil (2 * (i : ℝ) / κ) + 1)] with n h1 h2
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hgt : 2 * (i : ℝ) / κ < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _)
        (Nat.cast_lt.mpr (show Nat.ceil (2 * (i : ℝ) / κ) < n by omega))
    have hi_lt : (i : ℝ) < (k n : ℝ) := by
      have a1 : κ / 2 * (n : ℝ) < (k n : ℝ) := (lt_div_iff₀ hnp).mp h1
      have a2 : 2 * (i : ℝ) < (n : ℝ) * κ := (div_lt_iff₀ hκp).mp hgt
      linarith
    exact_mod_cast hi_lt.le
  refine hdiv.congr' ?_
  filter_upwards [hklarge, eventually_ge_atTop (i + 1)] with n hki hni
  have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [Nat.cast_sub hki, Nat.cast_sub (by omega : i ≤ n)]
  have hsub : (n : ℝ) - (i : ℝ) ≠ 0 := by
    have : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  field_simp

noncomputable def cycLocalMoment (n k ℓ h R j : ℕ) (hj : 0 < j) : ℝ :=
  ∑ d ∈ walkBox R j hj,
    fallProb n k (Finset.univ.image d).card *
      ∏ s : Fin j, cycKernel ℓ h (d s - d (nextFin hj s))

lemma cycShift_inj {ℓ B : ℕ} (hℓ : 2 * B < ℓ) (u₀ : Fin ℓ) :
    Set.InjOn
      (fun z : ℤ => (⟨(((u₀.val : ℤ) + z) % (ℓ : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
          (Int.emod_lt_of_pos _ (by omega))⟩ : Fin ℓ))
      (Finset.Icc (-(B : ℤ)) (B : ℤ)) := by
  intro z₁ h1 z₂ h2 heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2
  have hv := congrArg Fin.val heq; dsimp only at hv
  have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((u₀.val : ℤ) + z₁) (by omega : (ℓ : ℤ) ≠ 0))
  have e2 := Int.toNat_of_nonneg (Int.emod_nonneg ((u₀.val : ℤ) + z₂) (by omega : (ℓ : ℤ) ≠ 0))
  have hmod : ((u₀.val : ℤ) + z₁) % (ℓ : ℤ) = ((u₀.val : ℤ) + z₂) % (ℓ : ℤ) := by rw [← e1, ← e2, hv]
  obtain ⟨m, hm⟩ : (ℓ : ℤ) ∣ (z₁ - z₂) := by
    have : (ℓ : ℤ) ∣ (((u₀.val : ℤ) + z₁) - ((u₀.val : ℤ) + z₂)) := Int.ModEq.dvd hmod.symm
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hm0 : m = 0 := by
    by_contra hne
    have h1' : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hne
    have hna : (z₁ - z₂).natAbs = ℓ * m.natAbs := by
      rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
    have hlt : (z₁ - z₂).natAbs < ℓ := by omega
    nlinarith
  simp [hm0] at hm; omega

lemma cycSignedStep {ℓ R : ℕ} (hℓ : 2 * R < ℓ) {u v : Fin ℓ} (hd : cycDist ℓ u v ≤ R) :
    ∃! z : ℤ, z.natAbs ≤ R ∧ ((v.val : ℤ) - (u.val : ℤ) - z) % (ℓ : ℤ) = 0 := by
  have hex : ∃ z : ℤ, z.natAbs ≤ R ∧ ((v.val : ℤ) - (u.val : ℤ) - z) % (ℓ : ℤ) = 0 := by
    rcases min_le_iff.mp hd with h1 | h2
    · let r := (u.val + ℓ - v.val) % ℓ
      refine ⟨-(r : ℤ), by omega, ?_⟩
      have hrZ : (r : ℤ) = ((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) % (ℓ : ℤ) := by
        change (((u.val + ℓ - v.val) % ℓ : ℕ) : ℤ) = _
        rw [Int.natCast_emod]; congr 1; have := v.isLt; omega
      obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) - (r : ℤ)) :=
        ⟨((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) / (ℓ : ℤ), by
          rw [hrZ]
          have := Int.ediv_mul_add_emod ((u.val : ℤ) + (ℓ : ℤ) - (v.val : ℤ)) (ℓ : ℤ)
          ring_nf at this ⊢; linarith⟩
      rw [show (v.val : ℤ) - (u.val : ℤ) - -(r : ℤ) = (1 - q) * (ℓ : ℤ) by linarith,
        Int.mul_emod_left]
    · let r := (v.val + ℓ - u.val) % ℓ
      refine ⟨(r : ℤ), by omega, ?_⟩
      have hrZ : (r : ℤ) = ((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) % (ℓ : ℤ) := by
        change (((v.val + ℓ - u.val) % ℓ : ℕ) : ℤ) = _
        rw [Int.natCast_emod]; congr 1; have := u.isLt; omega
      obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) - (r : ℤ)) :=
        ⟨((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) / (ℓ : ℤ), by
          rw [hrZ]
          have := Int.ediv_mul_add_emod ((v.val : ℤ) + (ℓ : ℤ) - (u.val : ℤ)) (ℓ : ℤ)
          ring_nf at this ⊢; linarith⟩
      rw [show (v.val : ℤ) - (u.val : ℤ) - (r : ℤ) = (q - 1) * (ℓ : ℤ) by linarith,
        Int.mul_emod_left]
  obtain ⟨z, hz, hm⟩ := hex
  refine ⟨z, ⟨hz, hm⟩, fun z' ⟨hz', hm'⟩ => ?_⟩
  have hdvd : (ℓ : ℤ) ∣ (z' - z) := by
    have h1 := Int.dvd_of_emod_eq_zero hm
    have h2 := Int.dvd_of_emod_eq_zero hm'
    have hs := dvd_sub h1 h2
    rwa [show ((v.val : ℤ) - (u.val : ℤ) - z) - ((v.val : ℤ) - (u.val : ℤ) - z') = z' - z by ring] at hs
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_contra hne
    have : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hne
    have hna : (z' - z).natAbs = ℓ * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
    have hlt : (z' - z).natAbs < ℓ := by omega
    nlinarith
  simp [hq0] at hq; omega

lemma cycle_trunc_perm_expect {n k ℓ h R j : ℕ} (hk : k ≤ n) (hj : 0 < j) (hjk : j ≤ k)
    (hR : 1 ≤ R) (hℓ : 2 * (j * R) < ℓ) (emb : Fin ℓ ↪ Fin n) :
    (∑ π : Equiv.Perm (Fin n),
      ((maskMat (fun u : Fin ℓ => (π (emb u)).val < k) (cycProjTrunc ℓ h R)) ^ j).trace) /
      ((n.factorial : ℕ) : ℝ) =
      (ℓ : ℝ) * cycLocalMoment n k ℓ h R j hj := by
  classical
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓR : 2 * R < ℓ := by
    have : R ≤ j * R := Nat.le_mul_of_pos_left R hj; omega
  have hper_period : ∀ a b : ℤ, (a - b) % (ℓ : ℤ) = 0 → cycKernel ℓ h a = cycKernel ℓ h b := by
    intro a b hmod
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmod
    rw [show a = b + m * (ℓ : ℤ) by linarith]
    clear hm hmod
    induction m using Int.induction_on with
    | zero => simp
    | succ t ih =>
      rw [show b + ((t : ℤ) + 1) * (ℓ : ℤ) = (b + (t : ℤ) * (ℓ : ℤ)) + (ℓ : ℤ) by ring,
        cycKernel_period hℓ1, ih]
    | pred t ih =>
      rw [← cycKernel_period hℓ1 h (b + (-(t : ℤ) - 1) * (ℓ : ℤ)),
        show b + (-(t : ℤ) - 1) * (ℓ : ℤ) + (ℓ : ℤ) = b + -(t : ℤ) * (ℓ : ℤ) by ring, ih]
  simp_rw [trace_maskMat_pow_walks _ (cycProjTrunc ℓ h R) hj]
  rw [Finset.sum_comm, Finset.sum_div]
  have hwalk : ∀ w : Fin j → Fin ℓ,
      (∑ π : Equiv.Perm (Fin n),
        (if ∀ s : Fin j, (π (emb (w s))).val < k then (1 : ℝ) else 0) *
          ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s))) /
        ((n.factorial : ℕ) : ℝ) =
      fallProb n k (Finset.univ.image w).card *
        ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s)) := by
    intro w
    rw [← Finset.sum_mul, mul_div_right_comm]
    congr 1
    let W : Finset (Fin n) := (Finset.univ.image w).map emb
    have hiff : ∀ π : Equiv.Perm (Fin n),
        (∀ s : Fin j, (π (emb (w s))).val < k) ↔ ∀ v ∈ W, (π v).val < k := by
      intro π; simp [W]
    have hcardW : W.card = (Finset.univ.image w).card := Finset.card_map _
    have hle : W.card ≤ k := by
      rw [hcardW]
      exact le_trans Finset.card_image_le (by simpa using hjk)
    simp_rw [hiff]
    rw [perm_subset_expect hk W hle, hcardW]
  simp_rw [hwalk]
  -- Partition by `u₀ = w 0` and show every fiber equals `cycLocalMoment`
  have hpart : ∑ w : Fin j → Fin ℓ,
      fallProb n k (Finset.univ.image w).card *
        ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s)) =
      ∑ u₀ : Fin ℓ,
        ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin ℓ => w ⟨0, hj⟩ = u₀),
          fallProb n k (Finset.univ.image w).card *
            ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro w h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  suffices hfib : ∀ u₀ : Fin ℓ,
      ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin ℓ => w ⟨0, hj⟩ = u₀),
        fallProb n k (Finset.univ.image w).card *
          ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s)) =
      cycLocalMoment n k ℓ h R j hj by
    simp_rw [hfib]; simp [Finset.sum_const, nsmul_eq_mul]
  intro u₀
  let sh : ℤ → Fin ℓ := fun z =>
    ⟨(((u₀.val : ℤ) + z) % (ℓ : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))⟩
  have hsh_val : ∀ z : ℤ, ((sh z).val : ℤ) = ((u₀.val : ℤ) + z) % (ℓ : ℤ) :=
    fun z => Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hsh_inj := cycShift_inj hℓ u₀
  have hsh_dist : ∀ z₁ z₂ : ℤ, (z₁ - z₂).natAbs ≤ R → cycDist ℓ (sh z₁) (sh z₂) ≤ R := by
    intro z₁ z₂ hz
    let δ : ℤ := z₂ - z₁
    have hδ : δ.natAbs ≤ R := by dsimp [δ]; omega
    have hcong : (((sh z₂).val : ℤ) - ((sh z₁).val : ℤ) - δ) % (ℓ : ℤ) = 0 := by
      rw [hsh_val, hsh_val]
      obtain ⟨q₁, hq₁⟩ : (ℓ : ℤ) ∣ (((u₀.val : ℤ) + z₁) - ((u₀.val : ℤ) + z₁) % (ℓ : ℤ)) :=
        ⟨((u₀.val : ℤ) + z₁) / (ℓ : ℤ), by
          have := Int.ediv_mul_add_emod ((u₀.val : ℤ) + z₁) (ℓ : ℤ); ring_nf at this ⊢; linarith⟩
      obtain ⟨q₂, hq₂⟩ : (ℓ : ℤ) ∣ (((u₀.val : ℤ) + z₂) - ((u₀.val : ℤ) + z₂) % (ℓ : ℤ)) :=
        ⟨((u₀.val : ℤ) + z₂) / (ℓ : ℤ), by
          have := Int.ediv_mul_add_emod ((u₀.val : ℤ) + z₂) (ℓ : ℤ); ring_nf at this ⊢; linarith⟩
      rw [show ((u₀.val : ℤ) + z₂) % (ℓ : ℤ) - ((u₀.val : ℤ) + z₁) % (ℓ : ℤ) - δ =
        (q₁ - q₂) * (ℓ : ℤ) by dsimp [δ]; linarith, Int.mul_emod_left]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hcong
    rcases le_or_gt 0 δ with hδp | hδn
    · apply le_trans (min_le_right _ _)
      have hmZ : ((((sh z₂).val + ℓ - (sh z₁).val) % ℓ : ℕ) : ℤ) = δ := by
        rw [Int.natCast_emod]
        have hc0 : (((sh z₂).val + ℓ - (sh z₁).val : ℕ) : ℤ) = ((sh z₂).val : ℤ) + (ℓ : ℤ) - ((sh z₁).val : ℤ) := by have := (sh z₁).isLt; omega
        have hc : (((sh z₂).val + ℓ - (sh z₁).val : ℕ) : ℤ) = δ + (q + 1) * (ℓ : ℤ) := by rw [hc0]; linarith
        rw [hc, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hδp (by omega)]
      exact Int.ofNat_le.mp (by rw [hmZ]; omega)
    · apply le_trans (min_le_left _ _)
      have hmZ : ((((sh z₁).val + ℓ - (sh z₂).val) % ℓ : ℕ) : ℤ) = -δ := by
        rw [Int.natCast_emod]
        have hc0 : (((sh z₁).val + ℓ - (sh z₂).val : ℕ) : ℤ) = ((sh z₁).val : ℤ) + (ℓ : ℤ) - ((sh z₂).val : ℤ) := by have := (sh z₂).isLt; omega
        have hc : (((sh z₁).val + ℓ - (sh z₂).val : ℕ) : ℤ) = -δ + (1 - q) * (ℓ : ℤ) := by rw [hc0]; linarith
        rw [hc, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.ofNat_le.mp (by rw [hmZ]; omega)
  let good : Finset (Fin j → Fin ℓ) :=
    Finset.univ.filter fun w : Fin j → Fin ℓ =>
      w ⟨0, hj⟩ = u₀ ∧ ∀ s : Fin j, cycDist ℓ (w s) (w (nextFin hj s)) ≤ R
  have hres : ∑ w ∈ Finset.univ.filter (fun w : Fin j → Fin ℓ => w ⟨0, hj⟩ = u₀),
      fallProb n k (Finset.univ.image w).card *
        ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s)) =
      ∑ w ∈ good, fallProb n k (Finset.univ.image w).card *
        ∏ s : Fin j, cycProj ℓ h (w s) (w (nextFin hj s)) := by
    rw [← Finset.sum_subset (s₁ := good)
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩)]
    · exact Finset.sum_congr rfl fun w hw => by
        congr 1; exact Finset.prod_congr rfl fun s _ => by
          simp [cycProjTrunc, (Finset.mem_filter.mp hw).2.2 s]
    · intro w hw hng
      have hw0 := (Finset.mem_filter.mp hw).2
      have hnot : ¬ ∀ s : Fin j, cycDist ℓ (w s) (w (nextFin hj s)) ≤ R :=
        fun hs => hng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, hs⟩)
      push Not at hnot; obtain ⟨s₀, hs₀⟩ := hnot
      have : ∏ s : Fin j, cycProjTrunc ℓ h R (w s) (w (nextFin hj s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀)
          (by simp [cycProjTrunc, show ¬ cycDist ℓ (w s₀) (w (nextFin hj s₀)) ≤ R by omega])
      rw [this, mul_zero]
  rw [hres]; symm; unfold cycLocalMoment
  refine Finset.sum_bij (fun d _ s => sh (d s)) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, hd0, hdst⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun s => hsh_dist _ _ (hdst s)⟩
    apply Fin.ext
    have h0v : ((sh (d ⟨0, hj⟩)).val : ℤ) = (u₀.val : ℤ) := by
      rw [hsh_val, hd0, add_zero, Int.emod_eq_of_lt (by omega) (by have := u₀.isLt; omega)]
    exact_mod_cast h0v
  · intro d₁ h1 d₂ h2 heq
    have hb1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1
    have hb2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1
    ext s
    exact hsh_inj (Finset.mem_coe.mpr (hb1 s)) (Finset.mem_coe.mpr (hb2 s)) (congrFun heq s)
  · intro w hw
    obtain ⟨hw0, hst⟩ := (Finset.mem_filter.mp hw).2
    let stepZ : Fin j → ℤ := fun s =>
      Classical.choose (cycSignedStep hℓR (hst s)).exists
    have hstepZ : ∀ s : Fin j, (stepZ s).natAbs ≤ R ∧
        (((w (nextFin hj s)).val : ℤ) - ((w s).val : ℤ) - stepZ s) % (ℓ : ℤ) = 0 :=
      fun s => Classical.choose_spec (cycSignedStep hℓR (hst s)).exists
    let d : Fin j → ℤ := fun s =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin j => t.val < s.val), stepZ t
    have hd0 : d ⟨0, hj⟩ = 0 := by
      dsimp only [d]; apply Finset.sum_eq_zero; intro t ht
      exact absurd (Finset.mem_filter.mp ht).2 (Nat.not_lt_zero _)
    have hd_succ : ∀ t : ℕ, (ht : t + 1 < j) →
        d ⟨t + 1, ht⟩ = d ⟨t, by omega⟩ + stepZ ⟨t, by omega⟩ := by
      intro t ht
      have hf : Finset.univ.filter (fun r : Fin j => r.val < t + 1) =
          insert (⟨t, by omega⟩ : Fin j) (Finset.univ.filter (fun r : Fin j => r.val < t)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      change ∑ r ∈ Finset.univ.filter (fun r : Fin j => r.val < t + 1), stepZ r = _
      rw [hf, Finset.sum_insert (by simp)]; ring
    have hd_cong : ∀ s : Fin j, (((w s).val : ℤ) - (u₀.val : ℤ) - d s) % (ℓ : ℤ) = 0 := by
      intro ⟨t, ht⟩
      induction t with
      | zero => simp [hd0, hw0]
      | succ t ih =>
        have ht' : t < j := by omega
        obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero (ih ht')
        obtain ⟨q₂, hq₂⟩ := Int.dvd_of_emod_eq_zero (hstepZ ⟨t, ht'⟩).2
        have hnxt : nextFin hj ⟨t, ht'⟩ = ⟨t + 1, ht⟩ :=
          Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt ht])
        rw [hnxt] at hq₂
        rw [hd_succ t ht,
          show ((w ⟨t + 1, ht⟩).val : ℤ) - (u₀.val : ℤ) - (d ⟨t, ht'⟩ + stepZ ⟨t, ht'⟩) =
            (q₁ + q₂) * (ℓ : ℤ) by linarith,
          Int.mul_emod_left]
    have hd_abs : ∀ s : Fin j, (d s).natAbs ≤ s.val * R := by
      intro ⟨t, ht⟩
      induction t with
      | zero => simp [hd0]
      | succ t ih =>
        have ht' : t < j := by omega
        have h1 := ih ht'
        have h2 := (hstepZ ⟨t, ht'⟩).1
        rw [hd_succ t ht]
        exact le_trans (Int.natAbs_add_le _ _) (by rw [Nat.succ_mul]; exact Nat.add_le_add h1 h2)
    have hsum_zero : d ⟨j - 1, by omega⟩ + stepZ ⟨j - 1, by omega⟩ = 0 := by
      let last : Fin j := ⟨j - 1, by omega⟩
      have hnxt : nextFin hj last = ⟨0, hj⟩ :=
        Fin.ext (by simp only [nextFin, last, show j - 1 + 1 = j by omega, Nat.mod_self])
      obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero (hd_cong last)
      have h2 := (hstepZ last).2; rw [hnxt, hw0] at h2
      obtain ⟨q₂, hq₂⟩ := Int.dvd_of_emod_eq_zero h2
      have hdvd : (ℓ : ℤ) ∣ (d last + stepZ last) :=
        ⟨-(q₁ + q₂), by linarith⟩
      obtain ⟨m, hm⟩ := hdvd
      have hab : (d last + stepZ last).natAbs ≤ j * R := by
        have h1 : (d last).natAbs ≤ (j - 1) * R := hd_abs last
        have h2' := (hstepZ last).1
        have heqR : (j - 1) * R + R = j * R := by rw [← Nat.add_one_mul, show j - 1 + 1 = j by omega]
        exact le_trans (Int.natAbs_add_le _ _) (heqR ▸ Nat.add_le_add h1 h2')
      have hm0 : m = 0 := by
        by_contra hne
        have : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hne
        have hna : (d last + stepZ last).natAbs = ℓ * m.natAbs := by
          rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
        nlinarith
      simp [hm0] at hm; exact hm
    have hdst : ∀ s : Fin j, (d s - d (nextFin hj s)).natAbs ≤ R := by
      intro s
      by_cases hs : s.val + 1 < j
      · have hnxt : nextFin hj s = ⟨s.val + 1, hs⟩ :=
          Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt hs])
        rw [hnxt, hd_succ s.val hs]
        have : (d s - (d s + stepZ s)).natAbs = (stepZ s).natAbs := by
          rw [show d s - (d s + stepZ s) = -stepZ s by ring, Int.natAbs_neg]
        rw [this]; exact (hstepZ s).1
      · have hsl : s = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp only; have := s.isLt; omega)
        have hnxt : nextFin hj s = ⟨0, hj⟩ :=
          Fin.ext (by simp only [nextFin, show s.val + 1 = j by have := s.isLt; omega, Nat.mod_self])
        rw [hnxt, hd0, sub_zero, hsl, show d ⟨j - 1, by omega⟩ = -stepZ ⟨j - 1, by omega⟩ by linarith,
          Int.natAbs_neg]
        exact (hstepZ _).1
    refine ⟨d, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s => ?_, hd0, hdst⟩, ?_⟩
    · have := walk_in_range_of_steps hj hd0 hdst s
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · ext s
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (hd_cong s)
      have := hsh_val (d s)
      rw [show (u₀.val : ℤ) + d s = ((w s).val : ℤ) + (-q) * (ℓ : ℤ) by linarith,
        Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by have := (w s).isLt; omega)] at this
      exact_mod_cast this
  · intro d hd
    have hbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1
    congr 1
    · congr 1
      refine Finset.card_bij (fun z _ => sh z) ?_ ?_ ?_
      · intro z hz
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hz₂
        exact hsh_inj (Finset.mem_coe.mpr (hbox s₁)) (Finset.mem_coe.mpr (hbox s₂)) heq
      · intro v hv
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨d s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, rfl⟩
    · refine Finset.prod_congr rfl fun s _ => ?_
      symm
      apply hper_period
      rw [hsh_val, hsh_val]
      let a1 := (u₀.val : ℤ) + d s
      let a2 := (u₀.val : ℤ) + d (nextFin hj s)
      have e1 := Int.ediv_mul_add_emod a1 (ℓ : ℤ)
      have e2 := Int.ediv_mul_add_emod a2 (ℓ : ℤ)
      rw [show a1 % (ℓ : ℤ) - a2 % (ℓ : ℤ) - (d s - d (nextFin hj s)) =
        (a2 / (ℓ : ℤ) - a1 / (ℓ : ℤ)) * (ℓ : ℤ) by dsimp [a1, a2] at e1 e2 ⊢; linarith,
        Int.mul_emod_left]

lemma cycLocalMoment_approx {κ lam : ℝ} (hκ0 : 0 < κ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {k : ℕ → ℕ} (hk_tend : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    (R : ℕ) {j : ℕ} (hj : 0 < j) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ N₀ : ℕ, ∀ n ℓ : ℕ, N₀ ≤ n → L₀ ≤ ℓ →
      |cycLocalMoment n (k n) ℓ (cycFreq lam ℓ) R j hj - localMomentTrunc κ lam R j hj| < ε := by
  let box := walkBox R j hj
  let M : ℕ := box.card + 1
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := ε / (2 * (M : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  -- For each `d ∈ box`, product of `cycKernel` tends to product of `arcK`, and `fallProb → κ^c`
  have hker_ev : ∀ᶠ ℓ in atTop, ∀ d ∈ box,
      |(∏ s : Fin j, cycKernel ℓ (cycFreq lam ℓ) (d s - d (nextFin hj s))) -
       (∏ s : Fin j, arcK lam (d s - d (nextFin hj s)))| < δ / 2 := by
    rw [eventually_all_finset]
    intro d _
    have ht : Tendsto
        (fun ℓ : ℕ => ∏ s : Fin j, cycKernel ℓ (cycFreq lam ℓ) (d s - d (nextFin hj s)))
        atTop (𝓝 (∏ s : Fin j, arcK lam (d s - d (nextFin hj s)))) :=
      tendsto_finsetProd Finset.univ fun s _ => cycKernel_tendsto_arcK hlam0 hlam1 _
    exact (Metric.tendsto_atTop.mp ht (δ / 2) (by linarith)) |> eventually_atTop.mpr
  have hprob_ev2 : ∀ᶠ n in atTop, ∀ d ∈ box,
      |fallProb n (k n) (Finset.univ.image d).card - κ ^ (Finset.univ.image d).card| < δ / 2 := by
    rw [eventually_all_finset]
    intro d _
    exact eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (fallProb_tendsto hκ0 hk_tend (Finset.univ.image d).card)
        (δ / 2) (by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hprob_ev2
  -- Also assume `κ ≤ 1` style: `fallProb n (k n) c ≤ 1` if `k n ≤ n`, or bound `|fallProb| ≤ κ^c + δ/2`!
  -- Better: take `δ' = δ / (2 * (1 + (1 + κ)^j))`!
  let Kκ : ℝ := 1 + (1 + κ) ^ j
  have hKκ : 1 ≤ Kκ := by dsimp [Kκ]; linarith [show (0 : ℝ) ≤ (1 + κ) ^ j by positivity]
  have hker_ev' : ∀ᶠ ℓ in atTop, ∀ d ∈ box,
      |(∏ s : Fin j, cycKernel ℓ (cycFreq lam ℓ) (d s - d (nextFin hj s))) -
       (∏ s : Fin j, arcK lam (d s - d (nextFin hj s)))| < δ / (2 * Kκ) := by
    rw [eventually_all_finset]
    intro d _
    have ht : Tendsto
        (fun ℓ : ℕ => ∏ s : Fin j, cycKernel ℓ (cycFreq lam ℓ) (d s - d (nextFin hj s)))
        atTop (𝓝 (∏ s : Fin j, arcK lam (d s - d (nextFin hj s)))) :=
      tendsto_finsetProd Finset.univ fun s _ => cycKernel_tendsto_arcK hlam0 hlam1 _
    exact eventually_atTop.mpr (Metric.tendsto_atTop.mp ht (δ / (2 * Kκ)) (by positivity))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp hker_ev'
  refine ⟨max 3 L₂, N₁, fun n ℓ hn hℓ => ?_⟩
  have hℓ3 : 3 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have ⟨h2lt, _, _⟩ := cycFreq_spec hlam0 hlam1 hℓ3
  unfold cycLocalMoment localMomentTrunc
  rw [← Finset.sum_sub_distrib]
  calc |∑ d ∈ box,
          (fallProb n (k n) (Finset.univ.image d).card *
            (∏ s : Fin j, cycKernel ℓ (cycFreq lam ℓ) (d s - d (nextFin hj s))) -
           κ ^ (Finset.univ.image d).card *
            (∏ s : Fin j, arcK lam (d s - d (nextFin hj s))))|
      ≤ ∑ d ∈ box, δ := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
        set p₁ := fallProb n (k n) (Finset.univ.image d).card
        set p₂ := κ ^ (Finset.univ.image d).card
        set q₁ := ∏ s : Fin j, cycKernel ℓ (cycFreq lam ℓ) (d s - d (nextFin hj s))
        set q₂ := ∏ s : Fin j, arcK lam (d s - d (nextFin hj s))
        have hp : |p₁ - p₂| < δ / 2 := by simpa [Real.dist_eq] using hN₁ n hn d hd
        have hq : |q₁ - q₂| < δ / (2 * Kκ) := by
          simpa [Real.dist_eq] using hL₂ ℓ (le_trans (le_max_right _ _) hℓ) d hd
        have hq1 : |q₁| ≤ 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
            (fun _ _ => abs_cycKernel_le_one h2lt _)
        have hp2 : |p₂| ≤ Kκ := by
          rw [abs_of_pos (pow_pos hκ0 _)]
          have hc : (Finset.univ.image d).card ≤ j := by
            simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin j))) (f := d))
          have h1' : κ ^ (Finset.univ.image d).card ≤ (1 + κ) ^ (Finset.univ.image d).card :=
            pow_le_pow_left₀ hκ0.le (by linarith) _
          have h2' : (1 + κ) ^ (Finset.univ.image d).card ≤ (1 + κ) ^ j :=
            pow_le_pow_right₀ (by linarith) hc
          dsimp [Kκ]; linarith
        have hsplit : p₁ * q₁ - p₂ * q₂ = (p₁ - p₂) * q₁ + p₂ * (q₁ - q₂) := by ring
        rw [hsplit]
        have ha := abs_add_le ((p₁ - p₂) * q₁) (p₂ * (q₁ - q₂))
        rw [abs_mul, abs_mul] at ha
        have hm1 : |p₁ - p₂| * |q₁| ≤ δ / 2 :=
          le_trans (mul_le_mul hp.le hq1 (abs_nonneg _) (by positivity)) (by linarith)
        have hm2 : |p₂| * |q₁ - q₂| ≤ δ / 2 := by
          calc |p₂| * |q₁ - q₂| ≤ Kκ * (δ / (2 * Kκ)) :=
                mul_le_mul hp2 hq.le (abs_nonneg _) (by positivity)
            _ = δ / 2 := by
                have hKne : Kκ ≠ 0 := by positivity
                rw [mul_div_assoc', mul_comm (2 : ℝ) Kκ, mul_div_mul_left _ _ hKne]
        linarith
    _ = (box.card : ℝ) * δ := by simp
    _ < ε := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have hbm : (box.card : ℝ) + 1 = (M : ℝ) := by dsimp [M]; push_cast; rfl
        nlinarith

/-! ### Canonical block-diagonal projection on a 2-regular graph -/

noncomputable def blockProjOfList {n : ℕ} (lam : ℝ) (cs : List (CyclePiece n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun x y =>
    cs.foldr (fun c acc =>
      if h : ∃ u v : Fin c.len, c.emb u = x ∧ c.emb v = y then
        cycProj c.len (cycFreq lam c.len) (Classical.choose h)
          (Classical.choose (Classical.choose_spec h))
      else acc) 0

lemma blockProjOfList_apply_same {n : ℕ} (lam : ℝ) {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    {c : CyclePiece n} (hc : c ∈ cs) (u v : Fin c.len) :
    blockProjOfList lam cs (c.emb u) (c.emb v) =
      cycProj c.len (cycFreq lam c.len) u v := by
  classical
  induction cs with
  | nil => cases hc
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    unfold blockProjOfList; dsimp only [List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · have hex : ∃ u' v' : Fin c.len, c.emb u' = c.emb u ∧ c.emb v' = c.emb v :=
        ⟨u, v, rfl, rfl⟩
      rw [dif_pos hex]
      set u₁ := Classical.choose hex
      set v₁ := Classical.choose (Classical.choose_spec hex)
      have hspec : c.emb u₁ = c.emb u ∧ c.emb v₁ = c.emb v := Classical.choose_spec (Classical.choose_spec hex)
      have hu1 : u₁ = u := c.emb.injective hspec.1
      have hv1 : v₁ = v := c.emb.injective hspec.2
      change cycProj c.len (cycFreq lam c.len) u₁ v₁ = _
      rw [hu1, hv1]
    · have hno : ¬ ∃ u' v' : Fin hd.len, hd.emb u' = c.emb u ∧ hd.emb v' = c.emb v := by
        rintro ⟨u', _, hu', _⟩
        have h1 : hd.emb u' ∈ hd.verts := Finset.mem_map.mpr ⟨u', Finset.mem_univ _, rfl⟩
        have h2 : hd.emb u' ∈ c.verts := hu' ▸ Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
        exact Finset.disjoint_left.mp (hpw.1 c hc') h1 h2
      rw [dif_neg hno]
      exact ih hpw.2 hc'

lemma blockProjOfList_apply_diff {n : ℕ} (lam : ℝ) {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    {c₁ c₂ : CyclePiece n} (h1 : c₁ ∈ cs) (h2 : c₂ ∈ cs) (hne : c₁ ≠ c₂)
    {x y : Fin n} (hx : x ∈ c₁.verts) (hy : y ∈ c₂.verts) :
    blockProjOfList lam cs x y = 0 := by
  classical
  have hnot_both : ∀ c ∈ cs, ¬ ∃ u v : Fin c.len, c.emb u = x ∧ c.emb v = y := by
    rintro c hc ⟨u, v, hu, hv⟩
    have hxc : x ∈ c.verts := hu ▸ Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have hyc : y ∈ c.verts := hv ▸ Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have e1 := cycle_unique_of_decomp hpw hc h1 hxc hx
    have e2 := cycle_unique_of_decomp hpw hc h2 hyc hy
    exact hne (e1.symm.trans e2)
  clear hpw h1 h2 hne hx hy
  induction cs with
  | nil => simp [blockProjOfList]
  | cons hd tl ih =>
    unfold blockProjOfList; dsimp only [List.foldr_cons]
    rw [dif_neg (hnot_both hd List.mem_cons_self)]
    exact ih (fun c hc => hnot_both c (List.mem_cons_of_mem _ hc))

lemma blockProjOfList_mulVec_eig {n : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {G : SimpleGraph (Fin n)} {cs : List (CyclePiece n)}
    (hcyc : ∀ c ∈ cs, c.IsCycleOf G)
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ x : Fin n, ∃ c ∈ cs, x ∈ c.verts)
    {z : Fin n → ℝ} {μ : ℝ} (heig : (OMA.S_mo_480034.adj G).mulVec z = μ • z) :
    (blockProjOfList lam cs).mulVec z =
      if 2 * Real.cos (Real.pi * lam) < μ then z else 0 := by
  ext x
  obtain ⟨c, hc, hxc⟩ := hcov x
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxc
  have hsub_eig : (cycAdj c.len).mulVec (fun v => z (c.emb v)) = μ • (fun v => z (c.emb v)) := by
    ext v
    have hgv := congrFun heig (c.emb v)
    simp only [Pi.smul_apply, smul_eq_mul] at hgv ⊢
    rw [← hgv]
    classical
    have hadj_def : ∀ a b : Fin n, OMA.S_mo_480034.adj G a b = if G.Adj a b then 1 else 0 := by
      intro a b; unfold OMA.S_mo_480034.adj; split_ifs <;> simp [*]
    simp only [Matrix.mulVec, dotProduct, hadj_def]
    symm
    have hmap : ∑ w ∈ c.verts, (if G.Adj (c.emb v) w then (1 : ℝ) else 0) * z w =
        ∑ w : Fin n, (if G.Adj (c.emb v) w then (1 : ℝ) else 0) * z w := by
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnw => ?_
      have hna : ¬ G.Adj (c.emb v) w := by
        intro hadj
        rcases (hcyc c hc v w).mp hadj with rfl | rfl <;>
          exact hnw (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      simp [hna]
    rw [← hmap, CyclePiece.verts, Finset.sum_map]
    refine Finset.sum_congr rfl fun v' _ => ?_
    congr 1
    have hiff : G.Adj (c.emb v) (c.emb v') ↔
        (v.val + 1) % c.len = v'.val ∨ (v'.val + 1) % c.len = v.val := by
      rw [hcyc c hc v (c.emb v')]
      simp only [Function.Embedding.apply_eq_iff_eq, Fin.ext_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · right; rw [h, Nat.mod_add_mod, show v.val + c.len - 1 + 1 = v.val + c.len by
            have := c.hlen; omega, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      · rintro (h | h)
        · exact Or.inl h.symm
        · right; rw [← h]
          have h3 := c.hlen
          by_cases hv' : v'.val + 1 < c.len
          · rw [Nat.mod_eq_of_lt hv', show v'.val + 1 + c.len - 1 = v'.val + c.len by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt v'.isLt]
          · have : v'.val + 1 = c.len := by omega
            rw [this, Nat.mod_self, zero_add, show c.len - 1 = v'.val by omega,
              Nat.mod_eq_of_lt v'.isLt]
    simp only [cycAdj]
    by_cases h : G.Adj (c.emb v) (c.emb v')
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hmv : (blockProjOfList lam cs).mulVec z (c.emb u) =
      (cycProj c.len (cycFreq lam c.len)).mulVec (fun v => z (c.emb v)) u := by
    simp only [Matrix.mulVec, dotProduct]
    have hres : ∑ y ∈ c.verts, blockProjOfList lam cs (c.emb u) y * z y =
        ∑ y : Fin n, blockProjOfList lam cs (c.emb u) y * z y := by
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
      obtain ⟨c₂, hc₂, hy₂⟩ := hcov y
      have hne : c ≠ c₂ := fun h => hny (h ▸ hy₂)
      have hxc' : c.emb u ∈ c.verts := Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
      rw [blockProjOfList_apply_diff lam hpw hc hc₂ hne hxc' hy₂, zero_mul]
    rw [← hres, CyclePiece.verts, Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ => by
      rw [blockProjOfList_apply_same lam hpw hc u v]
  rw [hmv, congrFun (cycProj_mulVec_eigenvector hlam0 hlam1 c.hlen hsub_eig) u]
  split_ifs <;> rfl

lemma blockProjOfList_spec_eq {n : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {G : SimpleGraph (Fin n)} {cs : List (CyclePiece n)}
    (hcyc : ∀ c ∈ cs, c.IsCycleOf G)
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ x : Fin n, ∃ c ∈ cs, x ∈ c.verts)
    {X : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (horth : X.transpose * X = 1) (heig : OMA.S_mo_480034.adj G * X = X * Matrix.diagonal d) :
    blockProjOfList lam cs =
      X * Matrix.diagonal (fun i => if 2 * Real.cos (Real.pi * lam) < d i then (1 : ℝ) else 0) *
        X.transpose := by
  have hXXt : X * X.transpose = 1 := mul_eq_one_comm.mp horth
  have hmulX : blockProjOfList lam cs * X =
      X * Matrix.diagonal (fun i => if 2 * Real.cos (Real.pi * lam) < d i then (1 : ℝ) else 0) := by
    ext x i
    have hcol : (OMA.S_mo_480034.adj G).mulVec (fun y => X y i) = d i • (fun y => X y i) := by
      ext y
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M y i) heig
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using this
    have hp := congrFun (blockProjOfList_mulVec_eig hlam0 hlam1 hcyc hpw hcov hcol) x
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hgt : 2 * Real.cos (Real.pi * lam) < d i
    · rw [if_pos hgt] at hp ⊢; exact hp
    · rw [if_neg hgt] at hp ⊢; exact hp
  calc blockProjOfList lam cs = blockProjOfList lam cs * (X * X.transpose) := by rw [hXXt, Matrix.mul_one]
    _ = (blockProjOfList lam cs * X) * X.transpose := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hmulX]

lemma blockProjOfList_trace {n : ℕ} (lam : ℝ) {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ x : Fin n, ∃ c ∈ cs, x ∈ c.verts) :
    (blockProjOfList lam cs).trace =
      ((cs.map fun c => 2 * cycFreq lam c.len + 1).sum : ℝ) := by
  have hper : ∀ c ∈ cs,
      ∑ x ∈ c.verts, blockProjOfList lam cs x x = ((2 * cycFreq lam c.len + 1 : ℕ) : ℝ) := by
    intro c hc
    rw [CyclePiece.verts, Finset.sum_map]
    have : ∀ u : Fin c.len, blockProjOfList lam cs (c.emb u) (c.emb u) =
        cycProj c.len (cycFreq lam c.len) u u :=
      fun u => blockProjOfList_apply_same lam hpw hc u u
    change ∑ u : Fin c.len, blockProjOfList lam cs (c.emb u) (c.emb u) = _
    rw [Finset.sum_congr rfl (fun u _ => this u)]
    exact cycProj_trace (by have := c.hlen; omega)
  have hfold : ∀ (l : List (CyclePiece n)),
      (∀ c ∈ l, ∑ x ∈ c.verts, blockProjOfList lam cs x x =
        ((2 * cycFreq lam c.len + 1 : ℕ) : ℝ)) →
      l.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) →
      ∑ x ∈ l.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅,
        blockProjOfList lam cs x x =
        ((l.map fun c => 2 * cycFreq lam c.len + 1).sum : ℝ) := by
    intro l h1 h2
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.pairwise_cons] at h2
      have hdisj : Disjoint hd.verts (tl.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅) := by
        have hp := h2.1; clear h1 h2 ih
        induction tl with
        | nil => simp
        | cons a t iht =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hp a List.mem_cons_self, iht (fun z hz => hp z (List.mem_cons_of_mem _ hz))⟩
      simp only [List.foldr_cons, Finset.sum_union hdisj, List.map_cons, List.sum_cons,
        Nat.cast_add]
      rw [h1 hd List.mem_cons_self, ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) h2.2]
      push_cast; ring
  have huniv : cs.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅ = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]
    obtain ⟨c, hc, hx⟩ := hcov x
    clear hper hfold hpw hcov
    induction cs with
    | nil => cases hc
    | cons hd tl ih =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (ih hc)
  rw [← hfold cs hper hpw, huniv]
  rfl

lemma blockProjOfList_trace_approx {n : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ x : Fin n, ∃ c ∈ cs, x ∈ c.verts) :
    |(blockProjOfList lam cs).trace - lam * (n : ℝ)| ≤ (cs.length : ℝ) := by
  have hlen : (n : ℝ) = ((cs.map CyclePiece.len).sum : ℝ) := by
    exact_mod_cast (cycle_decomp_sum_len hpw hcov).symm
  rw [blockProjOfList_trace lam hpw hcov, hlen]
  clear hpw hcov hlen
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons]
    have ⟨_, _, hhd⟩ := cycFreq_spec hlam0 hlam1 hd.hlen
    have hsplit : ((2 * cycFreq lam hd.len + 1 : ℕ) : ℝ) +
        (((tl.map fun c => 2 * cycFreq lam c.len + 1).sum : ℕ) : ℝ) -
        lam * ((hd.len : ℝ) + ((tl.map CyclePiece.len).sum : ℝ)) =
        (((2 * cycFreq lam hd.len + 1 : ℕ) : ℝ) - lam * (hd.len : ℝ)) +
        ((((tl.map fun c => 2 * cycFreq lam c.len + 1).sum : ℕ) : ℝ) -
          lam * ((tl.map CyclePiece.len).sum : ℝ)) := by ring
    have hsplit' : ((2 * cycFreq lam hd.len : ℕ) : ℝ) + 1 +
        (((tl.map fun c => 2 * cycFreq lam c.len + 1).sum : ℕ) : ℝ) -
        lam * ((hd.len : ℝ) + ((tl.map CyclePiece.len).sum : ℝ)) =
        (((2 * cycFreq lam hd.len + 1 : ℕ) : ℝ) - lam * (hd.len : ℝ)) +
        ((((tl.map fun c => 2 * cycFreq lam c.len + 1).sum : ℕ) : ℝ) -
          lam * ((tl.map CyclePiece.len).sum : ℝ)) := by push_cast; ring
    clear hsplit; rw [Nat.cast_one, hsplit']
    exact le_trans (abs_add_le _ _) (by linarith)

lemma blockProjOfList_mask_pow_trace {n : ℕ} (lam : ℝ) {cs : List (CyclePiece n)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ x : Fin n, ∃ c ∈ cs, x ∈ c.verts)
    (p : Fin n → Prop) [DecidablePred p] {j : ℕ} (hj : 0 < j) :
    ((maskMat p (blockProjOfList lam cs)) ^ j).trace =
      (cs.map fun c =>
        ((maskMat (fun u : Fin c.len => p (c.emb u))
          (cycProj c.len (cycFreq lam c.len))) ^ j).trace).sum := by
  have hpow_same : ∀ (r : ℕ) {c : CyclePiece n}, c ∈ cs → ∀ u v : Fin c.len,
      ((maskMat p (blockProjOfList lam cs)) ^ (r + 1)) (c.emb u) (c.emb v) =
        ((maskMat (fun u' : Fin c.len => p (c.emb u'))
          (cycProj c.len (cycFreq lam c.len))) ^ (r + 1)) u v ∧
      ∀ y : Fin n, y ∉ c.verts →
        ((maskMat p (blockProjOfList lam cs)) ^ (r + 1)) (c.emb u) y = 0 := by
    intro r
    induction r with
    | zero =>
      intro c hc u v
      refine ⟨by rw [zero_add, pow_one, pow_one]; dsimp only [maskMat]; rw [blockProjOfList_apply_same lam hpw hc u v], ?_⟩
      intro y hy
      obtain ⟨c₂, hc₂, hy₂⟩ := hcov y
      have hne : c ≠ c₂ := fun h => hy (h ▸ hy₂)
      have hxu : c.emb u ∈ c.verts := Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
      rw [zero_add, pow_one]; dsimp only [maskMat]
      rw [blockProjOfList_apply_diff lam hpw hc hc₂ hne hxu hy₂, ite_self]
    | succ r ih =>
      intro c hc u v
      constructor
      · rw [pow_succ (maskMat p (blockProjOfList lam cs)) (r + 1),
          pow_succ (maskMat (fun w => p (c.emb w)) (cycProj c.len (cycFreq lam c.len))) (r + 1),
          Matrix.mul_apply, Matrix.mul_apply]
        have hres : ∑ z ∈ c.verts,
            ((maskMat p (blockProjOfList lam cs)) ^ (r + 1)) (c.emb u) z *
              maskMat p (blockProjOfList lam cs) z (c.emb v) =
            ∑ z : Fin n,
              ((maskMat p (blockProjOfList lam cs)) ^ (r + 1)) (c.emb u) z *
                maskMat p (blockProjOfList lam cs) z (c.emb v) :=
          Finset.sum_subset (Finset.subset_univ _) fun z _ hnz => by
            rw [(ih hc u u).2 z hnz, zero_mul]
        rw [← hres, CyclePiece.verts, Finset.sum_map]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [(ih hc u w).1]
        simp only [maskMat, blockProjOfList_apply_same lam hpw hc w v]
      · intro y hy
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hzc : z ∈ c.verts
        · obtain ⟨c₂, hc₂, hy₂⟩ := hcov y
          have hne : c ≠ c₂ := fun h => hy (h ▸ hy₂)
          simp only [maskMat, blockProjOfList_apply_diff lam hpw hc hc₂ hne hzc hy₂, ite_self,
            mul_zero]
        · rw [(ih hc u u).2 z hzc, zero_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let M := (maskMat p (blockProjOfList lam cs)) ^ (r + 1)
  have hper : ∀ c ∈ cs, ∑ x ∈ c.verts, M x x =
      ((maskMat (fun u : Fin c.len => p (c.emb u))
        (cycProj c.len (cycFreq lam c.len))) ^ (r + 1)).trace := by
    intro c hc
    rw [CyclePiece.verts, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ => (hpow_same r hc u u).1
  have hfold : ∀ (l : List (CyclePiece n)),
      (∀ c ∈ l, ∑ x ∈ c.verts, M x x =
        ((maskMat (fun u : Fin c.len => p (c.emb u))
          (cycProj c.len (cycFreq lam c.len))) ^ (r + 1)).trace) →
      l.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) →
      ∑ x ∈ l.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅, M x x =
        (l.map fun c =>
          ((maskMat (fun u : Fin c.len => p (c.emb u))
            (cycProj c.len (cycFreq lam c.len))) ^ (r + 1)).trace).sum := by
    intro l h1 h2
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.pairwise_cons] at h2
      have hdisj : Disjoint hd.verts (tl.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅) := by
        have hp := h2.1; clear h1 h2 ih
        induction tl with
        | nil => simp
        | cons a t iht =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hp a List.mem_cons_self, iht (fun z hz => hp z (List.mem_cons_of_mem _ hz))⟩
      simp only [List.foldr_cons, Finset.sum_union hdisj, List.map_cons, List.sum_cons]
      rw [h1 hd List.mem_cons_self, ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) h2.2]
  have huniv : cs.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅ = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]
    obtain ⟨c, hc, hx⟩ := hcov x
    clear hpow_same hper hfold hpw hcov
    induction cs with
    | nil => cases hc
    | cons hd tl ih =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (ih hc)
  rw [← hfold cs hper hpw, huniv]
  rfl

noncomputable def canonProj {n : ℕ} (lam : ℝ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hG : TwoRegular G then blockProjOfList lam (Classical.choose (cycle_decomp G hG)) else 0

lemma adj_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) : (OMA.S_mo_480034.adj G).IsSymm := by
  classical
  ext i j; simp only [Matrix.transpose_apply, OMA.S_mo_480034.adj]
  by_cases h : G.Adj j i
  · simp [h, SimpleGraph.adj_symm G h]
  · have h' : ¬ G.Adj i j := fun hij => h (SimpleGraph.adj_symm G hij)
    simp [h, h']

lemma exists_orderedEigenbasis {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, OMA.S_mo_480034.IsOrderedEigenbasis G X := by
  have hAh : (OMA.S_mo_480034.adj G).IsHermitian := by
    simpa [Matrix.IsHermitian] using (adj_isSymm G).eq
  let b := hAh.eigenvectorBasis
  let ev := hAh.eigenvalues
  -- Sort `-ev` increasingly via `Tuple.sort`, so `ev ∘ σ` is antitone
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -ev i)
  let d : Fin n → ℝ := fun i => ev (σ i)
  have hanti : Antitone d := by
    intro i j hij
    have := Tuple.monotone_sort (fun r => -ev r) hij
    dsimp only [Function.comp_apply] at this
    dsimp only [d]; linarith
  let X : Matrix (Fin n) (Fin n) ℝ := fun i j => (b (σ j)).ofLp i
  have horth : X.transpose * X = 1 := by
    ext i j
    change ∑ x : Fin n, (b (σ i)).ofLp x * (b (σ j)).ofLp x = if i = j then 1 else 0
    have h1 : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b (σ i)) (b (σ j)) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
      · rw [if_neg hij]; exact b.orthonormal.2 (fun h => hij (σ.injective h))
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have heig : OMA.S_mo_480034.adj G * X = X * Matrix.diagonal d := by
    ext i j
    have hmv := congrFun (hAh.mulVec_eigenvectorBasis (σ j)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
    change ∑ x : Fin n, OMA.S_mo_480034.adj G i x * (b (σ j)).ofLp x =
      ∑ x : Fin n, (b (σ x)).ofLp i * (if x = j then d x else 0)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d, b]
    rw [mul_comm]
    exact hmv
  exact ⟨X, d, horth, heig, hanti⟩

lemma canonProj_eq_block {n : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {G : SimpleGraph (Fin n)} (hG : TwoRegular G) {cs : List (CyclePiece n)}
    (hcyc : ∀ c ∈ cs, c.IsCycleOf G)
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hcov : ∀ x : Fin n, ∃ c ∈ cs, x ∈ c.verts) :
    canonProj lam G = blockProjOfList lam cs := by
  obtain ⟨X, d, horth, heig, _⟩ := exists_orderedEigenbasis G
  simp only [canonProj, dif_pos hG]
  obtain ⟨hcyc0, hpw0, hcov0⟩ := Classical.choose_spec (cycle_decomp G hG)
  rw [blockProjOfList_spec_eq hlam0 hlam1 hcyc0 hpw0 hcov0 horth heig,
      blockProjOfList_spec_eq hlam0 hlam1 hcyc hpw hcov horth heig]

def relabelGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj (π u) (π v)
  symm := ⟨fun _ _ h => SimpleGraph.adj_symm G h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

lemma relabelGraph_twoRegular {n : ℕ} (π : Equiv.Perm (Fin n)) {G : SimpleGraph (Fin n)}
    (hG : TwoRegular G) : TwoRegular (relabelGraph π G) := by
  intro u
  have himg : π '' (relabelGraph π G).neighborSet u = G.neighborSet (π u) := by
    ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, relabelGraph]
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ hz, fun h => ⟨π.symm y, by simpa using h, by simp⟩⟩
  rw [← Set.ncard_image_of_injective _ π.injective, himg, hG (π u)]

lemma canonProj_relabel {n : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (π : Equiv.Perm (Fin n)) {G : SimpleGraph (Fin n)} (hG : TwoRegular G) :
    canonProj lam (relabelGraph π G) = (canonProj lam G).submatrix π π := by
  have hGr := relabelGraph_twoRegular π hG
  obtain ⟨cs, hcyc, hpw, hcov⟩ := cycle_decomp G hG
  obtain ⟨X, d, horth, heig, _⟩ := exists_orderedEigenbasis G
  let X' : Matrix (Fin n) (Fin n) ℝ := X.submatrix π id
  have horth' : X'.transpose * X' = 1 := by
    rw [← horth]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, X', Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv π _ _ (fun _ => rfl)
  have heig' : OMA.S_mo_480034.adj (relabelGraph π G) * X' = X' * Matrix.diagonal d := by
    ext u i
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (π u) i) heig
    simp only [Matrix.mul_apply, X', Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply] at h1 ⊢
    rw [← h1]
    refine Fintype.sum_equiv π _ _ fun v => ?_
    classical
    by_cases h : G.Adj (π u) (π v) <;> simp [OMA.S_mo_480034.adj, relabelGraph, h]
  obtain ⟨cs', hcyc', hpw', hcov'⟩ := cycle_decomp (relabelGraph π G) hGr
  rw [canonProj_eq_block hlam0 hlam1 hGr hcyc' hpw' hcov',
      blockProjOfList_spec_eq hlam0 hlam1 hcyc' hpw' hcov' horth' heig',
      canonProj_eq_block hlam0 hlam1 hG hcyc hpw hcov,
      blockProjOfList_spec_eq hlam0 hlam1 hcyc hpw hcov horth heig]
  ext u v
  simp [Matrix.mul_apply, X']

lemma trace_mask_relabel {n k j : ℕ} (π : Equiv.Perm (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    ((maskMat (fun u : Fin n => u.val < k) (P.submatrix π π)) ^ j).trace =
      ((maskMat (fun v : Fin n => (π.symm v).val < k) P) ^ j).trace := by
  have hpow : ∀ r : ℕ,
      (maskMat (fun u : Fin n => u.val < k) (P.submatrix π π)) ^ r =
        ((maskMat (fun v : Fin n => (π.symm v).val < k) P) ^ r).submatrix π π := by
    intro r
    induction r with
    | zero => ext u v; simp [Matrix.one_apply, π.injective.eq_iff]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      refine Fintype.sum_equiv π _ _ fun w => ?_
      simp [maskMat]
  rw [hpow j]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv π _ _ (fun _ => rfl)

lemma orthog_diag_proj_opLe {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (horth : X.transpose * X = 1) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    OpLe (X * Matrix.diagonal w * X.transpose) 1 := by
  have hsym : (X * Matrix.diagonal w * X.transpose).IsSymm := by
    ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]
  have hXXt : X * X.transpose = 1 := mul_eq_one_comm.mp horth
  refine opLe_of_quad_le hsym zero_le_one fun x => ?_
  let y : Fin n → ℝ := X.transpose.mulVec x
  have hdiag_entry : ∀ a b : Fin n, (X * Matrix.diagonal w * X.transpose) a b = ∑ c : Fin n, w c * X a c * X b c := by
    intro a b; simp [Matrix.mul_apply, Matrix.diagonal_apply]; exact Finset.sum_congr rfl fun c _ => by ring
  have hquad : dotProduct x ((X * Matrix.diagonal w * X.transpose).mulVec x) =
      ∑ c : Fin n, w c * (y c) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hdiag_entry, y, Matrix.transpose_apply, sq]
    have h1 : ∀ a, x a * ∑ b, (∑ c, w c * X a c * X b c) * x b = ∑ c, w c * (X a c * x a * ∑ b, X b c * x b) := by
      intro a
      calc x a * ∑ b, (∑ c, w c * X a c * X b c) * x b
          = ∑ b, ∑ c, x a * (w c * X a c * X b c * x b) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ c, ∑ b, w c * (X a c * x a * (X b c * x b)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ c, w c * (X a c * x a * ∑ b, X b c * x b) := by
            exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hnorm : ∑ i : Fin n, (y i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    have : ∑ i : Fin n, (y i) ^ 2 = dotProduct x ((X * X.transpose).mulVec x) := by
      simp only [y, sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [this, hXXt]; simp [dotProduct, sq]
  rw [hquad, one_mul, ← hnorm,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (sq_nonneg _))]
  exact Finset.sum_le_sum fun i _ => by nlinarith [(hw i).2, sq_nonneg (y i)]

lemma orthog_diag_isPsd_and_trace {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (horth : X.transpose * X = 1) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsPsd (X * Matrix.diagonal w * X.transpose) ∧
      (X * Matrix.diagonal w * X.transpose).trace = ∑ i : Fin n, w i := by
  have hsym : (X * Matrix.diagonal w * X.transpose).IsSymm := by
    ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]
  refine ⟨⟨hsym, fun x => ?_⟩, ?_⟩
  · have hdiag_entry : ∀ a b : Fin n, (X * Matrix.diagonal w * X.transpose) a b = ∑ c : Fin n, w c * X a c * X b c := by
      intro a b; simp [Matrix.mul_apply, Matrix.diagonal_apply]; exact Finset.sum_congr rfl fun c _ => by ring
    have : dotProduct x ((X * Matrix.diagonal w * X.transpose).mulVec x) =
        ∑ c : Fin n, w c * (X.transpose.mulVec x c) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, hdiag_entry, Matrix.transpose_apply, sq]
      have h1 : ∀ a, x a * ∑ b, (∑ c, w c * X a c * X b c) * x b = ∑ c, w c * (X a c * x a * ∑ b, X b c * x b) := by
        intro a
        calc x a * ∑ b, (∑ c, w c * X a c * X b c) * x b
            = ∑ b, ∑ c, x a * (w c * X a c * X b c * x b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ c, ∑ b, w c * (X a c * x a * (X b c * x b)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ c, w c * (X a c * x a * ∑ b, X b c * x b) := by
              exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [this]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hw c) (sq_nonneg _)
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, horth, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag]

lemma block_gram_trace_eq_row {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} (hj : 0 < j) :
    let W := OMA.S_mo_480034.block hk hm X
    ((W.transpose * W) ^ j).trace = ((W * W.transpose) ^ j).trace := by
  intro W
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hcomm : ∀ t : ℕ, W * (W.transpose * W) ^ t = (W * W.transpose) ^ t * W := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ W, ← Matrix.mul_assoc, hcomm r,
    Matrix.mul_assoc, ← pow_succ]

lemma block_gram_trace_eq_mask {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} (hj : 0 < j) :
    let W := OMA.S_mo_480034.block hk hm X
    let P := X * Matrix.diagonal (fun i : Fin n => if i.val < m then (1 : ℝ) else 0) * X.transpose
    ((W.transpose * W) ^ j).trace = ((maskMat (fun i : Fin n => i.val < k) P) ^ j).trace := by
  intro W P
  rw [block_gram_trace_eq_row hk hm X hj]
  have hentry : ∀ a b : Fin k, (W * W.transpose) a b =
      P (Fin.castLE hk a) (Fin.castLE hk b) := by
    intro a b
    simp only [P, W, OMA.S_mo_480034.block, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have : ∑ r : Fin n, (if r.val < m then X (Fin.castLE hk a) r else 0) *
        X (Fin.castLE hk b) r =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < m),
          X (Fin.castLE hk a) r * X (Fin.castLE hk b) r := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [this]
    refine Finset.sum_bij (fun (r : Fin m) _ => Fin.castLE hm r)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castLE hm r), r.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hpow : ∀ t : ℕ,
      (∀ a b : Fin k, ((W * W.transpose) ^ (t + 1)) a b =
        ((maskMat (fun i : Fin n => i.val < k) P) ^ (t + 1)) (Fin.castLE hk a) (Fin.castLE hk b)) ∧
      (∀ x y : Fin n, ¬ x.val < k → ((maskMat (fun i : Fin n => i.val < k) P) ^ (t + 1)) x y = 0) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun a b => by simp [maskMat, a.isLt, b.isLt, hentry a b],
        fun x y hx => by simp [maskMat, hx]⟩
    | succ t ih =>
      refine ⟨fun a b => ?_, fun x y hx => ?_⟩
      · rw [pow_succ (W * W.transpose) (t + 1),
          pow_succ (maskMat (fun i : Fin n => i.val < k) P) (t + 1),
          Matrix.mul_apply, Matrix.mul_apply]
        have hres : ∑ z ∈ Finset.univ.filter (fun z : Fin n => z.val < k),
            ((maskMat (fun i : Fin n => i.val < k) P) ^ (t + 1)) (Fin.castLE hk a) z *
              maskMat (fun i : Fin n => i.val < k) P z (Fin.castLE hk b) =
            ∑ z : Fin n,
              ((maskMat (fun i : Fin n => i.val < k) P) ^ (t + 1)) (Fin.castLE hk a) z *
                maskMat (fun i : Fin n => i.val < k) P z (Fin.castLE hk b) :=
          Finset.sum_subset (Finset.subset_univ _) fun z _ hnz => by
            have : ¬ z.val < k := fun h => hnz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [maskMat, this]
        rw [← hres]
        refine Finset.sum_bij (fun c _ => Fin.castLE hk c)
          (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun z hz => ⟨⟨z.val, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun c _ => by rw [ih.1 a c, hentry c b]; simp [maskMat, c.isLt, b.isLt])
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun z _ => by rw [ih.2 x z hx, zero_mul]
  simp only [Matrix.trace, Matrix.diag]
  have hres : ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.val < k),
      ((maskMat (fun i : Fin n => i.val < k) P) ^ (r + 1)) x x =
      ∑ x : Fin n, ((maskMat (fun i : Fin n => i.val < k) P) ^ (r + 1)) x x :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hnx =>
      (hpow r).2 x x (fun h => hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [← hres]
  exact Finset.sum_bij (fun a _ => Fin.castLE hk a)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun x hx => ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun a _ => (hpow r).1 a a)

lemma eigenbasis_sub_canonProj_le {n k m : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hk : k ≤ n) (hm : m ≤ n) {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : OMA.S_mo_480034.IsOrderedEigenbasis G X)
    {j : ℕ} (hj : 0 < j) :
    let W := OMA.S_mo_480034.block hk hm X
    |((W.transpose * W) ^ j).trace -
      ((maskMat (fun i : Fin n => i.val < k) (canonProj lam G)) ^ j).trace| ≤
      (j : ℝ) * (|(m : ℝ) - lam * (n : ℝ)| + ∑ v : Fin n, (1 : ℝ) / (cycleLenOf G v : ℝ)) := by
  intro W
  obtain ⟨d, horth, heig, hanti⟩ := hX
  obtain ⟨cs, hcyc, hpw, hcov⟩ := cycle_decomp G hG
  rw [block_gram_trace_eq_mask hk hm X hj, canonProj_eq_block hlam0 hlam1 hG hcyc hpw hcov]
  let τ := 2 * Real.cos (Real.pi * lam)
  let Sgt : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => τ < d i)
  let q : ℕ := Sgt.card
  -- Because `d` is antitone, `i ∈ Sgt ↔ i.val < q`
  have hinit : ∀ i : Fin n, τ < d i ↔ i.val < q := by
    have hdown : ∀ a b : Fin n, a.val ≤ b.val → b ∈ Sgt → a ∈ Sgt := fun a b hab hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hanti hab)⟩
    have hset : Sgt = Finset.univ.filter (fun i : Fin n => i.val < q) := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsub : Finset.univ.filter (fun a : Fin n => a.val ≤ b.val) ⊆ Sgt :=
          fun a ha => hdown a b (Finset.mem_filter.mp ha).2 hb
        have hcard_le : (Finset.univ.filter (fun a : Fin n => a.val ≤ b.val)).card = b.val + 1 := by
          have : Finset.univ.filter (fun a : Fin n => a.val ≤ b.val) =
              (Finset.range (b.val + 1)).attach.map
                ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
                 fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach]
            exact ⟨fun h => ⟨⟨a.val, Finset.mem_range.mpr (by omega)⟩, Fin.ext rfl⟩,
              fun ⟨x, hx⟩ => by have hxv : x.1 = a.val := congrArg Fin.val hx; have := Finset.mem_range.mp x.2; omega⟩
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        have := Finset.card_le_card hsub
        rw [hcard_le] at this; dsimp [q]; omega
      · have hqle : q ≤ n := by simpa [q] using Finset.card_le_univ Sgt
        have hcq : (Finset.univ.filter (fun i : Fin n => i.val < q)).card = q := by
          have : Finset.univ.filter (fun i : Fin n => i.val < q) =
              (Finset.range q).attach.map
                ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hqle⟩,
                 fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach]
            exact ⟨fun h => ⟨⟨a.val, Finset.mem_range.mpr h⟩, Fin.ext rfl⟩,
              fun ⟨x, hx⟩ => by rw [← hx]; exact Finset.mem_range.mp x.2⟩
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        rw [hcq]
    intro i
    have := Finset.ext_iff.mp hset i
    simpa [Sgt] using this
  let w₁ : Fin n → ℝ := fun i => if i.val < m then 1 else 0
  let w₂ : Fin n → ℝ := fun i => if i.val < q then 1 else 0
  let d₁ : Fin n → ℝ := fun i => if q ≤ i.val ∧ i.val < m then 1 else 0
  let d₂ : Fin n → ℝ := fun i => if m ≤ i.val ∧ i.val < q then 1 else 0
  have hQeq : blockProjOfList lam cs = X * Matrix.diagonal w₂ * X.transpose := by
    rw [blockProjOfList_spec_eq hlam0 hlam1 hcyc hpw hcov horth heig]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, w₂]
      by_cases hq : i.val < q
      · rw [if_pos hq, if_pos ((hinit i).mpr hq)]
      · rw [if_neg hq, if_neg (fun h => hq ((hinit i).mp h))]
    · simp [hij]
  have hP := orthog_diag_proj_opLe horth (w := w₁) (fun i => by dsimp [w₁]; split_ifs <;> norm_num)
  have hQ := orthog_diag_proj_opLe horth (w := w₂) (fun i => by dsimp [w₂]; split_ifs <;> norm_num)
  have ⟨hD₁, ht₁⟩ := orthog_diag_isPsd_and_trace horth (w := d₁)
    (fun i => by dsimp [d₁]; split_ifs <;> norm_num)
  have ⟨hD₂, ht₂⟩ := orthog_diag_isPsd_and_trace horth (w := d₂)
    (fun i => by dsimp [d₂]; split_ifs <;> norm_num)
  have hdiff : X * Matrix.diagonal w₁ * X.transpose - X * Matrix.diagonal w₂ * X.transpose =
      X * Matrix.diagonal d₁ * X.transpose - X * Matrix.diagonal d₂ * X.transpose := by
    have hw : w₁ - w₂ = d₁ - d₂ := by
      ext i; simp only [Pi.sub_apply, w₁, w₂, d₁, d₂]
      by_cases h1' : i.val < m <;> by_cases h2' : i.val < q
      · simp [h1', h2', show ¬ q ≤ i.val by omega, show ¬ m ≤ i.val by omega]
      · simp [h1', h2', show q ≤ i.val by omega]
      · simp [h1', h2', show m ≤ i.val by omega]
      · simp [h1', h2']
    have : ∀ a b : Fin n → ℝ,
        X * Matrix.diagonal a * X.transpose - X * Matrix.diagonal b * X.transpose =
        X * Matrix.diagonal (a - b) * X.transpose := fun a b => by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [this, this, hw]
  have hbd := trace_pow_mask_sub_of_psd_diff (fun i : Fin n => i.val < k) hP hQ hD₁ hD₂ hdiff j
  rw [← hQeq] at hbd
  refine le_trans hbd (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j))
  rw [ht₁, ht₂]
  have hq_trace : (q : ℝ) = (blockProjOfList lam cs).trace := by
    rw [hQeq, (orthog_diag_isPsd_and_trace horth (w := w₂)
      (fun i => by dsimp [w₂]; split_ifs <;> norm_num)).2]
    have hqle : q ≤ n := by simpa [q] using Finset.card_le_univ Sgt
    simp only [w₂, Finset.sum_boole]
    congr 1
    have : (Finset.univ.filter (fun i : Fin n => i.val < q)).card = q := by
      have hmap : Finset.univ.filter (fun i : Fin n => i.val < q) =
          (Finset.range q).attach.map
            ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hqle⟩,
             fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun h => ⟨⟨a.val, Finset.mem_range.mpr h⟩, Fin.ext rfl⟩,
          fun ⟨x, hx⟩ => by rw [← hx]; exact Finset.mem_range.mp x.2⟩
      rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact this.symm
  have hsum_d : (∑ i : Fin n, d₁ i) + (∑ i : Fin n, d₂ i) = |(m : ℝ) - (q : ℝ)| := by
    have hcard_ico : ∀ a b : ℕ, b ≤ n →
        (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then (1 : ℝ) else 0) = ((b - a : ℕ) : ℝ) := by
      intro a b hbn
      simp only [Finset.sum_boole]
      congr 1
      have : Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b) =
          (Finset.Ico a b).attach.map
            ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hbn⟩,
             fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun h => ⟨⟨i.val, Finset.mem_Ico.mpr h⟩, Fin.ext rfl⟩,
          fun ⟨x, hx⟩ => by rw [← hx]; exact Finset.mem_Ico.mp x.2⟩
      rw [this, Finset.card_map, Finset.card_attach, Nat.card_Ico]
    have hqle : q ≤ n := by simpa [q] using Finset.card_le_univ Sgt
    rw [hcard_ico q m hm, hcard_ico m q hqle]
    rcases le_total q m with hqm | hmq
    · have hqm' : (q : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hqm
      rw [Nat.sub_eq_zero_of_le hqm, Nat.cast_zero, add_zero, Nat.cast_sub hqm,
        abs_of_nonneg (sub_nonneg.mpr hqm')]
    · have hmq' : (m : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hmq
      rw [Nat.sub_eq_zero_of_le hmq, Nat.cast_zero, zero_add, Nat.cast_sub hmq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hmq')]
  rw [hsum_d, hq_trace]
  have htr_app := blockProjOfList_trace_approx hlam0 hlam1 hpw hcov
  rw [cycle_count_eq_sum_inv hcyc hpw hcov] at htr_app
  have htri := abs_sub_le (m : ℝ) (lam * (n : ℝ)) (blockProjOfList lam cs).trace
  rw [abs_sub_comm (lam * (n : ℝ))] at htri
  linarith

lemma meanTrace_div_n_tendsto {κ lam : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n)
    (hk_tend : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    (hm_tend : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 lam))
    (X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ n G, OMA.S_mo_480034.TwoRegular G → OMA.S_mo_480034.IsOrderedEigenbasis G (X n G))
    {j : ℕ} (hj : 0 < j) {c : ℝ}
    (hc : ∀ R : ℕ, 1 ≤ R →
      |localMomentTrunc κ lam R j hj - c| ≤ truncErrConst j / Real.sqrt (R : ℝ)) :
    Tendsto (fun n : ℕ => OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (n : ℝ))
      atTop (𝓝 c) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick `R ≥ 1` so truncation error is `< ε / 6`
  let R : ℕ := max 1 (Nat.ceil ((6 * (truncErrConst j + 1) / ε) ^ 2) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_small : truncErrConst j / Real.sqrt (R : ℝ) < ε / 6 := by
    have hRp : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR1)
    have htc : 0 ≤ truncErrConst j := by unfold truncErrConst; positivity
    have hlt : Nat.ceil ((6 * (truncErrConst j + 1) / ε) ^ 2) < R := by
      have := le_max_right 1 (Nat.ceil ((6 * (truncErrConst j + 1) / ε) ^ 2) + 1); omega
    have hsq : (6 * (truncErrConst j + 1) / ε) ^ 2 < (R : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
    have hrt : 6 * (truncErrConst j + 1) / ε < Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * (truncErrConst j + 1) / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [div_lt_iff₀ hRp]
    have := (div_lt_iff₀ hε).mp hrt
    nlinarith
  -- Step 2: pick `L₀` and `N_loc` so long-cycle local moment is within `ε / 6` of `localMomentTrunc`
  obtain ⟨L_app, N_loc, hloc_app⟩ :=
    cycLocalMoment_approx hκ0 hlam0 hlam1 hk_tend R hj (show 0 < ε / 6 by linarith)
  let L₀ : ℕ := max L_app (max (4 * R + 3) (2 * (j * R) + 3))
  -- Step 3: combine all `n → ∞` smallness thresholds
  have hev_m : ∀ᶠ n in atTop, (j : ℝ) * |(m n : ℝ) / (n : ℝ) - lam| < ε / 12 := by
    have h1 := Metric.tendsto_atTop.mp hm_tend (ε / (12 * (j : ℝ))) (by positivity)
    refine (eventually_atTop.mpr h1).mono fun n hn => ?_
    rw [Real.dist_eq] at hn
    have hjp : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hn' : |(m n : ℝ) / (n : ℝ) - lam| < (ε / 12) / (j : ℝ) := by
      rwa [div_div]
    linarith [(lt_div_iff₀ hjp).mp hn']
  have hev_cyc : ∀ᶠ (n : ℕ) in atTop, (j : ℝ) * ((1 + 4 * Real.sqrt (n : ℝ)) / (n : ℝ)) < ε / 12 := by
    have ht : Tendsto (fun n : ℕ => (j : ℝ) * ((1 + 4 * Real.sqrt (n : ℝ)) / (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => 4 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
          (tendsto_atTop_atTop.mpr (fun b : ℝ => ⟨Nat.ceil (max 0 b ^ 2), fun a ha => by
            rcases le_or_gt b 0 with hb | hb
            · exact le_trans hb (Real.sqrt_nonneg _)
            · rw [← Real.sqrt_sq hb.le]; apply Real.sqrt_le_sqrt
              have h1 := le_trans (Nat.le_ceil (max 0 b ^ 2)) (Nat.cast_le.mpr ha)
              rwa [max_eq_right hb.le] at h1⟩) : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop).inv_tendsto_atTop
      have hsum : Tendsto (fun n : ℕ => (j : ℝ) * ((1 : ℝ) / (n : ℝ) + 4 / Real.sqrt (n : ℝ)))
          atTop (𝓝 ((j : ℝ) * (0 + 0))) := tendsto_const_nhds.mul (h1.add h2)
      simp only [add_zero, mul_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnp.le
      congr 1
      rw [add_div]; congr 1
      have hsp : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
      rw [div_eq_div_iff hsp hnp.ne']; nlinarith [hsq]
    exact ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 12 by linarith))
  have hev_k : ∀ᶠ n in atTop, j ≤ k n := by
    have h1 := hk_tend.eventually (lt_mem_nhds (show κ / 2 < κ by linarith))
    filter_upwards [h1, eventually_ge_atTop (Nat.ceil (2 * (j : ℝ) / κ) + 1)] with n ha hb
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hgt : 2 * (j : ℝ) / κ < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _)
        (Nat.cast_lt.mpr (show Nat.ceil (2 * (j : ℝ) / κ) < n by omega))
    have : (j : ℝ) < (k n : ℝ) := by
      have a1 : κ / 2 * (n : ℝ) < (k n : ℝ) := (lt_div_iff₀ hnp).mp ha
      have a2 : 2 * (j : ℝ) < (n : ℝ) * κ := (div_lt_iff₀ hκ0).mp hgt
      linarith
    exact_mod_cast this.le
  have hloc_abs : |localMomentTrunc κ lam R j hj| ≤ |c| + ε := by
    have h1 := hc R hR1
    have h2 := abs_sub_le (localMomentTrunc κ lam R j hj) c 0
    simp only [sub_zero] at h2; linarith
  have hev_short : ∀ᶠ n in atTop,
      (1 + |c| + ε) * ((L₀ : ℝ) / ((n - L₀ : ℕ) : ℝ)) < ε / 6 := by
    have hsub_tend : Tendsto (fun n : ℕ => ((n - L₀ : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b + L₀, fun a ha => by omega⟩)
    have ht : Tendsto (fun n : ℕ => (1 + |c| + ε) * ((L₀ : ℝ) / ((n - L₀ : ℕ) : ℝ)))
        atTop (𝓝 ((1 + |c| + ε) * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hsub_tend)
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 6 by linarith))
  have hall := hev_m.and (hev_cyc.and (hev_k.and (hev_short.and
    (eventually_ge_atTop (max 6 (max (L₀ + 3) N_loc))))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hm_err, hcyc_err, hjk, hshort_err, hn_ge⟩ := hN n hn
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hnL : L₀ + 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)
  have hnloc : N_loc ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hgpos : (0 : ℝ) < (graphsFinset n).card :=
    Nat.cast_pos.mpr (graphsFinset_card_pos (by omega))
  -- Define canonical average `canonMean`
  let canonMean : ℝ :=
    (∑ G ∈ graphsFinset n,
      ((maskMat (fun i : Fin n => i.val < k n) (canonProj lam G)) ^ j).trace) /
      ((graphsFinset n).card : ℝ)
  have hmt_eq : OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j =
      (∑ G ∈ graphsFinset n,
        let W := OMA.S_mo_480034.block (hk n) (hm n) (X n G); ((W.transpose * W) ^ j).trace) /
        ((graphsFinset n).card : ℝ) := by
    unfold OMA.S_mo_480034.meanTrace; dsimp only
    exact congrArg₂ (· / ·)
      (Finset.sum_congr (by ext G; simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun _ _ => rfl)
      (congrArg (fun s : Finset (SimpleGraph (Fin n)) => (s.card : ℝ))
        (by ext G; simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl))
  -- Bound 1: `|meanTrace / n - canonMean / n| < ε / 6`
  have hbd1 : |OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (n : ℝ) -
      canonMean / (n : ℝ)| < ε / 6 := by
    rw [hmt_eq]; dsimp only [canonMean]
    rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hnp,
      abs_div, abs_of_pos hgpos]
    have h1 : |∑ G ∈ graphsFinset n,
        ((((OMA.S_mo_480034.block (hk n) (hm n) (X n G)).transpose *
            OMA.S_mo_480034.block (hk n) (hm n) (X n G)) ^ j).trace -
         ((maskMat (fun i : Fin n => i.val < k n) (canonProj lam G)) ^ j).trace)| /
        ((graphsFinset n).card : ℝ) ≤
        (j : ℝ) * |(m n : ℝ) - lam * (n : ℝ)| +
        (j : ℝ) * (1 + 4 * Real.sqrt (n : ℝ)) := by
      refine le_trans (div_le_div_of_nonneg_right
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun G hG => by
          have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
          exact eigenbasis_sub_canonProj_le hlam0 hlam1 (hk n) (hm n) hGr (hX n G hGr) hj))
        hgpos.le) ?_
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hgpos.ne', ← Finset.mul_sum, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left (mean_cycle_count_le hn6) (Nat.cast_nonneg j)]
    calc _ ≤ ((j : ℝ) * |(m n : ℝ) - lam * (n : ℝ)| +
              (j : ℝ) * (1 + 4 * Real.sqrt (n : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right h1 hnp.le
      _ = (j : ℝ) * |(m n : ℝ) / (n : ℝ) - lam| +
          (j : ℝ) * ((1 + 4 * Real.sqrt (n : ℝ)) / (n : ℝ)) := by
          rw [add_div, mul_div_assoc, mul_div_assoc]; congr 2
          rw [show (m n : ℝ) / (n : ℝ) - lam = ((m n : ℝ) - lam * (n : ℝ)) / (n : ℝ) by field_simp,
            abs_div, abs_of_pos hnp]
      _ < ε / 6 := by linarith
  -- Symmetrize `canonMean` over `π : Equiv.Perm (Fin n)`
  have hfn_pos : (0 : ℝ) < (n.factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let permAvgG : SimpleGraph (Fin n) → ℝ := fun G =>
    (∑ π : Equiv.Perm (Fin n),
      ((maskMat (fun v : Fin n => (π v).val < k n) (canonProj lam G)) ^ j).trace) /
      ((n.factorial : ℕ) : ℝ)
  have hcanon_sym : canonMean =
      (∑ G ∈ graphsFinset n, permAvgG G) / ((graphsFinset n).card : ℝ) := by
    dsimp only [canonMean, permAvgG]
    congr 1
    have hfor_pi : ∀ π : Equiv.Perm (Fin n),
        ∑ G ∈ graphsFinset n,
          ((maskMat (fun i : Fin n => i.val < k n) (canonProj lam G)) ^ j).trace =
        ∑ G ∈ graphsFinset n,
          ((maskMat (fun v : Fin n => (π.symm v).val < k n) (canonProj lam G)) ^ j).trace := by
      intro π
      have hbij : ∑ G ∈ graphsFinset n,
          ((maskMat (fun i : Fin n => i.val < k n) (canonProj lam G)) ^ j).trace =
          ∑ G ∈ graphsFinset n,
            ((maskMat (fun i : Fin n => i.val < k n)
              (canonProj lam (relabelGraph π G))) ^ j).trace := by
        symm
        refine Finset.sum_bij (fun G _ => relabelGraph π G) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro G hG
          have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
          simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact relabelGraph_twoRegular π hGr
        · intro G₁ _ G₂ _ heq
          ext u v
          have := congrArg (fun H : SimpleGraph (Fin n) => H.Adj (π.symm u) (π.symm v)) heq
          simpa [relabelGraph] using this
        · intro G hG
          have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
          refine ⟨relabelGraph π.symm G, ?_, ?_⟩
          · simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact relabelGraph_twoRegular π.symm hGr
          · ext u v; simp [relabelGraph]
      rw [hbij]
      refine Finset.sum_congr rfl fun G hG => ?_
      have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
      rw [canonProj_relabel hlam0 hlam1 π hGr, trace_mask_relabel]
    have hsum_pi : ∑ G ∈ graphsFinset n,
        (∑ π : Equiv.Perm (Fin n),
          ((maskMat (fun v : Fin n => (π v).val < k n) (canonProj lam G)) ^ j).trace) /
          ((n.factorial : ℕ) : ℝ) =
        (∑ π : Equiv.Perm (Fin n),
          ∑ G ∈ graphsFinset n,
            ((maskMat (fun v : Fin n => (π.symm v).val < k n) (canonProj lam G)) ^ j).trace) /
          ((n.factorial : ℕ) : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)
    rw [hsum_pi]
    simp_rw [← hfor_pi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hfn_pos.ne']
  -- Per-graph bound on `|permAvgG G - n * localMomentTrunc|`
  have hperG : ∀ G ∈ graphsFinset n,
      |permAvgG G - (n : ℝ) * localMomentTrunc κ lam R j hj| ≤
        (1 + |c| + ε) *
          ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ) +
        (n : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6) := by
    intro G hG
    have hGr : TwoRegular G := by simp only [graphsFinset, Finset.mem_filter] at hG; exact hG.2
    obtain ⟨cs, hcyc, hpw, hcov⟩ := cycle_decomp G hGr
    have hdecomp : permAvgG G =
        (cs.map fun cy =>
          (∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace) /
            ((n.factorial : ℕ) : ℝ)).sum := by
      dsimp only [permAvgG]
      have : ∀ π : Equiv.Perm (Fin n),
          ((maskMat (fun v : Fin n => (π v).val < k n) (canonProj lam G)) ^ j).trace =
          (cs.map fun cy =>
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace).sum := fun π => by
        rw [canonProj_eq_block hlam0 hlam1 hGr hcyc hpw hcov]
        exact blockProjOfList_mask_pow_trace lam hpw hcov _ hj
      simp_rw [this]
      clear hcyc hpw hcov
      have hlist_div : ∀ (l : List (CyclePiece n)),
          (∑ π : Equiv.Perm (Fin n),
            (l.map fun cy =>
              ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace).sum) /
            ((n.factorial : ℕ) : ℝ) =
          (l.map fun cy =>
            (∑ π : Equiv.Perm (Fin n),
              ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace) /
              ((n.factorial : ℕ) : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div, ih]
      exact hlist_div cs
    -- Per-cycle bound
    have hper_cy : ∀ cy ∈ cs,
        |(∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace) /
            ((n.factorial : ℕ) : ℝ) -
          (cy.len : ℝ) * localMomentTrunc κ lam R j hj| ≤
        (if cy.len ≤ L₀ then (1 + |c| + ε) * (cy.len : ℝ) else 0) +
        (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6) := by
      intro cy _
      have ⟨h2lt, _, _⟩ := cycFreq_spec hlam0 hlam1 cy.hlen
      set h := cycFreq lam cy.len
      by_cases hshort : cy.len ≤ L₀
      · rw [if_pos hshort]
        have htr_bd : ∀ π : Equiv.Perm (Fin n),
            |((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len h)) ^ j).trace| ≤ (cy.len : ℝ) := by
          intro π
          have hM : OpLe ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len h)) ^ j) 1 := by
            simpa using opLe_pow (opLe_maskMat _ (opLe_cycProj h2lt)) j
          calc |((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                  (cycProj cy.len h)) ^ j).trace|
              ≤ ∑ u : Fin cy.len, (1 : ℝ) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
                have h1norm : ∑ v : Fin cy.len, ((Pi.single u (1 : ℝ) : Fin cy.len → ℝ) v) ^ 2 = 1 := by
                  rw [Finset.sum_eq_single u
                    (fun v _ hvu => by simp [Pi.single_eq_of_ne hvu])
                    (fun hu => absurd (Finset.mem_univ u) hu)]
                  simp
                have := hM.2.2 (Pi.single u 1)
                rw [h1norm, one_pow, mul_one] at this
                set Mj := (maskMat (fun u' : Fin cy.len => (π (cy.emb u')).val < k n) (cycProj cy.len h)) ^ j
                have hsingle : (Mj u u) ^ 2 ≤ 1 := by
                  refine le_trans ?_ this
                  have hterm : (((maskMat (fun u' : Fin cy.len => (π (cy.emb u')).val < k n)
                      (cycProj cy.len h)) ^ j).mulVec (Pi.single u 1) u) ^ 2 ≤ _ :=
                    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
                  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hterm
                have hdl : |Mj.diag u| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa only [sq_abs, Matrix.diag_apply, one_pow] using hsingle
                exact (abs_le_of_sq_le_sq' hdl zero_le_one).2
            _ = (cy.len : ℝ) := by simp
        have havg_bd : |(∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len h)) ^ j).trace) / ((n.factorial : ℕ) : ℝ)| ≤ (cy.len : ℝ) := by
          rw [abs_div, abs_of_pos hfn_pos, div_le_iff₀ hfn_pos]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc _ ≤ ∑ _π : Equiv.Perm (Fin n), (cy.len : ℝ) := Finset.sum_le_sum fun π _ => htr_bd π
            _ = (cy.len : ℝ) * (n.factorial : ℕ) := by simp [Fintype.card_perm, mul_comm]
        have htri := abs_sub_le
          ((∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len h)) ^ j).trace) / ((n.factorial : ℕ) : ℝ))
          0 ((cy.len : ℝ) * localMomentTrunc κ lam R j hj)
        simp only [sub_zero, zero_sub, abs_neg, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) cy.len)] at htri
        have htc_nn : 0 ≤ (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6) := by
          apply mul_nonneg (Nat.cast_nonneg _)
          have : 0 ≤ truncErrConst j := by unfold truncErrConst; positivity
          positivity
        have hmul_loc : (cy.len : ℝ) * |localMomentTrunc κ lam R j hj| ≤
            (cy.len : ℝ) * (|c| + ε) :=
          mul_le_mul_of_nonneg_left hloc_abs (Nat.cast_nonneg _)
        have hexp : (1 + |c| + ε) * (cy.len : ℝ) = (cy.len : ℝ) + (cy.len : ℝ) * (|c| + ε) := by ring
        linarith
      · rw [if_neg hshort, zero_add]
        have hgtL : L₀ < cy.len := by omega
        have hℓ_app : L_app ≤ cy.len := le_trans (le_max_left _ _) hgtL.le
        have hℓ_4R : 4 * R ≤ cy.len := by
          have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hgtL.le); omega
        have hℓ_2jR : 2 * (j * R) < cy.len := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hgtL.le); omega
        -- Truncate `cycProj` to `cycProjTrunc`
        let truncAvg : ℝ :=
          (∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProjTrunc cy.len h R)) ^ j).trace) / ((n.factorial : ℕ) : ℝ)
        have htrunc_eq : truncAvg = (cy.len : ℝ) * cycLocalMoment n (k n) cy.len h R j hj :=
          cycle_trunc_perm_expect (hk n) hj hjk hR1 hℓ_2jR cy.emb
        have hper_pi : ∀ π : Equiv.Perm (Fin n),
            |((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                (cycProj cy.len h)) ^ j).trace -
             ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                (cycProjTrunc cy.len h R)) ^ j).trace| ≤
            (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) := by
          intro π
          set p := fun u : Fin cy.len => (π (cy.emb u)).val < k n
          by_cases hj1 : j = 1
          · subst hj1
            have hteq : (maskMat p (cycProj cy.len h)).trace =
                (maskMat p (cycProjTrunc cy.len h R)).trace :=
              Finset.sum_congr rfl fun u _ => by simp [Matrix.diag, maskMat, cycProjTrunc, cycDist_self]
            rw [pow_one, pow_one, hteq, sub_self, abs_zero]
            have htc0 : 0 ≤ truncErrConst 1 := by unfold truncErrConst; positivity
            positivity
          · have hj2 : 2 ≤ j := by omega
            have hA : OpLe (maskMat p (cycProj cy.len h)) 10 :=
              opLe_maskMat p (opLe_mono (opLe_cycProj h2lt) (by norm_num))
            have hB : OpLe (maskMat p (cycProjTrunc cy.len h R)) 10 :=
              opLe_maskMat p (opLe_cycProjTrunc h2lt hR1 hℓ_4R)
            have htr := trace_pow_sub_le_frob hA hB (by norm_num) hj2
            have hfA : Real.sqrt (frobSq (maskMat p (cycProj cy.len h))) ≤ Real.sqrt (cy.len : ℝ) :=
              Real.sqrt_le_sqrt (le_trans (frobSq_maskMat_le _ _) (frobSq_cycProj_le h2lt))
            have hfB : Real.sqrt (frobSq (maskMat p (cycProjTrunc cy.len h R))) ≤
                Real.sqrt (cy.len : ℝ) :=
              Real.sqrt_le_sqrt (le_trans (frobSq_maskMat_le _ _) (frobSq_cycProjTrunc_le h2lt R))
            have hfD : Real.sqrt (frobSq (maskMat p (cycProj cy.len h) -
                maskMat p (cycProjTrunc cy.len h R))) ≤
                Real.sqrt (2 * (cy.len : ℝ) / (R : ℝ)) := by
              apply Real.sqrt_le_sqrt; rw [← maskMat_sub]
              exact le_trans (frobSq_maskMat_le _ _)
                (frobSq_cycProj_sub_trunc_le hR1 cy.hlen)
            refine le_trans htr ?_
            have hprod : Real.sqrt (frobSq (maskMat p (cycProj cy.len h) -
                  maskMat p (cycProjTrunc cy.len h R))) *
                (Real.sqrt (frobSq (maskMat p (cycProj cy.len h))) +
                 Real.sqrt (frobSq (maskMat p (cycProjTrunc cy.len h R)))) ≤
                10 * (cy.len : ℝ) / Real.sqrt (R : ℝ) := by
              calc _ ≤ Real.sqrt (2 * (cy.len : ℝ) / (R : ℝ)) * (2 * Real.sqrt (cy.len : ℝ)) :=
                    mul_le_mul hfD (by linarith) (by positivity) (by positivity)
                _ = (2 * Real.sqrt 2) * (Real.sqrt (cy.len : ℝ) * Real.sqrt (cy.len : ℝ)) /
                    Real.sqrt (R : ℝ) := by
                    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]; ring
                _ = (2 * Real.sqrt 2) * (cy.len : ℝ) / Real.sqrt (R : ℝ) := by
                    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
                _ ≤ 10 * (cy.len : ℝ) / Real.sqrt (R : ℝ) := by
                    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
                    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                    have : Real.sqrt 2 ≤ 2 := by
                      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                      apply Real.sqrt_le_sqrt; norm_num
                    linarith
            calc (j : ℝ) * (10 : ℝ) ^ (j - 2) * _ * _
                = (j : ℝ) * (10 : ℝ) ^ (j - 2) * (_ * _) := by ring
              _ ≤ (j : ℝ) * (10 : ℝ) ^ (j - 2) * (10 * (cy.len : ℝ) / Real.sqrt (R : ℝ)) :=
                  mul_le_mul_of_nonneg_left hprod (by positivity)
              _ = (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) := by
                  unfold truncErrConst; ring
        have hdiff1 : |(∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len h)) ^ j).trace) / ((n.factorial : ℕ) : ℝ) - truncAvg| ≤
            (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) := by
          dsimp only [truncAvg]
          rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hfn_pos,
            div_le_iff₀ hfn_pos]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc _ ≤ ∑ _π : Equiv.Perm (Fin n),
                (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) :=
                Finset.sum_le_sum fun π _ => hper_pi π
            _ = (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ)) * (n.factorial : ℕ) := by
                simp [Fintype.card_perm, mul_comm]
        have hdiff2 : |truncAvg - (cy.len : ℝ) * localMomentTrunc κ lam R j hj| ≤
            (cy.len : ℝ) * (ε / 6) := by
          rw [htrunc_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hloc_app n cy.len hnloc hℓ_app).le (Nat.cast_nonneg _)
        have htri := abs_sub_le
          ((∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len h)) ^ j).trace) / ((n.factorial : ℕ) : ℝ))
          truncAvg ((cy.len : ℝ) * localMomentTrunc κ lam R j hj)
        linarith
    -- Sum `hper_cy` over `cy ∈ cs`
    have hshort_sum : (cs.map fun cy => if cy.len ≤ L₀ then (cy.len : ℝ) else 0).sum =
        ((Finset.univ.filter (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ) := by
      have hper_s : ∀ cy ∈ cs,
          ((cy.verts.filter (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ) =
            if cy.len ≤ L₀ then (cy.len : ℝ) else 0 := by
        intro cy hcy
        have hcongr : cy.verts.filter (fun v : Fin n => cycleLenOf G v ≤ L₀) =
            if cy.len ≤ L₀ then cy.verts else ∅ := by
          ext v; by_cases hv : v ∈ cy.verts
          · have hcl := cycleLenOf_eq (hcyc cy hcy) hv
            by_cases hle : cy.len ≤ L₀ <;> simp [hv, hcl, hle]
          · by_cases hle : cy.len ≤ L₀ <;> simp [hv, hle]
        rw [hcongr]; split_ifs <;> simp [cy.card_verts]
      have hfold : ∀ (l : List (CyclePiece n)),
          (∀ cy ∈ l, ((cy.verts.filter (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ) =
            if cy.len ≤ L₀ then (cy.len : ℝ) else 0) →
          l.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) →
          (l.map fun cy => if cy.len ≤ L₀ then (cy.len : ℝ) else 0).sum =
            (((l.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅).filter
              (fun v : Fin n => cycleLenOf G v ≤ L₀)).card : ℝ) := by
        intro l h1 h2
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [List.pairwise_cons] at h2
          have hdisj : Disjoint hd.verts
              (tl.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅) := by
            have hp := h2.1; clear h1 h2 ih
            induction tl with
            | nil => simp
            | cons a t iht =>
              simp only [List.foldr_cons, Finset.disjoint_union_right]
              exact ⟨hp a List.mem_cons_self, iht (fun z hz => hp z (List.mem_cons_of_mem _ hz))⟩
          simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.filter_union]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Nat.cast_add,
            ← h1 hd List.mem_cons_self, ih (fun cy hcy => h1 cy (List.mem_cons_of_mem _ hcy)) h2.2]
      have huniv : cs.foldr (fun (c : CyclePiece n) acc => c.verts ∪ acc) ∅ = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]
        obtain ⟨cy, hcy, hv⟩ := hcov v
        clear hper_s hfold hpw hcov hcyc hdecomp hper_cy
        induction cs with
        | nil => cases hcy
        | cons hd tl ih =>
          rcases List.mem_cons.mp hcy with rfl | hcy
          · exact Finset.mem_union_left _ hv
          · exact Finset.mem_union_right _ (ih hcy)
      rw [hfold cs hper_s hpw, huniv]
    have hsum_len : (n : ℝ) = ((cs.map CyclePiece.len).sum : ℝ) := by
      exact_mod_cast (cycle_decomp_sum_len hpw hcov).symm
    rw [hdecomp, hsum_len, ← hshort_sum]
    have hlist_bd : ∀ (l : List (CyclePiece n)),
        (∀ cy ∈ l,
          |(∑ π : Equiv.Perm (Fin n),
              ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace) /
              ((n.factorial : ℕ) : ℝ) -
            (cy.len : ℝ) * localMomentTrunc κ lam R j hj| ≤
          (if cy.len ≤ L₀ then (1 + |c| + ε) * (cy.len : ℝ) else 0) +
          (cy.len : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6)) →
        |(l.map fun cy =>
            (∑ π : Equiv.Perm (Fin n),
              ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
                (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace) /
              ((n.factorial : ℕ) : ℝ)).sum -
          ((l.map CyclePiece.len).sum : ℝ) * localMomentTrunc κ lam R j hj| ≤
        (1 + |c| + ε) * (l.map fun cy => if cy.len ≤ L₀ then (cy.len : ℝ) else 0).sum +
        ((l.map CyclePiece.len).sum : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6) := by
      intro l hl
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hhd := hl hd List.mem_cons_self
        have htl := ih (fun cy hcy => hl cy (List.mem_cons_of_mem _ hcy))
        set a1 := (∑ π : Equiv.Perm (Fin n),
          ((maskMat (fun u : Fin hd.len => (π (hd.emb u)).val < k n)
            (cycProj hd.len (cycFreq lam hd.len))) ^ j).trace) / ((n.factorial : ℕ) : ℝ)
        set a2 := (tl.map fun cy =>
          (∑ π : Equiv.Perm (Fin n),
            ((maskMat (fun u : Fin cy.len => (π (cy.emb u)).val < k n)
              (cycProj cy.len (cycFreq lam cy.len))) ^ j).trace) / ((n.factorial : ℕ) : ℝ)).sum
        have hrew : a1 + a2 - ((hd.len : ℝ) + ((tl.map CyclePiece.len).sum : ℝ)) *
            localMomentTrunc κ lam R j hj =
            (a1 - (hd.len : ℝ) * localMomentTrunc κ lam R j hj) +
            (a2 - ((tl.map CyclePiece.len).sum : ℝ) * localMomentTrunc κ lam R j hj) := by ring
        have hif : (1 + |c| + ε) * (if hd.len ≤ L₀ then (hd.len : ℝ) else 0) =
            if hd.len ≤ L₀ then (1 + |c| + ε) * (hd.len : ℝ) else 0 := by split_ifs <;> ring
        rw [hrew, mul_add, hif]
        have htri := abs_add_le (a1 - (hd.len : ℝ) * localMomentTrunc κ lam R j hj)
          (a2 - ((tl.map CyclePiece.len).sum : ℝ) * localMomentTrunc κ lam R j hj)
        linarith
    exact hlist_bd cs hper_cy
  -- Average `hperG` over `G ∈ graphsFinset n` and divide by `n`
  have hbd2 : |canonMean / (n : ℝ) - localMomentTrunc κ lam R j hj| < 3 * (ε / 6) := by
    rw [hcanon_sym]
    have hrew : (∑ G ∈ graphsFinset n, permAvgG G) / ((graphsFinset n).card : ℝ) / (n : ℝ) -
        localMomentTrunc κ lam R j hj =
        ((∑ G ∈ graphsFinset n, (permAvgG G - (n : ℝ) * localMomentTrunc κ lam R j hj)) /
          ((graphsFinset n).card : ℝ)) / (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hgpos.ne', sub_div, mul_div_cancel_left₀ _ hnp.ne']
    rw [hrew, abs_div, abs_of_pos hnp, abs_div, abs_of_pos hgpos]
    have havg : |∑ G ∈ graphsFinset n, (permAvgG G - (n : ℝ) * localMomentTrunc κ lam R j hj)| /
        ((graphsFinset n).card : ℝ) ≤
        (1 + |c| + ε) * ((L₀ : ℝ) * (n : ℝ) / ((n - L₀ : ℕ) : ℝ)) +
        (n : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6) := by
      refine le_trans (div_le_div_of_nonneg_right
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hperG)) hgpos.le) ?_
      rw [Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hgpos.ne', ← Finset.mul_sum, mul_div_assoc]
      have h1ce : 0 ≤ 1 + |c| + ε := by linarith [abs_nonneg c]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mean_short_cycles_le L₀ hnL) h1ce) le_rfl
    calc _ ≤ ((1 + |c| + ε) * ((L₀ : ℝ) * (n : ℝ) / ((n - L₀ : ℕ) : ℝ)) +
              (n : ℝ) * (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6)) / (n : ℝ) :=
          div_le_div_of_nonneg_right havg hnp.le
      _ = (1 + |c| + ε) * ((L₀ : ℝ) / ((n - L₀ : ℕ) : ℝ)) +
          (truncErrConst j / Real.sqrt (R : ℝ) + ε / 6) := by field_simp
      _ < 3 * (ε / 6) := by linarith
  rw [Real.dist_eq]
  have hbd3 := hc R hR1
  have ht1 := abs_sub_le (OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (n : ℝ))
    (canonMean / (n : ℝ)) c
  have ht2 := abs_sub_le (canonMean / (n : ℝ)) (localMomentTrunc κ lam R j hj) c
  linarith

/-! ### Empirical spectral eigenvalues of `Wᵀ W` and `W Wᵀ` lie in `[0, 1]` -/

lemma symm_eigenvalues_pow_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAh : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ r : Fin d, (hAh.eigenvalues r) ^ j := by
  let b := hAh.eigenvectorBasis
  let ev := hAh.eigenvalues
  have hpow_eig : ∀ (t : ℕ) (r : Fin d),
      (A ^ t).mulVec (fun i => (b r).ofLp i) = (ev r) ^ t • (fun i => (b r).ofLp i) := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        hAh.mulVec_eigenvectorBasis r, smul_smul, pow_succ']
      dsimp only [ev, b]; rw [mul_comm]
  have horth : ∀ i₁ i₂ : Fin d, ∑ r : Fin d, (b r).ofLp i₁ * (b r).ofLp i₂ =
      if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    let ei := EuclideanSpace.single i₁ (1 : ℝ)
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w.ofLp i₂) (b.sum_repr ei)
    have hrepr : ∀ r, b.repr ei r = (b r).ofLp i₁ := fun r => by
      rw [b.repr_apply_apply]; simp [ei, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa [hrepr, ei, PiLp.single_apply, eq_comm] using h1
  calc (A ^ j).trace
      = ∑ i : Fin d, ∑ l : Fin d, (A ^ j) i l * (if l = i then 1 else 0) := by
        simp [Matrix.trace, Matrix.diag]
    _ = ∑ r : Fin d, ∑ i : Fin d, (b r).ofLp i * ((A ^ j).mulVec (fun l => (b r).ofLp l) i) := by
        simp_rw [← horth, Finset.mul_sum]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ r : Fin d, (ev r) ^ j := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp_rw [hpow_eig j r, Pi.smul_apply, smul_eq_mul]
        have hnorm : ∑ i : Fin d, (b r).ofLp i * (b r).ofLp i = 1 := by
          have h1 : ‖b r‖ = 1 := b.orthonormal.1 r
          have h2 : ‖b r‖ ^ 2 = ∑ i : Fin d, ((b r).ofLp i) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            simp
          simp_rw [← sq]; nlinarith
        calc ∑ i : Fin d, (b r).ofLp i * ((ev r) ^ j * (b r).ofLp i)
            = (ev r) ^ j * ∑ i : Fin d, (b r).ofLp i * (b r).ofLp i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (ev r) ^ j := by rw [hnorm, mul_one]

lemma gram_eigenvalues_mem_Icc {d₁ d₂ : ℕ} {W : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hsub : ∀ x : Fin d₂ → ℝ, ∑ i : Fin d₁, (W.mulVec x i) ^ 2 ≤ ∑ r : Fin d₂, (x r) ^ 2) :
    ∃ hAh : (W.transpose * W).IsHermitian,
      ∀ r : Fin d₂, hAh.eigenvalues r ∈ Set.Icc (0 : ℝ) 1 := by
  have hAh : (W.transpose * W).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.transpose_mul]
  refine ⟨hAh, fun r => ?_⟩
  let v : Fin d₂ → ℝ := fun i => (hAh.eigenvectorBasis r).ofLp i
  have hv : ∑ i : Fin d₂, (v i) ^ 2 = 1 := by
    have h1 : ‖hAh.eigenvectorBasis r‖ = 1 := hAh.eigenvectorBasis.orthonormal.1 r
    have h2 : ‖hAh.eigenvectorBasis r‖ ^ 2 = ∑ i : Fin d₂, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [v]
    nlinarith
  have hdot : dotProduct v ((W.transpose * W).mulVec v) = hAh.eigenvalues r := by
    rw [hAh.mulVec_eigenvectorBasis r, dotProduct_smul, smul_eq_mul]
    have : dotProduct v v = ∑ i, (v i) ^ 2 := by simp [dotProduct, sq]
    rw [this, hv, mul_one]
  have hsq : dotProduct v ((W.transpose * W).mulVec v) = ∑ i : Fin d₁, (W.mulVec v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨?_, ?_⟩
  · rw [← hdot, hsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [← hdot, hsq, ← hv]; exact hsub v

lemma block_col_subnorm {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (horth : X.transpose * X = 1) (x : Fin m → ℝ) :
    ∑ i : Fin k, ((OMA.S_mo_480034.block hk hm X).mulVec x i) ^ 2 ≤ ∑ r : Fin m, (x r) ^ 2 := by
  let xExt : Fin n → ℝ := fun j => if hj : j.val < m then x ⟨j.val, hj⟩ else 0
  have hmul : ∀ i : Fin k, (OMA.S_mo_480034.block hk hm X).mulVec x i =
      X.mulVec xExt (Fin.castLE hk i) := by
    intro i
    simp only [OMA.S_mo_480034.block, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, xExt]
    have : ∑ j : Fin n, X (Fin.castLE hk i) j * (if hj : j.val < m then x ⟨j.val, hj⟩ else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
          X (Fin.castLE hk i) j * (if hj : j.val < m then x ⟨j.val, hj⟩ else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnj => ?_
      have : ¬ j.val < m := fun h => hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [dif_neg this]
    rw [this]
    refine Finset.sum_bij (fun r _ => Fin.castLE hm r)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ => by simp [r.isLt])
  have hiso : ∑ i : Fin n, (X.mulVec xExt i) ^ 2 = ∑ j : Fin n, (xExt j) ^ 2 := by
    have : ∑ i : Fin n, (X.mulVec xExt i) ^ 2 =
        dotProduct xExt ((X.transpose * X).mulVec xExt) := by
      simp only [sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [this, horth]; simp [dotProduct, sq]
  have hxExt : ∑ j : Fin n, (xExt j) ^ 2 = ∑ r : Fin m, (x r) ^ 2 := by
    have : ∑ j : Fin n, (xExt j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), (xExt j) ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnj => ?_
      have : ¬ j.val < m := fun h => hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [xExt, dif_neg this]
    rw [this]; symm
    refine Finset.sum_bij (fun r _ => Fin.castLE hm r)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ => by simp [xExt, r.isLt])
  simp_rw [hmul]
  rw [← hxExt, ← hiso]
  exact finset_sum_le_of_inj (Fin.castLE hk) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun _ _ _ => sq_nonneg _) (fun _ _ => le_rfl)

lemma floor_mul_tendsto {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (∀ n : ℕ, Nat.floor (α * (n : ℝ)) ≤ n) ∧
    (∀ᶠ (n : ℕ) in atTop, 0 < Nat.floor (α * (n : ℝ))) ∧
    Tendsto (fun n : ℕ => (Nat.floor (α * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 α) := by
  refine ⟨fun n => Nat.floor_le_of_le (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]),
    ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (Nat.ceil (1 / α) + 1)] with n hn
    apply Nat.floor_pos.mpr
    have : 1 / α < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (show Nat.ceil (1 / α) < n by omega))
    have := (div_lt_iff₀ h0).mp this
    nlinarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε) + 1, fun n hn => ?_⟩
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hle : (Nat.floor (α * (n : ℝ)) : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
    have hgt : α * (n : ℝ) - 1 < (Nat.floor (α * (n : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (α * (n : ℝ))]
    rw [Real.dist_eq, show (Nat.floor (α * (n : ℝ)) : ℝ) / (n : ℝ) - α =
      ((Nat.floor (α * (n : ℝ)) : ℝ) - α * (n : ℝ)) / (n : ℝ) by field_simp,
      abs_div, abs_of_pos hnp]
    have hab : |(Nat.floor (α * (n : ℝ)) : ℝ) - α * (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hab hnp.le) ?_
    rw [div_lt_iff₀ hnp]
    linarith [(div_lt_iff₀ hε).mp
      (lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (show Nat.ceil (1 / ε) < n by omega)))]

theorem prove_main :
    ∀ κ lam : ℝ, 0 < κ → κ < 1 → 0 < lam → lam < 1 →
      ∃ μcol μrow : Measure ℝ,
      OMA.S_mo_480034.SupportedProbability μcol ∧ OMA.S_mo_480034.SupportedProbability μrow ∧
      (∀ j : ℕ, 0 < j →
        Tendsto (fun L : ℕ => OMA.S_mo_480034.bernoulliTrace κ lam L j / lam) atTop
          (𝓝 (∫ x, x ^ j ∂μcol)) ∧
        Tendsto (fun L : ℕ => OMA.S_mo_480034.bernoulliTrace κ lam L j / κ) atTop
          (𝓝 (∫ x, x ^ j ∂μrow))) ∧
      (∀ (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n),
        Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) →
        Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) →
        ∀ X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ,
          (∀ n G, OMA.S_mo_480034.TwoRegular G → OMA.S_mo_480034.IsOrderedEigenbasis G (X n G)) →
          ∀ j : ℕ, 0 < j →
            Tendsto (fun n : ℕ => OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (m n : ℝ))
              atTop (𝓝 (∫ x, x ^ j ∂μcol)) ∧
            Tendsto (fun n : ℕ => OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (k n : ℝ))
              atTop (𝓝 (∫ x, x ^ j ∂μrow))) := by
  classical
  intro κ lam hκ0 hκ1 hlam0 hlam1
  let limMom : ℕ → ℝ := fun j =>
    if hj : 0 < j then Classical.choose (exists_limitMoment hκ0 hκ1 hlam0 hlam1 hj) else 0
  have hlimMom : ∀ (j : ℕ) (hj : 0 < j),
      (∀ R : ℕ, 1 ≤ R → |localMomentTrunc κ lam R j hj - limMom j| ≤
        truncErrConst j / Real.sqrt (R : ℝ)) ∧
      Tendsto (fun L : ℕ => OMA.S_mo_480034.bernoulliTrace κ lam L j) atTop (𝓝 (limMom j)) := by
    intro j hj; simp only [limMom, dif_pos hj]
    exact Classical.choose_spec (exists_limitMoment hκ0 hκ1 hlam0 hlam1 hj)
  -- Reference sequences `k₀, m₀, X₀` to construct `μcol` and `μrow`
  let k₀ : ℕ → ℕ := fun n => Nat.floor (κ * (n : ℝ))
  let m₀ : ℕ → ℕ := fun n => Nat.floor (lam * (n : ℝ))
  obtain ⟨hk₀, hk₀_pos, hk₀_tend⟩ := floor_mul_tendsto hκ0 hκ1
  obtain ⟨hm₀, hm₀_pos, hm₀_tend⟩ := floor_mul_tendsto hlam0 hlam1
  let X₀ : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun n G => Classical.choose (exists_orderedEigenbasis G)
  have hX₀ : ∀ n G, OMA.S_mo_480034.IsOrderedEigenbasis G (X₀ n G) :=
    fun n G => Classical.choose_spec (exists_orderedEigenbasis G)
  have hmean_all : ∀ (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n),
      Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) →
      Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) →
      ∀ X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ,
        (∀ n G, OMA.S_mo_480034.TwoRegular G → OMA.S_mo_480034.IsOrderedEigenbasis G (X n G)) →
        ∀ j : ℕ, 0 < j →
          Tendsto (fun n : ℕ => OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (m n : ℝ))
            atTop (𝓝 (limMom j / lam)) ∧
          Tendsto (fun n : ℕ => OMA.S_mo_480034.meanTrace (hk n) (hm n) (X n) j / (k n : ℝ))
            atTop (𝓝 (limMom j / κ)) := by
    intro k m hk hm hkt hmt X hX j hj
    have htn := meanTrace_div_n_tendsto hκ0 hκ1 hlam0 hlam1 k m hk hm hkt hmt X hX hj
      (hlimMom j hj).1
    refine ⟨?_, ?_⟩
    · refine (htn.div hmt hlam0.ne').congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hnp]
    · refine (htn.div hkt hκ0.ne').congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hnp]
  -- Construct `μcol` from pooled eigenvalues of `Wᵀ * W` across `G ∈ graphsFinset n`
  let Ncol : ℕ → ℕ := fun n => (graphsFinset n).card * m₀ n
  let gEnum : (n : ℕ) → Fin (graphsFinset n).card ≃ {G // G ∈ graphsFinset n} :=
    fun n => (Fintype.equivFinOfCardEq (Fintype.card_coe (graphsFinset n))).symm
  let colEig : (n : ℕ) → (G : SimpleGraph (Fin n)) → Fin (m₀ n) → ℝ := fun n G =>
    let W := OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)
    let horth := (Classical.choose_spec (hX₀ n G)).1
    (Classical.choose (gram_eigenvalues_mem_Icc (block_col_subnorm (hk₀ n) (hm₀ n) horth))).eigenvalues
  let valsCol : (n : ℕ) → Fin (Ncol n) → ℝ := fun n idx =>
    let p := finProdFinEquiv.symm idx
    colEig n (gEnum n p.1).1 p.2
  have hNcol_pos : ∀ᶠ n in atTop, 0 < Ncol n := by
    filter_upwards [hm₀_pos, eventually_ge_atTop 3] with n hm hn
    exact Nat.mul_pos (graphsFinset_card_pos hn) hm
  have hvalsCol_mem : ∀ᶠ n in atTop, ∀ idx : Fin (Ncol n), valsCol n idx ∈ Set.Icc (0 : ℝ) 1 := by
    refine Eventually.of_forall fun n idx => ?_
    dsimp only [valsCol, colEig]
    set p := finProdFinEquiv.symm idx
    have horth := (Classical.choose_spec (hX₀ n (gEnum n p.1).1)).1
    exact Classical.choose_spec
      (gram_eigenvalues_mem_Icc (block_col_subnorm (hk₀ n) (hm₀ n) horth)) p.2
  have hmomCol : ∀ j : ℕ, 0 < j →
      Tendsto (fun n : ℕ => (∑ idx : Fin (Ncol n), (valsCol n idx) ^ j) / (Ncol n : ℝ))
        atTop (𝓝 (limMom j / lam)) := by
    intro j hj
    refine ((hmean_all k₀ m₀ hk₀ hm₀ hk₀_tend hm₀_tend X₀ (fun n G _ => hX₀ n G) j hj).1).congr' ?_
    refine Eventually.of_forall fun n => ?_
    have hsum : ∑ idx : Fin (Ncol n), (valsCol n idx) ^ j =
        ∑ G ∈ graphsFinset n,
          let W := OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G); ((W.transpose * W) ^ j).trace := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [valsCol, Equiv.symm_apply_apply]
      have hper : ∀ a : Fin (graphsFinset n).card,
          ∑ b : Fin (m₀ n), (colEig n (gEnum n a).1 b) ^ j =
          (((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n (gEnum n a).1)).transpose *
            OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n (gEnum n a).1)) ^ j).trace :=
        fun a => (symm_eigenvalues_pow_sum _ j).symm
      simp_rw [hper]
      rw [Fintype.sum_equiv (gEnum n) _
        (fun G : {G // G ∈ graphsFinset n} =>
          (((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G.1)).transpose *
            OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G.1)) ^ j).trace) (fun _ => rfl)]
      exact Finset.sum_coe_sort (graphsFinset n) (fun G =>
        (((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)).transpose *
          OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)) ^ j).trace)
    dsimp only
    have hmt : OMA.S_mo_480034.meanTrace (hk₀ n) (hm₀ n) (X₀ n) j =
        (∑ idx : Fin (Ncol n), (valsCol n idx) ^ j) / ((graphsFinset n).card : ℝ) := by
      rw [hsum]; unfold OMA.S_mo_480034.meanTrace; dsimp only
      exact congrArg₂ (· / ·)
        (Finset.sum_congr (by ext G; simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun _ _ => rfl)
        (congrArg (fun s : Finset (SimpleGraph (Fin n)) => (s.card : ℝ))
          (by ext G; simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl))
    rw [hmt, div_div]; dsimp only [Ncol]; push_cast; rfl
  obtain ⟨μcol, hμcol_prob, hμcol_mom⟩ :=
    exists_supportedProb_of_finite_moments (fun j => limMom j / lam) Ncol valsCol
      hNcol_pos hvalsCol_mem hmomCol
  -- Construct `μrow` symmetrically from pooled eigenvalues of `W * Wᵀ = (Wᵀ)ᵀ * Wᵀ`
  let Nrow : ℕ → ℕ := fun n => (graphsFinset n).card * k₀ n
  have hrow_sub : ∀ n G (x : Fin (k₀ n) → ℝ),
      ∑ r : Fin (m₀ n), ((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)).transpose.mulVec x r) ^ 2 ≤
      ∑ i : Fin (k₀ n), (x i) ^ 2 := by
    intro n G x
    have horthT : (X₀ n G).transpose.transpose * (X₀ n G).transpose = 1 := by
      rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp (Classical.choose_spec (hX₀ n G)).1
    have hbt : (OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)).transpose =
        OMA.S_mo_480034.block (hm₀ n) (hk₀ n) (X₀ n G).transpose := rfl
    rw [hbt]
    exact block_col_subnorm (hm₀ n) (hk₀ n) horthT x
  let rowEig : (n : ℕ) → (G : SimpleGraph (Fin n)) → Fin (k₀ n) → ℝ := fun n G =>
    (Classical.choose (gram_eigenvalues_mem_Icc (hrow_sub n G))).eigenvalues
  let valsRow : (n : ℕ) → Fin (Nrow n) → ℝ := fun n idx =>
    let p := finProdFinEquiv.symm idx
    rowEig n (gEnum n p.1).1 p.2
  have hNrow_pos : ∀ᶠ n in atTop, 0 < Nrow n := by
    filter_upwards [hk₀_pos, eventually_ge_atTop 3] with n hk' hn
    exact Nat.mul_pos (graphsFinset_card_pos hn) hk'
  have hvalsRow_mem : ∀ᶠ n in atTop, ∀ idx : Fin (Nrow n), valsRow n idx ∈ Set.Icc (0 : ℝ) 1 := by
    refine Eventually.of_forall fun n idx => ?_
    dsimp only [valsRow, rowEig]
    set p := finProdFinEquiv.symm idx
    exact Classical.choose_spec (gram_eigenvalues_mem_Icc (hrow_sub n (gEnum n p.1).1)) p.2
  have hmomRow : ∀ j : ℕ, 0 < j →
      Tendsto (fun n : ℕ => (∑ idx : Fin (Nrow n), (valsRow n idx) ^ j) / (Nrow n : ℝ))
        atTop (𝓝 (limMom j / κ)) := by
    intro j hj
    refine ((hmean_all k₀ m₀ hk₀ hm₀ hk₀_tend hm₀_tend X₀ (fun n G _ => hX₀ n G) j hj).2).congr' ?_
    refine Eventually.of_forall fun n => ?_
    have hsum : ∑ idx : Fin (Nrow n), (valsRow n idx) ^ j =
        ∑ G ∈ graphsFinset n,
          let W := OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G); ((W.transpose * W) ^ j).trace := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [valsRow, Equiv.symm_apply_apply]
      have hper : ∀ a : Fin (graphsFinset n).card,
          ∑ b : Fin (k₀ n), (rowEig n (gEnum n a).1 b) ^ j =
          (((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n (gEnum n a).1)).transpose *
            OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n (gEnum n a).1)) ^ j).trace := by
        intro a
        set W := OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n (gEnum n a).1)
        have h1 : ∑ b : Fin (k₀ n), (rowEig n (gEnum n a).1 b) ^ j =
            ((W.transpose.transpose * W.transpose) ^ j).trace :=
          (symm_eigenvalues_pow_sum _ j).symm
        rw [h1, Matrix.transpose_transpose, ← block_gram_trace_eq_row (hk₀ n) (hm₀ n) _ hj]
      simp_rw [hper]
      rw [Fintype.sum_equiv (gEnum n) _
        (fun G : {G // G ∈ graphsFinset n} =>
          (((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G.1)).transpose *
            OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G.1)) ^ j).trace) (fun _ => rfl)]
      exact Finset.sum_coe_sort (graphsFinset n) (fun G =>
        (((OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)).transpose *
          OMA.S_mo_480034.block (hk₀ n) (hm₀ n) (X₀ n G)) ^ j).trace)
    dsimp only
    have hmt : OMA.S_mo_480034.meanTrace (hk₀ n) (hm₀ n) (X₀ n) j =
        (∑ idx : Fin (Nrow n), (valsRow n idx) ^ j) / ((graphsFinset n).card : ℝ) := by
      rw [hsum]; unfold OMA.S_mo_480034.meanTrace; dsimp only
      exact congrArg₂ (· / ·)
        (Finset.sum_congr (by ext G; simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun _ _ => rfl)
        (congrArg (fun s : Finset (SimpleGraph (Fin n)) => (s.card : ℝ))
          (by ext G; simp only [graphsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl))
    rw [hmt, div_div]; dsimp only [Nrow]; push_cast; rfl
  obtain ⟨μrow, hμrow_prob, hμrow_mom⟩ :=
    exists_supportedProb_of_finite_moments (fun j => limMom j / κ) Nrow valsRow
      hNrow_pos hvalsRow_mem hmomRow
  refine ⟨μcol, μrow, ⟨hμcol_prob.1, hμcol_prob.2⟩, ⟨hμrow_prob.1, hμrow_prob.2⟩, ?_, ?_⟩
  · intro j hj
    rw [hμcol_mom j hj, hμrow_mom j hj]
    exact ⟨(hlimMom j hj).2.div_const lam, (hlimMom j hj).2.div_const κ⟩
  · intro k m hk hm hkt hmt X hX j hj
    rw [hμcol_mom j hj, hμrow_mom j hj]
    exact hmean_all k m hk hm hkt hmt X hX j hj

end Mo480034Proof

theorem OMA.solution : type_of% @OMA.S_mo_480034.main :=
  Mo480034Proof.prove_main
