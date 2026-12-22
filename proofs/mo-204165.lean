import OMAStatements.S_mo_204165
import Mathlib.LinearAlgebra.PID
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic

open OMA.S_mo_204165

namespace ShiftProof

noncomputable section

section Matrices

variable {K : Type} [Field K] {n : ℕ}

private def lr (A B : Matrix (Fin n) (Fin n) K) :
    Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun Z := A * Z * B
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

private lemma tr_lr (A B : Matrix (Fin n) (Fin n) K) :
    LinearMap.trace K _ (lr A B) = A.trace * B.trace := by
  let d := Matrix.stdBasis K (Fin n) (Fin n)
  have coord (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
      d.repr M (i,j) = M i j := by
    conv_rhs => rw [← d.sum_repr M]
    simp [Fintype.sum_prod_type, d, Matrix.stdBasis_eq_single, Matrix.sum_apply,
      Matrix.single_apply, ite_and]
  have entry (i j : Fin n) :
      lr A B (Matrix.single i j 1) i j = A i i * B j j := by
    change (A * Matrix.single i j (1 : K) * B) i j = _
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [LinearMap.trace_eq_matrix_trace K d]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    LinearMap.toMatrix_apply, coord]
  simp only [d, Matrix.stdBasis_eq_single, entry, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sl_trace (X Y : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    killingForm K (LieAlgebra.SpecialLinear.sl (Fin n) K) X Y =
      (2 * (n : K)) * Matrix.trace (X.1 * Y.1) := by
  let inst : LieRing (Matrix (Fin n) (Fin n) K) := LieRing.ofAssociativeRing
  let S := (LieAlgebra.SpecialLinear.sl (Fin n) K).toSubmodule
  let T := LieAlgebra.ad K _ X.1 ∘ₗ LieAlgebra.ad K _ Y.1
  have ht (Z) : T Z ∈ S := by
    change Matrix.trace (X.1 * (Y.1 * Z - Z * Y.1) - (Y.1 * Z - Z * Y.1) * X.1) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have he : T = lr (X.1 * Y.1) 1 - lr X.1 Y.1 - lr Y.1 X.1 + lr 1 (Y.1 * X.1) := by
    apply LinearMap.ext
    intro Z
    change X.1 * (Y.1 * Z - Z * Y.1) - (Y.1 * Z - Z * Y.1) * X.1 =
      X.1 * Y.1 * Z * 1 - X.1 * Z * Y.1 - Y.1 * Z * X.1 + 1 * Z * (Y.1 * X.1)
    noncomm_ring
  have hx : X.1.trace = 0 := X.2
  have hy : Y.1.trace = 0 := Y.2
  rw [killingForm_apply_apply]
  refine (LinearMap.trace_restrict_eq_of_forall_mem S T ht).trans ?_
  rw [he]
  simp only [map_add, map_sub, tr_lr, hx, hy, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_mul_comm Y.1 X.1]
  ring

end Matrices

private lemma telescope {W : Type} [AddCommGroup W]
    (f : ℤ → W) (c : W) (M R : ℕ)
    (lo : ∀ r : ℤ, r ≤ -(M : ℤ) + R → f r = 0)
    (hi : ∀ r : ℤ, (M : ℤ) - R ≤ r → f r = c)
    (m : ℤ) (hm : m.natAbs ≤ R) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (f j - f (j + m)) = (-m) • c := by
  let S (p : ℤ) := ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (f j - f (j + p))
  have step (p : ℤ) (hp : p.natAbs ≤ R) : S (p + 1) = S p - c := by
    have h := Finset.sum_Ico_int_sub M (fun j => f (j + p))
    have ht : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (f (j + p) - f (j + 1 + p)) = -c := by
      rw [Finset.sum_Icc_eq_sum_Ico_add _ (by omega), h, lo _ (by omega),
        hi ((M : ℤ) + 1 + p) (by omega)]
      abel
    unfold S
    rw [sub_eq_add_neg _ c, ← ht, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show j + (p + 1) = j + 1 + p by omega]
    abel
  change S m = _
  induction m using Int.inductionOn' (b := 0) with
  | zero => simp [S]
  | succ p hp ih =>
    rw [step p (by omega), ih (by omega), neg_add, add_smul, neg_one_smul, sub_eq_add_neg]
  | pred p hp ih =>
    have h := step (p - 1) hm
    rw [sub_add_cancel, ih (by omega)] at h
    rw [neg_sub, sub_eq_add_neg 1 p, add_smul, one_smul, h]
    abel

variable {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
  [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K L) (e : ι → L) (B : LinearMap.BilinForm K L)
  (sym : ∀ x y, B x y = B y x)
  (inv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
  (dual : ∀ i j, B (b i) (e j) = if i = j then 1 else 0)

include dual in
private lemma coord (x : L) (j : ι) : b.repr x j = B x (e j) := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, dual]
  simp

include dual in
private lemma expand (x : L) : ∑ i, B x (e i) • b i = x := by
  simp_rw [← coord b e B dual]
  exact b.sum_repr x

include dual in
private lemma separate {x y : L} (h : ∀ z, B x z = B y z) : x = y := by
  apply b.repr.injective
  ext i
  rw [coord b e B dual, coord b e B dual, h]

include sym dual in
private lemma expand' (x : L) : ∑ i, B (b i) x • e i = x := by
  apply separate b e B dual
  intro z
  rw [sym _ z, sym x z]
  conv_lhs => rw [← expand b e B dual z]
  conv_rhs => rw [← expand b e B dual z]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dual, mul_comm]

include sym inv dual in
private lemma casimir (h : K) (hk : killingForm K L = (2 * h) • B)
    (x : L) : adCasimir (K := K) b e x = (2 * h) • x := by
  apply separate b e B dual
  intro y
  have ht (i : ι) : B ⁅b i, ⁅e i, x⁆⁆ y =
      b.repr ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) (b i)) i := by
    rw [coord b e B dual, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      sym _ y, ← inv, sym _ ⁅e i, x⁆, inv, sym (e i)]
  calc
    _ = ∑ i, B ⁅b i, ⁅e i, x⁆⁆ y := by
      simp [adCasimir, map_sum, LinearMap.sum_apply]
    _ = killingForm K L x y := by
      simp_rw [ht]
      rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    _ = _ := by simp [hk]

include sym inv dual in
private lemma transfer {W : Type} [AddCommGroup W] [Module K W]
    (F : L →ₗ[K] L →ₗ[K] W) (y : L) :
    ∑ i, F ⁅b i, y⁆ (e i) = - ∑ i, F (b i) ⁅e i, y⁆ := by
  have hc (i j : ι) : B ⁅b i, y⁆ (e j) = - B (b i) ⁅e j, y⁆ := by
    rw [inv, ← lie_skew y (e j), map_neg]
  calc
    _ = ∑ i, ∑ j, B ⁅b i, y⁆ (e j) • F (b j) (e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← expand b e B dual ⁅b i, y⁆]
      simp [map_sum, LinearMap.sum_apply]
    _ = _ := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← expand' b e B sym dual ⁅e j, y⁆]
      simp [hc, map_sum]

variable [CharZero K]

include sym dual in
private lemma bracket_zero : ∑ i, ⁅b i, e i⁆ = 0 := by
  have ha : ∑ i, ⁅b i, e i⁆ = ∑ i, ∑ j, B (e i) (e j) • ⁅b i, b j⁆ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← expand b e B dual (e i)]
    simp [lie_sum, lie_smul]
  have hb : (2 : K) • (∑ i, ⁅b i, e i⁆) = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg, ha, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sym, ← smul_neg]
    exact congrArg (fun z => B (e i) (e j) • z) (lie_skew (b j) (b i)).symm
  exact (smul_eq_zero.mp hb).resolve_left two_ne_zero

variable {V : Type} [AddCommGroup V] [Module K V]
  (k : K) (r : ℤ → L →ₗ[K] Module.End K V)
  (comm : ∀ x y p q, r p x * r q y - r q y * r p x =
    r (p + q) ⁅x, y⁆ + (if p + q = 0 then (p : K) * k * B x y else 0) •
      (1 : Module.End K V))

private def central (a : K) (p q : ℤ) := if p + q = 0 then (p : K) * a else 0

omit [CharZero K] in
include comm in
private lemma modes (x y : L) (p q : ℤ) :
    r p x * r q y - r q y * r p x =
    r (p + q) ⁅x, y⁆ + central k p q • B x y • (1 : Module.End K V) := by
  rw [comm, smul_smul]
  simp [central, ite_mul]

private def U (y : L) (p q : ℤ) :=
  ∑ i, r p (b i) * r q ⁅e i, y⁆

include sym inv dual comm in
private lemma anomaly (h : K) (hk : killingForm K L = (2 * h) • B)
    (y : L) (p q : ℤ) :
    U b e r y p q - (∑ i, r q ⁅e i, y⁆ * r p (b i)) = (2 * h) • r (p + q) y := by
  have ha : ∑ i, ⁅b i, ⁅e i, y⁆⁆ = (2 * h) • y := by
    simpa [adCasimir, LinearMap.sum_apply] using casimir b e B sym inv dual h hk y
  have hz : ∑ i, B (b i) ⁅e i, y⁆ = 0 := by
    simp_rw [← inv]
    rw [← LinearMap.sum_apply, ← map_sum, bracket_zero b e B sym dual, map_zero,
      LinearMap.zero_apply]
  unfold U
  rw [← Finset.sum_sub_distrib]
  simp_rw [modes B k r comm]
  rw [Finset.sum_add_distrib, ← map_sum, ha, map_smul,
    ← Finset.smul_sum, ← Finset.sum_smul, hz, zero_smul, smul_zero, add_zero]

include sym dual comm in
private lemma reorder (n j : ℤ) (A : Module.End K V) :
    let T := ∑ i, normalOrderTerm (fun x p => r p x) (b i) (e i) n j
    let P := ∑ i, r j (b i) * r (n - j) (e i)
    T * A - A * T = P * A - A * P := by
  dsimp only [normalOrderTerm]
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte]
    rfl
  simp only [hj, ↓reduceIte]
  let P := ∑ i, r j (b i) * r (n - j) (e i)
  let Q := ∑ i, r (n - j) (e i) * r j (b i)
  change Q * A - A * Q = P * A - A * P
  have he : P - Q = central k j (n - j) • (∑ i, B (b i) (e i)) • (1 : Module.End K V) := by
    unfold P Q
    rw [← Finset.sum_sub_distrib]
    simp_rw [modes B k r comm]
    rw [Finset.sum_add_distrib, ← map_sum, bracket_zero b e B sym dual, map_zero,
      zero_add, ← Finset.smul_sum, ← Finset.sum_smul]
  have hc : (P - Q) * A = A * (P - Q) := by
    rw [he]
    simp
  rw [sub_mul, mul_sub] at hc
  rw [← sub_eq_zero, show Q * A - A * Q - (P * A - A * P) =
    (A * P - A * Q) - (P * A - Q * A) by abel, hc, sub_self]

set_option maxHeartbeats 600000 in
include sym inv dual comm in
private lemma product_comm (y : L) (p q m : ℤ) :
    let P := ∑ i, r p (b i) * r q (e i)
    P * r m y - r m y * P =
      U b e r y p (q + m) - U b e r y (p + m) q +
      central k q m • r p y + central k p m • r q y := by
  have ha : ∑ i, r (p + m) ⁅b i, y⁆ * r q (e i) = - U b e r y (p + m) q :=
    transfer b e B sym inv dual
      ((LinearMap.mul K (Module.End K V)).compl₁₂ (r (p + m)) (r q)) y
  have hb : ∑ i, B (e i) y • r p (b i) = r p y := by
    conv_lhs => arg 2; ext i; rw [sym (e i) y]
    simpa only [map_sum, map_smul] using congrArg (r p) (expand b e B dual y)
  have he : ∑ i, B (b i) y • r q (e i) = r q y := by
    simpa only [map_sum, map_smul] using congrArg (r q) (expand' b e B sym dual y)
  have leib (A D C : Module.End K V) :
      A * D * C - C * (A * D) = A * (D * C - C * D) + (A * C - C * A) * D := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  dsimp only
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [leib, modes B k r comm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← Finset.smul_sum, hb, he, ha]
  unfold U
  abel

private def term (n j : ℤ) :=
  ∑ i, normalOrderTerm (fun x p => r p x) (b i) (e i) n j

private def F (y : L) (t j : ℤ) := U b e r y j (t - j)

include sym inv dual comm in
private lemma term_comm (y : L) (n m j : ℤ) :
    term b e r n j * r m y - r m y * term b e r n j =
      (F b e r y (m + n) j - F b e r y (m + n) (j + m)) +
      (if j = m + n then (-(m : K) * k) • r (m + n) y else 0) +
      (if j = -m then (-(m : K) * k) • r (m + n) y else 0) := by
  have hc : central k (n - j) m • r j y =
      if j = m + n then (-(m : K) * k) • r (m + n) y else 0 := by
    by_cases hj : j = m + n
    · rw [if_pos hj, central, if_pos (by omega), show n - j = -m by omega, Int.cast_neg, hj]
    · rw [if_neg hj, central, if_neg (by omega), zero_smul]
  have hd : central k j m • r (n - j) y =
      if j = -m then (-(m : K) * k) • r (m + n) y else 0 := by
    by_cases hj : j = -m
    · rw [if_pos hj, central, if_pos (by omega), show n - j = m + n by omega, hj, Int.cast_neg]
    · rw [if_neg hj, central, if_neg (by omega), zero_smul]
  unfold term
  rw [reorder b e B sym dual k r comm, product_comm b e B sym inv dual k r comm,
    hc, hd]
  unfold F
  rw [show m + n - (j + m) = n - j by omega, show n - j + m = m + n - j by omega]

variable (smooth : ∀ v : V, ∃ N : ℕ, ∀ x : L, ∀ m : ℤ, (N : ℤ) ≤ m → r m x v = 0)

omit [CharZero K] [DecidableEq ι] in
include smooth in
private lemma stable (n : ℤ) (v : V) :
    ∃ M₀ : ℕ, ∀ M₁ M₂ : ℕ, M₀ ≤ M₁ → M₀ ≤ M₂ →
      sugawaraSum (fun x p => r p x) b e n M₁ v =
      sugawaraSum (fun x p => r p x) b e n M₂ v := by
  obtain ⟨N, hN⟩ := smooth v
  let D := N + n.natAbs
  have hs (M : ℕ) (hM : D ≤ M) :
      sugawaraSum (fun x p => r p x) b e n D v =
      sugawaraSum (fun x p => r p x) b e n M v := by
    simp only [sugawaraSum, LinearMap.smul_apply, LinearMap.sum_apply]
    apply congrArg ((2 : K)⁻¹ • ·)
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j _ hj
      simp only [Finset.mem_Icc, D] at hj
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold normalOrderTerm
      split
      · rw [LinearMap.comp_apply, hN _ _ (by omega), map_zero]
      · rw [LinearMap.comp_apply, hN _ _ (by omega), map_zero]
  exact ⟨D, fun _ _ h₁ h₂ => (hs _ h₁).symm.trans (hs _ h₂)⟩

set_option maxHeartbeats 600000 in
include sym inv dual comm smooth in
private lemma total (h : K) (hk : killingForm K L = (2 * h) • B)
    (n m : ℤ) (y : L) (v : V) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      sugawaraSum (fun x p => r p x) b e n M (r m y v) -
        r m y (sugawaraSum (fun x p => r p x) b e n M v) =
        -((k + h) * (m : K)) • r (m + n) y v := by
  obtain ⟨N, hN⟩ := smooth v
  refine ⟨N + n.natAbs + 2 * m.natAbs, ?_⟩
  intro M hM
  let f (j : ℤ) := F b e r y (m + n) j v
  have lo (j : ℤ) (hj : j ≤ -(M : ℤ) + m.natAbs) : f j = 0 := by
    simp only [f, F, U, LinearMap.sum_apply, Module.End.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hN _ _ (by omega), map_zero]
  have hi (j : ℤ) (hj : (M : ℤ) - m.natAbs ≤ j) :
      f j = (2 * h) • r (m + n) y v := by
    have ha := anomaly b e B sym inv dual k r comm h hk y j (m + n - j)
    rw [show j + (m + n - j) = m + n by omega] at ha
    change U b e r y j (m + n - j) v = _
    rw [eq_add_of_sub_eq ha, LinearMap.add_apply, LinearMap.smul_apply]
    apply add_eq_left.mpr
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Module.End.mul_apply, hN _ _ (by omega), map_zero]
  have ht := telescope f _ M m.natAbs lo hi m le_rfl
  have h₁ : m + n ∈ Finset.Icc (-(M : ℤ)) M := by rw [Finset.mem_Icc]; omega
  have h₂ : -m ∈ Finset.Icc (-(M : ℤ)) M := by rw [Finset.mem_Icc]; omega
  let S := ∑ j ∈ Finset.Icc (-(M : ℤ)) M, term b e r n j
  change ((2 : K)⁻¹ • S : Module.End K V) (r m y v) -
    r m y (((2 : K)⁻¹ • S : Module.End K V) v) = _
  have hs : S * r m y - r m y * S =
      (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
        (F b e r y (m + n) j - F b e r y (m + n) (j + m))) +
      (-(m : K) * k) • r (m + n) y + (-(m : K) * k) • r (m + n) y := by
    unfold S
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [term_comm b e B sym inv dual k r comm, Finset.sum_add_distrib,
      Finset.sum_ite_eq', h₁, h₂, ↓reduceIte]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub]
  change (2 : K)⁻¹ • (S * r m y - r m y * S) v = _
  rw [hs]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply]
  rw [ht, ← Int.cast_smul_eq_zsmul K, Int.cast_neg, smul_smul,
    ← add_smul, ← add_smul, smul_smul]
  congr 1
  field_simp
  ring

end
end ShiftProof

open ShiftProof

theorem OMA.solution : type_of% @OMA.S_mo_204165.main := by
  constructor
  · intro K L ι _ _ _ _ _ _ b e B h sym inv dual hk
    refine ⟨casimir b e B sym inv dual h hk, ?_⟩
    intro V _ _ k ρ ha hs comm smooth
    let r (p : ℤ) : L →ₗ[K] Module.End K V :=
      { toFun := fun x => ρ x p
        map_add' := ha p
        map_smul' := hs p }
    have hc : ∀ n m : ℤ, ∀ y : L, ∀ v : V, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        sugawaraSum ρ b e n M (ρ y m v) - ρ y m (sugawaraSum ρ b e n M v) =
          -((k + h) * (m : K)) • ρ y (m + n) v :=
      total b e B sym inv dual k r comm smooth h hk
    refine ⟨stable b e r smooth, hc, ?_, ?_⟩
    · intro hne n m y v
      obtain ⟨D, hd⟩ := hc n m y v
      refine ⟨D, fun M hM => ?_⟩
      dsimp only
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub,
        hd M hM, smul_smul]
      congr 1
      field_simp
    · intro hcrit n m y v
      obtain ⟨D, hd⟩ := hc n m y v
      refine ⟨D, fun M hM => ?_⟩
      apply sub_eq_zero.mp
      rw [hd M hM, hcrit, neg_add_cancel, zero_mul, neg_zero, zero_smul]
  · intro K _ _ n _ X Y
    exact sl_trace X Y
