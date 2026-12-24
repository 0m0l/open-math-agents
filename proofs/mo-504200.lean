import OMAStatements.S_mo_504200

/-!
Exterior squares of the fundamental characters of type A: the alternant identity,
the multiplicity-one criterion and the character of the double exterior square.

Write `D e = det (X_j ^ e_i)`.  Multiplying `D e` by the elementary polynomial in the
`c`-th powers shifts the exponents by `c` on every `m`-subset of the rows; determinants
with two equal rows vanish.  This gives a Pieri rule for `a_(1^j) * e_p`, and together
with `e_m(x^2) = sum_k (-1)^(m+k) e_k e_(2m-k)` the first identity follows.
-/

namespace ExtSq

open OMA.S_mo_504200

/-- Determinant of the matrix of powers `X_j ^ e_i`. -/
noncomputable def D (n : ℕ) (e : Fin n → ℕ) : Poly n :=
  Matrix.det (fun i j : Fin n => (MvPolynomial.X j : Poly n) ^ (e i))

theorem D_eq_zero (n : ℕ) (e : Fin n → ℕ) (i i' : Fin n) (h : i ≠ i') (he : e i = e i') :
    D n e = 0 := by
  unfold D
  exact Matrix.det_zero_of_row_eq h (by funext j; simp [he])

theorem D_apply (n : ℕ) (e : Fin n → ℕ) :
    D n e = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ i, (MvPolynomial.X i : Poly n) ^ e (σ i) := by
  unfold D
  exact Matrix.det_apply _

theorem D_mul_elem (n m c : ℕ) (e : Fin n → ℕ) :
    D n e * elementary n m c =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        D n (fun i => e i + if i ∈ S then c else 0) := by
  unfold elementary
  simp only [D_apply]
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, ← Finset.smul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => T.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT.2⟩
  · intro T₁ _ T₂ _ h
    exact Finset.map_injective _ h
  · intro T' hT'
    refine ⟨T'.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hT' ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'.2⟩
    · ext x
      simp
  · intro T _
    have key : ∀ i : Fin n,
        (MvPolynomial.X i : Poly n) ^ (e (σ i) + if σ i ∈ T.map σ.toEmbedding then c else 0)
          = MvPolynomial.X i ^ e (σ i) * (if i ∈ T then MvPolynomial.X i ^ c else 1) := by
      intro i
      by_cases h : i ∈ T <;> simp [h, pow_add]
    rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.univ_inter]

theorem sum_powersetCard_fin (n m : ℕ) (F : Finset ℕ → Poly n) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, F (S.map Fin.valEmbedding)
      = ∑ U ∈ (Finset.range n).powersetCard m, F U := by
  refine Finset.sum_bij (fun S _ => S.map Fin.valEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨?_, by rw [Finset.card_map]; exact hS.2⟩
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Finset.mem_range.mpr y.isLt
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective _ h
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hlt : ∀ x ∈ U, x < n := fun x hx => Finset.mem_range.mp (hU.1 hx)
    refine ⟨U.attachFin hlt, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_attachFin]; exact hU.2⟩
    · ext x
      simp only [Finset.mem_map, Finset.mem_attachFin, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
  · intro S _
    rfl

theorem D_mul_elem' (n m c : ℕ) (e : Fin n → ℕ) :
    D n e * elementary n m c =
      ∑ U ∈ (Finset.range n).powersetCard m,
        D n (fun i => e i + if i.val ∈ U then c else 0) := by
  rw [D_mul_elem, ← sum_powersetCard_fin n m
    (fun U => D n (fun i => e i + if i.val ∈ U then c else 0))]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  funext i
  have h : (i.val ∈ S.map Fin.valEmbedding) ↔ i ∈ S := Finset.mem_map' Fin.valEmbedding
  rw [if_congr h rfl rfl]

/-- A finite set of naturals above `q` that is closed under predecessor above `q`
is the interval starting at `q`. -/
theorem dc (q : ℕ) (U : Finset ℕ) (hlow : ∀ x ∈ U, q ≤ x)
    (hcl : ∀ x, q ≤ x → x + 1 ∈ U → x ∈ U) :
    U = Finset.Ico q (q + U.card) := by
  have hdown : ∀ d x, q ≤ x → x + d ∈ U → x ∈ U := by
    intro d
    induction d with
    | zero => intro x _ h; exact h
    | succ d ih =>
      intro x hx h
      have h' : (x + 1) + d ∈ U := by
        have : x + 1 + d = x + (d + 1) := by omega
        rw [this]; exact h
      exact hcl x hx (ih (x + 1) (by omega) h')
  ext x
  rw [Finset.mem_Ico]
  constructor
  · intro hx
    refine ⟨hlow x hx, ?_⟩
    have hsub : Finset.Ico q (x + 1) ⊆ U := by
      intro y hy
      rw [Finset.mem_Ico] at hy
      have : y + (x - y) = x := by omega
      exact hdown (x - y) y hy.1 (by rw [this]; exact hx)
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  · rintro ⟨hqx, hxlt⟩
    by_contra hx
    have hsub : U ⊆ Finset.Ico q x := by
      intro u hu
      rw [Finset.mem_Ico]
      refine ⟨hlow u hu, ?_⟩
      by_contra hux
      have : x + (u - x) = u := by omega
      exact hx (hdown (u - x) x hqx (by rw [this]; exact hu))
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega

theorem strip_class (n j : ℕ) (U : Finset ℕ) (hU : U ⊆ Finset.range n) (hj : j ≤ n)
    (hcl : ∀ x, x + 1 ≠ j → x + 1 ∈ U → x ∈ U) :
    ∃ A B, A ≤ j ∧ j ≤ B ∧ B ≤ n ∧ U = Finset.range A ∪ Finset.Ico j B ∧
      U.card = A + (B - j) := by
  have h1 := dc 0 (U.filter (fun x => x < j)) (fun x _ => Nat.zero_le x) (by
    intro x _ hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hcl x (by omega) hx.1, by omega⟩)
  have h2 := dc j (U.filter (fun x => ¬ x < j)) (by
    intro x hx
    rw [Finset.mem_filter] at hx
    omega) (by
    intro x hjx hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hcl x (by omega) hx.1, by omega⟩)
  have hcard := Finset.card_filter_add_card_filter_not (s := U) (fun x => x < j)
  set A := (U.filter (fun x => x < j)).card with hA
  set B' := (U.filter (fun x => ¬ x < j)).card with hB'
  have hAj : A ≤ j := by
    have hsub : U.filter (fun x => x < j) ⊆ Finset.range j := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr hx.2
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact this
  have hBn : j + B' ≤ n := by
    by_cases hz : B' = 0
    · omega
    · have hmem : j + B' - 1 ∈ U.filter (fun x => ¬ x < j) := by
        rw [h2, Finset.mem_Ico]
        omega
      rw [Finset.mem_filter] at hmem
      have := Finset.mem_range.mp (hU hmem.1)
      omega
  refine ⟨A, j + B', hAj, by omega, hBn, ?_, by omega⟩
  ext x
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  have e1 := Finset.ext_iff.mp h1 x
  have e2 := Finset.ext_iff.mp h2 x
  rw [Finset.mem_filter, Finset.mem_Ico] at e1 e2
  constructor
  · intro hx
    by_cases hxj : x < j
    · left
      have := e1.mp ⟨hx, hxj⟩
      omega
    · right
      exact e2.mp ⟨hx, hxj⟩
  · rintro (hx | hx)
    · exact (e1.mpr ⟨Nat.zero_le x, by omega⟩).1
    · exact (e2.mpr hx).1

/-- Weights `(2^A, 1^(B-A), 0, ...)`. -/
def wt (A B i : ℕ) : ℕ := if i < A then 2 else if i < B then 1 else 0

/-- The surviving subset in the Pieri rule. -/
def surv (j p B : ℕ) : Finset ℕ := Finset.range (p + j - B) ∪ Finset.Ico j B

theorem surv_mem (j p B x : ℕ) : x ∈ surv j p B ↔ x < p + j - B ∨ (j ≤ x ∧ x < B) := by
  unfold surv
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]

theorem pieri (n j p : ℕ) (hj : j ≤ n) :
    alternant n (fun x => wt 0 j x.val) * elementary n p 1 =
      ∑ B ∈ (Finset.range (n + 1)).filter (fun B => j ≤ B ∧ B ≤ p + j ∧ p ≤ B),
        alternant n (fun x => wt (p + j - B) B x.val) := by
  have hD : alternant n (fun x => wt 0 j x.val) =
      D n (fun x => wt 0 j x.val + (n - 1 - x.val)) := rfl
  rw [hD, D_mul_elem']
  set J := (Finset.range (n + 1)).filter (fun B => j ≤ B ∧ B ≤ p + j ∧ p ≤ B) with hJ
  have hinj : ∀ B₁ ∈ J, ∀ B₂ ∈ J, surv j p B₁ = surv j p B₂ → B₁ = B₂ := by
    have aux : ∀ B₁ ∈ J, ∀ B₂ ∈ J, B₁ < B₂ → surv j p B₁ ≠ surv j p B₂ := by
      intro B₁ h₁ B₂ h₂ hlt heq
      rw [hJ, Finset.mem_filter] at h₁ h₂
      have := Finset.ext_iff.mp heq B₁
      rw [surv_mem, surv_mem] at this
      omega
    intro B₁ h₁ B₂ h₂ heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact aux B₁ h₁ B₂ h₂ h heq
    · exact aux B₂ h₂ B₁ h₁ h heq.symm
  have hsub : J.image (surv j p) ⊆ (Finset.range n).powersetCard p := by
    intro U hU
    rw [Finset.mem_image] at hU
    obtain ⟨B, hB, rfl⟩ := hU
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hB
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      rw [surv_mem] at hx
      rw [Finset.mem_range]
      omega
    · unfold surv
      rw [Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_range] at hx
        rw [Finset.mem_Ico] at hx'
        omega
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun B hB => ?_
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hB
    have hD' : alternant n (fun x => wt (p + j - B) B x.val) =
        D n (fun x => wt (p + j - B) B x.val + (n - 1 - x.val)) := rfl
    rw [hD']
    congr 1
    funext x
    have hx := x.isLt
    simp only [surv_mem, wt]
    split_ifs <;> omega
  · intro U hU hnot
    rw [Finset.mem_powersetCard] at hU
    by_cases hbad : ∃ x, x + 1 ≠ j ∧ x + 1 ∈ U ∧ x ∉ U
    · obtain ⟨x, hxj, hx1, hx0⟩ := hbad
      have hlt : x + 1 < n := Finset.mem_range.mp (hU.1 hx1)
      refine D_eq_zero n _ ⟨x, by omega⟩ ⟨x + 1, hlt⟩ ?_ ?_
      · intro h
        have := congrArg Fin.val h
        simp at this
      · simp only [hx0, hx1, if_false, if_true, wt]
        split_ifs <;> omega
    · exfalso
      apply hnot
      have hcl : ∀ x, x + 1 ≠ j → x + 1 ∈ U → x ∈ U := by
        intro x hxj hx1
        by_contra hx0
        exact hbad ⟨x, hxj, hx1, hx0⟩
      obtain ⟨A, B, hAj, hjB, hBn, hUeq, hcard⟩ := strip_class n j U hU.1 hj hcl
      rw [Finset.mem_image]
      refine ⟨B, ?_, ?_⟩
      · rw [hJ, Finset.mem_filter, Finset.mem_range]
        omega
      · have hA : p + j - B = A := by omega
        unfold surv
        rw [hA, hUeq]

theorem neg_one_pow_congr {R : Type*} [Ring R] (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b, h]

theorem coeff_prod_one_add (n d k : ℕ) (hd : 0 < d) (f : Fin n → Poly n) :
    (∏ i : Fin n, (1 + Polynomial.C (f i) *
        (Polynomial.X : Polynomial (Poly n)) ^ d)).coeff (d * k) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, f i := by
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← pow_mul,
    Polynomial.coeff_C_mul_X_pow]
  have hiff : d * k = d * t.card ↔ t.card = k := by
    constructor
    · intro h
      exact (Nat.eq_of_mul_eq_mul_left hd h).symm
    · intro h
      rw [h]
  rw [if_congr hiff rfl rfl]

theorem elem_sq_identity (n m : ℕ) :
    elementary n m 2 = ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : Poly n) ^ (m + k) * (elementary n k 1 * elementary n (2 * m - k) 1) := by
  have hP : ∀ k, (∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : Poly n) *
      (Polynomial.X : Polynomial (Poly n)) ^ 1)).coeff k = elementary n k 1 := by
    intro k
    have h := coeff_prod_one_add n 1 k Nat.one_pos (fun i => (MvPolynomial.X i : Poly n))
    rw [one_mul] at h
    rw [h]
    unfold elementary
    simp only [pow_one]
  have hQ : ∀ k, (∏ i : Fin n, (1 + Polynomial.C (-(MvPolynomial.X i : Poly n)) *
      (Polynomial.X : Polynomial (Poly n)) ^ 1)).coeff k = (-1) ^ k * elementary n k 1 := by
    intro k
    have h := coeff_prod_one_add n 1 k Nat.one_pos (fun i => -(MvPolynomial.X i : Poly n))
    rw [one_mul] at h
    rw [h]
    unfold elementary
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2]
    simp only [pow_one]
  have hW : (∏ i : Fin n, (1 + Polynomial.C (-(MvPolynomial.X i : Poly n) ^ 2) *
      (Polynomial.X : Polynomial (Poly n)) ^ 2)).coeff (2 * m) =
        (-1) ^ m * elementary n m 2 := by
    rw [coeff_prod_one_add n 2 m (by omega) (fun i => -(MvPolynomial.X i : Poly n) ^ 2)]
    unfold elementary
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2]
  have hprod : (∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : Poly n) *
        (Polynomial.X : Polynomial (Poly n)) ^ 1)) *
      (∏ i : Fin n, (1 + Polynomial.C (-(MvPolynomial.X i : Poly n)) *
        (Polynomial.X : Polynomial (Poly n)) ^ 1)) =
      ∏ i : Fin n, (1 + Polynomial.C (-(MvPolynomial.X i : Poly n) ^ 2) *
        (Polynomial.X : Polynomial (Poly n)) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_neg, map_pow, pow_one]
    ring
  rw [← hprod, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hW
  have hE : elementary n m 2 = (-1 : Poly n) ^ m * ((-1) ^ m * elementary n m 2) := by
    rw [← mul_assoc, ← pow_add, neg_one_pow_congr (m + m) 0 (by omega), pow_zero, one_mul]
  rw [hE, ← hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [hP, hQ]
  rw [neg_one_pow_congr (m + k) (m + (2 * m - k)) (by omega), pow_add]
  ring

theorem alt_sum_Ico {R : Type*} [Ring R] (a c : ℕ) :
    ∑ k ∈ Finset.Ico a (a + (2 * c + 1)), (-1 : R) ^ k = (-1) ^ a := by
  induction c with
  | zero => simp
  | succ c ih =>
    have e : a + (2 * (c + 1) + 1) = (a + (2 * c + 1)) + 1 + 1 := by omega
    rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
      pow_succ (-1 : R) (a + (2 * c + 1))]
    simp

/-- First step: `a_0 * e_k = a_(1^k)`. -/
theorem step_one (n k : ℕ) :
    alternant n (fun _ => 0) * elementary n k 1 =
      if k ≤ n then alternant n (fun x => wt 0 k x.val) else 0 := by
  have h0 : alternant n (fun _ => 0) = alternant n (fun x => wt 0 0 x.val) := by
    congr 1
  rw [h0, pieri n 0 k (Nat.zero_le n)]
  by_cases hk : k ≤ n
  · rw [if_pos hk]
    have hf : (Finset.range (n + 1)).filter (fun B => 0 ≤ B ∧ B ≤ k + 0 ∧ k ≤ B) = {k} := by
      ext B
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [hf, Finset.sum_singleton]
    have e : k + 0 - k = 0 := by omega
    rw [e]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro B hB
    rw [Finset.mem_filter, Finset.mem_range] at hB
    omega

/-- Second step: `a_0 * e_k * e_(2m-k)` as a sum of alternants. -/
theorem step_two (n m k : ℕ) (hk : k ≤ 2 * m) :
    alternant n (fun _ => 0) * elementary n k 1 * elementary n (2 * m - k) 1 =
      ∑ B ∈ (Finset.range (n + 1)).filter (fun B => k ≤ B ∧ B ≤ 2 * m ∧ 2 * m - k ≤ B),
        alternant n (fun x => wt (2 * m - B) B x.val) := by
  rw [step_one]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, pieri n k (2 * m - k) hkn]
    have e : 2 * m - k + k = 2 * m := by omega
    rw [e]
  · rw [if_neg hkn, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    rw [Finset.mem_filter, Finset.mem_range] at hB
    omega

theorem inner_sum (n m B : ℕ) :
    ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k => k ≤ B ∧ B ≤ 2 * m ∧ 2 * m - k ≤ B),
        (-1 : Poly n) ^ (m + k) =
      if m ≤ B ∧ B ≤ 2 * m then (-1) ^ (m + B) else 0 := by
  by_cases hB : m ≤ B ∧ B ≤ 2 * m
  · rw [if_pos hB]
    have hf : (Finset.range (2 * m + 1)).filter (fun k => k ≤ B ∧ B ≤ 2 * m ∧ 2 * m - k ≤ B) =
        Finset.Ico (2 * m - B) ((2 * m - B) + (2 * (B - m) + 1)) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf]
    have hs : ∀ k, (-1 : Poly n) ^ (m + k) = (-1) ^ m * (-1) ^ k := fun k => pow_add _ _ _
    rw [Finset.sum_congr rfl (fun k _ => hs k), ← Finset.mul_sum, alt_sum_Ico, ← pow_add]
    exact neg_one_pow_congr _ _ (by omega)
  · rw [if_neg hB]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    omega

theorem main1 (n m : ℕ) :
    alternant n (fun _ => 0) * (elementary n m 1 ^ 2 - elementary n m 2) =
      2 * ∑ r ∈ (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n),
        alternant n (fun i => shape m r i.val) := by
  set a : ℕ → Poly n := fun B => alternant n (fun x => wt (2 * m - B) B x.val) with ha
  set K := (Finset.range (n + 1)).filter (fun B => m ≤ B ∧ B ≤ 2 * m) with hK
  -- the square of e_m
  have F4 : alternant n (fun _ => 0) * elementary n m 1 ^ 2 = ∑ B ∈ K, a B := by
    have h := step_two n m m (by omega)
    have e : 2 * m - m = m := by omega
    rw [e] at h
    rw [pow_two, ← mul_assoc, h]
    refine Finset.sum_congr ?_ fun B _ => rfl
    rw [hK]
    apply Finset.filter_congr
    intro B _
    omega
  -- e_m in the squared variables
  have F5 : alternant n (fun _ => 0) * elementary n m 2 = ∑ B ∈ K, (-1) ^ (m + B) * a B := by
    rw [elem_sq_identity, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        alternant n (fun _ => 0) *
          ((-1 : Poly n) ^ (m + k) * (elementary n k 1 * elementary n (2 * m - k) 1)) =
        ∑ B ∈ Finset.range (n + 1),
          if k ≤ B ∧ B ≤ 2 * m ∧ 2 * m - k ≤ B then (-1 : Poly n) ^ (m + k) * a B else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := step_two n m k (by omega)
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← h]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, hK, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul, inner_sum]
    by_cases hB : m ≤ B ∧ B ≤ 2 * m
    · rw [if_pos hB, if_pos hB]
    · rw [if_neg hB, if_neg hB, zero_mul]
  -- combine
  have F6 : alternant n (fun _ => 0) * (elementary n m 1 ^ 2 - elementary n m 2) =
      2 * ∑ B ∈ K.filter (fun B => Odd (m + B)), a B := by
    have hR : ∑ B ∈ K.filter (fun B => Odd (m + B)), a B =
        ∑ B ∈ K, if Odd (m + B) then a B else 0 := Finset.sum_filter _ _
    rw [mul_sub, F4, F5, ← Finset.sum_sub_distrib, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rcases Nat.even_or_odd (m + B) with h | h
    · rw [if_neg (Nat.not_odd_iff_even.mpr h), h.neg_one_pow]
      ring
    · rw [if_pos h, h.neg_one_pow]
      ring
  rw [F6]
  congr 1
  symm
  refine Finset.sum_nbij' (fun r => m + r) (fun B => B - m) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [hK, Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at hr ⊢
    omega
  · intro B hB
    simp only [hK, Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at hB ⊢
    omega
  · intro r _
    show m + r - m = r
    omega
  · intro B hB
    simp only [hK, Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at hB ⊢
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    show alternant n (fun i => shape m r i.val) =
      alternant n (fun x => wt (2 * m - (m + r)) (m + r) x.val)
    congr 1
    funext x
    unfold shape wt
    have e : 2 * m - (m + r) = m - r := by omega
    rw [e]

theorem main2 (n m : ℕ) (hm0 : 0 < m) (hmn : m < n) :
    ((Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n)).card = 1 ↔
      min m (n - m) ≤ 2 := by
  rw [min_le_iff]
  constructor
  · intro h
    by_contra hk
    rw [Finset.card_eq_one] at h
    obtain ⟨a, ha⟩ := h
    have h1 : 1 ∈ (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n) := by
      rw [Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
      omega
    have h3 : 3 ∈ (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n) := by
      rw [Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
      omega
    rw [ha, Finset.mem_singleton] at h1 h3
    omega
  · intro h
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext r
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.odd_iff]
    omega

theorem two_mul_sum_pairs {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (A : Finset α) (f : α → R) :
    2 * ∑ p ∈ A.powersetCard 2, ∏ x ∈ p, f x =
      (∑ x ∈ A, f x) ^ 2 - ∑ x ∈ A, f x ^ 2 := by
  induction A using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 2 (∅ : Finset α) = ∅ := by
      apply Finset.powersetCard_eq_empty.mpr
      simp
    rw [h0]
    simp
  | insert a A ha ih =>
    have hsplit : (insert a A).powersetCard 2 =
        A.powersetCard 2 ∪ (A.powersetCard 1).image (insert a) :=
      Finset.powersetCard_succ_insert ha 1
    have hdisj : Disjoint (A.powersetCard 2) ((A.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_image] at hp'
      obtain ⟨q, _, rfl⟩ := hp'
      rw [Finset.mem_powersetCard] at hp
      exact ha (hp.1 (Finset.mem_insert_self a q))
    have hinj : ∀ q₁ ∈ A.powersetCard 1, ∀ q₂ ∈ A.powersetCard 1,
        insert a q₁ = insert a q₂ → q₁ = q₂ := by
      intro q₁ h₁ q₂ h₂ h
      rw [Finset.mem_powersetCard] at h₁ h₂
      have n₁ : a ∉ q₁ := fun h' => ha (h₁.1 h')
      have n₂ : a ∉ q₂ := fun h' => ha (h₂.1 h')
      rw [← Finset.erase_insert n₁, ← Finset.erase_insert n₂, h]
    have hone : ∑ q ∈ A.powersetCard 1, ∏ x ∈ insert a q, f x = f a * ∑ x ∈ A, f x := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ∉ ({b} : Finset α) := by
        rw [Finset.mem_singleton]
        rintro rfl
        exact ha hb
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.prod_insert hab, Finset.prod_singleton]
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, hone, Finset.sum_insert ha,
      Finset.sum_insert ha]
    linear_combination ih

theorem main3 (n m : ℕ) :
    8 * doubleWedgeCharacter n m =
      (elementary n m 1 ^ 2 - elementary n m 2) ^ 2 -
        2 * (elementary n m 2 ^ 2 - elementary n m 4) := by
  have h1 := two_mul_sum_pairs (((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2)
    (fun q => ∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n))
  have h2 := two_mul_sum_pairs ((Finset.univ : Finset (Fin n)).powersetCard m)
    (fun s => ∏ i ∈ s, (MvPolynomial.X i : Poly n))
  have h3 := two_mul_sum_pairs ((Finset.univ : Finset (Fin n)).powersetCard m)
    (fun s => (∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2)
  have e1 : elementary n m 1 =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∏ i ∈ s, (MvPolynomial.X i : Poly n) := by
    unfold elementary
    simp only [pow_one]
  have e2 : elementary n m 2 =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2 := by
    unfold elementary
    simp only [Finset.prod_pow]
  have e4 : elementary n m 4 =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2) ^ 2 := by
    unfold elementary
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← pow_mul, Finset.prod_pow]
  have hDW : doubleWedgeCharacter n m =
      ∑ p ∈ (((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2).powersetCard 2,
        ∏ q ∈ p, ∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n) := rfl
  have hV : ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2,
        (∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2 =
      ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2,
        ∏ s ∈ q, (∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.prod_pow]
  beta_reduce at h1 h2 h3
  rw [hV] at h1
  rw [hDW, e1, e2, e4]
  generalize (∑ p ∈ (((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2).powersetCard 2,
        ∏ q ∈ p, ∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n)) = P at h1 ⊢
  generalize (∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2,
        ∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n)) = U at h1 h2
  generalize (∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).powersetCard 2,
        ∏ s ∈ q, (∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2) = V at h1 h3
  generalize (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∏ i ∈ s, (MvPolynomial.X i : Poly n)) = T1 at h2 ⊢
  generalize (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2) = T2 at h2 h3 ⊢
  generalize (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((∏ i ∈ s, (MvPolynomial.X i : Poly n)) ^ 2) ^ 2) = T4 at h3 ⊢
  linear_combination 4 * h1 + (2 * U + (T1 ^ 2 - T2)) * h2 - 2 * h3

end ExtSq

theorem OMA.solution : type_of% @OMA.S_mo_504200.main := by
  intro n m hm0 hmn
  exact ⟨ExtSq.main1 n m, ExtSq.main2 n m hm0 hmn, ExtSq.main3 n m⟩
