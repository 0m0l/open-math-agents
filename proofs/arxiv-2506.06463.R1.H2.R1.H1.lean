import OMAReductions.R_arxiv_2506_06463_R1_H2_R1

-- Proof of arxiv-2506.06463.R1.H2.R1.H1 (Katznelson's upper bound for singular integer matrices)
-- Credit: @scipher888

/-!
# Katznelson's Upper Bound for Singular `n × n` Integer Matrices (`n ≥ 3`)

Proves `OMA.R_arxiv_2506_06463_R1_H2_R1.H1`: for every `n ≥ 3`, the number of singular `n × n`
integer matrices with entries in `[-T, T]` is `O_n(T ^ (n ^ 2 - n) * Real.log T)`.

### Architecture
1. **Gram–Schmidt orthogonalization and Gram determinants** on `Fin r → Fin n → ℝ`:
   establishes orthogonality, Pythagoras for linear combinations, and `(gramMatrix b).det =
   ∏ i, normSq (gsVec b i)`.
2. **LLL lattice basis reduction (`exists_lll_basis`)**: proves by strong induction on the positive
   integer potential `∏_{m < r} det(G_m(a))` that every rank-`r` integer lattice `Λ ⊆ ℤ^n` admits
   an LLL-reduced `ℤ`-basis satisfying `|μ_{i,j}| ≤ 1/2` and `‖b^*_{k+1}‖² ≥ (1/2) ‖b^*_k‖²`.
3. **LLL box-counting lemma (`card_lll_ball_le`)**: via backwards triangular interval counting
   on integer coordinates, if `Λ ∩ B(0, R)` contains an element with nonzero last LLL coordinate,
   then `|Λ ∩ B(0, R)| ≤ (2 + 2^r)^r * R^r / √det(G_r(a))`, and `∏ ‖a_i‖² ≤ 2^(r²) det(G_r(a))`.
4. **Rank `n - 1` branch**: each rank-`(n - 1)` matrix has a primitive kernel vector `v ∈ ℤ^n`
   with `‖v‖_∞ ≤ (n - 1)! * T^(n - 1)` (from signed `(n - 1) × (n - 1)` minors). Bézout gives
   `u · v = 1`, which forces `det(G_{n-1}(a)) = ‖v‖²` for any `ℤ`-basis `a` of `v^⊥ ∩ ℤ^n`.
   Summing `(C_n T^(n-1) / ‖v‖_∞)^n` over dyadic shells `2^m ≤ ‖v‖_∞ < 2^(m+1)` cancels `2^(mn)`
   and yields `O_n(T^(n^2 - n) * log T)`.
5. **Rank `1 ≤ r ≤ n - 2` branch**: each rank-`r` row space `W` has a canonical LLL-reduced
   `ℤ`-basis `a_W` of `W ∩ ℤ^n`. Grouping `W` into dyadic norm buckets `4^(k_i) ≤ ‖a_W i‖² < 4^(k_i+1)`
   cancels `∏ 2^(n k_i)` and yields `O_n(T^(rn) * (log T)^r) ≤ O_n(T^(n^2 - n) * log T)`.
6. **Rank `0` branch**: only the zero matrix. Summing over `r < n` concludes the proof.
-/

namespace KatznelsonUpper

open Matrix Finset

/-! ### Section 1: Euclidean Dot Product, Norm, and Gram–Schmidt Orthogonalization -/

private def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j * y j

private def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  dot x x

private lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma dot_add_left {n : ℕ} (x y z : Fin n → ℝ) :
    dot (x + y) z = dot x z + dot y z := by
  unfold dot
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

private lemma dot_sub_left {n : ℕ} (x y z : Fin n → ℝ) :
    dot (x - y) z = dot x z - dot y z := by
  unfold dot
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm y, dot_comm z]

private lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot (c • x) y = c * dot x y := by
  unfold dot
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_zero_left {n : ℕ} (y : Fin n → ℝ) : dot 0 y = 0 := by
  simp [dot]

private lemma dot_zero_right {n : ℕ} (x : Fin n → ℝ) : dot x 0 = 0 := by
  simp [dot]

private lemma dot_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (y : Fin n → ℝ) :
    dot (∑ i ∈ s, f i) y = ∑ i ∈ s, dot (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, dot_add_left, ih, Finset.sum_insert hat]

private lemma dot_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (x : Fin n → ℝ) (f : ι → Fin n → ℝ) :
    dot x (∑ i ∈ s, f i) = ∑ i ∈ s, dot x (f i) := by
  rw [dot_comm, dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => dot_comm _ _

private lemma normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

private lemma normSq_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h
    ext j
    exact mul_self_eq_zero.mp (h0 j (Finset.mem_univ j))
  · rintro rfl
    simp [normSq, dot]

private lemma normSq_pos_iff {n : ℕ} (x : Fin n → ℝ) : 0 < normSq x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx] at h
    simp [normSq, dot] at h
  · intro h
    exact lt_of_le_of_ne (normSq_nonneg x) (fun h0 => h ((normSq_eq_zero_iff x).mp h0.symm))

private lemma sq_le_normSq {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : (x j) ^ 2 ≤ normSq x := by
  unfold normSq dot
  rw [sq]
  exact Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ j)

private lemma normSq_le_of_abs_le {n : ℕ} (x : Fin n → ℝ) {T : ℝ} (_hT : 0 ≤ T)
    (hx : ∀ j, |x j| ≤ T) : normSq x ≤ (n : ℝ) * T ^ 2 := by
  unfold normSq dot
  calc ∑ j : Fin n, x j * x j
      = ∑ j : Fin n, |x j| ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
    _ ≤ ∑ _j : Fin n, T ^ 2 := by
        refine Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    _ = (n : ℝ) * T ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma normSq_add_orth {n : ℕ} {x y : Fin n → ℝ} (h : dot x y = 0) :
    normSq (x + y) = normSq x + normSq y := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm y x, h]
  ring

private lemma normSq_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

private lemma normSq_sum_orth {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (f i) (f j) = 0) :
    normSq (∑ i ∈ s, f i) = ∑ i ∈ s, normSq (f i) := by
  unfold normSq
  rw [dot_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dot_sum_right, Finset.sum_eq_single i]
  · intro j hj hji
    exact horth i hi j hj hji.symm
  · intro hni
    exact absurd hi hni

/-- Cast integer vector family to real vectors. -/
private def intToReal {n r : ℕ} (a : Fin r → Fin n → ℤ) : Fin r → Fin n → ℝ :=
  fun i j => (a i j : ℝ)

private def vecIntToReal {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ :=
  fun j => (x j : ℝ)

private def vecIntToRat {n : ℕ} (x : Fin n → ℤ) : Fin n → ℚ :=
  fun j => (x j : ℚ)

private def normSqInt {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  ∑ j : Fin n, (x j).natAbs ^ 2

private lemma normSq_vecIntToReal {n : ℕ} (x : Fin n → ℤ) :
    normSq (vecIntToReal x) = (normSqInt x : ℝ) := by
  unfold normSq dot vecIntToReal normSqInt
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have habs : ((x j).natAbs : ℝ) = |(x j : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, sq_abs, sq]

private lemma normSqInt_pos {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 0 < normSqInt x := by
  have hpos : 0 < normSq (vecIntToReal x) := by
    rw [normSq_pos_iff]
    intro h0
    apply hx
    ext j
    have hj : (x j : ℝ) = 0 := congrFun h0 j
    exact_mod_cast hj
  rw [normSq_vecIntToReal] at hpos
  exact_mod_cast hpos

/-- Gram–Schmidt orthogonalized vectors, defined recursively on `ℕ`. -/
private noncomputable def gsVecAux {n r : ℕ} (b : Fin r → Fin n → ℝ) : ℕ → Fin n → ℝ
  | k =>
    if hk : k < r then
      b ⟨k, hk⟩ - ∑ j : Fin k,
        (dot (b ⟨k, hk⟩) (gsVecAux b j.1) / normSq (gsVecAux b j.1)) • gsVecAux b j.1
    else 0
termination_by k => k
decreasing_by exact j.2

private noncomputable def gsVec {n r : ℕ} (b : Fin r → Fin n → ℝ) (i : Fin r) : Fin n → ℝ :=
  gsVecAux b i.1

private noncomputable def gsMu {n r : ℕ} (b : Fin r → Fin n → ℝ) (i j : Fin r) : ℝ :=
  dot (b i) (gsVec b j) / normSq (gsVec b j)

private lemma gsVec_def_filter {n r : ℕ} (b : Fin r → Fin n → ℝ) (i : Fin r) :
    gsVec b i = b i - ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i), gsMu b i j • gsVec b j := by
  unfold gsVec
  rw [gsVecAux]
  simp only [i.2, ↓reduceDIte]
  congr 1
  refine Finset.sum_bij (fun (j : Fin i.1) _ => (⟨j.1, lt_trans j.2 i.2⟩ : Fin r)) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rfl

private lemma vec_eq_gsVec_add {n r : ℕ} (b : Fin r → Fin n → ℝ) (i : Fin r) :
    b i = gsVec b i + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i), gsMu b i j • gsVec b j := by
  rw [gsVec_def_filter]
  abel

private lemma gsVec_mem_span_le {n r : ℕ} (b : Fin r → Fin n → ℝ) :
    ∀ k : ℕ, (hk : k < r) →
      gsVec b ⟨k, hk⟩ ∈ Submodule.span ℝ (Set.image b {j : Fin r | j.1 ≤ k}) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [gsVec_def_filter]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨k, hk⟩, show k ≤ k from le_rfl, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hlt : j.1 < k := (Finset.mem_filter.mp hj).2
    have hmem := ih j.1 hlt j.2
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, le_trans ht hlt.le, rfl⟩

private lemma vec_mem_span_gsVec_le {n r : ℕ} (b : Fin r → Fin n → ℝ) (i : Fin r) :
    b i ∈ Submodule.span ℝ (Set.image (gsVec b) {j : Fin r | j ≤ i}) := by
  rw [vec_eq_gsVec_add b i]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨i, show i ≤ i from le_rfl, rfl⟩) ?_
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have hlt : j < i := (Finset.mem_filter.mp hj).2
  exact Submodule.subset_span ⟨j, hlt.le, rfl⟩

private lemma gsVec_ne_zero {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (i : Fin r) : gsVec b i ≠ 0 := by
  intro h0
  have hmem : b i ∈ Submodule.span ℝ (Set.image b {j : Fin r | j < i}) := by
    rw [vec_eq_gsVec_add b i, h0, zero_add]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    have hsub := gsVec_mem_span_le b j.1 j.2
    refine Submodule.span_mono ?_ hsub
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, lt_of_le_of_lt ht hlt, rfl⟩
  have hsub2 : Set.image b {j : Fin r | j < i} ⊆ b '' (Set.univ \ {i}) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨trivial, ne_of_lt ht⟩, rfl⟩
  exact (linearIndependent_iff_notMem_span.mp hb i) (Submodule.span_mono hsub2 hmem)

private lemma normSq_gsVec_pos {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (i : Fin r) : 0 < normSq (gsVec b i) :=
  (normSq_pos_iff _).mpr (gsVec_ne_zero hb i)

private lemma dot_gsVec_of_lt {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) :
    ∀ k : ℕ, (hk : k < r) → ∀ j : Fin r, j.1 < k → dot (gsVec b ⟨k, hk⟩) (gsVec b j) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hj
    rw [gsVec_def_filter, dot_sub_left, dot_sum_left]
    have hj_mem : j ∈ Finset.univ.filter (fun t : Fin r => t < ⟨k, hk⟩) := by
      simp [Fin.lt_def, hj]
    have hsum :
        ∑ t ∈ Finset.univ.filter (fun t : Fin r => t < ⟨k, hk⟩),
          dot (gsMu b ⟨k, hk⟩ t • gsVec b t) (gsVec b j) =
        dot (b ⟨k, hk⟩) (gsVec b j) := by
      rw [Finset.sum_eq_single j]
      · rw [dot_smul_left]
        unfold gsMu normSq
        have hpos : dot (gsVec b j) (gsVec b j) ≠ 0 := (normSq_gsVec_pos hb j).ne'
        exact div_mul_cancel₀ _ hpos
      · intro t ht htj
        rw [dot_smul_left]
        have htk : t.1 < k := (Finset.mem_filter.mp ht).2
        have hdot : dot (gsVec b t) (gsVec b j) = 0 := by
          rcases lt_or_gt_of_ne htj with hlt | hgt
          · rw [dot_comm]
            exact ih j.1 hj j.2 t hlt
          · exact ih t.1 htk t.2 j hgt
        rw [hdot, mul_zero]
      · intro hnot
        exact absurd hj_mem hnot
    rw [hsum, sub_self]

private lemma dot_gsVec_eq_zero {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {i j : Fin r} (hij : i ≠ j) :
    dot (gsVec b i) (gsVec b j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [dot_comm]
    exact dot_gsVec_of_lt hb j.1 j.2 i hlt
  · exact dot_gsVec_of_lt hb i.1 i.2 j hgt

private lemma dot_vec_gsVec_of_lt {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {i j : Fin r} (hij : i < j) :
    dot (b i) (gsVec b j) = 0 := by
  rw [vec_eq_gsVec_add b i, dot_add_left, dot_sum_left]
  rw [dot_gsVec_eq_zero hb (ne_of_lt hij), zero_add]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hti : t < i := (Finset.mem_filter.mp ht).2
  rw [dot_smul_left, dot_gsVec_eq_zero hb (ne_of_lt (lt_trans hti hij)), mul_zero]

private lemma dot_vec_gsVec_self {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (i : Fin r) :
    dot (b i) (gsVec b i) = normSq (gsVec b i) := by
  rw [vec_eq_gsVec_add b i, dot_add_left, dot_sum_left]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin r => t < i),
      dot (gsMu b i t • gsVec b t) (gsVec b i) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hti : t < i := (Finset.mem_filter.mp ht).2
    rw [dot_smul_left, dot_gsVec_eq_zero hb (ne_of_lt hti), mul_zero]
  rw [hzero, add_zero]
  rfl

private lemma dot_eq_zero_of_mem_span {n : ℕ} {S : Set (Fin n → ℝ)} {y : Fin n → ℝ}
    (hy : ∀ s ∈ S, dot s y = 0) {x : Fin n → ℝ} (hx : x ∈ Submodule.span ℝ S) :
    dot x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem s hs => exact hy s hs
  | zero => exact dot_zero_left y
  | add a b _ _ ha hb => rw [dot_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [dot_smul_left, ha, mul_zero]

/-- Uniqueness of Gram–Schmidt orthogonal component. -/
private lemma gsVec_unique {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (i : Fin r) (v : Fin n → ℝ)
    (horth : ∀ j : Fin r, j < i → dot v (gsVec b j) = 0)
    (hdiff : b i - v ∈ Submodule.span ℝ (Set.image (gsVec b) {j : Fin r | j < i})) :
    v = gsVec b i := by
  have hdiff_gs : b i - gsVec b i ∈ Submodule.span ℝ (Set.image (gsVec b) {j : Fin r | j < i}) := by
    rw [vec_eq_gsVec_add b i, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
  have hsub_mem : v - gsVec b i ∈ Submodule.span ℝ (Set.image (gsVec b) {j : Fin r | j < i}) := by
    have heq : v - gsVec b i = (b i - gsVec b i) - (b i - v) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hdiff_gs hdiff
  have hsub_orth : ∀ s ∈ Set.image (gsVec b) {j : Fin r | j < i}, dot s (v - gsVec b i) = 0 := by
    rintro _ ⟨j, hj, rfl⟩
    rw [dot_sub_right, dot_comm (gsVec b j) v, horth j hj,
      dot_gsVec_eq_zero hb (ne_of_lt hj), sub_self]
  have hns : normSq (v - gsVec b i) = 0 := dot_eq_zero_of_mem_span hsub_orth hsub_mem
  exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp hns)

/-- Pythagoras formula for a linear combination in the Gram–Schmidt basis. -/
private lemma normSq_linearComb_eq {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (c : Fin r → ℝ) :
    normSq (∑ i : Fin r, c i • b i) =
      ∑ i : Fin r, (c i + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
        c j * gsMu b j i) ^ 2 * normSq (gsVec b i) := by
  have hrewrite :
      ∑ i : Fin r, c i • b i =
        ∑ i : Fin r, (c i + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
          c j * gsMu b j i) • gsVec b i := by
    calc ∑ i : Fin r, c i • b i
        = ∑ i : Fin r, (c i • gsVec b i +
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i),
              (c i * gsMu b i j) • gsVec b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [vec_eq_gsVec_add b i]
          rw [smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      _ = (∑ i : Fin r, c i • gsVec b i) +
            ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i),
              (c i * gsMu b i j) • gsVec b j := Finset.sum_add_distrib
      _ = (∑ i : Fin r, c i • gsVec b i) +
            ∑ j : Fin r, ∑ i ∈ Finset.univ.filter (fun i : Fin r => j < i),
              (c i * gsMu b i j) • gsVec b j := by
          congr 1
          have h1 : ∀ i : Fin r,
              ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i), (c i * gsMu b i j) • gsVec b j =
              ∑ j : Fin r, if j < i then (c i * gsMu b i j) • gsVec b j else 0 := fun i => by
            rw [Finset.sum_filter]
          have h2 : ∀ j : Fin r,
              ∑ i ∈ Finset.univ.filter (fun i : Fin r => j < i), (c i * gsMu b i j) • gsVec b j =
              ∑ i : Fin r, if j < i then (c i * gsMu b i j) • gsVec b j else 0 := fun j => by
            rw [Finset.sum_filter]
          simp_rw [h1, h2]
          exact Finset.sum_comm
      _ = ∑ i : Fin r, (c i + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
            c j * gsMu b j i) • gsVec b i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_smul, Finset.sum_smul]
  rw [hrewrite, normSq_sum_orth]
  · refine Finset.sum_congr rfl fun i _ => normSq_smul _ _
  · intro i _ j _ hij
    rw [dot_smul_left, dot_smul_right, dot_gsVec_eq_zero hb hij, mul_zero, mul_zero]

/-- Gram matrix of `b : Fin r → Fin n → ℝ`. -/
private def gramMatrix {n r : ℕ} (b : Fin r → Fin n → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => dot (b i) (b j)

private lemma det_gramMatrix_eq_prod_normSq {n r : ℕ} {b : Fin r → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) :
    (gramMatrix b).det = ∏ i : Fin r, normSq (gsVec b i) := by
  let U : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j => if j < i then gsMu b i j else if i = j then 1 else 0
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i => normSq (gsVec b i))
  have hU_vec : ∀ i : Fin r, b i = ∑ k : Fin r, U i k • gsVec b k := by
    intro i
    rw [vec_eq_gsVec_add b i]
    have hsplit :
        ∑ k : Fin r, U i k • gsVec b k =
          gsVec b i + ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < i), gsMu b i k • gsVec b k := by
      have hi_not : i ∉ Finset.univ.filter (fun k : Fin r => k < i) := by simp
      have hsub : insert i (Finset.univ.filter (fun k : Fin r => k < i)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert hi_not]
        have hUii : U i i = 1 := by simp [U]
        rw [hUii, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < i := (Finset.mem_filter.mp hk).2
        simp [U, hlt]
      · intro k _ hknot
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hknot
        have hne : i ≠ k := fun h => hknot.1 h.symm
        have hnlt : ¬ k < i := not_lt.mpr hknot.2
        simp [U, hnlt, hne]
    exact hsplit.symm
  have hG_eq : gramMatrix b = U * D * Uᵀ := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, D,
      Matrix.diagonal_apply]
    conv_lhs => rw [hU_vec i, hU_vec j]
    rw [dot_sum_left]
    have hLHS : ∑ k : Fin r, dot (U i k • gsVec b k) (∑ l : Fin r, U j l • gsVec b l) =
        ∑ k : Fin r, U i k * normSq (gsVec b k) * U j k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dot_sum_right, Finset.sum_eq_single k]
      · rw [dot_smul_left, dot_smul_right]
        unfold normSq
        ring
      · intro l _ hlk
        rw [dot_smul_left, dot_smul_right, dot_gsVec_eq_zero hb (Ne.symm hlk), mul_zero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ k) hnot
    rw [hLHS]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [mul_assoc]
    · intro l _ hlk
      simp [hlk]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  have hU_tri : U.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hnlt : ¬ j < i := not_lt.mpr hlt.le
    have hne : i ≠ j := ne_of_lt hlt
    simp [U, hnlt, hne]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one,
    Matrix.det_diagonal]

private def prefixGramMatInt {n r : ℕ} (a : Fin r → Fin n → ℤ) (m : ℕ) (hm : m ≤ r) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => ∑ t : Fin n, a ⟨i.1, lt_of_lt_of_le i.2 hm⟩ t * a ⟨j.1, lt_of_lt_of_le j.2 hm⟩ t

private def prefixGramDetInt {n r : ℕ} (a : Fin r → Fin n → ℤ) (m : ℕ) (hm : m ≤ r) : ℤ :=
  (prefixGramMatInt a m hm).det

private lemma gsVec_prefix {n r m : ℕ} (b : Fin r → Fin n → ℝ) (hm : m ≤ r) (i : Fin m) :
    gsVec (fun k : Fin m => b ⟨k.1, lt_of_lt_of_le k.2 hm⟩) i =
      gsVec b ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  have haux : ∀ k : ℕ, (hk : k < m) →
      gsVecAux (fun t : Fin m => b ⟨t.1, lt_of_lt_of_le t.2 hm⟩) k = gsVecAux b k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [gsVecAux, gsVecAux]
      have hkr : k < r := lt_of_lt_of_le hk hm
      simp only [hk, hkr, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.1 j.2 (lt_trans j.2 hk)]
  exact haux i.1 i.2

private lemma prefixGramDetInt_cast {n r : ℕ} {a : Fin r → Fin n → ℤ}
    (ha : LinearIndependent ℝ (intToReal a)) (m : ℕ) (hm : m ≤ r) :
    (prefixGramDetInt a m hm : ℝ) =
      ∏ i : Fin m, normSq (gsVec (intToReal a) ⟨i.1, lt_of_lt_of_le i.2 hm⟩) := by
  let b' : Fin m → Fin n → ℝ := fun i => intToReal a ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hb' : LinearIndependent ℝ b' :=
    ha.comp (fun i : Fin m => (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin r))
      (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
  have hmap : (prefixGramMatInt a m hm).map (Int.castRingHom ℝ) = gramMatrix b' := by
    ext i j
    simp [prefixGramMatInt, gramMatrix, dot, b', intToReal]
  have hdet : (prefixGramDetInt a m hm : ℝ) = (gramMatrix b').det := by
    unfold prefixGramDetInt
    rw [← hmap]
    exact RingHom.map_det (Int.castRingHom ℝ) (prefixGramMatInt a m hm)
  rw [hdet, det_gramMatrix_eq_prod_normSq hb']
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gsVec_prefix (intToReal a) hm i]

private lemma prefixGramDetInt_pos {n r : ℕ} {a : Fin r → Fin n → ℤ}
    (ha : LinearIndependent ℝ (intToReal a)) (m : ℕ) (hm : m ≤ r) :
    0 < prefixGramDetInt a m hm := by
  have hpos : (0 : ℝ) < (prefixGramDetInt a m hm : ℝ) := by
    rw [prefixGramDetInt_cast ha m hm]
    exact Finset.prod_pos fun i _ => normSq_gsVec_pos ha _
  exact_mod_cast hpos

/-! ### Section 2: LLL Lattice Basis Reduction -/

private def IsLLL {n r : ℕ} (a : Fin r → Fin n → ℤ) : Prop :=
  LinearIndependent ℝ (intToReal a) ∧
  (∀ i j : Fin r, j < i → |gsMu (intToReal a) i j| ≤ 1 / 2) ∧
  (∀ k : ℕ, (hk : k + 1 < r) →
    (1 / 2 : ℝ) * normSq (gsVec (intToReal a) ⟨k, by omega⟩) ≤
      normSq (gsVec (intToReal a) ⟨k + 1, hk⟩))

private lemma sizeReduce_one {n r : ℕ} {a : Fin r → Fin n → ℤ}
    (ha : LinearIndependent ℝ (intToReal a)) (i : Fin r) :
    ∃ v : Fin n → ℤ,
      v - a i ∈ Submodule.span ℤ (Set.image a {j : Fin r | j < i}) ∧
      ∀ j : Fin r, j < i → |dot (vecIntToReal v) (gsVec (intToReal a) j) /
        normSq (gsVec (intToReal a) j)| ≤ 1 / 2 := by
  have hstep : ∀ m : ℕ, m ≤ i.1 →
      ∃ v : Fin n → ℤ,
        v - a i ∈ Submodule.span ℤ (Set.image a {j : Fin r | j < i}) ∧
        ∀ j : Fin r, i.1 - m ≤ j.1 → j < i →
          |dot (vecIntToReal v) (gsVec (intToReal a) j) /
            normSq (gsVec (intToReal a) j)| ≤ 1 / 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨a i, by rw [sub_self]; exact Submodule.zero_mem _, fun j hge hlt => ?_⟩
      exfalso
      have : j.1 < i.1 := hlt
      omega
    | succ m ih =>
      intro hm
      obtain ⟨v, hv_span, hv_red⟩ := ih (by omega)
      let j₀ : Fin r := ⟨i.1 - (m + 1), by omega⟩
      have hj₀_lt : j₀ < i := by show i.1 - (m + 1) < i.1; omega
      let q : ℤ := round (dot (vecIntToReal v) (gsVec (intToReal a) j₀) /
        normSq (gsVec (intToReal a) j₀))
      let v' : Fin n → ℤ := v - q • a j₀
      have hv'_real : vecIntToReal v' = vecIntToReal v - (q : ℝ) • intToReal a j₀ := by
        ext t
        simp [vecIntToReal, intToReal, v', zsmul_eq_mul]
      refine ⟨v', ?_, ?_⟩
      · have hsub : v' - a i = (v - a i) - q • a j₀ := by
          ext t; simp [v', sub_sub, add_comm]
        rw [hsub]
        exact Submodule.sub_mem _ hv_span
          (Submodule.smul_mem _ q (Submodule.subset_span ⟨j₀, hj₀_lt, rfl⟩))
      · intro j hj_ge hj_lt
        by_cases hjeq : j = j₀
        · subst hjeq
          rw [hv'_real, dot_sub_left, dot_smul_left, dot_vec_gsVec_self ha j₀,
            sub_div, mul_div_cancel_right₀ _ (normSq_gsVec_pos ha j₀).ne']
          exact abs_sub_round _
        · have hj_gt : j₀ < j := by
            have : j.1 ≠ j₀.1 := fun h => hjeq (Fin.ext h)
            show j₀.1 < j.1
            dsimp [j₀] at this ⊢
            omega
          rw [hv'_real, dot_sub_left, dot_smul_left, dot_vec_gsVec_of_lt ha hj_gt,
            mul_zero, sub_zero]
          exact hv_red j (by have hj_gt' : j₀.1 < j.1 := hj_gt; dsimp [j₀] at hj_gt'; omega) hj_lt
  obtain ⟨v, hv1, hv2⟩ := hstep i.1 le_rfl
  exact ⟨v, hv1, fun j hj => hv2 j (by omega) hj⟩

private lemma sizeReduce {n r : ℕ} {a : Fin r → Fin n → ℤ}
    (ha : LinearIndependent ℝ (intToReal a)) :
    ∃ a' : Fin r → Fin n → ℤ,
      Submodule.span ℤ (Set.range a') = Submodule.span ℤ (Set.range a) ∧
      LinearIndependent ℝ (intToReal a') ∧
      (∀ i : Fin r, gsVec (intToReal a') i = gsVec (intToReal a) i) ∧
      (∀ i j : Fin r, j < i → |gsMu (intToReal a') i j| ≤ 1 / 2) := by
  choose a' ha'_span ha'_red using fun i : Fin r => sizeReduce_one ha i
  have hspan_eq : Submodule.span ℤ (Set.range a') = Submodule.span ℤ (Set.range a) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : a' i - a i ∈ Submodule.span ℤ (Set.range a) := by
        refine Submodule.span_mono ?_ (ha'_span i)
        rintro _ ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩
      have heq : a' i = (a' i - a i) + a i := by abel
      rw [heq]
      exact Submodule.add_mem _ h1 (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : ∀ k : ℕ, (hk : k < r) → a ⟨k, hk⟩ ∈ Submodule.span ℤ (Set.range a') := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          have hdiff : a' ⟨k, hk⟩ - a ⟨k, hk⟩ ∈ Submodule.span ℤ (Set.range a') := by
            have hle : Submodule.span ℤ (Set.image a {j : Fin r | j < ⟨k, hk⟩}) ≤
                Submodule.span ℤ (Set.range a') := by
              rw [Submodule.span_le]
              rintro _ ⟨j, hj, rfl⟩
              exact ih j.1 hj j.2
            exact hle (ha'_span ⟨k, hk⟩)
          have heq : a ⟨k, hk⟩ = a' ⟨k, hk⟩ - (a' ⟨k, hk⟩ - a ⟨k, hk⟩) := by abel
          rw [heq]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩) hdiff
      exact hmem i.1 i.2
  have hdiff_real : ∀ i : Fin r,
      intToReal a' i - intToReal a i ∈
        Submodule.span ℝ (Set.image (intToReal a) {j : Fin r | j < i}) := by
    intro i
    have hmem := ha'_span i
    have hmap : ∀ x : Fin n → ℤ,
        x ∈ Submodule.span ℤ (Set.image a {j : Fin r | j < i}) →
        vecIntToReal x ∈ Submodule.span ℝ (Set.image (intToReal a) {j : Fin r | j < i}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨j, hj, rfl⟩
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      | zero =>
        have : vecIntToReal (0 : Fin n → ℤ) = 0 := by ext t; simp [vecIntToReal]
        rw [this]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        have : vecIntToReal (x + y) = vecIntToReal x + vecIntToReal y := by
          ext t; simp [vecIntToReal]
        rw [this]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have : vecIntToReal (c • x) = (c : ℝ) • vecIntToReal x := by
          ext t; simp [vecIntToReal]
        rw [this]
        exact Submodule.smul_mem _ _ hx
    have hsub : intToReal a' i - intToReal a i = vecIntToReal (a' i - a i) := by
      ext t; simp [intToReal, vecIntToReal]
    rw [hsub]
    exact hmap _ hmem
  have ha'_ind : LinearIndependent ℝ (intToReal a') := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ k : ℕ, ∃ hk : k < r, c ⟨k, hk⟩ ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      intro i
      exact h i.1 i.2
    obtain ⟨i0, hi0_ne, hi0_max⟩ : ∃ i0 : Fin r, c i0 ≠ 0 ∧ ∀ j : Fin r, i0 < j → c j = 0 := by
      let S : Finset (Fin r) := Finset.univ.filter (fun i => c i ≠ 0)
      have hSne : S.Nonempty := by
        obtain ⟨k, hk, hck⟩ := hex
        exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩⟩
      let i0 := S.max' hSne
      have hi0_mem : i0 ∈ S := Finset.max'_mem S hSne
      refine ⟨i0, (Finset.mem_filter.mp hi0_mem).2, fun j hj => ?_⟩
      by_contra hcj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
      exact not_le_of_gt hj (Finset.le_max' S j hjS)
    have hdot0 : dot (∑ i : Fin r, c i • intToReal a' i) (gsVec (intToReal a) i0) = 0 := by
      rw [hc, dot_zero_left]
    rw [dot_sum_left] at hdot0
    have hterm : ∀ i : Fin r, dot (c i • intToReal a' i) (gsVec (intToReal a) i0) =
        if i = i0 then c i0 * normSq (gsVec (intToReal a) i0) else 0 := by
      intro i
      rw [dot_smul_left]
      by_cases hlt : i < i0
      · rw [if_neg (ne_of_lt hlt)]
        have hmem_a' : intToReal a' i ∈ Submodule.span ℝ (Set.image (intToReal a) {j : Fin r | j ≤ i}) := by
          have heq : intToReal a' i = (intToReal a' i - intToReal a i) + intToReal a i := by abel
          rw [heq]
          refine Submodule.add_mem _ (Submodule.span_mono ?_ (hdiff_real i))
            (Submodule.subset_span ⟨i, show i ≤ i from le_rfl, rfl⟩)
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨j, show j ≤ i from hj.le, rfl⟩
        have h0 : dot (intToReal a' i) (gsVec (intToReal a) i0) = 0 := by
          refine dot_eq_zero_of_mem_span ?_ hmem_a'
          rintro _ ⟨j, hj, rfl⟩
          exact dot_vec_gsVec_of_lt ha (lt_of_le_of_lt hj hlt)
        rw [h0, mul_zero]
      · by_cases heq : i = i0
        · subst heq
          rw [if_pos rfl]
          have h0 : dot (intToReal a' i - intToReal a i) (gsVec (intToReal a) i) = 0 := by
            refine dot_eq_zero_of_mem_span ?_ (hdiff_real i)
            rintro _ ⟨j, hj, rfl⟩
            exact dot_vec_gsVec_of_lt ha hj
          have hdot_eq : dot (intToReal a' i) (gsVec (intToReal a) i) =
              dot (intToReal a i) (gsVec (intToReal a) i) := by
            linarith [dot_sub_left (intToReal a' i) (intToReal a i) (gsVec (intToReal a) i)]
          rw [hdot_eq, dot_vec_gsVec_self ha i]
        · have hgt : i0 < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [if_neg heq, hi0_max i hgt, zero_mul]
    simp_rw [hterm] at hdot0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot0
    exact mul_ne_zero hi0_ne (normSq_gsVec_pos ha i0).ne' hdot0
  have hgs_eq : ∀ k : ℕ, (hk : k < r) → gsVec (intToReal a') ⟨k, hk⟩ = gsVec (intToReal a) ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      symm
      refine gsVec_unique ha'_ind ⟨k, hk⟩ (gsVec (intToReal a) ⟨k, hk⟩) ?_ ?_
      · intro j hj
        rw [ih j.1 hj j.2]
        exact dot_gsVec_eq_zero ha (ne_of_gt hj)
      · have heq : intToReal a' ⟨k, hk⟩ - gsVec (intToReal a) ⟨k, hk⟩ =
            (intToReal a' ⟨k, hk⟩ - intToReal a ⟨k, hk⟩) +
            (intToReal a ⟨k, hk⟩ - gsVec (intToReal a) ⟨k, hk⟩) := by abel
        rw [heq]
        have hspan_gs : Submodule.span ℝ (Set.image (intToReal a) {j : Fin r | j < ⟨k, hk⟩}) ≤
            Submodule.span ℝ (Set.image (gsVec (intToReal a')) {j : Fin r | j < ⟨k, hk⟩}) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, hj, rfl⟩
          have hmem := vec_mem_span_gsVec_le (intToReal a) j
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨t, ht, rfl⟩
          have htlt : t < ⟨k, hk⟩ := lt_of_le_of_lt ht hj
          exact ⟨t, htlt, by simpa using ih t.1 htlt t.2⟩
        refine Submodule.add_mem _ (hspan_gs (hdiff_real ⟨k, hk⟩)) ?_
        rw [vec_eq_gsVec_add (intToReal a) ⟨k, hk⟩, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have hlt : j < ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
        exact Submodule.subset_span ⟨j, hlt, by simpa using ih j.1 hlt j.2⟩
  refine ⟨a', hspan_eq, ha'_ind, fun i => hgs_eq i.1 i.2, fun i j hij => ?_⟩
  unfold gsMu
  rw [hgs_eq j.1 j.2]
  exact ha'_red i j hij

/-- Swap adjacent vectors `k` and `k + 1`. -/
private def swapAdj {n r : ℕ} (a : Fin r → Fin n → ℤ) (k : ℕ) (hk : k + 1 < r) :
    Fin r → Fin n → ℤ :=
  fun i => a (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ i)

private lemma exists_lll_basis {n r : ℕ} (a₀ : Fin r → Fin n → ℤ)
    (ha₀ : LinearIndependent ℝ (intToReal a₀)) :
    ∃ a : Fin r → Fin n → ℤ,
      Submodule.span ℤ (Set.range a) = Submodule.span ℤ (Set.range a₀) ∧ IsLLL a := by
  let pot (a : Fin r → Fin n → ℤ) : ℕ :=
    ∏ m : Fin r, (prefixGramDetInt a m.1 m.2.le).toNat
  suffices h : ∀ P : ℕ, ∀ a : Fin r → Fin n → ℤ,
      LinearIndependent ℝ (intToReal a) → pot a = P →
      ∃ a' : Fin r → Fin n → ℤ,
        Submodule.span ℤ (Set.range a') = Submodule.span ℤ (Set.range a) ∧ IsLLL a' by
    exact h (pot a₀) a₀ ha₀ rfl
  intro P
  induction P using Nat.strong_induction_on with
  | h P ih =>
    intro a ha hP
    obtain ⟨a₁, hspan₁, ha₁, hgs₁, hred₁⟩ := sizeReduce ha
    have hpot₁ : pot a₁ = P := by
      rw [← hP]
      dsimp only [pot]
      refine Finset.prod_congr rfl fun m _ => ?_
      congr 1
      have hcast : (prefixGramDetInt a₁ m.1 m.2.le : ℝ) = (prefixGramDetInt a m.1 m.2.le : ℝ) := by
        rw [prefixGramDetInt_cast ha₁, prefixGramDetInt_cast ha]
        refine Finset.prod_congr rfl fun i _ => by rw [hgs₁]
      exact_mod_cast hcast
    by_cases hlov : ∀ k : ℕ, (hk : k + 1 < r) →
        (1 / 2 : ℝ) * normSq (gsVec (intToReal a₁) ⟨k, by omega⟩) ≤
          normSq (gsVec (intToReal a₁) ⟨k + 1, hk⟩)
    · exact ⟨a₁, hspan₁, ha₁, hred₁, hlov⟩
    · push Not at hlov
      obtain ⟨k, hk, hlt_lov⟩ := hlov
      let σ : Equiv.Perm (Fin r) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
      let a₂ : Fin r → Fin n → ℤ := swapAdj a₁ k hk
      have hspan₂ : Submodule.span ℤ (Set.range a₂) = Submodule.span ℤ (Set.range a₁) := by
        congr 1
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨σ i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨σ.symm i, by simp [a₂, swapAdj, σ]⟩
      have ha₂ : LinearIndependent ℝ (intToReal a₂) :=
        ha₁.comp σ σ.injective
      -- Prefix determinants for m ≠ k + 1 are unchanged; for m = k + 1 strictly decreases.
      have hdet_eq : ∀ m : Fin r, m.1 ≠ k + 1 →
          prefixGramDetInt a₂ m.1 m.2.le = prefixGramDetInt a₁ m.1 m.2.le := by
        intro m hm
        rcases lt_or_gt_of_ne hm with hmlt | hmgt
        · -- m ≤ k: identical matrices
          unfold prefixGramDetInt prefixGramMatInt
          congr 1
          ext i j
          have hi1 : (⟨i.1, lt_of_lt_of_le i.2 m.2.le⟩ : Fin r) ≠ ⟨k, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hi2 : (⟨i.1, lt_of_lt_of_le i.2 m.2.le⟩ : Fin r) ≠ ⟨k + 1, hk⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hj1 : (⟨j.1, lt_of_lt_of_le j.2 m.2.le⟩ : Fin r) ≠ ⟨k, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hj2 : (⟨j.1, lt_of_lt_of_le j.2 m.2.le⟩ : Fin r) ≠ ⟨k + 1, hk⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [a₂, swapAdj, Equiv.swap_apply_of_ne_of_ne, hi1, hi2, hj1, hj2]
        · -- m ≥ k + 2: submatrix by swapping indices k and k + 1 in Fin m
          let τ : Equiv.Perm (Fin m.1) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
          have hsubm : prefixGramMatInt a₂ m.1 m.2.le =
              (prefixGramMatInt a₁ m.1 m.2.le).submatrix τ τ := by
            ext i j
            have hτ : ∀ t : Fin m.1,
                σ ⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ = ⟨(τ t).1, lt_of_lt_of_le (τ t).2 m.2.le⟩ := by
              intro t
              by_cases ht1 : t.1 = k
              · have h1 : (⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ : Fin r) = ⟨k, by omega⟩ := Fin.ext ht1
                have h2 : τ t = ⟨k + 1, by omega⟩ := by
                  rw [show t = ⟨k, by omega⟩ from Fin.ext ht1]
                  simp [τ]
                rw [h1, h2]
                simp [σ]
              · by_cases ht2 : t.1 = k + 1
                · have h1 : (⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ : Fin r) = ⟨k + 1, hk⟩ := Fin.ext ht2
                  have h2 : τ t = ⟨k, by omega⟩ := by
                    have ht_eq : t = ⟨k + 1, by omega⟩ := Fin.ext ht2
                    simp [ht_eq, τ]
                  rw [h1, h2]
                  simp [σ]
                · have h1 : t ≠ ⟨k, by omega⟩ := fun h => ht1 (congrArg Fin.val h)
                  have h2 : t ≠ ⟨k + 1, by omega⟩ := fun h => ht2 (congrArg Fin.val h)
                  have h1' : (⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ : Fin r) ≠ ⟨k, by omega⟩ :=
                    fun h => ht1 (congrArg Fin.val h)
                  have h2' : (⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ : Fin r) ≠ ⟨k + 1, hk⟩ :=
                    fun h => ht2 (congrArg Fin.val h)
                  simp [σ, τ, Equiv.swap_apply_of_ne_of_ne, h1, h2, h1', h2']
            simp only [prefixGramMatInt, Matrix.submatrix_apply, Matrix.of_apply, a₂, swapAdj]
            change ∑ t : Fin n, a₁ (σ ⟨i.1, _⟩) t * a₁ (σ ⟨j.1, _⟩) t = _
            rw [hτ i, hτ j]
          unfold prefixGramDetInt
          rw [hsubm, Matrix.det_submatrix_equiv_self]
      -- Compute gsVec a₂ for i < k and i = k
      have hgs_lt : ∀ j : Fin r, j.1 < k → gsVec (intToReal a₂) j = gsVec (intToReal a₁) j := by
        intro j
        have haux : ∀ t : ℕ, (ht : t < k) →
            gsVec (intToReal a₂) ⟨t, by omega⟩ = gsVec (intToReal a₁) ⟨t, by omega⟩ := by
          intro t
          induction t using Nat.strong_induction_on with
          | h t iht =>
            intro ht
            have ha_eq : intToReal a₂ ⟨t, by omega⟩ = intToReal a₁ ⟨t, by omega⟩ := by
              have h1 : (⟨t, by omega⟩ : Fin r) ≠ ⟨k, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have h2 : (⟨t, by omega⟩ : Fin r) ≠ ⟨k + 1, hk⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              ext s
              simp only [intToReal, a₂, swapAdj]
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            rw [gsVec_def_filter, gsVec_def_filter, ha_eq]
            congr 1
            refine Finset.sum_congr rfl fun s hs => ?_
            have hslt : s.1 < t := (Finset.mem_filter.mp hs).2
            have hseq := iht s.1 hslt (lt_trans hslt ht)
            simp only [gsMu, ha_eq, hseq]
        intro hjk
        exact haux j.1 hjk
      let v_new : Fin n → ℝ :=
        gsVec (intToReal a₁) ⟨k + 1, hk⟩ +
          gsMu (intToReal a₁) ⟨k + 1, hk⟩ ⟨k, by omega⟩ • gsVec (intToReal a₁) ⟨k, by omega⟩
      have hgs_k : gsVec (intToReal a₂) ⟨k, by omega⟩ = v_new := by
        symm
        refine gsVec_unique ha₂ ⟨k, by omega⟩ v_new ?_ ?_
        · intro j hj
          have hjk : j.1 < k := hj
          rw [hgs_lt j hjk]
          dsimp only [v_new]
          rw [dot_add_left, dot_smul_left,
            dot_gsVec_eq_zero ha₁ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            dot_gsVec_eq_zero ha₁ (ne_of_gt hj), mul_zero, add_zero]
        · have ha₂k : intToReal a₂ ⟨k, by omega⟩ = intToReal a₁ ⟨k + 1, hk⟩ := by
            ext s
            simp [a₂, swapAdj, intToReal]
          rw [ha₂k]
          have hvec := vec_eq_gsVec_add (intToReal a₁) ⟨k + 1, hk⟩
          have hsub_eq : intToReal a₁ ⟨k + 1, hk⟩ - v_new =
              ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < ⟨k, by omega⟩),
                gsMu (intToReal a₁) ⟨k + 1, hk⟩ j • gsVec (intToReal a₁) j := by
            rw [hvec]
            have hfilter : Finset.univ.filter (fun j : Fin r => j < ⟨k + 1, hk⟩) =
                insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin r => j < ⟨k, by omega⟩)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.lt_def, Fin.ext_iff]
              omega
            have hnot : (⟨k, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r => j < ⟨k, by omega⟩) := by
              simp
            rw [hfilter, Finset.sum_insert hnot]
            dsimp only [v_new]
            abel
          rw [hsub_eq]
          refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
          have hlt : j < ⟨k, by omega⟩ := (Finset.mem_filter.mp hj).2
          exact Submodule.subset_span ⟨j, hlt, hgs_lt j hlt⟩
      have hnorm_lt : normSq (gsVec (intToReal a₂) ⟨k, by omega⟩) <
          normSq (gsVec (intToReal a₁) ⟨k, by omega⟩) := by
        rw [hgs_k]
        dsimp only [v_new]
        rw [normSq_add_orth, normSq_smul]
        · have hmu_le : |gsMu (intToReal a₁) ⟨k + 1, hk⟩ ⟨k, by omega⟩| ≤ 1 / 2 :=
            hred₁ ⟨k + 1, hk⟩ ⟨k, by omega⟩ (by show k < k + 1; omega)
          have hmu_sq : (gsMu (intToReal a₁) ⟨k + 1, hk⟩ ⟨k, by omega⟩) ^ 2 ≤ 1 / 4 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hmu_le 2
            rw [sq_abs] at h1
            linarith
          have hpos_k : 0 < normSq (gsVec (intToReal a₁) ⟨k, by omega⟩) :=
            normSq_gsVec_pos ha₁ ⟨k, by omega⟩
          nlinarith
        · rw [dot_smul_right,
            dot_gsVec_eq_zero ha₁ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            mul_zero]
      have hdet_lt : prefixGramDetInt a₂ (k + 1) hk.le < prefixGramDetInt a₁ (k + 1) hk.le := by
        have hltR : (prefixGramDetInt a₂ (k + 1) hk.le : ℝ) < (prefixGramDetInt a₁ (k + 1) hk.le : ℝ) := by
          rw [prefixGramDetInt_cast ha₂, prefixGramDetInt_cast ha₁]
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hpref_eq :
              ∏ i : Fin k, normSq (gsVec (intToReal a₂) ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 hk.le⟩) =
              ∏ i : Fin k, normSq (gsVec (intToReal a₁) ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 hk.le⟩) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hgs_lt _ i.2]
          rw [hpref_eq]
          have hpref_pos : 0 < ∏ i : Fin k,
              normSq (gsVec (intToReal a₁) ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 hk.le⟩) :=
            Finset.prod_pos fun i _ => normSq_gsVec_pos ha₁ _
          exact mul_lt_mul_of_pos_left hnorm_lt hpref_pos
        exact_mod_cast hltR
      have hpot_lt : pot a₂ < P := by
        rw [← hpot₁]
        dsimp only [pot]
        let m₀ : Fin r := ⟨k + 1, hk⟩
        have hm₀_mem : m₀ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ m₀
        rw [← Finset.mul_prod_erase _ _ hm₀_mem, ← Finset.mul_prod_erase _ _ hm₀_mem]
        have herase_eq :
            ∏ m ∈ Finset.univ.erase m₀, (prefixGramDetInt a₂ m.1 m.2.le).toNat =
            ∏ m ∈ Finset.univ.erase m₀, (prefixGramDetInt a₁ m.1 m.2.le).toNat := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hne : m.1 ≠ k + 1 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
          rw [hdet_eq m hne]
        rw [herase_eq]
        have herase_pos : 0 < ∏ m ∈ Finset.univ.erase m₀, (prefixGramDetInt a₁ m.1 m.2.le).toNat := by
          refine Finset.prod_pos fun m _ => ?_
          have hpos := prefixGramDetInt_pos ha₁ m.1 m.2.le
          omega
        have hm₀_lt : (prefixGramDetInt a₂ m₀.1 m₀.2.le).toNat <
            (prefixGramDetInt a₁ m₀.1 m₀.2.le).toNat := by
          have hpos2 := prefixGramDetInt_pos ha₂ m₀.1 m₀.2.le
          have hpos1 := prefixGramDetInt_pos ha₁ m₀.1 m₀.2.le
          dsimp only [m₀] at hpos2 hpos1 ⊢
          omega
        exact Nat.mul_lt_mul_of_pos_right hm₀_lt herase_pos
      obtain ⟨a', hspan', hlll'⟩ := ih (pot a₂) hpot_lt a₂ ha₂ rfl
      exact ⟨a', hspan'.trans (hspan₂.trans hspan₁), hlll'⟩

/-! ### Section 3: LLL Norm Bounds and Box-Counting Lemma -/

private lemma normSq_gsVec_le_pow {n r : ℕ} {a : Fin r → Fin n → ℤ} (hlll : IsLLL a) :
    ∀ {i j : Fin r}, i ≤ j →
      normSq (gsVec (intToReal a) i) ≤ (2 : ℝ) ^ (j.1 - i.1) * normSq (gsVec (intToReal a) j) := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ i : Fin r, (hi : i.1 + d < r) →
      normSq (gsVec (intToReal a) i) ≤ (2 : ℝ) ^ d * normSq (gsVec (intToReal a) ⟨i.1 + d, hi⟩) := by
    intro d
    induction d with
    | zero =>
      intro i _
      simp
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hlll.2.2 (i.1 + d) hi
      have h3 : normSq (gsVec (intToReal a) ⟨i.1 + d, by omega⟩) ≤
          2 * normSq (gsVec (intToReal a) ⟨i.1 + d + 1, hi⟩) := by linarith
      calc normSq (gsVec (intToReal a) i)
          ≤ (2 : ℝ) ^ d * normSq (gsVec (intToReal a) ⟨i.1 + d, by omega⟩) := h1
        _ ≤ (2 : ℝ) ^ d * (2 * normSq (gsVec (intToReal a) ⟨i.1 + d + 1, hi⟩)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 : ℝ) ^ (d + 1) * normSq (gsVec (intToReal a) ⟨i.1 + (d + 1), hi⟩) := by
            rw [pow_succ]; ring
  have hij' : i.1 ≤ j.1 := hij
  have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin r) = j := Fin.ext (show i.1 + (j.1 - i.1) = j.1 by omega)
  have h := hstep (j.1 - i.1) i (by omega)
  rwa [hj_eq] at h

private lemma sum_two_pow_sub_eq (k : ℕ) :
    ∑ t : Fin k, (2 : ℝ) ^ (k - t.1) = (2 : ℝ) ^ (k + 1) - 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∑ t : Fin k, (2 : ℝ) ^ (k + 1 - (Fin.castSucc t).1) =
        2 * ∑ t : Fin k, (2 : ℝ) ^ (k - t.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : k + 1 - t.1 = (k - t.1) + 1 := by omega
      simp only [Fin.val_castSucc, hsub, pow_succ]
      ring
    rw [hstep, ih]
    simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_succ]
    ring

private lemma normSq_vec_le_pow_gsVec {n r : ℕ} {a : Fin r → Fin n → ℤ} (hlll : IsLLL a) (i : Fin r) :
    normSq (intToReal a i) ≤ (2 : ℝ) ^ r * normSq (gsVec (intToReal a) i) := by
  rw [vec_eq_gsVec_add (intToReal a) i, normSq_add_orth]
  · rw [normSq_sum_orth]
    · have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i),
            normSq (gsMu (intToReal a) i j • gsVec (intToReal a) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i),
            (1 / 4 : ℝ) * ((2 : ℝ) ^ (i.1 - j.1) * normSq (gsVec (intToReal a) i)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hlt : j < i := (Finset.mem_filter.mp hj).2
        rw [normSq_smul]
        have hmu : (gsMu (intToReal a) i j) ^ 2 ≤ 1 / 4 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlll.2.1 i j hlt) 2
          rw [sq_abs] at h1
          linarith
        have hgs := normSq_gsVec_le_pow hlll hlt.le
        exact mul_le_mul hmu hgs (normSq_nonneg _) (by positivity)
      have hgeom :
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i), (2 : ℝ) ^ (i.1 - j.1) =
            (2 : ℝ) ^ (i.1 + 1) - 2 := by
        rw [← sum_two_pow_sub_eq i.1]
        refine Finset.sum_bij (fun (j : Fin r) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin i.1))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun t _ => ⟨⟨t.1, lt_trans t.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
          (fun _ _ => rfl)
      have hfactor :
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i),
            (1 / 4 : ℝ) * ((2 : ℝ) ^ (i.1 - j.1) * normSq (gsVec (intToReal a) i)) =
          ((1 / 4 : ℝ) * ((2 : ℝ) ^ (i.1 + 1) - 2)) * normSq (gsVec (intToReal a) i) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, hgeom]
        ring
      have hpow_le : (1 : ℝ) + (1 / 4 : ℝ) * ((2 : ℝ) ^ (i.1 + 1) - 2) ≤ (2 : ℝ) ^ r := by
        have h1 : (2 : ℝ) ^ (i.1 + 1) ≤ (2 : ℝ) ^ r :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) i.2
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      have hns_nn : 0 ≤ normSq (gsVec (intToReal a) i) := normSq_nonneg _
      nlinarith
    · intro j₁ _ j₂ _ hne
      rw [dot_smul_left, dot_smul_right, dot_gsVec_eq_zero hlll.1 hne, mul_zero, mul_zero]
  · rw [dot_sum_right]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    rw [dot_smul_right, dot_gsVec_eq_zero hlll.1 (ne_of_gt hlt), mul_zero]

private lemma prod_normSq_le_pow_det {n r : ℕ} {a : Fin r → Fin n → ℤ} (hlll : IsLLL a) :
    ∏ i : Fin r, normSq (intToReal a i) ≤ (2 : ℝ) ^ (r ^ 2) * (gramMatrix (intToReal a)).det := by
  rw [det_gramMatrix_eq_prod_normSq hlll.1]
  calc ∏ i : Fin r, normSq (intToReal a i)
      ≤ ∏ i : Fin r, ((2 : ℝ) ^ r * normSq (gsVec (intToReal a) i)) :=
        Finset.prod_le_prod (fun i _ => normSq_nonneg _) fun i _ => normSq_vec_le_pow_gsVec hlll i
    _ = (∏ _i : Fin r, (2 : ℝ) ^ r) * ∏ i : Fin r, normSq (gsVec (intToReal a) i) :=
        Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ (r ^ 2) * ∏ i : Fin r, normSq (gsVec (intToReal a) i) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]

private lemma card_int_abs_add_le (s M : ℝ) (hM : 0 ≤ M) :
    {z : ℤ | |(z : ℝ) + s| ≤ M}.Finite ∧
    ({z : ℤ | |(z : ℝ) + s| ≤ M}.ncard : ℝ) ≤ 2 * M + 1 := by
  let lo : ℤ := ⌈-s - M⌉
  let hi : ℤ := ⌊-s + M⌋
  have hsub : {z : ℤ | |(z : ℝ) + s| ≤ M} ⊆ (Finset.Icc lo hi : Set ℤ) := by
    intro z hz
    change |(z : ℝ) + s| ≤ M at hz
    rw [abs_le] at hz
    simp only [Finset.mem_coe, Finset.mem_Icc, lo, hi]
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hfin : {z : ℤ | |(z : ℝ) + s| ≤ M}.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  have hle_card : {z : ℤ | |(z : ℝ) + s| ≤ M}.ncard ≤ (Finset.Icc lo hi).card := by
    calc {z : ℤ | |(z : ℝ) + s| ≤ M}.ncard
        ≤ (Finset.Icc lo hi : Set ℤ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc lo hi).card := Set.ncard_coe_finset _
  have hcard_bound : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * M + 1 := by
    rw [Int.card_Icc]
    by_cases h : lo ≤ hi
    · have hnn : 0 ≤ hi + 1 - lo := by omega
      have hcast : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        have h1 : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      rw [hcast]
      have hhi : (hi : ℝ) ≤ -s + M := Int.floor_le (-s + M)
      have hlo : -s - M ≤ (lo : ℝ) := Int.le_ceil (-s - M)
      linarith
    · have hzero : (hi + 1 - lo).toNat = 0 := by omega
      rw [hzero]
      simp only [Nat.cast_zero]
      linarith
  exact le_trans (by exact_mod_cast hle_card) hcard_bound

private lemma card_tri_le_prod :
    ∀ (r : ℕ) (μ : Fin r → Fin r → ℝ) (M : Fin r → ℝ), (∀ i, 0 ≤ M i) →
      let S : Set (Fin r → ℤ) :=
        {c | ∀ i : Fin r, |(c i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
          (c j : ℝ) * μ j i| ≤ M i}
      S.Finite ∧ (S.ncard : ℝ) ≤ ∏ i : Fin r, (2 * M i + 1) := by
  intro r
  induction r with
  | zero =>
    intro μ M _
    dsimp only
    have hfin : ({c : Fin 0 → ℤ | ∀ i : Fin 0,
        |(c i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin 0 => i < j),
          (c j : ℝ) * μ j i| ≤ M i}).Finite := Set.toFinite _
    refine ⟨hfin, ?_⟩
    have hle : ({c : Fin 0 → ℤ | ∀ i : Fin 0,
        |(c i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin 0 => i < j),
          (c j : ℝ) * μ j i| ≤ M i}).ncard ≤ Fintype.card (Fin 0 → ℤ) := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    simp only [Fintype.card_unique, Finset.univ_eq_empty, Finset.prod_empty] at hle ⊢
    exact_mod_cast hle
  | succ r ih =>
    intro μ M hM
    dsimp only
    let S : Set (Fin (r + 1) → ℤ) :=
      {c | ∀ i : Fin (r + 1), |(c i : ℝ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => i < j), (c j : ℝ) * μ j i| ≤ M i}
    let μ' : Fin r → Fin r → ℝ := fun j i => μ j.succ i.succ
    let M' : Fin r → ℝ := fun i => M i.succ
    obtain ⟨hfin', hcard'⟩ := ih μ' M' (fun i => hM i.succ)
    let S' : Set (Fin r → ℤ) :=
      {c | ∀ i : Fin r, |(c i : ℝ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j), (c j : ℝ) * μ' j i| ≤ M' i}
    let tail : (Fin (r + 1) → ℤ) → (Fin r → ℤ) := fun c i => c i.succ
    have htail_mem : ∀ c ∈ S, tail c ∈ S' := by
      intro c hc i
      have hi := hc i.succ
      have hsum_eq :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => i.succ < j), (c j : ℝ) * μ j i.succ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j), (c j.succ : ℝ) * μ j.succ i.succ := by
        symm
        refine Finset.sum_bij (fun (j : Fin r) _ => j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact Fin.succ_lt_succ_iff.mpr hj
        · intro j₁ _ j₂ _ h
          exact Fin.succ_injective _ h
        · intro j hj
          have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
          have hj0 : j ≠ 0 := by intro h; rw [h] at hlt; exact Fin.not_lt_zero _ hlt
          refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
          exact hlt
        · intro j _
          rfl
      simpa [S', M', μ', tail, hsum_eq] using hi
    have hhead_mem : ∀ c ∈ S,
        |(c 0 : ℝ) + ∑ j : Fin r, (tail c j : ℝ) * μ j.succ 0| ≤ M 0 := by
      intro c hc
      have h0 := hc 0
      have hsum_eq :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => (0 : Fin (r + 1)) < j),
            (c j : ℝ) * μ j 0 =
          ∑ j : Fin r, (c j.succ : ℝ) * μ j.succ 0 := by
        symm
        refine Finset.sum_bij (fun (j : Fin r) _ => j.succ) ?_ ?_ ?_ ?_
        · intro j _
          simp [Fin.succ_pos]
        · intro j₁ _ j₂ _ h
          exact Fin.succ_injective _ h
        · intro j hj
          have hpos : (0 : Fin (r + 1)) < j := (Finset.mem_filter.mp hj).2
          have hj0 : j ≠ 0 := ne_of_gt hpos
          exact ⟨j.pred hj0, Finset.mem_univ _, Fin.succ_pred j hj0⟩
        · intro j _
          rfl
      simpa [tail, hsum_eq] using h0
    let fib (c' : Fin r → ℤ) : Set ℤ :=
      {z : ℤ | |(z : ℝ) + ∑ j : Fin r, (c' j : ℝ) * μ j.succ 0| ≤ M 0}
    have hfib : ∀ c' : Fin r → ℤ, (fib c').Finite ∧ ((fib c').ncard : ℝ) ≤ 2 * M 0 + 1 :=
      fun c' => card_int_abs_add_le _ (M 0) (hM 0)
    classical
    let F' : Finset (Fin r → ℤ) := hfin'.toFinset
    let F : Finset (Fin (r + 1) → ℤ) :=
      F'.biUnion fun c' => ((hfib c').1.toFinset).image fun z : ℤ => (Fin.cons z c' : Fin (r + 1) → ℤ)
    have hS_sub : S ⊆ (F : Set (Fin (r + 1) → ℤ)) := by
      intro c hc
      simp only [F, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image]
      refine ⟨tail c, hfin'.mem_toFinset.mpr (htail_mem c hc), c 0,
        (hfib (tail c)).1.mem_toFinset.mpr (hhead_mem c hc), ?_⟩
      ext i
      refine Fin.cases rfl (fun j => rfl) i
    have hfin : S.Finite := (Finset.finite_toSet F).subset hS_sub
    refine ⟨hfin, ?_⟩
    have hcard_F : (F.card : ℝ) ≤ (2 * M 0 + 1) * (F'.card : ℝ) := by
      have h1 : F.card ≤ ∑ c' ∈ F', (((hfib c').1.toFinset).image fun z : ℤ => (Fin.cons z c' : Fin (r + 1) → ℤ)).card := by
        dsimp only [F]
        exact Finset.card_biUnion_le
      have h2 : (F.card : ℝ) ≤ ∑ _c' ∈ F', (2 * M 0 + 1) := by
        have h1R : (F.card : ℝ) ≤ ∑ c' ∈ F',
            ((((hfib c').1.toFinset).image fun z : ℤ => (Fin.cons z c' : Fin (r + 1) → ℤ)).card : ℝ) := by
          exact_mod_cast h1
        refine le_trans h1R ?_
        refine Finset.sum_le_sum fun c' _ => ?_
        have himg : (((hfib c').1.toFinset).image fun z : ℤ => (Fin.cons z c' : Fin (r + 1) → ℤ)).card ≤
            ((hfib c').1.toFinset).card := Finset.card_image_le
        have hnc : ((hfib c').1.toFinset).card = (fib c').ncard :=
          (Set.ncard_eq_toFinset_card (fib c') (hfib c').1).symm
        have himg' : ((((hfib c').1.toFinset).image fun z : ℤ =>
            (Fin.cons z c' : Fin (r + 1) → ℤ)).card : ℝ) ≤ ((fib c').ncard : ℝ) := by
          exact_mod_cast (le_trans himg hnc.le)
        exact le_trans himg' (hfib c').2
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h2
      exact h2
    have hS_le : (S.ncard : ℝ) ≤ (F.card : ℝ) := by
      have h1 : S.ncard ≤ (F : Set (Fin (r + 1) → ℤ)).ncard :=
        Set.ncard_le_ncard hS_sub (Finset.finite_toSet F)
      rw [Set.ncard_coe_finset] at h1
      exact_mod_cast h1
    have hF'_eq : (F'.card : ℝ) = (S'.ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hfin']
    rw [Fin.prod_univ_succ]
    calc (S.ncard : ℝ) ≤ (F.card : ℝ) := hS_le
      _ ≤ (2 * M 0 + 1) * (F'.card : ℝ) := hcard_F
      _ = (2 * M 0 + 1) * (S'.ncard : ℝ) := by rw [hF'_eq]
      _ ≤ (2 * M 0 + 1) * ∏ i : Fin r, (2 * M' i + 1) :=
          mul_le_mul_of_nonneg_left hcard' (by linarith [hM 0])

/-- LLL Box-Counting Lemma: if an LLL-reduced rank-`r` lattice `Λ = span_ℤ(a)` has a vector in
`B(0, R)` with nonzero last coordinate, then all `a i` have bounded norm and
`|Λ ∩ B(0, R)| ≤ (2 + 2^r)^r * R^r / √det(G(a))`. -/
private lemma card_lll_ball_le {n r : ℕ} {a : Fin r → Fin n → ℤ} (hlll : IsLLL a)
    (hr : 0 < r) {R : ℝ} (hR : 0 < R)
    (hlast : ∃ c : Fin r → ℤ, c ⟨r - 1, by omega⟩ ≠ 0 ∧
      normSq (∑ i : Fin r, (c i : ℝ) • intToReal a i) ≤ R ^ 2) :
    (∀ i : Fin r, normSq (gsVec (intToReal a) i) ≤ (2 : ℝ) ^ r * R ^ 2) ∧
    (∀ i : Fin r, normSq (intToReal a i) ≤ (4 : ℝ) ^ r * R ^ 2) ∧
    {x : Fin n → ℤ | x ∈ Submodule.span ℤ (Set.range a) ∧
      normSq (vecIntToReal x) ≤ R ^ 2}.Finite ∧
    ({x : Fin n → ℤ | x ∈ Submodule.span ℤ (Set.range a) ∧
      normSq (vecIntToReal x) ≤ R ^ 2}.ncard : ℝ) ≤
      (2 + (2 : ℝ) ^ r) ^ r * R ^ r / Real.sqrt ((gramMatrix (intToReal a)).det) := by
  let lastIdx : Fin r := ⟨r - 1, by omega⟩
  obtain ⟨c₀, hc₀_ne, hc₀_norm⟩ := hlast
  have hlast_gs : normSq (gsVec (intToReal a) lastIdx) ≤ R ^ 2 := by
    have hpy := normSq_linearComb_eq hlll.1 (fun i => (c₀ i : ℝ))
    have hterm : ((c₀ lastIdx : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => lastIdx < j),
        (c₀ j : ℝ) * gsMu (intToReal a) j lastIdx) ^ 2 * normSq (gsVec (intToReal a) lastIdx) ≤
        normSq (∑ i : Fin r, (c₀ i : ℝ) • intToReal a i) := by
      rw [hpy]
      exact Finset.single_le_sum
        (f := fun i : Fin r => ((c₀ i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
          (c₀ j : ℝ) * gsMu (intToReal a) j i) ^ 2 * normSq (gsVec (intToReal a) i))
        (fun i _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _))
        (Finset.mem_univ lastIdx)
    have hempty : Finset.univ.filter (fun j : Fin r => lastIdx < j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, Fin.le_def, lastIdx]
      omega
    rw [hempty, Finset.sum_empty, add_zero] at hterm
    have hc1 : (1 : ℝ) ≤ (c₀ lastIdx : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |c₀ lastIdx| := Int.one_le_abs hc₀_ne
      have h2 : (1 : ℝ) ≤ |(c₀ lastIdx : ℝ)| := by exact_mod_cast h1
      nlinarith [sq_abs (c₀ lastIdx : ℝ)]
    have hns_nn : 0 ≤ normSq (gsVec (intToReal a) lastIdx) := normSq_nonneg _
    nlinarith
  have hgs_bound : ∀ i : Fin r, normSq (gsVec (intToReal a) i) ≤ (2 : ℝ) ^ r * R ^ 2 := by
    intro i
    have hi_le : i ≤ lastIdx := by show i.1 ≤ r - 1; omega
    have h1 := normSq_gsVec_le_pow hlll hi_le
    have hpow : (2 : ℝ) ^ (lastIdx.1 - i.1) ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [lastIdx]; omega)
    calc normSq (gsVec (intToReal a) i)
        ≤ (2 : ℝ) ^ (lastIdx.1 - i.1) * normSq (gsVec (intToReal a) lastIdx) := h1
      _ ≤ (2 : ℝ) ^ r * R ^ 2 :=
          mul_le_mul hpow hlast_gs (normSq_nonneg _) (by positivity)
  have hvec_bound : ∀ i : Fin r, normSq (intToReal a i) ≤ (4 : ℝ) ^ r * R ^ 2 := by
    intro i
    calc normSq (intToReal a i)
        ≤ (2 : ℝ) ^ r * normSq (gsVec (intToReal a) i) := normSq_vec_le_pow_gsVec hlll i
      _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * R ^ 2) :=
          mul_le_mul_of_nonneg_left (hgs_bound i) (by positivity)
      _ = (4 : ℝ) ^ r * R ^ 2 := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
  -- Triangular coordinate set
  let M : Fin r → ℝ := fun i => R / Real.sqrt (normSq (gsVec (intToReal a) i))
  have hM_nn : ∀ i, 0 ≤ M i := fun i => by
    dsimp only [M]
    positivity
  let Cset : Set (Fin r → ℤ) :=
    {c | ∀ i : Fin r, |(c i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
      (c j : ℝ) * gsMu (intToReal a) j i| ≤ M i}
  obtain ⟨hCfin, hCcard⟩ := card_tri_le_prod r (gsMu (intToReal a)) M hM_nn
  let Xset : Set (Fin n → ℤ) :=
    {x | x ∈ Submodule.span ℤ (Set.range a) ∧ normSq (vecIntToReal x) ≤ R ^ 2}
  let φ : (Fin r → ℤ) → (Fin n → ℤ) := fun c => ∑ i : Fin r, c i • a i
  have hX_sub : Xset ⊆ φ '' Cset := by
    intro x hx
    rcases hx with ⟨hx_span, hx_norm⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨c, hc⟩ := hx_span
    refine ⟨c, ?_, hc⟩
    intro i
    have hreal : vecIntToReal x = ∑ k : Fin r, (c k : ℝ) • intToReal a k := by
      rw [← hc]
      ext t
      simp [vecIntToReal, intToReal, Finset.sum_apply, zsmul_eq_mul]
    rw [hreal, normSq_linearComb_eq hlll.1 (fun k => (c k : ℝ))] at hx_norm
    have hterm : ((c i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
        (c j : ℝ) * gsMu (intToReal a) j i) ^ 2 * normSq (gsVec (intToReal a) i) ≤ R ^ 2 :=
      le_trans (Finset.single_le_sum
        (f := fun k : Fin r => ((c k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => k < j),
          (c j : ℝ) * gsMu (intToReal a) j k) ^ 2 * normSq (gsVec (intToReal a) k))
        (fun k _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _))
        (Finset.mem_univ i)) hx_norm
    have hpos_i : 0 < normSq (gsVec (intToReal a) i) := normSq_gsVec_pos hlll.1 i
    have hsqrt_pos : 0 < Real.sqrt (normSq (gsVec (intToReal a) i)) := Real.sqrt_pos.mpr hpos_i
    have hdiv : ((c i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
        (c j : ℝ) * gsMu (intToReal a) j i) ^ 2 ≤ (M i) ^ 2 := by
      dsimp only [M]
      rw [div_pow, Real.sq_sqrt hpos_i.le, le_div_iff₀ hpos_i]
      exact hterm
    exact abs_le_of_sq_le_sq hdiv (hM_nn i)
  have hXfin : Xset.Finite := (hCfin.image φ).subset hX_sub
  refine ⟨hgs_bound, hvec_bound, hXfin, ?_⟩
  have hX_le : (Xset.ncard : ℝ) ≤ (Cset.ncard : ℝ) := by
    have h1 : Xset.ncard ≤ (φ '' Cset).ncard := Set.ncard_le_ncard hX_sub (hCfin.image φ)
    have h2 : (φ '' Cset).ncard ≤ Cset.ncard := Set.ncard_image_le hCfin
    exact_mod_cast le_trans h1 h2
  have hprod_bound :
      ∏ i : Fin r, (2 * M i + 1) ≤
        (2 + (2 : ℝ) ^ r) ^ r * R ^ r / Real.sqrt ((gramMatrix (intToReal a)).det) := by
    have hsqrt_le : ∀ i : Fin r, Real.sqrt (normSq (gsVec (intToReal a) i)) ≤ (2 : ℝ) ^ r * R := by
      intro i
      have h1 : normSq (gsVec (intToReal a) i) ≤ ((2 : ℝ) ^ r * R) ^ 2 := by
        have h2pow : (2 : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ 2 := by
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          nlinarith
        calc normSq (gsVec (intToReal a) i)
            ≤ (2 : ℝ) ^ r * R ^ 2 := hgs_bound i
          _ ≤ ((2 : ℝ) ^ r) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right h2pow (sq_nonneg R)
          _ = ((2 : ℝ) ^ r * R) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hterm_le : ∀ i : Fin r,
        2 * M i + 1 ≤ ((2 + (2 : ℝ) ^ r) * R) / Real.sqrt (normSq (gsVec (intToReal a) i)) := by
      intro i
      have hsqrt_pos : 0 < Real.sqrt (normSq (gsVec (intToReal a) i)) :=
        Real.sqrt_pos.mpr (normSq_gsVec_pos hlll.1 i)
      dsimp only [M]
      rw [le_div_iff₀ hsqrt_pos]
      have h1 := hsqrt_le i
      have h2 : (2 * (R / Real.sqrt (normSq (gsVec (intToReal a) i))) + 1) *
          Real.sqrt (normSq (gsVec (intToReal a) i)) =
          2 * R + Real.sqrt (normSq (gsVec (intToReal a) i)) := by
        field_simp [hsqrt_pos.ne']
      rw [h2]
      linarith
    have hprod_sqrt :
        ∏ i : Fin r, Real.sqrt (normSq (gsVec (intToReal a) i)) =
          Real.sqrt ((gramMatrix (intToReal a)).det) := by
      rw [det_gramMatrix_eq_prod_normSq hlll.1]
      exact (Real.sqrt_prod Finset.univ (fun i _ => normSq_nonneg _)).symm
    calc ∏ i : Fin r, (2 * M i + 1)
        ≤ ∏ i : Fin r, (((2 + (2 : ℝ) ^ r) * R) / Real.sqrt (normSq (gsVec (intToReal a) i))) :=
          Finset.prod_le_prod (fun i _ => by linarith [hM_nn i]) fun i _ => hterm_le i
      _ = (∏ _i : Fin r, ((2 + (2 : ℝ) ^ r) * R)) /
            ∏ i : Fin r, Real.sqrt (normSq (gsVec (intToReal a) i)) := Finset.prod_div_distrib _ _
      _ = (2 + (2 : ℝ) ^ r) ^ r * R ^ r / Real.sqrt ((gramMatrix (intToReal a)).det) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, hprod_sqrt]
  exact le_trans hX_le (le_trans hCcard hprod_bound)

/-! ### Section 4: Primitive Subspace Lattices and Rank Extraction -/

private def intLattice {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) : Submodule ℤ (Fin n → ℤ) where
  carrier := {x | vecIntToRat x ∈ W}
  add_mem' {x y} hx hy := by
    have h : vecIntToRat (x + y) = vecIntToRat x + vecIntToRat y := by
      ext j; simp [vecIntToRat]
    change vecIntToRat (x + y) ∈ W
    rw [h]
    exact W.add_mem hx hy
  zero_mem' := by
    have h : vecIntToRat (0 : Fin n → ℤ) = 0 := by ext j; simp [vecIntToRat]
    change vecIntToRat 0 ∈ W
    rw [h]
    exact W.zero_mem
  smul_mem' c {x} hx := by
    have h : vecIntToRat (c • x) = (c : ℚ) • vecIntToRat x := by
      ext j; simp [vecIntToRat]
    change vecIntToRat (c • x) ∈ W
    rw [h]
    exact W.smul_mem (c : ℚ) hx

private def rowSpace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range fun i : Fin n => vecIntToRat (B i))

private lemma finrank_rowSpace_lt_of_det_eq_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hdet : B.det = 0) : Module.finrank ℚ (rowSpace B) < n := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
  have hdetq : Bq.det = 0 := by
    dsimp only [Bq]
    rw [show (B.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) B.det from
      (RingHom.map_det (Int.castRingHom ℚ) B).symm, hdet, map_zero]
  have hdetT : Bqᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdetq
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hdep : ¬ LinearIndependent ℚ (fun i : Fin n => vecIntToRat (B i)) := by
    intro hind
    rw [Fintype.linearIndependent_iff] at hind
    apply hv_ne
    ext i
    exact hind v (by
      ext j
      have hj := congrFun hv_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, Bq,
        Matrix.map_apply, Int.coe_castRingHom] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecIntToRat, Pi.zero_apply]
      simpa [mul_comm] using hj) i
  by_contra hge
  push Not at hge
  have hle : Module.finrank ℚ (rowSpace B) ≤ n := by
    have h1 := Submodule.finrank_le (rowSpace B)
    simpa [Module.finrank_fin_fun] using h1
  have heq : Module.finrank ℚ (rowSpace B) = n := le_antisymm hle hge
  have htop : rowSpace B = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [Module.finrank_fin_fun] using heq)
  have hlin : LinearIndependent ℚ (fun i : Fin n => vecIntToRat (B i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [← htop]; exact le_rfl) (by simp)
  exact hdep hlin

private lemma linearIndependent_real_of_rat {n r : ℕ} {a : Fin r → Fin n → ℤ}
    (ha : LinearIndependent ℚ (fun i => vecIntToRat (a i))) :
    LinearIndependent ℝ (intToReal a) := by
  let L : Matrix (Fin n) (Fin r) ℚ := Matrix.of fun j i => (a i j : ℚ)
  have hker : ∀ v : Fin r → ℚ, L.mulVec v = 0 → v = 0 := by
    intro v hv
    rw [Fintype.linearIndependent_iff] at ha
    ext i
    exact ha v (by
      ext j
      have hj := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecIntToRat, Pi.zero_apply]
      simpa [mul_comm] using hj) i
  -- Gram matrix Lᵀ * L over ℚ is positive definite hence has nonzero determinant
  have hG_det_ne : (Lᵀ * L).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum0 : ∑ j : Fin n, (L.mulVec v j) ^ 2 = 0 := by
      have hdot : dotProduct v ((Lᵀ * L).mulVec v) = 0 := by rw [hv_mul, dotProduct_zero]
      have hrew : dotProduct v ((Lᵀ * L).mulVec v) = dotProduct (L.mulVec v) (L.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hrew] at hdot
      simpa [dotProduct, sq] using hdot
    have hLv : L.mulVec v = 0 := by
      ext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (L.mulVec v k))).mp
        hsum0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    exact hv_ne (hker v hLv)
  -- Over ℝ, (Lᵀ * L) casts to gramMatrix (intToReal a)
  have hmap : (Lᵀ * L).map (Rat.castHom ℝ) = gramMatrix (intToReal a) := by
    ext i j
    simp [L, gramMatrix, dot, intToReal, Matrix.mul_apply, Matrix.transpose_apply]
  have hG_real_ne : (gramMatrix (intToReal a)).det ≠ 0 := by
    rw [← hmap, show ((Lᵀ * L).map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) (Lᵀ * L).det from
      (RingHom.map_det (Rat.castHom ℝ) (Lᵀ * L)).symm]
    exact (map_ne_zero (Rat.castHom ℝ)).mpr hG_det_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hG_mul : (gramMatrix (intToReal a)).mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply]
    have hdot : dot (intToReal a i) (∑ k : Fin r, c k • intToReal a k) = 0 := by
      rw [hc, dot_zero_right]
    rw [dot_sum_right] at hdot
    simpa [dot_smul_right, mul_comm] using hdot
  have hc0 : c = 0 := by
    by_contra hne
    exact hG_real_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hG_mul⟩)
  intro i
  exact congrFun hc0 i

private lemma linearIndependent_rat_of_int {n r : ℕ} {a : Fin r → Fin n → ℤ}
    (ha : LinearIndependent ℤ a) :
    LinearIndependent ℚ (fun i => vecIntToRat (a i)) := by
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro q hq
  let D : ℕ := ∏ i : Fin r, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let c : Fin r → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hc_cast : ∀ i : Fin r, (c i : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : (q i).den * (D / (q i).den) = D := Nat.mul_div_cancel' hdvd
    dsimp only [c]
    have hden_ne : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
    have hqeq : q i = ((q i).num : ℚ) / ((q i).den : ℚ) := (Rat.num_div_den (q i)).symm
    have hmulQ : ((q i).den : ℚ) * ((D / (q i).den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
    have hdiv : ((D / (q i).den : ℕ) : ℚ) = (D : ℚ) / ((q i).den : ℚ) :=
      eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hmulQ)
    rw [Int.cast_mul, Int.cast_natCast, hdiv]
    conv_rhs => rw [hqeq]
    ring
  have hc_sum : ∑ i : Fin r, c i • a i = 0 := by
    ext j
    have hj : (∑ i : Fin r, (c i : ℚ) * (a i j : ℚ)) = 0 := by
      have h1 : ∑ i : Fin r, (c i : ℚ) * (a i j : ℚ) =
          (D : ℚ) * ∑ i : Fin r, q i * (a i j : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hc_cast i, mul_assoc]
      have h2 := congrFun hq j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecIntToRat, Pi.zero_apply] at h2
      rw [h1, h2, mul_zero]
    have h3 : ((∑ i : Fin r, c i * a i j : ℤ) : ℚ) = 0 := by
      push_cast
      exact hj
    have h4 : ∑ i : Fin r, c i * a i j = 0 := by exact_mod_cast h3
    simpa [Finset.sum_apply, zsmul_eq_mul] using h4
  intro i
  have hci : c i = 0 := ha c hc_sum i
  have hDq : (D : ℚ) * q i = 0 := by rw [← hc_cast i, hci, Int.cast_zero]
  exact (mul_eq_zero.mp hDq).resolve_left hD_ne

private lemma exists_lll_basis_of_subspace {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) :
    ∃ a : Fin (Module.finrank ℚ W) → Fin n → ℤ,
      Submodule.span ℤ (Set.range a) = intLattice W ∧ IsLLL a := by
  let r := Module.finrank ℚ W
  let Λ : Submodule ℤ (Fin n → ℤ) := intLattice W
  have hfree : Module.Free ℤ Λ := inferInstance
  have hfin : Module.Finite ℤ Λ := inferInstance
  let r' := Module.finrank ℤ Λ
  let e : Module.Basis (Fin r') ℤ Λ := Module.finBasis ℤ Λ
  let a₀ : Fin r' → Fin n → ℤ := fun i => (e i).1
  have ha₀_int : LinearIndependent ℤ a₀ := by
    have h1 := e.linearIndependent
    exact h1.map' Λ.subtype (Submodule.ker_subtype Λ)
  have ha₀_rat : LinearIndependent ℚ (fun i => vecIntToRat (a₀ i)) :=
    linearIndependent_rat_of_int ha₀_int
  have hr'_le : r' ≤ r := by
    let f : Fin r' → W := fun i => ⟨vecIntToRat (a₀ i), (e i).2⟩
    have hf : LinearIndependent ℚ f := by
      refine LinearIndependent.of_comp W.subtype ?_
      exact ha₀_rat
    simpa [r] using hf.fintype_card_le_finrank
  have hr_le : r ≤ r' := by
    let bW : Module.Basis (Fin r) ℚ W := Module.finBasis ℚ W
    have hscale : ∀ i : Fin r, ∃ d : ℕ, 0 < d ∧ ∃ x : Fin n → ℤ,
        vecIntToRat x = (d : ℚ) • (bW i).1 := by
      intro i
      let D : ℕ := ∏ j : Fin n, ((bW i).1 j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => ((bW i).1 j).den_pos
      refine ⟨D, hD_pos, fun j => ((bW i).1 j).num * ((D / ((bW i).1 j).den : ℕ) : ℤ), ?_⟩
      ext j
      simp only [vecIntToRat, Pi.smul_apply, smul_eq_mul]
      have hdvd : ((bW i).1 j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hmulQ : (((bW i).1 j).den : ℚ) * ((D / ((bW i).1 j).den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hden_ne : (((bW i).1 j).den : ℚ) ≠ 0 := by exact_mod_cast ((bW i).1 j).den_pos.ne'
      have hqeq : (bW i).1 j = (((bW i).1 j).num : ℚ) / (((bW i).1 j).den : ℚ) :=
        (Rat.num_div_den _).symm
      have hdiv : ((D / ((bW i).1 j).den : ℕ) : ℚ) = (D : ℚ) / (((bW i).1 j).den : ℚ) :=
        eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hmulQ)
      rw [Int.cast_mul, Int.cast_natCast, hdiv]
      conv_rhs => rw [hqeq]
      ring
    choose d hd x hx using hscale
    let y : Fin r → Λ := fun i => ⟨x i, by
      show vecIntToRat (x i) ∈ W
      rw [hx i]
      exact W.smul_mem (d i : ℚ) (bW i).2⟩
    have hy_ind : LinearIndependent ℤ y := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcW : ∑ i : Fin r, ((c i : ℚ) * (d i : ℚ)) • bW i = 0 := by
        apply Subtype.ext
        have hc_val : (∑ i : Fin r, c i • x i) = 0 := by
          have := congrArg Subtype.val hc
          simpa [y] using this
        ext j
        have hj : (∑ i : Fin r, (c i : ℚ) * (x i j : ℚ)) = 0 := by
          have h0 : ∑ i : Fin r, c i * x i j = 0 := by
            have := congrFun hc_val j
            simpa [Finset.sum_apply, zsmul_eq_mul] using this
          exact_mod_cast h0
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        calc ∑ i : Fin r, (c i : ℚ) * (d i : ℚ) * (bW i).1 j
            = ∑ i : Fin r, (c i : ℚ) * ((d i : ℚ) * (bW i).1 j) := by
              refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
          _ = ∑ i : Fin r, (c i : ℚ) * (x i j : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hxj := congrFun (hx i) j
              simpa [vecIntToRat] using congrArg ((c i : ℚ) * ·) hxj.symm
          _ = 0 := hj
      have hbW_ind := Fintype.linearIndependent_iff.mp bW.linearIndependent
      intro i
      have hcd : (c i : ℚ) * (d i : ℚ) = 0 := hbW_ind _ hcW i
      have hd_ne : (d i : ℚ) ≠ 0 := by exact_mod_cast (hd i).ne'
      have hcq : (c i : ℚ) = 0 := (mul_eq_zero.mp hcd).resolve_right hd_ne
      exact_mod_cast hcq
    simpa [r'] using hy_ind.fintype_card_le_finrank
  have hr_eq : r' = r := le_antisymm hr'_le hr_le
  let a₁ : Fin r → Fin n → ℤ := fun i => a₀ (Fin.cast hr_eq.symm i)
  have ha₁_span : Submodule.span ℤ (Set.range a₁) = Λ := by
    have hrange : Set.range a₁ = Set.range a₀ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr_eq.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr_eq i, by simp [a₁]⟩
    rw [hrange]
    have htop := e.span_eq
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (e i).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : Λ) ∈ Submodule.span ℤ (Set.range e) := by rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      have := congrArg Subtype.val hc
      simpa [a₀] using this
  have ha₁_real : LinearIndependent ℝ (intToReal a₁) :=
    linearIndependent_real_of_rat (ha₀_rat.comp _ (Fin.cast_injective _))
  obtain ⟨a, hspan, hlll⟩ := exists_lll_basis a₁ ha₁_real
  exact ⟨a, hspan.trans ha₁_span, hlll⟩

private lemma span_rat_eq_of_intLattice {n r : ℕ} {W : Submodule ℚ (Fin n → ℚ)}
    (hr : Module.finrank ℚ W = r) {a : Fin r → Fin n → ℤ}
    (hspan : Submodule.span ℤ (Set.range a) = intLattice W)
    (ha_real : LinearIndependent ℝ (intToReal a)) :
    Submodule.span ℚ (Set.range fun i => vecIntToRat (a i)) = W := by
  have hle : Submodule.span ℚ (Set.range fun i => vecIntToRat (a i)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : a i ∈ intLattice W := by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact hi
  have ha_rat : LinearIndependent ℚ (fun i => vecIntToRat (a i)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have hreal : ∑ i : Fin r, (q i : ℝ) • intToReal a i = 0 := by
      ext j
      have hj := congrFun hq j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecIntToRat, Pi.zero_apply] at hj
      have hjR : ((∑ i : Fin r, q i * (a i j : ℚ) : ℚ) : ℝ) = 0 := by rw [hj, Rat.cast_zero]
      simpa [Finset.sum_apply, intToReal] using hjR
    have h0 := Fintype.linearIndependent_iff.mp ha_real (fun i => (q i : ℝ)) hreal
    intro i
    exact_mod_cast h0 i
  have hfin_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range fun i => vecIntToRat (a i))) =
      Module.finrank ℚ W := by
    rw [finrank_span_eq_card ha_rat, Fintype.card_fin, hr]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

private lemma exists_last_coord_ne_zero {n r : ℕ} (hr : 0 < r)
    (B : Matrix (Fin n) (Fin n) ℤ) (hW : Module.finrank ℚ (rowSpace B) = r)
    {T : ℝ} (hT : 0 ≤ T) (hB : ∀ i j, |(B i j : ℝ)| ≤ T)
    {a : Fin r → Fin n → ℤ} (hspan : Submodule.span ℤ (Set.range a) = intLattice (rowSpace B))
    (_ha_real : LinearIndependent ℝ (intToReal a)) :
    ∃ c : Fin r → ℤ, c ⟨r - 1, by omega⟩ ≠ 0 ∧
      normSq (∑ i : Fin r, (c i : ℝ) • intToReal a i) ≤ (n : ℝ) * T ^ 2 := by
  by_contra h
  push Not at h
  have hrow_in_init : ∀ i : Fin n,
      vecIntToRat (B i) ∈ Submodule.span ℚ (Set.image (fun k => vecIntToRat (a k))
        {k : Fin r | k.1 < r - 1}) := by
    intro i
    have hBi_lat : B i ∈ intLattice (rowSpace B) := Submodule.subset_span ⟨i, rfl⟩
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hBi_lat
    obtain ⟨c, hc⟩ := hBi_lat
    have hnorm : normSq (∑ k : Fin r, (c k : ℝ) • intToReal a k) ≤ (n : ℝ) * T ^ 2 := by
      have hreal : ∑ k : Fin r, (c k : ℝ) • intToReal a k = vecIntToReal (B i) := by
        rw [← hc]
        ext j
        simp [vecIntToReal, intToReal, Finset.sum_apply, zsmul_eq_mul]
      rw [hreal]
      exact normSq_le_of_abs_le _ hT (fun j => hB i j)
    have hclast : c ⟨r - 1, by omega⟩ = 0 := by
      by_contra hne
      exact not_le_of_gt (h c hne) hnorm
    have hBi_eq : vecIntToRat (B i) = ∑ k : Fin r, (c k : ℚ) • vecIntToRat (a k) := by
      rw [← hc]
      ext j
      simp [vecIntToRat, Finset.sum_apply, zsmul_eq_mul]
    rw [hBi_eq]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k.1 < r - 1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · have hkeq : k = ⟨r - 1, by omega⟩ := Fin.ext (show k.1 = r - 1 by have := k.2; omega)
      rw [hkeq, hclast, Int.cast_zero, zero_smul]
      exact Submodule.zero_mem _
  have hW_le : rowSpace B ≤ Submodule.span ℚ (Set.image (fun k => vecIntToRat (a k))
      {k : Fin r | k.1 < r - 1}) := by
    rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hrow_in_init i
  have hfin_le : Module.finrank ℚ (rowSpace B) ≤ r - 1 := by
    have h1 := Submodule.finrank_mono hW_le
    let f : Fin (r - 1) → Fin n → ℚ := fun k => vecIntToRat (a ⟨k.1, lt_of_lt_of_le k.2 (Nat.sub_le r 1)⟩)
    have himg : Set.image (fun k => vecIntToRat (a k)) {k : Fin r | k.1 < r - 1} = Set.range f := by
      ext y
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k.1, hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.sub_le r 1)⟩, k.2, rfl⟩
    rw [himg] at h1
    have hcard : (Set.range f).toFinset.card ≤ r - 1 := by
      calc (Set.range f).toFinset.card = (Finset.univ.image f).card := by
            congr 1; ext y; simp
        _ ≤ (Finset.univ : Finset (Fin (r - 1))).card := Finset.card_image_le
        _ = r - 1 := by simp
    have h3 : Module.finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ (Set.range f).toFinset.card := by
      simpa [Set.toFinset_card] using finrank_span_le_card (R := ℚ) (Set.range f)
    exact le_trans h1 (le_trans h3 hcard)
  omega

/-! ### Section 5: Rank `n - 1` Branch (Primitive Kernel Vector + `det G = normSq v`) -/

private lemma bezout_fin : ∀ (n : ℕ) (v : Fin n → ℤ),
    ∃ u : Fin n → ℤ, ∑ j : Fin n, u j * v j =
      ((Finset.univ.gcd fun j : Fin n => (v j).natAbs : ℕ) : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro v
    exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    intro v
    obtain ⟨u', hu'⟩ := ih (fun j : Fin n => v j.succ)
    let g : ℕ := Finset.univ.gcd fun j : Fin n => (v j.succ).natAbs
    let a : ℕ := (v 0).natAbs
    let α : ℤ := Nat.gcdA a g
    let β : ℤ := Nat.gcdB a g
    have hbez : (Nat.gcd a g : ℤ) = (a : ℤ) * α + (g : ℤ) * β := Nat.gcd_eq_gcd_ab a g
    let u0 : ℤ := if 0 ≤ v 0 then α else -α
    have hu0 : u0 * v 0 = (a : ℤ) * α := by
      dsimp only [u0, a]
      split_ifs with h
      · have hv0 : ((v 0).natAbs : ℤ) = v 0 := Int.natAbs_of_nonneg h
        rw [hv0, mul_comm]
      · have hv0 : ((v 0).natAbs : ℤ) = -v 0 := by omega
        rw [hv0]
        ring
    refine ⟨Fin.cons u0 (fun j => β * u' j), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hrest : ∑ j : Fin n, β * u' j * v j.succ = (g : ℤ) * β := by
      calc ∑ j : Fin n, β * u' j * v j.succ
          = β * ∑ j : Fin n, u' j * v j.succ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = β * (g : ℤ) := by rw [hu']
        _ = (g : ℤ) * β := mul_comm _ _
    rw [hu0, hrest, ← hbez]
    congr 1
    have hgcd : (Finset.univ.gcd fun j : Fin (n + 1) => (v j).natAbs) = Nat.gcd a g := by
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          insert 0 (Finset.univ.image Fin.succ) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        refine Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) j
      rw [huniv, Finset.gcd_insert, Finset.gcd_image]
      rfl
    exact hgcd.symm

private lemma det_abs_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    {T : ℝ} (_hT : 0 ≤ T) (hM : ∀ i j, |(M i j : ℝ)| ≤ T) :
    |(M.det : ℝ)| ≤ (Nat.factorial m : ℝ) * T ^ m := by
  have hdet : (M.det : ℝ) = ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, (M (σ i) i : ℝ) := by
    rw [Matrix.det_apply]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def]
  rw [hdet]
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, (M (σ i) i : ℝ)|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, (M (σ i) i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), T ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        calc ∏ i : Fin m, |(M (σ i) i : ℝ)|
            ≤ ∏ _i : Fin m, T :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hM (σ i) i
          _ = T ^ m := by simp
    _ = (Nat.factorial m : ℝ) * T ^ m := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma exists_primitive_kernel {n : ℕ} (hn : 3 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrank : Module.finrank ℚ (rowSpace B) = n - 1)
    {T : ℝ} (hT : 0 ≤ T) (hB : ∀ i j, |(B i j : ℝ)| ≤ T) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      (Finset.univ.gcd fun j : Fin n => (v j).natAbs) = 1 ∧
      (∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0) ∧
      (∀ j : Fin n, |(v j : ℝ)| ≤ (Nat.factorial (n - 1) : ℝ) * T ^ (n - 1)) := by
  classical
  -- Extract n - 1 linearly independent rows of B
  have hgen : ∃ s : Set (Fin n), LinearIndependent ℚ (fun i : s => vecIntToRat (B i.1)) ∧
      Submodule.span ℚ (Set.range fun i : s => vecIntToRat (B i.1)) = rowSpace B := by
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℚ (Set.range fun i : Fin n => vecIntToRat (B i))
    choose idx hidx using fun x : s => hs_sub x.2
    refine ⟨Set.range idx, ?_, ?_⟩
    · have hidx_inj : Function.Injective idx := by
        intro x y hxy
        apply Subtype.ext
        rw [← hidx x, ← hidx y, hxy]
      let e : s ≃ Set.range idx := Equiv.ofBijective (fun x => ⟨idx x, ⟨x, rfl⟩⟩)
        ⟨fun x y h => hidx_inj (congrArg Subtype.val h), fun ⟨i, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
      have hcomp : (fun i : Set.range idx => vecIntToRat (B i.1)) ∘ e = (fun x : s => x.1) := by
        ext x j
        exact congrFun (hidx x) j
      exact (linearIndependent_equiv' e hcomp).mp hs_ind
    · have hrange : (Set.range fun i : Set.range idx => vecIntToRat (B i.1)) = s := by
        ext y
        constructor
        · rintro ⟨⟨i, x, rfl⟩, rfl⟩
          rw [hidx x]
          exact x.2
        · intro hy
          exact ⟨⟨idx ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩, hidx ⟨y, hy⟩⟩
      rw [hrange]
      exact hs_span
  obtain ⟨s, hs_ind, hs_span⟩ := hgen
  have hs_card : Fintype.card s = n - 1 := by
    have h1 := finrank_span_eq_card hs_ind
    rw [hs_span, hrank] at h1
    exact h1.symm
  let eRow : Fin (n - 1) ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  let rowIdx : Fin (n - 1) → Fin n := fun i => (eRow i).1
  have hrow_ind : LinearIndependent ℚ (fun i : Fin (n - 1) => vecIntToRat (B (rowIdx i))) :=
    hs_ind.comp eRow eRow.injective
  have hrow_span : Submodule.span ℚ (Set.range fun i : Fin (n - 1) => vecIntToRat (B (rowIdx i))) =
      rowSpace B := by
    rw [← hs_span]
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨eRow i, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨eRow.symm x, by simp [rowIdx]⟩
  -- Define signed (n-1)x(n-1) minors vector w : Fin n → ℤ using Fin.succAbove
  let m : ℕ := n - 1
  have hm_succ : m + 1 = n := by omega
  let eN : Fin (m + 1) ≃ Fin n := finCongr hm_succ
  let M : Matrix (Fin m) (Fin (m + 1)) ℤ := Matrix.of fun i j => B (rowIdx i) (eN j)
  let w' : Fin (m + 1) → ℤ := fun j =>
    (-1 : ℤ) ^ (j : ℕ) * (M.submatrix id j.succAbove).det
  let w : Fin n → ℤ := fun j => w' (eN.symm j)
  -- Show w ≠ 0 because rows of M are linearly independent over ℚ, so columns span ℚ^m
  have hw_ne : w ≠ 0 := by
    -- The map ℚ^(m+1) → ℚ^m given by M_ℚ is surjective because its transpose is injective
    let Mq : Matrix (Fin m) (Fin (m + 1)) ℚ := M.map (Int.castRingHom ℚ)
    have hcol_span : Submodule.span ℚ (Set.range fun j : Fin (m + 1) => fun i : Fin m => Mq i j) = ⊤ := by
      by_contra hne_top
      have hlt : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : Fin (m + 1) =>
          fun i : Fin m => Mq i j)) < m := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
        simpa [Module.finrank_fin_fun] using h1
      -- Column space = range of mulVecLin Mq, so ker (mulVecLin Mqᵀ) ≠ ⊥
      have hker_ne : LinearMap.ker (Matrix.mulVecLin Mqᵀ) ≠ ⊥ := by
        have hrr := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mqᵀ)
        have hrange_eq : LinearMap.range (Matrix.mulVecLin Mqᵀ) =
            Submodule.span ℚ (Set.range fun i : Fin m => fun j : Fin (m + 1) => Mq i j) := by
          ext v
          simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨x, ?_⟩
            ext j
            simp [Matrix.mulVec, dotProduct, mul_comm]
          · rintro ⟨x, rfl⟩
            refine ⟨x, ?_⟩
            ext j
            simp [Matrix.mulVec, dotProduct, mul_comm]
        -- Instead, directly: rows of Mq are linearly independent => dim(range Mqᵀ) = m => rank(Mq) = m
        -- Actually use finrank of range of mulVecLin Mq!
        have hdim_col : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin Mq)) < m := by
          have hr_eq : LinearMap.range (Matrix.mulVecLin Mq) =
              Submodule.span ℚ (Set.range fun j : Fin (m + 1) => fun i : Fin m => Mq i j) := by
            ext v
            simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
            constructor
            · rintro ⟨x, rfl⟩
              refine ⟨x, ?_⟩
              ext i
              simp [Matrix.mulVec, dotProduct, mul_comm]
            · rintro ⟨x, rfl⟩
              refine ⟨x, ?_⟩
              ext i
              simp [Matrix.mulVec, dotProduct, mul_comm]
          rw [hr_eq]
          exact hlt
        -- A proper subspace of ℚ^m has a nonzero orthogonal functional (dual), which lies in ker Mqᵀ!
        have hlt_top : LinearMap.range (Matrix.mulVecLin Mq) < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          rw [htop] at hdim_col
          simp at hdim_col
        obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_lt_top _ hlt_top
        let u : Fin m → ℚ := fun i => φ (Pi.single i 1)
        have hu_ne : u ≠ 0 := by
          intro hu0
          apply hφ_ne
          apply LinearMap.ext
          intro x
          have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℚ) := by
            ext j; simp [Pi.single_apply]
          rw [hx, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, show φ (Pi.single i 1) = u i from rfl, hu0, Pi.zero_apply, smul_zero]
        have hu_ker : Mqᵀ.mulVec u = 0 := by
          ext j
          have hcol : (fun i : Fin m => Mq i j) ∈ LinearMap.range (Matrix.mulVecLin Mq) :=
            ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
          have h0 : φ (fun i : Fin m => Mq i j) = 0 := hφ_zero hcol
          have hcol_eq : (fun i : Fin m => Mq i j) = ∑ i : Fin m, Mq i j • Pi.single i (1 : ℚ) := by
            ext k; simp [Pi.single_apply]
          rw [hcol_eq, map_sum] at h0
          simp only [map_smul, smul_eq_mul] at h0
          simpa [Matrix.mulVec, dotProduct, u, mul_comm] using h0
        intro hbot
        have hu_mem : u ∈ LinearMap.ker (Matrix.mulVecLin Mqᵀ) := hu_ker
        rw [hbot, Submodule.mem_bot] at hu_mem
        exact hu_ne hu_mem
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      rw [Fintype.linearIndependent_iff] at hrow_ind
      apply hu_ne
      ext i
      exact hrow_ind u (by
        ext j
        have hj := congrFun hu_ker (eN.symm j)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Mq, M, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, Equiv.apply_symm_apply,
          Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecIntToRat, Pi.zero_apply]
        simpa [mul_comm] using hj) i
    -- Pick a basis of ℚ^m from the m+1 columns; its complement is 1 index j₀
    obtain ⟨t, ht_sub, ht_span, ht_ind⟩ :=
      exists_linearIndependent ℚ (Set.range fun j : Fin (m + 1) => fun i : Fin m => Mq i j)
    have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
    let : Fintype t := ht_fin.fintype
    choose colIdx hcolIdx using fun x : t => ht_sub x.2
    have ht_card : Fintype.card t = m := by
      have h1 := finrank_span_eq_card ht_ind
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span, hcol_span] at h1
      simpa [Module.finrank_fin_fun] using h1.symm
    have hcolIdx_inj : Function.Injective colIdx := by
      intro x y hxy
      apply Subtype.ext
      rw [← hcolIdx x, ← hcolIdx y, hxy]
    let Scol : Finset (Fin (m + 1)) := Finset.univ.image colIdx
    have hScol_card : Scol.card = m := by
      rw [Finset.card_image_of_injective _ hcolIdx_inj, Finset.card_univ, ht_card]
    have hcompl_ne : (Finset.univ \ Scol).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub_u : Finset.univ ⊆ Scol := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub_u
      simp [hScol_card] at hle
    obtain ⟨j₀, hj₀⟩ := hcompl_ne
    have hj₀_not : j₀ ∉ Scol := (Finset.mem_sdiff.mp hj₀).2
    have hScol_eq : Scol = Finset.univ.erase j₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        exact Finset.mem_erase.mpr ⟨fun heq => hj₀_not (heq ▸ hj), Finset.mem_univ j⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin, hScol_card]
        omega
    -- Therefore the columns indexed by j₀.succAbove are linearly independent, so det ≠ 0
    have hsub_ind : LinearIndependent ℚ (fun k : Fin m => fun i : Fin m => (Mq.submatrix id j₀.succAbove) i k) := by
      have hmem_col : ∀ k : Fin m, j₀.succAbove k ∈ Scol := by
        intro k
        rw [hScol_eq]
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩
      let eCol : Fin m → t := fun k => Classical.choose (Finset.mem_image.mp (hmem_col k))
      have heCol_spec : ∀ k : Fin m, colIdx (eCol k) = j₀.succAbove k :=
        fun k => (Classical.choose_spec (Finset.mem_image.mp (hmem_col k))).2
      have heCol_inj : Function.Injective eCol := by
        intro k₁ k₂ h12
        exact Fin.succAbove_right_injective (by rw [← heCol_spec k₁, ← heCol_spec k₂, h12])
      have hfun_eq : (fun k : Fin m => fun i : Fin m => (Mq.submatrix id j₀.succAbove) i k) =
          (fun x : t => x.1) ∘ eCol := by
        ext k i
        simp only [Function.comp_apply, Matrix.submatrix_apply, id_eq]
        rw [← heCol_spec k]
        exact congrFun (hcolIdx (eCol k)) i
      rw [hfun_eq]
      exact ht_ind.comp eCol heCol_inj
    have hdet_ne : (M.submatrix id j₀.succAbove).det ≠ 0 := by
      intro h0
      have h0q : (Mq.submatrix id j₀.succAbove).det = 0 := by
        have hmap : (M.submatrix id j₀.succAbove).map (Int.castRingHom ℚ) =
            Mq.submatrix id j₀.succAbove := by ext i k; simp [Mq]
        rw [← hmap, show ((M.submatrix id j₀.succAbove).map (Int.castRingHom ℚ)).det =
            (Int.castRingHom ℚ) (M.submatrix id j₀.succAbove).det from
          (RingHom.map_det (Int.castRingHom ℚ) _).symm, h0, map_zero]
      obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0q
      rw [Fintype.linearIndependent_iff] at hsub_ind
      apply hc_ne
      ext k
      exact hsub_ind c (by
        ext i
        have hi := congrFun hc_mul i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simpa [mul_comm] using hi) k
    intro hw0
    have hwj₀ : w' j₀ = 0 := by
      have := congrFun hw0 (eN j₀)
      simpa [w] using this
    dsimp only [w'] at hwj₀
    have hsign_ne : (-1 : ℤ) ^ (j₀ : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
    exact hdet_ne ((mul_eq_zero.mp hwj₀).resolve_left hsign_ne)
  -- Show M *ᵥ w' = 0 via det_succ_row_zero on a matrix with a duplicated row
  have hMw : ∀ i : Fin m, ∑ j : Fin (m + 1), M i j * w' j = 0 := by
    intro i
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun r c => Fin.cases (M i c) (fun r' => M r' c) r
    have hAdet : A.det = 0 := by
      apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
      ext c
      simp [A]
    rw [Matrix.det_succ_row_zero] at hAdet
    have hsum_eq : ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det =
        ∑ j : Fin (m + 1), M i j * w' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : A.submatrix Fin.succ j.succAbove = M.submatrix id j.succAbove := by
        ext r c; simp [A]
      rw [hsub]
      simp only [A, Matrix.of_apply, Fin.cases_zero, w']
      ring
    rwa [hsum_eq] at hAdet
  have hBw : ∀ i : Fin n, ∑ j : Fin n, B i j * w j = 0 := by
    have hspan_orth : ∀ y ∈ rowSpace B, ∑ j : Fin n, y j * (w j : ℚ) = 0 := by
      rw [← hrow_span]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨k, rfl⟩
        have hk := hMw k
        have hsum_eN : ∑ j : Fin n, B (rowIdx k) j * w j = ∑ j : Fin (m + 1), M k j * w' j := by
          symm
          refine Finset.sum_bij (fun (j : Fin (m + 1)) _ => eN j) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eN.injective h)
            (fun j _ => ⟨eN.symm j, Finset.mem_univ _, eN.apply_symm_apply j⟩)
            (fun j _ => by simp [M, w])
        have hk0 : ∑ j : Fin n, B (rowIdx k) j * w j = 0 := hsum_eN.trans hk
        change ∑ j : Fin n, (B (rowIdx k) j : ℚ) * (w j : ℚ) = 0
        exact_mod_cast hk0
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul c x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    intro i
    have hq := hspan_orth (vecIntToRat (B i)) (Submodule.subset_span ⟨i, rfl⟩)
    change ∑ j : Fin n, (B i j : ℚ) * (w j : ℚ) = 0 at hq
    exact_mod_cast hq
  -- Bound |w j| ≤ (n - 1)! * T^(n - 1)
  have hw_bound : ∀ j : Fin n, |(w j : ℝ)| ≤ (Nat.factorial (n - 1) : ℝ) * T ^ (n - 1) := by
    intro j
    simp only [w, w', Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact det_abs_le_factorial_mul_pow _ hT fun r c => hB (rowIdx r) (eN ((eN.symm j).succAbove c))
  -- Divide w by g = gcd_j |w j| ≥ 1 to make v primitive
  let g : ℕ := Finset.univ.gcd fun j : Fin n => (w j).natAbs
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hw_ne
    ext j
    have hdvd : g ∣ (w j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
    rw [hg0, zero_dvd_iff] at hdvd
    exact Int.natAbs_eq_zero.mp hdvd
  let v : Fin n → ℤ := fun j => w j / (g : ℤ)
  have hv_mul : ∀ j : Fin n, (g : ℤ) * v j = w j := by
    intro j
    have hdvd : (g : ℤ) ∣ w j := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ j))
    exact Int.mul_ediv_cancel' hdvd
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw_ne
    ext j
    rw [← hv_mul j, hv0, Pi.zero_apply, mul_zero]
  have hv_prim : (Finset.univ.gcd fun j : Fin n => (v j).natAbs) = 1 := by
    let g' : ℕ := Finset.univ.gcd fun j : Fin n => (v j).natAbs
    have hg'_dvd : g * g' ∣ g := by
      refine Finset.dvd_gcd fun j _ => ?_
      have h1 : g' ∣ (v j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      have h2 : (w j).natAbs = g * (v j).natAbs := by
        rw [← hv_mul j, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h2]
      exact Nat.mul_dvd_mul_left g h1
    have hle : g * g' ≤ g := Nat.le_of_dvd hg_pos hg'_dvd
    have hg'_pos : 0 < g' := by
      by_contra h0
      have h0' : g' = 0 := by omega
      apply hv_ne
      ext j
      have hdvd : g' ∣ (v j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      rw [h0', zero_dvd_iff] at hdvd
      exact Int.natAbs_eq_zero.mp hdvd
    nlinarith
  have hBv : ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0 := by
    intro i
    have hmul : (g : ℤ) * ∑ j : Fin n, B i j * v j = 0 := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin n, (g : ℤ) * (B i j * v j)
          = ∑ j : Fin n, B i j * ((g : ℤ) * v j) := by
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, B i j * w j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hv_mul j]
        _ = 0 := hBw i
    have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    exact (mul_eq_zero.mp hmul).resolve_left hg_ne
  have hv_bound : ∀ j : Fin n, |(v j : ℝ)| ≤ (Nat.factorial (n - 1) : ℝ) * T ^ (n - 1) := by
    intro j
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have heq : |(w j : ℝ)| = (g : ℝ) * |(v j : ℝ)| := by
      have h1 : (w j : ℝ) = (g : ℝ) * (v j : ℝ) := by exact_mod_cast (hv_mul j).symm
      rw [h1, abs_mul, abs_of_pos (by exact_mod_cast hg_pos : (0 : ℝ) < g)]
    have hle : |(v j : ℝ)| ≤ |(w j : ℝ)| := by
      rw [heq]
      nlinarith [abs_nonneg (v j : ℝ)]
    exact le_trans hle (hw_bound j)
  exact ⟨v, hv_ne, hv_prim, hBv, hv_bound⟩

private lemma det_gramMatrix_orthLattice {n : ℕ} (hn : 1 ≤ n)
    {v u : Fin n → ℤ} (huv : ∑ j : Fin n, u j * v j = 1)
    {a : Fin (n - 1) → Fin n → ℤ} (ha : LinearIndependent ℝ (intToReal a))
    (hspan : Submodule.span ℤ (Set.range a) =
      ({x : Fin n → ℤ | ∑ j : Fin n, x j * v j = 0} : Set (Fin n → ℤ))) :
    (gramMatrix (intToReal a)).det = normSq (vecIntToReal v) := by
  let m : ℕ := n - 1
  have hm_succ : m + 1 = n := by omega
  let eN : Fin (m + 1) ≃ Fin n := finCongr hm_succ
  let b : Fin (m + 1) → Fin n → ℤ := fun i =>
    if h : i.1 < m then a ⟨i.1, h⟩ else u
  have hb_cast : ∀ i : Fin m, b (Fin.castSucc i) = a i := fun i => by
    simp [b, i.2]
  have hb_last : b (Fin.last m) = u := by
    simp [b]
  -- Rows of P span all of ℤ^n, so P is unimodular over ℤ
  have hb_span : ∀ z : Fin n → ℤ, ∃ c : Fin (m + 1) → ℤ, ∑ i : Fin (m + 1), c i • b i = z := by
    intro z
    let t : ℤ := ∑ j : Fin n, z j * v j
    have horth : z - t • u ∈ ({x : Fin n → ℤ | ∑ j : Fin n, x j * v j = 0} : Set (Fin n → ℤ)) := by
      show ∑ j : Fin n, (z j - t * u j) * v j = 0
      have h1 : ∑ j : Fin n, (z j - t * u j) * v j =
          (∑ j : Fin n, z j * v j) - t * ∑ j : Fin n, u j * v j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [h1, huv, mul_one]
      dsimp only [t]
      ring
    have hmem : z - t • u ∈ Submodule.span ℤ (Set.range a) :=
      (Set.ext_iff.mp hspan (z - t • u)).mpr horth
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c', hc'⟩ := hmem
    refine ⟨fun i => if h : i.1 < m then c' ⟨i.1, h⟩ else t, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hsum_cast : ∑ i : Fin m, (if h : (Fin.castSucc i).1 < m then c' ⟨(Fin.castSucc i).1, h⟩ else t) •
        b (Fin.castSucc i) = ∑ i : Fin m, c' i • a i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hb_cast i, i.2]
    rw [hsum_cast, hb_last, hc']
    simp [Fin.val_last]
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j => b i (eN j)
  choose coef hcoef using fun j : Fin (m + 1) => hb_span (Pi.single (eN j) 1)
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i k => coef i k
  have hQP : Q * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Q, P, Matrix.of_apply, Matrix.one_apply]
    have hj := congrFun (hcoef i) (eN j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hj
    rw [hj]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show eN j ≠ eN i from fun h => hij (eN.injective h).symm]
  have hdetP_sq : ((P.det : ℝ)) ^ 2 = 1 := by
    have hmul : Q.det * P.det = 1 := by
      rw [← Matrix.det_mul, hQP, Matrix.det_one]
    have hunit : IsUnit P.det := IsUnit.of_mul_eq_one_right Q.det hmul
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> simp [h1]
  -- Now (P_ℝ * P_ℝᵀ) = gramMatrix (intToReal b), so det (gramMatrix (intToReal b)) = 1
  have hG_b_det : (gramMatrix (intToReal b)).det = 1 := by
    have hPP : (P.map (Int.castRingHom ℝ)) * (P.map (Int.castRingHom ℝ))ᵀ =
        gramMatrix (intToReal b) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, P, Matrix.of_apply,
        Int.coe_castRingHom, gramMatrix, dot, intToReal]
      exact Equiv.sum_comp eN (fun t => (b i t : ℝ) * (b j t : ℝ))
    rw [← hPP, Matrix.det_mul, Matrix.det_transpose,
      show (P.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) P.det from
        (RingHom.map_det (Int.castRingHom ℝ) P).symm, ← sq]
    simpa using hdetP_sq
  -- Linear independence of intToReal b (since its Gram matrix has det = 1 ≠ 0)
  have hb_ind : LinearIndependent ℝ (intToReal b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (gramMatrix (intToReal b)).mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply]
      have hdot : dot (intToReal b i) (∑ k : Fin (m + 1), c k • intToReal b k) = 0 := by
        rw [hc, dot_zero_right]
      rw [dot_sum_right] at hdot
      simpa [dot_smul_right, mul_comm] using hdot
    have hc0 : c = 0 := by
      by_contra hne
      have h0 : (gramMatrix (intToReal b)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩
      linarith
    intro i
    exact congrFun hc0 i
  -- Compute det (gramMatrix (intToReal b)) via Gram–Schmidt:
  -- first m vectors are gsVec (intToReal a), last vector u* is orthogonal to all a i, hence parallel to v!
  rw [det_gramMatrix_eq_prod_normSq hb_ind, Fin.prod_univ_castSucc] at hG_b_det
  have hprefix_eq :
      ∏ i : Fin m, normSq (gsVec (intToReal b) (Fin.castSucc i)) = (gramMatrix (intToReal a)).det := by
    rw [det_gramMatrix_eq_prod_normSq ha]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hgs : gsVec (intToReal b) (Fin.castSucc i) = gsVec (intToReal a) i := by
      have haux : ∀ k : ℕ, (hk : k < m) →
          gsVecAux (intToReal b) k = gsVecAux (intToReal a) k := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          rw [gsVecAux, gsVecAux]
          have hkm1 : k < m + 1 := by omega
          rw [dif_pos hkm1, dif_pos hk]
          have hbk : intToReal b ⟨k, hkm1⟩ = intToReal a ⟨k, hk⟩ := by
            ext t
            simp only [intToReal, b, dif_pos hk]
          rw [hbk]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ih j.1 j.2 (lt_trans j.2 hk)]
      exact haux i.1 i.2
    rw [hgs]
  rw [hprefix_eq] at hG_b_det
  -- Show gsVec (intToReal b) (Fin.last m) = (1 / normSq (vecIntToReal v)) • vecIntToReal v
  have hv_ne : vecIntToReal v ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by
      ext j
      have hj := congrFun h0 j
      change (v j : ℝ) = 0 at hj
      change v j = 0
      exact_mod_cast hj
    rw [hv0] at huv
    simp at huv
  have hv_pos : 0 < normSq (vecIntToReal v) := (normSq_pos_iff _).mpr hv_ne
  let v_scaled : Fin n → ℝ := (1 / normSq (vecIntToReal v)) • vecIntToReal v
  have ha_orth_v : ∀ i : Fin m, dot (intToReal a i) (vecIntToReal v) = 0 := by
    intro i
    have hi : ∑ j : Fin n, a i j * v j = 0 :=
      (Set.ext_iff.mp hspan (a i)).mp (Submodule.subset_span ⟨i, rfl⟩)
    unfold dot intToReal vecIntToReal
    exact_mod_cast hi
  have hgs_orth_v : ∀ i : Fin m, dot (gsVec (intToReal a) i) (vecIntToReal v) = 0 := by
    intro i
    refine dot_eq_zero_of_mem_span ?_ (gsVec_mem_span_le (intToReal a) i.1 i.2)
    rintro _ ⟨j, _, rfl⟩
    exact ha_orth_v j
  have hlast_eq : gsVec (intToReal b) (Fin.last m) = v_scaled := by
    -- Both u - v_scaled and u - gsVec b (last m) lie in v^⊥ = span_ℝ(a) = span_ℝ(gsVec a)
    -- Wait: check directly that gsVec b (last m) - v_scaled is orthogonal to BOTH all gsVec a i AND v!
    let w : Fin n → ℝ := gsVec (intToReal b) (Fin.last m) - v_scaled
    have hw_orth_a : ∀ i : Fin m, dot w (intToReal a i) = 0 := by
      intro i
      have hbi : intToReal a i = intToReal b (Fin.castSucc i) := by
        ext t; simp [intToReal, b]
      have h1 : dot (gsVec (intToReal b) (Fin.last m)) (intToReal b (Fin.castSucc i)) = 0 := by
        rw [dot_comm]
        exact dot_vec_gsVec_of_lt hb_ind (Fin.castSucc_lt_last i)
      have h2 : dot v_scaled (intToReal a i) = 0 := by
        dsimp only [v_scaled]
        rw [dot_smul_left, dot_comm, ha_orth_v i, mul_zero]
      rw [dot_sub_left, hbi, h1, ← hbi, h2, sub_zero]
    have hw_orth_v : dot w (vecIntToReal v) = 0 := by
      dsimp only [w, v_scaled]
      rw [dot_sub_left, dot_smul_left]
      have h1 : dot (gsVec (intToReal b) (Fin.last m)) (vecIntToReal v) = 1 := by
        rw [gsVec_def_filter, dot_sub_left, dot_sum_left]
        have hbu : intToReal b (Fin.last m) = vecIntToReal u := by
          ext t; simp [intToReal, vecIntToReal, b]
        rw [hbu]
        have hdu : dot (vecIntToReal u) (vecIntToReal v) = 1 := by
          unfold dot vecIntToReal
          exact_mod_cast huv
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < Fin.last m),
            dot (gsMu (intToReal b) (Fin.last m) j • gsVec (intToReal b) j) (vecIntToReal v) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hlt : j < Fin.last m := (Finset.mem_filter.mp hj).2
          have hgs_eq : gsVec (intToReal b) j = gsVec (intToReal a) ⟨j.1, hlt⟩ := by
            have haux : ∀ k : ℕ, (hk : k < m) →
                gsVecAux (intToReal b) k = gsVecAux (intToReal a) k := by
              intro k
              induction k using Nat.strong_induction_on with
              | h k ih =>
                intro hk
                rw [gsVecAux, gsVecAux]
                have hkm1 : k < m + 1 := by omega
                rw [dif_pos hkm1, dif_pos hk]
                have hbk : intToReal b ⟨k, hkm1⟩ = intToReal a ⟨k, hk⟩ := by
                  ext t
                  simp only [intToReal, b, dif_pos hk]
                rw [hbk]
                congr 1
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [ih t.1 t.2 (lt_trans t.2 hk)]
            exact haux j.1 hlt
          rw [dot_smul_left, hgs_eq, hgs_orth_v, mul_zero]
        rw [hdu, hsum0, sub_zero]
      rw [h1]
      change 1 - (1 / normSq (vecIntToReal v)) * normSq (vecIntToReal v) = 0
      rw [one_div_mul_cancel hv_pos.ne', sub_self]
    -- Now w is orthogonal to all m vectors a i and to v; since {a 0, ..., a (m-1), v} spans ℝ^n, w = 0!
    -- Even simpler: every z ∈ ℝ^n satisfies z - ((z · v) / normSq v) • v ∈ span_ℝ(a) because a spans v^⊥!
    -- Wait: we ALREADY proved b spans ℝ^n (since b is an ℝ-basis of ℝ^n)!
    have hw_orth_u : dot w (vecIntToReal u) = dot w (gsVec (intToReal b) (Fin.last m)) := by
      have hbu : vecIntToReal u = intToReal b (Fin.last m) := by ext t; simp [intToReal, vecIntToReal, b]
      rw [hbu, vec_eq_gsVec_add (intToReal b) (Fin.last m), dot_add_right, dot_sum_right]
      have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < Fin.last m),
          dot w (gsMu (intToReal b) (Fin.last m) j • gsVec (intToReal b) j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < Fin.last m := (Finset.mem_filter.mp hj).2
        have hmem : gsVec (intToReal b) j ∈ Submodule.span ℝ (Set.range (intToReal a)) := by
          have hsub := gsVec_mem_span_le (intToReal b) j.1 j.2
          refine Submodule.span_mono ?_ hsub
          rintro _ ⟨t, ht, rfl⟩
          have htlt : t.1 < m := lt_of_le_of_lt ht hlt
          refine ⟨⟨t.1, htlt⟩, ?_⟩
          have hcast : intToReal b t = intToReal a ⟨t.1, htlt⟩ := by
            ext s
            simp only [intToReal, b, dif_pos htlt]
          exact hcast.symm
        rw [dot_smul_right, dot_comm w, dot_eq_zero_of_mem_span (by rintro _ ⟨i, rfl⟩; rw [dot_comm]; exact hw_orth_a i) hmem, mul_zero]
      rw [hsum0, add_zero]
    -- Since w = gsVec b (last m) - v_scaled and w ⊥ v, we have w ⊥ w ↔ w ⊥ gsVec b (last m) ↔ w ⊥ u!
    -- And since b = {a 0, ..., a (m-1), u} is an ℝ-basis of ℝ^n, w ∈ span_ℝ(b)!
    have hw_in_span_b : w ∈ Submodule.span ℝ (Set.range (intToReal b)) := by
      have htop : Submodule.span ℝ (Set.range (intToReal b)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hb_ind, Fintype.card_fin, Module.finrank_fin_fun, hm_succ])
      rw [htop]
      trivial
    -- Write w = ∑ c_i • a_i + c_u • u; dot with v gives c_u * 1 = 0 => c_u = 0 => w ∈ span_ℝ(a)!
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_in_span_b
    obtain ⟨c, hc⟩ := hw_in_span_b
    have hclast : c (Fin.last m) = 0 := by
      have hdotv : dot (∑ i : Fin (m + 1), c i • intToReal b i) (vecIntToReal v) = 0 := by
        rw [hc]; exact hw_orth_v
      rw [Fin.sum_univ_castSucc, dot_add_left, dot_sum_left] at hdotv
      have hsum0 : ∑ i : Fin m, dot (c (Fin.castSucc i) • intToReal b (Fin.castSucc i)) (vecIntToReal v) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hbi : intToReal b (Fin.castSucc i) = intToReal a i := by ext t; simp [intToReal, b]
        rw [dot_smul_left, hbi, ha_orth_v i, mul_zero]
      have hbu : intToReal b (Fin.last m) = vecIntToReal u := by ext t; simp [intToReal, vecIntToReal, b]
      have hdu : dot (vecIntToReal u) (vecIntToReal v) = 1 := by
        unfold dot vecIntToReal; exact_mod_cast huv
      rw [hsum0, zero_add, dot_smul_left, hbu, hdu, mul_one] at hdotv
      exact hdotv
    have hw_in_a : w ∈ Submodule.span ℝ (Set.range (intToReal a)) := by
      rw [← hc, Fin.sum_univ_castSucc, hclast, zero_smul, add_zero]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hbi : intToReal b (Fin.castSucc i) = intToReal a i := by ext t; simp [intToReal, b]
      rw [hbi]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hns0 : normSq w = 0 := by
      unfold normSq
      refine dot_eq_zero_of_mem_span ?_ hw_in_a
      rintro _ ⟨i, rfl⟩
      rw [dot_comm]
      exact hw_orth_a i
    exact sub_eq_zero.mp ((normSq_eq_zero_iff w).mp hns0)
  rw [hlast_eq] at hG_b_det
  have hns_vscaled : normSq v_scaled = 1 / normSq (vecIntToReal v) := by
    dsimp only [v_scaled]
    rw [normSq_smul]
    field_simp [hv_pos.ne']
  rw [hns_vscaled] at hG_b_det
  have hdet_eq : (gramMatrix (intToReal a)).det = normSq (vecIntToReal v) := by
    field_simp [hv_pos.ne'] at hG_b_det
    linarith
  exact hdet_eq

private lemma card_int_box_le (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    {v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ M}.Finite ∧
    ({v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ M}.ncard : ℝ) ≤ (2 * M + 1) ^ n := by
  let S1 : Set ℤ := {z : ℤ | |(z : ℝ) + 0| ≤ M}
  obtain ⟨hfin1, hcard1⟩ := card_int_abs_add_le 0 M hM
  let F : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => hfin1.toFinset
  have hsub : {v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ M} ⊆ (F : Set (Fin n → ℤ)) := by
    intro v hv
    simp only [F, Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    intro j
    simpa [S1] using hv j
  have hfin : {v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ M}.Finite :=
    (Finset.finite_toSet F).subset hsub
  refine ⟨hfin, ?_⟩
  have h1 : {v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ M}.ncard ≤ F.card := by
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet F)
    rwa [Set.ncard_coe_finset] at hle
  have hF : F.card = (S1.ncard) ^ n := by
    simp only [F, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Set.ncard_eq_toFinset_card _ hfin1]
  have hpow : ((S1.ncard : ℝ)) ^ n ≤ (2 * M + 1) ^ n :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard1 n
  calc ({v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ M}.ncard : ℝ)
      ≤ (F.card : ℝ) := by exact_mod_cast h1
    _ = ((S1.ncard : ℝ)) ^ n := by exact_mod_cast hF
    _ ≤ (2 * M + 1) ^ n := hpow

/-- Rank `n - 1` singular matrix bound: `O_n(T^(n^2 - n) * log T)`. -/
private lemma card_rank_pred_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Real.exp 1 + 1 ≤ T →
      ({B : Matrix (Fin n) (Fin n) ℤ |
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = n - 1}.ncard : ℝ) ≤
        C * (T ^ (n ^ 2 - n) * Real.log T) := by
  let L : ℝ := ((2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * (Real.sqrt n) ^ (n - 1)) ^ n
  let C_shell : ℝ := 5 ^ n * L
  let C_log : ℝ := 2 * (Nat.factorial (n - 1) : ℝ) + 2 * (n : ℝ) + 2
  refine ⟨C_shell * C_log, by positivity, fun T hT => ?_⟩
  have hT_pos : 0 < T := by linarith [Real.exp_pos 1]
  have hT_gt1 : 1 < T := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  let M : ℝ := (Nat.factorial (n - 1) : ℝ) * T ^ (n - 1)
  have hM_ge1 : 1 ≤ M := by
    have hf : (1 : ℝ) ≤ (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
    have hp : (1 : ℝ) ≤ T ^ (n - 1) := one_le_pow₀ hT_gt1.le
    nlinarith
  let K : ℕ := Nat.log 2 ⌊M⌋₊
  -- For each primitive v with 1 ≤ max_j |v j| ≤ M, let shell(v) = Nat.log 2 (max_j |v j|) ≤ K
  let S_pred : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {B | (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = n - 1}
  have hS_fin : S_pred.Finite :=
    (OMA.R_arxiv_2506_06463_R1.finite_box n T).subset fun _ h => h.1
  -- Define valid primitive kernel vectors at shell m ≤ K
  let V_shell (m : ℕ) : Set (Fin n → ℤ) :=
    {v | v ≠ 0 ∧ (Finset.univ.gcd fun j : Fin n => (v j).natAbs) = 1 ∧
      ((2 : ℝ) ^ m ≤ Real.sqrt (normSq (vecIntToReal v))) ∧
      (∀ j : Fin n, |(v j : ℝ)| ≤ (2 : ℝ) ^ (m + 1)) ∧
      (∃ B ∈ S_pred, ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0)}
  have hV_fin : ∀ m, (V_shell m).Finite := fun m =>
    (card_int_box_le n (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))).1.subset fun _ h => h.2.2.2.1
  have hV_card : ∀ m, ((V_shell m).ncard : ℝ) ≤ 5 ^ n * ((2 : ℝ) ^ m) ^ n := by
    intro m
    have hbox := card_int_box_le n (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
    have hle : (V_shell m).ncard ≤ {v : Fin n → ℤ | ∀ j : Fin n, |(v j : ℝ)| ≤ (2 : ℝ) ^ (m + 1)}.ncard :=
      Set.ncard_le_ncard (fun _ h => h.2.2.2.1) hbox.1
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (m + 1) + 1 ≤ 5 * (2 : ℝ) ^ m := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [pow_succ]
      linarith
    calc ((V_shell m).ncard : ℝ)
        ≤ (2 * (2 : ℝ) ^ (m + 1) + 1) ^ n := le_trans (by exact_mod_cast hle) hbox.2
      _ ≤ (5 * (2 : ℝ) ^ m) ^ n := pow_le_pow_left₀ (by positivity) h2 n
      _ = 5 ^ n * ((2 : ℝ) ^ m) ^ n := mul_pow _ _ _
  -- For each v ∈ V_shell m, count matrices B ∈ S_pred with B *ᵥ v = 0
  let B_of_v (v : Fin n → ℤ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {B | B ∈ S_pred ∧ ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0}
  have hBv_bound : ∀ m, ∀ v ∈ V_shell m,
      ((B_of_v v).ncard : ℝ) ≤ L * T ^ (n ^ 2 - n) / ((2 : ℝ) ^ m) ^ n := by
    intro m v hv
    obtain ⟨hv_ne, hv_prim, hv_norm_ge, _, B₀, hB₀_mem, hB₀_ker⟩ := hv
    obtain ⟨u, huv⟩ := bezout_fin n v
    rw [hv_prim] at huv
    simp only [Nat.cast_one] at huv
    -- W := rowSpace B₀ has dim n - 1 and W ⊆ v^⊥ (which has dim n - 1), so intLattice W = {x | x · v = 0}!
    let Wv : Submodule ℚ (Fin n → ℚ) :=
      { carrier := {y | ∑ j : Fin n, y j * (v j : ℚ) = 0}
        add_mem' := fun {x y} hx hy => by
          show ∑ j : Fin n, (x j + y j) * (v j : ℚ) = 0
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [hx, hy, add_zero]
        zero_mem' := by show ∑ j : Fin n, (0 : ℚ) * (v j : ℚ) = 0; simp
        smul_mem' := fun c {x} hx => by
          show ∑ j : Fin n, (c * x j) * (v j : ℚ) = 0
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [hx, mul_zero] }
    have hrow_le_Wv : rowSpace B₀ ≤ Wv := by
      rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show ∑ j : Fin n, (B₀ i j : ℚ) * (v j : ℚ) = 0
      exact_mod_cast hB₀_ker i
    have hWv_ne_top : Wv ≠ ⊤ := by
      intro htop
      have hu_mem : vecIntToRat u ∈ Wv := by rw [htop]; trivial
      have h0 : ∑ j : Fin n, (u j : ℚ) * (v j : ℚ) = 0 := hu_mem
      have h1 : ∑ j : Fin n, (u j : ℚ) * (v j : ℚ) = 1 := by exact_mod_cast huv
      linarith
    have hWv_dim : Module.finrank ℚ Wv = n - 1 := by
      have hlt : Module.finrank ℚ Wv < n := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hWv_ne_top)
        simpa [Module.finrank_fin_fun] using h1
      have hge : n - 1 ≤ Module.finrank ℚ Wv := by
        rw [← hB₀_mem.2]
        exact Submodule.finrank_mono hrow_le_Wv
      omega
    have hrow_eq_Wv : rowSpace B₀ = Wv :=
      Submodule.eq_of_le_of_finrank_eq hrow_le_Wv (by rw [hB₀_mem.2, hWv_dim])
    obtain ⟨a, ha_span, ha_lll⟩ := exists_lll_basis_of_subspace (rowSpace B₀)
    have ha_span' : Submodule.span ℤ (Set.range (fun i : Fin (n - 1) => a (Fin.cast hB₀_mem.2.symm i))) =
        intLattice (rowSpace B₀) := by
      rw [← ha_span]
      congr 1
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hB₀_mem.2.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hB₀_mem.2 i, by simp⟩
    let a' : Fin (n - 1) → Fin n → ℤ := fun i => a (Fin.cast hB₀_mem.2.symm i)
    have ha'_lll : IsLLL a' := by
      have hdim_eq : Module.finrank ℚ (rowSpace B₀) = n - 1 := hB₀_mem.2
      have hgs_eq : ∀ t : ℕ, (ht : t < n - 1) →
          gsVecAux (intToReal a') t = gsVecAux (intToReal a) t := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro ht
          rw [gsVecAux, gsVecAux]
          have ht' : t < Module.finrank ℚ (rowSpace B₀) := by omega
          rw [dif_pos ht, dif_pos ht']
          have ha_pt : intToReal a' ⟨t, ht⟩ = intToReal a ⟨t, ht'⟩ := rfl
          rw [ha_pt]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ih s.1 s.2 (lt_trans s.2 ht)]
      refine ⟨ha_lll.1.comp _ (Fin.cast_injective _), ?_, ?_⟩
      · intro i j hij
        have hmu_eq : gsMu (intToReal a') i j =
            gsMu (intToReal a) (Fin.cast hB₀_mem.2.symm i) (Fin.cast hB₀_mem.2.symm j) := by
          unfold gsMu gsVec
          rw [hgs_eq j.1 j.2]
          rfl
        rw [hmu_eq]
        exact ha_lll.2.1 _ _ hij
      · intro k hk
        have h1 : gsVec (intToReal a') ⟨k, by omega⟩ = gsVec (intToReal a) ⟨k, by omega⟩ :=
          hgs_eq k (by omega)
        have h2 : gsVec (intToReal a') ⟨k + 1, hk⟩ = gsVec (intToReal a) ⟨k + 1, by omega⟩ :=
          hgs_eq (k + 1) hk
        rw [h1, h2]
        exact ha_lll.2.2 k (by omega)
    have ha'_orth_set : Submodule.span ℤ (Set.range a') =
        ({x : Fin n → ℤ | ∑ j : Fin n, x j * v j = 0} : Set (Fin n → ℤ)) := by
      rw [ha_span', hrow_eq_Wv]
      ext x
      change (∑ j : Fin n, (x j : ℚ) * (v j : ℚ) = 0) ↔ ∑ j : Fin n, x j * v j = 0
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    have hdet_eq : (gramMatrix (intToReal a')).det = normSq (vecIntToReal v) :=
      det_gramMatrix_orthLattice (by omega) huv ha'_lll.1 ha'_orth_set
    have hlast := exists_last_coord_ne_zero (by omega : 0 < n - 1) B₀ hB₀_mem.2 hT_pos.le
      hB₀_mem.1 ha_span' ha'_lll.1
    let R : ℝ := Real.sqrt n * T
    have hR_pos : 0 < R := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hR_sq : R ^ 2 = (n : ℝ) * T ^ 2 := by
      dsimp only [R]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    obtain ⟨_, _, hXfin, hXcard⟩ := card_lll_ball_le ha'_lll (by omega) hR_pos (by
      simpa [hR_sq] using hlast)
    -- Every B ∈ B_of_v v has all n rows in Xset
    let Xset : Set (Fin n → ℤ) :=
      {x | x ∈ Submodule.span ℤ (Set.range a') ∧ normSq (vecIntToReal x) ≤ R ^ 2}
    have hB_in_rows : B_of_v v ⊆ {B : Matrix (Fin n) (Fin n) ℤ | ∀ i : Fin n, B i ∈ Xset} := by
      intro B hB i
      refine ⟨?_, ?_⟩
      · exact (Set.ext_iff.mp ha'_orth_set (B i)).mpr (hB.2 i)
      · rw [hR_sq]
        exact normSq_le_of_abs_le _ hT_pos.le (fun j => hB.1.1 i j)
    let Fmat : Finset (Matrix (Fin n) (Fin n) ℤ) :=
      (Fintype.piFinset fun _ : Fin n => hXfin.toFinset).image Matrix.of
    have hB_sub_F : B_of_v v ⊆ (Fmat : Set (Matrix (Fin n) (Fin n) ℤ)) := by
      intro B hB
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun i j => B i j, ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      exact hXfin.mem_toFinset.mpr (hB_in_rows hB i)
    have hB_le_F : (B_of_v v).ncard ≤ Fmat.card := by
      have h1 := Set.ncard_le_ncard hB_sub_F (Finset.finite_toSet Fmat)
      rwa [Set.ncard_coe_finset] at h1
    have hF_card : Fmat.card = (Xset.ncard) ^ n := by
      dsimp only [Fmat]
      rw [Finset.card_image_of_injective _ Matrix.of.injective, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Set.ncard_eq_toFinset_card _ hXfin]
    have hX_bound : (Xset.ncard : ℝ) ≤
        (2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * (Real.sqrt n) ^ (n - 1) * T ^ (n - 1) / (2 : ℝ) ^ m := by
      rw [hdet_eq] at hXcard
      have hdiv_le :
          (2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * R ^ (n - 1) / Real.sqrt (normSq (vecIntToReal v)) ≤
          (2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * R ^ (n - 1) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hv_norm_ge
      calc (Xset.ncard : ℝ)
          ≤ (2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * R ^ (n - 1) / (2 : ℝ) ^ m :=
            le_trans hXcard hdiv_le
        _ = (2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * (Real.sqrt n) ^ (n - 1) * T ^ (n - 1) / (2 : ℝ) ^ m := by
            dsimp only [R]; rw [mul_pow, mul_assoc]
    have hpow_exp : (n - 1) * n = n ^ 2 - n := by
      zify [show 1 ≤ n by omega, show n ≤ n ^ 2 by nlinarith]
      ring
    calc ((B_of_v v).ncard : ℝ)
        ≤ (Fmat.card : ℝ) := by exact_mod_cast hB_le_F
      _ = (Xset.ncard : ℝ) ^ n := by exact_mod_cast hF_card
      _ ≤ ((2 + (2 : ℝ) ^ (n - 1)) ^ (n - 1) * (Real.sqrt n) ^ (n - 1) * T ^ (n - 1) / (2 : ℝ) ^ m) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hX_bound n
      _ = L * T ^ (n ^ 2 - n) / ((2 : ℝ) ^ m) ^ n := by
          rw [div_pow, mul_pow, ← pow_mul, hpow_exp]
  -- Every B ∈ S_pred lies in B_of_v v for some m ≤ K and v ∈ V_shell m
  classical
  let F_all : Finset (Matrix (Fin n) (Fin n) ℤ) :=
    (Finset.range (K + 1)).biUnion fun m =>
      (hV_fin m).toFinset.biUnion fun v => hS_fin.toFinset
        |>.filter fun B => ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0
  have hS_sub_all : S_pred ⊆ (F_all : Set (Matrix (Fin n) (Fin n) ℤ)) := by
    intro B hB
    obtain ⟨v, hv_ne, hv_prim, hBv, hv_bound⟩ := exists_primitive_kernel hn B hB.2 hT_pos.le hB.1
    -- Pick coordinate j0 maximizing |v j|
    obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j => (v j).natAbs) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hvj0_pos : 0 < (v j0).natAbs := by
      by_contra h0
      apply hv_ne
      ext j
      have hle := hj0_max j (Finset.mem_univ j)
      have : (v j).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp this
    have hvj0_le_M : (v j0).natAbs ≤ ⌊M⌋₊ := by
      apply Nat.le_floor
      have hcast : ((v j0).natAbs : ℝ) = |(v j0 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]
      exact hv_bound j0
    let m : ℕ := Nat.log 2 (v j0).natAbs
    have hm_le_K : m ≤ K := Nat.log_mono_right hvj0_le_M
    have h2m_le : 2 ^ m ≤ (v j0).natAbs := Nat.pow_log_le_self 2 hvj0_pos.ne'
    have hlt_2m1 : (v j0).natAbs < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hv_shell : v ∈ V_shell m := by
      refine ⟨hv_ne, hv_prim, ?_, ?_, B, hB, hBv⟩
      · have h1 : ((2 : ℝ) ^ m) ^ 2 ≤ normSq (vecIntToReal v) := by
          have h2 : (2 : ℝ) ^ m ≤ |(v j0 : ℝ)| := by
            have hcast : ((v j0).natAbs : ℝ) = |(v j0 : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [← hcast]
            exact_mod_cast h2m_le
          calc ((2 : ℝ) ^ m) ^ 2
              ≤ |(v j0 : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
            _ = (vecIntToReal v j0) ^ 2 := by rw [sq_abs]; rfl
            _ ≤ normSq (vecIntToReal v) := sq_le_normSq _ j0
        exact Real.le_sqrt_of_sq_le h1
      · intro j
        have hle := hj0_max j (Finset.mem_univ j)
        have hcast : ((v j).natAbs : ℝ) = |(v j : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← hcast]
        exact_mod_cast (lt_of_le_of_lt hle hlt_2m1).le
    simp only [F_all, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨m, by omega, v, hv_shell, hB, hBv⟩
  have hS_le_F : (S_pred.ncard : ℝ) ≤ (F_all.card : ℝ) := by
    have h1 := Set.ncard_le_ncard hS_sub_all (Finset.finite_toSet F_all)
    rw [Set.ncard_coe_finset] at h1
    exact_mod_cast h1
  have hF_bound : (F_all.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (C_shell * T ^ (n ^ 2 - n)) := by
    have h1 : F_all.card ≤ ∑ m ∈ Finset.range (K + 1),
        ∑ v ∈ (hV_fin m).toFinset,
          (hS_fin.toFinset.filter fun B =>
            ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0).card := by
      refine le_trans Finset.card_biUnion_le ?_
      refine Finset.sum_le_sum fun m _ => Finset.card_biUnion_le
    have h2 : (F_all.card : ℝ) ≤ ∑ m ∈ Finset.range (K + 1), (C_shell * T ^ (n ^ 2 - n)) := by
      have h1R : (F_all.card : ℝ) ≤ ∑ m ∈ Finset.range (K + 1),
          ∑ v ∈ (hV_fin m).toFinset,
            ((hS_fin.toFinset.filter fun B =>
              ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0).card : ℝ) := by
        exact_mod_cast h1
      refine le_trans h1R ?_
      refine Finset.sum_le_sum fun m _ => ?_
      have hinner :
          ∑ v ∈ (hV_fin m).toFinset,
            ((hS_fin.toFinset.filter fun B =>
              ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0).card : ℝ) ≤
          ∑ _v ∈ (hV_fin m).toFinset, (L * T ^ (n ^ 2 - n) / ((2 : ℝ) ^ m) ^ n) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv_mem : v ∈ V_shell m := (hV_fin m).mem_toFinset.mp hv
        have heq_card :
            (hS_fin.toFinset.filter fun B =>
              ∀ i : Fin n, ∑ j : Fin n, B i j * v j = 0).card = (B_of_v v).ncard := by
          rw [Set.ncard_eq_toFinset_card _ (hS_fin.subset fun _ h => h.1)]
          congr 1
          ext B
          simp [B_of_v]
        rw [heq_card]
        exact hBv_bound m v hv_mem
      refine le_trans hinner ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hVc : ((hV_fin m).toFinset.card : ℝ) ≤ 5 ^ n * ((2 : ℝ) ^ m) ^ n := by
        rw [← Set.ncard_eq_toFinset_card _ (hV_fin m)]
        exact hV_card m
      calc ((hV_fin m).toFinset.card : ℝ) * (L * T ^ (n ^ 2 - n) / ((2 : ℝ) ^ m) ^ n)
          ≤ (5 ^ n * ((2 : ℝ) ^ m) ^ n) * (L * T ^ (n ^ 2 - n) / ((2 : ℝ) ^ m) ^ n) :=
            mul_le_mul_of_nonneg_right hVc (by positivity)
        _ = C_shell * T ^ (n ^ 2 - n) := by
            have hne : ((2 : ℝ) ^ m) ^ n ≠ 0 := by positivity
            dsimp only [C_shell]
            field_simp [hne]
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h2
  -- Bound (K + 1 : ℝ) ≤ C_log * Real.log T
  have hK_bound : ((K + 1 : ℕ) : ℝ) ≤ C_log * Real.log T := by
    have h2K_le : (2 : ℝ) ^ K ≤ M := by
      have h1 : 2 ^ K ≤ ⌊M⌋₊ := Nat.pow_log_le_self 2 (by
        have : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM_ge1)
        omega)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have hKlog : (K : ℝ) * Real.log 2 ≤ Real.log M := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) h2K_le
      rwa [Real.log_pow] at h1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogM : Real.log M ≤ (Nat.factorial (n - 1) : ℝ) + (n : ℝ) * Real.log T := by
      dsimp only [M]
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos (n - 1)).ne') (pow_ne_zero _ hT_pos.ne'),
        Real.log_pow]
      have h1 : Real.log (Nat.factorial (n - 1) : ℝ) ≤ (Nat.factorial (n - 1) : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by exact_mod_cast Nat.factorial_pos (n - 1))) (by linarith)
      have h2 : ((n - 1 : ℕ) : ℝ) * Real.log T ≤ (n : ℝ) * Real.log T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by linarith)
      linarith
    have hK_le : (K : ℝ) ≤ 2 * Real.log M := by nlinarith
    push_cast
    dsimp only [C_log]
    have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc (S_pred.ncard : ℝ) ≤ (F_all.card : ℝ) := hS_le_F
    _ ≤ ((K + 1 : ℕ) : ℝ) * (C_shell * T ^ (n ^ 2 - n)) := hF_bound
    _ ≤ (C_log * Real.log T) * (C_shell * T ^ (n ^ 2 - n)) :=
        mul_le_mul_of_nonneg_right hK_bound (by positivity)
    _ = (C_shell * C_log) * (T ^ (n ^ 2 - n) * Real.log T) := by ring

/-! ### Section 6: Rank `1 ≤ r ≤ n - 2` Branch (LLL Norm-Bucket Cancellation) -/

private lemma card_rank_mid_le {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Real.exp 1 + 1 ≤ T →
      ({B : Matrix (Fin n) (Fin n) ℤ |
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = r}.ncard : ℝ) ≤
        C * (T ^ (n ^ 2 - n) * Real.log T) := by
  let L : ℝ := ((2 + (2 : ℝ) ^ r) ^ r * (Real.sqrt n) ^ r) ^ n
  let C_bkt : ℝ := 5 ^ (r * n) * (2 : ℝ) ^ (r ^ 2 * n) * L
  let C_k : ℝ := 2 * (r : ℝ) + (n : ℝ) + 4
  refine ⟨C_bkt * C_k ^ r, by positivity, fun T hT => ?_⟩
  have hT_pos : 0 < T := by linarith [Real.exp_pos 1]
  have hT_gt1 : 1 < T := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  let R : ℝ := Real.sqrt n * T
  have hR_pos : 0 < R := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hR_sq : R ^ 2 = (n : ℝ) * T ^ 2 := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  let S_r : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {B | (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = r}
  have hS_fin : S_r.Finite :=
    (OMA.R_arxiv_2506_06463_R1.finite_box n T).subset fun _ h => h.1
  let W_set : Set (Submodule ℚ (Fin n → ℚ)) := rowSpace '' S_r
  have hW_fin : W_set.Finite := hS_fin.image rowSpace
  -- Assign to each W ∈ W_set a canonical LLL-reduced ℤ-basis of intLattice W
  have hcanon : ∀ W : Submodule ℚ (Fin n → ℚ), Module.finrank ℚ W = r →
      ∃ a : Fin r → Fin n → ℤ, Submodule.span ℤ (Set.range a) = intLattice W ∧ IsLLL a := by
    intro W hWr
    obtain ⟨a, hspan, hlll⟩ := exists_lll_basis_of_subspace W
    let a' : Fin r → Fin n → ℤ := fun i => a (Fin.cast hWr.symm i)
    refine ⟨a', ?_, ?_⟩
    · rw [← hspan]
      congr 1; ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hWr.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hWr i, by simp [a']⟩
    · have hgs_eq : ∀ t : ℕ, (ht : t < r) →
          gsVecAux (intToReal a') t = gsVecAux (intToReal a) t := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro ht
          rw [gsVecAux, gsVecAux]
          have ht' : t < Module.finrank ℚ W := by omega
          rw [dif_pos ht, dif_pos ht']
          have ha_pt : intToReal a' ⟨t, ht⟩ = intToReal a ⟨t, ht'⟩ := rfl
          rw [ha_pt]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ih s.1 s.2 (lt_trans s.2 ht)]
      refine ⟨hlll.1.comp _ (Fin.cast_injective _), fun i j hij => ?_, fun k hk => ?_⟩
      · have hmu : gsMu (intToReal a') i j =
            gsMu (intToReal a) (Fin.cast hWr.symm i) (Fin.cast hWr.symm j) := by
          unfold gsMu gsVec; rw [hgs_eq j.1 j.2]; rfl
        rw [hmu]
        exact hlll.2.1 _ _ hij
      · have h1 : gsVec (intToReal a') ⟨k, by omega⟩ = gsVec (intToReal a) ⟨k, by omega⟩ :=
          hgs_eq k (by omega)
        have h2 : gsVec (intToReal a') ⟨k + 1, hk⟩ = gsVec (intToReal a) ⟨k + 1, by omega⟩ :=
          hgs_eq (k + 1) hk
        rw [h1, h2]
        exact hlll.2.2 k (by omega)
  classical
  let basisOf (W : Submodule ℚ (Fin n → ℚ)) : Fin r → Fin n → ℤ :=
    if h : Module.finrank ℚ W = r then Classical.choose (hcanon W h) else 0
  have hbasis_spec : ∀ W ∈ W_set,
      Submodule.span ℤ (Set.range (basisOf W)) = intLattice W ∧ IsLLL (basisOf W) := by
    rintro W ⟨B, hB, rfl⟩
    simp only [basisOf, hB.2, ↓reduceDIte]
    exact Classical.choose_spec (hcanon (rowSpace B) hB.2)
  have hbasis_inj : Set.InjOn basisOf W_set := by
    intro W₁ hW₁ W₂ hW₂ hEq
    rcases hW₁ with ⟨B₁, hB₁, rfl⟩
    rcases hW₂ with ⟨B₂, hB₂, rfl⟩
    have hs1 := hbasis_spec _ ⟨B₁, hB₁, rfl⟩
    have hs2 := hbasis_spec _ ⟨B₂, hB₂, rfl⟩
    have h1 := span_rat_eq_of_intLattice hB₁.2 hs1.1 hs1.2.1
    have h2 := span_rat_eq_of_intLattice hB₂.2 hs2.1 hs2.2.1
    rw [← h1, ← h2, hEq]
  let K : ℕ := Nat.log 4 ⌊(4 : ℝ) ^ r * R ^ 2⌋₊
  let bucketOf (W : Submodule ℚ (Fin n → ℚ)) : Fin r → ℕ :=
    fun i => Nat.log 4 (normSqInt (basisOf W i))
  -- For each W ∈ W_set, bucketOf W i ≤ K and 4^(k i) ≤ normSq (basisOf W i) < 4^(k i + 1)
  have hW_bucket : ∀ W ∈ W_set, ∀ i : Fin r,
      bucketOf W i ≤ K ∧
      (4 : ℝ) ^ (bucketOf W i) ≤ normSq (intToReal (basisOf W) i) ∧
      ∀ j : Fin n, |(basisOf W i j : ℝ)| ≤ (2 : ℝ) ^ (bucketOf W i + 1) := by
    rintro W ⟨B, hB, rfl⟩ i
    obtain ⟨hspan, hlll⟩ := hbasis_spec _ ⟨B, hB, rfl⟩
    have hlast := exists_last_coord_ne_zero (by omega) B hB.2 hT_pos.le hB.1 hspan hlll.1
    obtain ⟨_, hvec_bd, _, _⟩ := card_lll_ball_le hlll (by omega) hR_pos (by
      simpa [hR_sq] using hlast)
    have hne : basisOf (rowSpace B) i ≠ 0 := by
      intro h0
      have h0R : intToReal (basisOf (rowSpace B)) i = 0 := by ext t; simp [intToReal, h0]
      exact hlll.1.ne_zero i h0R
    have hpos : 0 < normSqInt (basisOf (rowSpace B) i) := normSqInt_pos hne
    have hle_floor : normSqInt (basisOf (rowSpace B) i) ≤ ⌊(4 : ℝ) ^ r * R ^ 2⌋₊ := by
      apply Nat.le_floor
      rw [← normSq_vecIntToReal]
      exact hvec_bd i
    refine ⟨Nat.log_mono_right hle_floor, ?_, ?_⟩
    · rw [show intToReal (basisOf (rowSpace B)) i = vecIntToReal (basisOf (rowSpace B) i) from rfl,
        normSq_vecIntToReal]
      exact_mod_cast Nat.pow_log_le_self 4 hpos.ne'
    · intro j
      have hlt : normSqInt (basisOf (rowSpace B) i) < 4 ^ (bucketOf (rowSpace B) i + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hsq : ((basisOf (rowSpace B) i j : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (bucketOf (rowSpace B) i + 1)) ^ 2 := by
        have h1 : ((basisOf (rowSpace B) i j : ℝ)) ^ 2 ≤ normSq (vecIntToReal (basisOf (rowSpace B) i)) :=
          sq_le_normSq (vecIntToReal (basisOf (rowSpace B) i)) j
        have h2 : (normSqInt (basisOf (rowSpace B) i) : ℝ) ≤ (4 : ℝ) ^ (bucketOf (rowSpace B) i + 1) := by
          exact_mod_cast hlt.le
        have h4eq : ((2 : ℝ) ^ (bucketOf (rowSpace B) i + 1)) ^ 2 = (4 : ℝ) ^ (bucketOf (rowSpace B) i + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [normSq_vecIntToReal] at h1
        linarith
      exact abs_le_of_sq_le_sq hsq (by positivity)
  -- For a fixed bucket k : Fin r → Fin (K + 1), bound count of W in bucket k AND matrices per W
  let W_of_k (k : Fin r → Fin (K + 1)) : Set (Submodule ℚ (Fin n → ℚ)) :=
    {W | W ∈ W_set ∧ ∀ i : Fin r, bucketOf W i = (k i).1}
  have hWk_card : ∀ k : Fin r → Fin (K + 1),
      ((W_of_k k).ncard : ℝ) ≤ 5 ^ (r * n) * ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n := by
    intro k
    let Box (i : Fin r) : Set (Fin n → ℤ) :=
      {v | ∀ j : Fin n, |(v j : ℝ)| ≤ (2 : ℝ) ^ ((k i).1 + 1)}
    have hBox : ∀ i : Fin r, (Box i).Finite ∧ ((Box i).ncard : ℝ) ≤ (5 * (2 : ℝ) ^ (k i).1) ^ n := by
      intro i
      obtain ⟨hf, hc⟩ := card_int_box_le n (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((k i).1 + 1))
      refine ⟨hf, le_trans hc ?_⟩
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k i).1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [pow_succ]
      linarith
    let Fbox : Finset (Fin r → Fin n → ℤ) := Fintype.piFinset fun i : Fin r => (hBox i).1.toFinset
    have himg_sub : basisOf '' W_of_k k ⊆ (Fbox : Set (Fin r → Fin n → ℤ)) := by
      rintro _ ⟨W, ⟨hW, hWk⟩, rfl⟩
      simp only [Fbox, Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      intro i
      have hbd := (hW_bucket W hW i).2.2
      rw [hWk i] at hbd
      exact hbd
    have hinj_k : Set.InjOn basisOf (W_of_k k) := hbasis_inj.mono fun _ h => h.1
    have h1 : (W_of_k k).ncard ≤ Fbox.card := by
      rw [← hinj_k.ncard_image]
      have hle := Set.ncard_le_ncard himg_sub (Finset.finite_toSet Fbox)
      rwa [Set.ncard_coe_finset] at hle
    have hF : (Fbox.card : ℝ) = ∏ i : Fin r, ((Box i).ncard : ℝ) := by
      simp only [Fbox, Fintype.card_piFinset]
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      exact congrArg (Nat.cast : ℕ → ℝ) (Set.ncard_eq_toFinset_card (Box i) (hBox i).1).symm
    calc ((W_of_k k).ncard : ℝ)
        ≤ (Fbox.card : ℝ) := by exact_mod_cast h1
      _ = ∏ i : Fin r, ((Box i).ncard : ℝ) := hF
      _ ≤ ∏ i : Fin r, (5 * (2 : ℝ) ^ (k i).1) ^ n :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => (hBox i).2
      _ = ∏ i : Fin r, (5 ^ n * ((2 : ℝ) ^ (k i).1) ^ n) := by
          refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      _ = 5 ^ (r * n) * ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm n r]
  -- For each W ∈ W_of_k k, count matrices B ∈ S_r with rowSpace B = W
  let B_of_W (W : Submodule ℚ (Fin n → ℚ)) : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {B | B ∈ S_r ∧ rowSpace B = W}
  have hBW_card : ∀ k : Fin r → Fin (K + 1), ∀ W ∈ W_of_k k,
      ((B_of_W W).ncard : ℝ) ≤
        (2 : ℝ) ^ (r ^ 2 * n) * L * T ^ (r * n) / ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n := by
    intro k W hW
    rcases hW with ⟨⟨B₀, hB₀, rfl⟩, hWk⟩
    obtain ⟨hspan, hlll⟩ := hbasis_spec _ ⟨B₀, hB₀, rfl⟩
    have hlast := exists_last_coord_ne_zero (by omega) B₀ hB₀.2 hT_pos.le hB₀.1 hspan hlll.1
    obtain ⟨_, _, hXfin, hXcard⟩ := card_lll_ball_le hlll (by omega) hR_pos (by
      simpa [hR_sq] using hlast)
    -- Lower bound √det(G(a)) using prod_normSq_le_pow_det
    have hdet_lb : (∏ i : Fin r, (2 : ℝ) ^ (k i).1) / (2 : ℝ) ^ (r ^ 2) ≤
        Real.sqrt ((gramMatrix (intToReal (basisOf (rowSpace B₀)))).det) := by
      have h1 : ∏ i : Fin r, (4 : ℝ) ^ (k i).1 ≤
          (2 : ℝ) ^ (r ^ 2) * (gramMatrix (intToReal (basisOf (rowSpace B₀)))).det := by
        calc ∏ i : Fin r, (4 : ℝ) ^ (k i).1
            ≤ ∏ i : Fin r, normSq (intToReal (basisOf (rowSpace B₀)) i) := by
              refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
              have hge := (hW_bucket _ ⟨B₀, hB₀, rfl⟩ i).2.1
              rwa [hWk i] at hge
          _ ≤ (2 : ℝ) ^ (r ^ 2) * (gramMatrix (intToReal (basisOf (rowSpace B₀)))).det :=
              prod_normSq_le_pow_det hlll
      have hsq_le : ((∏ i : Fin r, (2 : ℝ) ^ (k i).1) / (2 : ℝ) ^ (r ^ 2)) ^ 2 ≤
          (gramMatrix (intToReal (basisOf (rowSpace B₀)))).det := by
        rw [div_pow, ← Finset.prod_pow]
        have hprod4 : ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ 2 = ∏ i : Fin r, (4 : ℝ) ^ (k i).1 := by
          refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hprod4]
        have h2pow_ge : (2 : ℝ) ^ (r ^ 2) ≤ ((2 : ℝ) ^ (r ^ 2)) ^ 2 := by
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r ^ 2) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          nlinarith
        have hdet_nn : 0 ≤ (gramMatrix (intToReal (basisOf (rowSpace B₀)))).det := by
          rw [det_gramMatrix_eq_prod_normSq hlll.1]
          exact Finset.prod_nonneg fun i _ => normSq_nonneg _
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact Real.le_sqrt_of_sq_le hsq_le
    let Xset : Set (Fin n → ℤ) :=
      {x | x ∈ Submodule.span ℤ (Set.range (basisOf (rowSpace B₀))) ∧
        normSq (vecIntToReal x) ≤ R ^ 2}
    let Fmat : Finset (Matrix (Fin n) (Fin n) ℤ) :=
      (Fintype.piFinset fun _ : Fin n => hXfin.toFinset).image Matrix.of
    have hB_sub : B_of_W (rowSpace B₀) ⊆ (Fmat : Set (Matrix (Fin n) (Fin n) ℤ)) := by
      intro B hB
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun i j => B i j, ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [hXfin.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rw [hspan, ← hB.2]
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [hR_sq]
        exact normSq_le_of_abs_le _ hT_pos.le (fun j => hB.1.1 i j)
    have hB_le : (B_of_W (rowSpace B₀)).ncard ≤ Fmat.card := by
      have h1 := Set.ncard_le_ncard hB_sub (Finset.finite_toSet Fmat)
      rwa [Set.ncard_coe_finset] at h1
    have hF_card : Fmat.card = (Xset.ncard) ^ n := by
      dsimp only [Fmat]
      rw [Finset.card_image_of_injective _ Matrix.of.injective, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Set.ncard_eq_toFinset_card _ hXfin]
    have hX_bd : (Xset.ncard : ℝ) ≤
        (2 : ℝ) ^ (r ^ 2) * ((2 + (2 : ℝ) ^ r) ^ r * (Real.sqrt n) ^ r) * T ^ r /
          ∏ i : Fin r, (2 : ℝ) ^ (k i).1 := by
      have hdiv_pos : 0 < (∏ i : Fin r, (2 : ℝ) ^ (k i).1) / (2 : ℝ) ^ (r ^ 2) := by
        have hp : 0 < ∏ i : Fin r, (2 : ℝ) ^ (k i).1 := Finset.prod_pos fun i _ => by positivity
        positivity
      have hdiv_le := div_le_div_of_nonneg_left (by positivity : 0 ≤ (2 + (2 : ℝ) ^ r) ^ r * R ^ r)
        hdiv_pos hdet_lb
      calc (Xset.ncard : ℝ)
          ≤ (2 + (2 : ℝ) ^ r) ^ r * R ^ r / ((∏ i : Fin r, (2 : ℝ) ^ (k i).1) / (2 : ℝ) ^ (r ^ 2)) :=
            le_trans hXcard hdiv_le
        _ = (2 : ℝ) ^ (r ^ 2) * ((2 + (2 : ℝ) ^ r) ^ r * (Real.sqrt n) ^ r) * T ^ r /
              ∏ i : Fin r, (2 : ℝ) ^ (k i).1 := by
            dsimp only [R]; rw [mul_pow, div_div_eq_mul_div]; ring
    calc ((B_of_W (rowSpace B₀)).ncard : ℝ)
        ≤ (Fmat.card : ℝ) := by exact_mod_cast hB_le
      _ = (Xset.ncard : ℝ) ^ n := by exact_mod_cast hF_card
      _ ≤ ((2 : ℝ) ^ (r ^ 2) * ((2 + (2 : ℝ) ^ r) ^ r * (Real.sqrt n) ^ r) * T ^ r /
            ∏ i : Fin r, (2 : ℝ) ^ (k i).1) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hX_bd n
      _ = (2 : ℝ) ^ (r ^ 2 * n) * L * T ^ (r * n) / ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n := by
          rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Finset.prod_pow]
  -- Sum over all buckets k : Fin r → Fin (K + 1)
  let F_all : Finset (Matrix (Fin n) (Fin n) ℤ) :=
    (Finset.univ : Finset (Fin r → Fin (K + 1))).biUnion fun k =>
      (hW_fin.toFinset.filter (fun W => ∀ i, bucketOf W i = (k i).1))
        |>.biUnion fun W => hS_fin.toFinset.filter fun B => rowSpace B = W
  have hS_sub : S_r ⊆ (F_all : Set (Matrix (Fin n) (Fin n) ℤ)) := by
    intro B hB
    have hW_mem : rowSpace B ∈ W_set := ⟨B, hB, rfl⟩
    let k : Fin r → Fin (K + 1) := fun i => ⟨bucketOf (rowSpace B) i, by
      have := (hW_bucket (rowSpace B) hW_mem i).1; omega⟩
    simp only [F_all, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨k, rowSpace B, ⟨hW_mem, fun _ => rfl⟩, hB, rfl⟩
  have hS_le : (S_r.ncard : ℝ) ≤ (F_all.card : ℝ) := by
    have h1 := Set.ncard_le_ncard hS_sub (Finset.finite_toSet F_all)
    rw [Set.ncard_coe_finset] at h1
    exact_mod_cast h1
  have hF_bd : (F_all.card : ℝ) ≤ (((K + 1 : ℕ) : ℝ) ^ r) * (C_bkt * T ^ (r * n)) := by
    have h1 : F_all.card ≤ ∑ k : Fin r → Fin (K + 1),
        ∑ W ∈ hW_fin.toFinset.filter (fun W => ∀ i, bucketOf W i = (k i).1),
          (hS_fin.toFinset.filter fun B => rowSpace B = W).card := by
      refine le_trans Finset.card_biUnion_le ?_
      refine Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
    have h2 : (F_all.card : ℝ) ≤ ∑ _k : Fin r → Fin (K + 1), (C_bkt * T ^ (r * n)) := by
      have h1R : (F_all.card : ℝ) ≤ ∑ k : Fin r → Fin (K + 1),
          ∑ W ∈ hW_fin.toFinset.filter (fun W => ∀ i, bucketOf W i = (k i).1),
            ((hS_fin.toFinset.filter fun B => rowSpace B = W).card : ℝ) := by
        exact_mod_cast h1
      refine le_trans h1R ?_
      refine Finset.sum_le_sum fun k _ => ?_
      have hinner :
          ∑ W ∈ hW_fin.toFinset.filter (fun W => ∀ i, bucketOf W i = (k i).1),
            ((hS_fin.toFinset.filter fun B => rowSpace B = W).card : ℝ) ≤
          ∑ _W ∈ hW_fin.toFinset.filter (fun W => ∀ i, bucketOf W i = (k i).1),
            ((2 : ℝ) ^ (r ^ 2 * n) * L * T ^ (r * n) / ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n) := by
        refine Finset.sum_le_sum fun W hW => ?_
        have hW_k : W ∈ W_of_k k := by
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hW
          exact hW
        have heq_card : (hS_fin.toFinset.filter fun B => rowSpace B = W).card = (B_of_W W).ncard := by
          rw [Set.ncard_eq_toFinset_card _ (hS_fin.subset fun _ h => h.1)]
          congr 1; ext B; simp [B_of_W]
        rw [heq_card]
        exact hBW_card k W hW_k
      refine le_trans hinner ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hWc : ((hW_fin.toFinset.filter
          (fun W => ∀ i, bucketOf W i = (k i).1)).card : ℝ) ≤
          5 ^ (r * n) * ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n := by
        have heq_W : (hW_fin.toFinset.filter
            (fun W => ∀ i, bucketOf W i = (k i).1)).card = (W_of_k k).ncard := by
          rw [Set.ncard_eq_toFinset_card _ (hW_fin.subset fun _ h => h.1)]
          congr 1; ext W; simp [W_of_k]
        rw [heq_W]
        exact hWk_card k
      have hprod_ne : (∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n) ≠ 0 :=
        (Finset.prod_pos fun i _ => by positivity).ne'
      calc ((hW_fin.toFinset.filter
              (fun W => ∀ i, bucketOf W i = (k i).1)).card : ℝ) *
            ((2 : ℝ) ^ (r ^ 2 * n) * L * T ^ (r * n) / ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n)
          ≤ (5 ^ (r * n) * ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n) *
            ((2 : ℝ) ^ (r ^ 2 * n) * L * T ^ (r * n) / ∏ i : Fin r, ((2 : ℝ) ^ (k i).1) ^ n) :=
            mul_le_mul_of_nonneg_right hWc (by positivity)
        _ = C_bkt * T ^ (r * n) := by
            dsimp only [C_bkt]
            field_simp [hprod_ne]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] using h2
  -- Bound (K + 1 : ℝ) ≤ C_k * Real.log T and T^(r*n) * (log T)^r ≤ T^(n^2 - n) * log T
  have hK_bd : ((K + 1 : ℕ) : ℝ) ≤ C_k * Real.log T := by
    have hB_ge1 : 1 ≤ (4 : ℝ) ^ r * R ^ 2 := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
      have h2 : (1 : ℝ) ≤ R ^ 2 := by
        rw [hR_sq]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hT1 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ hT_gt1.le
        nlinarith
      nlinarith
    have h4K : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ r * R ^ 2 := by
      have h1 : 4 ^ K ≤ ⌊(4 : ℝ) ^ r * R ^ 2⌋₊ := Nat.pow_log_le_self 4 (by
        have : 1 ≤ ⌊(4 : ℝ) ^ r * R ^ 2⌋₊ := Nat.le_floor (by simpa using hB_ge1)
        omega)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have hKlog : (K : ℝ) * Real.log 4 ≤ Real.log ((4 : ℝ) ^ r * R ^ 2) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ K) h4K
      rwa [Real.log_pow] at h1
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have hlogB : Real.log ((4 : ℝ) ^ r * R ^ 2) ≤ (r : ℝ) * 2 + (n : ℝ) + 2 * Real.log T := by
      rw [hR_sq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by exact_mod_cast (by omega : 0 < n).ne') (pow_ne_zero 2 hT_pos.ne'),
        Real.log_pow, Real.log_pow]
      have hlog4_le : Real.log 4 ≤ 2 := by
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
        have hlog2_le : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < n))) (by linarith)
      have h1 : (r : ℝ) * Real.log 4 ≤ (r : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hlog4_le (Nat.cast_nonneg r)
      push_cast
      linarith
    have hK_le : (K : ℝ) ≤ (r : ℝ) * 2 + (n : ℝ) + 2 * Real.log T := by nlinarith
    push_cast
    dsimp only [C_k]
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r ≤ n)
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlog_absorb : T ^ (r * n) * (Real.log T) ^ r ≤ T ^ (n ^ 2 - n) * Real.log T := by
    have hpow_r : (Real.log T) ^ r = (Real.log T) ^ (r - 1) * Real.log T := by
      rw [← pow_succ, Nat.sub_add_cancel hr1]
    rw [hpow_r]
    have hlog_le_T : Real.log T ≤ T :=
      le_trans (Real.log_le_sub_one_of_pos hT_pos) (by linarith)
    have hpow_log : (Real.log T) ^ (r - 1) ≤ T ^ (r - 1) :=
      pow_le_pow_left₀ (by linarith) hlog_le_T (r - 1)
    have hexp_le : r * n + (r - 1) ≤ n ^ 2 - n := by
      have h1 : r * n ≤ (n - 2) * n := Nat.mul_le_mul_right n hr2
      zify [show 1 ≤ r by omega, show 2 ≤ n by omega, show n ≤ n ^ 2 by nlinarith] at h1 ⊢
      nlinarith
    calc T ^ (r * n) * ((Real.log T) ^ (r - 1) * Real.log T)
        ≤ T ^ (r * n) * (T ^ (r - 1) * Real.log T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_log (by linarith)) (by positivity)
      _ = T ^ (r * n + (r - 1)) * Real.log T := by rw [← mul_assoc, ← pow_add]
      _ ≤ T ^ (n ^ 2 - n) * Real.log T :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT_gt1.le hexp_le) (by linarith)
  calc (S_r.ncard : ℝ)
      ≤ (F_all.card : ℝ) := hS_le
    _ ≤ (((K + 1 : ℕ) : ℝ) ^ r) * (C_bkt * T ^ (r * n)) := hF_bd
    _ ≤ ((C_k * Real.log T) ^ r) * (C_bkt * T ^ (r * n)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_bd r) (by positivity)
    _ = (C_bkt * C_k ^ r) * (T ^ (r * n) * (Real.log T) ^ r) := by rw [mul_pow]; ring
    _ ≤ (C_bkt * C_k ^ r) * (T ^ (n ^ 2 - n) * Real.log T) :=
        mul_le_mul_of_nonneg_left hlog_absorb (by positivity)

/-! ### Section 7: Rank `0` and Final Assembly -/

private lemma card_rank_zero_le {n : ℕ} (_hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Real.exp 1 + 1 ≤ T →
      ({B : Matrix (Fin n) (Fin n) ℤ |
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = 0}.ncard : ℝ) ≤
        C * (T ^ (n ^ 2 - n) * Real.log T) := by
  refine ⟨1, one_pos, fun T hT => ?_⟩
  have hT_gt1 : 1 < T := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hsub : {B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = 0} ⊆ {0} := by
    intro B hB
    rw [Set.mem_singleton_iff]
    have hbot : rowSpace B = ⊥ := Submodule.finrank_eq_zero.mp hB.2
    ext i j
    have hi : vecIntToRat (B i) ∈ rowSpace B := Submodule.subset_span ⟨i, rfl⟩
    rw [hbot, Submodule.mem_bot] at hi
    have hj := congrFun hi j
    change (B i j : ℚ) = 0 at hj
    change B i j = 0
    exact_mod_cast hj
  have hle : ({B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = 0}.ncard : ℝ) ≤ 1 := by
    have h1 := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
    rw [Set.ncard_singleton] at h1
    exact_mod_cast h1
  have hpow : (1 : ℝ) ≤ T ^ (n ^ 2 - n) := one_le_pow₀ hT_gt1.le
  nlinarith

theorem solution : OMA.R_arxiv_2506_06463_R1_H2_R1.H1 := by
  intro n hn
  have hrank_bd : ∀ r : ℕ, r < n →
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Real.exp 1 + 1 ≤ T →
        ({B : Matrix (Fin n) (Fin n) ℤ |
          (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = r}.ncard : ℝ) ≤
          C * (T ^ (n ^ 2 - n) * Real.log T) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; exact card_rank_zero_le hn
    · by_cases hrp : r = n - 1
      · subst hrp; exact card_rank_pred_le hn
      · exact card_rank_mid_le hn (by omega) (by omega)
  choose Cr hCr_pos hCr_bd using hrank_bd
  let C : ℝ := ∑ r : Fin n, Cr r.1 r.2
  have hC_pos : 0 < C := by
    refine Finset.sum_pos (fun r _ => hCr_pos r.1 r.2) ?_
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨C, Real.exp 1 + 1, hC_pos, by linarith [Real.exp_pos 1], fun T hT => ?_⟩
  let S_sing : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {B | (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0}
  have hS_fin : S_sing.Finite :=
    (OMA.R_arxiv_2506_06463_R1.finite_box n T).subset fun _ h => h.1
  have hcard_eq : Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} = S_sing.ncard := Nat.card_coe_set_eq S_sing
  rw [hcard_eq]
  classical
  let Sr (r : Fin n) : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {B | (∀ i j, |(B i j : ℝ)| ≤ T) ∧ Module.finrank ℚ (rowSpace B) = r.1}
  have hSr_fin : ∀ r : Fin n, (Sr r).Finite := fun r =>
    (OMA.R_arxiv_2506_06463_R1.finite_box n T).subset fun _ h => h.1
  let F_all : Finset (Matrix (Fin n) (Fin n) ℤ) :=
    Finset.univ.biUnion fun r : Fin n => (hSr_fin r).toFinset
  have hsub : S_sing ⊆ (F_all : Set (Matrix (Fin n) (Fin n) ℤ)) := by
    intro B hB
    have hlt := finrank_rowSpace_lt_of_det_eq_zero B hB.2
    simp only [F_all, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset]
    exact ⟨⟨Module.finrank ℚ (rowSpace B), hlt⟩, hB.1, rfl⟩
  have hle_F : (S_sing.ncard : ℝ) ≤ (F_all.card : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet F_all)
    rw [Set.ncard_coe_finset] at h1
    exact_mod_cast h1
  have hF_le : (F_all.card : ℝ) ≤ ∑ r : Fin n, ((Sr r).ncard : ℝ) := by
    have h1 : F_all.card ≤ ∑ r : Fin n, (hSr_fin r).toFinset.card := Finset.card_biUnion_le
    have h1R : (F_all.card : ℝ) ≤ ∑ r : Fin n, ((hSr_fin r).toFinset.card : ℝ) := by
      exact_mod_cast h1
    refine le_trans h1R ?_
    refine le_of_eq (Finset.sum_congr rfl fun r _ => ?_)
    exact congrArg (Nat.cast : ℕ → ℝ) (Set.ncard_eq_toFinset_card (Sr r) (hSr_fin r)).symm
  calc (S_sing.ncard : ℝ)
      ≤ (F_all.card : ℝ) := hle_F
    _ ≤ ∑ r : Fin n, ((Sr r).ncard : ℝ) := hF_le
    _ ≤ ∑ r : Fin n, Cr r.1 r.2 * (T ^ (n ^ 2 - n) * Real.log T) :=
        Finset.sum_le_sum fun r _ => hCr_bd r.1 r.2 T hT
    _ = C * (T ^ (n ^ 2 - n) * Real.log T) := by
        rw [← Finset.sum_mul]

end KatznelsonUpper

theorem OMA.solution : OMA.R_arxiv_2506_06463_R1_H2_R1.H1 :=
  KatznelsonUpper.solution

