import OMAStatements.S_mo_513068

/-!
# Counterexample to the Branch-Projection Dichotomy for Dyadic Tree Bases

We refute `OMA.S_mo_513068.main` (MathOverflow 513068, posed by S Argyros) by constructing a real
Banach space `TreeSpace` with a normalized shrinking dyadic tree basis (uniform tree-region
projection constant `1`, separable dual, and hence no isomorphic copy of `ℓ¹`) and an isometric
Rademacher Hilbert subspace `Y ≅ ℓ²(ℕ)` such that:
1. For every branch `σ : ℕ → Bool`, the branch projection `P_σ` is strictly singular on `Y`
   (not bounded below on any closed infinite-dimensional subspace `W ≤ Y`).
2. For every closed infinite-dimensional subspace `Z ≤ Y`, there exists a branch `σ : ℕ → Bool`
   whose branch projection `P_σ` restricted to `Z` is not a compact operator.
-/

namespace MO513068

open Filter Finset BigOperators
open scoped Topology ENNReal

abbrev Node := OMA.S_mo_513068.Node

/-! ## Section 1: Dyadic tree block coding, quantized weights, and Rademacher signs -/

def blockOffset (k : ℕ) : ℕ :=
  ∑ i ∈ range k, (i + 3)

lemma blockOffset_succ (k : ℕ) : blockOffset (k + 1) = blockOffset k + (k + 3) :=
  sum_range_succ (fun i ↦ i + 3) k

def activeLen (k : ℕ) : ℕ :=
  blockOffset (k + 1)

lemma activeLen_eq (k : ℕ) : activeLen k = blockOffset k + (k + 3) :=
  blockOffset_succ k

lemma activeLen_pos (k : ℕ) : 0 < activeLen k := by
  rw [activeLen_eq]; omega

lemma activeLen_strictMono : StrictMono activeLen := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  dsimp [activeLen]
  rw [blockOffset_succ (k + 1)]
  omega

def prefixNode (σ : ℕ → Bool) (m : ℕ) : Node :=
  List.ofFn fun i : Fin m ↦ σ i

@[simp] lemma prefixNode_length (σ : ℕ → Bool) (m : ℕ) : (prefixNode σ m).length = m :=
  List.length_ofFn

def nodeBit (t : Node) (i : ℕ) : Bool :=
  t.getD i false

lemma nodeBit_prefixNode (σ : ℕ → Bool) {m i : ℕ} (hi : i < m) :
    nodeBit (prefixNode σ m) i = σ i := by
  simp [nodeBit, prefixNode, List.getD_eq_getElem?_getD, hi]

lemma prefixNode_eq_iff (σ τ : ℕ → Bool) (m : ℕ) :
    prefixNode σ m = prefixNode τ m ↔ ∀ i < m, σ i = τ i := by
  constructor
  · intro h i hi
    have h1 := nodeBit_prefixNode σ hi
    have h2 := nodeBit_prefixNode τ hi
    rw [h] at h1
    exact h1.symm.trans h2
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [prefixNode_length] at hi
    simp [prefixNode, h i hi]

lemma prefixNode_mem_branch_iff (σ τ : ℕ → Bool) (m : ℕ) :
    prefixNode σ m ∈ OMA.S_mo_513068.branch τ ↔ prefixNode σ m = prefixNode τ m := by
  constructor
  · rintro ⟨n, hn⟩
    have hlen : n = m := by
      have := congrArg List.length hn
      simpa [prefixNode] using this
    subst hlen
    exact hn.symm
  · intro h
    exact ⟨m, h.symm⟩

def firstTrue (f : ℕ → Bool) (off len : ℕ) : Option ℕ :=
  (List.range len).find? fun j ↦ f (off + j)

lemma firstTrue_congr {f g : ℕ → Bool} {off len : ℕ}
    (h : ∀ j < len, f (off + j) = g (off + j)) :
    firstTrue f off len = firstTrue g off len := by
  unfold firstTrue
  suffices ∀ l : List ℕ, (∀ j ∈ l, f (off + j) = g (off + j)) →
      (l.find? fun j ↦ f (off + j)) = (l.find? fun j ↦ g (off + j)) from
    this _ fun j hj ↦ h j (List.mem_range.mp hj)
  intro l hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, hl a List.mem_cons_self]
    cases g (off + a)
    · exact ih fun j hj ↦ hl j (List.mem_cons_of_mem a hj)
    · rfl

lemma firstTrue_eq_none_iff (f : ℕ → Bool) (off len : ℕ) :
    firstTrue f off len = none ↔ ∀ j < len, f (off + j) = false := by
  simp [firstTrue, List.find?_eq_none, List.mem_range]

lemma firstTrue_eq_some_of_min {f : ℕ → Bool} {off len j : ℕ}
    (hj : j < len) (ht : f (off + j) = true) (hmin : ∀ i < j, f (off + i) = false) :
    firstTrue f off len = some j := by
  rw [firstTrue, List.find?_eq_some_iff_append]
  refine ⟨ht, List.range j, (List.range (len - (j + 1))).map (· + (j + 1)), ?_, ?_⟩
  · have hsplit : len = j + 1 + (len - (j + 1)) := by omega
    conv_lhs => rw [hsplit]
    rw [List.range_add, List.range_succ]
    simp [List.append_assoc, add_comm]
  · intro i hi
    simpa using hmin i (List.mem_range.mp hi)

noncomputable def blockWeight (f : ℕ → Bool) (k : ℕ) : ℝ :=
  match firstTrue f (blockOffset k) (k + 2) with
  | none => 0
  | some j => ((2 : ℝ)⁻¹) ^ j

lemma blockWeight_nonneg (f : ℕ → Bool) (k : ℕ) : 0 ≤ blockWeight f k := by
  unfold blockWeight
  cases firstTrue f (blockOffset k) (k + 2) with
  | none => exact le_rfl
  | some j => positivity

lemma blockWeight_le_one (f : ℕ → Bool) (k : ℕ) : blockWeight f k ≤ 1 := by
  unfold blockWeight
  cases firstTrue f (blockOffset k) (k + 2) with
  | none => norm_num
  | some j => exact pow_le_one₀ (by positivity) (by norm_num)

lemma blockWeight_congr {f g : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k + 2, f (blockOffset k + j) = g (blockOffset k + j)) :
    blockWeight f k = blockWeight g k := by
  simp [blockWeight, firstTrue_congr h]

lemma blockWeight_nodeBit_prefix (σ : ℕ → Bool) (k : ℕ) :
    blockWeight (nodeBit (prefixNode σ (activeLen k))) k = blockWeight σ k := by
  apply blockWeight_congr
  intro j hj
  apply nodeBit_prefixNode
  rw [activeLen_eq]; omega

lemma blockWeight_pos_iff (f : ℕ → Bool) (k : ℕ) :
    0 < blockWeight f k ↔ ∃ j < k + 2, f (blockOffset k + j) = true := by
  unfold blockWeight
  cases h : firstTrue f (blockOffset k) (k + 2) with
  | none =>
    rw [firstTrue_eq_none_iff] at h
    simp only [lt_self_iff_false, false_iff, not_exists, not_and]
    intro j hj; simp [h j hj]
  | some j =>
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ j := by positivity
    simp only [hpos, true_iff]
    by_contra hno
    have hnone : firstTrue f (blockOffset k) (k + 2) = none := by
      rw [firstTrue_eq_none_iff]
      intro i hi
      cases hfi : f (blockOffset k + i)
      · rfl
      · exact absurd ⟨i, hi, hfi⟩ hno
    rw [h] at hnone
    cases hnone

lemma blockWeight_eq_zero_iff (f : ℕ → Bool) (k : ℕ) :
    blockWeight f k = 0 ↔ ∀ j < k + 2, f (blockOffset k + j) = false := by
  have hnn := blockWeight_nonneg f k
  constructor
  · intro hz j hj
    cases hfj : f (blockOffset k + j)
    · rfl
    · have := (blockWeight_pos_iff f k).mpr ⟨j, hj, hfj⟩
      linarith
  · intro hall
    by_contra hne
    have hpos : 0 < blockWeight f k := lt_of_le_of_ne hnn (Ne.symm hne)
    rcases (blockWeight_pos_iff f k).mp hpos with ⟨j, hj, hfj⟩
    rw [hall j hj] at hfj
    cases hfj

lemma blockWeight_of_unique_true {f : ℕ → Bool} {k j : ℕ} (hj : j < k + 2)
    (ht : f (blockOffset k + j) = true)
    (ho : ∀ i < k + 2, i ≠ j → f (blockOffset k + i) = false) :
    blockWeight f k = ((2 : ℝ)⁻¹) ^ j := by
  have hft : firstTrue f (blockOffset k) (k + 2) = some j :=
    firstTrue_eq_some_of_min hj ht fun i hi ↦ ho i (by omega) (by omega)
  simp [blockWeight, hft]

def blockSign (f : ℕ → Bool) (k : ℕ) : ℝ :=
  if f (blockOffset k + (k + 2)) then -1 else 1

lemma abs_blockSign (f : ℕ → Bool) (k : ℕ) : |blockSign f k| = 1 := by
  unfold blockSign; split_ifs <;> norm_num

lemma blockSign_sq (f : ℕ → Bool) (k : ℕ) : blockSign f k ^ 2 = 1 := by
  unfold blockSign; split_ifs <;> norm_num

lemma blockSign_nodeBit_prefix (σ : ℕ → Bool) (k : ℕ) :
    blockSign (nodeBit (prefixNode σ (activeLen k))) k = blockSign σ k := by
  unfold blockSign
  rw [nodeBit_prefixNode σ (by rw [activeLen_eq]; omega)]

def levelNodes (m : ℕ) : Finset Node :=
  (Finset.univ : Finset (Fin m → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩

@[simp] lemma mem_levelNodes (m : ℕ) (t : Node) : t ∈ levelNodes m ↔ t.length = m := by
  simp only [levelNodes, Finset.mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; exact List.length_ofFn
  · intro h
    subst h
    exact ⟨fun i ↦ t[i.1], List.ofFn_getElem⟩

noncomputable def activeNodes (k : ℕ) : Finset Node :=
  (levelNodes (activeLen k)).filter fun t ↦ 0 < blockWeight (nodeBit t) k

lemma mem_activeNodes (k : ℕ) (t : Node) :
    t ∈ activeNodes k ↔ t.length = activeLen k ∧ 0 < blockWeight (nodeBit t) k := by
  simp [activeNodes]

lemma two_pow_le_card_activeNodes (k : ℕ) : 2 ^ (k + 1) ≤ (activeNodes k).card := by
  let emb : (Fin (k + 1) → Bool) → Node := fun g ↦
    List.ofFn fun i : Fin (activeLen k) ↦
      if h : blockOffset k + 1 ≤ i.1 ∧ i.1 < blockOffset k + 1 + (k + 1) then
        g ⟨i.1 - (blockOffset k + 1), by omega⟩
      else decide (i.1 = blockOffset k)
  have hinj : Function.Injective emb := by
    intro g₁ g₂ h
    have hf := List.ofFn_injective h
    funext r
    have hi : blockOffset k + 1 + r.1 < activeLen k := by rw [activeLen_eq]; omega
    have hfr := congrFun hf ⟨blockOffset k + 1 + r.1, hi⟩
    have hcond : blockOffset k + 1 ≤ blockOffset k + 1 + r.1 ∧
        blockOffset k + 1 + r.1 < blockOffset k + 1 + (k + 1) := by omega
    simp only [dif_pos hcond] at hfr
    have hidx : (⟨blockOffset k + 1 + r.1 - (blockOffset k + 1), by omega⟩ : Fin (k + 1)) = r := by
      ext; dsimp; omega
    simpa [hidx] using hfr
  have hmem : ∀ g : Fin (k + 1) → Bool, emb g ∈ activeNodes k := by
    intro g
    rw [mem_activeNodes]
    refine ⟨List.length_ofFn, (blockWeight_pos_iff _ k).mpr ⟨0, by omega, ?_⟩⟩
    have hi : blockOffset k < activeLen k := by rw [activeLen_eq]; omega
    simp [emb, nodeBit, List.getD_eq_getElem?_getD, hi]
  calc 2 ^ (k + 1)
      = Fintype.card (Fin (k + 1) → Bool) := by simp
    _ = ((Finset.univ : Finset (Fin (k + 1) → Bool)).image emb).card := by
        rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ (activeNodes k).card :=
        card_le_card (image_subset_iff.mpr fun g _ ↦ hmem g)

lemma activeNodes_card_pos (k : ℕ) : 0 < (activeNodes k).card :=
  lt_of_lt_of_le (by positivity) (two_pow_le_card_activeNodes k)

lemma activeNodes_nonempty (k : ℕ) : (activeNodes k).Nonempty :=
  card_pos.mp (activeNodes_card_pos k)

lemma sum_inv_card_activeNodes_le (s : Finset ℕ) :
    ∑ k ∈ s, ((activeNodes k).card : ℝ)⁻¹ ≤ 1 := by
  have hterm : ∀ k : ℕ, ((activeNodes k).card : ℝ)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by
    intro k
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by exact_mod_cast two_pow_le_card_activeNodes k)
  have hgeom_eq : ∀ N : ℕ, ∑ k ∈ range N, ((2 : ℝ)⁻¹) ^ (k + 1) = 1 - ((2 : ℝ)⁻¹) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ m ihm => rw [sum_range_succ, ihm, pow_succ]; ring
  have hgeom : ∀ N : ℕ, ∑ k ∈ range N, ((2 : ℝ)⁻¹) ^ (k + 1) ≤ 1 := fun N ↦ by
    rw [hgeom_eq N]; linarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ N by positivity]
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ range N :=
    ⟨s.sup id + 1, fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))⟩
  calc ∑ k ∈ s, ((activeNodes k).card : ℝ)⁻¹
      ≤ ∑ k ∈ s, ((2 : ℝ)⁻¹) ^ (k + 1) := sum_le_sum fun k _ ↦ hterm k
    _ ≤ ∑ k ∈ range N, ((2 : ℝ)⁻¹) ^ (k + 1) :=
        sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity
    _ ≤ 1 := hgeom N

/-! ## Section 2: Finite-sum Cauchy-Schwarz helper and the Banach space `TreeSpace` -/

lemma sum_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  sum_mul_sq_le_sq_mul_sq s f g

lemma abs_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun i _ ↦ sq_nonneg (f i)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le s f g)

lemma sum_add_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i ∈ s, f i ^ 2 ≤ A ^ 2) (hg : ∑ i ∈ s, g i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, (f i + g i) ^ 2 ≤ (A + B) ^ 2 := by
  have hcross : ∑ i ∈ s, f i * g i ≤ A * B := by
    calc ∑ i ∈ s, f i * g i
        ≤ |∑ i ∈ s, f i * g i| := le_abs_self _
      _ ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := abs_sum_mul_le_sqrt s f g
      _ ≤ A * B := mul_le_mul
          (Real.sqrt_le_iff.mpr ⟨hA, hf⟩) (Real.sqrt_le_iff.mpr ⟨hB, hg⟩)
          (Real.sqrt_nonneg _) hA
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + (∑ i ∈ s, g i ^ 2) + 2 * ∑ i ∈ s, f i * g i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linarith

noncomputable def weightSqSum (σ : ℕ → Bool) (a b : ℕ) : ℝ :=
  ∑ k ∈ Icc a b, blockWeight σ k ^ 2

lemma weightSqSum_nonneg (σ : ℕ → Bool) (a b : ℕ) : 0 ≤ weightSqSum σ a b :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

lemma weightSqSum_eq_zero_iff (σ : ℕ → Bool) (a b : ℕ) :
    weightSqSum σ a b = 0 ↔ ∀ k ∈ Icc a b, blockWeight σ k = 0 := by
  rw [weightSqSum, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

lemma weightSqSum_mono (σ : ℕ → Bool) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) :
    weightSqSum σ a' b' ≤ weightSqSum σ a b :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc ha hb) fun _ _ _ ↦ sq_nonneg _

noncomputable def branchQuot (x : Node → ℝ) (σ : ℕ → Bool) (a b : ℕ) : ℝ :=
  if weightSqSum σ a b = 0 then 0
  else |∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k))| /
    Real.sqrt (weightSqSum σ a b)

lemma branchQuot_nonneg (x : Node → ℝ) (σ : ℕ → Bool) (a b : ℕ) :
    0 ≤ branchQuot x σ a b := by
  unfold branchQuot
  split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

lemma abs_branch_sum_le (x : Node → ℝ) (σ : ℕ → Bool) (a b : ℕ) {M : ℝ}
    (h : branchQuot x σ a b ≤ M) :
    |∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k))| ≤
      M * Real.sqrt (weightSqSum σ a b) := by
  by_cases hw : weightSqSum σ a b = 0
  · have hz : ∀ k ∈ Icc a b, blockWeight σ k = 0 := (weightSqSum_eq_zero_iff σ a b).mp hw
    have hs : ∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k)) = 0 :=
      sum_eq_zero fun k hk ↦ by simp [hz k hk]
    simp [hs, hw]
  · have hpos : 0 < Real.sqrt (weightSqSum σ a b) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a b) (Ne.symm hw))
    unfold branchQuot at h
    rw [if_neg hw, div_le_iff₀ hpos] at h
    exact h

noncomputable def levelSq (x : Node → ℝ) (k : ℕ) : ℝ :=
  (∑ t ∈ activeNodes k, x t ^ 2) / (activeNodes k).card

lemma levelSq_nonneg (x : Node → ℝ) (k : ℕ) : 0 ≤ levelSq x k :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

def NormBound (x : Node → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧
  (∀ t : Node, |x t| ≤ M) ∧
  (∀ (σ : ℕ → Bool) (a b : ℕ), branchQuot x σ a b ≤ M) ∧
  (∀ s : Finset ℕ, ∑ k ∈ s, levelSq x k ≤ M ^ 2)

lemma NormBound.mono {x : Node → ℝ} {M₁ M₂ : ℝ} (h : NormBound x M₁) (hle : M₁ ≤ M₂) :
    NormBound x M₂ := by
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨le_trans h0 hle, fun t ↦ le_trans (h1 t) hle, fun σ a b ↦ le_trans (h2 σ a b) hle,
    fun s ↦ le_trans (h3 s) (pow_le_pow_left₀ h0 hle 2)⟩

lemma normBound_zero : NormBound 0 0 := by
  refine ⟨le_rfl, fun _ ↦ by simp, fun σ a b ↦ ?_, fun s ↦ by simp [levelSq]⟩
  unfold branchQuot; split_ifs <;> simp

lemma normBound_smul (c : ℝ) {x : Node → ℝ} {M : ℝ} (h : NormBound x M) :
    NormBound (c • x) (|c| * M) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨mul_nonneg (abs_nonneg c) h0, fun t ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
  · simpa [Pi.smul_apply, abs_mul] using mul_le_mul_of_nonneg_left (h1 t) (abs_nonneg c)
  · unfold branchQuot
    split_ifs with hw
    · exact mul_nonneg (abs_nonneg c) h0
    · have hfac : ∑ k ∈ Icc a b, blockWeight σ k * (c * x (prefixNode σ (activeLen k))) =
          c * ∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k)) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      simp only [Pi.smul_apply, smul_eq_mul, hfac, abs_mul, mul_div_assoc]
      have hq := h2 σ a b
      simp only [branchQuot, if_neg hw] at hq
      exact mul_le_mul_of_nonneg_left hq (abs_nonneg c)
  · have hfac : ∑ k ∈ s, levelSq (c • x) k = c ^ 2 * ∑ k ∈ s, levelSq x k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [levelSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, mul_div_assoc]
    rw [hfac, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (h3 s) (sq_nonneg c)

lemma normBound_neg {x : Node → ℝ} {M : ℝ} (h : NormBound x M) : NormBound (-x) M := by
  have := normBound_smul (-1 : ℝ) h
  simpa using this

lemma normBound_add {x y : Node → ℝ} {A B : ℝ} (hx : NormBound x A) (hy : NormBound y B) :
    NormBound (x + y) (A + B) := by
  rcases hx with ⟨hA, hx1, hx2, hx3⟩
  rcases hy with ⟨hB, hy1, hy2, hy3⟩
  refine ⟨add_nonneg hA hB, fun t ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
  · exact le_trans (abs_add_le (x t) (y t)) (add_le_add (hx1 t) (hy1 t))
  · unfold branchQuot
    split_ifs with hw
    · exact add_nonneg hA hB
    · have hsp : ∑ k ∈ Icc a b, blockWeight σ k * (x (prefixNode σ (activeLen k)) +
            y (prefixNode σ (activeLen k))) =
          (∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k))) +
          (∑ k ∈ Icc a b, blockWeight σ k * y (prefixNode σ (activeLen k))) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      simp only [Pi.add_apply, hsp]
      calc |(∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k))) +
              (∑ k ∈ Icc a b, blockWeight σ k * y (prefixNode σ (activeLen k)))| /
              Real.sqrt (weightSqSum σ a b)
          ≤ (|∑ k ∈ Icc a b, blockWeight σ k * x (prefixNode σ (activeLen k))| +
              |∑ k ∈ Icc a b, blockWeight σ k * y (prefixNode σ (activeLen k))|) /
              Real.sqrt (weightSqSum σ a b) :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (Real.sqrt_nonneg _)
        _ = branchQuot x σ a b + branchQuot y σ a b := by
            simp [branchQuot, if_neg hw, add_div]
        _ ≤ A + B := add_le_add (hx2 σ a b) (hy2 σ a b)
  · let idx := s.sigma fun k ↦ activeNodes k
    let fx : (k : ℕ) × Node → ℝ := fun p ↦ x p.2 / Real.sqrt (activeNodes p.1).card
    let fy : (k : ℕ) × Node → ℝ := fun p ↦ y p.2 / Real.sqrt (activeNodes p.1).card
    have hsum : ∀ z : Node → ℝ,
        ∑ p ∈ idx, (z p.2 / Real.sqrt (activeNodes p.1).card) ^ 2 = ∑ k ∈ s, levelSq z k := by
      intro z
      rw [sum_sigma]
      refine sum_congr rfl fun k _ ↦ ?_
      have hc : (0 : ℝ) ≤ (activeNodes k).card := Nat.cast_nonneg _
      simp [levelSq, div_pow, Real.sq_sqrt hc, sum_div]
    have hxy : ∑ k ∈ s, levelSq (x + y) k = ∑ p ∈ idx, (fx p + fy p) ^ 2 := by
      rw [← hsum (x + y)]
      exact sum_congr rfl fun p _ ↦ by simp [fx, fy, add_div]
    rw [hxy]
    exact sum_add_sq_le idx fx fy hA hB ((hsum x).trans_le (hx3 s)) ((hsum y).trans_le (hy3 s))

noncomputable def rawNorm (x : Node → ℝ) : ℝ :=
  sInf {M : ℝ | NormBound x M}

lemma normBound_rawNorm {x : Node → ℝ} (h : ∃ M, NormBound x M) : NormBound x (rawNorm x) := by
  have hne : {M : ℝ | NormBound x M}.Nonempty := h
  have hbdd : BddBelow {M : ℝ | NormBound x M} := ⟨0, fun M hM ↦ hM.1⟩
  have h0 : 0 ≤ rawNorm x := le_csInf hne fun M hM ↦ hM.1
  have hfor : ∀ ε > 0, NormBound x (rawNorm x + ε) := by
    intro ε hε
    rcases (csInf_lt_iff hbdd hne).mp (lt_add_of_pos_right (rawNorm x) hε) with ⟨M, hM, hlt⟩
    exact hM.mono (le_of_lt hlt)
  refine ⟨h0, fun t ↦ le_of_forall_pos_le_add fun ε hε ↦ (hfor ε hε).2.1 t,
    fun σ a b ↦ le_of_forall_pos_le_add fun ε hε ↦ (hfor ε hε).2.2.1 σ a b, fun s ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ (rawNorm x + 1 / ((n : ℝ) + 1)) ^ 2) atTop
      (𝓝 (rawNorm x ^ 2)) := by
    have ht : Tendsto (fun n : ℕ ↦ rawNorm x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (rawNorm x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht
    exact ht.pow 2
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hfor _ (by positivity)).2.2.2 s)

lemma rawNorm_le_iff {x : Node → ℝ} (hx : ∃ M, NormBound x M) {M : ℝ} :
    rawNorm x ≤ M ↔ NormBound x M :=
  ⟨fun h ↦ (normBound_rawNorm hx).mono h, fun h ↦ csInf_le ⟨0, fun _ h' ↦ h'.1⟩ h⟩

lemma rawNorm_le {x : Node → ℝ} {M : ℝ} (h : NormBound x M) : rawNorm x ≤ M :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ h

noncomputable def maskVec (S : Set Node) (x : Node → ℝ) : Node → ℝ := by
  classical
  exact fun t ↦ if t ∈ S then x t else 0

@[simp] lemma maskVec_of_mem {S : Set Node} (x : Node → ℝ) {t : Node} (h : t ∈ S) :
    maskVec S x t = x t := by unfold maskVec; simp [h]

@[simp] lemma maskVec_of_notMem {S : Set Node} (x : Node → ℝ) {t : Node} (h : t ∉ S) :
    maskVec S x t = 0 := by unfold maskVec; simp [h]

lemma normBound_mask_of_interval {S : Set Node}
    (hS : ∀ (σ : ℕ → Bool) (a b : ℕ),
      (∀ k ∈ Icc a b, prefixNode σ (activeLen k) ∉ S) ∨
      ∃ a' b', a ≤ a' ∧ b' ≤ b ∧
        ∀ k ∈ Icc a b, prefixNode σ (activeLen k) ∈ S ↔ k ∈ Icc a' b')
    {x : Node → ℝ} {M : ℝ} (hx : NormBound x M) :
    NormBound (maskVec S x) M := by
  classical
  rcases hx with ⟨h0, h1, h2, h3⟩
  refine ⟨h0, fun t ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
  · simp only [maskVec]; split_ifs <;> [exact h1 t; simpa using h0]
  · unfold branchQuot
    split_ifs with hw
    · exact h0
    · rcases hS σ a b with hemp | ⟨a', b', ha', hb', hiff⟩
      · have hz : ∑ k ∈ Icc a b, blockWeight σ k * maskVec S x (prefixNode σ (activeLen k)) = 0 :=
          sum_eq_zero fun k hk ↦ by simp [maskVec, hemp k hk]
        simp [hz, h0]
      · have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
        have hsum : ∑ k ∈ Icc a b, blockWeight σ k * maskVec S x (prefixNode σ (activeLen k)) =
            ∑ k ∈ Icc a' b', blockWeight σ k * x (prefixNode σ (activeLen k)) := by
          rw [← sum_subset hsub]
          · refine sum_congr rfl fun k hk ↦ ?_
            have hmem : prefixNode σ (activeLen k) ∈ S := (hiff k (hsub hk)).mpr hk
            simp [maskVec, hmem]
          · intro k hk hnot
            have hnmem : prefixNode σ (activeLen k) ∉ S := fun hm ↦ hnot ((hiff k hk).mp hm)
            simp [maskVec, hnmem]
        rw [hsum]
        by_cases hw' : weightSqSum σ a' b' = 0
        · have hz' := (weightSqSum_eq_zero_iff σ a' b').mp hw'
          have hs0 : ∑ k ∈ Icc a' b', blockWeight σ k * x (prefixNode σ (activeLen k)) = 0 :=
            sum_eq_zero fun k hk ↦ by simp [hz' k hk]
          simp [hs0, h0]
        · have hle_w : Real.sqrt (weightSqSum σ a' b') ≤ Real.sqrt (weightSqSum σ a b) :=
            Real.sqrt_le_sqrt (weightSqSum_mono σ ha' hb')
          have hpos' : 0 < Real.sqrt (weightSqSum σ a' b') :=
            Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a' b') (Ne.symm hw'))
          calc |∑ k ∈ Icc a' b', blockWeight σ k * x (prefixNode σ (activeLen k))| /
                Real.sqrt (weightSqSum σ a b)
              ≤ |∑ k ∈ Icc a' b', blockWeight σ k * x (prefixNode σ (activeLen k))| /
                Real.sqrt (weightSqSum σ a' b') :=
                div_le_div_of_nonneg_left (abs_nonneg _) hpos' hle_w
            _ = branchQuot x σ a' b' := by simp [branchQuot, if_neg hw']
            _ ≤ M := h2 σ a' b'
  · refine le_trans (sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
      (sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg _)) (h3 s)
    simp only [maskVec]; split_ifs <;> [exact le_rfl; simpa using sq_nonneg (x t)]

lemma interval_of_upward {P : ℕ → Prop} (hup : ∀ ⦃i j⦄, i ≤ j → P i → P j) (a b : ℕ) :
    (∀ k ∈ Icc a b, ¬ P k) ∨
    ∃ a' b', a ≤ a' ∧ b' ≤ b ∧ ∀ k ∈ Icc a b, P k ↔ k ∈ Icc a' b' := by
  classical
  let s := (Icc a b).filter P
  by_cases hs : s.Nonempty
  · refine Or.inr ⟨s.min' hs, b, (mem_Icc.mp (mem_of_mem_filter _ (min'_mem s hs))).1,
      le_rfl, fun k hk ↦ ?_⟩
    constructor
    · intro hPk
      exact mem_Icc.mpr ⟨min'_le s k (mem_filter.mpr ⟨hk, hPk⟩), (mem_Icc.mp hk).2⟩
    · intro hk'
      exact hup (mem_Icc.mp hk').1 (mem_filter.mp (min'_mem s hs)).2
  · left
    intro k hk hPk
    exact hs ⟨k, mem_filter.mpr ⟨hk, hPk⟩⟩

lemma interval_of_downward {P : ℕ → Prop} (hdn : ∀ ⦃i j⦄, i ≤ j → P j → P i) (a b : ℕ) :
    (∀ k ∈ Icc a b, ¬ P k) ∨
    ∃ a' b', a ≤ a' ∧ b' ≤ b ∧ ∀ k ∈ Icc a b, P k ↔ k ∈ Icc a' b' := by
  classical
  let s := (Icc a b).filter P
  by_cases hs : s.Nonempty
  · refine Or.inr ⟨a, s.max' hs, le_rfl, (mem_Icc.mp (mem_of_mem_filter _ (max'_mem s hs))).2,
      fun k hk ↦ ?_⟩
    constructor
    · intro hPk
      exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, le_max' s k (mem_filter.mpr ⟨hk, hPk⟩)⟩
    · intro hk'
      exact hdn (mem_Icc.mp hk').2 (mem_filter.mp (max'_mem s hs)).2
  · left
    intro k hk hPk
    exact hs ⟨k, mem_filter.mpr ⟨hk, hPk⟩⟩

lemma isTreeRegion_interval {S : Set Node} (hS : OMA.S_mo_513068.IsTreeRegion S)
    (σ : ℕ → Bool) (a b : ℕ) :
    (∀ k ∈ Icc a b, prefixNode σ (activeLen k) ∉ S) ∨
    ∃ a' b', a ≤ a' ∧ b' ≤ b ∧
      ∀ k ∈ Icc a b, prefixNode σ (activeLen k) ∈ S ↔ k ∈ Icc a' b' := by
  rcases hS with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨n, τ, rfl⟩
  · refine interval_of_downward (fun i j hij hj ↦ ?_) a b
    simp only [Set.mem_ofPred, prefixNode_length] at hj ⊢
    exact le_trans (activeLen_strictMono.monotone hij) hj
  · refine interval_of_upward (fun i j hij hi ↦ ?_) a b
    rcases hi with ⟨u, hu⟩
    have hlen_i : s.length ≤ activeLen i := by
      have := congrArg List.length hu; simp at this; omega
    have hlen_j : s.length ≤ activeLen j :=
      le_trans hlen_i (activeLen_strictMono.monotone hij)
    refine ⟨(prefixNode σ (activeLen j)).drop s.length, ?_⟩
    have hs : s = (prefixNode σ (activeLen i)).take s.length := by
      rw [hu, List.take_left]
    have htake : (prefixNode σ (activeLen j)).take s.length = s := by
      rw [hs]
      apply List.ext_getElem (by simp [hlen_i, hlen_j])
      intro r hr1 hr2
      simp [prefixNode]
    exact (htake ▸ List.take_append_drop s.length (prefixNode σ (activeLen j))).symm
  · refine interval_of_downward (fun i j hij hj ↦ ?_) a b
    rcases Set.mem_iUnion.mp hj with ⟨idx, hidx⟩
    rw [prefixNode_mem_branch_iff, prefixNode_eq_iff] at hidx
    refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
    rw [prefixNode_mem_branch_iff, prefixNode_eq_iff]
    exact fun r hr ↦ hidx r (lt_of_lt_of_le hr (activeLen_strictMono.monotone hij))

lemma normBound_mask_treeRegion {S : Set Node} (hS : OMA.S_mo_513068.IsTreeRegion S)
    {x : Node → ℝ} {M : ℝ} (hx : NormBound x M) :
    NormBound (maskVec S x) M :=
  normBound_mask_of_interval (isTreeRegion_interval hS) hx

def tailVec (N : ℕ) (x : Node → ℝ) : Node → ℝ :=
  fun t ↦ if N < t.length then x t else 0

lemma tailVec_eq_mask (N : ℕ) (x : Node → ℝ) :
    tailVec N x = maskVec {t : Node | N < t.length} x := by
  classical
  funext t; simp [tailVec, maskVec]

lemma normBound_tailVec (N : ℕ) {x : Node → ℝ} {M : ℝ} (hx : NormBound x M) :
    NormBound (tailVec N x) M := by
  rw [tailVec_eq_mask]
  refine normBound_mask_of_interval (fun σ a b ↦ interval_of_upward (fun i j hij hi ↦ ?_) a b) hx
  simp only [Set.mem_ofPred, prefixNode_length] at hi ⊢
  exact lt_of_lt_of_le hi (activeLen_strictMono.monotone hij)

lemma normBound_single_level (m : ℕ) (S : Set Node) {x : Node → ℝ} {M : ℝ} (hx : NormBound x M) :
    NormBound (maskVec (S ∩ {t : Node | t.length = m}) x) M := by
  classical
  rcases hx with ⟨h0, h1, _, h3⟩
  refine ⟨h0, fun t ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
  · simp only [maskVec]; split_ifs <;> [exact h1 t; simpa using h0]
  · unfold branchQuot
    split_ifs with hw
    · exact h0
    · by_cases hk : ∃ k ∈ Icc a b, activeLen k = m ∧ prefixNode σ m ∈ S ∧ 0 < blockWeight σ k
      · rcases hk with ⟨k₀, hk₀, hmk₀, hSk₀, hwk₀⟩
        have hsum : ∑ k ∈ Icc a b, blockWeight σ k *
              maskVec (S ∩ {t : Node | t.length = m}) x (prefixNode σ (activeLen k)) =
            blockWeight σ k₀ * x (prefixNode σ m) := by
          rw [sum_eq_single k₀]
          · simp [maskVec, hmk₀, hSk₀]
          · intro k hk hne
            have hne_len : activeLen k ≠ m := fun he ↦ hne (activeLen_strictMono.injective (he.trans hmk₀.symm))
            simp [maskVec, hne_len]
          · intro hn; exact absurd hk₀ hn
        have hws : blockWeight σ k₀ ≤ Real.sqrt (weightSqSum σ a b) := by
          rw [← Real.sqrt_sq (le_of_lt hwk₀)]
          exact Real.sqrt_le_sqrt (single_le_sum (fun _ _ ↦ sq_nonneg _) hk₀)
        rw [hsum, abs_mul, abs_of_pos hwk₀]
        calc blockWeight σ k₀ * |x (prefixNode σ m)| / Real.sqrt (weightSqSum σ a b)
            ≤ blockWeight σ k₀ * M / Real.sqrt (weightSqSum σ a b) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 _) (le_of_lt hwk₀))
                (Real.sqrt_nonneg _)
          _ = M * (blockWeight σ k₀ / Real.sqrt (weightSqSum σ a b)) := by ring
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (lt_of_lt_of_le hwk₀ hws)).mpr hws) h0
          _ = M := mul_one M
      · have hsum : ∑ k ∈ Icc a b, blockWeight σ k *
            maskVec (S ∩ {t : Node | t.length = m}) x (prefixNode σ (activeLen k)) = 0 := by
          refine sum_eq_zero fun k hk_mem ↦ ?_
          by_cases hbw : blockWeight σ k = 0
          · simp [hbw]
          · have hpos : 0 < blockWeight σ k :=
              lt_of_le_of_ne (blockWeight_nonneg σ k) (Ne.symm hbw)
            have hnot : ¬ (prefixNode σ (activeLen k) ∈ S ∧ activeLen k = m) := by
              rintro ⟨h1', h2'⟩
              exact hk ⟨k, hk_mem, h2', h2' ▸ h1', hpos⟩
            simp [maskVec, hnot]
        simp [hsum, h0]
  · refine le_trans (sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
      (sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg _)) (h3 s)
    simp only [maskVec]; split_ifs <;> [exact le_rfl; simpa using sq_nonneg (x t)]

def MemTreeSpace (x : Node → ℝ) : Prop :=
  (∃ M, NormBound x M) ∧ Tendsto (fun N ↦ rawNorm (tailVec N x)) atTop (𝓝 0)

lemma memTreeSpace_zero : MemTreeSpace 0 :=
  ⟨⟨0, normBound_zero⟩, by
    have : (fun N ↦ rawNorm (tailVec N 0)) = fun _ ↦ 0 := by
      funext N
      have h0 : tailVec N 0 = 0 := by funext t; simp [tailVec]
      rw [h0]
      exact le_antisymm (rawNorm_le normBound_zero) (normBound_rawNorm ⟨0, normBound_zero⟩).1
    simp [this]⟩

lemma memTreeSpace_add {x y : Node → ℝ} (hx : MemTreeSpace x) (hy : MemTreeSpace y) :
    MemTreeSpace (x + y) := by
  refine ⟨⟨rawNorm x + rawNorm y, normBound_add (normBound_rawNorm hx.1) (normBound_rawNorm hy.1)⟩,
    squeeze_zero (fun N ↦ (normBound_rawNorm ⟨_, normBound_tailVec N
      (normBound_add (normBound_rawNorm hx.1) (normBound_rawNorm hy.1))⟩).1) (fun N ↦ ?_)
      (by simpa using hx.2.add hy.2)⟩
  have hsp : tailVec N (x + y) = tailVec N x + tailVec N y := by
    funext t; simp [tailVec]; split_ifs <;> simp
  rw [hsp]
  exact rawNorm_le (normBound_add
    (normBound_rawNorm ⟨_, normBound_tailVec N (normBound_rawNorm hx.1)⟩)
    (normBound_rawNorm ⟨_, normBound_tailVec N (normBound_rawNorm hy.1)⟩))

lemma memTreeSpace_smul (c : ℝ) {x : Node → ℝ} (hx : MemTreeSpace x) :
    MemTreeSpace (c • x) := by
  refine ⟨⟨|c| * rawNorm x, normBound_smul c (normBound_rawNorm hx.1)⟩,
    squeeze_zero (fun N ↦ (normBound_rawNorm ⟨_, normBound_tailVec N
      (normBound_smul c (normBound_rawNorm hx.1))⟩).1) (fun N ↦ ?_)
      (by simpa using hx.2.const_mul |c|)⟩
  have hsp : tailVec N (c • x) = c • tailVec N x := by
    funext t; simp only [tailVec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  rw [hsp]
  exact rawNorm_le (normBound_smul c
    (normBound_rawNorm ⟨_, normBound_tailVec N (normBound_rawNorm hx.1)⟩))

lemma memTreeSpace_neg {x : Node → ℝ} (hx : MemTreeSpace x) : MemTreeSpace (-x) := by
  simpa using memTreeSpace_smul (-1 : ℝ) hx

def TreeSpace : Type :=
  {x : Node → ℝ // MemTreeSpace x}

lemma TreeSpace.ext {x y : TreeSpace} (h : ∀ t, x.1 t = y.1 t) : x = y :=
  Subtype.ext (funext h)

noncomputable instance : NormedAddCommGroup TreeSpace where
  zero := ⟨0, memTreeSpace_zero⟩
  add x y := ⟨x.1 + y.1, memTreeSpace_add x.2 y.2⟩
  neg x := ⟨-x.1, memTreeSpace_neg x.2⟩
  sub x y := ⟨x.1 - y.1, by rw [sub_eq_add_neg]; exact memTreeSpace_add x.2 (memTreeSpace_neg y.2)⟩
  nsmul n x := ⟨(n : ℝ) • x.1, memTreeSpace_smul (n : ℝ) x.2⟩
  nsmul_zero x := TreeSpace.ext fun t ↦ by
    change ((0 : ℕ) : ℝ) * x.1 t = 0; rw [Nat.cast_zero, zero_mul]
  nsmul_succ n x := TreeSpace.ext fun t ↦ by
    change ((n + 1 : ℕ) : ℝ) * x.1 t = (n : ℝ) * x.1 t + x.1 t; push_cast; ring
  zsmul z x := ⟨(z : ℝ) • x.1, memTreeSpace_smul (z : ℝ) x.2⟩
  zsmul_zero' x := TreeSpace.ext fun t ↦ by
    change ((0 : ℤ) : ℝ) * x.1 t = 0; rw [Int.cast_zero, zero_mul]
  zsmul_succ' n x := TreeSpace.ext fun t ↦ by
    change ((Int.ofNat n.succ) : ℝ) * x.1 t = ((Int.ofNat n) : ℝ) * x.1 t + x.1 t
    simp only [Int.ofNat_eq_natCast, Nat.succ_eq_add_one]; push_cast; ring
  zsmul_neg' n x := TreeSpace.ext fun t ↦ by
    change ((Int.negSucc n) : ℝ) * x.1 t = -(((n.succ : ℕ) : ℝ) * x.1 t)
    rw [Int.cast_negSucc]; push_cast; ring
  add_assoc a b c := TreeSpace.ext fun _ ↦ add_assoc _ _ _
  zero_add a := TreeSpace.ext fun _ ↦ zero_add _
  add_zero a := TreeSpace.ext fun _ ↦ add_zero _
  neg_add_cancel a := TreeSpace.ext fun _ ↦ neg_add_cancel _
  add_comm a b := TreeSpace.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg a b := TreeSpace.ext fun _ ↦ sub_eq_add_neg _ _
  norm x := rawNorm x.1
  dist x y := rawNorm (x.1 - y.1)
  dist_eq x y := by
    show rawNorm (x.1 - y.1) = rawNorm (-x.1 + y.1)
    have h1 : -x.1 + y.1 = -(x.1 - y.1) := by funext t; simp [add_comm, sub_eq_add_neg]
    have h2 : x.1 - y.1 = -(-x.1 + y.1) := by funext t; simp [sub_eq_add_neg, add_comm]
    have hx : ∃ M, NormBound (x.1 - y.1) M := by
      rw [sub_eq_add_neg]; exact (memTreeSpace_add x.2 (memTreeSpace_neg y.2)).1
    have hy : ∃ M, NormBound (-x.1 + y.1) M :=
      (memTreeSpace_add (memTreeSpace_neg x.2) y.2).1
    exact le_antisymm (h2 ▸ rawNorm_le (normBound_neg (normBound_rawNorm hy)))
      (h1 ▸ rawNorm_le (normBound_neg (normBound_rawNorm hx)))
  dist_self x := by
    show rawNorm (x.1 - x.1) = 0
    rw [sub_self]
    exact le_antisymm (rawNorm_le normBound_zero) (normBound_rawNorm ⟨0, normBound_zero⟩).1
  dist_comm x y := by
    show rawNorm (x.1 - y.1) = rawNorm (y.1 - x.1)
    have h1 : y.1 - x.1 = -(x.1 - y.1) := by funext t; simp [neg_sub]
    have h2 : x.1 - y.1 = -(y.1 - x.1) := by funext t; simp [neg_sub]
    have hx : ∃ M, NormBound (x.1 - y.1) M := (memTreeSpace_add x.2 (memTreeSpace_neg y.2)).1 |>
      fun h ↦ by rwa [← sub_eq_add_neg] at h
    have hy : ∃ M, NormBound (y.1 - x.1) M := (memTreeSpace_add y.2 (memTreeSpace_neg x.2)).1 |>
      fun h ↦ by rwa [← sub_eq_add_neg] at h
    exact le_antisymm (h2 ▸ rawNorm_le (normBound_neg (normBound_rawNorm hy)))
      (h1 ▸ rawNorm_le (normBound_neg (normBound_rawNorm hx)))
  dist_triangle x y z := by
    show rawNorm (x.1 - z.1) ≤ rawNorm (x.1 - y.1) + rawNorm (y.1 - z.1)
    have hxy : ∃ M, NormBound (x.1 - y.1) M := by
      rw [sub_eq_add_neg]; exact (memTreeSpace_add x.2 (memTreeSpace_neg y.2)).1
    have hyz : ∃ M, NormBound (y.1 - z.1) M := by
      rw [sub_eq_add_neg]; exact (memTreeSpace_add y.2 (memTreeSpace_neg z.2)).1
    have heq : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by funext t; simp
    rw [heq]
    exact rawNorm_le (normBound_add (normBound_rawNorm hxy) (normBound_rawNorm hyz))
  eq_of_dist_eq_zero {x y} h := TreeSpace.ext fun t ↦ by
    have hxy : ∃ M, NormBound (x.1 - y.1) M := by
      rw [sub_eq_add_neg]; exact (memTreeSpace_add x.2 (memTreeSpace_neg y.2)).1
    have ht : |x.1 t - y.1 t| ≤ 0 := h ▸ (normBound_rawNorm hxy).2.1 t
    linarith [abs_nonpos_iff.mp ht]

@[simp] lemma TreeSpace.coe_zero : ((0 : TreeSpace).1) = 0 := rfl
@[simp] lemma TreeSpace.coe_add (x y : TreeSpace) : (x + y).1 = x.1 + y.1 := rfl
@[simp] lemma TreeSpace.coe_neg (x : TreeSpace) : (-x).1 = -x.1 := rfl
@[simp] lemma TreeSpace.coe_sub (x y : TreeSpace) : (x - y).1 = x.1 - y.1 := rfl

lemma TreeSpace.norm_def (x : TreeSpace) : ‖x‖ = rawNorm x.1 := rfl

lemma TreeSpace.normBound (x : TreeSpace) : NormBound x.1 ‖x‖ :=
  normBound_rawNorm x.2.1

lemma TreeSpace.norm_le {x : TreeSpace} {M : ℝ} (h : NormBound x.1 M) : ‖x‖ ≤ M :=
  rawNorm_le h

lemma TreeSpace.apply_le_norm (x : TreeSpace) (t : Node) : |x.1 t| ≤ ‖x‖ :=
  x.normBound.2.1 t

instance : NormedSpace ℝ TreeSpace where
  smul c x := ⟨c • x.1, memTreeSpace_smul c x.2⟩
  one_smul x := TreeSpace.ext fun _ ↦ one_mul _
  mul_smul a b x := TreeSpace.ext fun _ ↦ mul_assoc _ _ _
  smul_zero a := TreeSpace.ext fun _ ↦ mul_zero _
  smul_add a x y := TreeSpace.ext fun _ ↦ mul_add _ _ _
  add_smul a b x := TreeSpace.ext fun _ ↦ add_mul _ _ _
  zero_smul x := TreeSpace.ext fun _ ↦ zero_mul _
  norm_smul_le a x := by
    rw [Real.norm_eq_abs]
    exact rawNorm_le (normBound_smul a x.normBound)

@[simp] lemma TreeSpace.coe_smul (c : ℝ) (x : TreeSpace) : (c • x).1 = c • x.1 := rfl

lemma normBound_of_tendsto {u : ℕ → Node → ℝ} {z : Node → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (z t)))
    (hbd : ∀ᶠ n in atTop, NormBound (u n) M) :
    NormBound z M := by
  refine ⟨hM, fun t ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
  · exact le_of_tendsto (hpt t).abs (hbd.mono fun n hn ↦ hn.2.1 t)
  · unfold branchQuot
    split_ifs with hw
    · exact hM
    · have hsum : Tendsto (fun n ↦ |∑ k ∈ Icc a b, blockWeight σ k *
            u n (prefixNode σ (activeLen k))| / Real.sqrt (weightSqSum σ a b)) atTop
          (𝓝 (|∑ k ∈ Icc a b, blockWeight σ k *
            z (prefixNode σ (activeLen k))| / Real.sqrt (weightSqSum σ a b))) :=
        ((tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul (hpt _)).abs).div_const _
      refine le_of_tendsto hsum (hbd.mono fun n hn ↦ ?_)
      have := hn.2.2.1 σ a b
      simpa [branchQuot, if_neg hw] using this
  · have hsum : Tendsto (fun n ↦ ∑ k ∈ s, levelSq (u n) k) atTop (𝓝 (∑ k ∈ s, levelSq z k)) :=
      tendsto_finsetSum _ fun k _ ↦
        (tendsto_finsetSum _ fun t _ ↦ (hpt t).pow 2).div_const _
    exact le_of_tendsto hsum (hbd.mono fun n hn ↦ hn.2.2.2 s)

instance : CompleteSpace TreeSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cau : ∀ t : Node, CauchySeq (fun n ↦ (u n).1 t) := fun t ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨K, hK⟩
      exact ⟨K, fun m hm n hn ↦ lt_of_le_of_lt ((u m - u n).apply_le_norm t)
        (by simpa [dist_eq_norm] using hK m hm n hn)⟩
  choose x hx using fun t ↦ cauchySeq_tendsto_of_complete (hpt_cau t)
  have hdiff : ∀ ε > 0, ∃ K, ∀ m ≥ K, NormBound (x - (u m).1) ε := by
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨K, hK⟩
    refine ⟨K, fun m hm ↦ normBound_of_tendsto (le_of_lt hε)
      (fun t ↦ (hx t).sub tendsto_const_nhds) ?_⟩
    filter_upwards [eventually_ge_atTop K] with n hn
    exact (u n - u m).normBound.mono (le_of_lt (by simpa [dist_eq_norm] using hK n hn m hm))
  have hx_bd : ∃ M, NormBound x M := by
    rcases hdiff 1 one_pos with ⟨K, hK⟩
    have heq : x = (x - (u K).1) + (u K).1 := by funext t; simp
    exact ⟨1 + ‖u K‖, heq ▸ normBound_add (hK K le_rfl) (u K).normBound⟩
  have hx_tail : Tendsto (fun N ↦ rawNorm (tailVec N x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hdiff (ε / 3) (by linarith) with ⟨K, hK⟩
    rcases (Metric.tendsto_atTop.mp (u K).2.2) (ε / 3) (by linarith) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hsp : tailVec N x = tailVec N (x - (u K).1) + tailVec N (u K).1 := by
      funext t; simp [tailVec]; split_ifs <;> simp
    have hnb : NormBound (tailVec N x) (ε / 3 + rawNorm (tailVec N (u K).1)) := by
      rw [hsp]
      exact normBound_add (normBound_tailVec N (hK K le_rfl))
        (normBound_rawNorm ⟨_, normBound_tailVec N (u K).normBound⟩)
    have hle : rawNorm (tailVec N x) ≤ ε / 3 + rawNorm (tailVec N (u K).1) := rawNorm_le hnb
    have hnn : 0 ≤ rawNorm (tailVec N x) := (normBound_rawNorm ⟨_, hnb⟩).1
    have huN : rawNorm (tailVec N (u K).1) < ε / 3 := by
      have := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (normBound_rawNorm ⟨_, normBound_tailVec N (u K).normBound⟩).1] at this
      exact this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  let xT : TreeSpace := ⟨x, hx_bd, hx_tail⟩
  refine ⟨xT, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases hdiff (ε / 2) (by linarith) with ⟨K, hK⟩
  refine ⟨K, fun m hm ↦ ?_⟩
  rw [show dist (u m) xT = dist xT (u m) from dist_comm (u m) xT]
  exact lt_of_le_of_lt (rawNorm_le (hK m hm)) (by linarith)

/-! ## Section 3: Breadth-first enumeration and the normalized dyadic tree basis -/

def basisFun (t : Node) : Node → ℝ :=
  fun s ↦ if s = t then 1 else 0

lemma memTreeSpace_basisFun (t : Node) : MemTreeSpace (basisFun t) := by
  have h1 : NormBound (basisFun t) 1 := by
    refine ⟨zero_le_one, fun s ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
    · simp only [basisFun]; split_ifs <;> norm_num
    · unfold branchQuot
      split_ifs with hw
      · exact zero_le_one
      · by_cases hk : ∃ k ∈ Icc a b, prefixNode σ (activeLen k) = t ∧ 0 < blockWeight σ k
        · rcases hk with ⟨k₀, hk₀, htk₀, hwk₀⟩
          have hs : ∑ k ∈ Icc a b, blockWeight σ k * basisFun t (prefixNode σ (activeLen k)) =
              blockWeight σ k₀ := by
            rw [sum_eq_single k₀]
            · simp [basisFun, htk₀]
            · intro k _ hne
              have : prefixNode σ (activeLen k) ≠ t := fun he ↦ hne <|
                activeLen_strictMono.injective <| by
                  have h1 := congrArg List.length he
                  have h2 := congrArg List.length htk₀
                  simpa using h1.trans h2.symm
              simp [basisFun, this]
            · intro hn; exact absurd hk₀ hn
          have hws : blockWeight σ k₀ ≤ Real.sqrt (weightSqSum σ a b) := by
            rw [← Real.sqrt_sq (le_of_lt hwk₀)]
            exact Real.sqrt_le_sqrt (single_le_sum (fun _ _ ↦ sq_nonneg _) hk₀)
          rw [hs, abs_of_pos hwk₀]
          exact (div_le_one (lt_of_lt_of_le hwk₀ hws)).mpr hws
        · have hs : ∑ k ∈ Icc a b, blockWeight σ k * basisFun t (prefixNode σ (activeLen k)) = 0 := by
            refine sum_eq_zero fun k hk_mem ↦ ?_
            by_cases he : prefixNode σ (activeLen k) = t
            · have hbw : blockWeight σ k = 0 := by
                by_contra hne
                exact hk ⟨k, hk_mem, he, lt_of_le_of_ne (blockWeight_nonneg σ k) (Ne.symm hne)⟩
              simp [hbw]
            · simp [basisFun, he]
          simp [hs]
    · calc ∑ k ∈ s, levelSq (basisFun t) k
          ≤ ∑ k ∈ s, ((activeNodes k).card : ℝ)⁻¹ := by
            refine sum_le_sum fun k _ ↦ ?_
            unfold levelSq
            rw [← one_div]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            by_cases ht : t ∈ activeNodes k
            · rw [sum_eq_single t]
              · simp [basisFun]
              · intro r _ hr; simp [basisFun, hr]
              · intro hn; exact absurd ht hn
            · have : ∑ r ∈ activeNodes k, basisFun t r ^ 2 = 0 :=
                sum_eq_zero fun r hr ↦ by
                  have : r ≠ t := fun h ↦ ht (h ▸ hr)
                  simp [basisFun, this]
              linarith
        _ ≤ 1 ^ 2 := by simpa using sum_inv_card_activeNodes_le s
  refine ⟨⟨1, h1⟩, tendsto_atTop_of_eventually_const (i₀ := t.length) fun N hN ↦ ?_⟩
  have hz : tailVec N (basisFun t) = 0 := by
    funext s
    simp only [tailVec, basisFun, Pi.zero_apply]
    split_ifs with h1' h2'
    · subst h2'; omega
    · rfl
    · rfl
  rw [hz]
  exact le_antisymm (rawNorm_le normBound_zero) (normBound_rawNorm ⟨0, normBound_zero⟩).1

noncomputable def basisVec (t : Node) : TreeSpace :=
  ⟨basisFun t, memTreeSpace_basisFun t⟩

noncomputable def coordCLM (t : Node) : TreeSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.1 t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by simpa using x.apply_le_norm t)

noncomputable def regionProj (S : Set Node) (hS : OMA.S_mo_513068.IsTreeRegion S) :
    TreeSpace →L[ℝ] TreeSpace :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨maskVec S x.1, ⟨⟨‖x‖, normBound_mask_treeRegion hS x.normBound⟩,
        squeeze_zero (fun N ↦ (normBound_rawNorm ⟨_, normBound_tailVec N
          (normBound_mask_treeRegion hS x.normBound)⟩).1) (fun N ↦ by
            have hcomm : tailVec N (maskVec S x.1) = maskVec S (tailVec N x.1) := by
              classical
              funext t; simp [tailVec, maskVec]; split_ifs <;> simp_all
            rw [hcomm]
            exact rawNorm_le (normBound_mask_treeRegion hS
              (normBound_rawNorm ⟨_, normBound_tailVec N x.normBound⟩))) x.2.2⟩⟩
      map_add' := fun x y ↦ TreeSpace.ext fun t ↦ by
        change maskVec S (x.1 + y.1) t = maskVec S x.1 t + maskVec S y.1 t
        by_cases h : t ∈ S
        · rw [maskVec_of_mem _ h, maskVec_of_mem _ h, maskVec_of_mem _ h]; rfl
        · rw [maskVec_of_notMem _ h, maskVec_of_notMem _ h, maskVec_of_notMem _ h, add_zero]
      map_smul' := fun c x ↦ TreeSpace.ext fun t ↦ by
        change maskVec S (c • x.1) t = c * maskVec S x.1 t
        by_cases h : t ∈ S
        · rw [maskVec_of_mem _ h, maskVec_of_mem _ h]; rfl
        · rw [maskVec_of_notMem _ h, maskVec_of_notMem _ h, mul_zero] }
    1 (fun x ↦ by
      rw [one_mul]
      exact rawNorm_le (normBound_mask_treeRegion hS x.normBound))

def nodeToNat : Node → ℕ
  | [] => 0
  | false :: t => 2 * nodeToNat t + 1
  | true :: t => 2 * nodeToNat t + 2

def natToNode : ℕ → Node
  | 0 => []
  | n + 1 => (if n % 2 = 1 then true else false) :: natToNode (n / 2)

lemma natToNode_nodeToNat : ∀ t : Node, natToNode (nodeToNat t) = t
  | [] => by simp [nodeToNat, natToNode]
  | false :: t => by
    have h : 2 * nodeToNat t + 1 = (2 * nodeToNat t) + 1 := rfl
    rw [nodeToNat, h, natToNode]
    have hm : (2 * nodeToNat t) % 2 = 0 := by omega
    have hd : (2 * nodeToNat t) / 2 = nodeToNat t := by omega
    simp [hm, hd, natToNode_nodeToNat t]
  | true :: t => by
    have h : 2 * nodeToNat t + 2 = (2 * nodeToNat t + 1) + 1 := rfl
    rw [nodeToNat, h, natToNode]
    have hm : (2 * nodeToNat t + 1) % 2 = 1 := by omega
    have hd : (2 * nodeToNat t + 1) / 2 = nodeToNat t := by omega
    simp [hm, hd, natToNode_nodeToNat t]

lemma nodeToNat_natToNode : ∀ n : ℕ, nodeToNat (natToNode n) = n
  | 0 => by simp [natToNode, nodeToNat]
  | n + 1 => by
    rw [natToNode]
    have ih := nodeToNat_natToNode (n / 2)
    split_ifs with h <;> simp [nodeToNat, ih] <;> omega

lemma nodeToNat_bounds : ∀ t : Node,
    2 ^ t.length ≤ nodeToNat t + 1 ∧ nodeToNat t + 1 < 2 ^ (t.length + 1)
  | [] => by simp [nodeToNat]
  | false :: t => by
    rcases nodeToNat_bounds t with ⟨h1, h2⟩
    simp only [List.length_cons, nodeToNat, pow_succ]; omega
  | true :: t => by
    rcases nodeToNat_bounds t with ⟨h1, h2⟩
    simp only [List.length_cons, nodeToNat, pow_succ]; omega

lemma nodeToNat_lt_of_length_lt {s t : Node} (h : s.length < t.length) :
    nodeToNat s < nodeToNat t := by
  have hs := (nodeToNat_bounds s).2
  have ht := (nodeToNat_bounds t).1
  have hp : 2 ^ (s.length + 1) ≤ 2 ^ t.length := Nat.pow_le_pow_right (by omega) h
  omega

def bfsEquiv : ℕ ≃ Node where
  toFun := natToNode
  invFun := nodeToNat
  left_inv := nodeToNat_natToNode
  right_inv := natToNode_nodeToNat

lemma expansion_bfs (x : TreeSpace) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, coordCLM (bfsEquiv i) x • basisVec (bfsEquiv i))
      atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp x.2.2) (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨2 ^ (N + 1), fun n hn ↦ ?_⟩
  let m := (natToNode n).length
  have hmN : N < m := by
    have hb := (nodeToNat_bounds (natToNode n)).2
    rw [nodeToNat_natToNode] at hb
    by_contra hle
    push Not at hle
    have hm_le : m + 1 ≤ N + 1 := Nat.succ_le_succ hle
    have hp : 2 ^ (m + 1) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) hm_le
    linarith
  let S : Set Node := {t : Node | n ≤ nodeToNat t}
  have hdiff : (x - ∑ i ∈ range n, coordCLM (bfsEquiv i) x • basisVec (bfsEquiv i)).1 =
      tailVec m (tailVec N x.1) +
      maskVec (S ∩ {t : Node | t.length = m}) (tailVec N x.1) := by
    classical
    funext t
    have hsum : (∑ i ∈ range n, coordCLM (bfsEquiv i) x • basisVec (bfsEquiv i)).1 t =
        if nodeToNat t < n then x.1 t else 0 := by
      have heval : ∀ s : Finset ℕ,
          (∑ i ∈ s, coordCLM (bfsEquiv i) x • basisVec (bfsEquiv i)).1 t =
          ∑ i ∈ s, x.1 (natToNode i) * basisFun (natToNode i) t := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha]
          change x.1 (natToNode a) * basisFun (natToNode a) t + _ = _
          rw [ih]
      rw [heval]
      split_ifs with hlt
      · rw [sum_eq_single (nodeToNat t)]
        · simp [basisFun, natToNode_nodeToNat]
        · intro i _ hne
          have : t ≠ natToNode i := fun he ↦ hne (by rw [he, nodeToNat_natToNode])
          simp [basisFun, this]
        · intro hnot; exact absurd (mem_range.mpr hlt) hnot
      · refine sum_eq_zero fun i hi ↦ ?_
        have hi' : i < n := mem_range.mp hi
        have : t ≠ natToNode i := fun he ↦ hlt (by rw [he, nodeToNat_natToNode]; exact hi')
        simp [basisFun, this]
    change x.1 t - (∑ i ∈ range n, coordCLM (bfsEquiv i) x • basisVec (bfsEquiv i)).1 t = _
    rw [hsum]
    by_cases hlt : nodeToNat t < n
    · have hlen_le : t.length ≤ m := by
        by_contra hgt
        have := nodeToNat_lt_of_length_lt (s := natToNode n) (t := t) (by omega)
        rw [nodeToNat_natToNode] at this
        omega
      have hnS : t ∉ S := by simp [S, hlt]
      have hnlen : ¬ m < t.length := by omega
      simp [hlt, tailVec, maskVec, hnlen, hnS]
    · have hge : n ≤ nodeToNat t := le_of_not_gt hlt
      have hlen_ge : m ≤ t.length := by
        by_contra hlt'
        have := nodeToNat_lt_of_length_lt (s := t) (t := natToNode n) (by omega)
        rw [nodeToNat_natToNode] at this
        omega
      have htN : N < t.length := lt_of_lt_of_le hmN hlen_ge
      have hS : t ∈ S := hge
      by_cases heq : t.length = m
      · have hnlen : ¬ m < t.length := by omega
        rw [if_neg hlt]
        change x.1 t - 0 = tailVec m (tailVec N x.1) t +
          maskVec (S ∩ {s : Node | s.length = m}) (tailVec N x.1) t
        have hmem : t ∈ S ∩ {s : Node | s.length = m} := ⟨hS, heq⟩
        rw [maskVec_of_mem _ hmem]; simp [tailVec, hnlen, htN]
      · have hgt : m < t.length := by omega
        rw [if_neg hlt]
        change x.1 t - 0 = tailVec m (tailVec N x.1) t +
          maskVec (S ∩ {s : Node | s.length = m}) (tailVec N x.1) t
        have hnot : t ∉ S ∩ {s : Node | s.length = m} := fun h ↦ heq h.2
        rw [maskVec_of_notMem _ hnot]; simp [tailVec, hgt, htN]
  have htN_bd : NormBound (tailVec N x.1) (rawNorm (tailVec N x.1)) :=
    normBound_rawNorm ⟨_, normBound_tailVec N x.normBound⟩
  have hdist_le : dist (∑ i ∈ range n, coordCLM (bfsEquiv i) x • basisVec (bfsEquiv i)) x ≤
      2 * rawNorm (tailVec N x.1) := by
    rw [dist_comm, dist_eq_norm, TreeSpace.norm_def, hdiff, two_mul]
    exact rawNorm_le (normBound_add (normBound_tailVec m htN_bd)
      (normBound_single_level m S htN_bd))
  have hrN : rawNorm (tailVec N x.1) < ε / 2 := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg htN_bd.1] at this
  linarith

noncomputable def treeBasis : OMA.S_mo_513068.TreeBasis ℝ TreeSpace where
  vector := basisVec
  coord := coordCLM
  enumeration := bfsEquiv
  biorthogonal _ _ := rfl
  expansion := expansion_bfs
  projection := regionProj
  projection_coord S hS x t := by
    classical
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · change maskVec S x.1 t = x.1 t; simp [maskVec, ht]
    · change maskVec S x.1 t = 0; simp [maskVec, ht]
  uniform_bound := ⟨1, fun S hS ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

lemma projectBranch_apply (σ : ℕ → Bool) (x : TreeSpace) (t : Node)
    [Decidable (t ∈ OMA.S_mo_513068.branch σ)] :
    (treeBasis.projectBranch σ x).1 t =
      if t ∈ OMA.S_mo_513068.branch σ then x.1 t else 0 := by
  have hc := treeBasis.projection_coord (OMA.S_mo_513068.branch σ)
    (Or.inr (Or.inr ⟨1, fun _ ↦ σ, by ext s; simp⟩)) x t
  split_ifs with ht
  · exact hc.1 ht
  · exact hc.2 ht

/-! ## Section 4: Upper 2-estimate, shrinking basis, separable dual, and absence of `ℓ¹` -/

lemma disjoint_band_upper2 {K : ℕ} (N : ℕ → ℕ) (hN : Monotone N) (u : Fin K → TreeSpace)
    (hsupp : ∀ (j : Fin K) (t : Node), (u j).1 t ≠ 0 → N j.1 < t.length ∧ t.length ≤ N (j.1 + 1)) :
    ‖∑ j : Fin K, u j‖ ≤ Real.sqrt (∑ j : Fin K, ‖u j‖ ^ 2) := by
  let R := Real.sqrt (∑ j : Fin K, ‖u j‖ ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ∑ j : Fin K, ‖u j‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun j _ ↦ sq_nonneg ‖u j‖)
  have hdisj : ∀ {i j : Fin K} {t : Node}, i ≠ j → (u i).1 t ≠ 0 → (u j).1 t = 0 := by
    intro i j t hij hi
    by_contra hj
    rcases hsupp i t hi with ⟨hi1, hi2⟩
    rcases hsupp j t hj with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : N (i.1 + 1) ≤ N j.1 := hN (Nat.succ_le_of_lt hlt); omega
    · have hle : N (j.1 + 1) ≤ N i.1 := hN (Nat.succ_le_of_lt hgt); omega
  have hval : ∀ t : Node, (∑ j : Fin K, u j).1 t = ∑ j : Fin K, (u j).1 t := by
    intro t
    have : ∀ s : Finset (Fin K), (∑ j ∈ s, u j).1 t = ∑ j ∈ s, (u j).1 t := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]
        change (u a).1 t + (∑ j ∈ s, u j).1 t = _
        rw [ih]
    exact this univ
  apply TreeSpace.norm_le
  refine ⟨hR, fun t ↦ ?_, fun σ a b ↦ ?_, fun s ↦ ?_⟩
  · rw [hval t]
    by_cases hex : ∃ j : Fin K, (u j).1 t ≠ 0
    · rcases hex with ⟨j₀, hj₀⟩
      rw [sum_eq_single j₀ (fun j _ hj ↦ hdisj hj.symm hj₀) (fun h ↦ absurd (mem_univ j₀) h)]
      refine le_trans ((u j₀).apply_le_norm t) ?_
      rw [← Real.sqrt_sq (norm_nonneg (u j₀))]
      exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ j₀))
    · push Not at hex; simp [hex, hR]
  · unfold branchQuot
    split_ifs with hw
    · exact hR
    · have hpos : 0 < Real.sqrt (weightSqSum σ a b) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a b) (Ne.symm hw))
      rw [div_le_iff₀ hpos]
      let J : Fin K → Finset ℕ := fun j ↦
        (Icc a b).filter fun k ↦ N j.1 < activeLen k ∧ activeLen k ≤ N (j.1 + 1)
      have hJdisj : ∀ i j : Fin K, i ≠ j → Disjoint (J i) (J j) := by
        intro i j hij
        rw [disjoint_left]
        intro k hki hkj
        rcases (mem_filter.mp hki).2 with ⟨hi1, hi2⟩
        rcases (mem_filter.mp hkj).2 with ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hle : N (i.1 + 1) ≤ N j.1 := hN (Nat.succ_le_of_lt hlt); omega
        · have hle : N (j.1 + 1) ≤ N i.1 := hN (Nat.succ_le_of_lt hgt); omega
      let W : Fin K → ℝ := fun j ↦ ∑ k ∈ J j, blockWeight σ k ^ 2
      have hW_nn : ∀ j, 0 ≤ W j := fun j ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
      have hW_sum : ∑ j : Fin K, W j ≤ weightSqSum σ a b := by
        rw [← sum_biUnion fun i _ j _ hij ↦ hJdisj i j hij]
        exact sum_le_sum_of_subset_of_nonneg
          (biUnion_subset.mpr fun j _ ↦ filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      have hJ_bound : ∀ j : Fin K,
          |∑ k ∈ Icc a b, blockWeight σ k * (u j).1 (prefixNode σ (activeLen k))| ≤
            ‖u j‖ * Real.sqrt (W j) := by
        intro j
        by_cases hJne : (J j).Nonempty
        · let a' := (J j).min' hJne
          let b' := (J j).max' hJne
          have hJeq : J j = Icc a' b' := by
            ext k
            simp only [J, mem_filter, mem_Icc]
            constructor
            · intro hk
              exact ⟨min'_le (J j) k (mem_filter.mpr ⟨mem_Icc.mpr hk.1, hk.2⟩),
                le_max' (J j) k (mem_filter.mpr ⟨mem_Icc.mpr hk.1, hk.2⟩)⟩
            · rintro ⟨hk1, hk2⟩
              have hmin := mem_filter.mp (min'_mem (J j) hJne)
              have hmax := mem_filter.mp (max'_mem (J j) hJne)
              exact ⟨⟨le_trans (mem_Icc.mp hmin.1).1 hk1, le_trans hk2 (mem_Icc.mp hmax.1).2⟩,
                lt_of_lt_of_le hmin.2.1 (activeLen_strictMono.monotone hk1),
                le_trans (activeLen_strictMono.monotone hk2) hmax.2.2⟩
          have hrestrict : ∑ k ∈ Icc a b, blockWeight σ k * (u j).1 (prefixNode σ (activeLen k)) =
              ∑ k ∈ Icc a' b', blockWeight σ k * (u j).1 (prefixNode σ (activeLen k)) := by
            have hJsub : J j ⊆ Icc a b := filter_subset _ _
            rw [← hJeq, ← sum_subset hJsub]
            intro k hk hnot
            by_cases h0' : (u j).1 (prefixNode σ (activeLen k)) = 0
            · simp [h0']
            · have hbnd := hsupp j _ h0'
              simp only [prefixNode_length] at hbnd
              exact absurd (mem_filter.mpr ⟨hk, hbnd⟩) hnot
          have hWeq : W j = weightSqSum σ a' b' := by simp [W, hJeq, weightSqSum]
          rw [hrestrict, hWeq]
          exact abs_branch_sum_le (u j).1 σ a' b' ((u j).normBound.2.2.1 σ a' b')
        · rw [not_nonempty_iff_eq_empty] at hJne
          have hs0 : ∑ k ∈ Icc a b, blockWeight σ k * (u j).1 (prefixNode σ (activeLen k)) = 0 := by
            refine sum_eq_zero fun k hk ↦ ?_
            by_cases h0' : (u j).1 (prefixNode σ (activeLen k)) = 0
            · simp [h0']
            · have hbnd := hsupp j _ h0'
              simp only [prefixNode_length] at hbnd
              have : k ∈ J j := mem_filter.mpr ⟨hk, hbnd⟩
              rw [hJne] at this; cases this
          simp [hs0, W, hJne]
      have hswap : ∑ k ∈ Icc a b, blockWeight σ k * (∑ j : Fin K, u j).1 (prefixNode σ (activeLen k)) =
          ∑ j : Fin K, ∑ k ∈ Icc a b, blockWeight σ k * (u j).1 (prefixNode σ (activeLen k)) := by
        simp_rw [hval, mul_sum]
        exact sum_comm
      rw [hswap]
      calc |∑ j : Fin K, ∑ k ∈ Icc a b, blockWeight σ k * (u j).1 (prefixNode σ (activeLen k))|
          ≤ ∑ j : Fin K, |∑ k ∈ Icc a b, blockWeight σ k * (u j).1 (prefixNode σ (activeLen k))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin K, ‖u j‖ * Real.sqrt (W j) := sum_le_sum fun j _ ↦ hJ_bound j
        _ ≤ |∑ j : Fin K, ‖u j‖ * Real.sqrt (W j)| := le_abs_self _
        _ ≤ Real.sqrt (∑ j : Fin K, ‖u j‖ ^ 2) * Real.sqrt (∑ j : Fin K, Real.sqrt (W j) ^ 2) :=
            abs_sum_mul_le_sqrt univ (fun j ↦ ‖u j‖) (fun j ↦ Real.sqrt (W j))
        _ = R * Real.sqrt (∑ j : Fin K, W j) := by
            congr 2; exact sum_congr rfl fun j _ ↦ Real.sq_sqrt (hW_nn j)
        _ ≤ R * Real.sqrt (weightSqSum σ a b) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_sum) hR
  · have hpoint : ∀ t : Node, ((∑ j : Fin K, u j).1 t) ^ 2 = ∑ j : Fin K, ((u j).1 t) ^ 2 := by
      intro t
      rw [hval t]
      by_cases hex : ∃ j : Fin K, (u j).1 t ≠ 0
      · rcases hex with ⟨j₀, hj₀⟩
        rw [sum_eq_single j₀ (fun j _ hj ↦ hdisj hj.symm hj₀) (fun h ↦ absurd (mem_univ j₀) h),
          sum_eq_single j₀ (fun j _ hj ↦ by simp [hdisj hj.symm hj₀])
            (fun h ↦ absurd (mem_univ j₀) h)]
      · push Not at hex; simp [hex]
    have hlvl : ∑ k ∈ s, levelSq (∑ j : Fin K, u j).1 k =
        ∑ j : Fin K, ∑ k ∈ s, levelSq (u j).1 k := by
      have : ∀ k, levelSq (∑ j : Fin K, u j).1 k = ∑ j : Fin K, levelSq (u j).1 k := by
        intro k
        simp only [levelSq, hpoint, ← sum_div]
        rw [sum_comm]
      simp_rw [this]
      exact sum_comm
    rw [hlvl, hRsq]
    exact sum_le_sum fun j _ ↦ (u j).normBound.2.2.2 s

noncomputable def levelProj (n : ℕ) : TreeSpace →L[ℝ] TreeSpace :=
  regionProj {t : Node | t.length ≤ n} (Or.inl ⟨n, rfl⟩)

lemma levelProj_apply (n : ℕ) (x : TreeSpace) (t : Node) :
    (levelProj n x).1 t = if t.length ≤ n then x.1 t else 0 := by
  change maskVec {s : Node | s.length ≤ n} x.1 t = _
  by_cases h : t.length ≤ n
  · rw [maskVec_of_mem _ h, if_pos h]
  · rw [maskVec_of_notMem _ h, if_neg h]

lemma norm_levelProj_le (n : ℕ) (x : TreeSpace) : ‖levelProj n x‖ ≤ ‖x‖ :=
  rawNorm_le (normBound_mask_treeRegion (Or.inl ⟨n, rfl⟩) x.normBound)

lemma dual_shrinking (φ : TreeSpace →L[ℝ] ℝ) :
    Tendsto (fun n : ℕ ↦ ‖φ - φ.comp (levelProj n)‖) atTop (𝓝 0) := by
  have htail_zero : ∀ ε > 0, ∃ N : ℕ, ∀ u : TreeSpace,
      ‖u‖ ≤ 1 → (∀ t : Node, t.length ≤ N → u.1 t = 0) → |φ u| ≤ ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hstep : ∀ N : ℕ, ∃ (M : ℕ) (v : TreeSpace),
        N < M ∧ ‖v‖ ≤ 1 ∧
        (∀ t : Node, v.1 t ≠ 0 → N < t.length ∧ t.length ≤ M) ∧ ε / 2 ≤ φ v := by
      intro N
      rcases hno N with ⟨u, hu1, hvan, hφu⟩
      let u' : TreeSpace := if 0 ≤ φ u then u else -u
      have hu'1 : ‖u'‖ ≤ 1 := by dsimp [u']; split_ifs <;> simpa [norm_neg] using hu1
      have hu'van : ∀ t : Node, t.length ≤ N → u'.1 t = 0 := by
        intro t ht; dsimp [u']; split_ifs
        · exact hvan t ht
        · change -(u.1 t) = 0; simp [hvan t ht]
      have hφu' : ε < φ u' := by
        dsimp [u']
        split_ifs with h
        · rwa [abs_of_nonneg h] at hφu
        · rw [map_neg, ← abs_of_neg (lt_of_not_ge h)]; exact hφu
      have hlim : Tendsto (fun m ↦ ‖u' - levelProj m u'‖) atTop (𝓝 0) := by
        refine (u'.2.2).congr fun m ↦ ?_
        have heq : tailVec m u'.1 = (u' - levelProj m u').1 := by
          classical
          funext t
          show tailVec m u'.1 t = u'.1 t - (levelProj m u').1 t
          rw [tailVec, levelProj_apply]
          by_cases h : t.length ≤ m
          · have : ¬ m < t.length := by omega
            simp [h, this]
          · have : m < t.length := by omega
            simp [h, this]
        rw [heq]; rfl
      have hφlim : Tendsto (fun m ↦ φ (levelProj m u')) atTop (𝓝 (φ u')) := by
        have hsub : Tendsto (fun m ↦ φ u' - φ (levelProj m u')) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr <|
            squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
              simpa [Real.norm_eq_abs, map_sub] using φ.le_opNorm (u' - levelProj m u'))
              (by simpa [mul_zero] using hlim.const_mul ‖φ‖)
        simpa using (tendsto_const_nhds (x := φ u')).sub hsub
      have hev : ∀ᶠ m in atTop, ε / 2 ≤ φ (levelProj m u') :=
        (hφlim.eventually (lt_mem_nhds (by linarith : ε / 2 < φ u'))).mono fun _ h ↦ le_of_lt h
      rcases (hev.and (eventually_gt_atTop N)).exists with ⟨M, hφM, hMN⟩
      refine ⟨M, levelProj M u', hMN, le_trans (norm_levelProj_le M u') hu'1, fun t ht ↦ ?_, hφM⟩
      classical
      rw [levelProj_apply] at ht
      split_ifs at ht with hle
      · refine ⟨?_, hle⟩
        by_contra hleN
        exact ht (hu'van t (by omega))
      · exact absurd rfl ht
    choose nextM nextV hlt hnorm hsupp hφge using hstep
    let Nseq : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ acc ↦ nextM acc) k
    have hNmono : Monotone Nseq :=
      monotone_nat_of_le_succ fun k ↦ le_of_lt (hlt (Nseq k))
    have hsq_sum : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) := by
      have h2 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      exact h2.congr fun k ↦ by push_cast; rw [one_div_pow]
    let S2 : ℝ := ∑' k : ℕ, (1 / ((k : ℝ) + 1)) ^ 2
    have hharm_bound : ∀ K : ℕ, ∑ k ∈ range K, (1 / ((k : ℝ) + 1)) ≤
        (2 / ε) * (‖φ‖ * Real.sqrt S2) := by
      intro K
      let w : Fin K → TreeSpace := fun j ↦ (1 / ((j.1 : ℝ) + 1)) • nextV (Nseq j.1)
      have hw_norm : ‖∑ j : Fin K, w j‖ ≤ Real.sqrt S2 := by
        refine le_trans (disjoint_band_upper2 Nseq hNmono w fun j t ht ↦ ?_) (Real.sqrt_le_sqrt ?_)
        · change (1 / ((j.1 : ℝ) + 1)) * (nextV (Nseq j.1)).1 t ≠ 0 at ht
          exact hsupp (Nseq j.1) t (right_ne_zero_of_mul ht)
        · calc ∑ j : Fin K, ‖w j‖ ^ 2
              ≤ ∑ j : Fin K, (1 / ((j.1 : ℝ) + 1)) ^ 2 := by
                refine sum_le_sum fun j _ ↦ ?_
                have hwn : ‖w j‖ ≤ 1 / ((j.1 : ℝ) + 1) := by
                  dsimp [w]
                  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                  exact mul_le_of_le_one_right (by positivity) (hnorm _)
                exact pow_le_pow_left₀ (norm_nonneg _) hwn 2
            _ = ∑ k ∈ range K, (1 / ((k : ℝ) + 1)) ^ 2 :=
                Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) K
            _ ≤ S2 := hsq_sum.sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _
      have hφw_low : (ε / 2) * ∑ k ∈ range K, (1 / ((k : ℝ) + 1)) ≤ φ (∑ j : Fin K, w j) := by
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range, map_sum]
        refine sum_le_sum fun j _ ↦ ?_
        dsimp [w]
        rw [map_smul, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hφge _) (by positivity)
      have hφw_up : φ (∑ j : Fin K, w j) ≤ ‖φ‖ * Real.sqrt S2 :=
        le_trans (le_trans (le_abs_self _) (φ.le_opNorm _))
          (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg φ))
      have hcomb : (ε / 2) * ∑ k ∈ range K, (1 / ((k : ℝ) + 1)) ≤ ‖φ‖ * Real.sqrt S2 :=
        le_trans hφw_low hφw_up
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
    have hsumm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
      summable_of_sum_range_le (fun _ ↦ by positivity) hharm_bound
    have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsumm)
    exact Real.not_summable_one_div_natCast hshift
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases htail_zero (ε / 3) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hop : ‖φ - φ.comp (levelProj n)‖ ≤ 2 * (ε / 3) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
    by_cases hx : ‖x‖ = 0
    · simp [norm_eq_zero.mp hx]
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      let u : TreeSpace := (2 * ‖x‖)⁻¹ • (x - levelProj n x)
      have hu1 : ‖u‖ ≤ 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h2 : ‖x - levelProj n x‖ ≤ 2 * ‖x‖ := by
          linarith [norm_sub_le x (levelProj n x), norm_levelProj_le n x]
        calc (2 * ‖x‖)⁻¹ * ‖x - levelProj n x‖
            ≤ (2 * ‖x‖)⁻¹ * (2 * ‖x‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      have hvan : ∀ t : Node, t.length ≤ N → u.1 t = 0 := by
        intro t ht
        classical
        have htn : t.length ≤ n := le_trans ht hn
        change (2 * ‖x‖)⁻¹ * (x.1 t - (levelProj n x).1 t) = 0
        rw [levelProj_apply]
        simp [htn]
      have hφu : |φ u| ≤ ε / 3 := hN u hu1 hvan
      have hid : (φ - φ.comp (levelProj n)) x = (2 * ‖x‖) * φ u := by
        dsimp [u]
        rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub,
          map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos (by positivity)]
      calc 2 * ‖x‖ * |φ u| ≤ 2 * ‖x‖ * (ε / 3) :=
            mul_le_mul_of_nonneg_left hφu (by positivity)
        _ = 2 * (ε / 3) * ‖x‖ := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

lemma levelProj_eq_sum (n : ℕ) (x : TreeSpace) :
    levelProj n x = ∑ t ∈ (range (n + 1)).biUnion levelNodes, x.1 t • basisVec t := by
  classical
  apply TreeSpace.ext
  intro s
  let F := (range (n + 1)).biUnion levelNodes
  have hmem : s ∈ F ↔ s.length ≤ n := by
    simp only [F, mem_biUnion, mem_range, mem_levelNodes]
    exact ⟨fun ⟨m, hm, hs⟩ ↦ by omega, fun h ↦ ⟨s.length, by omega, rfl⟩⟩
  have heval : ∀ G : Finset Node,
      (∑ t ∈ G, x.1 t • basisVec t).1 s = ∑ t ∈ G, x.1 t * basisFun t s := by
    intro G
    induction G using Finset.induction_on with
    | empty => rfl
    | @insert a G ha ih =>
      rw [sum_insert ha, sum_insert ha]
      change x.1 a * basisFun a s + _ = _
      rw [ih]
  rw [levelProj_apply]
  rw [heval]
  split_ifs with hle
  · rw [sum_eq_single s]
    · simp [basisFun]
    · intro t _ hne; simp [basisFun, Ne.symm hne]
    · intro hn; exact absurd (hmem.mpr hle) hn
  · refine (sum_eq_zero fun t ht ↦ ?_).symm
    have hne : s ≠ t := fun he ↦ hle (hmem.mp (he ▸ ht))
    simp [basisFun, hne]

lemma separableSpace_dual : TopologicalSpace.SeparableSpace (TreeSpace →L[ℝ] ℝ) := by
  classical
  let D : Set (TreeSpace →L[ℝ] ℝ) :=
    Set.range fun q : Node →₀ ℚ ↦ ∑ t ∈ q.support, (q t : ℝ) • coordCLM t
  have hcnt : D.Countable := Set.countable_range _
  refine ⟨⟨D, hcnt, fun φ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩⟩
  rcases (Metric.tendsto_atTop.mp (dual_shrinking φ)) (ε / 2) (by linarith) with ⟨n, hn⟩
  have hn' : ‖φ - φ.comp (levelProj n)‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn n le_rfl
  let F : Finset Node := (range (n + 1)).biUnion levelNodes
  have hFpos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
  have hδpos : (0 : ℝ) < (ε / 2) / ((F.card : ℝ) + 1) := by positivity
  choose qf hqf using fun t : Node ↦ exists_rat_near (φ (basisVec t)) hδpos
  let q : Node →₀ ℚ :=
    F.sum fun t ↦ Finsupp.single t (qf t)
  let ψ : TreeSpace →L[ℝ] ℝ := ∑ t ∈ q.support, (q t : ℝ) • coordCLM t
  have hψ_eq : ψ = ∑ t ∈ F, (qf t : ℝ) • coordCLM t := by
    have hsupp : q.support ⊆ F := by
      intro t ht
      by_contra hnot
      have : q t = 0 := by
        rw [Finsupp.finsetSum_apply]
        exact sum_eq_zero fun s hs ↦ by
          have hst : s ≠ t := fun h ↦ hnot (h ▸ hs)
          simp [Finsupp.single_apply, hst]
      exact (Finsupp.mem_support_iff.mp ht) this
    have hval : ∀ t ∈ F, q t = qf t := fun t ht ↦ by
      rw [Finsupp.finsetSum_apply, sum_eq_single t]
      · simp
      · intro s _ hst; simp [Finsupp.single_apply, hst]
      · intro hnot; exact absurd ht hnot
    dsimp [ψ]
    rw [sum_subset hsupp]
    · exact sum_congr rfl fun t ht ↦ by rw [hval t ht]
    · intro t _ hnot
      have : q t = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [this]
  have hφlp : φ.comp (levelProj n) = ∑ t ∈ F, φ (basisVec t) • coordCLM t := by
    ext x
    change φ (levelProj n x) = (∑ t ∈ F, φ (basisVec t) • coordCLM t) x
    rw [levelProj_eq_sum, map_sum, _root_.sum_apply]
    refine sum_congr rfl fun t _ ↦ ?_
    change φ (x.1 t • basisVec t) = (φ (basisVec t) • coordCLM t) x
    rw [map_smul]
    change x.1 t * φ (basisVec t) = φ (basisVec t) * x.1 t
    ring
  have hclose : ‖φ.comp (levelProj n) - ψ‖ ≤ ε / 2 := by
    rw [hφlp, hψ_eq, ← sum_sub_distrib]
    have hsub_eq : ∑ t ∈ F, (φ (basisVec t) • coordCLM t - (qf t : ℝ) • coordCLM t) =
        ∑ t ∈ F, (φ (basisVec t) - (qf t : ℝ)) • coordCLM t :=
      sum_congr rfl fun t _ ↦ (sub_smul _ _ _).symm
    rw [hsub_eq]
    calc ‖∑ t ∈ F, (φ (basisVec t) - (qf t : ℝ)) • coordCLM t‖
        ≤ ∑ t ∈ F, ‖(φ (basisVec t) - (qf t : ℝ)) • coordCLM t‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ F, (ε / 2) / ((F.card : ℝ) + 1) := by
          refine sum_le_sum fun t _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hc1 : ‖coordCLM t‖ ≤ 1 :=
            LinearMap.mkContinuous_norm_le _ zero_le_one fun x ↦ by simpa using x.apply_le_norm t
          calc |φ (basisVec t) - (qf t : ℝ)| * ‖coordCLM t‖
              ≤ |φ (basisVec t) - (qf t : ℝ)| * 1 :=
                mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
            _ ≤ (ε / 2) / ((F.card : ℝ) + 1) := by linarith [hqf t]
      _ = (F.card : ℝ) * ((ε / 2) / ((F.card : ℝ) + 1)) := by simp
      _ = (ε / 2) * ((F.card : ℝ) / ((F.card : ℝ) + 1)) := by ring
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hFpos).mpr (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  refine ⟨ψ, ⟨q, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have htri : ‖φ - ψ‖ ≤ ‖φ - φ.comp (levelProj n)‖ + ‖φ.comp (levelProj n) - ψ‖ :=
    norm_sub_le_norm_sub_add_norm_sub φ (φ.comp (levelProj n)) ψ
  linarith [hn', hclose]

lemma no_l1_subspace :
    ¬ ∃ W : Submodule ℝ TreeSpace, IsClosed (W : Set TreeSpace) ∧
      Nonempty (lp (fun _ : ℕ ↦ ℝ) 1 ≃L[ℝ] W) := by
  classical
  rintro ⟨W, _, ⟨Ψ⟩⟩
  haveI : TopologicalSpace.SeparableSpace (TreeSpace →L[ℝ] ℝ) := separableSpace_dual
  have hΨpos : 0 < ‖(Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W)‖ := by
    refine lt_of_le_of_ne (norm_nonneg (Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W)) (Ne.symm fun hz ↦ ?_)
    let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have h0 : Ψ e0 = 0 := by
      have := (Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W).le_opNorm e0
      rw [hz, zero_mul] at this
      exact norm_le_zero_iff.mp this
    have : e0 = 0 := Ψ.injective (by simpa using h0)
    simp [this] at he0
  let fSet : Set ℕ → (lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ) := fun A ↦
    LinearMap.mkContinuous
      { toFun := fun a ↦ ∑' n : ℕ, if n ∈ A then a n else 0
        map_add' := fun a b ↦ by
          have h1p : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
          have ha : Summable (fun n : ℕ ↦ if n ∈ A then a n else 0) :=
            Summable.of_norm_bounded (by simpa using (lp.memℓp a).summable h1p) fun n ↦ by
              split_ifs <;> simp
          have hb : Summable (fun n : ℕ ↦ if n ∈ A then b n else 0) :=
            Summable.of_norm_bounded (by simpa using (lp.memℓp b).summable h1p) fun n ↦ by
              split_ifs <;> simp
          rw [← ha.tsum_add hb]
          congr 1; funext n; split_ifs <;> simp
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
          congr 1; funext n; split_ifs <;> simp }
      1 (fun a ↦ by
        have hsumm : Summable (fun n : ℕ ↦ ‖a n‖) := by
          simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
        have htsum : ∑' n : ℕ, ‖a n‖ = ‖a‖ := by
          simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a).symm
        have hsub : Summable (fun n : ℕ ↦ ‖if n ∈ A then a n else 0‖) :=
          hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by split_ifs <;> simp
        rw [one_mul]
        calc ‖∑' n : ℕ, if n ∈ A then a n else 0‖
            ≤ ∑' n : ℕ, ‖if n ∈ A then a n else 0‖ := norm_tsum_le_tsum_norm hsub
          _ ≤ ∑' n : ℕ, ‖a n‖ := hsub.tsum_le_tsum (fun n ↦ by split_ifs <;> simp) hsumm
          _ = ‖a‖ := htsum)
  choose g hg_ext _ using fun A : Set ℕ ↦
    exists_extension_norm_eq W ((fSet A).comp (Ψ.symm : W →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1))
  let δ : ℝ := 1 / ‖(Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W)‖
  have hδ : 0 < δ := div_pos one_pos hΨpos
  have hsep : Pairwise fun A B : Set ℕ ↦ δ ≤ dist (g A) (g B) := by
    intro A B hAB
    have hdiff : ∃ n : ℕ, (n ∈ A ∧ n ∉ B) ∨ (n ∉ A ∧ n ∈ B) := by
      by_contra h
      apply hAB; ext n; constructor <;> intro hn
      · by_contra hnB; exact h ⟨n, Or.inl ⟨hn, hnB⟩⟩
      · by_contra hnA; exact h ⟨n, Or.inr ⟨hnA, hn⟩⟩
    rcases hdiff with ⟨n, hn⟩
    let en : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 n (1 : ℝ)
    have hen : ‖en‖ = 1 := by simp [en]
    let w : W := Ψ en
    have hw : ‖(w : TreeSpace)‖ ≤ ‖(Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W)‖ := by
      simpa [w, hen] using (Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W).le_opNorm en
    have hval : |g A (w : TreeSpace) - g B (w : TreeSpace)| = 1 := by
      rw [hg_ext A w, hg_ext B w]
      simp only [ContinuousLinearMap.comp_apply, w, ContinuousLinearEquiv.symm_apply_apply]
      have hA : fSet A en = if n ∈ A then 1 else 0 := by
        change (∑' k : ℕ, if k ∈ A then en k else 0) = _
        rw [tsum_eq_single n]
        · simp [en]
        · intro k hk; simp [en, lp.single_apply, hk]
      have hB : fSet B en = if n ∈ B then 1 else 0 := by
        change (∑' k : ℕ, if k ∈ B then en k else 0) = _
        rw [tsum_eq_single n]
        · simp [en]
        · intro k hk; simp [en, lp.single_apply, hk]
      have hsymm : (Ψ.symm : W →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) (Ψ en) = en := Ψ.symm_apply_apply en
      rw [hsymm, hA, hB]
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hle : (1 : ℝ) ≤ ‖g A - g B‖ * ‖(Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W)‖ := by
      calc (1 : ℝ) = |(g A - g B) (w : TreeSpace)| := hval.symm
        _ ≤ ‖g A - g B‖ * ‖(w : TreeSpace)‖ := (g A - g B).le_opNorm _
        _ ≤ ‖g A - g B‖ * ‖(Ψ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] W)‖ :=
            mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    rw [dist_eq_norm]
    exact (div_le_iff₀ hΨpos).mpr hle
  rcases TopologicalSpace.exists_countable_dense (TreeSpace →L[ℝ] ℝ) with ⟨D, hDcnt, hDdense⟩
  choose pick hpick_D hpick_ball using fun A : Set ℕ ↦
    Metric.mem_closure_iff.mp (hDdense.closure_eq ▸ Set.mem_univ (g A)) (δ / 3) (by linarith)
  have hinj : Function.Injective (fun A : Set ℕ ↦ (⟨pick A, hpick_D A⟩ : D)) := by
    intro A B h
    have heq : pick A = pick B := congrArg Subtype.val h
    by_contra hne
    have hd := hsep hne
    have h1 : dist (g A) (pick B) < δ / 3 := heq ▸ hpick_ball A
    have h2 : dist (pick B) (g B) < δ / 3 := by rw [dist_comm]; exact hpick_ball B
    linarith [dist_triangle (g A) (pick B) (g B)]
  haveI : Countable D := hDcnt.to_subtype
  have hcnt_set : Countable (Set ℕ) := Function.Injective.countable hinj
  rcases exists_surjective_nat (Set ℕ) with ⟨F, hF⟩
  exact Function.cantor_surjective F hF

/-! ## Section 5: Rademacher Hilbert subspace `Y ≅ ℓ²(ℕ)` and exact branch projections -/

abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

lemma l2_summable (a : L2) : Summable (fun k : ℕ ↦ (a k) ^ 2) := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

lemma l2_tsum_eq (a : L2) : ∑' k : ℕ, (a k) ^ 2 = ‖a‖ ^ 2 := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  have hnn : 0 ≤ ∑' k : ℕ, (a k) ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (a k)
  have h2 : ‖a‖ = (∑' k : ℕ, (a k) ^ 2) ^ ((1 : ℝ) / 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [h2, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

lemma l2_coord_le (a : L2) (k : ℕ) : |a k| ≤ ‖a‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg a), ← l2_tsum_eq a]
  exact Real.sqrt_le_sqrt ((l2_summable a).le_tsum k fun _ _ ↦ sq_nonneg _)

noncomputable def radFun (a : ℕ → ℝ) (t : Node) : ℝ :=
  match (List.range (t.length + 1)).find? (fun k ↦ activeLen k == t.length) with
  | none => 0
  | some k => if 0 < blockWeight (nodeBit t) k then a k * blockSign (nodeBit t) k else 0

lemma activeLen_le (k : ℕ) : k < activeLen k := by
  rw [activeLen_eq]; omega

lemma radFun_of_activeLen (a : ℕ → ℝ) (k : ℕ) {t : Node} (ht : t.length = activeLen k) :
    radFun a t = if 0 < blockWeight (nodeBit t) k then a k * blockSign (nodeBit t) k else 0 := by
  unfold radFun
  have hex : ∃ m ∈ (List.range (t.length + 1)), (activeLen m == t.length) = true :=
    ⟨k, List.mem_range.mpr (by rw [ht]; exact Nat.lt_trans (activeLen_le k) (Nat.lt_succ_self _)),
      beq_iff_eq.mpr ht.symm⟩
  change (match (List.range (t.length + 1)).find? (fun m ↦ activeLen m == t.length) with
    | none => 0
    | some m => if 0 < blockWeight (nodeBit t) m then a m * blockSign (nodeBit t) m else 0) = _
  cases hf : (List.range (t.length + 1)).find? (fun m ↦ activeLen m == t.length) with
  | none =>
    rw [List.find?_eq_none] at hf
    rcases hex with ⟨m, hm, hmt⟩
    exact absurd hmt (by simp [hf m hm])
  | some m =>
    have hm : activeLen m = t.length := of_decide_eq_true (by simpa using List.find?_some hf)
    have hmk : m = k := activeLen_strictMono.injective (hm.trans ht)
    subst hmk; rfl

lemma radFun_of_not_activeLen (a : ℕ → ℝ) {t : Node} (ht : ∀ k, activeLen k ≠ t.length) :
    radFun a t = 0 := by
  change (match (List.range (t.length + 1)).find? (fun m ↦ activeLen m == t.length) with
    | none => 0
    | some m => if 0 < blockWeight (nodeBit t) m then a m * blockSign (nodeBit t) m else 0) = 0
  cases hf : (List.range (t.length + 1)).find? (fun m ↦ activeLen m == t.length) with
  | none => rfl
  | some m => exact absurd (beq_iff_eq.mp (List.find?_some (p := fun m ↦ activeLen m == t.length) hf)) (ht m)

lemma radFun_prefix (a : ℕ → ℝ) (σ : ℕ → Bool) (k : ℕ) :
    radFun a (prefixNode σ (activeLen k)) =
      if 0 < blockWeight σ k then a k * blockSign σ k else 0 := by
  rw [radFun_of_activeLen a k (prefixNode_length σ (activeLen k)),
    blockWeight_nodeBit_prefix, blockSign_nodeBit_prefix]

lemma levelSq_radFun (a : ℕ → ℝ) (k : ℕ) : levelSq (radFun a) k = (a k) ^ 2 := by
  unfold levelSq
  have hterm : ∀ t ∈ activeNodes k, (radFun a t) ^ 2 = (a k) ^ 2 := by
    intro t ht
    rcases (mem_activeNodes k t).mp ht with ⟨hlen, hpos⟩
    rw [radFun_of_activeLen a k hlen, if_pos hpos, mul_pow, blockSign_sq, mul_one]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (activeNodes_card_pos k).ne')]

lemma normBound_radFun {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsq : ∀ s : Finset ℕ, ∑ k ∈ s, (a k) ^ 2 ≤ M ^ 2) :
    NormBound (radFun a) M := by
  have hpt : ∀ k, |a k| ≤ M := fun k ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨hM, by simpa using hsq {k}⟩
  refine ⟨hM, fun t ↦ ?_, fun σ a₀ b₀ ↦ ?_, fun s ↦ ?_⟩
  · by_cases hk : ∃ k, activeLen k = t.length
    · rcases hk with ⟨k, hk⟩
      rw [radFun_of_activeLen a k hk.symm]
      split_ifs
      · rw [abs_mul, abs_blockSign, mul_one]; exact hpt k
      · simp [hM]
    · push Not at hk
      rw [radFun_of_not_activeLen a hk, abs_zero]; exact hM
  · unfold branchQuot
    split_ifs with hw
    · exact hM
    · have hpos : 0 < Real.sqrt (weightSqSum σ a₀ b₀) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a₀ b₀) (Ne.symm hw))
      rw [div_le_iff₀ hpos]
      have hsimp : ∑ k ∈ Icc a₀ b₀, blockWeight σ k * radFun a (prefixNode σ (activeLen k)) =
          ∑ k ∈ Icc a₀ b₀, blockWeight σ k * (a k * blockSign σ k) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [radFun_prefix]
        split_ifs with hp
        · rfl
        · have hz : blockWeight σ k = 0 :=
            le_antisymm (le_of_not_gt hp) (blockWeight_nonneg σ k)
          simp [hz]
      rw [hsimp]
      calc |∑ k ∈ Icc a₀ b₀, blockWeight σ k * (a k * blockSign σ k)|
          ≤ Real.sqrt (weightSqSum σ a₀ b₀) *
              Real.sqrt (∑ k ∈ Icc a₀ b₀, (a k * blockSign σ k) ^ 2) :=
            abs_sum_mul_le_sqrt (Icc a₀ b₀) (blockWeight σ) (fun k ↦ a k * blockSign σ k)
        _ = Real.sqrt (weightSqSum σ a₀ b₀) * Real.sqrt (∑ k ∈ Icc a₀ b₀, (a k) ^ 2) := by
            congr 2; exact sum_congr rfl fun k _ ↦ by rw [mul_pow, blockSign_sq, mul_one]
        _ ≤ Real.sqrt (weightSqSum σ a₀ b₀) * M :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hM, hsq (Icc a₀ b₀)⟩)
              (Real.sqrt_nonneg _)
        _ = M * Real.sqrt (weightSqSum σ a₀ b₀) := mul_comm _ _
  · simpa [levelSq_radFun] using hsq s

lemma memTreeSpace_radFun (a : L2) : MemTreeSpace (radFun a) := by
  have hnb : NormBound (radFun a) ‖a‖ :=
    normBound_radFun (norm_nonneg a) fun s ↦
      (l2_tsum_eq a) ▸ (l2_summable a).sum_le_tsum s fun _ _ ↦ sq_nonneg _
  refine ⟨⟨‖a‖, hnb⟩, ?_⟩
  have htail_eq : ∀ N, tailVec N (radFun a) = radFun (fun k ↦ if N < activeLen k then a k else 0) := by
    intro N; funext t
    by_cases hk : ∃ k, activeLen k = t.length
    · rcases hk with ⟨k, hk⟩
      simp only [tailVec, radFun_of_activeLen _ k hk.symm, ← hk]
      split_ifs <;> simp
    · push Not at hk
      simp [tailVec, radFun_of_not_activeLen _ hk]
  have hts : Tendsto (fun K : ℕ ↦ Real.sqrt (∑' k : ℕ, if K ≤ k then (a k) ^ 2 else 0))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, if K ≤ k then (a k) ^ 2 else 0) atTop (𝓝 0) := by
      have := tendsto_sum_nat_add (fun k : ℕ ↦ (a k) ^ 2)
      refine Tendsto.congr' (Eventually.of_forall fun K ↦ ?_) this
      have hsp := (l2_summable a).sum_add_tsum_nat_add K
      have hsp2 : (∑ k ∈ range K, (a k) ^ 2) + (∑' k : ℕ, if K ≤ k then (a k) ^ 2 else 0) =
          ∑' k : ℕ, (a k) ^ 2 := by
        have hs1 : Summable (fun k : ℕ ↦ if k < K then (a k) ^ 2 else 0) :=
          (l2_summable a).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
        have hs2 : Summable (fun k : ℕ ↦ if K ≤ k then (a k) ^ 2 else 0) :=
          (l2_summable a).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
        have hsum1 : (∑' k : ℕ, if k < K then (a k) ^ 2 else 0) = ∑ k ∈ range K, (a k) ^ 2 := by
          rw [tsum_eq_sum (s := range K) fun k hk ↦ by simp [mem_range.not.mp hk]]
          exact sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]
        rw [← hsum1, ← hs1.tsum_add hs2]
        congr 1; funext k
        by_cases h : k < K
        · have : ¬ K ≤ k := by omega
          simp [h, this]
        · have : K ≤ k := by omega
          simp [h, this]
      linarith
    simpa using h0.sqrt
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hts) ε hε with ⟨K, hK⟩
  refine ⟨activeLen K, fun N hN ↦ ?_⟩
  let R := Real.sqrt (∑' k : ℕ, if K ≤ k then (a k) ^ 2 else 0)
  have hs2 : Summable (fun k : ℕ ↦ if K ≤ k then (a k) ^ 2 else 0) :=
    (l2_summable a).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hnbN : NormBound (tailVec N (radFun a)) R := by
    rw [htail_eq N]
    refine normBound_radFun (Real.sqrt_nonneg _) fun s ↦ ?_
    rw [Real.sq_sqrt (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)]
    refine le_trans (sum_le_sum fun k _ ↦ ?_)
      (hs2.sum_le_tsum s fun _ _ ↦ by split_ifs <;> positivity)
    by_cases h1 : N < activeLen k
    · have h2 : K ≤ k := by
        by_contra hlt
        have hleK : activeLen k ≤ activeLen K := activeLen_strictMono.monotone (by omega)
        omega
      simp [h1, h2]
    · by_cases h2 : K ≤ k
      · simp [h1, h2, sq_nonneg (a k)]
      · simp [h1, h2]
  have hle : rawNorm (tailVec N (radFun a)) ≤ R := rawNorm_le hnbN
  have hnn : 0 ≤ rawNorm (tailVec N (radFun a)) := (normBound_rawNorm ⟨R, hnbN⟩).1
  have hRlt : R < ε := by
    simpa [R, Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

noncomputable def radEmbed : L2 →ₗᵢ[ℝ] TreeSpace where
  toFun a := ⟨radFun a, memTreeSpace_radFun a⟩
  map_add' a b := TreeSpace.ext fun t ↦ by
    by_cases hk : ∃ k, activeLen k = t.length
    · rcases hk with ⟨k, hk⟩
      change radFun (a + b) t = radFun a t + radFun b t
      simp only [radFun_of_activeLen _ k hk.symm]
      split_ifs <;> [exact add_mul _ _ _; simp]
    · push Not at hk
      change radFun (a + b) t = radFun a t + radFun b t
      simp [radFun_of_not_activeLen _ hk]
  map_smul' c a := TreeSpace.ext fun t ↦ by
    by_cases hk : ∃ k, activeLen k = t.length
    · rcases hk with ⟨k, hk⟩
      change radFun (c • a) t = c * radFun a t
      simp only [radFun_of_activeLen _ k hk.symm]
      split_ifs <;> [exact mul_assoc _ _ _; simp]
    · push Not at hk
      change radFun (c • a) t = c * radFun a t
      simp [radFun_of_not_activeLen _ hk]
  norm_map' a := by
    refine le_antisymm ?_ ?_
    · exact rawNorm_le (normBound_radFun (norm_nonneg a) fun s ↦
        (l2_tsum_eq a) ▸ (l2_summable a).sum_le_tsum s fun _ _ ↦ sq_nonneg _)
    · have hbd : ∀ s : Finset ℕ, ∑ k ∈ s, (a k) ^ 2 ≤ rawNorm (radFun a) ^ 2 := fun s ↦ by
        simpa [levelSq_radFun] using (normBound_rawNorm (memTreeSpace_radFun a).1).2.2.2 s
      have hts : ‖a‖ ^ 2 ≤ rawNorm (radFun a) ^ 2 := by
        rw [← l2_tsum_eq a]
        exact (l2_summable a).tsum_le_of_sum_le hbd
      exact (sq_le_sq₀ (norm_nonneg a) (normBound_rawNorm (memTreeSpace_radFun a).1).1).mp hts

noncomputable def radSubspace : Submodule ℝ TreeSpace :=
  LinearMap.range radEmbed.toLinearMap

lemma radSubspace_isClosed : IsClosed (radSubspace : Set TreeSpace) :=
  radEmbed.isometry.isUniformInducing.isComplete_range.isClosed

lemma radSubspace_not_finiteDimensional : ¬ FiniteDimensional ℝ radSubspace := by
  intro hfin
  have hlin : Function.Injective radEmbed.toLinearMap.rangeRestrict :=
    fun a b h ↦ radEmbed.injective (congrArg Subtype.val h)
  have : Module.Finite ℝ (LinearMap.range radEmbed.toLinearMap) := hfin
  have : Module.Finite ℝ L2 := Module.Finite.of_injective _ hlin
  let e : ℕ → L2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h0 : (∑ j ∈ s, g j • e j : L2) i = 0 := by rw [hg]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply, sum_eq_single i] at h0
    · simpa [e, lp.single_apply] using h0
    · intro j _ hji; simp [e, lp.single_apply, Pi.single_eq_of_ne' hji]
    · intro hnot; exact absurd hi hnot
  exact Infinite.not_finite hli.finite

noncomputable def gammaQuot (σ : ℕ → Bool) (a : ℕ → ℝ) (a₀ b₀ : ℕ) : ℝ :=
  if weightSqSum σ a₀ b₀ = 0 then 0
  else |∑ k ∈ Icc a₀ b₀, blockWeight σ k * a k * blockSign σ k| / Real.sqrt (weightSqSum σ a₀ b₀)

lemma gammaQuot_le_projectBranch (σ : ℕ → Bool) (a : L2) (a₀ b₀ : ℕ) :
    gammaQuot σ a a₀ b₀ ≤ ‖treeBasis.projectBranch σ (radEmbed a)‖ := by
  have hq := (treeBasis.projectBranch σ (radEmbed a)).normBound.2.2.1 σ a₀ b₀
  refine le_trans (le_of_eq ?_) hq
  unfold gammaQuot branchQuot
  split_ifs with hw
  · rfl
  · congr 2
    refine sum_congr rfl fun k _ ↦ ?_
    classical
    have hmem : prefixNode σ (activeLen k) ∈ OMA.S_mo_513068.branch σ := ⟨activeLen k, rfl⟩
    rw [projectBranch_apply]
    change blockWeight σ k * a k * blockSign σ k =
      blockWeight σ k * (if prefixNode σ (activeLen k) ∈ OMA.S_mo_513068.branch σ
        then radFun a (prefixNode σ (activeLen k)) else 0)
    rw [if_pos hmem, radFun_prefix]
    split_ifs with hp
    · ring
    · have hz : blockWeight σ k = 0 := le_antisymm (le_of_not_gt hp) (blockWeight_nonneg σ k)
      simp [hz]

lemma projectBranch_radEmbed_le (σ : ℕ → Bool) (a : L2) {M : ℝ} (hM : 0 ≤ M)
    (hγ : ∀ a₀ b₀, gammaQuot σ a a₀ b₀ ≤ M) :
    ‖treeBasis.projectBranch σ (radEmbed a)‖ ≤ M := by
  classical
  have hcoord : ∀ k, 0 < blockWeight σ k → |a k| ≤ M := by
    intro k hk
    have h := hγ k k
    have hws : weightSqSum σ k k = blockWeight σ k ^ 2 := by simp [weightSqSum]
    have hne : weightSqSum σ k k ≠ 0 := by rw [hws]; positivity
    unfold gammaQuot at h
    rw [if_neg hne] at h
    simp only [hws, Icc_self, sum_singleton, Real.sqrt_sq (le_of_lt hk)] at h
    rw [abs_mul, abs_mul, abs_of_pos hk, abs_blockSign, mul_one,
      mul_div_cancel_left₀ _ (ne_of_gt hk)] at h
    exact h
  apply TreeSpace.norm_le
  refine ⟨hM, fun t ↦ ?_, fun τ a₀ b₀ ↦ ?_, fun s ↦ ?_⟩
  · rw [projectBranch_apply]
    change |if t ∈ OMA.S_mo_513068.branch σ then radFun a t else 0| ≤ M
    split_ifs with hbr
    · rcases hbr with ⟨m, rfl⟩
      by_cases hk : ∃ k, activeLen k = m
      · rcases hk with ⟨k, rfl⟩
        change |radFun a (prefixNode σ (activeLen k))| ≤ M
        rw [radFun_prefix]
        split_ifs with hp
        · rw [abs_mul, abs_blockSign, mul_one]; exact hcoord k hp
        · simp [hM]
      · push Not at hk
        change |radFun a (prefixNode σ m)| ≤ M
        rw [radFun_of_not_activeLen a (by simpa using hk), abs_zero]; exact hM
    · simp [hM]
  · unfold branchQuot
    split_ifs with hw
    · exact hM
    · have hdn : ∀ ⦃i j⦄, i ≤ j →
          prefixNode τ (activeLen j) ∈ OMA.S_mo_513068.branch σ →
          prefixNode τ (activeLen i) ∈ OMA.S_mo_513068.branch σ := by
        intro i j hij hj
        rw [prefixNode_mem_branch_iff, prefixNode_eq_iff] at hj ⊢
        exact fun r hr ↦ hj r (lt_of_lt_of_le hr (activeLen_strictMono.monotone hij))
      rcases interval_of_downward hdn a₀ b₀ with hemp | ⟨a', b', ha', hb', hiff⟩
      · have hs0 : ∑ k ∈ Icc a₀ b₀, blockWeight τ k *
            (treeBasis.projectBranch σ (radEmbed a)).1 (prefixNode τ (activeLen k)) = 0 :=
          sum_eq_zero fun k hk ↦ by
            rw [projectBranch_apply, if_neg (hemp k hk), mul_zero]
        simp [hs0, hM]
      · have hsub : Icc a' b' ⊆ Icc a₀ b₀ := Icc_subset_Icc ha' hb'
        have hbw_eq : ∀ k ∈ Icc a' b', blockWeight τ k = blockWeight σ k := by
          intro k hk
          have heq : prefixNode τ (activeLen k) = prefixNode σ (activeLen k) :=
            (prefixNode_mem_branch_iff _ _ _).mp ((hiff k (hsub hk)).mpr hk)
          rw [← blockWeight_nodeBit_prefix τ k, heq, blockWeight_nodeBit_prefix σ k]
        have hws_eq : weightSqSum τ a' b' = weightSqSum σ a' b' :=
          sum_congr rfl fun k hk ↦ by rw [hbw_eq k hk]
        have hsum : ∑ k ∈ Icc a₀ b₀, blockWeight τ k *
              (treeBasis.projectBranch σ (radEmbed a)).1 (prefixNode τ (activeLen k)) =
            ∑ k ∈ Icc a' b', blockWeight σ k * a k * blockSign σ k := by
          rw [← sum_subset hsub]
          · refine sum_congr rfl fun k hk ↦ ?_
            have hmem := (hiff k (hsub hk)).mpr hk
            have heq := (prefixNode_mem_branch_iff _ _ _).mp hmem
            rw [projectBranch_apply, if_pos hmem, hbw_eq k hk]
            change blockWeight σ k * radFun a (prefixNode τ (activeLen k)) = _
            rw [heq, radFun_prefix]
            split_ifs with hp
            · ring
            · have hz : blockWeight σ k = 0 :=
                le_antisymm (le_of_not_gt hp) (blockWeight_nonneg σ k)
              simp [hz]
          · intro k hk hnot
            have hnmem : prefixNode τ (activeLen k) ∉ OMA.S_mo_513068.branch σ :=
              fun hm ↦ hnot ((hiff k hk).mp hm)
            rw [projectBranch_apply, if_neg hnmem, mul_zero]
        rw [hsum]
        by_cases hw' : weightSqSum σ a' b' = 0
        · have hz := (weightSqSum_eq_zero_iff σ a' b').mp hw'
          have hs0 : ∑ k ∈ Icc a' b', blockWeight σ k * a k * blockSign σ k = 0 :=
            sum_eq_zero fun k hk ↦ by simp [hz k hk]
          simp [hs0, hM]
        · have hpos' : 0 < Real.sqrt (weightSqSum σ a' b') :=
            Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a' b') (Ne.symm hw'))
          have hle_w : Real.sqrt (weightSqSum σ a' b') ≤ Real.sqrt (weightSqSum τ a₀ b₀) := by
            rw [← hws_eq]; exact Real.sqrt_le_sqrt (weightSqSum_mono τ ha' hb')
          calc |∑ k ∈ Icc a' b', blockWeight σ k * a k * blockSign σ k| /
                Real.sqrt (weightSqSum τ a₀ b₀)
              ≤ |∑ k ∈ Icc a' b', blockWeight σ k * a k * blockSign σ k| /
                Real.sqrt (weightSqSum σ a' b') :=
                div_le_div_of_nonneg_left (abs_nonneg _) hpos' hle_w
            _ = gammaQuot σ a a' b' := by simp [gammaQuot, if_neg hw']
            _ ≤ M := hγ a' b'
  · calc ∑ k ∈ s, levelSq (treeBasis.projectBranch σ (radEmbed a)).1 k
        ≤ ∑ k ∈ s, M ^ 2 * ((activeNodes k).card : ℝ)⁻¹ := by
          refine sum_le_sum fun k _ ↦ ?_
          unfold levelSq
          rw [← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          let t₀ := prefixNode σ (activeLen k)
          have hzero : ∀ t ∈ activeNodes k, t ≠ t₀ →
              ((treeBasis.projectBranch σ (radEmbed a)).1 t) ^ 2 = 0 := by
            intro t ht hne
            have hlen := ((mem_activeNodes k t).mp ht).1
            have hnmem : t ∉ OMA.S_mo_513068.branch σ := by
              rintro ⟨m, rfl⟩
              have hm : m = activeLen k := by simpa [prefixNode] using hlen
              subst hm; exact hne rfl
            rw [projectBranch_apply, if_neg hnmem]; norm_num
          by_cases ht₀ : t₀ ∈ activeNodes k
          · rw [sum_eq_single t₀ (fun t ht hne ↦ hzero t ht hne) (fun h ↦ absurd ht₀ h)]
            have hmem : t₀ ∈ OMA.S_mo_513068.branch σ := ⟨activeLen k, rfl⟩
            rw [projectBranch_apply, if_pos hmem]
            change (radFun a t₀) ^ 2 ≤ M ^ 2
            rw [radFun_prefix]
            split_ifs with hp
            · rw [mul_pow, blockSign_sq, mul_one, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k hp) 2
            · simpa using sq_nonneg M
          · rw [sum_eq_zero fun t ht ↦ hzero t ht fun he ↦ ht₀ (he ▸ ht)]
            exact sq_nonneg M
      _ = M ^ 2 * ∑ k ∈ s, ((activeNodes k).card : ℝ)⁻¹ := by rw [← mul_sum]
      _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_inv_card_activeNodes_le s) (sq_nonneg M)
      _ = M ^ 2 := mul_one _

/-! ## Section 6: Failure of both dichotomy alternatives and main disproof -/

open scoped RealInnerProductSpace

lemma exists_unit_vanishing_orth (V : Submodule ℝ L2) (hV : ¬ FiniteDimensional ℝ V)
    (K r : ℕ) (v : Fin r → L2) :
    ∃ a : L2, a ∈ V ∧ ‖a‖ = 1 ∧ (∀ k < K, a k = 0) ∧ (∀ i : Fin r, ⟪v i, a⟫ = 0) := by
  let Φ : V →ₗ[ℝ] (Fin K → ℝ) × (Fin r → ℝ) :=
    { toFun := fun x ↦ (fun k ↦ (x : L2) k.1, fun i ↦ ⟪v i, (x : L2)⟫)
      map_add' := fun x y ↦ by ext <;> simp [inner_add_right]
      map_smul' := fun c x ↦ by ext <;> simp [inner_smul_right] }
  have hker : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦
    hV (Module.Finite.of_injective Φ (LinearMap.ker_eq_bot.mp hbot))
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨x, hx, hne⟩
  have hx0 : (x : L2) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hn : ‖(x : L2)‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hΦ : Φ x = 0 := hx
  have h1 : ∀ k < K, (x : L2) k = 0 := fun k hk ↦
    congrFun (congrArg Prod.fst hΦ) ⟨k, hk⟩
  have h2 : ∀ i : Fin r, ⟪v i, (x : L2)⟫ = 0 := fun i ↦
    congrFun (congrArg Prod.snd hΦ) i
  refine ⟨‖(x : L2)‖⁻¹ • (x : L2), V.smul_mem _ x.2, ?_, fun k hk ↦ ?_, fun i ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  · simp [h1 k hk]
  · rw [inner_smul_right, h2 i, mul_zero]

lemma exists_tail_cutoff (a : L2) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, K < N ∧ ∑' k : ℕ, (if N < k then (a k) ^ 2 else 0) < δ ^ 2 := by
  have hlim := tendsto_sum_nat_add (fun k : ℕ ↦ (a k) ^ 2)
  rcases (Metric.tendsto_atTop.mp hlim) (δ ^ 2) (sq_pos_of_pos hδ) with ⟨N₀, hN₀⟩
  let N := max (K + 1) N₀
  refine ⟨N, by omega, ?_⟩
  have hlt : (∑' k : ℕ, (a (k + (N + 1))) ^ 2) < δ ^ 2 := by
    have := hN₀ (N + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at this
  have heq : (∑' k : ℕ, if N < k then (a k) ^ 2 else 0) = ∑' k : ℕ, (a (k + (N + 1))) ^ 2 := by
    have hs : Summable (fun k : ℕ ↦ if N < k then (a k) ^ 2 else 0) :=
      (l2_summable a).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    rw [← hs.sum_add_tsum_nat_add (N + 1)]
    have hs0 : ∑ k ∈ range (N + 1), (if N < k then (a k) ^ 2 else 0) = 0 :=
      sum_eq_zero fun k hk ↦ by
        have : ¬ N < k := by have := mem_range.mp hk; omega
        simp [this]
    rw [hs0, zero_add]
    congr 1; funext k
    have : N < k + (N + 1) := by omega
    simp [this]
  rwa [heq]

lemma sum_tail_weighted_le (σ : ℕ → Bool) (a : L2) (N a₀ b₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (htail : ∑' k : ℕ, (if N < k then (a k) ^ 2 else 0) ≤ δ ^ 2) :
    ∑ k ∈ (Icc a₀ b₀).filter (N < ·), blockWeight σ k * |a k| ≤
      δ * Real.sqrt (weightSqSum σ a₀ b₀) := by
  let F := (Icc a₀ b₀).filter (N < ·)
  have hs : Summable (fun k : ℕ ↦ if N < k then (a k) ^ 2 else 0) :=
    (l2_summable a).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hsq : ∑ k ∈ F, |a k| ^ 2 ≤ δ ^ 2 := by
    calc ∑ k ∈ F, |a k| ^ 2
        = ∑ k ∈ F, (if N < k then (a k) ^ 2 else 0) :=
          sum_congr rfl fun k hk ↦ by simp [sq_abs, (mem_filter.mp hk).2]
      _ ≤ ∑' k : ℕ, (if N < k then (a k) ^ 2 else 0) :=
          hs.sum_le_tsum F fun _ _ ↦ by split_ifs <;> positivity
      _ ≤ δ ^ 2 := htail
  calc ∑ k ∈ F, blockWeight σ k * |a k|
      ≤ abs (∑ k ∈ F, blockWeight σ k * |a k|) := le_abs_self _
    _ ≤ Real.sqrt (∑ k ∈ F, blockWeight σ k ^ 2) * Real.sqrt (∑ k ∈ F, |a k| ^ 2) :=
        abs_sum_mul_le_sqrt F (blockWeight σ) (fun k ↦ |a k|)
    _ ≤ Real.sqrt (weightSqSum σ a₀ b₀) * δ := mul_le_mul
        (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _))
        (Real.sqrt_le_iff.mpr ⟨hδ, hsq⟩) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = δ * Real.sqrt (weightSqSum σ a₀ b₀) := mul_comm _ _

lemma sum_inv_two_pow_le (s : Finset ℕ) : ∑ n ∈ s, ((2 : ℝ)⁻¹) ^ (n + 1) ≤ 1 := by
  obtain ⟨K, hK⟩ : ∃ K, s ⊆ range K :=
    ⟨s.sup id + 1, fun n hn ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))⟩
  have hgeom : ∀ m : ℕ, ∑ n ∈ range m, ((2 : ℝ)⁻¹) ^ (n + 1) = 1 - ((2 : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ r ihr => rw [sum_range_succ, ihr, pow_succ]; ring
  calc ∑ n ∈ s, ((2 : ℝ)⁻¹) ^ (n + 1)
      ≤ ∑ n ∈ range K, ((2 : ℝ)⁻¹) ^ (n + 1) :=
        sum_le_sum_of_subset_of_nonneg hK fun _ _ _ ↦ by positivity
    _ = 1 - ((2 : ℝ)⁻¹) ^ K := hgeom K
    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ K by positivity]

lemma orthonormal_sum_norm_sq {M : ℕ} (v : Fin M → L2) (hunit : ∀ i, ‖v i‖ = 1)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) :
    ‖∑ i : Fin M, v i‖ ^ 2 = (M : ℝ) := by
  have : ∀ s : Finset (Fin M), ‖∑ i ∈ s, v i‖ ^ 2 = (s.card : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, @norm_add_sq_real L2, ih, card_insert_of_notMem ha]
      have h0 : ⟪v a, ∑ i ∈ s, v i⟫ = 0 := by
        rw [inner_sum]
        exact sum_eq_zero fun i hi ↦ horth (fun he ↦ ha (he ▸ hi))
      rw [hunit a, h0]
      push_cast; ring
  simpa using this univ

lemma pullback_not_finDim {W : Submodule ℝ TreeSpace} (hWle : W ≤ radSubspace)
    (hWinf : ¬ FiniteDimensional ℝ W) :
    ¬ FiniteDimensional ℝ (W.comap radEmbed.toLinearMap) := by
  intro hfin
  let ψ : W.comap radEmbed.toLinearMap →ₗ[ℝ] W :=
    { toFun := fun x ↦ ⟨radEmbed x.1, x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add radEmbed x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul radEmbed c x.1) }
  have hsurj : Function.Surjective ψ := fun w ↦ by
    rcases hWle w.2 with ⟨a, ha⟩
    have ha' : radEmbed a = (w : TreeSpace) := ha
    exact ⟨⟨a, by change radEmbed a ∈ W; rw [ha']; exact w.2⟩, Subtype.ext ha'⟩
  exact hWinf (Module.Finite.of_surjective ψ hsurj)

lemma not_alt1 (σ : ℕ → Bool) :
    ¬ ∃ (W : Submodule ℝ TreeSpace), W ≤ radSubspace ∧
      IsClosed (W : Set TreeSpace) ∧ ¬ FiniteDimensional ℝ W ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : W, c * ‖w‖ ≤ ‖treeBasis.projectBranch σ (w : TreeSpace)‖ := by
  rintro ⟨W, hWle, _, hWinf, c, hc, hlow⟩
  let V : Submodule ℝ L2 := W.comap radEmbed.toLinearMap
  have hVinf : ¬ FiniteDimensional ℝ V := pullback_not_finDim hWle hWinf
  have hlowV : ∀ a ∈ V, c * ‖a‖ ≤ ‖treeBasis.projectBranch σ (radEmbed a)‖ := by
    intro a ha
    have := hlow ⟨radEmbed a, ha⟩
    simpa [radEmbed.norm_map] using this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (3 / c) ^ 2 < (M : ℝ) := exists_nat_gt _
  have hMc : 3 < c * Real.sqrt (M : ℝ) := by
    have h1 : 3 / c < Real.sqrt (M : ℝ) :=
      Real.lt_sqrt_of_sq_lt hM
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  by_cases hsumm : Summable (fun k : ℕ ↦ blockWeight σ k ^ 2)
  · -- Convergent case: either finite support or left-to-right tail domination
    by_cases hfin : ∃ K : ℕ, ∀ k, K ≤ k → blockWeight σ k = 0
    · rcases hfin with ⟨K, hK⟩
      rcases exists_unit_vanishing_orth V hVinf K 0 Fin.elim0 with ⟨a, haV, han, hvan, _⟩
      have h0 : ‖treeBasis.projectBranch σ (radEmbed a)‖ ≤ 0 := by
        refine projectBranch_radEmbed_le σ a le_rfl fun a₀ b₀ ↦ ?_
        unfold gammaQuot
        split_ifs
        · exact le_rfl
        · have hs0 : ∑ k ∈ Icc a₀ b₀, blockWeight σ k * a k * blockSign σ k = 0 :=
            sum_eq_zero fun k _ ↦ by
              by_cases hlt : k < K
              · simp [hvan k hlt]
              · simp [hK k (by omega)]
          simp [hs0]
      have := hlowV a haV
      rw [han, mul_one] at this
      linarith
    · push Not at hfin
      have hrec : ∀ s : ℕ, ∃ (seq : Fin s → L2) (Q N : Fin s → ℕ) (vm : Fin s → ℝ) (endQ : ℕ),
          (∀ i : Fin s, 0 < vm i ∧ seq i ∈ V ∧ ‖seq i‖ = 1) ∧
          (∀ i j : Fin s, i ≠ j → ⟪seq i, seq j⟫ = 0) ∧
          (∀ i : Fin s, Q i < N i ∧ N i < endQ ∧
            (∀ k ≤ Q i, seq i k = 0) ∧
            (∑' k : ℕ, if N i < k then (seq i k) ^ 2 else 0) ≤ (((2 : ℝ)⁻¹) ^ (i.1 + 1)) ^ 2 ∧
            (∀ k ∈ Icc (Q i + 1) (N i), 0 < blockWeight σ k → vm i ≤ blockWeight σ k ^ 2)) ∧
          (∀ i j : Fin s, i < j → N i < Q j ∧
            (∑' k : ℕ, if Q j < k then blockWeight σ k ^ 2 else 0) ≤
              (((2 : ℝ)⁻¹) ^ (j.1 + 1)) ^ 2 * vm i) := by
        intro s
        induction s with
        | zero =>
          exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0,
            fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        | succ r ihr =>
          rcases ihr with ⟨seq, Q, N, vm, endQ, h1, h2, h3, h4⟩
          let vmin_prev : ℝ := (image vm univ).fold min 1 id
          have hvmin_pos : 0 < vmin_prev := by
            have : ∀ S : Finset (Fin r), 0 < (image vm S).fold min 1 id := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S _ ihS =>
                simp only [image_insert, fold_insert_idem, id_eq, lt_min_iff]
                exact ⟨(h1 a).1, ihS⟩
            exact this univ
          have hvmin_le : ∀ i : Fin r, vmin_prev ≤ vm i := by
            intro i
            have : ∀ S : Finset (Fin r), i ∈ S → (image vm S).fold min 1 id ≤ vm i := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S _ ihS =>
                intro hi
                simp only [image_insert, fold_insert_idem, id_eq]
                rcases mem_insert.mp hi with rfl | hi'
                · exact min_le_left _ _
                · exact le_trans (min_le_right _ _) (ihS hi')
            exact this univ (mem_univ i)
          -- Pick Q_r ≥ endQ with tail of blockWeight^2 ≤ ((1/2)^(r+1))^2 * vmin_prev
          have hwt_lim := tendsto_sum_nat_add (fun k : ℕ ↦ blockWeight σ k ^ 2)
          let η : ℝ := (((2 : ℝ)⁻¹) ^ (r + 1)) ^ 2 * vmin_prev
          have hη : 0 < η := by positivity
          rcases (Metric.tendsto_atTop.mp hwt_lim) η hη with ⟨K₀, hK₀⟩
          let Qr : ℕ := max endQ K₀
          have hQr_tail : (∑' k : ℕ, if Qr < k then blockWeight σ k ^ 2 else 0) ≤ η := by
            have hlt : (∑' k : ℕ, blockWeight σ (k + (Qr + 1)) ^ 2) < η := by
              have := hK₀ (Qr + 1) (by omega)
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at this
            have hs : Summable (fun k : ℕ ↦ if Qr < k then blockWeight σ k ^ 2 else 0) :=
              hsumm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
                fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
            have heq : (∑' k : ℕ, if Qr < k then blockWeight σ k ^ 2 else 0) =
                ∑' k : ℕ, blockWeight σ (k + (Qr + 1)) ^ 2 := by
              rw [← hs.sum_add_tsum_nat_add (Qr + 1)]
              have hs0 : ∑ k ∈ range (Qr + 1), (if Qr < k then blockWeight σ k ^ 2 else 0) = 0 :=
                sum_eq_zero fun k hk ↦ by
                  have : ¬ Qr < k := by have := mem_range.mp hk; omega
                  simp [this]
              rw [hs0, zero_add]
              congr 1; funext k
              have : Qr < k + (Qr + 1) := by omega
              simp [this]
            rw [heq]; exact le_of_lt hlt
          rcases exists_unit_vanishing_orth V hVinf (Qr + 1) r seq with
            ⟨ar, harV, harn, harvan, harorth⟩
          rcases hfin (Qr + 1) with ⟨kw, hkw_ge, hkw_ne⟩
          have hkw_pos : 0 < blockWeight σ kw :=
            lt_of_le_of_ne (blockWeight_nonneg σ kw) (Ne.symm hkw_ne)
          rcases exists_tail_cutoff ar (max Qr kw) (show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (r + 1) by positivity)
            with ⟨Nr, hNr_gt, hNr_tail⟩
          let posSet := (Icc (Qr + 1) Nr).filter fun k ↦ 0 < blockWeight σ k
          have hpos_ne : posSet.Nonempty :=
            ⟨kw, mem_filter.mpr ⟨mem_Icc.mpr ⟨hkw_ge, by omega⟩, hkw_pos⟩⟩
          let vmr : ℝ := posSet.inf' hpos_ne fun k ↦ blockWeight σ k ^ 2
          have hvmr_pos : 0 < vmr := by
            rw [lt_inf'_iff]
            exact fun k hk ↦ sq_pos_of_pos (mem_filter.mp hk).2
          refine ⟨Fin.snoc seq ar, Fin.snoc Q Qr, Fin.snoc N Nr, Fin.snoc vm vmr, Nr + 1,
            ?_, ?_, ?_, ?_⟩
          · intro i
            induction i using Fin.lastCases with
            | last => simpa [Fin.snoc] using And.intro hvmr_pos (And.intro harV harn)
            | cast j => simpa [Fin.snoc] using h1 j
          · intro i j hij
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => exact absurd rfl hij
              | cast j => simpa [real_inner_comm] using harorth j
            | cast i =>
              induction j using Fin.lastCases with
              | last => simpa using harorth i
              | cast j => simpa using h2 i j (fun h ↦ hij (congrArg Fin.castSucc h))
          · intro i
            induction i using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.val_last]
              refine ⟨by omega, by omega, fun k hk ↦ harvan k (by omega), le_of_lt hNr_tail,
                fun k hk hpos ↦ inf'_le _ (mem_filter.mpr ⟨hk, hpos⟩)⟩
            | cast j =>
              simp only [Fin.snoc_castSucc, Fin.val_castSucc]
              rcases h3 j with ⟨ha, hb, hc', hd, he⟩
              exact ⟨ha, by omega, hc', hd, he⟩
          · intro i j hij
            induction j using Fin.lastCases with
            | last =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (lt_irrefl _)
              | cast i =>
                simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
                refine ⟨lt_of_lt_of_le (h3 i).2.1 (le_max_left _ _),
                  le_trans hQr_tail (mul_le_mul_of_nonneg_left (hvmin_le i) (sq_nonneg _))⟩
            | cast j =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
              | cast i =>
                simpa using h4 i j (Fin.castSucc_lt_castSucc_iff.mp hij)
      rcases hrec M with ⟨seq, Q, N, vm, _, h1, h2, h3, h4⟩
      let a : L2 := ∑ i : Fin M, seq i
      have haV : a ∈ V := V.sum_mem fun i _ ↦ (h1 i).2.1
      have hanorm : ‖a‖ = Real.sqrt (M : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg a),
          orthonormal_sum_norm_sq seq (fun i ↦ (h1 i).2.2) h2]
      have hproj : ‖treeBasis.projectBranch σ (radEmbed a)‖ ≤ 3 := by
        refine projectBranch_radEmbed_le σ a (by norm_num) fun a₀ b₀ ↦ ?_
        unfold gammaQuot
        split_ifs with hw
        · norm_num
        · have hpos : 0 < Real.sqrt (weightSqSum σ a₀ b₀) :=
            Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a₀ b₀) (Ne.symm hw))
          rw [div_le_iff₀ hpos]
          let core : Fin M → Finset ℕ := fun i ↦ (Icc a₀ b₀).filter fun k ↦ Q i < k ∧ k ≤ N i
          let tail : Fin M → Finset ℕ := fun i ↦ (Icc a₀ b₀).filter fun k ↦ N i < k
          have hsplit : |∑ k ∈ Icc a₀ b₀, blockWeight σ k * a k * blockSign σ k| ≤
              (∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k|) +
              (∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k|) := by
            have ha_ap : ∀ k, a k = ∑ i : Fin M, seq i k := fun k ↦ by
              have : ∀ s : Finset (Fin M), (∑ i ∈ s, seq i) k = ∑ i ∈ s, seq i k := by
                intro s
                induction s using Finset.induction_on with
                | empty => rfl
                | @insert x s hx ih => rw [sum_insert hx, sum_insert hx]; exact congrArg _ ih
              exact this univ
            calc |∑ k ∈ Icc a₀ b₀, blockWeight σ k * a k * blockSign σ k|
                ≤ ∑ k ∈ Icc a₀ b₀, blockWeight σ k * |a k| := by
                  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ ↦ ?_)
                  rw [abs_mul, abs_mul, abs_of_nonneg (blockWeight_nonneg σ k),
                    abs_blockSign, mul_one]
              _ ≤ ∑ k ∈ Icc a₀ b₀, ∑ i : Fin M, blockWeight σ k * |seq i k| :=
                  sum_le_sum fun k _ ↦ by
                    rw [ha_ap k, ← mul_sum]
                    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
                      (blockWeight_nonneg σ k)
              _ = ∑ i : Fin M, ∑ k ∈ Icc a₀ b₀, blockWeight σ k * |seq i k| := sum_comm
              _ = (∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k|) +
                  (∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k|) := by
                  rw [← sum_add_distrib]
                  refine sum_congr rfl fun i _ ↦ ?_
                  have hdisj : Disjoint (core i) (tail i) :=
                    disjoint_left.mpr fun k h1' h2' ↦ by
                      have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
                  rw [← sum_union hdisj]
                  refine (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _))
                    fun k hk hnot ↦ ?_).symm
                  have hleQ : k ≤ Q i := by
                    by_contra hgt
                    apply hnot
                    by_cases hleN : k ≤ N i
                    · exact mem_union_left _ (mem_filter.mpr ⟨hk, by omega, hleN⟩)
                    · exact mem_union_right _ (mem_filter.mpr ⟨hk, by omega⟩)
                  simp [(h3 i).2.2.1 k hleQ]
          have htail_sum : ∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k| ≤
              1 * Real.sqrt (weightSqSum σ a₀ b₀) := by
            calc ∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k|
                ≤ ∑ i : Fin M, ((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀) :=
                  sum_le_sum fun i _ ↦ sum_tail_weighted_le σ (seq i) (N i) a₀ b₀ (by positivity)
                    (h3 i).2.2.2.1
              _ = (∑ i : Fin M, ((2 : ℝ)⁻¹) ^ (i.1 + 1)) * Real.sqrt (weightSqSum σ a₀ b₀) := by
                  rw [sum_mul]
              _ ≤ 1 * Real.sqrt (weightSqSum σ a₀ b₀) := by
                  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1))]
                  exact mul_le_mul_of_nonneg_right (sum_inv_two_pow_le _) (Real.sqrt_nonneg _)
          let act : Finset (Fin M) := univ.filter fun i ↦ ∃ k ∈ core i, 0 < blockWeight σ k
          have hcore_sum : ∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k| ≤
              2 * Real.sqrt (weightSqSum σ a₀ b₀) := by
            by_cases hne : act.Nonempty
            · let i₀ := act.min' hne
              rcases (mem_filter.mp (min'_mem act hne)).2 with ⟨k₀, hk₀, hwk₀⟩
              have hW_ge : vm i₀ ≤ weightSqSum σ a₀ b₀ := by
                have hk₀_icc : k₀ ∈ Icc (Q i₀ + 1) (N i₀) := by
                  have hkf := (mem_filter.mp hk₀).2
                  exact mem_Icc.mpr ⟨Nat.succ_le_of_lt hkf.1, hkf.2⟩
                exact le_trans ((h3 i₀).2.2.2.2 k₀ hk₀_icc hwk₀)
                  (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_filter.mp hk₀).1)
              have hact_sub : ∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k| =
                  ∑ i ∈ act, ∑ k ∈ core i, blockWeight σ k * |seq i k| := by
                refine (sum_subset (subset_univ _) fun i _ hnot ↦ sum_eq_zero fun k hk ↦ ?_).symm
                have hz : blockWeight σ k = 0 := by
                  by_contra hne'
                  exact hnot (mem_filter.mpr ⟨mem_univ _, k, hk,
                    lt_of_le_of_ne (blockWeight_nonneg σ k) (Ne.symm hne')⟩)
                simp [hz]
              have hi₀_le : ∑ k ∈ core i₀, blockWeight σ k * |seq i₀ k| ≤
                  Real.sqrt (weightSqSum σ a₀ b₀) := by
                have hsq1 : ∑ k ∈ core i₀, |seq i₀ k| ^ 2 ≤ 1 := by
                  have := (l2_summable (seq i₀)).sum_le_tsum (core i₀) fun _ _ ↦ sq_nonneg _
                  rw [l2_tsum_eq, (h1 i₀).2.2, one_pow] at this
                  simpa [sq_abs] using this
                calc ∑ k ∈ core i₀, blockWeight σ k * |seq i₀ k|
                    ≤ abs (∑ k ∈ core i₀, blockWeight σ k * |seq i₀ k|) := le_abs_self _
                  _ ≤ Real.sqrt (∑ k ∈ core i₀, blockWeight σ k ^ 2) *
                        Real.sqrt (∑ k ∈ core i₀, |seq i₀ k| ^ 2) :=
                      abs_sum_mul_le_sqrt _ _ _
                  _ ≤ Real.sqrt (weightSqSum σ a₀ b₀) * 1 := mul_le_mul
                      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                        fun _ _ _ ↦ sq_nonneg _))
                      (Real.sqrt_le_one.mpr hsq1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                  _ = Real.sqrt (weightSqSum σ a₀ b₀) := mul_one _
              have hrest_le : ∀ i ∈ act.erase i₀,
                  ∑ k ∈ core i, blockWeight σ k * |seq i k| ≤
                    ((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀) := by
                intro i hi
                have hlt : i₀ < i := lt_of_le_of_ne (min'_le act i (mem_of_mem_erase hi))
                  (Ne.symm (ne_of_mem_erase hi))
                have hwt_core : ∑ k ∈ core i, blockWeight σ k ^ 2 ≤
                    (((2 : ℝ)⁻¹) ^ (i.1 + 1)) ^ 2 * weightSqSum σ a₀ b₀ := by
                  have hs : Summable (fun k : ℕ ↦ if Q i < k then blockWeight σ k ^ 2 else 0) :=
                    hsumm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
                      fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
                  calc ∑ k ∈ core i, blockWeight σ k ^ 2
                      = ∑ k ∈ core i, (if Q i < k then blockWeight σ k ^ 2 else 0) :=
                        sum_congr rfl fun k hk ↦ by simp [(mem_filter.mp hk).2.1]
                    _ ≤ ∑' k : ℕ, (if Q i < k then blockWeight σ k ^ 2 else 0) :=
                        hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
                    _ ≤ (((2 : ℝ)⁻¹) ^ (i.1 + 1)) ^ 2 * vm i₀ := (h4 i₀ i hlt).2
                    _ ≤ (((2 : ℝ)⁻¹) ^ (i.1 + 1)) ^ 2 * weightSqSum σ a₀ b₀ :=
                        mul_le_mul_of_nonneg_left hW_ge (sq_nonneg _)
                have hsq1 : ∑ k ∈ core i, |seq i k| ^ 2 ≤ 1 := by
                  have := (l2_summable (seq i)).sum_le_tsum (core i) fun _ _ ↦ sq_nonneg _
                  rw [l2_tsum_eq, (h1 i).2.2, one_pow] at this
                  simpa [sq_abs] using this
                calc ∑ k ∈ core i, blockWeight σ k * |seq i k|
                    ≤ abs (∑ k ∈ core i, blockWeight σ k * |seq i k|) := le_abs_self _
                  _ ≤ Real.sqrt (∑ k ∈ core i, blockWeight σ k ^ 2) *
                        Real.sqrt (∑ k ∈ core i, |seq i k| ^ 2) := abs_sum_mul_le_sqrt _ _ _
                  _ ≤ (((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀)) * 1 :=
                      mul_le_mul (by
                        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (i.1 + 1) by positivity),
                          ← Real.sqrt_mul (sq_nonneg _)]
                        exact Real.sqrt_le_sqrt hwt_core)
                        (Real.sqrt_le_one.mpr hsq1) (Real.sqrt_nonneg _) (by positivity)
                  _ = ((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀) := mul_one _
              rw [hact_sub, ← add_sum_erase _ _ (min'_mem act hne)]
              have hsum_er : ∑ i ∈ act.erase i₀, ((2 : ℝ)⁻¹) ^ (i.1 + 1) ≤ 1 := by
                have hinj : ∀ x ∈ act.erase i₀, ∀ y ∈ act.erase i₀,
                    Fin.val x = Fin.val y → x = y := fun _ _ _ _ ↦ Fin.ext
                rw [← sum_image (f := fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) hinj]
                exact sum_inv_two_pow_le _
              calc (∑ k ∈ core i₀, blockWeight σ k * |seq i₀ k|) +
                    ∑ i ∈ act.erase i₀, ∑ k ∈ core i, blockWeight σ k * |seq i k|
                  ≤ Real.sqrt (weightSqSum σ a₀ b₀) +
                    (∑ i ∈ act.erase i₀, ((2 : ℝ)⁻¹) ^ (i.1 + 1)) *
                      Real.sqrt (weightSqSum σ a₀ b₀) := by
                    rw [sum_mul]
                    exact add_le_add hi₀_le (sum_le_sum hrest_le)
                _ ≤ Real.sqrt (weightSqSum σ a₀ b₀) + 1 * Real.sqrt (weightSqSum σ a₀ b₀) :=
                    by linarith [mul_le_mul_of_nonneg_right hsum_er (Real.sqrt_nonneg (weightSqSum σ a₀ b₀))]
                _ = 2 * Real.sqrt (weightSqSum σ a₀ b₀) := by ring
            · rw [not_nonempty_iff_eq_empty] at hne
              have hs0 : ∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k| = 0 :=
                sum_eq_zero fun i _ ↦ sum_eq_zero fun k hk ↦ by
                  have hz : blockWeight σ k = 0 := by
                    by_contra hne'
                    have : i ∈ act := mem_filter.mpr ⟨mem_univ _, k, hk,
                      lt_of_le_of_ne (blockWeight_nonneg σ k) (Ne.symm hne')⟩
                    rw [hne] at this; cases this
                  simp [hz]
              rw [hs0]; positivity
          linarith
      have hcontra := hlowV a haV
      rw [hanorm] at hcontra
      linarith
  · -- Divergent case: right-to-left buffer dilution
    have hdiv : ∀ (N : ℕ) (B : ℝ), ∃ Q : ℕ, N < Q ∧ B ≤ ∑ k ∈ Icc (N + 1) Q, blockWeight σ k ^ 2 := by
      intro N B
      by_contra hno
      push Not at hno
      apply hsumm
      let bnd : ℝ := (∑ k ∈ range (N + 1), blockWeight σ k ^ 2) + max B 0
      refine summable_of_sum_range_le (c := bnd) (fun _ ↦ sq_nonneg _) fun K ↦ ?_
      by_cases hKN : K ≤ N + 1
      · calc ∑ k ∈ range K, blockWeight σ k ^ 2
            ≤ ∑ k ∈ range (N + 1), blockWeight σ k ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (range_mono hKN) fun _ _ _ ↦ sq_nonneg _
          _ ≤ bnd := le_add_of_nonneg_right (le_max_right B 0)
      · have hgt : N < K - 1 := by omega
        have hsp : range K = range (N + 1) ∪ Icc (N + 1) (K - 1) := by
          ext k; simp only [mem_range, mem_union, mem_Icc]; omega
        have hdj : Disjoint (range (N + 1)) (Icc (N + 1) (K - 1)) :=
          disjoint_left.mpr fun k h1 h2 ↦ by
            have := mem_range.mp h1; have := mem_Icc.mp h2; omega
        rw [hsp, sum_union hdj]
        have hltK := hno (K - 1) hgt
        have hmx : B ≤ max B 0 := le_max_left B 0
        dsimp [bnd]; linarith
    have hrec : ∀ s : ℕ, ∃ (seq : Fin s → L2) (P N Q : Fin s → ℕ) (endQ : ℕ),
        (∀ i : Fin s, seq i ∈ V ∧ ‖seq i‖ = 1) ∧
        (∀ i j : Fin s, i ≠ j → ⟪seq i, seq j⟫ = 0) ∧
        (∀ i : Fin s, P i < N i ∧ N i < Q i ∧ Q i ≤ endQ ∧
          (∀ k ≤ P i, seq i k = 0) ∧
          (∑' k : ℕ, if N i < k then (seq i k) ^ 2 else 0) ≤ (((2 : ℝ)⁻¹) ^ (i.1 + 1)) ^ 2 ∧
          (2 ^ (i.1 + 1) * ∑ k ∈ Icc (P i + 1) (N i), blockWeight σ k * |seq i k|) ^ 2 ≤
            ∑ k ∈ Icc (N i + 1) (Q i), blockWeight σ k ^ 2) ∧
        (∀ i j : Fin s, i < j → Q i ≤ P j) := by
      intro s
      induction s with
      | zero =>
        exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0,
          fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ r ihr =>
        rcases ihr with ⟨seq, P, N, Q, endQ, h1, h2, h3, h4⟩
        rcases exists_unit_vanishing_orth V hVinf (endQ + 1) r seq with
          ⟨ar, harV, harn, harvan, harorth⟩
        rcases exists_tail_cutoff ar endQ (show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (r + 1) by positivity)
          with ⟨Nr, hNr_gt, hNr_tail⟩
        let Rr : ℝ := ∑ k ∈ Icc (endQ + 1) Nr, blockWeight σ k * |ar k|
        rcases hdiv Nr ((2 ^ (r + 1) * Rr) ^ 2) with ⟨Qr, hQr_gt, hQr_buf⟩
        refine ⟨Fin.snoc seq ar, Fin.snoc P endQ, Fin.snoc N Nr, Fin.snoc Q Qr, Qr,
          ?_, ?_, ?_, ?_⟩
        · intro i
          induction i using Fin.lastCases with
          | last => simpa using And.intro harV harn
          | cast j => simpa using h1 j
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact absurd rfl hij
            | cast j => simpa [real_inner_comm] using harorth j
          | cast i =>
            induction j using Fin.lastCases with
            | last => simpa using harorth i
            | cast j => simpa using h2 i j (fun h ↦ hij (congrArg Fin.castSucc h))
        · intro i
          induction i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.val_last]
            exact ⟨hNr_gt, hQr_gt, le_rfl, fun k hk ↦ harvan k (by omega),
              le_of_lt hNr_tail, hQr_buf⟩
          | cast j =>
            simp only [Fin.snoc_castSucc, Fin.val_castSucc]
            rcases h3 j with ⟨ha, hb, hc', hd, he, hf⟩
            exact ⟨ha, hb, by omega, hd, he, hf⟩
        · intro i j hij
          induction j using Fin.lastCases with
          | last =>
            induction i using Fin.lastCases with
            | last => exact absurd hij (lt_irrefl _)
            | cast i => simpa using (h3 i).2.2.1
          | cast j =>
            induction i using Fin.lastCases with
            | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
            | cast i => simpa using h4 i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    rcases hrec M with ⟨seq, P, N, Q, _, h1, h2, h3, h4⟩
    let a : L2 := ∑ i : Fin M, seq i
    have haV : a ∈ V := V.sum_mem fun i _ ↦ (h1 i).1
    have hanorm : ‖a‖ = Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg a), orthonormal_sum_norm_sq seq (fun i ↦ (h1 i).2) h2]
    have hproj : ‖treeBasis.projectBranch σ (radEmbed a)‖ ≤ 3 := by
      refine projectBranch_radEmbed_le σ a (by norm_num) fun a₀ b₀ ↦ ?_
      unfold gammaQuot
      split_ifs with hw
      · norm_num
      · have hpos : 0 < Real.sqrt (weightSqSum σ a₀ b₀) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (weightSqSum_nonneg σ a₀ b₀) (Ne.symm hw))
        rw [div_le_iff₀ hpos]
        let core : Fin M → Finset ℕ := fun i ↦ (Icc a₀ b₀).filter fun k ↦ P i < k ∧ k ≤ N i
        let tail : Fin M → Finset ℕ := fun i ↦ (Icc a₀ b₀).filter fun k ↦ N i < k
        have hsplit : |∑ k ∈ Icc a₀ b₀, blockWeight σ k * a k * blockSign σ k| ≤
            (∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k|) +
            (∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k|) := by
          have ha_ap : ∀ k, a k = ∑ i : Fin M, seq i k := fun k ↦ by
            have : ∀ s : Finset (Fin M), (∑ i ∈ s, seq i) k = ∑ i ∈ s, seq i k := by
              intro s
              induction s using Finset.induction_on with
              | empty => rfl
              | @insert x s hx ih => rw [sum_insert hx, sum_insert hx]; exact congrArg _ ih
            exact this univ
          calc |∑ k ∈ Icc a₀ b₀, blockWeight σ k * a k * blockSign σ k|
              ≤ ∑ k ∈ Icc a₀ b₀, blockWeight σ k * |a k| := by
                refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ ↦ ?_)
                rw [abs_mul, abs_mul, abs_of_nonneg (blockWeight_nonneg σ k),
                  abs_blockSign, mul_one]
            _ ≤ ∑ k ∈ Icc a₀ b₀, ∑ i : Fin M, blockWeight σ k * |seq i k| :=
                sum_le_sum fun k _ ↦ by
                  rw [ha_ap k, ← mul_sum]
                  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (blockWeight_nonneg σ k)
            _ = ∑ i : Fin M, ∑ k ∈ Icc a₀ b₀, blockWeight σ k * |seq i k| := sum_comm
            _ = (∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k|) +
                (∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k|) := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun i _ ↦ ?_
                have hdj : Disjoint (core i) (tail i) :=
                  disjoint_left.mpr fun k h1' h2' ↦ by
                    have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
                rw [← sum_union hdj]
                refine (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _))
                  fun k hk hnot ↦ ?_).symm
                have hleP : k ≤ P i := by
                  by_contra hgt
                  apply hnot
                  by_cases hleN : k ≤ N i
                  · exact mem_union_left _ (mem_filter.mpr ⟨hk, by omega, hleN⟩)
                  · exact mem_union_right _ (mem_filter.mpr ⟨hk, by omega⟩)
                simp [(h3 i).2.2.2.1 k hleP]
        have htail_sum : ∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k| ≤
            1 * Real.sqrt (weightSqSum σ a₀ b₀) := by
          calc ∑ i : Fin M, ∑ k ∈ tail i, blockWeight σ k * |seq i k|
              ≤ ∑ i : Fin M, ((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀) :=
                sum_le_sum fun i _ ↦ sum_tail_weighted_le σ (seq i) (N i) a₀ b₀ (by positivity)
                  (h3 i).2.2.2.2.1
            _ = (∑ i : Fin M, ((2 : ℝ)⁻¹) ^ (i.1 + 1)) * Real.sqrt (weightSqSum σ a₀ b₀) := by
                rw [sum_mul]
            _ ≤ 1 * Real.sqrt (weightSqSum σ a₀ b₀) := by
                rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1))]
                exact mul_le_mul_of_nonneg_right (sum_inv_two_pow_le _) (Real.sqrt_nonneg _)
        let act : Finset (Fin M) := univ.filter fun i ↦ (core i).Nonempty
        have hcore_sum : ∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k| ≤
            2 * Real.sqrt (weightSqSum σ a₀ b₀) := by
          by_cases hne : act.Nonempty
          · let i₁ := act.max' hne
            rcases (mem_filter.mp (max'_mem act hne)).2 with ⟨k₁, hk₁⟩
            have hb₀_gt : P i₁ < b₀ := by
              exact lt_of_lt_of_le (mem_filter.mp hk₁).2.1 (mem_Icc.mp (mem_filter.mp hk₁).1).2
            have hact_sub : ∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k| =
                ∑ i ∈ act, ∑ k ∈ core i, blockWeight σ k * |seq i k| := by
              refine (sum_subset (subset_univ _) fun i _ hnot ↦ ?_).symm
              have hemp : core i = ∅ := not_nonempty_iff_eq_empty.mp fun h ↦
                hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
              simp [hemp]
            have hi₁_le : ∑ k ∈ core i₁, blockWeight σ k * |seq i₁ k| ≤
                Real.sqrt (weightSqSum σ a₀ b₀) := by
              have hsq1 : ∑ k ∈ core i₁, |seq i₁ k| ^ 2 ≤ 1 := by
                have := (l2_summable (seq i₁)).sum_le_tsum (core i₁) fun _ _ ↦ sq_nonneg _
                rw [l2_tsum_eq, (h1 i₁).2, one_pow] at this
                simpa [sq_abs] using this
              calc ∑ k ∈ core i₁, blockWeight σ k * |seq i₁ k|
                  ≤ abs (∑ k ∈ core i₁, blockWeight σ k * |seq i₁ k|) := le_abs_self _
                _ ≤ Real.sqrt (∑ k ∈ core i₁, blockWeight σ k ^ 2) *
                      Real.sqrt (∑ k ∈ core i₁, |seq i₁ k| ^ 2) := abs_sum_mul_le_sqrt _ _ _
                _ ≤ Real.sqrt (weightSqSum σ a₀ b₀) * 1 := mul_le_mul
                    (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                      fun _ _ _ ↦ sq_nonneg _))
                    (Real.sqrt_le_one.mpr hsq1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                _ = Real.sqrt (weightSqSum σ a₀ b₀) := mul_one _
            have hrest_le : ∀ i ∈ act.erase i₁,
                ∑ k ∈ core i, blockWeight σ k * |seq i k| ≤
                  ((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀) := by
              intro i hi
              have hlt : i < i₁ := lt_of_le_of_ne (le_max' act i (mem_of_mem_erase hi))
                (ne_of_mem_erase hi)
              rcases (mem_filter.mp (mem_of_mem_erase hi)).2 with ⟨k₀, hk₀⟩
              have ha₀_le : a₀ ≤ N i := by
                have h1' := mem_Icc.mp (mem_filter.mp hk₀).1
                have h2' := (mem_filter.mp hk₀).2
                omega
              have hQi_le : Q i ≤ b₀ := le_trans (h4 i i₁ hlt) (le_of_lt hb₀_gt)
              have hbuf_sub : Icc (N i + 1) (Q i) ⊆ Icc a₀ b₀ :=
                Icc_subset_Icc (by omega) hQi_le
              let Ri : ℝ := ∑ k ∈ Icc (P i + 1) (N i), blockWeight σ k * |seq i k|
              have hRi_nn : 0 ≤ Ri := sum_nonneg fun _ _ ↦
                mul_nonneg (blockWeight_nonneg _ _) (abs_nonneg _)
              have hW_buf : 2 ^ (i.1 + 1) * Ri ≤ Real.sqrt (weightSqSum σ a₀ b₀) := by
                rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ (i.1 + 1) * Ri)]
                exact Real.sqrt_le_sqrt (le_trans (h3 i).2.2.2.2.2
                  (sum_le_sum_of_subset_of_nonneg hbuf_sub fun _ _ _ ↦ sq_nonneg _))
              have hcore_Ri : ∑ k ∈ core i, blockWeight σ k * |seq i k| ≤ Ri :=
                sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by
                    have := (mem_filter.mp hk).2; exact mem_Icc.mpr ⟨by omega, this.2⟩)
                  fun _ _ _ ↦ mul_nonneg (blockWeight_nonneg _ _) (abs_nonneg _)
              calc ∑ k ∈ core i, blockWeight σ k * |seq i k|
                  ≤ Ri := hcore_Ri
                _ = ((2 : ℝ)⁻¹) ^ (i.1 + 1) * (2 ^ (i.1 + 1) * Ri) := by
                    rw [inv_pow, inv_mul_cancel_left₀ (by positivity)]
                _ ≤ ((2 : ℝ)⁻¹) ^ (i.1 + 1) * Real.sqrt (weightSqSum σ a₀ b₀) :=
                    mul_le_mul_of_nonneg_left hW_buf (by positivity)
            rw [hact_sub, ← add_sum_erase _ _ (max'_mem act hne)]
            have hsum_er : ∑ i ∈ act.erase i₁, ((2 : ℝ)⁻¹) ^ (i.1 + 1) ≤ 1 := by
              have hinj : ∀ x ∈ act.erase i₁, ∀ y ∈ act.erase i₁,
                  Fin.val x = Fin.val y → x = y := fun _ _ _ _ ↦ Fin.ext
              rw [← sum_image (f := fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) hinj]
              exact sum_inv_two_pow_le _
            calc (∑ k ∈ core i₁, blockWeight σ k * |seq i₁ k|) +
                  ∑ i ∈ act.erase i₁, ∑ k ∈ core i, blockWeight σ k * |seq i k|
                ≤ Real.sqrt (weightSqSum σ a₀ b₀) +
                  (∑ i ∈ act.erase i₁, ((2 : ℝ)⁻¹) ^ (i.1 + 1)) *
                    Real.sqrt (weightSqSum σ a₀ b₀) := by
                  rw [sum_mul]; exact add_le_add hi₁_le (sum_le_sum hrest_le)
              _ ≤ Real.sqrt (weightSqSum σ a₀ b₀) + 1 * Real.sqrt (weightSqSum σ a₀ b₀) :=
                  by linarith [mul_le_mul_of_nonneg_right hsum_er (Real.sqrt_nonneg (weightSqSum σ a₀ b₀))]
              _ = 2 * Real.sqrt (weightSqSum σ a₀ b₀) := by ring
          · rw [not_nonempty_iff_eq_empty] at hne
            have hs0 : ∑ i : Fin M, ∑ k ∈ core i, blockWeight σ k * |seq i k| = 0 :=
              sum_eq_zero fun i _ ↦ by
                have hemp : core i = ∅ := not_nonempty_iff_eq_empty.mp fun h ↦
                  by have : i ∈ act := mem_filter.mpr ⟨mem_univ _, h⟩; rw [hne] at this; cases this
                simp [hemp]
            rw [hs0]; positivity
        linarith
    have hcontra := hlowV a haV
    rw [hanorm] at hcontra
    linarith

lemma exists_dyadic_exp {u : ℝ} {L : ℕ} (hlow : ((2 : ℝ)⁻¹) ^ L < u) (hhi : u ≤ 1) :
    ∃ j < L, ((2 : ℝ)⁻¹) ^ (j + 1) < u ∧ u ≤ ((2 : ℝ)⁻¹) ^ j := by
  induction L with
  | zero => simp at hlow; linarith
  | succ m ihm =>
    by_cases hm : ((2 : ℝ)⁻¹) ^ m < u
    · rcases ihm hm with ⟨j, hj, h1, h2⟩
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, hlow, le_of_not_gt hm⟩

lemma sum_four_inv_tail_le (s : Finset ℕ) :
    ∑ k ∈ s, (((2 : ℝ)⁻¹) ^ (k + 2)) ^ 2 ≤ 1 / 12 := by
  obtain ⟨K, hK⟩ : ∃ K, s ⊆ range K :=
    ⟨s.sup id + 1, fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))⟩
  have hgeom : ∀ m : ℕ, ∑ k ∈ range m, ((4 : ℝ)⁻¹) ^ (k + 2) =
      (1 / 12) * (1 - ((4 : ℝ)⁻¹) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ r ihr => rw [sum_range_succ, ihr, pow_succ]; ring
  have hterm : ∀ k : ℕ, (((2 : ℝ)⁻¹) ^ (k + 2)) ^ 2 = ((4 : ℝ)⁻¹) ^ (k + 2) := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ∑ k ∈ s, (((2 : ℝ)⁻¹) ^ (k + 2)) ^ 2
      = ∑ k ∈ s, ((4 : ℝ)⁻¹) ^ (k + 2) := sum_congr rfl fun k _ ↦ hterm k
    _ ≤ ∑ k ∈ range K, ((4 : ℝ)⁻¹) ^ (k + 2) :=
        sum_le_sum_of_subset_of_nonneg hK fun _ _ _ ↦ by positivity
    _ = (1 / 12) * (1 - ((4 : ℝ)⁻¹) ^ K) := hgeom K
    _ ≤ 1 / 12 := by
        have : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ K := by positivity
        linarith

lemma not_alt2 :
    ¬ ∃ Z : Submodule ℝ TreeSpace, Z ≤ radSubspace ∧ IsClosed (Z : Set TreeSpace) ∧
      ¬ FiniteDimensional ℝ Z ∧
      ∀ σ : ℕ → Bool,
        IsCompactOperator (fun z : Z ↦ treeBasis.projectBranch σ (z : TreeSpace)) := by
  classical
  rintro ⟨Z, hZle, _, hZinf, hcomp⟩
  let V : Submodule ℝ L2 := Z.comap radEmbed.toLinearMap
  have hVinf : ¬ FiniteDimensional ℝ V := pullback_not_finDim hZle hZinf
  have hstep : ∀ p : ℕ, ∃ (a : L2) (q : ℕ),
      p < q ∧ a ∈ V ∧ ‖a‖ = 1 ∧ (∀ k < p, a k = 0) ∧
      (∑' k : ℕ, if q < k then (a k) ^ 2 else 0) < (1 / 16 : ℝ) ^ 2 := by
    intro p
    rcases exists_unit_vanishing_orth V hVinf p 0 Fin.elim0 with ⟨a, haV, han, hvan, _⟩
    rcases exists_tail_cutoff a p (by norm_num : (0 : ℝ) < 1 / 16) with ⟨q, hpq, htail⟩
    exact ⟨a, q, hpq, haV, han, hvan, htail⟩
  choose stepA stepQ hstep_lt hstep_mem hstep_norm hstep_van hstep_tail using hstep
  let p : ℕ → ℕ := fun n ↦ Nat.rec 1 (fun _ acc ↦ stepQ acc + 1) n
  let q : ℕ → ℕ := fun n ↦ stepQ (p n)
  let a : ℕ → L2 := fun n ↦ stepA (p n)
  have hpq : ∀ n, p n < q n := fun n ↦ hstep_lt (p n)
  have hqp : ∀ n, q n < p (n + 1) := fun n ↦ Nat.lt_succ_self (q n)
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun n ↦ lt_trans (hpq n) (hqp n)
  have hdisj : ∀ {m n k : ℕ}, k ∈ Icc (p m) (q m) → k ∈ Icc (p n) (q n) → m = n := by
    intro m n k hm hn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have : p (m + 1) ≤ p n := hp_mono.monotone (Nat.succ_le_of_lt hlt)
      have := hqp m; have := mem_Icc.mp hm; have := mem_Icc.mp hn; omega
    · rfl
    · have : p (n + 1) ≤ p m := hp_mono.monotone (Nat.succ_le_of_lt hgt)
      have := hqp n; have := mem_Icc.mp hm; have := mem_Icc.mp hn; omega
  let G : ℕ → Finset ℕ := fun n ↦
    (Icc (p n) (q n)).filter fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 2) < |a n k|
  have hG_mass : ∀ n, (1 / 2 : ℝ) < ∑ k ∈ G n, (a n k) ^ 2 := by
    intro n
    have hmain : (15 / 16 : ℝ) < ∑ k ∈ Icc (p n) (q n), (a n k) ^ 2 := by
      have hs1 : Summable (fun k : ℕ ↦ if k ≤ q n then (a n k) ^ 2 else 0) :=
        (l2_summable (a n)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      have hs2 : Summable (fun k : ℕ ↦ if q n < k then (a n k) ^ 2 else 0) :=
        (l2_summable (a n)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      have htot : (∑' k : ℕ, if k ≤ q n then (a n k) ^ 2 else 0) +
          (∑' k : ℕ, if q n < k then (a n k) ^ 2 else 0) = 1 := by
        rw [← hs1.tsum_add hs2]
        have heq : (fun k ↦ (if k ≤ q n then (a n k) ^ 2 else 0) +
            (if q n < k then (a n k) ^ 2 else 0)) = fun k ↦ (a n k) ^ 2 := by
          funext k
          by_cases h : k ≤ q n
          · have : ¬ q n < k := by omega
            simp [h, this]
          · have : q n < k := by omega
            simp [h, this]
        rw [heq, l2_tsum_eq, hstep_norm (p n), one_pow]
      have hhead : (∑' k : ℕ, if k ≤ q n then (a n k) ^ 2 else 0) =
          ∑ k ∈ Icc (p n) (q n), (a n k) ^ 2 := by
        rw [tsum_eq_sum (s := Icc (p n) (q n))]
        · exact sum_congr rfl fun k hk ↦ by simp [(mem_Icc.mp hk).2]
        · intro k hk
          by_cases hle : k ≤ q n
          · have hlt : k < p n := by
              by_contra hge; exact hk (mem_Icc.mpr ⟨by omega, hle⟩)
            have haz : a n k = 0 := hstep_van (p n) k hlt
            simp [hle, haz]
          · simp [hle]
      have htail := hstep_tail (p n)
      linarith
    let bad := (Icc (p n) (q n)).filter fun k ↦ ¬ ((2 : ℝ)⁻¹) ^ (k + 2) < |a n k|
    have hpart : ∑ k ∈ Icc (p n) (q n), (a n k) ^ 2 =
        (∑ k ∈ G n, (a n k) ^ 2) + (∑ k ∈ bad, (a n k) ^ 2) :=
      (sum_filter_add_sum_filter_not (Icc (p n) (q n))
        (fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 2) < |a n k|) (fun k ↦ (a n k) ^ 2)).symm
    have hbad : ∑ k ∈ bad, (a n k) ^ 2 ≤ 1 / 12 := by
      calc ∑ k ∈ bad, (a n k) ^ 2
          ≤ ∑ k ∈ bad, (((2 : ℝ)⁻¹) ^ (k + 2)) ^ 2 := by
            refine sum_le_sum fun k hk ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt (mem_filter.mp hk).2) 2
        _ ≤ 1 / 12 := sum_four_inv_tail_le bad
    linarith
  have hexp : ∀ n k, k ∈ G n →
      ∃ j < k + 2, ((2 : ℝ)⁻¹) ^ (j + 1) < |a n k| ∧ |a n k| ≤ ((2 : ℝ)⁻¹) ^ j := by
    intro n k hk
    refine exists_dyadic_exp (mem_filter.mp hk).2 ?_
    have hcd := l2_coord_le (a n) k
    rwa [hstep_norm (p n)] at hcd
  let σ : ℕ → Bool := fun i ↦
    if h : ∃ n k, k ∈ G n ∧ blockOffset k ≤ i ∧ i < activeLen k then
      let n := Classical.choose h
      let k := Classical.choose (Classical.choose_spec h)
      have hspec := Classical.choose_spec (Classical.choose_spec h)
      let j := Classical.choose (hexp n k hspec.1)
      if i = blockOffset k + (k + 2) then decide (a n k < 0)
      else decide (i = blockOffset k + j)
    else false
  have hblock_uniq : ∀ {k₁ k₂ i : ℕ},
      blockOffset k₁ ≤ i → i < activeLen k₁ →
      blockOffset k₂ ≤ i → i < activeLen k₂ → k₁ = k₂ := by
    intro k₁ k₂ i h1a h1b h2a h2b
    have hmono : Monotone blockOffset :=
      monotone_nat_of_le_succ fun k ↦ by rw [blockOffset_succ]; omega
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have : activeLen k₁ ≤ blockOffset k₂ := hmono (Nat.succ_le_of_lt hlt); omega
    · rfl
    · have : activeLen k₂ ≤ blockOffset k₁ := hmono (Nat.succ_le_of_lt hgt); omega
  have hσ_in : ∀ n k (hk : k ∈ G n),
      let j := Classical.choose (hexp n k hk)
      blockWeight σ k = ((2 : ℝ)⁻¹) ^ j ∧ a n k * blockSign σ k = |a n k| := by
    intro n k hk
    have hj_spec := Classical.choose_spec (hexp n k hk)
    set j := Classical.choose (hexp n k hk)
    have hval : ∀ r < k + 3, σ (blockOffset k + r) =
        if r = k + 2 then decide (a n k < 0) else decide (r = j) := by
      intro r hr
      have hex : ∃ n' k', k' ∈ G n' ∧
          blockOffset k' ≤ blockOffset k + r ∧ blockOffset k + r < activeLen k' :=
        ⟨n, k, hk, by omega, by rw [activeLen_eq]; omega⟩
      simp only [σ, dif_pos hex]
      set n' := Classical.choose hex
      set k' := Classical.choose (Classical.choose_spec hex)
      have hsp := Classical.choose_spec (Classical.choose_spec hex)
      have hkk : k' = k := hblock_uniq hsp.2.1 hsp.2.2 (by omega) (by rw [activeLen_eq]; omega)
      have hsp_mem : k ∈ Icc (p n') (q n') := hkk ▸ (mem_filter.mp hsp.1).1
      have hnn : n' = n := hdisj hsp_mem (mem_filter.mp hk).1
      set j' := Classical.choose (hexp n' k' hsp.1)
      have hj'1 : ((2 : ℝ)⁻¹) ^ (j' + 1) < |a n k| := by
        rw [← hnn, ← hkk]; exact (Classical.choose_spec (hexp n' k' hsp.1)).2.1
      have hj'2 : |a n k| ≤ ((2 : ℝ)⁻¹) ^ j' := by
        rw [← hnn, ← hkk]; exact (Classical.choose_spec (hexp n' k' hsp.1)).2.2
      have hpow_anti : ∀ {u v : ℕ}, u ≤ v → ((2 : ℝ)⁻¹) ^ v ≤ ((2 : ℝ)⁻¹) ^ u := fun huv ↦ by
        rw [inv_pow, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) huv)
      have hjeq : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp := hpow_anti (show j' + 1 ≤ j by omega); linarith [hj_spec.2.2, hj'1]
        · have hp := hpow_anti (show j + 1 ≤ j' by omega); linarith [hj'2, hj_spec.2.1]
      have hbk : blockOffset k' = blockOffset k := congrArg blockOffset hkk
      by_cases hr2 : r = k + 2
      · have he1 : blockOffset k + r = blockOffset k' + (k' + 2) := by omega
        rw [if_pos he1]
        change decide (a n' k' < 0) = if r = k + 2 then decide (a n k < 0) else decide (r = j)
        rw [hnn, hkk, if_pos hr2]
      · have hne1 : blockOffset k + r ≠ blockOffset k' + (k' + 2) := by omega
        rw [if_neg hne1, if_neg hr2]
        change decide (blockOffset k + r = blockOffset k' + j') = decide (r = j)
        have he2 : (blockOffset k + r = blockOffset k' + j') ↔ (r = j) := by omega
        simp [he2]
    refine ⟨blockWeight_of_unique_true hj_spec.1 ?_ ?_, ?_⟩
    · rw [hval j (by omega), if_neg (by omega)]; simp
    · intro r hr hne; rw [hval r (by omega), if_neg (by omega)]; simp [hne]
    · unfold blockSign
      rw [hval (k + 2) (by omega), if_pos rfl]
      by_cases hneg : a n k < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  have hσ_out : ∀ n, ∀ k ∈ Icc (p n) (q n), k ∉ G n → blockWeight σ k = 0 := by
    intro n k hk hnot
    rw [blockWeight_eq_zero_iff]
    intro r hr
    have hno : ¬ ∃ n' k', k' ∈ G n' ∧
        blockOffset k' ≤ blockOffset k + r ∧ blockOffset k + r < activeLen k' := by
      rintro ⟨n', k', hk', h1, h2⟩
      have hkk : k' = k := hblock_uniq h1 h2 (by omega) (by rw [activeLen_eq]; omega)
      subst hkk
      have hnn : n' = n := hdisj (mem_filter.mp hk').1 hk
      subst hnn
      exact hnot hk'
    simp [σ, dif_neg hno]
  have hsep : ∀ {m n : ℕ}, m < n →
      (1 / 4 : ℝ) < ‖treeBasis.projectBranch σ (radEmbed (a n) - radEmbed (a m))‖ := by
    intro m n hmn
    rw [← map_sub radEmbed]
    refine lt_of_lt_of_le ?_ (gammaQuot_le_projectBranch σ (a n - a m) (p n) (q n))
    let S := ∑ k ∈ G n, (a n k) ^ 2
    have hS : (1 / 2 : ℝ) < S := hG_mass n
    have hW_pos : 0 < weightSqSum σ (p n) (q n) := by
      have hGne : (G n).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        simp [S, hemp] at hS; linarith
      rcases hGne with ⟨k₀, hk₀⟩
      have hwk₀ : 0 < blockWeight σ k₀ := by
        rw [(hσ_in n k₀ hk₀).1]; positivity
      exact lt_of_lt_of_le (sq_pos_of_pos hwk₀)
        (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_filter.mp hk₀).1)
    have hW_le : weightSqSum σ (p n) (q n) ≤ 4 * S := by
      have hred : weightSqSum σ (p n) (q n) = ∑ k ∈ G n, blockWeight σ k ^ 2 := by
        unfold weightSqSum
        refine (sum_subset (filter_subset _ _) fun k hk hnot ↦ ?_).symm
        simp [hσ_out n k hk hnot]
      rw [hred, mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hj_sp := Classical.choose_spec (hexp n k hk)
      rw [(hσ_in n k hk).1]
      have hle2 : ((2 : ℝ)⁻¹) ^ Classical.choose (hexp n k hk) ≤ 2 * |a n k| := by
        have := hj_sp.2.1; rw [pow_succ] at this; linarith
      calc (((2 : ℝ)⁻¹) ^ Classical.choose (hexp n k hk)) ^ 2
          ≤ (2 * |a n k|) ^ 2 := pow_le_pow_left₀ (by positivity) hle2 2
        _ = 4 * (a n k) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hsqrtW : Real.sqrt (weightSqSum σ (p n) (q n)) ≤ 2 * Real.sqrt S := by
      calc Real.sqrt (weightSqSum σ (p n) (q n))
          ≤ Real.sqrt (4 * S) := Real.sqrt_le_sqrt hW_le
        _ = 2 * Real.sqrt S := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have hnum_n : S ≤ ∑ k ∈ Icc (p n) (q n), blockWeight σ k * a n k * blockSign σ k := by
      have hred : ∑ k ∈ Icc (p n) (q n), blockWeight σ k * a n k * blockSign σ k =
          ∑ k ∈ G n, blockWeight σ k * |a n k| := by
        have hGsub : G n ⊆ Icc (p n) (q n) := filter_subset _ _
        rw [← sum_subset hGsub]
        · refine sum_congr rfl fun k hk ↦ ?_
          rw [mul_assoc, (hσ_in n k hk).2]
        · intro k hk hnot; simp [hσ_out n k hk hnot]
      rw [hred]
      refine sum_le_sum fun k hk ↦ ?_
      have hj_sp := Classical.choose_spec (hexp n k hk)
      rw [(hσ_in n k hk).1, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hj_sp.2.2 (abs_nonneg _)
    have hnum_m : |∑ k ∈ Icc (p n) (q n), blockWeight σ k * a m k * blockSign σ k| ≤
        (1 / 16 : ℝ) * Real.sqrt (weightSqSum σ (p n) (q n)) := by
      have hqm : q m < p n :=
        lt_of_lt_of_le (hqp m) (hp_mono.monotone (Nat.succ_le_of_lt hmn))
      have hfilt : (Icc (p n) (q n)).filter (q m < ·) = Icc (p n) (q n) :=
        filter_true_of_mem fun k hk ↦ by have := mem_Icc.mp hk; omega
      calc |∑ k ∈ Icc (p n) (q n), blockWeight σ k * a m k * blockSign σ k|
          ≤ ∑ k ∈ Icc (p n) (q n), blockWeight σ k * |a m k| := by
            refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (blockWeight_nonneg σ k), abs_blockSign, mul_one]
        _ = ∑ k ∈ (Icc (p n) (q n)).filter (q m < ·), blockWeight σ k * |a m k| := by rw [hfilt]
        _ ≤ (1 / 16 : ℝ) * Real.sqrt (weightSqSum σ (p n) (q n)) :=
            sum_tail_weighted_le σ (a m) (q m) (p n) (q n) (by norm_num)
              (le_of_lt (hstep_tail (p m)))
    unfold gammaQuot
    rw [if_neg (ne_of_gt hW_pos)]
    have hsp : ∑ k ∈ Icc (p n) (q n), blockWeight σ k * (a n - a m) k * blockSign σ k =
        (∑ k ∈ Icc (p n) (q n), blockWeight σ k * a n k * blockSign σ k) -
        (∑ k ∈ Icc (p n) (q n), blockWeight σ k * a m k * blockSign σ k) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ by change _ * (a n k - a m k) * _ = _; ring
    have hdiff_low : S - (1 / 16) * Real.sqrt (weightSqSum σ (p n) (q n)) ≤
        |∑ k ∈ Icc (p n) (q n), blockWeight σ k * (a n - a m) k * blockSign σ k| := by
      rw [hsp]
      have h1 := le_abs_self ((∑ k ∈ Icc (p n) (q n), blockWeight σ k * a n k * blockSign σ k) -
        (∑ k ∈ Icc (p n) (q n), blockWeight σ k * a m k * blockSign σ k))
      have h2 := le_abs_self (∑ k ∈ Icc (p n) (q n), blockWeight σ k * a m k * blockSign σ k)
      linarith [hnum_n, hnum_m]
    have hsqrtW_pos : 0 < Real.sqrt (weightSqSum σ (p n) (q n)) := Real.sqrt_pos.mpr hW_pos
    have hS_ratio : (7 / 20 : ℝ) < S / Real.sqrt (weightSqSum σ (p n) (q n)) := by
      have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr (by linarith)
      have h7 : (7 / 10 : ℝ) < Real.sqrt S :=
        Real.lt_sqrt_of_sq_lt (by linarith : (7 / 10 : ℝ) ^ 2 < S)
      calc (7 / 20 : ℝ) < Real.sqrt S / 2 := by linarith
        _ = S / (2 * Real.sqrt S) := by
            field_simp [ne_of_gt hsqrtS_pos]
            rw [Real.sq_sqrt (by linarith)]
        _ ≤ S / Real.sqrt (weightSqSum σ (p n) (q n)) :=
            div_le_div_of_nonneg_left (by linarith) hsqrtW_pos hsqrtW
    calc (1 / 4 : ℝ) < 7 / 20 - 1 / 16 := by norm_num
      _ < S / Real.sqrt (weightSqSum σ (p n) (q n)) - 1 / 16 := by linarith
      _ = (S - (1 / 16) * Real.sqrt (weightSqSum σ (p n) (q n))) /
            Real.sqrt (weightSqSum σ (p n) (q n)) := by
            field_simp [ne_of_gt hsqrtW_pos]
      _ ≤ |∑ k ∈ Icc (p n) (q n), blockWeight σ k * (a n - a m) k * blockSign σ k| /
            Real.sqrt (weightSqSum σ (p n) (q n)) :=
            div_le_div_of_nonneg_right hdiff_low (le_of_lt hsqrtW_pos)
  -- Contradict compactness of `fun z : Z ↦ treeBasis.projectBranch σ z`
  let T : Z → TreeSpace := fun z ↦ treeBasis.projectBranch σ (z : TreeSpace)
  rcases hcomp σ with ⟨K, hK, hKnhds⟩
  rcases Metric.mem_nhds_iff.mp hKnhds with ⟨r, hr, hrsub⟩
  let c : ℝ := r / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let z : ℕ → Z := fun n ↦ c • (⟨radEmbed (a n), hstep_mem (p n)⟩ : Z)
  have hmem : ∀ n, T (z n) ∈ K := fun n ↦ hrsub (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    have hzn : ‖(⟨radEmbed (a n), hstep_mem (p n)⟩ : Z)‖ = 1 := by
      change ‖radEmbed (a n)‖ = 1
      rw [radEmbed.norm_map, hstep_norm (p n)]
    rw [hzn, mul_one]; dsimp [c]; linarith)
  rcases hK.tendsto_subseq hmem with ⟨y, _, φ, hφ_mono, hφ_lim⟩
  rcases Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (c * (1 / 4)) (by positivity) with ⟨N, hN⟩
  have hlt : dist (T (z (φ (N + 1)))) (T (z (φ N))) < c * (1 / 4) :=
    hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at hlt
  have hdiff : T (z (φ (N + 1))) - T (z (φ N)) =
      c • (treeBasis.projectBranch σ (radEmbed (a (φ (N + 1))) - radEmbed (a (φ N)))) := by
    simp [T, z, map_smul, map_sub, smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hc.le] at hlt
  have hgt : c * (1 / 4) <
      c * ‖treeBasis.projectBranch σ (radEmbed (a (φ (N + 1))) - radEmbed (a (φ N)))‖ :=
    mul_lt_mul_of_pos_left (hsep (hφ_mono (Nat.lt_succ_self N))) hc
  linarith

section UnivLift

universe u v

/-- Universe lift of `ℝ` carrying an isometric `RCLike` structure in `Type u`. -/
structure KLift : Type u where
  unKLift : ℝ

lemma KLift.ext {a b : KLift.{u}} (h : a.unKLift = b.unKLift) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance : DenselyNormedField KLift.{u} where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.unKLift + b.unKLift⟩
  neg a := ⟨-a.unKLift⟩
  sub a b := ⟨a.unKLift - b.unKLift⟩
  mul a b := ⟨a.unKLift * b.unKLift⟩
  inv a := ⟨a.unKLift⁻¹⟩
  div a b := ⟨a.unKLift / b.unKLift⟩
  nsmul n a := ⟨n • a.unKLift⟩
  zsmul z a := ⟨z • a.unKLift⟩
  nnqsmul q a := ⟨q • a.unKLift⟩
  qsmul q a := ⟨q • a.unKLift⟩
  npow n a := ⟨a.unKLift ^ n⟩
  zpow z a := ⟨a.unKLift ^ z⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  nnratCast q := ⟨q⟩
  ratCast q := ⟨q⟩
  add_assoc _ _ _ := KLift.ext (add_assoc _ _ _)
  zero_add _ := KLift.ext (zero_add _)
  add_zero _ := KLift.ext (add_zero _)
  neg_add_cancel _ := KLift.ext (neg_add_cancel _)
  add_comm _ _ := KLift.ext (add_comm _ _)
  sub_eq_add_neg _ _ := KLift.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := KLift.ext (zero_nsmul _)
  nsmul_succ _ _ := KLift.ext (succ_nsmul _ _)
  zsmul_zero' _ := KLift.ext (zero_zsmul _)
  zsmul_succ' _ _ := KLift.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := KLift.ext (SubNegMonoid.zsmul_neg' _ _)
  mul_assoc _ _ _ := KLift.ext (mul_assoc _ _ _)
  one_mul _ := KLift.ext (one_mul _)
  mul_one _ := KLift.ext (mul_one _)
  left_distrib _ _ _ := KLift.ext (left_distrib _ _ _)
  right_distrib _ _ _ := KLift.ext (right_distrib _ _ _)
  zero_mul _ := KLift.ext (zero_mul _)
  mul_zero _ := KLift.ext (mul_zero _)
  mul_comm _ _ := KLift.ext (mul_comm _ _)
  npow_zero _ := KLift.ext (pow_zero _)
  npow_succ _ _ := KLift.ext (pow_succ _ _)
  zpow_zero' _ := KLift.ext (zpow_zero _)
  zpow_succ' _ _ := KLift.ext (DivInvMonoid.zpow_succ' _ _)
  zpow_neg' _ _ := KLift.ext (DivInvMonoid.zpow_neg' _ _)
  div_eq_mul_inv _ _ := KLift.ext (div_eq_mul_inv _ _)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg KLift.unKLift h)⟩
  mul_inv_cancel a ha := KLift.ext (mul_inv_cancel₀ fun h ↦ ha (KLift.ext h))
  inv_zero := KLift.ext inv_zero
  natCast_zero := KLift.ext Nat.cast_zero
  natCast_succ _ := KLift.ext (Nat.cast_succ _)
  intCast_ofNat _ := KLift.ext (Int.cast_natCast _)
  intCast_negSucc _ := KLift.ext (Int.cast_negSucc _)
  nnqsmul_def _ _ := KLift.ext (NNRat.smul_def _ _)
  qsmul_def _ _ := KLift.ext (Rat.smul_def _ _)
  nnratCast_def _ := KLift.ext (NNRat.cast_def _)
  ratCast_def _ := KLift.ext (Rat.cast_def _)
  norm a := ‖a.unKLift‖
  dist a b := dist a.unKLift b.unKLift
  dist_self a := dist_self a.unKLift
  dist_comm a b := dist_comm a.unKLift b.unKLift
  dist_triangle a b c := dist_triangle a.unKLift b.unKLift c.unKLift
  eq_of_dist_eq_zero h := KLift.ext (eq_of_dist_eq_zero h)
  dist_eq a b := by
    change dist a.unKLift b.unKLift = ‖-a.unKLift + b.unKLift‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  norm_mul a b := norm_mul a.unKLift b.unKLift
  lt_norm_lt r₁ r₂ h₁ hr :=
    let ⟨x, hx₁, hx₂⟩ := NormedField.exists_lt_norm_lt ℝ h₁ hr
    ⟨⟨x⟩, hx₁, hx₂⟩

instance : StarRing KLift.{u} where
  star a := a
  star_involutive _ := rfl
  star_mul a b := KLift.ext (mul_comm a.unKLift b.unKLift)
  star_add _ _ := rfl

noncomputable instance : NormedAlgebra ℝ KLift.{u} where
  smul r a := ⟨r * a.unKLift⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨r⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  commutes' r a := KLift.ext (mul_comm r a.unKLift)
  smul_def' _ _ := rfl
  norm_smul_le r a := (norm_mul r a.unKLift).le

instance : CompleteSpace KLift.{u} := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hv : CauchySeq (fun n ↦ (u n).unKLift) := Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  rcases cauchySeq_tendsto_of_complete hv with ⟨r, hr⟩
  exact ⟨⟨r⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hr ε hε⟩

instance KLift.instPartialOrder : PartialOrder KLift.{u} :=
  PartialOrder.lift KLift.unKLift fun _ _ ↦ KLift.ext

noncomputable instance : RCLike KLift.{u} where
  re := { toFun := KLift.unKLift, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  im := { toFun := fun _ ↦ 0, map_zero' := rfl, map_add' := fun _ _ ↦ (add_zero 0).symm }
  I := ⟨0⟩
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := KLift.ext (by change z.unKLift + 0 * 0 = z.unKLift; ring)
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by change z.unKLift * w.unKLift = z.unKLift * w.unKLift - 0 * 0; ring
  mul_im_ax _ _ := by change (0 : ℝ) = _ * 0 + 0 * _; ring
  conj_re_ax _ := rfl
  conj_im_ax _ := neg_zero.symm
  conj_I_ax := KLift.ext neg_zero.symm
  norm_sq_eq_def_ax z := by
    change ‖z.unKLift‖ ^ 2 = z.unKLift * z.unKLift + 0 * 0
    rw [Real.norm_eq_abs, sq_abs]; ring
  mul_im_I_ax _ := mul_zero 0
  toPartialOrder := KLift.instPartialOrder
  le_iff_re_im := ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩
  toDecidableEq := Classical.decEq _

/-- Universe lift of `TreeSpace` in `Type v` as a `KLift.{u}`-Banach space. -/
structure ELift : Type v where
  unELift : TreeSpace

lemma ELift.ext {x y : ELift.{v}} (h : x.unELift = y.unELift) : x = y := by
  cases x; cases y; cases h; rfl

noncomputable instance : NormedAddCommGroup ELift.{v} where
  zero := ⟨0⟩
  add x y := ⟨x.unELift + y.unELift⟩
  neg x := ⟨-x.unELift⟩
  sub x y := ⟨x.unELift - y.unELift⟩
  nsmul n x := ⟨n • x.unELift⟩
  zsmul z x := ⟨z • x.unELift⟩
  add_assoc _ _ _ := ELift.ext (add_assoc _ _ _)
  zero_add _ := ELift.ext (zero_add _)
  add_zero _ := ELift.ext (add_zero _)
  neg_add_cancel _ := ELift.ext (neg_add_cancel _)
  add_comm _ _ := ELift.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ELift.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ELift.ext (zero_nsmul _)
  nsmul_succ _ _ := ELift.ext (succ_nsmul _ _)
  zsmul_zero' _ := ELift.ext (zero_zsmul _)
  zsmul_succ' _ _ := ELift.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ELift.ext (SubNegMonoid.zsmul_neg' _ _)
  norm x := ‖x.unELift‖
  dist x y := dist x.unELift y.unELift
  dist_self x := dist_self x.unELift
  dist_comm x y := dist_comm x.unELift y.unELift
  dist_triangle x y z := dist_triangle x.unELift y.unELift z.unELift
  eq_of_dist_eq_zero h := ELift.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.unELift y.unELift = ‖-x.unELift + y.unELift‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]

noncomputable instance : NormedSpace KLift.{u} ELift.{v} where
  smul c x := ⟨c.unKLift • x.unELift⟩
  one_smul x := ELift.ext (one_smul ℝ x.unELift)
  mul_smul a b x := ELift.ext (mul_smul a.unKLift b.unKLift x.unELift)
  smul_zero a := ELift.ext (smul_zero a.unKLift)
  smul_add a x y := ELift.ext (smul_add a.unKLift x.unELift y.unELift)
  add_smul a b x := ELift.ext (add_smul a.unKLift b.unKLift x.unELift)
  zero_smul x := ELift.ext (zero_smul ℝ x.unELift)
  norm_smul_le a x := (norm_smul a.unKLift x.unELift).le

instance : CompleteSpace ELift.{v} := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hv : CauchySeq (fun n ↦ (u n).unELift) := Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  rcases cauchySeq_tendsto_of_complete hv with ⟨x, hx⟩
  exact ⟨⟨x⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hx ε hε⟩

lemma elift_mk_isometry : Isometry (ELift.mk : TreeSpace → ELift.{v}) := Isometry.of_dist_eq fun _ _ ↦ rfl
lemma elift_val_isometry : Isometry (ELift.unELift.{v} : ELift.{v} → TreeSpace) := Isometry.of_dist_eq fun _ _ ↦ rfl

noncomputable def treeBasisLift : OMA.S_mo_513068.TreeBasis KLift.{u} ELift.{v} where
  vector t := ⟨treeBasis.vector t⟩
  coord t := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨treeBasis.coord t x.unELift⟩
      map_add' := fun x y ↦ KLift.ext (map_add (treeBasis.coord t) x.unELift y.unELift)
      map_smul' := fun c x ↦ KLift.ext (map_smul (treeBasis.coord t) c.unKLift x.unELift) }
    ‖treeBasis.coord t‖ (fun x ↦ (treeBasis.coord t).le_opNorm x.unELift)
  enumeration := treeBasis.enumeration
  biorthogonal s t := by
    change KLift.mk (treeBasis.coord s (treeBasis.vector t)) = _
    rw [treeBasis.biorthogonal s t]
    split_ifs <;> rfl
  expansion x := by
    have hx := treeBasis.expansion x.unELift
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    rcases Metric.tendsto_atTop.mp hx ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsum : (∑ i ∈ range n,
        (⟨treeBasis.coord (treeBasis.enumeration i) x.unELift⟩ : KLift.{u}) •
          (⟨treeBasis.vector (treeBasis.enumeration i)⟩ : ELift.{v})).unELift =
        ∑ i ∈ range n, treeBasis.coord (treeBasis.enumeration i) x.unELift •
          treeBasis.vector (treeBasis.enumeration i) := by
      clear hn
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ]
        exact congrArg (fun z : TreeSpace ↦ z +
          treeBasis.coord (treeBasis.enumeration k) x.unELift •
            treeBasis.vector (treeBasis.enumeration k)) ih
    change dist (ELift.unELift.{v} (∑ i ∈ range n,
        (⟨treeBasis.coord (treeBasis.enumeration i) x.unELift⟩ : KLift.{u}) •
          (⟨treeBasis.vector (treeBasis.enumeration i)⟩ : ELift.{v}))) x.unELift < ε
    rw [hsum]
    exact hN n hn
  projection S hS := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨treeBasis.projection S hS x.unELift⟩
      map_add' := fun x y ↦ ELift.ext (map_add (treeBasis.projection S hS) x.unELift y.unELift)
      map_smul' := fun c x ↦ ELift.ext (map_smul (treeBasis.projection S hS) c.unKLift x.unELift) }
    ‖treeBasis.projection S hS‖ (fun x ↦ (treeBasis.projection S hS).le_opNorm x.unELift)
  projection_coord S hS x t :=
    ⟨fun ht ↦ KLift.ext ((treeBasis.projection_coord S hS x.unELift t).1 ht),
     fun ht ↦ KLift.ext ((treeBasis.projection_coord S hS x.unELift t).2 ht)⟩
  uniform_bound :=
    let ⟨C, hC⟩ := treeBasis.uniform_bound
    ⟨C, fun S hS ↦ le_trans (LinearMap.mkContinuous_norm_le _ (norm_nonneg _)
      fun x ↦ (treeBasis.projection S hS).le_opNorm x.unELift) (hC S hS)⟩

def downSub (W : Submodule KLift.{u} ELift.{v}) : Submodule ℝ TreeSpace where
  carrier := {x | (⟨x⟩ : ELift.{v}) ∈ W}
  zero_mem' := W.zero_mem
  add_mem' hx hy := W.add_mem hx hy
  smul_mem' c _ hx := W.smul_mem ⟨c⟩ hx

def upSub (Y : Submodule ℝ TreeSpace) : Submodule KLift.{u} ELift.{v} where
  carrier := {x : ELift.{v} | x.unELift ∈ Y}
  zero_mem' := Y.zero_mem
  add_mem' hx hy := Y.add_mem hx hy
  smul_mem' c _ hx := Y.smul_mem c.unKLift hx

lemma downSub_isClosed {W : Submodule KLift.{u} ELift.{v}} (hW : IsClosed (W : Set ELift.{v})) :
    IsClosed (downSub W : Set TreeSpace) :=
  hW.preimage elift_mk_isometry.continuous

lemma upSub_isClosed {Y : Submodule ℝ TreeSpace} (hY : IsClosed (Y : Set TreeSpace)) :
    IsClosed (upSub.{u, v} Y : Set ELift.{v}) :=
  hY.preimage elift_val_isometry.continuous

lemma downSub_not_finDim {W : Submodule KLift.{u} ELift.{v}}
    (hW : ¬ FiniteDimensional KLift.{u} W) : ¬ FiniteDimensional ℝ (downSub W) := by
  intro hfin
  have : Module.Finite ℝ (downSub W) := hfin
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℝ (downSub W)
  let dnC : (Fin n → KLift.{u}) → (Fin n → ℝ) := fun c i ↦ KLift.unKLift.{u} (c i)
  let g : (Fin n → KLift.{u}) →ₗ[KLift.{u}] W :=
    { toFun := fun c ↦ ⟨ELift.mk.{v} (f (dnC c)).1, (f (dnC c)).2⟩
      map_add' := fun a b ↦ Subtype.ext (ELift.ext
        (congrArg (fun z : downSub W ↦ z.1) (map_add f (dnC a) (dnC b))))
      map_smul' := fun r a ↦ Subtype.ext (ELift.ext
        (congrArg (fun z : downSub W ↦ z.1) (map_smul f (KLift.unKLift.{u} r) (dnC a)))) }
  have hg : Function.Surjective g := fun w ↦ by
    obtain ⟨c, hc⟩ := hf ⟨ELift.unELift.{v} w.1, w.2⟩
    exact ⟨fun i ↦ KLift.mk.{u} (c i),
      Subtype.ext (ELift.ext (congrArg (fun z : downSub W ↦ z.1) hc))⟩
  exact hW (Module.Finite.of_surjective g hg)

lemma upSub_not_finDim {Y : Submodule ℝ TreeSpace} (hY : ¬ FiniteDimensional ℝ Y) :
    ¬ FiniteDimensional KLift.{u} (upSub.{u, v} Y) := by
  intro hfin
  have : Module.Finite KLift.{u} (upSub.{u, v} Y) := hfin
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' KLift.{u} (upSub.{u, v} Y)
  let upC : (Fin n → ℝ) → (Fin n → KLift.{u}) := fun c i ↦ KLift.mk.{u} (c i)
  let g : (Fin n → ℝ) →ₗ[ℝ] Y :=
    { toFun := fun c ↦ ⟨ELift.unELift.{v} (f (upC c)).1, (f (upC c)).2⟩
      map_add' := fun a b ↦ Subtype.ext
        (congrArg (fun z : upSub.{u, v} Y ↦ ELift.unELift.{v} z.1) (map_add f (upC a) (upC b)))
      map_smul' := fun r a ↦ Subtype.ext
        (congrArg (fun z : upSub.{u, v} Y ↦ ELift.unELift.{v} z.1)
          (map_smul f (KLift.mk.{u} r) (upC a))) }
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨c, hc⟩ := hf ⟨ELift.mk.{v} y.1, y.2⟩
    exact ⟨fun i ↦ KLift.unKLift.{u} (c i),
      Subtype.ext (congrArg (fun z : upSub.{u, v} Y ↦ ELift.unELift.{v} z.1) hc)⟩
  exact hY (Module.Finite.of_surjective g hg)

lemma no_l1_subspace_lift :
    ¬ ∃ W : Submodule KLift.{u} ELift.{v}, IsClosed (W : Set ELift.{v}) ∧
      Nonempty (lp (fun _ : ℕ ↦ KLift.{u}) 1 ≃L[KLift.{u}] W) := by
  rintro ⟨W, hWc, ⟨Ψ⟩⟩
  have h1pos : 0 < (1 : ENNReal).toReal := by norm_num
  have hmem_up : ∀ a : lp (fun _ : ℕ ↦ ℝ) 1,
      Memℓp (fun n ↦ (⟨a n⟩ : KLift.{u})) 1 := fun a ↦
    (memℓp_gen_iff h1pos).mpr (by exact (memℓp_gen_iff (f := fun n ↦ a n) h1pos).mp a.2)
  have hmem_dn : ∀ b : lp (fun _ : ℕ ↦ KLift.{u}) 1,
      Memℓp (fun n ↦ KLift.unKLift.{u} (b n)) 1 := fun b ↦
    (memℓp_gen_iff h1pos).mpr (by exact (memℓp_gen_iff (f := fun n ↦ b n) h1pos).mp b.2)
  let up1 : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ KLift.{u}) 1 :=
    fun a ↦ ⟨fun n ↦ ⟨a n⟩, hmem_up a⟩
  let dn1 : lp (fun _ : ℕ ↦ KLift.{u}) 1 → lp (fun _ : ℕ ↦ ℝ) 1 :=
    fun b ↦ ⟨fun n ↦ KLift.unKLift.{u} (b n), hmem_dn b⟩
  have hup_norm : ∀ a, ‖up1 a‖ = ‖a‖ := fun a ↦ by
    rw [lp.norm_eq_tsum_rpow h1pos, lp.norm_eq_tsum_rpow h1pos]; rfl
  have hdn_norm : ∀ b, ‖dn1 b‖ = ‖b‖ := fun b ↦ by
    rw [lp.norm_eq_tsum_rpow h1pos, lp.norm_eq_tsum_rpow h1pos]; rfl
  let fwd : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] downSub W := LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨ELift.unELift.{v} (Ψ (up1 a)).1, (Ψ (up1 a)).2⟩
      map_add' := fun a b ↦ by
        have h : up1 (a + b) = up1 a + up1 b := Subtype.ext (funext fun _ ↦ rfl)
        exact Subtype.ext (congrArg (fun z : W ↦ ELift.unELift.{v} z.1) (h ▸ map_add Ψ (up1 a) (up1 b)))
      map_smul' := fun r a ↦ by
        have h : up1 (r • a) = (⟨r⟩ : KLift.{u}) • up1 a := Subtype.ext (funext fun _ ↦ rfl)
        exact Subtype.ext (congrArg (fun z : W ↦ ELift.unELift.{v} z.1)
          (h ▸ map_smul Ψ (⟨r⟩ : KLift.{u}) (up1 a))) }
    ‖(Ψ : lp (fun _ : ℕ ↦ KLift.{u}) 1 →L[KLift.{u}] W)‖
    (fun a ↦ by
      have := (Ψ : lp (fun _ : ℕ ↦ KLift.{u}) 1 →L[KLift.{u}] W).le_opNorm (up1 a)
      rwa [hup_norm a] at this)
  let liftW : downSub W → W := fun w ↦ ⟨⟨w.1⟩, w.2⟩
  let bwd : downSub W →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := LinearMap.mkContinuous
    { toFun := fun w ↦ dn1 (Ψ.symm (liftW w))
      map_add' := fun x y ↦ by
        have := map_add Ψ.symm (liftW x) (liftW y)
        exact Subtype.ext (funext fun n ↦ congrArg (fun b : lp (fun _ : ℕ ↦ KLift.{u}) 1 ↦ KLift.unKLift.{u} (b n)) this)
      map_smul' := fun r x ↦ by
        have := map_smul Ψ.symm (⟨r⟩ : KLift.{u}) (liftW x)
        exact Subtype.ext (funext fun n ↦ congrArg (fun b : lp (fun _ : ℕ ↦ KLift.{u}) 1 ↦ KLift.unKLift.{u} (b n)) this) }
    ‖(Ψ.symm : W →L[KLift.{u}] lp (fun _ : ℕ ↦ KLift.{u}) 1)‖
    (fun w ↦ (hdn_norm (Ψ.symm (liftW w))).trans_le
      ((Ψ.symm : W →L[KLift.{u}] lp (fun _ : ℕ ↦ KLift.{u}) 1).le_opNorm (liftW w)))
  let Φ : lp (fun _ : ℕ ↦ ℝ) 1 ≃L[ℝ] downSub W :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd
      (fun a ↦ Subtype.ext (funext fun n ↦
        congrArg (fun b : lp (fun _ : ℕ ↦ KLift.{u}) 1 ↦ KLift.unKLift.{u} (b n)) (Ψ.symm_apply_apply (up1 a))))
      (fun w ↦ Subtype.ext (congrArg (fun z : W ↦ ELift.unELift.{v} z.1)
        (Ψ.apply_symm_apply (liftW w))))
  exact no_l1_subspace ⟨downSub W, downSub_isClosed hWc, ⟨Φ⟩⟩

theorem disproof_univ :
    ¬ (∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
        [CompleteSpace E],
      ∀ B : OMA.S_mo_513068.TreeBasis 𝕜 E,
        (¬ ∃ W : Submodule 𝕜 E, IsClosed (W : Set E) ∧
          Nonempty (lp (fun _ : ℕ ↦ 𝕜) 1 ≃L[𝕜] W)) →
        ∀ Y : Submodule 𝕜 E, IsClosed (Y : Set E) → ¬ FiniteDimensional 𝕜 Y →
          (∃ (σ : ℕ → Bool) (W : Submodule 𝕜 E), W ≤ Y ∧
            IsClosed (W : Set E) ∧ ¬ FiniteDimensional 𝕜 W ∧
            ∃ c : ℝ, 0 < c ∧ ∀ w : W, c * ‖w‖ ≤ ‖B.projectBranch σ (w : E)‖) ∨
          ∃ Z : Submodule 𝕜 E, Z ≤ Y ∧ IsClosed (Z : Set E) ∧ ¬ FiniteDimensional 𝕜 Z ∧
            ∀ σ : ℕ → Bool, IsCompactOperator (fun z : Z ↦ B.projectBranch σ (z : E))) := by
  intro h
  rcases h KLift.{u} ELift.{v} treeBasisLift.{u, v} no_l1_subspace_lift.{u, v}
      (upSub.{u, v} radSubspace) (upSub_isClosed radSubspace_isClosed)
      (upSub_not_finDim radSubspace_not_finiteDimensional) with
    ⟨σ, W, hWle, hWc, hWinf, c, hc, hlow⟩ | ⟨Z, hZle, hZc, hZinf, hcomp⟩
  · refine not_alt1 σ ⟨downSub W, fun x hx ↦ hWle hx, downSub_isClosed hWc,
      downSub_not_finDim hWinf, c, hc, fun w ↦ ?_⟩
    have hw : (⟨w.1⟩ : ELift.{v}) ∈ W := w.2
    exact hlow ⟨⟨w.1⟩, hw⟩
  · refine not_alt2 ⟨downSub Z, fun x hx ↦ hZle hx, downSub_isClosed hZc,
      downSub_not_finDim hZinf, fun σ ↦ ?_⟩
    rcases hcomp σ with ⟨K, hK, hKnhds⟩
    rcases Metric.mem_nhds_iff.mp hKnhds with ⟨r, hr, hrsub⟩
    refine ⟨ELift.unELift.{v} '' K, hK.image elift_val_isometry.continuous,
      Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz ↦ ?_⟩⟩
    have hzZ : (⟨z.1⟩ : ELift.{v}) ∈ Z := z.2
    let z' : Z := ⟨⟨z.1⟩, hzZ⟩
    have hz' : z' ∈ Metric.ball (0 : Z) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have h0 : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact h0
    exact ⟨treeBasisLift.{u, v}.projectBranch σ z'.1, hrsub hz', rfl⟩

end UnivLift

end MO513068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513068.main) :=
  MO513068.disproof_univ

