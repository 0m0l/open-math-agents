import FormalConjectures.Wikipedia.Hadamard

/-!
# Hadamard matrices from one-sided cuts of two cyclic subsets

-- Credit: @Ethant35

For an odd residual quarter-order k, take v = 2k-1. We need two subsets of a
cycle on v points such that every step 1 through k-1 sends at least k points
out of the two sets in total. Neither size nor an equality is imposed.
At lengths divisible by three the order-three step is replaced by one
constraint counting monochromatic triples.

The sums of the signed words are odd. The one-sided inequalities give an
upper bound of two for the sum of their squares. Equality forces both sums
to be units and every cut to be tight. A double border then gives the
desired real matrix. These are sufficient conditions via binary Legendre
pairs, and may be stronger than existence of unstructured Hadamard matrices.
The Sylvester and two Paley constructions remove all other parameters.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R3

open Matrix

/-- Ordinary cyclic cut packing, away from the short triples. -/
def H1 : Prop :=
  ∀ k v : ℕ, 1 < k → Odd k → v + 1 = 2 * k →
    ¬ IsPrimePow v → ¬ IsPrimePow (4 * k - 1) → ¬ 3 ∣ v →
    ∃ A B : Finset (ZMod v), ∀ t : ZMod v, t ≠ 0 → t.val < k →
      k ≤ (A.filter fun x => x + t ∉ A).card + (B.filter fun x => x + t ∉ B).card

/-- At lengths divisible by three, bound the number of starting points
of monochromatic triples in the two words instead of testing the short step. -/
def H2 : Prop :=
  ∀ k v : ℕ, 1 < k → Odd k → v + 1 = 2 * k →
    ¬ IsPrimePow v → ¬ IsPrimePow (4 * k - 1) → 3 ∣ v → ∀ [NeZero v],
    let d : ZMod v := ↑(v / 3)
    ∃ A B : Finset (ZMod v),
      (∀ t : ZMod v, t ≠ 0 → t.val < k → t ≠ d →
        k ≤ (A.filter fun x => x + t ∉ A).card + (B.filter fun x => x + t ∉ B).card) ∧
      (Finset.univ.filter fun x => (x ∈ A ↔ x+d ∈ A) ∧ (x+d ∈ A ↔ x+d+d ∈ A)).card +
      (Finset.univ.filter fun x => (x ∈ B ↔ x+d ∈ B) ∧ (x+d ∈ B ↔ x+d+d ∈ B)).card + 2 ≤ k

section Cycles

variable {v : ℕ} [NeZero v]

lemma shift_sum (a : ZMod v → ℝ) (t : ZMod v) :
    ∑ x, a (x + t) = ∑ x, a x :=
  Equiv.sum_comp (Equiv.addRight t) a

lemma negative_shift (a : ZMod v → ℝ) (t : ZMod v) :
    ∑ x, a x * a (x + -t) = ∑ x, a x * a (x + t) := by
  rw [← shift_sum (fun x => a x * a (x + -t)) t]
  simp [mul_comm]

/-- The linear terms telescope around the cycle. -/
lemma directed_cut (A : Finset (ZMod v)) (a : ZMod v → ℝ)
    (ha : ∀ x, a x = if x ∈ A then 1 else -1) (t : ZMod v) :
    (∑ x, a x * a (x+t)) = (v : ℝ) - 4 * (A.filter fun x => x+t ∉ A).card := by
  have hc : (A.filter fun x => x+t ∉ A) =
      Finset.univ.filter fun x => x ∈ A ∧ x+t ∉ A := by ext; simp
  have h (x : ZMod v) : a x * a (x+t) =
      1 - 4 * (if x ∈ A ∧ x+t ∉ A then (1:ℝ) else 0) + a x - a (x+t) := by
    rw [ha,ha]
    by_cases h₁ : x ∈ A <;> by_cases h₂ : x+t ∈ A <;> norm_num [h₁,h₂]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_boole,shift_sum,hc]
  simp [ZMod.card]

/-- A triangle contributes 3 if constant and -1 otherwise. -/
lemma triple_shift (A : Finset (ZMod v)) (a : ZMod v → ℝ)
    (ha : ∀ x, a x = if x ∈ A then 1 else -1) (d : ZMod v) (hd : d+d+d = 0) :
    3 * (∑ x, a x * a (x+d)) =
    4 * ((Finset.univ.filter fun x => (x ∈ A ↔ x+d ∈ A) ∧ (x+d ∈ A ↔ x+d+d ∈ A)).card : ℝ)
      - v := by
  let f := fun x => a x * a (x+d)
  have h (x : ZMod v) : f x + f (x+d) + f (x+(d+d)) =
      4 * (if (x ∈ A ↔ x+d ∈ A) ∧ (x+d ∈ A ↔ x+d+d ∈ A) then (1:ℝ) else 0) - 1 := by
    have hz : x+(d+d)+d = x := by rw [add_assoc x,hd,add_zero]
    dsimp [f]
    rw [hz,← add_assoc x d d]
    simp_rw [ha]
    by_cases h₁ : x ∈ A <;> by_cases h₂ : x+d ∈ A <;> by_cases h₃ : x+d+d ∈ A <;>
      norm_num [h₁,h₂,h₃]
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => h x
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift_sum,shift_sum,
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole] at H
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at H
  dsimp [f] at H
  linarith

lemma odd_weight {k : ℕ} (hv : v + 1 = 2*k) (A : Finset (ZMod v))
    (a : ZMod v → ℝ) (ha : ∀ x, a x = if x ∈ A then 1 else -1) :
    1 ≤ (∑ x, a x) ^ 2 := by
  have h (x : ZMod v) : a x = 2 * (if x ∈ A then 1 else 0) - 1 := by
    rw [ha]
    by_cases e : x ∈ A <;> norm_num [e]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    Finset.filter_mem_eq_inter,Finset.univ_inter]
  rcases show A.card + 1 ≤ k ∨ k ≤ A.card by omega with h|h
  · have d : 2 * (A.card : ℝ) + 1 ≤ v := by exact_mod_cast (by omega : 2 * A.card + 1 ≤ v)
    nlinarith
  · have d : (v : ℝ) + 1 ≤ 2 * A.card := by exact_mod_cast (by omega : v + 1 ≤ 2 * A.card)
    nlinarith

lemma sum_correlation (a : ZMod v → ℝ) :
    ∑ t, ∑ x, a x * a (x+t) = (∑ x, a x) ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, show ∀ x, ∑ t, a (x+t) = ∑ t, a t from
    fun x => Equiv.sum_comp (Equiv.addLeft x) a]
  rw [← Finset.sum_mul,sq]

/-- With odd word length, upper bounds -2 at nonzero lags leave no slack. -/
lemma tight (a b : ZMod v → ℝ)
    (ha : 1 ≤ (∑ x, a x)^2) (hb : 1 ≤ (∑ x, b x)^2)
    (hc : ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) ≤
        (if t = 0 then 2 * ((v:ℝ)+1) else 0) - 2) :
    ((∑ x, a x) = 1 ∨ (∑ x, a x) = -1) ∧
    ((∑ x, b x) = 1 ∨ (∑ x, b x) = -1) ∧
    ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) =
        (if t = 0 then 2 * ((v:ℝ)+1) else 0) - 2 := by
  let f := fun t => (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t))
  let g := fun t : ZMod v => (if t = 0 then 2 * ((v:ℝ)+1) else 0) - 2
  have sf : ∑ t, f t = (∑ x, a x)^2 + (∑ x, b x)^2 := by
    simp only [f,Finset.sum_add_distrib,sum_correlation]
  have sg : ∑ t, g t = 2 := by
    dsimp [g]
    rw [Finset.sum_sub_distrib]
    simp [ZMod.card]
    ring
  have le : ∀ t ∈ Finset.univ, f t ≤ g t := fun t _ => hc t
  have eq : ∑ t, f t = ∑ t, g t :=
    le_antisymm (Finset.sum_le_sum le) (by rw [sf,sg]; linarith)
  refine ⟨?_, ?_, fun t => (Finset.sum_eq_sum_iff_of_le le).mp eq t (Finset.mem_univ _)⟩
  · apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    linarith
  · apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    linarith

lemma short_step {v : ℕ} (h3 : 3 ∣ v) :
    (↑(v / 3) : ZMod v) + ↑(v / 3) + ↑(v / 3) = 0 := by
  rw [← Nat.cast_add, ← Nat.cast_add, show v / 3 + v / 3 + v / 3 = v by omega,
    ZMod.natCast_self]

lemma check_half {k : ℕ} (hv : v + 1 = 2*k) (A B : Finset (ZMod v)) (a b : ZMod v → ℝ)
    (ha : ∀ x, a x = if x ∈ A then 1 else -1)
    (hb : ∀ x, b x = if x ∈ B then 1 else -1)
    (h : ∀ t : ZMod v, t ≠ 0 → t.val < k →
      k ≤ (A.filter fun x => x+t ∉ A).card + (B.filter fun x => x+t ∉ B).card ∨
      (t+t+t = 0 ∧
      (Finset.univ.filter fun x => (x ∈ A ↔ x+t ∈ A) ∧ (x+t ∈ A ↔ x+t+t ∈ A)).card +
      (Finset.univ.filter fun x => (x ∈ B ↔ x+t ∈ B) ∧ (x+t ∈ B ↔ x+t+t ∈ B)).card + 2 ≤ k)) :
    ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) ≤
        (if t = 0 then 2 * ((v:ℝ)+1) else 0) - 2 := by
  have hr : (v:ℝ) + 1 = 2*k := by exact_mod_cast hv
  have half (t : ZMod v) (ht : t ≠ 0) (hlt : t.val < k) :
      (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) ≤ -2 := by
    rcases h t ht hlt with hc | ⟨h3,hm⟩
    · rw [directed_cut A a ha t,directed_cut B b hb t]
      have he := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast at he
      linarith
    · have he := Nat.cast_le (α := ℝ) |>.mpr hm
      push_cast at he
      linarith [triple_shift A a ha t h3,triple_shift B b hb t h3]
  intro t
  split_ifs with ht
  · subst t
    rw [directed_cut A a ha 0,directed_cut B b hb 0]
    simp
    linarith
  rw [zero_sub]
  by_cases hlt : t.val < k
  · exact half t ht hlt
  · let _ : NeZero t := ⟨ht⟩
    rw [← negative_shift a t, ← negative_shift b t]
    apply half _ (neg_ne_zero.mpr ht)
    rw [ZMod.val_neg_of_ne_zero]
    omega

-- Mixed-sum reflection adapted from the quaternary border construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H1.lean#L43-L58 (via LTS Wiki)
lemma mixed_sum (a b : ZMod v → ℝ) (i k : ZMod v) :
    (∑ j, a (j + i) * b (k - j)) = ∑ j, b (j + i) * a (k - j) := by
  let e : ZMod v ≃ ZMod v := Equiv.subLeft (k - i)
  calc
    _ = ∑ j, a (e j + i) * b (k - e j) :=
      (e.sum_comp fun j => a (j + i) * b (k - j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have h₁ : e j + i = k - j := by
        change k - i - j + i = k - j
        abel
      have h₂ : k - e j = j + i := by
        change k - (k - i - j) = j + i
        abel
      rw [h₁, h₂, mul_comm]

lemma recenter (a : ZMod v → ℝ) (i k : ZMod v) :
    (∑ j, a (j+i) * a (j+k)) = ∑ x, a x * a (x+(k-i)) := by
  rw [← shift_sum (fun x => a x * a (x+(k-i))) i]
  simp

lemma reflect (a : ZMod v → ℝ) (i k : ZMod v) :
    (∑ j, a (i-j) * a (k-j)) = (∑ j, a (j+i) * a (j+k)) := by
  simpa only [Equiv.neg_apply, sub_eq_add_neg, add_comm] using
    Equiv.sum_comp (Equiv.neg (ZMod v)) (fun j => a (j+i) * a (j+k))

lemma neg_entry {x : ℝ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
  rcases h with rfl | rfl <;> simp

/-- Reflected cores cancel the cross terms. The two margins may have either
sign, and determine the four corner entries without relabelling either word. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H1.lean#L67-L158 (via LTS Wiki, adapted to real signs)
lemma border (a b : ZMod v → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1)
    (sa : (∑ x, a x) = 1 ∨ (∑ x, a x) = -1)
    (sb : (∑ x, b x) = 1 ∨ (∑ x, b x) = -1)
    (hc : ∀ t, (∑ x, a x * a (x+t)) + (∑ x, b x * b (x+t)) =
        (if t = 0 then 2 * ((v:ℝ)+1) else 0) - 2) :
    ∃ M : Matrix (Fin (2 * (v+1))) (Fin (2 * (v+1))) ℝ,
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card (Fin (2 * (v+1))) : ℝ) • 1 := by
  let S := Bool ⊕ (ZMod v ⊕ ZMod v)
  let H : Matrix S S ℝ := Matrix.of fun i j =>
    match i, j with
    | .inl false, .inl false => -(∑ x, a x)
    | .inl false, .inl true => -(∑ x, b x)
    | .inl true, .inl false => ∑ x, b x
    | .inl true, .inl true => -(∑ x, a x)
    | .inl _, .inr (.inl _) => 1
    | .inl r, .inr (.inr _) => if r then -1 else 1
    | .inr (.inl _), .inl _ => 1
    | .inr (.inr _), .inl s => if s then -1 else 1
    | .inr (.inl i), .inr (.inl j) => a (j+i)
    | .inr (.inl i), .inr (.inr j) => b (j+i)
    | .inr (.inr i), .inr (.inl j) => -b (i-j)
    | .inr (.inr i), .inr (.inr j) => a (i-j)
  have entry (i j : S) : H i j = 1 ∨ H i j = -1 := by
    rcases i with r | (i | i) <;> rcases j with s | (j | j)
    all_goals
      (try cases r) <;> (try cases s) <;>
        first | exact neg_entry sa | exact neg_entry sb | exact sb | exact ha _ |
          exact hb _ | exact neg_entry (hb _) | exact Or.inl rfl | exact Or.inr rfl
  let dot := fun i k => ∑ j, H i j * H k j
  have flip (i k : S) : dot i k = dot k i := by simp only [dot,mul_comm]
  have reflSum (f : ZMod v → ℝ) (i : ZMod v) :
      (∑ j, f (i-j)) = ∑ j, f j := (Equiv.subLeft i).sum_comp f
  have top (r : Bool) (k : ZMod v) : dot (.inl r) (.inr (.inl k)) = 0 := by
    cases r <;> simp [dot,H,S,Fintype.sum_sum_type,shift_sum]; ring
  have bot (r : Bool) (k : ZMod v) : dot (.inl r) (.inr (.inr k)) = 0 := by
    cases r <;> simp [dot,H,S,Fintype.sum_sum_type,reflSum]; ring
  have between (i k : ZMod v) : dot (.inr (.inl i)) (.inr (.inr k)) = 0 := by
    simp [dot,H,S,Fintype.sum_sum_type,mixed_sum a b]
  have corr (i k : ZMod v) (hne : i ≠ k) :
      (∑ j, a (j+i) * a (j+k)) + (∑ j, b (j+i) * b (j+k)) = -2 := by
    rw [recenter,recenter,hc,if_neg (sub_ne_zero.mpr hne.symm),zero_sub]
  have orth (i k : S) (h : i ≠ k) : dot i k = 0 := by
    rcases i with r | (i | i) <;> rcases k with s | (k | k)
    · cases r <;> cases s
      · exact (h rfl).elim
      · simp [dot,H,S,Fintype.sum_sum_type]; ring
      · simp [dot,H,S,Fintype.sum_sum_type]; ring
      · exact (h rfl).elim
    · exact top r k
    · exact bot r k
    · rw [flip,top]
    · have h' : i ≠ k := fun he => h (by rw [he])
      simp [dot,H,S,Fintype.sum_sum_type]
      linarith [corr i k h']
    · exact between i k
    · rw [flip,bot]
    · rw [flip,between]
    · have h' : i ≠ k := fun he => h (by rw [he])
      simp [dot,H,S,Fintype.sum_sum_type,reflect]
      linarith [corr i k h']
  have card : Fintype.card S = 2 * (v+1) := by simp [S,ZMod.card]; omega
  let e : Fin (2 * (v+1)) ≃ S := (Fintype.equivFinOfCardEq card).symm
  refine ⟨H.submatrix e e, fun i j => entry _ _, ?_⟩
  ext i k
  change (∑ j, H (e i) (e j) * H (e k) (e j)) = _
  rw [e.sum_comp (fun j => H (e i) j * H (e k) j)]
  change dot (e i) (e k) = _
  by_cases hik : i = k
  · subst k
    have unit (j : S) : H (e i) j * H (e i) j = 1 := by
      rcases entry (e i) j with h | h <;> rw [h] <;> norm_num
    simp only [dot,unit,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Fintype.card_fin,
      Matrix.smul_apply,Matrix.one_apply,if_true,smul_eq_mul,mul_one]
  · rw [orth _ _ (fun he => hik (e.injective he))]
    simp [Matrix.smul_apply,hik]
end Cycles

/- The following Paley and product lemmas are due to @RequirePants in reduction R2. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Hadamard.HadamardConjecture.R2.lean#L38-L95 (via LTS Wiki)
theorem abs_eq_rpow_half {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

/-- `M Mᵀ = n` with ±1 entries gives the upstream determinant form (for the transpose). -/
theorem isHadamard_of_isHad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) :
    Hadamard.IsHadamard Mᵀ := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hent j i with h | h <;> simp [h]
  · apply abs_eq_rpow_half
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [Matrix.det_transpose, sq]
    exact hd

theorem exists_isHadamard_of_hadOrder {n : ℕ} (h : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M :=
  let ⟨M, hM⟩ := h; ⟨Mᵀ, isHadamard_of_isHad hM⟩

/-- Transport along an equivalence of index types. -/
theorem isHad_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (e : κ ≃ ι) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (M.submatrix e e) := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => hent _ _, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hmul, Fintype.card_congr e]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

theorem hadOrder_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) {n : ℕ} (hn : Fintype.card ι = n) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n :=
  ⟨_, isHad_reindex h (Fintype.equivFinOfCardEq hn).symm⟩

/-- Sylvester / Kronecker product. -/
theorem isHad_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) A) (hB : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) B) :
    (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (Matrix.kroneckerMap (· * ·) A B) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hA1 i.1 j.1 with h | h <;> rcases hB1 i.2 j.2 with h' | h' <;>
      simp [Matrix.kroneckerMap_apply, h, h']
  · rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA2, hB2,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Fintype.card_prod, Nat.cast_mul]

theorem hadOrder_mul {m n : ℕ} (hm : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) m) (hn : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (m * n) := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨B, hB⟩ := hn
  exact hadOrder_of_isHad (isHad_kronecker hA hB) (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Hadamard.HadamardConjecture.R2.lean#L99-L103 (via LTS Wiki)
theorem hadOrder_two : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) 2 := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Hadamard.HadamardConjecture.R2.lean#L109-L335 (via LTS Wiki)
theorem hadOrder_zero : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) 0 :=
  ⟨0, fun i => i.elim0, by ext i; exact i.elim0⟩

/-- A skew conference matrix `C` gives the Hadamard matrix `C + 1`. -/
theorem isConf_isHad_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) C) (hs : Cᵀ = -C) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (C + 1) := by
  obtain ⟨h0, h1, h2⟩ := hC
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; left; simp [h0]
    · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, h2, hs]
    simp only [Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul]
    abel

/-- A symmetric conference matrix `C` of order `n` gives a Hadamard matrix of order `2n`. -/
theorem isConf_isHad_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) C) (hs : Cᵀ = C) :
    (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1)) := by
  obtain ⟨h0, h1, h2⟩ := hC
  rw [hs] at h2
  refine ⟨?_, ?_⟩
  · have key : ∀ i j, ((C + 1) i j = 1 ∨ (C + 1) i j = -1) ∧
        ((C - 1) i j = 1 ∨ (C - 1) i j = -1) ∧
        ((-C - 1) i j = 1 ∨ (-C - 1) i j = -1) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [h0]
      · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
    rintro (i | i) (j | j)
    · exact (key i j).1
    · exact (key i j).2.1
    · exact (key i j).2.1
    · exact (key i j).2.2
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_one, hs]
    have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      have : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℝ) • (C * C) + (2 : ℝ) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.one_mul, two_smul]
        abel
      rw [this, h2, Fintype.card_sum]
      push_cast
      module
    have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg]
      abel
    have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul]
      abel
    have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      rw [← e1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [e1, e2, e3, e4]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section PaleyChar

variable {chi : F → ℝ} (hchi : ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ))

include hchi

lemma chi_zero : chi (0 : F) = 0 := by simp [hchi]

lemma chi_one : chi (1 : F) = 1 := by simp [hchi]

lemma chi_mul (a b : F) : chi (a * b) = chi a * chi b := by
  simp only [hchi]; rw [map_mul]; push_cast; rfl

lemma chi_cases {a : F} (ha : a ≠ 0) : chi a = 1 ∨ chi a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [hchi, h]

lemma chi_mul_self {a : F} (ha : a ≠ 0) : chi a * chi a = 1 := by
  rcases chi_cases hchi ha with h | h <;> simp [h]

lemma chi_sum (hF : ringChar F ≠ 2) : ∑ a : F, chi a = 0 := by
  have := quadraticChar_sum_zero hF
  have h2 : ((∑ a : F, quadraticChar F a : ℤ) : ℝ) = 0 := by rw [this]; simp
  simpa [hchi] using h2

lemma chi_neg_one (hF : ringChar F ≠ 2) :
    chi (-1 : F) = if Fintype.card F % 4 = 3 then -1 else 1 := by
  have h := quadraticChar_neg_one hF
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4] at h; simp [hchi, h, h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4] at h; simp [hchi, h, h4]

lemma chi_neg (a : F) : chi (-a) = chi (-1 : F) * chi a := by
  rw [← chi_mul hchi]; simp

/-- Two-level autocorrelation of the quadratic character. -/
lemma chi_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chi (a - y) * chi (b - y) = -1 := by
  have hd0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : ∑ y : F, chi (a - y) * chi (b - y) = ∑ z : F, chi z * chi (z + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun y => ?_
    simp only [Equiv.subLeft_apply]
    congr 2; ring
  have h2 : ∀ z : F, chi z * chi (z + (b - a)) =
      if z = 0 then 0 else chi (1 + (b - a) * z⁻¹) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, chi_zero hchi]
    · rw [if_neg hz]
      have : z + (b - a) = z * (1 + (b - a) * z⁻¹) := by field_simp
      rw [this, chi_mul hchi, ← mul_assoc, chi_mul_self hchi hz, one_mul]
  have h3 : ∑ z : F, (if z = 0 then 0 else chi (1 + (b - a) * z⁻¹)) =
      ∑ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) := by
    refine Fintype.sum_equiv (Equiv.inv F) _ _ fun z => ?_
    simp [Equiv.inv_apply]
  have h4 : ∀ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) =
      chi (1 + (b - a) * u) - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, chi_one hchi]
    · simp [hu]
  have h5 : ∑ u : F, chi (1 + (b - a) * u) = ∑ w : F, chi w := by
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (b - a) hd0).trans (Equiv.addLeft 1)) _ _ fun u => ?_
    simp
  rw [h1, Finset.sum_congr rfl fun z _ => h2 z, h3, Finset.sum_congr rfl fun u _ => h4 u,
    Finset.sum_sub_distrib, h5, chi_sum hchi hF]
  simp

lemma chi_corr_self (a : F) :
    ∑ y : F, chi (a - y) * chi (a - y) = (Fintype.card F : ℝ) - 1 := by
  have h : ∀ y : F, chi (a - y) * chi (a - y) = 1 - (if y = a then 1 else 0) := by
    intro y
    by_cases hy : y = a
    · simp [hy, chi_zero hchi]
    · rw [chi_mul_self hchi (sub_ne_zero.mpr (Ne.symm hy))]; simp [hy]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib]
  simp

lemma chi_sum_sub (hF : ringChar F ≠ 2) (a : F) : ∑ z : F, chi (a - z) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun z => chi (a - z)) (fun w => chi w)
    (fun z => by simp), chi_sum hchi hF]

section PaleyMat

variable {paleyConf : Matrix (Option F) (Option F) ℝ}
  (hpc : ∀ i j, paleyConf i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))))

include hpc

theorem paleyConf_transpose :
    paleyConfᵀ = chi (-1 : F) • paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self hchi (by simp)
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · simp [hpc, Option.elim, Matrix.transpose_apply]
  · simp [hpc, Option.elim, Matrix.transpose_apply]
  · simp [hpc, Option.elim, Matrix.transpose_apply, hm]
  · simp only [hpc, Option.elim, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← chi_neg hchi]; simp

theorem paleyConf_isConf (hF : ringChar F ≠ 2) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self hchi (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [hpc, Option.elim, chi_zero hchi]
  · rintro (_ | x) (_ | y) hij
    · exact absurd rfl hij
    · left; simp [hpc, Option.elim]
    · have h := chi_cases hchi (a := (-1 : F)) (by simp)
      simpa [hpc, Option.elim] using h
    · have h := chi_cases hchi (a := x - y) (sub_ne_zero.mpr (fun h => hij (by rw [h])))
      simpa [hpc, Option.elim] using h
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | x <;> rcases j with _ | y
    · simp [hpc, Option.elim, Matrix.transpose_apply, Fintype.card_option]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, zero_mul, one_mul, zero_add]
      simp [chi_sum_sub hchi hF]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, mul_zero, mul_one, zero_add]
      simp [chi_sum_sub hchi hF]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, hm]
      by_cases hxy : x = y
      · subst hxy
        rw [chi_corr_self hchi]
        simp [Fintype.card_option]
      · rw [chi_corr hchi hF hxy]
        simp [hxy]

end PaleyMat

end PaleyChar

/-- **Paley I**: if `q ≡ 3 (mod 4)` is the order of a finite field, order `q + 1` exists. -/
theorem hadOrder_paleyI (hq : Fintype.card F % 4 = 3) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (Fintype.card F + 1) := by
  obtain ⟨chi, hchi⟩ : ∃ chi : F → ℝ, ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨paleyConf, hpc⟩ : ∃ P : Matrix (Option F) (Option F) ℝ, ∀ i j, P i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = -1 := by rw [chi_neg_one hchi hF]; simp [hq]
  have hs : paleyConfᵀ = -paleyConf := by
    rw [paleyConf_transpose hchi hpc, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_skew (paleyConf_isConf hchi hpc hF) hs) (by simp)

/-- **Paley II**: if `q ≡ 1 (mod 4)` is the order of a finite field, order `2(q + 1)` exists. -/
theorem hadOrder_paleyII (hq : Fintype.card F % 4 = 1) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 * (Fintype.card F + 1)) := by
  obtain ⟨chi, hchi⟩ : ∃ chi : F → ℝ, ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨paleyConf, hpc⟩ : ∃ P : Matrix (Option F) (Option F) ℝ, ∀ i j, P i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = 1 := by rw [chi_neg_one hchi hF]; simp [hq]
  have hs : paleyConfᵀ = paleyConf := by
    rw [paleyConf_transpose hchi hpc, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_symm (paleyConf_isConf hchi hpc hF) hs)
    (by simp [Fintype.card_sum]; ring)

end Paley
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Hadamard.HadamardConjecture.R2.lean#L1285-L1307 (via LTS Wiki)
lemma hadOrder_paleyI_primePow (q : ℕ) (hq : IsPrimePow q) (h3 : q % 4 = 3) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (q + 1) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyI (F := GaloisField p k) (by rw [hc]; exact h3)
  rwa [hc] at this

/-- Paley II for a prime power `q = 1 (mod 4)`. -/
lemma hadOrder_paleyII_primePow (q : ℕ) (hq : IsPrimePow q) (h1 : q % 4 = 1) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 * (q + 1)) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyII (F := GaloisField p k) (by rw [hc]; exact h1)
  rwa [hc] at this

lemma residual (h₁ : H1) (h₂ : H2) (k v : ℕ) (hk : 1 < k) (ho : Odd k)
    (hv : v+1 = 2*k) (hp : ¬ IsPrimePow v) (hq : ¬ IsPrimePow (4*k-1)) :
    ∃ M : Matrix (Fin (4*k)) (Fin (4*k)) ℝ,
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card (Fin (4*k)) : ℝ) • 1 := by
  let _ : NeZero v := ⟨by omega⟩
  have cert : ∃ A B : Finset (ZMod v), ∀ t : ZMod v, t ≠ 0 → t.val < k →
      k ≤ (A.filter fun x => x+t ∉ A).card + (B.filter fun x => x+t ∉ B).card ∨
      (t+t+t = 0 ∧
      (Finset.univ.filter fun x => (x ∈ A ↔ x+t ∈ A) ∧ (x+t ∈ A ↔ x+t+t ∈ A)).card +
      (Finset.univ.filter fun x => (x ∈ B ↔ x+t ∈ B) ∧ (x+t ∈ B ↔ x+t+t ∈ B)).card + 2 ≤ k) := by
    by_cases h3 : 3 ∣ v
    · obtain ⟨A,B,hc,hm⟩ := h₂ k v hk ho hv hp hq h3
      refine ⟨A,B,fun t ht hlt => ?_⟩
      by_cases he : t = ↑(v/3)
      · subst t
        exact Or.inr ⟨short_step h3,hm⟩
      · exact Or.inl (hc t ht hlt he)
    · obtain ⟨A,B,hc⟩ := h₁ k v hk ho hv hp hq h3
      exact ⟨A,B,fun t ht hlt => Or.inl (hc t ht hlt)⟩
  obtain ⟨A,B,hc⟩ := cert
  let a : ZMod v → ℝ := fun x => if x ∈ A then 1 else -1
  let b : ZMod v → ℝ := fun x => if x ∈ B then 1 else -1
  have he := check_half hv A B a b (fun _ => rfl) (fun _ => rfl) hc
  obtain ⟨sa,sb,hs⟩ := tight a b (odd_weight hv A a (fun _ => rfl))
    (odd_weight hv B b (fun _ => rfl)) he
  rw [show 4*k = 2*(v+1) by omega]
  exact border a b (fun i => by dsimp [a]; split <;> simp)
    (fun i => by dsimp [b]; split <;> simp) sa sb hs

theorem main : H1 → H2 → type_of% @Hadamard.HadamardConjecture := by
  intro h₁ h₂ k
  apply exists_isHadamard_of_hadOrder
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      exact hadOrder_zero
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨j,rfl⟩ := he
      have h := hadOrder_mul hadOrder_two (ih j (by omega))
      rw [show 4*(j+j) = 2*(4*j) by omega]
      exact h
    by_cases hq : IsPrimePow (4*k-1)
    · have h := hadOrder_paleyI_primePow (4*k-1) hq (by omega)
      rwa [show 4*k-1+1 = 4*k by omega] at h
    by_cases hp : IsPrimePow (2*k-1)
    · have hm : (2*k-1)%4 = 1 := by
        obtain ⟨u,hu⟩ := ho
        omega
      have h := hadOrder_paleyII_primePow _ hp hm
      rwa [show 2*(2*k-1+1) = 4*k by omega] at h
    have hk : 1 < k := by
      by_contra! hle
      have eq : 4*k-1 = 3 := by omega
      rw [eq] at hq
      exact hq (Nat.prime_three.isPrimePow)
    exact residual h₁ h₂ k (2*k-1) hk ho (by omega) hp hq

end OMA.R_Hadamard_HadamardConjecture_R3
