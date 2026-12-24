import OMAStatements.S_mo_406742
import Mathlib

open OMA.S_mo_406742
namespace OMA.P_mo_406742
open Matrix Finset

lemma range_sq (n : ℕ) (x : ℚ) :
    (∑ j ∈ range n, (x - 2 * (j : ℚ))^2) =
      n * x^2 - 2*x*n*(n-1) + 2*n*(n-1)*(2*n-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma weights (m : ℕ) : (1/2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m+2) 3 : ℚ) := by
  unfold sl2WeightSqSum
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((m : ℚ) - 2*(j : ℚ))^2), range_sq]
  have h := Nat.add_one_mul_choose_eq (m+1) 2
  have h' := Nat.add_one_mul_choose_eq m 1
  rw [Nat.choose_one_right] at h'
  have hq : ((m : ℚ)+2) * ((m+1).choose 2 : ℚ) = ((m+2).choose 3 : ℚ)*3 := by exact_mod_cast h
  have hq' : ((m : ℚ)+1)*m = ((m+1).choose 2 : ℚ)*2 := by exact_mod_cast h'
  rw [show ((m+1).choose 2 : ℚ) = (m+1 : ℚ)*m/2 by linarith] at hq
  push_cast
  linarith [hq]

lemma mult_for (N : ℕ) (hN : 2 ≤ N) (c : Fin N → ℕ) :
      sl2TraceFormVal c = 2 ↔
        c ⟨1, by omega⟩ = 2 ∧ ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
  let f (i : Fin N) : ℕ := c i * (i.val+2).choose 3
  have hf : sl2TraceFormVal c = (∑ i, f i : ℕ) := by
    unfold sl2TraceFormVal
    rw [mul_sum]
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [show (1/2 : ℚ) * (c i * sl2WeightSqSum i.val) = c i * ((1/2 : ℚ)*sl2WeightSqSum i.val) by ring,
      weights]
    simp [f]
  rw [hf, show (2:ℚ) = (↑(2:ℕ):ℚ) by norm_num, Nat.cast_inj]
  let one : Fin N := ⟨1, by omega⟩
  have hone : f one = c one := by simp [f, one, Nat.choose_self]
  have hz : f ⟨0, by omega⟩ = 0 := by simp [f, Nat.choose_eq_zero_of_lt]
  constructor
  · intro h
    have hlarge (i : Fin N) (hi : 2 ≤ i.val) : c i = 0 := by
      have hle : f i ≤ ∑ j, f j := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
      have hc := Nat.choose_le_choose 3 (show 4 ≤ i.val+2 by omega)
      have hn : 4 ≤ (i.val+2).choose 3 := by simpa using hc
      by_contra hne
      have := Nat.mul_le_mul_left (c i) hn
      rw [h] at hle
      change c i * (i.val + 2).choose 3 ≤ 2 at hle
      omega
    have hall : ∀ i, f i = if i = one then c one else 0 := by
      intro i
      split_ifs with hi
      · simpa [hi] using hone
      · by_cases h0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext h0
          simpa [this] using hz
        · have h1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
          simp [f, hlarge i (by omega)]
    simp_rw [hall] at h
    simp at h
    exact ⟨h, hlarge⟩
  · rintro ⟨h1, hlarge⟩
    have hall : ∀ i, f i = if i = one then 2 else 0 := by
      intro i
      split_ifs with hi
      · simpa [hi, hone, one] using h1
      · by_cases h0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext h0
          simpa [this] using hz
        · have h1' : i.val ≠ 1 := fun h => hi (Fin.ext h)
          simp [f, hlarge i (by omega)]
    simp [hall]

lemma skew_entries {m} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X) (i j : Fin m) :
    X j i = -X i j := by
  exact congrFun (congrFun h i) j

lemma skew_diag {m} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X) (i : Fin m) :
    X i i = 0 := by linarith [skew_entries h i i]

lemma skew_single {m} (a b : Fin m) :
    skewBasis a b = single a b (1:ℚ) - single b a 1 := by
  ext i j
  simp [skewBasis, single, eq_comm]

lemma so_skew (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  simp only [soCoroot, skew_single, isSkew, transpose_sub, transpose_single]
  abel

lemma so_val (m : ℕ) (hm : 4 ≤ m) : soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  simp only [soTraceForm, soCoroot, skew_single, sub_mul, mul_sub, single_mul_single_same,
    Matrix.trace_sub, Matrix.trace_single_eq_same, mul_one]
  norm_num [Matrix.single_mul_single_of_ne, Fin.ext_iff]

lemma so_pos {m} (X : Matrix (Fin m) (Fin m) ℚ) (h : isSkew X) (hn : X ≠ 0) :
    0 < soTraceForm X X := by
  have e : (X*X).trace = -(∑ i, ∑ j, (X i j)^2) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [skew_entries h i j]
    ring
  have hex : ∃ i j, X i j ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hn (by ext i j; simp [hh])
  obtain ⟨i,j,hij⟩ := hex
  have h₁ : (X i j)^2 ≤ ∑ k, (X i k)^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
  have h₂ : (∑ k, (X i k)^2) ≤ ∑ a, ∑ k, (X a k)^2 :=
    single_le_sum (fun a _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ i)
  rw [soTraceForm,e]
  nlinarith [sq_pos_of_ne_zero hij]

lemma mul_single_entry {m} (X : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (X * single a b (1:ℚ)) i j = if j = b then X i a else 0 := by
  split_ifs with h
  · subst j; simp
  · exact mul_single_apply_of_ne (1:ℚ) a b i j h X

lemma single_mul_entry {m} (X : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (single a b (1:ℚ) * X) i j = if i = a then X b j else 0 := by
  split_ifs with h
  · subst i; simp
  · exact single_mul_apply_of_ne (1:ℚ) a b i j h X

lemma ad_entry {m} (X Y : Matrix (Fin m) (Fin m) ℚ) (hx : isSkew X) (hy : isSkew Y)
    (a b : Fin m) (hab : a ≠ b) :
    (lieBracket X (lieBracket Y (skewBasis a b))) a b =
      (X*Y) a a + (X*Y) b b + 2*X a b*Y a b := by
  have h₁ (k : Fin m) : (lieBracket Y (skewBasis a b)) k b =
      Y k a + (if k = b then Y a b else 0) := by
    simp [lieBracket, skew_single, mul_sub, sub_mul, mul_single_entry, single_mul_entry,
      hab.symm, skew_diag hy]
  have h₂ (k : Fin m) : (lieBracket Y (skewBasis a b)) a k =
      -(if k = a then Y a b else 0) - Y b k := by
    simp [lieBracket, skew_single, mul_sub, sub_mul, mul_single_entry, single_mul_entry,
      hab, skew_diag hy]
  have hd : (Y*X) b b = (X*Y) b b := by
    simp only [Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [skew_entries hx b k, skew_entries hy b k]
    ring
  change (∑ k, X a k * (lieBracket Y (skewBasis a b)) k b) -
    (∑ k, (lieBracket Y (skewBasis a b)) a k * X k b) = _
  simp_rw [h₁, h₂, mul_add, sub_mul, neg_mul, sum_add_distrib, sum_sub_distrib,
    mul_ite, ite_mul, mul_zero, zero_mul, sum_neg_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  change (X*Y) a a + X a b * Y a b - (-(Y a b * X a b) - (Y*X) b b) = _
  rw [hd]
  ring

lemma half_sum {m} (f : Fin m → Fin m → ℚ) (hs : ∀ i j, f i j = f j i) :
    2 * (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if i = j then 0 else f i j := by
  have he : (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  rw [two_mul]
  nth_rw 2 [he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · subst j; simp
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

lemma adjoint {m} (X Y : Matrix (Fin m) (Fin m) ℚ) (hx : isSkew X) (hy : isSkew Y) :
    soAdTraceForm X Y = ((m:ℚ)-2)*soTraceForm X Y := by
  let d (i : Fin m) := (X*Y) i i
  let f (i j : Fin m) := d i+d j+2*X i j*Y i j
  have hs : ∀ i j, f i j = f j i := by
    intro i j
    dsimp [f]
    rw [skew_entries hx i j, skew_entries hy i j]
    ring
  have he : (∑ i, ∑ j, if i < j then (lieBracket X (lieBracket Y (skewBasis i j))) i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs with h
    · exact ad_entry X Y hx hy i j (ne_of_lt h)
    · rfl
  have hfull : (∑ i, ∑ j, f i j) = (2*(m:ℚ)-2)*(X*Y).trace := by
    have hrow (i : Fin m) : (∑ j, f i j) =
        (m:ℚ)*d i + (∑ j, d j) - 2*d i := by
      have hh : (∑ j, X i j * Y i j) = -d i := by
        change (∑ j, X i j * Y i j) = -(∑ j, X i j * Y j i)
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        rw [skew_entries hy i j]
        ring
      unfold f
      simp_rw [sum_add_distrib, mul_assoc, ← mul_sum]
      rw [hh]
      simp [sum_const, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hrow]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    simp [sum_const, Fintype.card_fin, nsmul_eq_mul]
    change (m:ℚ)*(X*Y).trace + (m:ℚ)*(X*Y).trace - 2*(X*Y).trace = _
    ring
  have hd : (∑ i, ∑ j, if i = j then 0 else f i j) =
      (∑ i, ∑ j, f i j) - 2*(X*Y).trace := by
    have h (i j : Fin m) : (if i = j then 0 else f i j) = f i j - (if i = j then 2*d i else 0) := by
      split_ifs with h
      · subst j; simp [f, skew_diag hx]; ring
      · simp
    simp_rw [h, sum_sub_distrib]
    simp [← mul_sum, d, Matrix.trace]
  have hp := half_sum f hs
  rw [hd, hfull] at hp
  rw [soAdTraceForm, he, soTraceForm]
  linarith

lemma sl_vals (n : ℕ) (hn : 2 ≤ n) :
    (slCoroot n hn).trace = 0 ∧ slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 ∧
      (1 / 2 : ℚ) *
        (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
          Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2 := by
  have h : slCoroot n hn = single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 -
      single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 := by
    ext i j
    simp [slCoroot, single, eq_comm]
  have ht : (slCoroot n hn * slCoroot n hn).trace = 2 := by
    rw [h]
    simp [sub_mul, mul_sub, Matrix.single_mul_single_of_ne, Fin.ext_iff]
    norm_num
  refine ⟨by simp [h], by norm_num [slTraceForm, ht], ?_⟩
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  simp [Matrix.trace, Fintype.sum_sum_type]
  change (2:ℚ)⁻¹ * ((slCoroot n hn * slCoroot n hn).trace + (slCoroot n hn * slCoroot n hn).trace) = 2
  norm_num [ht]
end OMA.P_mo_406742

open OMA.P_mo_406742
theorem OMA.solution : type_of% @OMA.S_mo_406742.main := by
  refine ⟨weights, mult_for, ?_, fun m X Y hx hy => adjoint X Y hx hy, ?_, sl_vals⟩
  · intro m hm
    refine ⟨?_, ?_, so_pos, so_skew m hm, so_val m hm, ?_⟩
    · intro X Y
      rw [soTraceForm, soTraceForm, Matrix.trace_mul_comm X Y]
    · intro X Y Z
      simp only [soTraceForm, lieBracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
      rw [Matrix.mul_assoc Z X Y, Matrix.trace_mul_comm Z (X*Y), ← Matrix.mul_assoc X Z Y,
        ← Matrix.mul_assoc X Y Z]
      ring
    · intro a ha
      rintro ⟨k,hk⟩
      rw [so_val] at hk
      have h : a = k := by linarith
      have hk' : (0:ℤ) < k := by exact_mod_cast (h ▸ ha)
      have : (1:ℤ) ≤ k := by omega
      rw [h]
      exact_mod_cast this
  · intro m hm
    rw [adjoint _ _ (so_skew m hm) (so_skew m hm), so_val]
    have h : (4:ℚ) ≤ m := by exact_mod_cast hm
    constructor <;> linarith
