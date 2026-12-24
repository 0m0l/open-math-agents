import FormalConjectures.OEIS.«71524»

/- Parity block decompositions for Sun's generalized determinants.

For every exponent `e = 2^m ≥ 1`, `i^e + j^e` has the parity of `i + j`, so it is an even number
greater than 2 whenever `i` and `j` have the same parity, except for `i = j = 1`.
Reordering rows and columns by parity therefore gives
`|generalDet m (2k)| = det(P_k)^2` and `|generalDet m (2k+1)| = det(Q_k)^2`,
where `P_k` pairs the odd indices `1, 3, …, 2k-1` with the even indices `2, …, 2k`,
and `Q_k` pairs the odd indices `3, …, 2k+1` with the even indices `2, …, 2k`.
So the conjecture reduces to the eventual nonsingularity of these half-size cross matrices.
-/

-- Reduction OeisA71524.conjecture2.R1 of Determinant of matrix with entries indicating primality of $i^2 + j^2$ — conjecture2
-- Credit: @survexman. The block decomposition is ported from the merged reduction
-- OeisA71524.conjecture1.R1 by @Medrov (exponent 2), generalized to every exponent 2^m.

namespace OMA.R_OeisA71524_conjecture2_R1

open Matrix

private theorem blocks (e : ℕ) (he : 1 ≤ e) (m : ℕ) :
    |Matrix.det (fun (i j : Fin (2*m)) =>
        if ((i.val+1)^e + (j.val+1)^e).Prime then (1:ℤ) else 0)| =
      Matrix.det (fun (i j : Fin m) =>
        if ((2*i.val+1)^e + (2*j.val+2)^e).Prime then (1:ℤ) else 0) ^ 2 ∧
    |Matrix.det (fun (i j : Fin (2*m+1)) =>
        if ((i.val+1)^e + (j.val+1)^e).Prime then (1:ℤ) else 0)| =
      Matrix.det (fun (i j : Fin m) =>
        if ((2*i.val+3)^e + (2*j.val+2)^e).Prime then (1:ℤ) else 0) ^ 2 := by
  let entry (i j : ℕ) : ℤ := if (i^e + j^e).Prime then 1 else 0
  have he0 : e ≠ 0 := by omega
  have entry_comm (i j : ℕ) : entry i j = entry j i := by simp [entry, add_comm]
  have entry_zero_of_even {i j : ℕ} (h : Even (i^e+j^e)) (hlt : 2 < i^e+j^e) :
      entry i j = 0 := by
    apply if_neg
    intro hp
    have := hp.even_iff.mp h
    omega
  have even_even (i j : ℕ) : entry (2*i+2) (2*j+2) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact (Nat.even_pow.mpr ⟨⟨i+1, by ring⟩, he0⟩).add (Nat.even_pow.mpr ⟨⟨j+1, by ring⟩, he0⟩)
    · have h1 : 2*i+2 ≤ (2*i+2)^e := Nat.le_self_pow he0 _
      have h2 : 2*j+2 ≤ (2*j+2)^e := Nat.le_self_pow he0 _
      omega
  have odd_odd (i j : ℕ) : entry (2*i+3) (2*j+1) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact Odd.add_odd (Odd.pow ⟨i+1, by ring⟩) (Odd.pow ⟨j, by ring⟩)
    · have h1 : 2*i+3 ≤ (2*i+3)^e := Nat.le_self_pow he0 _
      have h2 : 0 < (2*j+1)^e := Nat.pow_pos (by omega)
      omega
  let interleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) := {
    toFun
      | .inl i => ⟨2*i.val, by omega⟩
      | .inr i => ⟨2*i.val+1, by omega⟩
    invFun i := if i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
    left_inv s := by cases s with
      | inl i => simp
      | inr i => simp; apply Fin.ext; dsimp; omega
    right_inv i := by
      by_cases h : i.val % 2 = 0
      · simp only [if_pos h]; apply Fin.ext; dsimp; omega
      · simp only [if_neg h]; apply Fin.ext; dsimp; omega }
  let cross (m shift : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    entry (2*i.val + (2*shift+1)) (2*j.val+2)
  let raw (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry (i.val+1) (j.val+1)
  let surround (m : ℕ) : Fin m ⊕ (Fin 1 ⊕ Fin m) ≃ Option (Fin m ⊕ Fin m) := {
    toFun
      | .inl i => some (.inl i)
      | .inr (.inl _) => none
      | .inr (.inr j) => some (.inr j)
    invFun
      | none => .inr (.inl 0)
      | some (.inl i) => .inl i
      | some (.inr j) => .inr (.inr j)
    left_inv := by
      rintro (i | (j | k))
      · rfl
      · rw [Subsingleton.elim j 0]
      · rfl
    right_inv := by rintro (_ | (i | j)) <;> rfl }
  let around {m : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2*m)) :=
    ((surround m).trans e.optionCongr).trans (finSuccEquiv (2*m)).symm
  constructor
  ·
    let e := interleave m
    let f := (Equiv.sumComm (Fin m) (Fin m)).trans e
    let b := cross m 0
    let d : Matrix (Fin m) (Fin m) ℤ := fun i j => entry (2*i.val+1) (2*j.val+1)
    have hm : (raw (2*m)).submatrix e f = fromBlocks b d 0 b.transpose := by
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => rfl
      | inr i => cases j with
        | inl j => exact even_even i.val j.val
        | inr j => exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₂₁, det_transpose,
      ← sq, abs_of_nonneg (sq_nonneg _)]
  ·
    let e := around ((Equiv.sumComm (Fin m) (Fin m)).trans (interleave m))
    let f := around (interleave m)
    let b := cross m 1
    let v : Matrix (Fin m) (Fin 1) ℤ := fun i _ => entry (2*i.val+2) 1
    let c : Matrix (Fin 1 ⊕ Fin m) (Fin m) ℤ := fun i j =>
      match i with
      | .inl _ => entry 1 (2*j.val+2)
      | .inr _ => 0
    have hm : (raw (2*m+1)).submatrix e f =
        fromBlocks b 0 c (fromBlocks 1 0 v b.transpose) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · rfl
      · exact odd_odd i.val 0
      · exact odd_odd i.val (j.val+1)
      · rfl
      · have : i = j := Subsingleton.elim _ _
        subst j
        change entry 1 1 = (1 : Matrix (Fin 1) (Fin 1) ℤ) i i
        simp [entry, Nat.prime_two]
      · exact (entry_comm _ _).trans (odd_odd j.val 0)
      · exact even_even i.val j.val
      · rfl
      · exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, det_one, one_mul, det_transpose, ← sq,
      abs_of_nonneg (sq_nonneg _)]

/-- Even orders: the odd indices `1, 3, …, 2k-1` against the even indices `2, 4, …, 2k`,
with exponent `2^m`; the cross matrix is eventually nonsingular. -/
def H1 : Prop := ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, N < k →
  Matrix.det (fun (i j : Fin k) =>
    if ((2*i.val+1)^(2^m) + (2*j.val+2)^(2^m)).Prime then (1:ℤ) else 0) ≠ 0

/-- Odd orders: the odd indices `3, 5, …, 2k+1` against the even indices `2, 4, …, 2k`,
with exponent `2^m`; the cross matrix is eventually nonsingular. -/
def H2 : Prop := ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, N < k →
  Matrix.det (fun (i j : Fin k) =>
    if ((2*i.val+3)^(2^m) + (2*j.val+2)^(2^m)).Prime then (1:ℤ) else 0) ≠ 0

theorem main : H1 → H2 → type_of% @OeisA71524.conjecture2 := by
  intro he ho m
  obtain ⟨N1, hN1⟩ := he m
  obtain ⟨N2, hN2⟩ := ho m
  refine ⟨2*(N1+N2)+1, fun n hn => ?_⟩
  have hpos : 1 ≤ 2^m := Nat.one_le_two_pow
  have hb := blocks (2^m) hpos (n/2)
  intro hz
  by_cases h : n % 2 = 0
  · have e : n = 2*(n/2) := by omega
    have hs := hb.1
    rw [← e] at hs
    change |OeisA71524.generalDet m n| = _ at hs
    rw [hz, abs_zero] at hs
    exact pow_ne_zero 2 (hN1 (n/2) (by omega)) hs.symm
  · have e : n = 2*(n/2)+1 := by omega
    have hs := hb.2
    rw [← e] at hs
    change |OeisA71524.generalDet m n| = _ at hs
    rw [hz, abs_zero] at hs
    exact pow_ne_zero 2 (hN2 (n/2) (by omega)) hs.symm

end OMA.R_OeisA71524_conjecture2_R1
