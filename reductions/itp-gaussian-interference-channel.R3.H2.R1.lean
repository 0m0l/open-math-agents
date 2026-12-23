import OMAReductions.R_itp_gaussian_interference_channel_R3

/-!
# Symmetry and Interference-Regime Reduction of the Gaussian Interference Channel Converse (`R3.H2`)

Unconditionally establishes the user-exchange symmetry `(a, b, P, Q, r, t) ↦ (b, a, Q, P, t, r)`
for both the coded time-sharing Gaussian Han–Kobayashi region (`InGaussianHKRegion`) and the
discretized maximum-likelihood error objective of `itp-gaussian-interference-channel.R3.H2`. This
reduces the converse to the ordered-gain case `0 ≤ a ≤ b` and splits into:
- `H1`: strong and mixed interference (`a ≤ b ∧ 1 ≤ b`), where Receiver 2 can decode User 1;
- `H2`: weak interference (`a ≤ b ∧ b < 1`), the open two-sided weak-interference regime.
-/

open scoped BigOperators Classical
open MeasureTheory
open OMA.S_itp_gaussian_interference_channel

namespace OMA.R_itp_gaussian_interference_channel_R3_H2_R1

private lemma inGaussianHKRegion_swap {a b P Q r t : ℝ}
    (h : InGaussianHKRegion a b P Q r t) : InGaussianHKRegion b a Q P t r := by
  rcases h with ⟨hr, ht, m, w, P₁c, P₁p, P₂c, P₂p, hw0, hw1, hP, hsum1, hsum2,
    h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨ht, hr, m, w, P₂c, P₂p, P₁c, P₁p, hw0, hw1,
    fun i => ⟨(hP i).2.2.1, (hP i).2.2.2, (hP i).1, (hP i).2.1⟩, hsum2, hsum1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2
  · exact h1
  · rw [add_comm]
    refine h4.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    dsimp only; ring
  · rw [add_comm]
    refine h3.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    dsimp only; ring
  · rw [add_comm]
    refine h5.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    dsimp only; ring
  · have htr : 2 * t + r = r + 2 * t := by ring
    rw [htr]
    exact h7
  · have htr : t + 2 * r = 2 * r + t := by ring
    rw [htr]
    exact h6

private lemma not_mem_closure_swap {a b P Q r t : ℝ}
    (h : (r, t) ∉ closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2}) :
    (t, r) ∉ closure {p : ℝ × ℝ | InGaussianHKRegion b a Q P p.1 p.2} := by
  intro hmem
  apply h
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | InGaussianHKRegion b a Q P p.1 p.2}
  have himg : (Homeomorph.prodComm ℝ ℝ) '' S₂ = S₁ := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, huv, hxy⟩
      change (v, u) = (x, y) at hxy
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact inGaussianHKRegion_swap huv
    · intro hxy
      exact ⟨(y, x), inGaussianHKRegion_swap hxy, rfl⟩
  have hcl : (Homeomorph.prodComm ℝ ℝ) '' closure S₂ = closure S₁ := by
    rw [(Homeomorph.prodComm ℝ ℝ).image_closure S₂, himg]
  rw [← hcl]
  exact ⟨(t, r), hmem, rfl⟩

private lemma reduce_symm {a b P Q r t : ℝ}
    (hsw : ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ n ≥ m,
      let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
      let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
      let s := Real.sqrt ((n:ℝ)+1)
      let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
      let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
        let A := fun i j l => X i l + b * Y j l
        let B := fun i j l => a * X i l + Y j l
        (1 / ((M*N : ℕ) : ℝ)) * (
          (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
          (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
      ∀ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
        let X := fun i l => (u i l:ℝ) / s
        let Y := fun j l => (v j l:ℝ) / s
        (∀ i, ∑ l, (X i l)^2 ≤ n * Q) → (∀ j, ∑ l, (Y j l)^2 ≤ n * P) →
        ε < E X Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ n ≥ m,
      let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
      let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
      let s := Real.sqrt ((n:ℝ)+1)
      let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
      let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
        let A := fun i j l => X i l + a * Y j l
        let B := fun i j l => b * X i l + Y j l
        (1 / ((M*N : ℕ) : ℝ)) * (
          (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
          (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
      ∀ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
        let X := fun i l => (u i l:ℝ) / s
        let Y := fun j l => (v j l:ℝ) / s
        (∀ i, ∑ l, (X i l)^2 ≤ n * P) → (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) →
        ε < E X Y := by
  obtain ⟨ε, hε, hm⟩ := hsw
  refine ⟨ε, hε, fun m => ?_⟩
  obtain ⟨n, hnm, hcode⟩ := hm m
  refine ⟨n, hnm, fun u v hP hQ => ?_⟩
  have hlt := hcode v u hQ hP
  dsimp only at hlt ⊢
  have hAB1 : ∀ (y : Fin n → ℝ) (k : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊)),
      (∑ i : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊),
        ∑ j : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊),
          if k ≠ i then ENNReal.ofReal (∏ l, gaussianPdf1D 1
            ((y - fun l => (v i l : ℝ) / Real.sqrt ((n : ℝ) + 1) + b * ((u j l : ℝ) / Real.sqrt ((n : ℝ) + 1))) l))
          else 0) =
      (∑ i : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊),
        ∑ j : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊),
          if k ≠ j then ENNReal.ofReal (∏ l, gaussianPdf1D 1
            ((y - fun l => b * ((u i l : ℝ) / Real.sqrt ((n : ℝ) + 1)) + (v j l : ℝ) / Real.sqrt ((n : ℝ) + 1)) l))
          else 0) := by
    intro y k
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · apply congrArg ENNReal.ofReal
      apply Finset.prod_congr rfl; intro l _
      simp [add_comm]
    · rfl
  have hAB2 : ∀ (y : Fin n → ℝ) (k : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊)),
      (∑ i : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊),
        ∑ j : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊),
          if k ≠ j then ENNReal.ofReal (∏ l, gaussianPdf1D 1
            ((y - fun l => a * ((v i l : ℝ) / Real.sqrt ((n : ℝ) + 1)) + (u j l : ℝ) / Real.sqrt ((n : ℝ) + 1)) l))
          else 0) =
      (∑ i : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊),
        ∑ j : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊),
          if k ≠ i then ENNReal.ofReal (∏ l, gaussianPdf1D 1
            ((y - fun l => (u i l : ℝ) / Real.sqrt ((n : ℝ) + 1) + a * ((v j l : ℝ) / Real.sqrt ((n : ℝ) + 1))) l))
          else 0) := by
    intro y k
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · apply congrArg ENNReal.ofReal
      apply Finset.prod_congr rfl; intro l _
      simp [add_comm]
    · rfl
  have hmul : (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊) * (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊) =
      (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊) * (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * t)⌋₊) := Nat.mul_comm _ _
  have hInt1 :
      (∫⁻ y, ⨅ k, ∑ i, ∑ j, if k ≠ i then ENNReal.ofReal (∏ l, gaussianPdf1D 1
          ((y - fun l => (v i l : ℝ) / Real.sqrt ((n : ℝ) + 1) + b * ((u j l : ℝ) / Real.sqrt ((n : ℝ) + 1))) l))
        else 0) =
      (∫⁻ y, ⨅ k, ∑ i, ∑ j, if k ≠ j then ENNReal.ofReal (∏ l, gaussianPdf1D 1
          ((y - fun l => b * ((u i l : ℝ) / Real.sqrt ((n : ℝ) + 1)) + (v j l : ℝ) / Real.sqrt ((n : ℝ) + 1)) l))
        else 0) := by
    congr 1; ext y; congr 1; ext k; exact hAB1 y k
  have hInt2 :
      (∫⁻ y, ⨅ k, ∑ i, ∑ j, if k ≠ j then ENNReal.ofReal (∏ l, gaussianPdf1D 1
          ((y - fun l => a * ((v i l : ℝ) / Real.sqrt ((n : ℝ) + 1)) + (u j l : ℝ) / Real.sqrt ((n : ℝ) + 1)) l))
        else 0) =
      (∫⁻ y, ⨅ k, ∑ i, ∑ j, if k ≠ i then ENNReal.ofReal (∏ l, gaussianPdf1D 1
          ((y - fun l => (u i l : ℝ) / Real.sqrt ((n : ℝ) + 1) + a * ((v j l : ℝ) / Real.sqrt ((n : ℝ) + 1))) l))
        else 0) := by
    congr 1; ext y; congr 1; ext k; exact hAB2 y k
  rw [hmul, hInt1, hInt2, add_comm] at hlt
  exact hlt

/-- Strong and mixed interference converse (`0 ≤ a ≤ b` with `1 ≤ b`). -/
def H1 : Prop :=
  ∀ a b P Q : ℝ, 0 ≤ a → a ≤ b → 1 ≤ b → 0 < P → 0 < Q →
  ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
  (r,t) ∉ closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} →
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ n ≥ m,
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∀ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) → (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) →
      ε < E X Y

/-- Weak interference converse (`0 ≤ a ≤ b < 1`). -/
def H2 : Prop :=
  ∀ a b P Q : ℝ, 0 ≤ a → a ≤ b → b < 1 → 0 < P → 0 < Q →
  ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
  (r,t) ∉ closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} →
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ n ≥ m,
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∀ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) → (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) →
      ε < E X Y

theorem main : H1 → H2 → OMA.R_itp_gaussian_interference_channel_R3.H2 := by
  intro h1 h2 a b P Q ha hb hP hQ r t hr ht hout
  by_cases hab : a ≤ b
  · by_cases hb1 : 1 ≤ b
    · exact h1 a b P Q ha hab hb1 hP hQ r t hr ht hout
    · exact h2 a b P Q ha hab (lt_of_not_ge hb1) hP hQ r t hr ht hout
  · have hba : b ≤ a := le_of_not_ge hab
    have hout' := not_mem_closure_swap hout
    apply reduce_symm
    by_cases ha1 : 1 ≤ a
    · exact h1 b a Q P hb hba ha1 hQ hP t r ht hr hout'
    · exact h2 b a Q P hb hba (lt_of_not_ge ha1) hQ hP t r ht hr hout'

end OMA.R_itp_gaussian_interference_channel_R3_H2_R1
