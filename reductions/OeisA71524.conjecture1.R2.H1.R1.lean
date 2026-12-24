import OMAReductions.R_OeisA71524_conjecture1_R2

-- Reduction OeisA71524.conjecture1.R2.H1.R1 of step OeisA71524.conjecture1.R2.H1
-- Credit: @Schnuffel356

namespace OMA.R_OeisA71524_conjecture1_R2_H1_R1
open Matrix
open scoped Matrix

/- H1 tests only the parity code. Each nonzero word must differ from
both constant words in at least floor(n/5) positions. The integer
representatives are arbitrary since the tests use just their low bit. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n →
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  ∀ x : Fin n → ℤ, (∀ i, 2 ∣ (A *ᵥ x) i) → (∃ i, ¬ 2 ∣ x i) →
    ∀ b : ℤ, (Finset.univ.filter (fun j => x j % 2 ≠ b % 2)).card ≥ n / 5

/- H2 tests the row span modulo 2^(k+1), with k logarithmic.
Outside a small exceptional set, the top-bit contrasts with a common
anchor lie in this span. No control of the constant direction is required. -/
def H2 : Prop := ∀ n : ℕ, 15 ≤ n →
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  let k := Nat.log 2 (n^2)
  ∃ (a : Fin n) (E : Finset (Fin n)), E.card < n / 5 ∧
    ∀ j ∉ E, ∃ y z : Fin n → ℤ,
      y ᵥ* A = (2 : ℤ)^k • (Pi.single j 1 - Pi.single a 1 + (2 : ℤ) • z)

-- Factorial bound, divisibility and adjugate lemmas from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/44530 (@Medrov, Astra)
theorem factorial_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ≤ m.factorial := by
  have small (i j) : AbsoluteValue.abs (A i j) ≤ (1 : ℤ) := by
    rcases binary i j with e | e <;> simp [e]
  have bound := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) small
  have hz : (A.det.natAbs : ℤ) ≤ (m.factorial : ℤ) := by
    simpa [Int.natCast_natAbs] using bound
  exact_mod_cast hz

private theorem not_dvd_of_small {k : ℕ} {x : ℤ} (nz : x ≠ 0) (small : x.natAbs < 2^k) :
    ¬ (2 : ℤ)^k ∣ x := by
  intro h
  have dv : 2^k ∣ x.natAbs := by
    rw [← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  exact (not_le_of_gt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv)

private theorem adjugate_witness {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin m) (k : ℕ) (detect : ¬ (2 : ℤ)^k ∣ A.det) :
    ∃ v : Fin m → ℤ, (∀ j, j ≠ i → (A *ᵥ v) j = 0) ∧ ¬ (2 : ℤ)^k ∣ (A *ᵥ v) i := by
  let v := A.adjugate.col i
  have eval (j) : (A *ᵥ v) j = if j=i then A.det else 0 := by
    change (A*A.adjugate) j i = _
    rw [mul_adjugate]
    by_cases e : j=i <;> simp [e]
  exact ⟨v, fun j ne => by rw [eval, if_neg ne], by rwa [eval, if_pos rfl]⟩


private theorem contrast {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {x y z : Fin n → ℤ} {j a : Fin n} (hx : A *ᵥ x = 0)
    (hy : y ᵥ* A = (2 : ℤ)^k • (Pi.single j 1 - Pi.single a 1 + (2 : ℤ) • z)) :
    x j % 2 = x a % 2 := by
  have h := dotProduct_mulVec y A x
  rw [hx, dotProduct_zero, hy, smul_dotProduct, smul_eq_mul] at h
  have e := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero k (by decide))
  rw [add_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct,
      one_mul, one_mul, smul_dotProduct, smul_eq_mul] at e
  omega

private theorem descent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (even : ∀ x : Fin n → ℤ, A *ᵥ x = 0 → ∀ i, 2 ∣ x i) : A.det ≠ 0 := by
  have lift (k : ℕ) : ∀ x : Fin n → ℤ, A *ᵥ x = 0 → ∀ i, (2 : ℤ)^k ∣ x i := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx i
      choose y hy using even x hx
      have ex : x = (2 : ℤ) • y := funext hy
      rw [ex, mulVec_smul] at hx
      have hz : A *ᵥ y = 0 := by
        funext j
        have h := congrFun hx j
        change 2 * (A *ᵥ y) j = 0 at h
        change (A *ᵥ y) j = 0
        omega
      rw [pow_succ', hy i]
      exact mul_dvd_mul_left _ (ih y hz i)
  intro h
  obtain ⟨x, hn, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hn
  funext i
  by_contra hi
  exact not_dvd_of_small hi (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x i).natAbs)
    (lift _ x hx i)

private theorem regular (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 15 ≤ n) :
    (Matrix.det (fun i j : Fin n =>
      if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1 : ℤ) else 0)) ≠ 0 := by
  apply descent
  intro x hx i
  by_contra hi
  obtain ⟨a, E, hE, h⟩ := h₂ n hn
  have lower := h₁ n hn x (by rw [hx]; simp) ⟨i, hi⟩ (x a)
  apply (not_le_of_gt hE)
  refine lower.trans (Finset.card_le_card ?_)
  intro j hj
  by_contra hjE
  obtain ⟨y, z, hy⟩ := h j hjE
  exact (Finset.mem_filter.mp hj).2 (contrast hx hy)

theorem main : H1 → H2 → OMA.R_OeisA71524_conjecture1_R2.H1 := by
  intro h₁ h₂ m hm
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  let k := Nat.log 2 (m+1).factorial + 1
  have bound : A.det.natAbs < 2^k := by
    refine lt_of_le_of_lt (factorial_bound A ?_) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    intro i j
    dsimp only [A]
    split <;> simp
  obtain ⟨v, hz, he⟩ := adjugate_witness A (Fin.last m) k
    (not_dvd_of_small (regular h₁ h₂ _ (by omega)) bound)
  refine ⟨v, fun i => ?_, he⟩
  change (2 : ℤ)^(k+k) ∣ (A *ᵥ v) i.castSucc
  rw [hz i.castSucc (Fin.castSucc_ne_last i)]
  exact dvd_zero _

end OMA.R_OeisA71524_conjecture1_R2_H1_R1
