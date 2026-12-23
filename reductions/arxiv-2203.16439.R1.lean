import OMAStatements.S_arxiv_2203_16439

namespace OMA.R_arxiv_2203_16439_R1

open OMA.S_arxiv_2203_16439
open scoped BigOperators

private def Regular (r : ℕ) : Prop :=
  ∃ H : Matrix (Fin (r ^ 2)) (Fin (r ^ 2)) ℤ, IsHadamardMatrix H ∧
    H.mulVec (fun _ => 1) = (r : ℤ) • (fun _ => 1)

private def SelfDual (r : ℕ) : Prop :=
  ∃ H : Matrix (Fin (r ^ 2)) (Fin (r ^ 2)) ℤ, IsHadamardMatrix H ∧
    ∃ X : Fin (r ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧ H.mulVec X = (r : ℤ) • X

theorem signs_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem signs_sq {a : ℤ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

theorem hadamard_row_dot {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : IsHadamardMatrix H)
    (i j : Fin n) : (∑ k, H i k * H j k) = if i = j then (n : ℤ) else 0 := by
  have he := congrFun (congrFun h.2 i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite] using he

/-- Transfer a regular matrix built on a convenient finite index type to the
indexed matrix in the conjecture. -/
theorem regular_of_rows {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin (r ^ 2) ≃ ι) (A : ι → ι → ℤ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hd : ∀ i j, (∑ k, A i k * A j k) = if i = j then (r : ℤ) ^ 2 else 0)
    (hr : ∀ i, ∑ j, A i j = (r : ℤ)) :
    ∃ H : Matrix (Fin (r ^ 2)) (Fin (r ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = (r : ℤ) • (fun _ => 1) := by
  let H : Matrix (Fin (r ^ 2)) (Fin (r ^ 2)) ℤ := fun i j => A (e i) (e j)
  refine ⟨H, ⟨fun i j => hs (e i) (e j), ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
    change (∑ k, A (e i) (e k) * A (e j) (e k)) =
      (↑(r ^ 2) : ℤ) * (if i = j then 1 else 0)
    rw [Fintype.sum_equiv e _ (fun k => A (e i) k * A (e j) k) (fun _ => rfl), hd]
    simp [e.injective.eq_iff, mul_ite]
  · funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, zsmul_eq_mul, mul_one]
    change (∑ j, A (e i) (e j)) = (r : ℤ)
    rw [Fintype.sum_equiv e _ (fun j => A (e i) j) (fun _ => rfl)]
    exact hr (e i)

/-- Sign conjugation turns a self-dual bent vector into the constant vector. -/
def H1 : Prop := ∀ r : ℕ, SelfDual r ↔ Regular r

/-- Kronecker products multiply regular square orders. Any Hadamard matrix of
order r also gives a regular Hadamard matrix of order r squared. -/
def H2 : Prop :=
  (∀ a b : ℕ, Regular a → Regular b → Regular (a * b)) ∧
  (∀ r : ℕ, (∃ H : Matrix (Fin r) (Fin r) ℤ, IsHadamardMatrix H) → Regular r)

/-- Explicit regular matrices of orders 36, 100, and 196. -/
def H3 : Prop := ∀ m : ℕ, m = 3 ∨ m = 5 ∨ m = 7 → Regular (2 * m)

/-- The remaining odd parameters. -/
def H4 : Prop := ∀ m : ℕ, 9 ≤ m → Odd m → Regular (2 * m)

private theorem ordinary_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℤ, IsHadamardMatrix H := by
  refine ⟨!![1, 1; 1, -1], ⟨?_, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- The order-four seed doubles the parameter, so it suffices to construct an
order for the odd part. -/
theorem regular_of_odd (h₂ : H2) (hOdd : ∀ m : ℕ, Odd m → Regular (2 * m)) :
    ∀ m : ℕ, 0 < m → Regular (2 * m) := by
  have hbase := h₂.2 2 ordinary_two
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h : Odd m
    · exact hOdd m h
    · have he : Even m := Nat.not_odd_iff_even.mp h
      obtain ⟨k, hk⟩ := he
      have hkm : k < m := by omega
      have hkpos : 0 < k := by omega
      convert h₂.1 2 (2 * k) hbase (ih k hkm hkpos) using 1
      omega

private theorem regular_seed (h₂ : H2) (h₃ : H3) (m : ℕ)
    (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) : Regular (2 * m) := by
  rcases hm with rfl | h
  · exact h₂.2 2 ordinary_two
  · exact h₃ m h

/-- Each of the four explicit odd seeds gives a self-dual bent sequence at
every dyadic multiple of its parameter. -/
theorem dyadic_seeds (h₁ : H1) (h₂ : H2) (h₃ : H3) (m k : ℕ)
    (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) : SelfDual (2 * (2 ^ k * m)) := by
  apply (h₁ _).mpr
  induction k with
  | zero => simpa using regular_seed h₂ h₃ m hm
  | succ k ih =>
    convert h₂.1 2 (2 * (2 ^ k * m)) (h₂.2 2 ordinary_two) ih using 1
    rw [pow_succ]
    ring

/-- An ordinary Hadamard matrix of order 2m suffices for the target order. -/
theorem self_dual_of_hadamard (h₁ : H1) (h₂ : H2) (m : ℕ)
    (h : ∃ H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ, IsHadamardMatrix H) :
    SelfDual (2 * m) :=
  (h₁ _).mpr (h₂.2 _ h)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2203_16439.main := by
  intro h₁ h₂ h₃ h₄ m hm
  have all := regular_of_odd h₂ (fun k hk => by
    by_cases hlarge : 9 ≤ k
    · exact h₄ k hlarge hk
    have hsmall : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by
      obtain ⟨l, hl⟩ := hk
      omega
    exact regular_seed h₂ h₃ k hsmall)
  simpa [SelfDual] using (h₁ (2 * m)).mpr (all m hm)

end OMA.R_arxiv_2203_16439_R1
