import OMAStatements.S_mo_467342
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_467342

def dHom (R : DiffRing) : R.carrier →+ R.carrier := AddMonoidHom.mk' R.D R.D_add

theorem dHom_apply (R : DiffRing) (a : R.carrier) : dHom R a = R.D a := rfl

theorem D_zero' (R : DiffRing) : R.D 0 = 0 := by
  rw [← dHom_apply, map_zero]

theorem D_neg' (R : DiffRing) (a : R.carrier) : R.D (-a) = -R.D a := by
  rw [← dHom_apply, map_neg, dHom_apply]

theorem D_sub' (R : DiffRing) (a b : R.carrier) : R.D (a - b) = R.D a - R.D b := by
  rw [← dHom_apply, map_sub, dHom_apply, dHom_apply]

theorem D_sum' (R : DiffRing) (n : ℕ) (f : ℕ → R.carrier) :
    R.D (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, R.D (f k) := by
  rw [← dHom_apply, map_sum]
  rfl

theorem D_one' (R : DiffRing) : R.D 1 = 0 := by
  have h := R.D_mul 1 1
  simp only [mul_one, one_mul] at h
  have : R.D 1 + R.D 1 - R.D 1 = R.D 1 - R.D 1 := by rw [← h]
  simpa using this

theorem D_negpow' (R : DiffRing) (m : ℕ) : R.D ((-1 : R.carrier) ^ m) = 0 := by
  induction m with
  | zero => simpa using D_one' R
  | succ m ih =>
    rw [pow_succ, R.D_mul, ih, D_neg', D_one']
    ring

theorem D_negpow_mul' (R : DiffRing) (m : ℕ) (a : R.carrier) :
    R.D ((-1 : R.carrier) ^ m * a) = (-1 : R.carrier) ^ m * R.D a := by
  rw [R.D_mul, D_negpow']
  ring

theorem iterD_add' (R : DiffRing) (k : ℕ) (a b : R.carrier) :
    iterD R k (a + b) = iterD R k a + iterD R k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterD, ih, R.D_add]

theorem iterD_zero' (R : DiffRing) (k : ℕ) : iterD R k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterD, ih, D_zero']

theorem iterD_succ' (R : DiffRing) (k : ℕ) (a : R.carrier) :
    iterD R k (R.D a) = iterD R (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterD] at ih ⊢; rw [ih]

/-- the generic boundary current, defined for all j -/
def bc' (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) : R.carrier :=
  ∑ m ∈ Finset.range (r - j), (-1 : R.carrier) ^ m * iterD R m (ω (j + 1 + m))

theorem bc_eq' (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) :
    boundaryCurrent R r ω j = bc' R r ω j := by
  unfold boundaryCurrent bc'
  split_ifs with h
  · rfl
  · rw [show r - j = 0 by omega]
    simp

theorem bc_rec' (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (hω : HasOrderLe R r ω)
    (j : ℕ) : bc' R r ω j = ω (j + 1) - R.D (bc' R r ω (j + 1)) := by
  by_cases h : j < r
  · unfold bc'
    obtain ⟨n, hn⟩ : ∃ n, r - j = n + 1 := ⟨r - j - 1, by omega⟩
    rw [hn, show r - (j + 1) = n by omega, Finset.sum_range_succ', D_sum']
    simp only [pow_zero, one_mul, iterD, add_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [D_negpow_mul', pow_succ, show j + 1 + (m + 1) = j + 1 + 1 + m by ring]
    ring
  · unfold bc'
    rw [show r - j = 0 by omega, show r - (j + 1) = 0 by omega, hω (j + 1) (by omega)]
    simp [D_zero']

theorem bc_zero' (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) :
    R.D (bc' R r ω 0) = -∑ k ∈ Finset.range r, (-1 : R.carrier) ^ (k + 1) * iterD R (k + 1) (ω (k + 1)) := by
  unfold bc'
  rw [D_sum', Nat.sub_zero, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [D_negpow_mul', pow_succ, show 0 + 1 + m = m + 1 by ring]
  simp only [iterD]
  ring

theorem part1' (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (hω : HasOrderLe R r ω) (j : ℕ) :
    ω j = sourceForm R (eulerLagrange R r ω) j + horizDiff R (boundaryCurrent R r ω) j := by
  cases j with
  | zero =>
    simp only [sourceForm, horizDiff, bc_eq', bc_zero', eulerLagrange]
    rw [Finset.sum_range_succ']
    simp [iterD]
  | succ k =>
    simp only [sourceForm, horizDiff, bc_eq']
    rw [bc_rec' R r ω hω k]
    ring

theorem contract_gen' (R : DiffRing) (ω θ : ℕ → R.carrier) (e Q : R.carrier)
    (h0 : ω 0 = e + R.D (θ 0)) (hs : ∀ k, ω (k + 1) = R.D (θ (k + 1)) + θ k) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ω k * iterD R k Q =
      e * Q + R.D (∑ k ∈ Finset.range (n + 1), θ k * iterD R k Q) - θ n * iterD R (n + 1) Q := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, iterD, h0, R.D_mul]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => ω k * iterD R k Q) (n + 1), ih,
      Finset.sum_range_succ (fun k => θ k * iterD R k Q) (n + 1),
      R.D_add, R.D_mul, hs]
    simp only [iterD]
    ring

theorem part2' (R : DiffRing) (r : ℕ) (Q : R.carrier) (ω : ℕ → R.carrier)
    (hω : HasOrderLe R r ω) :
    contractEvol R r Q ω =
      eulerLagrange R r ω * Q + R.D (contractEvol R r Q (boundaryCurrent R r ω)) := by
  unfold contractEvol
  rw [contract_gen' R ω (boundaryCurrent R r ω) (eulerLagrange R r ω) Q ?_ ?_ r]
  · rw [bc_eq', show bc' R r ω r = 0 by simp [bc']]
    ring
  · simpa [sourceForm, horizDiff] using part1' R r ω hω 0
  · intro k
    simpa [sourceForm, horizDiff] using part1' R r ω hω (k + 1)

theorem el_gen' (R : DiffRing) (η : ℕ → R.carrier) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R.carrier) ^ k * iterD R k (horizDiff R η k) =
      (-1 : R.carrier) ^ n * iterD R (n + 1) (η n) := by
  induction n with
  | zero => simp [horizDiff, iterD]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [horizDiff, iterD_add', iterD_succ']
    rw [pow_succ]
    ring

theorem part3' (R : DiffRing) (r : ℕ) (η : ℕ → R.carrier) (hη : HasOrderLe R r η) :
    eulerLagrange R (r + 1) (horizDiff R η) = 0 := by
  unfold eulerLagrange
  rw [el_gen', hη (r + 1) (by omega), iterD_zero', mul_zero]

theorem part4' (R : DiffRing) (r : ℕ) (e₁ e₂ : R.carrier) (Θ₁ Θ₂ : ℕ → R.carrier)
    (h1 : HasOrderLe R r Θ₁) (h2 : HasOrderLe R r Θ₂)
    (h : ∀ j : ℕ, sourceForm R e₁ j + horizDiff R Θ₁ j =
        sourceForm R e₂ j + horizDiff R Θ₂ j) : e₁ = e₂ ∧ Θ₁ = Θ₂ := by
  have key : ∀ m k, r < k + m → Θ₁ k = Θ₂ k := by
    intro m
    induction m with
    | zero => intro k hk; rw [h1 k (by omega), h2 k (by omega)]
    | succ m ih =>
      intro k hk
      have e1 := ih (k + 1) (by omega)
      have hk := h (k + 1)
      simp only [sourceForm, horizDiff, e1, zero_add] at hk
      exact add_left_cancel hk
  have hΘ : Θ₁ = Θ₂ := funext fun k => key (r + 1) k (by omega)
  refine ⟨?_, hΘ⟩
  have h0 := h 0
  simp only [sourceForm, horizDiff, hΘ] at h0
  exact add_right_cancel h0

def dHom1 (R : DiffRing2) : R.carrier →+ R.carrier := AddMonoidHom.mk' R.D₁ R.D₁_add
def dHom2 (R : DiffRing2) : R.carrier →+ R.carrier := AddMonoidHom.mk' R.D₂ R.D₂_add

theorem D1_sub' (R : DiffRing2) (a b : R.carrier) : R.D₁ (a - b) = R.D₁ a - R.D₁ b :=
  map_sub (dHom1 R) a b

theorem D2_sub' (R : DiffRing2) (a b : R.carrier) : R.D₂ (a - b) = R.D₂ a - R.D₂ b :=
  map_sub (dHom2 R) a b

theorem part5' (R : DiffRing2) (Θ₁ Θ₂ Λ : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (fun k => Θ₁ k + horizDiff2 R Λ k) j +
        horizDiff2 R (fun k => Θ₂ k - horizDiff1 R Λ k) j =
      horizDiff1 R Θ₁ j + horizDiff2 R Θ₂ j := by
  cases j with
  | zero =>
    simp only [horizDiff1, horizDiff2, R.D₁_add, D2_sub', R.D_comm]
    ring
  | succ k =>
    cases k with
    | zero =>
      simp only [horizDiff1, horizDiff2, R.D₁_add, D2_sub', R.D₂_add, R.D_comm]
      ring
    | succ k =>
      simp only [horizDiff1, horizDiff2, R.D₁_add, D2_sub', R.D₂_add, R.D_comm]
      ring

def zRing2 : DiffRing2 where
  carrier := ℤ
  commRing := inferInstance
  D₁ := fun _ => 0
  D₂ := fun _ => 0
  D₁_add := by intro a b; simp
  D₁_mul := by intro a b; simp
  D₂_add := by intro a b; simp
  D₂_mul := by intro a b; simp
  D_comm := by intro a; rfl

theorem part6' : ∃ (R : DiffRing2) (Λ : ℕ → R.carrier),
      (∃ j : ℕ, horizDiff2 R Λ j ≠ 0) ∧
      (∀ j : ℕ, horizDiff1 R (horizDiff2 R Λ) j - horizDiff2 R (horizDiff1 R Λ) j = 0) := by
  refine ⟨zRing2, fun _ => (1 : ℤ), ⟨1, ?_⟩, ?_⟩
  · show (0 : ℤ) + 1 ≠ 0
    norm_num
  · intro j
    rcases j with _ | _ | j <;> rfl

theorem solution' : type_of% @OMA.S_mo_467342.main := by
  refine ⟨fun R r ω hω => ⟨?_, part1' R r ω hω⟩, part2', part3', part4', part5', part6'⟩
  intro j hj
  simp [boundaryCurrent, show ¬ j < r by omega]

end OMA.S_mo_467342

theorem OMA.solution : type_of% @OMA.S_mo_467342.main := OMA.S_mo_467342.solution'
