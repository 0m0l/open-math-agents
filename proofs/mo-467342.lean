import OMAStatements.S_mo_467342
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.S_mo_467342.Sol

private lemma D_zero (R : DiffRing) : R.D 0 = 0 := by
  exact add_left_cancel (show R.D 0 + R.D 0 = R.D 0 + 0 by
    simp only [← R.D_add, add_zero])

private lemma D_neg (R : DiffRing) (a : R.carrier) : R.D (-a) = -R.D a := by
  apply eq_neg_of_add_eq_zero_right
  rw [← R.D_add, add_neg_cancel, D_zero]

private lemma D_neg_one_pow_mul (R : DiffRing) (m : ℕ) (a : R.carrier) :
    R.D ((-1 : R.carrier) ^ m * a) = (-1 : R.carrier) ^ m * R.D a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (-1 : R.carrier) ^ (m + 1) * a = -((-1 : R.carrier) ^ m * a) := by ring
    have h2 : (-1 : R.carrier) ^ (m + 1) * R.D a = -((-1 : R.carrier) ^ m * R.D a) := by ring
    rw [h1, D_neg, ih, ← h2]

private lemma D_sum (R : DiffRing) (s : Finset ℕ) (f : ℕ → R.carrier) :
    R.D (∑ i ∈ s, f i) = ∑ i ∈ s, R.D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [D_zero]
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, R.D_add, ih]

private lemma iterD_add (R : DiffRing) (k : ℕ) (a b : R.carrier) :
    iterD R k (a + b) = iterD R k a + iterD R k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterD, ih, R.D_add]

private lemma iterD_zero (R : DiffRing) (k : ℕ) : iterD R k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterD, ih, D_zero]

private lemma iterD_comm (R : DiffRing) (k : ℕ) (a : R.carrier) :
    iterD R k (R.D a) = iterD R (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change R.D (iterD R k (R.D a)) = R.D (iterD R (k + 1) a)
    rw [ih]

private def signedSum (R : DiffRing) (n : ℕ) (a : ℕ → R.carrier) : R.carrier :=
  ∑ k ∈ Finset.range n, (-1 : R.carrier) ^ k * iterD R k (a k)

private lemma signedSum_step (R : DiffRing) (n : ℕ) (a : ℕ → R.carrier) :
    signedSum R (n + 1) a + R.D (signedSum R n (fun k => a (k + 1))) = a 0 := by
  unfold signedSum
  rw [D_sum, Finset.sum_range_succ']
  have h :
      (∑ k ∈ Finset.range n, (-1 : R.carrier) ^ (k + 1) * iterD R (k + 1) (a (k + 1))) =
        -(∑ k ∈ Finset.range n, R.D ((-1 : R.carrier) ^ k * iterD R k (a (k + 1)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D_neg_one_pow_mul, iterD, pow_succ]
    ring
  rw [h]
  simp only [pow_zero, one_mul, iterD]
  ring

private lemma boundary_eq (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) :
    boundaryCurrent R r ω j = signedSum R (r - j) (fun k => ω (j + 1 + k)) := by
  by_cases h : j < r
  · simp only [boundaryCurrent, h, if_true, signedSum]
  · have hs : r - j = 0 := by omega
    simp [boundaryCurrent, h, signedSum, hs]

private lemma part1 (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (hω : HasOrderLe R r ω) :
    (∀ j : ℕ, r ≤ j → boundaryCurrent R r ω j = 0) ∧
    (∀ j : ℕ, ω j = sourceForm R (eulerLagrange R r ω) j +
      horizDiff R (boundaryCurrent R r ω) j) := by
  have hzero (j : ℕ) (hj : r ≤ j) : boundaryCurrent R r ω j = 0 := by
    simp [boundaryCurrent, Nat.not_lt.mpr hj]
  refine ⟨hzero, fun j => ?_⟩
  cases j with
  | zero =>
    change ω 0 = signedSum R (r + 1) ω + R.D (boundaryCurrent R r ω 0)
    rw [boundary_eq, Nat.sub_zero]
    simpa only [Nat.zero_add, Nat.add_comm 1] using (signedSum_step R r ω).symm
  | succ k =>
    simp only [sourceForm, zero_add, horizDiff]
    by_cases hk : k < r
    · have hlength : r - k = (r - (k + 1)) + 1 := by omega
      have hshift :
          (fun m : ℕ => ω (k + 1 + 1 + m)) = (fun m : ℕ => ω (k + 1 + (m + 1))) :=
        funext fun m => congrArg ω (by omega)
      rw [boundary_eq R r ω k, boundary_eq R r ω (k + 1), hlength, hshift]
      exact (signedSum_step R (r - (k + 1)) (fun m => ω (k + 1 + m))).symm.trans
        (add_comm _ _)
    · rw [hω (k + 1) (by omega), hzero k (by omega), hzero (k + 1) (by omega),
        D_zero, add_zero]

private lemma D_contractEvol (R : DiffRing) (r : ℕ) (Q : R.carrier) (Θ : ℕ → R.carrier)
    (hΘr : Θ r = 0) :
    contractEvol R r Q (horizDiff R Θ) = R.D (contractEvol R r Q Θ) := by
  simp only [contractEvol]
  rw [D_sum]
  have hD : ∑ k ∈ Finset.range (r + 1), R.D (Θ k * iterD R k Q) =
      (∑ k ∈ Finset.range (r + 1), R.D (Θ k) * iterD R k Q) +
      (∑ k ∈ Finset.range (r + 1), Θ k * iterD R (k + 1) Q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [R.D_mul, iterD]
  rw [hD]
  rw [Finset.sum_range_succ' (fun k => horizDiff R Θ k * iterD R k Q) r]
  rw [Finset.sum_range_succ' (fun k => R.D (Θ k) * iterD R k Q) r]
  rw [Finset.sum_range_succ (fun k => Θ k * iterD R (k + 1) Q) r]
  rw [hΘr, zero_mul, add_zero]
  simp only [horizDiff, iterD]
  have hcombine : (∑ k ∈ Finset.range r, R.D (Θ (k + 1)) * R.D (iterD R k Q)) +
      R.D (Θ 0) * Q + ∑ k ∈ Finset.range r, Θ k * R.D (iterD R k Q) =
      (∑ k ∈ Finset.range r, (R.D (Θ (k + 1)) + Θ k) * R.D (iterD R k Q)) +
        R.D (Θ 0) * Q := by
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (add_mul _ _ _).symm
  exact hcombine.symm

private lemma part2 (R : DiffRing) (r : ℕ) (Q : R.carrier) (ω : ℕ → R.carrier)
    (hω : HasOrderLe R r ω) :
    contractEvol R r Q ω =
      eulerLagrange R r ω * Q + R.D (contractEvol R r Q (boundaryCurrent R r ω)) := by
  have ⟨hzero, hdecomp⟩ := part1 R r ω hω
  have h1 : contractEvol R r Q ω =
      contractEvol R r Q (sourceForm R (eulerLagrange R r ω)) +
      contractEvol R r Q (horizDiff R (boundaryCurrent R r ω)) := by
    simp only [contractEvol, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdecomp k, add_mul]
  have h2 : contractEvol R r Q (sourceForm R (eulerLagrange R r ω)) =
      eulerLagrange R r ω * Q := by
    simp only [contractEvol, Finset.sum_range_succ', sourceForm, zero_mul, Finset.sum_const_zero,
      zero_add, iterD]
  rw [h1, h2, D_contractEvol R r Q (boundaryCurrent R r ω) (hzero r le_rfl)]

private lemma part3 (R : DiffRing) (r : ℕ) (η : ℕ → R.carrier) (hη : HasOrderLe R r η) :
    eulerLagrange R (r + 1) (horizDiff R η) = 0 := by
  rw [eulerLagrange, Finset.sum_range_succ']
  let f : ℕ → R.carrier := fun k => (-1 : R.carrier) ^ k * iterD R (k + 1) (η k)
  have hterm : ∑ k ∈ Finset.range (r + 1),
      (-1 : R.carrier) ^ (k + 1) * iterD R (k + 1) (horizDiff R η (k + 1)) =
      ∑ k ∈ Finset.range (r + 1), (f (k + 1) - f k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [horizDiff, iterD_add, f, iterD_comm]
    ring
  rw [hterm, Finset.sum_range_sub]
  have hfr : f (r + 1) = 0 := by
    simp only [f, hη (r + 1) (by omega), iterD_zero, mul_zero]
  have hf0 : f 0 = R.D (η 0) := by
    simp only [f, pow_zero, one_mul, iterD]
  rw [hfr, hf0]
  simp only [pow_zero, one_mul, iterD, horizDiff]
  ring

private lemma part4 (R : DiffRing) (r : ℕ) (e₁ e₂ : R.carrier) (Θ₁ Θ₂ : ℕ → R.carrier)
    (h1 : HasOrderLe R r Θ₁) (h2 : HasOrderLe R r Θ₂)
    (heq : ∀ j : ℕ, sourceForm R e₁ j + horizDiff R Θ₁ j =
      sourceForm R e₂ j + horizDiff R Θ₂ j) :
    e₁ = e₂ ∧ Θ₁ = Θ₂ := by
  have hdown : ∀ d k : ℕ, r < k + d → Θ₁ k = Θ₂ k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [h1 k hk, h2 k hk]
    | succ d ih =>
      intro k hk
      have hsucc : Θ₁ (k + 1) = Θ₂ (k + 1) := ih (k + 1) (by omega)
      have hjk := heq (k + 1)
      simp only [sourceForm, zero_add, horizDiff] at hjk
      rw [hsucc] at hjk
      exact add_left_cancel hjk
  have hΘ : Θ₁ = Θ₂ := funext fun k => hdown (r + 1) k (by omega)
  have h0 := heq 0
  simp only [sourceForm, horizDiff] at h0
  rw [hΘ] at h0
  exact ⟨add_right_cancel h0, hΘ⟩

private lemma D2_sub (R : DiffRing2) (a b : R.carrier) : R.D₂ (a - b) = R.D₂ a - R.D₂ b := by
  have hz : R.D₂ 0 = 0 :=
    add_left_cancel (show R.D₂ 0 + R.D₂ 0 = R.D₂ 0 + 0 by
      simp only [← R.D₂_add, add_zero])
  have hn : R.D₂ (-b) = -R.D₂ b :=
    eq_neg_of_add_eq_zero_right (by rw [← R.D₂_add, add_neg_cancel, hz])
  rw [sub_eq_add_neg, R.D₂_add, hn, ← sub_eq_add_neg]

private lemma horizDiff1_add (R : DiffRing2) (f g : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (fun k => f k + g k) j = horizDiff1 R f j + horizDiff1 R g j := by
  cases j with
  | zero => simp only [horizDiff1, R.D₁_add]
  | succ k => simp only [horizDiff1, R.D₁_add]; ring

private lemma horizDiff2_sub (R : DiffRing2) (f g : ℕ → R.carrier) (j : ℕ) :
    horizDiff2 R (fun k => f k - g k) j = horizDiff2 R f j - horizDiff2 R g j := by
  cases j with
  | zero => simp only [horizDiff2, D2_sub]
  | succ k => simp only [horizDiff2, D2_sub]; ring

private lemma horizDiff1_horizDiff2_comm (R : DiffRing2) (Λ : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (horizDiff2 R Λ) j = horizDiff2 R (horizDiff1 R Λ) j := by
  rcases j with _ | _ | k
  · simp only [horizDiff1, horizDiff2, R.D_comm]
  · simp only [horizDiff1, horizDiff2, R.D₁_add, R.D₂_add, R.D_comm]
    ring
  · simp only [horizDiff1, horizDiff2, R.D₁_add, R.D₂_add, R.D_comm]
    ring

private lemma part5 (R : DiffRing2) (Θ₁ Θ₂ Λ : ℕ → R.carrier) (j : ℕ) :
    horizDiff1 R (fun k => Θ₁ k + horizDiff2 R Λ k) j +
      horizDiff2 R (fun k => Θ₂ k - horizDiff1 R Λ k) j =
    horizDiff1 R Θ₁ j + horizDiff2 R Θ₂ j := by
  rw [horizDiff1_add, horizDiff2_sub, horizDiff1_horizDiff2_comm]
  ring

private def witnessDiffRing2 : DiffRing2 where
  carrier := ℤ
  commRing := inferInstance
  D₁ := fun _ => 0
  D₂ := fun _ => 0
  D₁_add := fun _ _ => rfl
  D₁_mul := fun _ _ => by simp
  D₂_add := fun _ _ => rfl
  D₂_mul := fun _ _ => by simp
  D_comm := fun _ => rfl

private lemma part6 :
    ∃ (R : DiffRing2) (Λ : ℕ → R.carrier),
      (∃ j : ℕ, horizDiff2 R Λ j ≠ 0) ∧
      (∀ j : ℕ, horizDiff1 R (horizDiff2 R Λ) j - horizDiff2 R (horizDiff1 R Λ) j = 0) := by
  let Λ : ℕ → witnessDiffRing2.carrier := fun _ => 1
  refine ⟨witnessDiffRing2, Λ, ⟨1, ?_⟩, fun j => ?_⟩
  · change (0 : ℤ) + 1 ≠ 0
    simpa only [zero_add] using (one_ne_zero : (1 : ℤ) ≠ 0)
  · exact sub_eq_zero.mpr (horizDiff1_horizDiff2_comm witnessDiffRing2 Λ j)

end OMA.S_mo_467342.Sol

theorem OMA.solution : type_of% @OMA.S_mo_467342.main :=
  ⟨OMA.S_mo_467342.Sol.part1,
   OMA.S_mo_467342.Sol.part2,
   OMA.S_mo_467342.Sol.part3,
   OMA.S_mo_467342.Sol.part4,
   OMA.S_mo_467342.Sol.part5,
   OMA.S_mo_467342.Sol.part6⟩
