import OMAStatements.S_arxiv_2006_09580

open Finset Polynomial

namespace OMA.S_arxiv_2006_09580



private def profile : List ℕ := [22, 23, 24, 25, 26, 27, 28, 29, 81, 82]

private def semigroup : AddSubmonoid ℕ where
  carrier := {a | a = 0 ∨ (22 ≤ a ∧ a ≤ 29) ∨ (44 ≤ a ∧ a ≤ 58) ∨ 66 ≤ a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ (22 ≤ a ∧ a ≤ 29) ∨ (44 ≤ a ∧ a ≤ 58) ∨ 66 ≤ a at ha
    change b = 0 ∨ (22 ≤ b ∧ b ≤ 29) ∨ (44 ≤ b ∧ b ≤ 58) ∨ 66 ≤ b at hb
    change a + b = 0 ∨ (22 ≤ a + b ∧ a + b ≤ 29) ∨
      (44 ≤ a + b ∧ a + b ≤ 58) ∨ 66 ≤ a + b
    omega

private def gaps : Finset ℕ :=
  (range 22).erase 0 ∪ (range 44).filter (30 ≤ ·) ∪ (range 66).filter (59 ≤ ·)

private lemma gaps_eq : gapsBelow semigroup 66 = gaps := by
  classical
  ext x
  simp only [gapsBelow, gaps, mem_filter, mem_union, mem_erase, mem_range]
  change (x < 66 ∧ ¬ (x = 0 ∨ (22 ≤ x ∧ x ≤ 29) ∨
    (44 ≤ x ∧ x ≤ 58) ∨ 66 ≤ x)) ↔ _
  omega

private lemma gap_count : gaps.card = 42 := by decide

private def semigroupBelow : Finset ℕ :=
  {0,22,23,24,25,26,27,28,29,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58} ∪
    (range 85).filter (66 ≤ ·)

private lemma semigroupBelow_eq :
    open Classical in ((range 85).filter (· ∈ semigroup)) = semigroupBelow := by
  classical
  ext x
  simp only [mem_filter, mem_range]
  change (x < 85 ∧ (x = 0 ∨ (22 ≤ x ∧ x ≤ 29) ∨
    (44 ≤ x ∧ x ≤ 58) ∨ 66 ≤ x)) ↔ _
  simp only [semigroupBelow, mem_union, mem_filter, mem_range, mem_insert, mem_singleton]
  omega
private def expectedColumns : List (ℕ × List ℤ) := [
  (46, [-1, 2, -1, 0, 0, 0, 0, 0, 0, 0]),
  (47, [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0]),
  (48, [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0]),
  (48, [-1, 0, 2, 0, -1, 0, 0, 0, 0, 0]),
  (49, [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0]),
  (49, [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0]),
  (50, [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0]),
  (50, [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0]),
  (50, [-1, 0, 0, 2, 0, 0, -1, 0, 0, 0]),
  (51, [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0]),
  (51, [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0]),
  (51, [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0]),
  (52, [0, -1, 1, 0, 0, 0, 1, -1, 0, 0]),
  (52, [0, -1, 0, 1, 0, 1, 0, -1, 0, 0]),
  (52, [0, -1, 0, 0, 2, 0, 0, -1, 0, 0]),
  (53, [0, 0, -1, 1, 0, 0, 1, -1, 0, 0]),
  (53, [0, 0, -1, 0, 1, 1, 0, -1, 0, 0]),
  (54, [0, 0, 0, -1, 1, 0, 1, -1, 0, 0]),
  (54, [0, 0, 0, -1, 0, 2, 0, -1, 0, 0]),
  (55, [0, 0, 0, 0, -1, 1, 1, -1, 0, 0]),
  (56, [0, 0, 0, 0, 0, -1, 2, -1, 0, 0])]

private def certData : List (List (Fin 21)) := [
  [0, 9, 12],
  [1, 9, 15],
  [1, 10, 13],
  [2, 9, 17],
  [2, 11, 14],
  [3, 10, 16],
  [4, 9, 19],
  [4, 11, 13],
  [5, 10, 18],
  [5, 11, 16],
  [6, 9, 20],
  [6, 10, 12],
  [7, 10, 19],
  [7, 11, 15],
  [8, 11, 17],
  [0, 1, 2, 3],
  [0, 1, 12, 15],
  [0, 2, 4, 5],
  [0, 2, 12, 17],
  [0, 2, 13, 16],
  [0, 4, 6, 7],
  [0, 4, 12, 19],
  [0, 4, 14, 16],
  [0, 6, 9, 10],
  [0, 6, 10, 20],
  [0, 6, 12, 20],
  [0, 6, 13, 15],
  [0, 9, 10, 20],
  [0, 10, 12, 20],
  [1, 2, 7, 8],
  [1, 2, 15, 17],
  [1, 3, 4, 5],
  [1, 3, 12, 17],
  [1, 3, 13, 16],
  [1, 4, 10, 11],
  [1, 4, 15, 19],
  [1, 4, 16, 18],
  [1, 5, 6, 8],
  [1, 5, 13, 18],
  [1, 6, 12, 13],
  [1, 6, 15, 20],
  [1, 6, 16, 17],
  [1, 7, 9, 11],
  [1, 7, 13, 19],
  [1, 7, 14, 17],
  [2, 3, 12, 15],
  [2, 4, 13, 14],
  [2, 4, 17, 19],
  [2, 5, 6, 7],
  [2, 5, 12, 19],
  [2, 5, 14, 16],
  [2, 6, 15, 16],
  [2, 6, 17, 20],
  [2, 6, 18, 19],
  [2, 7, 14, 15],
  [2, 8, 9, 11],
  [2, 8, 9, 14],
  [2, 8, 13, 19],
  [2, 8, 14, 17],
  [3, 5, 10, 11],
  [3, 5, 11, 18],
  [3, 5, 15, 19],
  [3, 5, 16, 18],
  [3, 6, 12, 16],
  [3, 7, 12, 14],
  [3, 7, 16, 19],
  [3, 10, 11, 18],
  [3, 11, 16, 18]]

set_option maxHeartbeats 0 in
private lemma columns_eq : columns profile 66 = expectedColumns := by decide +kernel

private def certificates : Finset (Finset (Fin 21)) :=
  (certData.map List.toFinset).toFinset

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma certificate_bound :
    476 ≤ ∑ I ∈ certificates, circuitWeight gaps expectedColumns I := by decide +kernel

private lemma defect_bound : 476 ≤ defect gaps profile 66 := by
  unfold defect
  rw [columns_eq]
  refine certificate_bound.trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun I _ => mem_powerset.2 (subset_univ I)) (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma negative_prediction : predicted semigroup profile 66 < 0 := by
  classical
  unfold predicted
  rw [gaps_eq]
  have hR : open Classical in
      (range (2 * gaps.card + 1)).filter (· ∈ semigroup) = semigroupBelow := by
    rw [gap_count]
    exact semigroupBelow_eq
  simp only [hR]
  have h₁ : ((profile.zipIdx 1).map fun (a, i) => (a : ℤ) - i).sum = 312 := by
    decide +kernel
  have h₂ : (∑ s ∈ semigroupBelow,
      (((irreducibleParts profile s).length - 1) * rho gaps s : ℕ) : ℤ) = 147 := by
    decide +kernel
  try dsimp only
  have h := defect_bound
  rw [h₁, h₂]
  omega
private def exponents : Fin 11 → ℕ := ![0,22,23,24,25,26,27,28,29,81,82]

private lemma exponent_le (i : Fin 11) : exponents i ≤ 82 := by
  fin_cases i <;> decide

private lemma exponent_injective : Function.Injective exponents := by decide

private def frame : Frame 10 82 := fun i j => if j.val = exponents i then 1 else 0

private lemma local_some (a : ℂ) (i : Fin 11) :
    localPoly frame (some a) i = (X + C a) ^ exponents i := by
  unfold localPoly frame
  let j : Fin 83 := ⟨exponents i, by have := exponent_le i; omega⟩
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro x _ hx
    have h : x.val ≠ exponents i := fun he => hx (Fin.ext he)
    simp [h]
  · simp
  · simp [j]

private lemma local_none (i : Fin 11) :
    localPoly frame none i = X ^ (82 - exponents i) := by
  unfold localPoly frame
  let j : Fin 83 := ⟨exponents i, by have := exponent_le i; omega⟩
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro x _ hx
    have h : x.val ≠ exponents i := fun he => hx (Fin.ext he)
    simp [h]
  · simp
  · simp [j]

private lemma local_zero (i : Fin 11) :
    localPoly frame (some 0) i = X ^ exponents i := by simp [local_some]

private lemma point_some (a : ℂ) (i : Fin 11) :
    pointValue frame (some a) i = a ^ exponents i := by
  simp [pointValue, local_some, Polynomial.coeff_zero_eq_eval_zero]

private lemma point_none (i : Fin 11) :
    pointValue frame none i = if 82 - exponents i = 0 then 1 else 0 := by
  simp [pointValue, local_none, Polynomial.coeff_X_pow, eq_comm]

private lemma exponent0 : exponents 0 = 0 := by decide
private lemma exponent1 : exponents 1 = 22 := by decide
private lemma exponent2 : exponents 2 = 23 := by decide
private lemma exponent9 : exponents 9 = 81 := by decide
private lemma exponent10 : exponents 10 = 82 := by decide

private lemma valid_frame : ValidFrame frame := by
  constructor
  · intro p
    cases p with
    | none => exact ⟨10, by norm_num [point_none, exponent0, exponent10]⟩
    | some a => exact ⟨0, by norm_num [point_some, exponent0]⟩
  · have h := (Polynomial.basisMonomials ℂ).linearIndependent.comp exponents exponent_injective
    have he : (fun i => (Polynomial.basisMonomials ℂ) (exponents i)) =
        localPoly frame (some 0) := by
      funext i
      simp [Polynomial.coe_basisMonomials, local_zero, Polynomial.X_pow_eq_monomial]
    change LinearIndependent ℂ (fun i => (Polynomial.basisMonomials ℂ) (exponents i)) at h
    simpa only [he] using h

private lemma separates_frame : Separates frame := by
  intro p q hpq
  cases p with
  | none =>
    cases q with
    | none => exact (hpq rfl).elim
    | some b => exact ⟨10, 0, by norm_num [point_none, point_some, exponent0, exponent10]⟩
  | some a =>
    cases q with
    | none => exact ⟨0, 10, by norm_num [point_none, point_some, exponent0, exponent10]⟩
    | some b =>
      have hab : a ≠ b := fun h => hpq (congrArg some h)
      by_cases h₂₂ : a ^ 22 = b ^ 22
      · refine ⟨0, 2, ?_⟩
        simp only [point_some]
        rw [exponent0, exponent2]
        simp only [pow_zero, one_mul, mul_one]
        intro h₂₃
        have step (z : ℂ) : z ^ 23 = z ^ 22 * z := pow_succ z 22
        rw [step a, step b, h₂₂] at h₂₃
        have hb : b ≠ 0 := by
          intro hz
          subst b
          apply hab
          simpa using h₂₂
        exact hab (mul_left_cancel₀ (pow_ne_zero 22 hb) h₂₃.symm)
      · refine ⟨0, 1, ?_⟩
        simp only [point_some]
        rw [exponent0, exponent1]
        simpa using Ne.symm h₂₂

private lemma local_linear (a : ℂ) (i : Fin 11) :
    (localPoly frame (some a) i).coeff 1 = (exponents i : ℂ) * a ^ (exponents i - 1) := by
  have h : (localPoly frame (some a) i).derivative.coeff 0 =
      (localPoly frame (some a) i).coeff 1 := by simp [Polynomial.coeff_derivative]
  rw [← h, local_some, Polynomial.derivative_pow, Polynomial.derivative_add]
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma singular_at_zero : ¬ Immersed frame (some 0) := by
  rintro ⟨i, j, h⟩
  have hcoeff (x : Fin 11) : (localPoly frame (some 0) x).coeff 1 = 0 := by
    rw [local_zero, Polynomial.coeff_X_pow]
    have hx : (1 : ℕ) ≠ exponents x := by fin_cases x <;> decide
    simp [hx]
  simp [hcoeff] at h

private lemma smooth_away (q : Option ℂ) (hq : q ≠ some 0) : Immersed frame q := by
  cases q with
  | none =>
    refine ⟨10, 9, ?_⟩
    rw [local_none, local_none]
    norm_num [point_none, exponent9, exponent10, Polynomial.coeff_X_pow]
  | some a =>
    have ha : a ≠ 0 := fun h => hq (congrArg some h)
    refine ⟨0, 1, ?_⟩
    simp only [point_some, local_linear]
    norm_num [exponent0, exponent1, ha]

private lemma exponent_mem (i : Fin 11) : exponents i ∈ semigroup := by
  change exponents i = 0 ∨ _ ∨ _ ∨ _
  fin_cases i <;> decide

private lemma coeff_at_order {P : ℂ[X]} {s : ℕ} (h : P.trailingDegree = s) :
    P.coeff s ≠ 0 := by
  have hn : P ≠ 0 := by
    intro hz
    simp [hz] at h
  rw [Polynomial.trailingDegree_eq_natTrailingDegree hn, ENat.natCast_inj] at h
  rw [← h]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn

private lemma values_closed : ∀ P : MvPolynomial (Fin 11) ℂ, ∀ s : ℕ, s ∉ semigroup →
    (MvPolynomial.eval₂Hom Polynomial.C (localPoly frame (some 0)) P).coeff s = 0 := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro s hs
    have h : s ≠ 0 := fun he => hs (he.symm ▸ semigroup.zero_mem)
    rw [MvPolynomial.eval₂Hom_C, Polynomial.coeff_C]
    simp [h]
  | add R T hr ht =>
    intro s hs
    rw [map_add, Polynomial.coeff_add, hr s hs, ht s hs, add_zero]
  | mul_X R i hr =>
    intro s hs
    rw [map_mul, MvPolynomial.eval₂Hom_X', local_zero, Polynomial.coeff_mul_X_pow']
    split
    · next h =>
      apply hr
      intro hm
      exact hs (Nat.sub_add_cancel h ▸ semigroup.add_mem hm (exponent_mem i))
    · rfl

private lemma value_at_exp (i : Fin 11) : exponents i ∈ ValueSet frame (some 0) := by
  refine ⟨1, MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, ?_⟩
  rw [MvPolynomial.eval₂_X, local_zero, Polynomial.trailingDegree_X_pow]

private lemma value_zero : 0 ∈ ValueSet frame (some 0) := by
  simpa only [exponent0] using value_at_exp 0

private lemma values_add {a b : ℕ} (ha : a ∈ ValueSet frame (some 0))
    (hb : b ∈ ValueSet frame (some 0)) : a + b ∈ ValueSet frame (some 0) := by
  rcases ha with ⟨e, P, hp, hp'⟩
  rcases hb with ⟨f, Q, hq, hq'⟩
  refine ⟨e + f, P * Q, hp.mul hq, ?_⟩
  rw [MvPolynomial.eval₂_mul, Polynomial.trailingDegree_mul, hp', hq']
  rfl

private lemma interval_values {a : ℕ} (hlo : 22 ≤ a) (hhi : a ≤ 29) :
    a ∈ ValueSet frame (some 0) := by
  let i : Fin 11 := ⟨a - 21, by omega⟩
  have hi : exponents i = a := by
    have hj : ∀ j : Fin 11, 1 ≤ j.val → j.val ≤ 8 → exponents j = j.val + 21 := by decide
    rw [hj i (by dsimp [i]; omega) (by dsimp [i]; omega)]
    dsimp [i]
    omega
  simpa only [hi] using value_at_exp i

private lemma all_interval_values (q a : ℕ) (hlo : 22 * q ≤ a) (hhi : a ≤ 29 * q) :
    a ∈ ValueSet frame (some 0) := by
  induction q generalizing a with
  | zero =>
    have : a = 0 := by omega
    simpa [this] using value_zero
  | succ q ih =>
    let b := min 29 (a - 22 * q)
    have hb₁ : 22 ≤ b := by dsimp [b]; omega
    have hb₂ : b ≤ 29 := by dsimp [b]; omega
    have hsub₁ : 22 * q ≤ a - b := by dsimp [b]; omega
    have hsub₂ : a - b ≤ 29 * q := by dsimp [b]; omega
    have hr : a - b + b = a := by dsimp [b]; omega
    rw [← hr]
    exact values_add (ih _ hsub₁ hsub₂) (interval_values hb₁ hb₂)

private lemma value_set_eq : ValueSet frame (some 0) = (semigroup : Set ℕ) := by
  ext a
  constructor
  · rintro ⟨_, P, _, hP⟩
    by_contra ha
    apply coeff_at_order hP
    exact values_closed P a ha
  · intro ha
    change a = 0 ∨ (22 ≤ a ∧ a ≤ 29) ∨ (44 ≤ a ∧ a ≤ 58) ∨ 66 ≤ a at ha
    rcases ha with rfl | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | h
    · exact value_zero
    · exact interval_values h₁ h₂
    · exact all_interval_values 2 a h₁ h₂
    · exact all_interval_values (a / 22) a (by omega) (by omega)

private lemma exponent_range : Set.range exponents = insert 0 (↑profile.toFinset : Set ℕ) := by
  have h : (univ.image exponents : Finset ℕ) = insert 0 profile.toFinset := by decide
  rw [← Finset.coe_insert, ← h]
  ext x
  simp

set_option maxRecDepth 4096 in
private lemma vanishing_set_eq :
    VanishingSet frame (some 0) = insert 0 (↑profile.toFinset : Set ℕ) := by
  rw [← exponent_range]
  ext a
  constructor
  · rintro ⟨c, hc⟩
    by_contra hn
    apply coeff_at_order hc
    have hn' (i : Fin 11) : exponents i ≠ a := fun hi => hn ⟨i, hi⟩
    rw [← Polynomial.lcoeff_apply]
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, local_zero,
      Polynomial.coeff_X_pow]
    exact Finset.sum_eq_zero (fun i _ => by simp [Ne.symm (hn' i)])
  · rintro ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    have h : (∑ j : Fin 11, C (if j = i then (1 : ℂ) else 0) *
        localPoly frame (some 0) j) = X ^ exponents i := by
      rw [Finset.sum_eq_single i]
      · simp [local_zero]
      · intro j _ hj
        simp [hj]
      · simp
    rw [h, Polynomial.trailingDegree_X_pow]

private lemma nonempty_stratum : (Stratum 10 82 semigroup profile).Nonempty :=
  ⟨frame, valid_frame, separates_frame, some 0, singular_at_zero, smooth_away,
    value_set_eq, vanishing_set_eq⟩

end OMA.S_arxiv_2006_09580

open OMA.S_arxiv_2006_09580 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_09580.main) := by
  intro h
  have hConductor : ∀ x, 66 ≤ x → x ∈ semigroup := fun _ hx =>
    Or.inr (Or.inr (Or.inr hx))
  have hMinimal : ∀ c' < 66, ∃ x, c' ≤ x ∧ x ∉ semigroup := by
    intro c' hc'
    exact ⟨65, by omega, by
      change ¬ (65 = 0 ∨ (22 ≤ 65 ∧ 65 ≤ 29) ∨ (44 ≤ 65 ∧ 65 ≤ 58) ∨ 66 ≤ 65)
      decide⟩
  have hDegree : max 10 (2 * (gapsBelow semigroup 66).card - 2) ≤ 82 := by
    rw [gaps_eq, gap_count]
    decide
  have h' := h 10 82 66 semigroup profile (by decide) (by decide)
    (by decide) hConductor hMinimal hDegree nonempty_stratum
  have hc : 0 ≤ (codimension (Stratum 10 82 semigroup profile) : ℤ) := by positivity
  rw [h'] at hc
  exact (not_le_of_gt negative_prediction) hc
