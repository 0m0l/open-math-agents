import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1

-- Reduction Erdos210.erdos_210.variants.green_tao_odd.R1.H1.R1.H2.R1 of step Erdos210.erdos_210.variants.green_tao_odd.R1.H1.R1.H2
-- Credit: @Gonhog-Creator

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1_H2_R1


open Finset EuclideanGeometry MvPolynomial
open scoped Classical

-- Green and Tao, On sets defining few ordinary lines, Section 7.
-- The classification here takes place over the reals. Repeated lines are allowed.

def H1 : Prop := ∀ K : ℕ, ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  (∃ P : MvPolynomial (Fin 2) ℝ, Irreducible P ∧ P.totalDegree = 3 ∧
    (s.filter (fun x => MvPolynomial.eval (fun i => x i) P ≠ 0)).card ≤ K) →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ, a, b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1

def H2 : Prop := ∀ K : ℕ, ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  (∃ L Q : MvPolynomial (Fin 2) ℝ, L.totalDegree = 1 ∧ Irreducible Q ∧ Q.totalDegree = 2 ∧
    (s.filter (fun x => MvPolynomial.eval (fun i => x i) (L * Q) ≠ 0)).card ≤ K) →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ, a, b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1

def H3 : Prop := ∀ K : ℕ, ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  (∃ L M T : MvPolynomial (Fin 2) ℝ, L.totalDegree = 1 ∧ M.totalDegree = 1 ∧ T.totalDegree = 1 ∧
    (s.filter (fun x => MvPolynomial.eval (fun i => x i) (L * (M * T)) ≠ 0)).card ≤ K) →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ, a, b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1

lemma positive_factor_degree {P : MvPolynomial (Fin 2) ℝ}
    (hp : P ≠ 0) (hu : ¬ IsUnit P) : 0 < P.totalDegree := by
  by_contra! h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, P = MvPolynomial.C r :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have hr : r ≠ 0 := by intro he; apply hp; rw [he, map_zero]
  exact hu ((isUnit_iff_ne_zero.mpr hr).map MvPolynomial.C)

lemma split_small {P : MvPolynomial (Fin 2) ℝ}
    (hp : 0 < P.totalDegree) (hd : P.totalDegree ≤ 3) (hr : ¬ Irreducible P) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      P = A * B ∧ A.totalDegree = 1 ∧ 1 + B.totalDegree = P.totalDegree := by
  have hnu : ¬ IsUnit P := fun h =>
    (ne_of_gt hp) (isUnit_iff_totalDegree_of_isReduced.mp h).2
  rw [irreducible_iff, and_iff_right hnu] at hr
  push Not at hr
  obtain ⟨A, B, he, ha, hb⟩ := hr
  have hn : P ≠ 0 := by intro e; simp [e] at hp
  have ha0 : A ≠ 0 := by intro e; apply hn; rw [he, e, zero_mul]
  have hb0 : B ≠ 0 := by intro e; apply hn; rw [he, e, mul_zero]
  have da := positive_factor_degree ha0 ha
  have db := positive_factor_degree hb0 hb
  have de : P.totalDegree = A.totalDegree + B.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain ha0 hb0]
  by_cases h : A.totalDegree = 1
  · exact ⟨A, B, he, h, by omega⟩
  · exact ⟨B, A, he.trans (mul_comm A B), by omega, by omega⟩

-- Raising the degree cannot increase the exceptional set.
lemma extend_degree (s : Finset ℝ²) (P : MvPolynomial (Fin 2) ℝ) (hp : P ≠ 0)
    (k : ℕ) : ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧
      Q.totalDegree = P.totalDegree + k ∧
      (s.filter (fun x => MvPolynomial.eval (fun i => x i) Q ≠ 0)).card ≤
      (s.filter (fun x => MvPolynomial.eval (fun i => x i) P ≠ 0)).card := by
  induction k with
  | zero => exact ⟨P, hp, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨Q, hq, hd, he⟩ := ih
    have hx : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≠ 0 := X_ne_zero _
    refine ⟨Q * X 0, mul_ne_zero hq hx, ?_, le_trans (card_le_card ?_) he⟩
    · rw [totalDegree_mul_of_isDomain hq hx, totalDegree_X, hd, Nat.add_assoc]
    · intro x h
      obtain ⟨hs, hn⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hs, fun hz => hn ?_⟩
      rw [map_mul, hz, zero_mul]

theorem main : H1 → H2 → H3 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ K
  obtain ⟨c₁, n₁, t₁⟩ := h₁ K
  obtain ⟨c₂, n₂, t₂⟩ := h₂ K
  obtain ⟨c₃, n₃, t₃⟩ := h₃ K
  refine ⟨max c₁ (max c₂ c₃), max n₁ (max n₂ n₃), ?_⟩
  rintro s hn hc ho ⟨P, hp, hd, he⟩
  obtain ⟨Q, _, dq, eq⟩ := extend_degree s P hp (3 - P.totalDegree)
  have deg : Q.totalDegree = 3 := by omega
  have exc := eq.trans he
  by_cases hi : Irreducible Q
  · exact t₁ s (by omega) hc (by omega) ⟨Q, hi, deg, exc⟩
  obtain ⟨L, R, hq, dl, dr⟩ := split_small (P := Q) (by omega) (by omega) hi
  rw [hq] at exc
  by_cases hj : Irreducible R
  · exact t₂ s (by omega) hc (by omega) ⟨L, R, dl, hj, by omega, exc⟩
  obtain ⟨M, T, hr, dm, dt⟩ := split_small (P := R) (by omega) (by omega) hj
  rw [hr] at exc
  exact t₃ s (by omega) hc (by omega) ⟨L, M, T, dl, dm, by omega, exc⟩

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1_H2_R1
