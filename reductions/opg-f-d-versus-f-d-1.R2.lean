import OMAStatements.S_opg_f_d_versus_f_d_1

/-!
A finite game for a lower bound on the total size of a derivation.

A position is a sequent the defender can challenge. The defender may
forget formulas, choose a conjunct, accept any disjunct, and answer
a cut on either side. A trial can fail at an exceptional position.
Charging these exceptions by symbol count lets us count over the lines
of a dag just once, even when many later inferences reuse a line.

On the upper side we allow compound identity axioms and reserve a cubic
budget for expanding each one. We splice the expansions into the dag
without changing the order or duplicating the derivations of premises.
-/

namespace OMA.R_opg_f_d_versus_f_d_1_R2

open OMA.S_opg_f_d_versus_f_d_1
open OMA.S_opg_f_d_versus_f_d_1.Formula

/-- A family with cheap generalized derivations and sparse exceptions
in a finite collection of local games. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ d : ℕ, k ≤ d → ∃ c ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
    ∃ T : Formula, T.IsTautology ∧ T.depth ≤ k ∧ n ≤ T.size ∧
    (∃ π : List Sequent, π.head? = some [T] ∧
      (∀ Γ ∈ π, ∀ A ∈ Γ, A.depth ≤ d + 1) ∧
      (∀ u Γ v, π = u ++ Γ :: v →
        Inference v Γ ∨ ∃ A, A ∈ Γ ∧ A.neg ∈ Γ) ∧
      (((π.map fun Γ => Γ.size + (Γ.size + 1)^3).sum : ℕ) : ℝ) ≤
        2 ^ ((Real.logb 2 T.size) ^ c)) ∧
    ∃ m : ℕ, 0 < m ∧ ∃ (B : Sequent → Finset (Fin m)) (W : Fin m → Sequent → Prop),
      (∀ Γ, (∀ A ∈ Γ, A.depth ≤ d) →
        (2 : ℝ) ^ ((T.size : ℝ) ^ ε) * (B Γ).card ≤ (m : ℝ) * Γ.size) ∧
      ∀ i, W i [T] ∧
        (∀ Γ Δ, W i Γ → Δ ⊆ Γ → W i Δ) ∧
        ∀ Γ, W i Γ → i ∉ B Γ →
          (∀ p, lit p true ∈ Γ → lit p false ∉ Γ) ∧
          (∀ l, conj l ∈ Γ → ∃ A ∈ l, W i (A :: Γ)) ∧
          (∀ l, disj l ∈ Γ → ∀ A ∈ l, W i (A :: Γ)) ∧
          (∀ A : Formula, W i (A :: Γ) ∨ W i (A.neg :: Γ))

/-- Quantitative identity expansion at the original depth. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Γ : Sequent), (∀ A ∈ Γ, A.depth ≤ d) →
    ∀ A : Formula, A ∈ Γ → A.neg ∈ Γ →
    ∃ ρ : List Sequent, ρ.head? = some Γ ∧ IsDerivation ρ ∧
      (∀ Δ ∈ ρ, ∀ F ∈ Δ, F.depth ≤ d) ∧ proofSize ρ ≤ (Γ.size + 1)^3

lemma weakenPrev {u v : List Sequent} {Γ : Sequent}
    (h : u ⊆ v) (e : Inference u Γ) : Inference v Γ := by
  rcases e with e | ⟨Δ, hΔ, hs⟩ | ⟨l, hl, hall⟩ | ⟨l, hl, A, ha, Δ, hΔ, hs⟩ |
    ⟨A, ⟨Δ, hΔ, hs⟩, ⟨Θ, hΘ, ht⟩⟩
  · exact Or.inl e
  · exact Or.inr (.inl ⟨Δ, h hΔ, hs⟩)
  · refine Or.inr (.inr (.inl ⟨l, hl, ?_⟩))
    intro A ha
    obtain ⟨Δ, hΔ, hs⟩ := hall A ha
    exact ⟨Δ, h hΔ, hs⟩
  · exact Or.inr (.inr (.inr (.inl ⟨l, hl, A, ha, Δ, h hΔ, hs⟩)))
  · exact Or.inr (.inr (.inr (.inr ⟨A, ⟨Δ, h hΔ, hs⟩, ⟨Θ, h hΘ, ht⟩⟩)))

private lemma splice {u v : List Sequent} (hu : IsDerivation u) (hv : IsDerivation v) :
    IsDerivation (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons Γ u ih =>
    rw [IsDerivation] at hu
    rw [List.cons_append, IsDerivation]
    exact ⟨ih hu.1, weakenPrev (fun _ ha => List.mem_append_left _ ha) hu.2⟩

private lemma expand (hid : H2) (d : ℕ) (π : List Sequent)
    (depth : ∀ Γ ∈ π, ∀ A ∈ Γ, A.depth ≤ d)
    (steps : ∀ u Γ v, π = u ++ Γ :: v →
      Inference v Γ ∨ ∃ A, A ∈ Γ ∧ A.neg ∈ Γ) :
    ∃ σ : List Sequent, σ.head? = π.head? ∧ π ⊆ σ ∧ IsDerivation σ ∧
      (∀ Γ ∈ σ, ∀ A ∈ Γ, A.depth ≤ d) ∧
      proofSize σ ≤ (π.map fun Γ => Γ.size + (Γ.size + 1)^3).sum := by
  induction π with
  | nil => exact ⟨[], rfl, fun _ h => h, by simp [IsDerivation], by simp, le_rfl⟩
  | cons Γ π ih =>
    obtain ⟨σ, _, sub, deriv, dep, cost⟩ := ih
      (fun Δ h => depth Δ (List.mem_cons_of_mem _ h))
      (fun u Δ v h => steps (Γ :: u) Δ v (by rw [h]; rfl))
    have hΓ := depth Γ (by simp)
    rw [List.map_cons, List.sum_cons]
    rcases steps [] Γ π rfl with inf | ⟨A, ha, hn⟩
    · refine ⟨Γ :: σ, rfl, List.cons_subset_cons _ sub, ?_, ?_, ?_⟩
      · rw [IsDerivation]
        exact ⟨deriv, weakenPrev sub inf⟩
      · simpa only [List.forall_mem_cons] using And.intro hΓ dep
      · simp only [proofSize, List.map_cons, List.sum_cons] at cost ⊢
        omega
    · obtain ⟨ρ, head, valid, small, budget⟩ := hid d Γ hΓ A ha hn
      cases ρ with
      | nil => simp at head
      | cons Δ ρ =>
        simp only [List.head?_cons, Option.some.injEq] at head
        subst Δ
        refine ⟨(Γ :: ρ) ++ σ, rfl, ?_, splice valid deriv, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact List.mem_append_right _ (sub hx)
        · intro x hx
          exact (List.mem_append.mp hx).elim (small x) (dep x)
        · simp only [proofSize, List.map_append, List.sum_append] at cost budget ⊢
          omega

/-- A derivation avoiding the exceptional positions defeats the defender
on every line. This induction uses no bound on the number of premises. -/
private lemma escape {m : ℕ} (B : Sequent → Finset (Fin m)) (i : Fin m)
    (W : Sequent → Prop) (forget : ∀ Γ Δ, W Γ → Δ ⊆ Γ → W Δ)
    (moves : ∀ Γ, W Γ → i ∉ B Γ →
      (∀ p, lit p true ∈ Γ → lit p false ∉ Γ) ∧
      (∀ l, conj l ∈ Γ → ∃ A ∈ l, W (A :: Γ)) ∧
      (∀ l, disj l ∈ Γ → ∀ A ∈ l, W (A :: Γ)) ∧
      (∀ A : Formula, W (A :: Γ) ∨ W (A.neg :: Γ)))
    (π : List Sequent) (deriv : IsDerivation π) (good : ∀ Γ ∈ π, i ∉ B Γ) :
    ∀ Γ ∈ π, ¬ W Γ := by
  induction π with
  | nil => simp
  | cons Γ π ih =>
    rw [IsDerivation] at deriv
    rw [List.forall_mem_cons] at good ⊢
    have tail := ih deriv.1 good.2
    refine ⟨fun hw => ?_, tail⟩
    obtain ⟨ax, andMove, orMove, cutMove⟩ := moves Γ hw good.1
    rcases deriv.2 with ⟨p, hp, hn⟩ | ⟨Δ, hΔ, sub⟩ | ⟨l, hl, all⟩ |
      ⟨l, hl, A, ha, Δ, hΔ, sub⟩ | ⟨A, ⟨Δ, hΔ, sub⟩, ⟨Θ, hΘ, sub'⟩⟩
    · exact ax p hp hn
    · exact tail Δ hΔ (forget _ _ hw sub)
    · obtain ⟨A, ha, w⟩ := andMove l hl
      obtain ⟨Δ, hΔ, sub⟩ := all A ha
      exact tail Δ hΔ (forget _ _ w sub)
    · exact tail Δ hΔ (forget _ _ (orMove l hl A ha) sub)
    · rcases cutMove A with w | w
      · exact tail Δ hΔ (forget _ _ w sub)
      · exact tail Θ hΘ (forget _ _ w sub')

private lemma charge {m : ℕ} (B : Sequent → Finset (Fin m)) (L : ℝ) (hL : 0 ≤ L)
    (π : List Sequent)
    (bound : ∀ Γ ∈ π, L * (B Γ).card ≤ (m : ℝ) * Γ.size) :
    ∃ U : Finset (Fin m), (∀ Γ ∈ π, B Γ ⊆ U) ∧
      L * U.card ≤ (m : ℝ) * proofSize π := by
  induction π with
  | nil => exact ⟨∅, by simp, by simp [proofSize]⟩
  | cons Γ π ih =>
    rw [List.forall_mem_cons] at bound
    obtain ⟨U, sub, hU⟩ := ih bound.2
    refine ⟨B Γ ∪ U, ?_, ?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨Finset.subset_union_left, fun Δ h => (sub Δ h).trans Finset.subset_union_right⟩
    · calc
        _ ≤ L * ((B Γ).card + (U.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hL
          exact_mod_cast Finset.card_union_le (B Γ) U
        _ = L * (B Γ).card + L * U.card := mul_add _ _ _
        _ ≤ (m : ℝ) * Γ.size + (m : ℝ) * proofSize π := add_le_add bound.1 hU
        _ = _ := by simp only [proofSize, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]

theorem main : H1 → H2 → type_of% @OMA.S_opg_f_d_versus_f_d_1.main := by
  rintro ⟨k, family⟩ hid
  refine ⟨k, fun d hd => ?_⟩
  obtain ⟨c, ε, hε, witnesses⟩ := family d hd
  choose T taut depth grows upper game using witnesses
  refine ⟨T, taut, depth, grows, ⟨c, Filter.Eventually.of_forall ?_⟩,
    ⟨ε, hε, Filter.Eventually.of_forall ?_⟩⟩
  · intro n
    obtain ⟨π, head, dep, steps, cost⟩ := upper n
    obtain ⟨σ, hs, _, deriv, small, size⟩ := expand hid (d + 1) π dep steps
    exact ⟨σ, ⟨hs.trans head, deriv, small⟩, (Nat.cast_le.mpr size).trans cost⟩
  · rintro n π ⟨head, deriv, dep⟩
    obtain ⟨m, hm, B, W, freq, games⟩ := game n
    let L := (2 : ℝ) ^ (((T n).size : ℝ) ^ ε)
    obtain ⟨U, sub, budget⟩ := charge B L (by unfold L; positivity) π
      (fun Γ h => freq Γ (dep Γ h))
    have hu : U = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra miss
      obtain ⟨start, forget, moves⟩ := games i
      have good : ∀ Γ ∈ π, i ∉ B Γ := fun Γ h hi => miss (sub Γ h hi)
      exact escape B i (W i) forget moves π deriv good [T n]
        (List.mem_of_mem_head? (by simp [head])) start
    rw [hu, Finset.card_univ, Fintype.card_fin, mul_comm L] at budget
    exact le_of_mul_le_mul_left budget (by exact_mod_cast hm : (0 : ℝ) < m)

end OMA.R_opg_f_d_versus_f_d_1_R2
