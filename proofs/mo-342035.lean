import OMAStatements.S_mo_342035
import Mathlib

theorem OMA.L342035.gen (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset G, 2 ^ S.card ≤ Nat.card G ∧ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  have main : ∀ n : ℕ, ∀ S : Finset G,
      Nat.card G - Nat.card (Subgroup.closure (S : Set G)) ≤ n →
      2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) →
      ∃ T : Finset G, 2 ^ T.card ≤ Nat.card G ∧ Subgroup.closure (T : Set G) = ⊤ := by
    intro n
    induction n with
    | zero =>
      intro S h1 h2
      have hle : Nat.card (Subgroup.closure (S : Set G)) ≤ Nat.card G :=
        Subgroup.card_le_card_group _
      have heq : Subgroup.closure (S : Set G) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by omega)
      exact ⟨S, h2.trans hle, heq⟩
    | succ n ih =>
      intro S h1 h2
      by_cases htop : Subgroup.closure (S : Set G) = ⊤
      · exact ⟨S, h2.trans (Subgroup.card_le_card_group _), htop⟩
      obtain ⟨g, hg⟩ : ∃ g, g ∉ Subgroup.closure (S : Set G) := by
        by_contra hc
        push Not at hc
        exact htop (eq_top_iff.2 fun g _ => hc g)
      have hgS : g ∉ S := fun h => hg (Subgroup.subset_closure h)
      set K := Subgroup.closure (S : Set G)
      set K' := Subgroup.closure ((insert g S : Finset G) : Set G)
      have hKK : K ≤ K' := Subgroup.closure_mono (by simp [Set.subset_insert])
      have hgK' : g ∈ K' := Subgroup.subset_closure (by simp)
      have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hKK
      have hpos : 0 < Nat.card K := Nat.card_pos
      have hlt : Nat.card K ≠ Nat.card K' := by
        intro he
        have := Subgroup.eq_of_le_of_card_ge hKK he.symm.le
        rw [← this] at hgK'
        exact hg hgK'
      obtain ⟨c, hc⟩ := hdvd
      have hc2 : 2 ≤ c := by
        rcases c with _ | _ | c
        · simp at hc
          have : 0 < Nat.card K' := Nat.card_pos
          omega
        · simp at hc
          exact absurd hc.symm hlt
        · omega
      have hK'le : Nat.card K' ≤ Nat.card G := Subgroup.card_le_card_group _
      apply ih (insert g S)
      · have : Nat.card K + 1 ≤ Nat.card K' := by nlinarith
        show Nat.card G - Nat.card K' ≤ n
        omega
      · rw [Finset.card_insert_of_notMem hgS, pow_succ]
        calc 2 ^ S.card * 2 ≤ Nat.card K * 2 := Nat.mul_le_mul_right _ h2
          _ ≤ Nat.card K * c := Nat.mul_le_mul_left _ hc2
          _ = Nat.card K' := hc.symm
  exact main (Nat.card G) ∅ (by omega) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  obtain ⟨S, hS, hcl⟩ := OMA.L342035.gen G
  refine ⟨S, Nat.le_log_of_pow_le (by norm_num) hS, fun f => ⟨fun hf => ?_, fun ⟨h1, hS'⟩ => ?_⟩⟩
  · refine ⟨?_, fun x s _ => hf x s⟩
    have := hf 1 1
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  · have P : ∀ g : G, ∀ x, f (x * g) = f x * f g := by
      intro g
      have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hcl]; trivial
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact fun x => hS' x s hs
      | one => intro x; rw [mul_one, h1, mul_one]
      | mul a b _ _ ha hb =>
        intro x
        rw [← mul_assoc, hb, ha, hb a, mul_assoc]
      | inv a _ ha =>
        intro x
        have e1 := ha (x * a⁻¹)
        rw [inv_mul_cancel_right] at e1
        have e2 := ha a⁻¹
        rw [inv_mul_cancel, h1] at e2
        rw [eq_mul_inv_iff_mul_eq.2 e1.symm, eq_inv_of_mul_eq_one_left e2.symm]
    exact fun x y => P y x
