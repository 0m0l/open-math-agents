import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1

/-!
For four upper factors, completing the square eliminates the upper variable.
We drop the restriction that the square root itself be a quadratic value.
For even lower degree this gives a polynomial square-gap problem (expand the
square root at infinity through its constant term). Odd degree leaves a
hyperelliptic equation. For larger upper degrees we ask only about the
intersection of the two value sets. Each value bounds both starting points.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1



/-- Even degree square obstruction. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d), (x + i)) + 1 = z^2}.Finite

/-- Odd degree square obstruction. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d+1), (x + i)) + 1 = z^2}.Finite

/-- Common values of longer products. -/
def H3 : Prop :=
  ∀ k l : ℕ, 5 ≤ l → l < k → (Set.range (fun x : ℕ => ∏ i ∈ Finset.Icc 1 k, (x + i)) ∩ Set.range (fun x : ℕ => ∏ i ∈ Finset.Icc 1 l, (x + i))).Finite

lemma four (y : ℕ) : (∏ i ∈ Finset.Icc 1 4, (y + i)) + 1 = (y^2 + 5*y + 5)^2 := by
  have h : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  simp [h]
  <;> ring

lemma bound (k x : ℕ) (hk : 1 ≤ k) : x ≤ (∏ i ∈ Finset.Icc 1 k, (x + i)) := by
  have hm : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have hd : x + 1 ∣ (∏ i ∈ Finset.Icc 1 k, (x + i)) :=
    Finset.dvd_prod_of_mem (fun i : ℕ => x + i) hm
  have hp : 0 < (∏ i ∈ Finset.Icc 1 k, (x + i)) := by
    apply Finset.prod_pos
    intro i hi
    have := (Finset.mem_Icc.mp hi).1
    omega
  exact le_trans (Nat.le_succ x) (Nat.le_of_dvd hp hd)

theorem main : H1 → H2 → H3 → OMA.R_Erdos388_erdos_388_R1_H1_R1.H2 := by
  intro he ho hc k l hk hl hlt
  obtain ⟨s, hs, cover⟩ : ∃ s : Set ℕ, s.Finite ∧
      ∀ x y : ℕ, (∏ i ∈ Finset.Icc 1 k, (x + i)) = (∏ i ∈ Finset.Icc 1 l, (y + i)) → (∏ i ∈ Finset.Icc 1 k, (x + i)) ∈ s := by
    by_cases h : l = 4
    · subst l
      have hf : {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 k, (x + i)) + 1 = z^2}.Finite := by
        rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with h | h
        · rw [h]
          exact he (k/2) (by omega)
        · rw [h]
          exact ho (k/2) (by omega)
      refine ⟨_, hf.image (fun x : ℕ => ∏ i ∈ Finset.Icc 1 k, (x + i)), ?_⟩
      intro x y e
      exact ⟨x, ⟨_, (congrArg (· + 1) e).trans (four y)⟩, rfl⟩
    · refine ⟨_, hc k l (by omega) hlt, ?_⟩
      intro x y e
      exact ⟨⟨x, rfl⟩, ⟨y, e.symm⟩⟩
  have boxes : (⋃ n ∈ s, Set.Iic n ×ˢ Set.Iic n).Finite :=
    hs.biUnion fun n _ => (Set.finite_Iic n).prod (Set.finite_Iic n)
  apply boxes.subset
  rintro ⟨x, y⟩ ⟨_, e⟩
  change (∏ i ∈ Finset.Icc 1 k, (x + i)) = (∏ i ∈ Finset.Icc 1 l, (y + i)) at e
  exact Set.mem_iUnion₂.mpr ⟨(∏ i ∈ Finset.Icc 1 k, (x + i)), cover x y e,
    bound k x (by omega), (bound l y (by omega)).trans e.ge⟩

end OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1
