import OMAStatements.S_mo_66311

/-! Credit: @bigdegenenergy. The quadratic case is separated from the range `k ≥ 3`.
The two lower degrees are discharged in the combination proof. -/

namespace OMA.R_mo_66311_R2

open OMA.S_mo_66311 (schurCharacter symmetricPowerCharacter)

def H1 : Prop :=
  IsLeast {n : ℕ | LinearIndependent ℂ
    (fun (shape : Nat.Partition 2) (σ : Equiv.Perm (Fin n)) =>
      (schurCharacter shape σ : ℂ))} 2 ∧
  IsLeast {n : ℕ | LinearIndependent ℂ
    (fun (shape : Σ d : Fin 3, Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
      (schurCharacter shape.2 σ : ℂ))} 4

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape σ : ℂ))} k ∧
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape.2 σ : ℂ))} (2 * k)

section ElementaryDegrees

private theorem degreeZero {n : ℕ} (p : Nat.Partition 0) (σ : Equiv.Perm (Fin n)) :
    schurCharacter p σ = 1 := by
  unfold schurCharacter
  rw [Nat.Partition.partition_zero_parts, Multiset.sort_zero]
  exact Matrix.det_fin_zero

private theorem degreeOne {n : ℕ} (p : Nat.Partition 1) (σ : Equiv.Perm (Fin n)) :
    schurCharacter p σ = ((Finset.univ.filter fun x : Fin n => σ x = x).card : ℤ) := by
  unfold schurCharacter
  rw [Nat.Partition.partition_one_parts, Multiset.sort_singleton]
  rw [Matrix.det_fin_one]
  change symmetricPowerCharacter σ 1 = _
  unfold symmetricPowerCharacter
  rw [if_neg (by decide : ¬ (1 : ℤ) < 0)]
  congr 1
  symm
  change (Finset.univ.filter fun x : Fin n => σ x = x).card =
    (Finset.univ.filter fun s : Sym (Fin n) 1 => Sym.map σ s = s).card
  have mapOne (a : Fin n) : Sym.map σ (Sym.oneEquiv a) = Sym.oneEquiv (σ a) := by
    apply Subtype.ext
    simp [Sym.oneEquiv_apply]
  refine Finset.card_bij (fun a _ => Sym.oneEquiv a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [mapOne, ha]
  · intro a _ b _ h
    exact Sym.oneEquiv.injective h
  · intro b hb
    obtain ⟨a, rfl⟩ := Sym.oneEquiv.surjective b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [mapOne] at hb
    refine ⟨a, ?_, rfl⟩
    simpa using Sym.oneEquiv.injective hb

private theorem degreeOneId {n : ℕ} (p : Nat.Partition 1) :
    schurCharacter p (Equiv.refl (Fin n)) = n := by
  rw [degreeOne]
  simp

private theorem degreeOneSwap (p : Nat.Partition 1) :
    schurCharacter p (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [degreeOne]
  have h : (Finset.univ.filter fun x : Fin 2 => Equiv.swap (0 : Fin 2) 1 x = x) = ∅ := by
    ext x
    fin_cases x <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [h]
  rfl

private theorem zeroIndependent (ι : Type) [Unique ι]
    (f : ι → Nat.Partition 0) :
    LinearIndependent ℂ (fun (i : ι) (σ : Equiv.Perm (Fin 0)) =>
      (schurCharacter (f i) σ : ℂ)) := by
  rw [linearIndependent_unique_iff]
  intro h
  have he := congrFun h (Equiv.refl (Fin 0))
  simpa [degreeZero] using he

private theorem atZero :
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Nat.Partition 0) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape σ : ℂ))} 0 ∧
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Σ d : Fin (0 + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape.2 σ : ℂ))} (2 * 0) := by
  constructor
  · exact ⟨zeroIndependent _ id, fun _ _ => Nat.zero_le _⟩
  · let u : Unique (Σ d : Fin 1, Nat.Partition (d : ℕ)) :=
      ⟨⟨⟨0, default⟩⟩, fun ⟨d, p⟩ => by
        have hd : d = 0 := Subsingleton.elim _ _
        subst d
        have hp : p = (default : Nat.Partition 0) :=
          Subsingleton.elim (α := Nat.Partition 0) _ _
        subst p
        rfl⟩
    refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    change LinearIndependent ℂ (fun (s : Σ d : Fin 1, Nat.Partition (d : ℕ))
      (σ : Equiv.Perm (Fin 0)) => (schurCharacter s.2 σ : ℂ))
    rw [linearIndependent_unique_iff]
    intro h
    have he := congrFun h (Equiv.refl (Fin 0))
    change (schurCharacter (default : Nat.Partition 0) (Equiv.refl (Fin 0)) : ℂ) = 0 at he
    simp [degreeZero] at he

private theorem boundedOneIndependent :
    LinearIndependent ℂ (fun (shape : Σ d : Fin 2, Nat.Partition (d : ℕ))
      (σ : Equiv.Perm (Fin 2)) => (schurCharacter shape.2 σ : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have eval (σ : Equiv.Perm (Fin 2)) :
      g ⟨0, default⟩ + g ⟨1, default⟩ * (schurCharacter (default : Nat.Partition 1) σ : ℂ) = 0 := by
    have he := congrFun hg σ
    simpa [Fintype.sum_sigma, Fin.sum_univ_two, degreeZero] using he
  have h0 : g ⟨0, default⟩ = 0 := by
    simpa [degreeOneSwap] using eval (Equiv.swap (0 : Fin 2) 1)
  have h1 : g ⟨1, default⟩ = 0 := by
    have he := eval (Equiv.refl (Fin 2))
    norm_num [h0, degreeOneId] at he
    exact he
  obtain ⟨d, p⟩ := i
  fin_cases d
  · have hp : p = default := Subsingleton.elim (α := Nat.Partition 0) _ _
    subst p
    exact h0
  · have hp : p = default := Subsingleton.elim (α := Nat.Partition 1) _ _
    subst p
    exact h1

private theorem atOne :
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Nat.Partition 1) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape σ : ℂ))} 1 ∧
    IsLeast {n : ℕ | LinearIndependent ℂ
      (fun (shape : Σ d : Fin (1 + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
        (schurCharacter shape.2 σ : ℂ))} (2 * 1) := by
  constructor
  · refine ⟨?_, ?_⟩
    · rw [Set.mem_setOf_eq, linearIndependent_unique_iff]
      intro h
      have he := congrFun h (Equiv.refl (Fin 1))
      simpa [degreeOneId] using he
    · intro n hn
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      exact (hn.ne_zero default) (by
        funext σ
        have hs : σ = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        subst σ
        simp [degreeOneId])
  · refine ⟨boundedOneIndependent, ?_⟩
    intro n hn
    by_contra! h
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact (hn.ne_zero ⟨1, default⟩) (by
        funext σ
        have hs : σ = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        subst σ
        simp [degreeOneId])
    · have hh := hn.injective (a₁ := ⟨0, default⟩) (a₂ := ⟨1, default⟩) (by
        funext σ
        have hs : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
        subst σ
        simp [degreeZero, degreeOneId])
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Sigma.fst hh)

end ElementaryDegrees

theorem main : H1 → H2 → type_of% @OMA.S_mo_66311.main := by
  intro hquad hlarge k
  rcases k with _ | _ | _ | k
  · exact atZero
  · exact atOne
  · exact hquad
  · exact hlarge _ (by omega)

end OMA.R_mo_66311_R2
