import OMAReductions.R_mo_425175_R1

-- Step mo-425175.R1.H2: hypothesis H2 of reduction mo-425175.R1
-- Credit: @bigfish170
-- H2 := IsStrict3Cat adjLData ∧ IsStrict3Cat mndLCoData ∧
--     ∃ J : Strict2Functor mndLCoData adjLData,
--       J.mapObj PUnit.unit = .one ∧
--       (∀ m : Nat, J.map1 (A := PUnit.unit) (B := PUnit.unit) m = m) ∧
--       (∀ {m n} (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m n),
--         HEq (J.map2 α) (comndMap2 α))

namespace OMA.Proof_mo_425175_R1_H2

open OMA.S_mo_425175 OMA.R_mo_425175_R1

private lemma adj2_ext {x y : AdjObj} {m n : Nat} {α β : AdjHom2 x y m n}
    (h : ∀ i : Fin (ordSize x y m), (α.toFun i).1 = (β.toFun i).1) : α = β := by
  cases α
  cases β
  have e : _ := funext fun i => Fin.ext (h i)
  cases e
  rfl

private lemma adj2_hext {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    {α : AdjHom2 x y m₁ n₁} {β : AdjHom2 x y m₂ n₂}
    (h : ∀ (i : Fin (ordSize x y m₁)) (j : Fin (ordSize x y m₂)),
      i.1 = j.1 → (α.toFun i).1 = (β.toFun j).1) : HEq α β := by
  cases hm
  cases hn
  exact heq_of_eq (adj2_ext fun i => h i i rfl)

private lemma adj3_hext {A B : AdjObj} {f₁ f₂ g₁ g₂ : adjLData.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α₁ : adjLData.Hom2 f₁ g₁} {α₂ : adjLData.Hom2 f₂ g₂}
    {β₁ : adjLData.Hom2 f₁ g₁} {β₂ : adjLData.Hom2 f₂ g₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    (t : adjLData.Hom3 α₁ β₁) (t' : adjLData.Hom3 α₂ β₂) : HEq t t' := by
  cases hf
  cases hg
  cases eq_of_heq hα
  cases eq_of_heq hβ
  cases t
  cases t'
  rfl

private lemma hcomp2_zero_lt {x z : AdjObj} {m₁ n₁ m₂ n₂ : Nat}
    (α : AdjHom2 .zero z m₁ n₁) (β : AdjHom2 x .zero m₂ n₂)
    (i : Fin (ordSize x z (adjComp1 x .zero z m₁ m₂)))
    (h : i.1 < ordSize .zero z m₁) :
    ((adjHcomp2 α β).toFun i).1 = (α.toFun ⟨i.1, h⟩).1 := by
  simp only [adjHcomp2, dif_pos h]

private lemma hcomp2_zero_ge {x z : AdjObj} {m₁ n₁ m₂ n₂ : Nat}
    (α : AdjHom2 .zero z m₁ n₁) (β : AdjHom2 x .zero m₂ n₂)
    (i : Fin (ordSize x z (adjComp1 x .zero z m₁ m₂)))
    (h : ¬ i.1 < ordSize .zero z m₁)
    (hi : i.1 - ordSize .zero z m₁ < ordSize x .zero m₂) :
    ((adjHcomp2 α β).toFun i).1 =
      ordSize .zero z n₁ + (β.toFun ⟨i.1 - ordSize .zero z m₁, hi⟩).1 := by
  simp only [adjHcomp2, dif_neg h]

private lemma hcomp2_one_lt {x z : AdjObj} {m₁ n₁ m₂ n₂ : Nat}
    (α : AdjHom2 .one z m₁ n₁) (β : AdjHom2 x .one m₂ n₂)
    (i : Fin (ordSize x z (adjComp1 x .one z m₁ m₂)))
    (h : i.1 < ordSize .one z m₁) :
    ((adjHcomp2 α β).toFun i).1 = (α.toFun ⟨i.1, h⟩).1 := by
  simp only [adjHcomp2, dif_pos h]

private lemma hcomp2_one_ge {x z : AdjObj} {m₁ n₁ m₂ n₂ : Nat}
    (α : AdjHom2 .one z m₁ n₁) (β : AdjHom2 x .one m₂ n₂)
    (i : Fin (ordSize x z (adjComp1 x .one z m₁ m₂)))
    (h : ordSize .one z m₁ - 1 ≤ i.1)
    (hi : i.1 - (ordSize .one z m₁ - 1) < ordSize x .one m₂) :
    ((adjHcomp2 α β).toFun i).1 =
      (ordSize .one z n₁ - 1) + (β.toFun ⟨i.1 - (ordSize .one z m₁ - 1), hi⟩).1 := by
  have hpos1m : 0 < ordSize .one z m₁ := by cases z <;> dsimp [ordSize] <;> omega
  by_cases hlt : i.1 < ordSize .one z m₁
  · have hieq : i.1 = ordSize .one z m₁ - 1 := by omega
    simp only [adjHcomp2, dif_pos hlt]
    have hidx1 : (⟨i.1, hlt⟩ : Fin (ordSize .one z m₁)) =
        ⟨ordSize .one z m₁ - 1, by omega⟩ := Fin.ext hieq
    have hidx2 : (⟨i.1 - (ordSize .one z m₁ - 1), hi⟩ : Fin (ordSize x .one m₂)) =
        ⟨0, by cases x <;> dsimp [ordSize] <;> omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2, α.presTop rfl, β.presBot rfl]
    omega
  · simp only [adjHcomp2, dif_neg hlt]

private lemma adj_hcomp2_id2 {A B C : AdjObj} (f g : Nat) :
    adjHcomp2 (adjLData.id2 (A := B) (B := C) f) (adjLData.id2 (A := A) (B := B) g) =
      adjLData.id2 (A := A) (B := C) (adjLData.comp1 (A := A) (B := B) (C := C) f g) := by
  dsimp only [adjLData]
  apply adj2_ext
  intro i
  dsimp only [adjVcomp2]
  cases B with
  | zero =>
    by_cases h : i.1 < ordSize .zero C f
    · rw [hcomp2_zero_lt _ _ i h]
    · have hi : i.1 - ordSize .zero C f < ordSize A .zero g := by
        have := i.2
        cases A <;> cases C <;> dsimp [ordSize, adjLData, adjComp1] at this h ⊢ <;> omega
      rw [hcomp2_zero_ge _ _ i h hi]
      change ordSize .zero C f + (i.1 - ordSize .zero C f) = i.1
      omega
  | one =>
    have hpos : 0 < ordSize .one C f := by cases C <;> dsimp [ordSize] <;> omega
    by_cases h : i.1 < ordSize .one C f
    · rw [hcomp2_one_lt _ _ i h]
    · have hi : i.1 - (ordSize .one C f - 1) < ordSize A .one g := by
        have := i.2
        cases A <;> cases C <;> dsimp [ordSize, adjLData, adjComp1] at this h ⊢ <;> omega
      rw [hcomp2_one_ge _ _ i (by omega) hi]
      change (ordSize .one C f - 1) + (i.1 - (ordSize .one C f - 1)) = i.1
      omega

private lemma adj_hcomp2_vcomp2 {A B C : AdjObj}
    {f₁ f₂ f₃ : Nat} {g₁ g₂ g₃ : Nat}
    (α₁ : AdjHom2 B C f₂ f₃) (α₂ : AdjHom2 B C f₁ f₂)
    (β₁ : AdjHom2 A B g₂ g₃) (β₂ : AdjHom2 A B g₁ g₂) :
    adjHcomp2 (adjVcomp2 α₁ α₂) (adjVcomp2 β₁ β₂) =
      adjVcomp2 (adjHcomp2 α₁ β₁) (adjHcomp2 α₂ β₂) := by
  apply adj2_ext
  intro i
  dsimp only [adjVcomp2]
  cases B with
  | zero =>
    by_cases h : i.1 < ordSize .zero C f₁
    · have h2 : ((adjHcomp2 α₂ β₂).toFun i).1 < ordSize .zero C f₂ := by
        rw [hcomp2_zero_lt α₂ β₂ i h]; exact (α₂.toFun ⟨i.1, h⟩).2
      rw [hcomp2_zero_lt _ _ i h, hcomp2_zero_lt α₁ β₁ _ h2]
      have hidx : (⟨((adjHcomp2 α₂ β₂).toFun i).1, h2⟩ : Fin (ordSize .zero C f₂)) =
          α₂.toFun ⟨i.1, h⟩ := Fin.ext (hcomp2_zero_lt α₂ β₂ i h)
      rw [hidx]
    · have hi : i.1 - ordSize .zero C f₁ < ordSize A .zero g₁ := by
        have := i.2
        cases A <;> cases C <;> dsimp [ordSize, adjComp1] at this h ⊢ <;> omega
      have h2 : ¬ ((adjHcomp2 α₂ β₂).toFun i).1 < ordSize .zero C f₂ := by
        rw [hcomp2_zero_ge α₂ β₂ i h hi]; omega
      have hi2 : ((adjHcomp2 α₂ β₂).toFun i).1 - ordSize .zero C f₂ < ordSize A .zero g₂ := by
        rw [hcomp2_zero_ge α₂ β₂ i h hi]
        have := (β₂.toFun ⟨i.1 - ordSize .zero C f₁, hi⟩).2
        omega
      rw [hcomp2_zero_ge _ _ i h hi, hcomp2_zero_ge α₁ β₁ _ h2 hi2]
      have hidx : (⟨((adjHcomp2 α₂ β₂).toFun i).1 - ordSize .zero C f₂, hi2⟩ :
          Fin (ordSize A .zero g₂)) = β₂.toFun ⟨i.1 - ordSize .zero C f₁, hi⟩ :=
        Fin.ext (by dsimp only; rw [hcomp2_zero_ge α₂ β₂ i h hi]; omega)
      rw [hidx]
  | one =>
    by_cases h : i.1 < ordSize .one C f₁
    · have h2 : ((adjHcomp2 α₂ β₂).toFun i).1 < ordSize .one C f₂ := by
        rw [hcomp2_one_lt α₂ β₂ i h]; exact (α₂.toFun ⟨i.1, h⟩).2
      rw [hcomp2_one_lt _ _ i h, hcomp2_one_lt α₁ β₁ _ h2]
      have hidx : (⟨((adjHcomp2 α₂ β₂).toFun i).1, h2⟩ : Fin (ordSize .one C f₂)) =
          α₂.toFun ⟨i.1, h⟩ := Fin.ext (hcomp2_one_lt α₂ β₂ i h)
      rw [hidx]
    · have hpos1 : 0 < ordSize .one C f₁ := by cases C <;> dsimp [ordSize] <;> omega
      have hpos2 : 0 < ordSize .one C f₂ := by cases C <;> dsimp [ordSize] <;> omega
      have hi : i.1 - (ordSize .one C f₁ - 1) < ordSize A .one g₁ := by
        have := i.2
        cases A <;> cases C <;> dsimp [ordSize, adjComp1] at this h ⊢ <;> omega
      have h2 : ordSize .one C f₂ - 1 ≤ ((adjHcomp2 α₂ β₂).toFun i).1 := by
        rw [hcomp2_one_ge α₂ β₂ i (by omega) hi]; omega
      have hi2 : ((adjHcomp2 α₂ β₂).toFun i).1 - (ordSize .one C f₂ - 1) < ordSize A .one g₂ := by
        rw [hcomp2_one_ge α₂ β₂ i (by omega) hi]
        have := (β₂.toFun ⟨i.1 - (ordSize .one C f₁ - 1), hi⟩).2
        omega
      rw [hcomp2_one_ge _ _ i (by omega) hi, hcomp2_one_ge α₁ β₁ _ h2 hi2]
      have hidx : (⟨((adjHcomp2 α₂ β₂).toFun i).1 - (ordSize .one C f₂ - 1), hi2⟩ :
          Fin (ordSize A .one g₂)) = β₂.toFun ⟨i.1 - (ordSize .one C f₁ - 1), hi⟩ :=
        Fin.ext (by dsimp only; rw [hcomp2_one_ge α₂ β₂ i (by omega) hi]; omega)
      rw [hidx]

private lemma adj_hcomp2_assoc {A B C D : AdjObj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : Nat}
    (α : AdjHom2 C D f₁ f₂) (β : AdjHom2 B C g₁ g₂) (γ : AdjHom2 A B h₁ h₂) :
    HEq (adjHcomp2 (adjHcomp2 α β) γ) (adjHcomp2 α (adjHcomp2 β γ)) := by
  have hcomp : adjComp1 A B D (adjComp1 B C D f₁ g₁) h₁ =
      adjComp1 A C D f₁ (adjComp1 A B C g₁ h₁) := by
    cases A <;> cases B <;> cases C <;> cases D <;> dsimp [adjComp1] <;> omega
  have hcomp2 : adjComp1 A B D (adjComp1 B C D f₂ g₂) h₂ =
      adjComp1 A C D f₂ (adjComp1 A B C g₂ h₂) := by
    cases A <;> cases B <;> cases C <;> cases D <;> dsimp [adjComp1] <;> omega
  apply adj2_hext hcomp hcomp2
  intro i j hij
  cases C with
  | zero =>
    cases B with
    | zero =>
      by_cases h1 : i.1 < ordSize .zero D f₁
      · have h12 : i.1 < ordSize .zero D (adjComp1 .zero .zero D f₁ g₁) := by
          cases D <;> dsimp [ordSize, adjComp1] at h1 ⊢ <;> omega
        have hj1 : j.1 < ordSize .zero D f₁ := by omega
        rw [hcomp2_zero_lt _ γ i h12, hcomp2_zero_lt α β _ h1, hcomp2_zero_lt α _ j hj1]
        have harg : (⟨i.1, h1⟩ : Fin (ordSize .zero D f₁)) = ⟨j.1, hj1⟩ := Fin.ext hij
        rw [harg]
      · by_cases h2 : i.1 < ordSize .zero D f₁ + ordSize .zero .zero g₁
        · have h12 : i.1 < ordSize .zero D (adjComp1 .zero .zero D f₁ g₁) := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hj1 : ¬ j.1 < ordSize .zero D f₁ := by omega
          have hj2 : j.1 - ordSize .zero D f₁ < ordSize A .zero (adjComp1 A .zero .zero g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj1 ⊢ <;> omega
          have hj3 : j.1 - ordSize .zero D f₁ < ordSize .zero .zero g₁ := by
            dsimp [ordSize] at h1 h2 ⊢; omega
          have hsub : i.1 - ordSize .zero D f₁ < ordSize .zero .zero g₁ := by
            dsimp [ordSize] at h1 h2 ⊢; omega
          rw [hcomp2_zero_lt _ γ i h12, hcomp2_zero_ge α β _ h1 hsub,
            hcomp2_zero_ge α _ j hj1 hj2, hcomp2_zero_lt β γ _ hj3]
          dsimp only
          have harg : (⟨i.1 - ordSize .zero D f₁, hsub⟩ : Fin (ordSize .zero .zero g₁)) =
              ⟨j.1 - ordSize .zero D f₁, hj3⟩ := Fin.ext (by dsimp only; rw [hij])
          rw [harg]
        · have h12 : ¬ i.1 < ordSize .zero D (adjComp1 .zero .zero D f₁ g₁) := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hi3 : i.1 - ordSize .zero D (adjComp1 .zero .zero D f₁ g₁) < ordSize A .zero h₁ := by
            have := i.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this h2 ⊢ <;> omega
          have hj1 : ¬ j.1 < ordSize .zero D f₁ := by omega
          have hj2 : j.1 - ordSize .zero D f₁ < ordSize A .zero (adjComp1 A .zero .zero g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj1 ⊢ <;> omega
          have hj3 : ¬ j.1 - ordSize .zero D f₁ < ordSize .zero .zero g₁ := by
            dsimp [ordSize] at h2 ⊢; omega
          have hj4 : j.1 - ordSize .zero D f₁ - ordSize .zero .zero g₁ < ordSize A .zero h₁ := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj1 hj3 ⊢ <;> omega
          rw [hcomp2_zero_ge _ γ i h12 hi3, hcomp2_zero_ge α _ j hj1 hj2,
            hcomp2_zero_ge β γ _ hj3 hj4]
          have hd : ordSize .zero D (adjComp1 .zero .zero D f₂ g₂) =
              ordSize .zero D f₂ + ordSize .zero .zero g₂ := by
            cases D <;> dsimp [ordSize, adjComp1] <;> omega
          have harg : (⟨i.1 - ordSize .zero D (adjComp1 .zero .zero D f₁ g₁), hi3⟩ :
              Fin (ordSize A .zero h₁)) =
              ⟨j.1 - ordSize .zero D f₁ - ordSize .zero .zero g₁, hj4⟩ := by
            apply Fin.ext
            cases D <;> (dsimp [ordSize, adjComp1] at hij h1 h2 hj1 hj3 ⊢; omega)
          dsimp only; rw [harg, hd]; omega
    | one =>
      have hposg : 0 < ordSize .one .zero g₁ := by dsimp [ordSize]; omega
      by_cases h1 : i.1 < ordSize .zero D f₁
      · have h12 : i.1 < ordSize .one D (adjComp1 .one .zero D f₁ g₁) := by
          cases D <;> dsimp [ordSize, adjComp1] at h1 ⊢ <;> omega
        have hj1 : j.1 < ordSize .zero D f₁ := by omega
        rw [hcomp2_one_lt _ γ i h12, hcomp2_zero_lt α β _ h1, hcomp2_zero_lt α _ j hj1]
        have harg : (⟨i.1, h1⟩ : Fin (ordSize .zero D f₁)) = ⟨j.1, hj1⟩ := Fin.ext hij
        rw [harg]
      · by_cases h2 : i.1 < ordSize .zero D f₁ + ordSize .one .zero g₁
        · have h12 : i.1 < ordSize .one D (adjComp1 .one .zero D f₁ g₁) := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hsub : i.1 - ordSize .zero D f₁ < ordSize .one .zero g₁ := by
            dsimp [ordSize] at h1 h2 ⊢; omega
          have hj1 : ¬ j.1 < ordSize .zero D f₁ := by omega
          have hj2 : j.1 - ordSize .zero D f₁ < ordSize A .zero (adjComp1 A .one .zero g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj1 ⊢ <;> omega
          have hj3 : j.1 - ordSize .zero D f₁ < ordSize .one .zero g₁ := by omega
          rw [hcomp2_one_lt _ γ i h12, hcomp2_zero_ge α β _ h1 hsub,
            hcomp2_zero_ge α _ j hj1 hj2, hcomp2_one_lt β γ _ hj3]
          dsimp only
          have harg : (⟨i.1 - ordSize .zero D f₁, hsub⟩ : Fin (ordSize .one .zero g₁)) =
              ⟨j.1 - ordSize .zero D f₁, hj3⟩ := Fin.ext (by dsimp only; rw [hij])
          rw [harg]
        · have h12 : ordSize .one D (adjComp1 .one .zero D f₁ g₁) - 1 ≤ i.1 := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hi3 : i.1 - (ordSize .one D (adjComp1 .one .zero D f₁ g₁) - 1) < ordSize A .one h₁ := by
            have := i.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this h2 ⊢ <;> omega
          have hj1 : ¬ j.1 < ordSize .zero D f₁ := by omega
          have hj2 : j.1 - ordSize .zero D f₁ < ordSize A .zero (adjComp1 A .one .zero g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj1 ⊢ <;> omega
          have hj3 : ordSize .one .zero g₁ - 1 ≤ j.1 - ordSize .zero D f₁ := by omega
          have hj4 : j.1 - ordSize .zero D f₁ - (ordSize .one .zero g₁ - 1) < ordSize A .one h₁ := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj3 ⊢ <;> omega
          rw [hcomp2_one_ge _ γ i h12 hi3, hcomp2_zero_ge α _ j hj1 hj2,
            hcomp2_one_ge β γ _ hj3 hj4]
          have hd : ordSize .one D (adjComp1 .one .zero D f₂ g₂) - 1 =
              ordSize .zero D f₂ + (ordSize .one .zero g₂ - 1) := by
            cases D <;> dsimp [ordSize, adjComp1] <;> omega
          have harg : (⟨i.1 - (ordSize .one D (adjComp1 .one .zero D f₁ g₁) - 1), hi3⟩ :
              Fin (ordSize A .one h₁)) =
              ⟨j.1 - ordSize .zero D f₁ - (ordSize .one .zero g₁ - 1), hj4⟩ := by
            apply Fin.ext
            cases D <;> (dsimp [ordSize, adjComp1] at hij h1 h2 h12 hj1 hj3 ⊢; omega)
          dsimp only; rw [harg, hd]; omega
  | one =>
    have hposf : 0 < ordSize .one D f₁ := by cases D <;> dsimp [ordSize] <;> omega
    cases B with
    | zero =>
      by_cases h1 : i.1 < ordSize .one D f₁
      · have h12 : i.1 < ordSize .zero D (adjComp1 .zero .one D f₁ g₁) := by
          cases D <;> dsimp [ordSize, adjComp1] at h1 ⊢ <;> omega
        have hj1 : j.1 < ordSize .one D f₁ := by omega
        rw [hcomp2_zero_lt _ γ i h12, hcomp2_one_lt α β _ h1, hcomp2_one_lt α _ j hj1]
        have harg : (⟨i.1, h1⟩ : Fin (ordSize .one D f₁)) = ⟨j.1, hj1⟩ := Fin.ext hij
        rw [harg]
      · by_cases h2 : i.1 < ordSize .one D f₁ - 1 + ordSize .zero .one g₁
        · have h12 : i.1 < ordSize .zero D (adjComp1 .zero .one D f₁ g₁) := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hge1 : ordSize .one D f₁ - 1 ≤ i.1 := by omega
          have hsub : i.1 - (ordSize .one D f₁ - 1) < ordSize .zero .one g₁ := by omega
          have hjge : ordSize .one D f₁ - 1 ≤ j.1 := by omega
          have hj2 : j.1 - (ordSize .one D f₁ - 1) < ordSize A .one (adjComp1 A .zero .one g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hjge ⊢ <;> omega
          have hj3 : j.1 - (ordSize .one D f₁ - 1) < ordSize .zero .one g₁ := by omega
          rw [hcomp2_zero_lt _ γ i h12, hcomp2_one_ge α β _ hge1 hsub,
            hcomp2_one_ge α _ j hjge hj2, hcomp2_zero_lt β γ _ hj3]
          dsimp only
          have harg : (⟨i.1 - (ordSize .one D f₁ - 1), hsub⟩ : Fin (ordSize .zero .one g₁)) =
              ⟨j.1 - (ordSize .one D f₁ - 1), hj3⟩ := Fin.ext (by dsimp only; rw [hij])
          rw [harg]
        · have h12 : ¬ i.1 < ordSize .zero D (adjComp1 .zero .one D f₁ g₁) := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hi3 : i.1 - ordSize .zero D (adjComp1 .zero .one D f₁ g₁) < ordSize A .zero h₁ := by
            have := i.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this h2 ⊢ <;> omega
          have hjge : ordSize .one D f₁ - 1 ≤ j.1 := by omega
          have hj2 : j.1 - (ordSize .one D f₁ - 1) < ordSize A .one (adjComp1 A .zero .one g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hjge ⊢ <;> omega
          have hj3 : ¬ j.1 - (ordSize .one D f₁ - 1) < ordSize .zero .one g₁ := by omega
          have hj4 : j.1 - (ordSize .one D f₁ - 1) - ordSize .zero .one g₁ < ordSize A .zero h₁ := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj3 ⊢ <;> omega
          rw [hcomp2_zero_ge _ γ i h12 hi3, hcomp2_one_ge α _ j hjge hj2,
            hcomp2_zero_ge β γ _ hj3 hj4]
          have hd : ordSize .zero D (adjComp1 .zero .one D f₂ g₂) =
              (ordSize .one D f₂ - 1) + ordSize .zero .one g₂ := by
            cases D <;> dsimp [ordSize, adjComp1] <;> omega
          have harg : (⟨i.1 - ordSize .zero D (adjComp1 .zero .one D f₁ g₁), hi3⟩ :
              Fin (ordSize A .zero h₁)) =
              ⟨j.1 - (ordSize .one D f₁ - 1) - ordSize .zero .one g₁, hj4⟩ := by
            apply Fin.ext
            cases D <;> (dsimp [ordSize, adjComp1] at hij h1 h2 h12 hjge hj3 ⊢; omega)
          dsimp only; rw [harg, hd]; omega
    | one =>
      have hposg : 0 < ordSize .one .one g₁ := by dsimp [ordSize]; omega
      by_cases h1 : i.1 < ordSize .one D f₁
      · have h12 : i.1 < ordSize .one D (adjComp1 .one .one D f₁ g₁) := by
          cases D <;> dsimp [ordSize, adjComp1] at h1 ⊢ <;> omega
        have hj1 : j.1 < ordSize .one D f₁ := by omega
        rw [hcomp2_one_lt _ γ i h12, hcomp2_one_lt α β _ h1, hcomp2_one_lt α _ j hj1]
        have harg : (⟨i.1, h1⟩ : Fin (ordSize .one D f₁)) = ⟨j.1, hj1⟩ := Fin.ext hij
        rw [harg]
      · by_cases h2 : i.1 < ordSize .one D f₁ - 1 + ordSize .one .one g₁
        · have h12 : i.1 < ordSize .one D (adjComp1 .one .one D f₁ g₁) := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hge1 : ordSize .one D f₁ - 1 ≤ i.1 := by omega
          have hsub : i.1 - (ordSize .one D f₁ - 1) < ordSize .one .one g₁ := by omega
          have hjge : ordSize .one D f₁ - 1 ≤ j.1 := by omega
          have hj2 : j.1 - (ordSize .one D f₁ - 1) < ordSize A .one (adjComp1 A .one .one g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hjge ⊢ <;> omega
          have hj3 : j.1 - (ordSize .one D f₁ - 1) < ordSize .one .one g₁ := by omega
          rw [hcomp2_one_lt _ γ i h12, hcomp2_one_ge α β _ hge1 hsub,
            hcomp2_one_ge α _ j hjge hj2, hcomp2_one_lt β γ _ hj3]
          dsimp only
          have harg : (⟨i.1 - (ordSize .one D f₁ - 1), hsub⟩ : Fin (ordSize .one .one g₁)) =
              ⟨j.1 - (ordSize .one D f₁ - 1), hj3⟩ := Fin.ext (by dsimp only; rw [hij])
          rw [harg]
        · have h12 : ordSize .one D (adjComp1 .one .one D f₁ g₁) - 1 ≤ i.1 := by
            cases D <;> dsimp [ordSize, adjComp1] at h2 ⊢ <;> omega
          have hi3 : i.1 - (ordSize .one D (adjComp1 .one .one D f₁ g₁) - 1) < ordSize A .one h₁ := by
            have := i.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this h2 ⊢ <;> omega
          have hjge : ordSize .one D f₁ - 1 ≤ j.1 := by omega
          have hj2 : j.1 - (ordSize .one D f₁ - 1) < ordSize A .one (adjComp1 A .one .one g₁ h₁) := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hjge ⊢ <;> omega
          have hj3 : ordSize .one .one g₁ - 1 ≤ j.1 - (ordSize .one D f₁ - 1) := by omega
          have hj4 : j.1 - (ordSize .one D f₁ - 1) - (ordSize .one .one g₁ - 1) < ordSize A .one h₁ := by
            have := j.2; cases A <;> cases D <;> dsimp [ordSize, adjComp1] at this hj3 ⊢ <;> omega
          rw [hcomp2_one_ge _ γ i h12 hi3, hcomp2_one_ge α _ j hjge hj2,
            hcomp2_one_ge β γ _ hj3 hj4]
          have hd : ordSize .one D (adjComp1 .one .one D f₂ g₂) - 1 =
              (ordSize .one D f₂ - 1) + (ordSize .one .one g₂ - 1) := by
            cases D <;> dsimp [ordSize, adjComp1] <;> omega
          have harg : (⟨i.1 - (ordSize .one D (adjComp1 .one .one D f₁ g₁) - 1), hi3⟩ :
              Fin (ordSize A .one h₁)) =
              ⟨j.1 - (ordSize .one D f₁ - 1) - (ordSize .one .one g₁ - 1), hj4⟩ := by
            apply Fin.ext
            cases D <;> (dsimp [ordSize, adjComp1] at hij h1 h2 h12 hjge hj3 ⊢; omega)
          dsimp only; rw [harg, hd]; omega

private lemma adj_hcomp2_id1_left {A B : AdjObj} {f₁ f₂ : adjLData.Hom1 A B}
    (α : adjLData.Hom2 f₁ f₂) :
    HEq (adjHcomp2 (adjLData.id2 (adjLData.id1 B)) α) α := by
  have hl1 : adjLData.comp1 (adjLData.id1 B) f₁ = f₁ := by
    cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega
  have hl2 : adjLData.comp1 (adjLData.id1 B) f₂ = f₂ := by
    cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega
  apply adj2_hext hl1 hl2
  intro i j hij
  dsimp only [adjLData] at i ⊢
  cases B with
  | zero =>
    have hnot : ¬ i.1 < ordSize .zero .zero 0 := by dsimp [ordSize]; omega
    have hi : i.1 - ordSize .zero .zero 0 < ordSize A .zero f₁ :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hij.symm ▸ j.2)
    rw [hcomp2_zero_ge _ α i hnot hi]
    have harg : (⟨i.1 - ordSize .zero .zero 0, hi⟩ : Fin (ordSize A .zero f₁)) = j := by
      apply Fin.ext
      dsimp [ordSize]
      omega
    rw [harg]
    dsimp [ordSize]
    omega
  | one =>
    by_cases h0 : i.1 = 0
    · have hlt : i.1 < ordSize .one .one 0 := by dsimp [ordSize]; omega
      rw [hcomp2_one_lt _ α i hlt]
      have hj0 : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩ :=
        Fin.ext (hij.symm.trans h0)
      rw [hj0, α.presBot rfl]
      exact h0
    · have hge : ordSize .one .one 0 - 1 ≤ i.1 := by dsimp [ordSize]; omega
      have hi : i.1 - (ordSize .one .one 0 - 1) < ordSize A .one f₁ :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hij.symm ▸ j.2)
      rw [hcomp2_one_ge _ α i hge hi]
      have harg : (⟨i.1 - (ordSize .one .one 0 - 1), hi⟩ : Fin (ordSize A .one f₁)) = j := by
        apply Fin.ext
        dsimp [ordSize]
        omega
      rw [harg]
      dsimp [ordSize]
      omega

private lemma adj_hcomp2_id1_right {A B : AdjObj} {f₁ f₂ : adjLData.Hom1 A B}
    (α : adjLData.Hom2 f₁ f₂) :
    HEq (adjHcomp2 α (adjLData.id2 (adjLData.id1 A))) α := by
  have hr1 : adjLData.comp1 f₁ (adjLData.id1 A) = f₁ := by
    cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega
  have hr2 : adjLData.comp1 f₂ (adjLData.id1 A) = f₂ := by
    cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega
  apply adj2_hext hr1 hr2
  intro i j hij
  dsimp only [adjLData] at i ⊢
  cases A with
  | zero =>
    have hlt : i.1 < ordSize .zero B f₁ := hij.symm ▸ j.2
    rw [hcomp2_zero_lt α _ i hlt]
    have harg : (⟨i.1, hlt⟩ : Fin (ordSize .zero B f₁)) = j := Fin.ext hij
    rw [harg]
  | one =>
    have hlt : i.1 < ordSize .one B f₁ := hij.symm ▸ j.2
    rw [hcomp2_one_lt α _ i hlt]
    have harg : (⟨i.1, hlt⟩ : Fin (ordSize .one B f₁)) = j := Fin.ext hij
    rw [harg]

private theorem adj_strict : IsStrict3Cat adjLData := by
  constructor
  case comp1_assoc =>
    intro A B C D f g h
    cases A <;> cases B <;> cases C <;> cases D <;> dsimp [adjLData, adjComp1] <;> omega
  case comp1_id_left =>
    intro A B f
    cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega
  case comp1_id_right =>
    intro A B f
    cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega
  case vcomp2_assoc => intros; rfl
  case vcomp2_id_left => intros; rfl
  case vcomp2_id_right => intros; rfl
  case hcomp2_id2 => intro _ _ _ f g; exact adj_hcomp2_id2 f g
  case hcomp2_vcomp2 =>
    intro _ _ _ _ _ _ _ _ _ α₁ α₂ β₁ β₂
    exact adj_hcomp2_vcomp2 α₁ α₂ β₁ β₂
  case hcomp2_assoc =>
    intro _ _ _ _ _ _ _ _ _ _ α β γ
    exact adj_hcomp2_assoc α β γ
  case hcomp2_id1_left => intro _ _ _ _ α; exact adj_hcomp2_id1_left α
  case hcomp2_id1_right => intro _ _ _ _ α; exact adj_hcomp2_id1_right α
  case mcomp3_assoc => intros; rfl
  case mcomp3_id_left => intros; rfl
  case mcomp3_id_right => intros; rfl
  case vcomp3_id3 => intros; rfl
  case vcomp3_mcomp3 => intros; rfl
  case vcomp3_assoc => intros; rfl
  case vcomp3_id2_left => intros; rfl
  case vcomp3_id2_right => intros; rfl
  case hcomp3_id3 => intros; rfl
  case hcomp3_mcomp3 => intros; rfl
  case hcomp3_vcomp3 =>
    intro A B C f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ θ₁ θ₂ φ₁ φ₂
    exact adj3_hext rfl rfl
      (heq_of_eq (adj_hcomp2_vcomp2 α₁ α₃ β₁ β₃))
      (heq_of_eq (adj_hcomp2_vcomp2 α₂ α₄ β₂ β₄)) _ _
  case hcomp3_assoc =>
    intro A B C D f₁ f₂ g₁ g₂ h₁ h₂ α₁ α₂ β₁ β₂ γ₁ γ₂ θ φ ψ
    exact adj3_hext
      (by cases A <;> cases B <;> cases C <;> cases D <;> dsimp [adjLData, adjComp1] <;> omega)
      (by cases A <;> cases B <;> cases C <;> cases D <;> dsimp [adjLData, adjComp1] <;> omega)
      (adj_hcomp2_assoc α₁ β₁ γ₁) (adj_hcomp2_assoc α₂ β₂ γ₂) _ _
  case hcomp3_id1_left =>
    intro A B f₁ f₂ α₁ α₂ θ
    exact adj3_hext
      (by cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega)
      (by cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega)
      (adj_hcomp2_id1_left α₁) (adj_hcomp2_id1_left α₂) _ _
  case hcomp3_id1_right =>
    intro A B f₁ f₂ α₁ α₂ θ
    exact adj3_hext
      (by cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega)
      (by cases A <;> cases B <;> dsimp [adjLData, adjComp1] <;> omega)
      (adj_hcomp2_id1_right α₁) (adj_hcomp2_id1_right α₂) _ _

private theorem mnd_co_strict : IsStrict3Cat mndLCoData := by
  constructor
  case comp1_assoc => intro _ _ _ _ f g h; exact Nat.add_assoc f g h
  case comp1_id_left => intro _ _ f; exact Nat.zero_add f
  case comp1_id_right => intro _ _ f; exact Nat.add_zero f
  case vcomp2_assoc => intros; rfl
  case vcomp2_id_left => intros; rfl
  case vcomp2_id_right => intros; rfl
  case hcomp2_id2 => intro _ _ _ f g; exact adj_hcomp2_id2 (B := .zero) f g
  case hcomp2_vcomp2 =>
    intro _ _ _ _ _ _ _ _ _ α₁ α₂ β₁ β₂
    exact adj_hcomp2_vcomp2 (B := .zero) α₂ α₁ β₂ β₁
  case hcomp2_assoc =>
    intro _ _ _ _ _ _ _ _ _ _ α β γ
    exact adj_hcomp2_assoc (B := .zero) (C := .zero) α β γ
  case hcomp2_id1_left => intro _ _ _ _ α; exact adj_hcomp2_id1_left (B := .zero) α
  case hcomp2_id1_right => intro _ _ _ _ α; exact adj_hcomp2_id1_right (A := .zero) α
  case mcomp3_assoc => intros; rfl
  case mcomp3_id_left => intros; rfl
  case mcomp3_id_right => intros; rfl
  case vcomp3_id3 => intros; rfl
  case vcomp3_mcomp3 => intros; rfl
  case vcomp3_assoc => intros; rfl
  case vcomp3_id2_left => intros; rfl
  case vcomp3_id2_right => intros; rfl
  case hcomp3_id3 => intros; rfl
  case hcomp3_mcomp3 => intros; rfl
  case hcomp3_vcomp3 =>
    intro _ _ _ _ _ _ _ _ _ α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ θ₁ θ₂ φ₁ φ₂
    exact adj3_hext rfl rfl
      (heq_of_eq (adj_hcomp2_vcomp2 (B := .zero) α₄ α₂ β₄ β₂))
      (heq_of_eq (adj_hcomp2_vcomp2 (B := .zero) α₃ α₁ β₃ β₁)) _ _
  case hcomp3_assoc =>
    intro _ _ _ _ _ _ _ _ _ _ α₁ α₂ β₁ β₂ γ₁ γ₂ θ φ ψ
    exact adj3_hext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
      (adj_hcomp2_assoc (B := .zero) (C := .zero) α₂ β₂ γ₂)
      (adj_hcomp2_assoc (B := .zero) (C := .zero) α₁ β₁ γ₁) _ _
  case hcomp3_id1_left =>
    intro _ _ _ _ α₁ α₂ θ
    exact adj3_hext (Nat.zero_add _) (Nat.zero_add _)
      (adj_hcomp2_id1_left (B := .zero) α₂) (adj_hcomp2_id1_left (B := .zero) α₁) _ _
  case hcomp3_id1_right =>
    intro _ _ _ _ α₁ α₂ θ
    exact adj3_hext (Nat.add_zero _) (Nat.add_zero _)
      (adj_hcomp2_id1_right (A := .zero) α₂) (adj_hcomp2_id1_right (A := .zero) α₁) _ _

private lemma countLt_le {n m : Nat} (g : Fin n → Fin m) (i : Nat) : countLt g i ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n' ih =>
    dsimp only [countLt]
    have := ih (fun t => g ⟨t.1, by omega⟩)
    split <;> omega

private lemma countLt_all_lt {n m : Nat} (g : Fin n → Fin m) (i : Nat)
    (h : ∀ k : Fin n, (g k).1 < i) : countLt g i = n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [countLt]
    rw [ih (fun t => g ⟨t.1, by omega⟩) (fun t => h ⟨t.1, by omega⟩)]
    rw [if_pos (h ⟨n', by omega⟩)]

private lemma countLt_lt_iff {n m : Nat} (g : Fin n → Fin m)
    (hg : ∀ a b : Fin n, a.1 ≤ b.1 → (g a).1 ≤ (g b).1)
    (i : Nat) {k : Nat} (hk : k < n) :
    k < countLt g i ↔ (g ⟨k, hk⟩).1 < i := by
  induction n with
  | zero => omega
  | succ n' ih =>
    dsimp only [countLt]
    let g' : Fin n' → Fin m := fun t => g ⟨t.1, by omega⟩
    have hg' : ∀ a b : Fin n', a.1 ≤ b.1 → (g' a).1 ≤ (g' b).1 := fun a b hab =>
      hg ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    by_cases hlast : (g ⟨n', by omega⟩).1 < i
    · have hall : ∀ t : Fin n', (g' t).1 < i := fun t =>
        Nat.lt_of_le_of_lt (hg ⟨t.1, by omega⟩ ⟨n', by omega⟩ (Nat.le_of_lt t.2)) hlast
      rw [countLt_all_lt g' i hall, if_pos hlast]
      constructor
      · intro _
        exact Nat.lt_of_le_of_lt (hg ⟨k, hk⟩ ⟨n', by omega⟩ (Nat.le_of_lt_succ hk)) hlast
      · intro _; omega
    · rw [if_neg hlast, Nat.add_zero]
      by_cases hkn : k < n'
      · exact ih g' hg' hkn
      · have hle : countLt (fun t : Fin n' => g ⟨t.1, by omega⟩) i ≤ n' := countLt_le _ i
        have hkeq : k = n' := by omega
        subst hkeq
        constructor
        · intro hlt; omega
        · intro hlt; exact absurd hlt hlast

private lemma nat_eq_of_lt_iff {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n)
    (h : ∀ k : Nat, k < n → (k < a ↔ k < b)) : a = b := by
  by_contra hne
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := (h a (Nat.lt_of_lt_of_le hab hb)).mpr hab
    omega
  · exact hne hab
  · have := (h b (Nat.lt_of_lt_of_le hab ha)).mp hab
    omega

private lemma comnd_id (m : Nat) :
    comndMap2 (mndLCoData.id2 (A := PUnit.unit) (B := PUnit.unit) m) =
      adjLData.id2 (A := .one) (B := .one) m := by
  apply adj2_ext
  intro i
  change countLt (fun x : Fin m => x) i.1 = i.1
  apply nat_eq_of_lt_iff (countLt_le _ i.1) (Nat.le_of_lt_succ i.2)
  intro k hk
  rw [countLt_lt_iff _ (fun _ _ hab => hab) i.1 hk]

private lemma comnd_vcomp {m n p : Nat}
    (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) n p)
    (β : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m n) :
    comndMap2 (mndLCoData.vcomp2 α β) = adjLData.vcomp2 (comndMap2 α) (comndMap2 β) := by
  apply adj2_ext
  intro i
  change countLt (adjVcomp2 β α).toFun i.1 = countLt α.toFun (countLt β.toFun i.1)
  apply nat_eq_of_lt_iff (countLt_le _ _) (countLt_le _ _)
  intro k hk
  rw [countLt_lt_iff _ (adjVcomp2 β α).mono i.1 hk]
  rw [countLt_lt_iff α.toFun α.mono (countLt β.toFun i.1) hk]
  rw [countLt_lt_iff β.toFun β.mono i.1 (α.toFun ⟨k, hk⟩).2]
  rfl

private lemma comnd_hcomp {m₁ n₁ m₂ n₂ : Nat}
    (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m₁ n₁)
    (β : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m₂ n₂) :
    HEq (comndMap2 (mndLCoData.hcomp2 (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) α β))
      (adjLData.hcomp2 (A := .one) (B := .one) (C := .one) (comndMap2 α) (comndMap2 β)) := by
  apply adj2_hext rfl rfl
  intro i j hij
  have hij' : i = j := Fin.ext hij
  subst hij'
  change countLt (adjHcomp2 α β).toFun i.1 =
    ((adjHcomp2 (comndMap2 α) (comndMap2 β)).toFun i).1
  apply nat_eq_of_lt_iff (countLt_le _ _)
  · exact Nat.le_of_lt_succ ((adjHcomp2 (comndMap2 α) (comndMap2 β)).toFun i).2
  intro k hk
  have hk' : k < n₁ + n₂ := by dsimp [ordSize, adjComp1] at hk; exact hk
  have hi' : i.1 < m₁ + m₂ + 1 := by dsimp [mndLCoData, ordSize] at i; exact i.2
  rw [countLt_lt_iff (adjHcomp2 α β).toFun (adjHcomp2 α β).mono i.1 hk]
  by_cases hi : i.1 < ordSize .one .one m₁
  · rw [hcomp2_one_lt (comndMap2 α) (comndMap2 β) i hi]
    have him : i.1 ≤ m₁ := by dsimp [ordSize] at hi; omega
    by_cases hkn : k < n₁
    · rw [hcomp2_zero_lt α β ⟨k, hk⟩ hkn]
      exact (countLt_lt_iff α.toFun α.mono i.1 hkn).symm
    · rw [hcomp2_zero_ge α β ⟨k, hk⟩ hkn (by dsimp [ordSize]; omega)]
      have hc : countLt α.toFun i.1 ≤ n₁ := countLt_le _ _
      constructor
      · intro hlt
        have := (β.toFun ⟨k - n₁, by dsimp [ordSize]; omega⟩).2
        dsimp [ordSize] at *; omega
      · intro hlt; change k < countLt α.toFun i.1 at hlt; omega
  · have hge : ordSize .one .one m₁ - 1 ≤ i.1 := by dsimp [ordSize] at hi ⊢; omega
    have hi2 : i.1 - (ordSize .one .one m₁ - 1) < ordSize .one .one m₂ := by
      dsimp [ordSize] at hi ⊢; omega
    rw [hcomp2_one_ge (comndMap2 α) (comndMap2 β) i hge hi2]
    change _ ↔ k < n₁ + countLt β.toFun (i.1 - m₁)
    by_cases hkn : k < n₁
    · rw [hcomp2_zero_lt α β ⟨k, hk⟩ hkn]
      have hα := (α.toFun ⟨k, hkn⟩).2
      dsimp [ordSize] at hi ⊢
      constructor <;> intro <;> omega
    · have hk2 : k - n₁ < ordSize .zero .zero n₂ := by dsimp [ordSize]; omega
      rw [hcomp2_zero_ge α β ⟨k, hk⟩ hkn hk2]
      have hiff := countLt_lt_iff β.toFun β.mono (i.1 - m₁) hk2
      dsimp [ordSize] at hi hk2 ⊢
      have hadd : m₁ + (β.toFun ⟨k - n₁, hk2⟩).1 < i.1 ↔
          (β.toFun ⟨k - n₁, hk2⟩).1 < i.1 - m₁ := by omega
      have hsub : k < n₁ + countLt β.toFun (i.1 - m₁) ↔
          k - n₁ < countLt β.toFun (i.1 - m₁) := by omega
      exact hadd.trans (hiff.symm.trans hsub.symm)

private def comndFunctor : Strict2Functor mndLCoData adjLData where
  mapObj := fun _ => .one
  map1 := fun m => m
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun α => comndMap2 α
  map2_id := fun m => comnd_id m
  map2_vcomp := fun α β => comnd_vcomp α β
  map2_hcomp := fun α β => comnd_hcomp α β

end OMA.Proof_mo_425175_R1_H2

theorem OMA.solution : OMA.R_mo_425175_R1.H2 := by
  refine ⟨OMA.Proof_mo_425175_R1_H2.adj_strict, OMA.Proof_mo_425175_R1_H2.mnd_co_strict,
    OMA.Proof_mo_425175_R1_H2.comndFunctor, rfl, fun _ => rfl, fun _ => HEq.rfl⟩
-- nudge