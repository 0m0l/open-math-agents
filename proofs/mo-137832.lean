import OMAStatements.S_mo_137832

namespace OMA.S_mo_137832.Proof

open OMA.S_mo_137832

/-! ### Part 1: Hierarchy Structure & `Π¹_n / Σ¹_n` Comprehension Equivalence -/

private theorem classRank_le {b : Bool} {m n : Nat} {φ : Form2}
    (hmn : m ≤ n) (h : ClassRank b m φ) : ClassRank b n φ := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ClassRank.mono ih

private theorem exists_isPi1 (φ : Form2) : ∃ n : Nat, IsPi1 n φ := by
  induction φ with
  | eqSet _ _ => exact ⟨0, ClassRank.pred trivial⟩
  | memSet _ _ => exact ⟨0, ClassRank.pred trivial⟩
  | memClass _ _ => exact ⟨0, ClassRank.pred trivial⟩
  | bot => exact ⟨0, ClassRank.pred trivial⟩
  | imp φ ψ ihφ ihψ =>
    rcases ihφ with ⟨n₁, h₁⟩
    rcases ihψ with ⟨n₂, h₂⟩
    let n := max n₁ n₂ + 1
    have h1' : ClassRank false n φ :=
      classRank_le (Nat.succ_le_succ (Nat.le_max_left n₁ n₂)) (ClassRank.lift h₁)
    have h2' : ClassRank true n ψ :=
      classRank_le (Nat.le_trans (Nat.le_max_right n₁ n₂) (Nat.le_succ _)) h₂
    exact ⟨n, ClassRank.imp h1' h2'⟩
  | allSet φ ih =>
    rcases ih with ⟨n, h⟩
    exact ⟨n, ClassRank.allSet h⟩
  | allClass φ ih =>
    rcases ih with ⟨n, h⟩
    exact ⟨n + 1, ClassRank.allClass (ClassRank.mono h)⟩

private theorem satPi1Comp_mono (n : Nat) (M : Model2) (h : SatPi1Comp (n + 1) M) :
    SatPi1Comp n M :=
  fun φ hφ ρ σ hσ => h φ (ClassRank.mono hφ) ρ σ hσ

private theorem satPi1Comp_iff_satSigma1Comp (n : Nat) (M : Model2) :
    SatPi1Comp n M ↔ SatSigma1Comp n M := by
  constructor
  · intro hPi φ hSig ρ σ hσ
    have hnotPi : IsPi1 n (notF φ) := ClassRank.imp hSig (ClassRank.pred trivial)
    rcases hPi (notF φ) hnotPi ρ σ hσ with ⟨Y, hYM, hY⟩
    have hcompPi : IsPi1 n (notF (.memClass 0 0)) := ClassRank.pred ⟨trivial, trivial⟩
    have hσ' : ∀ k, M.Classes (consEnv Y σ k) := fun k => by
      cases k with
      | zero => exact hYM
      | succ k => exact hσ k
    rcases hPi (notF (.memClass 0 0)) hcompPi ρ (consEnv Y σ) hσ' with ⟨X, hXM, hX⟩
    refine ⟨X, hXM, fun a => ?_⟩
    have hXa : X a ↔ ¬ Y a := hX a
    have hYa : Y a ↔ ¬ Sat2 M (consEnv a ρ) σ φ := hY a
    rw [hXa, hYa]
    exact Classical.not_not
  · intro hSig φ hPi ρ σ hσ
    have hnotSig : IsSigma1 n (notF φ) := ClassRank.imp hPi (ClassRank.pred trivial)
    rcases hSig (notF φ) hnotSig ρ σ hσ with ⟨Y, hYM, hY⟩
    have hcompSig : IsSigma1 n (notF (.memClass 0 0)) := ClassRank.pred ⟨trivial, trivial⟩
    have hσ' : ∀ k, M.Classes (consEnv Y σ k) := fun k => by
      cases k with
      | zero => exact hYM
      | succ k => exact hσ k
    rcases hSig (notF (.memClass 0 0)) hcompSig ρ (consEnv Y σ) hσ' with ⟨X, hXM, hX⟩
    refine ⟨X, hXM, fun a => ?_⟩
    have hXa : X a ↔ ¬ Y a := hX a
    have hYa : Y a ↔ ¬ Sat2 M (consEnv a ρ) σ φ := hY a
    rw [hXa, hYa]
    exact Classical.not_not

private theorem satFullMKComp_iff (M : Model2) :
    SatFullMKComp M ↔ ∀ n : Nat, SatPi1Comp n M := by
  constructor
  · intro h n φ _ ρ σ hσ
    exact h φ ρ σ hσ
  · intro h φ ρ σ hσ
    rcases exists_isPi1 φ with ⟨n, hn⟩
    exact h n φ hn ρ σ hσ

/-! ### Part 2: Soundness & Fragment Compactness of `MK` -/

private def insertAt {α : Type} (c : Nat) (a : α) (env : Nat → α) : Nat → α :=
  fun i => if i < c then env i else if i = c then a else env (i - 1)

private theorem consEnv_insertAt {α : Type} (b a : α) (c : Nat) (env : Nat → α) :
    consEnv b (insertAt c a env) = insertAt (c + 1) a (consEnv b env) := by
  funext i
  cases i with
  | zero => simp [consEnv, insertAt]
  | succ k =>
    simp only [consEnv, insertAt]
    by_cases h1 : k < c
    · have h2 : k + 1 < c + 1 := Nat.succ_lt_succ h1
      simp [h1, h2]
    · have h2 : ¬ (k + 1 < c + 1) := fun h => h1 (Nat.lt_of_succ_lt_succ h)
      by_cases h3 : k = c
      · subst h3
        simp [h1, h2]
      · have h4 : k + 1 ≠ c + 1 := fun h => h3 (Nat.succ.inj h)
        cases k with
        | zero => omega
        | succ m => simp [h1, h2, h3]

private theorem sat2_liftSet (M : Model2) (φ : Form2) (c : Nat) (a : M.SetDom)
    (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) :
    Sat2 M (insertAt c a ρ) σ (liftSet c φ) ↔ Sat2 M ρ σ φ := by
  induction φ generalizing c ρ σ with
  | eqSet i j =>
    simp only [liftSet, Sat2, insertAt]
    have hi : (if (if i < c then i else i + 1) < c then ρ (if i < c then i else i + 1)
               else if (if i < c then i else i + 1) = c then a
               else ρ ((if i < c then i else i + 1) - 1)) = ρ i := by
      by_cases h : i < c
      · simp [h]
      · have h1 : ¬ (i + 1 < c) := by omega
        have h2 : i + 1 ≠ c := by omega
        simp [h, h1, h2]
    have hj : (if (if j < c then j else j + 1) < c then ρ (if j < c then j else j + 1)
               else if (if j < c then j else j + 1) = c then a
               else ρ ((if j < c then j else j + 1) - 1)) = ρ j := by
      by_cases h : j < c
      · simp [h]
      · have h1 : ¬ (j + 1 < c) := by omega
        have h2 : j + 1 ≠ c := by omega
        simp [h, h1, h2]
    rw [hi, hj]
  | memSet i j =>
    simp only [liftSet, Sat2, insertAt]
    have hi : (if (if i < c then i else i + 1) < c then ρ (if i < c then i else i + 1)
               else if (if i < c then i else i + 1) = c then a
               else ρ ((if i < c then i else i + 1) - 1)) = ρ i := by
      by_cases h : i < c
      · simp [h]
      · have h1 : ¬ (i + 1 < c) := by omega
        have h2 : i + 1 ≠ c := by omega
        simp [h, h1, h2]
    have hj : (if (if j < c then j else j + 1) < c then ρ (if j < c then j else j + 1)
               else if (if j < c then j else j + 1) = c then a
               else ρ ((if j < c then j else j + 1) - 1)) = ρ j := by
      by_cases h : j < c
      · simp [h]
      · have h1 : ¬ (j + 1 < c) := by omega
        have h2 : j + 1 ≠ c := by omega
        simp [h, h1, h2]
    rw [hi, hj]
  | memClass i k =>
    simp only [liftSet, Sat2, insertAt]
    have hi : (if (if i < c then i else i + 1) < c then ρ (if i < c then i else i + 1)
               else if (if i < c then i else i + 1) = c then a
               else ρ ((if i < c then i else i + 1) - 1)) = ρ i := by
      by_cases h : i < c
      · simp [h]
      · have h1 : ¬ (i + 1 < c) := by omega
        have h2 : i + 1 ≠ c := by omega
        simp [h, h1, h2]
    rw [hi]
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [liftSet, Sat2]
    rw [ihφ c ρ σ, ihψ c ρ σ]
  | allSet φ ih =>
    simp only [liftSet, Sat2]
    constructor
    · intro h b
      have hb := h b
      rw [consEnv_insertAt] at hb
      exact (ih (c + 1) (consEnv b ρ) σ).mp hb
    · intro h b
      rw [consEnv_insertAt]
      exact (ih (c + 1) (consEnv b ρ) σ).mpr (h b)
  | allClass φ ih =>
    simp only [liftSet, Sat2]
    constructor
    · intro h X hX
      exact (ih c ρ (consEnv X σ)).mp (h X hX)
    · intro h X hX
      exact (ih c ρ (consEnv X σ)).mpr (h X hX)

private theorem sat2_liftClass (M : Model2) (φ : Form2) (c : Nat) (X : M.SetDom → Prop)
    (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) :
    Sat2 M ρ (insertAt c X σ) (liftClass c φ) ↔ Sat2 M ρ σ φ := by
  induction φ generalizing c ρ σ with
  | eqSet _ _ => exact Iff.rfl
  | memSet _ _ => exact Iff.rfl
  | memClass i k =>
    simp only [liftClass, Sat2, insertAt]
    have hk : (if (if k < c then k else k + 1) < c then σ (if k < c then k else k + 1)
               else if (if k < c then k else k + 1) = c then X
               else σ ((if k < c then k else k + 1) - 1)) = σ k := by
      by_cases h : k < c
      · simp [h]
      · have h1 : ¬ (k + 1 < c) := by omega
        have h2 : k + 1 ≠ c := by omega
        simp [h, h1, h2]
    rw [hk]
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [liftClass, Sat2]
    rw [ihφ c ρ σ, ihψ c ρ σ]
  | allSet φ ih =>
    simp only [liftClass, Sat2]
    constructor
    · intro h b
      exact (ih c (consEnv b ρ) σ).mp (h b)
    · intro h b
      exact (ih c (consEnv b ρ) σ).mpr (h b)
  | allClass φ ih =>
    simp only [liftClass, Sat2]
    constructor
    · intro h Y hY
      have h' := h Y hY
      rw [consEnv_insertAt] at h'
      exact (ih (c + 1) ρ (consEnv Y σ)).mp h'
    · intro h Y hY
      rw [consEnv_insertAt]
      exact (ih (c + 1) ρ (consEnv Y σ)).mpr (h Y hY)

private theorem sat2_substSetVar (M : Model2) (φ : Form2) (c t : Nat)
    (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) :
    Sat2 M ρ σ (substSetVar c t φ) ↔ Sat2 M (insertAt c (ρ (t + c)) ρ) σ φ := by
  induction φ generalizing c ρ σ with
  | eqSet i j =>
    simp only [substSetVar, Sat2, insertAt]
    have hi : ρ (if i < c then i else if i = c then t + c else i - 1) =
              (if i < c then ρ i else if i = c then ρ (t + c) else ρ (i - 1)) := by
      by_cases h1 : i < c <;> by_cases h2 : i = c <;> simp [h1, h2]
    have hj : ρ (if j < c then j else if j = c then t + c else j - 1) =
              (if j < c then ρ j else if j = c then ρ (t + c) else ρ (j - 1)) := by
      by_cases h1 : j < c <;> by_cases h2 : j = c <;> simp [h1, h2]
    rw [hi, hj]
  | memSet i j =>
    simp only [substSetVar, Sat2, insertAt]
    have hi : ρ (if i < c then i else if i = c then t + c else i - 1) =
              (if i < c then ρ i else if i = c then ρ (t + c) else ρ (i - 1)) := by
      by_cases h1 : i < c <;> by_cases h2 : i = c <;> simp [h1, h2]
    have hj : ρ (if j < c then j else if j = c then t + c else j - 1) =
              (if j < c then ρ j else if j = c then ρ (t + c) else ρ (j - 1)) := by
      by_cases h1 : j < c <;> by_cases h2 : j = c <;> simp [h1, h2]
    rw [hi, hj]
  | memClass i k =>
    simp only [substSetVar, Sat2, insertAt]
    have hi : ρ (if i < c then i else if i = c then t + c else i - 1) =
              (if i < c then ρ i else if i = c then ρ (t + c) else ρ (i - 1)) := by
      by_cases h1 : i < c <;> by_cases h2 : i = c <;> simp [h1, h2]
    rw [hi]
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [substSetVar, Sat2]
    rw [ihφ c ρ σ, ihψ c ρ σ]
  | allSet φ ih =>
    simp only [substSetVar, Sat2]
    constructor
    · intro h b
      have hb := (ih (c + 1) (consEnv b ρ) σ).mp (h b)
      have hval : consEnv b ρ (t + (c + 1)) = ρ (t + c) := rfl
      rw [hval, ← consEnv_insertAt] at hb
      exact hb
    · intro h b
      have hb := h b
      have hval : consEnv b ρ (t + (c + 1)) = ρ (t + c) := rfl
      rw [consEnv_insertAt, ← hval] at hb
      exact (ih (c + 1) (consEnv b ρ) σ).mpr hb
  | allClass φ ih =>
    simp only [substSetVar, Sat2]
    constructor
    · intro h X hX
      exact (ih c ρ (consEnv X σ)).mp (h X hX)
    · intro h X hX
      exact (ih c ρ (consEnv X σ)).mpr (h X hX)

private theorem sat2_substClassVar (M : Model2) (φ : Form2) (c k : Nat)
    (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) :
    Sat2 M ρ σ (substClassVar c k φ) ↔ Sat2 M ρ (insertAt c (σ (k + c)) σ) φ := by
  induction φ generalizing c ρ σ with
  | eqSet _ _ => exact Iff.rfl
  | memSet _ _ => exact Iff.rfl
  | memClass i m =>
    simp only [substClassVar, Sat2, insertAt]
    have hm : σ (if m < c then m else if m = c then k + c else m - 1) =
              (if m < c then σ m else if m = c then σ (k + c) else σ (m - 1)) := by
      by_cases h1 : m < c <;> by_cases h2 : m = c <;> simp [h1, h2]
    rw [hm]
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [substClassVar, Sat2]
    rw [ihφ c ρ σ, ihψ c ρ σ]
  | allSet φ ih =>
    simp only [substClassVar, Sat2]
    constructor
    · intro h b
      exact (ih c (consEnv b ρ) σ).mp (h b)
    · intro h b
      exact (ih c (consEnv b ρ) σ).mpr (h b)
  | allClass φ ih =>
    simp only [substClassVar, Sat2]
    constructor
    · intro h X hX
      have h' := (ih (c + 1) ρ (consEnv X σ)).mp (h X hX)
      have hval : consEnv X σ (k + (c + 1)) = σ (k + c) := rfl
      rw [hval, ← consEnv_insertAt] at h'
      exact h'
    · intro h X hX
      have h' := h X hX
      have hval : consEnv X σ (k + (c + 1)) = σ (k + c) := rfl
      rw [consEnv_insertAt, ← hval] at h'
      exact (ih (c + 1) ρ (consEnv X σ)).mpr h'

private theorem insertAt_zero {α : Type} (a : α) (env : Nat → α) :
    insertAt 0 a env = consEnv a env := by
  funext i
  cases i with
  | zero => simp [insertAt, consEnv]
  | succ k => simp [insertAt, consEnv]

private theorem soundness (n : Nat) (M : Model2)
    (hbase : ∀ φ, BaseSetAxioms φ → Valid2 M φ) (hcomp : SatPi1Comp n M)
    (φ : Form2) (hprov : Prov2 (Pi1MKAxioms n) φ) : Valid2 M φ := by
  induction hprov with
  | ax hax =>
    rcases hax with hb | ⟨ψ, hψ, rfl⟩
    · exact hbase _ hb
    · intro ρ σ hσ hnot
      rcases hcomp ψ hψ ρ σ hσ with ⟨X, hXM, hX⟩
      apply hnot X hXM
      intro a hiff
      apply hiff
      · intro h1
        have hlift := (sat2_liftClass M ψ 0 X (consEnv a ρ) σ).mpr
        rw [insertAt_zero] at hlift
        exact hlift ((hX a).mp h1)
      · intro h2
        have hlift := (sat2_liftClass M ψ 0 X (consEnv a ρ) σ).mp
        rw [insertAt_zero] at hlift
        exact (hX a).mpr (hlift h2)
  | k => intro ρ σ _ h _; exact h
  | s => intro ρ σ _ h1 h2 h3; exact h1 h3 (h2 h3)
  | dne => intro ρ σ _ h; exact Classical.byContradiction h
  | mp _ _ ih1 ih2 => intro ρ σ hσ; exact ih1 ρ σ hσ (ih2 ρ σ hσ)
  | @setInst ψ t =>
    intro ρ σ _ hall
    have hsub := (sat2_substSetVar M ψ 0 t ρ σ).mpr
    rw [insertAt_zero, Nat.add_zero] at hsub
    exact hsub (hall (ρ t))
  | @setGen φ ψ _ ih =>
    intro ρ σ hσ hφ a
    have hlift := (sat2_liftSet M φ 0 a ρ σ).mpr hφ
    rw [insertAt_zero] at hlift
    exact ih (consEnv a ρ) σ hσ hlift
  | @classInst ψ k =>
    intro ρ σ hσ hall
    have hsub := (sat2_substClassVar M ψ 0 k ρ σ).mpr
    rw [insertAt_zero, Nat.add_zero] at hsub
    exact hsub (hall (σ k) (hσ k))
  | @classGen φ ψ _ ih =>
    intro ρ σ hσ hφ X hXM
    have hlift := (sat2_liftClass M φ 0 X ρ σ).mpr hφ
    rw [insertAt_zero] at hlift
    have hσ' : ∀ k, M.Classes (consEnv X σ k) := fun k => by
      cases k with | zero => exact hXM | succ k => exact hσ k
    exact ih ρ (consEnv X σ) hσ' hlift

private theorem prov2_mono {Γ Δ : Form2 → Prop} (hsub : ∀ φ, Γ φ → Δ φ)
    {φ : Form2} (h : Prov2 Γ φ) : Prov2 Δ φ := by
  induction h with
  | ax ha => exact Prov2.ax (hsub _ ha)
  | k => exact Prov2.k
  | s => exact Prov2.s
  | dne => exact Prov2.dne
  | mp _ _ ih1 ih2 => exact Prov2.mp ih1 ih2
  | setInst => exact Prov2.setInst
  | setGen _ ih => exact Prov2.setGen ih
  | classInst => exact Prov2.classInst
  | classGen _ ih => exact Prov2.classGen ih

private theorem compactness (φ : Form2) :
    Prov2 MKAxioms φ ↔ ∃ n : Nat, Prov2 (Pi1MKAxioms n) φ := by
  constructor
  · intro h
    induction h with
    | ax ha =>
      rcases ha with hb | ⟨ψ, rfl⟩
      · exact ⟨0, Prov2.ax (Or.inl hb)⟩
      · rcases exists_isPi1 ψ with ⟨n, hn⟩
        exact ⟨n, Prov2.ax (Or.inr ⟨ψ, hn, rfl⟩)⟩
    | k => exact ⟨0, Prov2.k⟩
    | s => exact ⟨0, Prov2.s⟩
    | dne => exact ⟨0, Prov2.dne⟩
    | mp _ _ ih1 ih2 =>
      rcases ih1 with ⟨n₁, h1⟩
      rcases ih2 with ⟨n₂, h2⟩
      have h1' : Prov2 (Pi1MKAxioms (max n₁ n₂)) _ := prov2_mono (fun _ ha => by
        rcases ha with hb | ⟨ψ, hψ, rfl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨ψ, classRank_le (Nat.le_max_left n₁ n₂) hψ, rfl⟩) h1
      have h2' : Prov2 (Pi1MKAxioms (max n₁ n₂)) _ := prov2_mono (fun _ ha => by
        rcases ha with hb | ⟨ψ, hψ, rfl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨ψ, classRank_le (Nat.le_max_right n₁ n₂) hψ, rfl⟩) h2
      exact ⟨max n₁ n₂, Prov2.mp h1' h2'⟩
    | setInst => exact ⟨0, Prov2.setInst⟩
    | setGen _ ih => rcases ih with ⟨n, h⟩; exact ⟨n, Prov2.setGen h⟩
    | classInst => exact ⟨0, Prov2.classInst⟩
    | classGen _ ih => rcases ih with ⟨n, h⟩; exact ⟨n, Prov2.classGen h⟩
  · rintro ⟨n, h⟩
    exact prov2_mono (fun _ ha => by
      rcases ha with hb | ⟨ψ, _, rfl⟩
      · exact Or.inl hb
      · exact Or.inr ⟨ψ, rfl⟩) h

/-! ### Part 3: Concrete Full Model `(V_ω, P(V_ω))` & Consistency -/

private theorem sat2_andF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop))
    (φ ψ : Form2) :
    Sat2 M ρ σ (andF φ ψ) ↔ (Sat2 M ρ σ φ ∧ Sat2 M ρ σ ψ) := by
  simp only [andF, notF, Sat2]
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction; intro hφ; exact h (fun h1 _ => hφ h1)
    · apply Classical.byContradiction; intro hψ; exact h (fun _ h2 => hψ h2)
  · rintro ⟨h1, h2⟩ h; exact h h1 h2

private theorem sat2_iffF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop))
    (φ ψ : Form2) :
    Sat2 M ρ σ (iffF φ ψ) ↔ (Sat2 M ρ σ φ ↔ Sat2 M ρ σ ψ) := by
  rw [iffF, sat2_andF]
  simp only [Sat2]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem sat2_orF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop))
    (φ ψ : Form2) :
    Sat2 M ρ σ (orF φ ψ) ↔ (Sat2 M ρ σ φ ∨ Sat2 M ρ σ ψ) := by
  simp only [orF, notF, Sat2]
  constructor
  · intro h
    by_cases hφ : Sat2 M ρ σ φ
    · exact Or.inl hφ
    · exact Or.inr (h hφ)
  · rintro (h1 | h2) hn
    · exact False.elim (hn h1)
    · exact h2

private theorem sat2_exSetF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop))
    (φ : Form2) :
    Sat2 M ρ σ (exSetF φ) ↔ ∃ a : M.SetDom, Sat2 M (consEnv a ρ) σ φ := by
  simp only [exSetF, notF, Sat2]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    exact h (fun a ha => hne ⟨a, ha⟩)
  · rintro ⟨a, ha⟩ hall
    exact hall a ha

private def setUnionAux (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := setUnionAux a n
    if Nat.testBit a n then prev ||| n else prev

private theorem testBit_setUnionAux (a n x : Nat) :
    Nat.testBit (setUnionAux a n) x = true ↔
      ∃ y : Nat, y < n ∧ Nat.testBit a y = true ∧ Nat.testBit y x = true := by
  induction n with
  | zero =>
    simp [setUnionAux]
  | succ k ih =>
    simp only [setUnionAux]
    by_cases hak : Nat.testBit a k = true
    · simp only [hak, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨y, hy, hay, hyx⟩ | hkx)
        · exact ⟨y, Nat.lt_succ_of_lt hy, hay, hyx⟩
        · exact ⟨k, Nat.lt_succ_self k, hak, hkx⟩
      · rintro ⟨y, hy, hay, hyx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact Or.inl ⟨y, hlt, hay, hyx⟩
        · exact Or.inr hyx
    · rw [if_neg hak, ih]
      constructor
      · rintro ⟨y, hy, hay, hyx⟩
        exact ⟨y, Nat.lt_succ_of_lt hy, hay, hyx⟩
      · rintro ⟨y, hy, hay, hyx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact ⟨y, hlt, hay, hyx⟩
        · exact False.elim (hak hay)

private theorem lt_of_testBit_true {y x : Nat} (h : Nat.testBit y x = true) : x < y := by
  have h1 : (y / 2 ^ x) % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at h
    by_cases hm : (y / 2 ^ x) % 2 = 1
    · exact hm
    · have hm0 : (y / 2 ^ x) % 2 = 0 := by omega
      simp [hm0] at h
  have hpos : 2 ^ x ≤ y := by
    apply Classical.byContradiction; intro hlt
    have hdiv : y / 2 ^ x = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
    rw [hdiv] at h1
    omega
  have hpow : x < 2 ^ x := Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le hpow hpos

private def setPowerAux (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := setPowerAux a n
    if (n &&& a) = n then prev ||| (2 ^ n) else prev

private theorem testBit_two_pow_iff (n x : Nat) :
    Nat.testBit (2 ^ n) x = true ↔ x = n := by
  rw [Nat.testBit_two_pow]
  by_cases h : n = x
  · subst h; simp
  · have h' : x ≠ n := fun heq => h heq.symm
    simp [h, h']

private theorem testBit_setPowerAux (a n x : Nat) :
    Nat.testBit (setPowerAux a n) x = true ↔ x < n ∧ (x &&& a) = x := by
  induction n with
  | zero => simp [setPowerAux]
  | succ k ih =>
    simp only [setPowerAux]
    by_cases hsub : (k &&& a) = k
    · simp only [hsub, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih, testBit_two_pow_iff]
      constructor
      · rintro (⟨hlt, hx⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hlt, hx⟩
        · exact ⟨Nat.lt_succ_self x, hsub⟩
      · rintro ⟨hlt, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr rfl
    · simp only [hsub, ↓reduceIte, ih]
      constructor
      · rintro ⟨hlt, hx⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hx⟩
      · rintro ⟨hlt, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact ⟨h, hx⟩
        · exact False.elim (hsub hx)

private theorem and_eq_self_iff (x a : Nat) :
    (x &&& a) = x ↔ ∀ z : Nat, Nat.testBit x z = true → Nat.testBit a z = true := by
  constructor
  · intro h z hz
    have hbit : Nat.testBit (x &&& a) z = Nat.testBit x z := congrArg (fun n => Nat.testBit n z) h
    rw [Nat.testBit_and, hz] at hbit
    simpa using hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_and]
    cases hx : Nat.testBit x z
    · simp
    · simp [h z hx]

private theorem le_of_and_eq_self {x a : Nat} (h : (x &&& a) = x) : x ≤ a := by
  rw [← h]
  exact Nat.and_le_right

private theorem vOmegaFull_base : ∀ φ, BaseSetAxioms φ → Valid2 VOmegaFull φ := by
  intro φ hφ ρ σ _
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · -- axExt
    intro (a : Nat) (b : Nat) hext
    change a = b
    apply Nat.eq_of_testBit_eq
    intro z
    have hz := (sat2_iffF VOmegaFull (consEnv z (consEnv b (consEnv a ρ))) σ (.memSet 0 2) (.memSet 0 1)).mp (hext z)
    simp only [Sat2, consEnv, VOmegaFull] at hz
    cases ha : Nat.testBit a z <;> cases hb : Nat.testBit b z
    · rfl
    · exact False.elim (by simpa [ha] using hz.mpr hb)
    · exact False.elim (by simpa [hb] using hz.mp ha)
    · rfl
  · -- axEmpty
    unfold axEmpty
    rw [sat2_exSetF]
    refine ⟨(0 : Nat), fun (x : Nat) hx => ?_⟩
    simp [Sat2, consEnv, VOmegaFull] at hx
  · -- axPair
    intro (a : Nat) (b : Nat)
    rw [sat2_exSetF]
    refine ⟨2 ^ a ||| 2 ^ b, fun (x : Nat) => ?_⟩
    rw [sat2_iffF, sat2_orF]
    simp only [Sat2, consEnv, VOmegaFull, Nat.testBit_or, Bool.or_eq_true, testBit_two_pow_iff]
  · -- axUnion
    intro (a : Nat)
    rw [sat2_exSetF]
    refine ⟨setUnionAux a a, fun (x : Nat) => ?_⟩
    rw [sat2_iffF, sat2_exSetF]
    simp only [Sat2, consEnv, VOmegaFull]
    rw [testBit_setUnionAux]
    constructor
    · rintro ⟨y, _, hay, hyx⟩
      refine ⟨y, (sat2_andF _ _ _ _ _).mpr ⟨hay, hyx⟩⟩
    · rintro ⟨(y : Nat), hy⟩
      rcases (sat2_andF _ _ _ _ _).mp hy with ⟨hay, hyx⟩
      exact ⟨y, lt_of_testBit_true hay, hay, hyx⟩
  · -- axPower
    intro (a : Nat)
    rw [sat2_exSetF]
    refine ⟨setPowerAux a (a + 1), fun (x : Nat) => ?_⟩
    rw [sat2_iffF]
    simp only [Sat2, consEnv, VOmegaFull]
    rw [testBit_setPowerAux, and_eq_self_iff]
    constructor
    · rintro ⟨_, hsub⟩
      exact hsub
    · intro hsub
      have hand : (x &&& a) = x := (and_eq_self_iff x a).mpr hsub
      exact ⟨Nat.lt_succ_of_le (le_of_and_eq_self hand), hsub⟩
  · -- axClassFound
    intro (X : Nat → Prop) _ hne
    rw [sat2_exSetF] at hne ⊢
    rcases hne with ⟨(a0 : Nat), ha0⟩
    have hmin : ∃ m : Nat, X m ∧ ∀ y : Nat, y < m → ¬ X y := by
      induction a0 using Nat.strongRecOn with
      | ind n ih =>
        by_cases hlt : ∃ y : Nat, y < n ∧ X y
        · rcases hlt with ⟨y, hyn, hy⟩
          exact ih y hyn hy
        · exact ⟨n, ha0, fun y hyn hy => hlt ⟨y, hyn, hy⟩⟩
    rcases hmin with ⟨m, hm, hmin⟩
    refine ⟨m, (sat2_andF _ _ _ _ _).mpr ⟨hm, fun (y : Nat) hym hyX => hmin y (lt_of_testBit_true hym) hyX⟩⟩

private theorem part3 :
    (∀ φ, BaseSetAxioms φ → Valid2 VOmegaFull φ) ∧
    SatFullMKComp VOmegaFull ∧
    ¬ Prov2 MKAxioms .bot ∧
    (∀ n : Nat, ¬ Prov2 (Pi1MKAxioms n) .bot) := by
  have hfull : SatFullMKComp VOmegaFull :=
    fun φ ρ σ _ => ⟨fun a => Sat2 VOmegaFull (consEnv a ρ) σ φ, trivial, fun _ => Iff.rfl⟩
  have hconsN : ∀ n : Nat, ¬ Prov2 (Pi1MKAxioms n) .bot := by
    intro n hbot
    exact soundness n VOmegaFull vOmegaFull_base ((satFullMKComp_iff VOmegaFull).mp hfull n) .bot hbot
      (fun _ => (0 : Nat)) (fun _ _ => False) (fun _ => trivial)
  have hconsMK : ¬ Prov2 MKAxioms .bot := by
    intro hbot
    rcases (compactness .bot).mp hbot with ⟨n, hn⟩
    exact hconsN n hn
  exact ⟨vOmegaFull_base, hfull, hconsMK, hconsN⟩

/-! ### Part 4: Strict Separation of `Π¹_0`-Comprehension from `Π¹_1`-Comprehension -/

private def setVarBound : Form2 → Nat
  | .eqSet i j => max (i + 1) (j + 1)
  | .memSet i j => max (i + 1) (j + 1)
  | .memClass i _ => i + 1
  | .bot => 0
  | .imp φ ψ => max (setVarBound φ) (setVarBound ψ)
  | .allSet φ => setVarBound φ - 1
  | .allClass φ => setVarBound φ

private def classVarBound : Form2 → Nat
  | .eqSet _ _ => 0
  | .memSet _ _ => 0
  | .memClass _ k => k + 1
  | .bot => 0
  | .imp φ ψ => max (classVarBound φ) (classVarBound ψ)
  | .allSet φ => classVarBound φ
  | .allClass φ => classVarBound φ - 1

private def setQuantDepth : Form2 → Nat
  | .eqSet _ _ => 0
  | .memSet _ _ => 0
  | .memClass _ _ => 0
  | .bot => 0
  | .imp φ ψ => max (setQuantDepth φ) (setQuantDepth ψ)
  | .allSet φ => setQuantDepth φ + 1
  | .allClass φ => setQuantDepth φ

private def radius (d : Nat) : Nat := 3 ^ d

private def Agree (fv r B : Nat) (ρ₁ ρ₂ : Nat → Nat) : Prop :=
  (∀ i, i < fv → (ρ₁ i < B ∨ ρ₂ i < B) → ρ₁ i = ρ₂ i) ∧
  (∀ i j, i < fv → j < fv →
    (ρ₁ i ≤ ρ₁ j ∧ ρ₁ j - ρ₁ i ≤ r) ∨ (ρ₂ i ≤ ρ₂ j ∧ ρ₂ j - ρ₂ i ≤ r) →
    ρ₁ i ≤ ρ₁ j ∧ ρ₂ i ≤ ρ₂ j ∧ ρ₁ j - ρ₁ i = ρ₂ j - ρ₂ i)

private def maxEnv (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxEnv ρ n) (ρ n)

private theorem le_maxEnv (ρ : Nat → Nat) (n i : Nat) (hi : i < n) : ρ i ≤ maxEnv ρ n := by
  induction n with
  | zero => cases hi
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

private theorem agree_step {fv r B : Nat} {ρ₁ ρ₂ : Nat → Nat}
    (hag : Agree fv (3 * r + 1) (B + 3 * r + 1) ρ₁ ρ₂) (a₁ : Nat) :
    ∃ a₂ : Nat, Agree (fv + 1) r B (consEnv a₁ ρ₁) (consEnv a₂ ρ₂) := by
  by_cases hsmall : a₁ < B + r + 1
  · refine ⟨a₁, ?_, ?_⟩
    · intro i hi hlt
      cases i with
      | zero => rfl
      | succ k =>
        simp only [consEnv] at hlt
        exact hag.1 k (Nat.lt_of_succ_lt_succ hi) (hlt.imp (fun h => by omega) (fun h => by omega))
    · intro i j hi hj hdist
      cases i with
      | zero =>
        cases j with
        | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [consEnv]⟩
        | succ k =>
          have hk : k < fv := Nat.lt_of_succ_lt_succ hj
          have hρk : ρ₁ k = ρ₂ k := hag.1 k hk (by
            rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; simp [consEnv] at h1 h2; omega
            · right; simp [consEnv] at h1 h2; omega)
          simp only [consEnv] at hdist ⊢
          rw [hρk] at hdist ⊢
          rcases hdist with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨h1, h1, rfl⟩
      | succ k =>
        cases j with
        | zero =>
          have hk : k < fv := Nat.lt_of_succ_lt_succ hi
          have hρk : ρ₁ k = ρ₂ k := hag.1 k hk (by
            rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; simp [consEnv] at h1 h2; omega
            · right; simp [consEnv] at h1 h2; omega)
          simp only [consEnv] at hdist ⊢
          rw [hρk] at hdist ⊢
          rcases hdist with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨h1, h1, rfl⟩
        | succ m =>
          simp only [consEnv] at hdist
          exact hag.2 k m (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (hdist.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩))
  · by_cases hnear : ∃ p : Nat, p < fv ∧ ((ρ₁ p ≤ a₁ ∧ a₁ - ρ₁ p ≤ r) ∨ (a₁ ≤ ρ₁ p ∧ ρ₁ p - a₁ ≤ r))
    · rcases hnear with ⟨p, hp, hpa⟩
      have hρp_ge : B ≤ ρ₁ p := by rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hρp2_ge : B ≤ ρ₂ p := by
        apply Classical.byContradiction; intro hlt
        have heq := hag.1 p hp (Or.inr (by omega))
        omega
      let a₂ : Nat := if ρ₁ p ≤ a₁ then ρ₂ p + (a₁ - ρ₁ p) else ρ₂ p - (ρ₁ p - a₁)
      have ha2_ge : B ≤ a₂ := by
        rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [a₂, h1, ↓reduceIte]; omega
        · by_cases hle : ρ₁ p ≤ a₁
          · simp only [a₂, hle, ↓reduceIte]; omega
          · simp only [a₂, hle, ↓reduceIte]
            apply Classical.byContradiction; intro hlt
            have hlt2 : ρ₂ p < B + 3 * r + 1 := by omega
            have heq := hag.1 p hp (Or.inr hlt2)
            omega
      have ha2_rel : (ρ₁ p ≤ a₁ → ρ₂ p ≤ a₂ ∧ a₂ - ρ₂ p = a₁ - ρ₁ p) ∧
                     (a₁ ≤ ρ₁ p → a₂ ≤ ρ₂ p ∧ ρ₂ p - a₂ = ρ₁ p - a₁) := by
        constructor
        · intro h1; simp only [a₂, h1, ↓reduceIte]; omega
        · intro h1
          by_cases h2 : ρ₁ p ≤ a₁
          · simp only [a₂, h2, ↓reduceIte]; omega
          · simp only [a₂, h2, ↓reduceIte]
            have hle2 : ρ₁ p - a₁ ≤ ρ₂ p := by
              apply Classical.byContradiction; intro hlt
              have heq := hag.1 p hp (Or.inr (by omega))
              omega
            omega
      refine ⟨a₂, ?_, ?_⟩
      · intro i hi hlt
        cases i with
        | zero => simp only [consEnv] at hlt; omega
        | succ k =>
          simp only [consEnv] at hlt
          exact hag.1 k (Nat.lt_of_succ_lt_succ hi) (hlt.imp (fun h => by omega) (fun h => by omega))
      · intro i j hi hj hdist
        cases i with
        | zero =>
          cases j with
          | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [consEnv]⟩
          | succ k =>
            have hk : k < fv := Nat.lt_of_succ_lt_succ hj
            simp only [consEnv] at hdist ⊢
            have hpk : (ρ₁ p ≤ ρ₁ k ∧ ρ₂ p ≤ ρ₂ k ∧ ρ₁ k - ρ₁ p = ρ₂ k - ρ₂ p) ∨
                       (ρ₁ k ≤ ρ₁ p ∧ ρ₂ k ≤ ρ₂ p ∧ ρ₁ p - ρ₁ k = ρ₂ p - ρ₂ k) := by
              rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · by_cases hpk1 : ρ₁ p ≤ ρ₁ k
                · left; exact hag.2 p k hp hk (Or.inl ⟨hpk1, by rcases hpa with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩)
                · right; exact hag.2 k p hk hp (Or.inl ⟨by omega, by rcases hpa with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩)
              · by_cases hpk2 : ρ₂ p ≤ ρ₂ k
                · left
                  refine hag.2 p k hp hk (Or.inr ⟨hpk2, ?_⟩)
                  rcases hpa with ⟨h3, _⟩ | ⟨h3, _⟩
                  · have := ha2_rel.1 h3; omega
                  · have := ha2_rel.2 h3; omega
                · right
                  refine hag.2 k p hk hp (Or.inr ⟨by omega, ?_⟩)
                  rcases hpa with ⟨h3, _⟩ | ⟨h3, _⟩
                  · have := ha2_rel.1 h3; omega
                  · have := ha2_rel.2 h3; omega
            rcases hpa with ⟨h3, _⟩ | ⟨h3, _⟩
            · have := ha2_rel.1 h3
              rcases hpk with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hdist with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · have := ha2_rel.2 h3
              rcases hpk with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hdist with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        | succ k =>
          cases j with
          | zero =>
            have hk : k < fv := Nat.lt_of_succ_lt_succ hi
            simp only [consEnv] at hdist ⊢
            have hpk : (ρ₁ p ≤ ρ₁ k ∧ ρ₂ p ≤ ρ₂ k ∧ ρ₁ k - ρ₁ p = ρ₂ k - ρ₂ p) ∨
                       (ρ₁ k ≤ ρ₁ p ∧ ρ₂ k ≤ ρ₂ p ∧ ρ₁ p - ρ₁ k = ρ₂ p - ρ₂ k) := by
              rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · by_cases hpk1 : ρ₁ p ≤ ρ₁ k
                · left; exact hag.2 p k hp hk (Or.inl ⟨hpk1, by rcases hpa with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩)
                · right; exact hag.2 k p hk hp (Or.inl ⟨by omega, by rcases hpa with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩)
              · by_cases hpk2 : ρ₂ p ≤ ρ₂ k
                · left
                  refine hag.2 p k hp hk (Or.inr ⟨hpk2, ?_⟩)
                  rcases hpa with ⟨h3, _⟩ | ⟨h3, _⟩
                  · have := ha2_rel.1 h3; omega
                  · have := ha2_rel.2 h3; omega
                · right
                  refine hag.2 k p hk hp (Or.inr ⟨by omega, ?_⟩)
                  rcases hpa with ⟨h3, _⟩ | ⟨h3, _⟩
                  · have := ha2_rel.1 h3; omega
                  · have := ha2_rel.2 h3; omega
            rcases hpa with ⟨h3, _⟩ | ⟨h3, _⟩
            · have := ha2_rel.1 h3
              rcases hpk with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hdist with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · have := ha2_rel.2 h3
              rcases hpk with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hdist with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          | succ m =>
            simp only [consEnv] at hdist
            exact hag.2 k m (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
              (hdist.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩))
    · let a₂ := max (B + r + 1) (maxEnv ρ₂ fv + r + 1)
      refine ⟨a₂, ?_, ?_⟩
      · intro i hi hlt
        cases i with
        | zero => simp only [consEnv] at hlt; omega
        | succ k =>
          simp only [consEnv] at hlt
          exact hag.1 k (Nat.lt_of_succ_lt_succ hi) (hlt.imp (fun h => by omega) (fun h => by omega))
      · intro i j hi hj hdist
        cases i with
        | zero =>
          cases j with
          | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [consEnv]⟩
          | succ k =>
            have hk : k < fv := Nat.lt_of_succ_lt_succ hj
            have hle2 := le_maxEnv ρ₂ fv k hk
            simp only [consEnv] at hdist
            rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact False.elim (hnear ⟨k, hk, Or.inr ⟨h1, h2⟩⟩)
            · omega
        | succ k =>
          cases j with
          | zero =>
            have hk : k < fv := Nat.lt_of_succ_lt_succ hi
            have hle2 := le_maxEnv ρ₂ fv k hk
            simp only [consEnv] at hdist
            rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact False.elim (hnear ⟨k, hk, Or.inl ⟨h1, h2⟩⟩)
            · omega
          | succ m =>
            simp only [consEnv] at hdist
            exact hag.2 k m (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
              (hdist.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩))

private theorem agree_symm {fv r B : Nat} {ρ₁ ρ₂ : Nat → Nat}
    (h : Agree fv r B ρ₁ ρ₂) : Agree fv r B ρ₂ ρ₁ :=
  ⟨fun i hi hlt => (h.1 i hi hlt.symm).symm,
   fun i j hi hj hd => by
     rcases h.2 i j hi hj hd.symm with ⟨h1, h2, h3⟩
     exact ⟨h2, h1, h3.symm⟩⟩

private theorem agree_mono {fv₁ fv₂ r₁ r₂ B₁ B₂ : Nat} {ρ₁ ρ₂ : Nat → Nat}
    (hfv : fv₁ ≤ fv₂) (hr : r₁ ≤ r₂) (hB : B₁ ≤ B₂) (h : Agree fv₂ r₂ B₂ ρ₁ ρ₂) :
    Agree fv₁ r₁ B₁ ρ₁ ρ₂ :=
  ⟨fun i hi hlt => h.1 i (Nat.lt_of_lt_of_le hi hfv) (hlt.imp (fun h1 => by omega) (fun h1 => by omega)),
   fun i j hi hj hd => h.2 i j (Nat.lt_of_lt_of_le hi hfv) (Nat.lt_of_lt_of_le hj hfv)
     (hd.imp (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_trans h2 hr⟩) (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_trans h2 hr⟩))⟩

private def radSeq : Nat → Nat
  | 0 => 1
  | d + 1 => 3 * radSeq d + 1

private theorem radSeq_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) : radSeq d₁ ≤ radSeq d₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [radSeq]; omega

private def boundSeq (B : Nat) : Nat → Nat
  | 0 => B
  | d + 1 => boundSeq B d + 3 * radSeq d + 1

private theorem boundSeq_mono (B : Nat) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    boundSeq B d₁ ≤ boundSeq B d₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [boundSeq]; omega

private theorem sat2_succFinCofin_agree (φ : Form2) (hpred : IsPredicative φ)
    (σ : Nat → (Nat → Prop)) (B : Nat)
    (hconst : ∀ k, k < classVarBound φ → ∀ x y, B ≤ x → B ≤ y → (σ k x ↔ σ k y))
    (ρ₁ ρ₂ : Nat → Nat)
    (hag : Agree (setVarBound φ) (radSeq (setQuantDepth φ)) (boundSeq B (setQuantDepth φ)) ρ₁ ρ₂) :
    Sat2 succFinCofinModel ρ₁ σ φ ↔ Sat2 succFinCofinModel ρ₂ σ φ := by
  induction φ generalizing ρ₁ ρ₂ with
  | eqSet i j =>
    simp only [Sat2]
    have hi : i < setVarBound (.eqSet i j) := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)
    have hj : j < setVarBound (.eqSet i j) := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)
    constructor
    · intro h
      have h2 := hag.2 i j hi hj (Or.inl ⟨by rw [h]; exact Nat.le_refl _, by rw [h]; simp [setQuantDepth, radSeq]⟩)
      rw [h] at h2
      rcases h2 with ⟨_, hle, hsub⟩
      rw [Nat.sub_self] at hsub
      exact Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hsub.symm)
    · intro h
      have h2 := hag.2 i j hi hj (Or.inr ⟨by rw [h]; exact Nat.le_refl _, by rw [h]; simp [setQuantDepth, radSeq]⟩)
      rw [h] at h2
      rcases h2 with ⟨hle, _, hsub⟩
      rw [Nat.sub_self] at hsub
      exact Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hsub)
  | memSet i j =>
    simp only [Sat2, succFinCofinModel]
    have hi : i < setVarBound (.memSet i j) := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)
    have hj : j < setVarBound (.memSet i j) := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)
    constructor
    · intro h
      have h2 := hag.2 i j hi hj (Or.inl ⟨by omega, by simp [setQuantDepth, radSeq]; omega⟩)
      omega
    · intro h
      have h2 := hag.2 i j hi hj (Or.inr ⟨by omega, by simp [setQuantDepth, radSeq]; omega⟩)
      omega
  | memClass i k =>
    simp only [Sat2]
    have hi : i < setVarBound (.memClass i k) := Nat.lt_succ_self i
    have hk : k < classVarBound (.memClass i k) := Nat.lt_succ_self k
    by_cases hlt : ρ₁ i < B ∨ ρ₂ i < B
    · have heq := hag.1 i hi hlt
      rw [heq]
    · have h1 : B ≤ ρ₁ i := by omega
      have h2 : B ≤ ρ₂ i := by omega
      exact hconst k hk (ρ₁ i) (ρ₂ i) h1 h2
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [Sat2]
    have hφ := ihφ hpred.1
      (fun k hk => hconst k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))
      ρ₁ ρ₂
      (agree_mono (Nat.le_max_left _ _) (radSeq_mono (Nat.le_max_left _ _))
        (boundSeq_mono B (Nat.le_max_left _ _)) hag)
    have hψ := ihψ hpred.2
      (fun k hk => hconst k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))
      ρ₁ ρ₂
      (agree_mono (Nat.le_max_right _ _) (radSeq_mono (Nat.le_max_right _ _))
        (boundSeq_mono B (Nat.le_max_right _ _)) hag)
    rw [hφ, hψ]
  | allSet φ ih =>
    simp only [Sat2]
    have hfv : setVarBound φ ≤ setVarBound (.allSet φ) + 1 := by simp [setVarBound]; omega
    constructor
    · intro h a₂
      rcases agree_step (agree_symm hag) a₂ with ⟨a₁, ha1⟩
      exact (ih hpred hconst (consEnv a₁ ρ₁) (consEnv a₂ ρ₂)
        (agree_mono hfv (Nat.le_refl _) (Nat.le_refl _) (agree_symm ha1))).mp (h a₁)
    · intro h a₁
      rcases agree_step hag a₁ with ⟨a₂, ha2⟩
      exact (ih hpred hconst (consEnv a₁ ρ₁) (consEnv a₂ ρ₂)
        (agree_mono hfv (Nat.le_refl _) (Nat.le_refl _) ha2)).mpr (h a₂)
  | allClass _ => exact False.elim hpred

private theorem isPi1_zero_isPredicative {b : Bool} {φ : Form2} (h : ClassRank b 0 φ) :
    IsPredicative φ := by
  generalize hn : (0 : Nat) = n at h
  induction h with
  | pred hp => exact hp
  | mono _ => cases hn
  | lift _ => cases hn
  | imp _ _ ih1 ih2 => exact ⟨ih1 hn, ih2 hn⟩
  | allSet _ ih => exact ih hn
  | allClass _ => cases hn

private theorem classCutoff (σ : Nat → (Nat → Prop)) (hσ : ∀ k, succFinCofinModel.Classes (σ k)) :
    ∀ m : Nat, ∃ B : Nat, ∀ k, k < m → ∀ x y, B ≤ x → B ≤ y → (σ k x ↔ σ k y)
  | 0 => ⟨0, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | m + 1 => by
    rcases classCutoff σ hσ m with ⟨B₁, hB₁⟩
    rcases hσ m with ⟨N, hN⟩ | ⟨N, hN⟩
    · refine ⟨max B₁ N, fun k hk x y hx hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hB₁ k hlt x y (Nat.le_trans (Nat.le_max_left _ _) hx) (Nat.le_trans (Nat.le_max_left _ _) hy)
      · exact ⟨fun h => False.elim (hN x (Nat.le_trans (Nat.le_max_right _ _) hx) h),
               fun h => False.elim (hN y (Nat.le_trans (Nat.le_max_right _ _) hy) h)⟩
    · refine ⟨max B₁ N, fun k hk x y hx hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hB₁ k hlt x y (Nat.le_trans (Nat.le_max_left _ _) hx) (Nat.le_trans (Nat.le_max_left _ _) hy)
      · exact ⟨fun _ => hN y (Nat.le_trans (Nat.le_max_right _ _) hy),
               fun _ => hN x (Nat.le_trans (Nat.le_max_right _ _) hx)⟩

private theorem satPi1Comp0_succFinCofin : SatPi1Comp 0 succFinCofinModel := by
  intro φ hφ ρ σ hσ
  have hpred : IsPredicative φ := isPi1_zero_isPredicative hφ
  rcases classCutoff σ hσ (classVarBound φ) with ⟨B, hB⟩
  let r := radSeq (setQuantDepth φ)
  let B' := boundSeq B (setQuantDepth φ)
  let N := max B' (maxEnv ρ (setVarBound φ) + r + 1)
  have hconst_a : ∀ a b : Nat, N ≤ a → N ≤ b →
      (Sat2 succFinCofinModel (consEnv a ρ) σ φ ↔ Sat2 succFinCofinModel (consEnv b ρ) σ φ) := by
    intro a b ha hb
    apply sat2_succFinCofin_agree φ hpred σ B hB
    constructor
    · intro i hi hlt
      cases i with
      | zero => simp only [consEnv] at hlt; omega
      | succ _ => rfl
    · intro i j hi hj hd
      cases i with
      | zero =>
        cases j with
        | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [consEnv]⟩
        | succ k =>
          have hk : k < setVarBound φ := by omega
          have hle := le_maxEnv ρ (setVarBound φ) k hk
          simp only [consEnv] at hd
          omega
      | succ k =>
        cases j with
        | zero =>
          have hk : k < setVarBound φ := by omega
          have hle := le_maxEnv ρ (setVarBound φ) k hk
          simp only [consEnv] at hd
          omega
        | succ _ =>
          simp only [consEnv] at hd
          rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨h1, h1, rfl⟩
  refine ⟨fun a => Sat2 succFinCofinModel (consEnv a ρ) σ φ, ?_, fun _ => Iff.rfl⟩
  by_cases hN : Sat2 succFinCofinModel (consEnv N ρ) σ φ
  · right
    exact ⟨N, fun n hn => (hconst_a N n (Nat.le_refl N) hn).mp hN⟩
  · left
    exact ⟨N, fun n hn h => hN ((hconst_a N n (Nat.le_refl N) hn).mpr h)⟩

private theorem isPi1_1_evenPi1Form : IsPi1 1 evenPi1Form := by
  apply ClassRank.allClass
  apply ClassRank.pred
  simp [andF, notF, exSetF, IsPredicative]

private theorem sat2_evenPi1Form (a : Nat) (ρ : Nat → Nat) (σ : Nat → (Nat → Prop)) :
    Sat2 succFinCofinModel (consEnv a ρ) σ evenPi1Form ↔ a % 2 = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hodd
    let X : Nat → Prop := fun n => a < n ∨ n % 2 = 0
    have hXM : succFinCofinModel.Classes X := Or.inr ⟨a + 1, fun n hn => Or.inl (by omega)⟩
    have hXa : X a := by
      apply h X hXM
      rw [sat2_andF]
      constructor
      · intro (z : Nat) hz
        simp only [notF, Sat2] at hz
        rw [sat2_exSetF] at hz
        have hz0 : z = 0 := by
          cases z with
          | zero => rfl
          | succ k => exact False.elim (hz ⟨k, rfl⟩)
        subst hz0
        exact Or.inr rfl
      · intro x y z hpre
        rw [sat2_andF] at hpre
        rcases hpre with ⟨hxy, hyz⟩
        rw [sat2_andF] at hyz
        rcases hyz with ⟨hyz, hxX⟩
        simp only [Sat2, consEnv, succFinCofinModel] at hxy hyz hxX ⊢
        rcases hxX with hlt | hev
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    rcases hXa with hlt | hev
    · exact Nat.lt_irrefl a hlt
    · exact hodd hev
  · intro hev (X : Nat → Prop) _ hpre
    rw [sat2_andF] at hpre
    rcases hpre with ⟨hbase, hstep⟩
    have h0 : X 0 := by
      apply hbase (0 : Nat)
      simp only [notF, Sat2]
      rw [sat2_exSetF]
      rintro ⟨(k : Nat), hk⟩
      simp only [Sat2, consEnv, succFinCofinModel] at hk
      omega
    have h2 : ∀ n : Nat, X n → X (n + 2) := fun n hn => by
      have hs := hstep n (n + 1) (n + 2)
      apply hs
      rw [sat2_andF]
      refine ⟨rfl, (sat2_andF _ _ _ _ _).mpr ⟨rfl, hn⟩⟩
    have hrec : ∀ k : Nat, X (2 * k) := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih =>
        have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2k]
        exact h2 (2 * k) ih
    have ha : a = 2 * (a / 2) := by omega
    rw [ha]
    exact hrec (a / 2)

private theorem not_satPi1Comp1_succFinCofin : ¬ SatPi1Comp 1 succFinCofinModel := by
  intro hcomp
  rcases hcomp evenPi1Form isPi1_1_evenPi1Form (fun _ => (0 : Nat)) (fun _ _ => False)
    (fun _ => Or.inl ⟨0, fun _ _ h => h⟩) with ⟨X, hXM, hX⟩
  rcases hXM with ⟨N, hN⟩ | ⟨N, hN⟩
  · have hev : X (2 * N) := (hX (2 * N)).mpr ((sat2_evenPi1Form _ _ _).mpr (by omega))
    exact hN (2 * N) (by omega) hev
  · have hodd : X (2 * N + 1) := hN (2 * N + 1) (by omega)
    have hmod := (sat2_evenPi1Form _ _ _).mp ((hX (2 * N + 1)).mp hodd)
    omega

/-! ### Part 5: Coded Submodel Diagonalization & Concrete `M^Π_0` -/

private theorem not_codedModel_diagClass (M : Model2) (E : M.SetDom → M.SetDom → Prop) :
    ¬ (codedModel M E).Classes (diagClass E) := by
  rintro ⟨a, ha⟩
  have h : ¬ E a a ↔ E a a := ha a
  exact (fun hx => (h.mpr hx) hx) (h.mp (fun hx => (h.mpr hx) hx))

private noncomputable def encodeFin (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := encodeFin P n
    if @decide (P n) (Classical.propDecidable (P n)) then prev ||| (2 ^ n) else prev

private theorem testBit_encodeFin (P : Nat → Prop) (n x : Nat) :
    Nat.testBit (encodeFin P n) x = true ↔ x < n ∧ P x := by
  induction n with
  | zero => simp [encodeFin]
  | succ k ih =>
    simp only [encodeFin]
    by_cases hPk : P k
    · have hd : @decide (P k) (Classical.propDecidable (P k)) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hPk
      simp only [hd, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih, testBit_two_pow_iff]
      constructor
      · rintro (⟨hlt, hx⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hlt, hx⟩
        · exact ⟨Nat.lt_succ_self x, hPk⟩
      · rintro ⟨hlt, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr rfl
    · have hd : @decide (P k) (Classical.propDecidable (P k)) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hPk
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨hlt, hx⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hx⟩
      · rintro ⟨hlt, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact ⟨h, hx⟩
        · exact False.elim (hPk hx)

private theorem coded_finCofin_classes_iff (X : Nat → Prop) :
    (codedModel succFullModel finCofinCode).Classes X ↔ succFinCofinModel.Classes X := by
  constructor
  · rintro ⟨(c : Nat), hc⟩
    by_cases hev : c % 2 = 0
    · left
      refine ⟨c / 2, fun n hn hXn => ?_⟩
      have hbit : Nat.testBit (c / 2) n = true := by
        have h := (hc n).mp hXn
        simp only [finCofinCode, hev, ↓reduceIte] at h
        exact h
      have hlt := lt_of_testBit_true hbit
      omega
    · right
      refine ⟨c / 2, fun n hn => ?_⟩
      apply (hc n).mpr
      simp only [finCofinCode, hev, ↓reduceIte]
      cases hbit : Nat.testBit (c / 2) n with
      | false => rfl
      | true =>
        have hlt := lt_of_testBit_true hbit
        omega
  · rintro (⟨N, hN⟩ | ⟨N, hN⟩)
    · refine ⟨2 * encodeFin X N, fun (x : Nat) => ?_⟩
      have hmod : (2 * encodeFin X N) % 2 = 0 := by omega
      have hdiv : (2 * encodeFin X N) / 2 = encodeFin X N := by omega
      change X x ↔ if (2 * encodeFin X N) % 2 = 0 then Nat.testBit ((2 * encodeFin X N) / 2) x = true else Nat.testBit ((2 * encodeFin X N) / 2) x = false
      rw [if_pos hmod, hdiv, testBit_encodeFin]
      constructor
      · intro hx
        apply Classical.byContradiction; intro hnot
        have hge : N ≤ x := by
          apply Classical.byContradiction; intro hlt
          exact hnot ⟨Nat.lt_of_not_ge hlt, hx⟩
        exact hN x hge hx
      · rintro ⟨_, hx⟩; exact hx
    · refine ⟨2 * encodeFin (fun x => ¬ X x) N + 1, fun (x : Nat) => ?_⟩
      have hmod : (2 * encodeFin (fun x => ¬ X x) N + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * encodeFin (fun x => ¬ X x) N + 1) / 2 = encodeFin (fun x => ¬ X x) N := by omega
      change X x ↔ if (2 * encodeFin (fun x => ¬ X x) N + 1) % 2 = 0 then Nat.testBit ((2 * encodeFin (fun x => ¬ X x) N + 1) / 2) x = true else Nat.testBit ((2 * encodeFin (fun x => ¬ X x) N + 1) / 2) x = false
      rw [if_neg hmod, hdiv]
      constructor
      · intro hx
        cases hbit : Nat.testBit (encodeFin (fun x => ¬ X x) N) x
        · rfl
        · rcases (testBit_encodeFin _ N x).mp hbit with ⟨_, hnx⟩
          exact False.elim (hnx hx)
      · intro hbit
        apply Classical.byContradiction; intro hnx
        by_cases hlt : x < N
        · have ht := (testBit_encodeFin (fun x => ¬ X x) N x).mpr ⟨hlt, hnx⟩
          rw [hbit] at ht
          cases ht
        · exact hnx (hN x (Nat.le_of_not_lt hlt))

private theorem sat2_coded_iff_succFinCofin (φ : Form2) (ρ : Nat → Nat) (σ : Nat → (Nat → Prop)) :
    Sat2 (codedModel succFullModel finCofinCode) ρ σ φ ↔ Sat2 succFinCofinModel ρ σ φ := by
  induction φ generalizing ρ σ with
  | eqSet _ _ => exact Iff.rfl
  | memSet _ _ => exact Iff.rfl
  | memClass _ _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [Sat2]
    rw [ihφ ρ σ, ihψ ρ σ]
  | allSet φ ih =>
    simp only [Sat2]
    exact ⟨fun h a => (ih (consEnv a ρ) σ).mp (h a), fun h a => (ih (consEnv a ρ) σ).mpr (h a)⟩
  | allClass φ ih =>
    simp only [Sat2]
    constructor
    · intro h X hX
      exact (ih ρ (consEnv X σ)).mp (h X ((coded_finCofin_classes_iff X).mpr hX))
    · intro h X hX
      exact (ih ρ (consEnv X σ)).mpr (h X ((coded_finCofin_classes_iff X).mp hX))

private theorem part5 :
    (∀ (M : Model2) (E : M.SetDom → M.SetDom → Prop),
      ¬ (codedModel M E).Classes (diagClass E)) ∧
    (∀ (n : Nat) (M : Model2) (E : M.SetDom → M.SetDom → Prop),
      SatPi1Comp (n + 1) M →
      (∃ (φ : Form2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
        IsSigma1 (n + 1) φ ∧ (∀ k, M.Classes (σ k)) ∧
        ∀ x : M.SetDom, E x x ↔ Sat2 M (consEnv x ρ) σ φ) →
      M.Classes (diagClass E) ∧ ¬ (codedModel M E).Classes (diagClass E)) ∧
    (SatFullMKComp succFullModel ∧
     SatPi1Comp 0 (codedModel succFullModel finCofinCode) ∧
     ¬ SatPi1Comp 1 (codedModel succFullModel finCofinCode)) := by
  refine ⟨not_codedModel_diagClass, ?_, ?_⟩
  · intro n M E hcomp ⟨φ, ρ, σ, hSig, hσ, hE⟩
    have hnotPi : IsPi1 (n + 1) (notF φ) := ClassRank.imp hSig (ClassRank.pred trivial)
    rcases hcomp (notF φ) hnotPi ρ σ hσ with ⟨X, hXM, hX⟩
    have hXeq : X = diagClass E := by
      funext x
      apply propext
      rw [hX x]
      simp only [notF, Sat2, diagClass]
      exact not_congr (hE x).symm
    rw [hXeq] at hXM
    exact ⟨hXM, not_codedModel_diagClass M E⟩
  · refine ⟨fun φ ρ σ _ => ⟨fun a => Sat2 succFullModel (consEnv a ρ) σ φ, trivial, fun _ => Iff.rfl⟩,
            ?_, ?_⟩
    · intro φ hφ ρ σ hσ
      rcases satPi1Comp0_succFinCofin φ hφ ρ σ (fun k => (coded_finCofin_classes_iff _).mp (hσ k))
        with ⟨X, hXM, hX⟩
      refine ⟨X, (coded_finCofin_classes_iff X).mpr hXM, fun a => ?_⟩
      exact (hX a).trans (sat2_coded_iff_succFinCofin φ (consEnv a ρ) σ).symm
    · intro hcomp
      apply not_satPi1Comp1_succFinCofin
      intro φ hφ ρ σ hσ
      rcases hcomp φ hφ ρ σ (fun k => (coded_finCofin_classes_iff _).mpr (hσ k)) with ⟨X, hXM, hX⟩
      refine ⟨X, (coded_finCofin_classes_iff X).mp hXM, fun a => ?_⟩
      exact (hX a).trans (sat2_coded_iff_succFinCofin φ (consEnv a ρ) σ)

end OMA.S_mo_137832.Proof

theorem OMA.solution : type_of% @OMA.S_mo_137832.main :=
  ⟨⟨OMA.S_mo_137832.Proof.exists_isPi1,
    OMA.S_mo_137832.Proof.satPi1Comp_mono,
    OMA.S_mo_137832.Proof.satPi1Comp_iff_satSigma1Comp,
    OMA.S_mo_137832.Proof.satFullMKComp_iff⟩,
   ⟨OMA.S_mo_137832.Proof.soundness,
    OMA.S_mo_137832.Proof.compactness⟩,
   OMA.S_mo_137832.Proof.part3,
   ⟨OMA.S_mo_137832.Proof.isPi1_1_evenPi1Form,
    OMA.S_mo_137832.Proof.satPi1Comp0_succFinCofin,
    OMA.S_mo_137832.Proof.not_satPi1Comp1_succFinCofin⟩,
   OMA.S_mo_137832.Proof.part5⟩
