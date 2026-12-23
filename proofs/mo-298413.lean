import OMAStatements.S_mo_298413
import Mathlib

-- Problem: mo-298413
-- Upstream: https://mathoverflow.net/questions/298413
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits Simplicial Opposite

universe u

namespace OMA.P_mo_298413

open OMA.S_mo_298413

/-- Moore's horn filling argument, as a statement about abelian groups. -/
lemma fill {n : ℕ} {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d : Fin (n + 3) → A →+ B) (e : Fin (n + 2) → B →+ C)
    (s : Fin (n + 2) → B →+ A) (t : Fin (n + 1) → C →+ B)
    (dd : ∀ (a b : Fin (n + 2)), a ≤ b → ∀ w, e a (d b.succ w) = e b (d a.castSucc w))
    (ds1 : ∀ c z, d (Fin.castSucc c) (s c z) = z)
    (ds2 : ∀ c z, d (Fin.succ c) (s c z) = z)
    (ds3 : ∀ (a : Fin (n + 2)) (b : Fin (n + 1)), a ≤ b.castSucc → ∀ z,
      d a.castSucc (s b.succ z) = t b (e a z))
    (ds4 : ∀ (a : Fin (n + 2)) (b : Fin (n + 1)), b.castSucc < a → ∀ z,
      d a.succ (s b.castSucc z) = t b (e a z))
    (i : Fin (n + 3)) (x : Fin (n + 3) → B)
    (hx : ∀ (a b : Fin (n + 2)), a ≤ b → a.castSucc ≠ i → b.succ ≠ i →
      e b (x a.castSucc) = e a (x b.succ)) :
    ∃ w, ∀ j, j ≠ i → d j w = x j := by
  have h1 : ∀ r : ℕ, r ≤ i.val → ∃ w, ∀ j : Fin (n + 3), j.val < r → d j w = x j := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨0, fun j hj => absurd hj (by omega)⟩
    | succ r ih =>
      intro hr
      obtain ⟨w, hw⟩ := ih (by omega)
      have hi := i.isLt
      let c : Fin (n + 2) := ⟨r, by omega⟩
      refine ⟨w + s c (x c.castSucc - d c.castSucc w), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 2), j = a.castSucc := ⟨⟨j.val, by omega⟩, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), c = b.succ :=
          ⟨⟨r - 1, by omega⟩, Fin.ext (by simp [c]; omega)⟩
        have hbv : r = b.val + 1 := congrArg Fin.val hb
        simp only [Fin.val_castSucc] at h
        have hab : a ≤ b.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; omega
        have hz : e a (x c.castSucc - d c.castSucc w) = 0 := by
          have h2 : c.castSucc = b.castSucc.succ := by rw [hb]; rfl
          rw [h2, map_sub, dd a _ hab, hw _ (by simpa using h), hx a _ hab, sub_self]
          · intro h; have := congrArg Fin.val h; simp at this; omega
          · intro h; have := congrArg Fin.val h; simp at this; omega
        rw [map_add, hw _ (by simpa using h)]
        rw [hb] at hz ⊢
        rw [ds3 a b hab, hz, map_zero, add_zero]
      · obtain rfl : j = c.castSucc := Fin.ext h
        rw [map_add, ds1]; abel
  have h2 : ∀ m : ℕ, m + i.val ≤ n + 2 →
      ∃ w, ∀ j : Fin (n + 3), (j.val < i.val ∨ n + 2 < j.val + m) → d j w = x j := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨w, hw⟩ := h1 i.val le_rfl
      exact ⟨w, fun j hj => hw j (by have := j.isLt; omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨w, hw⟩ := ih (by omega)
      let c : Fin (n + 2) := ⟨n + 1 - m, by omega⟩
      have hc : c.val = n + 1 - m := rfl
      refine ⟨w + s c (x c.succ - d c.succ w), fun j hj => ?_⟩
      have hjl := j.isLt
      by_cases hjc : j = c.succ
      · subst hjc
        rw [map_add, ds2]; abel
      have hjc' : j.val ≠ c.val + 1 := fun h => hjc (Fin.ext h)
      have hj' : j.val < i.val ∨ n + 2 < j.val + m := by omega
      rcases hj' with h | h
      · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 2), j = a.castSucc := ⟨⟨j.val, by omega⟩, rfl⟩
        simp only [Fin.val_castSucc] at h
        obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), c = b.succ :=
          ⟨⟨n - m, by omega⟩, Fin.ext (by simp [c]; omega)⟩
        have hbv : c.val = b.val + 1 := congrArg Fin.val hb
        have hab : a ≤ b.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; omega
        have hac : a ≤ c := by rw [Fin.le_def]; omega
        have hz : e a (x c.succ - d c.succ w) = 0 := by
          rw [map_sub, dd a _ hac, hw _ (Or.inl (by simpa using h)), hx a _ hac, sub_self]
          · intro h; have := congrArg Fin.val h; simp at this; omega
          · intro h; have := congrArg Fin.val h; simp at this; omega
        rw [map_add, hw _ (Or.inl (by simpa using h))]
        rw [hb] at hz ⊢
        rw [ds3 a b hab, hz, map_zero, add_zero]
      · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 2), j = a.succ :=
          ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        simp only [Fin.val_succ] at h hjc'
        have hal := a.isLt
        obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), c = b.castSucc :=
          ⟨⟨n + 1 - m, by omega⟩, rfl⟩
        have hbv : c.val = b.val := congrArg Fin.val hb
        have hab : b.castSucc < a := by
          rw [Fin.lt_def, Fin.val_castSucc]; omega
        have hba : b.succ ≤ a := by
          rw [Fin.le_def, Fin.val_succ]; omega
        have hwa := hw a.succ (Or.inr (by simpa using h))
        have hz : e a (x c.succ - d c.succ w) = 0 := by
          have h2 : c.succ = b.succ.castSucc := by rw [hb]; rfl
          rw [h2, map_sub, ← dd _ a hba, hwa, hx _ a hba, sub_self]
          · intro h; have := congrArg Fin.val h; simp at this; omega
          · intro h; have := congrArg Fin.val h; simp at this; omega
        rw [map_add, hwa]
        rw [hb] at hz ⊢
        rw [ds4 a b hab, hz, map_zero, add_zero]
  obtain ⟨w, hw⟩ := h2 (n + 2 - i.val) (by have := i.isLt; omega)
  refine ⟨w, fun j hj => hw j ?_⟩
  have : j.val ≠ i.val := fun h => hj (Fin.ext h)
  have := i.isLt
  omega

lemma kan (X : SCR.{u}) : SSet.KanComplex (underlying.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  suffices h : ∃ w : X _⦋n + 1⦌, ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      (X.δ j).hom w = SSet.yonedaEquiv (f j hj) by
    obtain ⟨w, hw⟩ := h
    refine ⟨SSet.yonedaEquiv.symm w, fun j hj => ?_⟩
    exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := underlying.obj X) w j).trans
      ((Equiv.symm_apply_eq _).2 (hw j hj))
  obtain _ | n := n
  · obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ k, k ≠ i → k = j := by
      clear hf f
      revert i
      decide
    by_cases hji : j = i
    · exact ⟨0, fun k hk => absurd ((hj k hk).trans hji) hk⟩
    · refine ⟨(X.σ 0).hom (SSet.yonedaEquiv (f j hji)), fun k hk => ?_⟩
      obtain rfl := hj k hk
      have : X.σ (0 : Fin 1) ≫ X.δ k = 𝟙 _ := by
        fin_cases k
        · exact X.δ_comp_σ_self (i := (0 : Fin 1))
        · exact X.δ_comp_σ_succ (i := (0 : Fin 1))
      exact congrArg (fun g => g.hom (SSet.yonedaEquiv (f k hji))) this
  · rw [SSet.horn.isCompatible_iff] at hf
    classical
    let x : Fin (n + 3) → X _⦋n + 1⦌ := fun j =>
      if h : j ≠ i then SSet.yonedaEquiv (f j h) else 0
    have hxj : ∀ j (h : j ≠ i), x j = SSet.yonedaEquiv (f j h) := fun j h => dif_pos h
    obtain ⟨w, hw⟩ := fill (n := n)
      (fun j => (X.δ j).hom.toAddMonoidHom) (fun j => (X.δ j).hom.toAddMonoidHom)
      (fun j => (X.σ j).hom.toAddMonoidHom) (fun j => (X.σ j).hom.toAddMonoidHom)
      (fun a b h w => congrArg (fun g => g.hom w) (X.δ_comp_δ h))
      (fun c z => congrArg (fun g => g.hom z) (X.δ_comp_σ_self (i := c)))
      (fun c z => congrArg (fun g => g.hom z) (X.δ_comp_σ_succ (i := c)))
      (fun a b h z => congrArg (fun g => g.hom z) (X.δ_comp_σ_of_le h))
      (fun a b h z => congrArg (fun g => g.hom z) (X.δ_comp_σ_of_gt h))
      i x (by
        intro a b hab ha hb
        rw [hxj _ ha, hxj _ hb]
        have h := congrArg SSet.yonedaEquiv (hf a.castSucc b.succ ha hb
          (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; rw [Fin.le_def] at hab; omega))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
        simp only [Fin.pred_succ, Fin.castPred_castSucc] at h
        exact h)
    exact ⟨w, fun j hj => (hw j hj).trans (hxj j hj)⟩

noncomputable def freeS : SSet.{u} ⥤ SCR.{u} :=
  (Functor.whiskeringRight _ _ _).obj CommRingCat.free.{u}

noncomputable def adjS : freeS.{u} ⊣ underlying.{u} :=
  CommRingCat.adj.{u}.whiskerRight _

/-- The generating cofibrations. -/
noncomputable def gen : MorphismProperty SCR.{u} :=
  .ofHoms (fun n : ℕ => freeS.map (SSet.boundary.{u} n).ι)

lemma gen_rlp : gen.{u}.rlp = IsTrivialFibration.{u} := by
  ext X Y p
  constructor
  · rintro h _ _ _ ⟨n⟩
    exact (adjS.hasLiftingProperty_iff _ _).1 (h _ ⟨n⟩)
  · rintro h _ _ _ ⟨n⟩
    exact (adjS.hasLiftingProperty_iff _ _).2 (h _ ⟨n⟩)

lemma small : MorphismProperty.HasSmallObjectArgument.{u} gen.{u} := by
  letI := Cardinal.fact_isRegular_aleph0.{u}
  letI := Cardinal.orderBotAleph0OrdToType.{u}
  have hacc : underlying.{u}.IsCardinalAccessible Cardinal.aleph0.{u} := by
    constructor
    intro J _ hJ
    have : IsFiltered J := (isCardinalFiltered_aleph0_iff J).1 hJ
    have : PreservesColimitsOfShape J (forget CommRingCat.{u}) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    exact whiskeringRight_preservesColimitsOfShape _
  refine ⟨Cardinal.aleph0.{u}, inferInstance, inferInstance, ?_⟩
  exact
    { isSmall := MorphismProperty.isSmall_ofHoms ..
      preservesColimit := by
        intro A B X Y i hi f hf
        have : IsCardinalPresentable A Cardinal.aleph0.{u} := by
          obtain ⟨n⟩ := hi
          have : IsCardinalPresentable (SSet.boundary.{u} n : SSet.{u}) Cardinal.aleph0.{u} :=
            inferInstanceAs (IsFinitelyPresentable.{u} _)
          exact adjS.isCardinalPresentable_leftAdjoint_obj _ _
        infer_instance }

theorem final :
    (∀ A : SCR.{u}, SSet.KanComplex (underlying.obj A)) ∧
      ∃ (Q : SCR.{u} ⥤ SCR.{u}) (q : Q ⟶ 𝟭 SCR.{u}),
        ∀ A : SCR.{u}, IsCofibrant (Q.obj A) ∧ IsTrivialFibration (q.app A) := by
  refine ⟨kan, ?_⟩
  have := small.{u}
  have hD : MorphismProperty.HasFunctorialFactorization
      IsTrivialFibration.{u}.llp IsTrivialFibration.{u} := by
    rw [← gen_rlp]
    infer_instance
  let D := MorphismProperty.functorialFactorizationData
    IsTrivialFibration.{u}.llp IsTrivialFibration.{u}
  let F : SCR.{u} ⥤ Arrow SCR.{u} :=
    { obj := fun A => Arrow.mk (initial.to A)
      map := fun f => Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)
      map_id := fun A => by ext <;> simp
      map_comp := fun f g => by ext <;> simp }
  let q : F ⋙ D.Z ⟶ 𝟭 SCR.{u} :=
    { app := fun A => D.p.app (F.obj A)
      naturality := fun A B f => D.p.naturality (F.map f) }
  refine ⟨F ⋙ D.Z, q, fun A => ⟨?_, ?_⟩⟩
  · have h := D.hi (F.obj A)
    have e : D.i.app (F.obj A) = initial.to (D.Z.obj (F.obj A)) := initial.hom_ext _ _
    rw [e] at h
    exact h
  · exact D.hp (F.obj A)

end OMA.P_mo_298413

theorem OMA.solution : type_of% @OMA.S_mo_298413.main := by
  exact OMA.P_mo_298413.final
