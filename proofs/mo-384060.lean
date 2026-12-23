import OMAStatements.S_mo_384060
import Mathlib.Tactic

open OMA.S_mo_384060

theorem W15t_shift_iff (T : TriCat) (X Y : T.Obj) :
    T.HomZero X (T.unshift Y) ↔ T.HomZero (T.shift X) Y := by
  have h := T.hom_shift X (T.unshift Y)
  rw [T.shift_unshift] at h
  exact h.symm

theorem W15t_L1 (T : TriCat) {A M N : T.Obj} (h : T.DistTri A M N)
    (h1 : T.HomZero M N) (h2 : T.HomZero (T.shift A) N) : A = M :=
  T.tri_eq_of_zero_right _ _ _ h (T.tri_hom_left _ _ _ N (T.tri_rot _ _ _ h) h1 h2)

theorem W15t_L2 (T : TriCat) {A M N : T.Obj} (h : T.DistTri A M N)
    (h1 : T.HomZero A M) (h2 : T.HomZero A (T.unshift N)) : M = N :=
  T.tri_eq_of_zero_left _ _ _ h (T.tri_hom_right _ _ _ A (T.tri_rot_inv _ _ _ h) h2 h1)

theorem W15t_unshift_inj (T : TriCat) {X Y : T.Obj} (h : T.unshift X = T.unshift Y) : X = Y := by
  rw [← T.shift_unshift X, h, T.shift_unshift]

theorem W15t_p1a (T : TriCat) (t : TStructure T) :
    ∀ X, t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y) := by
  intro X
  refine ⟨fun hU Y hV => t.orth X Y hU hV, fun h => ?_⟩
  obtain ⟨A, B, hA, hB, htri⟩ := t.trunc X
  have : A = X := W15t_L1 T htri (h B hB) (t.orth _ _ (t.U_shift A hA) hB)
  rw [← this]; exact hA

theorem W15t_p1b (T : TriCat) (t : TStructure T) :
    ∀ Y, t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y := by
  intro Y
  refine ⟨fun hV X hU => (W15t_shift_iff T X Y).mp (t.orth X Y hU hV), fun h => ?_⟩
  obtain ⟨A, B, hA, hB, htri⟩ := t.trunc (T.unshift Y)
  have e : T.unshift Y = T.unshift B :=
    W15t_L2 T htri ((W15t_shift_iff T A Y).mpr (h A hA)) (t.orth A _ hA (t.V_unshift B hB))
  rw [W15t_unshift_inj T e]; exact hB

theorem W15t_p1 (T : TriCat) (t : TStructure T) :
      (∀ X, t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y)) ∧
      (∀ Y, t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y) ∧
      CoprodClosed T t.U ∧
      (∀ (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀),
        (∀ C, T₀ C → T₀ (T.unshift C)) →
        (Extends t t₀ ↔
          ∀ C, T₀ C → ∀ A B, t₀.U₀ A → t₀.V₀ B →
            T.DistTri A C (T.unshift B) → t.U A ∧ t.V B)) := by
  refine ⟨W15t_p1a T t, W15t_p1b T t, ?_, ?_⟩
  · intro I f hf
    rw [W15t_p1a T t]
    intro Y hY
    rw [T.hom_coprod_left]
    intro i
    exact t.orth _ _ (hf i) hY
  · intro T₀ t₀ hT₀
    constructor
    · rintro ⟨hU, hV⟩ C _ A B hA hB _
      exact ⟨(hU A (t₀.U₀_sub A hA)).mpr hA, (hV B (t₀.V₀_sub B hB)).mpr hB⟩
    · intro h
      refine ⟨fun C hC => ⟨fun hUC => ?_, fun hU₀C => ?_⟩,
        fun C hC => ⟨fun hVC => ?_, fun hV₀C => ?_⟩⟩
      · obtain ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ C hC
        obtain ⟨hUA, hVB⟩ := h C hC A B hA hB htri
        have : A = C := W15t_L1 T htri (t.orth C B hUC hVB) (t.orth _ _ (t.U_shift A hUA) hVB)
        rw [← this]; exact hA
      · obtain ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ C hC
        obtain ⟨hUA, hVB⟩ := h C hC A B hA hB htri
        have : A = C :=
          W15t_L1 T htri (t₀.orth₀ C B hU₀C hB) (t.orth _ _ (t.U_shift A hUA) hVB)
        rw [← this]; exact hUA
      · obtain ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ (T.unshift C) (hT₀ C hC)
        obtain ⟨hUA, hVB⟩ := h _ (hT₀ C hC) A B hA hB htri
        have e : T.unshift C = T.unshift B :=
          W15t_L2 T htri (t.orth A C hUA hVC) (t.orth A _ hUA (t.V_unshift B hVB))
        rw [W15t_unshift_inj T e]; exact hB
      · obtain ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ (T.unshift C) (hT₀ C hC)
        obtain ⟨hUA, hVB⟩ := h _ (hT₀ C hC) A B hA hB htri
        have e : T.unshift C = T.unshift B :=
          W15t_L2 T htri (t₀.orth₀ A C hA hV₀C) (t.orth A _ hUA (t.V_unshift B hVB))
        rw [W15t_unshift_inj T e]; exact hVB

theorem W15t_vmin_sub (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
    (t : TStructure T) (hsm : IsSmashing t) (hext : Extends t t₀) :
    ∀ Y, Vmin t₀ Y → t.V Y := by
  intro Y hY
  induction hY with
  | of_base h => exact (hext.2 _ (t₀.V₀_sub _ h)).mpr h
  | of_unshift _ ih => exact t.V_unshift _ ih
  | of_ext htri _ _ ihA ihC =>
    rw [W15t_p1b T t]
    intro X hX
    exact T.tri_hom_right _ _ _ _ htri ((W15t_p1b T t _).mp ihA X hX)
      ((W15t_p1b T t _).mp ihC X hX)
  | of_coprod _ ih => exact hsm _ _ ih

theorem W15t_v_sub_vcg (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
    (t : TStructure T) (hext : Extends t t₀) :
    ∀ Y, t.V Y → Vcg t₀ Y := by
  intro Y hY C hC
  exact (W15t_p1b T t Y).mp hY C ((hext.1 C (t₀.U₀_sub C hC)).mpr hC)

theorem W15t_p2 (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
      (hc : ∀ C, T₀ C → IsCompact T C) (hs : ∀ C, T₀ C → T₀ (T.shift C)) :
      CoprodClosed T (Vcg t₀) ∧
      (∀ t : TStructure T, IsSmashing t → Extends t t₀ →
        (∀ X, Ucg t₀ X → t.U X) ∧
        (∀ X, t.U X → Umax t₀ X) ∧
        (∀ Y, Vmin t₀ Y → t.V Y) ∧
        (∀ Y, t.V Y → Vcg t₀ Y)) := by
  refine ⟨fun I f hf C hC => (hc _ (hs C (t₀.U₀_sub C hC)) I f).mpr (fun i => hf i C hC),
    fun t hsm hext => ⟨?_, ?_, W15t_vmin_sub T T₀ t₀ t hsm hext, W15t_v_sub_vcg T T₀ t₀ t hext⟩⟩
  · intro X hX
    rw [W15t_p1a T t]
    intro Y hY
    exact hX Y (W15t_v_sub_vcg T T₀ t₀ t hext Y hY)
  · intro X hX Y hY
    exact t.orth X Y hX (W15t_vmin_sub T T₀ t₀ t hsm hext Y hY)

theorem W15t_uniq (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
    (h : ∀ Y, Vcg t₀ Y → Vmin t₀ Y) (t₁ t₂ : TStructure T)
    (hs₁ : IsSmashing t₁) (he₁ : Extends t₁ t₀) (hs₂ : IsSmashing t₂) (he₂ : Extends t₂ t₀) :
    TStructEq t₁ t₂ := by
  have hV : ∀ Y, t₁.V Y ↔ t₂.V Y := fun Y =>
    ⟨fun hY => W15t_vmin_sub T T₀ t₀ t₂ hs₂ he₂ Y (h Y (W15t_v_sub_vcg T T₀ t₀ t₁ he₁ Y hY)),
     fun hY => W15t_vmin_sub T T₀ t₀ t₁ hs₁ he₁ Y (h Y (W15t_v_sub_vcg T T₀ t₀ t₂ he₂ Y hY))⟩
  refine ⟨fun X => ?_, hV⟩
  rw [W15t_p1a T t₁, W15t_p1a T t₂]
  exact ⟨fun hX Y hY => hX Y ((hV Y).mpr hY), fun hX Y hY => hX Y ((hV Y).mp hY)⟩

theorem W15t_p3 (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀) :
      ((∀ Y, Vcg t₀ Y → Vmin t₀ Y) →
        ∀ t₁ t₂ : TStructure T,
          IsSmashing t₁ → Extends t₁ t₀ →
          IsSmashing t₂ → Extends t₂ t₀ →
          TStructEq t₁ t₂) ∧
      (∀ t_cg t_max : TStructure T,
        (∀ Y, t_cg.V Y ↔ Vcg t₀ Y) →
        (∀ Y, t_max.V Y ↔ Vmin t₀ Y) →
        IsSmashing t_cg → Extends t_cg t₀ →
        IsSmashing t_max → Extends t_max t₀ →
        ((∀ t₁ t₂ : TStructure T,
            IsSmashing t₁ → Extends t₁ t₀ →
            IsSmashing t₂ → Extends t₂ t₀ →
            TStructEq t₁ t₂) ↔
         (∀ Y, Vcg t₀ Y ↔ Vmin t₀ Y))) := by
  refine ⟨fun h => W15t_uniq T T₀ t₀ h, ?_⟩
  intro t_cg t_max hcg hmax hs₁ he₁ hs₂ he₂
  constructor
  · intro hu Y
    have := (hu t_cg t_max hs₁ he₁ hs₂ he₂).2 Y
    rw [hcg, hmax] at this
    exact this
  · intro heq
    exact W15t_uniq T T₀ t₀ (fun Y hY => (heq Y).mp hY)

def W15t_unitCat : TriCat where
  Obj := Unit
  zero := ()
  shift := id
  unshift := id
  HomZero := fun _ _ => True
  DistTri := fun _ _ _ => True
  Coprod := fun _ _ => ()
  shift_unshift := fun _ => rfl
  unshift_shift := fun _ => rfl
  shift_zero := rfl
  hom_zero_left := fun _ => trivial
  hom_zero_right := fun _ => trivial
  hom_shift := fun _ _ => Iff.rfl
  tri_rot := fun _ _ _ _ => trivial
  tri_rot_inv := fun _ _ _ _ => trivial
  tri_triv_l := fun _ => trivial
  tri_triv_r := fun _ => trivial
  tri_hom_left := fun _ _ _ _ _ _ _ => trivial
  tri_hom_right := fun _ _ _ _ _ _ _ => trivial
  tri_eq_of_zero_right := fun _ _ _ _ _ => rfl
  tri_eq_of_zero_left := fun _ _ _ _ _ => rfl
  hom_coprod_left := fun _ _ _ => ⟨fun _ _ => trivial, fun _ => trivial⟩

theorem W15t_p4 :
    ∃ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀) (t : TStructure T),
      IsCompactlyGenerated T T₀ ∧
      IsSmashing t ∧ Extends t t₀ ∧
      ∀ t' : TStructure T, IsSmashing t' → Extends t' t₀ → TStructEq t' t := by
  refine ⟨W15t_unitCat, fun _ => True,
    { U₀ := fun _ => True, V₀ := fun _ => True, U₀_sub := fun _ _ => trivial,
      V₀_sub := fun _ _ => trivial, U₀_shift := fun _ _ => trivial,
      V₀_unshift := fun _ _ => trivial, orth₀ := fun _ _ _ _ => trivial,
      trunc₀ := fun _ _ => ⟨(), (), trivial, trivial, trivial⟩ },
    { U := fun _ => True, V := fun _ => True, U_shift := fun _ _ => trivial,
      V_unshift := fun _ _ => trivial, orth := fun _ _ _ _ => trivial,
      trunc := fun _ => ⟨(), (), trivial, trivial, trivial⟩ }, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ => trivial⟩, fun _ _ => trivial⟩
  · intro _ _ _; trivial
  · exact ⟨fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩,
      fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  · intro t' _ he
    exact ⟨fun X => ⟨fun _ => trivial, fun _ => (he.1 X trivial).mpr trivial⟩,
      fun X => ⟨fun _ => trivial, fun _ => (he.2 X trivial).mpr trivial⟩⟩

def W15t_H (X Y : Fin 3) : Prop := X = 0 ∨ Y = 0 ∨ (X = 2 ∧ Y = 1)

def W15t_D (A B C : Fin 3) : Prop := (A = B ∧ C = 0) ∨ (B = 0 ∧ C = A) ∨ (A = 0 ∧ B = C)

open Classical in
noncomputable def W15t_cop (I : Type) (f : I → Fin 3) : Fin 3 :=
  if ∃ i, f i = 1 then 1 else if ∃ i, f i = 2 then 2 else 0

theorem W15t_cases (X : Fin 3) : X = 0 ∨ X = 1 ∨ X = 2 := by
  revert X; decide

theorem W15t_H0 (W : Fin 3) : W15t_H 0 W := Or.inl rfl
theorem W15t_Hr0 (W : Fin 3) : W15t_H W 0 := Or.inr (Or.inl rfl)
theorem W15t_H1 (W : Fin 3) : W15t_H 1 W ↔ W = 0 := by
  unfold W15t_H; revert W; decide
theorem W15t_H2 (W : Fin 3) : W15t_H 2 W ↔ (W = 0 ∨ W = 1) := by
  unfold W15t_H; revert W; decide

theorem W15t_cop_hom (I : Type) (f : I → Fin 3) (W : Fin 3) :
    W15t_H (W15t_cop I f) W ↔ ∀ i, W15t_H (f i) W := by
  unfold W15t_cop
  split_ifs with h1 h2
  · obtain ⟨i₀, hi₀⟩ := h1
    constructor
    · intro hW i
      rw [W15t_H1] at hW
      rw [hW]; exact W15t_Hr0 _
    · intro h
      have := h i₀
      rwa [hi₀] at this
  · obtain ⟨i₀, hi₀⟩ := h2
    constructor
    · intro hW i
      rcases W15t_cases (f i) with h0 | h1' | h2'
      · rw [h0]; exact W15t_H0 W
      · exact absurd ⟨i, h1'⟩ h1
      · rw [h2']; exact hW
    · intro h
      have := h i₀
      rwa [hi₀] at this
  · constructor
    · intro _ i
      rcases W15t_cases (f i) with h0 | h1' | h2'
      · rw [h0]; exact W15t_H0 W
      · exact absurd ⟨i, h1'⟩ h1
      · exact absurd ⟨i, h2'⟩ h2
    · intro _; exact W15t_H0 W

theorem W15t_cop_zero (I : Type) (f : I → Fin 3) :
    W15t_cop I f = 0 ↔ ∀ i, f i = 0 := by
  unfold W15t_cop
  split_ifs with h1 h2
  · obtain ⟨i₀, hi₀⟩ := h1
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; have := h i₀; rw [hi₀] at this; exact absurd this (by decide)
  · obtain ⟨i₀, hi₀⟩ := h2
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; have := h i₀; rw [hi₀] at this; exact absurd this (by decide)
  · refine ⟨fun _ i => ?_, fun _ => rfl⟩
    rcases W15t_cases (f i) with h0 | h1' | h2'
    · exact h0
    · exact absurd ⟨i, h1'⟩ h1
    · exact absurd ⟨i, h2'⟩ h2

noncomputable abbrev W15t_cat3 : TriCat where
  Obj := Fin 3
  zero := 0
  shift := id
  unshift := id
  HomZero := W15t_H
  DistTri := W15t_D
  Coprod := W15t_cop
  shift_unshift := fun _ => rfl
  unshift_shift := fun _ => rfl
  shift_zero := rfl
  hom_zero_left := W15t_H0
  hom_zero_right := W15t_Hr0
  hom_shift := fun _ _ => Iff.rfl
  tri_rot := by unfold W15t_D; decide
  tri_rot_inv := by unfold W15t_D; decide
  tri_triv_l := by unfold W15t_D; decide
  tri_triv_r := by unfold W15t_D; decide
  tri_hom_left := by unfold W15t_D W15t_H; decide
  tri_hom_right := by unfold W15t_D W15t_H; decide
  tri_eq_of_zero_right := by unfold W15t_D W15t_H; decide
  tri_eq_of_zero_left := by unfold W15t_D W15t_H; decide
  hom_coprod_left := W15t_cop_hom

theorem W15t_p5 :
    ∃ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
       (t₁ t₂ : TStructure T),
      IsCompactlyGenerated T T₀ ∧
      IsSmashing t₁ ∧ Extends t₁ t₀ ∧
      IsSmashing t₂ ∧ Extends t₂ t₀ ∧
      ¬ TStructEq t₁ t₂ := by
  let T₀ : W15t_cat3.Obj → Prop := fun C : Fin 3 => C = 0 ∨ C = 1
  let t₀ : SubTStructure W15t_cat3 T₀ :=
    { U₀ := fun C : Fin 3 => C = 0
      V₀ := fun C : Fin 3 => C = 0 ∨ C = 1
      U₀_sub := fun _ h => Or.inl h
      V₀_sub := fun _ h => h
      U₀_shift := fun _ h => h
      V₀_unshift := fun _ h => h
      orth₀ := by
        intro C D hC _
        show W15t_H C D
        rw [show C = 0 from hC]; exact W15t_H0 _
      trunc₀ := fun C hC => ⟨(0 : Fin 3), C, rfl, hC, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ }
  let t₁ : TStructure W15t_cat3 :=
    { U := fun X : Fin 3 => X = 0
      V := fun _ => True
      U_shift := fun _ h => h
      V_unshift := fun _ _ => trivial
      orth := by
        intro X Y hX _
        show W15t_H X Y
        rw [show X = 0 from hX]; exact W15t_H0 _
      trunc := fun X => ⟨(0 : Fin 3), X, rfl, trivial, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ }
  let t₂ : TStructure W15t_cat3 :=
    { U := fun X : Fin 3 => X = 0 ∨ X = 2
      V := fun Y : Fin 3 => Y = 0 ∨ Y = 1
      U_shift := fun _ h => h
      V_unshift := fun _ h => h
      orth := by
        intro X Y
        show (X = 0 ∨ X = 2) → (Y = 0 ∨ Y = 1) → W15t_H X Y
        unfold W15t_H
        revert X Y
        decide
      trunc := by
        intro X
        show ∃ A B : Fin 3, (A = 0 ∨ A = 2) ∧ (B = 0 ∨ B = 1) ∧ W15t_D A X B
        unfold W15t_D
        revert X
        decide }
  refine ⟨W15t_cat3, T₀, t₀, t₁, t₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro C hC I f
      show W15t_H C (W15t_cop I f) ↔ ∀ i, W15t_H C (f i)
      rcases hC with h | h
      · rw [show C = 0 from h]
        exact ⟨fun _ _ => W15t_H0 _, fun _ => W15t_H0 _⟩
      · rw [show C = 1 from h, W15t_H1]
        simp_rw [W15t_H1]
        exact W15t_cop_zero I f
    · intro Y h
      have h1 := h 1 (Or.inr rfl)
      show W15t_H Y Y
      have : Y = 0 := (W15t_H1 Y).mp h1
      rw [this]; exact W15t_H0 _
  · intro _ _ _; trivial
  · exact ⟨fun _ _ => Iff.rfl, fun _ hC => ⟨fun _ => hC, fun _ => trivial⟩⟩
  · intro I f hf
    show W15t_cop I f = 0 ∨ W15t_cop I f = 1
    unfold W15t_cop
    split_ifs with h1 h2
    · exact Or.inr rfl
    · obtain ⟨i₀, hi₀⟩ := h2
      rcases hf i₀ with h | h
      · exact absurd (hi₀.symm.trans h) (by decide)
      · exact absurd (hi₀.symm.trans h) (by decide)
    · exact Or.inl rfl
  · refine ⟨fun C hC => ?_, fun _ _ => Iff.rfl⟩
    show (C = 0 ∨ C = 2) ↔ C = 0
    have hC' : C = 0 ∨ C = 1 := hC
    revert hC'
    revert C
    decide
  · intro h
    have := (h.1 (2 : Fin 3)).mpr (Or.inr rfl)
    exact absurd this (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_384060.main :=
  ⟨fun T t => W15t_p1 T t, fun T T₀ t₀ hc hs => W15t_p2 T T₀ t₀ hc hs,
    fun T T₀ t₀ => W15t_p3 T T₀ t₀, W15t_p4, W15t_p5⟩
