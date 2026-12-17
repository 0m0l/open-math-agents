import OMAStatements.S_mo_64540

namespace OMA.P_mo_64540

open OMA.S_mo_64540

universe u

-- ============================================================================
-- Section 1: Category, Preadditive, and Abelian Category Lemmas; S_S
-- ============================================================================

private theorem isIso_id (C : Cat.{u}) (X : C.Obj) : IsIso C (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private theorem isIso_comp {C : Cat.{u}} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsIso C g) (hf : IsIso C f) : IsIso C (C.comp g f) := by
  rcases hg with ⟨g', hg'g, hgg'⟩
  rcases hf with ⟨f', hf'f, hff'⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g', hg'g, C.id_comp, hf'f]
  · rw [C.comp_assoc, ← C.comp_assoc f, hff', C.id_comp, hgg']

private theorem catIso_refl (C : Cat.{u}) (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, isIso_id C X⟩

private theorem catIso_symm {C : Cat.{u}} {X Y : C.Obj} (h : CatIso C X Y) : CatIso C Y X := by
  rcases h with ⟨f, g, hgf, hfg⟩
  exact ⟨g, f, hfg, hgf⟩

private theorem catIso_trans {C : Cat.{u}} {X Y Z : C.Obj}
    (h₁ : CatIso C X Y) (h₂ : CatIso C Y Z) : CatIso C X Z := by
  rcases h₁ with ⟨f, hf⟩
  rcases h₂ with ⟨g, hg⟩
  exact ⟨C.comp g f, isIso_comp hg hf⟩

private theorem isMonic_of_isIso {C : Cat.{u}} {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso C f) : IsMonic C f := by
  rcases hf with ⟨g, hgf, _⟩
  intro Z u v huv
  have h1 : C.comp (C.comp g f) u = C.comp (C.comp g f) v := by
    rw [C.comp_assoc, C.comp_assoc, huv]
  rwa [hgf, C.id_comp, C.id_comp] at h1

private theorem isEpic_of_isIso {C : Cat.{u}} {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso C f) : IsEpic C f := by
  rcases hf with ⟨g, _, hfg⟩
  intro Z u v huv
  have h1 : C.comp u (C.comp f g) = C.comp v (C.comp f g) := by
    rw [← C.comp_assoc, ← C.comp_assoc, huv]
  rwa [hfg, C.comp_id, C.comp_id] at h1

private theorem isMonic_comp {C : Cat.{u}} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsMonic C g) (hf : IsMonic C f) : IsMonic C (C.comp g f) := by
  intro W u v huv
  apply hf
  apply hg
  rwa [← C.comp_assoc, ← C.comp_assoc]

private theorem isEpic_comp {C : Cat.{u}} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsEpic C g) (hf : IsEpic C f) : IsEpic C (C.comp g f) := by
  intro W u v huv
  apply hg
  apply hf
  rwa [C.comp_assoc, C.comp_assoc]

-- Preadditive category arithmetic
private theorem pa_add_zero (P : PreAddCat.{u}) {X Y : P.Obj} (f : P.Hom X Y) :
    P.add f (P.zero X Y) = f := by
  rw [P.add_comm, P.zero_add]

private theorem pa_add_right_neg (P : PreAddCat.{u}) {X Y : P.Obj} (f : P.Hom X Y) :
    P.add f (P.neg f) = P.zero X Y := by
  rw [P.add_comm, P.add_left_neg]

private theorem pa_add_left_cancel (P : PreAddCat.{u}) {X Y : P.Obj} {f g h : P.Hom X Y}
    (heq : P.add f g = P.add f h) : g = h := by
  have h1 : P.add (P.neg f) (P.add f g) = P.add (P.neg f) (P.add f h) := congrArg (P.add (P.neg f)) heq
  rw [← P.add_assoc, ← P.add_assoc, P.add_left_neg, P.zero_add, P.zero_add] at h1
  exact h1

private theorem pa_neg_neg (P : PreAddCat.{u}) {X Y : P.Obj} (f : P.Hom X Y) :
    P.neg (P.neg f) = f := by
  apply pa_add_left_cancel P (f := P.neg f)
  rw [pa_add_right_neg, P.add_left_neg]

private theorem pa_eq_of_sub_eq_zero (P : PreAddCat.{u}) {X Y : P.Obj} {f g : P.Hom X Y}
    (h : P.add f (P.neg g) = P.zero X Y) : f = g := by
  have h1 : P.add (P.add f (P.neg g)) g = P.add (P.zero X Y) g := congrArg (fun x => P.add x g) h
  rw [P.add_assoc, P.add_left_neg, pa_add_zero, P.zero_add] at h1
  exact h1

private theorem pa_sub_eq_zero_of_eq (P : PreAddCat.{u}) {X Y : P.Obj} {f g : P.Hom X Y}
    (h : f = g) : P.add f (P.neg g) = P.zero X Y := by
  rw [h, pa_add_right_neg]

private theorem pa_comp_zero (P : PreAddCat.{u}) {X Y Z : P.Obj} (g : P.Hom Y Z) :
    P.comp g (P.zero X Y) = P.zero X Z := by
  apply pa_add_left_cancel P (f := P.comp g (P.zero X Y))
  rw [← P.comp_add, P.zero_add, pa_add_zero]

private theorem pa_zero_comp (P : PreAddCat.{u}) {X Y Z : P.Obj} (f : P.Hom X Y) :
    P.comp (P.zero Y Z) f = P.zero X Z := by
  apply pa_add_left_cancel P (f := P.comp (P.zero Y Z) f)
  rw [← P.add_comp, P.zero_add, pa_add_zero]

private theorem pa_comp_neg (P : PreAddCat.{u}) {X Y Z : P.Obj} (g : P.Hom Y Z) (f : P.Hom X Y) :
    P.comp g (P.neg f) = P.neg (P.comp g f) := by
  apply pa_add_left_cancel P (f := P.comp g f)
  rw [← P.comp_add, pa_add_right_neg, pa_comp_zero, pa_add_right_neg]

private theorem pa_neg_comp (P : PreAddCat.{u}) {X Y Z : P.Obj} (g : P.Hom Y Z) (f : P.Hom X Y) :
    P.comp (P.neg g) f = P.neg (P.comp g f) := by
  apply pa_add_left_cancel P (f := P.comp g f)
  rw [← P.add_comp, pa_add_right_neg, pa_zero_comp, pa_add_right_neg]

private theorem pa_neg_zero (P : PreAddCat.{u}) (X Y : P.Obj) :
    P.neg (P.zero X Y) = P.zero X Y := by
  apply pa_add_left_cancel P (f := P.zero X Y)
  rw [pa_add_right_neg, P.zero_add]

-- Abelian category lemmas
private theorem ab_zero_eq_comp (A : AbelianCat.{u}) (X Y : A.Obj) :
    A.zero X Y = A.comp (A.fromZero Y) (A.toZero X) := by
  have h : A.toZero X = A.zero X A.zeroObj := (A.zero_hom_unique _).symm
  rw [h, pa_comp_zero]

private theorem ab_iso_zero_iff (A : AbelianCat.{u}) (X : A.Obj) :
    CatIso A.toCat X A.zeroObj ↔ A.id X = A.zero X X := by
  constructor
  · rintro ⟨f, g, hgf, _⟩
    have hf : f = A.toZero X := A.zero_hom_unique f
    have hg : g = A.fromZero X := A.from_zero_unique g
    rw [← hgf, hf, hg, ← ab_zero_eq_comp]
  · intro hid
    refine ⟨A.toZero X, A.fromZero X, ?_, (A.zero_hom_unique _).trans (A.zero_hom_unique _).symm⟩
    rw [← ab_zero_eq_comp, hid]

private theorem ab_hom_from_zero_iso (A : AbelianCat.{u}) {X Y : A.Obj}
    (hX : CatIso A.toCat X A.zeroObj) (f : A.Hom X Y) : f = A.zero X Y := by
  have hid := (ab_iso_zero_iff A X).mp hX
  rw [← A.comp_id f, hid, pa_comp_zero]

private theorem ab_hom_to_zero_iso (A : AbelianCat.{u}) {X Y : A.Obj}
    (hY : CatIso A.toCat Y A.zeroObj) (f : A.Hom X Y) : f = A.zero X Y := by
  have hid := (ab_iso_zero_iff A Y).mp hY
  rw [← A.id_comp f, hid, pa_zero_comp]

private theorem ab_ker_zero_of_monic (A : AbelianCat.{u}) {X Y : A.Obj} {m : A.Hom X Y}
    (hm : IsMonic A.toCat m) : CatIso A.toCat (A.ker m) A.zeroObj := by
  rw [ab_iso_zero_iff]
  apply A.ker_monic m
  apply hm
  rw [A.comp_id, pa_comp_zero, A.ker_comp, pa_comp_zero]

private theorem ab_coker_zero_of_epic (A : AbelianCat.{u}) {X Y : A.Obj} {e : A.Hom X Y}
    (he : IsEpic A.toCat e) : CatIso A.toCat (A.coker e) A.zeroObj := by
  rw [ab_iso_zero_iff]
  apply A.coker_epic e
  apply he
  rw [A.id_comp, pa_zero_comp, A.coker_comp, pa_zero_comp]

private theorem ab_monic_of_ker_zero (A : AbelianCat.{u}) {X Y : A.Obj} {f : A.Hom X Y}
    (hk : CatIso A.toCat (A.ker f) A.zeroObj) : IsMonic A.toCat f := by
  intro Z u v huv
  have hd : A.comp f (A.add u (A.neg v)) = A.zero Z Y := by
    rw [A.comp_add, pa_comp_neg, huv, pa_add_right_neg]
  rcases A.ker_lift f (A.add u (A.neg v)) hd with ⟨w, hw⟩
  have hw0 : w = A.zero Z (A.ker f) := ab_hom_to_zero_iso A hk w
  rw [hw0, pa_comp_zero] at hw
  exact pa_eq_of_sub_eq_zero A.toPreAddCat hw.symm

private theorem ab_epic_of_coker_zero (A : AbelianCat.{u}) {X Y : A.Obj} {f : A.Hom X Y}
    (hc : CatIso A.toCat (A.coker f) A.zeroObj) : IsEpic A.toCat f := by
  intro Z u v huv
  have hd : A.comp (A.add u (A.neg v)) f = A.zero X Z := by
    rw [A.add_comp, pa_neg_comp, huv, pa_add_right_neg]
  rcases A.coker_desc f (A.add u (A.neg v)) hd with ⟨w, hw⟩
  have hw0 : w = A.zero (A.coker f) Z := ab_hom_from_zero_iso A hc w
  rw [hw0, pa_zero_comp] at hw
  exact pa_eq_of_sub_eq_zero A.toPreAddCat hw.symm

private theorem ab_cokerProj_iso_of_zero (A : AbelianCat.{u}) {X Y : A.Obj}
    (f : A.Hom X Y) (hf : f = A.zero X Y) : IsIso A.toCat (A.cokerProj f) := by
  have h0 : A.comp (A.id Y) f = A.zero X Y := by rw [A.id_comp, hf]
  rcases A.coker_desc f (A.id Y) h0 with ⟨g, hg⟩
  refine ⟨g, hg, ?_⟩
  apply A.coker_epic f
  rw [A.comp_assoc, hg, A.comp_id, A.id_comp]

private theorem ab_kerIncl_iso_of_zero (A : AbelianCat.{u}) {X Y : A.Obj}
    (f : A.Hom X Y) (hf : f = A.zero X Y) : IsIso A.toCat (A.kerIncl f) := by
  have h0 : A.comp f (A.id X) = A.zero X Y := by rw [A.comp_id, hf]
  rcases A.ker_lift f (A.id X) h0 with ⟨g, hg⟩
  refine ⟨g, ?_, hg⟩
  apply A.ker_monic f
  rw [← A.comp_assoc, hg, A.id_comp, A.comp_id]

private theorem ab_isIso_of_monic_epic (A : AbelianCat.{u}) {X Y : A.Obj} {f : A.Hom X Y}
    (hm : IsMonic A.toCat f) (he : IsEpic A.toCat f) : IsIso A.toCat f := by
  rcases A.coim_iso_im f with ⟨φ, hφ, hfac⟩
  have hki : A.kerIncl f = A.zero (A.ker f) X :=
    ab_hom_from_zero_iso A (ab_ker_zero_of_monic A hm) _
  have hcp : A.cokerProj f = A.zero Y (A.coker f) :=
    ab_hom_to_zero_iso A (ab_coker_zero_of_epic A he) _
  have h1 : IsIso A.toCat (A.cokerProj (A.kerIncl f)) := ab_cokerProj_iso_of_zero A _ hki
  have h2 : IsIso A.toCat (A.kerIncl (A.cokerProj f)) := ab_kerIncl_iso_of_zero A _ hcp
  rw [← hfac]
  exact isIso_comp h2 (isIso_comp hφ h1)

private theorem ab_shortExact_monic_coker (A : AbelianCat.{u}) {X Y : A.Obj}
    (m : A.Hom X Y) (hm : IsMonic A.toCat m) : ShortExact A m (A.cokerProj m) := by
  refine ⟨hm, A.coker_epic m, A.coker_comp m, ?_⟩
  intro u hu
  rcases A.coim_iso_im m with ⟨φ, hφ, hfac⟩
  have hki : A.kerIncl m = A.zero (A.ker m) X :=
    ab_hom_from_zero_iso A (ab_ker_zero_of_monic A hm) _
  have h1 : IsIso A.toCat (A.cokerProj (A.kerIncl m)) := ab_cokerProj_iso_of_zero A _ hki
  have hu_eq : u = A.comp φ (A.cokerProj (A.kerIncl m)) := by
    apply A.ker_monic (A.cokerProj m)
    rw [hu, hfac]
  rw [hu_eq]
  exact @isEpic_of_isIso _ _ _ _ (isIso_comp hφ h1)

private theorem ab_ker_iso_of_iso_left (A : AbelianCat.{u}) {X Y Z : A.Obj}
    {u : A.Hom Y Z} (hu : IsIso A.toCat u) (f : A.Hom X Y) :
    CatIso A.toCat (A.ker (A.comp u f)) (A.ker f) := by
  have hm : IsMonic A.toCat u := isMonic_of_isIso hu
  have h1 : A.comp f (A.kerIncl (A.comp u f)) = A.zero _ Y := by
    apply hm
    rw [← A.comp_assoc, A.ker_comp, pa_comp_zero]
  have h2 : A.comp (A.comp u f) (A.kerIncl f) = A.zero _ Z := by
    rw [A.comp_assoc, A.ker_comp, pa_comp_zero]
  rcases A.ker_lift f _ h1 with ⟨α, hα⟩
  rcases A.ker_lift (A.comp u f) _ h2 with ⟨β, hβ⟩
  refine ⟨α, β, ?_, ?_⟩
  · apply A.ker_monic (A.comp u f)
    rw [← A.comp_assoc, hβ, hα, A.comp_id]
  · apply A.ker_monic f
    rw [← A.comp_assoc, hα, hβ, A.comp_id]

private theorem ab_ker_iso_of_iso_right (A : AbelianCat.{u}) {X Y Z : A.Obj}
    (g : A.Hom Y Z) {u : A.Hom X Y} (hu : IsIso A.toCat u) :
    CatIso A.toCat (A.ker (A.comp g u)) (A.ker g) := by
  rcases hu with ⟨u', hu'u, huu'⟩
  have h1 : A.comp g (A.comp u (A.kerIncl (A.comp g u))) = A.zero _ Z := by
    rw [← A.comp_assoc, A.ker_comp]
  have h2 : A.comp (A.comp g u) (A.comp u' (A.kerIncl g)) = A.zero _ Z := by
    rw [A.comp_assoc, ← A.comp_assoc u, huu', A.id_comp, A.ker_comp]
  rcases A.ker_lift g _ h1 with ⟨α, hα⟩
  rcases A.ker_lift (A.comp g u) _ h2 with ⟨β, hβ⟩
  refine ⟨α, β, ?_, ?_⟩
  · apply A.ker_monic (A.comp g u)
    rw [← A.comp_assoc, hβ, A.comp_assoc, hα, ← A.comp_assoc, hu'u, A.id_comp, A.comp_id]
  · apply A.ker_monic g
    rw [← A.comp_assoc, hα, A.comp_assoc, hβ, ← A.comp_assoc, huu', A.id_comp, A.comp_id]

private theorem ab_coker_iso_of_iso_right (A : AbelianCat.{u}) {X Y Z : A.Obj}
    (g : A.Hom Y Z) {u : A.Hom X Y} (hu : IsIso A.toCat u) :
    CatIso A.toCat (A.coker g) (A.coker (A.comp g u)) := by
  have he : IsEpic A.toCat u := isEpic_of_isIso hu
  have h1 : A.comp (A.cokerProj (A.comp g u)) g = A.zero _ _ := by
    apply he
    rw [A.comp_assoc, A.coker_comp, pa_zero_comp]
  have h2 : A.comp (A.cokerProj g) (A.comp g u) = A.zero _ _ := by
    rw [← A.comp_assoc, A.coker_comp, pa_zero_comp]
  rcases A.coker_desc g _ h1 with ⟨α, hα⟩
  rcases A.coker_desc (A.comp g u) _ h2 with ⟨β, hβ⟩
  refine ⟨α, β, ?_, ?_⟩
  · apply A.coker_epic g
    rw [A.comp_assoc, hα, hβ, A.id_comp]
  · apply A.coker_epic (A.comp g u)
    rw [A.comp_assoc, hβ, hα, A.id_comp]

private theorem serre_of_exact {A : AbelianCat.{u}} {S : A.Obj → Prop}
    (hS : SerreSubcat A S) {X Y Z : A.Obj} {f : A.Hom X Y} {g : A.Hom Y Z}
    (hex : ExactAt A f g) (hX : S X) (hZ : S Z) : S Y := by
  rcases A.ker_lift g f hex.1 with ⟨u, hu⟩
  have hu_epic : IsEpic A.toCat u := hex.2 u hu
  have hKer : S (A.ker g) := hS.quot_closed u hu_epic hX
  rcases A.coim_iso_im g with ⟨φ, hφ, _⟩
  have hCoim : S (A.coker (A.kerIncl g)) :=
    hS.sub_closed (A.comp (A.kerIncl (A.cokerProj g)) φ)
      (isMonic_comp (A.ker_monic _) (isMonic_of_isIso hφ)) hZ
  exact hS.ext_closed (A.kerIncl g) (A.cokerProj (A.kerIncl g))
    (ab_shortExact_monic_coker A (A.kerIncl g) (A.ker_monic g)) hKer hCoim

private theorem ab_pullback_epic (A : AbelianCat.{u}) {W A' B : A.Obj}
    (v : A.Hom W B) (e : A.Hom A' B) (he : IsEpic A.toCat e) :
    ∃ (Q : A.Obj) (p₁ : A.Hom Q W) (p₂ : A.Hom Q A'),
      IsEpic A.toCat p₁ ∧ A.comp e p₂ = A.comp v p₁ := by
  let d : A.Hom (A.biprod W A') B :=
    A.add (A.comp v (A.fst W A')) (A.neg (A.comp e (A.snd W A')))
  let Q := A.ker d
  let p₁ : A.Hom Q W := A.comp (A.fst W A') (A.kerIncl d)
  let p₂ : A.Hom Q A' := A.comp (A.snd W A') (A.kerIncl d)
  have hcomm : A.comp e p₂ = A.comp v p₁ := by
    have h0 : A.comp d (A.kerIncl d) = A.zero Q B := A.ker_comp d
    have h1 : A.add (A.comp v p₁) (A.neg (A.comp e p₂)) = A.zero Q B := by
      have h2 := h0
      simp only [d, p₁, p₂] at h2 ⊢
      rw [A.add_comp, pa_neg_comp, A.comp_assoc, A.comp_assoc] at h2
      exact h2
    exact (pa_eq_of_sub_eq_zero A.toPreAddCat h1).symm
  have hd_epic : IsEpic A.toCat d := by
    intro Z k₁ k₂ hk
    have hsub : A.comp (A.add k₁ (A.neg k₂)) d = A.zero (A.biprod W A') Z := by
      rw [A.add_comp, pa_neg_comp, hk, pa_add_right_neg]
    have hinr : A.comp (A.comp (A.add k₁ (A.neg k₂)) d) (A.inr W A') = A.zero A' Z := by
      rw [hsub, pa_zero_comp]
    have hcalc : A.comp d (A.inr W A') = A.neg e := by
      simp only [d]
      rw [A.add_comp, pa_neg_comp, A.comp_assoc, A.fst_inr, pa_comp_zero,
          A.comp_assoc, A.snd_inr, A.comp_id, A.zero_add]
    rw [A.comp_assoc, hcalc, pa_comp_neg] at hinr
    have hpos : A.comp (A.add k₁ (A.neg k₂)) e = A.zero A' Z := by
      have := congrArg A.neg hinr
      rw [pa_neg_neg, pa_neg_zero] at this
      exact this
    have hzero : A.add k₁ (A.neg k₂) = A.zero B Z := by
      apply he
      rw [hpos, pa_zero_comp]
    exact pa_eq_of_sub_eq_zero A.toPreAddCat hzero
  have hp1_epic : IsEpic A.toCat p₁ := by
    intro Z h₁ h₂ hh
    let h : A.Hom W Z := A.add h₁ (A.neg h₂)
    have hh0 : A.comp (A.comp h (A.fst W A')) (A.kerIncl d) = A.zero Q Z := by
      simp only [h]
      rw [A.add_comp, pa_neg_comp, A.add_comp, pa_neg_comp, A.comp_assoc, A.comp_assoc]
      exact pa_sub_eq_zero_of_eq A.toPreAddCat hh
    rcases A.coker_desc (A.kerIncl d) (A.comp h (A.fst W A')) hh0 with ⟨q, hq⟩
    rcases A.coim_iso_im d with ⟨φ, hφ, hfac⟩
    have hcp : A.cokerProj d = A.zero B (A.coker d) :=
      ab_hom_to_zero_iso A (ab_coker_zero_of_epic A hd_epic) _
    have hki_iso : IsIso A.toCat (A.kerIncl (A.cokerProj d)) := ab_kerIncl_iso_of_zero A _ hcp
    rcases isIso_comp hki_iso hφ with ⟨ψ, hψl, _⟩
    let r : A.Hom B Z := A.comp q ψ
    have hr : A.comp r d = A.comp h (A.fst W A') := by
      simp only [r]
      have hrf : A.comp r (A.comp (A.kerIncl (A.cokerProj d)) (A.comp φ (A.cokerProj (A.kerIncl d)))) = A.comp r d :=
        congrArg (A.comp r) hfac
      rw [← hrf]
      simp only [r]
      rw [A.comp_assoc, ← A.comp_assoc ψ, ← A.comp_assoc (A.comp ψ _), A.comp_assoc ψ, hψl, A.id_comp, hq]
    have hrinr : A.comp r (A.comp d (A.inr W A')) = A.zero A' Z := by
      rw [← A.comp_assoc, hr, A.comp_assoc, A.fst_inr, pa_comp_zero]
    have hcalc : A.comp d (A.inr W A') = A.neg e := by
      simp only [d]
      rw [A.add_comp, pa_neg_comp, A.comp_assoc, A.fst_inr, pa_comp_zero,
          A.comp_assoc, A.snd_inr, A.comp_id, A.zero_add]
    rw [hcalc, pa_comp_neg] at hrinr
    have hre : A.comp r e = A.zero A' Z := by
      have := congrArg A.neg hrinr
      rw [pa_neg_neg, pa_neg_zero] at this
      exact this
    have hr0 : r = A.zero B Z := by
      apply he
      rw [hre, pa_zero_comp]
    have hh_eq : h = A.zero W Z := by
      have h1 : A.comp (A.comp r d) (A.inl W A') = A.comp (A.comp h (A.fst W A')) (A.inl W A') :=
        congrArg (fun k => A.comp k (A.inl W A')) hr
      rw [hr0, pa_zero_comp, pa_zero_comp, A.comp_assoc, A.fst_inl, A.comp_id] at h1
      exact h1.symm
    exact pa_eq_of_sub_eq_zero A.toPreAddCat hh_eq
  exact ⟨Q, p₁, p₂, hp1_epic, hcomm⟩

private theorem serreMult_rightMultSys {A : AbelianCat.{u}} {S : A.Obj → Prop}
    (hS : SerreSubcat A S) : RightMultSys A.toCat (serreMult A S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- id_mem
    intro X
    exact ⟨hS.iso_closed (catIso_symm (ab_ker_zero_of_monic A (isMonic_of_isIso (isIso_id A.toCat X)))) hS.zero_mem,
           hS.iso_closed (catIso_symm (ab_coker_zero_of_epic A (isEpic_of_isIso (isIso_id A.toCat X)))) hS.zero_mem⟩
  · -- comp_mem
    intro X Y Z g f hg hf
    constructor
    · -- S (ker (g ∘ f))
      have h1 : A.comp (A.comp g f) (A.kerIncl f) = A.zero _ Z := by
        rw [A.comp_assoc, A.ker_comp, pa_comp_zero]
      have h2 : A.comp g (A.comp f (A.kerIncl (A.comp g f))) = A.zero _ Z := by
        rw [← A.comp_assoc, A.ker_comp]
      rcases A.ker_lift (A.comp g f) (A.kerIncl f) h1 with ⟨u, hu⟩
      rcases A.ker_lift g (A.comp f (A.kerIncl (A.comp g f))) h2 with ⟨v, hv⟩
      have hex : ExactAt A u v := by
        refine ⟨?_, ?_⟩
        · apply A.ker_monic g
          rw [← A.comp_assoc, hv, A.comp_assoc, hu, A.ker_comp, pa_comp_zero]
        · intro w hw
          have hkv : A.comp f (A.comp (A.kerIncl (A.comp g f)) (A.kerIncl v)) = A.zero _ Y := by
            rw [← A.comp_assoc, ← hv, A.comp_assoc, A.ker_comp, pa_comp_zero]
          rcases A.ker_lift f _ hkv with ⟨r, hr⟩
          have hur : A.comp u r = A.kerIncl v := by
            apply A.ker_monic (A.comp g f)
            rw [← A.comp_assoc, hu, hr]
          have hwr : A.comp w r = A.id (A.ker v) := by
            apply A.ker_monic v
            rw [← A.comp_assoc, hw, hur, A.comp_id]
          intro W a b hab
          have h3 : A.comp a (A.comp w r) = A.comp b (A.comp w r) := by
            rw [← A.comp_assoc, ← A.comp_assoc, hab]
          rwa [hwr, A.comp_id, A.comp_id] at h3
      exact serre_of_exact hS hex hf.1 hg.1
    · -- S (coker (g ∘ f))
      have h1 : A.comp (A.comp (A.cokerProj (A.comp g f)) g) f = A.zero _ _ := by
        rw [A.comp_assoc, A.coker_comp]
      have h2 : A.comp (A.cokerProj g) (A.comp g f) = A.zero _ _ := by
        rw [← A.comp_assoc, A.coker_comp, pa_zero_comp]
      rcases A.coker_desc f _ h1 with ⟨u, hu⟩
      rcases A.coker_desc (A.comp g f) _ h2 with ⟨v, hv⟩
      have hvu : A.comp v u = A.zero _ _ := by
        apply A.coker_epic f
        rw [A.comp_assoc, hu, ← A.comp_assoc, hv, A.coker_comp, pa_zero_comp]
      rcases A.coker_desc u v hvu with ⟨vbar, hvbar⟩
      have hcg : A.comp (A.comp (A.cokerProj u) (A.cokerProj (A.comp g f))) g = A.zero _ _ := by
        rw [A.comp_assoc, ← hu, ← A.comp_assoc, A.coker_comp, pa_zero_comp]
      rcases A.coker_desc g _ hcg with ⟨r, hr⟩
      have hcu_iso : CatIso A.toCat (A.coker u) (A.coker g) := by
        refine ⟨vbar, r, ?_, ?_⟩
        · apply A.coker_epic u
          apply A.coker_epic (A.comp g f)
          rw [A.comp_assoc r, hvbar, A.comp_assoc, hv, hr, A.id_comp]
        · apply A.coker_epic g
          rw [A.comp_assoc, hr, ← A.comp_assoc, hvbar, hv, A.id_comp]
      rcases A.coim_iso_im u with ⟨φ, hφ, hfac⟩
      let m := A.kerIncl (A.cokerProj u)
      let e := A.comp φ (A.cokerProj (A.kerIncl u))
      have he_epic : IsEpic A.toCat e := isEpic_comp (isEpic_of_isIso hφ) (A.coker_epic _)
      have hIm : S (A.ker (A.cokerProj u)) := hS.quot_closed e he_epic hf.2
      have hcm_zero : A.comp (A.cokerProj u) m = A.zero _ _ := A.ker_comp _
      have hcu_zero : A.comp (A.cokerProj m) u = A.zero _ _ := by
        have huf : A.comp (A.cokerProj m) (A.comp m e) = A.comp (A.cokerProj m) u :=
          congrArg (A.comp (A.cokerProj m)) hfac
        rw [← huf, ← A.comp_assoc, A.coker_comp, pa_zero_comp]
      rcases A.coker_desc m (A.cokerProj u) hcm_zero with ⟨α, hα⟩
      rcases A.coker_desc u (A.cokerProj m) hcu_zero with ⟨β, hβ⟩
      have hcm_iso : CatIso A.toCat (A.coker u) (A.coker m) := by
        refine ⟨β, α, ?_, ?_⟩
        · apply A.coker_epic u
          rw [A.comp_assoc, hβ, hα, A.id_comp]
        · apply A.coker_epic m
          rw [A.comp_assoc, hα, hβ, A.id_comp]
      have hCm : S (A.coker m) :=
        hS.iso_closed (catIso_trans (catIso_symm hcu_iso) hcm_iso) hg.2
      exact hS.ext_closed m (A.cokerProj m) (ab_shortExact_monic_coker A m (A.ker_monic _)) hIm hCm
  · -- ore
    intro X Y Y' f s hs
    let d : A.Hom (A.biprod X Y') Y :=
      A.add (A.comp f (A.fst X Y')) (A.neg (A.comp s (A.snd X Y')))
    let P := A.ker d
    let s' : A.Hom P X := A.comp (A.fst X Y') (A.kerIncl d)
    let f' : A.Hom P Y' := A.comp (A.snd X Y') (A.kerIncl d)
    have hcomm : A.comp s f' = A.comp f s' := by
      have h0 : A.comp d (A.kerIncl d) = A.zero P Y := A.ker_comp d
      have h1 : A.add (A.comp f s') (A.neg (A.comp s f')) = A.zero P Y := by
        have h2 := h0
        simp only [d, s', f'] at h2 ⊢
        rw [A.add_comp, pa_neg_comp, A.comp_assoc, A.comp_assoc] at h2
        exact h2
      exact (pa_eq_of_sub_eq_zero A.toPreAddCat h1).symm
    have hker : S (A.ker s') := by
      have h1 : A.comp s (A.comp f' (A.kerIncl s')) = A.zero _ Y := by
        rw [← A.comp_assoc, hcomm, A.comp_assoc, A.ker_comp, pa_comp_zero]
      rcases A.ker_lift s _ h1 with ⟨α, hα⟩
      have h2 : A.comp d (A.comp (A.inr X Y') (A.kerIncl s)) = A.zero _ Y := by
        simp only [d]
        rw [A.add_comp, pa_neg_comp, A.comp_assoc, ← A.comp_assoc (A.fst X Y'), A.fst_inr,
            pa_zero_comp, pa_comp_zero, A.zero_add,
            A.comp_assoc, ← A.comp_assoc (A.snd X Y'), A.snd_inr, A.id_comp, A.ker_comp, pa_neg_zero]
      rcases A.ker_lift d _ h2 with ⟨β0, hβ0⟩
      have h3 : A.comp s' β0 = A.zero _ X := by
        simp only [s']
        rw [A.comp_assoc, hβ0, ← A.comp_assoc, A.fst_inr, pa_zero_comp]
      rcases A.ker_lift s' β0 h3 with ⟨β, hβ⟩
      have hiso : CatIso A.toCat (A.ker s) (A.ker s') := by
        refine ⟨β, α, ?_, ?_⟩
        · apply A.ker_monic s
          rw [← A.comp_assoc, hα, A.comp_assoc, hβ]
          simp only [f']
          rw [A.comp_assoc, hβ0, ← A.comp_assoc, A.snd_inr, A.id_comp, A.comp_id]
        · apply A.ker_monic s'
          apply A.ker_monic d
          have hfst : A.comp (A.fst X Y') (A.comp (A.kerIncl d) (A.comp (A.kerIncl s') (A.comp β α))) =
              A.comp (A.fst X Y') (A.comp (A.kerIncl d) (A.comp (A.kerIncl s') (A.id (A.ker s')))) := by
            rw [← A.comp_assoc (A.fst X Y'), ← A.comp_assoc (A.fst X Y')]
            change A.comp s' (A.comp (A.kerIncl s') (A.comp β α)) =
              A.comp s' (A.comp (A.kerIncl s') (A.id (A.ker s')))
            rw [← A.comp_assoc, A.ker_comp, pa_zero_comp, A.comp_id, A.ker_comp]
          have hsnd : A.comp (A.snd X Y') (A.comp (A.kerIncl d) (A.comp (A.kerIncl s') (A.comp β α))) =
              A.comp (A.snd X Y') (A.comp (A.kerIncl d) (A.comp (A.kerIncl s') (A.id (A.ker s')))) := by
            rw [← A.comp_assoc (A.snd X Y'), ← A.comp_assoc (A.snd X Y')]
            change A.comp f' (A.comp (A.kerIncl s') (A.comp β α)) =
              A.comp f' (A.comp (A.kerIncl s') (A.id (A.ker s')))
            rw [A.comp_id, ← A.comp_assoc (A.kerIncl s'), hβ, ← A.comp_assoc]
            have hfβ : A.comp f' β0 = A.kerIncl s := by
              simp only [f']
              rw [A.comp_assoc, hβ0, ← A.comp_assoc, A.snd_inr, A.id_comp]
            rw [hfβ, hα]
          have hdecomp : ∀ (g : A.Hom (A.ker s') (A.biprod X Y')),
              g = A.add (A.comp (A.inl X Y') (A.comp (A.fst X Y') g))
                        (A.comp (A.inr X Y') (A.comp (A.snd X Y') g)) := by
            intro g
            rw [← A.comp_assoc (A.inl X Y'), ← A.comp_assoc (A.inr X Y'),
                ← A.add_comp, A.biprod_id, A.id_comp]
          rw [hdecomp (A.comp (A.kerIncl d) (A.comp (A.kerIncl s') (A.comp β α))),
              hdecomp (A.comp (A.kerIncl d) (A.comp (A.kerIncl s') (A.id (A.ker s')))),
              hfst, hsnd]
      exact hS.iso_closed hiso hs.1
    have hcoker : S (A.coker s') := by
      have h0 : A.comp (A.comp (A.cokerProj s) f) s' = A.zero P (A.coker s) := by
        rw [A.comp_assoc, ← hcomm, ← A.comp_assoc, A.coker_comp, pa_zero_comp]
      rcases A.coker_desc s' (A.comp (A.cokerProj s) f) h0 with ⟨m, hm⟩
      have hm_monic : IsMonic A.toCat m := by
        intro Z u₁ u₂ hu
        let u := A.add u₁ (A.neg u₂)
        have hmu : A.comp m u = A.zero Z (A.coker s) := by
          simp only [u]
          rw [A.comp_add, pa_comp_neg, hu, pa_add_right_neg]
        rcases ab_pullback_epic A u (A.cokerProj s') (A.coker_epic s') with ⟨Q, p₁, p₂, hp1_epic, hpcomm⟩
        have hcs : A.comp (A.cokerProj s) (A.comp f p₂) = A.zero Q (A.coker s) := by
          rw [← A.comp_assoc, ← hm, A.comp_assoc, hpcomm, ← A.comp_assoc, hmu, pa_zero_comp]
        rcases A.ker_lift (A.cokerProj s) (A.comp f p₂) hcs with ⟨q, hq⟩
        rcases A.coim_iso_im s with ⟨φ, hφ, hfac⟩
        let es := A.comp φ (A.cokerProj (A.kerIncl s))
        have hes_epic : IsEpic A.toCat es := isEpic_comp (isEpic_of_isIso hφ) (A.coker_epic _)
        rcases ab_pullback_epic A q es hes_epic with ⟨R, q₁, q₂, hq1_epic, hqcomm⟩
        have hsq : A.comp s q₂ = A.comp f (A.comp p₂ q₁) := by
          rw [← hfac, A.comp_assoc, hqcomm, ← A.comp_assoc, hq, A.comp_assoc]
        let pair : A.Hom R (A.biprod X Y') :=
          A.add (A.comp (A.inl X Y') (A.comp p₂ q₁)) (A.comp (A.inr X Y') q₂)
        have hdp : A.comp d pair = A.zero R Y := by
          have hfst_p : A.comp (A.fst X Y') pair = A.comp p₂ q₁ := by
            simp only [pair]
            rw [A.comp_add, ← A.comp_assoc, A.fst_inl, A.id_comp, ← A.comp_assoc, A.fst_inr,
                pa_zero_comp, pa_add_zero]
          have hsnd_p : A.comp (A.snd X Y') pair = q₂ := by
            simp only [pair]
            rw [A.comp_add, ← A.comp_assoc, A.snd_inl, pa_zero_comp, A.zero_add,
                ← A.comp_assoc, A.snd_inr, A.id_comp]
          simp only [d]
          rw [A.add_comp, pa_neg_comp, A.comp_assoc, hfst_p, A.comp_assoc, hsnd_p, hsq, pa_add_right_neg]
        rcases A.ker_lift d pair hdp with ⟨t, ht⟩
        have hst : A.comp s' t = A.comp p₂ q₁ := by
          simp only [s']
          rw [A.comp_assoc, ht]
          simp only [pair]
          rw [A.comp_add, ← A.comp_assoc, A.fst_inl, A.id_comp, ← A.comp_assoc, A.fst_inr,
              pa_zero_comp, pa_add_zero]
        have hu0 : A.comp u (A.comp p₁ q₁) = A.zero R (A.coker s') := by
          rw [← A.comp_assoc, ← hpcomm, A.comp_assoc, ← hst, ← A.comp_assoc, A.coker_comp, pa_zero_comp]
        have hu_zero : u = A.zero Z (A.coker s') := by
          apply isEpic_comp hp1_epic hq1_epic
          rw [hu0, pa_zero_comp]
        exact pa_eq_of_sub_eq_zero A.toPreAddCat hu_zero
      exact hS.sub_closed m hm_monic hs.2
    exact ⟨P, s', f', ⟨hker, hcoker⟩, hcomm⟩
  · -- equalizer
    intro X Y Z f₁ f₂ s hs heq
    let d : A.Hom X Y := A.add f₁ (A.neg f₂)
    let t : A.Hom (A.ker d) X := A.kerIncl d
    have hdt : A.comp f₁ t = A.comp f₂ t := by
      have h0 : A.comp d t = A.zero (A.ker d) Y := A.ker_comp d
      simp only [d] at h0
      rw [A.add_comp, pa_neg_comp] at h0
      exact pa_eq_of_sub_eq_zero A.toPreAddCat h0
    have hker_t : S (A.ker t) :=
      hS.iso_closed (catIso_symm (ab_ker_zero_of_monic A (A.ker_monic d))) hS.zero_mem
    have hcoker_t : S (A.coker t) := by
      rcases A.coim_iso_im d with ⟨φ, hφ, hfac⟩
      have hsd : A.comp s d = A.zero X Z := by
        simp only [d]
        rw [A.comp_add, pa_comp_neg, heq, pa_add_right_neg]
      have hsim : A.comp s (A.kerIncl (A.cokerProj d)) = A.zero _ Z := by
        apply isEpic_comp (isEpic_of_isIso hφ) (A.coker_epic (A.kerIncl d))
        rw [A.comp_assoc, hfac, hsd, pa_zero_comp]
      rcases A.ker_lift s (A.kerIncl (A.cokerProj d)) hsim with ⟨j, hj⟩
      have hj_monic : IsMonic A.toCat j := by
        intro W a b hab
        apply A.ker_monic (A.cokerProj d)
        rw [← hj, A.comp_assoc, A.comp_assoc, hab]
      have hIm : S (A.ker (A.cokerProj d)) := hS.sub_closed j hj_monic hs.1
      exact hS.iso_closed (catIso_symm ⟨φ, hφ⟩) hIm
    exact ⟨A.ker d, t, ⟨hker_t, hcoker_t⟩, hdt⟩

-- ============================================================================
-- Section 2: Triangulated Category Lemmas, C, and S_C
-- ============================================================================

private theorem tri_zero_eq_comp (T : TriangulatedCat.{u}) (X Y : T.Obj) :
    T.zero X Y = T.comp (T.fromZero Y) (T.toZero X) := by
  have h : T.toZero X = T.zero X T.zeroObj := (T.zero_hom_unique _).symm
  rw [h, pa_comp_zero]

private theorem tri_shiftMap_zero (T : TriangulatedCat.{u}) (X Y : T.Obj) :
    T.shiftMap (T.zero X Y) = T.zero (T.shift X) (T.shift Y) := by
  apply pa_add_left_cancel T.toPreAddCat (f := T.shiftMap (T.zero X Y))
  rw [← T.shiftMap_add, T.zero_add, pa_add_zero]

private theorem tri_shiftMap_neg (T : TriangulatedCat.{u}) {X Y : T.Obj} (f : T.Hom X Y) :
    T.shiftMap (T.neg f) = T.neg (T.shiftMap f) := by
  apply pa_add_left_cancel T.toPreAddCat (f := T.shiftMap f)
  rw [← T.shiftMap_add, pa_add_right_neg, tri_shiftMap_zero, pa_add_right_neg]

private theorem cast_hom_id {C : Cat.{u}} {X₁ X₂ : C.Obj} (hX : X₁ = X₂) :
    cast (congrArg₂ C.Hom hX hX) (C.id X₁) = C.id X₂ := by
  subst hX; rfl

private theorem cast_hom_comp {C : Cat.{u}} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (cast (congrArg₂ C.Hom hY hZ) g) (cast (congrArg₂ C.Hom hX hY) f) =
      cast (congrArg₂ C.Hom hX hZ) (C.comp g f) := by
  subst hX; subst hY; subst hZ; rfl

private theorem cast_hom_add {P : PreAddCat.{u}} {X₁ X₂ Y₁ Y₂ : P.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f g : P.Hom X₁ Y₁) :
    P.add (cast (congrArg₂ P.Hom hX hY) f) (cast (congrArg₂ P.Hom hX hY) g) =
      cast (congrArg₂ P.Hom hX hY) (P.add f g) := by
  subst hX; subst hY; rfl

private theorem cast_hom_inj {C : Cat.{u}} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f g : C.Hom X₁ Y₁}
    (h : cast (congrArg₂ C.Hom hX hY) f = cast (congrArg₂ C.Hom hX hY) g) : f = g := by
  subst hX; subst hY; exact h

private theorem cast_hom_shift {T : TriangulatedCat.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : T.Hom X₁ Y₁) :
    T.shiftMap (cast (congrArg₂ T.Hom hX hY) f) =
      cast (congrArg₂ T.Hom (congrArg T.shift hX) (congrArg T.shift hY)) (T.shiftMap f) := by
  subst hX; subst hY; rfl

private theorem cast_hom_unshift {T : TriangulatedCat.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : T.Hom X₁ Y₁) :
    T.unshiftMap (cast (congrArg₂ T.Hom hX hY) f) =
      cast (congrArg₂ T.Hom (congrArg T.unshift hX) (congrArg T.unshift hY)) (T.unshiftMap f) := by
  subst hX; subst hY; rfl

private theorem tri_shiftMap_inj (T : TriangulatedCat.{u}) {X Y : T.Obj} {f g : T.Hom X Y}
    (h : T.shiftMap f = T.shiftMap g) : f = g := by
  have h1 := T.unshiftMap_shiftMap f
  have h2 := T.unshiftMap_shiftMap g
  rw [← h1, ← h2, h]

private theorem tri_unshiftMap_id (T : TriangulatedCat.{u}) (X : T.Obj) :
    T.unshiftMap (T.id X) = T.id (T.unshift X) := by
  apply tri_shiftMap_inj T
  apply cast_hom_inj (C := T.toCat) (T.shift_unshift X) (T.shift_unshift X)
  rw [T.shiftMap_unshiftMap, T.shiftMap_id, cast_hom_id (C := T.toCat) (T.shift_unshift X)]

private theorem tri_unshiftMap_comp (T : TriangulatedCat.{u}) {X Y Z : T.Obj}
    (g : T.Hom Y Z) (f : T.Hom X Y) :
    T.unshiftMap (T.comp g f) = T.comp (T.unshiftMap g) (T.unshiftMap f) := by
  apply tri_shiftMap_inj T
  apply cast_hom_inj (C := T.toCat) (T.shift_unshift X) (T.shift_unshift Z)
  rw [T.shiftMap_unshiftMap, T.shiftMap_comp,
      ← cast_hom_comp (C := T.toCat) (T.shift_unshift X) (T.shift_unshift Y) (T.shift_unshift Z),
      T.shiftMap_unshiftMap, T.shiftMap_unshiftMap]

private theorem tri_unshiftMap_add (T : TriangulatedCat.{u}) {X Y : T.Obj}
    (f g : T.Hom X Y) :
    T.unshiftMap (T.add f g) = T.add (T.unshiftMap f) (T.unshiftMap g) := by
  apply tri_shiftMap_inj T
  apply cast_hom_inj (C := T.toCat) (T.shift_unshift X) (T.shift_unshift Y)
  rw [T.shiftMap_unshiftMap, T.shiftMap_add,
      ← cast_hom_add (P := T.toPreAddCat) (T.shift_unshift X) (T.shift_unshift Y),
      T.shiftMap_unshiftMap, T.shiftMap_unshiftMap]

private theorem tri_unshiftMap_zero (T : TriangulatedCat.{u}) (X Y : T.Obj) :
    T.unshiftMap (T.zero X Y) = T.zero (T.unshift X) (T.unshift Y) := by
  apply pa_add_left_cancel T.toPreAddCat (f := T.unshiftMap (T.zero X Y))
  rw [← tri_unshiftMap_add, T.zero_add, pa_add_zero]

private theorem tri_shiftMap_isIso (T : TriangulatedCat.{u}) {X Y : T.Obj} {f : T.Hom X Y}
    (hf : IsIso T.toCat f) : IsIso T.toCat (T.shiftMap f) := by
  rcases hf with ⟨g, hgf, hfg⟩
  exact ⟨T.shiftMap g, by rw [← T.shiftMap_comp, hgf, T.shiftMap_id],
    by rw [← T.shiftMap_comp, hfg, T.shiftMap_id]⟩

private theorem tri_unshiftMap_isIso (T : TriangulatedCat.{u}) {X Y : T.Obj} {f : T.Hom X Y}
    (hf : IsIso T.toCat f) : IsIso T.toCat (T.unshiftMap f) := by
  rcases hf with ⟨g, hgf, hfg⟩
  exact ⟨T.unshiftMap g, by rw [← tri_unshiftMap_comp, hgf, tri_unshiftMap_id],
    by rw [← tri_unshiftMap_comp, hfg, tri_unshiftMap_id]⟩

private theorem tri_comp_zero (T : TriangulatedCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) : T.comp g f = T.zero X Z := by
  have hcomm : T.comp f (T.id X) = T.comp f (T.id X) := rfl
  rcases T.tr3_mor (T.id X) f (T.tr1_id X) htri hcomm with ⟨w, hw, _⟩
  rw [← hw, T.from_zero_unique w, ← tri_zero_eq_comp]

private theorem tri_weak_ker (T : TriangulatedCat.{u}) {X Y Z W : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) (t : T.Hom W Y) (hgt : T.comp g t = T.zero W Z) :
    ∃ r : T.Hom W X, T.comp f r = t := by
  have h1 : T.DistTri (T.toZero W) (T.fromZero (T.shift W)) (T.neg (T.shiftMap (T.id W))) :=
    (T.tr2_rot).mp (T.tr1_id W)
  have h2 : T.DistTri g h (T.neg (T.shiftMap f)) := (T.tr2_rot).mp htri
  have hcomm : T.comp (T.fromZero Z) (T.toZero W) = T.comp g t := by
    rw [← tri_zero_eq_comp, hgt]
  rcases T.tr3_mor t (T.fromZero Z) h1 h2 hcomm with ⟨w, _, hw2⟩
  rw [T.shiftMap_id, pa_comp_neg, T.comp_id, pa_neg_comp] at hw2
  have hsw : T.shiftMap t = T.comp (T.shiftMap f) w := by
    have := congrArg T.neg hw2
    rw [pa_neg_neg, pa_neg_neg] at this
    exact this
  let r : T.Hom W X :=
    cast (congrArg₂ T.Hom (T.unshift_shift W) (T.unshift_shift X)) (T.unshiftMap w)
  refine ⟨r, ?_⟩
  apply tri_shiftMap_inj T
  rw [T.shiftMap_comp, hsw]
  congr 1
  simp only [r]
  rw [cast_hom_shift (T.unshift_shift W) (T.unshift_shift X)]
  exact T.shiftMap_unshiftMap w

private theorem tri_shift (T : TriangulatedCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    T.DistTri (T.shiftMap f) (T.shiftMap g) (T.neg (T.shiftMap h)) := by
  have h1 := (T.tr2_rot).mp htri
  have h2 := (T.tr2_rot).mp h1
  have h3 := (T.tr2_rot).mp h2
  refine T.tr0_iso (T.neg (T.id (T.shift X))) (T.id (T.shift Y)) (T.neg (T.id (T.shift Z)))
    ⟨T.neg (T.id (T.shift X)), by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp],
      by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp]⟩
    (isIso_id T.toCat _)
    ⟨T.neg (T.id (T.shift Z)), by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp],
      by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp]⟩
    ?_ ?_ ?_ h3
  · rw [T.id_comp, pa_comp_neg, T.comp_id]
  · rw [pa_neg_comp, T.id_comp, T.comp_id, pa_neg_neg]
  · rw [tri_shiftMap_neg, T.shiftMap_id, pa_neg_comp, T.id_comp, pa_comp_neg, T.comp_id, pa_neg_neg]

private theorem tri_rot_back (T : TriangulatedCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    ∃ (v : T.Hom (T.unshift Z) X),
      T.DistTri v f (cast (congrArg₂ T.Hom rfl (T.shift_unshift Z).symm) g) ∧
      T.shiftMap v = T.neg (cast (congrArg₂ T.Hom (T.shift_unshift Z).symm rfl) h) := by
  let h' : T.Hom (T.shift (T.unshift Z)) (T.shift X) :=
    cast (congrArg₂ T.Hom (T.shift_unshift Z).symm rfl) h
  let g' : T.Hom Y (T.shift (T.unshift Z)) :=
    cast (congrArg₂ T.Hom rfl (T.shift_unshift Z).symm) g
  let v : T.Hom (T.unshift Z) X :=
    T.neg (cast (congrArg₂ T.Hom (T.unshift_shift (T.unshift Z)) (T.unshift_shift X))
      (T.unshiftMap h'))
  have hsv : T.shiftMap v = T.neg h' := by
    simp only [v]
    rw [tri_shiftMap_neg, cast_hom_shift (T.unshift_shift (T.unshift Z)) (T.unshift_shift X), T.shiftMap_unshiftMap h']
  have htr : T.DistTri f g' (T.neg (T.shiftMap v)) := by
    rw [hsv, pa_neg_neg]
    have hZ := T.shift_unshift Z
    have hcast_tri : ∀ {Z' : T.Obj} (hEq : Z' = Z),
        T.DistTri f (cast (congrArg₂ T.Hom rfl hEq.symm) g)
          (cast (congrArg₂ T.Hom hEq.symm rfl) h) := by
      intro Z' hEq; subst hEq; exact htri
    exact hcast_tri hZ
  exact ⟨v, (T.tr2_rot).mpr htr, hsv⟩

private theorem tri_unshift (T : TriangulatedCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    ∃ h' : T.Hom (T.unshift Z) (T.shift (T.unshift X)),
      T.DistTri (T.unshiftMap f) (T.unshiftMap g) h' := by
  rcases tri_rot_back T htri with ⟨v₁, ht1, _⟩
  rcases tri_rot_back T ht1 with ⟨v₂, ht2, hv2⟩
  rcases tri_rot_back T ht2 with ⟨v₃, ht3, hv3⟩
  have hv3_eq : v₃ = T.neg (T.unshiftMap f) := by
    apply tri_shiftMap_inj T
    rw [hv3, tri_shiftMap_neg]
    congr 1
    apply cast_hom_inj (C := T.toCat) (T.shift_unshift X) (T.shift_unshift Y)
    rw [T.shiftMap_unshiftMap]
    have hhelp : ∀ {A B : T.Obj} (hA : A = X) (hB : B = Y) (u : T.Hom X Y),
        cast (congrArg₂ T.Hom hA hB)
          (cast (congrArg₂ T.Hom hA.symm rfl) (cast (congrArg₂ T.Hom rfl hB.symm) u)) = u := by
      intro A B hA hB u; subst hA; subst hB; rfl
    exact hhelp (T.shift_unshift X) (T.shift_unshift Y) f
  have hv2_eq : v₂ = T.neg (T.unshiftMap g) := by
    apply tri_shiftMap_inj T
    rw [hv2, tri_shiftMap_neg]
    congr 1
    apply cast_hom_inj (C := T.toCat) (T.shift_unshift Y) (T.shift_unshift Z)
    rw [T.shiftMap_unshiftMap]
    have hhelp : ∀ {A B : T.Obj} (hA : A = Y) (hB : B = Z) (u : T.Hom Y Z),
        cast (congrArg₂ T.Hom hA hB)
          (cast (congrArg₂ T.Hom hA.symm rfl) (cast (congrArg₂ T.Hom rfl hB.symm) u)) = u := by
      intro A B hA hB u; subst hA; subst hB; rfl
    exact hhelp (T.shift_unshift Y) (T.shift_unshift Z) g
  refine ⟨cast (congrArg₂ T.Hom rfl (T.shift_unshift X).symm) v₁, ?_⟩
  refine T.tr0_iso (T.neg (T.id (T.unshift X))) (T.id (T.unshift Y)) (T.neg (T.id (T.unshift Z)))
    ⟨T.neg (T.id _), by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp],
      by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp]⟩
    (isIso_id T.toCat _)
    ⟨T.neg (T.id _), by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp],
      by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp]⟩
    ?_ ?_ ?_ ht3
  · rw [T.id_comp, hv3_eq, pa_comp_neg, T.comp_id]
  · rw [pa_neg_comp, T.id_comp, hv2_eq, T.comp_id, pa_neg_neg]
  · rw [tri_shiftMap_neg, T.shiftMap_id, pa_neg_comp, T.id_comp, pa_comp_neg, T.comp_id]

private theorem tri_shiftNat (T : TriangulatedCat.{u}) (n : Nat) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    ∃ h' : T.Hom (shiftNat T n Z) (T.shift (shiftNat T n X)),
      T.DistTri (shiftNatMap T n f) (shiftNatMap T n g) h' := by
  induction n with
  | zero => exact ⟨h, htri⟩
  | succ k ih =>
    rcases ih with ⟨hk, htk⟩
    exact ⟨T.neg (T.shiftMap hk), tri_shift T htk⟩

private theorem tri_unshiftNat (T : TriangulatedCat.{u}) (n : Nat) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    ∃ h' : T.Hom (unshiftNat T n Z) (T.shift (unshiftNat T n X)),
      T.DistTri (unshiftNatMap T n f) (unshiftNatMap T n g) h' := by
  induction n with
  | zero => exact ⟨h, htri⟩
  | succ k ih =>
    rcases ih with ⟨hk, htk⟩
    exact tri_unshift T htk

private theorem tri_shiftN (T : TriangulatedCat.{u}) (n : Int) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    ∃ h' : T.Hom (shiftN T n Z) (T.shift (shiftN T n X)),
      T.DistTri (shiftNMap T n f) (shiftNMap T n g) h' := by
  cases n with
  | ofNat k => exact tri_shiftNat T k htri
  | negSucc k => exact tri_unshiftNat T (k + 1) htri

private theorem shiftNatMap_id (T : TriangulatedCat.{u}) (n : Nat) (X : T.Obj) :
    shiftNatMap T n (T.id X) = T.id (shiftNat T n X) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [shiftNatMap, shiftNat, ih, T.shiftMap_id]

private theorem unshiftNatMap_id (T : TriangulatedCat.{u}) (n : Nat) (X : T.Obj) :
    unshiftNatMap T n (T.id X) = T.id (unshiftNat T n X) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [unshiftNatMap, unshiftNat, ih, tri_unshiftMap_id]

private theorem shiftNMap_id (T : TriangulatedCat.{u}) (n : Int) (X : T.Obj) :
    shiftNMap T n (T.id X) = T.id (shiftN T n X) := by
  cases n with
  | ofNat k => exact shiftNatMap_id T k X
  | negSucc k => exact unshiftNatMap_id T (k + 1) X

private theorem shiftNatMap_comp (T : TriangulatedCat.{u}) (n : Nat) {X Y Z : T.Obj}
    (g : T.Hom Y Z) (f : T.Hom X Y) :
    shiftNatMap T n (T.comp g f) = T.comp (shiftNatMap T n g) (shiftNatMap T n f) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [shiftNatMap, ih, T.shiftMap_comp]; rfl

private theorem unshiftNatMap_comp (T : TriangulatedCat.{u}) (n : Nat) {X Y Z : T.Obj}
    (g : T.Hom Y Z) (f : T.Hom X Y) :
    unshiftNatMap T n (T.comp g f) = T.comp (unshiftNatMap T n g) (unshiftNatMap T n f) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [unshiftNatMap, ih, tri_unshiftMap_comp]; rfl

private theorem shiftNMap_comp (T : TriangulatedCat.{u}) (n : Int) {X Y Z : T.Obj}
    (g : T.Hom Y Z) (f : T.Hom X Y) :
    shiftNMap T n (T.comp g f) = T.comp (shiftNMap T n g) (shiftNMap T n f) := by
  cases n with
  | ofNat k => exact shiftNatMap_comp T k g f
  | negSucc k => exact unshiftNatMap_comp T (k + 1) g f

private theorem shiftNat_shift (T : TriangulatedCat.{u}) (k : Nat) (X : T.Obj) :
    shiftNat T k (T.shift X) = shiftNat T (k + 1) X := by
  induction k with
  | zero => rfl
  | succ m ih => exact congrArg T.shift ih

private theorem unshiftNat_shift (T : TriangulatedCat.{u}) (k : Nat) (X : T.Obj) :
    unshiftNat T (k + 1) (T.shift X) = unshiftNat T k X := by
  induction k with
  | zero => exact T.unshift_shift X
  | succ m ih => exact congrArg T.unshift ih

private theorem shiftN_shift (T : TriangulatedCat.{u}) (n : Int) (X : T.Obj) :
    shiftN T n (T.shift X) = shiftN T (n + 1) X := by
  cases n with
  | ofNat k => exact shiftNat_shift T k X
  | negSucc k =>
    cases k with
    | zero => exact T.unshift_shift X
    | succ m => exact unshiftNat_shift T (m + 1) X

private theorem shiftN_unshift (T : TriangulatedCat.{u}) (n : Int) (X : T.Obj) :
    shiftN T n (T.unshift X) = shiftN T (n - 1) X := by
  have h1 := shiftN_shift T (n - 1) (T.unshift X)
  rw [T.shift_unshift, Int.sub_add_cancel] at h1
  exact h1.symm

private theorem shiftNatMap_shift (T : TriangulatedCat.{u}) (k : Nat) {X Y : T.Obj}
    (f : T.Hom X Y) :
    cast (congrArg₂ T.Hom (shiftNat_shift T k X) (shiftNat_shift T k Y))
      (shiftNatMap T k (T.shiftMap f)) = shiftNatMap T (k + 1) f := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change cast (congrArg₂ T.Hom (congrArg T.shift (shiftNat_shift T m X))
      (congrArg T.shift (shiftNat_shift T m Y))) (T.shiftMap (shiftNatMap T m (T.shiftMap f))) =
      T.shiftMap (shiftNatMap T (m + 1) f)
    rw [← cast_hom_shift (shiftNat_shift T m X) (shiftNat_shift T m Y), ih]

private theorem unshiftNatMap_shift (T : TriangulatedCat.{u}) (k : Nat) {X Y : T.Obj}
    (f : T.Hom X Y) :
    cast (congrArg₂ T.Hom (unshiftNat_shift T k X) (unshiftNat_shift T k Y))
      (unshiftNatMap T (k + 1) (T.shiftMap f)) = unshiftNatMap T k f := by
  induction k with
  | zero => exact T.unshiftMap_shiftMap f
  | succ m ih =>
    change cast (congrArg₂ T.Hom (congrArg T.unshift (unshiftNat_shift T m X))
      (congrArg T.unshift (unshiftNat_shift T m Y)))
      (T.unshiftMap (unshiftNatMap T (m + 1) (T.shiftMap f))) =
      T.unshiftMap (unshiftNatMap T m f)
    rw [← cast_hom_unshift (unshiftNat_shift T m X) (unshiftNat_shift T m Y), ih]

private theorem shiftNMap_shift (T : TriangulatedCat.{u}) (n : Int) {X Y : T.Obj}
    (f : T.Hom X Y) :
    cast (congrArg₂ T.Hom (shiftN_shift T n X) (shiftN_shift T n Y))
      (shiftNMap T n (T.shiftMap f)) = shiftNMap T (n + 1) f := by
  cases n with
  | ofNat k => exact shiftNatMap_shift T k f
  | negSucc k =>
    cases k with
    | zero => exact T.unshiftMap_shiftMap f
    | succ m => exact unshiftNatMap_shift T (m + 1) f

private theorem Hn_comp {T : TriangulatedCat.{u}} (t : TStructureWithHeart T) (n : Int)
    {X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y) :
    HnMap t n (T.comp g f) = t.heart.comp (HnMap t n g) (HnMap t n f) := by
  unfold HnMap
  rw [shiftNMap_comp, t.H0_comp]; rfl

private theorem Hn_exact {T : TriangulatedCat.{u}} (t : TStructureWithHeart T) (n : Int)
    {X Y Z : T.Obj} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    ExactAt t.heart (HnMap t n f) (HnMap t n g) := by
  rcases tri_shiftN T n htri with ⟨h', htri'⟩
  exact t.H0_exact htri'

private theorem Hn_zeroObj_iso {T : TriangulatedCat.{u}} (t : TStructureWithHeart T) (n : Int) :
    CatIso t.heart.toCat (HnObj t n T.zeroObj) t.heart.zeroObj := by
  have hincl0 : CatIso T.toCat (t.inclObj t.heart.zeroObj) T.zeroObj := by
    have hid0 : t.heart.id t.heart.zeroObj = t.heart.zero t.heart.zeroObj t.heart.zeroObj :=
      (t.heart.zero_hom_unique _).trans (t.heart.zero_hom_unique _).symm
    have hT0 : T.id (t.inclObj t.heart.zeroObj) =
        T.zero (t.inclObj t.heart.zeroObj) (t.inclObj t.heart.zeroObj) := by
      rw [← t.incl_id, hid0, t.incl_zero]
    refine ⟨T.toZero _, T.fromZero _, ?_, (T.zero_hom_unique _).trans (T.zero_hom_unique _).symm⟩
    rw [← tri_zero_eq_comp, hT0]
  have hle0 : t.le0 T.zeroObj := t.le0_iso hincl0 (t.incl_le0 t.heart.zeroObj)
  have hsh0 : CatIso T.toCat (T.shift T.zeroObj) T.zeroObj := by
    have h1 : T.id (T.shift T.zeroObj) = T.zero (T.shift T.zeroObj) (T.shift T.zeroObj) := by
      rw [← T.shiftMap_id, T.zero_hom_unique (T.id T.zeroObj),
          ← T.zero_hom_unique (T.zero T.zeroObj T.zeroObj), tri_shiftMap_zero]
    refine ⟨T.toZero _, T.fromZero _, ?_, (T.zero_hom_unique _).trans (T.zero_hom_unique _).symm⟩
    rw [← tri_zero_eq_comp, h1]
  have hun0 : CatIso T.toCat (T.unshift T.zeroObj) T.zeroObj := by
    have h1 : T.id (T.unshift T.zeroObj) = T.zero (T.unshift T.zeroObj) (T.unshift T.zeroObj) := by
      rw [← tri_unshiftMap_id, T.zero_hom_unique (T.id T.zeroObj),
          ← T.zero_hom_unique (T.zero T.zeroObj T.zeroObj), tri_unshiftMap_zero]
    refine ⟨T.toZero _, T.fromZero _, ?_, (T.zero_hom_unique _).trans (T.zero_hom_unique _).symm⟩
    rw [← tri_zero_eq_comp, h1]
  have hshiftN0 : ∀ k : Int, CatIso T.toCat (shiftN T k T.zeroObj) T.zeroObj := by
    intro k
    cases k with
    | ofNat m =>
      induction m with
      | zero => exact catIso_refl T.toCat _
      | succ r ih =>
        rcases ih with ⟨f, hf⟩
        exact catIso_trans ⟨T.shiftMap f, tri_shiftMap_isIso T hf⟩ hsh0
    | negSucc m =>
      have hu : ∀ j, CatIso T.toCat (unshiftNat T j T.zeroObj) T.zeroObj := by
        intro j
        induction j with
        | zero => exact catIso_refl T.toCat _
        | succ r ih =>
          rcases ih with ⟨f, hf⟩
          exact catIso_trans ⟨T.unshiftMap f, tri_unshiftMap_isIso T hf⟩ hun0
      exact hu (m + 1)
  have hle_un : t.le0 (T.unshift (shiftN T n T.zeroObj)) := by
    rcases hshiftN0 n with ⟨f, hf⟩
    exact t.le0_iso (catIso_symm (catIso_trans ⟨T.unshiftMap f, tri_unshiftMap_isIso T hf⟩ hun0)) hle0
  exact t.H0_leNeg1_zero hle_un

private theorem le0_shiftNat {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X : T.Obj} (hX : t.le0 X) (k : Nat) : t.le0 (shiftNat T k X) := by
  induction k with
  | zero => exact hX
  | succ m ih => exact t.le0_shift ih

private theorem ge0_unshiftNat {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X : T.Obj} (hX : t.ge0 X) (k : Nat) : t.ge0 (unshiftNat T k X) := by
  induction k with
  | zero => exact hX
  | succ m ih => exact t.ge0_unshift ih

private theorem Hn_le0_zero {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X : T.Obj} (hX : t.le0 X) (k : Nat) :
    CatIso t.heart.toCat (HnObj t (Int.ofNat (k + 1)) X) t.heart.zeroObj := by
  apply t.H0_leNeg1_zero
  change t.le0 (T.unshift (T.shift (shiftNat T k X)))
  rw [T.unshift_shift]
  exact le0_shiftNat t hX k

private theorem Hn_leNeg1_zero {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X : T.Obj} (hX : t.le0 (T.unshift X)) (k : Nat) :
    CatIso t.heart.toCat (HnObj t (Int.ofNat k) X) t.heart.zeroObj := by
  cases k with
  | zero => exact t.H0_leNeg1_zero hX
  | succ m =>
    have hX0 : t.le0 X := by
      have h1 := t.le0_shift hX
      rwa [T.shift_unshift] at h1
    exact Hn_le0_zero t hX0 m

private theorem Hn_ge0_zero {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X : T.Obj} (hX : t.ge0 X) (k : Nat) :
    CatIso t.heart.toCat (HnObj t (Int.negSucc k) X) t.heart.zeroObj := by
  apply t.H0_ge1_zero
  change t.ge0 (T.shift (T.unshift (unshiftNat T k X)))
  rw [T.shift_unshift]
  exact ge0_unshiftNat t hX k

private theorem Hn_ge1_zero {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X : T.Obj} (hX : t.ge0 (T.shift X)) :
    ∀ n : Int, n ≤ 0 → CatIso t.heart.toCat (HnObj t n X) t.heart.zeroObj := by
  intro n hn
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact t.H0_ge1_zero hX
    | succ m => exact absurd hn (Int.not_le.mpr (Int.ofNat_lt.mpr (Nat.succ_pos m)))
  | negSucc k =>
    have hX0 : t.ge0 X := by
      have h1 := t.ge0_unshift hX
      rwa [T.unshift_shift] at h1
    exact Hn_ge0_zero t hX0 k

private theorem ab_iso_of_exact_zeros {A : AbelianCat.{u}} {W X Y Z : A.Obj}
    {f : A.Hom W X} {g : A.Hom X Y} {h : A.Hom Y Z}
    (h1 : ExactAt A f g) (h2 : ExactAt A g h)
    (hW : CatIso A.toCat W A.zeroObj) (hZ : CatIso A.toCat Z A.zeroObj) :
    IsIso A.toCat g := by
  apply ab_isIso_of_monic_epic A
  · apply ab_monic_of_ker_zero A
    rcases A.ker_lift g f h1.1 with ⟨u, hu⟩
    have hu_epic : IsEpic A.toCat u := h1.2 u hu
    rw [ab_iso_zero_iff]
    apply hu_epic
    rw [A.id_comp, pa_zero_comp]
    exact ab_hom_from_zero_iso A hW u
  · apply ab_epic_of_coker_zero A
    have hh0 : h = A.zero Y Z := ab_hom_to_zero_iso A hZ h
    have hki_iso : IsIso A.toCat (A.kerIncl h) := ab_kerIncl_iso_of_zero A h hh0
    rcases A.ker_lift h g h2.1 with ⟨v, hv⟩
    have hv_epic : IsEpic A.toCat v := h2.2 v hv
    have hg_epic : IsEpic A.toCat g := by
      rw [← hv]
      exact isEpic_comp (isEpic_of_isIso hki_iso) hv_epic
    exact ab_coker_zero_of_epic A hg_epic

private theorem cast_id_isIso {C : Cat.{u}} {X Y : C.Obj} (h : X = Y) :
    IsIso C (cast (congrArg (C.Hom X) h) (C.id X)) := by
  subst h; exact isIso_id C X

private theorem cast_H0_natural {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X₁ X₂ Y₁ Y₂ : T.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : T.Hom X₁ Y₁) :
    t.heart.comp (cast (congrArg (t.heart.Hom (t.H0Obj Y₁)) (congrArg t.H0Obj hY)) (t.heart.id _))
      (t.H0Map f) =
    t.heart.comp (t.H0Map (cast (congrArg₂ T.Hom hX hY) f))
      (cast (congrArg (t.heart.Hom (t.H0Obj X₁)) (congrArg t.H0Obj hX)) (t.heart.id _)) := by
  subst hX; subst hY; simp only [cast_eq, t.heart.id_comp, t.heart.comp_id]

private theorem cone_shortExact_coh {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {X Y W : T.Obj} {s : T.Hom X Y} {g : T.Hom Y W} {h : T.Hom W (T.shift X)}
    (htri : T.DistTri s g h) (n : Int) :
    ∃ (m : t.heart.Hom (t.heart.coker (HnMap t n s)) (HnObj t n W))
      (e : t.heart.Hom (HnObj t n W) (t.heart.ker (HnMap t (n + 1) s))),
      ShortExact t.heart m e := by
  have hex1 : ExactAt t.heart (HnMap t n s) (HnMap t n g) := Hn_exact t n htri
  have hrot1 : T.DistTri g h (T.neg (T.shiftMap s)) := (T.tr2_rot).mp htri
  have hex2 : ExactAt t.heart (HnMap t n g) (HnMap t n h) := Hn_exact t n hrot1
  have hrot2 : T.DistTri h (T.neg (T.shiftMap s)) (T.neg (T.shiftMap g)) := (T.tr2_rot).mp hrot1
  have hex3 : ExactAt t.heart (HnMap t n h) (HnMap t n (T.neg (T.shiftMap s))) := Hn_exact t n hrot2
  -- Transport HnMap t n h along shiftN_shift T n X to HnObj t (n + 1) X
  let isoShift : t.heart.Hom (HnObj t n (T.shift X)) (HnObj t (n + 1) X) :=
    cast (congrArg (t.heart.Hom (t.H0Obj (shiftN T n (T.shift X))))
      (congrArg t.H0Obj (shiftN_shift T n X))) (t.heart.id _)
  have hisoShift : IsIso t.heart.toCat isoShift :=
    cast_id_isIso (C := t.heart.toCat) (congrArg t.H0Obj (shiftN_shift T n X))
  let δ : t.heart.Hom (HnObj t n W) (HnObj t (n + 1) X) :=
    t.heart.comp isoShift (HnMap t n h)
  have hδ_exact_left : ExactAt t.heart (HnMap t n g) δ := by
    refine ⟨?_, ?_⟩
    · simp only [δ]
      rw [t.heart.comp_assoc, hex2.1, pa_comp_zero]
    · intro u hu
      have hki := ab_ker_iso_of_iso_left t.heart hisoShift (HnMap t n h)
      rcases hki with ⟨α, hα⟩
      have hu' : t.heart.comp (HnMap t n h) (t.heart.comp (t.heart.kerIncl δ) u) = t.heart.zero _ _ := by
        rw [hu, hex2.1]
      rcases t.heart.ker_lift (HnMap t n h) (HnMap t n g) hex2.1 with ⟨v, hv⟩
      have hv_epic : IsEpic t.heart.toCat v := hex2.2 v hv
      have h1 : t.heart.comp δ (t.heart.kerIncl (HnMap t n h)) = t.heart.zero _ _ := by
        simp only [δ]
        rw [t.heart.comp_assoc, t.heart.ker_comp, pa_comp_zero]
      rcases t.heart.ker_lift δ (t.heart.kerIncl (HnMap t n h)) h1 with ⟨j, hj⟩
      have hj_iso : IsIso t.heart.toCat j := by
        have h2 : t.heart.comp (HnMap t n h) (t.heart.kerIncl δ) = t.heart.zero _ _ := by
          apply isMonic_of_isIso hisoShift
          rw [← t.heart.comp_assoc, t.heart.ker_comp, pa_comp_zero]
        rcases t.heart.ker_lift (HnMap t n h) (t.heart.kerIncl δ) h2 with ⟨j', hj'⟩
        refine ⟨j', ?_, ?_⟩
        · apply t.heart.ker_monic (HnMap t n h)
          rw [← t.heart.comp_assoc, hj', hj, t.heart.comp_id]
        · apply t.heart.ker_monic δ
          rw [← t.heart.comp_assoc, hj, hj', t.heart.comp_id]
      have hu_eq : u = t.heart.comp j v := by
        apply t.heart.ker_monic δ
        rw [hu, ← t.heart.comp_assoc, hj, hv]
      rw [hu_eq]
      exact @isEpic_comp _ _ _ _ _ _ (@isEpic_of_isIso _ _ _ _ hj_iso) hv_epic
  have hδ_exact_right : ExactAt t.heart δ (HnMap t (n + 1) s) := by
    have hneg_eq : ∀ {A B : T.Obj} (f : T.Hom A B),
        T.neg f = T.comp (T.neg (T.id B)) f := fun f => by rw [pa_neg_comp, T.id_comp]
    have hneg_iso : ∀ B : T.Obj, IsIso T.toCat (T.neg (T.id B)) := fun B =>
      ⟨T.neg (T.id B), by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp],
        by rw [pa_neg_comp, pa_comp_neg, pa_neg_neg, T.id_comp]⟩
    have h_rel : HnMap t n (T.neg (T.shiftMap s)) =
        t.heart.comp (HnMap t n (T.neg (T.id (T.shift Y)))) (HnMap t n (T.shiftMap s)) := by
      rw [← Hn_comp, ← hneg_eq]
    have hiso_neg : IsIso t.heart.toCat (HnMap t n (T.neg (T.id (T.shift Y)))) := by
      rcases hneg_iso (T.shift Y) with ⟨g', h1, h2⟩
      exact ⟨HnMap t n g',
        by rw [← Hn_comp, h1]; unfold HnMap; rw [shiftNMap_id, t.H0_id]; rfl,
        by rw [← Hn_comp, h2]; unfold HnMap; rw [shiftNMap_id, t.H0_id]; rfl⟩
    let isoY : t.heart.Hom (HnObj t n (T.shift Y)) (HnObj t (n + 1) Y) :=
      cast (congrArg (t.heart.Hom (t.H0Obj (shiftN T n (T.shift Y))))
        (congrArg t.H0Obj (shiftN_shift T n Y))) (t.heart.id _)
    have hisoY : IsIso t.heart.toCat isoY :=
      cast_id_isIso (C := t.heart.toCat) (congrArg t.H0Obj (shiftN_shift T n Y))
    have hshift_eq : t.heart.comp isoY (HnMap t n (T.shiftMap s)) =
        t.heart.comp (HnMap t (n + 1) s) isoShift := by
      have hnat := cast_H0_natural t (shiftN_shift T n X) (shiftN_shift T n Y)
        (shiftNMap T n (T.shiftMap s))
      rw [shiftNMap_shift T n s] at hnat
      exact hnat
    have hcomp0 : t.heart.comp (HnMap t (n + 1) s) δ = t.heart.zero _ _ := by
      simp only [δ]
      rw [← t.heart.comp_assoc, ← hshift_eq, t.heart.comp_assoc]
      have h0 : t.heart.comp (HnMap t n (T.shiftMap s)) (HnMap t n h) = t.heart.zero _ _ := by
        apply isMonic_of_isIso hiso_neg
        rw [← t.heart.comp_assoc, ← h_rel, hex3.1, pa_comp_zero]
      rw [h0, pa_comp_zero]
    refine ⟨hcomp0, ?_⟩
    intro u hu
    have h0 : t.heart.comp (HnMap t n (T.neg (T.shiftMap s))) (HnMap t n h) = t.heart.zero _ _ := hex3.1
    rcases t.heart.ker_lift (HnMap t n (T.neg (T.shiftMap s))) (HnMap t n h) h0 with ⟨v, hv⟩
    have hv_epic : IsEpic t.heart.toCat v := hex3.2 v hv
    have h1 : t.heart.comp (HnMap t (n + 1) s) (t.heart.comp isoShift (t.heart.kerIncl (HnMap t n (T.neg (T.shiftMap s))))) = t.heart.zero _ _ := by
      rw [← t.heart.comp_assoc, ← hshift_eq, t.heart.comp_assoc]
      have hker0 : t.heart.comp (HnMap t n (T.shiftMap s))
          (t.heart.kerIncl (HnMap t n (T.neg (T.shiftMap s)))) = t.heart.zero _ _ := by
        apply isMonic_of_isIso hiso_neg
        rw [← t.heart.comp_assoc, ← h_rel, t.heart.ker_comp, pa_comp_zero]
      rw [hker0, pa_comp_zero]
    rcases t.heart.ker_lift (HnMap t (n + 1) s) _ h1 with ⟨j, hj⟩
    have hj_iso : IsIso t.heart.toCat j := by
      rcases hisoShift with ⟨isoShift', hS1, hS2⟩
      have h2 : t.heart.comp (HnMap t n (T.neg (T.shiftMap s)))
          (t.heart.comp isoShift' (t.heart.kerIncl (HnMap t (n + 1) s))) = t.heart.zero _ _ := by
        rw [h_rel, t.heart.comp_assoc]
        have h3 : t.heart.comp (HnMap t n (T.shiftMap s))
            (t.heart.comp isoShift' (t.heart.kerIncl (HnMap t (n + 1) s))) = t.heart.zero _ _ := by
          apply isMonic_of_isIso hisoY
          rw [← t.heart.comp_assoc, hshift_eq, t.heart.comp_assoc, ← t.heart.comp_assoc isoShift,
              hS2, t.heart.id_comp, t.heart.ker_comp, pa_comp_zero]
        rw [h3, pa_comp_zero]
      rcases t.heart.ker_lift (HnMap t n (T.neg (T.shiftMap s))) _ h2 with ⟨j', hj'⟩
      refine ⟨j', ?_, ?_⟩
      · apply t.heart.ker_monic (HnMap t n (T.neg (T.shiftMap s)))
        rw [← t.heart.comp_assoc, hj', t.heart.comp_assoc, hj, ← t.heart.comp_assoc,
            hS1, t.heart.id_comp, t.heart.comp_id]
      · apply t.heart.ker_monic (HnMap t (n + 1) s)
        rw [← t.heart.comp_assoc, hj, t.heart.comp_assoc, hj', ← t.heart.comp_assoc,
            hS2, t.heart.id_comp, t.heart.comp_id]
    have hu_eq : u = t.heart.comp j v := by
      apply t.heart.ker_monic (HnMap t (n + 1) s)
      rw [hu, ← t.heart.comp_assoc, hj, t.heart.comp_assoc, hv]
    rw [hu_eq]
    exact @isEpic_comp _ _ _ _ _ _ (@isEpic_of_isIso _ _ _ _ hj_iso) hv_epic
  -- Build the short exact sequence `0 → coker(Hn s) —m→ Hn(W) —e→ ker(H^{n+1} s) → 0`
  rcases t.heart.coker_desc (HnMap t n s) (HnMap t n g) hex1.1 with ⟨m, hm⟩
  rcases t.heart.ker_lift (HnMap t (n + 1) s) δ hδ_exact_right.1 with ⟨e, he⟩
  have hm_monic : IsMonic t.heart.toCat m := by
    apply ab_monic_of_ker_zero t.heart
    rcases t.heart.coim_iso_im (HnMap t n g) with ⟨φ, hφ, hfac⟩
    rcases t.heart.ker_lift (HnMap t n g) (HnMap t n s) hex1.1 with ⟨q, hq⟩
    have hq_epic : IsEpic t.heart.toCat q := hex1.2 q hq
    have h1 : t.heart.comp (t.heart.cokerProj (t.heart.kerIncl (HnMap t n g))) (HnMap t n s) =
        t.heart.zero _ _ := by
      rw [← hq, ← t.heart.comp_assoc, t.heart.coker_comp, pa_zero_comp]
    have h2 : t.heart.comp (t.heart.cokerProj (HnMap t n s)) (t.heart.kerIncl (HnMap t n g)) =
        t.heart.zero _ _ := by
      apply hq_epic
      rw [t.heart.comp_assoc, hq, t.heart.coker_comp, pa_zero_comp]
    rcases t.heart.coker_desc (HnMap t n s) _ h1 with ⟨α, hα⟩
    rcases t.heart.coker_desc (t.heart.kerIncl (HnMap t n g)) _ h2 with ⟨β, hβ⟩
    have hα_iso : IsIso t.heart.toCat α := by
      refine ⟨β, ?_, ?_⟩
      · apply t.heart.coker_epic (HnMap t n s)
        rw [t.heart.comp_assoc, hα, hβ, t.heart.id_comp]
      · apply t.heart.coker_epic (t.heart.kerIncl (HnMap t n g))
        rw [t.heart.comp_assoc, hβ, hα, t.heart.id_comp]
    have hm_fac : m = t.heart.comp (t.heart.kerIncl (t.heart.cokerProj (HnMap t n g)))
        (t.heart.comp φ α) := by
      apply t.heart.coker_epic (HnMap t n s)
      rw [hm, t.heart.comp_assoc, t.heart.comp_assoc, hα, hfac]
    rw [hm_fac]
    exact ab_ker_zero_of_monic t.heart
      (isMonic_comp (t.heart.ker_monic _) (isMonic_comp (isMonic_of_isIso hφ) (isMonic_of_isIso hα_iso)))
  have he_epic : IsEpic t.heart.toCat e := hδ_exact_right.2 e he
  have hme_exact : ExactAt t.heart m e := by
    refine ⟨?_, ?_⟩
    · apply t.heart.ker_monic (HnMap t (n + 1) s)
      apply t.heart.coker_epic (HnMap t n s)
      rw [← t.heart.comp_assoc, he, t.heart.comp_assoc, hm, hδ_exact_left.1,
          pa_comp_zero, pa_zero_comp]
    · intro u hu
      have hke : t.heart.comp δ (t.heart.kerIncl e) = t.heart.zero _ _ := by
        rw [← he, t.heart.comp_assoc, t.heart.ker_comp, pa_comp_zero]
      have hek : t.heart.comp e (t.heart.kerIncl δ) = t.heart.zero _ _ := by
        apply t.heart.ker_monic (HnMap t (n + 1) s)
        rw [← t.heart.comp_assoc, he, t.heart.ker_comp, pa_comp_zero]
      rcases t.heart.ker_lift δ (t.heart.kerIncl e) hke with ⟨a, ha⟩
      rcases t.heart.ker_lift e (t.heart.kerIncl δ) hek with ⟨b, hb⟩
      have hb_iso : IsIso t.heart.toCat b := by
        refine ⟨a, ?_, ?_⟩
        · apply t.heart.ker_monic δ
          rw [← t.heart.comp_assoc, ha, hb, t.heart.comp_id]
        · apply t.heart.ker_monic e
          rw [← t.heart.comp_assoc, hb, ha, t.heart.comp_id]
      rcases t.heart.ker_lift δ (HnMap t n g) hδ_exact_left.1 with ⟨v, hv⟩
      have hv_epic : IsEpic t.heart.toCat v := hδ_exact_left.2 v hv
      have hu_eq : t.heart.comp u (t.heart.cokerProj (HnMap t n s)) = t.heart.comp b v := by
        apply t.heart.ker_monic e
        rw [← t.heart.comp_assoc, hu, hm, ← t.heart.comp_assoc, hb, hv]
      intro Z x y hxy
      apply isEpic_comp (isEpic_of_isIso hb_iso) hv_epic
      rw [← hu_eq, ← t.heart.comp_assoc, ← t.heart.comp_assoc, hxy]
  exact ⟨m, e, hm_monic, he_epic, hme_exact⟩

private theorem coneInC_iff {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) {X Y : T.Obj} (s : T.Hom X Y) :
    coneInC (cohomSubcat t S) s ↔
      ∀ n : Int, S (t.heart.ker (HnMap t n s)) ∧ S (t.heart.coker (HnMap t n s)) := by
  constructor
  · rintro ⟨W, g, h, htri, hW⟩ n
    have h1 := cone_shortExact_coh t htri n
    rcases h1 with ⟨m₁, e₁, hm1, _, _⟩
    have hcoker : S (t.heart.coker (HnMap t n s)) := hS.sub_closed m₁ hm1 (hW n)
    have h2 := cone_shortExact_coh t htri (n - 1)
    rcases h2 with ⟨m₂, e₂, _, he2, _⟩
    have hker : S (t.heart.ker (HnMap t n s)) := by
      have hsub : (n - 1) + 1 = n := Int.sub_add_cancel n 1
      have h3 := hS.quot_closed e₂ he2 (hW (n - 1))
      rwa [hsub] at h3
    exact ⟨hker, hcoker⟩
  · intro hall
    rcases T.tr1_cone s with ⟨W, g, h, htri⟩
    refine ⟨W, g, h, htri, fun n => ?_⟩
    rcases cone_shortExact_coh t htri n with ⟨m, e, hse⟩
    exact hS.ext_closed m e hse (hall n).2 (hall (n + 1)).1

private theorem cohomSubcat_properties {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) :
    let C := cohomSubcat t S
    C T.zeroObj ∧
    (∀ X, C X → C (T.shift X) ∧ C (T.unshift X)) ∧
    (∀ {X Y Z} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
      T.DistTri f g h → C X → C Z → C Y) ∧
    (∀ X, C X → C (t.tauLe0 X) ∧ C (t.tauGe1 X)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact hS.iso_closed (catIso_symm (Hn_zeroObj_iso t n)) hS.zero_mem
  · intro X hX
    constructor
    · intro n
      change S (t.H0Obj (shiftN T n (T.shift X)))
      rw [shiftN_shift]
      exact hX (n + 1)
    · intro n
      change S (t.H0Obj (shiftN T n (T.unshift X)))
      rw [shiftN_unshift]
      exact hX (n - 1)
  · intro X Y Z f g h htri hX hZ n
    exact serre_of_exact hS (Hn_exact t n htri) (hX n) (hZ n)
  · intro X hX
    have htri := t.trunc_tri X
    constructor
    · intro n
      cases n with
      | ofNat k =>
        cases k with
        | zero =>
          -- n = 0: H^{-1}(tauGe1 X) = 0 and H^0(tauGe1 X) = 0
          rcases tri_rot_back T htri with ⟨v, hrot, _⟩
          have hex1 := Hn_exact t 0 hrot
          have hex2 := Hn_exact t 0 htri
          have h0 : CatIso t.heart.toCat (HnObj t 0 (T.unshift (t.tauGe1 X))) t.heart.zeroObj := by
            change CatIso t.heart.toCat (t.H0Obj (shiftN T 0 (T.unshift (t.tauGe1 X)))) t.heart.zeroObj
            rw [shiftN_unshift]
            exact Hn_ge1_zero t (t.tauGe1_mem X) (-1) (by omega)
          have h1 : CatIso t.heart.toCat (HnObj t 0 (t.tauGe1 X)) t.heart.zeroObj :=
            Hn_ge1_zero t (t.tauGe1_mem X) 0 (by omega)
          have hiso := ab_iso_of_exact_zeros hex1 hex2 h0 h1
          exact hS.iso_closed (catIso_symm ⟨_, hiso⟩) (hX 0)
        | succ m =>
          exact hS.iso_closed (catIso_symm (Hn_le0_zero t (t.tauLe0_mem X) m)) hS.zero_mem
      | negSucc k =>
        rcases tri_rot_back T htri with ⟨v, hrot, _⟩
        have hex1 := Hn_exact t (Int.negSucc k) hrot
        have hex2 := Hn_exact t (Int.negSucc k) htri
        have h0 : CatIso t.heart.toCat
            (HnObj t (Int.negSucc k) (T.unshift (t.tauGe1 X))) t.heart.zeroObj := by
          change CatIso t.heart.toCat
            (t.H0Obj (shiftN T (Int.negSucc k) (T.unshift (t.tauGe1 X)))) t.heart.zeroObj
          rw [shiftN_unshift]
          exact Hn_ge1_zero t (t.tauGe1_mem X) (Int.negSucc k - 1) (by omega)
        have h1 : CatIso t.heart.toCat (HnObj t (Int.negSucc k) (t.tauGe1 X)) t.heart.zeroObj :=
          Hn_ge1_zero t (t.tauGe1_mem X) (Int.negSucc k) (by omega)
        have hiso := ab_iso_of_exact_zeros hex1 hex2 h0 h1
        exact hS.iso_closed (catIso_symm ⟨_, hiso⟩) (hX (Int.negSucc k))
    · intro n
      cases n with
      | ofNat k =>
        cases k with
        | zero =>
          exact hS.iso_closed (catIso_symm (Hn_ge1_zero t (t.tauGe1_mem X) 0 (by omega))) hS.zero_mem
        | succ m =>
          have hrot := (T.tr2_rot).mp htri
          have hex1 := Hn_exact t (Int.ofNat (m + 1)) htri
          have hex2 := Hn_exact t (Int.ofNat (m + 1)) hrot
          have h0 : CatIso t.heart.toCat
              (HnObj t (Int.ofNat (m + 1)) (t.tauLe0 X)) t.heart.zeroObj :=
            Hn_le0_zero t (t.tauLe0_mem X) m
          have h1 : CatIso t.heart.toCat
              (HnObj t (Int.ofNat (m + 1)) (T.shift (t.tauLe0 X))) t.heart.zeroObj := by
            change CatIso t.heart.toCat
              (t.H0Obj (shiftN T (Int.ofNat (m + 1)) (T.shift (t.tauLe0 X)))) t.heart.zeroObj
            rw [shiftN_shift]
            exact Hn_le0_zero t (t.tauLe0_mem X) (m + 1)
          have hiso := ab_iso_of_exact_zeros hex1 hex2 h0 h1
          exact hS.iso_closed ⟨_, hiso⟩ (hX (Int.ofNat (m + 1)))
      | negSucc k =>
        exact hS.iso_closed
          (catIso_symm (Hn_ge1_zero t (t.tauGe1_mem X) (Int.negSucc k) (by omega))) hS.zero_mem

private theorem coneInC_rightMultSys {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) :
    RightMultSys T.toCat (coneInC (cohomSubcat t S)) := by
  have hC := cohomSubcat_properties t hS
  have hSS := serreMult_rightMultSys hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨T.zeroObj, T.toZero X, T.fromZero (T.shift X), T.tr1_id X, hC.1⟩
  · intro X Y Z g f hg hf
    rw [coneInC_iff t hS] at hg hf ⊢
    intro n
    rw [Hn_comp]
    exact hSS.comp_mem (hg n) (hf n)
  · intro X Y Y' f s hs
    rcases hs with ⟨W, u, v, htri, hW⟩
    rcases T.tr1_cone (T.comp u f) with ⟨Z, g', h', htri'⟩
    rcases tri_rot_back T htri' with ⟨s', htri_s', _⟩
    have hus' : T.comp u (T.comp f s') = T.zero _ W := by
      rw [← T.comp_assoc]
      exact tri_comp_zero T htri_s'
    rcases tri_weak_ker T htri (T.comp f s') hus' with ⟨f', hf'⟩
    exact ⟨T.unshift Z, s', f', ⟨W, T.comp u f, _, htri_s', hW⟩, hf'⟩
  · intro X Y Z f₁ f₂ s hs heq
    rcases hs with ⟨W, g, h, htri, hW⟩
    rcases tri_rot_back T htri with ⟨v, htri_v, _⟩
    let d : T.Hom X Y := T.add f₁ (T.neg f₂)
    have hsd : T.comp s d = T.zero X Z := by
      simp only [d]
      rw [T.comp_add, pa_comp_neg, heq, pa_add_right_neg]
    rcases tri_weak_ker T htri_v d hsd with ⟨q, hq⟩
    rcases T.tr1_cone q with ⟨Z', g', h', htri'⟩
    rcases tri_rot_back T htri' with ⟨t', htri_t', _⟩
    have hqt : T.comp q t' = T.zero _ (T.unshift W) := tri_comp_zero T htri_t'
    have hdt : T.comp d t' = T.zero _ Y := by
      rw [← hq, T.comp_assoc, hqt, pa_comp_zero]
    have hf12 : T.comp f₁ t' = T.comp f₂ t' := by
      simp only [d] at hdt
      rw [T.add_comp, pa_neg_comp] at hdt
      exact pa_eq_of_sub_eq_zero T.toPreAddCat hdt
    exact ⟨T.unshift Z', t', ⟨T.unshift W, q, _, htri_t', (hC.2.1 W hW).2⟩, hf12⟩

-- ============================================================================
-- Section 3: Generic Calculus of Right Fractions, Induced t-Structure, Qbar
-- ============================================================================

private theorem roofEquiv_refl {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {X Y : C.Obj} (r : RightRoof C S X Y) : RoofEquiv C S r r :=
  ⟨r.apex, C.id r.apex, C.id r.apex, rfl, by rw [C.comp_id]; exact r.hs, rfl⟩

private theorem roofEquiv_symm {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {X Y : C.Obj} {r₁ r₂ : RightRoof C S X Y} (h : RoofEquiv C S r₁ r₂) :
    RoofEquiv C S r₂ r₁ := by
  rcases h with ⟨Z, u₁, u₂, hs, hmem, hf⟩
  exact ⟨Z, u₂, u₁, hs.symm, hs ▸ hmem, hf.symm⟩

private theorem roofEquiv_trans {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y : C.Obj} {r₁ r₂ r₃ : RightRoof C S X Y}
    (h12 : RoofEquiv C S r₁ r₂) (h23 : RoofEquiv C S r₂ r₃) : RoofEquiv C S r₁ r₃ := by
  rcases h12 with ⟨Z₁, u₁, u₂, hs12, hmem12, hf12⟩
  rcases h23 with ⟨Z₂, v₂, v₃, hs23, hmem23, hf23⟩
  rcases hS.ore (C.comp r₂.s u₂) (C.comp r₂.s v₂) (hs23 ▸ hmem23) with
    ⟨P, a, b, ha, hab⟩
  have hmem_a : S (C.comp (C.comp r₂.s u₂) a) := hS.comp_mem (hs12 ▸ hmem12) ha
  have hcomp : C.comp r₂.s (C.comp u₂ a) = C.comp r₂.s (C.comp v₂ b) := by
    rw [← C.comp_assoc, ← C.comp_assoc, hab]
  rcases hS.equalizer (C.comp u₂ a) (C.comp v₂ b) r₂.s r₂.hs hcomp with
    ⟨W, t, ht, hteq⟩
  refine ⟨W, C.comp u₁ (C.comp a t), C.comp v₃ (C.comp b t), ?_, ?_, ?_⟩
  · rw [← C.comp_assoc, hs12, C.comp_assoc, ← C.comp_assoc u₂, hteq,
        C.comp_assoc, ← C.comp_assoc r₂.s, hs23, C.comp_assoc]
  · rw [← C.comp_assoc, ← C.comp_assoc, hs12]
    exact hS.comp_mem hmem_a ht
  · rw [← C.comp_assoc, hf12, C.comp_assoc, ← C.comp_assoc u₂, hteq,
        C.comp_assoc, ← C.comp_assoc r₂.f, hf23, C.comp_assoc]

private theorem quot_eq_iff_roofEquiv {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y : C.Obj} (r₁ r₂ : RightRoof C S X Y) :
    fracMk C S r₁ = fracMk C S r₂ ↔ RoofEquiv C S r₁ r₂ := by
  constructor
  · intro heq
    let P : FracHom C S X Y → Prop :=
      Quot.lift (fun r => RoofEquiv C S r₁ r)
        (fun a b hab => propext ⟨fun h => roofEquiv_trans hS h hab,
          fun h => roofEquiv_trans hS h (roofEquiv_symm hab)⟩)
    have h1 : P (fracMk C S r₁) := roofEquiv_refl r₁
    rw [heq] at h1
    exact h1
  · intro h
    exact Quot.sound h

private theorem fracCompRel_exists {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y Z : C.Obj}
    (β : FracHom C S Y Z) (α : FracHom C S X Y) :
    ∃ γ : FracHom C S X Z, FracCompRel C S β α γ := by
  induction α using Quot.ind with
  | _ r₁ =>
    induction β using Quot.ind with
    | _ r₂ =>
      rcases hS.ore r₁.f r₂.s r₂.hs with ⟨P, s', f', hs', hcomm⟩
      exact ⟨fracMk C S ⟨P, C.comp r₁.s s', hS.comp_mem r₁.hs hs', C.comp r₂.f f'⟩,
        r₁, r₂, P, s', f', hS.comp_mem r₁.hs hs', rfl, rfl, hcomm, rfl⟩

private theorem fracCompRel_unique {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y Z : C.Obj}
    {β : FracHom C S Y Z} {α : FracHom C S X Y} {γ₁ γ₂ : FracHom C S X Z}
    (h1 : FracCompRel C S β α γ₁) (h2 : FracCompRel C S β α γ₂) : γ₁ = γ₂ := by
  rcases h1 with ⟨r₁, r₂, P₁, s₁', f₁', hs₁', hα1, hβ1, hcomm1, hγ1⟩
  rcases h2 with ⟨q₁, q₂, P₂, s₂', f₂', hs₂', hα2, hβ2, hcomm2, hγ2⟩
  subst hγ1; subst hγ2
  have heq1 : RoofEquiv C S r₁ q₁ := (quot_eq_iff_roofEquiv hS r₁ q₁).mp (hα1.symm.trans hα2)
  have heq2 : RoofEquiv C S r₂ q₂ := (quot_eq_iff_roofEquiv hS r₂ q₂).mp (hβ1.symm.trans hβ2)
  rcases heq1 with ⟨Z₁, u₁, v₁, hs1, hmem1, hf1⟩
  rcases heq2 with ⟨Z₂, u₂, v₂, hs2, hmem2, hf2⟩
  -- Bring P₁ and P₂ over X via Ore on (r₁.s ∘ s₁') and (q₁.s ∘ s₂')
  rcases hS.ore (C.comp r₁.s s₁') (C.comp q₁.s s₂') hs₂' with ⟨A, a₁, a₂, ha₁, ha_comm⟩
  have hA_mem : S (C.comp (C.comp r₁.s s₁') a₁) := hS.comp_mem hs₁' ha₁
  -- Bring A and Z₁ over X via Ore
  rcases hS.ore (C.comp (C.comp r₁.s s₁') a₁) (C.comp r₁.s u₁) hmem1 with ⟨B, b₁, b₂, hb₁, hb_comm⟩
  have hB_mem : S (C.comp (C.comp (C.comp r₁.s s₁') a₁) b₁) := hS.comp_mem hA_mem hb₁
  -- Equalize s₁' ∘ a₁ ∘ b₁ and u₁ ∘ b₂ after r₁.s
  have hEq1 : C.comp r₁.s (C.comp s₁' (C.comp a₁ b₁)) = C.comp r₁.s (C.comp u₁ b₂) := by
    rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc, ← hb_comm, C.comp_assoc]
  rcases hS.equalizer _ _ r₁.s r₁.hs hEq1 with ⟨C1, t1, ht1, ht1_eq⟩
  -- Equalize s₂' ∘ a₂ ∘ b₁ ∘ t1 and v₁ ∘ b₂ ∘ t1 after q₁.s
  have hEq2 : C.comp q₁.s (C.comp s₂' (C.comp a₂ (C.comp b₁ t1))) =
      C.comp q₁.s (C.comp v₁ (C.comp b₂ t1)) := by
    calc C.comp q₁.s (C.comp s₂' (C.comp a₂ (C.comp b₁ t1)))
        = C.comp (C.comp (C.comp (C.comp q₁.s s₂') a₂) b₁) t1 := by simp only [C.comp_assoc]
      _ = C.comp (C.comp (C.comp (C.comp r₁.s s₁') a₁) b₁) t1 := by rw [ha_comm]
      _ = C.comp (C.comp (C.comp r₁.s u₁) b₂) t1 := by rw [← hb_comm]
      _ = C.comp (C.comp (C.comp q₁.s v₁) b₂) t1 := by rw [hs1]
      _ = C.comp q₁.s (C.comp v₁ (C.comp b₂ t1)) := by simp only [C.comp_assoc]
  rcases hS.equalizer _ _ q₁.s q₁.hs hEq2 with ⟨C2, t2, ht2, ht2_eq⟩
  let w₁ : C.Hom C2 P₁ := C.comp a₁ (C.comp b₁ (C.comp t1 t2))
  let w₂ : C.Hom C2 P₂ := C.comp a₂ (C.comp b₁ (C.comp t1 t2))
  have hw_s : C.comp (C.comp r₁.s s₁') w₁ = C.comp (C.comp q₁.s s₂') w₂ := by
    calc C.comp (C.comp r₁.s s₁') w₁
        = C.comp (C.comp (C.comp r₁.s s₁') a₁) (C.comp b₁ (C.comp t1 t2)) := by simp only [w₁, C.comp_assoc]
      _ = C.comp (C.comp (C.comp q₁.s s₂') a₂) (C.comp b₁ (C.comp t1 t2)) := by rw [← ha_comm]
      _ = C.comp (C.comp q₁.s s₂') w₂ := by simp only [w₂, C.comp_assoc]
  have hw_mem : S (C.comp (C.comp r₁.s s₁') w₁) := by
    have heq : C.comp (C.comp r₁.s s₁') w₁ =
        C.comp (C.comp (C.comp (C.comp (C.comp r₁.s s₁') a₁) b₁) t1) t2 := by
      simp only [w₁, C.comp_assoc]
    rw [heq]
    exact hS.comp_mem (hS.comp_mem hB_mem ht1) ht2
  have hw_f : C.comp r₂.s (C.comp f₁' w₁) = C.comp q₂.s (C.comp f₂' w₂) := by
    have hL : C.comp s₁' w₁ = C.comp u₁ (C.comp b₂ (C.comp t1 t2)) := by
      calc C.comp s₁' w₁
          = C.comp (C.comp (C.comp s₁' (C.comp a₁ b₁)) t1) t2 := by simp only [w₁, C.comp_assoc]
        _ = C.comp (C.comp (C.comp u₁ b₂) t1) t2 := by rw [ht1_eq]
        _ = C.comp u₁ (C.comp b₂ (C.comp t1 t2)) := by simp only [C.comp_assoc]
    have hR : C.comp s₂' w₂ = C.comp v₁ (C.comp b₂ (C.comp t1 t2)) := by
      calc C.comp s₂' w₂
          = C.comp (C.comp s₂' (C.comp a₂ (C.comp b₁ t1))) t2 := by simp only [w₂, C.comp_assoc]
        _ = C.comp (C.comp v₁ (C.comp b₂ t1)) t2 := by rw [ht2_eq]
        _ = C.comp v₁ (C.comp b₂ (C.comp t1 t2)) := by simp only [C.comp_assoc]
    calc C.comp r₂.s (C.comp f₁' w₁)
        = C.comp (C.comp r₂.s f₁') w₁ := by rw [C.comp_assoc]
      _ = C.comp (C.comp r₁.f s₁') w₁ := by rw [hcomm1]
      _ = C.comp r₁.f (C.comp s₁' w₁) := by rw [C.comp_assoc]
      _ = C.comp (C.comp r₁.f u₁) (C.comp b₂ (C.comp t1 t2)) := by rw [hL, ← C.comp_assoc]
      _ = C.comp (C.comp q₁.f v₁) (C.comp b₂ (C.comp t1 t2)) := by rw [hf1]
      _ = C.comp q₁.f (C.comp s₂' w₂) := by rw [hR]; simp only [C.comp_assoc]
      _ = C.comp (C.comp q₁.f s₂') w₂ := by rw [← C.comp_assoc]
      _ = C.comp (C.comp q₂.s f₂') w₂ := by rw [← hcomm2]
      _ = C.comp q₂.s (C.comp f₂' w₂) := by rw [C.comp_assoc]
  rcases hS.ore (C.comp r₂.s (C.comp f₁' w₁)) (C.comp r₂.s u₂) hmem2 with ⟨D, d₁, d₂, hd₁, hd_comm⟩
  have hEq3 : C.comp r₂.s (C.comp (C.comp f₁' w₁) d₁) = C.comp r₂.s (C.comp u₂ d₂) := by
    rw [← C.comp_assoc r₂.s, ← hd_comm, C.comp_assoc]
  rcases hS.equalizer _ _ r₂.s r₂.hs hEq3 with ⟨E1, e1, he1, he1_eq⟩
  have hEq4 : C.comp q₂.s (C.comp (C.comp f₂' w₂) (C.comp d₁ e1)) =
      C.comp q₂.s (C.comp v₂ (C.comp d₂ e1)) := by
    calc C.comp q₂.s (C.comp (C.comp f₂' w₂) (C.comp d₁ e1))
        = C.comp (C.comp (C.comp q₂.s (C.comp f₂' w₂)) d₁) e1 := by simp only [C.comp_assoc]
      _ = C.comp (C.comp (C.comp r₂.s (C.comp f₁' w₁)) d₁) e1 := by rw [← hw_f]
      _ = C.comp (C.comp (C.comp r₂.s u₂) d₂) e1 := by rw [← hd_comm]
      _ = C.comp (C.comp (C.comp q₂.s v₂) d₂) e1 := by rw [hs2]
      _ = C.comp q₂.s (C.comp v₂ (C.comp d₂ e1)) := by simp only [C.comp_assoc]
  rcases hS.equalizer _ _ q₂.s q₂.hs hEq4 with ⟨E2, e2, he2, he2_eq⟩
  let z : C.Hom E2 C2 := C.comp d₁ (C.comp e1 e2)
  have hz_mem : S z := hS.comp_mem hd₁ (hS.comp_mem he1 he2)
  apply Quot.sound
  refine ⟨E2, C.comp w₁ z, C.comp w₂ z, ?_, ?_, ?_⟩
  · calc C.comp (C.comp r₁.s s₁') (C.comp w₁ z)
        = C.comp (C.comp (C.comp r₁.s s₁') w₁) z := by rw [← C.comp_assoc]
      _ = C.comp (C.comp (C.comp q₁.s s₂') w₂) z := by rw [hw_s]
      _ = C.comp (C.comp q₁.s s₂') (C.comp w₂ z) := by rw [C.comp_assoc]
  · rw [← C.comp_assoc]
    exact hS.comp_mem hw_mem hz_mem
  · have hL : C.comp f₁' (C.comp w₁ z) = C.comp u₂ (C.comp d₂ (C.comp e1 e2)) := by
      calc C.comp f₁' (C.comp w₁ z)
          = C.comp (C.comp (C.comp (C.comp f₁' w₁) d₁) e1) e2 := by simp only [z, C.comp_assoc]
        _ = C.comp (C.comp (C.comp u₂ d₂) e1) e2 := by rw [he1_eq]
        _ = C.comp u₂ (C.comp d₂ (C.comp e1 e2)) := by simp only [C.comp_assoc]
    have hR : C.comp f₂' (C.comp w₂ z) = C.comp v₂ (C.comp d₂ (C.comp e1 e2)) := by
      calc C.comp f₂' (C.comp w₂ z)
          = C.comp (C.comp (C.comp f₂' w₂) (C.comp d₁ e1)) e2 := by simp only [z, C.comp_assoc]
        _ = C.comp (C.comp v₂ (C.comp d₂ e1)) e2 := by rw [he2_eq]
        _ = C.comp v₂ (C.comp d₂ (C.comp e1 e2)) := by simp only [C.comp_assoc]
    calc C.comp (C.comp r₂.f f₁') (C.comp w₁ z)
        = C.comp r₂.f (C.comp f₁' (C.comp w₁ z)) := by rw [C.comp_assoc]
      _ = C.comp (C.comp r₂.f u₂) (C.comp d₂ (C.comp e1 e2)) := by rw [hL, ← C.comp_assoc]
      _ = C.comp (C.comp q₂.f v₂) (C.comp d₂ (C.comp e1 e2)) := by rw [hf2]
      _ = C.comp q₂.f (C.comp f₂' (C.comp w₂ z)) := by rw [hR]; simp only [C.comp_assoc]
      _ = C.comp (C.comp q₂.f f₂') (C.comp w₂ z) := by rw [← C.comp_assoc]

private theorem fracCompRel_id_left {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y : C.Obj} (α : FracHom C S X Y) :
    FracCompRel C S (fracOfHom C hS (C.id Y)) α α := by
  induction α using Quot.ind with
  | _ r =>
    refine ⟨r, ⟨Y, C.id Y, hS.id_mem Y, C.id Y⟩, r.apex, C.id r.apex, r.f,
      by rw [C.comp_id]; exact r.hs, rfl, rfl, by rw [C.id_comp, C.comp_id], ?_⟩
    apply Quot.sound
    refine ⟨r.apex, C.id r.apex, C.id r.apex,
      by dsimp only; simp only [C.comp_id],
      by dsimp only; simp only [C.comp_id]; exact r.hs,
      by dsimp only; simp only [C.id_comp, C.comp_id]⟩

private theorem fracCompRel_id_right {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y : C.Obj} (α : FracHom C S X Y) :
    FracCompRel C S α (fracOfHom C hS (C.id X)) α := by
  induction α using Quot.ind with
  | _ r =>
    refine ⟨⟨X, C.id X, hS.id_mem X, C.id X⟩, r, r.apex, r.s, C.id r.apex,
      by rw [C.id_comp]; exact r.hs, rfl, rfl, by rw [C.comp_id, C.id_comp], ?_⟩
    apply Quot.sound
    refine ⟨r.apex, C.id r.apex, C.id r.apex,
      by dsimp only; simp only [C.id_comp, C.comp_id],
      by dsimp only; simp only [C.comp_id]; exact r.hs,
      by dsimp only; simp only [C.comp_id]⟩

private theorem fracCompRel_assoc {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {W X Y Z : C.Obj}
    {γ : FracHom C S Y Z} {β : FracHom C S X Y} {α : FracHom C S W X}
    {δ₁ : FracHom C S X Z} {δ₂ : FracHom C S W Y} {ε₁ ε₂ : FracHom C S W Z}
    (hγβ : FracCompRel C S γ β δ₁) (hβα : FracCompRel C S β α δ₂)
    (h1 : FracCompRel C S δ₁ α ε₁) (h2 : FracCompRel C S γ δ₂ ε₂) : ε₁ = ε₂ := by
  induction α using Quot.ind with
  | _ r₁ =>
    induction β using Quot.ind with
    | _ r₂ =>
      induction γ using Quot.ind with
      | _ r₃ =>
        rcases hS.ore r₁.f r₂.s r₂.hs with ⟨P12, s12, f12, hs12, hc12⟩
        rcases hS.ore r₂.f r₃.s r₃.hs with ⟨P23, s23, f23, hs23, hc23⟩
        rcases hS.ore f12 s23 hs23 with ⟨Q, q1, q2, hq1, hq_comm⟩
        have hδ1 : δ₁ = fracMk C S ⟨P23, C.comp r₂.s s23, hS.comp_mem r₂.hs hs23, C.comp r₃.f f23⟩ :=
          fracCompRel_unique hS hγβ
            ⟨r₂, r₃, P23, s23, f23, hS.comp_mem r₂.hs hs23, rfl, rfl, hc23, rfl⟩
        have hδ2 : δ₂ = fracMk C S ⟨P12, C.comp r₁.s s12, hS.comp_mem r₁.hs hs12, C.comp r₂.f f12⟩ :=
          fracCompRel_unique hS hβα
            ⟨r₁, r₂, P12, s12, f12, hS.comp_mem r₁.hs hs12, rfl, rfl, hc12, rfl⟩
        have hQ_s : S (C.comp r₁.s (C.comp s12 q1)) :=
          hS.comp_mem r₁.hs (hS.comp_mem hs12 hq1)
        have hε1 : ε₁ = fracMk C S ⟨Q, C.comp r₁.s (C.comp s12 q1), hQ_s, C.comp (C.comp r₃.f f23) q2⟩ :=
          fracCompRel_unique hS h1
            ⟨r₁, ⟨P23, C.comp r₂.s s23, hS.comp_mem r₂.hs hs23, C.comp r₃.f f23⟩,
              Q, C.comp s12 q1, q2, hQ_s, rfl, hδ1,
              by rw [C.comp_assoc, hq_comm, ← C.comp_assoc, hc12, C.comp_assoc], rfl⟩
        have hε2 : ε₂ = fracMk C S ⟨Q, C.comp (C.comp r₁.s s12) q1,
            by rw [C.comp_assoc]; exact hQ_s, C.comp r₃.f (C.comp f23 q2)⟩ :=
          fracCompRel_unique hS h2
            ⟨⟨P12, C.comp r₁.s s12, hS.comp_mem r₁.hs hs12, C.comp r₂.f f12⟩, r₃,
              Q, q1, C.comp f23 q2, by rw [C.comp_assoc]; exact hQ_s, hδ2, rfl,
              by rw [← C.comp_assoc, hc23, C.comp_assoc, hq_comm, C.comp_assoc], rfl⟩
        rw [hε1, hε2]
        apply Quot.sound
        refine ⟨Q, C.id Q, C.id Q,
          by dsimp only; rw [C.comp_id, C.comp_id, C.comp_assoc],
          by dsimp only; rw [C.comp_id]; exact hQ_s,
          by dsimp only; rw [C.comp_id, C.comp_id, C.comp_assoc]⟩

private theorem fracIso_refl {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) (X : C.Obj) : FracIso C hS X X :=
  ⟨fracOfHom C hS (C.id X), fracOfHom C hS (C.id X),
    fracCompRel_id_left hS _, fracCompRel_id_left hS _⟩

private theorem fracIso_symm {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {hS : RightMultSys C S} {X Y : C.Obj} (h : FracIso C hS X Y) : FracIso C hS Y X := by
  rcases h with ⟨α, β, h1, h2⟩
  exact ⟨β, α, h2, h1⟩

private theorem fracIso_trans {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y Z : C.Obj}
    (h1 : FracIso C hS X Y) (h2 : FracIso C hS Y Z) : FracIso C hS X Z := by
  rcases h1 with ⟨α₁, β₁, hba1, hab1⟩
  rcases h2 with ⟨α₂, β₂, hba2, hab2⟩
  rcases fracCompRel_exists hS α₂ α₁ with ⟨α, hα⟩
  rcases fracCompRel_exists hS β₁ β₂ with ⟨β, hβ⟩
  refine ⟨α, β, ?_, ?_⟩
  · rcases fracCompRel_exists hS β α with ⟨γ, hγ⟩
    rcases fracCompRel_exists hS β₂ α with ⟨δ, hδ⟩
    have hδ_eq : δ = α₁ := by
      rcases fracCompRel_exists hS (fracOfHom C hS (C.id Y)) α₁ with ⟨ε, hε⟩
      have hε_eq : ε = α₁ := fracCompRel_unique hS hε (fracCompRel_id_left hS α₁)
      have h2' := fracCompRel_assoc hS hba2 hα hε hδ
      exact h2'.symm.trans hε_eq
    have hγ_eq : γ = fracOfHom C hS (C.id X) :=
      fracCompRel_assoc hS hβ hδ hγ (hδ_eq.symm ▸ hba1)
    rwa [hγ_eq] at hγ
  · rcases fracCompRel_exists hS α β with ⟨γ, hγ⟩
    rcases fracCompRel_exists hS α₁ β with ⟨δ, hδ⟩
    have hδ_eq : δ = β₂ := by
      rcases fracCompRel_exists hS (fracOfHom C hS (C.id Y)) β₂ with ⟨ε, hε⟩
      have hε_eq : ε = β₂ := fracCompRel_unique hS hε (fracCompRel_id_left hS β₂)
      have h2' := fracCompRel_assoc hS hab1 hβ hε hδ
      exact h2'.symm.trans hε_eq
    have hγ_eq : γ = fracOfHom C hS (C.id Z) :=
      fracCompRel_assoc hS hα hδ hγ (hδ_eq.symm ▸ hab2)
    rwa [hγ_eq] at hγ

private theorem fracIso_of_mem_S {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y : C.Obj} (s : C.Hom X Y) (hs : S s) :
    FracIso C hS X Y := by
  refine ⟨fracOfHom C hS s, fracMk C S ⟨X, s, hs, C.id X⟩, ?_, ?_⟩
  · refine ⟨⟨X, C.id X, hS.id_mem X, s⟩, ⟨X, s, hs, C.id X⟩, X, C.id X, C.id X,
      by rw [C.id_comp]; exact hS.id_mem X, rfl, rfl, by rw [C.comp_id], ?_⟩
    apply Quot.sound
    refine ⟨X, C.id X, C.id X,
      by dsimp only; simp only [C.id_comp],
      by dsimp only; simp only [C.id_comp]; exact hS.id_mem X,
      by dsimp only; simp only [C.comp_id]⟩
  · refine ⟨⟨X, s, hs, C.id X⟩, ⟨X, C.id X, hS.id_mem X, s⟩, X, C.id X, C.id X,
      by rw [C.comp_id]; exact hs, rfl, rfl, by rw [C.id_comp], ?_⟩
    apply Quot.sound
    refine ⟨X, s, C.id X,
      by dsimp only; simp only [C.comp_id, C.id_comp],
      by dsimp only; simp only [C.id_comp]; exact hs,
      by dsimp only; simp only [C.comp_id, C.id_comp]⟩

private theorem fracCompRel_zero_left {T : TriangulatedCat.{u}}
    {S : ∀ {X Y : T.Obj}, T.Hom X Y → Prop} (hS : RightMultSys T.toCat S)
    {X Y Z : T.Obj} (α : FracHom T.toCat S X Y) :
    FracCompRel T.toCat S (fracOfHom T.toCat hS (T.zero Y Z)) α
      (fracOfHom T.toCat hS (T.zero X Z)) := by
  induction α using Quot.ind with
  | _ r =>
    refine ⟨r, ⟨Y, T.id Y, hS.id_mem Y, T.zero Y Z⟩, r.apex, T.id r.apex, r.f,
      by rw [T.comp_id]; exact r.hs, rfl, rfl, by rw [T.id_comp, T.comp_id], ?_⟩
    apply Quot.sound
    refine ⟨r.apex, r.s, T.id r.apex,
      by dsimp only; simp only [T.comp_id, T.id_comp],
      by dsimp only; simp only [T.id_comp]; exact r.hs,
      by dsimp only; simp only [pa_zero_comp]⟩

private theorem fracCompRel_zero_right {T : TriangulatedCat.{u}}
    {S : ∀ {X Y : T.Obj}, T.Hom X Y → Prop} (hS : RightMultSys T.toCat S)
    {X Y Z : T.Obj} (β : FracHom T.toCat S Y Z) :
    FracCompRel T.toCat S β (fracOfHom T.toCat hS (T.zero X Y))
      (fracOfHom T.toCat hS (T.zero X Z)) := by
  induction β using Quot.ind with
  | _ r =>
    rcases hS.ore (T.zero X Y) r.s r.hs with ⟨P, s', f', hs', hcomm⟩
    have hcomp : T.comp r.s f' = T.zero P Y := by rw [hcomm, pa_zero_comp]
    have hcomp0 : T.comp r.s f' = T.comp r.s (T.zero P r.apex) := by
      rw [hcomp, pa_comp_zero]
    rcases hS.equalizer f' (T.zero P r.apex) r.s r.hs hcomp0 with ⟨W, t, ht, hteq⟩
    refine ⟨⟨X, T.id X, hS.id_mem X, T.zero X Y⟩, r, W, T.comp s' t, T.comp f' t,
      by rw [T.id_comp]; exact hS.comp_mem hs' ht, rfl, rfl,
      by rw [← T.comp_assoc, hcomm, T.comp_assoc], ?_⟩
    apply Quot.sound
    refine ⟨W, T.comp s' t, T.id W,
      by dsimp only; simp only [T.id_comp, T.comp_id],
      by dsimp only; simp only [T.id_comp]; exact hS.comp_mem hs' ht,
      by dsimp only; rw [pa_zero_comp, T.comp_id, hteq, pa_zero_comp, pa_comp_zero]⟩

private theorem coneInC_shift {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) {X Y : T.Obj} {s : T.Hom X Y}
    (hs : coneInC (cohomSubcat t S) s) : coneInC (cohomSubcat t S) (T.shiftMap s) := by
  have hC := cohomSubcat_properties t hS
  rcases hs with ⟨W, g, h, htri, hW⟩
  exact ⟨T.shift W, T.shiftMap g, T.neg (T.shiftMap h), tri_shift T htri, (hC.2.1 W hW).1⟩

private theorem coneInC_unshift {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) {X Y : T.Obj} {s : T.Hom X Y}
    (hs : coneInC (cohomSubcat t S) s) : coneInC (cohomSubcat t S) (T.unshiftMap s) := by
  have hC := cohomSubcat_properties t hS
  rcases hs with ⟨W, g, h, htri, hW⟩
  rcases tri_unshift T htri with ⟨h', htri'⟩
  exact ⟨T.unshift W, T.unshiftMap g, h', htri', (hC.2.1 W hW).2⟩

private theorem fracIso_shift {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S)
    (hSC : RightMultSys T.toCat (coneInC (cohomSubcat t S))) {X Y : T.Obj}
    (hiso : FracIso T.toCat hSC X Y) : FracIso T.toCat hSC (T.shift X) (T.shift Y) := by
  let mapS : ∀ {A B}, FracHom T.toCat (coneInC (cohomSubcat t S)) A B →
      FracHom T.toCat (coneInC (cohomSubcat t S)) (T.shift A) (T.shift B) :=
    fun α => Quot.lift
      (fun r => fracMk T.toCat _ ⟨T.shift r.apex, T.shiftMap r.s, coneInC_shift t hS r.hs, T.shiftMap r.f⟩)
      (fun r₁ r₂ ⟨Z, u₁, u₂, hs, hmem, hf⟩ => Quot.sound
        ⟨T.shift Z, T.shiftMap u₁, T.shiftMap u₂,
          by rw [← T.shiftMap_comp, ← T.shiftMap_comp, hs],
          by rw [← T.shiftMap_comp]; exact coneInC_shift t hS hmem,
          by rw [← T.shiftMap_comp, ← T.shiftMap_comp, hf]⟩) α
  have hcomp : ∀ {A B D} {β : FracHom T.toCat _ B D} {α : FracHom T.toCat _ A B}
      {γ : FracHom T.toCat _ A D},
      FracCompRel T.toCat _ β α γ → FracCompRel T.toCat _ (mapS β) (mapS α) (mapS γ) := by
    rintro A B D β α γ ⟨r₁, r₂, P, s', f', hs', hα, hβ, hc, hγ⟩
    subst hα; subst hβ; subst hγ
    refine ⟨⟨T.shift r₁.apex, T.shiftMap r₁.s, coneInC_shift t hS r₁.hs, T.shiftMap r₁.f⟩,
      ⟨T.shift r₂.apex, T.shiftMap r₂.s, coneInC_shift t hS r₂.hs, T.shiftMap r₂.f⟩,
      T.shift P, T.shiftMap s', T.shiftMap f',
      by rw [← T.shiftMap_comp]; exact coneInC_shift t hS hs', rfl, rfl,
      by rw [← T.shiftMap_comp, ← T.shiftMap_comp, hc], ?_⟩
    apply Quot.sound
    refine ⟨T.shift P, T.id _, T.id _,
      by dsimp only; rw [T.comp_id, T.comp_id, ← T.shiftMap_comp],
      by dsimp only; rw [T.comp_id]; exact coneInC_shift t hS hs',
      by dsimp only; rw [T.comp_id, T.comp_id, ← T.shiftMap_comp]⟩
  have hid : ∀ A, mapS (fracOfHom T.toCat hSC (T.id A)) = fracOfHom T.toCat hSC (T.id (T.shift A)) := by
    intro A
    apply Quot.sound
    refine ⟨T.shift A, T.id _, T.id _,
      by dsimp only; rw [T.comp_id, T.comp_id, T.shiftMap_id],
      by dsimp only; rw [T.comp_id, T.shiftMap_id]; exact hSC.id_mem _,
      by dsimp only; rw [T.comp_id, T.comp_id, T.shiftMap_id]⟩
  rcases hiso with ⟨α, β, h1, h2⟩
  exact ⟨mapS α, mapS β, hid X ▸ hcomp h1, hid Y ▸ hcomp h2⟩

private theorem fracIso_unshift {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S)
    (hSC : RightMultSys T.toCat (coneInC (cohomSubcat t S))) {X Y : T.Obj}
    (hiso : FracIso T.toCat hSC X Y) : FracIso T.toCat hSC (T.unshift X) (T.unshift Y) := by
  let mapU : ∀ {A B}, FracHom T.toCat (coneInC (cohomSubcat t S)) A B →
      FracHom T.toCat (coneInC (cohomSubcat t S)) (T.unshift A) (T.unshift B) :=
    fun α => Quot.lift
      (fun r => fracMk T.toCat _ ⟨T.unshift r.apex, T.unshiftMap r.s, coneInC_unshift t hS r.hs, T.unshiftMap r.f⟩)
      (fun r₁ r₂ ⟨Z, u₁, u₂, hs, hmem, hf⟩ => Quot.sound
        ⟨T.unshift Z, T.unshiftMap u₁, T.unshiftMap u₂,
          by rw [← tri_unshiftMap_comp, ← tri_unshiftMap_comp, hs],
          by rw [← tri_unshiftMap_comp]; exact coneInC_unshift t hS hmem,
          by rw [← tri_unshiftMap_comp, ← tri_unshiftMap_comp, hf]⟩) α
  have hcomp : ∀ {A B D} {β : FracHom T.toCat _ B D} {α : FracHom T.toCat _ A B}
      {γ : FracHom T.toCat _ A D},
      FracCompRel T.toCat _ β α γ → FracCompRel T.toCat _ (mapU β) (mapU α) (mapU γ) := by
    rintro A B D β α γ ⟨r₁, r₂, P, s', f', hs', hα, hβ, hc, hγ⟩
    subst hα; subst hβ; subst hγ
    refine ⟨⟨T.unshift r₁.apex, T.unshiftMap r₁.s, coneInC_unshift t hS r₁.hs, T.unshiftMap r₁.f⟩,
      ⟨T.unshift r₂.apex, T.unshiftMap r₂.s, coneInC_unshift t hS r₂.hs, T.unshiftMap r₂.f⟩,
      T.unshift P, T.unshiftMap s', T.unshiftMap f',
      by rw [← tri_unshiftMap_comp]; exact coneInC_unshift t hS hs', rfl, rfl,
      by rw [← tri_unshiftMap_comp, ← tri_unshiftMap_comp, hc], ?_⟩
    apply Quot.sound
    refine ⟨T.unshift P, T.id _, T.id _,
      by dsimp only; rw [T.comp_id, T.comp_id, ← tri_unshiftMap_comp],
      by dsimp only; rw [T.comp_id]; exact coneInC_unshift t hS hs',
      by dsimp only; rw [T.comp_id, T.comp_id, ← tri_unshiftMap_comp]⟩
  have hid : ∀ A, mapU (fracOfHom T.toCat hSC (T.id A)) = fracOfHom T.toCat hSC (T.id (T.unshift A)) := by
    intro A
    apply Quot.sound
    refine ⟨T.unshift A, T.id _, T.id _,
      by dsimp only; rw [T.comp_id, T.comp_id, tri_unshiftMap_id],
      by dsimp only; rw [T.comp_id, tri_unshiftMap_id]; exact hSC.id_mem _,
      by dsimp only; rw [T.comp_id, T.comp_id, tri_unshiftMap_id]⟩
  rcases hiso with ⟨α, β, h1, h2⟩
  exact ⟨mapU α, mapU β, hid X ▸ hcomp h1, hid Y ▸ hcomp h2⟩

private theorem tauGe1_in_C_of_Hn_ge1 {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) {W : T.Obj}
    (hpos : ∀ k : Nat, S (HnObj t (Int.ofNat (k + 1)) W)) :
    cohomSubcat t S (t.tauGe1 W) := by
  intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      exact hS.iso_closed (catIso_symm (Hn_ge1_zero t (t.tauGe1_mem W) 0 (by omega))) hS.zero_mem
    | succ m =>
      have htri := t.trunc_tri W
      have hrot := (T.tr2_rot).mp htri
      have hex1 := Hn_exact t (Int.ofNat (m + 1)) htri
      have hex2 := Hn_exact t (Int.ofNat (m + 1)) hrot
      have h0 : CatIso t.heart.toCat (HnObj t (Int.ofNat (m + 1)) (t.tauLe0 W)) t.heart.zeroObj :=
        Hn_le0_zero t (t.tauLe0_mem W) m
      have h1 : CatIso t.heart.toCat
          (HnObj t (Int.ofNat (m + 1)) (T.shift (t.tauLe0 W))) t.heart.zeroObj := by
        change CatIso t.heart.toCat
          (t.H0Obj (shiftN T (Int.ofNat (m + 1)) (T.shift (t.tauLe0 W)))) t.heart.zeroObj
        rw [shiftN_shift]
        exact Hn_le0_zero t (t.tauLe0_mem W) (m + 1)
      exact hS.iso_closed ⟨_, ab_iso_of_exact_zeros hex1 hex2 h0 h1⟩ (hpos m)
  | negSucc k =>
    exact hS.iso_closed
      (catIso_symm (Hn_ge1_zero t (t.tauGe1_mem W) (Int.negSucc k) (by omega))) hS.zero_mem

private theorem Hn_in_S_of_coneInC_to_zero {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S) {W U : T.Obj}
    {s : T.Hom W U} (hs : coneInC (cohomSubcat t S) s) (n : Int)
    (hU : CatIso t.heart.toCat (HnObj t n U) t.heart.zeroObj) : S (HnObj t n W) := by
  have hall := (coneInC_iff t hS s).mp hs n
  have hzero : HnMap t n s = t.heart.zero _ _ := ab_hom_to_zero_iso t.heart hU _
  have hki : IsIso t.heart.toCat (t.heart.kerIncl (HnMap t n s)) :=
    ab_kerIncl_iso_of_zero t.heart _ hzero
  exact hS.iso_closed ⟨_, hki⟩ hall.1

private theorem orth_base {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S)
    (hSC : RightMultSys T.toCat (coneInC (cohomSubcat t S)))
    {U V : T.Obj} (hU : t.le0 U) (hV : t.ge0 V)
    (α : FracHom T.toCat (coneInC (cohomSubcat t S)) U (T.unshift V)) :
    α = fracOfHom T.toCat hSC (T.zero U (T.unshift V)) := by
  induction α using Quot.ind with
  | _ r =>
    have hpos : ∀ k : Nat, S (HnObj t (Int.ofNat (k + 1)) r.apex) := fun k =>
      Hn_in_S_of_coneInC_to_zero t hS r.hs (Int.ofNat (k + 1)) (Hn_le0_zero t hU k)
    have hgeC : cohomSubcat t S (t.tauGe1 r.apex) := tauGe1_in_C_of_Hn_ge1 t hS hpos
    have haSC : coneInC (cohomSubcat t S) (t.truncLe0 r.apex) :=
      ⟨t.tauGe1 r.apex, t.truncGe1 r.apex, t.truncConn r.apex, t.trunc_tri r.apex, hgeC⟩
    have hfa0 : T.comp r.f (t.truncLe0 r.apex) = T.zero (t.tauLe0 r.apex) (T.unshift V) :=
      t.orth (t.tauLe0_mem r.apex) hV _
    apply Quot.sound
    refine ⟨t.tauLe0 r.apex, t.truncLe0 r.apex, T.comp r.s (t.truncLe0 r.apex),
      by rw [T.id_comp], hSC.comp_mem r.hs haSC, by rw [hfa0, pa_zero_comp]⟩

private theorem ab_ker_coker_cast {A : AbelianCat.{u}} {X₁ X₂ Y₁ Y₂ : A.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : A.Hom X₁ Y₁) :
    CatIso A.toCat (A.ker f) (A.ker (cast (congrArg₂ A.Hom hX hY) f)) ∧
    CatIso A.toCat (A.coker f) (A.coker (cast (congrArg₂ A.Hom hX hY) f)) := by
  subst hX; subst hY; exact ⟨catIso_refl A.toCat _, catIso_refl A.toCat _⟩

private theorem ab_ker_coker_cast_right {A : AbelianCat.{u}} {Z Y₁ Y₂ : A.Obj}
    (hY : Y₁ = Y₂) (f : A.Hom Z Y₁) :
    CatIso A.toCat (A.ker f) (A.ker (cast (congrArg (A.Hom Z) hY) f)) ∧
    CatIso A.toCat (A.coker f) (A.coker (cast (congrArg (A.Hom Z) hY) f)) := by
  subst hY; exact ⟨catIso_refl A.toCat _, catIso_refl A.toCat _⟩

private theorem ab_cast_comp_right {A : AbelianCat.{u}} {Z X₁ X₂ Y₁ Y₂ : A.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (g : A.Hom X₁ Y₁) (u : A.Hom Z X₁) :
    cast (congrArg (A.Hom Z) hY) (A.comp g u) =
      A.comp (cast (congrArg₂ A.Hom hX hY) g) (cast (congrArg (A.Hom Z) hX) u) := by
  subst hX; subst hY; rfl

private theorem Hn_inclMap_ker_coker {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S)
    {A B : t.heart.Obj} (s : t.heart.Hom A B) :
    coneInC (cohomSubcat t S) (t.inclMap s) ↔ serreMult t.heart S s := by
  rw [coneInC_iff t hS]
  have hH0_eq : ∀ {X Y : t.heart.Obj} (f : t.heart.Hom X Y),
      CatIso t.heart.toCat (t.heart.ker (HnMap t 0 (t.inclMap f))) (t.heart.ker f) ∧
      CatIso t.heart.toCat (t.heart.coker (HnMap t 0 (t.inclMap f))) (t.heart.coker f) := by
    intro X Y f
    have h := ab_ker_coker_cast (A := t.heart) (t.H0_incl_obj X) (t.H0_incl_obj Y) (t.H0Map (t.inclMap f))
    rw [t.H0_incl_map f] at h
    exact h
  constructor
  · intro hall
    have h0 := hall 0
    have heq := hH0_eq s
    exact ⟨hS.iso_closed heq.1 h0.1, hS.iso_closed heq.2 h0.2⟩
  · intro hs n
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        have heq := hH0_eq s
        exact ⟨hS.iso_closed (catIso_symm heq.1) hs.1, hS.iso_closed (catIso_symm heq.2) hs.2⟩
      | succ m =>
        have hA := Hn_le0_zero t (t.incl_le0 A) m
        have hB := Hn_le0_zero t (t.incl_le0 B) m
        have hker : CatIso t.heart.toCat (t.heart.ker (HnMap t (Int.ofNat (m + 1)) (t.inclMap s)))
            t.heart.zeroObj :=
          catIso_trans ⟨_, ab_kerIncl_iso_of_zero t.heart _ (ab_hom_to_zero_iso t.heart hB _)⟩ hA
        have hcoker : CatIso t.heart.toCat (t.heart.coker (HnMap t (Int.ofNat (m + 1)) (t.inclMap s)))
            t.heart.zeroObj :=
          catIso_trans (catIso_symm ⟨_, ab_cokerProj_iso_of_zero t.heart _ (ab_hom_from_zero_iso t.heart hA _)⟩) hB
        exact ⟨hS.iso_closed (catIso_symm hker) hS.zero_mem,
          hS.iso_closed (catIso_symm hcoker) hS.zero_mem⟩
    | negSucc k =>
      have hA := Hn_ge0_zero t (t.incl_ge0 A) k
      have hB := Hn_ge0_zero t (t.incl_ge0 B) k
      have hker : CatIso t.heart.toCat (t.heart.ker (HnMap t (Int.negSucc k) (t.inclMap s)))
          t.heart.zeroObj :=
        catIso_trans ⟨_, ab_kerIncl_iso_of_zero t.heart _ (ab_hom_to_zero_iso t.heart hB _)⟩ hA
      have hcoker : CatIso t.heart.toCat (t.heart.coker (HnMap t (Int.negSucc k) (t.inclMap s)))
          t.heart.zeroObj :=
        catIso_trans (catIso_symm ⟨_, ab_cokerProj_iso_of_zero t.heart _ (ab_hom_from_zero_iso t.heart hA _)⟩) hB
      exact ⟨hS.iso_closed (catIso_symm hker) hS.zero_mem,
        hS.iso_closed (catIso_symm hcoker) hS.zero_mem⟩

private theorem Hn_in_S_of_fracIso_zero {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S)
    (hSC : RightMultSys T.toCat (coneInC (cohomSubcat t S)))
    {X U : T.Obj} (hiso : FracIso T.toCat hSC X U) (n : Int)
    (hU : CatIso t.heart.toCat (HnObj t n U) t.heart.zeroObj) : S (HnObj t n X) := by
  rcases hiso with ⟨α, β, hba, _⟩
  rcases hba with ⟨r₁, r₂, P, s', f', hs', _, _, _, hγ⟩
  have hreq : RoofEquiv T.toCat (coneInC (cohomSubcat t S))
      ⟨P, T.comp r₁.s s', hs', T.comp r₂.f f'⟩
      ⟨X, T.id X, hSC.id_mem X, T.id X⟩ :=
    (quot_eq_iff_roofEquiv hSC _ _).mp hγ.symm
  rcases hreq with ⟨Z, u₁, u₂, hs_eq, hmem, hf_eq⟩
  rw [T.id_comp] at hs_eq hf_eq
  have hu2_SC : coneInC (cohomSubcat t S) u₂ := hs_eq ▸ hmem
  have hW'_S : S (HnObj t n r₂.apex) := Hn_in_S_of_coneInC_to_zero t hS r₂.hs n hU
  have hu2_fac : HnMap t n u₂ = t.heart.comp (HnMap t n r₂.f) (HnMap t n (T.comp f' u₁)) := by
    rw [← Hn_comp, ← T.comp_assoc, hf_eq]
  have hu2_coker : S (t.heart.coker (HnMap t n u₂)) :=
    ((coneInC_iff t hS u₂).mp hu2_SC n).2
  have hc_zero : t.heart.comp (t.heart.cokerProj (HnMap t n r₂.f)) (HnMap t n u₂) =
      t.heart.zero _ _ := by
    rw [hu2_fac, ← t.heart.comp_assoc, t.heart.coker_comp, pa_zero_comp]
  rcases t.heart.coker_desc (HnMap t n u₂) (t.heart.cokerProj (HnMap t n r₂.f)) hc_zero with ⟨q, hq⟩
  have hq_epic : IsEpic t.heart.toCat q := by
    intro W a b hab
    apply t.heart.coker_epic (HnMap t n r₂.f)
    rw [← hq, ← t.heart.comp_assoc, ← t.heart.comp_assoc, hab]
  have hcoker_g : S (t.heart.coker (HnMap t n r₂.f)) := hS.quot_closed q hq_epic hu2_coker
  rcases t.heart.coim_iso_im (HnMap t n r₂.f) with ⟨φ, hφ, _⟩
  let m := t.heart.kerIncl (t.heart.cokerProj (HnMap t n r₂.f))
  let e := t.heart.comp φ (t.heart.cokerProj (t.heart.kerIncl (HnMap t n r₂.f)))
  have hIm : S (t.heart.ker (t.heart.cokerProj (HnMap t n r₂.f))) :=
    hS.quot_closed e (isEpic_comp (isEpic_of_isIso hφ) (t.heart.coker_epic _)) hW'_S
  have hcm_zero : t.heart.comp (t.heart.cokerProj (HnMap t n r₂.f)) m = t.heart.zero _ _ :=
    t.heart.ker_comp _
  have hcu_zero : t.heart.comp (t.heart.cokerProj m) (HnMap t n r₂.f) = t.heart.zero _ _ := by
    rcases t.heart.coim_iso_im (HnMap t n r₂.f) with ⟨φ', _, hfac'⟩
    have h := congrArg (t.heart.comp (t.heart.cokerProj m)) hfac'
    rw [← h, ← t.heart.comp_assoc, t.heart.coker_comp, pa_zero_comp]
  rcases t.heart.coker_desc m (t.heart.cokerProj (HnMap t n r₂.f)) hcm_zero with ⟨a, ha⟩
  rcases t.heart.coker_desc (HnMap t n r₂.f) (t.heart.cokerProj m) hcu_zero with ⟨b, hb⟩
  have hcm_iso : CatIso t.heart.toCat (t.heart.coker (HnMap t n r₂.f)) (t.heart.coker m) := by
    refine ⟨b, a, ?_, ?_⟩
    · apply t.heart.coker_epic (HnMap t n r₂.f)
      rw [t.heart.comp_assoc, hb, ha, t.heart.id_comp]
    · apply t.heart.coker_epic m
      rw [t.heart.comp_assoc, ha, hb, t.heart.id_comp]
  have hCm : S (t.heart.coker m) := hS.iso_closed hcm_iso hcoker_g
  exact hS.ext_closed m (t.heart.cokerProj m) (ab_shortExact_monic_coker t.heart m (t.heart.ker_monic _)) hIm hCm

private theorem truncH0_kernel_in_C {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    {S : t.heart.Obj → Prop} (hS : SerreSubcat t.heart S)
    {X Y : T.Obj} {a : T.Hom Y X} {p : T.Hom X (t.inclObj (t.H0Obj X))}
    {c : T.Hom (t.inclObj (t.H0Obj X)) (T.shift Y)}
    (hY : t.le0 (T.unshift Y)) (htri : T.DistTri a p c)
    (hneg : ∀ k : Nat, S (HnObj t (Int.negSucc k) X)) :
    cohomSubcat t S Y ∧ IsIso t.heart.toCat (HnMap t 0 p) := by
  have hYC : cohomSubcat t S Y := by
    intro n
    cases n with
    | ofNat k =>
      exact hS.iso_closed (catIso_symm (Hn_leNeg1_zero t hY k)) hS.zero_mem
    | negSucc k =>
      rcases tri_rot_back T htri with ⟨v, hrot, _⟩
      have hex1 := Hn_exact t (Int.negSucc k) hrot
      have hex2 := Hn_exact t (Int.negSucc k) htri
      have h0 : CatIso t.heart.toCat
          (HnObj t (Int.negSucc k) (T.unshift (t.inclObj (t.H0Obj X)))) t.heart.zeroObj := by
        change CatIso t.heart.toCat
          (t.H0Obj (shiftN T (Int.negSucc k) (T.unshift (t.inclObj (t.H0Obj X))))) t.heart.zeroObj
        rw [shiftN_unshift]
        cases k with
        | zero => exact Hn_ge0_zero t (t.incl_ge0 (t.H0Obj X)) 1
        | succ m => exact Hn_ge0_zero t (t.incl_ge0 (t.H0Obj X)) (m + 2)
      have h1 : CatIso t.heart.toCat
          (HnObj t (Int.negSucc k) (t.inclObj (t.H0Obj X))) t.heart.zeroObj :=
        Hn_ge0_zero t (t.incl_ge0 (t.H0Obj X)) k
      have hiso := ab_iso_of_exact_zeros hex1 hex2 h0 h1
      exact hS.iso_closed (catIso_symm ⟨_, hiso⟩) (hneg k)
  have hp_iso : IsIso t.heart.toCat (HnMap t 0 p) := by
    have hrot := (T.tr2_rot).mp htri
    have hex1 := Hn_exact t 0 htri
    have hex2 := Hn_exact t 0 hrot
    have h0 : CatIso t.heart.toCat (HnObj t 0 Y) t.heart.zeroObj := Hn_leNeg1_zero t hY 0
    have h1 : CatIso t.heart.toCat (HnObj t 0 (T.shift Y)) t.heart.zeroObj := by
      change CatIso t.heart.toCat (t.H0Obj (shiftN T 0 (T.shift Y))) t.heart.zeroObj
      rw [shiftN_shift]
      exact Hn_leNeg1_zero t hY 1
    exact ab_iso_of_exact_zeros hex1 hex2 h0 h1
  exact ⟨hYC, hp_iso⟩

-- ============================================================================
-- Section 4: Category-Level Localization & Equivalence Composition (Part 3)
-- ============================================================================

private noncomputable def buildLocCatData {C : Cat.{u}}
    {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop} (hS : RightMultSys C S) :
    LocCatData C hS where
  comp := fun β α => Classical.choose (fracCompRel_exists hS β α)
  comp_rel := fun β α => Classical.choose_spec (fracCompRel_exists hS β α)
  comp_assoc := fun γ β α =>
    fracCompRel_assoc hS
      (Classical.choose_spec (fracCompRel_exists hS γ β))
      (Classical.choose_spec (fracCompRel_exists hS β α))
      (Classical.choose_spec (fracCompRel_exists hS (Classical.choose (fracCompRel_exists hS γ β)) α))
      (Classical.choose_spec (fracCompRel_exists hS γ (Classical.choose (fracCompRel_exists hS β α))))
  id_comp := fun α =>
    fracCompRel_unique hS
      (Classical.choose_spec (fracCompRel_exists hS (fracOfHom C hS (C.id _)) α))
      (fracCompRel_id_left hS α)
  comp_id := fun α =>
    fracCompRel_unique hS
      (Classical.choose_spec (fracCompRel_exists hS α (fracOfHom C hS (C.id _))))
      (fracCompRel_id_right hS α)

private theorem isCatEquiv_comp {C D E : Cat.{u}}
    (F : CatFunctor C D) (G : CatFunctor D E)
    (hF : IsCatEquiv F) (hG : IsCatEquiv G) :
    let H : CatFunctor C E :=
      { obj := fun X => G.obj (F.obj X)
        map := fun f => G.map (F.map f)
        map_id := fun X => by rw [F.map_id, G.map_id]
        map_comp := fun g f => by rw [F.map_comp, G.map_comp] }
    IsCatEquiv H := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y h
    rcases hG.1 (F.obj X) (F.obj Y) h with ⟨g, hg⟩
    rcases hF.1 X Y g with ⟨f, hf⟩
    exact ⟨f, by dsimp only; rw [hf, hg]⟩
  · intro X Y f₁ f₂ heq
    exact hF.2.1 X Y f₁ f₂ (hG.2.1 (F.obj X) (F.obj Y) (F.map f₁) (F.map f₂) heq)
  · intro Z
    rcases hG.2.2 Z with ⟨Y, hYZ⟩
    rcases hF.2.2 Y with ⟨X, ⟨f, g, hgf, hfg⟩⟩
    have hGF : CatIso E (G.obj (F.obj X)) (G.obj Y) :=
      ⟨G.map f, G.map g,
        by rw [← G.map_comp, hgf, G.map_id],
        by rw [← G.map_comp, hfg, G.map_id]⟩
    exact ⟨X, catIso_trans hGF hYZ⟩

-- ============================================================================
-- Section 5: Serre Sharpness Counterexample in Ab (Part 4)
-- ============================================================================

private def Z2Grp : AbGrp.{u} where
  Carrier := ULift.{u} (Fin 2)
  zero := ULift.up ⟨0, by decide⟩
  add := fun a b => ULift.up ⟨(a.down.val + b.down.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg := fun a => a
  add_assoc := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ⟨⟨c, hc⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega
  add_comm := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega
  zero_add := fun ⟨⟨a, ha⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega
  add_left_neg := fun ⟨⟨a, ha⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega

private def Z4Grp : AbGrp.{u} where
  Carrier := ULift.{u} (Fin 4)
  zero := ULift.up ⟨0, by decide⟩
  add := fun a b => ULift.up ⟨(a.down.val + b.down.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ULift.up ⟨(4 - a.down.val) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ⟨⟨c, hc⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega
  add_comm := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega
  zero_add := fun ⟨⟨a, ha⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega
  add_left_neg := fun ⟨⟨a, ha⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    omega

private def z2ToZ4 : AbHom Z2Grp.{u} Z4Grp.{u} where
  toFun := fun a => ULift.up ⟨(2 * a.down.val) % 4, Nat.mod_lt _ (by decide)⟩
  map_add := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only [Z2Grp, Z4Grp]
    omega

private def z4ToZ2 : AbHom Z4Grp.{u} Z2Grp.{u} where
  toFun := fun a => ULift.up ⟨a.down.val % 2, Nat.mod_lt _ (by decide)⟩
  map_add := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ => by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only [Z2Grp, Z4Grp]
    omega

private theorem abHom_map_zero {G H : AbGrp.{u}} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h1 : H.add (f.toFun G.zero) (f.toFun G.zero) = f.toFun G.zero := by
    rw [← f.map_add, G.zero_add]
  have h2 : H.add (H.neg (f.toFun G.zero)) (H.add (f.toFun G.zero) (f.toFun G.zero)) =
      H.add (H.neg (f.toFun G.zero)) (f.toFun G.zero) := congrArg (H.add (H.neg (f.toFun G.zero))) h1
  rw [← H.add_assoc, H.add_left_neg, H.zero_add] at h2
  exact h2

-- ============================================================================
-- Section 6: Main Theorem Assembly
-- ============================================================================

theorem solution :
    (∀ (T : TriangulatedCat.{u}) (t : TStructureWithHeart T)
      (S : t.heart.Obj → Prop) (_hS : SerreSubcat t.heart S),
      let C := cohomSubcat t S
      let SC := @coneInC T C
      let SS := @serreMult t.heart S
      (C T.zeroObj ∧
       (∀ X, C X → C (T.shift X) ∧ C (T.unshift X)) ∧
       (∀ {X Y Z} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
         T.DistTri f g h → C X → C Z → C Y) ∧
       (∀ X, C X → C (t.tauLe0 X) ∧ C (t.tauGe1 X))) ∧
      (∀ {X Y} (s : T.Hom X Y),
        SC s ↔ ∀ n : Int, S (t.heart.ker (HnMap t n s)) ∧ S (t.heart.coker (HnMap t n s))) ∧
      ∃ (hSC : RightMultSys T.toCat SC) (hSS : RightMultSys t.heart.toCat SS),
        let le0Q : T.Obj → Prop := fun X => ∃ U, t.le0 U ∧ FracIso T.toCat hSC X U
        let ge0Q : T.Obj → Prop := fun X => ∃ V, t.ge0 V ∧ FracIso T.toCat hSC X V
        let heartQ : T.Obj → Prop := fun X => le0Q X ∧ ge0Q X
        (∀ X Y, le0Q X → ge0Q Y → ∀ α : FracHom T.toCat SC X (T.unshift Y),
          α = fracOfHom T.toCat hSC (T.zero X (T.unshift Y))) ∧
        (∀ X, le0Q X → le0Q (T.shift X)) ∧
        (∀ X, ge0Q X → ge0Q (T.unshift X)) ∧
        (∀ X, le0Q (t.tauLe0 X) ∧ ge0Q (T.shift (t.tauGe1 X))) ∧
        (∃ (Qbar : ∀ {A B : t.heart.Obj}, FracHom t.heart.toCat SS A B →
            FracHom T.toCat SC (t.inclObj A) (t.inclObj B)),
          (∀ A, heartQ (t.inclObj A)) ∧
          (∀ A, S A → FracIso T.toCat hSC (t.inclObj A) T.zeroObj) ∧
          (∀ A, Qbar (fracOfHom t.heart.toCat hSS (t.heart.id A)) =
            fracOfHom T.toCat hSC (T.id (t.inclObj A))) ∧
          (∀ {A B C'} (β : FracHom t.heart.toCat SS B C') (α : FracHom t.heart.toCat SS A B)
            (γ : FracHom t.heart.toCat SS A C'),
            FracCompRel t.heart.toCat SS β α γ →
            FracCompRel T.toCat SC (Qbar β) (Qbar α) (Qbar γ)) ∧
          (∀ A B (φ : FracHom T.toCat SC (t.inclObj A) (t.inclObj B)),
            ∃ α : FracHom t.heart.toCat SS A B, Qbar α = φ) ∧
          (∀ A B (α β : FracHom t.heart.toCat SS A B), Qbar α = Qbar β → α = β) ∧
          (∀ X, heartQ X → FracIso T.toCat hSC X (t.inclObj (t.H0Obj X)))) ∧
        (∃ (LA : LocCatData t.heart.toCat hSS) (LT : LocCatData T.toCat hSC),
          let AQ := LA.toCat
          let DQ := FullSubCat LT.toCat heartQ
          ∃ F : CatFunctor AQ DQ,
            (∀ A, (F.obj A).1 = t.inclObj A) ∧
            IsCatEquiv F ∧
            (∀ (DGQ : Cat.{u}) (E : CatFunctor DQ DGQ),
              IsCatEquiv E →
              ∃ G : CatFunctor AQ DGQ, IsCatEquiv G))) ∧
    (let is2Tors : AbGrp.{u} → Prop := fun G => ∀ x : G.Carrier, G.add x x = G.zero
     (∀ (G H : AbGrp.{u}) (f : AbHom G H),
       (∀ x y, f.toFun x = f.toFun y → x = y) → is2Tors H → is2Tors G) ∧
     (∀ (G H : AbGrp.{u}) (f : AbHom G H),
       (∀ y, ∃ x, f.toFun x = y) → is2Tors G → is2Tors H) ∧
     (∃ (G H K : AbGrp.{u}) (f : AbHom G H) (g : AbHom H K),
       AbShortExact f g ∧ is2Tors G ∧ is2Tors K ∧ ¬ is2Tors H)) := by
  constructor
  · intro T t S hS
    have hC := cohomSubcat_properties t hS
    have hSC : RightMultSys T.toCat (coneInC (cohomSubcat t S)) := coneInC_rightMultSys t hS
    have hSS : RightMultSys t.heart.toCat (serreMult t.heart S) := serreMult_rightMultSys hS
    refine ⟨hC, fun s => coneInC_iff t hS s, hSC, hSS, ?_⟩
    let le0Q : T.Obj → Prop := fun X => ∃ U, t.le0 U ∧ FracIso T.toCat hSC X U
    let ge0Q : T.Obj → Prop := fun X => ∃ V, t.ge0 V ∧ FracIso T.toCat hSC X V
    let heartQ : T.Obj → Prop := fun X => le0Q X ∧ ge0Q X
    have horth : ∀ X Y, le0Q X → ge0Q Y →
        ∀ α : FracHom T.toCat (coneInC (cohomSubcat t S)) X (T.unshift Y),
          α = fracOfHom T.toCat hSC (T.zero X (T.unshift Y)) := by
      rintro X Y ⟨U, hU, hXU⟩ ⟨V, hV, hYV⟩ α
      have hYV' : FracIso T.toCat hSC (T.unshift Y) (T.unshift V) := fracIso_unshift t hS hSC hYV
      rcases hXU with ⟨fX, gX, hgfX, hfgX⟩
      rcases hYV' with ⟨fY, gY, hgfY, hfgY⟩
      rcases fracCompRel_exists hSC α gX with ⟨α1, hα1⟩
      rcases fracCompRel_exists hSC fY α1 with ⟨α2, hα2⟩
      have hα2_zero : α2 = fracOfHom T.toCat hSC (T.zero U (T.unshift V)) :=
        orth_base t hS hSC hU hV α2
      -- Recover α = gY ∘ α2 ∘ fX = 0
      rcases fracCompRel_exists hSC gY α2 with ⟨β1, hβ1⟩
      have hβ1_eq : β1 = α1 := by
        rcases fracCompRel_exists hSC (fracOfHom T.toCat hSC (T.id (T.unshift Y))) α1 with ⟨e1, he1⟩
        have he1_eq : e1 = α1 := fracCompRel_unique hSC he1 (fracCompRel_id_left hSC α1)
        exact (fracCompRel_assoc hSC hgfY hα2 he1 hβ1).symm.trans he1_eq
      have hβ1_zero : β1 = fracOfHom T.toCat hSC (T.zero U (T.unshift Y)) :=
        fracCompRel_unique hSC (hα2_zero ▸ hβ1) (fracCompRel_zero_right hSC gY)
      have hα1_zero : α1 = fracOfHom T.toCat hSC (T.zero U (T.unshift Y)) :=
        hβ1_eq.symm.trans hβ1_zero
      rcases fracCompRel_exists hSC α1 fX with ⟨β2, hβ2⟩
      have hβ2_eq : β2 = α := by
        rcases fracCompRel_exists hSC α (fracOfHom T.toCat hSC (T.id X)) with ⟨e2, he2⟩
        have he2_eq : e2 = α := fracCompRel_unique hSC he2 (fracCompRel_id_right hSC α)
        exact (fracCompRel_assoc hSC hα1 hgfX hβ2 he2).trans he2_eq
      have hβ2_zero : β2 = fracOfHom T.toCat hSC (T.zero X (T.unshift Y)) :=
        fracCompRel_unique hSC (hα1_zero ▸ hβ2) (fracCompRel_zero_left hSC fX)
      exact hβ2_eq.symm.trans hβ2_zero
    have hle_sh : ∀ X, le0Q X → le0Q (T.shift X) := by
      rintro X ⟨U, hU, hXU⟩
      exact ⟨T.shift U, t.le0_shift hU, fracIso_shift t hS hSC hXU⟩
    have hge_un : ∀ X, ge0Q X → ge0Q (T.unshift X) := by
      rintro X ⟨V, hV, hXV⟩
      exact ⟨T.unshift V, t.ge0_unshift hV, fracIso_unshift t hS hSC hXV⟩
    have htrunc : ∀ X, le0Q (t.tauLe0 X) ∧ ge0Q (T.shift (t.tauGe1 X)) := fun X =>
      ⟨⟨t.tauLe0 X, t.tauLe0_mem X, fracIso_refl hSC _⟩,
       ⟨T.shift (t.tauGe1 X), t.tauGe1_mem X, fracIso_refl hSC _⟩⟩
    -- Define Qbar : A / S → (T / C)^♡
    let Qbar : ∀ {A B : t.heart.Obj}, FracHom t.heart.toCat (serreMult t.heart S) A B →
        FracHom T.toCat (coneInC (cohomSubcat t S)) (t.inclObj A) (t.inclObj B) :=
      fun α => Quot.lift
        (fun r => fracMk T.toCat _ ⟨t.inclObj r.apex, t.inclMap r.s,
          (Hn_inclMap_ker_coker t hS r.s).mpr r.hs, t.inclMap r.f⟩)
        (fun r₁ r₂ ⟨Z, u₁, u₂, hs, hmem, hf⟩ => Quot.sound
          ⟨t.inclObj Z, t.inclMap u₁, t.inclMap u₂,
            by rw [← t.incl_comp, ← t.incl_comp, hs],
            by rw [← t.incl_comp]; exact (Hn_inclMap_ker_coker t hS _).mpr hmem,
            by rw [← t.incl_comp, ← t.incl_comp, hf]⟩) α
    have hheartA : ∀ A, heartQ (t.inclObj A) := fun A =>
      ⟨⟨t.inclObj A, t.incl_le0 A, fracIso_refl hSC _⟩,
       ⟨t.inclObj A, t.incl_ge0 A, fracIso_refl hSC _⟩⟩
    have hann : ∀ A, S A → FracIso T.toCat hSC (t.inclObj A) T.zeroObj := by
      intro A hSA
      apply fracIso_of_mem_S hSC (T.toZero (t.inclObj A))
      rw [coneInC_iff t hS]
      intro n
      have hZ := Hn_zeroObj_iso t n
      have h0 : HnMap t n (T.toZero (t.inclObj A)) = t.heart.zero _ _ :=
        ab_hom_to_zero_iso t.heart hZ _
      have hki := ab_kerIncl_iso_of_zero t.heart _ h0
      have hcp := ab_cokerProj_iso_of_zero t.heart _ h0
      have hcoker : S (t.heart.coker (HnMap t n (T.toZero (t.inclObj A)))) :=
        hS.iso_closed (catIso_symm (catIso_trans (catIso_symm ⟨_, hcp⟩) hZ)) hS.zero_mem
      have hker : S (t.heart.ker (HnMap t n (T.toZero (t.inclObj A)))) := by
        apply hS.iso_closed (catIso_symm ⟨_, hki⟩)
        cases n with
        | ofNat k =>
          cases k with
          | zero =>
            change S (t.H0Obj (t.inclObj A))
            rw [t.H0_incl_obj]
            exact hSA
          | succ m =>
            exact hS.iso_closed (catIso_symm (Hn_le0_zero t (t.incl_le0 A) m)) hS.zero_mem
        | negSucc k =>
          exact hS.iso_closed (catIso_symm (Hn_ge0_zero t (t.incl_ge0 A) k)) hS.zero_mem
      exact ⟨hker, hcoker⟩
    have hQid : ∀ A, Qbar (fracOfHom t.heart.toCat hSS (t.heart.id A)) =
        fracOfHom T.toCat hSC (T.id (t.inclObj A)) := by
      intro A
      apply Quot.sound
      refine ⟨t.inclObj A, T.id _, T.id _,
        by dsimp only; rw [T.comp_id, T.comp_id, t.incl_id],
        by dsimp only; rw [T.comp_id, t.incl_id]; exact hSC.id_mem _,
        by dsimp only; rw [T.comp_id, T.comp_id, t.incl_id]⟩
    have hQcomp : ∀ {A B C'} (β : FracHom t.heart.toCat (serreMult t.heart S) B C')
        (α : FracHom t.heart.toCat (serreMult t.heart S) A B)
        (γ : FracHom t.heart.toCat (serreMult t.heart S) A C'),
        FracCompRel t.heart.toCat (serreMult t.heart S) β α γ →
        FracCompRel T.toCat (coneInC (cohomSubcat t S)) (Qbar β) (Qbar α) (Qbar γ) := by
      rintro A B C' β α γ ⟨r₁, r₂, P, s', f', hs', hα, hβ, hc, hγ⟩
      subst hα; subst hβ; subst hγ
      refine ⟨⟨t.inclObj r₁.apex, t.inclMap r₁.s, (Hn_inclMap_ker_coker t hS r₁.s).mpr r₁.hs,
          t.inclMap r₁.f⟩,
        ⟨t.inclObj r₂.apex, t.inclMap r₂.s, (Hn_inclMap_ker_coker t hS r₂.s).mpr r₂.hs,
          t.inclMap r₂.f⟩,
        t.inclObj P, t.inclMap s', t.inclMap f',
        by rw [← t.incl_comp]; exact (Hn_inclMap_ker_coker t hS _).mpr hs', rfl, rfl,
        by rw [← t.incl_comp, ← t.incl_comp, hc], ?_⟩
      apply Quot.sound
      refine ⟨t.inclObj P, T.id _, T.id _,
        by dsimp only; rw [T.comp_id, T.comp_id, ← t.incl_comp],
        by dsimp only; rw [T.comp_id]; exact (Hn_inclMap_ker_coker t hS _).mpr hs',
        by dsimp only; rw [T.comp_id, T.comp_id, ← t.incl_comp]⟩
    have hQfull : ∀ A B (φ : FracHom T.toCat (coneInC (cohomSubcat t S)) (t.inclObj A) (t.inclObj B)),
        ∃ α : FracHom t.heart.toCat (serreMult t.heart S) A B, Qbar α = φ := by
      intro A B φ
      induction φ using Quot.ind with
      | _ r =>
        have hpos : ∀ k : Nat, S (HnObj t (Int.ofNat (k + 1)) r.apex) := fun k =>
          Hn_in_S_of_coneInC_to_zero t hS r.hs (Int.ofNat (k + 1)) (Hn_le0_zero t (t.incl_le0 A) k)
        have hgeC : cohomSubcat t S (t.tauGe1 r.apex) := tauGe1_in_C_of_Hn_ge1 t hS hpos
        have haSC : coneInC (cohomSubcat t S) (t.truncLe0 r.apex) :=
          ⟨t.tauGe1 r.apex, t.truncGe1 r.apex, t.truncConn r.apex, t.trunc_tri r.apex, hgeC⟩
        let X := t.tauLe0 r.apex
        let s' := T.comp r.s (t.truncLe0 r.apex)
        let f' := T.comp r.f (t.truncLe0 r.apex)
        have hs'SC : coneInC (cohomSubcat t S) s' := hSC.comp_mem r.hs haSC
        have hneg : ∀ k : Nat, S (HnObj t (Int.negSucc k) X) := fun k =>
          Hn_in_S_of_coneInC_to_zero t hS hs'SC (Int.negSucc k) (Hn_ge0_zero t (t.incl_ge0 A) k)
        rcases t.truncH0 (t.tauLe0_mem r.apex) with ⟨Y, a, p, c, hY, htriY, hfacH0⟩
        have ⟨hYC, hp_iso⟩ := truncH0_kernel_in_C t hS hY htriY hneg
        rcases hfacH0 A s' with ⟨sbar, hsbar⟩
        rcases hfacH0 B f' with ⟨fbar, hfbar⟩
        have hsbar_SS : serreMult t.heart S sbar := by
          have h0 : serreMult t.heart S (HnMap t 0 s') := (coneInC_iff t hS s').mp hs'SC 0
          have h0_eq : HnMap t 0 s' = t.heart.comp (HnMap t 0 (t.inclMap sbar)) (HnMap t 0 p) := by
            rw [hsbar, Hn_comp]
          have h1 : serreMult t.heart S (HnMap t 0 (t.inclMap sbar)) := by
            rw [h0_eq] at h0
            exact ⟨hS.iso_closed (ab_ker_iso_of_iso_right t.heart _ hp_iso) h0.1,
              hS.iso_closed (catIso_symm (ab_coker_iso_of_iso_right t.heart _ hp_iso)) h0.2⟩
          have hcast := ab_ker_coker_cast (A := t.heart) (t.H0_incl_obj (t.H0Obj X))
            (t.H0_incl_obj A) (t.H0Map (t.inclMap sbar))
          rw [t.H0_incl_map sbar] at hcast
          exact ⟨hS.iso_closed hcast.1 h1.1, hS.iso_closed hcast.2 h1.2⟩
        refine ⟨fracMk t.heart.toCat _ ⟨t.H0Obj X, sbar, hsbar_SS, fbar⟩, ?_⟩
        apply Quot.sound
        refine ⟨X, p, t.truncLe0 r.apex, hsbar.symm, hsbar ▸ hs'SC, hfbar.symm⟩
    have hQfaithful : ∀ A B (α β : FracHom t.heart.toCat (serreMult t.heart S) A B),
        Qbar α = Qbar β → α = β := by
      intro A B α β
      induction α using Quot.ind with
      | _ r₁ =>
        induction β using Quot.ind with
        | _ r₂ =>
          intro heq
          have hreq := (quot_eq_iff_roofEquiv hSC _ _).mp heq
          rcases hreq with ⟨Z, u₁, u₂, hs_eq, hmem, hf_eq⟩
          have h0_mem : serreMult t.heart S (HnMap t 0 (T.comp (t.inclMap r₁.s) u₁)) :=
            (coneInC_iff t hS _).mp hmem 0
          -- Transport H0Map u₁ and H0Map u₂ via H0_incl_obj
          let v₁ : t.heart.Hom (t.H0Obj Z) r₁.apex :=
            cast (congrArg (fun O => t.heart.Hom (t.H0Obj Z) O) (t.H0_incl_obj r₁.apex)) (t.H0Map u₁)
          let v₂ : t.heart.Hom (t.H0Obj Z) r₂.apex :=
            cast (congrArg (fun O => t.heart.Hom (t.H0Obj Z) O) (t.H0_incl_obj r₂.apex)) (t.H0Map u₂)
          have htransport : ∀ {C1 C2 : t.heart.Obj} (g : t.heart.Hom C1 C2) (u : T.Hom Z (t.inclObj C1)),
              cast (congrArg (fun O => t.heart.Hom (t.H0Obj Z) O) (t.H0_incl_obj C2))
                (t.H0Map (T.comp (t.inclMap g) u)) =
                t.heart.comp g
                  (cast (congrArg (fun O => t.heart.Hom (t.H0Obj Z) O) (t.H0_incl_obj C1)) (t.H0Map u)) := by
            intro C1 C2 g u
            rw [t.H0_comp, ab_cast_comp_right (A := t.heart) (t.H0_incl_obj C1) (t.H0_incl_obj C2),
                t.H0_incl_map g]
          have hvs : t.heart.comp r₁.s v₁ = t.heart.comp r₂.s v₂ := by
            simp only [v₁, v₂]
            rw [← htransport r₁.s u₁, ← htransport r₂.s u₂, hs_eq]
          have hvf : t.heart.comp r₁.f v₁ = t.heart.comp r₂.f v₂ := by
            simp only [v₁, v₂]
            rw [← htransport r₁.f u₁, ← htransport r₂.f u₂, hf_eq]
          have hv_mem : serreMult t.heart S (t.heart.comp r₁.s v₁) := by
            simp only [v₁]
            rw [← htransport r₁.s u₁]
            have hcast := ab_ker_coker_cast_right (A := t.heart) (t.H0_incl_obj A)
              (t.H0Map (T.comp (t.inclMap r₁.s) u₁))
            exact ⟨hS.iso_closed hcast.1 h0_mem.1, hS.iso_closed hcast.2 h0_mem.2⟩
          apply Quot.sound
          exact ⟨t.H0Obj Z, v₁, v₂, hvs, hv_mem, hvf⟩
    have hQess : ∀ X, heartQ X → FracIso T.toCat hSC X (t.inclObj (t.H0Obj X)) := by
      rintro X ⟨⟨U, hU, hXU⟩, ⟨V, hV, hXV⟩⟩
      have hpos : ∀ k : Nat, S (HnObj t (Int.ofNat (k + 1)) X) := fun k =>
        Hn_in_S_of_fracIso_zero t hS hSC hXU (Int.ofNat (k + 1)) (Hn_le0_zero t hU k)
      have hneg : ∀ k : Nat, S (HnObj t (Int.negSucc k) X) := fun k =>
        Hn_in_S_of_fracIso_zero t hS hSC hXV (Int.negSucc k) (Hn_ge0_zero t hV k)
      have hgeC : cohomSubcat t S (t.tauGe1 X) := tauGe1_in_C_of_Hn_ge1 t hS hpos
      have haSC : coneInC (cohomSubcat t S) (t.truncLe0 X) :=
        ⟨t.tauGe1 X, t.truncGe1 X, t.truncConn X, t.trunc_tri X, hgeC⟩
      have hiso1 : FracIso T.toCat hSC X (t.tauLe0 X) :=
        fracIso_symm (fracIso_of_mem_S hSC (t.truncLe0 X) haSC)
      -- Hn(tauLe0 X) ∈ S for n < 0
      have hneg_tau : ∀ k : Nat, S (HnObj t (Int.negSucc k) (t.tauLe0 X)) := by
        intro k
        rcases tri_rot_back T (t.trunc_tri X) with ⟨v, hrot, _⟩
        have hex1 := Hn_exact t (Int.negSucc k) hrot
        have hex2 := Hn_exact t (Int.negSucc k) (t.trunc_tri X)
        have h0 : CatIso t.heart.toCat
            (HnObj t (Int.negSucc k) (T.unshift (t.tauGe1 X))) t.heart.zeroObj := by
          change CatIso t.heart.toCat
            (t.H0Obj (shiftN T (Int.negSucc k) (T.unshift (t.tauGe1 X)))) t.heart.zeroObj
          rw [shiftN_unshift]
          exact Hn_ge1_zero t (t.tauGe1_mem X) (Int.negSucc k - 1) (by omega)
        have h1 : CatIso t.heart.toCat (HnObj t (Int.negSucc k) (t.tauGe1 X)) t.heart.zeroObj :=
          Hn_ge1_zero t (t.tauGe1_mem X) (Int.negSucc k) (by omega)
        exact hS.iso_closed (catIso_symm ⟨_, ab_iso_of_exact_zeros hex1 hex2 h0 h1⟩) (hneg k)
      rcases t.truncH0 (t.tauLe0_mem X) with ⟨Y, a, p, c, hY, htriY, _⟩
      have ⟨hYC, _⟩ := truncH0_kernel_in_C t hS hY htriY hneg_tau
      have hpSC : coneInC (cohomSubcat t S) p :=
        ⟨T.shift Y, c, T.neg (T.shiftMap a), (T.tr2_rot).mp htriY, (hC.2.1 Y hYC).1⟩
      have hiso2 : FracIso T.toCat hSC (t.tauLe0 X) (t.inclObj (t.H0Obj (t.tauLe0 X))) :=
        fracIso_of_mem_S hSC p hpSC
      -- H^0(truncLe0 X) : H0Obj (tauLe0 X) → H0Obj X is an iso in t.heart
      have hH0_iso : IsIso t.heart.toCat (t.H0Map (t.truncLe0 X)) := by
        rcases tri_rot_back T (t.trunc_tri X) with ⟨v, hrot, _⟩
        have hex1 := Hn_exact t 0 hrot
        have hex2 := Hn_exact t 0 (t.trunc_tri X)
        have h0 : CatIso t.heart.toCat
            (HnObj t 0 (T.unshift (t.tauGe1 X))) t.heart.zeroObj := by
          change CatIso t.heart.toCat
            (t.H0Obj (shiftN T 0 (T.unshift (t.tauGe1 X)))) t.heart.zeroObj
          rw [shiftN_unshift]
          exact Hn_ge1_zero t (t.tauGe1_mem X) (-1) (by omega)
        have h1 : CatIso t.heart.toCat (HnObj t 0 (t.tauGe1 X)) t.heart.zeroObj :=
          Hn_ge1_zero t (t.tauGe1_mem X) 0 (by omega)
        exact ab_iso_of_exact_zeros hex1 hex2 h0 h1
      have hiso3 : FracIso T.toCat hSC (t.inclObj (t.H0Obj (t.tauLe0 X))) (t.inclObj (t.H0Obj X)) := by
        apply fracIso_of_mem_S hSC (t.inclMap (t.H0Map (t.truncLe0 X)))
        rw [Hn_inclMap_ker_coker t hS]
        exact ⟨hS.iso_closed (catIso_symm (ab_ker_zero_of_monic t.heart (isMonic_of_isIso hH0_iso))) hS.zero_mem,
          hS.iso_closed (catIso_symm (ab_coker_zero_of_epic t.heart (isEpic_of_isIso hH0_iso))) hS.zero_mem⟩
      exact fracIso_trans hSC hiso1 (fracIso_trans hSC hiso2 hiso3)
    -- Part 3: Category-level equivalence and DG quotient transfer
    let LA : LocCatData t.heart.toCat hSS := buildLocCatData hSS
    let LT : LocCatData T.toCat hSC := buildLocCatData hSC
    let AQ : Cat.{u} := LA.toCat
    let DQ : Cat.{u} := FullSubCat LT.toCat heartQ
    let F : CatFunctor AQ DQ :=
      { obj := fun A => ⟨t.inclObj A, hheartA A⟩
        map := fun α => Qbar α
        map_id := fun A => hQid A
        map_comp := fun β α =>
          fracCompRel_unique hSC (hQcomp β α (LA.comp β α) (LA.comp_rel β α))
            (LT.comp_rel (Qbar β) (Qbar α)) }
    have hF_equiv : IsCatEquiv F := by
      refine ⟨?_, ?_, ?_⟩
      · intro A B φ
        exact hQfull A B φ
      · intro A B α β heq
        exact hQfaithful A B α β heq
      · rintro ⟨X, hX⟩
        refine ⟨t.H0Obj X, ?_⟩
        rcases fracIso_symm (hQess X hX) with ⟨α, β, hba, hab⟩
        exact ⟨α, β,
          fracCompRel_unique hSC (LT.comp_rel β α) hba,
          fracCompRel_unique hSC (LT.comp_rel α β) hab⟩
    refine ⟨horth, hle_sh, hge_un, htrunc,
      ⟨Qbar, hheartA, hann, hQid, hQcomp, hQfull, hQfaithful, hQess⟩,
      ⟨LA, LT, F, fun _ => rfl, hF_equiv, fun DGQ E hE =>
        ⟨{ obj := fun A => E.obj (F.obj A)
           map := fun f => E.map (F.map f)
           map_id := fun A => by rw [F.map_id, E.map_id]
           map_comp := fun g f => by rw [F.map_comp, E.map_comp] },
         isCatEquiv_comp F E hF_equiv hE⟩⟩⟩
  · -- Part 4: Serre sharpness counterexample in Ab
    refine ⟨?_, ?_, ?_⟩
    · intro G H f hinj hH x
      apply hinj
      rw [f.map_add, hH (f.toFun x), abHom_map_zero f]
    · intro G H f hsurj hG y
      rcases hsurj y with ⟨x, rfl⟩
      rw [← f.map_add, hG x, abHom_map_zero f]
    · refine ⟨Z2Grp.{u}, Z4Grp.{u}, Z2Grp.{u}, z2ToZ4.{u}, z4ToZ2.{u}, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rintro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ heq
          have hv : (2 * a) % 4 = (2 * b) % 4 := congrArg (fun x => x.down.val) heq
          apply congrArg ULift.up
          apply Fin.ext
          show a = b
          omega
        · rintro ⟨⟨z, hz⟩⟩
          exact ⟨ULift.up ⟨z, by omega⟩, by
            apply congrArg ULift.up
            apply Fin.ext
            show z % 2 = z
            omega⟩
        · rintro ⟨⟨y, hy⟩⟩
          constructor
          · intro h0
            have hv : y % 2 = 0 := congrArg (fun x => x.down.val) h0
            exact ⟨ULift.up ⟨y / 2, by omega⟩, by
              apply congrArg ULift.up
              apply Fin.ext
              show (2 * (y / 2)) % 4 = y
              omega⟩
          · rintro ⟨⟨⟨x, hx⟩⟩, hfx⟩
            have hv : (2 * x) % 4 = y := congrArg (fun x => x.down.val) hfx
            apply congrArg ULift.up
            apply Fin.ext
            show y % 2 = 0
            omega
      · rintro ⟨⟨x, hx⟩⟩
        apply congrArg ULift.up
        apply Fin.ext
        show (x + x) % 2 = 0
        omega
      · rintro ⟨⟨x, hx⟩⟩
        apply congrArg ULift.up
        apply Fin.ext
        show (x + x) % 2 = 0
        omega
      · intro hZ4
        have h1 := hZ4 (ULift.up ⟨1, by decide⟩)
        have hv : (1 + 1) % 4 = 0 := congrArg (fun x => x.down.val) h1
        exact absurd hv (by decide)

end OMA.P_mo_64540

theorem OMA.solution : type_of% @OMA.S_mo_64540.main := OMA.P_mo_64540.solution
