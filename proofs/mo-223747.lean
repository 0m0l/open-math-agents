import OMAStatements.S_mo_223747


-- === MO223747/NormalForm.lean ===

open OMA.S_mo_223747

namespace MO223747

section NormalForm

universe uA uB uC

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Group A] [Group B] [Group C]
variable (fA : C →* A) (fB : C →* B)

abbrev AFP := amalgamatedFreeProduct fA fB

noncomputable def mkAFP : Monoid.Coprod A B →* AFP fA fB :=
  QuotientGroup.mk' (Subgroup.normalClosure (amalgamationRelations fA fB))

noncomputable def iA : A →* AFP fA fB :=
  (mkAFP fA fB).comp Monoid.Coprod.inl

noncomputable def iB : B →* AFP fA fB :=
  (mkAFP fA fB).comp Monoid.Coprod.inr

noncomputable def iC : C →* AFP fA fB :=
  (iA fA fB).comp fA

lemma iA_fA_eq_iB_fB (c : C) : iA fA fB (fA c) = iB fA fB (fB c) := by
  have hmem :
      (Monoid.Coprod.inl (fA c) : Monoid.Coprod A B) *
        (Monoid.Coprod.inr (fB c) : Monoid.Coprod A B)⁻¹ ∈
        Subgroup.normalClosure (amalgamationRelations fA fB) :=
    Subgroup.subset_normalClosure ⟨c, rfl⟩
  have h1 : mkAFP fA fB (Monoid.Coprod.inl (fA c) * (Monoid.Coprod.inr (fB c))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hmem
  rw [map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

lemma iC_eq_iB_comp : iC fA fB = (iB fA fB).comp fB := by
  ext c
  exact iA_fA_eq_iB_fB fA fB c

lemma iC_apply_A (c : C) : iC fA fB c = iA fA fB (fA c) := rfl

lemma iC_apply_B (c : C) : iC fA fB c = iB fA fB (fB c) :=
  iA_fA_eq_iB_fB fA fB c

lemma iC_range_le_iA_range : (iC fA fB).range ≤ (iA fA fB).range := by
  rintro _ ⟨c, rfl⟩
  exact ⟨fA c, rfl⟩

lemma iC_range_le_iB_range : (iC fA fB).range ≤ (iB fA fB).range := by
  rintro _ ⟨c, rfl⟩
  exact ⟨fB c, (iA_fA_eq_iB_fB fA fB c).symm⟩

noncomputable def liftAFP {P : Type*} [Group P] (φA : A →* P) (φB : B →* P)
    (h : ∀ c : C, φA (fA c) = φB (fB c)) : AFP fA fB →* P :=
  QuotientGroup.lift (Subgroup.normalClosure (amalgamationRelations fA fB))
    (Monoid.Coprod.lift φA φB) fun x hx => by
      have hker :
          Subgroup.normalClosure (amalgamationRelations fA fB) ≤
            (Monoid.Coprod.lift φA φB).ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨c, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
        have h1 : Monoid.Coprod.lift φA φB (Monoid.Coprod.inl (fA c)) = φA (fA c) :=
          DFunLike.congr_fun (Monoid.Coprod.lift_comp_inl φA φB) (fA c)
        have h2 : Monoid.Coprod.lift φA φB (Monoid.Coprod.inr (fB c)) = φB (fB c) :=
          DFunLike.congr_fun (Monoid.Coprod.lift_comp_inr φA φB) (fB c)
        rw [h1, h2, h c, mul_inv_cancel]
      exact hker hx

@[simp]
lemma liftAFP_iA {P : Type*} [Group P] (φA : A →* P) (φB : B →* P)
    (h : ∀ c : C, φA (fA c) = φB (fB c)) (a : A) :
    liftAFP fA fB φA φB h (iA fA fB a) = φA a :=
  DFunLike.congr_fun (Monoid.Coprod.lift_comp_inl φA φB) a

@[simp]
lemma liftAFP_iB {P : Type*} [Group P] (φA : A →* P) (φB : B →* P)
    (h : ∀ c : C, φA (fA c) = φB (fB c)) (b : B) :
    liftAFP fA fB φA φB h (iB fA fB b) = φB b :=
  DFunLike.congr_fun (Monoid.Coprod.lift_comp_inr φA φB) b

lemma afp_induction {p : AFP fA fB → Prop}
    (h1 : p 1)
    (hA : ∀ g a, p g → p (g * iA fA fB a))
    (hB : ∀ g b, p g → p (g * iB fA fB b))
    (g : AFP fA fB) : p g := by
  let M : Submonoid (AFP fA fB) :=
    { carrier := { x | ∀ y, p y → p (y * x) }
      one_mem' := fun y hy => by simpa using hy
      mul_mem' := fun {x₁ x₂} hx₁ hx₂ y hy => by
        rw [← mul_assoc]
        exact hx₂ (y * x₁) (hx₁ y hy) }
  have hM : ∀ x : AFP fA fB, x ∈ M := by
    intro x
    refine QuotientGroup.induction_on x fun w => ?_
    change mkAFP fA fB w ∈ M
    have hw : w ∈ M.comap (mkAFP fA fB) := by
      refine Monoid.Coprod.induction_on w ?_ ?_ ?_
      · intro a
        change iA fA fB a ∈ M
        exact fun y hy => hA y a hy
      · intro b
        change iB fA fB b ∈ M
        exact fun y hy => hB y b hy
      · intro u v hu hv
        exact (M.comap (mkAFP fA fB)).mul_mem hu hv
    exact hw
  simpa using hM g 1 h1

lemma fg_afp [Group.FG A] [Group.FG B] : Group.FG (AFP fA fB) := by
  classical
  obtain ⟨sA, hsA⟩ := Group.FG.out (G := A)
  obtain ⟨sB, hsB⟩ := Group.FG.out (G := B)
  refine ⟨sA.image (iA fA fB) ∪ sB.image (iB fA fB), ?_⟩
  rw [eq_top_iff]
  intro g _
  refine afp_induction fA fB (Subgroup.one_mem _) ?_ ?_ g
  · intro x a hx
    refine Subgroup.mul_mem _ hx ?_
    have ha : a ∈ Subgroup.closure (sA : Set A) := by rw [hsA]; trivial
    have hmap : iA fA fB a ∈ (Subgroup.closure (sA : Set A)).map (iA fA fB) :=
      Subgroup.mem_map_of_mem _ ha
    rw [MonoidHom.map_closure] at hmap
    refine Subgroup.closure_mono ?_ hmap
    intro y hy
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union]
    exact Or.inl hy
  · intro x b hx
    refine Subgroup.mul_mem _ hx ?_
    have hb : b ∈ Subgroup.closure (sB : Set B) := by rw [hsB]; trivial
    have hmap : iB fA fB b ∈ (Subgroup.closure (sB : Set B)).map (iB fA fB) :=
      Subgroup.mem_map_of_mem _ hb
    rw [MonoidHom.map_closure] at hmap
    refine Subgroup.closure_mono ?_ hmap
    intro y hy
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union]
    exact Or.inr hy

/-! ### Left coset transversals and unique decompositions -/

abbrev oneQA : A ⧸ fA.range := QuotientGroup.mk (1 : A)
abbrev oneQB : B ⧸ fB.range := QuotientGroup.mk (1 : B)

noncomputable def repA (q : A ⧸ fA.range) : A := by
  classical
  exact if q = oneQA fA then 1 else q.out

lemma repA_one : repA fA (oneQA fA) = 1 := by
  classical
  simp [repA]

lemma mk_repA (q : A ⧸ fA.range) : (QuotientGroup.mk (repA fA q) : A ⧸ fA.range) = q := by
  classical
  unfold repA
  split_ifs with h
  · rw [h]
  · exact Quotient.out_eq q

noncomputable def repB (q : B ⧸ fB.range) : B := by
  classical
  exact if q = oneQB fB then 1 else q.out

lemma repB_one : repB fB (oneQB fB) = 1 := by
  classical
  simp [repB]

lemma mk_repB (q : B ⧸ fB.range) : (QuotientGroup.mk (repB fB q) : B ⧸ fB.range) = q := by
  classical
  unfold repB
  split_ifs with h
  · rw [h]
  · exact Quotient.out_eq q

noncomputable def decompA (_hfA : Function.Injective fA) (a : A) : (A ⧸ fA.range) × C :=
  let q : A ⧸ fA.range := QuotientGroup.mk a
  have hmem : (repA fA q)⁻¹ * a ∈ fA.range := by
    rw [← QuotientGroup.eq]
    exact mk_repA fA q
  (q, Classical.choose hmem)

lemma decompA_spec (hfA : Function.Injective fA) (a : A) :
    repA fA (decompA fA hfA a).1 * fA (decompA fA hfA a).2 = a := by
  dsimp only [decompA]
  have hmem : (repA fA (QuotientGroup.mk a : A ⧸ fA.range))⁻¹ * a ∈ fA.range := by
    rw [← QuotientGroup.eq]
    exact mk_repA fA (QuotientGroup.mk a)
  have hc : fA (Classical.choose hmem) = (repA fA (QuotientGroup.mk a : A ⧸ fA.range))⁻¹ * a :=
    Classical.choose_spec hmem
  rw [hc, mul_inv_cancel_left]

lemma decompA_uniq (hfA : Function.Injective fA) (q : A ⧸ fA.range) (c : C) :
    decompA fA hfA (repA fA q * fA c) = (q, c) := by
  have hq : (decompA fA hfA (repA fA q * fA c)).1 = q := by
    change (QuotientGroup.mk (repA fA q * fA c) : A ⧸ fA.range) = q
    conv_rhs => rw [← mk_repA fA q]
    rw [QuotientGroup.eq]
    exact ⟨c⁻¹, by simp [mul_assoc]⟩
  have hspec := decompA_spec fA hfA (repA fA q * fA c)
  rw [hq] at hspec
  have hc : (decompA fA hfA (repA fA q * fA c)).2 = c :=
    hfA (mul_left_cancel hspec)
  exact Prod.ext hq hc

lemma decompA_fA (hfA : Function.Injective fA) (c : C) :
    decompA fA hfA (fA c) = (oneQA fA, c) := by
  have h := decompA_uniq fA hfA (oneQA fA) c
  rwa [repA_one, one_mul] at h

noncomputable def decompB (_hfB : Function.Injective fB) (b : B) : (B ⧸ fB.range) × C :=
  let q : B ⧸ fB.range := QuotientGroup.mk b
  have hmem : (repB fB q)⁻¹ * b ∈ fB.range := by
    rw [← QuotientGroup.eq]
    exact mk_repB fB q
  (q, Classical.choose hmem)

lemma decompB_spec (hfB : Function.Injective fB) (b : B) :
    repB fB (decompB fB hfB b).1 * fB (decompB fB hfB b).2 = b := by
  dsimp only [decompB]
  have hmem : (repB fB (QuotientGroup.mk b : B ⧸ fB.range))⁻¹ * b ∈ fB.range := by
    rw [← QuotientGroup.eq]
    exact mk_repB fB (QuotientGroup.mk b)
  have hc : fB (Classical.choose hmem) = (repB fB (QuotientGroup.mk b : B ⧸ fB.range))⁻¹ * b :=
    Classical.choose_spec hmem
  rw [hc, mul_inv_cancel_left]

lemma decompB_uniq (hfB : Function.Injective fB) (q : B ⧸ fB.range) (c : C) :
    decompB fB hfB (repB fB q * fB c) = (q, c) := by
  have hq : (decompB fB hfB (repB fB q * fB c)).1 = q := by
    change (QuotientGroup.mk (repB fB q * fB c) : B ⧸ fB.range) = q
    conv_rhs => rw [← mk_repB fB q]
    rw [QuotientGroup.eq]
    exact ⟨c⁻¹, by simp [mul_assoc]⟩
  have hspec := decompB_spec fB hfB (repB fB q * fB c)
  rw [hq] at hspec
  have hc : (decompB fB hfB (repB fB q * fB c)).2 = c :=
    hfB (mul_left_cancel hspec)
  exact Prod.ext hq hc

lemma decompB_fB (hfB : Function.Injective fB) (c : C) :
    decompB fB hfB (fB c) = (oneQB fB, c) := by
  have h := decompB_uniq fB hfB (oneQB fB) c
  rwa [repB_one, one_mul] at h

/-! ### Alternating reduced words (stored right-to-left) -/

inductive WordNotA (QA : Type uA) (QB : Type uB) : Type (max uA uB)
  | nil : WordNotA QA QB
  | ofB (b : QB) : WordNotA QA QB
  | consBA (b : QB) (a : QA) (rest : WordNotA QA QB) : WordNotA QA QB

abbrev WordNotB (QA : Type uA) (QB : Type uB) : Type (max uA uB) :=
  Option (QA × WordNotA QA QB)

inductive RWord (QA : Type uA) (QB : Type uB) : Type (max uA uB)
  | nil : RWord QA QB
  | endA (a : QA) (rest : WordNotA QA QB) : RWord QA QB
  | endB (b : QB) (rest : WordNotB QA QB) : RWord QA QB

def mkNotA {QA : Type uA} {QB : Type uB} (b : QB) : WordNotB QA QB → WordNotA QA QB
  | none => WordNotA.ofB b
  | some (a, r) => WordNotA.consBA b a r

lemma mkNotA_injective {QA : Type uA} {QB : Type uB} :
    Function.Injective (fun p : QB × WordNotB QA QB => mkNotA p.1 p.2) := by
  rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h
  cases r₁ with
  | none =>
    cases r₂ with
    | none =>
      simp only [mkNotA, WordNotA.ofB.injEq] at h
      exact Prod.ext h rfl
    | some p => simp [mkNotA] at h
  | some p₁ =>
    cases r₂ with
    | none => simp [mkNotA] at h
    | some p₂ =>
      simp only [mkNotA, WordNotA.consBA.injEq] at h
      rcases p₁ with ⟨a₁, s₁⟩
      rcases p₂ with ⟨a₂, s₂⟩
      rcases h with ⟨hb, ha, hs⟩
      subst hb; subst ha; subst hs; rfl

def stripA {QA : Type uA} {QB : Type uB} : RWord QA QB → WordNotA QA QB
  | RWord.nil => WordNotA.nil
  | RWord.endA _ r => r
  | RWord.endB b r => mkNotA b r

def stripB {QA : Type uA} {QB : Type uB} : RWord QA QB → WordNotB QA QB
  | RWord.nil => none
  | RWord.endA a r => some (a, r)
  | RWord.endB _ r => r

def ofNotA {QA : Type uA} {QB : Type uB} : WordNotA QA QB → RWord QA QB
  | WordNotA.nil => RWord.nil
  | WordNotA.ofB b => RWord.endB b none
  | WordNotA.consBA b a r => RWord.endB b (some (a, r))

def ofNotB {QA : Type uA} {QB : Type uB} : WordNotB QA QB → RWord QA QB
  | none => RWord.nil
  | some (a, r) => RWord.endA a r

@[simp]
lemma stripA_ofNotA {QA : Type uA} {QB : Type uB} (r : WordNotA QA QB) :
    stripA (ofNotA r) = r := by
  cases r <;> rfl

@[simp]
lemma stripB_ofNotB {QA : Type uA} {QB : Type uB} (r : WordNotB QA QB) :
    stripB (ofNotB r) = r := by
  cases r with
  | none => rfl
  | some p => rcases p with ⟨a, r⟩; rfl

def depthA {QA : Type uA} {QB : Type uB} : WordNotA QA QB → ℕ
  | WordNotA.nil => 0
  | WordNotA.ofB _ => 2
  | WordNotA.consBA _ _ r => depthA r + 2

def depthB {QA : Type uA} {QB : Type uB} : WordNotB QA QB → ℕ
  | none => 1
  | some (_, r) => depthA r + 1

def vdepth {QA : Type uA} {QB : Type uB} : WordNotA QA QB ⊕ WordNotB QA QB → ℕ
  | Sum.inl r => depthA r
  | Sum.inr r => depthB r

def edgeChild {QA : Type uA} {QB : Type uB} : RWord QA QB → WordNotA QA QB ⊕ WordNotB QA QB
  | RWord.nil => Sum.inr none
  | RWord.endA a r => Sum.inr (some (a, r))
  | RWord.endB b r => Sum.inl (mkNotA b r)

def edgeParent {QA : Type uA} {QB : Type uB} : RWord QA QB → WordNotA QA QB ⊕ WordNotB QA QB
  | RWord.nil => Sum.inl WordNotA.nil
  | RWord.endA _ r => Sum.inl r
  | RWord.endB _ r => Sum.inr r

lemma edgeChild_injective {QA : Type uA} {QB : Type uB} :
    Function.Injective (@edgeChild QA QB) := by
  intro w₁ w₂ h
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | endA _ _ => simp [edgeChild] at h
    | endB _ _ => simp [edgeChild] at h
  | endA a₁ r₁ =>
    cases w₂ with
    | nil => simp [edgeChild] at h
    | endA a₂ r₂ =>
      simp only [edgeChild, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | endB _ _ => simp [edgeChild] at h
  | endB b₁ r₁ =>
    cases w₂ with
    | nil => simp [edgeChild] at h
    | endA _ _ => simp [edgeChild] at h
    | endB b₂ r₂ =>
      simp only [edgeChild, Sum.inl.injEq] at h
      have hp := mkNotA_injective (a₁ := (b₁, r₁)) (a₂ := (b₂, r₂)) h
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl

lemma vdepth_edgeChild_eq {QA : Type uA} {QB : Type uB} (w : RWord QA QB) :
    vdepth (edgeChild w) = vdepth (edgeParent w) + 1 := by
  cases w with
  | nil => rfl
  | endA a r => rfl
  | endB b r =>
    cases r with
    | none => rfl
    | some p => rcases p with ⟨a, r⟩; rfl

lemma edge_endpoints_eq {QA : Type uA} {QB : Type uB} (w : RWord QA QB) :
    (edgeChild w = Sum.inr (stripB w) ∧ edgeParent w = Sum.inl (stripA w)) ∨
    (edgeChild w = Sum.inl (stripA w) ∧ edgeParent w = Sum.inr (stripB w)) := by
  cases w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | endA a r => exact Or.inl ⟨rfl, rfl⟩
  | endB b r => exact Or.inr ⟨rfl, rfl⟩

/-! ### Van der Waerden right action on `RWord QA QB × C` -/

abbrev QA := { q : A ⧸ fA.range // q ≠ oneQA fA }
abbrev QB := { q : B ⧸ fB.range // q ≠ oneQB fB }

noncomputable def equivA (hfA : Function.Injective fA) :
    RWord (QA fA) (QB fB) × C ≃ WordNotA (QA fA) (QB fB) × A where
  toFun
    | (RWord.endA q r, c) => (r, repA fA q.1 * fA c)
    | (RWord.nil, c) => (WordNotA.nil, fA c)
    | (RWord.endB b r, c) => (mkNotA b r, fA c)
  invFun p := by
    classical
    let d := decompA fA hfA p.2
    exact if h : d.1 = oneQA fA then (ofNotA p.1, d.2) else (RWord.endA ⟨d.1, h⟩ p.1, d.2)
  left_inv := by
    classical
    rintro ⟨w, c⟩
    cases w with
    | nil =>
      simp only [decompA_fA, ↓reduceDIte, ofNotA]
    | endA q r =>
      simp only [decompA_uniq, q.2, ↓reduceDIte]
    | endB b r =>
      simp only [decompA_fA, ↓reduceDIte]
      cases r with
      | none => rfl
      | some p => rcases p with ⟨a, s⟩; rfl
  right_inv := by
    classical
    rintro ⟨r, a⟩
    dsimp only
    have hspec := decompA_spec fA hfA a
    split_ifs with h
    · cases r with
      | nil =>
        simp only [ofNotA, Prod.mk.injEq, true_and]
        rw [h, repA_one, one_mul] at hspec
        exact hspec
      | ofB b =>
        simp only [ofNotA, mkNotA, Prod.mk.injEq, true_and]
        rw [h, repA_one, one_mul] at hspec
        exact hspec
      | consBA b a' s =>
        simp only [ofNotA, mkNotA, Prod.mk.injEq, true_and]
        rw [h, repA_one, one_mul] at hspec
        exact hspec
    · exact Prod.ext rfl hspec

noncomputable def equivB (hfB : Function.Injective fB) :
    RWord (QA fA) (QB fB) × C ≃ WordNotB (QA fA) (QB fB) × B where
  toFun
    | (RWord.endB q r, c) => (r, repB fB q.1 * fB c)
    | (RWord.nil, c) => (none, fB c)
    | (RWord.endA a r, c) => (some (a, r), fB c)
  invFun p := by
    classical
    let d := decompB fB hfB p.2
    exact if h : d.1 = oneQB fB then (ofNotB p.1, d.2) else (RWord.endB ⟨d.1, h⟩ p.1, d.2)
  left_inv := by
    classical
    rintro ⟨w, c⟩
    cases w with
    | nil =>
      simp only [decompB_fB, ↓reduceDIte, ofNotB]
    | endA a r =>
      simp only [decompB_fB, ↓reduceDIte, ofNotB]
    | endB q r =>
      simp only [decompB_uniq, q.2, ↓reduceDIte]
  right_inv := by
    classical
    rintro ⟨r, b⟩
    dsimp only
    have hspec := decompB_spec fB hfB b
    split_ifs with h
    · cases r with
      | none =>
        simp only [ofNotB, Prod.mk.injEq, true_and]
        rw [h, repB_one, one_mul] at hspec
        exact hspec
      | some p =>
        rcases p with ⟨a, s⟩
        simp only [ofNotB, Prod.mk.injEq, true_and]
        rw [h, repB_one, one_mul] at hspec
        exact hspec
    · exact Prod.ext rfl hspec

noncomputable def actA (hfA : Function.Injective fA) (a : A) :
    Equiv.Perm (RWord (QA fA) (QB fB) × C) :=
  ((equivA fA fB hfA).trans ((Equiv.refl _).prodCongr (Equiv.mulRight a))).trans
    (equivA fA fB hfA).symm

noncomputable def actB (hfB : Function.Injective fB) (b : B) :
    Equiv.Perm (RWord (QA fA) (QB fB) × C) :=
  ((equivB fA fB hfB).trans ((Equiv.refl _).prodCongr (Equiv.mulRight b))).trans
    (equivB fA fB hfB).symm

noncomputable def actAHom (hfA : Function.Injective fA) :
    A →* (Equiv.Perm (RWord (QA fA) (QB fB) × C))ᵐᵒᵖ where
  toFun a := MulOpposite.op (actA fA fB hfA a)
  map_one' := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change actA fA fB hfA 1 x = x
    simp [actA]
  map_mul' a₁ a₂ := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change actA fA fB hfA (a₁ * a₂) x = actA fA fB hfA a₂ (actA fA fB hfA a₁ x)
    simp only [actA, Equiv.trans_apply, Equiv.apply_symm_apply]
    congr 1
    exact Prod.ext rfl (mul_assoc _ _ _).symm

noncomputable def actBHom (hfB : Function.Injective fB) :
    B →* (Equiv.Perm (RWord (QA fA) (QB fB) × C))ᵐᵒᵖ where
  toFun b := MulOpposite.op (actB fA fB hfB b)
  map_one' := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change actB fA fB hfB 1 x = x
    simp [actB]
  map_mul' b₁ b₂ := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change actB fA fB hfB (b₁ * b₂) x = actB fA fB hfB b₂ (actB fA fB hfB b₁ x)
    simp only [actB, Equiv.trans_apply, Equiv.apply_symm_apply]
    congr 1
    exact Prod.ext rfl (mul_assoc _ _ _).symm

lemma actA_fA (hfA : Function.Injective fA) (c₀ : C) (x : RWord (QA fA) (QB fB) × C) :
    actA fA fB hfA (fA c₀) x = (x.1, x.2 * c₀) := by
  classical
  rcases x with ⟨w, c⟩
  cases w with
  | nil =>
    simp [actA, equivA, ← map_mul, decompA_fA, ofNotA]
  | endA q r =>
    simp [actA, equivA, mul_assoc, ← map_mul, decompA_uniq, q.2]
  | endB b r =>
    change (equivA fA fB hfA).symm (mkNotA b r, fA c * fA c₀) = (RWord.endB b r, c * c₀)
    rw [← map_mul]
    simp only [equivA, Equiv.coe_fn_symm_mk, decompA_fA, ↓reduceDIte]
    cases r with
    | none => rfl
    | some p => rcases p with ⟨a, s⟩; rfl

lemma actB_fB (hfB : Function.Injective fB) (c₀ : C) (x : RWord (QA fA) (QB fB) × C) :
    actB fA fB hfB (fB c₀) x = (x.1, x.2 * c₀) := by
  classical
  rcases x with ⟨w, c⟩
  cases w with
  | nil =>
    simp [actB, equivB, ← map_mul, decompB_fB, ofNotB]
  | endA a r =>
    simp [actB, equivB, ← map_mul, decompB_fB, ofNotB]
  | endB q r =>
    simp [actB, equivB, mul_assoc, ← map_mul, decompB_uniq, q.2]

noncomputable def rho (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    AFP fA fB →* (Equiv.Perm (RWord (QA fA) (QB fB) × C))ᵐᵒᵖ :=
  liftAFP fA fB (actAHom fA fB hfA) (actBHom fA fB hfB) fun c => by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change actA fA fB hfA (fA c) x = actB fA fB hfB (fB c) x
    rw [actA_fA, actB_fB]

noncomputable def toNF (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) : RWord (QA fA) (QB fB) × C :=
  (rho fA fB hfA hfB g).unop (RWord.nil, 1)

lemma toNF_mul (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g₁ g₂ : AFP fA fB) :
    toNF fA fB hfA hfB (g₁ * g₂) = (rho fA fB hfA hfB g₂).unop (toNF fA fB hfA hfB g₁) := by
  simp [toNF, map_mul]

lemma toNF_mul_iA (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) (a : A) :
    toNF fA fB hfA hfB (g * iA fA fB a) = actA fA fB hfA a (toNF fA fB hfA hfB g) := by
  rw [toNF_mul, rho, liftAFP_iA]; rfl

lemma toNF_mul_iB (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) (b : B) :
    toNF fA fB hfA hfB (g * iB fA fB b) = actB fA fB hfB b (toNF fA fB hfA hfB g) := by
  rw [toNF_mul, rho, liftAFP_iB]; rfl

lemma toNF_mul_iC (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) (c : C) :
    toNF fA fB hfA hfB (g * iC fA fB c) =
      ((toNF fA fB hfA hfB g).1, (toNF fA fB hfA hfB g).2 * c) := by
  rw [iC_apply_A, toNF_mul_iA, actA_fA]

noncomputable def evalNotA : WordNotA (QA fA) (QB fB) → AFP fA fB
  | WordNotA.nil => 1
  | WordNotA.ofB b => iB fA fB (repB fB b.1)
  | WordNotA.consBA b a r => evalNotA r * iA fA fB (repA fA a.1) * iB fA fB (repB fB b.1)

noncomputable def evalNotB : WordNotB (QA fA) (QB fB) → AFP fA fB
  | none => 1
  | some (a, r) => evalNotA fA fB r * iA fA fB (repA fA a.1)

noncomputable def evalWord : RWord (QA fA) (QB fB) → AFP fA fB
  | RWord.nil => 1
  | RWord.endA a r => evalNotA fA fB r * iA fA fB (repA fA a.1)
  | RWord.endB b r => evalNotB fA fB r * iB fA fB (repB fB b.1)

lemma evalWord_ofNotA (r : WordNotA (QA fA) (QB fB)) :
    evalWord fA fB (ofNotA r) = evalNotA fA fB r := by
  cases r with
  | nil => rfl
  | ofB b => simp [ofNotA, evalWord, evalNotB, evalNotA]
  | consBA b a r => rfl

lemma evalWord_ofNotB (r : WordNotB (QA fA) (QB fB)) :
    evalWord fA fB (ofNotB r) = evalNotB fA fB r := by
  cases r with
  | none => rfl
  | some p => rcases p with ⟨a, r⟩; rfl

noncomputable def ofNF (x : RWord (QA fA) (QB fB) × C) : AFP fA fB :=
  evalWord fA fB x.1 * iC fA fB x.2

lemma ofNF_actA (hfA : Function.Injective fA) (a : A) (x : RWord (QA fA) (QB fB) × C) :
    ofNF fA fB (actA fA fB hfA a x) = ofNF fA fB x * iA fA fB a := by
  classical
  rcases x with ⟨w, c⟩
  have hstep : ∀ (r : WordNotA (QA fA) (QB fB)) (a₀ : A),
      ofNF fA fB ((equivA fA fB hfA).symm (r, a₀)) = evalNotA fA fB r * iA fA fB a₀ := by
    intro r a₀
    dsimp only [equivA, Equiv.coe_fn_symm_mk]
    have hspec := decompA_spec fA hfA a₀
    split_ifs with h
    · rw [h, repA_one, one_mul] at hspec
      simp only [ofNF, evalWord_ofNotA, iC_apply_A, hspec]
    · simp only [ofNF, evalWord, iC_apply_A, mul_assoc, ← map_mul, hspec]
  cases w with
  | nil =>
    change ofNF fA fB ((equivA fA fB hfA).symm (WordNotA.nil, fA c * a)) =
      evalWord fA fB RWord.nil * iC fA fB c * iA fA fB a
    rw [hstep, evalNotA, evalWord, iC_apply_A, map_mul, one_mul, one_mul]
  | endA q r =>
    change ofNF fA fB ((equivA fA fB hfA).symm (r, repA fA q.1 * fA c * a)) =
      evalNotA fA fB r * iA fA fB (repA fA q.1) * iC fA fB c * iA fA fB a
    rw [hstep, iC_apply_A, map_mul, map_mul]
    group
  | endB b r =>
    change ofNF fA fB ((equivA fA fB hfA).symm (mkNotA b r, fA c * a)) =
      evalNotB fA fB r * iB fA fB (repB fB b.1) * iC fA fB c * iA fA fB a
    rw [hstep, iC_apply_A, map_mul, mul_assoc]
    cases r with
    | none => simp [mkNotA, evalNotA, evalNotB]
    | some p => rcases p with ⟨a', s⟩; rfl

lemma ofNF_actB (hfB : Function.Injective fB) (b : B) (x : RWord (QA fA) (QB fB) × C) :
    ofNF fA fB (actB fA fB hfB b x) = ofNF fA fB x * iB fA fB b := by
  classical
  rcases x with ⟨w, c⟩
  have hstep : ∀ (r : WordNotB (QA fA) (QB fB)) (b₀ : B),
      ofNF fA fB ((equivB fA fB hfB).symm (r, b₀)) = evalNotB fA fB r * iB fA fB b₀ := by
    intro r b₀
    dsimp only [equivB, Equiv.coe_fn_symm_mk]
    have hspec := decompB_spec fB hfB b₀
    split_ifs with h
    · rw [h, repB_one, one_mul] at hspec
      simp only [ofNF, evalWord_ofNotB, iC_apply_B, hspec]
    · simp only [ofNF, evalWord, iC_apply_B, mul_assoc, ← map_mul, hspec]
  cases w with
  | nil =>
    change ofNF fA fB ((equivB fA fB hfB).symm (none, fB c * b)) =
      evalWord fA fB RWord.nil * iC fA fB c * iB fA fB b
    rw [hstep, evalNotB, evalWord, iC_apply_B, map_mul, one_mul, one_mul]
  | endA a r =>
    change ofNF fA fB ((equivB fA fB hfB).symm (some (a, r), fB c * b)) =
      evalNotA fA fB r * iA fA fB (repA fA a.1) * iC fA fB c * iB fA fB b
    rw [hstep, evalNotB, iC_apply_B, map_mul]
    group
  | endB q r =>
    change ofNF fA fB ((equivB fA fB hfB).symm (r, repB fB q.1 * fB c * b)) =
      evalNotB fA fB r * iB fA fB (repB fB q.1) * iC fA fB c * iB fA fB b
    rw [hstep, iC_apply_B, map_mul, map_mul]
    group

lemma ofNF_toNF (hfA : Function.Injective fA) (hfB : Function.Injective fB) (g : AFP fA fB) :
    ofNF fA fB (toNF fA fB hfA hfB g) = g := by
  refine afp_induction fA fB (p := fun x => ofNF fA fB (toNF fA fB hfA hfB x) = x) ?_ ?_ ?_ g
  · simp [toNF, ofNF, evalWord]
  · intro x a hx
    rw [toNF_mul_iA, ofNF_actA, hx]
  · intro x b hx
    rw [toNF_mul_iB, ofNF_actB, hx]

lemma toNF_evalNotA (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (r : WordNotA (QA fA) (QB fB)) :
    toNF fA fB hfA hfB (evalNotA fA fB r) = (ofNotA r, 1) := by
  classical
  induction r with
  | nil => simp [evalNotA, toNF, ofNotA]
  | ofB b =>
    rw [evalNotA]
    have h1 : (1 : AFP fA fB) * iB fA fB (repB fB b.1) = iB fA fB (repB fB b.1) := one_mul _
    rw [← h1, toNF_mul_iB]
    have h0 : toNF fA fB hfA hfB 1 = (RWord.nil, 1) := by simp [toNF]
    rw [h0]
    change (equivB fA fB hfB).symm (none, fB 1 * repB fB b.1) = (RWord.endB b none, 1)
    have hdb : decompB fB hfB (repB fB b.1) = (b.1, 1) := by
      have h := decompB_uniq fB hfB b.1 1
      simpa using h
    simp [equivB, hdb, b.2]
  | consBA b a r ih =>
    rw [evalNotA, toNF_mul_iB, toNF_mul_iA, ih]
    have hda : decompA fA hfA (repA fA a.1) = (a.1, 1) := by
      have h := decompA_uniq fA hfA a.1 1
      simpa using h
    have hdb : decompB fB hfB (repB fB b.1) = (b.1, 1) := by
      have h := decompB_uniq fB hfB b.1 1
      simpa using h
    have hstepA : actA fA fB hfA (repA fA a.1) (ofNotA r, 1) = (RWord.endA a r, 1) := by
      cases r with
      | nil => simp [actA, equivA, ofNotA, hda, a.2]
      | ofB b' => simp [actA, equivA, ofNotA, mkNotA, hda, a.2]
      | consBA b' a' s => simp [actA, equivA, ofNotA, mkNotA, hda, a.2]
    rw [hstepA]
    change (equivB fA fB hfB).symm (some (a, r), fB 1 * repB fB b.1) =
      (RWord.endB b (some (a, r)), 1)
    simp [equivB, hdb, b.2]

lemma toNF_ofNF (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (x : RWord (QA fA) (QB fB) × C) :
    toNF fA fB hfA hfB (ofNF fA fB x) = x := by
  classical
  rcases x with ⟨w, c⟩
  rw [ofNF, toNF_mul_iC]
  have hw : toNF fA fB hfA hfB (evalWord fA fB w) = (w, 1) := by
    cases w with
    | nil => simp [evalWord, toNF]
    | endA a r =>
      rw [evalWord, toNF_mul_iA, toNF_evalNotA]
      have hda : decompA fA hfA (repA fA a.1) = (a.1, 1) := by
        have h := decompA_uniq fA hfA a.1 1
        simpa using h
      cases r with
      | nil => simp [actA, equivA, ofNotA, hda, a.2]
      | ofB b' => simp [actA, equivA, ofNotA, mkNotA, hda, a.2]
      | consBA b' a' s => simp [actA, equivA, ofNotA, mkNotA, hda, a.2]
    | endB b r =>
      rw [evalWord, toNF_mul_iB]
      have hdb : decompB fB hfB (repB fB b.1) = (b.1, 1) := by
        have h := decompB_uniq fB hfB b.1 1
        simpa using h
      cases r with
      | none =>
        have h0 : toNF fA fB hfA hfB (evalNotB fA fB none) = (RWord.nil, 1) := by
          simp [evalNotB, toNF]
        rw [h0]
        change (equivB fA fB hfB).symm (none, fB 1 * repB fB b.1) = (RWord.endB b none, 1)
        simp [equivB, hdb, b.2]
      | some p =>
        rcases p with ⟨a, s⟩
        have h1 : toNF fA fB hfA hfB (evalNotB fA fB (some (a, s))) = (RWord.endA a s, 1) := by
          rw [evalNotB, toNF_mul_iA, toNF_evalNotA]
          have hda : decompA fA hfA (repA fA a.1) = (a.1, 1) := by
            have h := decompA_uniq fA hfA a.1 1
            simpa using h
          cases s with
          | nil => simp [actA, equivA, ofNotA, hda, a.2]
          | ofB b' => simp [actA, equivA, ofNotA, mkNotA, hda, a.2]
          | consBA b' a' s' => simp [actA, equivA, ofNotA, mkNotA, hda, a.2]
        rw [h1]
        change (equivB fA fB hfB).symm (some (a, s), fB 1 * repB fB b.1) =
          (RWord.endB b (some (a, s)), 1)
        simp [equivB, hdb, b.2]
  rw [hw, one_mul]

noncomputable def nfEquiv (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    AFP fA fB ≃ RWord (QA fA) (QB fB) × C where
  toFun := toNF fA fB hfA hfB
  invFun := ofNF fA fB
  left_inv := ofNF_toNF fA fB hfA hfB
  right_inv := toNF_ofNF fA fB hfA hfB

/-! ### Injectivity of `iA`, `iB`, `iC`, intersection `A ∩ B = C`, and coset equivalences -/

lemma toNF_iA (hfA : Function.Injective fA) (hfB : Function.Injective fB) (a : A) :
    toNF fA fB hfA hfB (iA fA fB a) = (equivA fA fB hfA).symm (WordNotA.nil, a) := by
  have h := toNF_mul_iA fA fB hfA hfB 1 a
  have h1 : toNF fA fB hfA hfB 1 = (RWord.nil, 1) := by simp [toNF]
  rw [one_mul, h1] at h
  rw [h]
  change (equivA fA fB hfA).symm (WordNotA.nil, fA 1 * a) = _
  simp

lemma toNF_iB (hfA : Function.Injective fA) (hfB : Function.Injective fB) (b : B) :
    toNF fA fB hfA hfB (iB fA fB b) = (equivB fA fB hfB).symm (none, b) := by
  have h := toNF_mul_iB fA fB hfA hfB 1 b
  have h1 : toNF fA fB hfA hfB 1 = (RWord.nil, 1) := by simp [toNF]
  rw [one_mul, h1] at h
  rw [h]
  change (equivB fA fB hfB).symm (none, fB 1 * b) = _
  simp

lemma iA_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    Function.Injective (iA fA fB) := by
  intro a₁ a₂ h
  have hnf := congrArg (toNF fA fB hfA hfB) h
  rw [toNF_iA, toNF_iA] at hnf
  have hp := (equivA fA fB hfA).symm.injective hnf
  exact (Prod.mk.inj hp).2

lemma iB_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    Function.Injective (iB fA fB) := by
  intro b₁ b₂ h
  have hnf := congrArg (toNF fA fB hfA hfB) h
  rw [toNF_iB, toNF_iB] at hnf
  have hp := (equivB fA fB hfB).symm.injective hnf
  exact (Prod.mk.inj hp).2

lemma iC_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    Function.Injective (iC fA fB) :=
  (iA_injective fA fB hfA hfB).comp hfA

lemma iA_range_inter_iB_range (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    (iA fA fB).range ⊓ (iB fA fB).range = (iC fA fB).range := by
  classical
  apply le_antisymm
  · rintro g ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have hnf : toNF fA fB hfA hfB (iA fA fB a) = toNF fA fB hfA hfB (iB fA fB b) :=
      congrArg (toNF fA fB hfA hfB) hb.symm
    rw [toNF_iA, toNF_iB] at hnf
    dsimp only [equivA, equivB, Equiv.coe_fn_symm_mk] at hnf
    split_ifs at hnf with h1 h2
    · have hspec := decompA_spec fA hfA a
      rw [h1, repA_one, one_mul] at hspec
      exact ⟨(decompA fA hfA a).2, by rw [iC_apply_A, hspec]⟩
    · simp [ofNotA] at hnf
    · simp [ofNotB] at hnf
    · simp at hnf
  · exact le_inf (iC_range_le_iA_range fA fB) (iC_range_le_iB_range fA fB)

lemma stripA_actA (hfA : Function.Injective fA) (a : A) (x : RWord (QA fA) (QB fB) × C) :
    stripA (actA fA fB hfA a x).1 = stripA x.1 := by
  classical
  have h1 : ∀ (r : WordNotA (QA fA) (QB fB)) (a₀ : A),
      stripA ((equivA fA fB hfA).symm (r, a₀)).1 = r := by
    intro r a₀
    dsimp only [equivA, Equiv.coe_fn_symm_mk]
    split_ifs
    · exact stripA_ofNotA r
    · rfl
  rcases x with ⟨w, c⟩
  cases w with
  | nil => exact h1 WordNotA.nil (fA c * a)
  | endA q r => exact h1 r (repA fA q.1 * fA c * a)
  | endB b r => exact h1 (mkNotA b r) (fA c * a)

lemma stripB_actB (hfB : Function.Injective fB) (b : B) (x : RWord (QA fA) (QB fB) × C) :
    stripB (actB fA fB hfB b x).1 = stripB x.1 := by
  classical
  have h1 : ∀ (r : WordNotB (QA fA) (QB fB)) (b₀ : B),
      stripB ((equivB fA fB hfB).symm (r, b₀)).1 = r := by
    intro r b₀
    dsimp only [equivB, Equiv.coe_fn_symm_mk]
    split_ifs
    · exact stripB_ofNotB r
    · rfl
  rcases x with ⟨w, c⟩
  cases w with
  | nil => exact h1 none (fB c * b)
  | endA a r => exact h1 (some (a, r)) (fB c * b)
  | endB q r => exact h1 r (repB fB q.1 * fB c * b)

lemma toNF_fst_eq_iff (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g₁ g₂ : AFP fA fB) :
    (toNF fA fB hfA hfB g₁).1 = (toNF fA fB hfA hfB g₂).1 ↔
      (QuotientGroup.mk g₁ : AFP fA fB ⧸ (iC fA fB).range) = QuotientGroup.mk g₂ := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨(toNF fA fB hfA hfB g₁).2⁻¹ * (toNF fA fB hfA hfB g₂).2, ?_⟩
    have hmul : g₁ * iC fA fB ((toNF fA fB hfA hfB g₁).2⁻¹ * (toNF fA fB hfA hfB g₂).2) = g₂ := by
      apply (nfEquiv fA fB hfA hfB).injective
      change toNF fA fB hfA hfB _ = toNF fA fB hfA hfB g₂
      rw [toNF_mul_iC]
      exact Prod.ext h (mul_inv_cancel_left _ _)
    exact eq_inv_mul_of_mul_eq hmul
  · rintro ⟨c, hc⟩
    have hg : g₂ = g₁ * iC fA fB c := eq_mul_of_inv_mul_eq hc.symm
    rw [hg, toNF_mul_iC]

lemma stripA_toNF_eq_iff (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g₁ g₂ : AFP fA fB) :
    stripA (toNF fA fB hfA hfB g₁).1 = stripA (toNF fA fB hfA hfB g₂).1 ↔
      (QuotientGroup.mk g₁ : AFP fA fB ⧸ (iA fA fB).range) = QuotientGroup.mk g₂ := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    have hfst : (equivA fA fB hfA (toNF fA fB hfA hfB g₁)).1 =
        (equivA fA fB hfA (toNF fA fB hfA hfB g₂)).1 := by
      have hf : ∀ x : RWord (QA fA) (QB fB) × C, (equivA fA fB hfA x).1 = stripA x.1 := by
        rintro ⟨w, c⟩; cases w <;> rfl
      rw [hf, hf, h]
    let a₁ := (equivA fA fB hfA (toNF fA fB hfA hfB g₁)).2
    let a₂ := (equivA fA fB hfA (toNF fA fB hfA hfB g₂)).2
    refine ⟨a₁⁻¹ * a₂, ?_⟩
    have hmul : g₁ * iA fA fB (a₁⁻¹ * a₂) = g₂ := by
      apply (nfEquiv fA fB hfA hfB).injective
      change toNF fA fB hfA hfB _ = toNF fA fB hfA hfB g₂
      rw [toNF_mul_iA]
      apply (equivA fA fB hfA).injective
      simp only [actA, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact Prod.ext hfst (mul_inv_cancel_left a₁ a₂)
    exact eq_inv_mul_of_mul_eq hmul
  · rintro ⟨a, ha⟩
    have hg : g₂ = g₁ * iA fA fB a := eq_mul_of_inv_mul_eq ha.symm
    rw [hg, toNF_mul_iA, stripA_actA]

lemma stripB_toNF_eq_iff (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g₁ g₂ : AFP fA fB) :
    stripB (toNF fA fB hfA hfB g₁).1 = stripB (toNF fA fB hfA hfB g₂).1 ↔
      (QuotientGroup.mk g₁ : AFP fA fB ⧸ (iB fA fB).range) = QuotientGroup.mk g₂ := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    have hfst : (equivB fA fB hfB (toNF fA fB hfA hfB g₁)).1 =
        (equivB fA fB hfB (toNF fA fB hfA hfB g₂)).1 := by
      have hf : ∀ x : RWord (QA fA) (QB fB) × C, (equivB fA fB hfB x).1 = stripB x.1 := by
        rintro ⟨w, c⟩; cases w <;> rfl
      rw [hf, hf, h]
    let b₁ := (equivB fA fB hfB (toNF fA fB hfA hfB g₁)).2
    let b₂ := (equivB fA fB hfB (toNF fA fB hfA hfB g₂)).2
    refine ⟨b₁⁻¹ * b₂, ?_⟩
    have hmul : g₁ * iB fA fB (b₁⁻¹ * b₂) = g₂ := by
      apply (nfEquiv fA fB hfA hfB).injective
      change toNF fA fB hfA hfB _ = toNF fA fB hfA hfB g₂
      rw [toNF_mul_iB]
      apply (equivB fA fB hfB).injective
      simp only [actB, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact Prod.ext hfst (mul_inv_cancel_left b₁ b₂)
    exact eq_inv_mul_of_mul_eq hmul
  · rintro ⟨b, hb⟩
    have hg : g₂ = g₁ * iB fA fB b := eq_mul_of_inv_mul_eq hb.symm
    rw [hg, toNF_mul_iB, stripB_actB]

noncomputable def cosetCEquiv (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    (AFP fA fB ⧸ (iC fA fB).range) ≃ RWord (QA fA) (QB fB) where
  toFun := Quotient.lift (fun g => (toNF fA fB hfA hfB g).1) fun g₁ g₂ h =>
    (toNF_fst_eq_iff fA fB hfA hfB g₁ g₂).2 (Quotient.sound h)
  invFun w := QuotientGroup.mk (evalWord fA fB w)
  left_inv q := by
    refine Quotient.inductionOn q fun g => ?_
    change (QuotientGroup.mk (evalWord fA fB (toNF fA fB hfA hfB g).1) :
      AFP fA fB ⧸ (iC fA fB).range) = QuotientGroup.mk g
    rw [← toNF_fst_eq_iff fA fB hfA hfB]
    have h := toNF_ofNF fA fB hfA hfB ((toNF fA fB hfA hfB g).1, 1)
    rw [ofNF, map_one, mul_one] at h
    rw [h]
  right_inv w := by
    change (toNF fA fB hfA hfB (evalWord fA fB w)).1 = w
    have h := toNF_ofNF fA fB hfA hfB (w, 1)
    rw [ofNF, map_one, mul_one] at h
    rw [h]

noncomputable def cosetAEquiv (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    (AFP fA fB ⧸ (iA fA fB).range) ≃ WordNotA (QA fA) (QB fB) where
  toFun := Quotient.lift (fun g => stripA (toNF fA fB hfA hfB g).1) fun g₁ g₂ h =>
    (stripA_toNF_eq_iff fA fB hfA hfB g₁ g₂).2 (Quotient.sound h)
  invFun r := QuotientGroup.mk (evalNotA fA fB r)
  left_inv q := by
    refine Quotient.inductionOn q fun g => ?_
    change (QuotientGroup.mk (evalNotA fA fB (stripA (toNF fA fB hfA hfB g).1)) :
      AFP fA fB ⧸ (iA fA fB).range) = QuotientGroup.mk g
    rw [← stripA_toNF_eq_iff fA fB hfA hfB, toNF_evalNotA, stripA_ofNotA]
  right_inv r := by
    change stripA (toNF fA fB hfA hfB (evalNotA fA fB r)).1 = r
    rw [toNF_evalNotA, stripA_ofNotA]

noncomputable def cosetBEquiv (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    (AFP fA fB ⧸ (iB fA fB).range) ≃ WordNotB (QA fA) (QB fB) where
  toFun := Quotient.lift (fun g => stripB (toNF fA fB hfA hfB g).1) fun g₁ g₂ h =>
    (stripB_toNF_eq_iff fA fB hfA hfB g₁ g₂).2 (Quotient.sound h)
  invFun r := QuotientGroup.mk (evalNotB fA fB r)
  left_inv q := by
    refine Quotient.inductionOn q fun g => ?_
    change (QuotientGroup.mk (evalNotB fA fB (stripB (toNF fA fB hfA hfB g).1)) :
      AFP fA fB ⧸ (iB fA fB).range) = QuotientGroup.mk g
    rw [← stripB_toNF_eq_iff fA fB hfA hfB]
    have h := toNF_ofNF fA fB hfA hfB (ofNotB (stripB (toNF fA fB hfA hfB g).1), 1)
    rw [ofNF, map_one, mul_one, evalWord_ofNotB] at h
    rw [h, stripB_ofNotB]
  right_inv r := by
    change stripB (toNF fA fB hfA hfB (evalNotB fA fB r)).1 = r
    have h := toNF_ofNF fA fB hfA hfB (ofNotB r, 1)
    rw [ofNF, map_one, mul_one, evalWord_ofNotB] at h
    rw [h, stripB_ofNotB]

/-! ### Bass-Serre tree, boundary injectivity, rooted paths, and 1-cocycle -/

abbrev EdgeT := AFP fA fB ⧸ (iC fA fB).range
abbrev VertT := (AFP fA fB ⧸ (iA fA fB).range) ⊕ (AFP fA fB ⧸ (iB fA fB).range)

noncomputable def edgeToA : EdgeT fA fB → AFP fA fB ⧸ (iA fA fB).range :=
  Quotient.lift (fun g : AFP fA fB => (QuotientGroup.mk g : AFP fA fB ⧸ (iA fA fB).range))
    fun g₁ g₂ h => by
      have h' : g₁⁻¹ * g₂ ∈ (iC fA fB).range := by
        simpa [QuotientGroup.leftRel_apply] using h
      rw [QuotientGroup.eq]
      exact iC_range_le_iA_range fA fB h'

noncomputable def edgeToB : EdgeT fA fB → AFP fA fB ⧸ (iB fA fB).range :=
  Quotient.lift (fun g : AFP fA fB => (QuotientGroup.mk g : AFP fA fB ⧸ (iB fA fB).range))
    fun g₁ g₂ h => by
      have h' : g₁⁻¹ * g₂ ∈ (iC fA fB).range := by
        simpa [QuotientGroup.leftRel_apply] using h
      rw [QuotientGroup.eq]
      exact iC_range_le_iB_range fA fB h'

lemma edgeToA_smul (g : AFP fA fB) (e : EdgeT fA fB) :
    edgeToA fA fB (g • e) = g • edgeToA fA fB e := by
  refine Quotient.inductionOn e fun x => rfl

lemma edgeToB_smul (g : AFP fA fB) (e : EdgeT fA fB) :
    edgeToB fA fB (g • e) = g • edgeToB fA fB e := by
  refine Quotient.inductionOn e fun x => rfl

lemma cosetAEquiv_edgeToA (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (e : EdgeT fA fB) :
    cosetAEquiv fA fB hfA hfB (edgeToA fA fB e) = stripA (cosetCEquiv fA fB hfA hfB e) := by
  refine Quotient.inductionOn e fun g => rfl

lemma cosetBEquiv_edgeToB (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (e : EdgeT fA fB) :
    cosetBEquiv fA fB hfA hfB (edgeToB fA fB e) = stripB (cosetCEquiv fA fB hfA hfB e) := by
  refine Quotient.inductionOn e fun g => rfl

noncomputable def vertEquiv (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    VertT fA fB ≃ WordNotA (QA fA) (QB fB) ⊕ WordNotB (QA fA) (QB fB) :=
  (cosetAEquiv fA fB hfA hfB).sumCongr (cosetBEquiv fA fB hfA hfB)

noncomputable def rootV : VertT fA fB :=
  Sum.inl (QuotientGroup.mk (1 : AFP fA fB) : AFP fA fB ⧸ (iA fA fB).range)

noncomputable def bdry : (EdgeT fA fB →₀ ℤ) →+ (VertT fA fB →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun e : EdgeT fA fB =>
    (Finsupp.single (Sum.inr (edgeToB fA fB e) : VertT fA fB) (1 : ℤ) -
      Finsupp.single (Sum.inl (edgeToA fA fB e) : VertT fA fB) (1 : ℤ))).toAddMonoidHom

lemma bdry_single (e : EdgeT fA fB) (z : ℤ) :
    bdry fA fB (Finsupp.single e z) =
      Finsupp.single (Sum.inr (edgeToB fA fB e)) z -
        Finsupp.single (Sum.inl (edgeToA fA fB e)) z := by
  change (Finsupp.linearCombination ℤ (fun e : EdgeT fA fB =>
    (Finsupp.single (Sum.inr (edgeToB fA fB e) : VertT fA fB) (1 : ℤ) -
      Finsupp.single (Sum.inl (edgeToA fA fB e) : VertT fA fB) (1 : ℤ)))
      (Finsupp.single e z)) = _
  simp only [Finsupp.linearCombination_single, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma bdry_smul (g : AFP fA fB) (α : EdgeT fA fB →₀ ℤ) :
    bdry fA fB (Finsupp.mapDomain (g • ·) α) =
      Finsupp.mapDomain (g • ·) (bdry fA fB α) := by
  refine Finsupp.induction_linear α ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [Finsupp.mapDomain_add, map_add, hx, hy]
  · intro e z
    simp only [Finsupp.mapDomain_single, bdry_single, Finsupp.mapDomain_sub]
    rw [edgeToB_smul, edgeToA_smul]
    rfl

lemma bdry_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    Function.Injective (bdry fA fB) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro α hα
  by_contra hne
  have hsupp : α.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  obtain ⟨e₀, he₀, hmax⟩ :=
    Finset.exists_max_image α.support
      (fun e => vdepth (edgeChild (cosetCEquiv fA fB hfA hfB e))) hsupp
  let w₀ := cosetCEquiv fA fB hfA hfB e₀
  let v₀ : VertT fA fB := (vertEquiv fA fB hfA hfB).symm (edgeChild w₀)
  have heval : (bdry fA fB α) v₀ = 0 := by rw [hα]; rfl
  have hsum : (bdry fA fB α) v₀ =
      ∑ e ∈ α.support,
        ((if Sum.inr (edgeToB fA fB e) = v₀ then α e else 0) -
         (if Sum.inl (edgeToA fA fB e) = v₀ then α e else 0)) := by
    have hdecomp : α = ∑ e ∈ α.support, Finsupp.single e (α e) :=
      (Finsupp.sum_single α).symm
    conv_lhs => rw [hdecomp]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [bdry_single, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  rw [hsum] at heval
  have hv_eq : ∀ u : VertT fA fB, u = v₀ ↔ vertEquiv fA fB hfA hfB u = edgeChild w₀ := by
    intro u
    exact (vertEquiv fA fB hfA hfB).eq_symm_apply
  have hother : ∀ e ∈ α.support, e ≠ e₀ →
      ((if Sum.inr (edgeToB fA fB e) = v₀ then α e else 0) -
       (if Sum.inl (edgeToA fA fB e) = v₀ then α e else 0)) = 0 := by
    intro e he hne_e
    let w := cosetCEquiv fA fB hfA hfB e
    have hnot_child : edgeChild w ≠ edgeChild w₀ := fun hc =>
      hne_e ((cosetCEquiv fA fB hfA hfB).injective (edgeChild_injective hc))
    have hnot_parent : edgeParent w ≠ edgeChild w₀ := by
      intro hp
      have hle : vdepth (edgeChild w) ≤ vdepth (edgeChild w₀) := hmax e he
      have hgt : vdepth (edgeChild w) = vdepth (edgeChild w₀) + 1 := by
        rw [vdepth_edgeChild_eq, hp]
      omega
    have hneB : Sum.inr (edgeToB fA fB e) ≠ v₀ := by
      rw [ne_eq, hv_eq]
      change Sum.inr (cosetBEquiv fA fB hfA hfB (edgeToB fA fB e)) ≠ edgeChild w₀
      rw [cosetBEquiv_edgeToB]
      rcases edge_endpoints_eq w with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact hnot_child
      · rw [← h2]; exact hnot_parent
    have hneA : Sum.inl (edgeToA fA fB e) ≠ v₀ := by
      rw [ne_eq, hv_eq]
      change Sum.inl (cosetAEquiv fA fB hfA hfB (edgeToA fA fB e)) ≠ edgeChild w₀
      rw [cosetAEquiv_edgeToA]
      rcases edge_endpoints_eq w with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [← h2]; exact hnot_parent
      · rw [← h1]; exact hnot_child
    simp [hneB, hneA]
  rw [Finset.sum_eq_single e₀ hother (fun h => absurd he₀ h)] at heval
  have hne_val : α e₀ ≠ 0 := Finsupp.mem_support_iff.1 he₀
  rcases edge_endpoints_eq w₀ with ⟨hc, _⟩ | ⟨hc, _⟩
  · have hB : Sum.inr (edgeToB fA fB e₀) = v₀ := by
      rw [hv_eq]
      change Sum.inr (cosetBEquiv fA fB hfA hfB (edgeToB fA fB e₀)) = edgeChild w₀
      rw [cosetBEquiv_edgeToB]; exact hc.symm
    have hA : Sum.inl (edgeToA fA fB e₀) ≠ v₀ := by
      rw [ne_eq, hv_eq]
      change Sum.inl (cosetAEquiv fA fB hfA hfB (edgeToA fA fB e₀)) ≠ edgeChild w₀
      rw [cosetAEquiv_edgeToA, hc]; simp
    simp [hB, hA] at heval
    exact hne_val heval
  · have hA : Sum.inl (edgeToA fA fB e₀) = v₀ := by
      rw [hv_eq]
      change Sum.inl (cosetAEquiv fA fB hfA hfB (edgeToA fA fB e₀)) = edgeChild w₀
      rw [cosetAEquiv_edgeToA]; exact hc.symm
    have hB : Sum.inr (edgeToB fA fB e₀) ≠ v₀ := by
      rw [ne_eq, hv_eq]
      change Sum.inr (cosetBEquiv fA fB hfA hfB (edgeToB fA fB e₀)) ≠ edgeChild w₀
      rw [cosetBEquiv_edgeToB, hc]; simp
    simp [hB, hA] at heval
    exact hne_val heval

noncomputable def pathNotA (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    WordNotA (QA fA) (QB fB) → (EdgeT fA fB →₀ ℤ)
  | WordNotA.nil => 0
  | WordNotA.ofB b =>
    Finsupp.single ((cosetCEquiv fA fB hfA hfB).symm RWord.nil) 1 -
      Finsupp.single ((cosetCEquiv fA fB hfA hfB).symm (RWord.endB b none)) 1
  | WordNotA.consBA b a r =>
    pathNotA hfA hfB r +
      Finsupp.single ((cosetCEquiv fA fB hfA hfB).symm (RWord.endA a r)) 1 -
      Finsupp.single ((cosetCEquiv fA fB hfA hfB).symm (RWord.endB b (some (a, r)))) 1

noncomputable def pathNotB (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    WordNotB (QA fA) (QB fB) → (EdgeT fA fB →₀ ℤ)
  | none => Finsupp.single ((cosetCEquiv fA fB hfA hfB).symm RWord.nil) 1
  | some (a, r) =>
    pathNotA fA fB hfA hfB r +
      Finsupp.single ((cosetCEquiv fA fB hfA hfB).symm (RWord.endA a r)) 1

noncomputable def treePath (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (v : VertT fA fB) : EdgeT fA fB →₀ ℤ :=
  match vertEquiv fA fB hfA hfB v with
  | Sum.inl r => pathNotA fA fB hfA hfB r
  | Sum.inr r => pathNotB fA fB hfA hfB r

lemma edgeToA_symm_ce (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (w : RWord (QA fA) (QB fB)) :
    edgeToA fA fB ((cosetCEquiv fA fB hfA hfB).symm w) =
      (cosetAEquiv fA fB hfA hfB).symm (stripA w) := by
  apply (cosetAEquiv fA fB hfA hfB).injective
  rw [cosetAEquiv_edgeToA, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma edgeToB_symm_ce (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (w : RWord (QA fA) (QB fB)) :
    edgeToB fA fB ((cosetCEquiv fA fB hfA hfB).symm w) =
      (cosetBEquiv fA fB hfA hfB).symm (stripB w) := by
  apply (cosetBEquiv fA fB hfA hfB).injective
  rw [cosetBEquiv_edgeToB, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma cosetAEquiv_symm_nil (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    (cosetAEquiv fA fB hfA hfB).symm WordNotA.nil =
      (QuotientGroup.mk (1 : AFP fA fB) : AFP fA fB ⧸ (iA fA fB).range) := rfl

lemma bdry_pathNotA (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (r : WordNotA (QA fA) (QB fB)) :
    bdry fA fB (pathNotA fA fB hfA hfB r) =
      Finsupp.single (Sum.inl ((cosetAEquiv fA fB hfA hfB).symm r)) 1 -
        Finsupp.single (rootV fA fB) 1 := by
  induction r with
  | nil =>
    simp [pathNotA, rootV, cosetAEquiv_symm_nil]
  | ofB b =>
    simp only [pathNotA, map_sub, bdry_single, edgeToA_symm_ce, edgeToB_symm_ce,
      stripA, stripB, mkNotA, cosetAEquiv_symm_nil, rootV]
    abel
  | consBA b a r ih =>
    simp only [pathNotA, map_sub, map_add, ih, bdry_single, edgeToA_symm_ce, edgeToB_symm_ce,
      stripA, stripB, mkNotA]
    abel

lemma bdry_treePath (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (v : VertT fA fB) :
    bdry fA fB (treePath fA fB hfA hfB v) =
      Finsupp.single v 1 - Finsupp.single (rootV fA fB) 1 := by
  unfold treePath
  cases v with
  | inl qA =>
    change bdry fA fB (pathNotA fA fB hfA hfB (cosetAEquiv fA fB hfA hfB qA)) = _
    rw [bdry_pathNotA, Equiv.symm_apply_apply]
  | inr qB =>
    change bdry fA fB (pathNotB fA fB hfA hfB (cosetBEquiv fA fB hfA hfB qB)) = _
    have hq : qB = (cosetBEquiv fA fB hfA hfB).symm (cosetBEquiv fA fB hfA hfB qB) :=
      (Equiv.symm_apply_apply _ _).symm
    generalize h : cosetBEquiv fA fB hfA hfB qB = r at hq ⊢
    cases r with
    | none =>
      rw [hq]
      simp [pathNotB, bdry_single, edgeToA_symm_ce, edgeToB_symm_ce, stripA, stripB,
        cosetAEquiv_symm_nil, rootV]
    | some p =>
      rcases p with ⟨a, s⟩
      rw [hq]
      simp only [pathNotB, map_add, bdry_pathNotA, bdry_single, edgeToA_symm_ce,
        edgeToB_symm_ce, stripA, stripB]
      abel

noncomputable def treeCocycle (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) : EdgeT fA fB →₀ ℤ :=
  treePath fA fB hfA hfB (g • rootV fA fB)

lemma treePath_root (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    treePath fA fB hfA hfB (rootV fA fB) = 0 := by
  apply bdry_injective fA fB hfA hfB
  simp [bdry_treePath]

lemma treeCocycle_one (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    treeCocycle fA fB hfA hfB 1 = 0 := by
  rw [treeCocycle, one_smul, treePath_root]

lemma treePath_smul (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) (v : VertT fA fB) :
    treePath fA fB hfA hfB (g • v) =
      treeCocycle fA fB hfA hfB g + Finsupp.mapDomain (g • ·) (treePath fA fB hfA hfB v) := by
  apply bdry_injective fA fB hfA hfB
  rw [map_add, bdry_smul, bdry_treePath, treeCocycle, bdry_treePath, bdry_treePath,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  abel

lemma treeCocycle_mul (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g₁ g₂ : AFP fA fB) :
    treeCocycle fA fB hfA hfB (g₁ * g₂) =
      treeCocycle fA fB hfA hfB g₁ +
        Finsupp.mapDomain (g₁ • ·) (treeCocycle fA fB hfA hfB g₂) := by
  rw [treeCocycle, mul_smul, treePath_smul]
  rfl

lemma treePath_edge_diff (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (e : EdgeT fA fB) :
    treePath fA fB hfA hfB (Sum.inr (edgeToB fA fB e)) -
      treePath fA fB hfA hfB (Sum.inl (edgeToA fA fB e)) = Finsupp.single e 1 := by
  apply bdry_injective fA fB hfA hfB
  rw [map_sub, bdry_treePath, bdry_treePath, bdry_single]
  abel

/-! ### Star injectivity lemmas and infinitude of `AFP fA fB` -/

lemma starA_edge_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) :
    Function.Injective (fun q : A ⧸ fA.range =>
      (QuotientGroup.mk (g * iA fA fB (repA fA q)) : EdgeT fA fB)) := by
  intro q₁ q₂ h
  rw [QuotientGroup.eq] at h
  have h1 : (iA fA fB (repA fA q₁))⁻¹ * iA fA fB (repA fA q₂) ∈ (iC fA fB).range := by
    simpa [mul_assoc] using h
  rw [← map_inv, ← map_mul] at h1
  rcases h1 with ⟨c, hc⟩
  have heq : (repA fA q₁)⁻¹ * repA fA q₂ = fA c :=
    iA_injective fA fB hfA hfB hc.symm
  have hq : (QuotientGroup.mk (repA fA q₁) : A ⧸ fA.range) = QuotientGroup.mk (repA fA q₂) := by
    rw [QuotientGroup.eq]
    exact ⟨c, heq.symm⟩
  simpa [mk_repA] using hq

lemma starA_vertB_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) :
    Function.Injective (fun q : A ⧸ fA.range =>
      (QuotientGroup.mk (g * iA fA fB (repA fA q)) : AFP fA fB ⧸ (iB fA fB).range)) := by
  intro q₁ q₂ h
  rw [QuotientGroup.eq] at h
  have h1 : iA fA fB ((repA fA q₁)⁻¹ * repA fA q₂) ∈ (iB fA fB).range := by
    simpa [map_mul, map_inv, mul_assoc] using h
  have h2 : iA fA fB ((repA fA q₁)⁻¹ * repA fA q₂) ∈ (iC fA fB).range := by
    rw [← iA_range_inter_iB_range fA fB hfA hfB]
    exact ⟨⟨_, rfl⟩, h1⟩
  rcases h2 with ⟨c, hc⟩
  have heq : (repA fA q₁)⁻¹ * repA fA q₂ = fA c :=
    iA_injective fA fB hfA hfB hc.symm
  have hq : (QuotientGroup.mk (repA fA q₁) : A ⧸ fA.range) = QuotientGroup.mk (repA fA q₂) := by
    rw [QuotientGroup.eq]
    exact ⟨c, heq.symm⟩
  simpa [mk_repA] using hq

lemma starA_edgeToA (g : AFP fA fB) (q : A ⧸ fA.range) :
    edgeToA fA fB (QuotientGroup.mk (g * iA fA fB (repA fA q))) =
      (QuotientGroup.mk g : AFP fA fB ⧸ (iA fA fB).range) := by
  change (QuotientGroup.mk (g * iA fA fB (repA fA q)) : AFP fA fB ⧸ (iA fA fB).range) = _
  rw [QuotientGroup.eq]
  refine ⟨(repA fA q)⁻¹, ?_⟩
  simp [mul_assoc]

lemma starB_edge_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) :
    Function.Injective (fun q : B ⧸ fB.range =>
      (QuotientGroup.mk (g * iB fA fB (repB fB q)) : EdgeT fA fB)) := by
  intro q₁ q₂ h
  rw [QuotientGroup.eq] at h
  have h1 : (iB fA fB (repB fB q₁))⁻¹ * iB fA fB (repB fB q₂) ∈ (iC fA fB).range := by
    simpa [mul_assoc] using h
  rw [← map_inv, ← map_mul] at h1
  rcases h1 with ⟨c, hc⟩
  rw [iC_apply_B] at hc
  have heq : (repB fB q₁)⁻¹ * repB fB q₂ = fB c :=
    iB_injective fA fB hfA hfB hc.symm
  have hq : (QuotientGroup.mk (repB fB q₁) : B ⧸ fB.range) = QuotientGroup.mk (repB fB q₂) := by
    rw [QuotientGroup.eq]
    exact ⟨c, heq.symm⟩
  simpa [mk_repB] using hq

lemma starB_vertA_injective (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (g : AFP fA fB) :
    Function.Injective (fun q : B ⧸ fB.range =>
      (QuotientGroup.mk (g * iB fA fB (repB fB q)) : AFP fA fB ⧸ (iA fA fB).range)) := by
  intro q₁ q₂ h
  rw [QuotientGroup.eq] at h
  have h1 : iB fA fB ((repB fB q₁)⁻¹ * repB fB q₂) ∈ (iA fA fB).range := by
    simpa [map_mul, map_inv, mul_assoc] using h
  have h2 : iB fA fB ((repB fB q₁)⁻¹ * repB fB q₂) ∈ (iC fA fB).range := by
    rw [← iA_range_inter_iB_range fA fB hfA hfB]
    exact ⟨h1, ⟨_, rfl⟩⟩
  rcases h2 with ⟨c, hc⟩
  rw [iC_apply_B] at hc
  have heq : (repB fB q₁)⁻¹ * repB fB q₂ = fB c :=
    iB_injective fA fB hfA hfB hc.symm
  have hq : (QuotientGroup.mk (repB fB q₁) : B ⧸ fB.range) = QuotientGroup.mk (repB fB q₂) := by
    rw [QuotientGroup.eq]
    exact ⟨c, heq.symm⟩
  simpa [mk_repB] using hq

lemma starB_edgeToB (g : AFP fA fB) (q : B ⧸ fB.range) :
    edgeToB fA fB (QuotientGroup.mk (g * iB fA fB (repB fB q))) =
      (QuotientGroup.mk g : AFP fA fB ⧸ (iB fA fB).range) := by
  change (QuotientGroup.mk (g * iB fA fB (repB fB q)) : AFP fA fB ⧸ (iB fA fB).range) = _
  rw [QuotientGroup.eq]
  refine ⟨(repB fB q)⁻¹, ?_⟩
  simp [mul_assoc]

def altChain {QA : Type uA} {QB : Type uB} (a : QA) (b : QB) : ℕ → WordNotA QA QB
  | 0 => WordNotA.nil
  | n + 1 => WordNotA.consBA b a (altChain a b n)

lemma infinite_afp (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (hQA : Nonempty (QA fA)) (hQB : Nonempty (QB fB)) :
    Infinite (AFP fA fB) := by
  obtain ⟨a⟩ := hQA
  obtain ⟨b⟩ := hQB
  have hdepth : ∀ n, depthA (altChain a b n) = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [altChain, depthA, ih]
      omega
  have hinj : Function.Injective (fun n => (cosetAEquiv fA fB hfA hfB).symm (altChain a b n)) := by
    intro m n h
    have hc := (cosetAEquiv fA fB hfA hfB).symm.injective h
    have hd := congrArg depthA hc
    rw [hdepth, hdepth] at hd
    omega
  have hinfA : Infinite (AFP fA fB ⧸ (iA fA fB).range) := Infinite.of_injective _ hinj
  exact Infinite.of_surjective (QuotientGroup.mk : AFP fA fB → AFP fA fB ⧸ (iA fA fB).range)
    Quotient.mk_surjective

end NormalForm

end MO223747


-- === MO223747/HTrace.lean ===

namespace MO223747

section HTrace

universe u

abbrev L2 (X : Type u) := lp (fun _ : X => ℝ) 2

/-! ### Basic `L2` helpers -/

noncomputable def delta {X : Type u} (x : X) : L2 X := by
  classical
  exact lp.single 2 x (1 : ℝ)

lemma delta_apply_self {X : Type u} (x : X) : delta x x = 1 := by
  unfold delta
  classical
  rw [lp.single_apply_self]

lemma delta_apply_ne {X : Type u} {x y : X} (h : y ≠ x) : delta x y = 0 := by
  unfold delta
  classical
  rw [lp.single_apply]
  exact Pi.single_eq_of_ne (M := fun _ : X => ℝ) h (1 : ℝ)

lemma L2_hasSum_inner {X : Type u} (f g : L2 X) :
    HasSum (fun x : X => f x * g x) (@inner ℝ _ _ f g) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) f g
  refine h.congr_fun fun x => ?_
  rw [real_inner_eq_re_inner, RCLike.re_to_real]
  exact mul_comm _ _

lemma L2_inner_eq_tsum {X : Type u} (f g : L2 X) :
    @inner ℝ _ _ f g = ∑' x : X, f x * g x :=
  (L2_hasSum_inner f g).tsum_eq.symm

lemma L2_hasSum_sq {X : Type u} (f : L2 X) :
    HasSum (fun x : X => (f x) ^ 2) (‖f‖ ^ 2) := by
  have h := L2_hasSum_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun x => ?_
  ring

lemma L2_norm_sq_eq_tsum {X : Type u} (f : L2 X) :
    ‖f‖ ^ 2 = ∑' x : X, (f x) ^ 2 :=
  (L2_hasSum_sq f).tsum_eq.symm

lemma L2_sum_sq_le {X : Type u} (f : L2 X) (s : Finset X) :
    ∑ x ∈ s, (f x) ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := L2_hasSum_sq f
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)

lemma inner_delta_right {X : Type u} (f : L2 X) (x : X) :
    @inner ℝ _ _ f (delta x) = f x := by
  classical
  rw [L2_inner_eq_tsum]
  have hfn : (fun y : X => f y * delta x y) =
      (fun y : X => if y = x then f y else 0) := by
    ext y
    by_cases hy : y = x
    · subst hy; simp [delta_apply_self]
    · simp [hy, delta_apply_ne hy]
  rw [hfn, tsum_ite_eq]

lemma inner_delta_left {X : Type u} (x : X) (f : L2 X) :
    @inner ℝ _ _ (delta x) f = f x := by
  rw [real_inner_comm, inner_delta_right]

lemma norm_delta_sq {X : Type u} (x : X) : ‖delta x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_delta_right, delta_apply_self]

lemma memℓp_of_sum_sq_le {X : Type u} {f : X → ℝ} {C : ℝ}
    (hC : ∀ s : Finset X, ∑ x ∈ s, (f x) ^ 2 ≤ C) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsumm : Summable (fun x : X => (f x) ^ 2) :=
    summable_of_sum_le (fun x => sq_nonneg (f x)) hC
  refine hsumm.congr fun x => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma L2_norm_sq_le_of_sum_sq_le {X : Type u} (f : L2 X) {C : ℝ}
    (hC : ∀ s : Finset X, ∑ x ∈ s, (f x) ^ 2 ≤ C) :
    ‖f‖ ^ 2 ≤ C := by
  exact le_of_tendsto (L2_hasSum_sq f) (Filter.Eventually.of_forall hC)

/-! ### Unitary shift action of `H` on `L2 X` -/

lemma memℓp_comp_equiv {X Y : Type u} (e : X ≃ Y) (f : L2 Y) :
    Memℓp (fun x : X => f (e x)) 2 := by
  refine memℓp_of_sum_sq_le (C := ‖f‖ ^ 2) fun s => ?_
  classical
  have hinj : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b := fun _ _ _ _ h => e.injective h
  have hsum : ∑ x ∈ s, (f (e x)) ^ 2 = ∑ y ∈ s.image e, (f y) ^ 2 :=
    (Finset.sum_image (f := fun y => (f y) ^ 2) hinj).symm
  rw [hsum]
  exact L2_sum_sq_le f (s.image e)

noncomputable def shiftEquivL2 {X Y : Type u} (e : X ≃ Y) : L2 Y ≃ₗᵢ[ℝ] L2 X :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f => ⟨fun x => f (e x), memℓp_comp_equiv e f⟩
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl
      invFun := fun f => ⟨fun y => f (e.symm y), memℓp_comp_equiv e.symm f⟩
      left_inv := fun f => by ext y; simp
      right_inv := fun f => by ext x; simp }
    (fun f => by
      change ‖(⟨fun x => f (e x), memℓp_comp_equiv e f⟩ : L2 X)‖ ≤ ‖f‖
      have hsq : ‖(⟨fun x => f (e x), memℓp_comp_equiv e f⟩ : L2 X)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        refine L2_norm_sq_le_of_sum_sq_le _ fun s => ?_
        classical
        have hsum : ∑ x ∈ s, (f (e x)) ^ 2 = ∑ y ∈ s.image e, (f y) ^ 2 :=
          (Finset.sum_image (f := fun y => (f y) ^ 2) (fun _ _ _ _ h => e.injective h)).symm
        rw [hsum]
        exact L2_sum_sq_le f (s.image e)
      nlinarith [norm_nonneg (⟨fun x => f (e x), memℓp_comp_equiv e f⟩ : L2 X), norm_nonneg f])
    (fun f => by
      change ‖(⟨fun y => f (e.symm y), memℓp_comp_equiv e.symm f⟩ : L2 Y)‖ ≤ ‖f‖
      have hsq : ‖(⟨fun y => f (e.symm y), memℓp_comp_equiv e.symm f⟩ : L2 Y)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        refine L2_norm_sq_le_of_sum_sq_le _ fun s => ?_
        classical
        have hsum : ∑ y ∈ s, (f (e.symm y)) ^ 2 = ∑ x ∈ s.image e.symm, (f x) ^ 2 :=
          (Finset.sum_image (f := fun x => (f x) ^ 2)
            (fun _ _ _ _ h => e.symm.injective h)).symm
        rw [hsum]
        exact L2_sum_sq_le f (s.image e.symm)
      nlinarith [norm_nonneg (⟨fun y => f (e.symm y), memℓp_comp_equiv e.symm f⟩ : L2 Y),
        norm_nonneg f])

noncomputable def shiftL2 {H : Type u} [Group H] {X : Type u} [MulAction H X] (h : H) :
    L2 X ≃ₗᵢ[ℝ] L2 X :=
  shiftEquivL2 (MulAction.toPerm h⁻¹)

lemma shiftL2_apply {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (h : H) (f : L2 X) (x : X) :
    shiftL2 h f x = f (h⁻¹ • x) := rfl

lemma shiftL2_delta {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (h : H) (x : X) :
    shiftL2 h (delta x) = delta (h • x) := by
  ext y
  rw [shiftL2_apply]
  by_cases hy : y = h • x
  · subst hy
    rw [inv_smul_smul, delta_apply_self, delta_apply_self]
  · have hne : h⁻¹ • y ≠ x := fun heq => hy (by rw [← heq, smul_inv_smul])
    rw [delta_apply_ne hne, delta_apply_ne hy]

lemma shiftL2_inner {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (h : H) (f g : L2 X) :
    @inner ℝ _ _ (shiftL2 h f) (shiftL2 h g) = @inner ℝ _ _ f g :=
  (shiftL2 h).inner_map_map f g

lemma shiftL2_inner_left {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (h : H) (f g : L2 X) :
    @inner ℝ _ _ (shiftL2 h f) g = @inner ℝ _ _ f (shiftL2 h⁻¹ g) := by
  have h1 := shiftL2_inner h⁻¹ (shiftL2 h f) g
  have h2 : shiftL2 h⁻¹ (shiftL2 h f) = f := by
    ext x
    simp [shiftL2_apply]
  rw [h2] at h1
  exact h1.symm

def IsEquivH {H : Type u} [Group H] {X Y : Type u} [MulAction H X] [MulAction H Y]
    (T : L2 X →L[ℝ] L2 Y) : Prop :=
  ∀ (h : H) (f : L2 X), T (shiftL2 h f) = shiftL2 h (T f)

lemma IsEquivH.id {H : Type u} [Group H] {X : Type u} [MulAction H X] :
    IsEquivH (H := H) (ContinuousLinearMap.id ℝ (L2 X)) :=
  fun _ _ => rfl

lemma IsEquivH.comp {H : Type u} [Group H] {X Y Z : Type u}
    [MulAction H X] [MulAction H Y] [MulAction H Z]
    {A : L2 Y →L[ℝ] L2 Z} {B : L2 X →L[ℝ] L2 Y}
    (hA : IsEquivH (H := H) A) (hB : IsEquivH (H := H) B) :
    IsEquivH (H := H) (A.comp B) := fun h f => by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hB, hA]

lemma IsEquivH.add {H : Type u} [Group H] {X Y : Type u} [MulAction H X] [MulAction H Y]
    {A B : L2 X →L[ℝ] L2 Y} (hA : IsEquivH (H := H) A) (hB : IsEquivH (H := H) B) :
    IsEquivH (H := H) (A + B) := fun h f => by
  change A (shiftL2 h f) + B (shiftL2 h f) = shiftL2 h (A f + B f)
  rw [map_add, hA, hB]

lemma IsEquivH.smul {H : Type u} [Group H] {X Y : Type u} [MulAction H X] [MulAction H Y]
    (c : ℝ) {A : L2 X →L[ℝ] L2 Y} (hA : IsEquivH (H := H) A) :
    IsEquivH (H := H) (c • A) := fun h f => by
  change c • A (shiftL2 h f) = shiftL2 h (c • A f)
  rw [map_smul, hA]

lemma IsEquivH.adjoint {H : Type u} [Group H] {X Y : Type u} [MulAction H X] [MulAction H Y]
    {A : L2 X →L[ℝ] L2 Y} (hA : IsEquivH (H := H) A) :
    IsEquivH (H := H) (ContinuousLinearMap.adjoint A) := fun h f => by
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, shiftL2_inner_left, ← hA h⁻¹ g,
    ← ContinuousLinearMap.adjoint_inner_left, shiftL2_inner_left]

lemma IsEquivH.symm {H : Type u} [Group H] {X Y : Type u} [MulAction H X] [MulAction H Y]
    (L : L2 X ≃L[ℝ] L2 Y) (hL : IsEquivH (H := H) L.toContinuousLinearMap) :
    IsEquivH (H := H) L.symm.toContinuousLinearMap := fun h f => by
  apply L.injective
  have hL' : L (shiftL2 h (L.symm f)) = shiftL2 h (L (L.symm f)) := hL h (L.symm f)
  change L (L.symm (shiftL2 h f)) = L (shiftL2 h (L.symm f))
  rw [L.apply_symm_apply, hL', L.apply_symm_apply]

/-! ### Finite-orbit `H`-sets and the `H`-trace `trH` -/

structure FiniteOrbitData (H : Type u) [Group H] (X : Type u) [MulAction H X] : Prop where
  finiteOrbits : Finite (MulAction.orbitRel.Quotient H X)
  finiteStab : ∀ x : X, Finite (MulAction.stabilizer H x)

noncomputable def trH {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (_dX : FiniteOrbitData H X) (L : L2 X →L[ℝ] L2 X) : ℝ :=
  ∑' q : MulAction.orbitRel.Quotient H X,
    (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) *
      @inner ℝ _ _ (L (delta q.out)) (delta q.out)

lemma card_stabilizer_smul {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (h : H) (x : X) :
    Nat.card (MulAction.stabilizer H (h • x)) = Nat.card (MulAction.stabilizer H x) := by
  refine Nat.card_congr
    { toFun := fun s => ⟨h⁻¹ * s.1 * h, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, s.2, inv_smul_smul]⟩
      invFun := fun s => ⟨h * s.1 * h⁻¹, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, s.2]⟩
      left_inv := fun s => by ext; simp [mul_assoc]
      right_inv := fun s => by ext; simp [mul_assoc] }

lemma trH_eq_sum {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (dX : FiniteOrbitData H X) [Fintype (MulAction.orbitRel.Quotient H X)]
    (L : L2 X →L[ℝ] L2 X) :
    trH dX L =
      ∑ q : MulAction.orbitRel.Quotient H X,
        (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) *
          @inner ℝ _ _ (L (delta q.out)) (delta q.out) := by
  unfold trH
  exact tsum_fintype _

lemma trH_add {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (dX : FiniteOrbitData H X) (L₁ L₂ : L2 X →L[ℝ] L2 X) :
    trH dX (L₁ + L₂) = trH dX L₁ + trH dX L₂ := by
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := @Fintype.ofFinite _ dX.finiteOrbits
  rw [trH_eq_sum, trH_eq_sum, trH_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ * @inner ℝ _ _ (L₁ (delta q.out) + L₂ (delta q.out)) (delta q.out) = _
  rw [inner_add_left, mul_add]

lemma trH_le_of_inner_le {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (dX : FiniteOrbitData H X) (L₁ L₂ : L2 X →L[ℝ] L2 X)
    (hle : ∀ v : L2 X, @inner ℝ _ _ (L₁ v) v ≤ @inner ℝ _ _ (L₂ v) v) :
    trH dX L₁ ≤ trH dX L₂ := by
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := @Fintype.ofFinite _ dX.finiteOrbits
  rw [trH_eq_sum, trH_eq_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  refine mul_le_mul_of_nonneg_left (hle (delta q.out)) ?_
  positivity

lemma trH_id {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (dX : FiniteOrbitData H X) :
    trH dX (ContinuousLinearMap.id ℝ (L2 X)) =
      ∑' q : MulAction.orbitRel.Quotient H X,
        (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) := by
  unfold trH
  congr 1
  ext q
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, norm_delta_sq, mul_one]

/-! ### Orbit decomposition of `tsum` and cyclicity of `trH` -/

noncomputable def orbitStabProdEquiv {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (x₀ : X) :
    { x : X // MulAction.orbitRel H X x x₀ } × MulAction.stabilizer H x₀ ≃ H where
  toFun p :=
    Classical.choose (show ∃ h : H, h • x₀ = p.1.1 from p.1.2) * p.2.1
  invFun h :=
    let hm : ∃ g : H, g • x₀ = h • x₀ := ⟨h, rfl⟩
    let r : H := Classical.choose hm
    have hr : r • x₀ = h • x₀ := Classical.choose_spec hm
    (⟨h • x₀, hm⟩, ⟨r⁻¹ * h, by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hr, inv_smul_smul]⟩)
  left_inv p := by
    rcases p with ⟨⟨x, hx⟩, ⟨s, hs⟩⟩
    have hr : (Classical.choose (show ∃ h : H, h • x₀ = x from hx)) • x₀ = x :=
      Classical.choose_spec (show ∃ h : H, h • x₀ = x from hx)
    have hsx : (Classical.choose (show ∃ h : H, h • x₀ = x from hx) * s) • x₀ = x := by
      rw [mul_smul, hs, hr]
    apply Prod.ext
    · exact Subtype.ext hsx
    · apply Subtype.ext
      dsimp only
      have hch : Classical.choose (show ∃ g : H, g • x₀ =
          (Classical.choose (show ∃ h : H, h • x₀ = x from hx) * s) • x₀ from
          ⟨Classical.choose (show ∃ h : H, h • x₀ = x from hx) * s, rfl⟩) =
          Classical.choose (show ∃ h : H, h • x₀ = x from hx) := by
        congr 1
        ext g
        rw [hsx]
      rw [hch, inv_mul_cancel_left]
  right_inv h := by
    dsimp only
    rw [mul_inv_cancel_left]

lemma orbitStabProdEquiv_smul {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (x₀ : X) (p : { x : X // MulAction.orbitRel H X x x₀ } × MulAction.stabilizer H x₀) :
    (orbitStabProdEquiv x₀ p) • x₀ = p.1.1 := by
  change (Classical.choose (show ∃ h : H, h • x₀ = p.1.1 from p.1.2) * p.2.1) • x₀ = p.1.1
  rw [mul_smul, p.2.2]
  exact Classical.choose_spec (show ∃ h : H, h • x₀ = p.1.1 from p.1.2)

lemma summable_prod_const_right {α : Type u} {β : Type u} [Fintype β]
    {f : α → ℝ} (hf : Summable f) :
    Summable (fun p : α × β => f p.1) := by
  classical
  have habs : Summable (fun a : α => |f a|) := hf.abs
  have habs_prod : Summable (fun p : α × β => |f p.1|) := by
    refine summable_of_sum_le (c := (Fintype.card β : ℝ) * ∑' a, |f a|)
      (fun p => abs_nonneg _) fun s => ?_
    have hsub : s ⊆ s.image Prod.fst ×ˢ (Finset.univ : Finset β) := by
      intro p hp
      rw [Finset.mem_product]
      exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    calc
      ∑ p ∈ s, |f p.1|
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ (Finset.univ : Finset β), |f p.1| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = ∑ a ∈ s.image Prod.fst, ∑ _b ∈ (Finset.univ : Finset β), |f a| :=
          Finset.sum_product _ _ _
      _ = ∑ a ∈ s.image Prod.fst, (Fintype.card β : ℝ) * |f a| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card β : ℝ) * ∑ a ∈ s.image Prod.fst, |f a| := by
          rw [Finset.mul_sum]
      _ ≤ (Fintype.card β : ℝ) * ∑' a, |f a| := by
          refine mul_le_mul_of_nonneg_left (habs.sum_le_tsum _ (fun _ _ => abs_nonneg _))
            (Nat.cast_nonneg _)
  exact Summable.of_abs habs_prod

lemma tsum_orbit_eq_div_card {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (x₀ : X) [Finite (MulAction.stabilizer H x₀)]
    (φ : X → ℝ) (hφ : Summable (fun y : { x : X // MulAction.orbitRel H X x x₀ } => φ y.1)) :
    ∑' y : { x : X // MulAction.orbitRel H X x x₀ }, φ y.1 =
      (1 / (Nat.card (MulAction.stabilizer H x₀) : ℝ)) * ∑' h : H, φ (h • x₀) := by
  let _ : Fintype (MulAction.stabilizer H x₀) := Fintype.ofFinite _
  have htsum : ∑' h : H, φ (h • x₀) =
      ∑' p : { x : X // MulAction.orbitRel H X x x₀ } × MulAction.stabilizer H x₀, φ p.1.1 := by
    rw [← (orbitStabProdEquiv x₀).tsum_eq]
    congr 1
    ext p
    rw [orbitStabProdEquiv_smul]
  have hprod :
      ∑' p : { x : X // MulAction.orbitRel H X x x₀ } × MulAction.stabilizer H x₀, φ p.1.1 =
        (Nat.card (MulAction.stabilizer H x₀) : ℝ) *
          ∑' y : { x : X // MulAction.orbitRel H X x x₀ }, φ y.1 := by
    have hsp : Summable (fun p : { x : X // MulAction.orbitRel H X x x₀ } ×
        MulAction.stabilizer H x₀ => φ p.1.1) := summable_prod_const_right hφ
    rw [Summable.tsum_prod' hsp (fun y => summable_of_hasFiniteSupport (Set.toFinite _))]
    have hinner : ∀ y : { x : X // MulAction.orbitRel H X x x₀ },
        (∑' _s : MulAction.stabilizer H x₀, φ y.1) =
          (Nat.card (MulAction.stabilizer H x₀) : ℝ) * φ y.1 := fun y => by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    simp_rw [hinner, tsum_mul_left]
  rw [htsum, hprod]
  have hpos : (0 : ℝ) < (Nat.card (MulAction.stabilizer H x₀) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := MulAction.stabilizer H x₀)
  field_simp [hpos.ne']

lemma tsum_over_orbits {H : Type u} [Group H] {X : Type u} [MulAction H X]
    (dX : FiniteOrbitData H X) (φ : X → ℝ) (hφ : Summable φ) :
    ∑' x : X, φ x =
      ∑' q : MulAction.orbitRel.Quotient H X,
        (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) * ∑' h : H, φ (h • q.out) := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := @Fintype.ofFinite _ dX.finiteOrbits
  conv_rhs => rw [tsum_fintype]
  let piece : MulAction.orbitRel.Quotient H X → X → ℝ := fun q x =>
    if MulAction.orbitRel H X x q.out then φ x else 0
  have hpiece_summ : ∀ q, Summable (piece q) := fun q => by
    refine Summable.of_norm_bounded hφ.norm fun x => ?_
    dsimp only [piece]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsum_eq : φ = fun x => ∑ q : MulAction.orbitRel.Quotient H X, piece q x := by
    ext x
    have hiff : ∀ q : MulAction.orbitRel.Quotient H X,
        MulAction.orbitRel H X x q.out ↔ q = Quotient.mk (MulAction.orbitRel H X) x := fun q => by
      constructor
      · intro h
        rw [← Quotient.out_eq q]
        exact (Quotient.sound h).symm
      · intro h
        rw [h]
        have hq := Quotient.out_eq (Quotient.mk (MulAction.orbitRel H X) x)
        exact Quotient.exact hq.symm
    have hcongr : (∑ q : MulAction.orbitRel.Quotient H X, piece q x) =
        ∑ q : MulAction.orbitRel.Quotient H X,
          if q = Quotient.mk (MulAction.orbitRel H X) x then φ x else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [piece]
      rw [if_congr (hiff q) rfl rfl]
    rw [hcongr, Finset.sum_ite_eq']
    simp
  conv_lhs => rw [hsum_eq]
  rw [Summable.tsum_finsetSum (fun q _ => hpiece_summ q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : Finite (MulAction.stabilizer H q.out) := dX.finiteStab q.out
  have hsub : ∑' x : X, piece q x =
      ∑' y : { x : X // MulAction.orbitRel H X x q.out }, φ y.1 := by
    have h1 : piece q = Set.indicator { x : X | MulAction.orbitRel H X x q.out } φ := by
      ext x; simp [piece, Set.indicator]
    rw [h1, ← tsum_subtype]
    rfl
  rw [hsub]
  exact tsum_orbit_eq_div_card q.out φ (hφ.subtype _)

lemma trH_comp_comm {H : Type u} [Group H] {X Y : Type u} [MulAction H X] [MulAction H Y]
    (dX : FiniteOrbitData H X) (dY : FiniteOrbitData H Y)
    (A : L2 Y →L[ℝ] L2 X) (B : L2 X →L[ℝ] L2 Y)
    (hA : IsEquivH (H := H) A) (hB : IsEquivH (H := H) B) :
    trH dX (A.comp B) = trH dY (B.comp A) := by
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := @Fintype.ofFinite _ dX.finiteOrbits
  let _ : Fintype (MulAction.orbitRel.Quotient H Y) := @Fintype.ofFinite _ dY.finiteOrbits
  have hLHS : trH dX (A.comp B) =
      ∑ qX : MulAction.orbitRel.Quotient H X, ∑ qY : MulAction.orbitRel.Quotient H Y,
        (1 / (Nat.card (MulAction.stabilizer H qX.out) : ℝ)) *
          ((1 / (Nat.card (MulAction.stabilizer H qY.out) : ℝ)) *
            ∑' h : H, (B (delta qX.out)) (h • qY.out) *
              (ContinuousLinearMap.adjoint A (delta qX.out)) (h • qY.out)) := by
    rw [trH_eq_sum]
    refine Finset.sum_congr rfl fun qX _ => ?_
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      L2_inner_eq_tsum, tsum_over_orbits dY _ (L2_hasSum_inner _ _).summable, tsum_fintype,
      Finset.mul_sum]
  have hRHS : trH dY (B.comp A) =
      ∑ qY : MulAction.orbitRel.Quotient H Y, ∑ qX : MulAction.orbitRel.Quotient H X,
        (1 / (Nat.card (MulAction.stabilizer H qY.out) : ℝ)) *
          ((1 / (Nat.card (MulAction.stabilizer H qX.out) : ℝ)) *
            ∑' h : H, (A (delta qY.out)) (h • qX.out) *
              (ContinuousLinearMap.adjoint B (delta qY.out)) (h • qX.out)) := by
    rw [trH_eq_sum]
    refine Finset.sum_congr rfl fun qY _ => ?_
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      L2_inner_eq_tsum, tsum_over_orbits dX _ (L2_hasSum_inner _ _).summable, tsum_fintype,
      Finset.mul_sum]
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun qY _ => Finset.sum_congr rfl fun qX _ => ?_
  have hterm :
      (∑' h : H, (B (delta qX.out)) (h • qY.out) *
          (ContinuousLinearMap.adjoint A (delta qX.out)) (h • qY.out)) =
      (∑' h : H, (A (delta qY.out)) (h • qX.out) *
          (ContinuousLinearMap.adjoint B (delta qY.out)) (h • qX.out)) := by
    rw [← (Equiv.inv H).tsum_eq]
    congr 1
    ext h
    simp only [Equiv.inv_apply]
    have h1 : (B (delta qX.out)) (h⁻¹ • qY.out) =
        (ContinuousLinearMap.adjoint B (delta qY.out)) (h • qX.out) := by
      rw [← inner_delta_right, ← shiftL2_delta, ← shiftL2_inner_left,
        ← hB h, shiftL2_delta, ← ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm, inner_delta_right]
    have h2 : (ContinuousLinearMap.adjoint A (delta qX.out)) (h⁻¹ • qY.out) =
        (A (delta qY.out)) (h • qX.out) := by
      rw [← inner_delta_right, ← shiftL2_delta, ← shiftL2_inner_left,
        ← (hA.adjoint) h, shiftL2_delta, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm, inner_delta_right]
    rw [h1, h2, mul_comm]
  rw [hterm]
  ring

/-! ### Empty, sum, self, and free `Fin d` orbit-data helpers -/

inductive EmptyAct : Type u

instance {H : Type u} [Group H] : MulAction H EmptyAct.{u} where
  smul _ x := nomatch x
  one_smul x := nomatch x
  mul_smul _ _ x := nomatch x

theorem FiniteOrbitData.empty (H : Type u) [Group H] : FiniteOrbitData H EmptyAct.{u} where
  finiteOrbits := by
    have hsub : Subsingleton (MulAction.orbitRel.Quotient H EmptyAct.{u}) :=
      ⟨fun a => Quotient.inductionOn a fun x => nomatch x⟩
    exact Finite.of_subsingleton
  finiteStab x := nomatch x

lemma trH_id_empty (H : Type u) [Group H] :
    trH (FiniteOrbitData.empty H) (ContinuousLinearMap.id ℝ (L2 EmptyAct.{u})) = 0 := by
  let _ : Fintype (MulAction.orbitRel.Quotient H EmptyAct.{u}) :=
    @Fintype.ofFinite _ (FiniteOrbitData.empty H).finiteOrbits
  rw [trH_id, tsum_fintype]
  refine Finset.sum_eq_zero fun q _ => ?_
  exact nomatch q.out

structure FreeFin (H : Type u) (d : ℕ) : Type u where
  fst : H
  snd : Fin d

instance {H : Type u} [Group H] {d : ℕ} : MulAction H (FreeFin H d) where
  smul h p := ⟨h * p.fst, p.snd⟩
  one_smul p := by
    cases p with
    | mk h i => exact congrArg (FreeFin.mk · i) (one_mul h)
  mul_smul h₁ h₂ p := by
    cases p with
    | mk h i => exact congrArg (FreeFin.mk · i) (mul_assoc h₁ h₂ h)

noncomputable def orbitQuotFreeFinEquiv (H : Type u) [Group H] (d : ℕ) :
    MulAction.orbitRel.Quotient H (FreeFin H d) ≃ Fin d where
  toFun := Quotient.lift (fun p => p.snd) fun p₁ p₂ ⟨h, hh⟩ => by
    exact (congrArg FreeFin.snd hh).symm
  invFun i := Quotient.mk (MulAction.orbitRel H (FreeFin H d)) ⟨1, i⟩
  left_inv q := by
    refine Quotient.inductionOn q fun p => ?_
    refine Quotient.sound ⟨p.fst⁻¹, ?_⟩
    cases p with
    | mk h i =>
      change FreeFin.mk (h⁻¹ * h) i = FreeFin.mk 1 i
      rw [inv_mul_cancel]
  right_inv _ := rfl

theorem FiniteOrbitData.freeFin (H : Type u) [Group H] (d : ℕ) :
    FiniteOrbitData H (FreeFin H d) where
  finiteOrbits := Finite.of_equiv (Fin d) (orbitQuotFreeFinEquiv H d).symm
  finiteStab p := by
    have hsub : Subsingleton (MulAction.stabilizer H p) :=
      ⟨fun a b => Subtype.ext (by
        have ha : a.1 * p.fst = p.fst := congrArg FreeFin.fst a.2
        have hb : b.1 * p.fst = p.fst := congrArg FreeFin.fst b.2
        exact mul_right_cancel (ha.trans hb.symm))⟩
    exact Finite.of_subsingleton

lemma trH_id_freeFin (H : Type u) [Group H] (d : ℕ) :
    trH (FiniteOrbitData.freeFin H d) (ContinuousLinearMap.id ℝ (L2 (FreeFin H d))) = (d : ℝ) := by
  let _ : Fintype (MulAction.orbitRel.Quotient H (FreeFin H d)) :=
    @Fintype.ofFinite _ (FiniteOrbitData.freeFin H d).finiteOrbits
  rw [trH_id, tsum_fintype]
  have h1 : ∀ q : MulAction.orbitRel.Quotient H (FreeFin H d),
      (1 : ℝ) / (Nat.card (MulAction.stabilizer H q.out) : ℝ) = 1 := fun q => by
    have huniq : Unique (MulAction.stabilizer H q.out) :=
      { default := 1
        uniq := fun s => Subtype.ext (by
          have hs : s.1 * q.out.fst = q.out.fst := congrArg FreeFin.fst s.2
          exact mul_eq_right.1 hs) }
    rw [Nat.card_unique]
    norm_num
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_congr (orbitQuotFreeFinEquiv H d), Fintype.card_fin]

noncomputable def orbitQuotSumEquiv (H : Type u) [Group H] (X Y : Type u)
    [MulAction H X] [MulAction H Y] :
    MulAction.orbitRel.Quotient H (X ⊕ Y) ≃
      MulAction.orbitRel.Quotient H X ⊕ MulAction.orbitRel.Quotient H Y where
  toFun := Quotient.lift
    (fun z => match z with
      | Sum.inl x => Sum.inl (Quotient.mk (MulAction.orbitRel H X) x)
      | Sum.inr y => Sum.inr (Quotient.mk (MulAction.orbitRel H Y) y))
    (by
      rintro (x₁ | y₁) (x₂ | y₂) ⟨h, hh⟩
      · exact congrArg Sum.inl (Quotient.sound ⟨h, Sum.inl.inj hh⟩)
      · cases hh
      · cases hh
      · exact congrArg Sum.inr (Quotient.sound ⟨h, Sum.inr.inj hh⟩))
  invFun
    | Sum.inl q => Quotient.liftOn q
        (fun x => Quotient.mk (MulAction.orbitRel H (X ⊕ Y)) (Sum.inl x))
        (fun _ _ ⟨h, hh⟩ => Quotient.sound ⟨h, congrArg Sum.inl hh⟩)
    | Sum.inr q => Quotient.liftOn q
        (fun y => Quotient.mk (MulAction.orbitRel H (X ⊕ Y)) (Sum.inr y))
        (fun _ _ ⟨h, hh⟩ => Quotient.sound ⟨h, congrArg Sum.inr hh⟩)
  left_inv q := by
    refine Quotient.inductionOn q fun z => ?_
    cases z <;> rfl
  right_inv q := by
    cases q with
    | inl q => refine Quotient.inductionOn q fun x => rfl
    | inr q => refine Quotient.inductionOn q fun y => rfl

theorem FiniteOrbitData.sum {H : Type u} [Group H] {X Y : Type u}
    [MulAction H X] [MulAction H Y]
    (dX : FiniteOrbitData H X) (dY : FiniteOrbitData H Y) :
    FiniteOrbitData H (X ⊕ Y) where
  finiteOrbits := by
    have : Finite (MulAction.orbitRel.Quotient H X) := dX.finiteOrbits
    have : Finite (MulAction.orbitRel.Quotient H Y) := dY.finiteOrbits
    exact Finite.of_equiv _ (orbitQuotSumEquiv H X Y).symm
  finiteStab
    | Sum.inl x => by
      have := dX.finiteStab x
      refine Finite.of_equiv (MulAction.stabilizer H x)
        { toFun := fun s => ⟨s.1, congrArg Sum.inl s.2⟩
          invFun := fun s => ⟨s.1, Sum.inl.inj s.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    | Sum.inr y => by
      have := dY.finiteStab y
      refine Finite.of_equiv (MulAction.stabilizer H y)
        { toFun := fun s => ⟨s.1, congrArg Sum.inr s.2⟩
          invFun := fun s => ⟨s.1, Sum.inr.inj s.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

lemma trH_id_sum {H : Type u} [Group H] {X Y : Type u}
    [MulAction H X] [MulAction H Y]
    (dX : FiniteOrbitData H X) (dY : FiniteOrbitData H Y) :
    trH (dX.sum dY) (ContinuousLinearMap.id ℝ (L2 (X ⊕ Y))) =
      trH dX (ContinuousLinearMap.id ℝ (L2 X)) + trH dY (ContinuousLinearMap.id ℝ (L2 Y)) := by
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := @Fintype.ofFinite _ dX.finiteOrbits
  let _ : Fintype (MulAction.orbitRel.Quotient H Y) := @Fintype.ofFinite _ dY.finiteOrbits
  let _ : Fintype (MulAction.orbitRel.Quotient H (X ⊕ Y)) :=
    @Fintype.ofFinite _ (dX.sum dY).finiteOrbits
  rw [trH_id, trH_id, trH_id, tsum_fintype, tsum_fintype, tsum_fintype]
  have heqv := Fintype.sum_equiv (orbitQuotSumEquiv H X Y)
    (fun q : MulAction.orbitRel.Quotient H (X ⊕ Y) =>
      1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ))
    (fun s => match s with
      | Sum.inl q => 1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)
      | Sum.inr q => 1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ))
    (by
      intro q
      have hq_out := Quotient.out_eq q
      cases hz : q.out with
      | inl x =>
        have hq' : orbitQuotSumEquiv H X Y q = Sum.inl (Quotient.mk (MulAction.orbitRel H X) x) := by
          rw [← hq_out, hz]; rfl
        rw [hq']
        dsimp only
        have hrel : MulAction.orbitRel H X (Quotient.mk (MulAction.orbitRel H X) x).out x :=
          Quotient.exact (Quotient.out_eq _)
        rcases hrel with ⟨h, hh⟩
        have hcard1 : Nat.card (MulAction.stabilizer H (Sum.inl x : X ⊕ Y)) =
            Nat.card (MulAction.stabilizer H x) := by
          refine Nat.card_congr
            { toFun := fun s => ⟨s.1, Sum.inl.inj s.2⟩
              invFun := fun s => ⟨s.1, congrArg Sum.inl s.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hcard2 : Nat.card (MulAction.stabilizer H (Quotient.mk (MulAction.orbitRel H X) x).out) =
            Nat.card (MulAction.stabilizer H x) := by
          rw [← hh, card_stabilizer_smul]
        rw [hcard1, hcard2]
      | inr y =>
        have hq' : orbitQuotSumEquiv H X Y q = Sum.inr (Quotient.mk (MulAction.orbitRel H Y) y) := by
          rw [← hq_out, hz]; rfl
        rw [hq']
        dsimp only
        have hrel : MulAction.orbitRel H Y (Quotient.mk (MulAction.orbitRel H Y) y).out y :=
          Quotient.exact (Quotient.out_eq _)
        rcases hrel with ⟨h, hh⟩
        have hcard1 : Nat.card (MulAction.stabilizer H (Sum.inr y : X ⊕ Y)) =
            Nat.card (MulAction.stabilizer H y) := by
          refine Nat.card_congr
            { toFun := fun s => ⟨s.1, Sum.inr.inj s.2⟩
              invFun := fun s => ⟨s.1, congrArg Sum.inr s.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hcard2 : Nat.card (MulAction.stabilizer H (Quotient.mk (MulAction.orbitRel H Y) y).out) =
            Nat.card (MulAction.stabilizer H y) := by
          rw [← hh, card_stabilizer_smul]
        rw [hcard1, hcard2])
  rw [heqv, Fintype.sum_sum_type]

theorem FiniteOrbitData.self (H : Type u) [Group H] : FiniteOrbitData H H where
  finiteOrbits := by
    have hsub : Subsingleton (MulAction.orbitRel.Quotient H H) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
        Quotient.sound ⟨x * y⁻¹, by simp [smul_eq_mul]⟩⟩
    exact Finite.of_subsingleton
  finiteStab x := by
    have hsub : Subsingleton (MulAction.stabilizer H x) :=
      ⟨fun a b => Subtype.ext (mul_right_cancel (a.2.trans b.2.symm))⟩
    exact Finite.of_subsingleton

lemma trH_id_self (H : Type u) [Group H] :
    trH (FiniteOrbitData.self H) (ContinuousLinearMap.id ℝ (L2 H)) = 1 := by
  let _ : Fintype (MulAction.orbitRel.Quotient H H) :=
    @Fintype.ofFinite _ (FiniteOrbitData.self H).finiteOrbits
  rw [trH_id, tsum_fintype]
  have huniq : Unique (MulAction.orbitRel.Quotient H H) :=
    { default := Quotient.mk (MulAction.orbitRel H H) 1
      uniq := fun q => Quotient.inductionOn q fun x =>
        Quotient.sound ⟨x, by simp [smul_eq_mul]⟩ }
  rw [Fintype.sum_unique]
  have hcard : Nat.card (MulAction.stabilizer H (default : MulAction.orbitRel.Quotient H H).out) =
      1 := by
    have huniqS : Unique (MulAction.stabilizer H
        (default : MulAction.orbitRel.Quotient H H).out) :=
      { default := 1
        uniq := fun s => Subtype.ext (by
          have hs : s.1 * (default : MulAction.orbitRel.Quotient H H).out =
              (default : MulAction.orbitRel.Quotient H H).out := s.2
          exact mul_eq_right.1 hs) }
    exact Nat.card_unique
  rw [hcard]
  norm_num

/-! ### Coercive inverse `M* M + ε I` and regularized exact-sequence trace inequality -/

lemma coercive_bijective {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε) :
    let L : E →L[ℝ] E := (ContinuousLinearMap.adjoint M).comp M + ε • ContinuousLinearMap.id ℝ E
    Function.Bijective L := by
  intro L
  have hinner : ∀ x : E, @inner ℝ _ _ (L x) x = ‖M x‖ ^ 2 + ε * ‖x‖ ^ 2 := fun x => by
    change @inner ℝ _ _ (ContinuousLinearMap.adjoint M (M x) + ε • x) x = _
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hbound : ∀ x : E, ε * ‖x‖ ≤ ‖L x‖ := fun x => by
    have h1 : ε * ‖x‖ ^ 2 ≤ @inner ℝ _ _ (L x) x := by
      rw [hinner]
      linarith [sq_nonneg ‖M x‖]
    have h2 : @inner ℝ _ _ (L x) x ≤ ‖L x‖ * ‖x‖ := real_inner_le_norm (L x) x
    by_cases hx : ‖x‖ = 0
    · rw [hx, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      nlinarith
  have hinj : Function.Injective L := by
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hbound (x - y)
    rw [hsub, norm_zero] at hle
    have h0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hclosed : IsClosed (LinearMap.range L.toLinearMap : Set E) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose x hx using hu
    have hxcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      have hlcauchy : CauchySeq u := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at hlcauchy
      obtain ⟨N, hN⟩ := hlcauchy (ε * δ) (mul_pos hε hδ)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist : ‖L (x m - x n)‖ < ε * δ := by
        have hd := hN m hm n hn
        rw [dist_eq_norm, ← hx m, ← hx n] at hd
        simpa [map_sub] using hd
      have hb := hbound (x m - x n)
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hLx : Filter.Tendsto (fun n => L (x n)) Filter.atTop (nhds (L x₀)) :=
      (L.continuous.tendsto x₀).comp hx₀
    have heq : (fun n => L (x n)) = u := funext hx
    rw [heq] at hLx
    exact ⟨x₀, tendsto_nhds_unique hLx hlim⟩
  have hsurj : Function.Surjective L := by
    have : CompleteSpace (LinearMap.range L.toLinearMap) := hclosed.completeSpace_coe
    intro y
    have hbot : (LinearMap.range L.toLinearMap)ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      have h0 : @inner ℝ _ _ (L z) z = 0 := hz (L z) ⟨z, rfl⟩
      rw [hinner] at h0
      have hsq : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖M z‖, sq_nonneg ‖z‖]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have htop : LinearMap.range L.toLinearMap = ⊤ := by
      rw [← (LinearMap.range L.toLinearMap).orthogonal_orthogonal, hbot,
        Submodule.bot_orthogonal_eq_top]
    have hy : y ∈ LinearMap.range L.toLinearMap := by rw [htop]; trivial
    exact hy
  exact ⟨hinj, hsurj⟩

noncomputable def coerciveEquiv {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε) : E ≃L[ℝ] E :=
  let L : E →L[ℝ] E := (ContinuousLinearMap.adjoint M).comp M + ε • ContinuousLinearMap.id ℝ E
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective L.toLinearMap (coercive_bijective M hε)
  have hbound : ∀ x : E, ε * ‖x‖ ≤ ‖L x‖ := fun x => by
    have hinner : @inner ℝ _ _ (L x) x = ‖M x‖ ^ 2 + ε * ‖x‖ ^ 2 := by
      change @inner ℝ _ _ (ContinuousLinearMap.adjoint M (M x) + ε • x) x = _
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 : ε * ‖x‖ ^ 2 ≤ @inner ℝ _ _ (L x) x := by rw [hinner]; linarith [sq_nonneg ‖M x‖]
    have h2 : @inner ℝ _ _ (L x) x ≤ ‖L x‖ * ‖x‖ := real_inner_le_norm (L x) x
    by_cases hx : ‖x‖ = 0
    · rw [hx, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      nlinarith
  { e with
    continuous_toFun := L.continuous
    continuous_invFun :=
      (e.symm.toLinearMap.mkContinuous ε⁻¹ fun y => by
        have hb := hbound (e.symm y)
        have hLy : L (e.symm y) = y := e.apply_symm_apply y
        rw [hLy] at hb
        have hpos : 0 < ε⁻¹ := inv_pos.2 hε
        calc ‖e.symm y‖ = ε⁻¹ * (ε * ‖e.symm y‖) := by field_simp [hε.ne']
          _ ≤ ε⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hb hpos.le).continuous }

lemma coerciveEquiv_apply {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε) (x : E) :
    coerciveEquiv M hε x = ContinuousLinearMap.adjoint M (M x) + ε • x := rfl

lemma coerciveEquiv_symm_norm_le {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε) (y : E) :
    ‖(coerciveEquiv M hε).symm y‖ ≤ ε⁻¹ * ‖y‖ := by
  let x := (coerciveEquiv M hε).symm y
  have hxy : ContinuousLinearMap.adjoint M (M x) + ε • x = y :=
    (coerciveEquiv M hε).apply_symm_apply y
  have hinner : ‖M x‖ ^ 2 + ε * ‖x‖ ^ 2 = @inner ℝ _ _ y x := by
    rw [← hxy, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hle : ε * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    have hcs := real_inner_le_norm y x
    linarith [sq_nonneg ‖M x‖]
  by_cases hx : ‖x‖ = 0
  · rw [show ‖(coerciveEquiv M hε).symm y‖ = 0 from hx]
    exact mul_nonneg (inv_nonneg.2 hε.le) (norm_nonneg y)
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hmul : ε * ‖x‖ ≤ ‖y‖ := by nlinarith
    calc ‖x‖ = ε⁻¹ * (ε * ‖x‖) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hε.le)

lemma coerciveEquiv_symm_inner_nonneg {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε) (y : E) :
    0 ≤ @inner ℝ _ _ ((coerciveEquiv M hε).symm y) y := by
  let x := (coerciveEquiv M hε).symm y
  have hxy : ContinuousLinearMap.adjoint M (M x) + ε • x = y :=
    (coerciveEquiv M hε).apply_symm_apply y
  rw [real_inner_comm]
  change 0 ≤ @inner ℝ _ _ y x
  rw [← hxy, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖M x‖, sq_nonneg ‖x‖]

lemma coerciveEquiv_symm_selfAdjoint {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε) (a b : E) :
    @inner ℝ _ _ ((coerciveEquiv M hε).symm a) b =
      @inner ℝ _ _ a ((coerciveEquiv M hε).symm b) := by
  let a' := (coerciveEquiv M hε).symm a
  let b' := (coerciveEquiv M hε).symm b
  have ha : ContinuousLinearMap.adjoint M (M a') + ε • a' = a :=
    (coerciveEquiv M hε).apply_symm_apply a
  have hb : ContinuousLinearMap.adjoint M (M b') + ε • b' = b :=
    (coerciveEquiv M hε).apply_symm_apply b
  change @inner ℝ _ _ a' b = @inner ℝ _ _ a b'
  rw [← hb, ← ha, inner_add_right, inner_add_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_right, real_inner_smul_left]

noncomputable def regB {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (S : E₁ →L[ℝ] E₂) {ε : ℝ} (hε : 0 < ε) : E₂ →L[ℝ] E₂ :=
  S.comp (((coerciveEquiv S hε).symm.toContinuousLinearMap).comp (ContinuousLinearMap.adjoint S))

noncomputable def regA {E₂ E₃ : Type u} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    (T : E₂ →L[ℝ] E₃) {ε : ℝ} (hε : 0 < ε) : E₂ →L[ℝ] E₂ :=
  ((coerciveEquiv T hε).symm.toContinuousLinearMap).comp ((ContinuousLinearMap.adjoint T).comp T)

lemma trH_regB_le {H : Type u} [Group H] {X₁ X₂ : Type u} [MulAction H X₁] [MulAction H X₂]
    (d₁ : FiniteOrbitData H X₁) (d₂ : FiniteOrbitData H X₂)
    (S : L2 X₁ →L[ℝ] L2 X₂) (hS : IsEquivH (H := H) S) {ε : ℝ} (hε : 0 < ε) :
    trH d₂ (regB S hε) ≤ trH d₁ (ContinuousLinearMap.id ℝ (L2 X₁)) := by
  have hLS : IsEquivH (H := H) (coerciveEquiv S hε).toContinuousLinearMap :=
    (hS.adjoint.comp hS).add (IsEquivH.smul ε IsEquivH.id)
  have hLS_inv : IsEquivH (H := H) (coerciveEquiv S hε).symm.toContinuousLinearMap :=
    IsEquivH.symm (coerciveEquiv S hε) hLS
  rw [regB, trH_comp_comm d₂ d₁ S _ hS (hLS_inv.comp hS.adjoint)]
  refine trH_le_of_inner_le d₁ _ _ fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe]
  have hident : (coerciveEquiv S hε).symm (ContinuousLinearMap.adjoint S (S x)) =
      x - ε • (coerciveEquiv S hε).symm x := by
    apply (coerciveEquiv S hε).injective
    rw [(coerciveEquiv S hε).apply_symm_apply, map_sub, map_smul,
      (coerciveEquiv S hε).apply_symm_apply, coerciveEquiv_apply]
    abel
  rw [hident, inner_sub_left, real_inner_smul_left]
  have hnn := coerciveEquiv_symm_inner_nonneg S hε x
  nlinarith

lemma trH_regA_le {H : Type u} [Group H] {X₂ X₃ : Type u} [MulAction H X₂] [MulAction H X₃]
    (d₂ : FiniteOrbitData H X₂) (d₃ : FiniteOrbitData H X₃)
    (T : L2 X₂ →L[ℝ] L2 X₃) (hT : IsEquivH (H := H) T) {ε : ℝ} (hε : 0 < ε) :
    trH d₂ (regA T hε) ≤ trH d₃ (ContinuousLinearMap.id ℝ (L2 X₃)) := by
  have hLT : IsEquivH (H := H) (coerciveEquiv T hε).toContinuousLinearMap :=
    (hT.adjoint.comp hT).add (IsEquivH.smul ε IsEquivH.id)
  have hLT_inv : IsEquivH (H := H) (coerciveEquiv T hε).symm.toContinuousLinearMap :=
    IsEquivH.symm (coerciveEquiv T hε) hLT
  have hreassoc : regA T hε =
      (((coerciveEquiv T hε).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.adjoint T)).comp T := by
    ext v; rfl
  rw [hreassoc, trH_comp_comm d₂ d₃ _ T (hLT_inv.comp hT.adjoint) hT]
  refine trH_le_of_inner_le d₃ _ _ fun y => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq]
  let x := (coerciveEquiv T hε).symm (ContinuousLinearMap.adjoint T y)
  have hxy : ContinuousLinearMap.adjoint T (T x) + ε • x = ContinuousLinearMap.adjoint T y :=
    (coerciveEquiv T hε).apply_symm_apply _
  have hin : @inner ℝ _ _ (T x) y = ‖T x‖ ^ 2 + ε * ‖x‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hxy, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsq : 0 ≤ ‖y - T x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm] at hsq
  change @inner ℝ _ _ (T x) y ≤ ‖y‖ ^ 2
  nlinarith [sq_nonneg ‖x‖]

lemma regB_inner_lower {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (S : E₁ →L[ℝ] E₂) (u : E₁) (v₀ v₁ : E₂)
    (hu : S u = v₀) (hSadj : ContinuousLinearMap.adjoint S v₁ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ‖v₀‖ ^ 2 - Real.sqrt ε * ‖u‖ * ‖v₀‖ ≤ @inner ℝ _ _ (regB S hε (v₀ + v₁)) (v₀ + v₁) := by
  have hBv₁ : regB S hε v₁ = 0 := by
    simp only [regB, ContinuousLinearMap.comp_apply, hSadj, map_zero]
  have hBv_eq : regB S hε (v₀ + v₁) = regB S hε v₀ := by
    rw [map_add, hBv₁, add_zero]
  have hB_orth : @inner ℝ _ _ (regB S hε v₀) v₁ = 0 := by
    simp only [regB, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, hSadj, inner_zero_right]
  rw [hBv_eq, inner_add_right, hB_orth, add_zero]
  let z := (coerciveEquiv S hε).symm u
  have hzu : ContinuousLinearMap.adjoint S (S z) + ε • z = u :=
    (coerciveEquiv S hε).apply_symm_apply u
  have hdiff : v₀ - regB S hε v₀ = ε • S z := by
    have hstep : (coerciveEquiv S hε).symm (ContinuousLinearMap.adjoint S (S u)) = u - ε • z := by
      apply (coerciveEquiv S hε).injective
      rw [(coerciveEquiv S hε).apply_symm_apply, map_sub, map_smul,
        (coerciveEquiv S hε).apply_symm_apply, coerciveEquiv_apply]
      abel
    simp only [regB, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← hu, hstep,
      map_sub, map_smul, sub_sub_cancel]
  have hSz_sq : ‖S z‖ ^ 2 + ε * ‖z‖ ^ 2 = @inner ℝ _ _ u z := by
    rw [← hzu, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hle_uz : ‖S z‖ ^ 2 + ε * ‖z‖ ^ 2 ≤ ‖u‖ * ‖z‖ :=
    hSz_sq.le.trans (real_inner_le_norm u z)
  have hz_bound : ε * ‖z‖ ≤ ‖u‖ := by
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      nlinarith [sq_nonneg ‖S z‖]
  have hepsSz_sq : ‖ε • S z‖ ^ 2 ≤ ε * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow]
    have h1 : ‖S z‖ ^ 2 ≤ ‖u‖ * ‖z‖ := by nlinarith [sq_nonneg ‖z‖]
    have h2 : ε * ‖S z‖ ^ 2 ≤ ε * (‖u‖ * ‖z‖) := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 : ‖u‖ * (ε * ‖z‖) ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left hz_bound (norm_nonneg u)
    nlinarith [sq_nonneg ‖S z‖]
  have hepsSz : ‖ε • S z‖ ≤ Real.sqrt ε * ‖u‖ := by
    have h1 : ‖ε • S z‖ ^ 2 ≤ (Real.sqrt ε * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le]
      exact hepsSz_sq
    nlinarith [norm_nonneg (ε • S z), mul_nonneg (Real.sqrt_nonneg ε) (norm_nonneg u)]
  have hcs : @inner ℝ _ _ (v₀ - regB S hε v₀) v₀ ≤ Real.sqrt ε * ‖u‖ * ‖v₀‖ := by
    calc @inner ℝ _ _ (v₀ - regB S hε v₀) v₀
        ≤ ‖v₀ - regB S hε v₀‖ * ‖v₀‖ := real_inner_le_norm _ _
      _ = ‖ε • S z‖ * ‖v₀‖ := by rw [hdiff]
      _ ≤ Real.sqrt ε * ‖u‖ * ‖v₀‖ := mul_le_mul_of_nonneg_right hepsSz (norm_nonneg v₀)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hcs
  linarith

lemma regA_inner_lower {E₂ E₃ : Type u} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    (T : E₂ →L[ℝ] E₃) (v₀ v₁ : E₂) (w : E₃) {η : ℝ}
    (hv₀ : T v₀ = 0) (hw : ‖v₁ - ContinuousLinearMap.adjoint T w‖ ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ‖v₁‖ ^ 2 - (η + Real.sqrt ε * ‖w‖) * ‖v₁‖ ≤ @inner ℝ _ _ (regA T hε (v₀ + v₁)) (v₀ + v₁) := by
  have hAv₀ : regA T hε v₀ = 0 := by
    simp only [regA, ContinuousLinearMap.comp_apply, hv₀, map_zero]
  have hAv_eq : regA T hε (v₀ + v₁) = regA T hε v₁ := by
    rw [map_add, hAv₀, zero_add]
  have hLT_v₀ : (coerciveEquiv T hε).symm v₀ = ε⁻¹ • v₀ := by
    apply (coerciveEquiv T hε).injective
    rw [(coerciveEquiv T hε).apply_symm_apply, map_smul, coerciveEquiv_apply, hv₀,
      map_zero, zero_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hA_orth : @inner ℝ _ _ (regA T hε v₁) v₀ = 0 := by
    simp only [regA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [coerciveEquiv_symm_selfAdjoint, hLT_v₀, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, hv₀, inner_zero_right, mul_zero]
  rw [hAv_eq, inner_add_right, hA_orth, zero_add]
  have hdiff_id : ∀ x : E₂, x - regA T hε x = ε • (coerciveEquiv T hε).symm x := fun x => by
    have hstep : regA T hε x = x - ε • (coerciveEquiv T hε).symm x := by
      apply (coerciveEquiv T hε).injective
      simp only [regA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [(coerciveEquiv T hε).apply_symm_apply, map_sub, map_smul,
        (coerciveEquiv T hε).apply_symm_apply, coerciveEquiv_apply]
      abel
    rw [hstep, sub_sub_cancel]
  have hnorm_le1 : ∀ x : E₂, ‖x - regA T hε x‖ ≤ ‖x‖ := fun x => by
    rw [hdiff_id, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖(coerciveEquiv T hε).symm x‖
        ≤ ε * (ε⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left (coerciveEquiv_symm_norm_le T hε x) hε.le
      _ = ‖x‖ := by field_simp [hε.ne']
  have hTw_bound : ‖ContinuousLinearMap.adjoint T w - regA T hε (ContinuousLinearMap.adjoint T w)‖ ≤
      Real.sqrt ε * ‖w‖ := by
    rw [hdiff_id, norm_smul, Real.norm_of_nonneg hε.le]
    let y := (coerciveEquiv T hε).symm (ContinuousLinearMap.adjoint T w)
    have hy : ContinuousLinearMap.adjoint T (T y) + ε • y = ContinuousLinearMap.adjoint T w :=
      (coerciveEquiv T hε).apply_symm_apply _
    have hin : ‖T y‖ ^ 2 + ε * ‖y‖ ^ 2 = @inner ℝ _ _ w (T y) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hy, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hle : ‖T y‖ ^ 2 + ε * ‖y‖ ^ 2 ≤ ‖w‖ * ‖T y‖ :=
      hin.le.trans (real_inner_le_norm w (T y))
    have hTy : ‖T y‖ ≤ ‖w‖ := by
      by_cases h0 : ‖T y‖ = 0
      · rw [h0]; exact norm_nonneg _
      · have hpos : 0 < ‖T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith [sq_nonneg ‖y‖]
    have hsq : (ε * ‖y‖) ^ 2 ≤ (Real.sqrt ε * ‖w‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]
      have h1 : ε * ‖y‖ ^ 2 ≤ ‖w‖ * ‖T y‖ := by nlinarith [sq_nonneg ‖T y‖]
      have h2 : ‖w‖ * ‖T y‖ ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hTy (norm_nonneg w)
      nlinarith [h1, h2]
    nlinarith [mul_nonneg hε.le (norm_nonneg y), mul_nonneg (Real.sqrt_nonneg ε) (norm_nonneg w)]
  have hdiff_v₁ : ‖v₁ - regA T hε v₁‖ ≤ η + Real.sqrt ε * ‖w‖ := by
    have hsplit : v₁ - regA T hε v₁ =
        ((v₁ - ContinuousLinearMap.adjoint T w) -
          regA T hε (v₁ - ContinuousLinearMap.adjoint T w)) +
        (ContinuousLinearMap.adjoint T w - regA T hε (ContinuousLinearMap.adjoint T w)) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖(v₁ - ContinuousLinearMap.adjoint T w) -
            regA T hε (v₁ - ContinuousLinearMap.adjoint T w)‖ +
          ‖ContinuousLinearMap.adjoint T w - regA T hε (ContinuousLinearMap.adjoint T w)‖ :=
          norm_add_le _ _
      _ ≤ ‖v₁ - ContinuousLinearMap.adjoint T w‖ + Real.sqrt ε * ‖w‖ :=
          add_le_add (hnorm_le1 _) hTw_bound
      _ ≤ η + Real.sqrt ε * ‖w‖ := add_le_add hw le_rfl
  have hcs : @inner ℝ _ _ (v₁ - regA T hε v₁) v₁ ≤ (η + Real.sqrt ε * ‖w‖) * ‖v₁‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiff_v₁ (norm_nonneg v₁))
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hcs
  linarith

lemma regB_add_regA_pointwise {E₁ E₂ E₃ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    (S : E₁ →L[ℝ] E₂) (T : E₂ →L[ℝ] E₃)
    (hTS : ∀ u : E₁, T (S u) = 0)
    (hexact : ∀ v : E₂, T v = 0 → ∃ u : E₁, S u = v)
    (v : E₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
      ‖v‖ ^ 2 - δ ≤ @inner ℝ _ _ (regB S hε v) v + @inner ℝ _ _ (regA T hε v) v := by
  let K : Submodule ℝ E₂ := LinearMap.ker T.toLinearMap
  have hKclosed : IsClosed (K : Set E₂) := isClosed_eq T.continuous continuous_const
  have : CompleteSpace K := hKclosed.completeSpace_coe
  have htop : K ⊔ Kᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hv_mem : v ∈ K ⊔ Kᗮ := by rw [htop]; trivial
  obtain ⟨v₀, hv₀, v₁, hv₁, hv_eq⟩ := Submodule.mem_sup.1 hv_mem
  have hv₀_ker : T v₀ = 0 := hv₀
  have hv_orth : @inner ℝ _ _ v₀ v₁ = 0 := hv₁ v₀ hv₀
  have hv_norm : ‖v₀ + v₁‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
    rw [norm_add_sq_real, hv_orth]; ring
  obtain ⟨u, hu⟩ := hexact v₀ hv₀_ker
  have hSadj_v₁ : ContinuousLinearMap.adjoint S v₁ = 0 := by
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hv₁ (S y) (hTS y)
  have hrange_dense :
      Kᗮ ≤ (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).topologicalClosure := by
    have h1 : ((LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).topologicalClosure)ᗮ ≤
        K := by
      intro w hw
      show T w = 0
      apply ext_inner_right ℝ
      intro y
      rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      exact hw (ContinuousLinearMap.adjoint T y) (Submodule.le_topologicalClosure _ ⟨y, rfl⟩)
    have h2 := Submodule.orthogonal_le h1
    have : CompleteSpace (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).topologicalClosure :=
      (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).isClosed_topologicalClosure.completeSpace_coe
    rwa [Submodule.orthogonal_orthogonal] at h2
  have hv₁_cl : v₁ ∈ closure (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap : Set E₂) :=
    hrange_dense hv₁
  let η : ℝ := δ / (4 * (‖v₁‖ + 1))
  have hη : 0 < η := by positivity
  rw [Metric.mem_closure_iff] at hv₁_cl
  obtain ⟨_, ⟨w, rfl⟩, hzw⟩ := hv₁_cl η hη
  have hw_dist : ‖v₁ - ContinuousLinearMap.adjoint T w‖ ≤ η := by
    have : ‖v₁ - ContinuousLinearMap.adjoint T w‖ < η := by simpa [dist_eq_norm] using hzw
    exact this.le
  let M : ℝ := ‖u‖ * ‖v₀‖ + ‖w‖ * ‖v₁‖ + 1
  have hM : 0 < M := by positivity
  let ε₀ : ℝ := (δ / (4 * M)) ^ 2
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  have hsqrt : Real.sqrt ε ≤ δ / (4 * M) := by
    calc Real.sqrt ε ≤ Real.sqrt ε₀ := Real.sqrt_le_sqrt hle
      _ = δ / (4 * M) := Real.sqrt_sq (by positivity)
  have hterm1 : Real.sqrt ε * ‖u‖ * ‖v₀‖ + Real.sqrt ε * ‖w‖ * ‖v₁‖ ≤ δ / 4 := by
    have hleM : ‖u‖ * ‖v₀‖ + ‖w‖ * ‖v₁‖ ≤ M := by linarith
    calc Real.sqrt ε * ‖u‖ * ‖v₀‖ + Real.sqrt ε * ‖w‖ * ‖v₁‖
        = Real.sqrt ε * (‖u‖ * ‖v₀‖ + ‖w‖ * ‖v₁‖) := by ring
      _ ≤ (δ / (4 * M)) * M := mul_le_mul hsqrt hleM (by positivity) (by positivity)
      _ = δ / 4 := by field_simp [hM.ne']
  have hterm2 : η * ‖v₁‖ ≤ δ / 4 := by
    have h1 : ‖v₁‖ ≤ ‖v₁‖ + 1 := by linarith
    calc η * ‖v₁‖ = (δ / (4 * (‖v₁‖ + 1))) * ‖v₁‖ := rfl
      _ ≤ (δ / (4 * (‖v₁‖ + 1))) * (‖v₁‖ + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ / 4 := by
          have hne : (‖v₁‖ + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  rw [← hv_eq]
  have hB := regB_inner_lower S u v₀ v₁ hu hSadj_v₁ hε
  have hA := regA_inner_lower T v₀ v₁ w hv₀_ker hw_dist hε
  linarith

lemma trH_exact_ineq {H : Type u} [Group H]
    {X₁ X₂ X₃ : Type u} [MulAction H X₁] [MulAction H X₂] [MulAction H X₃]
    (d₁ : FiniteOrbitData H X₁) (d₂ : FiniteOrbitData H X₂) (d₃ : FiniteOrbitData H X₃)
    (S : L2 X₁ →L[ℝ] L2 X₂) (T : L2 X₂ →L[ℝ] L2 X₃)
    (hS : IsEquivH (H := H) S) (hT : IsEquivH (H := H) T)
    (hTS : ∀ u : L2 X₁, T (S u) = 0)
    (hexact : ∀ v : L2 X₂, T v = 0 → ∃ u : L2 X₁, S u = v) :
    trH d₂ (ContinuousLinearMap.id ℝ (L2 X₂)) ≤
      trH d₁ (ContinuousLinearMap.id ℝ (L2 X₁)) +
        trH d₃ (ContinuousLinearMap.id ℝ (L2 X₃)) := by
  let _ : Fintype (MulAction.orbitRel.Quotient H X₂) := @Fintype.ofFinite _ d₂.finiteOrbits
  refine le_of_forall_pos_le_add fun η hη => ?_
  by_cases hEmpty : IsEmpty (MulAction.orbitRel.Quotient H X₂)
  · have htr0 : trH d₂ (ContinuousLinearMap.id ℝ (L2 X₂)) = 0 := by
      rw [trH_id, tsum_fintype]
      exact Finset.sum_eq_zero fun q _ => hEmpty.elim q
    have h1nn : 0 ≤ trH d₁ (ContinuousLinearMap.id ℝ (L2 X₁)) := by
      let _ : Fintype (MulAction.orbitRel.Quotient H X₁) := @Fintype.ofFinite _ d₁.finiteOrbits
      rw [trH_id, tsum_fintype]; exact Finset.sum_nonneg fun _ _ => by positivity
    have h3nn : 0 ≤ trH d₃ (ContinuousLinearMap.id ℝ (L2 X₃)) := by
      let _ : Fintype (MulAction.orbitRel.Quotient H X₃) := @Fintype.ofFinite _ d₃.finiteOrbits
      rw [trH_id, tsum_fintype]; exact Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · rw [not_isEmpty_iff] at hEmpty
    let N : ℝ := (Fintype.card (MulAction.orbitRel.Quotient H X₂) : ℝ)
    have hN : 0 < N := Nat.cast_pos.2 (Fintype.card_pos (α := MulAction.orbitRel.Quotient H X₂))
    have hchoose : ∀ q : MulAction.orbitRel.Quotient H X₂,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
          ‖delta q.out‖ ^ 2 - η / N ≤
            @inner ℝ _ _ (regB S hε (delta q.out)) (delta q.out) +
              @inner ℝ _ _ (regA T hε (delta q.out)) (delta q.out) := fun q =>
      regB_add_regA_pointwise S T hTS hexact (delta q.out) (div_pos hη hN)
    choose εfun hεfun_pos hεfun_spec using hchoose
    have huniv_ne : (Finset.univ : Finset (MulAction.orbitRel.Quotient H X₂)).Nonempty :=
      Finset.univ_nonempty
    let ε : ℝ := (Finset.univ.image εfun).min' (huniv_ne.image εfun)
    have hε_pos : 0 < ε := by
      have hmem : ε ∈ Finset.univ.image εfun := Finset.min'_mem _ _
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨q, _, hq⟩
      rw [← hq]
      exact hεfun_pos q
    have hε_le : ∀ q, ε ≤ εfun q := fun q =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    have hsum_le : trH d₂ (ContinuousLinearMap.id ℝ (L2 X₂)) ≤
        trH d₂ (regB S hε_pos) + trH d₂ (regA T hε_pos) + η := by
      rw [← trH_add, trH_eq_sum, trH_eq_sum]
      have hbound_sum :
          ∑ q : MulAction.orbitRel.Quotient H X₂,
              (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) *
                @inner ℝ _ _ (ContinuousLinearMap.id ℝ (L2 X₂) (delta q.out)) (delta q.out) ≤
          ∑ q : MulAction.orbitRel.Quotient H X₂,
              ((1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) *
                @inner ℝ _ _ ((regB S hε_pos + regA T hε_pos) (delta q.out)) (delta q.out) +
                  η / N) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have : Finite (MulAction.stabilizer H q.out) := d₂.finiteStab q.out
        have hw_pos : 0 < 1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ) := by
          have hc : 0 < Nat.card (MulAction.stabilizer H q.out) := Nat.card_pos
          positivity
        have hw_le1 : 1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ) ≤ 1 := by
          have hc : (1 : ℝ) ≤ (Nat.card (MulAction.stabilizer H q.out) : ℝ) := by
            exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer H q.out))
          rw [div_le_one (by linarith)]
          exact hc
        have hpt := hεfun_spec q ε hε_pos (hε_le q)
        change _ * @inner ℝ _ _ (delta q.out) (delta q.out) ≤
          _ * @inner ℝ _ _ (regB S hε_pos (delta q.out) + regA T hε_pos (delta q.out))
            (delta q.out) + η / N
        rw [real_inner_self_eq_norm_sq, inner_add_left]
        have h1 : (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) * ‖delta q.out‖ ^ 2 ≤
            (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) *
              (@inner ℝ _ _ (regB S hε_pos (delta q.out)) (delta q.out) +
                @inner ℝ _ _ (regA T hε_pos (delta q.out)) (delta q.out) + η / N) :=
          mul_le_mul_of_nonneg_left (by linarith) hw_pos.le
        have h2 : (1 / (Nat.card (MulAction.stabilizer H q.out) : ℝ)) * (η / N) ≤ η / N := by
          nlinarith [div_pos hη hN]
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbound_sum
      have hNcancel : N * (η / N) = η := by field_simp [hN.ne']
      rwa [show (Fintype.card (MulAction.orbitRel.Quotient H X₂) : ℝ) = N from rfl,
        hNcancel] at hbound_sum
    linarith [hsum_le, trH_regB_le d₁ d₂ S hS hε_pos, trH_regA_le d₂ d₃ T hT hε_pos]

end HTrace

end MO223747


-- === MO223747/CocycleSeq.lean ===

open OMA.S_mo_223747

namespace MO223747

section CosetTrace

universe u

variable {G : Type u} [Group G] (H : Subgroup G) (K : Subgroup G)

structure CosetH (H : Subgroup G) (K : Subgroup G) : Type u where
  val : G ⧸ K

instance : MulAction H (CosetH H K) where
  smul h x := ⟨h.1 • x.val⟩
  one_smul x := by cases x; exact congrArg CosetH.mk (one_smul G _)
  mul_smul h₁ h₂ x := by cases x; exact congrArg CosetH.mk (mul_smul h₁.1 h₂.1 _)

structure GuardedCosetH (H : Subgroup G) (K : Subgroup G) : Type u where
  val : G ⧸ K
  fin : Finite K

instance : MulAction H (GuardedCosetH H K) where
  smul h x := ⟨h.1 • x.val, x.fin⟩
  one_smul x := by cases x; exact congrArg (GuardedCosetH.mk · _) (one_smul G _)
  mul_smul h₁ h₂ x := by cases x; exact congrArg (GuardedCosetH.mk · _) (mul_smul h₁.1 h₂.1 _)

/-! ### Orbit-stabilizer trace formula for `CosetH H K` -/

noncomputable def cosetHProj (H K : Subgroup G) :
    (G ⧸ H) → MulAction.orbitRel.Quotient H (CosetH H K) :=
  Quotient.lift
    (fun g : G => Quotient.mk (MulAction.orbitRel H (CosetH H K)) ⟨QuotientGroup.mk g⁻¹⟩)
    fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ H := by simpa [QuotientGroup.leftRel_apply] using hrel
      refine Quotient.sound ⟨⟨g₁⁻¹ * g₂, hmem⟩, ?_⟩
      change CosetH.mk ((g₁⁻¹ * g₂) • QuotientGroup.mk g₂⁻¹) = CosetH.mk (QuotientGroup.mk g₁⁻¹)
      congr 1
      change (QuotientGroup.mk ((g₁⁻¹ * g₂) * g₂⁻¹) : G ⧸ K) = QuotientGroup.mk g₁⁻¹
      rw [mul_inv_cancel_right]

lemma cosetHProj_surjective (H K : Subgroup G) : Function.Surjective (cosetHProj H K) := by
  intro q
  refine Quotient.inductionOn q fun x => ?_
  cases x with
  | mk c =>
    refine Quotient.inductionOn c fun g => ?_
    refine ⟨QuotientGroup.mk g⁻¹, ?_⟩
    change Quotient.mk (MulAction.orbitRel H (CosetH H K)) ⟨QuotientGroup.mk (g⁻¹)⁻¹⟩ = _
    rw [inv_inv]

noncomputable def stabilizer_cosetH_equiv (H K : Subgroup G) (g : G) :
    MulAction.stabilizer H (⟨QuotientGroup.mk g⟩ : CosetH H K) ≃
      ({ k : K // g * k.1 * g⁻¹ ∈ H } : Type u) where
  toFun s :=
    have hs : (QuotientGroup.mk (s.1.1 * g) : G ⧸ K) = QuotientGroup.mk g :=
      congrArg CosetH.val s.2
    have hmem : g⁻¹ * (s.1.1 * g) ∈ K := by
      have h1 := QuotientGroup.eq.1 hs
      have h2 : (s.1.1 * g)⁻¹ * g ∈ K := h1
      have h3 := K.inv_mem h2
      simpa [mul_assoc] using h3
    ⟨⟨g⁻¹ * (s.1.1 * g), hmem⟩, by
      have hsimp : g * (g⁻¹ * (s.1.1 * g)) * g⁻¹ = s.1.1 := by group
      rw [hsimp]
      exact s.1.2⟩
  invFun k :=
    ⟨⟨g * k.1.1 * g⁻¹, k.2⟩, by
      change CosetH.mk ((g * k.1.1 * g⁻¹) • QuotientGroup.mk g) = CosetH.mk (QuotientGroup.mk g)
      congr 1
      change (QuotientGroup.mk ((g * k.1.1 * g⁻¹) * g) : G ⧸ K) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      have hsimp : (g * k.1.1 * g⁻¹ * g)⁻¹ * g = k.1.1⁻¹ := by group
      rw [hsimp]
      exact K.inv_mem k.1.2⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    group
  right_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    group

theorem finiteOrbitData_cosetH (H K : Subgroup G) [H.FiniteIndex] [Finite K] :
    FiniteOrbitData H (CosetH H K) where
  finiteOrbits := by
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    exact Finite.of_surjective (cosetHProj H K) (cosetHProj_surjective H K)
  finiteStab x := by
    cases x with
    | mk c =>
      refine Quotient.inductionOn c fun g => ?_
      exact Finite.of_equiv _ (stabilizer_cosetH_equiv H K g).symm

lemma card_fiber_mul_card_stab (H K : Subgroup G) [H.FiniteIndex] [Finite K]
    (q : MulAction.orbitRel.Quotient H (CosetH H K)) :
    Nat.card { y : G ⧸ H // cosetHProj H K y = q } *
        Nat.card (MulAction.stabilizer H q.out) = Nat.card K := by
  have hq_out := Quotient.out_eq q
  cases hx : q.out with
  | mk c =>
    refine Quotient.inductionOn c (fun g hg => ?_) hx
    let g₀ : G := g
    let SK : Subgroup K :=
      { carrier := { k : K | g₀ * k.1 * g₀⁻¹ ∈ H }
        mul_mem' := fun {a b} ha hb => by
          change g₀ * (a * b).1 * g₀⁻¹ ∈ H
          have hmul : g₀ * (a.1 * b.1) * g₀⁻¹ = (g₀ * a.1 * g₀⁻¹) * (g₀ * b.1 * g₀⁻¹) := by group
          rw [Subgroup.coe_mul, hmul]
          exact H.mul_mem ha hb
        one_mem' := by
          change g₀ * (1 : K).1 * g₀⁻¹ ∈ H
          simp only [OneMemClass.coe_one, mul_one, mul_inv_cancel]
          exact H.one_mem
        inv_mem' := fun {a} ha => by
          change g₀ * a⁻¹.1 * g₀⁻¹ ∈ H
          have hinv : g₀ * a.1⁻¹ * g₀⁻¹ = (g₀ * a.1 * g₀⁻¹)⁻¹ := by group
          rw [Subgroup.coe_inv, hinv]
          exact H.inv_mem ha }
    have hstab : Nat.card (MulAction.stabilizer H (⟨QuotientGroup.mk g₀⟩ : CosetH H K)) =
        Nat.card SK := Nat.card_congr (stabilizer_cosetH_equiv H K g₀)
    have hfiber : Nat.card { y : G ⧸ H // cosetHProj H K y = q } = SK.index := by
      rw [Subgroup.index_eq_card]
      let φ : (K ⧸ SK) → { y : G ⧸ H // cosetHProj H K y = q } :=
        Quotient.lift
          (fun k : K => ⟨QuotientGroup.mk (k.1 * g₀⁻¹), by
            change Quotient.mk (MulAction.orbitRel H (CosetH H K))
              ⟨QuotientGroup.mk (k.1 * g₀⁻¹)⁻¹⟩ = q
            rw [← hq_out, hg]
            refine Quotient.sound ⟨1, ?_⟩
            change CosetH.mk ((1 : G) • QuotientGroup.mk g₀) =
              CosetH.mk (QuotientGroup.mk (k.1 * g₀⁻¹)⁻¹)
            congr 1
            rw [one_smul, QuotientGroup.eq]
            have hsimp : g₀⁻¹ * (k.1 * g₀⁻¹)⁻¹ = k.1⁻¹ := by group
            rw [hsimp]
            exact K.inv_mem k.2⟩)
          (fun k₁ k₂ hrel => by
            have hmem : k₁⁻¹ * k₂ ∈ SK := by simpa [QuotientGroup.leftRel_apply] using hrel
            apply Subtype.ext
            change (QuotientGroup.mk (k₁.1 * g₀⁻¹) : G ⧸ H) = QuotientGroup.mk (k₂.1 * g₀⁻¹)
            rw [QuotientGroup.eq]
            have hsimp : (k₁.1 * g₀⁻¹)⁻¹ * (k₂.1 * g₀⁻¹) = g₀ * (k₁⁻¹ * k₂).1 * g₀⁻¹ := by
              simp only [Subgroup.coe_mul, Subgroup.coe_inv]
              group
            rw [hsimp]
            exact hmem)
      have hφ_bij : Function.Bijective φ := by
        constructor
        · intro a b hab
          refine Quotient.inductionOn₂ a b (fun k₁ k₂ h => ?_) hab
          have heq : (QuotientGroup.mk (k₁.1 * g₀⁻¹) : G ⧸ H) = QuotientGroup.mk (k₂.1 * g₀⁻¹) :=
            congrArg Subtype.val h
          rw [QuotientGroup.eq] at heq
          apply Quotient.sound
          change (QuotientGroup.leftRel SK) k₁ k₂
          rw [QuotientGroup.leftRel_apply]
          show g₀ * (k₁⁻¹ * k₂).1 * g₀⁻¹ ∈ H
          have hsimp : g₀ * (k₁⁻¹ * k₂).1 * g₀⁻¹ = (k₁.1 * g₀⁻¹)⁻¹ * (k₂.1 * g₀⁻¹) := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv]
            group
          rw [hsimp]
          exact heq
        · rintro ⟨y, hy⟩
          refine Quotient.inductionOn y (fun x hx => ?_) hy
          have hrel : MulAction.orbitRel H (CosetH H K) ⟨QuotientGroup.mk x⁻¹⟩ q.out := by
            apply Quotient.exact
            rw [hq_out]
            exact hx
          rw [hg] at hrel
          rcases hrel with ⟨⟨h, hh⟩, hact⟩
          have hcos : (QuotientGroup.mk (h * g₀) : G ⧸ K) = QuotientGroup.mk x⁻¹ :=
            congrArg CosetH.val hact
          rw [QuotientGroup.eq] at hcos
          let k : K := ⟨(h * g₀)⁻¹ * x⁻¹, hcos⟩
          refine ⟨QuotientGroup.mk k⁻¹, ?_⟩
          apply Subtype.ext
          change (QuotientGroup.mk (k⁻¹.1 * g₀⁻¹) : G ⧸ H) = QuotientGroup.mk x
          rw [QuotientGroup.eq]
          have hsimp : (k⁻¹.1 * g₀⁻¹)⁻¹ * x = h⁻¹ := by
            simp only [Subgroup.coe_inv, k]
            group
          rw [hsimp]
          exact H.inv_mem hh
      exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
    rw [hfiber, hstab]
    exact Subgroup.index_mul_card SK

lemma trH_id_cosetH (H K : Subgroup G) [H.FiniteIndex] [Finite K] :
    trH (finiteOrbitData_cosetH H K) (ContinuousLinearMap.id ℝ (L2 (CosetH H K))) =
      (H.index : ℝ) / (Nat.card K : ℝ) := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Fintype (MulAction.orbitRel.Quotient H (CosetH H K)) :=
    @Fintype.ofFinite _ (finiteOrbitData_cosetH H K).finiteOrbits
  rw [trH_id, tsum_fintype]
  have hKpos : (0 : ℝ) < (Nat.card K : ℝ) := Nat.cast_pos.2 Nat.card_pos
  have hterm : ∀ q : MulAction.orbitRel.Quotient H (CosetH H K),
      (1 : ℝ) / (Nat.card (MulAction.stabilizer H q.out) : ℝ) =
        (Nat.card { y : G ⧸ H // cosetHProj H K y = q } : ℝ) / (Nat.card K : ℝ) := fun q => by
    have : Finite (MulAction.stabilizer H q.out) := (finiteOrbitData_cosetH H K).finiteStab q.out
    have hSpos : (0 : ℝ) < (Nat.card (MulAction.stabilizer H q.out) : ℝ) :=
      Nat.cast_pos.2 Nat.card_pos
    have hmul : (Nat.card { y : G ⧸ H // cosetHProj H K y = q } : ℝ) *
        (Nat.card (MulAction.stabilizer H q.out) : ℝ) = (Nat.card K : ℝ) := by
      exact_mod_cast card_fiber_mul_card_stab H K q
    rw [div_eq_div_iff hSpos.ne' hKpos.ne', one_mul]
    exact hmul.symm
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  have hsum_nat :
      ∑ q : MulAction.orbitRel.Quotient H (CosetH H K),
          Nat.card { y : G ⧸ H // cosetHProj H K y = q } = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    classical
    have heqv := Equiv.sigmaFiberEquiv (cosetHProj H K)
    have hcard := Fintype.card_congr heqv
    rw [Fintype.card_sigma] at hcard
    rw [← hcard]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Nat.card_eq_fintype_card
  exact_mod_cast hsum_nat

theorem finiteOrbitData_guardedCosetH (H K : Subgroup G) [H.FiniteIndex] :
    FiniteOrbitData H (GuardedCosetH H K) := by
  by_cases hK : Finite K
  · let e : GuardedCosetH H K ≃ CosetH H K :=
      { toFun := fun x => ⟨x.val⟩
        invFun := fun x => ⟨x.val, hK⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfd := finiteOrbitData_cosetH H K
    refine ⟨?_, ?_⟩
    · have : Finite (MulAction.orbitRel.Quotient H (CosetH H K)) := hfd.finiteOrbits
      refine Finite.of_equiv (MulAction.orbitRel.Quotient H (CosetH H K))
        { toFun := Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel H (GuardedCosetH H K)) (e.symm x))
            (fun _ _ ⟨h, hh⟩ => Quotient.sound ⟨h, by
              change GuardedCosetH.mk (h.1 • _) _ = _
              exact congrArg (fun z : CosetH H K => GuardedCosetH.mk z.val hK) hh⟩)
          invFun := Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel H (CosetH H K)) (e x))
            (fun _ _ ⟨h, hh⟩ => Quotient.sound ⟨h, by
              exact congrArg (fun z : GuardedCosetH H K => CosetH.mk z.val) hh⟩)
          left_inv := fun q => Quotient.inductionOn q fun _ => rfl
          right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
    · intro x
      have := hfd.finiteStab (e x)
      refine Finite.of_equiv (MulAction.stabilizer H (e x))
        { toFun := fun s => ⟨s.1, by
            cases x
            exact congrArg (fun z : CosetH H K => GuardedCosetH.mk z.val hK) s.2⟩
          invFun := fun s => ⟨s.1, by
            cases x
            exact congrArg (fun z : GuardedCosetH H K => CosetH.mk z.val) s.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  · refine ⟨?_, ?_⟩
    · have hsub : Subsingleton (MulAction.orbitRel.Quotient H (GuardedCosetH H K)) :=
        ⟨fun a => Quotient.inductionOn a fun x => (hK x.fin).elim⟩
      exact Finite.of_subsingleton
    · intro x
      exact (hK x.fin).elim

lemma card_stab_guardedCosetH (H K : Subgroup G) (x : GuardedCosetH H K) :
    Nat.card (MulAction.stabilizer H (⟨x.val⟩ : CosetH H K)) =
      Nat.card (MulAction.stabilizer H x) := by
  cases x with
  | mk v hf =>
    refine Nat.card_congr
      { toFun := fun s => ⟨s.1, congrArg (fun z : CosetH H K => GuardedCosetH.mk z.val hf) s.2⟩
        invFun := fun s => ⟨s.1, congrArg (fun z : GuardedCosetH H K => CosetH.mk z.val) s.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

lemma trH_id_guardedCosetH_of_finite (H K : Subgroup G) [H.FiniteIndex] [Finite K] :
    trH (finiteOrbitData_guardedCosetH H K)
      (ContinuousLinearMap.id ℝ (L2 (GuardedCosetH H K))) =
      (H.index : ℝ) / (Nat.card K : ℝ) := by
  have hK : Finite K := inferInstance
  let e : MulAction.orbitRel.Quotient H (GuardedCosetH H K) ≃
      MulAction.orbitRel.Quotient H (CosetH H K) :=
    { toFun := Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel H (CosetH H K)) ⟨x.val⟩)
        (fun _ _ ⟨h, hh⟩ => Quotient.sound ⟨h, congrArg (fun z : GuardedCosetH H K => CosetH.mk z.val) hh⟩)
      invFun := Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel H (GuardedCosetH H K)) ⟨x.val, hK⟩)
        (fun _ _ ⟨h, hh⟩ => Quotient.sound ⟨h, congrArg (fun z : CosetH H K => GuardedCosetH.mk z.val hK) hh⟩)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  rw [← trH_id_cosetH H K, trH_id, trH_id, ← e.tsum_eq]
  congr 1
  ext q
  have hrel : MulAction.orbitRel H (CosetH H K) (e q).out ⟨q.out.val⟩ := by
    apply Quotient.exact
    rw [Quotient.out_eq]
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rcases hrel with ⟨h, hh⟩
  have hcard1 : Nat.card (MulAction.stabilizer H (e q).out) =
      Nat.card (MulAction.stabilizer H (⟨q.out.val⟩ : CosetH H K)) := by
    rw [← hh, card_stabilizer_smul]
  rw [hcard1, card_stab_guardedCosetH]

lemma trH_id_guardedCosetH_of_infinite (H K : Subgroup G) [H.FiniteIndex] (hK : ¬ Finite K) :
    trH (finiteOrbitData_guardedCosetH H K)
      (ContinuousLinearMap.id ℝ (L2 (GuardedCosetH H K))) = 0 := by
  let _ : Fintype (MulAction.orbitRel.Quotient H (GuardedCosetH H K)) :=
    @Fintype.ofFinite _ (finiteOrbitData_guardedCosetH H K).finiteOrbits
  rw [trH_id, tsum_fintype]
  exact Finset.sum_eq_zero fun q _ => (hK q.out.fin).elim

end CosetTrace

section CocycleExactSeq

universe uA uB uC

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Group A] [Group B] [Group C]
variable (fA : C →* A) (fB : C →* B)

/-! ### Finite-support edge pairing and `L2` bounds -/

noncomputable def pairEdge {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) (α : EdgeT fA fB →₀ ℤ) : ℝ :=
  α.sum fun e z => (z : ℝ) * f ⟨e⟩

lemma pairEdge_zero_right {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) : pairEdge fA fB f 0 = 0 := by
  simp [pairEdge]

lemma pairEdge_add_right {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) (α β : EdgeT fA fB →₀ ℤ) :
    pairEdge fA fB f (α + β) = pairEdge fA fB f α + pairEdge fA fB f β := by
  unfold pairEdge
  rw [Finsupp.sum_add_index']
  · intro e; simp
  · intro e z₁ z₂; push_cast; ring

lemma pairEdge_sub_right {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) (α β : EdgeT fA fB →₀ ℤ) :
    pairEdge fA fB f (α - β) = pairEdge fA fB f α - pairEdge fA fB f β := by
  have h := pairEdge_add_right fA fB f (α - β) β
  rw [sub_add_cancel] at h
  linarith

lemma pairEdge_single {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) (e : EdgeT fA fB) (z : ℤ) :
    pairEdge fA fB f (Finsupp.single e z) = (z : ℝ) * f ⟨e⟩ := by
  unfold pairEdge
  rw [Finsupp.sum_single_index]
  simp

lemma pairEdge_add_left {H : Subgroup (AFP fA fB)}
    (f g : L2 (CosetH H (iC fA fB).range)) (α : EdgeT fA fB →₀ ℤ) :
    pairEdge fA fB (f + g) α = pairEdge fA fB f α + pairEdge fA fB g α := by
  unfold pairEdge Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (α e : ℝ) * (f ⟨e⟩ + g ⟨e⟩) = _
  ring

lemma pairEdge_smul_left {H : Subgroup (AFP fA fB)}
    (c : ℝ) (f : L2 (CosetH H (iC fA fB).range)) (α : EdgeT fA fB →₀ ℤ) :
    pairEdge fA fB (c • f) α = c * pairEdge fA fB f α := by
  unfold pairEdge Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (α e : ℝ) * (c * f ⟨e⟩) = _
  ring

lemma pairEdge_mapDomain_smul {H : Subgroup (AFP fA fB)}
    (h : H) (f : L2 (CosetH H (iC fA fB).range)) (α : EdgeT fA fB →₀ ℤ) :
    pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·) α) =
      pairEdge fA fB (shiftL2 h⁻¹ f) α := by
  unfold pairEdge
  rw [Finsupp.sum_mapDomain_index]
  · refine Finset.sum_congr rfl fun e _ => ?_
    change (α e : ℝ) * f ⟨h.1 • e⟩ = (α e : ℝ) * (shiftL2 h⁻¹ f ⟨e⟩)
    rw [shiftL2_apply]
    have hsmul : (h⁻¹)⁻¹ • (⟨e⟩ : CosetH H (iC fA fB).range) = ⟨h.1 • e⟩ := by
      rw [inv_inv]; rfl
    rw [hsmul]
  · intro e; simp
  · intro e z₁ z₂; push_cast; ring

lemma sum_sq_smul_edge_le [Finite C] {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) (e : EdgeT fA fB) (s : Finset H) :
    ∑ h ∈ s, (f ⟨h.1 • e⟩) ^ 2 ≤ (Nat.card C : ℝ) * ‖f‖ ^ 2 := by
  classical
  have : Finite (iC fA fB).range := Finite.of_surjective _ (iC fA fB).rangeRestrict_surjective
  let proj : H → CosetH H (iC fA fB).range := fun h => ⟨h.1 • e⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := s.image proj)
    (fun h hh => Finset.mem_image_of_mem _ hh)]
  have hfiber_card : ∀ y ∈ s.image proj,
      (s.filter (fun h => proj h = y)).card ≤ Nat.card C := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨h₀, _, rfl⟩
    let fib := s.filter (fun h => proj h = proj h₀)
    have hcard_iC : Nat.card (iC fA fB).range ≤ Nat.card C :=
      Nat.card_le_card_of_surjective _ (iC fA fB).rangeRestrict_surjective
    have hinj : Function.Injective (fun h : fib =>
        (⟨h₀⁻¹ * h.1, by
          have hmem : proj h.1 = proj h₀ := (Finset.mem_filter.1 h.2).2
          have heq : h.1.1 • e = h₀.1 • e := congrArg CosetH.val hmem
          change CosetH.mk ((h₀⁻¹ * h.1).1 • e) = CosetH.mk e
          congr 1
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, heq, inv_smul_smul]⟩ :
          MulAction.stabilizer H (⟨e⟩ : CosetH H (iC fA fB).range))) := by
      intro a b hab
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val hab)
    have hstab_card : Nat.card (MulAction.stabilizer H (⟨e⟩ : CosetH H (iC fA fB).range)) ≤
        Nat.card (iC fA fB).range := by
      refine Quotient.inductionOn e (fun g => ?_)
      have heqv := stabilizer_cosetH_equiv H (iC fA fB).range g
      rw [Nat.card_congr heqv]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have : Finite (MulAction.stabilizer H (⟨e⟩ : CosetH H (iC fA fB).range)) := by
      refine Quotient.inductionOn e (fun g => ?_)
      exact Finite.of_equiv _ (stabilizer_cosetH_equiv H (iC fA fB).range g).symm
    have hfib_le : fib.card ≤ Nat.card (MulAction.stabilizer H (⟨e⟩ : CosetH H (iC fA fB).range)) := by
      have hle := Nat.card_le_card_of_injective _ hinj
      simpa [Nat.card_eq_fintype_card] using hle
    exact hfib_le.trans (hstab_card.trans hcard_iC)
  calc
    ∑ y ∈ s.image proj, ∑ h ∈ s.filter (fun h => proj h = y), (f ⟨h.1 • e⟩) ^ 2
      = ∑ y ∈ s.image proj, ∑ _h ∈ s.filter (fun h => proj h = y), (f y) ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun h hh => ?_
        have hp : proj h = y := (Finset.mem_filter.1 hh).2
        rw [← hp]
    _ = ∑ y ∈ s.image proj, ((s.filter (fun h => proj h = y)).card : ℝ) * (f y) ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ s.image proj, (Nat.card C : ℝ) * (f y) ^ 2 := by
        refine Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hfiber_card y hy)) (sq_nonneg _)
    _ = (Nat.card C : ℝ) * ∑ y ∈ s.image proj, (f y) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (Nat.card C : ℝ) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (L2_sum_sq_le f (s.image proj)) (Nat.cast_nonneg _)

noncomputable def alphaWeight (α : EdgeT fA fB →₀ ℤ) : ℝ :=
  (α.support.card : ℝ) * (∑ e ∈ α.support, ((α e : ℝ) ^ 2)) * (Nat.card C : ℝ)

lemma alphaWeight_nonneg (α : EdgeT fA fB →₀ ℤ) : 0 ≤ alphaWeight fA fB α := by
  unfold alphaWeight
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_sq_pairEdge_smul_le [Finite C] {H : Subgroup (AFP fA fB)}
    (f : L2 (CosetH H (iC fA fB).range)) (α : EdgeT fA fB →₀ ℤ) (s : Finset H) :
    ∑ h ∈ s, (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·) α)) ^ 2 ≤
      alphaWeight fA fB α * ‖f‖ ^ 2 := by
  have hpt : ∀ h : H,
      (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·) α)) ^ 2 ≤
        (α.support.card : ℝ) * ∑ e ∈ α.support, ((α e : ℝ) ^ 2 * (f ⟨h.1 • e⟩) ^ 2) := fun h => by
    have hval : pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·) α) =
        ∑ e ∈ α.support, (α e : ℝ) * f ⟨h.1 • e⟩ := by
      rw [pairEdge_mapDomain_smul]
      unfold pairEdge Finsupp.sum
      refine Finset.sum_congr rfl fun e _ => ?_
      change (α e : ℝ) * (shiftL2 h⁻¹ f ⟨e⟩) = (α e : ℝ) * f ⟨h.1 • e⟩
      rw [shiftL2_apply]
      have hsmul : (h⁻¹)⁻¹ • (⟨e⟩ : CosetH H (iC fA fB).range) = ⟨h.1 • e⟩ := by
        rw [inv_inv]; rfl
      rw [hsmul]
    rw [hval]
    have hcs := sq_sum_le_card_mul_sum_sq (s := α.support)
      (f := fun e => (α e : ℝ) * f ⟨h.1 • e⟩)
    have hsq : ∀ e, ((α e : ℝ) * f ⟨h.1 • e⟩) ^ 2 = (α e : ℝ) ^ 2 * (f ⟨h.1 • e⟩) ^ 2 := fun e => by
      ring
    simp_rw [hsq] at hcs
    exact hcs
  calc
    ∑ h ∈ s, (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·) α)) ^ 2
      ≤ ∑ h ∈ s, ((α.support.card : ℝ) * ∑ e ∈ α.support, ((α e : ℝ) ^ 2 * (f ⟨h.1 • e⟩) ^ 2)) :=
        Finset.sum_le_sum fun h _ => hpt h
    _ = (α.support.card : ℝ) * ∑ h ∈ s, ∑ e ∈ α.support, ((α e : ℝ) ^ 2 * (f ⟨h.1 • e⟩) ^ 2) := by
        rw [Finset.mul_sum]
    _ = (α.support.card : ℝ) * ∑ e ∈ α.support, ((α e : ℝ) ^ 2 * ∑ h ∈ s, (f ⟨h.1 • e⟩) ^ 2) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (α.support.card : ℝ) * ∑ e ∈ α.support, ((α e : ℝ) ^ 2 * ((Nat.card C : ℝ) * ‖f‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (sum_sq_smul_edge_le fA fB f e s) (sq_nonneg _)
    _ = alphaWeight fA fB α * ‖f‖ ^ 2 := by
        unfold alphaWeight
        rw [← Finset.sum_mul]
        ring

/-! ### Splitting `L2 (X ⊕ Y)` into components -/

noncomputable def l2Inl {X Y : Type*} (v : L2 (X ⊕ Y)) : L2 X :=
  ⟨fun x => v (Sum.inl x), memℓp_of_sum_sq_le (C := ‖v‖ ^ 2) fun s => by
    classical
    have hsum : ∑ x ∈ s, (v (Sum.inl x)) ^ 2 =
        ∑ z ∈ s.image Sum.inl, (v z) ^ 2 :=
      (Finset.sum_image (f := fun z => (v z) ^ 2) (fun _ _ _ _ h => Sum.inl.inj h)).symm
    rw [hsum]
    exact L2_sum_sq_le v (s.image Sum.inl)⟩

noncomputable def l2Inr {X Y : Type*} (v : L2 (X ⊕ Y)) : L2 Y :=
  ⟨fun y => v (Sum.inr y), memℓp_of_sum_sq_le (C := ‖v‖ ^ 2) fun s => by
    classical
    have hsum : ∑ y ∈ s, (v (Sum.inr y)) ^ 2 =
        ∑ z ∈ s.image Sum.inr, (v z) ^ 2 :=
      (Finset.sum_image (f := fun z => (v z) ^ 2) (fun _ _ _ _ h => Sum.inr.inj h)).symm
    rw [hsum]
    exact L2_sum_sq_le v (s.image Sum.inr)⟩

lemma norm_l2Inl_sq_le {X Y : Type*} (v : L2 (X ⊕ Y)) : ‖l2Inl v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  refine L2_norm_sq_le_of_sum_sq_le _ fun s => ?_
  classical
  have hsum : ∑ x ∈ s, (v (Sum.inl x)) ^ 2 = ∑ z ∈ s.image Sum.inl, (v z) ^ 2 :=
    (Finset.sum_image (f := fun z => (v z) ^ 2) (fun _ _ _ _ h => Sum.inl.inj h)).symm
  change ∑ x ∈ s, (v (Sum.inl x)) ^ 2 ≤ ‖v‖ ^ 2
  rw [hsum]
  exact L2_sum_sq_le v (s.image Sum.inl)

lemma norm_l2Inr_sq_le {X Y : Type*} (v : L2 (X ⊕ Y)) : ‖l2Inr v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  refine L2_norm_sq_le_of_sum_sq_le _ fun s => ?_
  classical
  have hsum : ∑ y ∈ s, (v (Sum.inr y)) ^ 2 = ∑ z ∈ s.image Sum.inr, (v z) ^ 2 :=
    (Finset.sum_image (f := fun z => (v z) ^ 2) (fun _ _ _ _ h => Sum.inr.inj h)).symm
  change ∑ y ∈ s, (v (Sum.inr y)) ^ 2 ≤ ‖v‖ ^ 2
  rw [hsum]
  exact L2_sum_sq_le v (s.image Sum.inr)

/-! ### Bounded `H`-equivariant operators `S` and `T` -/

abbrev X1 (H : Subgroup (AFP fA fB)) :=
  GuardedCosetH H (iA fA fB).range ⊕ GuardedCosetH H (iB fA fB).range

abbrev X2 (H : Subgroup (AFP fA fB)) :=
  CosetH H (iC fA fB).range ⊕ H

noncomputable def evalA (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H))
    (q : AFP fA fB ⧸ (iA fA fB).range) : ℝ := by
  classical
  exact if h : Finite (iA fA fB).range then u (Sum.inl ⟨q, h⟩) else 0

noncomputable def evalB (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H))
    (q : AFP fA fB ⧸ (iB fA fB).range) : ℝ := by
  classical
  exact if h : Finite (iB fA fB).range then u (Sum.inr ⟨q, h⟩) else 0

lemma sum_sq_evalA_edgeToA_le (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H))
    (s : Finset (CosetH H (iC fA fB).range)) :
    ∑ e ∈ s, (evalA fA fB H u (edgeToA fA fB e.val)) ^ 2 ≤
      (Nat.card (iA fA fB).range : ℝ) * ‖u‖ ^ 2 := by
  classical
  by_cases hA : Finite (iA fA fB).range
  · let proj : CosetH H (iC fA fB).range → GuardedCosetH H (iA fA fB).range :=
      fun e => ⟨edgeToA fA fB e.val, hA⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := s.image proj)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have hfib : ∀ y ∈ s.image proj, (s.filter (fun e => proj e = y)).card ≤
        Nat.card (iA fA fB).range := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨e₀, _, rfl⟩
      cases e₀ with
      | mk c₀ =>
        refine Quotient.inductionOn c₀ fun g₀ => ?_
        let fib := s.filter (fun e => proj e = proj ⟨QuotientGroup.mk g₀⟩)
        have hmap : ∀ e : fib, ∃ a : (iA fA fB).range,
            (QuotientGroup.mk (g₀ * a.1) : EdgeT fA fB) = e.1.val := fun e => by
          have hp : edgeToA fA fB e.1.val = edgeToA fA fB (QuotientGroup.mk g₀) :=
            congrArg GuardedCosetH.val (Finset.mem_filter.1 e.2).2
          cases heval : e.1.val using Quotient.inductionOn with
          | _ g =>
            have hq : (QuotientGroup.mk g : AFP fA fB ⧸ (iA fA fB).range) = QuotientGroup.mk g₀ := by
              rw [heval] at hp; exact hp
            have hmem : g₀⁻¹ * g ∈ (iA fA fB).range := QuotientGroup.eq.1 hq.symm
            refine ⟨⟨g₀⁻¹ * g, hmem⟩, ?_⟩
            rw [mul_inv_cancel_left]
        choose φ hφ using hmap
        have hinj : Function.Injective φ := by
          rintro ⟨⟨v₁⟩, hx₁⟩ ⟨⟨v₂⟩, hx₂⟩ h12
          have hv : v₁ = v₂ := (hφ ⟨⟨v₁⟩, hx₁⟩).symm.trans (by rw [h12]; exact hφ ⟨⟨v₂⟩, hx₂⟩)
          exact Subtype.ext (congrArg CosetH.mk hv)
        have hle := Nat.card_le_card_of_injective φ hinj
        have hcard : Nat.card fib = fib.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        exact hcard ▸ hle
    calc
      ∑ y ∈ s.image proj, ∑ e ∈ s.filter (fun e => proj e = y),
          (evalA fA fB H u (edgeToA fA fB e.val)) ^ 2
        = ∑ y ∈ s.image proj, ∑ _e ∈ s.filter (fun e => proj e = y),
            (u (Sum.inl y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e he => ?_
          have hp : proj e = y := (Finset.mem_filter.1 he).2
          simp only [evalA, hA, ↓reduceDIte]
          rw [← hp]
      _ = ∑ y ∈ s.image proj, ((s.filter (fun e => proj e = y)).card : ℝ) * (u (Sum.inl y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ s.image proj, (Nat.card (iA fA fB).range : ℝ) * (u (Sum.inl y)) ^ 2 := by
          refine Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hfib y hy)) (sq_nonneg _)
      _ = (Nat.card (iA fA fB).range : ℝ) * ∑ y ∈ s.image proj, (u (Sum.inl y)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (Nat.card (iA fA fB).range : ℝ) * ‖u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsum : ∑ y ∈ s.image proj, (u (Sum.inl y)) ^ 2 =
              ∑ z ∈ (s.image proj).image Sum.inl, (u z) ^ 2 :=
            (Finset.sum_image (f := fun z => (u z) ^ 2) (fun _ _ _ _ h => Sum.inl.inj h)).symm
          rw [hsum]
          exact L2_sum_sq_le u _
  · have hz : ∀ e ∈ s, (evalA fA fB H u (edgeToA fA fB e.val)) ^ 2 = 0 := fun e _ => by
      unfold evalA; rw [dif_neg hA]; norm_num
    rw [Finset.sum_eq_zero hz]
    positivity

lemma sum_sq_evalB_edgeToB_le (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H))
    (s : Finset (CosetH H (iC fA fB).range)) :
    ∑ e ∈ s, (evalB fA fB H u (edgeToB fA fB e.val)) ^ 2 ≤
      (Nat.card (iB fA fB).range : ℝ) * ‖u‖ ^ 2 := by
  classical
  by_cases hB : Finite (iB fA fB).range
  · let proj : CosetH H (iC fA fB).range → GuardedCosetH H (iB fA fB).range :=
      fun e => ⟨edgeToB fA fB e.val, hB⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := s.image proj)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have hfib : ∀ y ∈ s.image proj, (s.filter (fun e => proj e = y)).card ≤
        Nat.card (iB fA fB).range := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨e₀, _, rfl⟩
      cases e₀ with
      | mk c₀ =>
        refine Quotient.inductionOn c₀ fun g₀ => ?_
        let fib := s.filter (fun e => proj e = proj ⟨QuotientGroup.mk g₀⟩)
        have hmap : ∀ e : fib, ∃ b : (iB fA fB).range,
            (QuotientGroup.mk (g₀ * b.1) : EdgeT fA fB) = e.1.val := fun e => by
          have hp : edgeToB fA fB e.1.val = edgeToB fA fB (QuotientGroup.mk g₀) :=
            congrArg GuardedCosetH.val (Finset.mem_filter.1 e.2).2
          cases heval : e.1.val using Quotient.inductionOn with
          | _ g =>
            have hq : (QuotientGroup.mk g : AFP fA fB ⧸ (iB fA fB).range) = QuotientGroup.mk g₀ := by
              rw [heval] at hp; exact hp
            have hmem : g₀⁻¹ * g ∈ (iB fA fB).range := QuotientGroup.eq.1 hq.symm
            refine ⟨⟨g₀⁻¹ * g, hmem⟩, ?_⟩
            rw [mul_inv_cancel_left]
        choose φ hφ using hmap
        have hinj : Function.Injective φ := by
          rintro ⟨⟨v₁⟩, hx₁⟩ ⟨⟨v₂⟩, hx₂⟩ h12
          have hv : v₁ = v₂ := (hφ ⟨⟨v₁⟩, hx₁⟩).symm.trans (by rw [h12]; exact hφ ⟨⟨v₂⟩, hx₂⟩)
          exact Subtype.ext (congrArg CosetH.mk hv)
        have hle := Nat.card_le_card_of_injective φ hinj
        have hcard : Nat.card fib = fib.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        exact hcard ▸ hle
    calc
      ∑ y ∈ s.image proj, ∑ e ∈ s.filter (fun e => proj e = y),
          (evalB fA fB H u (edgeToB fA fB e.val)) ^ 2
        = ∑ y ∈ s.image proj, ∑ _e ∈ s.filter (fun e => proj e = y),
            (u (Sum.inr y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e he => ?_
          have hp : proj e = y := (Finset.mem_filter.1 he).2
          simp only [evalB, hB, ↓reduceDIte]
          rw [← hp]
      _ = ∑ y ∈ s.image proj, ((s.filter (fun e => proj e = y)).card : ℝ) * (u (Sum.inr y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ s.image proj, (Nat.card (iB fA fB).range : ℝ) * (u (Sum.inr y)) ^ 2 := by
          refine Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hfib y hy)) (sq_nonneg _)
      _ = (Nat.card (iB fA fB).range : ℝ) * ∑ y ∈ s.image proj, (u (Sum.inr y)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (Nat.card (iB fA fB).range : ℝ) * ‖u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsum : ∑ y ∈ s.image proj, (u (Sum.inr y)) ^ 2 =
              ∑ z ∈ (s.image proj).image Sum.inr, (u z) ^ 2 :=
            (Finset.sum_image (f := fun z => (u z) ^ 2) (fun _ _ _ _ h => Sum.inr.inj h)).symm
          rw [hsum]
          exact L2_sum_sq_le u _
  · have hz : ∀ e ∈ s, (evalB fA fB H u (edgeToB fA fB e.val)) ^ 2 = 0 := fun e _ => by
      unfold evalB; rw [dif_neg hB]; norm_num
    rw [Finset.sum_eq_zero hz]
    positivity

lemma sum_sq_evalA_H_le (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H)) (s : Finset H) :
    ∑ h ∈ s, (evalA fA fB H u (h.1 • QuotientGroup.mk (1 : AFP fA fB))) ^ 2 ≤
      (Nat.card (iA fA fB).range : ℝ) * ‖u‖ ^ 2 := by
  classical
  by_cases hA : Finite (iA fA fB).range
  · let proj : H → GuardedCosetH H (iA fA fB).range :=
      fun h => ⟨h.1 • QuotientGroup.mk (1 : AFP fA fB), hA⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := s.image proj)
      (fun h hh => Finset.mem_image_of_mem _ hh)]
    have hfib : ∀ y ∈ s.image proj, (s.filter (fun h => proj h = y)).card ≤
        Nat.card (iA fA fB).range := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨h₀, _, rfl⟩
      let fib := s.filter (fun h => proj h = proj h₀)
      have hinj : Function.Injective (fun h : fib =>
          (⟨(h₀⁻¹ * h.1).1, by
            have hp : h.1.1 • QuotientGroup.mk (1 : AFP fA fB) =
                h₀.1 • QuotientGroup.mk (1 : AFP fA fB) :=
              congrArg GuardedCosetH.val (Finset.mem_filter.1 h.2).2
            change (QuotientGroup.mk (h.1.1 * 1) : AFP fA fB ⧸ (iA fA fB).range) =
              QuotientGroup.mk (h₀.1 * 1) at hp
            simp only [mul_one] at hp
            exact QuotientGroup.eq.1 hp.symm⟩ : (iA fA fB).range)) := by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        have h1 : (h₀⁻¹ * a.1).1 = (h₀⁻¹ * b.1).1 :=
          congrArg (Subtype.val : (iA fA fB).range → AFP fA fB) hab
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1
        exact mul_left_cancel h1
      have hle := Nat.card_le_card_of_injective _ hinj
      simpa [Nat.card_eq_fintype_card] using hle
    calc
      ∑ y ∈ s.image proj, ∑ h ∈ s.filter (fun h => proj h = y),
          (evalA fA fB H u (h.1 • QuotientGroup.mk (1 : AFP fA fB))) ^ 2
        = ∑ y ∈ s.image proj, ∑ _h ∈ s.filter (fun h => proj h = y),
            (u (Sum.inl y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun h hh => ?_
          have hp : proj h = y := (Finset.mem_filter.1 hh).2
          simp only [evalA, hA, ↓reduceDIte]
          rw [← hp]
      _ = ∑ y ∈ s.image proj, ((s.filter (fun h => proj h = y)).card : ℝ) * (u (Sum.inl y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ s.image proj, (Nat.card (iA fA fB).range : ℝ) * (u (Sum.inl y)) ^ 2 := by
          refine Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hfib y hy)) (sq_nonneg _)
      _ = (Nat.card (iA fA fB).range : ℝ) * ∑ y ∈ s.image proj, (u (Sum.inl y)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (Nat.card (iA fA fB).range : ℝ) * ‖u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsum : ∑ y ∈ s.image proj, (u (Sum.inl y)) ^ 2 =
              ∑ z ∈ (s.image proj).image Sum.inl, (u z) ^ 2 :=
            (Finset.sum_image (f := fun z => (u z) ^ 2) (fun _ _ _ _ h => Sum.inl.inj h)).symm
          rw [hsum]
          exact L2_sum_sq_le u _
  · have hz : ∀ h ∈ s, (evalA fA fB H u (h.1 • QuotientGroup.mk (1 : AFP fA fB))) ^ 2 = 0 :=
      fun h _ => by unfold evalA; rw [dif_neg hA]; norm_num
    rw [Finset.sum_eq_zero hz]
    positivity

noncomputable def opSfun (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H)) : X2 fA fB H → ℝ
  | Sum.inl e => evalB fA fB H u (edgeToB fA fB e.val) - evalA fA fB H u (edgeToA fA fB e.val)
  | Sum.inr h => evalA fA fB H u (h.1 • QuotientGroup.mk (1 : AFP fA fB))

lemma opSfun_sum_sq_le (H : Subgroup (AFP fA fB)) (u : L2 (X1 fA fB H))
    (s : Finset (X2 fA fB H)) :
    ∑ z ∈ s, (opSfun fA fB H u z) ^ 2 ≤
      (3 * (Nat.card (iA fA fB).range : ℝ) + 2 * (Nat.card (iB fA fB).range : ℝ)) * ‖u‖ ^ 2 := by
  classical
  let sL : Finset (CosetH H (iC fA fB).range) := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  let sR : Finset H := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  have hsplit : ∑ z ∈ s, (opSfun fA fB H u z) ^ 2 =
      ∑ e ∈ sL, (opSfun fA fB H u (Sum.inl e)) ^ 2 +
        ∑ h ∈ sR, (opSfun fA fB H u (Sum.inr h)) ^ 2 := by
    have hunion : s = sL.image Sum.inl ∪ sR.image Sum.inr := by
      ext z
      cases z with
      | inl e => simp [sL, sR]
      | inr h => simp [sL, sR]
    have hdisj : Disjoint (sL.image Sum.inl) (sR.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.1 h1 with ⟨e, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨h, _, heq⟩
      cases heq
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj,
      Finset.sum_image (f := fun z => (opSfun fA fB H u z) ^ 2) (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (f := fun z => (opSfun fA fB H u z) ^ 2) (fun _ _ _ _ h => Sum.inr.inj h)]
  rw [hsplit]
  have hL : ∑ e ∈ sL, (opSfun fA fB H u (Sum.inl e)) ^ 2 ≤
      (2 * (Nat.card (iB fA fB).range : ℝ) + 2 * (Nat.card (iA fA fB).range : ℝ)) * ‖u‖ ^ 2 := by
    have hpt : ∀ e ∈ sL, (opSfun fA fB H u (Sum.inl e)) ^ 2 ≤
        2 * (evalB fA fB H u (edgeToB fA fB e.val)) ^ 2 +
          2 * (evalA fA fB H u (edgeToA fA fB e.val)) ^ 2 := fun e _ => by
      dsimp only [opSfun]
      nlinarith [sq_nonneg (evalB fA fB H u (edgeToB fA fB e.val) +
        evalA fA fB H u (edgeToA fA fB e.val))]
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hB := sum_sq_evalB_edgeToB_le fA fB H u sL
    have hA := sum_sq_evalA_edgeToA_le fA fB H u sL
    linarith
  have hR := sum_sq_evalA_H_le fA fB H u sR
  change ∑ e ∈ sL, (opSfun fA fB H u (Sum.inl e)) ^ 2 +
      ∑ h ∈ sR, (evalA fA fB H u (h.1 • QuotientGroup.mk (1 : AFP fA fB))) ^ 2 ≤ _
  linarith

noncomputable def opS (H : Subgroup (AFP fA fB)) : L2 (X1 fA fB H) →L[ℝ] L2 (X2 fA fB H) :=
  let CS : ℝ := Real.sqrt (3 * (Nat.card (iA fA fB).range : ℝ) + 2 * (Nat.card (iB fA fB).range : ℝ))
  LinearMap.mkContinuous
    { toFun := fun u => ⟨opSfun fA fB H u, memℓp_of_sum_sq_le (opSfun_sum_sq_le fA fB H u)⟩
      map_add' := fun u₁ u₂ => by
        classical
        ext z
        cases z with
        | inl e =>
          change evalB fA fB H (u₁ + u₂) _ - evalA fA fB H (u₁ + u₂) _ =
            (evalB fA fB H u₁ _ - evalA fA fB H u₁ _) + (evalB fA fB H u₂ _ - evalA fA fB H u₂ _)
          unfold evalA evalB
          split_ifs
          · change (u₁ (Sum.inr _) + u₂ (Sum.inr _)) - (u₁ (Sum.inl _) + u₂ (Sum.inl _)) = _; ring
          · change (u₁ (Sum.inr _) + u₂ (Sum.inr _)) - 0 = _; ring
          · change 0 - (u₁ (Sum.inl _) + u₂ (Sum.inl _)) = _; ring
          · ring
        | inr h =>
          change evalA fA fB H (u₁ + u₂) _ = evalA fA fB H u₁ _ + evalA fA fB H u₂ _
          unfold evalA
          split_ifs
          · rfl
          · ring
      map_smul' := fun c u => by
        classical
        ext z
        cases z with
        | inl e =>
          change evalB fA fB H (c • u) _ - evalA fA fB H (c • u) _ =
            c * (evalB fA fB H u _ - evalA fA fB H u _)
          unfold evalA evalB
          split_ifs
          · change c * u (Sum.inr _) - c * u (Sum.inl _) = _; ring
          · change c * u (Sum.inr _) - 0 = _; ring
          · change 0 - c * u (Sum.inl _) = _; ring
          · ring
        | inr h =>
          change evalA fA fB H (c • u) _ = c * evalA fA fB H u _
          unfold evalA
          split_ifs
          · rfl
          · ring }
    CS
    (fun u => by
      change ‖(⟨opSfun fA fB H u, memℓp_of_sum_sq_le (opSfun_sum_sq_le fA fB H u)⟩ :
          L2 (X2 fA fB H))‖ ≤ CS * ‖u‖
      have hsq : ‖(⟨opSfun fA fB H u, memℓp_of_sum_sq_le (opSfun_sum_sq_le fA fB H u)⟩ :
          L2 (X2 fA fB H))‖ ^ 2 ≤ (CS * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact L2_norm_sq_le_of_sum_sq_le _ (opSfun_sum_sq_le fA fB H u)
      have hnn : 0 ≤ CS * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (⟨opSfun fA fB H u,
        memℓp_of_sum_sq_le (opSfun_sum_sq_le fA fB H u)⟩ : L2 (X2 fA fB H))])

lemma opS_equiv (H : Subgroup (AFP fA fB)) : IsEquivH (H := H) (opS fA fB H) := by
  intro g u
  classical
  ext z
  cases z with
  | inl e =>
    change evalB fA fB H (shiftL2 g u) (edgeToB fA fB e.val) -
        evalA fA fB H (shiftL2 g u) (edgeToA fA fB e.val) =
      evalB fA fB H u (edgeToB fA fB (g⁻¹.1 • e.val)) -
        evalA fA fB H u (edgeToA fA fB (g⁻¹.1 • e.val))
    rw [edgeToB_smul, edgeToA_smul]
    unfold evalA evalB
    split_ifs <;> rfl
  | inr h =>
    change evalA fA fB H (shiftL2 g u) (h.1 • QuotientGroup.mk (1 : AFP fA fB)) =
      evalA fA fB H u ((g⁻¹ * h).1 • QuotientGroup.mk (1 : AFP fA fB))
    rw [Subgroup.coe_mul, mul_smul]
    unfold evalA
    split_ifs <;> rfl

noncomputable def opTfun (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) {d : ℕ} (gens : Fin d → H) (v : L2 (X2 fA fB H)) :
    FreeFin H d → ℝ := fun p =>
  pairEdge fA fB (l2Inl v) (Finsupp.mapDomain (p.fst.1 • ·) (treeCocycle fA fB hfA hfB (gens p.snd).1)) -
    (l2Inr v (p.fst * gens p.snd) - l2Inr v p.fst)

noncomputable def opTBound (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) {d : ℕ} (gens : Fin d → H) : ℝ :=
  Real.sqrt (∑ i : Fin d, (2 * alphaWeight fA fB (treeCocycle fA fB hfA hfB (gens i).1) + 8))

lemma opTfun_sum_sq_le [Finite C] (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) {d : ℕ} (gens : Fin d → H) (v : L2 (X2 fA fB H))
    (s : Finset (FreeFin H d)) :
    ∑ p ∈ s, (opTfun fA fB hfA hfB H gens v p) ^ 2 ≤
      (∑ i : Fin d, (2 * alphaWeight fA fB (treeCocycle fA fB hfA hfB (gens i).1) + 8)) * ‖v‖ ^ 2 := by
  classical
  have hsplit : ∑ p ∈ s, (opTfun fA fB hfA hfB H gens v p) ^ 2 =
      ∑ i : Fin d, ∑ p ∈ s.filter (fun p => p.snd = i),
        (opTfun fA fB hfA hfB H gens v p) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := FreeFin.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hsplit, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let si : Finset H := (s.filter (fun p => p.snd = i)).image FreeFin.fst
  have hinj : ∀ p₁ ∈ s.filter (fun p => p.snd = i), ∀ p₂ ∈ s.filter (fun p => p.snd = i),
      p₁.fst = p₂.fst → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hfst
    cases p₁; cases p₂
    have h1 := (Finset.mem_filter.1 hp₁).2
    have h2 := (Finset.mem_filter.1 hp₂).2
    dsimp only at h1 h2 hfst
    subst h1; subst h2; subst hfst; rfl
  have hrew : ∑ p ∈ s.filter (fun p => p.snd = i), (opTfun fA fB hfA hfB H gens v p) ^ 2 =
      ∑ h ∈ si, (pairEdge fA fB (l2Inl v)
          (Finsupp.mapDomain (h.1 • ·) (treeCocycle fA fB hfA hfB (gens i).1)) -
        (l2Inr v (h * gens i) - l2Inr v h)) ^ 2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hi : p.snd = i := (Finset.mem_filter.1 hp).2
    dsimp only [opTfun]
    rw [hi]
  rw [hrew]
  have hpt : ∀ h ∈ si,
      (pairEdge fA fB (l2Inl v)
          (Finsupp.mapDomain (h.1 • ·) (treeCocycle fA fB hfA hfB (gens i).1)) -
        (l2Inr v (h * gens i) - l2Inr v h)) ^ 2 ≤
      2 * (pairEdge fA fB (l2Inl v)
          (Finsupp.mapDomain (h.1 • ·) (treeCocycle fA fB hfA hfB (gens i).1))) ^ 2 +
        4 * (l2Inr v (h * gens i)) ^ 2 + 4 * (l2Inr v h) ^ 2 := fun h _ => by
    nlinarith [sq_nonneg (pairEdge fA fB (l2Inl v)
        (Finsupp.mapDomain (h.1 • ·) (treeCocycle fA fB hfA hfB (gens i).1)) +
      (l2Inr v (h * gens i) - l2Inr v h)),
      sq_nonneg (l2Inr v (h * gens i) + l2Inr v h)]
  have hle1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hle1
  have h1 := sum_sq_pairEdge_smul_le fA fB (l2Inl v) (treeCocycle fA fB hfA hfB (gens i).1) si
  have h2 : ∑ h ∈ si, (l2Inr v (h * gens i)) ^ 2 ≤ ‖l2Inr v‖ ^ 2 := by
    have heq : ∑ h ∈ si, (l2Inr v (h * gens i)) ^ 2 =
        ∑ x ∈ si.image (· * gens i), (l2Inr v x) ^ 2 :=
      (Finset.sum_image (f := fun x => (l2Inr v x) ^ 2)
        (fun _ _ _ _ h => mul_right_cancel h)).symm
    rw [heq]
    exact L2_sum_sq_le (l2Inr v) _
  have h3 : ∑ h ∈ si, (l2Inr v h) ^ 2 ≤ ‖l2Inr v‖ ^ 2 := L2_sum_sq_le (l2Inr v) si
  have hnl := norm_l2Inl_sq_le v
  have hnr := norm_l2Inr_sq_le v
  have haw := alphaWeight_nonneg fA fB (treeCocycle fA fB hfA hfB (gens i).1)
  nlinarith

noncomputable def opT [Finite C] (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) {d : ℕ} (gens : Fin d → H) :
    L2 (X2 fA fB H) →L[ℝ] L2 (FreeFin H d) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨opTfun fA fB hfA hfB H gens v,
        memℓp_of_sum_sq_le (opTfun_sum_sq_le fA fB hfA hfB H gens v)⟩
      map_add' := fun v₁ v₂ => by
        ext p
        change opTfun fA fB hfA hfB H gens (v₁ + v₂) p =
          opTfun fA fB hfA hfB H gens v₁ p + opTfun fA fB hfA hfB H gens v₂ p
        dsimp only [opTfun]
        have hl : l2Inl (v₁ + v₂) = l2Inl v₁ + l2Inl v₂ := by ext x; rfl
        have hr : l2Inr (v₁ + v₂) = l2Inr v₁ + l2Inr v₂ := by ext y; rfl
        rw [hl, hr, pairEdge_add_left]
        change _ - ((l2Inr v₁ _ + l2Inr v₂ _) - (l2Inr v₁ _ + l2Inr v₂ _)) = _
        ring
      map_smul' := fun c v => by
        ext p
        change opTfun fA fB hfA hfB H gens (c • v) p = c * opTfun fA fB hfA hfB H gens v p
        dsimp only [opTfun]
        have hl : l2Inl (c • v) = c • l2Inl v := by ext x; rfl
        have hr : l2Inr (c • v) = c • l2Inr v := by ext y; rfl
        rw [hl, hr, pairEdge_smul_left]
        change _ - (c * l2Inr v _ - c * l2Inr v _) = _
        ring }
    (opTBound fA fB hfA hfB H gens)
    (fun v => by
      change ‖(⟨opTfun fA fB hfA hfB H gens v,
          memℓp_of_sum_sq_le (opTfun_sum_sq_le fA fB hfA hfB H gens v)⟩ :
          L2 (FreeFin H d))‖ ≤ opTBound fA fB hfA hfB H gens * ‖v‖
      have hnonneg : 0 ≤ ∑ i : Fin d,
          (2 * alphaWeight fA fB (treeCocycle fA fB hfA hfB (gens i).1) + 8) :=
        Finset.sum_nonneg fun i _ => by
          linarith [alphaWeight_nonneg fA fB (treeCocycle fA fB hfA hfB (gens i).1)]
      have hsq : ‖(⟨opTfun fA fB hfA hfB H gens v,
          memℓp_of_sum_sq_le (opTfun_sum_sq_le fA fB hfA hfB H gens v)⟩ :
          L2 (FreeFin H d))‖ ^ 2 ≤ (opTBound fA fB hfA hfB H gens * ‖v‖) ^ 2 := by
        rw [mul_pow, opTBound, Real.sq_sqrt hnonneg]
        exact L2_norm_sq_le_of_sum_sq_le _ (opTfun_sum_sq_le fA fB hfA hfB H gens v)
      have hnn : 0 ≤ opTBound fA fB hfA hfB H gens * ‖v‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (⟨opTfun fA fB hfA hfB H gens v,
        memℓp_of_sum_sq_le (opTfun_sum_sq_le fA fB hfA hfB H gens v)⟩ : L2 (FreeFin H d))])

lemma opT_equiv [Finite C] (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) {d : ℕ} (gens : Fin d → H) :
    IsEquivH (H := H) (opT fA fB hfA hfB H gens) := by
  intro g v
  ext p
  change opTfun fA fB hfA hfB H gens (shiftL2 g v) p =
    opTfun fA fB hfA hfB H gens v (g⁻¹ • p)
  dsimp only [opTfun]
  have hl : l2Inl (shiftL2 g v) = shiftL2 g (l2Inl v) := by ext e; rfl
  have hr : ∀ x : H, l2Inr (shiftL2 g v) x = l2Inr v (g⁻¹ * x) := fun _ => rfl
  rw [hl, hr, hr]
  have hp1 : pairEdge fA fB (shiftL2 g (l2Inl v))
      (Finsupp.mapDomain (p.fst.1 • ·) (treeCocycle fA fB hfA hfB (gens p.snd).1)) =
    pairEdge fA fB (l2Inl v)
      (Finsupp.mapDomain ((g⁻¹ * p.fst).1 • ·) (treeCocycle fA fB hfA hfB (gens p.snd).1)) := by
    rw [pairEdge_mapDomain_smul, pairEdge_mapDomain_smul]
    congr 1
    ext e
    simp only [shiftL2_apply, inv_inv]
    change l2Inl v ⟨g.1⁻¹ • (p.fst.1 • e.val)⟩ = l2Inl v ⟨(g.1⁻¹ * p.fst.1) • e.val⟩
    rw [mul_smul]
  rw [hp1]
  cases p with
  | mk h i =>
    change _ - (l2Inr v (g⁻¹ * (h * gens i)) - l2Inr v (g⁻¹ * h)) =
      _ - (l2Inr v (g⁻¹ * h * gens i) - l2Inr v (g⁻¹ * h))
    rw [mul_assoc]
    rfl

/-! ### Exactness of `0 → L2 X1 → L2 X2 → L2 X3` -/

lemma pairEdge_bdry {H : Subgroup (AFP fA fB)}
    (uA : AFP fA fB ⧸ (iA fA fB).range → ℝ)
    (uB : AFP fA fB ⧸ (iB fA fB).range → ℝ)
    (f : L2 (CosetH H (iC fA fB).range))
    (hf : ∀ e : EdgeT fA fB, f ⟨e⟩ = uB (edgeToB fA fB e) - uA (edgeToA fA fB e))
    (γ : EdgeT fA fB →₀ ℤ) :
    pairEdge fA fB f γ =
      (bdry fA fB γ).sum (fun w z => (z : ℝ) * Sum.elim uA uB w) := by
  refine Finsupp.induction_linear γ ?_ ?_ ?_
  · simp [pairEdge]
  · intro x y hx hy
    rw [pairEdge_add_right, map_add, Finsupp.sum_add_index', hx, hy]
    · intro w; simp
    · intro w z₁ z₂; push_cast; ring
  · intro e z
    rw [pairEdge_single, hf, bdry_single, Finsupp.sum_sub_index]
    · rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [Sum.elim_inr, Sum.elim_inl]
      ring
    · intro w z₁ z₂; push_cast; ring

lemma opT_comp_opS [Finite C] (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) {d : ℕ} (gens : Fin d → H) (u : L2 (X1 fA fB H)) :
    opT fA fB hfA hfB H gens (opS fA fB H u) = 0 := by
  ext p
  change opTfun fA fB hfA hfB H gens (opS fA fB H u) p = 0
  dsimp only [opTfun]
  have hf : ∀ e : EdgeT fA fB,
      l2Inl (opS fA fB H u) ⟨e⟩ =
        evalB fA fB H u (edgeToB fA fB e) - evalA fA fB H u (edgeToA fA fB e) := fun _ => rfl
  rw [pairEdge_bdry fA fB (evalA fA fB H u) (evalB fA fB H u) _ hf]
  rw [bdry_smul, treeCocycle, bdry_treePath, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.sum_sub_index]
  · rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have h1 : p.fst.1 • ((gens p.snd).1 • rootV fA fB) =
        Sum.inl ((p.fst * gens p.snd).1 • QuotientGroup.mk (1 : AFP fA fB)) := by
      rw [← mul_smul]; rfl
    have h2 : p.fst.1 • rootV fA fB =
        Sum.inl (p.fst.1 • QuotientGroup.mk (1 : AFP fA fB)) := rfl
    rw [h1, h2]
    simp only [Sum.elim_inl, Int.cast_one, one_mul]
    change evalA fA fB H u _ - evalA fA fB H u _ -
      (evalA fA fB H u _ - evalA fA fB H u _) = 0
    ring
  · intro w z₁ z₂; push_cast; ring

lemma finite_A_of_finite_quot [Finite C] (hfA : Function.Injective fA)
    (hq : Finite (A ⧸ fA.range)) : Finite A := by
  have hinj : Function.Injective (decompA fA hfA) := by
    intro a₁ a₂ h
    have h1 := decompA_spec fA hfA a₁
    have h2 := decompA_spec fA hfA a₂
    rw [h] at h1
    exact h1.symm.trans h2
  exact Finite.of_injective _ hinj

lemma finite_B_of_finite_quot [Finite C] (hfB : Function.Injective fB)
    (hq : Finite (B ⧸ fB.range)) : Finite B := by
  have hinj : Function.Injective (decompB fB hfB) := by
    intro b₁ b₂ h
    have h1 := decompB_spec fB hfB b₁
    have h2 := decompB_spec fB hfB b₂
    rw [h] at h1
    exact h1.symm.trans h2
  exact Finite.of_injective _ hinj

lemma opS_exact [Finite C] (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (H : Subgroup (AFP fA fB)) [H.FiniteIndex] {d : ℕ}
    (gens : Fin d → H) (hgens : Subgroup.closure (Set.range gens) = ⊤)
    (v : L2 (X2 fA fB H)) (hv : opT fA fB hfA hfB H gens v = 0) :
    ∃ u : L2 (X1 fA fB H), opS fA fB H u = v := by
  classical
  let f : L2 (CosetH H (iC fA fB).range) := l2Inl v
  let α : L2 H := l2Inr v
  let uV : VertT fA fB → ℝ := fun w => α 1 + pairEdge fA fB f (treePath fA fB hfA hfB w)
  -- Step A: uV (Sum.inl (h • 1)) = α h for all h ∈ H
  have huV_H : ∀ h : H, uV (Sum.inl (h.1 • QuotientGroup.mk (1 : AFP fA fB))) = α h := by
    let K₀ : Subgroup H :=
      { carrier := { h : H | ∀ x : H, α (x * h) - α x =
          pairEdge fA fB f (Finsupp.mapDomain (x.1 • ·) (treeCocycle fA fB hfA hfB h.1)) }
        one_mem' := fun x => by
          simp [treeCocycle_one, pairEdge_zero_right]
        mul_mem' := fun {h₁ h₂} hh₁ hh₂ x => by
          have h1 := hh₁ x
          have h2 := hh₂ (x * h₁)
          rw [Subgroup.coe_mul, treeCocycle_mul, Finsupp.mapDomain_add, pairEdge_add_right]
          have hcomp : Finsupp.mapDomain (x.1 • ·)
              (Finsupp.mapDomain (h₁.1 • ·) (treeCocycle fA fB hfA hfB h₂.1)) =
            Finsupp.mapDomain ((x * h₁).1 • ·) (treeCocycle fA fB hfA hfB h₂.1) := by
            rw [← Finsupp.mapDomain_comp]
            congr 1; ext e; exact (mul_smul x.1 h₁.1 e).symm
          rw [hcomp, ← h1, ← h2, mul_assoc]
          ring
        inv_mem' := fun {h} hh x => by
          have h1 := hh (x * h⁻¹)
          rw [inv_mul_cancel_right] at h1
          have hcoc : treeCocycle fA fB hfA hfB h.1⁻¹ +
              Finsupp.mapDomain (h.1⁻¹ • ·) (treeCocycle fA fB hfA hfB h.1) = 0 := by
            rw [← treeCocycle_mul, inv_mul_cancel, treeCocycle_one]
          have hmap0 : Finsupp.mapDomain (x.1 • ·) (treeCocycle fA fB hfA hfB h.1⁻¹) +
              Finsupp.mapDomain ((x * h⁻¹).1 • ·) (treeCocycle fA fB hfA hfB h.1) = 0 := by
            have hcomp : Finsupp.mapDomain (x.1 • ·)
                (Finsupp.mapDomain (h.1⁻¹ • ·) (treeCocycle fA fB hfA hfB h.1)) =
              Finsupp.mapDomain ((x * h⁻¹).1 • ·) (treeCocycle fA fB hfA hfB h.1) := by
              rw [← Finsupp.mapDomain_comp]
              congr 1; ext e; exact (mul_smul x.1 h.1⁻¹ e).symm
            rw [← hcomp, ← Finsupp.mapDomain_add, hcoc, Finsupp.mapDomain_zero]
          have hp0 : pairEdge fA fB f (Finsupp.mapDomain (x.1 • ·) (treeCocycle fA fB hfA hfB h.1⁻¹)) +
              pairEdge fA fB f (Finsupp.mapDomain ((x * h⁻¹).1 • ·) (treeCocycle fA fB hfA hfB h.1)) = 0 := by
            rw [← pairEdge_add_right, hmap0, pairEdge_zero_right]
          rw [Subgroup.coe_inv]
          linarith }
    have hK₀_top : K₀ = ⊤ := by
      rw [eq_top_iff, ← hgens, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩ x
      have h0 : opT fA fB hfA hfB H gens v ⟨x, i⟩ = 0 := by rw [hv]; rfl
      change pairEdge fA fB f (Finsupp.mapDomain (x.1 • ·) (treeCocycle fA fB hfA hfB (gens i).1)) -
        (α (x * gens i) - α x) = 0 at h0
      linarith
    intro h
    have hmem : h ∈ K₀ := by rw [hK₀_top]; trivial
    have h1 := hmem 1
    simp only [one_mul, OneMemClass.coe_one] at h1
    have hid : Finsupp.mapDomain ((1 : AFP fA fB) • ·) (treeCocycle fA fB hfA hfB h.1) =
        treeCocycle fA fB hfA hfB h.1 := by
      have : ((1 : AFP fA fB) • · : EdgeT fA fB → EdgeT fA fB) = id := by ext e; exact one_smul _ _
      rw [this, Finsupp.mapDomain_id]
    rw [hid] at h1
    change α 1 + pairEdge fA fB f (treeCocycle fA fB hfA hfB h.1) = α h
    linarith
  -- Step B: edge difference recovers f
  have huV_edge : ∀ e : EdgeT fA fB,
      uV (Sum.inr (edgeToB fA fB e)) - uV (Sum.inl (edgeToA fA fB e)) = f ⟨e⟩ := fun e => by
    dsimp only [uV]
    have h1 : pairEdge fA fB f (treePath fA fB hfA hfB (Sum.inr (edgeToB fA fB e))) -
        pairEdge fA fB f (treePath fA fB hfA hfB (Sum.inl (edgeToA fA fB e))) = f ⟨e⟩ := by
      rw [← pairEdge_sub_right, treePath_edge_diff, pairEdge_single]
      simp
    linarith
  -- Step C: uV is ℓ² on G/A and G/B
  have : Finite (AFP fA fB ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (AFP fA fB ⧸ H) := Fintype.ofFinite _
  have huV_smul : ∀ (h : H) (w : VertT fA fB),
      uV (h.1 • w) = α h + pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·) (treePath fA fB hfA hfB w)) := by
    intro h w
    dsimp only [uV]
    rw [treePath_smul, pairEdge_add_right]
    have hhh := huV_H h
    dsimp only [uV] at hhh
    change α 1 + pairEdge fA fB f (treeCocycle fA fB hfA hfB h.1) = α h at hhh
    linarith
  let MA : ℝ := ∑ cH : AFP fA fB ⧸ H,
    (2 * ‖α‖ ^ 2 + 2 * alphaWeight fA fB (treePath fA fB hfA hfB
      (Sum.inl (QuotientGroup.mk cH.out⁻¹))) * ‖f‖ ^ 2)
  have huV_L2A : ∀ s : Finset (AFP fA fB ⧸ (iA fA fB).range),
      ∑ q ∈ s, (uV (Sum.inl q)) ^ 2 ≤ MA := by
    intro s
    let projA : (AFP fA fB ⧸ (iA fA fB).range) → (AFP fA fB ⧸ H) :=
      fun q => QuotientGroup.mk q.out⁻¹
    let repH : (AFP fA fB ⧸ (iA fA fB).range) → H := fun q =>
      ⟨q.out * (projA q).out, by
        have hq : (QuotientGroup.mk (projA q).out : AFP fA fB ⧸ H) = QuotientGroup.mk q.out⁻¹ :=
          Quotient.out_eq _
        have hmem := QuotientGroup.eq.1 hq.symm
        simpa using hmem⟩
    have hrepA : ∀ q : AFP fA fB ⧸ (iA fA fB).range,
        (repH q).1 • (QuotientGroup.mk (projA q).out⁻¹ : AFP fA fB ⧸ (iA fA fB).range) = q := fun q => by
      change (QuotientGroup.mk ((q.out * (projA q).out) * (projA q).out⁻¹) :
        AFP fA fB ⧸ (iA fA fB).range) = q
      rw [mul_inv_cancel_right]
      exact Quotient.out_eq q
    rw [← Finset.sum_fiberwise_of_maps_to (g := projA) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun cH _ => ?_
    let sc := s.filter (fun q => projA q = cH)
    have hinj : ∀ q₁ ∈ sc, ∀ q₂ ∈ sc, repH q₁ = repH q₂ → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (Finset.mem_filter.1 hq₁).2
      have h2 := (Finset.mem_filter.1 hq₂).2
      rw [← hrepA q₁, ← hrepA q₂, h1, h2, heq]
    have hpt : ∀ q ∈ sc, (uV (Sum.inl q)) ^ 2 ≤
        2 * (α (repH q)) ^ 2 +
          2 * (pairEdge fA fB f (Finsupp.mapDomain ((repH q).1 • ·)
            (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹))))) ^ 2 := by
      intro q hq
      have hc : projA q = cH := (Finset.mem_filter.1 hq).2
      have hqeq : Sum.inl q = (repH q).1 • (Sum.inl (QuotientGroup.mk cH.out⁻¹) : VertT fA fB) := by
        rw [← hc]; exact congrArg Sum.inl (hrepA q).symm
      rw [hqeq, huV_smul]
      nlinarith [sq_nonneg (α (repH q) - pairEdge fA fB f
        (Finsupp.mapDomain ((repH q).1 • ·) (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹)))))]
    calc
      ∑ q ∈ sc, (uV (Sum.inl q)) ^ 2
        ≤ ∑ q ∈ sc, (2 * (α (repH q)) ^ 2 +
            2 * (pairEdge fA fB f (Finsupp.mapDomain ((repH q).1 • ·)
              (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹))))) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * ∑ q ∈ sc, (α (repH q)) ^ 2 +
            2 * ∑ q ∈ sc, (pairEdge fA fB f (Finsupp.mapDomain ((repH q).1 • ·)
              (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹))))) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * ∑ h ∈ sc.image repH, (α h) ^ 2 +
            2 * ∑ h ∈ sc.image repH, (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·)
              (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹))))) ^ 2 := by
          rw [Finset.sum_image (f := fun h => (α h) ^ 2) hinj,
            Finset.sum_image (f := fun h => (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·)
              (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹))))) ^ 2) hinj]
      _ ≤ 2 * ‖α‖ ^ 2 + 2 * (alphaWeight fA fB (treePath fA fB hfA hfB
            (Sum.inl (QuotientGroup.mk cH.out⁻¹))) * ‖f‖ ^ 2) := by
          have h1 := L2_sum_sq_le α (sc.image repH)
          have h2 := sum_sq_pairEdge_smul_le fA fB f
            (treePath fA fB hfA hfB (Sum.inl (QuotientGroup.mk cH.out⁻¹))) (sc.image repH)
          linarith
      _ = 2 * ‖α‖ ^ 2 + 2 * alphaWeight fA fB (treePath fA fB hfA hfB
            (Sum.inl (QuotientGroup.mk cH.out⁻¹))) * ‖f‖ ^ 2 := by ring
  let MB : ℝ := ∑ cH : AFP fA fB ⧸ H,
    (2 * ‖α‖ ^ 2 + 2 * alphaWeight fA fB (treePath fA fB hfA hfB
      (Sum.inr (QuotientGroup.mk cH.out⁻¹))) * ‖f‖ ^ 2)
  have huV_L2B : ∀ s : Finset (AFP fA fB ⧸ (iB fA fB).range),
      ∑ q ∈ s, (uV (Sum.inr q)) ^ 2 ≤ MB := by
    intro s
    let projB : (AFP fA fB ⧸ (iB fA fB).range) → (AFP fA fB ⧸ H) :=
      fun q => QuotientGroup.mk q.out⁻¹
    let repH : (AFP fA fB ⧸ (iB fA fB).range) → H := fun q =>
      ⟨q.out * (projB q).out, by
        have hq : (QuotientGroup.mk (projB q).out : AFP fA fB ⧸ H) = QuotientGroup.mk q.out⁻¹ :=
          Quotient.out_eq _
        have hmem := QuotientGroup.eq.1 hq.symm
        simpa using hmem⟩
    have hrepB : ∀ q : AFP fA fB ⧸ (iB fA fB).range,
        (repH q).1 • (QuotientGroup.mk (projB q).out⁻¹ : AFP fA fB ⧸ (iB fA fB).range) = q := fun q => by
      change (QuotientGroup.mk ((q.out * (projB q).out) * (projB q).out⁻¹) :
        AFP fA fB ⧸ (iB fA fB).range) = q
      rw [mul_inv_cancel_right]
      exact Quotient.out_eq q
    rw [← Finset.sum_fiberwise_of_maps_to (g := projB) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun cH _ => ?_
    let sc := s.filter (fun q => projB q = cH)
    have hinj : ∀ q₁ ∈ sc, ∀ q₂ ∈ sc, repH q₁ = repH q₂ → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (Finset.mem_filter.1 hq₁).2
      have h2 := (Finset.mem_filter.1 hq₂).2
      rw [← hrepB q₁, ← hrepB q₂, h1, h2, heq]
    have hpt : ∀ q ∈ sc, (uV (Sum.inr q)) ^ 2 ≤
        2 * (α (repH q)) ^ 2 +
          2 * (pairEdge fA fB f (Finsupp.mapDomain ((repH q).1 • ·)
            (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹))))) ^ 2 := by
      intro q hq
      have hc : projB q = cH := (Finset.mem_filter.1 hq).2
      have hqeq : Sum.inr q = (repH q).1 • (Sum.inr (QuotientGroup.mk cH.out⁻¹) : VertT fA fB) := by
        rw [← hc]; exact congrArg Sum.inr (hrepB q).symm
      rw [hqeq, huV_smul]
      nlinarith [sq_nonneg (α (repH q) - pairEdge fA fB f
        (Finsupp.mapDomain ((repH q).1 • ·) (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹)))))]
    calc
      ∑ q ∈ sc, (uV (Sum.inr q)) ^ 2
        ≤ ∑ q ∈ sc, (2 * (α (repH q)) ^ 2 +
            2 * (pairEdge fA fB f (Finsupp.mapDomain ((repH q).1 • ·)
              (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹))))) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * ∑ q ∈ sc, (α (repH q)) ^ 2 +
            2 * ∑ q ∈ sc, (pairEdge fA fB f (Finsupp.mapDomain ((repH q).1 • ·)
              (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹))))) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * ∑ h ∈ sc.image repH, (α h) ^ 2 +
            2 * ∑ h ∈ sc.image repH, (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·)
              (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹))))) ^ 2 := by
          rw [Finset.sum_image (f := fun h => (α h) ^ 2) hinj,
            Finset.sum_image (f := fun h => (pairEdge fA fB f (Finsupp.mapDomain (h.1 • ·)
              (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹))))) ^ 2) hinj]
      _ ≤ 2 * ‖α‖ ^ 2 + 2 * (alphaWeight fA fB (treePath fA fB hfA hfB
            (Sum.inr (QuotientGroup.mk cH.out⁻¹))) * ‖f‖ ^ 2) := by
          have h1 := L2_sum_sq_le α (sc.image repH)
          have h2 := sum_sq_pairEdge_smul_le fA fB f
            (treePath fA fB hfA hfB (Sum.inr (QuotientGroup.mk cH.out⁻¹))) (sc.image repH)
          linarith
      _ = 2 * ‖α‖ ^ 2 + 2 * alphaWeight fA fB (treePath fA fB hfA hfB
            (Sum.inr (QuotientGroup.mk cH.out⁻¹))) * ‖f‖ ^ 2 := by ring
  -- Step D: Infinite-star vanishing
  have huV_zero_A : ¬ Finite (iA fA fB).range → ∀ q, uV (Sum.inl q) = 0 := by
    intro hinf q
    have hinfQ : Infinite (A ⧸ fA.range) := by
      rw [← not_finite_iff_infinite]
      intro hfinQ
      have : Finite A := finite_A_of_finite_quot fA hfA hfinQ
      exact hinf (Finite.of_surjective _ (iA fA fB).rangeRestrict_surjective)
    refine Quotient.inductionOn q fun g => ?_
    by_contra hne
    set c : ℝ := uV (Sum.inl (QuotientGroup.mk g))
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hne
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * MB + 2 * ‖f‖ ^ 2) / c ^ 2)
    obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq (A ⧸ fA.range) N
    let eOf : (A ⧸ fA.range) → EdgeT fA fB := fun a => QuotientGroup.mk (g * iA fA fB (repA fA a))
    let bOf : (A ⧸ fA.range) → AFP fA fB ⧸ (iB fA fB).range := fun a => edgeToB fA fB (eOf a)
    have hpt : ∀ a ∈ F, c ^ 2 ≤ 2 * (uV (Sum.inr (bOf a))) ^ 2 + 2 * (f ⟨eOf a⟩) ^ 2 := by
      intro a _
      have hed := huV_edge (eOf a)
      have ha : edgeToA fA fB (eOf a) = QuotientGroup.mk g := starA_edgeToA fA fB g a
      rw [ha] at hed
      have hceq : c = uV (Sum.inr (bOf a)) - f ⟨eOf a⟩ := by linarith
      rw [hceq]
      nlinarith [sq_nonneg (uV (Sum.inr (bOf a)) + f ⟨eOf a⟩)]
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, hFcard, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum1
    have hsumB : ∑ a ∈ F, (uV (Sum.inr (bOf a))) ^ 2 ≤ MB := by
      have heq : ∑ a ∈ F, (uV (Sum.inr (bOf a))) ^ 2 =
          ∑ b ∈ F.image bOf, (uV (Sum.inr b)) ^ 2 :=
        (Finset.sum_image (f := fun b => (uV (Sum.inr b)) ^ 2)
          (fun _ _ _ _ h => starA_vertB_injective fA fB hfA hfB g h)).symm
      rw [heq]
      exact huV_L2B (F.image bOf)
    have hsumE : ∑ a ∈ F, (f ⟨eOf a⟩) ^ 2 ≤ ‖f‖ ^ 2 := by
      have hinjE : Function.Injective (fun a : A ⧸ fA.range =>
          (⟨eOf a⟩ : CosetH H (iC fA fB).range)) := fun a₁ a₂ h =>
        starA_edge_injective fA fB hfA hfB g (congrArg CosetH.val h)
      have heq : ∑ a ∈ F, (f ⟨eOf a⟩) ^ 2 =
          ∑ x ∈ F.image (fun a => (⟨eOf a⟩ : CosetH H (iC fA fB).range)), (f x) ^ 2 :=
        (Finset.sum_image (f := fun x => (f x) ^ 2) (fun _ _ _ _ h => hinjE h)).symm
      rw [heq]
      exact L2_sum_sq_le f _
    have hbound : (N : ℝ) * c ^ 2 ≤ 2 * MB + 2 * ‖f‖ ^ 2 := by linarith
    have hgt : 2 * MB + 2 * ‖f‖ ^ 2 < (N : ℝ) * c ^ 2 := by
      rwa [div_lt_iff₀ hc2] at hN
    linarith
  have huV_zero_B : ¬ Finite (iB fA fB).range → ∀ q, uV (Sum.inr q) = 0 := by
    intro hinf q
    have hinfQ : Infinite (B ⧸ fB.range) := by
      rw [← not_finite_iff_infinite]
      intro hfinQ
      have : Finite B := finite_B_of_finite_quot fB hfB hfinQ
      exact hinf (Finite.of_surjective _ (iB fA fB).rangeRestrict_surjective)
    refine Quotient.inductionOn q fun g => ?_
    by_contra hne
    set c : ℝ := uV (Sum.inr (QuotientGroup.mk g))
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hne
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * MA + 2 * ‖f‖ ^ 2) / c ^ 2)
    obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq (B ⧸ fB.range) N
    let eOf : (B ⧸ fB.range) → EdgeT fA fB := fun b => QuotientGroup.mk (g * iB fA fB (repB fB b))
    let aOf : (B ⧸ fB.range) → AFP fA fB ⧸ (iA fA fB).range := fun b => edgeToA fA fB (eOf b)
    have hpt : ∀ b ∈ F, c ^ 2 ≤ 2 * (uV (Sum.inl (aOf b))) ^ 2 + 2 * (f ⟨eOf b⟩) ^ 2 := by
      intro b _
      have hed := huV_edge (eOf b)
      have hb : edgeToB fA fB (eOf b) = QuotientGroup.mk g := starB_edgeToB fA fB g b
      rw [hb] at hed
      have hceq : c = uV (Sum.inl (aOf b)) + f ⟨eOf b⟩ := by linarith
      rw [hceq]
      nlinarith [sq_nonneg (uV (Sum.inl (aOf b)) - f ⟨eOf b⟩)]
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, hFcard, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum1
    have hsumA : ∑ b ∈ F, (uV (Sum.inl (aOf b))) ^ 2 ≤ MA := by
      have heq : ∑ b ∈ F, (uV (Sum.inl (aOf b))) ^ 2 =
          ∑ a ∈ F.image aOf, (uV (Sum.inl a)) ^ 2 :=
        (Finset.sum_image (f := fun a => (uV (Sum.inl a)) ^ 2)
          (fun _ _ _ _ h => starB_vertA_injective fA fB hfA hfB g h)).symm
      rw [heq]
      exact huV_L2A (F.image aOf)
    have hsumE : ∑ b ∈ F, (f ⟨eOf b⟩) ^ 2 ≤ ‖f‖ ^ 2 := by
      have hinjE : Function.Injective (fun b : B ⧸ fB.range =>
          (⟨eOf b⟩ : CosetH H (iC fA fB).range)) := fun b₁ b₂ h =>
        starB_edge_injective fA fB hfA hfB g (congrArg CosetH.val h)
      have heq : ∑ b ∈ F, (f ⟨eOf b⟩) ^ 2 =
          ∑ x ∈ F.image (fun b => (⟨eOf b⟩ : CosetH H (iC fA fB).range)), (f x) ^ 2 :=
        (Finset.sum_image (f := fun x => (f x) ^ 2) (fun _ _ _ _ h => hinjE h)).symm
      rw [heq]
      exact L2_sum_sq_le f _
    have hbound : (N : ℝ) * c ^ 2 ≤ 2 * MA + 2 * ‖f‖ ^ 2 := by linarith
    have hgt : 2 * MA + 2 * ‖f‖ ^ 2 < (N : ℝ) * c ^ 2 := by
      rwa [div_lt_iff₀ hc2] at hN
    linarith
  -- Step E: Construct u ∈ L2 X1 with opS u = v
  let ufun : X1 fA fB H → ℝ
    | Sum.inl x => uV (Sum.inl x.val)
    | Sum.inr y => uV (Sum.inr y.val)
  have hu_mem : Memℓp ufun 2 := by
    refine memℓp_of_sum_sq_le (C := MA + MB) fun s => ?_
    let sL : Finset (GuardedCosetH H (iA fA fB).range) :=
      s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let sR : Finset (GuardedCosetH H (iB fA fB).range) :=
      s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have hsplit : ∑ z ∈ s, (ufun z) ^ 2 =
        ∑ x ∈ sL, (uV (Sum.inl x.val)) ^ 2 + ∑ y ∈ sR, (uV (Sum.inr y.val)) ^ 2 := by
      have hunion : s = sL.image Sum.inl ∪ sR.image Sum.inr := by
        ext z; cases z <;> simp [sL, sR]
      have hdisj : Disjoint (sL.image Sum.inl) (sR.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        rcases Finset.mem_image.1 h1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨y, _, heq⟩
        cases heq
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (f := fun z => (ufun z) ^ 2) (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.sum_image (f := fun z => (ufun z) ^ 2) (fun _ _ _ _ h => Sum.inr.inj h)]
    rw [hsplit]
    have hL : ∑ x ∈ sL, (uV (Sum.inl x.val)) ^ 2 ≤ MA := by
      have hinj : ∀ x₁ ∈ sL, ∀ x₂ ∈ sL, x₁.val = x₂.val → x₁ = x₂ := by
        intro x₁ _ x₂ _ hv; cases x₁; cases x₂; simp only at hv; subst hv; rfl
      rw [← Finset.sum_image (f := fun q => (uV (Sum.inl q)) ^ 2) hinj]
      exact huV_L2A (sL.image GuardedCosetH.val)
    have hR : ∑ y ∈ sR, (uV (Sum.inr y.val)) ^ 2 ≤ MB := by
      have hinj : ∀ y₁ ∈ sR, ∀ y₂ ∈ sR, y₁.val = y₂.val → y₁ = y₂ := by
        intro y₁ _ y₂ _ hv; cases y₁; cases y₂; simp only at hv; subst hv; rfl
      rw [← Finset.sum_image (f := fun q => (uV (Sum.inr q)) ^ 2) hinj]
      exact huV_L2B (sR.image GuardedCosetH.val)
    linarith
  let u : L2 (X1 fA fB H) := ⟨ufun, hu_mem⟩
  refine ⟨u, ?_⟩
  have hevA : ∀ q, evalA fA fB H u q = uV (Sum.inl q) := fun q => by
    unfold evalA
    split_ifs with hA
    · rfl
    · exact (huV_zero_A hA q).symm
  have hevB : ∀ q, evalB fA fB H u q = uV (Sum.inr q) := fun q => by
    unfold evalB
    split_ifs with hB
    · rfl
    · exact (huV_zero_B hB q).symm
  ext z
  cases z with
  | inl e =>
    change evalB fA fB H u (edgeToB fA fB e.val) - evalA fA fB H u (edgeToA fA fB e.val) = f e
    rw [hevB, hevA, huV_edge]
  | inr h =>
    change evalA fA fB H u (h.1 • QuotientGroup.mk (1 : AFP fA fB)) = α h
    rw [hevA, huV_H]

/-! ### Quantitative rank lower bound for finite-index subgroups of `A *_C B` -/

theorem rank_lower_bound [Finite C] (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (hidxA : fA.range.index = 0 ∨ 2 < fA.range.index)
    (hidxB : fB.range.index = 0 ∨ 1 < fB.range.index)
    (H : Subgroup (AFP fA fB)) [H.FiniteIndex]
    (d : ℕ) (gens : Fin d → H) (hgens : Subgroup.closure (Set.range gens) = ⊤) :
    (H.index : ℝ) / (6 * (Nat.card C : ℝ)) ≤ (d : ℝ) - 1 := by
  have : Finite (iC fA fB).range := Finite.of_surjective _ (iC fA fB).rangeRestrict_surjective
  have dA : FiniteOrbitData H (GuardedCosetH H (iA fA fB).range) :=
    finiteOrbitData_guardedCosetH H (iA fA fB).range
  have dB : FiniteOrbitData H (GuardedCosetH H (iB fA fB).range) :=
    finiteOrbitData_guardedCosetH H (iB fA fB).range
  have dC : FiniteOrbitData H (CosetH H (iC fA fB).range) :=
    finiteOrbitData_cosetH H (iC fA fB).range
  have dH : FiniteOrbitData H H := FiniteOrbitData.self H
  have d₃ : FiniteOrbitData H (FreeFin H d) := FiniteOrbitData.freeFin H d
  have hineq := trH_exact_ineq (dA.sum dB) (dC.sum dH) d₃ (opS fA fB H) (opT fA fB hfA hfB H gens)
    (opS_equiv fA fB H) (opT_equiv fA fB hfA hfB H gens)
    (opT_comp_opS fA fB hfA hfB H gens) (opS_exact fA fB hfA hfB H gens hgens)
  have hcardC : Nat.card (iC fA fB).range = Nat.card C := by
    exact Nat.card_congr (Equiv.ofBijective (iC fA fB).rangeRestrict
      ⟨fun c₁ c₂ h => iC_injective fA fB hfA hfB (congrArg Subtype.val h),
        (iC fA fB).rangeRestrict_surjective⟩).symm
  have htr2 : trH (dC.sum dH) (ContinuousLinearMap.id ℝ (L2 (X2 fA fB H))) =
      (H.index : ℝ) / (Nat.card C : ℝ) + 1 := by
    rw [trH_id_sum dC dH, trH_id_cosetH, trH_id_self, hcardC]
  have htr3 : trH d₃ (ContinuousLinearMap.id ℝ (L2 (FreeFin H d))) = (d : ℝ) :=
    trH_id_freeFin H d
  have hCpos : (0 : ℝ) < (Nat.card C : ℝ) := Nat.cast_pos.2 Nat.card_pos
  have htrA : trH dA (ContinuousLinearMap.id ℝ (L2 (GuardedCosetH H (iA fA fB).range))) ≤
      (H.index : ℝ) / (3 * (Nat.card C : ℝ)) := by
    rcases hidxA with h0 | hgt
    · have hinfQ : Infinite (A ⧸ fA.range) := Subgroup.index_eq_zero_iff_infinite.1 h0
      have hinfA : Infinite A :=
        Infinite.of_surjective (QuotientGroup.mk : A → A ⧸ fA.range) Quotient.mk_surjective
      have hnfin : ¬ Finite (iA fA fB).range := by
        intro hfin
        have : Finite A := Finite.of_injective _ (fun a₁ a₂ h =>
          iA_injective fA fB hfA hfB (congrArg Subtype.val h) :
          Function.Injective (iA fA fB).rangeRestrict)
        exact not_finite A
      rw [trH_id_guardedCosetH_of_infinite H _ hnfin]
      positivity
    · have hne0 : fA.range.index ≠ 0 := by omega
      have hfinQ : Finite (A ⧸ fA.range) := by
        rw [← not_infinite_iff_finite]
        intro hinf
        exact hne0 (Subgroup.index_eq_zero_iff_infinite.2 hinf)
      have : Finite A := finite_A_of_finite_quot fA hfA hfinQ
      have : Finite (iA fA fB).range := Finite.of_surjective _ (iA fA fB).rangeRestrict_surjective
      rw [trH_id_guardedCosetH_of_finite]
      have hcardA : Nat.card (iA fA fB).range = Nat.card A :=
        Nat.card_congr (Equiv.ofBijective (iA fA fB).rangeRestrict
          ⟨fun a₁ a₂ h => iA_injective fA fB hfA hfB (congrArg Subtype.val h),
            (iA fA fB).rangeRestrict_surjective⟩).symm
      have hcardfA : Nat.card fA.range = Nat.card C :=
        Nat.card_congr (Equiv.ofBijective fA.rangeRestrict
          ⟨fun c₁ c₂ h => hfA (congrArg Subtype.val h), fA.rangeRestrict_surjective⟩).symm
      have hmul : 3 * Nat.card C ≤ Nat.card (iA fA fB).range := by
        rw [hcardA, ← Subgroup.index_mul_card fA.range, hcardfA]
        exact Nat.mul_le_mul_right _ (by omega)
      have hmulR : 3 * (Nat.card C : ℝ) ≤ (Nat.card (iA fA fB).range : ℝ) := by
        exact_mod_cast hmul
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmulR
  have htrB : trH dB (ContinuousLinearMap.id ℝ (L2 (GuardedCosetH H (iB fA fB).range))) ≤
      (H.index : ℝ) / (2 * (Nat.card C : ℝ)) := by
    rcases hidxB with h0 | hgt
    · have hinfQ : Infinite (B ⧸ fB.range) := Subgroup.index_eq_zero_iff_infinite.1 h0
      have hinfB : Infinite B :=
        Infinite.of_surjective (QuotientGroup.mk : B → B ⧸ fB.range) Quotient.mk_surjective
      have hnfin : ¬ Finite (iB fA fB).range := by
        intro hfin
        have : Finite B := Finite.of_injective _ (fun b₁ b₂ h =>
          iB_injective fA fB hfA hfB (congrArg Subtype.val h) :
          Function.Injective (iB fA fB).rangeRestrict)
        exact not_finite B
      rw [trH_id_guardedCosetH_of_infinite H _ hnfin]
      positivity
    · have hne0 : fB.range.index ≠ 0 := by omega
      have hfinQ : Finite (B ⧸ fB.range) := by
        rw [← not_infinite_iff_finite]
        intro hinf
        exact hne0 (Subgroup.index_eq_zero_iff_infinite.2 hinf)
      have : Finite B := finite_B_of_finite_quot fB hfB hfinQ
      have : Finite (iB fA fB).range := Finite.of_surjective _ (iB fA fB).rangeRestrict_surjective
      rw [trH_id_guardedCosetH_of_finite]
      have hcardB : Nat.card (iB fA fB).range = Nat.card B :=
        Nat.card_congr (Equiv.ofBijective (iB fA fB).rangeRestrict
          ⟨fun b₁ b₂ h => iB_injective fA fB hfA hfB (congrArg Subtype.val h),
            (iB fA fB).rangeRestrict_surjective⟩).symm
      have hcardfB : Nat.card fB.range = Nat.card C :=
        Nat.card_congr (Equiv.ofBijective fB.rangeRestrict
          ⟨fun c₁ c₂ h => hfB (congrArg Subtype.val h), fB.rangeRestrict_surjective⟩).symm
      have hmul : 2 * Nat.card C ≤ Nat.card (iB fA fB).range := by
        rw [hcardB, ← Subgroup.index_mul_card fB.range, hcardfB]
        exact Nat.mul_le_mul_right _ (by omega)
      have hmulR : 2 * (Nat.card C : ℝ) ≤ (Nat.card (iB fA fB).range : ℝ) := by
        exact_mod_cast hmul
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmulR
  have htr1 : trH (dA.sum dB) (ContinuousLinearMap.id ℝ (L2 (X1 fA fB H))) ≤
      (H.index : ℝ) / (3 * (Nat.card C : ℝ)) + (H.index : ℝ) / (2 * (Nat.card C : ℝ)) := by
    rw [trH_id_sum dA dB]
    exact add_le_add htrA htrB
  rw [htr2, htr3] at hineq
  have halg : (H.index : ℝ) / (Nat.card C : ℝ) -
      ((H.index : ℝ) / (3 * (Nat.card C : ℝ)) + (H.index : ℝ) / (2 * (Nat.card C : ℝ))) =
      (H.index : ℝ) / (6 * (Nat.card C : ℝ)) := by
    field_simp [hCpos.ne']
    ring
  linarith

end CocycleExactSeq

end MO223747


-- === MO223747/Main.lean ===

open OMA.S_mo_223747

namespace MO223747

lemma exists_fin_gens_of_rank {G : Type*} [Group G] [Group.FG G] :
    ∃ gens : Fin (Group.rank G) → G, Subgroup.closure (Set.range gens) = ⊤ := by
  classical
  have hspec := Group.rank_spec G
  obtain ⟨S, hScard, hSgen⟩ := hspec
  let e : S ≃ Fin (Group.rank G) := S.equivFinOfCardEq hScard
  refine ⟨fun i => (e.symm i).1, ?_⟩
  have hrange : Set.range (fun i : Fin (Group.rank G) => (e.symm i).1) = (S : Set G) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp
  rw [hrange, hSgen]

theorem main_proof : PositiveRankGradientAmalgamatedFreeProducts := by
  intro A B C _ _ _ _ _ _ fA fB hfA hfB hidxA hidxB
  have hfgG : Group.FG (amalgamatedFreeProduct fA fB) := fg_afp fA fB
  have hfgTop : Group.FG (⊤ : Subgroup (amalgamatedFreeProduct fA fB)) := by
    let e := (Subgroup.topEquiv (G := amalgamatedFreeProduct fA fB)).symm
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hne : (Set.range fun H : {H : Subgroup (amalgamatedFreeProduct fA fB) //
      H.FiniteIndex ∧ Group.FG H} =>
      letI := H.2.2
      (((Group.rank H.1 : ℝ) - 1) / (H.1.index : ℝ))).Nonempty :=
    ⟨_, ⟨⟨⊤, ⟨inferInstance, hfgTop⟩⟩, rfl⟩⟩
  have hCpos : (0 : ℝ) < (Nat.card C : ℝ) := Nat.cast_pos.2 Nat.card_pos
  have hbound : 1 / (6 * (Nat.card C : ℝ)) ≤ rankGradient (amalgamatedFreeProduct fA fB) := by
    unfold rankGradient
    refine le_csInf hne ?_
    rintro _ ⟨⟨H, hfin, hfgH⟩, rfl⟩
    have : H.FiniteIndex := hfin
    have : Group.FG H := hfgH
    obtain ⟨gens, hgens⟩ := exists_fin_gens_of_rank (G := H)
    have hlow := rank_lower_bound fA fB hfA hfB hidxA hidxB H (Group.rank H) gens hgens
    have hidx_pos : (0 : ℝ) < (H.index : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    rw [le_div_iff₀ hidx_pos]
    have hmul : 1 / (6 * (Nat.card C : ℝ)) * (H.index : ℝ) =
        (H.index : ℝ) / (6 * (Nat.card C : ℝ)) := by ring
    rw [hmul]
    exact hlow
  exact lt_of_lt_of_le (by positivity) hbound

end MO223747

theorem OMA.solution : type_of% @OMA.S_mo_223747.main :=
  MO223747.main_proof
