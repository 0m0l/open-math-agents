import OMAStatements.S_mo_402020

open CategoryTheory OMA.S_mo_402020

namespace OMA.P_mo_402020

universe u

private lemma step_comp {R : Type u} [Ring R] (Y : Ch R) {i j k : ℕ}
    (h₁ : i ≤ j) (h₂ : j ≤ k) :
    step Y h₁ ≫ step Y h₂ = step Y (h₁.trans h₂) := by
  dsimp [step]
  rw [← Y.map_comp]
  rfl

private lemma step_id {R : Type u} [Ring R] (Y : Ch R) {i : ℕ} (h : i ≤ i) :
    step Y h = 𝟙 (Y.obj i) :=
  Y.map_id i

private lemma later_refl {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    (p : Stage A Y) : Later p p :=
  ⟨p.1, le_rfl, le_rfl, rfl⟩

private lemma later_symm {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    {p q : Stage A Y} (h : Later p q) : Later q p := by
  rcases h with ⟨k, hp, hq, he⟩
  exact ⟨k, hq, hp, he.symm⟩

private lemma later_trans {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    {p q r : Stage A Y} (h₁ : Later p q) (h₂ : Later q r) : Later p r := by
  rcases h₁ with ⟨k₁, hp, hq₁, he₁⟩
  rcases h₂ with ⟨k₂, hq₂, hr, he₂⟩
  refine ⟨max k₁ k₂, hp.trans (le_max_left _ _), hr.trans (le_max_right _ _), ?_⟩
  rw [← step_comp Y hp (le_max_left _ _), ← Category.assoc, he₁, Category.assoc,
      step_comp Y hq₁ (le_max_left _ _)]
  rw [← step_comp Y hr (le_max_right _ _), ← Category.assoc, ← he₂, Category.assoc,
      step_comp Y hq₂ (le_max_right _ _)]

private lemma later_of_quot_eq {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    {p q : Stage A Y} (h : Quot.mk (@Later R _ A Y) p = Quot.mk (@Later R _ A Y) q) :
    Later p q := by
  let f : Val Y A → Prop := Quot.lift (Later p) fun _ _ hab =>
    propext ⟨fun hpa => later_trans hpa hab, fun hpb => later_trans hpb (later_symm hab)⟩
  exact (congrArg f h).mp (later_refl p)

private lemma quot_eq_of_later {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    {p q : Stage A Y} (h : Later p q) :
    Quot.mk (@Later R _ A Y) p = Quot.mk (@Later R _ A Y) q :=
  Quot.sound h

private lemma restrictVal_mk {R : Type u} [Ring R] {A B : ModuleCat.{u} R} {Y : Ch R}
    (f : A ⟶ B) (p : Stage B Y) :
    restrictVal f (Quot.mk (@Later R _ B Y) p) = Quot.mk (@Later R _ A Y) ⟨p.1, f ≫ p.2⟩ :=
  rfl

private noncomputable def buildSeq {R : Type u} [Ring R] (X Y : Ch R)
    (n₀ : ℕ → ℕ) (g₀ : ∀ i, X.obj i ⟶ Y.obj (n₀ i))
    (hstep : ∀ i, Later (Y := Y) ⟨n₀ (i + 1), step X (Nat.le_succ i) ≫ g₀ (i + 1)⟩ ⟨n₀ i, g₀ i⟩) :
    (i : ℕ) → { k : ℕ // n₀ i ≤ k }
  | 0 => ⟨n₀ 0, le_rfl⟩
  | i + 1 =>
    let kprev := (buildSeq X Y n₀ g₀ hstep i).1
    let k := Classical.choose (hstep i)
    let hk₁ : n₀ (i + 1) ≤ k := Classical.choose (Classical.choose_spec (hstep i))
    ⟨max k kprev, hk₁.trans (le_max_left _ _)⟩

private lemma buildSeq_mono {R : Type u} [Ring R] (X Y : Ch R)
    (n₀ : ℕ → ℕ) (g₀ : ∀ i, X.obj i ⟶ Y.obj (n₀ i))
    (hstep : ∀ i, Later (Y := Y) ⟨n₀ (i + 1), step X (Nat.le_succ i) ≫ g₀ (i + 1)⟩ ⟨n₀ i, g₀ i⟩)
    (i : ℕ) :
    (buildSeq X Y n₀ g₀ hstep i).1 ≤ (buildSeq X Y n₀ g₀ hstep (i + 1)).1 := by
  exact le_max_right _ _

private lemma buildSeq_succ_comm {R : Type u} [Ring R] (X Y : Ch R)
    (n₀ : ℕ → ℕ) (g₀ : ∀ i, X.obj i ⟶ Y.obj (n₀ i))
    (hstep : ∀ i, Later (Y := Y) ⟨n₀ (i + 1), step X (Nat.le_succ i) ≫ g₀ (i + 1)⟩ ⟨n₀ i, g₀ i⟩)
    (i : ℕ) :
    step X (Nat.le_succ i) ≫ g₀ (i + 1) ≫ step Y (buildSeq X Y n₀ g₀ hstep (i + 1)).2 =
      (g₀ i ≫ step Y (buildSeq X Y n₀ g₀ hstep i).2) ≫ step Y (buildSeq_mono X Y n₀ g₀ hstep i) := by
  let k := Classical.choose (hstep i)
  have hk₁ : n₀ (i + 1) ≤ k := Classical.choose (Classical.choose_spec (hstep i))
  have hk₂ : n₀ i ≤ k := Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep i)))
  have he : (step X (Nat.le_succ i) ≫ g₀ (i + 1)) ≫ step Y hk₁ = g₀ i ≫ step Y hk₂ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep i)))
  have hle : k ≤ (buildSeq X Y n₀ g₀ hstep (i + 1)).1 := le_max_left _ _
  rw [← step_comp Y hk₁ hle, ← Category.assoc, ← Category.assoc, he, Category.assoc,
      step_comp Y hk₂ hle, Category.assoc,
      step_comp Y (buildSeq X Y n₀ g₀ hstep i).2 (buildSeq_mono X Y n₀ g₀ hstep i)]

end OMA.P_mo_402020

theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  constructor
  · intro a b
    constructor
    · intro h
      funext i
      exact OMA.P_mo_402020.quot_eq_of_later (h i)
    · intro h i
      exact OMA.P_mo_402020.later_of_quot_eq (congrFun h i)
  · intro t
    constructor
    · rintro ⟨a, rfl⟩ i j h
      dsimp [OMA.S_mo_402020.value]
      rw [OMA.P_mo_402020.restrictVal_mk]
      apply OMA.P_mo_402020.quot_eq_of_later
      refine ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
      dsimp
      rw [OMA.P_mo_402020.step_id Y (le_rfl), Category.comp_id, a.comm h]
    · intro ht
      choose p hp using fun i => Quot.exists_rep (t i)
      let n₀ : ℕ → ℕ := fun i => (p i).1
      let g₀ : ∀ i, X.obj i ⟶ Y.obj (n₀ i) := fun i => (p i).2
      have hstep : ∀ i, OMA.S_mo_402020.Later (Y := Y)
          ⟨n₀ (i + 1), OMA.S_mo_402020.step X (Nat.le_succ i) ≫ g₀ (i + 1)⟩
          ⟨n₀ i, g₀ i⟩ := by
        intro i
        apply OMA.P_mo_402020.later_of_quot_eq
        have h1 : OMA.S_mo_402020.restrictVal (OMA.S_mo_402020.step X (Nat.le_succ i)) (t (i + 1)) = t i :=
          ht (Nat.le_succ i)
        rw [← hp (i + 1), ← hp i] at h1
        exact h1
      let seq := OMA.P_mo_402020.buildSeq X Y n₀ g₀ hstep
      let s : ℕ →o ℕ := ⟨fun i => (seq i).1, monotone_nat_of_le_succ (OMA.P_mo_402020.buildSeq_mono X Y n₀ g₀ hstep)⟩
      let f : ∀ i, X.obj i ⟶ Y.obj (s i) := fun i => g₀ i ≫ OMA.S_mo_402020.step Y (seq i).2
      have hcomm : ∀ {i j} (h : i ≤ j),
          OMA.S_mo_402020.step X h ≫ f j = f i ≫ OMA.S_mo_402020.step Y (s.monotone h) := by
        intro i j h
        induction h with
        | refl =>
          rw [OMA.P_mo_402020.step_id X le_rfl, OMA.P_mo_402020.step_id Y le_rfl,
              Category.id_comp, Category.comp_id]
        | @step m h ih =>
          rw [← OMA.P_mo_402020.step_comp X h (Nat.le_succ m), Category.assoc]
          have hs := OMA.P_mo_402020.buildSeq_succ_comm X Y n₀ g₀ hstep m
          dsimp [f] at hs ⊢
          rw [hs, ← Category.assoc, ih, Category.assoc,
              OMA.P_mo_402020.step_comp Y (s.monotone h) (OMA.P_mo_402020.buildSeq_mono X Y n₀ g₀ hstep m)]
      refine ⟨⟨s, f, hcomm⟩, ?_⟩
      funext i
      dsimp [OMA.S_mo_402020.value]
      rw [← hp i]
      apply OMA.P_mo_402020.quot_eq_of_later
      refine ⟨s i, le_rfl, (seq i).2, ?_⟩
      dsimp [f]
      rw [OMA.P_mo_402020.step_id Y le_rfl, Category.comp_id]
