import OMAStatements.S_mo_309644
import Mathlib


theorem Y309644_mono {α : Type} (step : Set (Set α) → Set (Set α)) :
    Monotone (OMA.S_mo_309644.stage step) := by
  apply monotone_nat_of_le_succ
  intro j
  show OMA.S_mo_309644.stage step j ⊆ OMA.S_mo_309644.stage step j ∪ step (OMA.S_mo_309644.stage step j)
  exact Set.subset_union_left

theorem Y309644_persist {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ)
    (h : OMA.S_mo_309644.stage step (j + 1) = OMA.S_mo_309644.stage step j) :
    ∀ k, j ≤ k → OMA.S_mo_309644.stage step k = OMA.S_mo_309644.stage step j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    show OMA.S_mo_309644.stage step k ∪ step (OMA.S_mo_309644.stage step k) = _
    rw [ih]
    exact h

theorem Y309644_closed {α : Type} (n : ℕ) (f : (Fin n → Set α) → Set α) :
    OMA.S_mo_309644.outputs f (⋃ j, OMA.S_mo_309644.stage (OMA.S_mo_309644.outputs f) j) ⊆
      ⋃ j, OMA.S_mo_309644.stage (OMA.S_mo_309644.outputs f) j := by
  rintro v ⟨z, hz, rfl⟩
  have hz' : ∀ i, ∃ j, z i ∈ OMA.S_mo_309644.stage (OMA.S_mo_309644.outputs f) j := by
    intro i
    exact Set.mem_iUnion.1 (hz i)
  choose J hJ using hz'
  set K := Finset.univ.sup J
  have hK : ∀ i, z i ∈ OMA.S_mo_309644.stage (OMA.S_mo_309644.outputs f) K := by
    intro i
    exact Y309644_mono _ (Finset.le_sup (Finset.mem_univ i)) (hJ i)
  refine Set.mem_iUnion.2 ⟨K + 1, ?_⟩
  exact Or.inr ⟨z, hK, rfl⟩

open Classical in
noncomputable def Y309644_lift (F : Finset (Fin 3) → Finset (Fin 3)) (s : Set (Fin 3)) :
    Set (Fin 3) :=
  ((F (Finset.univ.filter (fun x => x ∈ s)) : Finset (Fin 3)) : Set (Fin 3))

theorem Y309644_lift_coe (F : Finset (Fin 3) → Finset (Fin 3)) (t : Finset (Fin 3)) :
    Y309644_lift F (t : Set (Fin 3)) = ((F t : Finset (Fin 3)) : Set (Fin 3)) := by
  unfold Y309644_lift
  congr 2
  ext x; simp

def Y309644_fst (F G : Finset (Fin 3) → Finset (Fin 3)) : ℕ → Finset (Finset (Fin 3))
  | 0 => Finset.univ.image (fun a => ({a} : Finset (Fin 3)))
  | j + 1 => Y309644_fst F G j ∪ (Y309644_fst F G j).image F ∪ (Y309644_fst F G j).image G

theorem Y309644_stage (F G : Finset (Fin 3) → Finset (Fin 3))
    (step : Set (Set (Fin 3)) → Set (Set (Fin 3)))
    (hstep : ∀ S, step S = Y309644_lift F '' S ∪ Y309644_lift G '' S) (j : ℕ) :
    OMA.S_mo_309644.stage step j =
      (fun t : Finset (Fin 3) => (t : Set (Fin 3))) '' (Y309644_fst F G j : Set (Finset (Fin 3))) := by
  induction j with
  | zero =>
    ext s
    simp [OMA.S_mo_309644.stage, OMA.S_mo_309644.seed, Y309644_fst]
  | succ j ih =>
    show OMA.S_mo_309644.stage step j ∪ step (OMA.S_mo_309644.stage step j) = _
    rw [hstep, ih]
    simp only [Set.image_image, Y309644_lift_coe, Y309644_fst, Finset.coe_union, Finset.coe_image,
      Set.image_union]
    rw [Set.union_assoc]

theorem Y309644_out1 (F : Set (Fin 3) → Set (Fin 3)) (S : Set (Set (Fin 3))) :
    OMA.S_mo_309644.outputs (fun z : Fin 1 → Set (Fin 3) => F (z 0)) S = F '' S := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, hz 0, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun _ => s, fun _ => hs, rfl⟩

def Y309644_F (s : Finset (Fin 3)) : Finset (Fin 3) :=
  if s = {0} then {0, 1} else if s = Finset.univ then ∅ else s

def Y309644_G (s : Finset (Fin 3)) : Finset (Fin 3) :=
  if s = {0, 1} then Finset.univ else if s = ∅ then {1, 2} else s

theorem Y309644_eqiff (F G : Finset (Fin 3) → Finset (Fin 3))
    (step : Set (Set (Fin 3)) → Set (Set (Fin 3)))
    (hstep : ∀ S, step S = Y309644_lift F '' S ∪ Y309644_lift G '' S) (j : ℕ) :
    OMA.S_mo_309644.stage step (j + 1) = OMA.S_mo_309644.stage step j ↔
      Y309644_fst F G (j + 1) = Y309644_fst F G j := by
  rw [Y309644_stage F G step hstep, Y309644_stage F G step hstep]
  constructor
  · intro h
    have hinj : Function.Injective (fun t : Finset (Fin 3) => (t : Set (Fin 3))) :=
      Finset.coe_injective
    exact Finset.coe_inj.1 (hinj.image_injective h)
  · intro h; rw [h]

theorem Y309644_part2 : ¬ ∀ (α : Type) (n m : ℕ) (f : (Fin n → Set α) → Set α)
      (g : (Fin m → Set α) → Set α),
      OMA.S_mo_309644.terminates (OMA.S_mo_309644.outputs f) →
      OMA.S_mo_309644.terminates (OMA.S_mo_309644.outputs g) →
      OMA.S_mo_309644.terminates (OMA.S_mo_309644.joint f g) := by
  intro H
  have hf : ∀ S, OMA.S_mo_309644.outputs
      (fun z : Fin 1 → Set (Fin 3) => Y309644_lift Y309644_F (z 0)) S =
      Y309644_lift Y309644_F '' S ∪ Y309644_lift Y309644_F '' S := by
    intro S; rw [Y309644_out1, Set.union_self]
  have hg : ∀ S, OMA.S_mo_309644.outputs
      (fun z : Fin 1 → Set (Fin 3) => Y309644_lift Y309644_G (z 0)) S =
      Y309644_lift Y309644_G '' S ∪ Y309644_lift Y309644_G '' S := by
    intro S; rw [Y309644_out1, Set.union_self]
  have hj : ∀ S, OMA.S_mo_309644.joint
      (fun z : Fin 1 → Set (Fin 3) => Y309644_lift Y309644_F (z 0))
      (fun z : Fin 1 → Set (Fin 3) => Y309644_lift Y309644_G (z 0)) S =
      Y309644_lift Y309644_F '' S ∪ Y309644_lift Y309644_G '' S := by
    intro S; unfold OMA.S_mo_309644.joint; rw [Y309644_out1, Y309644_out1]
  have h := H (Fin 3) 1 1 (fun z => Y309644_lift Y309644_F (z 0))
    (fun z => Y309644_lift Y309644_G (z 0))
    (Or.inl ⟨inferInstance, 1, by simp,
      (Y309644_eqiff _ _ _ hf 1).2 (by decide +kernel)⟩)
    (Or.inl ⟨inferInstance, 0, by simp,
      (Y309644_eqiff _ _ _ hg 0).2 (by decide +kernel)⟩)
  rcases h with ⟨_, j, hj3, hjeq⟩ | ⟨hinf, _⟩
  · rw [Y309644_eqiff _ _ _ hj j] at hjeq
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hj3
    interval_cases j <;> revert hjeq <;> decide +kernel
  · exact (not_infinite_iff_finite.2 inferInstance) hinf

theorem Y309644_part3 : ¬ ∀ α : Type, Cardinal.mk (OMA.S_mo_309644.obtainable α) = Cardinal.mk α := by
  intro H
  have h := H Unit
  let f : (Fin 0 → Set Unit) → Set Unit := fun _ => ∅
  have hout : ∀ S, OMA.S_mo_309644.outputs f S = {∅} := by
    intro S
    ext v
    simp only [OMA.S_mo_309644.outputs, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, _, rfl⟩; rfl
    · rintro rfl; exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
  have hterm : OMA.S_mo_309644.terminates (OMA.S_mo_309644.outputs f) := by
    left
    refine ⟨inferInstance, 1, by simp, ?_⟩
    show OMA.S_mo_309644.stage (OMA.S_mo_309644.outputs f) 1 ∪
      OMA.S_mo_309644.outputs f (OMA.S_mo_309644.stage (OMA.S_mo_309644.outputs f) 1) = _
    rw [Set.union_eq_left, hout]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    right
    rw [hout]
    rfl
  have h0 : (∅ : Set Unit) ∈ OMA.S_mo_309644.obtainable Unit := by
    refine ⟨0, f, hterm, 1, ?_⟩
    right
    rw [hout]
    rfl
  have h1 : (Set.univ : Set Unit) ∈ OMA.S_mo_309644.obtainable Unit := by
    refine ⟨0, f, hterm, 0, ?_⟩
    refine ⟨(), ?_⟩
    ext x; simp
  rw [Cardinal.mk_eq_one Unit, Cardinal.eq_one_iff_unique] at h
  have := h.1.elim ⟨_, h0⟩ ⟨_, h1⟩
  have h2 : (∅ : Set Unit) = Set.univ := congrArg Subtype.val this
  have : () ∈ (∅ : Set Unit) := by rw [h2]; trivial
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_309644.main := by
  refine ⟨?_, Y309644_part2, Y309644_part3⟩
  intro α n f
  constructor
  · rintro (⟨_, j, hj, h⟩ | ⟨hinf, _⟩)
    · right
      rw [Y309644_persist _ j h _ (by omega), Y309644_persist _ j h _ hj]
    · left; exact hinf
  · intro h
    rcases finite_or_infinite α with hfin | hinf
    · rcases h with hinf | h
      · exact absurd hinf (not_infinite_iff_finite.2 hfin)
      · left; exact ⟨hfin, Nat.card α, le_refl _, h⟩
    · right; exact ⟨hinf, Y309644_closed n f⟩
