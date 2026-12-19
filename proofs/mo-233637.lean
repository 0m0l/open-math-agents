import OMAStatements.S_mo_233637
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_233637

theorem addHom_zero' {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (hf : IsAddHom f) : f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero] at h
  have h2 : f 0 + f 0 - f 0 = f 0 - f 0 := by rw [← h]
  simpa using h2

theorem smul_zero_left' {R M : Type} [Ring R] [AddCommGroup M] (smul : R → M → M)
    (h : IsModuleAction smul) (x : M) : smul 0 x = 0 := by
  have h1 := h.2.2.1 0 0 x
  rw [add_zero] at h1
  have h2 : smul 0 x + smul 0 x - smul 0 x = smul 0 x - smul 0 x := by rw [← h1]
  simpa using h2

theorem smul_zero_right' {R M : Type} [Ring R] [AddCommGroup M] (smul : R → M → M)
    (h : IsModuleAction smul) (r : R) : smul r 0 = 0 := by
  have h1 := h.2.2.2 r 0 0
  rw [add_zero] at h1
  have h2 : smul r 0 + smul r 0 - smul r 0 = smul r 0 - smul r 0 := by rw [← h1]
  simpa using h2

theorem ann_ideal' {R M : Type} [CommRing R] [AddCommGroup M] (smul : R → M → M)
    (h : IsModuleAction smul) : IsIdeal (Annihilator smul) := by
  refine ⟨fun x => smul_zero_left' smul h x, fun x y hx hy m => ?_, fun r x hx m => ?_⟩
  · rw [h.2.2.1, hx, hy, add_zero]
  · rw [h.2.1, hx, smul_zero_right' smul h]

theorem depth_le_dim' (H : Nat → Type) [∀ i, AddCommGroup (H i)] (t d : Nat)
    (ht : HasDepth H t) (hd : HasDim H d) : t ≤ d := by
  by_contra hc
  exact ht.2 (hd.1 t (by omega))

theorem part1' : ∀ (H : Nat → Type) [∀ i, AddCommGroup (H i)],
      (∀ t d : Nat, HasDepth H t → HasDim H d → t ≤ d) ∧
      (∀ t1 t2 : Nat, HasDepth H t1 → HasDepth H t2 → t1 = t2) ∧
      (∀ d1 d2 : Nat, HasDim H d1 → HasDim H d2 → d1 = d2) ∧
      (∀ t d : Nat, HasDepth H t → HasDim H d →
        (t = d ↔ ∀ i : Nat, i ≠ d → IsSubsingletonGroup (H i))) := by
  intro H _
  refine ⟨depth_le_dim' H, ?_, ?_, ?_⟩
  · intro t1 t2 h1 h2
    rcases Nat.lt_trichotomy t1 t2 with h | h | h
    · exact absurd (h2.1 t1 h) h1.2
    · exact h
    · exact absurd (h1.1 t2 h) h2.2
  · intro d1 d2 h1 h2
    rcases Nat.lt_trichotomy d1 d2 with h | h | h
    · exact absurd (h1.1 d2 h) h2.2
    · exact h
    · exact absurd (h2.1 d1 h) h1.2
  · intro t d ht hd
    constructor
    · rintro rfl i hi
      rcases Nat.lt_or_gt_of_ne hi with h | h
      · exact ht.1 i h
      · exact hd.1 i h
    · intro hall
      by_contra hc
      exact ht.2 (hall t hc)

theorem iso_sub' {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A → B)
    (hφ : IsGroupIso φ) : IsSubsingletonGroup A ↔ IsSubsingletonGroup B := by
  have h0 := addHom_zero' φ hφ.1
  constructor
  · intro hA b
    obtain ⟨a, rfl⟩ := hφ.2.2 b
    rw [hA a, h0]
  · intro hB a
    apply hφ.2.1
    rw [h0, hB (φ a)]

theorem part2' : ∀ (H1 H2 : Nat → Type) [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)],
      (∀ i : Nat, ∃ φ : H1 i → H2 i, IsGroupIso φ) →
      (∀ t : Nat, HasDepth H1 t ↔ HasDepth H2 t) ∧
      (∀ d : Nat, HasDim H1 d ↔ HasDim H2 d) ∧
      ((∃ d : Nat, HasDepth H1 d ∧ HasDim H1 d) ↔
        (∃ d : Nat, HasDepth H2 d ∧ HasDim H2 d)) := by
  intro H1 H2 _ _ hiso
  have key : ∀ i, IsSubsingletonGroup (H1 i) ↔ IsSubsingletonGroup (H2 i) := by
    intro i
    obtain ⟨φ, hφ⟩ := hiso i
    exact iso_sub' φ hφ
  have hdep : ∀ t : Nat, HasDepth H1 t ↔ HasDepth H2 t := by
    intro t
    unfold HasDepth
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (key i).1 (h1 i hi), fun h => h2 ((key t).2 h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (key i).2 (h1 i hi), fun h => h2 ((key t).1 h)⟩
  have hdim : ∀ d : Nat, HasDim H1 d ↔ HasDim H2 d := by
    intro t
    unfold HasDim
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (key i).1 (h1 i hi), fun h => h2 ((key t).2 h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (key i).2 (h1 i hi), fun h => h2 ((key t).1 h)⟩
  refine ⟨hdep, hdim, ?_⟩
  constructor
  · rintro ⟨d, h1, h2⟩
    exact ⟨d, (hdep d).1 h1, (hdim d).1 h2⟩
  · rintro ⟨d, h1, h2⟩
    exact ⟨d, (hdep d).2 h1, (hdim d).2 h2⟩

theorem part3' : ∀ (R : Type) [CommRing R] (H : Nat → Type) [∀ i, AddCommGroup (H i)]
        (smul : ∀ i, R → H i → H i),
      (∀ i, IsModuleAction (smul i)) →
      (∀ i : Nat, IsIdeal (Annihilator (smul i))) ∧
      (∀ d : Nat, IsIdeal (fun r : R => ∀ i : Nat, i < d → Annihilator (smul i) r)) ∧
      (∀ i : Nat, IsSubsingletonGroup (H i) ↔ Annihilator (smul i) 1) ∧
      (∀ i : Nat, IsSubsingletonGroup (H i) ↔ ∀ r : R, Annihilator (smul i) r) ∧
      (∀ t d : Nat, HasDepth H t → HasDim H d →
        (t = d ↔ ∀ i : Nat, i < d → Annihilator (smul i) 1)) ∧
      (∀ (t d : Nat) (m p : R → Prop),
        HasDepth H t → HasDim H d →
        (∀ J : R → Prop, IsIdeal J → (∀ r : R, m r → J r) → (∀ r : R, J r → m r) ∨ J 1) →
        (∀ i : Nat, i < d → ∀ r : R, m r → Annihilator (smul i) r) →
        IsIdeal p → ¬ p 1 →
        (∀ r : R, (∀ i : Nat, i < d → Annihilator (smul i) r) → p r) →
        t < d ∧ (∀ r : R, p r ↔ m r)) := by
  intro R _ H _ smul hact
  have hann : ∀ i : Nat, IsIdeal (Annihilator (smul i)) := fun i => ann_ideal' (smul i) (hact i)
  have hone : ∀ i : Nat, IsSubsingletonGroup (H i) ↔ Annihilator (smul i) 1 := by
    intro i
    constructor
    · intro h x
      rw [(hact i).1, h x]
    · intro h x
      rw [← (hact i).1 x]
      exact h x
  have hcm : ∀ t d : Nat, HasDepth H t → HasDim H d →
      (t = d ↔ ∀ i : Nat, i < d → Annihilator (smul i) 1) := by
    intro t d ht hd
    constructor
    · rintro rfl i hi
      exact (hone i).1 (ht.1 i hi)
    · intro hall
      have hle := depth_le_dim' H t d ht hd
      by_contra hc
      exact ht.2 ((hone t).2 (hall t (by omega)))
  refine ⟨hann, ?_, hone, ?_, hcm, ?_⟩
  · intro d
    refine ⟨fun i _ => (hann i).1, fun x y hx hy i hi => (hann i).2.1 x y (hx i hi) (hy i hi),
      fun r x hx i hi => (hann i).2.2 r x (hx i hi)⟩
  · intro i
    constructor
    · intro h r x
      rw [h x]
      exact smul_zero_right' (smul i) (hact i) r
    · intro h
      exact (hone i).2 (h 1)
  · intro t d m p ht hd hmax hma hp hp1 hap
    have hle := depth_le_dim' H t d ht hd
    have htd : t < d := by
      by_contra hc
      have heq : t = d := by omega
      have hall := (hcm t d ht hd).1 heq
      apply hp1
      apply hap
      intro i hi x
      rw [(hact i).1]
      exact ((hone i).2 (hall i hi)) x
    refine ⟨htd, ?_⟩
    have hmp : ∀ r : R, m r → p r := fun r hr => hap r (fun i hi => hma i hi r hr)
    rcases hmax p hp hmp with h | h
    · intro r
      exact ⟨h r, hmp r⟩
    · exact absurd h hp1

theorem part4' : ∀ (H1 H2 H3 : Nat → Type)
        [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)] [∀ i, AddCommGroup (H3 i)]
        (α : ∀ i, H1 i → H2 i) (β : ∀ i, H2 i → H3 i) (δ : ∀ i, H3 i → H1 (i + 1)),
      IsLocalCohomLES H1 H2 H3 α β δ →
      (∀ t : Nat,
        (∀ i : Nat, i < t → IsSubsingletonGroup (H1 i)) →
        (∀ i : Nat, i < t → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, i < t → IsSubsingletonGroup (H2 i)) ∧
      (∀ t : Nat,
        (∀ i : Nat, i < t → IsSubsingletonGroup (H2 i)) →
        (∀ i : Nat, i + 1 < t → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, i < t → IsSubsingletonGroup (H1 i)) ∧
      (∀ d : Nat,
        (∀ i : Nat, d < i → IsSubsingletonGroup (H1 i)) →
        (∀ i : Nat, d < i → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, d < i → IsSubsingletonGroup (H2 i)) := by
  intro H1 H2 H3 _ _ _ α β δ hles
  obtain ⟨hα, hβ, hδ, hinj, hex1, hex2, hex3⟩ := hles
  have mid : ∀ i, IsSubsingletonGroup (H1 i) → IsSubsingletonGroup (H3 i) →
      IsSubsingletonGroup (H2 i) := by
    intro i h1 h3 x
    obtain ⟨a, rfl⟩ := ((hex1 i) x).1 (h3 _)
    rw [h1 a]
    exact addHom_zero' (α i) (hα i)
  refine ⟨fun t h1 h3 i hi => mid i (h1 i hi) (h3 i hi), ?_,
    fun d h1 h3 i hi => mid i (h1 i hi) (h3 i hi)⟩
  intro t h2 h3 i hi x
  cases i with
  | zero =>
    apply hinj
    rw [h2 0 hi (α 0 x), addHom_zero' (α 0) (hα 0)]
  | succ j =>
    obtain ⟨y, rfl⟩ := ((hex3 j) x).1 (h2 (j + 1) hi _)
    rw [h3 j hi y]
    exact addHom_zero' (δ j) (hδ j)

end OMA.S_mo_233637

theorem OMA.solution : type_of% @OMA.S_mo_233637.main :=
  ⟨OMA.S_mo_233637.part1', OMA.S_mo_233637.part2', OMA.S_mo_233637.part3',
    OMA.S_mo_233637.part4'⟩
