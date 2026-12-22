import OMAStatements.S_mo_383025

open OMA.S_mo_383025
open CategoryTheory

namespace OMA.P_mo_383025

theorem thin_eq {n : ℕ} {F G : Stage n ⥤ Stage n}
    (h : ∀ a, F.obj a = G.obj a) : F = G := by
  apply CategoryTheory.Functor.ext h

def cap (n k : ℕ) : Stage n ⥤ Stage n where
  obj a := ⟨min a.val k, le_trans (Nat.min_le_left _ _) a.property⟩
  map {a b} f := by
    refine ⟨?_⟩
    change Edge (min a.val k) (min b.val k)
    rcases f.down with h | ⟨ha,hb,h⟩
    · exact Or.inl (by rw [h])
    · by_cases h₁ : a.val ≤ k <;> by_cases h₂ : b.val ≤ k
      · rw [min_eq_left h₁, min_eq_left h₂]
        exact Or.inr ⟨ha,hb,h⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
  map_id _ := Subsingleton.elim (α := PLift (Edge _ _)) _ _
  map_comp _ _ := Subsingleton.elim (α := PLift (Edge _ _)) _ _

theorem cap_step (n k : ℕ) : Zigzag (cap n (k+1)) (cap n k) := by
  by_cases h : k % 2 = 0
  · apply Zigzag.of_inv
    refine { app := fun a => ⟨?_⟩, naturality := fun _ _ _ => Subsingleton.elim _ _ }
    change Edge (min a.val k) (min a.val (k+1))
    by_cases h' : a.val ≤ k
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩
  · apply Zigzag.of_hom
    refine { app := fun a => ⟨?_⟩, naturality := fun _ _ _ => Subsingleton.elim _ _ }
    change Edge (min a.val (k+1)) (min a.val k)
    by_cases h' : a.val ≤ k
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩

theorem cap_path (n k : ℕ) : Zigzag (cap n k) (cap n 0) := by
  induction k with
  | zero => exact Zigzag.refl _
  | succ k ih => exact (cap_step n k).trans ih

theorem stage_path (n : ℕ) :
    Zigzag (𝟭 (Stage n)) ((Functor.const (Stage n)).obj (vertex n)) := by
  have h₁ : cap n n = 𝟭 (Stage n) := by
    apply thin_eq
    intro a
    exact Subtype.ext (Nat.min_eq_left a.property)
  have h₂ : cap n 0 = (Functor.const (Stage n)).obj (vertex n) := by
    apply thin_eq
    intro a
    exact Subtype.ext (Nat.min_zero _)
  simpa only [h₁,h₂] using cap_path n n

def evalAt (n : ℕ) (a : Stage n) : (Stage n ⥤ Stage n) ⥤ Stage n where
  obj F := F.obj a
  map f := f.app a
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def topPath : TowerLimit :=
  ⟨fun n => ⟨n, le_rfl⟩, fun n => Subtype.ext (by
    change min (n+1) n = n
    omega)⟩

def zeroPath : TowerLimit :=
  ⟨vertex, fun n => Subtype.ext (by
    change min 0 n = 0
    omega)⟩

theorem bound_step {a b : TowerLimit} (h : Zag a b)
    (ha : ∃ K : ℕ, ∀ n, (a.val n).val ≤ K) :
    ∃ K : ℕ, ∀ n, (b.val n).val ≤ K := by
  obtain ⟨K,hK⟩ := ha
  refine ⟨K+1, fun n => ?_⟩
  have hk := hK n
  change Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a) at h
  cases h with
  | inl hf =>
    obtain ⟨f⟩ := hf
    rcases f.down n with he | ⟨_,_,he⟩ <;> omega
  | inr hf =>
    obtain ⟨f⟩ := hf
    rcases f.down n with he | ⟨_,_,he⟩ <;> omega

theorem bound_path {a b : TowerLimit} (h : Zigzag a b)
    (ha : ∃ K : ℕ, ∀ n, (a.val n).val ≤ K) :
    ∃ K : ℕ, ∀ n, (b.val n).val ≤ K := by
  induction h with
  | refl => exact ha
  | tail _ hh ih => exact bound_step hh ih

theorem not_connected : ¬ Zigzag zeroPath topPath := by
  intro h
  have hB := bound_path h ⟨0, fun _ => le_rfl⟩
  obtain ⟨K,hK⟩ := hB
  have hh := hK (K+1)
  change K+1 ≤ K at hh
  omega

end OMA.P_mo_383025

open OMA.P_mo_383025

theorem OMA.solution : type_of% @OMA.S_mo_383025.main := by
  refine ⟨?_, stage_path, ?_⟩
  · intro n
    apply thin_eq
    intro a
    exact Subtype.ext (Nat.min_eq_left a.property)
  let x := ConnectedComponents.mk zeroPath
  let y := ConnectedComponents.mk topPath
  have hxy : x ≠ y := fun h => not_connected (Quotient.exact h)
  refine ⟨Finsupp.single x 1, Finsupp.single y 1, ?_, ?_⟩
  · exact fun h => hxy (Finsupp.single_left_injective (by decide : (1 : ℚ) ≠ 0) h)
  · intro n
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 1
    apply Quotient.sound
    exact (zigzag_obj_of_zigzag (evalAt n ((project n).obj topPath)) (stage_path n)).symm
