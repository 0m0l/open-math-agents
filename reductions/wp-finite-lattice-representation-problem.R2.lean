import OMAStatements.S_wp_finite_lattice_representation_problem

/-! Represent an interval above a subgroup using unary operations.
Send a congruence to the subgroup carrying the base point into its class.
For the inverse, compare representatives by their left quotient. -/

namespace OMA.R_wp_finite_lattice_representation_problem_R2

open OMA.S_wp_finite_lattice_representation_problem

-- The finite subgroup interval problem.
def H1 : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L],
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nonempty (L ≃o Set.Ici H)

-- Realize a prescribed stabilizer by a transitive finite action.
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    ∃ (A : Type) (_ : Finite A) (_ : MulAction G A) (a : A),
      (∀ x : A, ∃ g : G, g • a = x) ∧ MulAction.stabilizer G a = H

theorem main : H1 → H2 → type_of% @OMA.S_wp_finite_lattice_representation_problem.main := by
  intro intervals actions L _ _ _
  obtain ⟨G, grp, fin, H, ⟨e⟩⟩ := intervals L
  obtain ⟨A, fa, act, a, orbit, hs⟩ := actions G H
  let ar : G → ℕ := fun _ => 1
  let op : ∀ g, (Fin (ar g) → A) → A := fun g x => g • x 0
  let C := {r : Setoid A // IsCongruence ar op r}
  have shift (r : C) (g : G) {x y : A} (h : r.val x y) :
      r.val (g • x) (g • y) :=
    r.property g (fun _ => x) (fun _ => y) (fun _ => h)
  let F : C → Set.Ici H := fun r =>
    ⟨{ carrier := {g : G | r.val a (g • a)}
       one_mem' := by
         change r.val a ((1 : G) • a)
         rw [one_smul]
       mul_mem' := by
         intro g h hg hh
         change r.val a ((g * h) • a)
         rw [mul_smul]
         exact r.val.iseqv.trans hg (shift r g hh)
       inv_mem' := by
         intro g hg
         have h := shift r g⁻¹ (x := a) (y := g • a) hg
         rw [inv_smul_smul] at h
         exact r.val.iseqv.symm h }, by
       intro g hg
       change r.val a (g • a)
       rw [← hs, MulAction.mem_stabilizer_iff] at hg
       rw [hg]⟩
  -- Every related pair can be translated back to the base point.
  have order (r s : C) : F r ≤ F s ↔ r ≤ s := by
    constructor
    · intro h x y hxy
      obtain ⟨g, rfl⟩ := orbit x
      have ht := shift r g⁻¹ hxy
      rw [inv_smul_smul] at ht
      obtain ⟨k, hk⟩ := orbit (g⁻¹ • y)
      rw [← hk] at ht
      have hu : s.val a (k • a) := h (show k ∈ (F r).val from ht)
      rw [hk] at hu
      simpa only [smul_inv_smul] using shift s g hu
    · intro h g hg
      exact h (show r.val a (g • a) from hg)
  have onto : Function.Surjective F := by
    intro K
    have fix {g : G} (hg : g • a = a) : g ∈ K.val := by
      apply (show H ≤ K.val from K.property)
      rw [← hs, MulAction.mem_stabilizer_iff]
      exact hg
    -- Changing representatives multiplies the quotient by stabilizer elements.
    have changeRep {g h u v : G} (hu : u • a = g • a) (hv : v • a = h • a)
        (hk : g⁻¹ * h ∈ K.val) : u⁻¹ * v ∈ K.val := by
      have hl : u⁻¹ * g ∈ K.val := fix (by rw [mul_smul, ← hu, inv_smul_smul])
      have hr : h⁻¹ * v ∈ K.val := fix (by rw [mul_smul, hv, inv_smul_smul])
      simpa only [mul_assoc, mul_inv_cancel_left] using K.val.mul_mem hl (K.val.mul_mem hk hr)
    let R : Setoid A :=
      { r := fun x y => ∀ g h : G, g • a = x → h • a = y → g⁻¹ * h ∈ K.val
        iseqv := {
          refl := by
            intro x g h hg hh
            apply fix
            rw [mul_smul, hh, ← hg, inv_smul_smul]
          symm := by
            intro x y hxy g h hg hh
            simpa using K.val.inv_mem (hxy h g hh hg)
          trans := by
            intro x y z hxy hyz g h hg hh
            obtain ⟨t, ht⟩ := orbit y
            simpa only [mul_assoc, mul_inv_cancel_left] using
              K.val.mul_mem (hxy g t hg ht) (hyz t h ht hh) } }
    have comp : IsCongruence ar op R := by
      intro t x y hxy g h hg hh
      change g • a = t • x 0 at hg
      change h • a = t • y 0 at hh
      have hk := hxy 0 (t⁻¹ * g) (t⁻¹ * h)
        (by rw [mul_smul, hg, inv_smul_smul]) (by rw [mul_smul, hh, inv_smul_smul])
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hk
    refine ⟨⟨R, comp⟩, Subtype.ext (SetLike.ext fun g => ?_)⟩
    change R a (g • a) ↔ g ∈ K.val
    constructor
    · intro h
      simpa using h 1 g (one_smul G a) rfl
    · intro h u v hu hv
      exact changeRep (g := 1) (h := g) (hu.trans (one_smul G a).symm) hv (by simpa)
  exact ⟨A, fa, G, ar, op,
    ⟨e.trans (OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff F order) onto).symm⟩⟩

end OMA.R_wp_finite_lattice_representation_problem_R2
