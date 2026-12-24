import OMAReductions.R_wp_unknotting_problem_R1

-- Credit: @qixingyiguan
/-!
# From a closed braid presentation to a finite coloring

Use one generator per strand and impose the closing relations after applying
the braid to the free generators. The periodic extension only fills unused
coordinates of the sequence model in #285130 by @zxcipo753. Above n the
action is the identity, so those extra relators are trivial.

The two inputs concern the abstract group: recognition of the unknot by
cyclicity, and residual finiteness. Neither input asks for a coloring.
-/

namespace OMA.R_wp_unknotting_problem_R1_H1_R1

open OMA.S_wp_unknotting_problem

/-- A cyclic closure group forces Markov equivalence to the single strand. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Word n),
    let x := fun j : ℕ => FreeGroup.of (⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1))
    let T := fun (i : ℕ) (s : Bool) (y : ℕ → FreeGroup (Fin (n+1))) (k : ℕ) =>
      if k = i then (if s then y i * y (i+1) * (y i)⁻¹ else y (i+1))
      else if k = i+1 then (if s then y i else (y (i+1))⁻¹ * y i * y (i+1))
      else y k
    let z := w.foldl (fun y c => T c.1.val c.2 y) x
    let R := Set.range (fun j => z j * (x j)⁻¹)
    IsCyclic (PresentedGroup R) → Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

/-- Residual finiteness for the group of a closed braid. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Word n),
    let x := fun j : ℕ => FreeGroup.of (⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1))
    let T := fun (i : ℕ) (s : Bool) (y : ℕ → FreeGroup (Fin (n+1))) (k : ℕ) =>
      if k = i then (if s then y i * y (i+1) * (y i)⁻¹ else y (i+1))
      else if k = i+1 then (if s then y i else (y (i+1))⁻¹ * y i * y (i+1))
      else y k
    let z := w.foldl (fun y c => T c.1.val c.2 y) x
    let R := Set.range (fun j => z j * (x j)⁻¹)
    Group.ResiduallyFinite (PresentedGroup R)

/-- Noncyclicity is already visible on two of the named generators.
We can prescribe one of them in advance. -/
lemma different_generator {α : Type} (R : Set (FreeGroup α)) (a : α)
    (h : ¬ IsCyclic (PresentedGroup R)) :
    ∃ b : α, (PresentedGroup.of b : PresentedGroup R) ≠ PresentedGroup.of a := by
  by_contra! he
  apply h
  let g : PresentedGroup R := PresentedGroup.of a
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, top_unique ?_⟩
  intro u _
  apply PresentedGroup.generated_by R (Subgroup.zpowers g) _ u
  intro j
  rw [he j]
  exact Subgroup.mem_zpowers g

/-- Quotient by a finite index normal subgroup separating the two entries. -/
lemma separate {G : Type} [Group G] [Group.ResiduallyFinite G] (u v : G) (h : u ≠ v) :
    ∃ (K : Type) (_ : Finite K) (_ : Group K) (f : G →* K), f u ≠ f v := by
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite u v h
  exact ⟨G ⧸ N.toSubgroup, inferInstance, inferInstance, QuotientGroup.mk' N.toSubgroup, hN⟩

theorem main : H1 → H2 → OMA.R_wp_unknotting_problem_R1.H1 := by
  intro recognize residual n w nontrivialClosure
  let x := fun j : ℕ => FreeGroup.of (⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1))
  let T := fun (i : ℕ) (s : Bool) (y : ℕ → FreeGroup (Fin (n+1))) (k : ℕ) =>
    if k = i then (if s then y i * y (i+1) * (y i)⁻¹ else y (i+1))
    else if k = i+1 then (if s then y i else (y (i+1))⁻¹ * y i * y (i+1))
    else y k
  let z := w.foldl (fun y c => T c.1.val c.2 y) x
  let R := Set.range (fun j => z j * (x j)⁻¹)
  have nc : ¬ IsCyclic (PresentedGroup R) :=
    fun hc => nontrivialClosure (recognize n w hc)
  letI : Group.ResiduallyFinite (PresentedGroup R) := residual n w
  obtain ⟨j, hj⟩ := different_generator R 0 nc
  let π := PresentedGroup.mk R
  have onStrand (b : Fin (n+1)) : π (x b.val) = PresentedGroup.of b := by
    have e : (⟨b.val % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1)) = b :=
      Fin.ext (Nat.mod_eq_of_lt b.isLt)
    unfold x
    rw [e]
    rfl
  have distinct : π (x j.val) ≠ π (x 0) := by
    change π (x j.val) ≠ π (x (0 : Fin (n+1)).val)
    rw [onStrand, onStrand]
    exact hj
  obtain ⟨K, fin, grp, f, hf⟩ := separate _ _ distinct
  let F := f.comp π
  refine ⟨K, fin, grp, F ∘ x, ?_, j.val, Nat.le_of_lt_succ j.isLt, hf⟩
  have closed : π ∘ z = π ∘ x := by
    funext k
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := R) (x := z k) (y := x k) ⟨k, rfl⟩
  have projected : F ∘ z = F ∘ x := congrArg (fun y => f ∘ y) closed
  exact (OMA.R_wp_unknotting_problem_R1.transport_colors F w x).trans projected

end OMA.R_wp_unknotting_problem_R1_H1_R1
