import OMAStatements.S_mo_40991
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# A permutation group with no residually finite cover having amenable kernel

Credit: @bdilouya
Andreas Thom's first question at https://mathoverflow.net/questions/40991
Also Kourovka Notebook 21.118 and Kionke and Schesler, arXiv:2304.09307, Question 11.2.

The proposed reduction in open-math-agents PR 258028 uses separate finite
quotients in a finitely generated setting. Here the witness has large cardinality.
A single pair of kernel elements passes a whole family of finite tests, one
for each nonidentity word in two generators. Thus the kernel contains a free
group of rank two. This argument leaves countable witnesses open.
-/

open OMA.S_mo_40991
namespace Thom40991

private theorem first_letter (b : Bool) (w : FreeGroup Bool)
    (h : w.toWord.head? ≠ some (b, false)) :
    (FreeGroup.of b * w).toWord.head? = some (b, true) := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append,
    FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases hw : w.toWord with
  | nil => rfl
  | cons x xs =>
    obtain ⟨a, s⟩ := x
    have hn : ¬ (b = a ∧ true = !s) := by
      rintro ⟨rfl, hs⟩
      cases s
      · exact h (by rw [hw]; rfl)
      · contradiction
    dsimp only
    rw [if_neg hn]
    rfl

private theorem impossible {K : Type} [Group K] (hK : IsAmenable K) (f : FreeGroup Bool →* K)
    (hf : Function.Injective f) : False := by
  obtain ⟨μ, hpos, hfull, hadd, hinv⟩ := hK
  -- Choose a base point for each orbit of the free group acting on K by left multiplication.
  let r (x : K) := (QuotientGroup.mk x⁻¹ : K ⧸ f.range).out
  have hex (x : K) : ∃ w, f w = x * r x := by
    apply MonoidHom.mem_range.mp
    have hm := QuotientGroup.eq.mp (QuotientGroup.out_eq'
      (QuotientGroup.mk x⁻¹ : K ⧸ f.range)).symm
    rwa [inv_inv] at hm
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice hex
  have heq (w : FreeGroup Bool) (x : K) : p (f w * x) = w * p x := by
    have hr : r (f w * x) = r x := by
      have hmem : (f w)⁻¹ ∈ f.range := f.range.inv_mem ⟨w, rfl⟩
      unfold r
      rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ hmem]
    apply hf
    rw [hp, hr, map_mul, hp, mul_assoc]
  have hmono {s t : Set K} (h : s ⊆ t) : μ s ≤ μ t := by
    have ha := hadd s (t \ s) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel h] at ha
    exact ha.symm ▸ le_add_of_nonneg_right (hpos (t \ s))
  -- For each generator, the two possible first letters together have measure at least one.
  let A (b s : Bool) := {x : K | (p x).toWord.head? = some (b, s)}
  let B (b : Bool) := A b false ∪ A b true
  have lower (b : Bool) : 1 ≤ μ (B b) := by
    have sub : (fun x => f (FreeGroup.of b) * x) '' (A b false)ᶜ ⊆ A b true := by
      rintro _ ⟨x, hx, rfl⟩
      change (p (f (FreeGroup.of b) * x)).toWord.head? = _
      rw [heq]
      exact first_letter b _ hx
    have hd : Disjoint (A b false) (A b true) := by
      apply Set.disjoint_left.mpr
      intro x h₁ h₂
      simp only [A, Set.mem_ofPred_eq] at h₁ h₂
      exact Bool.false_ne_true (congrArg Prod.snd (Option.some.inj (h₁.symm.trans h₂)))
    have hle := hmono sub
    rw [hinv] at hle
    unfold B
    rw [hadd _ _ hd, ← hfull, ← Set.union_compl_self (A b false),
      hadd _ _ disjoint_compl_right]
    exact add_le_add_right hle _
  have hd : Disjoint (B false) (B true) := by
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    simp only [B, A, Set.mem_union, Set.mem_ofPred_eq] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      exact Bool.false_ne_true (congrArg Prod.fst (Option.some.inj (h₁.symm.trans h₂)))
  have hle := hmono (Set.subset_univ (B false ∪ B true))
  rw [hadd _ _ hd, hfull] at hle
  exact (not_le_of_gt (lt_add_of_pos_right (1 : ℝ) zero_lt_one))
    ((add_le_add (lower false) (lower true)).trans hle)

private abbrev F := FreeGroup Bool
private abbrev WordTest := {w : F // w ≠ 1}
private abbrev Index := Set (WordTest → ℕ)
private abbrev Space := F × (Index → ℤ)
private abbrev G := Equiv.Perm Space

/-- Constant left multiplication, independent of all counters. -/
private def diagonal : F →* G where
  toFun a :=
    { toFun := fun x => (a * x.1, x.2)
      invFun := fun x => (a⁻¹ * x.1, x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    change ((1 : F) * x.1, x.2) = x
    simp
  map_mul' a b := by
    apply Equiv.Perm.ext
    intro x
    change ((a * b) * x.1, x.2) = (a * (b * x.1), x.2)
    rw [mul_assoc]

private theorem diag_inj : Function.Injective diagonal := by
  intro a b h
  have he := congrArg (fun g : G => (g (1, fun _ => 0)).1) h
  change a * 1 = b * 1 at he
  simpa using he

open scoped Classical in
private noncomputable def delta (i k : Index) : ℤ := if k = i then 1 else 0

/-- Increment only the indicated counter. -/
private noncomputable def shift (i : Index) : G where
  toFun x := (x.1, x.2 + delta i)
  invFun x := (x.1, x.2 - delta i)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

/-- Use one counter to determine a power of a free group element. -/
private def twist (a : F) (i : Index) : G where
  toFun x := (a ^ (x.2 i) * x.1, x.2)
  invFun x := ((a ^ (x.2 i))⁻¹ * x.1, x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

private def defect {B : Type} [Group B] (u t : B) := u * t * (t * u)⁻¹

private theorem map_defect {B C : Type} [Group B] [Group C] (p : B →* C) (u t : B) :
    p (defect u t) = defect (p u) (p t) := by
  simp only [defect, map_mul, map_inv]

private theorem diagonal_defect (a : F) (i : Index) :
    defect (twist a i) (shift i) = diagonal a := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.Perm.ext
  intro x
  change (a ^ ((x.2 + delta i) i) * x.1, x.2 + delta i) =
    (a * (a ^ (x.2 i) * x.1), x.2 + delta i)
  rw [Pi.add_apply, show delta i i = 1 by simp [delta], add_comm, zpow_add,
    zpow_one, mul_assoc]

private theorem other_defect (a : F) {i j : Index} (h : i ≠ j) :
    defect (twist a i) (shift j) = 1 := by
  apply mul_inv_eq_one.mpr
  apply Equiv.Perm.ext
  intro x
  change (a ^ ((x.2 + delta j) i) * x.1, x.2 + delta j) =
    (a ^ (x.2 i) * x.1, x.2 + delta j)
  rw [Pi.add_apply, show delta j i = 0 by simp [delta, h], add_zero]

/-- An entire sequence of finite tests fails to distinguish two different indices. -/
private theorem collision {H : Type} [Group H] (t : Index → H)
    (L : WordTest → Subgroup H) [∀ w, (L w).Normal] [∀ w, Finite (H ⧸ L w)] :
    ∃ i j, i ≠ j ∧ ∀ w, QuotientGroup.mk' (L w) (t i) = QuotientGroup.mk' (L w) (t j) := by
  have enc (w : WordTest) : ∃ c : H ⧸ L w → ℕ, Function.Injective c :=
    Countable.exists_injective_nat _
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice enc
  let profile (i : Index) (w : WordTest) := c w (QuotientGroup.mk' (L w) (t i))
  by_contra h
  apply Function.cantor_injective profile
  intro i j he
  by_contra hne
  exact h ⟨i, j, hne, fun w => hc w (congrFun he w)⟩

/-- A lift of a prescribed diagonal element which all the tests kill.
Use the same twist with two different translations. -/
private theorem adjust {H : Type} [Group H] (π : H →* G) (hs : Function.Surjective π)
    (L : WordTest → Subgroup H) [∀ w, (L w).Normal] [∀ w, Finite (H ⧸ L w)]
    (a : F) : ∃ d : H, π d = diagonal a ∧ ∀ w, QuotientGroup.mk' (L w) d = 1 := by
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice (fun i => hs (shift i))
  obtain ⟨i, j, hij, h⟩ := collision t L
  obtain ⟨u, hu⟩ := hs (twist a i)
  refine ⟨defect u (t i) * (defect u (t j))⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, map_defect, map_defect, hu, ht, ht, diagonal_defect,
      other_defect a hij, inv_one, mul_one]
  · intro w
    rw [map_mul, map_inv, map_defect, map_defect, h w, mul_inv_cancel]

/-- Separate the words on two lifts, then correct the lifts into the kernel
without changing any of these tests. -/
private theorem force_free {H : Type} [Group H] (hH : IsResiduallyFinite H)
    (N : Subgroup H) [N.Normal] (e : H ⧸ N ≃* G) :
    ∃ f : F →* N, Function.Injective f := by
  let π := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hs : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun b => hs (diagonal (FreeGroup.of b)))
  let ρ := FreeGroup.lift a
  have lifts : π.comp ρ = diagonal := by
    apply FreeGroup.ext_hom
    intro b
    rw [MonoidHom.comp_apply, show ρ (FreeGroup.of b) = a b from
      FreeGroup.lift_apply_of, ha]
  have sep (w : WordTest) :
      ∃ L : Subgroup H, L.Normal ∧ Finite (H ⧸ L) ∧ ρ w.val ∉ L := by
    apply hH
    intro hw
    apply w.property
    apply diag_inj
    rw [← lifts, MonoidHom.comp_apply, hw, map_one, map_one]
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice sep
  have : ∀ w, (L w).Normal := fun w => (hL w).1
  have : ∀ w, Finite (H ⧸ L w) := fun w => (hL w).2.1
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice
    (fun b => adjust π hs L (FreeGroup.of b))
  have mem (b : Bool) : a b * (d b)⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply e.injective
    change π (a b * (d b)⁻¹) = e 1
    rw [map_mul, map_inv, ha, (hd b).1, mul_inv_cancel, map_one]
  let f := FreeGroup.lift (fun b => (⟨_, mem b⟩ : N))
  refine ⟨f, (injective_iff_map_eq_one f).mpr ?_⟩
  intro u hu
  by_contra hne
  let w : WordTest := ⟨u, hne⟩
  let q := QuotientGroup.mk' (L w)
  have same : q.comp ρ = (q.comp N.subtype).comp f := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, ρ, f, FreeGroup.lift_apply_of, Subgroup.coe_subtype]
    rw [map_mul, map_inv, show q (d b) = 1 from (hd b).2 w, inv_one, mul_one]
  apply (hL w).2.2
  apply (QuotientGroup.eq_one_iff _).mp
  change (q.comp ρ) u = 1
  rw [same, MonoidHom.comp_apply, hu, map_one]

end Thom40991

open Thom40991

theorem OMA.solution : type_of% @OMA.S_mo_40991.main := by
  refine ⟨G, inferInstance, ?_⟩
  rintro ⟨H, h, N, hn, hH, hN, ⟨e⟩⟩
  obtain ⟨f, hf⟩ := force_free hH N e
  exact impossible hN f hf
