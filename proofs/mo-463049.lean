import OMAStatements.S_mo_463049
import Mathlib

namespace OMA.S_mo_463049
open OMA.S_mo_463049

noncomputable section
variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

def kact (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    MulAction (PermImage G X × PermImage H Y) {f : X → Y // P f} where
  smul k f := ⟨fun x => k.2.val (f.val (k.1.val⁻¹ x)), by
    obtain ⟨g, hg⟩ := k.1.property
    obtain ⟨h, hh⟩ := k.2.property
    have := hP g h f.val f.property
    rw [← hg, ← hh]
    exact this⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    rfl
  mul_smul a b f := by
    apply Subtype.ext
    funext x
    rfl

theorem burn (K S : Type*) [Group K] [Fintype K] [MulAction K S] [Finite S] :
    Nat.card (MulAction.orbitRel.Quotient K S) * Nat.card K
      = ∑ k : K, Nat.card (MulAction.fixedBy S k) := by
  classical
  haveI := Fintype.ofFinite S
  have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K S
  simp only [← Nat.card_eq_fintype_card] at this
  exact this.symm

end

theorem X_main : ∀ (G H X Y : Type*) [Group G] [Group H]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)),
    Nat.card (admissibleOrbits P hP) = orbitCountFormula G H P := by
  intro G H X Y _ _ _ _ _ _ P hP
  classical
  letI := kact P hP
  letI : Fintype (PermImage G X × PermImage H Y) := Fintype.ofFinite _
  have hS : Finite {f : X → Y // P f} := inferInstance
  have hq : Nat.card (admissibleOrbits P hP) =
      Nat.card (MulAction.orbitRel.Quotient (PermImage G X × PermImage H Y) {f : X → Y // P f}) := by
    apply Nat.card_congr
    refine Quotient.congr (Equiv.refl _) ?_
    intro a b
    constructor
    · rintro ⟨⟨g, h⟩, e⟩
      exact ⟨(⟨MulAction.toPermHom G X g, ⟨g, rfl⟩⟩, ⟨MulAction.toPermHom H Y h, ⟨h, rfl⟩⟩), e⟩
    · rintro ⟨⟨p, q⟩, e⟩
      obtain ⟨g, hg⟩ := p.property
      obtain ⟨h, hh⟩ := q.property
      refine ⟨(g, h), Subtype.ext ?_⟩
      have e' : ((p, q) • b : {f : X → Y // P f}) = a := e
      rw [← e']
      funext x
      change h • b.val (g⁻¹ • x) = q.val (b.val (p.val⁻¹ x))
      rw [← hg, ← hh]
      rfl
  have hb := burn (PermImage G X × PermImage H Y) {f : X → Y // P f}
  have hsum : ∑ k : PermImage G X × PermImage H Y, Nat.card (MulAction.fixedBy {f : X → Y // P f} k)
      = ∑ p : PermImage G X × PermImage H Y,
        Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)} := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun k => ?_)
    apply Nat.card_congr
    exact
      { toFun := fun f => ⟨f.1.val, f.1.property, fun x => by
          have h1 : k.2.val (f.1.val (k.1.val⁻¹ x)) = f.1.val x :=
            congrFun (congrArg Subtype.val (MulAction.mem_fixedBy.mp f.2)) x
          change f.1.val (k.1.val⁻¹ x) = k.2.val⁻¹ (f.1.val x)
          rw [Equiv.Perm.eq_inv_iff_eq]
          exact h1⟩
        invFun := fun f => ⟨⟨f.1, f.2.1⟩, MulAction.mem_fixedBy.mpr (Subtype.ext (funext fun x => by
          have h2 : f.1 (k.1.val⁻¹ x) = k.2.val⁻¹ (f.1 x) := f.2.2 x
          exact Equiv.Perm.eq_inv_iff_eq.mp h2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  unfold orbitCountFormula
  rw [hq, ← hsum, ← hb, Nat.mul_div_cancel _ Nat.card_pos]

end OMA.S_mo_463049

theorem OMA.solution : type_of% @OMA.S_mo_463049.main := OMA.S_mo_463049.X_main
