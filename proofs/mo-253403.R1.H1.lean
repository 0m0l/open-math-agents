import OMAReductions.R_mo_253403_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.R_mo_253403_R1
open scoped BigOperators

private theorem primeActionFixesSmall (G X : Type) [Group G] [MulAction G X]
    [Finite X] (g : G) (p : ℕ) (hp : p.Prime) (hg : orderOf g = p)
    (hX : Nat.card X < p) (x : X) : g • x = x := by
  classical
  let C := Subgroup.zpowers g
  have hc : Nat.card C = p := (Nat.card_zpowers (a := g)).trans hg
  letI : Finite C := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero)
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite (MulAction.orbit C x)
  letI := Fintype.ofFinite (MulAction.stabilizer C x)
  have hd : Nat.card (MulAction.orbit C x) ∣ p := by
    refine ⟨Nat.card (MulAction.stabilizer C x), ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group, ← Nat.card_eq_fintype_card, hc]
  have hb := (Nat.card_le_card_of_injective _ Subtype.val_injective :
    Nat.card (MulAction.orbit C x) ≤ Nat.card X).trans_lt hX
  have ho : Nat.card (MulAction.orbit C x) = 1 :=
    ((Nat.dvd_prime hp).mp hd).resolve_right (ne_of_lt hb)
  haveI := (Nat.card_eq_one_iff_unique.mp ho).1
  let a : C := ⟨g, Subgroup.mem_zpowers g⟩
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨a • x, ⟨a, rfl⟩⟩ : MulAction.orbit C x)
    ⟨x, ⟨1, one_smul C x⟩⟩)

private theorem roots_fixed : H1 := by
  intro K G _ _ _ g p hp hg z hz
  classical
  by_cases h1 : z = 1
  · simp [h1]
  let r := Polynomial.nthRootsFinset p (1 : K)
  let X : SubMulAction G K :=
    { carrier := ↑(r.erase 1)
      smul_mem' := by
        intro a y hy
        obtain ⟨hy1, hyr⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro he
          exact hy1 ((MulSemiringAction.toRingEquiv G K a).injective (by simpa using he))
        · exact Polynomial.map_mem_nthRootsFinset_one hyr
            (MulSemiringAction.toRingEquiv G K a) }
  letI : Finite X := inferInstanceAs (Finite (↑(r.erase 1) : Type))
  have hr : r.card ≤ p :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p (1 : K))
  have hmem : (1 : K) ∈ r := Polynomial.one_mem_nthRootsFinset hp.pos
  have he : (r.erase 1).card < p := by
    rw [Finset.card_erase_of_mem hmem]
    exact (Nat.sub_lt (Finset.card_pos.mpr ⟨1, hmem⟩) Nat.one_pos).trans_le hr
  have hc : Nat.card X < p := by
    change Nat.card (↑(r.erase 1) : Type) < p
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact he
  let y : X := ⟨z, Finset.mem_erase.mpr ⟨h1, (Polynomial.mem_nthRootsFinset hp.pos 1).mpr hz⟩⟩
  exact congrArg Subtype.val (primeActionFixesSmall G X g p hp hg hc y)


theorem OMA.solution : OMA.R_mo_253403_R1.H1 := roots_fixed
