import OMAStatements.S_mo_464092
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

namespace OMA

private lemma fixed_over_prime_field {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Fintype G] (hG : IsPGroup p G) (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Nontrivial V] [DistribMulAction G V] :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, g • v = v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let W : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range fun g : G => g • v)
  have hvW : v ∈ W := by
    apply Submodule.subset_span
    exact ⟨1, one_smul G v⟩
  have : Nontrivial W :=
    ⟨⟨⟨v, hvW⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have : Module.Finite (ZMod p) W :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Finite W := Module.finite_of_finite (ZMod p)
  have hcard : p ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_pow_self p (ne_of_gt Module.finrank_pos)
  have stable (g : G) (x : V) (hx : x ∈ W) : g • x ∈ W := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨g * a, mul_smul g a v⟩
    | zero => rw [smul_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact W.add_mem hx hy
    | smul c x _ hx =>
      have he : g • (c • x) = c • (g • x) :=
        ZMod.map_smul (DistribSMul.toAddMonoidHom V g) c x
      rw [he]
      exact W.smul_mem c hx
  letI : MulAction G W := {
    smul g x := ⟨g • x.val, stable g x.val x.property⟩
    one_smul x := Subtype.ext (one_smul G x.val)
    mul_smul g a x := Subtype.ext (mul_smul g a x.val) }
  have hzero : (0 : W) ∈ MulAction.fixedPoints G W :=
    fun g => Subtype.ext (smul_zero g : g • (0 : V) = 0)
  obtain ⟨w, hw, hne⟩ :=
    hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hcard hzero
  exact ⟨w.val, fun h => hne (Subtype.ext h.symm), fun g => congrArg Subtype.val (hw g)⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_464092.main := by
  intro p _ k _ _ G _ _ hG V _ _ _ _ _
  have hp : ∀ x : V, p • x = 0 := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]
  letI : Module (ZMod p) V := AddCommGroup.zmodModule hp
  exact OMA.fixed_over_prime_field hG V
