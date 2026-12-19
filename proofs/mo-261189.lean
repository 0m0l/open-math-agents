import OMAStatements.S_mo_261189
import Mathlib

-- Problem: mo-261189
-- Upstream: https://mathoverflow.net/questions/261189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_261189
open Module Module.End Polynomial Representation

lemma bound (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
    s.sum.re ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    exact add_le_add (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))
      ((Complex.re_le_norm a).trans_eq (h a (by simp)))

variable {G : Type*} [Group G] [Fintype G]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma faithfulStep (ρ : Representation ℂ G V) (g : G)
    (he : ρ.character g = ρ.character 1) : ρ g = 1 := by
  let f : Module.End ℂ V := ρ g
  let n := Fintype.card G
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hp : f ^ n = 1 := by
    unfold f n
    rw [← map_pow, pow_card_eq_one, map_one]
  have hs : f.IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : ℂ) (show (n : ℂ) ≠ 0 by exact_mod_cast hn) one_ne_zero).squarefree
    simp [hp]
  have sp := IsAlgClosed.splits f.charpoly
  rw [char_one] at he
  change LinearMap.trace ℂ V f = _ at he
  rw [trace_eq_sum_roots_charpoly_of_splits sp, ← f.charpoly_natDegree,
    sp.natDegree_eq_card_roots] at he
  have unit : ∀ z ∈ f.charpoly.roots, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨v,hv⟩ := ((f.hasEigenvalue_iff_isRoot_charpoly z).mpr
      ((mem_roots f.charpoly_monic.ne_zero).mp hz)).exists_hasEigenvector
    apply Complex.norm_eq_one_of_pow_eq_one _ hn
    apply smul_left_injective ℂ hv.2
    simpa [hp] using (hv.pow_apply n).symm
  have ht : ⊤ ≤ f.eigenspace 1 := by
    rw [← hs.iSup_eigenspace_eq_top]
    apply iSup_le
    intro z
    by_cases hz : f.HasEigenvalue z
    · have hm := (mem_roots f.charpoly_monic.ne_zero).mpr
        ((f.hasEigenvalue_iff_isRoot_charpoly z).mp hz)
      have hu := unit z hm
      obtain ⟨s,hs'⟩ := Multiset.exists_cons_of_mem hm
      rw [hs'] at he unit
      have hb := bound s fun a ha => unit a (Multiset.mem_cons_of_mem ha)
      have hr := congrArg Complex.re he
      simp at hr
      have hr' : z.re = 1 := by linarith [Complex.re_le_norm z]
      have hi := Complex.abs_re_eq_norm.mp (by rw [hr', abs_one, hu])
      have : z = 1 := Complex.ext hr' hi
      rw [this]
    · exact le_of_eq_of_le (not_ne_iff.mp hz) bot_le
  ext v
  exact (mem_eigenspace_iff.mp (ht (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V)))).trans (one_smul ℂ v)

lemma principal (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (h : ∀ g, ρ g = 1) : ρ.character = fun _ => 1 := by
  classical
  have hc : ∀ g, ρ.character g = (finrank ℂ V : ℂ) := by
    intro g
    simp [Representation.character, h]
  have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let _ := invertibleOfNonzero hn
  have he := ρ.char_orthonormal ρ
  rw [if_pos (show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl ρ⟩)] at he
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, inv_mul_cancel_left₀ hn] at he
  have he' : finrank ℂ V * finrank ℂ V = 1 := by exact_mod_cast he
  funext g
  rw [hc, Nat.eq_one_of_mul_eq_one_right he', Nat.cast_one]

open OMA.S_mo_261189

lemma reduction (H : NoNonprincipalIrreducibleCharacterRepeatsIdentityValue G)
    (a : G) (ha : a ≠ 1) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Nontrivial V]
    (kill : ∀ v, ρ a v = v) (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0) : False := by
  classical
  by_cases hi : ρ.IsIrreducible
  · have hc : ρ.character = fun _ => 1 := by
      by_contra hn
      apply H V ρ a hn ha
      have hh : ρ a = 1 := LinearMap.ext kill
      simp [Representation.character, hh]
    have hb : ρ.invariants = ⊥ := by
      exact eq_bot_iff.mpr fun v hv => fixed v hv
    have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    let _ := invertibleOfNonzero hn
    have he := ρ.card_inv_mul_sum_char_eq_finrank
    rw [hb] at he
    simp [hc, -Nat.card_eq_fintype_card, Fintype.card_eq_nat_card, hn] at he
  have hnt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ V) = ⊤)
  rw [Representation.IsIrreducible, isSimpleOrder_iff] at hi
  obtain ⟨S, hS⟩ := not_forall.mp (fun h => hi ⟨hnt,h⟩)
  have hbot : S.toSubmodule ≠ ⊥ := fun e => hS (.inl (Subrepresentation.toSubmodule_injective e))
  have htop : S.toSubmodule ≠ ⊤ := fun e => hS (.inr (Subrepresentation.toSubmodule_injective e))
  let _ := Submodule.nontrivial_iff_ne_bot.mpr hbot
  exact reduction H a ha S.toRepresentation (fun v => Subtype.ext (kill v))
    (fun v hv => Subtype.ext (fixed v fun g => congrArg Subtype.val (hv g)))
termination_by finrank ℂ V
decreasing_by exact Submodule.finrank_lt htop

lemma quotientStep (H : NoNonprincipalIrreducibleCharacterRepeatsIdentityValue G)
    (a : G) (ha : a ≠ 1) {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q]
    (p : G →* Q) (sur : Function.Surjective p) (pa : p a = 1) : False := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let t (g : G) := e.symm.trans ((Equiv.mulRight (p g)).trans e)
  have ht (g : G) (i : Fin n) : t g i = e (e.symm i * p g) := rfl
  let ρ : Representation ℂ G (Fin n → ℂ) :=
    { toFun := fun g => { toFun := fun v i => v (t g i)
                          map_add' := by intros; rfl
                          map_smul' := by intros; rfl }
      map_one' := by
        apply LinearMap.ext
        intro v
        funext i
        change v (t 1 i) = v i
        simp [ht]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        funext i
        change v (t (g*h) i) = v (t h (t g i))
        simp [ht, mul_assoc] }
  let S : Subrepresentation ρ :=
    { toSubmodule := { carrier := {v | ∑ i, v i = 0}
                       zero_mem' := by simp
                       add_mem' := by
                         intro v w hv hw
                         exact (Finset.sum_add_distrib).trans (by rw [show ∑ i, v i = 0 from hv, show ∑ i, w i = 0 from hw, add_zero])
                       smul_mem' := by
                         intro c v hv
                         change ∑ i, c * v i = 0
                         rw [← Finset.mul_sum, show ∑ i, v i = 0 from hv, mul_zero] }
      apply_mem_toSubmodule := fun g v hv => (Equiv.sum_comp (t g) v).trans hv }
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Q
  have hn : e x ≠ e y := e.injective.ne hxy
  let v : Fin n → ℂ := fun i => (if i = e x then 1 else 0) - (if i = e y then 1 else 0)
  have hv : v ∈ S.toSubmodule := by
    change ∑ i, v i = 0
    simp [v, Finset.sum_sub_distrib]
  have : Nontrivial S.toSubmodule := by
    refine ⟨⟨v,hv⟩, 0, fun he => ?_⟩
    have hh : v (e x) = 0 := congrArg (fun w : S.toSubmodule => w.val (e x)) he
    simp [v, hn] at hh
  apply reduction H a ha S.toRepresentation
  · intro w
    apply Subtype.ext
    funext i
    change w.val (t a i) = w.val i
    simp [ht, pa]
  intro w hw
  have hc (i : Fin n) : w.val i = w.val (e 1) := by
    obtain ⟨g,hg⟩ := sur (e.symm i)
    have hh : w.val (t g (e 1)) = w.val (e 1) :=
      congrArg (fun u : S.toSubmodule => u.val (e 1)) (hw g)
    simpa [ht, hg] using hh
  have hz : ∑ i, w.val i = 0 := w.property
  have hn' : n ≠ 0 := Fin.pos (e x) |>.ne'
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  exact Subtype.ext (funext fun i => (hc i).trans ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn')))

end OMA.Aux_mo_261189

open OMA.Aux_mo_261189

theorem OMA.solution : type_of% @OMA.S_mo_261189.main := by
  intro G _ _
  constructor
  · intro h
    refine ⟨h.toNontrivial, ?_⟩
    intro V _ _ _ ρ _ g hc hg he
    have hm : g ∈ ρ.ker := faithfulStep ρ g he
    rcases h.eq_bot_or_eq_top_of_normal ρ.ker inferInstance with hb | ht
    · rw [hb] at hm
      exact hg hm
    · exact hc (principal ρ fun x => show x ∈ ρ.ker by rw [ht]; trivial)
  rintro ⟨h,H⟩
  refine ⟨?_⟩
  intro N hN
  by_cases ht : N = ⊤
  · exact Or.inr ht
  left
  have := QuotientGroup.nontrivial_iff.mpr ht
  apply eq_bot_iff.mpr
  intro a ha
  by_contra hn
  exact quotientStep H a hn (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (QuotientGroup.eq_one_iff _ |>.mpr ha)
