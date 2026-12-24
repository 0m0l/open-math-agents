import OMAStatements.S_mo_335299
import Mathlib

open CategoryTheory Limits Abelian AlgebraicGeometry
open OMA.S_mo_335299 OMA.S_mo_335299.GlobalDepth

namespace OMA_Helpers
universe w v u
section
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

lemma ext_inj {S : ShortComplex C} (hS : S.ShortExact) (Y : C) {n : ℕ}
    (h1 : ∀ m, 1 + m = n → Subsingleton (Ext.{w} S.X₁ Y m)) :
    Function.Injective ((Ext.mk₀ S.g).precomp Y (zero_add n)) := by
  rcases n with _ | m
  · have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x1, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y x hx (n₀ := m) (by omega)
    have := h1 m (by omega)
    rw [Subsingleton.elim x1 0, Ext.comp_zero]

lemma mid {S : ShortComplex C} (hS : S.ShortExact) (Y : C) (n : ℕ)
    (h1 : Subsingleton (Ext.{w} S.X₁ Y n)) (h3 : Subsingleton (Ext.{w} S.X₃ Y n)) :
    Subsingleton (Ext.{w} S.X₂ Y n) := by
  have key : ∀ x : Ext.{w} S.X₂ Y n, x = 0 := by
    intro x
    obtain ⟨x3, rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y x (Subsingleton.elim _ _)
    rw [Subsingleton.elim x3 0, Ext.comp_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

omit [HasExt C] in
lemma ses_exact {A B : C} (t : A ⟶ B) [Epi t] :
    (ShortComplex.mk (kernel.ι t) t (kernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

end

local instance : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{w}) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits.{w, w} _

lemma colim_sub (G : ℕ ⥤ AddCommGrpCat.{w}) (h : ∀ n, Subsingleton (G.obj n)) :
    Subsingleton (↑(colimit G : AddCommGrpCat.{w})) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨j, x, rfl⟩ := Concrete.colimit_exists_rep G a
  obtain ⟨k, y, rfl⟩ := Concrete.colimit_exists_rep G b
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0, map_zero, map_zero]

lemma colim_nontriv (G : ℕ ⥤ AddCommGrpCat.{w})
    (h : ∀ n, Function.Injective (G.map (homOfLE (Nat.le_succ n))))
    (h0 : Nontrivial (G.obj 0)) : Nontrivial (↑(colimit G : AddCommGrpCat.{w})) := by
  have hi : ∀ k (f : (0:ℕ) ⟶ k), Function.Injective (G.map f) := by
    intro k
    induction k with
    | zero =>
      intro f
      rw [Subsingleton.elim f (𝟙 _), G.map_id]
      exact fun a b h => h
    | succ k ih =>
      intro f
      rw [Subsingleton.elim f (homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_succ k)), G.map_comp]
      exact (h k).comp (ih _)
  have hinj : Function.Injective (colimit.ι G 0) := by
    intro x y he
    obtain ⟨k, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq G x y he
    rw [Subsingleton.elim g f] at hfg
    exact hi k f hfg
  exact hinj.nontrivial

lemma enat_aux (e l h : ℕ∞) (h1 : min e l = min h l) (h2 : min h (l+1) ≤ e) (h3 : e ≤ l) :
    e = h := by
  induction e using ENat.recTopCoe <;> induction l using ENat.recTopCoe <;>
    induction h using ENat.recTopCoe <;> simp_all <;> norm_cast at * <;> omega

variable {Z X : Scheme.{0}} {i : Z ⟶ X} {F : GlobalDepth.Mod X}
local instance (X : Scheme.{0}) : HasExt.{1} (GlobalDepth.Mod X) := extInst X

lemma built_sub {B : GlobalDepth.Mod X} (hb : Built (Q i 0) B) :
    ∀ d : ℕ, (d : ℕ∞) < e i F → Subsingleton (Ext.{1} B F d) := by
  induction hb with
  | base =>
    intro d hd
    by_contra! h
    exact hd.not_ge (iInf₂_le d h)
  | summand s r hr _ ih =>
    intro d hd
    have := ih d hd
    apply Function.Injective.subsingleton (f := (Ext.mk₀ r).precomp F (zero_add d))
    apply Function.LeftInverse.injective (g := (Ext.mk₀ s).precomp F (zero_add d))
    intro x
    change (Ext.mk₀ s).comp ((Ext.mk₀ r).comp x (zero_add d)) (zero_add d) = x
    rw [Ext.mk₀_comp_mk₀_assoc, hr, Ext.mk₀_id_comp]
  | extension S hs _ _ ih1 ih3 => exact fun d hd => mid hs F d (ih1 d hd) (ih3 d hd)
  | quotient S hs _ _ ih1 ih2 =>
    intro d hd
    have := ih2 d hd
    refine Function.Injective.subsingleton (ext_inj hs F (n := d) ?_)
    intro m hm
    exact ih1 m (lt_trans (by exact_mod_cast show m < d by omega) hd)

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_335299.main := by
  intro Z X _ i _ F _
  let := extInst X
  have ht : ∀ n, Epi (transition i n) := by
    intro n
    apply epi_of_epi_fac (f := cokernel.π (inc i (n+1))) (h := cokernel.π (inc i n))
    exact cokernel.π_desc _ _ _
  have hl : ∀ d : ℕ, (d : ℕ∞) < l i F → ∀ n, Subsingleton (Ext.{1} (layer i n) F d) := by
    intro d hd n
    by_contra! hn
    exact hd.not_ge (iInf₂_le d ⟨n, hn⟩)
  have ha : min (e i F) (l i F) ≤ h i F := by
    refine le_iInf₂ fun d hd => le_of_not_gt fun hlt => ?_
    obtain ⟨he, hL⟩ := lt_min_iff.mp hlt
    refine (not_subsingleton_iff_nontrivial.mpr hd) (colim_sub (diagram i F d) ?_)
    intro n
    change Subsingleton (Ext.{1} (Q i n) F d)
    induction n with
    | zero =>
      by_contra! hn
      exact he.not_ge (iInf₂_le d hn)
    | succ n ih => exact mid (ses_exact (transition i n)) F d (hl d hL n) ih
  have hb : min (h i F) (l i F + 1) ≤ e i F := by
    refine le_iInf₂ fun d hd => le_of_not_gt fun hlt => ?_
    obtain ⟨hh, hL⟩ := lt_min_iff.mp hlt
    refine hh.not_ge (iInf₂_le d (colim_nontriv (diagram i F d) ?_ hd))
    intro n
    unfold diagram
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine ext_inj (ses_exact (transition i n)) F (n := d) (fun m hm => hl m ?_ n)
    by_contra! hle
    apply hL.not_ge
    rw [← hm, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add_right hle _
  have hc : min (e i F) (l i F) = min (h i F) (l i F) :=
    le_antisymm (le_min ha (min_le_right _ _))
      (le_min (le_trans (min_le_min_left _ le_self_add) hb) (min_le_right _ _))
  have hd := enat_aux _ _ _ hc hb
  refine ⟨hc, hb, hd, fun H => hd ?_⟩
  apply le_iInf₂
  rintro d ⟨n, hn⟩
  exact le_of_not_gt fun hlt => (not_subsingleton_iff_nontrivial.mpr hn) (built_sub (H n) d hlt)
