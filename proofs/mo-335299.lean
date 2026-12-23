import OMAStatements.S_mo_335299

open CategoryTheory Limits Abelian AlgebraicGeometry
noncomputable section
namespace OMA.S_mo_335299.GlobalDepth
local instance (X : Scheme.{0}) : HasExt.{1} (Mod X) := extInst X

lemma first_le {P : ℕ → Prop} {d : ℕ} (hd : P d) : first P ≤ d :=
  iInf_le_of_le d (iInf_le_of_le hd le_rfl)

lemma bound {P : ℕ → Prop} {b : ℕ∞} (hb : ∀ d : ℕ, (d : ℕ∞) < b → ¬ P d) :
    b ≤ first P :=
  le_iInf fun d => le_iInf fun hd => le_of_not_gt fun hlt => hb d hlt hd

section
variable {C : Type 1} [Category.{0} C] [Abelian C] [HasExt.{1} C]
    {S : ShortComplex C} {F : C} {d : ℕ}

lemma middle (hs : S.ShortExact) (a : Subsingleton (Ext.{1} S.X₁ F d))
    (b : Subsingleton (Ext.{1} S.X₃ F d)) : Subsingleton (Ext.{1} S.X₂ F d) := by
  suffices ∀ x : Ext.{1} S.X₂ F d, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hs F x (a.elim _ _)
  rw [← hy, b.elim y 0, Ext.comp_zero]

lemma reflectZero (hs : S.ShortExact)
    (a : ∀ k : ℕ, k < d → Subsingleton (Ext.{1} S.X₁ F k))
    (x : Ext.{1} S.X₃ F d) (hx : (Ext.mk₀ S.g).comp x (zero_add d) = 0) : x = 0 := by
  cases d with
  | zero =>
    have := hs.epi_g
    apply Ext.precomp_mk₀_injective_of_epi F S.g
    rw [map_zero]
    exact hx
  | succ k =>
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs F x hx (Nat.one_add k)
    rw [← hy, (a k (Nat.lt_succ_self _)).elim y 0, Ext.comp_zero]
end

variable {Z X : Scheme.{0}} (i : Z ⟶ X) (F : Mod X)

instance epiTransition (n : ℕ) : Epi (transition i n) := by
  apply epi_of_epi_fac (f := cokernel.π (inc i (n+1))) (h := cokernel.π (inc i n))
  exact cokernel.π_desc _ _ _

lemma seqExact (n : ℕ) :
    (ShortComplex.mk (kernel.ι (transition i n)) (transition i n)
      (kernel.condition _)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

local instance : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{1}) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget AddCommGrpCat.{1})


lemma colimZero (D : ℕ ⥤ AddCommGrpCat.{1}) (a : ∀ n, Subsingleton (D.obj n)) :
    Subsingleton ↥(colimit D : AddCommGrpCat.{1}) := by
  suffices ∀ x : ↥(colimit D : AddCommGrpCat.{1}), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep D x
  rw [(a n).elim y 0, map_zero]

lemma survives (D : ℕ ⥤ AddCommGrpCat.{1})
    (a : ∀ n : ℕ, Function.Injective (D.map (homOfLE (Nat.le_succ n))))
    (b : Nontrivial (D.obj 0)) : Nontrivial ↥(colimit D : AddCommGrpCat.{1}) := by
  have inj : ∀ (n : ℕ) (f : 0 ⟶ n), Function.Injective (D.map f) := by
    intro n
    induction n with
    | zero =>
      intro f
      rw [Subsingleton.elim f (𝟙 _), D.map_id]
      exact Function.injective_id
    | succ n ih =>
      intro f
      rw [Subsingleton.elim f (homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n)), D.map_comp]
      exact (a n).comp (ih _)
  suffices Function.Injective (colimit.ι D 0) from this.nontrivial
  intro x y hxy
  obtain ⟨j, f, g, hfg⟩ := (Limits.colimit_eq_iff D).mp hxy
  rw [Subsingleton.elim g f] at hfg
  exact inj j f hfg

lemma layerZero {d : ℕ} (hd : (d : ℕ∞) < l i F) (n : ℕ) :
    Subsingleton (Ext.{1} (layer i n) F d) := by
  apply not_nontrivial_iff_subsingleton.mp
  intro hn
  exact hd.not_ge (first_le (P := fun k => ∃ m, Nontrivial (Ext.{1} (layer i m) F k)) ⟨n, hn⟩)

lemma lower : min (e i F) (l i F) ≤ h i F := by
  apply bound
  intro d hd
  obtain ⟨he, hl⟩ := lt_min_iff.mp hd
  apply not_nontrivial_iff_subsingleton.mpr
  apply colimZero (diagram i F d)
  intro n
  change Subsingleton (Ext.{1} (Q i n) F d)
  induction n with
  | zero =>
    apply not_nontrivial_iff_subsingleton.mp
    intro hn
    exact he.not_ge (first_le hn)
  | succ n ih => exact middle (seqExact i n) (layerZero i F hl n) ih

lemma upper {b : ℕ∞} (hb : b ≤ h i F)
    (hl : ∀ d : ℕ, (d : ℕ∞) < b → (d : ℕ∞) ≤ l i F) : b ≤ e i F := by
  apply bound
  intro d hd hn
  apply (hd.trans_le hb).not_ge
  apply first_le
  apply survives (diagram i F d) _ hn
  intro n
  unfold diagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  change Function.Injective ((Ext.mk₀ (transition i n)).precomp F (zero_add d))
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro x hx
  apply reflectZero (seqExact i n) _ x hx
  intro k hk
  exact layerZero i F (lt_of_lt_of_le (by exact_mod_cast hk) (hl d hd)) n

lemma builtZero {B : Mod X} (hb : Built (Q i 0) B) :
    ∀ d : ℕ, (d : ℕ∞) < e i F → Subsingleton (Ext.{1} B F d) := by
  induction hb with
  | base =>
    intro d hd
    apply not_nontrivial_iff_subsingleton.mp
    intro hn
    exact hd.not_ge (first_le hn)
  | summand s r hsr _ ih =>
    intro d hd
    constructor
    intro x y
    have eq := (ih d hd).elim ((Ext.mk₀ r).comp x (zero_add d))
      ((Ext.mk₀ r).comp y (zero_add d))
    have t := congrArg (fun z => (Ext.mk₀ s).comp z (zero_add d)) eq
    simpa only [Ext.mk₀_comp_mk₀_assoc, hsr, Ext.mk₀_id_comp] using t
  | extension S hs _ _ a b =>
    intro d hd
    exact middle hs (a d hd) (b d hd)
  | quotient S hs _ _ a b =>
    intro d hd
    suffices ∀ x : Ext.{1} S.X₃ F d, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    apply reflectZero hs _ x ((b d hd).elim _ _)
    intro k hk
    exact a k (lt_trans (by exact_mod_cast hk) hd)

lemma equality (hle : e i F ≤ l i F) : e i F = h i F := by
  apply le_antisymm
  · simpa only [min_eq_left hle] using lower i F
  · by_contra! hlt
    have hne := ne_top_of_lt hlt
    have hh := upper i F ((ENat.add_one_le_iff hne).mpr hlt)
      (fun _ hd => ((ENat.lt_add_one_iff hne).mp hd).trans hle)
    exact (lt_irrefl _ ((ENat.add_one_le_iff hne).mp hh))

end OMA.S_mo_335299.GlobalDepth
open OMA.S_mo_335299.GlobalDepth

theorem OMA.solution : type_of% @OMA.S_mo_335299.main := by
  intro Z X _ i _ F _
  refine ⟨le_antisymm (le_min (lower i F) (min_le_right _ _))
    (le_min (upper i F (min_le_left _ _) (fun _ hd => (lt_min_iff.mp hd).2.le))
      (min_le_right _ _)), ?_, equality i F, ?_⟩
  · exact upper i F (min_le_left _ _) fun _ hd =>
      ENat.natCast_lt_add_one_iff.mp (lt_min_iff.mp hd).2
  · intro hb
    apply equality
    apply bound
    rintro d hd ⟨n, hn⟩
    exact (not_nontrivial_iff_subsingleton.mpr (builtZero i F (hb n) d hd)) hn
