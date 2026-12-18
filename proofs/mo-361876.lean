import OMAStatements.S_mo_361876
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Pi
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_361876

namespace OMA.GradeTorsion

variable {A : Type} [Ring A]
instance gradeHasExt : HasExt.{0} (ModuleCat.{0} A) :=
  hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)

abbrev regular (A : Type) [Ring A] := ModuleCat.of A A

lemma grade_iff {M : Type} [AddCommGroup M] [Module A M] (n : ℕ) :
    (n : ℕ∞) ≤ grade A M ↔
      ∀ k : ℕ, k < n → Subsingleton (Ext (ModuleCat.of A M) (regular A) k) := by
  change _ ≤ sInf _ ↔ _
  rw [le_sInf_iff]
  constructor
  · intro h k hk
    apply not_nontrivial_iff_subsingleton.mp
    intro ht
    have := h (k : ℕ∞) ⟨k, rfl, ht⟩
    exact (Nat.not_le_of_lt hk) (by exact_mod_cast this)
  · rintro h _ ⟨k, rfl, ht⟩
    exact_mod_cast (show n ≤ k from le_of_not_gt fun hk =>
      (not_nontrivial_iff_subsingleton.mpr (h k hk)) ht)

lemma mem_torsion {M : Type} [AddCommGroup M] [Module A M] (x : M) :
    x ∈ torsionSubmodule A M ↔ ∀ f : M →ₗ[A] A, f x = 0 := by
  simp [torsionSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

abbrev Torsion (M : ModuleCat.{0} A) := ∀ f : M ⟶ regular A, f = 0

lemma torsion_top (M : ModuleCat.{0} A) (hM : Torsion M) :
    torsionSubmodule A M = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_torsion]
  intro f
  have he := congrArg ModuleCat.Hom.hom (hM (ModuleCat.ofHom f))
  exact DFunLike.congr_fun he x

lemma hom_zero_of_ext {X Y : ModuleCat.{0} A} (h : Subsingleton (Ext X Y 0)) :
    ∀ f : X ⟶ Y, f = 0 := by
  intro f
  exact Ext.addEquiv₀.symm.injective (h.elim _ _)

lemma ext_zero_of_hom {X Y : ModuleCat.{0} A} (h : ∀ f : X ⟶ Y, f = 0) :
    Subsingleton (Ext X Y 0) :=
  ⟨fun x y => Ext.addEquiv₀.injective ((h (Ext.addEquiv₀ x)).trans (h (Ext.addEquiv₀ y)).symm)⟩

lemma ext_transfer {X Y Z : ModuleCat.{0} A} (e : Y ≅ Z) (k : ℕ)
    (h : Subsingleton (Ext X Y k)) : Subsingleton (Ext X Z k) := by
  refine ⟨fun x y => ?_⟩
  have he := h.elim (x.comp (Ext.mk₀ e.inv) (Nat.add_zero k))
    (y.comp (Ext.mk₀ e.inv) (Nat.add_zero k))
  have hh := congrArg (fun z : Ext X Y k => z.comp (Ext.mk₀ e.hom) (Nat.add_zero k)) he
  have simplify (z : Ext X Z k) :
      (z.comp (Ext.mk₀ e.inv) (Nat.add_zero k)).comp (Ext.mk₀ e.hom) (Nat.add_zero k) = z := by
    rw [Ext.comp_assoc _ _ _ (Nat.add_zero k) (show 0 + 0 = 0 from rfl) (by omega),
      Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
  simpa only [simplify] using hh

def lin {X : Type} [AddCommGroup X] [Module A X] {k : ℕ} (x : Fin k → X) :
    (Fin k → A) →ₗ[A] X where
  toFun a := ∑ j, a j • x j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

@[simp] lemma lin_single {X : Type} [AddCommGroup X] [Module A X] {k : ℕ}
    (x : Fin k → X) (j : Fin k) : lin (A := A) x (Pi.single j 1) = x j := by
  change (∑ l, (show Fin k → A from Pi.single j 1) l • x l) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

lemma lin_self {k : ℕ} (a : Fin k → A) :
    lin (fun j => Pi.single j (1 : A)) a = a := by
  funext l
  change (∑ j, a j • Pi.single j (1 : A)) l = a l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

lemma lin_map {X : Type} [AddCommGroup X] [Module A X] {k : ℕ}
    (f : (Fin k → A) →ₗ[A] X) (a : Fin k → A) :
    lin (fun j => f (Pi.single j 1)) a = f a := by
  calc
    lin (fun j => f (Pi.single j 1)) a = f (lin (fun j => Pi.single j (1 : A)) a) := by
      simp [lin, map_sum]
    _ = f a := congrArg f (lin_self a)

lemma free_ext {X : Type} [AddCommGroup X] [Module A X] {k : ℕ}
    {f g : (Fin k → A) →ₗ[A] X} (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) :
    f = g := by
  apply LinearMap.ext
  intro a
  rw [← lin_map f a, ← lin_map g a]
  exact congrArg (fun x => lin x a) (funext h)

lemma lin_surjective {X : Type} [AddCommGroup X] [Module A X] {k : ℕ}
    (x : Fin k → X) (h : Submodule.span A (Set.range x) = ⊤) :
    Function.Surjective (lin (A := A) x) := by
  rw [← LinearMap.range_eq_top, ← h]
  apply le_antisymm
  · rintro z ⟨a, rfl⟩
    change (∑ j, a j • x j) ∈ Submodule.span A (Set.range x)
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem (Submodule.span A (Set.range x)) _ (Submodule.subset_span (Set.mem_range_self j)))
  · apply Submodule.span_le.mpr
    rintro z ⟨j, rfl⟩
    exact ⟨Pi.single j 1, lin_single x j⟩

lemma flat_one {I : Type} [AddCommGroup I] [Module A I] (hI : IsFlatLeftModule A I)
    {k : ℕ} (f : (Fin k → A) →ₗ[A] I) (a : Fin k → A) (ha : f a = 0) :
    ∃ (m : ℕ) (u : (Fin k → A) →ₗ[A] (Fin m → A))
      (v : (Fin m → A) →ₗ[A] I), v.comp u = f ∧ u a = 0 := by
  let x : Fin k → I := fun j => f (Pi.single j 1)
  have he : (∑ j, a j • x j) = 0 := (lin_map f a).trans ha
  obtain ⟨m, b, y, hb, hy⟩ := hI k a x he
  refine ⟨m, lin b, lin y, free_ext ?_, ?_⟩
  · intro j
    rw [LinearMap.comp_apply, lin_single]
    exact (hb j).symm
  · funext l
    change (∑ j, a j • b j) l = 0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy l

-- Apply the equational criterion successively to the relations of a finite presentation.
lemma flat_many {I : Type} [AddCommGroup I] [Module A I] (hI : IsFlatLeftModule A I)
    {k : ℕ} (f : (Fin k → A) →ₗ[A] I) (r : ℕ) (a : Fin r → (Fin k → A))
    (ha : ∀ j, f (a j) = 0) :
    ∃ (m : ℕ) (u : (Fin k → A) →ₗ[A] (Fin m → A))
      (v : (Fin m → A) →ₗ[A] I), v.comp u = f ∧ ∀ j, u (a j) = 0 := by
  induction r with
  | zero => exact ⟨k, LinearMap.id, f, LinearMap.comp_id _, fun j => Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨m, u, v, huv, hu⟩ := ih (fun j => a j.castSucc) (fun j => ha j.castSucc)
    have hv : v (u (a (Fin.last r))) = 0 := by
      rw [← LinearMap.comp_apply, huv]; exact ha _
    obtain ⟨d, p, q, hpq, hp⟩ := flat_one hI v _ hv
    refine ⟨d, p.comp u, q, ?_, ?_⟩
    · rw [← LinearMap.comp_assoc, hpq, huv]
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact hp
      · change p (u (a j.castSucc)) = 0
        rw [hu, map_zero]

lemma flat_kills [IsNoetherianRing A] {M I : Type} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup I] [Module A I] (hI : IsFlatLeftModule A I)
    (f : M →ₗ[A] I) (x : torsionSubmodule A M) : f x = 0 := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let p := lin (A := A) s
  have hp : Function.Surjective p := lin_surjective s hs
  obtain ⟨r, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker p))
  have hfa : ∀ j, (f.comp p) (a j) = 0 := by
    intro j
    have e : a j ∈ LinearMap.ker p := ha ▸ Submodule.subset_span (Set.mem_range_self j)
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp e, map_zero]
  obtain ⟨m, u, v, huv, hu⟩ := flat_many hI (f.comp p) r a hfa
  have huk : LinearMap.ker p ≤ LinearMap.ker u := by
    rw [← ha, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hu j
  let e := LinearMap.quotKerEquivOfSurjective p hp
  let q := (LinearMap.ker p).liftQ u huk
  obtain ⟨z, hz⟩ := hp (x : M)
  have hq : u z = 0 := by
    funext j
    let coordinate := (LinearMap.proj j).comp (q.comp e.symm.toLinearMap)
    have he := (mem_torsion (x : M)).mp x.property coordinate
    have hxq : e.symm (x : M) = (LinearMap.ker p).mkQ z := by
      apply e.injective
      simpa [e] using hz.symm
    change q (e.symm (x : M)) j = 0 at he
    simpa [hxq, q] using he
  rw [← hz, ← LinearMap.comp_apply, ← huv, LinearMap.comp_apply, hq, map_zero]

def EssentialIn {J : Type} [AddCommGroup J] [Module A J]
    (P E : Submodule A J) : Prop :=
  ∀ y ∈ E, y ≠ 0 → ∃ a : A, a • y ≠ 0 ∧ a • y ∈ P

lemma maximal_essential {J : Type} [AddCommGroup J] [Module A J] (P : Submodule A J) :
    ∃ E, P ≤ E ∧ Maximal (EssentialIn P) E := by
  refine zorn_le_nonempty₀ {E | EssentialIn P E} ?_ P ?_
  · intro c hc hchain j hj
    have hdir : DirectedOn (· ≤ ·) c := fun x hx y hy => by
      rcases hchain.total hx hy with h | h
      · exact ⟨y, hy, h, le_rfl⟩
      · exact ⟨x, hx, le_rfl, h⟩
    refine ⟨sSup c, ?_, fun E hE => le_sSup hE⟩
    intro y hy hyn
    obtain ⟨E, hE, hyE⟩ := (Submodule.mem_sSup_of_directed ⟨j, hj⟩ hdir).mp hy
    exact hc hE y hyE hyn
  · exact fun y hy h => ⟨1, by simpa, by simpa⟩

lemma maximal_disjoint {J : Type} [AddCommGroup J] [Module A J] (E : Submodule A J) :
    ∃ D, Maximal (Disjoint E) D := by
  have hex : ∃ D, ⊥ ≤ D ∧ Maximal (Disjoint E) D := by
    refine zorn_le_nonempty₀ {D | Disjoint E D} ?_ ⊥ disjoint_bot_right
    intro c hc hchain j hj
    have hdir : DirectedOn (· ≤ ·) c := fun x hx y hy => by
      rcases hchain.total hx hy with h | h
      · exact ⟨y, hy, h, le_rfl⟩
      · exact ⟨x, hx, le_rfl, h⟩
    refine ⟨sSup c, ?_, fun D hD => le_sSup hD⟩
    apply Submodule.disjoint_def.mpr
    intro x hxe hxs
    obtain ⟨D, hD, hxd⟩ := (Submodule.mem_sSup_of_directed ⟨j, hj⟩ hdir).mp hxs
    exact Submodule.disjoint_def.mp (hc hD) x hxe hxd
  obtain ⟨D, _, hD⟩ := hex
  exact ⟨D, hD⟩

lemma quotient_essential {J : Type} [AddCommGroup J] [Module A J]
    (E D : Submodule A J) (hD : Maximal (Disjoint E) D) :
    let j := D.mkQ.comp E.subtype
    Function.Injective j ∧
      ∀ z ≠ 0, ∃ a : A, a • z ≠ 0 ∧ a • z ∈ LinearMap.range j := by
  classical
  let j := D.mkQ.comp E.subtype
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have hm : (x : J) ∈ D := by
      have hh : x.val ∈ LinearMap.ker D.mkQ := LinearMap.mem_ker.mpr hx
      rwa [Submodule.ker_mkQ] at hh
    have hx0 : x = 0 := Subtype.ext (Submodule.disjoint_def.mp hD.prop _ x.property hm)
    simp [hx0]
  refine ⟨hj, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := D.mkQ_surjective z
  have hy : y ∉ D := by
    intro hy
    apply hz
    exact LinearMap.mem_ker.mp (by simpa only [Submodule.ker_mkQ] using hy)
  have hn : ¬ Disjoint E (D ⊔ Submodule.span A {y}) := by
    intro h
    have he := hD.eq_of_le h le_sup_left
    have hmem : y ∈ D ⊔ Submodule.span A {y} :=
      (show Submodule.span A {y} ≤ D ⊔ Submodule.span A {y} from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton y))
    rw [← he] at hmem
    exact hy hmem
  have hw : ∃ w ∈ E, w ∈ D ⊔ Submodule.span A {y} ∧ w ≠ 0 := by
    by_contra! h
    exact hn (Submodule.disjoint_def.mpr h)
  obtain ⟨w, hwE, hwS, hw0⟩ := hw
  obtain ⟨d, hd, s, hs, rfl⟩ := Submodule.mem_sup.mp hwS
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have hq : j ⟨d + a • y, hwE⟩ = a • D.mkQ y := by
    change D.mkQ (d + a • y) = _
    have hd0 : D.mkQ d = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [map_add, map_smul, hd0, zero_add]
  refine ⟨a, ?_, ⟨_, hq⟩⟩
  intro he
  apply hw0
  exact congrArg Subtype.val (hj (hq.trans (he.trans j.map_zero.symm)))

-- A maximal essential extension inside an injective module is a retract of that module.
lemma injective_hull (X : ModuleCat.{0} A) :
    ∃ (J : ModuleCat.{0} A) (i : X ⟶ J), Module.Injective A J ∧ Function.Injective i.hom ∧
      ∀ (y : J), y ≠ 0 → ∃ a : A, a • y ≠ 0 ∧ a • y ∈ LinearMap.range i.hom := by
  classical
  let J := Injective.under X
  let i := (Injective.ι X).hom
  have hi : Function.Injective i := (ModuleCat.mono_iff_injective (Injective.ι X)).mp inferInstance
  have hJ : Module.Injective A J := by
    constructor
    intro U V _ _ _ _ f hf g
    let ff := ModuleCat.ofHom f
    let gg : ModuleCat.of A U ⟶ J := ModuleCat.ofHom g
    have : Mono ff := (ModuleCat.mono_iff_injective _).mpr hf
    have : Injective J := inferInstanceAs (Injective (Injective.under X))
    obtain ⟨l, hl⟩ := Injective.factors gg ff
    exact ⟨l.hom, fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hl) x⟩
  let P := LinearMap.range i
  obtain ⟨E, hPE, hE⟩ := maximal_essential P
  obtain ⟨D, hD⟩ := maximal_disjoint E
  let j := D.mkQ.comp E.subtype
  obtain ⟨hj, hess⟩ := quotient_essential E D hD
  obtain ⟨g, hg⟩ := hJ.out j hj E.subtype
  have hEr : E ≤ LinearMap.range g := fun x hx => ⟨j ⟨x, hx⟩, hg ⟨x, hx⟩⟩
  have hessg : EssentialIn P (LinearMap.range g) := by
    rintro _ ⟨z, rfl⟩ hz
    have hz' : z ≠ 0 := fun h => hz (h ▸ g.map_zero)
    obtain ⟨a, haz, e, he⟩ := hess z hz'
    have hne : (e : J) ≠ 0 := by
      intro h
      exact haz (he.symm.trans (by rw [show e = 0 from Subtype.ext h, map_zero]))
    have hga : a • g z = e.val := by
      change j e = a • z at he
      rw [← map_smul, ← he, hg]
      rfl
    obtain ⟨b, hb, hbP⟩ := hE.prop _ e.property hne
    refine ⟨b * a, ?_⟩
    rw [mul_smul, hga]
    exact ⟨hb, hbP⟩
  have hr : E = LinearMap.range g := hE.eq_of_le hessg hEr
  let p : J →ₗ[A] E :=
    (g.comp D.mkQ).codRestrict E (fun x => by
      rw [hr]
      exact ⟨D.mkQ x, rfl⟩)
  have hp (x : E) : p x.val = x := Subtype.ext (hg x)
  let inc := i.codRestrict E (fun x => hPE ⟨x, rfl⟩)
  refine ⟨ModuleCat.of A E, ModuleCat.ofHom inc, ?_, ?_, ?_⟩
  · constructor
    intro U V _ _ _ _ f hf l
    obtain ⟨k, hk⟩ := hJ.out f hf (E.subtype.comp l)
    exact ⟨p.comp k, fun x => by change p (k (f x)) = l x; rw [hk]; exact hp _⟩
  · exact fun x y h => hi (congrArg Subtype.val h)
  · intro y hy
    have hy' : (y : J) ≠ 0 := fun h => hy (Subtype.ext h)
    obtain ⟨a, ha, x, hx⟩ := hE.prop y y.property hy'
    exact ⟨a, fun h => ha (congrArg Subtype.val h), x, Subtype.ext hx⟩

lemma short_exact {X J Y : ModuleCat.{0} A} (f : X ⟶ J) (g : J ⟶ Y)
    (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (he : LinearMap.ker g.hom = LinearMap.range f.hom) :
    ∃ S : ShortComplex (ModuleCat.{0} A), S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = J ∧ S.X₃ = Y := by
  have hz : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.hom (f.hom x) = 0
    apply LinearMap.mem_ker.mp
    rw [he]
    exact ⟨x, rfl⟩
  let S := ShortComplex.mk f g hz
  have : Mono S.f := (ModuleCat.mono_iff_injective f).mpr hf
  have : Epi S.g := (ModuleCat.epi_iff_surjective g).mpr hg
  refine ⟨S, ShortComplex.ShortExact.mk ?_, rfl, rfl, rfl⟩
  apply ModuleCat.shortComplex_exact
  intro x
  change x ∈ LinearMap.ker g.hom ↔ x ∈ LinearMap.range f.hom
  rw [he]

lemma quotient_short_exact {X : ModuleCat.{0} A} (P : Submodule A X) :
    ∃ S : ShortComplex (ModuleCat.{0} A), S.ShortExact ∧
      S.X₁ = ModuleCat.of A P ∧ S.X₂ = X ∧ S.X₃ = ModuleCat.of A (X ⧸ P) := by
  exact short_exact (ModuleCat.ofHom P.subtype) (ModuleCat.ofHom P.mkQ)
    Subtype.val_injective P.mkQ_surjective (by simp)

lemma cat_injective {J : ModuleCat.{0} A} (hJ : Module.Injective A J) : Injective J := by
  constructor
  intro X Y g f hf
  obtain ⟨l, hl⟩ := hJ.out f.hom ((ModuleCat.mono_iff_injective f).mp hf) g.hom
  exact ⟨ModuleCat.ofHom l, ModuleCat.hom_ext (LinearMap.ext hl)⟩

lemma shift_up {T X J Y : ModuleCat.{0} A} {k : ℕ}
    (S : ShortComplex (ModuleCat.{0} A)) (h : S.ShortExact)
    (hX : S.X₁ = X) (hJ : S.X₂ = J) (hY : S.X₃ = Y)
    (hj : Subsingleton (Ext T J (k + 1))) (hy : Subsingleton (Ext T Y k)) :
    Subsingleton (Ext T X (k + 1)) := by
  subst X J Y
  have hz : ∀ x : Ext T S.X₁ (k + 1), x = 0 := by
    intro x
    obtain ⟨y, hyx⟩ := Ext.covariant_sequence_exact₁ T h x (hj.elim _ _) rfl
    rw [hy.elim y 0, Ext.zero_comp] at hyx
    exact hyx.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma shift_down {T X J Y : ModuleCat.{0} A} {k : ℕ}
    (S : ShortComplex (ModuleCat.{0} A)) (h : S.ShortExact)
    (hX : S.X₁ = X) (hJ : S.X₂ = J) (hY : S.X₃ = Y)
    (hx : Subsingleton (Ext T X (k + 1))) (hj : Subsingleton (Ext T J k)) :
    Subsingleton (Ext T Y k) := by
  subst X J Y
  have hz : ∀ x : Ext T S.X₃ k, x = 0 := by
    intro x
    obtain ⟨y, hyx⟩ := Ext.covariant_sequence_exact₃ T h x rfl (hx.elim _ _)
    rw [hj.elim y 0, Ext.zero_comp] at hyx
    exact hyx.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

abbrev GradeCondition (A : Type) [Ring A] (n : ℕ) :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
    (n : ℕ∞) ≤ grade A (torsionSubmodule A M)

def Vanishing (n : ℕ) (X : ModuleCat.{0} A) : Prop :=
  ∀ (T : ModuleCat.{0} A) [Module.Finite A T], Torsion T →
    ∀ k < n, Subsingleton (Ext T X k)

lemma as_vanishing (n : ℕ) (h : GradeCondition A n) : Vanishing n (regular A) := by
  intro T _ hT k hk
  have hs := (grade_iff n).mp (h T) k hk
  let e : (torsionSubmodule A T) ≃ₗ[A] T := by
    rw [torsion_top T hT]
    exact Submodule.topEquiv
  let e' := e.toModuleIso
  refine ⟨fun x y => ?_⟩
  have he := hs.elim ((Ext.mk₀ e'.hom).comp x (Nat.zero_add k))
    ((Ext.mk₀ e'.hom).comp y (Nat.zero_add k))
  have hh := congrArg (fun z => (Ext.mk₀ e'.inv).comp z (Nat.zero_add k)) he
  have simplify (z : Ext T (regular A) k) :
      (Ext.mk₀ e'.inv).comp ((Ext.mk₀ e'.hom).comp z (Nat.zero_add k)) (Nat.zero_add k) = z := by
    rw [← Ext.comp_assoc _ _ _ (show 0 + 0 = 0 from rfl) (Nat.zero_add k) (by omega),
      Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
  simpa only [simplify] using hh

-- Ext in degree one extends maps from a submodule of a finite module with zero dual.
lemma submodule_torsion [IsNoetherianRing A] (n : ℕ) (hn : 2 ≤ n)
    (hV : Vanishing n (regular A)) {T : ModuleCat.{0} A}
    [Module.Finite A T] (hT : Torsion T) (P : Submodule A T) :
    Torsion (ModuleCat.of A P) := by
  let Y := ModuleCat.of A (T ⧸ P)
  have hY : Torsion Y := by
    intro f
    have hz := congrArg ModuleCat.Hom.hom (hT (ModuleCat.ofHom P.mkQ ≫ f))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    exact DFunLike.congr_fun hz x
  have ht := hV Y hY 1 (by omega)
  obtain ⟨S, hS, hX, hM, hQ⟩ := quotient_short_exact P
  change S.X₃ = Y at hQ
  rw [← hQ] at ht
  have hM' : Torsion S.X₂ := hM ▸ hT
  rw [← hX]
  intro f
  obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ hS (regular A)
    (Ext.mk₀ f) (show 1 + 0 = 1 from rfl) (ht.elim _ _)
  have hzero : g = 0 := ext_zero_of_hom hM' |>.elim _ _
  rw [hzero, Ext.comp_zero] at hg
  apply Ext.addEquiv₀.symm.injective
  exact hg.symm.trans (map_zero Ext.addEquiv₀.symm).symm

lemma hull_kills [IsNoetherianRing A] (n : ℕ) (hn : 2 ≤ n)
    (hV : Vanishing n (regular A)) {X J : ModuleCat.{0} A} (i : X ⟶ J)
    (hess : ∀ (y : J), y ≠ 0 → ∃ a : A, a • y ≠ 0 ∧ a • y ∈ LinearMap.range i.hom)
    (hi : Function.Injective i.hom) (m : ℕ) (hm : 0 < m) (hX : Vanishing m X) :
    ∀ (T : ModuleCat.{0} A) [Module.Finite A T], Torsion T → ∀ f : T ⟶ J, f = 0 := by
  intro T _ hT f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change f.hom t = 0
  by_contra ht
  obtain ⟨a, ha, x, hx⟩ := hess _ ht
  let P : Submodule A T := (LinearMap.range i.hom).comap f.hom
  let g : P →ₗ[A] X :=
    (LinearEquiv.ofInjective i.hom hi).symm.toLinearMap.comp
      ((f.hom.comp P.subtype).codRestrict (LinearMap.range i.hom) (fun y => y.property))
  let y : P := ⟨a • t, by change f.hom (a • t) ∈ LinearMap.range i.hom; rw [map_smul]; exact ⟨x, hx⟩⟩
  have hP := submodule_torsion n hn hV hT P
  have hz := hom_zero_of_ext (hX (ModuleCat.of A P) hP 0 hm) (ModuleCat.ofHom g)
  have hg : g y = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hz) y
  have he : i.hom (g y) = f.hom y.val := by
    simp [g] <;> rfl
  exact ha (by rw [← map_smul]; change f.hom y.val = 0; rw [← he, hg, map_zero])

lemma lin_op {k : ℕ} (a : Fin k → A) (b : Fin k → Aᵐᵒᵖ) :
    lin (fun j => MulOpposite.op (a j)) b = MulOpposite.op (∑ j, a j * (b j).unop) := by
  change (∑ j, b j * MulOpposite.op (a j)) =
    (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) (∑ j, a j * (b j).unop)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change b j * MulOpposite.op (a j) = MulOpposite.op (a j * (b j).unop)
  rw [MulOpposite.op_mul, MulOpposite.op_unop]

-- Right Noetherianity gives finitely many generators for the right module of coefficient relations.
lemma flat_of_kills [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (n : ℕ) (hn : 0 < n) (hgrade : GradeCondition A n) {J : ModuleCat.{0} A}
    (hJ : Module.Injective A J)
    (hkill : ∀ (T : ModuleCat.{0} A) [Module.Finite A T], Torsion T → ∀ g : T ⟶ J, g = 0) :
    IsFlatLeftModule A J := by
  classical
  intro k a x ha
  let F := Fin k → A
  let W := LinearMap.ker (lin (A := Aᵐᵒᵖ) (fun j => MulOpposite.op (a j)))
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := Aᵐᵒᵖ) (M := W)
  let u : F →ₗ[A] (Fin m → A) := lin (fun j l => ((b l).val j).unop)
  have hua : u a = 0 := by
    funext l
    have hh := LinearMap.mem_ker.mp (b l).property
    rw [lin_op] at hh
    have hh' := MulOpposite.op_injective (hh.trans MulOpposite.op_zero.symm)
    change (∑ j, a j • (fun l => ((b l).val j).unop)) l = 0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh'
  let Q := Submodule.span A {a}
  let f : F →ₗ[A] J := lin x
  have hQ : Q ≤ LinearMap.ker f := Submodule.span_le.mpr (by simpa [f, lin] using ha)
  let M := ModuleCat.of A (F ⧸ Q)
  let g : M ⟶ J := ModuleCat.ofHom (Q.liftQ f hQ)
  let T := torsionSubmodule A M
  have hT : Torsion (ModuleCat.of A T) :=
    hom_zero_of_ext ((grade_iff n).mp (hgrade M) 0 hn)
  have hgz : ∀ z : T, g.hom z.val = 0 := by
    have hz := hkill (ModuleCat.of A T) hT (ModuleCat.ofHom (g.hom.comp T.subtype))
    exact fun z => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hz) z
  have huk : LinearMap.ker u ≤ LinearMap.ker f := by
    intro z hz
    have hz' : u z = 0 := hz
    have ht : (Q.mkQ z : M) ∈ T := by
      rw [mem_torsion]
      intro h
      let h' := h.comp Q.mkQ
      let c : Fin k → Aᵐᵒᵖ := fun j => MulOpposite.op (h' (Pi.single j 1))
      have hc : c ∈ W := by
        change lin (fun j => MulOpposite.op (a j)) c = 0
        rw [lin_op, show (∑ j, a j * (c j).unop) = h' a from lin_map h' a]
        have hza : Q.mkQ a = 0 := by
          apply LinearMap.mem_ker.mp
          rw [Submodule.ker_mkQ]
          exact Submodule.subset_span (Set.mem_singleton a)
        simp [h', hza]
      let p := (lin (A := Aᵐᵒᵖ) (fun j => MulOpposite.op (z j))).comp W.subtype
      have hp : (⊤ : Submodule Aᵐᵒᵖ W) ≤ LinearMap.ker p := by
        rw [← hb, Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        change lin (fun j => MulOpposite.op (z j)) (b l).val = 0
        rw [lin_op]
        have hzl := congrFun hz' l
        change (∑ j, z j • (fun l => ((b l).val j).unop)) l = 0 at hzl
        rw [Finset.sum_apply] at hzl
        rw [show (∑ j, z j * ((b l).val j).unop) = 0 from hzl, MulOpposite.op_zero]
      have hpc : p ⟨c, hc⟩ = 0 := hp Submodule.mem_top
      change lin (fun j => MulOpposite.op (z j)) c = 0 at hpc
      rw [lin_op, show (∑ j, z j * (c j).unop) = h' z from lin_map h' z] at hpc
      exact MulOpposite.op_injective (hpc.trans MulOpposite.op_zero.symm)
    exact hgz ⟨Q.mkQ z, ht⟩
  let e := u.quotKerEquivRange
  let l := ((LinearMap.ker u).liftQ f huk).comp e.symm.toLinearMap
  obtain ⟨v, hv⟩ := hJ.out (LinearMap.range u).subtype Subtype.val_injective l
  have huv (z : F) : v (u z) = f z := by
    have hh := hv (e ((LinearMap.ker u).mkQ z))
    change v (u z) = (LinearMap.ker u).liftQ f huk (e.symm (e ((LinearMap.ker u).mkQ z))) at hh
    simpa using hh
  refine ⟨m, fun j l => ((b l).val j).unop, fun l => v (Pi.single l 1), ?_, ?_⟩
  · intro j
    have h := huv (Pi.single j 1)
    rw [show u (Pi.single j 1) = (fun l => ((b l).val j).unop) from lin_single _ _,
      show f (Pi.single j 1) = x j from lin_single _ _] at h
    exact h.symm.trans (lin_map v _).symm
  · intro l
    have hh := congrFun hua l
    change (∑ j, a j • (fun l => ((b l).val j).unop)) l = 0 at hh
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh

def FlatStep (X Y : ModuleCat.{0} A) : Prop :=
  ∃ (I : ModuleCat.{0} A) (f : X ⟶ I) (g : I ⟶ Y),
    Module.Injective A I ∧ IsFlatLeftModule A I ∧ Function.Injective f.hom ∧
      Function.Surjective g.hom ∧ LinearMap.ker g.hom = LinearMap.range f.hom

def FlatChain (X : ModuleCat.{0} A) (m : ℕ) : Prop :=
  ∃ K : ℕ → ModuleCat.{0} A, K 0 = X ∧ ∀ i < m, FlatStep (K i) (K (i + 1))

lemma chain_of_vanishing [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (n : ℕ) (hn : 2 ≤ n) (hgrade : GradeCondition A n) (m : ℕ)
    (X : ModuleCat.{0} A) (hX : Vanishing m X) : FlatChain X m := by
  induction m generalizing X with
  | zero => exact ⟨fun _ => X, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨J, i, hJ, hi, hess⟩ := injective_hull X
    have hV := as_vanishing n hgrade
    have hkill := hull_kills n hn hV i hess hi (m + 1) (by omega) hX
    have hf := flat_of_kills n (by omega) hgrade hJ hkill
    let P := LinearMap.range i.hom
    let Y := ModuleCat.of A (J ⧸ P)
    let g : J ⟶ Y := ModuleCat.ofHom P.mkQ
    have hg : Function.Surjective g.hom := P.mkQ_surjective
    have he : LinearMap.ker g.hom = LinearMap.range i.hom := P.ker_mkQ
    obtain ⟨S, hS, h₁, h₂, h₃⟩ := short_exact i g hi hg he
    have hY : Vanishing m Y := by
      intro T _ hT k hk
      have hJT : Subsingleton (Ext T J k) := by
        cases k with
        | zero => exact ext_zero_of_hom (hkill T hT)
        | succ k =>
          have : Injective J := cat_injective hJ
          exact Ext.subsingleton_of_injective T J k
      exact shift_down S hS h₁ h₂ h₃ (hX T hT (k + 1) (by omega)) hJT
    obtain ⟨K, hK, hsteps⟩ := ih Y hY
    let K' : ℕ → ModuleCat.{0} A := fun j => Nat.casesOn j X K
    refine ⟨K', rfl, ?_⟩
    intro j hj
    cases j with
    | zero =>
      change FlatStep X (K 0)
      rw [hK]
      exact ⟨J, i, g, hJ, hf, hi, hg, he⟩
    | succ j => exact hsteps j (by omega)

lemma ext_from_chain [IsNoetherianRing A] {M : Type} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (n : ℕ) (K : ℕ → ModuleCat.{0} A)
    (hK : ∀ j < n, FlatStep (K j) (K (j + 1))) (k i : ℕ) (hi : i + k < n) :
    Subsingleton (Ext (ModuleCat.of A (torsionSubmodule A M)) (K i) k) := by
  induction k generalizing i with
  | zero =>
    obtain ⟨I, f, _, hinj, hflat, hf, _, _⟩ := hK i (by omega)
    apply ext_zero_of_hom
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨l, hl⟩ := hinj.out (torsionSubmodule A M).subtype Subtype.val_injective
      (f.hom.comp g.hom)
    apply hf
    change f.hom (g.hom x) = f.hom 0
    rw [map_zero, ← LinearMap.comp_apply, ← hl]
    exact flat_kills hflat l x
  | succ k ih =>
    obtain ⟨I, f, g, hinj, _, hf, hg, he⟩ := hK i (by omega)
    obtain ⟨S, hS, h₁, h₂, h₃⟩ := short_exact f g hf hg he
    have : Injective I := cat_injective hinj
    exact shift_up S hS h₁ h₂ h₃ (Ext.subsingleton_of_injective _ I k) (ih (i + 1) (by omega))

lemma target_of_chain {n : ℕ} (h : FlatChain (regular A) n) : HasFlatInjDomDimGe A n := by
  classical
  obtain ⟨K, hK, hsteps⟩ := h
  have hs (i : Fin n) : FlatStep (K i.val) (K (i.val + 1)) := hsteps _ i.isLt
  choose I f g hi hflat hf hg he using hs
  refine ⟨fun i => K i.val, fun i => inferInstance, fun i => inferInstance,
    fun i => I i, fun i => inferInstance, fun i => inferInstance,
    hi, hflat, (fun i => (f i).hom), (fun i => (g i).hom), ?_, fun i => ⟨hf i, hg i, he i⟩⟩
  change Nonempty ((K 0) ≃ₗ[A] A)
  rw [hK]
  exact ⟨LinearEquiv.refl A A⟩

lemma grade_of_target [IsNoetherianRing A] (n : ℕ)
    (h : HasFlatInjDomDimGe A n) : GradeCondition A n := by
  classical
  obtain ⟨K, hKa, hKm, I, hIa, hIm, hinj, hflat, f, g, ⟨e⟩, hsteps⟩ := h
  let B (i : Fin (n + 1)) : ModuleCat.{0} A := @ModuleCat.of A _ (K i) (hKa i) (hKm i)
  let J (i : Fin n) : ModuleCat.{0} A := @ModuleCat.of A _ (I i) (hIa i) (hIm i)
  let L (i : ℕ) : ModuleCat.{0} A := if hi : i < n + 1 then B ⟨i, hi⟩ else regular A
  have hL (i : ℕ) (hi : i < n) : FlatStep (L i) (L (i + 1)) := by
    have h₁ : i < n + 1 := by omega
    have h₂ : i + 1 < n + 1 := by omega
    simp only [L, dif_pos h₁, dif_pos h₂]
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨hf, hg, he⟩ := hsteps j
    exact ⟨J j, ModuleCat.ofHom (f j), ModuleCat.ofHom (g j), hinj j, hflat j, hf, hg, he⟩
  have he : L 0 ≅ regular A := by
    have hz : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
    simpa only [L, dif_pos (Nat.zero_lt_succ n), hz] using
      (show B 0 ≅ regular A from e.toModuleIso)
  intro M _ _ _
  apply (grade_iff n).mpr
  intro k hk
  exact ext_transfer he k (ext_from_chain (M := M) n L hL k 0 (by omega))

end OMA.GradeTorsion

theorem OMA.solution : type_of% @OMA.S_mo_361876.main := by
  intro A _ _ _ n hn
  constructor
  · exact OMA.GradeTorsion.grade_of_target n
  · intro h
    exact OMA.GradeTorsion.target_of_chain
      (OMA.GradeTorsion.chain_of_vanishing n hn h n _
        (OMA.GradeTorsion.as_vanishing n h))
