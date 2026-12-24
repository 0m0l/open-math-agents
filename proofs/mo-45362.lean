import OMAStatements.S_mo_45362
import Mathlib

-- Problem: mo-45362
-- Upstream: https://mathoverflow.net/questions/45362
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_45362
namespace OMA.Aux_mo_45362
open LocalizedModule
variable {R : Type} [CommRing R] (S : Submonoid R)
  {A B C : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

lemma z (x : B) (s : S) : mk x s = 0 ↔ ∃ u : S, u • x = 0 := by
  rw [← zero_mk (S := S) (M := B) 1, mk_eq]
  simp

lemma ran (f : A →ₗ[R] B) (x : B) (s : S) :
    mk x s ∈ LinearMap.range (locMap S f) ↔ ∃ u : S, u • x ∈ LinearMap.range f := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using LocalizedModule.induction_on with
    | h a t =>
      change mk (f a) t = mk x s at hy
      obtain ⟨u, hu⟩ := mk_eq.mp hy
      refine ⟨u * t, u • s • a, ?_⟩
      rw [mul_smul, ← hu]
      simp [Submonoid.smul_def]
  · rintro ⟨u, a, ha⟩
    refine ⟨mk a (u * s), ?_⟩
    change mk (f a) _ = _
    rw [ha, mk_cancel_common_left]

lemma ker (g : B →ₗ[R] C) (x : B) (s : S) :
    mk x s ∈ LinearMap.ker (locMap S g) ↔ ∃ u : S, u • x ∈ LinearMap.ker g := by
  change mk (g x) s = 0 ↔ _
  rw [z]
  simp [Submonoid.smul_def]

lemma exactLoc (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : IsExact f g) :
    IsExact (locMap S f) (locMap S g) := by
  unfold IsExact at *
  ext x
  induction x using LocalizedModule.induction_on with
  | h b s => rw [ran, ker, h]

noncomputable def cycles (g : B →ₗ[R] C) :
    LocalizedModule S (LinearMap.ker g) ≃ₗ[R] LinearMap.ker (locMap S g) := by
  let j := locMap S (LinearMap.ker g).subtype
  have he : LinearMap.range j = LinearMap.ker (locMap S g) :=
    exactLoc S _ g (Submodule.range_subtype _)
  have hi : Function.Injective j := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x
    induction x using LocalizedModule.induction_on with
    | h b s =>
      change mk (b : B) s = 0 → mk b s = 0
      rw [z, z]
      rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
  exact (LinearEquiv.ofInjective j hi).trans (LinearEquiv.ofEq _ _ he)

lemma higher (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    Nonempty (LocalizedModule S (↥(LinearMap.ker g) ⧸
      (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R]
      (↥(LinearMap.ker (locMap S g)) ⧸
      (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype)) := by
  let p := (LinearMap.range f).comap (LinearMap.ker g).subtype
  let q := (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype
  let l := locMap S p.mkQ
  let r := q.mkQ.comp (cycles S g).toLinearMap
  have hl : Function.Surjective l := by
    intro x
    induction x using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨a, rfl⟩ := p.mkQ_surjective b
      exact ⟨mk a s, rfl⟩
  have hr : Function.Surjective r := q.mkQ_surjective.comp (cycles S g).surjective
  have he : LinearMap.ker l = LinearMap.ker r := by
    ext x
    induction x using LocalizedModule.induction_on with
    | h b s =>
      unfold l r
      rw [ker, Submodule.ker_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ]
      change _ ↔ mk (b : B) s ∈ LinearMap.range (locMap S f)
      rw [ran]
      rfl
  exact ⟨(l.quotKerEquivOfSurjective hl).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (r.quotKerEquivOfSurjective hr))⟩

lemma ex {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsExact f g) : Function.Exact f g :=
  LinearMap.exact_iff.mpr (Eq.symm h)

variable {X : Type} {F G : MVCohomology R X} (φ : MVMorphism F G)

def Good (U : Set X) := ∀ i, Function.Bijective (φ.map U i)

lemma glue (U V : Set X) (hu : Good φ U) (hv : Good φ V) (hi : Good φ (U ∩ V)) :
    Good φ (U ∪ V) := by
  let _ := F.addCommGroup
  let _ := F.module
  let _ := G.addCommGroup
  let _ := G.module
  let p := fun i => (φ.map U i).prodMap (φ.map V i)
  have hp (i) : Function.Bijective (p i) := (hu i).prodMap (hv i)
  intro n
  cases n with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
      (F.res U V 0) (F.diff U V 0) (G.res U V 0) (G.diff U V 0)
      (φ.map _ 0) (p 0) (φ.map _ 0)
      (LinearMap.ext (φ.comm_res U V 0)) (LinearMap.ext (φ.comm_diff U V 0))
      (ex (F.exact_res_diff U V 0)) (ex (G.exact_res_diff U V 0))
      (hp 0) (hi 0).1 (F.res0_inj U V) (G.res0_inj U V)
  | succ i =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (F.diff U V i) (F.conn U V i) (F.res U V (i+1)) (F.diff U V (i+1))
      (G.diff U V i) (G.conn U V i) (G.res U V (i+1)) (G.diff U V (i+1))
      (p i) (φ.map _ i) (φ.map _ (i+1)) (p (i+1)) (φ.map _ (i+1))
      (LinearMap.ext (φ.comm_diff U V i)) (LinearMap.ext (φ.comm_conn U V i))
      (LinearMap.ext (φ.comm_res U V (i+1))) (LinearMap.ext (φ.comm_diff U V (i+1)))
      (ex (F.exact_diff_conn U V i)) (ex (F.exact_conn_res U V i))
      (ex (F.exact_res_diff U V (i+1))) (ex (G.exact_diff_conn U V i))
      (ex (G.exact_conn_res U V i)) (ex (G.exact_res_diff U V (i+1)))
      (hp i).2 (hi i) (hp (i+1)) (hi (i+1)).1

lemma inside (D : Set X → Prop) (h0 : D ∅)
    (sep : ∀ T U V, D T → D U → D V → U ⊆ T → V ⊆ T → D (U ∩ V))
    (base : ∀ U, D U → Good φ U) (T : Set X) (ht : D T)
    (L : List (Set X)) (hl : ∀ U ∈ L, D U ∧ U ⊆ T) : Good φ (unionList L) := by
  induction L with
  | nil => exact base ∅ h0
  | cons U L ih =>
    obtain ⟨hu, hl'⟩ := List.forall_mem_cons.mp hl
    refine glue φ U (unionList L) (base U hu.1) (ih hl') ?_
    suffices ∀ V, D V → V ⊆ T → Good φ (V ∩ unionList L) from this U hu.1 hu.2
    clear ih hl hu
    induction L with
    | nil =>
      intro V _ _
      simpa [unionList] using base ∅ h0
    | cons W L ih =>
      intro V hv hvt
      obtain ⟨hw, hh⟩ := List.forall_mem_cons.mp hl'
      change Good φ (V ∩ (W ∪ unionList L))
      rw [Set.inter_union_distrib_left]
      have h := sep T V W ht hv hw.1 hvt hw.2
      refine glue φ _ _ (base _ h) (ih hh V hv hvt) ?_
      rw [← Set.inter_assoc, Set.inter_right_comm V W V, Set.inter_self]
      exact ih hh _ h (Set.Subset.trans Set.inter_subset_left hvt)

lemma cover (D : Set X → Prop)
    (qs : ∀ U V, D U → D V → ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, D A)
    (U : Set X) (hu : D U) (L : List (Set X)) (hl : ∀ V ∈ L, D V) :
    ∃ W : List (Set X), unionList W = U ∩ unionList L ∧ ∀ A ∈ W, D A := by
  induction L with
  | nil => exact ⟨[], by simp [unionList], by simp⟩
  | cons V L ih =>
    obtain ⟨hv, hh⟩ := List.forall_mem_cons.mp hl
    obtain ⟨P, hp, dp⟩ := qs U V hu hv
    obtain ⟨Q, hq, dq⟩ := ih hh
    refine ⟨P ++ Q, ?_, List.forall_mem_append.mpr ⟨dp, dq⟩⟩
    have app (M : List (Set X)) : unionList (M ++ Q) = unionList M ∪ unionList Q := by
      induction M with
      | nil => simp [unionList]
      | cons A M ih => exact congrArg (A ∪ ·) ih |>.trans (Set.union_assoc _ _ _).symm
    rw [app, hp, hq, ← Set.inter_union_distrib_left]
    rfl

end OMA.Aux_mo_45362

open OMA.Aux_mo_45362

theorem OMA.solution : type_of% @OMA.S_mo_45362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    apply exactLoc
    assumption
  · intro R _ S C
    let _ := C.addCommGroup
    let _ := C.module
    constructor
    · exact ⟨cycles S (C.d 0)⟩
    · intro i
      exact higher S (C.d i) (C.d (i+1))
  · intro R _ A B C D E P Q T U V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      a b c d e f g h j k l m n ha hb hc he hf hg w x y z
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      a b c d e f g h j k l m n
      (LinearMap.ext w) (LinearMap.ext x) (LinearMap.ext y) (LinearMap.ext z)
      (ex ha) (ex hb) (ex hc) (ex he) (ex hf) (ex hg)
  · intro R _ X F G φ D h0 sep qs base L hl
    induction L with
    | nil => exact base ∅ h0
    | cons U L ih =>
      obtain ⟨hu, hh⟩ := List.forall_mem_cons.mp hl
      refine glue φ U (unionList L) (base U hu) (ih hh) ?_
      obtain ⟨W, hw, dw⟩ := cover D qs U hu L hh
      rw [← hw]
      apply inside φ D h0 sep base U hu W
      intro A ha
      refine ⟨dw A ha, ?_⟩
      have sub (M : List (Set X)) (hm : A ∈ M) : A ⊆ unionList M := by
        induction M with
        | nil => simp at hm
        | cons B M ih =>
          rcases List.mem_cons.mp hm with rfl | h
          · exact Set.subset_union_left
          · exact (ih h).trans Set.subset_union_right
      have h := sub W ha
      rw [hw] at h
      exact h.trans Set.inter_subset_left
