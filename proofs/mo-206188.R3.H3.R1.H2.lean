import OMAReductions.R_mo_206188_R3_H3_R1

/-!
A minimal normal factor and its translates. The argument keeps track of
orders and indices along a chain of joins, without choosing coordinates
on a direct product.
-/

namespace FactorChain
open Subgroup
open scoped Pointwise

variable {X F : Type} [Group X] [Group F]

def MinimalNormal (B : Subgroup X) : Prop :=
  B.Normal ∧ B ≠ ⊥ ∧ ∀ A : Subgroup X, A.Normal → A ≤ B → A = ⊥ ∨ A = B

lemma min_image {B : Subgroup X} (h : MinimalNormal B) (e : MulAut X) :
    MinimalNormal (e.mapSubgroup B) := by
  refine ⟨h.1.map _ e.surjective, ?_, ?_⟩
  · rw [← e.mapSubgroup.map_bot, ne_eq, e.mapSubgroup.injective.eq_iff]
    exact h.2.1
  · intro A n le
    have na : (e.mapSubgroup.symm A).Normal := n.map _ e.symm.surjective
    have la : e.mapSubgroup.symm A ≤ B := e.mapSubgroup.symm_apply_le.mpr le
    rcases h.2.2 _ na la with eq | eq
    · left
      apply e.mapSubgroup.symm.injective
      rwa [e.mapSubgroup.symm.map_bot]
    · right
      exact e.mapSubgroup.symm_apply_eq.mp eq

lemma separate {B A : Subgroup X} (h : MinimalNormal B) (n : A.Normal) (l : ¬B ≤ A) :
    Disjoint B A := by
  have nb := h.1
  rcases h.2.2 (B ⊓ A) inferInstance inf_le_left with e | e
  · exact disjoint_iff.mpr e
  · exact (l (inf_eq_left.mp e)).elim

lemma central {B A : Subgroup X} (h : MinimalNormal B) (n : A.Normal) (l : ¬B ≤ A) :
    A ≤ centralizer (B : Set X) := by
  intro a ha
  exact mem_centralizer_iff.mpr fun b hb =>
    (commute_of_normal_of_disjoint B A h.1 n (separate h n l) b a hb ha).eq

lemma transport (e : MulAut X) (B : Subgroup X) :
    e.mapSubgroup (centralizer (B : Set X)) =
      centralizer (e.mapSubgroup B : Set X) := by
  apply le_antisymm (map_centralizer_le_centralizer_image _ (e : X →* X))
  apply e.mapSubgroup.symm_apply_le.mp
  have h : e.mapSubgroup.symm (centralizer (e.mapSubgroup B : Set X)) ≤
      centralizer (e.mapSubgroup.symm (e.mapSubgroup B) : Set X) :=
    map_centralizer_le_centralizer_image _ (e.symm : X →* X)
  rwa [OrderIso.symm_apply_apply] at h

def Stable (φ : F →* MulAut X) (A : Subgroup X) : Prop :=
  ∀ f, (φ f).mapSubgroup A = A

lemma trans_mul (φ : F →* MulAut X) (f g : F) (A : Subgroup X) :
    (φ f).mapSubgroup ((φ g).mapSubgroup A) = (φ (f*g)).mapSubgroup A := by
  rw [map_mul, MulEquiv.mapSubgroup_apply, MulEquiv.mapSubgroup_apply, map_map]
  rfl

lemma generate (φ : F →* MulAut X) {B : Subgroup X} (h : MinimalNormal B)
    (irr : ∀ A : Subgroup X, A.Normal → Stable φ A → A = ⊥ ∨ A = ⊤) :
    (⨆ i : F, (φ i).mapSubgroup B) = ⊤ := by
  have n : ∀ i : F, ((φ i).mapSubgroup B).Normal := fun i => (min_image h _).1
  have s : Stable φ (⨆ i : F, (φ i).mapSubgroup B) := by
    intro f
    rw [OrderIso.map_iSup]
    simp_rw [trans_mul]
    exact (Equiv.mulLeft f).iSup_comp (g := fun i => (φ i).mapSubgroup B)
  refine (irr _ (iSup_normal _) s).resolve_left ?_
  intro e
  have l := le_iSup (fun i => (φ i).mapSubgroup B) (1 : F)
  rw [e] at l
  exact (min_image h (φ 1)).2.1 (eq_bot_iff.mpr l)

lemma invariantMeet (φ : F →* MulAut X) {K : Subgroup X} (s : Stable φ K) (B : Subgroup X) :
    Stable φ (⨅ i : F, K ⊔ centralizer ((φ i).mapSubgroup B : Set X)) := by
  intro f
  rw [OrderIso.map_iInf]
  simp_rw [SupHomClass.map_sup, s f, transport, trans_mul]
  exact (Equiv.mulLeft f).iInf_comp
    (g := fun i => K ⊔ centralizer ((φ i).mapSubgroup B : Set X))

end FactorChain

namespace FactorChain
open Subgroup
open scoped Pointwise

variable {X F : Type} [Group X] [Group F]

/-- If the invariant meet is K, adding earlier factors cannot enlarge
the intersection with a new factor. -/
lemma same_slice (φ : F →* MulAut X) {B K A : Subgroup X} (h : MinimalNormal B)
    (n : A.Normal) (i : F) (miss : ¬ (φ i).mapSubgroup B ≤ A)
    (eq : (⨅ j : F, K ⊔ centralizer ((φ j).mapSubgroup B : Set X)) = K) :
    (K ⊔ A) ⊓ (φ i).mapSubgroup B = K ⊓ (φ i).mapSubgroup B := by
  apply le_antisymm _ (inf_le_inf le_sup_left le_rfl)
  refine le_inf ?_ inf_le_right
  conv_rhs => rw [← eq]
  apply le_iInf
  intro j
  have hi := min_image h (φ i)
  have hj := min_image h (φ j)
  by_cases le : (φ j).mapSubgroup B ≤ (φ i).mapSubgroup B
  · have e := (hi.2.2 _ hj.1 le).resolve_left hj.2.1
    rw [e]
    exact inf_le_left.trans (sup_le_sup_left (central hi n miss) _)
  · exact inf_le_right.trans ((central hj hi.1 le).trans le_sup_right)

/-- With full projection, the slice is normal in the ambient group.
The centralizer fixes it pointwise and K normalizes it. -/
lemma full_slice {K A B : Subgroup X} (h : MinimalNormal B)
    (eq : K ⊔ centralizer (B : Set X) = ⊤) :
    (K ⊔ A) ⊓ B = ⊥ ∨ (K ⊔ A) ⊓ B = B := by
  refine h.2.2 _ ?_ inf_le_right
  apply normalizer_eq_top_iff.mp
  apply eq_top_iff.mpr
  rw [← eq]
  apply sup_le
  · apply le_normalizer_iff.mpr
    intro x hx y hy
    exact ⟨le_normalizer_iff.mp (le_normalizer (H := K ⊔ A)) x ((le_sup_left : K ≤ K ⊔ A) hx) y hy.1,
      h.1.conj_mem y hy.2 x⟩
  · apply le_normalizer_iff.mpr
    intro x hx y hy
    rw [← mem_centralizer_iff.mp hx y hy.2, mul_inv_cancel_right]
    exact hy

lemma slice (U B : Subgroup X) :
    Nat.card ↥(U ⊓ B : Subgroup X) * U.relIndex B = Nat.card B := by
  have c := relIndex_mul_relIndex (⊥ : Subgroup X) (U ⊓ B) B bot_le inf_le_right
  rwa [relIndex_bot_left, relIndex_bot_left, inf_relIndex_right] at c

lemma size_join (U B : Subgroup X) [B.Normal] :
    Nat.card ↥(U ⊔ B : Subgroup X) = Nat.card B * B.relIndex U := by
  have c := relIndex_mul_relIndex (⊥ : Subgroup X) B (U ⊔ B) bot_le le_sup_right
  rwa [relIndex_bot_left, relIndex_bot_left, relIndex_sup_right, eq_comm] at c

variable [Finite X]

lemma index_join (U B : Subgroup X) [B.Normal] :
    U.index = U.relIndex B * (U ⊔ B).index := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥U))
  have t := slice B U
  rw [inf_comm] at t
  rw [card_mul_index, ← mul_assoc, ← t, mul_right_comm _ (B.relIndex U) (U.relIndex B), slice, ← size_join, card_mul_index]

lemma image_index (φ : F →* MulAut X) {K : Subgroup X} (s : Stable φ K) (B : Subgroup X)
    (i : F) : K.relIndex ((φ i).mapSubgroup B) = K.relIndex B := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(K ⊓ B : Subgroup X)))
  have t := slice K ((φ i).mapSubgroup B)
  have hc := (K ⊓ B : Subgroup X).card_mapSubgroup (φ i)
  rw [InfHomClass.map_inf, s i] at hc
  rw [hc, card_mapSubgroup] at t
  rwa [slice K B]

omit [Finite X] in
lemma step_size {B A : Subgroup X} (h : MinimalNormal B) (n : A.Normal) (l : ¬ B ≤ A) :
    Nat.card ↥(A ⊔ B : Subgroup X) = Nat.card A * Nat.card B := by
  have nb := h.1
  have t := slice B A
  rw [disjoint_iff.mp (separate h n l), card_bot, one_mul] at t
  rw [size_join, t, mul_comm]

lemma step_alternatives {U B : Subgroup X} (d : U ⊓ B = ⊥ ∨ U ⊓ B = B) :
    U.relIndex B = Nat.card B ∨ U.relIndex B = 1 := by
  have t := slice U B
  rcases d with d|d
  · left
    rwa [d, card_bot, one_mul] at t
  · right
    rw [d] at t
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥B))
    rwa [mul_one]

end FactorChain

namespace FactorChain
open Subgroup

variable {X F : Type} [Group X] [Group F] [Finite X]

lemma chain (φ : F →* MulAut X) {B K : Subgroup X} (h : MinimalNormal B)
    (s : Stable φ K) (irr : ∀ A : Subgroup X, A.Normal → Stable φ A → A = ⊥ ∨ A = ⊤)
    (V : Subgroup X) (v : V = ⨅ j : F, K ⊔ centralizer ((φ j).mapSubgroup B : Set X))
    (A : Subgroup X) (n : A.Normal) :
    ∃ k : ℕ, Nat.card X = Nat.card A * Nat.card B ^ k ∧
      (V = K → (K ⊔ A).index = K.relIndex B ^ k) ∧
      (V = ⊤ → ∃ e : ℕ, (K ⊔ A).index = Nat.card B ^ e) := by
  generalize dif : Nat.card X - Nat.card A = t
  induction t using Nat.strong_induction_on generalizing A with
  | h t ih =>
    by_cases atTop : A = ⊤
    · subst A
      exact ⟨0, by simp, fun _ => by simp, fun _ => ⟨0, by simp⟩⟩
    obtain ⟨i, miss⟩ : ∃ i : F, ¬ (φ i).mapSubgroup B ≤ A := by
      by_contra! hle
      exact atTop (eq_top_iff.mpr ((generate φ h irr) ▸ iSup_le hle))
    let D := (φ i).mapSubgroup B
    have d : MinimalNormal D := min_image h _
    have nd := d.1
    have size : Nat.card D = Nat.card B := card_mapSubgroup B _
    have sj : Nat.card ↥(A ⊔ D : Subgroup X) = Nat.card A * Nat.card B :=
      (step_size d n miss).trans (by rw [size])
    have lt : Nat.card X - Nat.card ↥(A ⊔ D : Subgroup X) < t := by
      have higher : Nat.card A < Nat.card ↥(A ⊔ D : Subgroup X) := by
        rw [sj]
        exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot B).mpr h.2.1)
      have bound := card_le_card_group (A ⊔ D)
      omega
    obtain ⟨k, order, proj, subd⟩ := ih _ lt (A ⊔ D) inferInstance rfl
    have step : (K ⊔ A).index = (K ⊔ A).relIndex D * (K ⊔ (A ⊔ D)).index := by
      rw [index_join (K ⊔ A) D, sup_assoc]
    refine ⟨k+1, ?_, ?_, ?_⟩
    · rw [order, sj, pow_succ]
      ring
    · intro eq
      have same : (K ⊔ A).relIndex D = K.relIndex D := by
        have c := slice (K ⊔ A) D
        rw [same_slice φ h n i miss (v.symm.trans eq)] at c
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (c.trans (slice K D).symm)
      rw [step, same, image_index φ s B i, proj eq, pow_succ, mul_comm]
    · intro eq
      have full : K ⊔ centralizer (D : Set X) = ⊤ := by
        apply eq_top_iff.mpr
        rw [← eq, v]
        exact iInf_le _ i
      obtain ⟨e, he⟩ := subd eq
      rcases step_alternatives (full_slice (A := A) d full) with big | one
      · exact ⟨e+1, by rw [step, he, big, size, pow_succ, mul_comm]⟩
      · exact ⟨e, by rw [step, he, one, one_mul]⟩

lemma shape (φ : F →* MulAut X) {B K : Subgroup X} (h : MinimalNormal B)
    (s : Stable φ K) (irr : ∀ A : Subgroup X, A.Normal → Stable φ A → A = ⊥ ∨ A = ⊤)
    (maxi : ∀ A : Subgroup X, K ≤ A → Stable φ A → A = K ∨ A = ⊤) :
    ∃ k : ℕ, Nat.card X = Nat.card B ^ k ∧
      (K.index = K.relIndex B ^ k ∨ ∃ e : ℕ, K.index = Nat.card B ^ e) := by
  let V := ⨅ j : F, K ⊔ centralizer ((φ j).mapSubgroup B : Set X)
  obtain ⟨k, size, low, high⟩ := chain φ h s irr V rfl ⊥ inferInstance
  simp only [card_bot, one_mul, sup_bot_eq] at size low high
  exact ⟨k, size, (maxi V (le_iInf fun _ => le_sup_left) (invariantMeet φ s B)).imp low high⟩

end FactorChain

namespace FactorChain
open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] {N M : Subgroup G} [N.Normal]

def action (N M : Subgroup G) [N.Normal] : M →* MulAut N :=
  MulAut.conjNormal.comp M.subtype

lemma stable_iff (A : Subgroup N) :
    Stable (action N M) A ↔ M ≤ normalizer (A.map N.subtype : Set G) := by
  have move (m : M) : (A.map N.subtype).map (MulAut.conj (m : G) : G →* G) =
      ((action N M m).mapSubgroup A).map N.subtype := by
    rw [MulEquiv.mapSubgroup_apply, map_map, map_map]
    rfl
  constructor
  · intro s m hm
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [move ⟨m, hm⟩, s]
  · intro n m
    apply map_subtype_inj.mp
    rw [← move]
    exact mem_normalizer_iff_map_conj_eq.mp (n m.property)

lemma invariant_K : Stable (action N M) (M.subgroupOf N) := by
  rw [stable_iff, subgroupOf_map_subtype]
  apply le_normalizer_iff.mpr
  intro m hm x hx
  exact ⟨M.mul_mem (M.mul_mem hm hx.1) (M.inv_mem hm), (inferInstance : N.Normal).conj_mem x hx.2 m⟩

lemma all_image (N : Subgroup G) : (⊤ : Subgroup N).map N.subtype = N := by
  simpa only [top_subgroupOf, top_inf_eq] using subgroupOf_map_subtype ⊤ N

lemma irreducible
    (mn : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) (full : M ⊔ N = ⊤)
    (A : Subgroup N) (n : A.Normal) (s : Stable (action N M) A) :
    A = ⊥ ∨ A = ⊤ := by
  have nn : N ≤ normalizer (A.map N.subtype : Set G) := by
    apply le_normalizer_iff.mpr
    rintro y hy _ ⟨x, hx, rfl⟩
    exact ⟨_, n.conj_mem x hx ⟨y, hy⟩, rfl⟩
  have normal : (A.map N.subtype).Normal :=
    normalizer_eq_top_iff.mp (eq_top_iff.mpr (full ▸ sup_le ((stable_iff _).mp s) nn))
  rcases mn _ normal (map_subtype_le A) with eq | eq
  · left
    exact map_subtype_inj.mp (eq.trans (Subgroup.map_bot _).symm)
  · right
    exact map_subtype_inj.mp (eq.trans (all_image N).symm)

lemma maximal (mx : IsCoatom M ∨ M = ⊤) (A : Subgroup N) (l : M.subgroupOf N ≤ A)
    (s : Stable (action N M) A) : A = M.subgroupOf N ∨ A = ⊤ := by
  by_cases le : A.map N.subtype ≤ M
  · exact Or.inl (le_antisymm (map_le_iff_le_comap.mp le) l)
  have full : M ⊔ A.map N.subtype = ⊤ := by
    rcases mx with h|h
    · exact h.lt_iff.mp (lt_of_le_not_ge le_sup_left (fun e => le (le_sup_right.trans e)))
    · rw [h, top_sup_eq]
  have sub : M ⊓ N ≤ A.map N.subtype := by
    rw [← subgroupOf_map_subtype]
    exact map_mono l
  right
  apply map_subtype_inj.mp
  rw [all_image]
  refine le_antisymm (map_subtype_le A) ?_
  intro x hx
  have mem : x ∈ ((M ⊔ A.map N.subtype : Subgroup G) : Set G) := by rw [full]; trivial
  rw [coe_mul_of_left_le_normalizer_right _ _ ((stable_iff _).mp s)] at mem
  obtain ⟨m, hm, a, ha, e⟩ := Set.mem_mul.mp mem
  have hm' : m ∈ N := by
    rw [← e] at hx
    simpa using N.mul_mem hx (N.inv_mem (map_subtype_le A ha))
  exact e ▸ (A.map N.subtype).mul_mem (sub ⟨hm, hm'⟩) ha

lemma lifted [Finite G] {B : Subgroup N} (h : MinimalNormal B)
    (mn : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (full : M ⊔ N = ⊤) (mx : IsCoatom M ∨ M = ⊤) :
    ∃ k : ℕ, Nat.card N = Nat.card B ^ k ∧
      (M.index = (M.subgroupOf N).relIndex B ^ k ∨ ∃ e : ℕ, M.index = Nat.card B ^ e) := by
  have eq : (M.subgroupOf N).index = M.index :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos
      ((slice M N).trans (OMA.R_mo_206188_R3.supplement_size full).symm)
  rw [← eq]
  exact shape (action N M) h invariant_K (irreducible mn full) (maximal mx)

end FactorChain

namespace FactorChain
open Subgroup

lemma find_factor {X : Type} [Group X] [Finite X] [Nontrivial X] (ns : ¬ IsSimpleGroup X) :
    ∃ B : Subgroup X, MinimalNormal B ∧ B ≠ ⊤ := by
  classical
  have some : ∃ U : Subgroup X, U.Normal ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra! h
    exact ns ⟨fun U n => or_iff_not_imp_left.mpr (h U n)⟩
  have : Finite (Subgroup X) :=
    Finite.of_injective (fun U : Subgroup X => (U : Set X)) SetLike.coe_injective
  let T : Set (Subgroup X) := {U | U.Normal ∧ U ≠ ⊥ ∧ U ≠ ⊤}
  obtain ⟨B, hB, m⟩ := T.toFinite.exists_minimal some
  refine ⟨B, ⟨hB.1, hB.2.1, ?_⟩, hB.2.2⟩
  intro A n le
  refine or_iff_not_imp_left.mpr fun ne => le_antisymm le (m ⟨n, ne, ?_⟩ le)
  exact fun e => hB.2.2 (eq_top_iff.mpr (e ▸ le))

end FactorChain

open Subgroup FactorChain in
theorem OMA.solution : OMA.R_mo_206188_R3_H3_R1.H2 := by
  intro G _ _ N _ mn ns many
  have nt : 1 < Nat.card N := by
    by_contra! h
    have pos : 0 < Nat.card N := Nat.card_pos
    rw [show Nat.card N = 1 by omega] at many
    simp at many
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp nt
  obtain ⟨B, h, proper⟩ := find_factor ns
  have b2 : 2 ≤ Nat.card B := (one_lt_card_iff_ne_bot B).mpr h.2.1
  obtain ⟨k, size, _⟩ := lifted h mn (M := ⊤) (top_sup_eq _) (.inr rfl)
  have hk : 2 ≤ k := by
    have small : Nat.card B < Nat.card N := by
      rw [← B.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_index_of_ne_top proper)
    by_contra! e
    interval_cases k <;> simp only [pow_zero, pow_one] at size <;> omega
  have hb : 6 ≤ Nat.card B := by
    rw [size, Nat.primeFactors_pow _ (by omega)] at many
    by_contra! lt
    have test : ∀ i : Fin 6, i.val.primeFactors.card ≤ 3 := by decide +kernel
    exact many.not_ge (test ⟨Nat.card B, lt⟩)
  refine ⟨Nat.card B, k, hb, hk, size, ?_⟩
  intro M mx miss
  have full := codisjoint_iff.mp (mx.not_le_iff_codisjoint.mp miss)
  obtain ⟨j, ord, indices⟩ := lifted h mn full (.inl mx)
  have eq : j = k := Nat.pow_right_injective b2 (ord.symm.trans size)
  subst j
  have hi := M.one_lt_index_of_ne_top mx.1
  rcases indices with eq|⟨e, eq⟩
  · left
    refine ⟨_, ?_, eq⟩
    rw [eq] at hi
    by_contra! bad
    exact hi.not_ge (pow_le_one₀ (Nat.zero_le _) (by omega))
  · right
    refine ⟨e, ?_, eq⟩
    by_contra! bad
    rw [eq, show e = 0 by omega, pow_zero] at hi
    exact lt_irrefl _ hi
