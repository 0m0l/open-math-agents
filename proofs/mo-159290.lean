import OMAStatements.S_mo_159290
import Mathlib

namespace OMA_H_S
open OMA.S_mo_159290
universe u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem refl' (G : Type u) [Group G] (H : Subgroup G) : inclEquiv G H G H :=
  ⟨MulEquiv.refl _, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem symm' (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁) (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂)
    (h : inclEquiv G₁ H₁ G₂ H₂) : inclEquiv G₂ H₂ G₁ H₁ := by
  obtain ⟨φ, h⟩ := h
  refine ⟨φ.symm, ?_⟩
  rw [← Subgroup.map_map, ← h, ← Subgroup.map_map, Subgroup.map_map _ φ.symm.toMonoidHom]
  have : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id _ := by
    ext x; simp
  rw [this, Subgroup.map_id]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem trans' (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁) (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂)
    (G₃ : Type u) [Group G₃] (H₃ : Subgroup G₃)
    (h : inclEquiv G₁ H₁ G₂ H₂) (k : inclEquiv G₂ H₂ G₃ H₃) : inclEquiv G₁ H₁ G₃ H₃ := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, k⟩ := k
  refine ⟨φ.trans ψ, ?_⟩
  have : (φ.trans ψ).toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)
      = ψ.toMonoidHom.comp (φ.toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)) := rfl
  rw [this, ← Subgroup.map_map, h, Subgroup.map_map, k]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem faithful (G : Type u) [Group G] (H : Subgroup G) (hH : H.normalCore = ⊥) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) ∧ MulAction.IsPretransitive G (G ⧸ H) := by
  refine ⟨?_, inferInstance⟩
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hH]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem stab {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
  have := MulAction.stabilizer_quotient H
  rw [← MulAction.mem_stabilizer_iff, this]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem iso (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁) (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂)
    (h1 : H₁.normalCore = ⊥) (h2 : H₂.normalCore = ⊥) :
    inclEquiv G₁ H₁ G₂ H₂ ↔ ∃ (φ : G₁ ≃* G₂) (e : (G₁ ⧸ H₁) ≃ (G₂ ⧸ H₂)),
      ∀ (g : G₁) (x : G₁ ⧸ H₁), e (g • x) = φ g • e x := by
  let q1 : G₁ ≃* G₁ ⧸ H₁.normalCore :=
    ((QuotientGroup.quotientMulEquivOfEq h1).trans QuotientGroup.quotientBot).symm
  let q2 : G₂ ≃* G₂ ⧸ H₂.normalCore :=
    ((QuotientGroup.quotientMulEquivOfEq h2).trans QuotientGroup.quotientBot).symm
  have e1 : ∀ g, q1 g = QuotientGroup.mk' H₁.normalCore g := by
    intro g
    apply q1.symm.injective
    rw [q1.symm_apply_apply]; rfl
  have e2 : ∀ g, q2 g = QuotientGroup.mk' H₂.normalCore g := by
    intro g
    apply q2.symm.injective
    rw [q2.symm_apply_apply]; rfl
  constructor
  · rintro ⟨φ, h⟩
    let ψ : G₁ ≃* G₂ := (q1.trans φ).trans q2.symm
    have hψ : H₁.map ψ.toMonoidHom = H₂ := by
      have a : H₁.map ψ.toMonoidHom
          = (H₁.map (φ.toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore))).map q2.symm.toMonoidHom := by
        rw [Subgroup.map_map]; congr 1
      rw [a, h, Subgroup.map_map]
      have : q2.symm.toMonoidHom.comp (QuotientGroup.mk' H₂.normalCore) = MonoidHom.id _ := by
        ext g
        change q2.symm (QuotientGroup.mk' H₂.normalCore g) = g
        rw [← e2, q2.symm_apply_apply]
      rw [this, Subgroup.map_id]
    have mem : ∀ g, ψ g ∈ H₂ ↔ g ∈ H₁ := by
      intro g
      rw [← hψ]
      exact Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective
    have rel : ∀ a b : G₁, QuotientGroup.leftRel H₁ a b ↔ QuotientGroup.leftRel H₂ (ψ a) (ψ b) := by
      intro a b
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, mem]
    refine ⟨ψ, Quotient.congr ψ.toEquiv rel, ?_⟩
    intro g x
    induction x using QuotientGroup.induction_on with
    | H x =>
      change ((ψ (g * x) : G₂) : G₂ ⧸ H₂) = ((ψ g * ψ x : G₂) : G₂ ⧸ H₂)
      rw [map_mul]
  · rintro ⟨φ, e, he⟩
    obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (e ((1 : G₁) : G₁ ⧸ H₁))
    let ψ : G₁ ≃* G₂ := φ.trans (MulAut.conj t⁻¹)
    have mem : ∀ g, g ∈ H₁ ↔ ψ g ∈ H₂ := by
      intro g
      rw [← stab H₁, ← e.injective.eq_iff, he, ← ht]
      change _ ↔ t⁻¹ * φ g * t⁻¹⁻¹ ∈ H₂
      rw [inv_inv]
      change (((φ g * t : G₂)) : G₂ ⧸ H₂) = ((t : G₂) : G₂ ⧸ H₂) ↔ _
      rw [eq_comm, QuotientGroup.eq, mul_assoc]
    have hψ : H₁.map ψ.toMonoidHom = H₂ := by
      ext y
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (mem g).1 hg
      · intro hy
        refine ⟨ψ.symm y, (mem _).2 ?_, ψ.apply_symm_apply y⟩
        rwa [ψ.apply_symm_apply]
    refine ⟨(q1.symm.trans ψ).trans q2, ?_⟩
    have : ((q1.symm.trans ψ).trans q2).toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)
        = (QuotientGroup.mk' H₂.normalCore).comp ψ.toMonoidHom := by
      ext g
      change q2 (ψ (q1.symm (QuotientGroup.mk' H₁.normalCore g))) = QuotientGroup.mk' H₂.normalCore (ψ g)
      rw [← e1, q1.symm_apply_apply, e2]
    rw [this, ← Subgroup.map_map, hψ]

def L1 : List (Equiv.Perm (Fin 4)) := [1, c4, c4*c4, c4*c4*c4]
def a2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
def b2 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
def L2 : List (Equiv.Perm (Fin 4)) := [1, a2, b2, a2*b2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem m1 (x) : x ∈ H1 ↔ x ∈ L1 := by
  constructor
  · intro h
    have o : IsOfFinOrder c4 := isOfFinOrder_of_finite _
    unfold H1 at h
    rw [← o.mem_powers_iff_mem_zpowers, o.mem_powers_iff_mem_range_orderOf] at h
    have : orderOf c4 = 4 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, ?_⟩
      intro m h1 h2
      interval_cases m <;> decide
    rw [this] at h
    revert h
    revert x
    decide
  · intro h
    have c : c4 ∈ H1 := Subgroup.mem_zpowers _
    simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [one_mem _, c, mul_mem c c, mul_mem (mul_mem c c) c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem m2 (x) : x ∈ H2 ↔ x ∈ L2 := by
  constructor
  · intro h
    unfold H2 at h
    induction h using Subgroup.closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> decide
    | one => decide
    | mul y z _ _ hy hz =>
      have : ∀ y ∈ L2, ∀ z ∈ L2, y * z ∈ L2 := by decide
      exact this y hy z hz
    | inv y _ hy =>
      have : ∀ y ∈ L2, y⁻¹ ∈ L2 := by decide
      exact this y hy
  · intro h
    have ha : a2 ∈ H2 := Subgroup.subset_closure (Set.mem_insert _ _)
    have hb : b2 ∈ H2 := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [one_mem _, ha, hb, mul_mem ha hb]

instance d1 : DecidablePred (· ∈ H1) := fun x => decidable_of_iff _ (m1 x).symm
instance d2 : DecidablePred (· ∈ H2) := fun x => decidable_of_iff _ (m2 x).symm

def D (L : List (Equiv.Perm (Fin 4))) (g x : Equiv.Perm (Fin 4)) : Prop :=
  ∃ h₁ ∈ L, ∃ h₂ ∈ L, x = h₁ * g * h₂
instance (L g x) : Decidable (D L g x) := by unfold D; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem dc1 (g x) : x ∈ doubleCoset H1 g ↔ D L1 g x := by
  simp only [doubleCoset, Set.mem_setOf_eq, D, m1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem dc2 (g x) : x ∈ doubleCoset H2 g ↔ D L2 g x := by
  simp only [doubleCoset, Set.mem_setOf_eq, D, m2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cnt {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem core1 : H1.normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h : ∀ g, g * x * g⁻¹ ∈ L1 := fun g => (m1 _).1 (hx g)
  have : ∀ x : Equiv.Perm (Fin 4), (∀ g, g * x * g⁻¹ ∈ L1) → x = 1 := by decide
  exact this x h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem core2 : H2.normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h : ∀ g, g * x * g⁻¹ ∈ L2 := fun g => (m2 _).1 (hx g)
  have : ∀ x : Equiv.Perm (Fin 4), (∀ g, g * x * g⁻¹ ∈ L2) → x = 1 := by decide
  exact this x h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem noneq : ¬ inclEquiv (Equiv.Perm (Fin 4)) H1 (Equiv.Perm (Fin 4)) H2 := by
  intro h
  obtain ⟨φ, e, he⟩ := (iso _ H1 _ H2 core1 core2).1 h
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (e ((1 : Equiv.Perm (Fin 4)) : _ ⧸ H1))
  have mem : ∀ g, g ∈ H1 → t⁻¹ * φ g * t ∈ H2 := by
    intro g hg
    rw [← stab H1, ← e.injective.eq_iff, he, ← ht] at hg
    change (((φ g * t : Equiv.Perm (Fin 4))) : _ ⧸ H2) = (t : _ ⧸ H2) at hg
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc] at hg
    exact hg
  have k := (m2 _).1 (mem c4 (Subgroup.mem_zpowers _))
  have sq : ∀ y ∈ L2, y * y = 1 := by decide
  have := sq _ k
  have e2 : φ (c4 * c4) = 1 := by
    have z : (t⁻¹ * φ c4 * t) * (t⁻¹ * φ c4 * t) = t⁻¹ * (φ c4 * φ c4) * t := by group
    rw [z] at this
    rw [map_mul]
    have := congrArg (fun w => t * w * t⁻¹) this
    simpa [mul_assoc] using this
  have : c4 * c4 = 1 := φ.injective (by rw [e2, map_one])
  revert this
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem card1 : Nat.card H1 = 4 := by
  rw [cnt (fun x => x ∈ H1)]; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem card2 : Nat.card H2 = 4 := by
  rw [cnt (fun x => x ∈ H2)]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem fix (H : Subgroup (Equiv.Perm (Fin 4))) [DecidablePred (· ∈ H)] (hH : Nat.card H = 4)
    (g : Equiv.Perm (Fin 4)) :
    Nat.card { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x }
      = (Finset.univ.filter fun y => y⁻¹ * g * y ∈ H).card / 4 := by
  have key : Nat.card {y : Equiv.Perm (Fin 4) // y⁻¹ * g * y ∈ H}
      = Nat.card H * Nat.card { x : Equiv.Perm (Fin 4) ⧸ H // g • x = x } := by
    have hp : ∀ y : Equiv.Perm (Fin 4), y⁻¹ * g * y ∈ H ↔ g • (y : _ ⧸ H) = (y : _ ⧸ H) := by
      intro y
      change _ ↔ (((g * y : Equiv.Perm (Fin 4))) : _ ⧸ H) = (y : _ ⧸ H)
      rw [eq_comm, QuotientGroup.eq, mul_assoc]
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact (Equiv.subtypeEquivRight hp).trans
      (QuotientGroup.preimageMkEquivSubgroupProdSet H {x | g • x = x})
  rw [cnt, hH] at key
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem nrm (H : Subgroup (Equiv.Perm (Fin 4))) (L : List (Equiv.Perm (Fin 4))) (m : ∀ x, x ∈ H ↔ x ∈ L) :
    Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))))
      = (Finset.univ.filter fun g => ∀ h, h ∈ L ↔ g * h * g⁻¹ ∈ L).card := by
  rw [← cnt]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  rw [Subgroup.mem_normalizer_iff]
  simp only [SetLike.mem_coe, m]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem intr (H K : Subgroup (Equiv.Perm (Fin 4))) (L : List (Equiv.Perm (Fin 4))) (m : ∀ x, x ∈ H ↔ x ∈ L) (g) :
    Nat.card (↥(H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H))
      = (Finset.univ.filter fun x => x ∈ L ∧ g⁻¹ * x * g ∈ L).card := by
  rw [← cnt]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [Subgroup.mem_inf, Subgroup.mem_map_equiv, m, m]
  simp [MulAut.conj_symm_apply]

end OMA_H_S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
open OMA_H_S OMA.S_mo_159290 in
theorem OMA.solution : type_of% @OMA.S_mo_159290.main := by
  refine ⟨refl', symm', trans', faithful, iso, card1, card2, core1, core2, noneq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left, Set.disjoint_left]
    simp only [dc1, dc2]
    revert a b
    decide
  · rw [Set.eq_univ_iff_forall]
    simp only [Set.mem_iUnion, dc1]
    decide
  · rw [Set.eq_univ_iff_forall]
    simp only [Set.mem_iUnion, dc2]
    decide
  · simp only [dc1, dc2]
    decide
  · intro a
    refine ⟨?_, ?_⟩
    · change Nat.card {x // x ∈ doubleCoset H1 (rep1 a)} = Nat.card {x // x ∈ doubleCoset H2 (rep2 a)}
      simp only [dc1, dc2, cnt]
      revert a
      decide
    · rw [intr H1 H1 L1 m1, intr H2 H2 L2 m2]
      revert a
      decide
  · intro a b c
    simp only [dc1, dc2, cnt]
    revert a b c
    decide
  · rw [nrm H1 L1 m1, nrm H2 L2 m2]
    decide
  · intro k
    simp only [fix H1 card1, fix H2 card2, m1, m2]
    have : ∀ g : Equiv.Perm (Fin 4), (Finset.univ.filter fun y => y⁻¹ * g * y ∈ L1).card / 4
        = (if g = 1 then 6 else if g * g = 1 ∧ (∀ i, g i ≠ i) then 2 else if g * g * g * g = 1 ∧ g * g ≠ 1 then 2 else 0) := by decide
    have h2 : ∀ k < 7, (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun y => y⁻¹ * g * y ∈ L1).card / 4 = k).card
        = (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun y => y⁻¹ * g * y ∈ L2).card / 4 = k).card := by decide
    by_cases hk : k < 7
    · exact h2 k hk
    · have b : ∀ (L : List (Equiv.Perm (Fin 4))), (∀ g : Equiv.Perm (Fin 4), (Finset.univ.filter fun y => y⁻¹ * g * y ∈ L).card / 4 < 7) →
          (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => (Finset.univ.filter fun y => y⁻¹ * g * y ∈ L).card / 4 = k) = ∅ := by
        intro L hL
        rw [Finset.filter_eq_empty_iff]
        intro g _ h
        have := hL g
        omega
      rw [b L1 (by decide), b L2 (by decide)]
