import OMAStatements.S_mo_254756
import Mathlib

/-! Genus inequality for two permutations via merging transpositions; cycle structure of the
row-swap product via an explicit conjugation. -/

namespace OMA.W254756


open Equiv Relation

variable {α : Type*}

def addE (R : α → α → Prop) (x y : α) : α → α → Prop := fun a b => R a b ∨ (a = x ∧ b = y)

theorem eg_trans {R : α → α → Prop} {a b c : α} (h : EqvGen R a b) (k : EqvGen R b c) :
    EqvGen R a c := EqvGen.trans _ _ _ h k

theorem eg_symm {R : α → α → Prop} {a b : α} (h : EqvGen R a b) : EqvGen R b a :=
  EqvGen.symm _ _ h

theorem eqvGen_addE {R : α → α → Prop} {x y a b : α} (h : EqvGen (addE R x y) a b) :
    EqvGen R a b ∨ (EqvGen R a x ∧ EqvGen R y b) ∨ (EqvGen R a y ∧ EqvGen R x b) := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨rfl, rfl⟩
    · exact Or.inl (EqvGen.rel _ _ h)
    · exact Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩)
  | refl a => exact Or.inl (EqvGen.refl _)
  | symm a b _ ih =>
    rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (eg_symm h)
    · exact Or.inr (Or.inr ⟨eg_symm h2, eg_symm h1⟩)
    · exact Or.inr (Or.inl ⟨eg_symm h2, eg_symm h1⟩)
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl (eg_trans h k)
    · exact Or.inr (Or.inl ⟨eg_trans h k1, k2⟩)
    · exact Or.inr (Or.inr ⟨eg_trans h k1, k2⟩)
    · exact Or.inr (Or.inl ⟨h1, eg_trans h2 k⟩)
    · exact Or.inr (Or.inl ⟨h1, k2⟩)
    · exact Or.inl (eg_trans h1 k2)
    · exact Or.inr (Or.inr ⟨h1, eg_trans h2 k⟩)
    · exact Or.inl (eg_trans h1 k2)
    · exact Or.inr (Or.inr ⟨h1, k2⟩)

theorem card_le_of_sub [Finite α] {R R' : α → α → Prop} (h : ∀ a b, R a b → EqvGen R' a b) :
    Nat.card (Quot R') ≤ Nat.card (Quot R) := by
  apply Nat.card_le_card_of_surjective
    (Quot.lift (Quot.mk R') (fun a b hab => Quot.eqvGen_sound (h a b hab)))
  intro q
  induction q using Quot.ind with
  | mk a => exact ⟨Quot.mk R a, rfl⟩

theorem card_eq_of_equiv [Finite α] {R R' : α → α → Prop} (h : ∀ a b, R a b → EqvGen R' a b)
    (h' : ∀ a b, R' a b → EqvGen R a b) : Nat.card (Quot R') = Nat.card (Quot R) :=
  le_antisymm (card_le_of_sub h) (card_le_of_sub h')

theorem card_addE_of_mem [Finite α] {R : α → α → Prop} {x y : α} (hxy : EqvGen R x y) :
    Nat.card (Quot (addE R x y)) = Nat.card (Quot R) := by
  apply card_eq_of_equiv
  · intro a b h; exact EqvGen.rel _ _ (Or.inl h)
  · intro a b h
    rcases h with h | ⟨rfl, rfl⟩
    · exact EqvGen.rel _ _ h
    · exact hxy

theorem card_addE_of_not [Finite α] {R : α → α → Prop} {x y : α} (hxy : ¬ EqvGen R x y) :
    Nat.card (Quot (addE R x y)) + 1 = Nat.card (Quot R) := by
  classical
  let f : Quot R → Quot (addE R x y) :=
    Quot.lift (Quot.mk _) (fun a b h => Quot.sound (Or.inl h))
  have hf : ∀ a, f (Quot.mk R a) = Quot.mk _ a := fun a => rfl
  let g : Quot R → Option (Quot (addE R x y)) :=
    fun c => if c = Quot.mk R y then none else some (f c)
  have hxy' : Quot.mk R x ≠ Quot.mk R y := fun h => hxy (Quot.eqvGen_exact h)
  have hg : Function.Bijective g := by
    constructor
    · intro c d hcd
      induction c using Quot.ind with
      | mk a =>
      induction d using Quot.ind with
      | mk b =>
      by_cases ha : Quot.mk R a = Quot.mk R y <;> by_cases hb : Quot.mk R b = Quot.mk R y
      · rw [ha, hb]
      · simp [g, ha, hb] at hcd
      · simp [g, ha, hb] at hcd
      · simp only [g, ha, hb, if_false, Option.some.injEq, hf] at hcd
        rcases eqvGen_addE (Quot.eqvGen_exact hcd) with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Quot.eqvGen_sound h
        · exact absurd (Quot.eqvGen_sound (eg_symm h2)) hb
        · exact absurd (Quot.eqvGen_sound h1) ha
    · intro o
      rcases o with _ | q
      · exact ⟨Quot.mk R y, by simp [g]⟩
      · induction q using Quot.ind with
        | mk a =>
        by_cases ha : Quot.mk R a = Quot.mk R y
        · refine ⟨Quot.mk R x, ?_⟩
          simp only [g, hxy', if_false, hf, Option.some.injEq]
          have : (Quot.mk (addE R x y) a) = Quot.mk (addE R x y) y := congrArg f ha
          rw [this]
          exact Quot.sound (Or.inr ⟨rfl, rfl⟩)
        · exact ⟨Quot.mk R a, by simp [g, ha, hf]⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg)]
  haveI := Fintype.ofFinite (Quot (addE R x y))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

theorem card_le_addE [Finite α] (R : α → α → Prop) (x y : α) :
    Nat.card (Quot R) ≤ Nat.card (Quot (addE R x y)) + 1 := by
  by_cases h : EqvGen R x y
  · rw [card_addE_of_mem h]; omega
  · rw [card_addE_of_not h]

theorem eg_swap (R : α → α → Prop) (x y a : α) [DecidableEq α] :
    EqvGen (addE R x y) a (swap x y a) := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
  · subst h2; exact eg_symm (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
  · exact EqvGen.refl _

section Perm

variable [DecidableEq α]

def Rf (f : Perm α) : α → α → Prop := fun a b => b = f a

def K (σ τ : Perm α) : α → α → Prop := fun a b => b = σ a ∨ b = τ a

theorem eg_lift {R R' : α → α → Prop} (h : ∀ a b, R a b → EqvGen R' a b) {a b : α}
    (hab : EqvGen R a b) : EqvGen R' a b := by
  induction hab with
  | rel a b h' => exact h a b h'
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact eg_symm ih
  | trans a b c _ _ ih1 ih2 => exact eg_trans ih1 ih2

theorem eg_pow (f : Perm α) (a : α) (n : ℕ) : EqvGen (Rf f) a ((f ^ n) a) := by
  induction n with
  | zero => exact EqvGen.refl _
  | succ n ih =>
    refine eg_trans ih (EqvGen.rel _ _ ?_)
    show (f ^ (n + 1)) a = f ((f ^ n) a)
    rw [pow_succ', Perm.mul_apply]

theorem eg_of_sameCycle [Finite α] {f : Perm α} {a b : α} (h : f.SameCycle a b) :
    EqvGen (Rf f) a b := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact eg_pow f a i

theorem sameCycle_of_eg {f : Perm α} {a b : α} (h : EqvGen (Rf f) a b) : f.SameCycle a b := by
  induction h with
  | rel a b h' =>
    rw [show b = f a from h']
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl f a)
  | refl a => exact Perm.SameCycle.refl f a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem sameCycle_mul_swap [Finite α] {π : Perm α} {x y : α} (h : ¬ π.SameCycle x y) :
    (π * swap x y).SameCycle x y := by
  have hex : ∃ i : ℕ, (π ^ i) (π y) = y :=
     (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl π y)).exists_nat_pow_eq
  classical
  let m := Nat.find hex
  have hm : (π ^ m) (π y) = y := Nat.find_spec hex
  have hlt : ∀ j < m, (π ^ j) (π y) ≠ y := fun j hj => Nat.find_min hex hj
  have hxy : x ≠ y := fun e => h (e ▸ Perm.SameCycle.refl π x)
  have claim : ∀ j ≤ m, ((π * swap x y) ^ (j + 1)) x = (π ^ j) (π y) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [swap_apply_left]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply]
      have hz1 : (π ^ j) (π y) ≠ y := hlt j (by omega)
      have hz2 : (π ^ j) (π y) ≠ x := by
        intro e
        apply h
        have : π.SameCycle (π y) ((π ^ j) (π y)) := ⟨(j : ℤ), by rw [zpow_natCast]⟩
        rw [e] at this
        exact  (Perm.sameCycle_apply_left.1 this).symm
      rw [swap_apply_of_ne_of_ne hz2 hz1, pow_succ', Perm.mul_apply]
  refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, claim m le_rfl, hm]

theorem card_mul_swap_of_not [Finite α] {π : Perm α} {x y : α} (h : ¬ π.SameCycle x y) :
    Nat.card (Quot (Rf (π * swap x y))) + 1 = Nat.card (Quot (Rf π)) := by
  have hs := eg_of_sameCycle (sameCycle_mul_swap h)
  have hsw : ∀ a, EqvGen (Rf (π * swap x y)) a (swap x y a) := by
    intro a
    rw [swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact hs
    · subst h2; exact eg_symm hs
    · exact EqvGen.refl _
  have e : Nat.card (Quot (Rf (π * swap x y))) = Nat.card (Quot (addE (Rf π) x y)) := by
    apply card_eq_of_equiv
    · intro a b hab
      rcases hab with hab | ⟨rfl, rfl⟩
      · refine eg_trans (hsw a) (EqvGen.rel _ _ ?_)
        show b = (π * swap x y) (swap x y a)
        rw [Perm.mul_apply, swap_apply_self]; exact hab
      · exact hs
    · intro a b hab
      refine eg_trans (eg_swap (Rf π) x y a) (EqvGen.rel _ _ (Or.inl ?_))
      exact hab
  rw [e]
  exact card_addE_of_not (fun hc => h (sameCycle_of_eg hc))

theorem card_mul_swap_le [Finite α] (π : Perm α) (x y : α) :
    Nat.card (Quot (Rf (π * swap x y))) ≤ Nat.card (Quot (Rf π)) + 1 := by
  have h1 : Nat.card (Quot (addE (Rf (π * swap x y)) x y)) ≤ Nat.card (Quot (Rf π)) := by
    apply card_le_of_sub
    intro a b hab
    refine eg_trans (eg_swap (Rf (π * swap x y)) x y a) (EqvGen.rel _ _ (Or.inl ?_))
    show b = (π * swap x y) (swap x y a)
    rw [Perm.mul_apply, swap_apply_self]; exact hab
  have h2 := card_le_addE (Rf (π * swap x y)) x y
  omega

theorem card_Rf_one [Finite α] : Nat.card (Quot (Rf (1 : Perm α))) = Nat.card α := by
  apply Nat.card_congr
  exact
    { toFun := Quot.lift id (fun a b h => by
        have : b = a := h
        simp [this])
      invFun := Quot.mk _
      left_inv := fun q => by
        induction q using Quot.ind with
        | mk a => rfl
      right_inv := fun a => rfl }

theorem card_K_one [Finite α] (σ : Perm α) :
    Nat.card (Quot (K σ 1)) = Nat.card (Quot (Rf σ)) := by
  apply card_eq_of_equiv
  · intro a b h; exact EqvGen.rel _ _ (Or.inl h)
  · intro a b h
    rcases h with h | h
    · exact EqvGen.rel _ _ h
    · have : b = a := h
      rw [this]; exact EqvGen.refl _

theorem genus_ineq [Fintype α] (σ : Perm α) : ∀ (n : ℕ) (τ : Perm α), τ.support.card = n →
    Nat.card (Quot (Rf σ)) + Nat.card (Quot (Rf τ)) + Nat.card (Quot (Rf (σ * τ))) ≤
      Fintype.card α + 2 * Nat.card (Quot (K σ τ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hn
  by_cases h1 : τ = 1
  · subst h1
    rw [mul_one, card_Rf_one, card_K_one, Nat.card_eq_fintype_card (α := α)]
    omega
  obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
    by_contra hc
    push Not at hc
    exact h1 (Equiv.ext hc)
  set y := τ⁻¹ x with hy
  have hτy : τ y = x := by simp [hy]
  have hyx : y ≠ x := by
    intro e
    apply hx
    rw [← e] at hτy
    rw [← e]; exact hτy
  set τ' := τ * swap x y with hτ'
  have hτ'x : τ' x = x := by simp [hτ', swap_apply_left, hτy]
  have hτeq : τ = τ' * swap x y := by simp [hτ', mul_assoc]
  have hsub : τ'.support ⊆ τ.support := by
    intro z hz
    rw [Perm.mem_support] at hz ⊢
    intro hz'
    by_cases hzx : z = x
    · subst hzx; exact hz hτ'x
    by_cases hzy : z = y
    · subst hzy; exact hyx (hτy.symm.trans hz').symm
    apply hz
    simp only [hτ', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hzx hzy, hz']
  have hlt : τ'.support.card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨x, Perm.mem_support.2 hx, by simp [Perm.mem_support, hτ'x]⟩
  have IH := ih _ hlt τ' rfl
  have hns : ¬ τ'.SameCycle x y := fun hc => hyx (hc.eq_of_left hτ'x).symm
  have cτ := card_mul_swap_of_not hns
  rw [← hτeq] at cτ
  have hK : Nat.card (Quot (K σ τ)) = Nat.card (Quot (addE (K σ τ') x y)) := by
    have hyxK : EqvGen (K σ τ) y x := EqvGen.rel _ _ (Or.inr hτy.symm)
    have hswK : ∀ a, EqvGen (K σ τ) a (swap x y a) := by
      intro a
      rw [swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact eg_symm hyxK
      · subst h2; exact hyxK
      · exact EqvGen.refl _
    apply card_eq_of_equiv
    · intro a b hab
      rcases hab with (hab | hab) | ⟨rfl, rfl⟩
      · exact EqvGen.rel _ _ (Or.inl hab)
      · refine eg_trans (hswK a) (EqvGen.rel _ _ (Or.inr ?_))
        rw [hab, hτ', Perm.mul_apply]
      · exact eg_symm hyxK
    · intro a b hab
      rcases hab with hab | hab
      · exact EqvGen.rel _ _ (Or.inl (Or.inl hab))
      · refine eg_trans (eg_swap (K σ τ') x y a) (EqvGen.rel _ _ (Or.inl (Or.inr ?_)))
        rw [hab, hτeq, Perm.mul_apply]
  by_cases hc : EqvGen (K σ τ') x y
  · rw [card_addE_of_mem hc] at hK
    have hb := card_mul_swap_le (σ * τ') x y
    rw [mul_assoc, ← hτeq] at hb
    omega
  · have hns2 : ¬ (σ * τ').SameCycle x y := by
      intro hs
      apply hc
      refine eg_lift ?_ (eg_of_sameCycle hs)
      intro a b hab
      refine eg_trans (EqvGen.rel a (τ' a) (Or.inr rfl)) (EqvGen.rel _ _ (Or.inl ?_))
      rw [hab, Perm.mul_apply]
    have hm := card_mul_swap_of_not hns2
    rw [mul_assoc, ← hτeq] at hm
    have := card_addE_of_not hc
    omega

end Perm

section Classes

variable [Fintype α] [DecidableEq α]

def cls (π : Perm α) (a : α) : Finset α := Finset.univ.filter (fun b => π.SameCycle a b)

theorem mem_cls {π : Perm α} {a b : α} : b ∈ cls π a ↔ π.SameCycle a b := by simp [cls]

theorem cls_eq_iff {π : Perm α} {a b : α} : cls π a = cls π b ↔ π.SameCycle a b := by
  constructor
  · intro h
    have : b ∈ cls π a := by rw [h]; exact mem_cls.2 (Perm.SameCycle.refl _ _)
    exact mem_cls.1 this
  · intro h
    ext c
    simp only [mem_cls]
    exact ⟨fun hc => h.symm.trans hc, fun hc => h.trans hc⟩

theorem cls_of_mem_support {π : Perm α} {a : α} (ha : a ∈ π.support) :
    cls π a = (π.cycleOf a).support := by
  ext b
  rw [mem_cls, Perm.mem_support_cycleOf_iff]
  simp [ha]

theorem cls_of_not_mem_support {π : Perm α} {a : α} (ha : a ∉ π.support) : cls π a = {a} := by
  ext b
  rw [mem_cls, Finset.mem_singleton]
  rw [Perm.mem_support, not_not] at ha
  constructor
  · intro h; exact (h.eq_of_left ha).symm
  · rintro rfl; exact Perm.SameCycle.refl _ _

theorem parts_eq_cls (π : Perm α) :
    π.partition.parts = (Finset.univ.image (cls π)).val.map Finset.card := by
  have hU : (Finset.univ : Finset α) = π.support ∪ π.supportᶜ := by simp
  have hdisj : _root_.Disjoint (π.support.image (cls π)) (π.supportᶜ.image (cls π)) := by
    rw [Finset.disjoint_left]
    intro C hA hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hB
    rw [Finset.mem_compl] at hb
    have h1 := cls_eq_iff.1 hab
    have hbf : π b = b := by rwa [Perm.mem_support, not_not] at hb
    have := h1.eq_of_left hbf
    exact hb (this ▸ ha)
  rw [hU, Finset.image_union, ← Finset.disjUnion_eq_union _ _ hdisj]
  show _ = Multiset.map Finset.card ((π.support.image (cls π)).val + (π.supportᶜ.image (cls π)).val)
  rw [Multiset.map_add, Equiv.Perm.parts_partition]
  congr 1
  · have hA : π.support.image (cls π) = π.cycleFactorsFinset.image Perm.support := by
      ext C
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨π.cycleOf a, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 ha,
          (cls_of_mem_support ha).symm⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
        refine ⟨a, Perm.mem_cycleFactorsFinset_support_le hc ha, ?_⟩
        rw [cls_of_mem_support (Perm.mem_cycleFactorsFinset_support_le hc ha),
          ← Perm.cycle_is_cycleOf ha hc]
    rw [hA, Finset.image_val_of_injOn, Multiset.map_map, Perm.cycleType_def]
    intro c hc d hd hcd
    by_contra hne
    have hdj := (Perm.cycleFactorsFinset_pairwise_disjoint (f := π) hc hd hne).disjoint_support
    rw [hcd, disjoint_self, Finset.bot_eq_empty] at hdj
    obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hd).1.nonempty_support
    rw [hdj] at ha
    exact absurd ha (Finset.notMem_empty a)
  · rw [Finset.image_val_of_injOn, Multiset.map_map]
    · have : ∀ a ∈ (π.supportᶜ).val, (Finset.card ∘ cls π) a = 1 := by
        intro a ha
        have ha' : a ∉ π.support := Finset.mem_compl.1 ha
        simp [cls_of_not_mem_support ha']
      rw [Multiset.map_congr rfl this, Multiset.map_const', Finset.card_val, Finset.card_compl]
    · intro a ha b hb hab
      have ha' : a ∉ π.support := Finset.mem_compl.1 ha
      have hb' : b ∉ π.support := Finset.mem_compl.1 hb
      have := hab
      simp only [cls_of_not_mem_support ha', cls_of_not_mem_support hb',
        Finset.singleton_inj] at this
      exact this

theorem link (π : Perm α) : π.partition.parts.card = Nat.card (Quot (Rf π)) := by
  rw [parts_eq_cls, Multiset.card_map, Finset.card_val]
  have e : Quot (Rf π) ≃ ↥(Finset.univ.image (cls π)) := by
    refine Equiv.ofBijective
      (Quot.lift (fun a => ⟨cls π a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩) ?_) ⟨?_, ?_⟩
    · intro a b h
      apply Subtype.ext
      apply cls_eq_iff.2
      rw [show b = π a from h]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl π a)
    · intro p q hpq
      induction p using Quot.ind with
      | mk a =>
      induction q using Quot.ind with
      | mk b =>
      have := congrArg Subtype.val hpq
      exact Quot.eqvGen_sound (eg_of_sameCycle (cls_eq_iff.1 this))
    · rintro ⟨C, hC⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hC
      exact ⟨Quot.mk _ a, rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem sign_eq (π : Perm α) :
    Perm.sign π = (-1 : ℤˣ) ^ (π.partition.parts.card + Fintype.card α) := by
  rw [Perm.sign_of_cycleType, Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
    Perm.sum_cycleType]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = π.support.card + m :=
    ⟨_, (Nat.add_sub_of_le π.support.card_le_univ).symm⟩
  rw [hm, Nat.add_sub_cancel_left,
    show Multiset.card π.cycleType + m + (π.support.card + m) =
      (π.support.card + Multiset.card π.cycleType) + 2 * m by ring]
  simp [pow_add, pow_mul]

theorem parity_key (a b c : ℕ) (h : (-1 : ℤˣ) ^ c = (-1) ^ a * (-1) ^ b) : Even (a + b + c) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
    rcases Nat.even_or_odd c with hc | hc <;>
    rw [ha.neg_one_pow, hb.neg_one_pow, hc.neg_one_pow] at h <;>
    first
    | (exfalso; revert h; decide)
    | (obtain ⟨ka, hka⟩ := ha; obtain ⟨kb, hkb⟩ := hb; obtain ⟨kc, hkc⟩ := hc
       exact ⟨(a + b + c) / 2, by omega⟩)

theorem part1 (σ τ : Perm α) : ∃ g : ℕ,
    σ.partition.parts.card + τ.partition.parts.card + (σ * τ).partition.parts.card + 2 * g =
      Fintype.card α + 2 * Nat.card (Quot (fun x y : α => y = σ x ∨ y = τ x)) := by
  have hI := genus_ineq σ _ τ rfl
  rw [← link σ, ← link τ, ← link (σ * τ)] at hI
  have hs := Perm.sign_mul σ τ
  rw [sign_eq, sign_eq, sign_eq] at hs
  obtain ⟨r, hr⟩ := parity_key _ _ _ hs
  exact ⟨(Fintype.card α + 2 * Nat.card (Quot (K σ τ)) - (σ.partition.parts.card +
    τ.partition.parts.card + (σ * τ).partition.parts.card)) / 2, by unfold K at hI ⊢; omega⟩

end Classes


section Part2

open OMA.S_mo_254756

theorem conjF (p : ℕ) (rows : Fin 2 → Perm (Fin p)) :
    (rowPerm rows * swapColumns p).partition =
      (rowPerm ![rows 0 * rows 1, 1] * swapColumns p).partition := by
  rw [← Perm.partition_eq_of_isConj]
  apply IsConj.symm
  rw [isConj_iff]
  refine ⟨rowPerm ![1, rows 1], ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext ⟨i, j⟩ : 1
  fin_cases i <;> simp [rowPerm, swapColumns, columnPerm, Perm.mul_apply]

theorem sameCycleG {p : ℕ} (π : Perm (Fin p)) (a b : Fin 2 × Fin p) :
    (rowPerm ![π, 1] * swapColumns p).SameCycle a b ↔ π.SameCycle a.2 b.2 := by
  set G := rowPerm ![π, 1] * swapColumns p with hG
  have hG0 : ∀ j, G (0, j) = (1, j) := by
    intro j; simp [hG, rowPerm, swapColumns, columnPerm, Perm.mul_apply]
  have hG1 : ∀ j, G (1, j) = (0, π j) := by
    intro j; simp [hG, rowPerm, swapColumns, columnPerm, Perm.mul_apply]
  constructor
  · intro h
    have h2 := eg_of_sameCycle h
    induction h2 with
    | rel a b hab =>
      rw [show b = G a from hab]
      obtain ⟨i, j⟩ := a
      fin_cases i
      · simp only [Fin.zero_eta, hG0]; exact Perm.SameCycle.refl _ _
      · simp only [Fin.mk_one, hG1]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    | refl a => exact Perm.SameCycle.refl _ _
    | symm a b _ ih => exact (ih (sameCycle_of_eg (eg_symm (eg_of_sameCycle h)))).symm
    | trans a b c h1 h2 ih1 ih2 =>
      exact (ih1 (sameCycle_of_eg h1)).trans (ih2 (sameCycle_of_eg h2))
  · intro h
    obtain ⟨i, j⟩ := a
    obtain ⟨i', j'⟩ := b
    simp only at h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have hrow : ∀ (i : Fin 2) (j : Fin p), EqvGen (Rf G) (i, j) (0, j) := by
      intro i j
      fin_cases i
      · exact EqvGen.refl _
      · exact eg_symm (EqvGen.rel _ _ (hG0 j).symm)
    have hpow : ∀ m : ℕ, EqvGen (Rf G) (0, j) (0, (π ^ m) j) := by
      intro m
      induction m with
      | zero => exact EqvGen.refl _
      | succ m ih =>
        refine eg_trans ih (eg_trans (EqvGen.rel _ _ (hG0 _).symm) (EqvGen.rel _ _ ?_))
        show (0, (π ^ (m + 1)) j) = G (1, (π ^ m) j)
        rw [hG1, pow_succ', Perm.mul_apply]
    exact sameCycle_of_eg (eg_trans (hrow i j) (eg_trans (hpow n) (eg_symm (hrow i' _))))

theorem part2 (p : ℕ) (rows : Fin 2 → Perm (Fin p)) :
    (rowPerm rows * swapColumns p).partition.parts =
      (rows 0 * rows 1).partition.parts.map (fun len => 2 * len) := by
  rw [conjF]
  set π := rows 0 * rows 1
  have hcls : ∀ a : Fin 2 × Fin p,
      cls (rowPerm ![π, 1] * swapColumns p) a = Finset.univ ×ˢ cls π a.2 := by
    intro a
    ext b
    simp [mem_cls, sameCycleG]
  have himg : Finset.univ.image (cls (rowPerm ![π, 1] * swapColumns p)) =
      (Finset.univ.image (cls π)).image (fun C => (Finset.univ : Finset (Fin 2)) ×ˢ C) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hcls]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨cls π a.2, ⟨a.2, rfl⟩, rfl⟩
    · rintro ⟨D, ⟨j, rfl⟩, rfl⟩; exact ⟨(0, j), rfl⟩
  rw [parts_eq_cls, parts_eq_cls, himg, Finset.image_val_of_injOn, Multiset.map_map,
    Multiset.map_map]
  · apply Multiset.map_congr rfl
    intro C _
    simp [Finset.card_product]
  · intro C _ D _ h
    ext j
    have := congrArg (fun E => ((0 : Fin 2), j) ∈ E) h
    simpa using this

end Part2

theorem parts_rot : (finRotate 3).partition.parts = ({3} : Multiset ℕ) := by
  rw [Perm.parts_partition, ← Perm.sum_cycleType, cycleType_finRotate_of_le (by norm_num)]
  simp

theorem parts_rot_inv : (finRotate 3)⁻¹.partition.parts = ({3} : Multiset ℕ) := by
  rw [Perm.parts_partition, ← Perm.sum_cycleType, Perm.cycleType_inv,
    cycleType_finRotate_of_le (by norm_num)]
  simp

theorem rot_sq : finRotate 3 * finRotate 3 = (finRotate 3)⁻¹ := by decide

end OMA.W254756

open Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_254756.main := by
  refine ⟨?_, OMA.W254756.part2, ?_⟩
  · intro p q rows cols
    obtain ⟨g, hg⟩ := OMA.W254756.part1 (OMA.S_mo_254756.rowPerm rows)
      (OMA.S_mo_254756.columnPerm cols)
    refine ⟨g, ?_⟩
    unfold OMA.S_mo_254756.cycleCount OMA.S_mo_254756.orbitCount
    rw [hg, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  · refine ⟨![finRotate 3, finRotate 3], ![finRotate 3, (finRotate 3)⁻¹], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [OMA.W254756.parts_rot, OMA.W254756.parts_rot_inv]
    · rw [OMA.W254756.part2]
      simp [OMA.W254756.rot_sq, OMA.W254756.parts_rot_inv]
    · rw [OMA.W254756.part2]
      simp [Perm.parts_partition]
