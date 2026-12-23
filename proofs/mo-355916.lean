import OMAStatements.S_mo_355916
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283w2C

open OMA.S_mo_355916

lemma res (A B D : Type) [AddCommGroup A] [AddCommGroup B] [AddAction A D]
    (π : D → B) (l : D) (hl : π l = 0)
    (inv : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) :
    (∀ a b : A, polar π l (a+b) = polar π l a + polar π l b) ∧
    (∃ F : (LinearSystem π × A) ≃ {q : D × A // π q.1 = polar π l q.2},
      (∀ p, (F p).val = (translate π p, p.2)) ∧
      (∀ q, ((F.symm q).1.val, (F.symm q).2) = (back q.val.1 q.val.2, q.val.2))) ∧
    (∀ p q : LinearSystem π × A, translate π p = translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k) ∧
    (∀ (p : LinearSystem π × A) (k : A), polar π l k = 0 →
      ∃ q : LinearSystem π × A, q.1.val = back p.1.val k ∧ q.2 = p.2 + k ∧
        translate π q = translate π p ∧ (q = p ↔ k = 0)) ∧
    (Function.Bijective (translate (A := A) π) ↔
      Function.Injective (polar (A := A) π l) ∧
      Set.range π ⊆ Set.range (polar (A := A) π l)) ∧
    (∀ (A' B' D' : Type) [AddCommGroup A'] [AddCommGroup B'] [AddAction A' D']
      (π' : D' → B') (u : A →+ A') (v : B →+ B') (r : D → D'),
      (∀ a e, r (a +ᵥ e) = u a +ᵥ r e) → (∀ e, π' (r e) = v (π e)) →
      (∀ a, polar π' (r l) (u a) = v (polar π l a)) ∧
      (∀ (p : LinearSystem π × A), ∃ p' : LinearSystem π' × A',
        p'.1.val = r p.1.val ∧ p'.2 = u p.2 ∧ translate π' p' = r (translate π p)) ∧
      (∀ e a, r (back e a) = back (r e) (u a))) := by
  -- key formula
  have K : ∀ (a : A) (e : D), π (a +ᵥ e) = π e + polar π l a := by
    intro a e
    have := inv a e l
    rw [hl, sub_zero] at this
    unfold polar
    rw [← this]; abel
  have P0 : polar π l (0 : A) = 0 := by unfold polar; rw [zero_vadd, hl]
  have Padd : ∀ a b : A, polar π l (a+b) = polar π l a + polar π l b := by
    intro a b
    unfold polar
    rw [add_vadd, K]; unfold polar; abel
  have Pneg : ∀ a : A, polar π l (-a) = - polar π l a := by
    intro a
    have := Padd a (-a)
    rw [add_neg_cancel, P0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  -- fibre relation
  have FIB : ∀ p q : LinearSystem π × A, translate π p = translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k := by
    intro p q
    constructor
    · intro hpq
      refine ⟨q.2 - p.2, ⟨?_, ?_, by abel⟩, ?_⟩
      · have h1 : q.1.val = back p.1.val (q.2 - p.2) := by
          unfold back
          unfold S_mo_355916.translate at hpq
          rw [neg_sub, sub_eq_add_neg, add_comm, add_vadd, hpq, ← add_vadd, neg_add_cancel, zero_vadd]
        have h2 := q.1.property
        rw [h1] at h2
        unfold back at h2
        rw [K, p.1.property, zero_add, Pneg] at h2
        exact neg_eq_zero.mp h2
      · unfold back
        unfold S_mo_355916.translate at hpq
        rw [neg_sub, sub_eq_add_neg, add_comm, add_vadd, hpq, ← add_vadd, neg_add_cancel, zero_vadd]
      · rintro k ⟨_, _, hk⟩
        rw [hk]; abel
    · rintro ⟨k, ⟨_, h1, h2⟩, _⟩
      unfold S_mo_355916.translate
      rw [h1, h2]
      unfold back
      rw [← add_vadd]; congr 1; abel
  refine ⟨Padd, ?_, FIB, ?_, ?_, ?_⟩
  · refine ⟨{ toFun := fun p => ⟨(translate π p, p.2), ?_⟩
              invFun := fun q => (⟨back q.val.1 q.val.2, ?_⟩, q.val.2)
              left_inv := ?_
              right_inv := ?_ }, ?_, ?_⟩
    · show π (p.2 +ᵥ p.1.val) = polar π l p.2
      rw [K, p.1.property, zero_add]
    · show π (-q.val.2 +ᵥ q.val.1) = 0
      rw [K, q.property, Pneg, add_neg_cancel]
    · intro p
      refine Prod.ext (Subtype.ext ?_) rfl
      show -p.2 +ᵥ (p.2 +ᵥ p.1.val) = p.1.val
      rw [← add_vadd, neg_add_cancel, zero_vadd]
    · intro q
      refine Subtype.ext (Prod.ext ?_ rfl)
      show q.val.2 +ᵥ (-q.val.2 +ᵥ q.val.1) = q.val.1
      rw [← add_vadd, add_neg_cancel, zero_vadd]
    · intro p; rfl
    · intro q; rfl
  · intro p k hk
    have hq : π (back p.1.val k) = 0 := by
      unfold back; rw [K, p.1.property, zero_add, Pneg, hk, neg_zero]
    refine ⟨(⟨back p.1.val k, hq⟩, p.2 + k), rfl, rfl, ?_, ?_⟩
    · exact ((FIB p _).mpr ⟨k, ⟨hk, rfl, rfl⟩, fun k' hk' => by
        have := hk'.2.2; exact (add_left_cancel this).symm⟩).symm
    · constructor
      · intro h
        have := congrArg Prod.snd h
        simpa using this
      · rintro rfl
        refine Prod.ext (Subtype.ext ?_) (add_zero _)
        show back p.1.val 0 = p.1.val
        unfold back; rw [neg_zero, zero_vadd]
  · constructor
    · rintro ⟨hinj, hsurj⟩
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hk : polar π l (a - b) = 0 := by
          rw [sub_eq_add_neg, Padd, Pneg, hab, add_neg_cancel]
        let p : LinearSystem π × A := (⟨l, hl⟩, 0)
        have hq : π (back p.1.val (a - b)) = 0 := by
          unfold back; rw [K, p.1.property, zero_add, Pneg, hk, neg_zero]
        let q : LinearSystem π × A := (⟨back p.1.val (a - b), hq⟩, p.2 + (a - b))
        have ht : translate π p = translate π q :=
          (FIB p q).mpr ⟨a - b, ⟨hk, rfl, rfl⟩, fun k' hk' => by
            have := hk'.2.2; exact (add_left_cancel this).symm⟩
        have := congrArg Prod.snd (hinj ht)
        simp only [p, q, zero_add] at this
        exact sub_eq_zero.mp this.symm
      · rintro _ ⟨e, rfl⟩
        obtain ⟨p, hp⟩ := hsurj e
        refine ⟨p.2, ?_⟩
        rw [← hp]; unfold S_mo_355916.translate; rw [K, p.1.property, zero_add]
    · rintro ⟨hinj, hrange⟩
      refine ⟨?_, ?_⟩
      · intro p q hpq
        obtain ⟨k, ⟨hk, h1, h2⟩, _⟩ := (FIB p q).mp hpq
        have hk0 : k = 0 := hinj (hk.trans P0.symm)
        subst hk0
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [h1]; unfold back; rw [neg_zero, zero_vadd]
        · rw [h2, add_zero]
      · intro e
        obtain ⟨a, ha⟩ := hrange ⟨e, rfl⟩
        have h0 : π (-a +ᵥ e) = 0 := by
          rw [K, ← ha, Pneg, add_neg_cancel]
        refine ⟨(⟨-a +ᵥ e, h0⟩, a), ?_⟩
        show a +ᵥ (-a +ᵥ e) = e
        rw [← add_vadd, add_neg_cancel, zero_vadd]
  · intro A' B' D' _ _ _ π' u v r hr hπ
    refine ⟨?_, ?_, ?_⟩
    · intro a
      unfold polar
      rw [← hr, hπ]
    · intro p
      have h0 : π' (r p.1.val) = 0 := by rw [hπ, p.1.property, map_zero]
      refine ⟨(⟨r p.1.val, h0⟩, u p.2), rfl, rfl, ?_⟩
      unfold S_mo_355916.translate
      rw [hr]
    · intro e a
      unfold back
      rw [hr, map_neg]

end OMA.X283w2C

theorem OMA.solution : type_of% @OMA.S_mo_355916.main := by
  intro A B D _ _ _ π l hl inv
  exact OMA.X283w2C.res A B D π l hl inv
