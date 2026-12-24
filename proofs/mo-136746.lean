import OMAStatements.S_mo_136746

/-!
# Disproof of MO 136746: Is a generic link diagram semi-adequate?

For every connected 4-valent planar link shadow `G` with `n` crossings, at most a `4 / n` fraction
of the `2^n` coin-flip over/under crossing assignments produce a semi-adequate link diagram.

Proof outline:
1. By induction on vertex count for general 4-valent combinatorial maps, Euler's bound
   `F ≤ n + 2 C` holds with equality implying checkerboard 2-colorability
   (`euler_and_checkerboard`).
2. Extract the connected black and white checkerboard multigraphs `HB`, `HW` on `Fin n` edges.
   Via a dihedral fixed-point-free argument (`not_both_no_loop`), flipping a crossing cannot avoid
   self-loops in both states, forcing the dual component step sum to equal `1` at every edge and
   mapping every adequate state `σ` bijectively to an adequate edge set of `HB`
   (`IsAdequateEdgeSet`).
3. Every `T ⊆ Fin n` lies at Hamming distance `1` from at most two adequate edge sets of `HB`
   (at most one deletion and one insertion), so double-counting yields `n * |A(HB)| ≤ 2 * 2^n`,
   hence `semiAdequateFrac G ≤ 4 / n`.
-/

namespace MO136746Proof

open OMA.S_mo_136746

noncomputable section

/-! ### Section 1: Finite permutation cycles and transposition surgery -/

def permSetoid {α : Type} (f : Equiv.Perm α) : Setoid α :=
  ⟨Relation.EqvGen (fun x y => f x = y), Relation.EqvGen.is_equivalence _⟩

def SameOrb {α : Type} (f : Equiv.Perm α) (x y : α) : Prop :=
  (permSetoid f).r x y

def cycleCount {α : Type} (f : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (permSetoid f))

lemma sameOrb_iff_pow {α : Type} [Finite α] (f : Equiv.Perm α) (x y : α) :
    SameOrb f x y ↔ ∃ k : ℕ, (f ^ k) x = y := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact ⟨1, by simpa using hab⟩
    | refl a => exact ⟨0, rfl⟩
    | symm a b _ ih =>
      rcases ih with ⟨k, rfl⟩
      have hpos : 0 < orderOf f := orderOf_pos f
      let m := orderOf f
      have hm : f ^ m = 1 := pow_orderOf_eq_one f
      refine ⟨m - k % m, ?_⟩
      have hmod : (f ^ k) a = (f ^ (k % m)) a := by
        have hk : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        conv_lhs => rw [hk, pow_add, pow_mul, hm, one_pow, one_mul]
      rw [hmod, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hpos)), hm]
      rfl
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with ⟨k1, rfl⟩
      rcases ih2 with ⟨k2, rfl⟩
      exact ⟨k2 + k1, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      have hstep : SameOrb f ((f ^ k) x) ((f ^ (k + 1)) x) := by
        refine Relation.EqvGen.rel _ _ ?_
        rw [pow_succ', Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih hstep

lemma sameOrb_iff_pos_pow {α : Type} [Finite α] (f : Equiv.Perm α) {x y : α} (hxy : x ≠ y) :
    SameOrb f x y ↔ ∃ k : ℕ, 0 < k ∧ (f ^ k) x = y := by
  rw [sameOrb_iff_pow]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact (hxy hk).elim
    | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

lemma cycleCount_conj {α β : Type} (e : α ≃ β) (f : Equiv.Perm α) :
    cycleCount (e.permCongr f) = cycleCount f := by
  unfold cycleCount
  apply Nat.card_congr
  refine
    { toFun := Quotient.lift (fun b => Quotient.mk (permSetoid f) (e.symm b)) (by
        intro b₁ b₂ h
        apply Quotient.sound
        induction h with
        | rel x y hxy =>
          refine Relation.EqvGen.rel _ _ ?_
          have := congr_arg e.symm hxy
          simpa [Equiv.permCongr_apply] using this
        | refl x => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      invFun := Quotient.lift (fun a => Quotient.mk (permSetoid (e.permCongr f)) (e a)) (by
        intro a₁ a₂ h
        apply Quotient.sound
        induction h with
        | rel x y hxy =>
          refine Relation.EqvGen.rel _ _ ?_
          simp [Equiv.permCongr_apply, hxy]
        | refl x => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      left_inv := by
        intro q; induction q using Quotient.ind with
        | _ b => simp
      right_inv := by
        intro q; induction q using Quotient.ind with
        | _ a => simp }

lemma cycleCount_swap_same {α : Type} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hsame : SameOrb f a b) :
    ¬ SameOrb (f * Equiv.swap a b) a b ∧
      cycleCount (f * Equiv.swap a b) = cycleCount f + 1 := by
  classical
  let g := f * Equiv.swap a b
  have hex_k : ∃ k : ℕ, 0 < k ∧ (f ^ k) a = b := (sameOrb_iff_pos_pow f hab).mp hsame
  have hex_m : ∃ m : ℕ, 0 < m ∧ (f ^ m) b = a :=
    (sameOrb_iff_pos_pow f hab.symm).mp (Relation.EqvGen.symm _ _ hsame)
  let k₀ := Nat.find hex_k
  have hk₀_pos : 0 < k₀ := (Nat.find_spec hex_k).1
  have hk₀_eq : (f ^ k₀) a = b := (Nat.find_spec hex_k).2
  have hk₀_min : ∀ j, 0 < j → j < k₀ → (f ^ j) a ≠ b :=
    fun j hj hlt h => Nat.find_min hex_k hlt ⟨hj, h⟩
  have hk₀_ne_a : ∀ j, 0 < j → j < k₀ → (f ^ j) a ≠ a := by
    intro j hj hlt h
    have hsub : 0 < k₀ - j := Nat.sub_pos_of_lt hlt
    have hsub_lt : k₀ - j < k₀ := Nat.sub_lt hk₀_pos hj
    have heq : (f ^ (k₀ - j)) a = b := by
      calc (f ^ (k₀ - j)) a = (f ^ (k₀ - j)) ((f ^ j) a) := by rw [h]
        _ = (f ^ (k₀ - j + j)) a := by rw [pow_add, Equiv.Perm.mul_apply]
        _ = (f ^ k₀) a := by rw [Nat.sub_add_cancel (le_of_lt hlt)]
        _ = b := hk₀_eq
    exact hk₀_min (k₀ - j) hsub hsub_lt heq
  let m₀ := Nat.find hex_m
  have hm₀_pos : 0 < m₀ := (Nat.find_spec hex_m).1
  have hm₀_eq : (f ^ m₀) b = a := (Nat.find_spec hex_m).2
  have hm₀_min : ∀ j, 0 < j → j < m₀ → (f ^ j) b ≠ a :=
    fun j hj hlt h => Nat.find_min hex_m hlt ⟨hj, h⟩
  have hm₀_ne_b : ∀ j, 0 < j → j < m₀ → (f ^ j) b ≠ b := by
    intro j hj hlt h
    have hsub : 0 < m₀ - j := Nat.sub_pos_of_lt hlt
    have hsub_lt : m₀ - j < m₀ := Nat.sub_lt hm₀_pos hj
    have heq : (f ^ (m₀ - j)) b = a := by
      calc (f ^ (m₀ - j)) b = (f ^ (m₀ - j)) ((f ^ j) b) := by rw [h]
        _ = (f ^ (m₀ - j + j)) b := by rw [pow_add, Equiv.Perm.mul_apply]
        _ = (f ^ m₀) b := by rw [Nat.sub_add_cancel (le_of_lt hlt)]
        _ = a := hm₀_eq
    exact hm₀_min (m₀ - j) hsub hsub_lt heq
  have hg_a : g a = f b := by simp [g]
  have hg_b : g b = f a := by simp [g]
  have hg_other : ∀ x, x ≠ a → x ≠ b → g x = f x := by
    intro x hxa hxb
    simp [g, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  let Oa : Set α := {x | x = a ∨ ∃ j, 0 < j ∧ j < m₀ ∧ (f ^ j) b = x}
  let Ob : Set α := {x | x = b ∨ ∃ j, 0 < j ∧ j < k₀ ∧ (f ^ j) a = x}
  have hOa_g : ∀ x ∈ Oa, g x ∈ Oa := by
    rintro x (rfl | ⟨j, hj0, hjm, rfl⟩)
    · rw [hg_a]
      by_cases h1 : 1 < m₀
      · right; exact ⟨1, one_pos, h1, by simp⟩
      · left
        have hm1 : m₀ = 1 := by omega
        simpa [hm1] using hm₀_eq
    · rw [hg_other _ (hm₀_min j hj0 hjm) (hm₀_ne_b j hj0 hjm)]
      have hstep : f ((f ^ j) b) = (f ^ (j + 1)) b := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hlt : j + 1 < m₀
      · right; exact ⟨j + 1, Nat.succ_pos j, hlt, rfl⟩
      · left
        have heq : j + 1 = m₀ := by omega
        rw [heq]; exact hm₀_eq
  have hOb_g : ∀ x ∈ Ob, g x ∈ Ob := by
    rintro x (rfl | ⟨j, hj0, hjk, rfl⟩)
    · rw [hg_b]
      by_cases h1 : 1 < k₀
      · right; exact ⟨1, one_pos, h1, by simp⟩
      · left
        have hk1 : k₀ = 1 := by omega
        simpa [hk1] using hk₀_eq
    · rw [hg_other _ (hk₀_ne_a j hj0 hjk) (hk₀_min j hj0 hjk)]
      have hstep : f ((f ^ j) a) = (f ^ (j + 1)) a := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hlt : j + 1 < k₀
      · right; exact ⟨j + 1, Nat.succ_pos j, hlt, rfl⟩
      · left
        have heq : j + 1 = k₀ := by omega
        rw [heq]; exact hk₀_eq
  have hb_not_Oa : b ∉ Oa := by
    rintro (h | ⟨j, hj0, hjm, hj⟩)
    · exact hab.symm h
    · exact hm₀_ne_b j hj0 hjm hj
  have hOa_pow : ∀ (r : ℕ) (x : α), x ∈ Oa → (g ^ r) x ∈ Oa := by
    intro r
    induction r with
    | zero => intro x hx; exact hx
    | succ r ih =>
      intro x hx
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hOa_g _ (ih x hx)
  have hnot_same : ¬ SameOrb g a b := by
    intro h
    rcases (sameOrb_iff_pow g a b).mp h with ⟨r, hr⟩
    exact hb_not_Oa (hr ▸ hOa_pow r a (Or.inl rfl))
  have hOa_same : ∀ x ∈ Oa, SameOrb g a x := by
    rintro x (rfl | ⟨j, hj0, hjm, rfl⟩)
    · exact Relation.EqvGen.refl _
    · rw [sameOrb_iff_pow]
      refine ⟨j, ?_⟩
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => simpa using hg_a
        | succ j =>
          have hj1 : 0 < j + 1 := Nat.succ_pos j
          have hj2 : j + 1 < m₀ := by omega
          rw [pow_succ', Equiv.Perm.mul_apply, ih hj1 hj2,
            hg_other _ (hm₀_min (j + 1) hj1 hj2) (hm₀_ne_b (j + 1) hj1 hj2),
            ← Equiv.Perm.mul_apply, ← pow_succ']
  have hOb_same : ∀ x ∈ Ob, SameOrb g b x := by
    rintro x (rfl | ⟨j, hj0, hjk, rfl⟩)
    · exact Relation.EqvGen.refl _
    · rw [sameOrb_iff_pow]
      refine ⟨j, ?_⟩
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => simpa using hg_b
        | succ j =>
          have hj1 : 0 < j + 1 := Nat.succ_pos j
          have hj2 : j + 1 < k₀ := by omega
          rw [pow_succ', Equiv.Perm.mul_apply, ih hj1 hj2,
            hg_other _ (hk₀_ne_a (j + 1) hj1 hj2) (hk₀_min (j + 1) hj1 hj2),
            ← Equiv.Perm.mul_apply, ← pow_succ']
  have hUnion_f : ∀ x, x ∈ Oa ∨ x ∈ Ob → f x ∈ Oa ∨ f x ∈ Ob := by
    intro x hx
    rcases hx with (rfl | ⟨j, hj0, hjm, rfl⟩) | (rfl | ⟨j, hj0, hjk, rfl⟩)
    · right
      by_cases h1 : 1 < k₀
      · right; exact ⟨1, one_pos, h1, by simp⟩
      · left
        have hk1 : k₀ = 1 := by omega
        simpa [hk1] using hk₀_eq
    · left
      have hstep : f ((f ^ j) b) = (f ^ (j + 1)) b := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hlt : j + 1 < m₀
      · right; exact ⟨j + 1, Nat.succ_pos j, hlt, rfl⟩
      · left
        have heq : j + 1 = m₀ := by omega
        rw [heq]; exact hm₀_eq
    · left
      by_cases h1 : 1 < m₀
      · right; exact ⟨1, one_pos, h1, by simp⟩
      · left
        have hm1 : m₀ = 1 := by omega
        simpa [hm1] using hm₀_eq
    · right
      have hstep : f ((f ^ j) a) = (f ^ (j + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hlt : j + 1 < k₀
      · right; exact ⟨j + 1, Nat.succ_pos j, hlt, rfl⟩
      · left
        have heq : j + 1 = k₀ := by omega
        rw [heq]; exact hk₀_eq
  have hsame_f_mem : ∀ x, SameOrb f a x → x ∈ Oa ∨ x ∈ Ob := by
    intro x hx
    rcases (sameOrb_iff_pow f a x).mp hx with ⟨r, rfl⟩
    clear hx
    induction r with
    | zero => left; left; rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hUnion_f _ ih
  have hg_implies_f : ∀ x y, SameOrb g x y → SameOrb f x y := by
    intro x y h
    induction h with
    | rel u v huv =>
      subst huv
      by_cases hua : u = a
      · subst hua; rw [hg_a]
        exact Relation.EqvGen.trans _ _ _ hsame (Relation.EqvGen.rel _ _ rfl)
      · by_cases hub : u = b
        · subst hub; rw [hg_b]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame)
            (Relation.EqvGen.rel _ _ rfl)
        · rw [hg_other u hua hub]
          exact Relation.EqvGen.rel _ _ rfl
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hf_outside_g : ∀ x y, ¬ SameOrb f a x → SameOrb f x y → SameOrb g x y := by
    intro x y hnx hxy
    revert hnx
    induction hxy with
    | rel u v huv =>
      intro hnu
      have hua : u ≠ a := fun h => hnu (h ▸ Relation.EqvGen.refl _)
      have hub : u ≠ b := fun h => hnu (h ▸ hsame)
      exact Relation.EqvGen.rel _ _ (by rw [hg_other u hua hub, huv])
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm u v huv ih =>
      intro hnv
      have hnu : ¬ SameOrb f a u := fun h => hnv (Relation.EqvGen.trans _ _ _ h huv)
      exact Relation.EqvGen.symm _ _ (ih hnu)
    | trans u v w huv hvw ih1 ih2 =>
      intro hnu
      have hnv : ¬ SameOrb f a v := fun h => hnu (Relation.EqvGen.trans _ _ _ h
        (Relation.EqvGen.symm _ _ huv))
      exact Relation.EqvGen.trans _ _ _ (ih1 hnu) (ih2 hnv)
  refine ⟨hnot_same, ?_⟩
  unfold cycleCount
  have heqv : Quotient (permSetoid g) ≃ Option (Quotient (permSetoid f)) :=
    { toFun := Quotient.lift
        (fun x => if SameOrb g a x then none else some (Quotient.mk (permSetoid f) x)) (by
          intro x y hxy
          have hiff : SameOrb g a x ↔ SameOrb g a y :=
            ⟨fun h => Relation.EqvGen.trans _ _ _ h hxy,
             fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hxy)⟩
          by_cases hax : SameOrb g a x
          · rw [if_pos hax, if_pos (hiff.mp hax)]
          · rw [if_neg hax, if_neg (mt hiff.mpr hax)]
            exact congr_arg some (Quotient.sound (hg_implies_f x y hxy)))
      invFun := fun o =>
        match o with
        | none => Quotient.mk (permSetoid g) a
        | some q => Quotient.lift
            (fun x => if SameOrb f a x then Quotient.mk (permSetoid g) b
              else Quotient.mk (permSetoid g) x) (by
              intro x y hxy
              have hiff : SameOrb f a x ↔ SameOrb f a y :=
                ⟨fun h => Relation.EqvGen.trans _ _ _ h hxy,
                 fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hxy)⟩
              by_cases hax : SameOrb f a x
              · rw [if_pos hax, if_pos (hiff.mp hax)]
              · rw [if_neg hax, if_neg (mt hiff.mpr hax)]
                exact Quotient.sound (hf_outside_g x y hax hxy)) q
      left_inv := by
        intro q
        induction q using Quotient.ind with
        | _ x =>
          dsimp
          by_cases hax : SameOrb g a x
          · rw [if_pos hax]; exact Quotient.sound hax
          · rw [if_neg hax]; dsimp
            by_cases hfax : SameOrb f a x
            · rw [if_pos hfax]
              apply Quotient.sound
              rcases hsame_f_mem x hfax with hxOa | hxOb
              · exact (hax (hOa_same x hxOa)).elim
              · exact hOb_same x hxOb
            · rw [if_neg hfax]
      right_inv := by
        intro o
        cases o with
        | none => simp [SameOrb, permSetoid]
        | some q =>
          induction q using Quotient.ind with
          | _ x =>
            dsimp
            by_cases hfax : SameOrb f a x
            · rw [if_pos hfax]; dsimp
              rw [if_neg hnot_same]
              exact congr_arg some (Quotient.sound (Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.symm _ _ hsame) hfax))
            · rw [if_neg hfax]; dsimp
              have hng : ¬ SameOrb g a x := fun h => hfax (hg_implies_f a x h)
              rw [if_neg hng] }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

lemma cycleCount_swap_diff {α : Type} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) {a b : α} (hdiff : ¬ SameOrb f a b) :
    SameOrb (f * Equiv.swap a b) a b ∧
      cycleCount (f * Equiv.swap a b) + 1 = cycleCount f := by
  have hab : a ≠ b := fun h => hdiff (h ▸ Relation.EqvGen.refl _)
  let g := f * Equiv.swap a b
  have hsame_g : SameOrb g a b := by
    have hpos : 0 < orderOf f := orderOf_pos f
    let m := orderOf f
    have hm : f ^ m = 1 := pow_orderOf_eq_one f
    have hne_a : ∀ j : ℕ, (f ^ j) b ≠ a := by
      intro j hj
      exact hdiff (Relation.EqvGen.symm _ _ ((sameOrb_iff_pow f b a).mpr ⟨j, hj⟩))
    have hex : ∃ k : ℕ, 0 < k ∧ (f ^ k) b = b := ⟨m, hpos, by rw [hm]; rfl⟩
    let k₀ := Nat.find hex
    have hk₀_pos : 0 < k₀ := (Nat.find_spec hex).1
    have hk₀_eq : (f ^ k₀) b = b := (Nat.find_spec hex).2
    have hk₀_min : ∀ j, 0 < j → j < k₀ → (f ^ j) b ≠ b :=
      fun j hj hlt h => Nat.find_min hex hlt ⟨hj, h⟩
    have hpow : ∀ j, 0 < j → j ≤ k₀ → (g ^ j) a = (f ^ j) b := by
      intro j hj0 hjle
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => simp [g]
        | succ j =>
          have hj1 : 0 < j + 1 := Nat.succ_pos j
          have hj2 : j + 1 < k₀ := by omega
          rw [pow_succ', Equiv.Perm.mul_apply, ih hj1 (le_of_lt hj2)]
          have h1 : (f ^ (j + 1)) b ≠ a := hne_a (j + 1)
          have h2 : (f ^ (j + 1)) b ≠ b := hk₀_min (j + 1) hj1 hj2
          change f (Equiv.swap a b ((f ^ (j + 1)) b)) = (f ^ (j + 2)) b
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [sameOrb_iff_pow]
    exact ⟨k₀, (hpow k₀ hk₀_pos (le_refl _)).trans hk₀_eq⟩
  have hback : g * Equiv.swap a b = f := by
    ext x; simp [g]
  have hres := cycleCount_swap_same g hab hsame_g
  rw [hback] at hres
  exact ⟨hsame_g, hres.2.symm⟩

/-! ### Section 2: General 4-valent combinatorial maps, Euler bound, and checkerboard coloring -/

def rho4 (V : Type) : Equiv.Perm (V × Fin 4) where
  toFun d := (d.1, d.2 + 1)
  invFun d := (d.1, d.2 - 1)
  left_inv d := Prod.ext rfl (add_sub_cancel_right d.2 1)
  right_inv d := Prod.ext rfl (sub_add_cancel d.2 1)

structure Map4 (V : Type) where
  alpha : Equiv.Perm (V × Fin 4)
  invol : Function.Involutive alpha
  no_fixed : ∀ d : V × Fin 4, alpha d ≠ d

def phi4 {V : Type} (M : Map4 V) : Equiv.Perm (V × Fin 4) :=
  (rho4 V)⁻¹ * M.alpha

def faceCount4 {V : Type} (M : Map4 V) : ℕ :=
  cycleCount (phi4 M)

def connSetoid4 {V : Type} (M : Map4 V) : Setoid (V × Fin 4) :=
  ⟨Relation.EqvGen (fun x y => rho4 V x = y ∨ M.alpha x = y),
    Relation.EqvGen.is_equivalence _⟩

def SameComp4 {V : Type} (M : Map4 V) (x y : V × Fin 4) : Prop :=
  (connSetoid4 M).r x y

def compCount4 {V : Type} (M : Map4 V) : ℕ :=
  Nat.card (Quotient (connSetoid4 M))

def IsCheckerboard4 {V : Type} (M : Map4 V) : Prop :=
  ∃ col : V × Fin 4 → Bool, (∀ d, col (phi4 M d) = col d) ∧ (∀ d, col (M.alpha d) = !col d)

lemma sameOrb_phi4_imp_sameComp4 {V : Type} (M : Map4 V) {x y : V × Fin 4}
    (h : SameOrb (phi4 M) x y) : SameComp4 M x y := by
  induction h with
  | rel u v huv =>
    subst huv
    have h1 : SameComp4 M u (M.alpha u) := Relation.EqvGen.rel _ _ (Or.inr rfl)
    have h2 : SameComp4 M ((rho4 V)⁻¹ (M.alpha u)) (M.alpha u) :=
      Relation.EqvGen.rel _ _ (Or.inl (by simp [rho4]))
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma sameComp4_vertex {V : Type} (M : Map4 V) (v : V) (i j : Fin 4) :
    SameComp4 M (v, i) (v, j) := by
  have hstep : ∀ k : Fin 4, SameComp4 M (v, k) (v, k + 1) :=
    fun k => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have h0 : ∀ k : Fin 4, SameComp4 M (v, 0) (v, k) := by
    intro k; fin_cases k
    · exact Relation.EqvGen.refl _
    · exact hstep 0
    · exact Relation.EqvGen.trans _ _ _ (hstep 0) (hstep 1)
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (hstep 0) (hstep 1)) (hstep 2)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h0 i)) (h0 j)

def rotEquiv {V : Type} [DecidableEq V] (v : V) (k : Fin 4) : (V × Fin 4) ≃ (V × Fin 4) where
  toFun d := if d.1 = v then (d.1, d.2 + k) else d
  invFun d := if d.1 = v then (d.1, d.2 - k) else d
  left_inv d := by
    rcases d with ⟨w, i⟩
    by_cases h : w = v <;> simp [h]
  right_inv d := by
    rcases d with ⟨w, i⟩
    by_cases h : w = v <;> simp [h]

def rotateMap4 {V : Type} [DecidableEq V] (M : Map4 V) (v : V) (k : Fin 4) : Map4 V where
  alpha := (rotEquiv v k).permCongr M.alpha
  invol d := by simp [M.invol _]
  no_fixed d h := by
    have := congr_arg (rotEquiv v k).symm h
    simp at this
    exact M.no_fixed _ this

lemma rotEquiv_comm_rho4 {V : Type} [DecidableEq V] (v : V) (k : Fin 4) (d : V × Fin 4) :
    rotEquiv v k (rho4 V d) = rho4 V (rotEquiv v k d) := by
  rcases d with ⟨w, i⟩
  by_cases h : w = v
  · simp [rotEquiv, rho4, h, add_right_comm]
  · simp [rotEquiv, rho4, h]

lemma phi4_rotateMap4 {V : Type} [DecidableEq V] (M : Map4 V) (v : V) (k : Fin 4) :
    phi4 (rotateMap4 M v k) = (rotEquiv v k).permCongr (phi4 M) := by
  apply Equiv.ext
  intro d
  simp only [phi4, rotateMap4, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  have hinv : ∀ x, (rho4 V)⁻¹ (rotEquiv v k x) = rotEquiv v k ((rho4 V)⁻¹ x) := by
    intro x
    apply (rho4 V).injective
    change (rho4 V) ((rho4 V).symm (rotEquiv v k x)) =
      (rho4 V) (rotEquiv v k ((rho4 V).symm x))
    rw [Equiv.apply_symm_apply, ← rotEquiv_comm_rho4, Equiv.apply_symm_apply]
  exact hinv _

lemma rotateMap4_invariants {V : Type} [DecidableEq V] (M : Map4 V) (v : V) (k : Fin 4) :
    faceCount4 (rotateMap4 M v k) = faceCount4 M ∧
    compCount4 (rotateMap4 M v k) = compCount4 M ∧
    (IsCheckerboard4 (rotateMap4 M v k) → IsCheckerboard4 M) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold faceCount4
    rw [phi4_rotateMap4]
    exact cycleCount_conj (rotEquiv v k) (phi4 M)
  · unfold compCount4
    apply Nat.card_congr
    let e := rotEquiv v k
    refine
      { toFun := Quotient.lift (fun d => Quotient.mk (connSetoid4 M) (e.symm d)) (by
          intro x y h; apply Quotient.sound
          induction h with
          | rel u w huw =>
            refine Relation.EqvGen.rel _ _ ?_
            rcases huw with hr | ha
            · left
              have h1 := congr_arg e.symm hr
              have hcomm : e.symm (rho4 V u) = rho4 V (e.symm u) := by
                apply e.injective; rw [Equiv.apply_symm_apply, rotEquiv_comm_rho4,
                  Equiv.apply_symm_apply]
              rw [← hcomm, h1]
            · right
              have h1 := congr_arg e.symm ha
              simpa [rotateMap4, Equiv.permCongr_apply, e] using h1
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
        invFun := Quotient.lift (fun d => Quotient.mk (connSetoid4 (rotateMap4 M v k)) (e d)) (by
          intro x y h; apply Quotient.sound
          induction h with
          | rel u w huw =>
            refine Relation.EqvGen.rel _ _ ?_
            rcases huw with hr | ha
            · left; rw [← rotEquiv_comm_rho4, hr]
            · right; simp [rotateMap4, e, ha]
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
        left_inv := fun q => by induction q using Quotient.ind with | _ x => simp [e]
        right_inv := fun q => by induction q using Quotient.ind with | _ x => simp [e] }
  · rintro ⟨col, hphi, halpha⟩
    refine ⟨fun d => col (rotEquiv v k d), ?_, ?_⟩
    · intro d
      have h := hphi (rotEquiv v k d)
      rw [phi4_rotateMap4] at h
      simpa [Equiv.permCongr_apply] using h
    · intro d
      have h := halpha (rotEquiv v k d)
      simpa [rotateMap4, Equiv.permCongr_apply] using h

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

private def embD {V : Type} (v : V) (d : {w : V // w ≠ v} × Fin 4) : V × Fin 4 :=
  (d.1.1, d.2)

private lemma embD_inj {V : Type} (v : V) : Function.Injective (embD v) := by
  rintro ⟨⟨a1, ha1⟩, a2⟩ ⟨⟨b1, hb1⟩, b2⟩ h
  simp only [embD, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private lemma embD_ne {V : Type} (v : V) (d : {w : V // w ≠ v} × Fin 4) (i : Fin 4) :
    embD v d ≠ (v, i) :=
  fun h => d.1.2 (congr_arg Prod.fst h)

private lemma embD_rho {V : Type} (v : V) (d : {w : V // w ≠ v} × Fin 4) :
    embD v (rho4 _ d) = rho4 V (embD v d) := rfl

private lemma embD_rho_inv {V : Type} (v : V) (d : {w : V // w ≠ v} × Fin 4) :
    embD v ((rho4 _)⁻¹ d) = (rho4 V)⁻¹ (embD v d) := rfl

/-- If `f` on `V × Fin 4` skips through `{v} × Fin 4` in 1–2 steps according to `f'` on
`{w // w ≠ v} × Fin 4` and every `(v, i)` reaches `{w // w ≠ v} × Fin 4`, then
`cycleCount f = cycleCount f'`. -/
private lemma cycleCount_skip_none {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (f : Equiv.Perm (V × Fin 4)) (f' : Equiv.Perm ({w : V // w ≠ v} × Fin 4))
    (hstep : ∀ d : {w : V // w ≠ v} × Fin 4,
      SameOrb f (embD v d) (embD v (f' d)))
    (hback : ∀ d : {w : V // w ≠ v} × Fin 4,
      (f (embD v d)).1 ≠ v → f (embD v d) = embD v (f' d))
    (hskip : ∀ (d : {w : V // w ≠ v} × Fin 4) (i : Fin 4),
      f (embD v d) = (v, i) → ∃ d₂, SameOrb f' d d₂ ∧
        ((f (v, i) = embD v d₂) ∨ ∃ j, f (v, i) = (v, j) ∧ f (v, j) = embD v d₂))
    (hreach : ∀ i : Fin 4, ∃ d : {w : V // w ≠ v} × Fin 4, SameOrb f (v, i) (embD v d)) :
    cycleCount f = cycleCount f' := by
  classical
  have hsame_imp : ∀ x y : {w : V // w ≠ v} × Fin 4, SameOrb f' x y →
      SameOrb f (embD v x) (embD v y) := by
    intro x y h
    induction h with
    | rel u w huw => subst huw; exact hstep u
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  -- Prove `(f ^ k) (embD v x) = embD v y → SameOrb f' x y` by strong induction on `k`.
  have hback_pow : ∀ (k : ℕ) (x y : {w : V // w ≠ v} × Fin 4),
      (f ^ k) (embD v x) = embD v y → SameOrb f' x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hxy
      cases k with
      | zero => exact (embD_inj v hxy) ▸ Relation.EqvGen.refl _
      | succ k =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hxy
        by_cases h1 : (f (embD v x)).1 = v
        · have hf1 : f (embD v x) = (v, (f (embD v x)).2) := Prod.ext h1 rfl
          rcases hskip x (f (embD v x)).2 hf1 with ⟨d₂, hxd₂, h2⟩
          rcases h2 with h2 | ⟨j, hj1, hj2⟩
          · cases k with
            | zero =>
              exfalso; exact embD_ne v y (f (embD v x)).2 (hxy.symm.trans hf1)
            | succ k =>
              rw [pow_succ, Equiv.Perm.mul_apply, hf1, h2] at hxy
              exact Relation.EqvGen.trans _ _ _ hxd₂
                (ih k (by omega) d₂ y hxy)
          · cases k with
            | zero =>
              exfalso; exact embD_ne v y (f (embD v x)).2 (hxy.symm.trans hf1)
            | succ k =>
              rw [pow_succ, Equiv.Perm.mul_apply, hf1, hj1] at hxy
              cases k with
              | zero =>
                exfalso; exact embD_ne v y j hxy.symm
              | succ k =>
                rw [pow_succ, Equiv.Perm.mul_apply, hj2] at hxy
                exact Relation.EqvGen.trans _ _ _ hxd₂
                  (ih k (by omega) d₂ y hxy)
        · rw [hback x h1] at hxy
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ rfl)
            (ih k (by omega) (f' x) y hxy)
  have hsame_iff : ∀ x y : {w : V // w ≠ v} × Fin 4,
      SameOrb f (embD v x) (embD v y) ↔ SameOrb f' x y := by
    intro x y
    refine ⟨fun h => ?_, hsame_imp x y⟩
    rcases (sameOrb_iff_pow f _ _).mp h with ⟨k, hk⟩
    exact hback_pow k x y hk
  unfold cycleCount
  apply Nat.card_congr
  refine
    { toFun := Quotient.lift (fun z =>
        if h : z.1 = v then Quotient.mk (permSetoid f') (hreach z.2).choose
        else Quotient.mk (permSetoid f') (⟨z.1, h⟩, z.2)) (by
        intro z₁ z₂ h12
        rcases z₁ with ⟨w₁, i₁⟩
        rcases z₂ with ⟨w₂, i₂⟩
        dsimp only
        by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
        · subst w₁; subst w₂
          rw [dif_pos rfl, dif_pos rfl]
          apply Quotient.sound; apply (hsame_iff _ _).mp
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (hreach i₁).choose_spec)
            (Relation.EqvGen.trans _ _ _ h12 (hreach i₂).choose_spec)
        · subst w₁
          rw [dif_pos rfl, dif_neg h2]
          apply Quotient.sound; apply (hsame_iff _ _).mp
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (hreach i₁).choose_spec) h12
        · subst w₂
          rw [dif_neg h1, dif_pos rfl]
          apply Quotient.sound; apply (hsame_iff _ _).mp
          exact Relation.EqvGen.trans _ _ _ h12 (hreach i₂).choose_spec
        · rw [dif_neg h1, dif_neg h2]
          apply Quotient.sound
          exact (hsame_iff _ _).mp h12)
      invFun := Quotient.lift (fun d => Quotient.mk (permSetoid f) (embD v d))
        (fun x y h => Quotient.sound (hsame_imp x y h))
      left_inv := by
        intro q; induction q using Quotient.ind with
        | _ z =>
          rcases z with ⟨w, i⟩
          dsimp
          by_cases h : w = v
          · subst w
            rw [dif_pos rfl]
            apply Quotient.sound
            exact Relation.EqvGen.symm _ _ (hreach i).choose_spec
          · rw [dif_neg h]
            rfl
      right_inv := by
        intro q; induction q using Quotient.ind with
        | _ d =>
          rcases d with ⟨⟨w, hw⟩, i⟩
          simp only [Quotient.lift_mk, embD, dif_neg hw] }

/-- Analogous helper when `(v, 0)` is a fixed point of `f` (`f (v, 0) = (v, 0)`) and the other
three darts `(v, 1), (v, 2), (v, 3)` reach `D'`. Gives `cycleCount f = cycleCount f' + 1`. -/
private lemma cycleCount_skip_one_fixed {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (f : Equiv.Perm (V × Fin 4)) (f' : Equiv.Perm ({w : V // w ≠ v} × Fin 4))
    (hfix : f (v, 0) = (v, 0))
    (hstep : ∀ d : {w : V // w ≠ v} × Fin 4,
      SameOrb f (embD v d) (embD v (f' d)))
    (hback : ∀ d : {w : V // w ≠ v} × Fin 4,
      (f (embD v d)).1 ≠ v → f (embD v d) = embD v (f' d))
    (hskip : ∀ (d : {w : V // w ≠ v} × Fin 4) (i : Fin 4),
      f (embD v d) = (v, i) → ∃ d₂, SameOrb f' d d₂ ∧
        ((f (v, i) = embD v d₂) ∨ ∃ j, f (v, i) = (v, j) ∧ f (v, j) = embD v d₂))
    (hreach : ∀ i : Fin 4, i ≠ 0 → ∃ d : {w : V // w ≠ v} × Fin 4, SameOrb f (v, i) (embD v d)) :
    cycleCount f = cycleCount f' + 1 := by
  classical
  have hsame_imp : ∀ x y : {w : V // w ≠ v} × Fin 4, SameOrb f' x y →
      SameOrb f (embD v x) (embD v y) := by
    intro x y h
    induction h with
    | rel u w huw => subst huw; exact hstep u
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hfix_orb : ∀ z, SameOrb f (v, 0) z → z = (v, 0) := by
    intro z hz
    rcases (sameOrb_iff_pow f _ _).mp hz with ⟨k, rfl⟩
    clear hz
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hback_pow : ∀ (k : ℕ) (x y : {w : V // w ≠ v} × Fin 4),
      (f ^ k) (embD v x) = embD v y → SameOrb f' x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hxy
      cases k with
      | zero => exact (embD_inj v hxy) ▸ Relation.EqvGen.refl _
      | succ k =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hxy
        by_cases h1 : (f (embD v x)).1 = v
        · have hf1 : f (embD v x) = (v, (f (embD v x)).2) := Prod.ext h1 rfl
          rcases hskip x (f (embD v x)).2 hf1 with ⟨d₂, hxd₂, h2⟩
          rcases h2 with h2 | ⟨j, hj1, hj2⟩
          · cases k with
            | zero => exfalso; exact embD_ne v y (f (embD v x)).2 (hxy.symm.trans hf1)
            | succ k =>
              rw [pow_succ, Equiv.Perm.mul_apply, hf1, h2] at hxy
              exact Relation.EqvGen.trans _ _ _ hxd₂ (ih k (by omega) d₂ y hxy)
          · cases k with
            | zero => exfalso; exact embD_ne v y (f (embD v x)).2 (hxy.symm.trans hf1)
            | succ k =>
              rw [pow_succ, Equiv.Perm.mul_apply, hf1, hj1] at hxy
              cases k with
              | zero => exfalso; exact embD_ne v y j hxy.symm
              | succ k =>
                rw [pow_succ, Equiv.Perm.mul_apply, hj2] at hxy
                exact Relation.EqvGen.trans _ _ _ hxd₂ (ih k (by omega) d₂ y hxy)
        · rw [hback x h1] at hxy
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ rfl)
            (ih k (by omega) (f' x) y hxy)
  have hsame_iff : ∀ x y : {w : V // w ≠ v} × Fin 4,
      SameOrb f (embD v x) (embD v y) ↔ SameOrb f' x y := by
    intro x y
    refine ⟨fun h => ?_, hsame_imp x y⟩
    rcases (sameOrb_iff_pow f _ _).mp h with ⟨k, hk⟩
    exact hback_pow k x y hk
  unfold cycleCount
  have heqv : Quotient (permSetoid f) ≃ Option (Quotient (permSetoid f')) :=
    { toFun := Quotient.lift (fun z =>
        if h : z.1 = v then
          if h0 : z.2 = 0 then none
          else some (Quotient.mk (permSetoid f') (hreach z.2 h0).choose)
        else some (Quotient.mk (permSetoid f') (⟨z.1, h⟩, z.2))) (by
        intro z₁ z₂ h12
        rcases z₁ with ⟨w₁, i₁⟩
        rcases z₂ with ⟨w₂, i₂⟩
        dsimp only
        by_cases h1 : w₁ = v
        · subst w₁
          by_cases h10 : i₁ = 0
          · subst i₁
            have hz2 : (w₂, i₂) = (v, 0) := hfix_orb (w₂, i₂) h12
            rcases Prod.mk.inj hz2 with ⟨rfl, rfl⟩
            rfl
          · have hne2 : (w₂, i₂) ≠ (v, 0) := fun h => h10 (congr_arg Prod.snd
              (hfix_orb (v, i₁) (Relation.EqvGen.symm _ _ (h ▸ h12))))
            rw [dif_pos rfl, dif_neg h10]
            by_cases h2 : w₂ = v
            · subst w₂
              have h20 : i₂ ≠ 0 := fun h => hne2 (Prod.ext rfl h)
              rw [dif_pos rfl, dif_neg h20]
              apply congr_arg some; apply Quotient.sound; apply (hsame_iff _ _).mp
              exact Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.symm _ _ (hreach i₁ h10).choose_spec)
                (Relation.EqvGen.trans _ _ _ h12 (hreach i₂ h20).choose_spec)
            · rw [dif_neg h2]
              apply congr_arg some; apply Quotient.sound; apply (hsame_iff _ _).mp
              exact Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.symm _ _ (hreach i₁ h10).choose_spec) h12
        · have hne2 : (w₂, i₂) ≠ (v, 0) := fun h => h1 (congr_arg Prod.fst
            (hfix_orb (w₁, i₁) (Relation.EqvGen.symm _ _ (h ▸ h12))))
          rw [dif_neg h1]
          by_cases h2 : w₂ = v
          · subst w₂
            have h20 : i₂ ≠ 0 := fun h => hne2 (Prod.ext rfl h)
            rw [dif_pos rfl, dif_neg h20]
            apply congr_arg some; apply Quotient.sound; apply (hsame_iff _ _).mp
            exact Relation.EqvGen.trans _ _ _ h12 (hreach i₂ h20).choose_spec
          · rw [dif_neg h2]
            exact congr_arg some (Quotient.sound ((hsame_iff _ _).mp h12)))
      invFun := fun o =>
        match o with
        | none => Quotient.mk (permSetoid f) (v, 0)
        | some q => Quotient.lift (fun d => Quotient.mk (permSetoid f) (embD v d))
            (fun x y h => Quotient.sound (hsame_imp x y h)) q
      left_inv := by
        intro q; induction q using Quotient.ind with
        | _ z =>
          rcases z with ⟨w, i⟩
          dsimp
          by_cases h : w = v
          · subst w
            by_cases h0 : i = 0
            · subst i; rw [dif_pos rfl, dif_pos rfl]
            · rw [dif_pos rfl, dif_neg h0]; dsimp
              apply Quotient.sound
              exact Relation.EqvGen.symm _ _ (hreach i h0).choose_spec
          · rw [dif_neg h]; rfl
      right_inv := by
        intro o
        cases o with
        | none => simp
        | some q =>
          induction q using Quotient.ind with
          | _ d =>
            rcases d with ⟨⟨w, hw⟩, i⟩
            simp only [Quotient.lift_mk, embD, dif_neg hw] }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

private lemma compCount4_same_of_equiv {V : Type} [DecidableEq V] (v : V)
    (M : Map4 V) (M' : Map4 {w : V // w ≠ v})
    (hreach : ∃ d₀ : {w : V // w ≠ v} × Fin 4, SameComp4 M (v, 0) (embD v d₀))
    (hiff : ∀ x y : {w : V // w ≠ v} × Fin 4,
      SameComp4 M' x y ↔ SameComp4 M (embD v x) (embD v y)) :
    compCount4 M' = compCount4 M := by
  unfold compCount4
  rcases hreach with ⟨d₀, hd₀⟩
  apply Nat.card_congr
  refine
    { toFun := Quotient.lift (fun d => Quotient.mk (connSetoid4 M) (embD v d))
        (fun x y h => Quotient.sound ((hiff x y).mp h))
      invFun := Quotient.lift (fun z =>
        if h : z.1 = v then Quotient.mk (connSetoid4 M') d₀
        else Quotient.mk (connSetoid4 M') (⟨z.1, h⟩, z.2)) (by
        intro z₁ z₂ h12
        rcases z₁ with ⟨w₁, i₁⟩
        rcases z₂ with ⟨w₂, i₂⟩
        dsimp only
        by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
        · subst w₁; subst w₂; rw [dif_pos rfl, dif_pos rfl]
        · subst w₁; rw [dif_pos rfl, dif_neg h2]
          apply Quotient.sound; apply (hiff _ _).mpr
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hd₀)
            (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v 0 i₁) h12)
        · subst w₂; rw [dif_neg h1, dif_pos rfl]
          apply Quotient.sound; apply (hiff _ _).mpr
          exact Relation.EqvGen.trans _ _ _ h12
            (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v i₂ 0) hd₀)
        · rw [dif_neg h1, dif_neg h2]
          apply Quotient.sound; exact (hiff _ _).mpr h12)
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ d =>
          rcases d with ⟨⟨w, hw⟩, i⟩
          simp only [Quotient.lift_mk, embD, dif_neg hw]
      right_inv := fun q => by
        induction q using Quotient.ind with
        | _ z =>
          rcases z with ⟨w, i⟩
          dsimp
          by_cases h : w = v
          · subst w; rw [dif_pos rfl]; apply Quotient.sound
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hd₀)
              (sameComp4_vertex M v 0 i)
          · rw [dif_neg h]; rfl }

/-- Euler bound and checkerboard 2-colorability for every 4-valent combinatorial map. -/
theorem euler_and_checkerboard :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (M : Map4 V),
      Fintype.card V = n →
      faceCount4 M ≤ n + 2 * compCount4 M ∧
      (faceCount4 M = n + 2 * compCount4 M → IsCheckerboard4 M) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ M hcard
    classical
    have hVemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hf0 : faceCount4 M = 0 := by
      unfold faceCount4 cycleCount
      have : IsEmpty (Quotient (permSetoid (phi4 M))) :=
        ⟨Quotient.ind (fun d => hVemp.elim d.1)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    have hc0 : compCount4 M = 0 := by
      unfold compCount4
      have : IsEmpty (Quotient (connSetoid4 M)) :=
        ⟨Quotient.ind (fun d => hVemp.elim d.1)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rw [hf0, hc0]
    exact ⟨le_refl 0, fun _ => ⟨fun d => hVemp.elim d.1,
      fun d => hVemp.elim d.1, fun d => hVemp.elim d.1⟩⟩
  | succ n ih =>
    intro V _ _ M hcard
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨v⟩
    let V' := {w : V // w ≠ v}
    have hcard' : Fintype.card V' = n := by
      have h1 := Fintype.card_subtype_compl (fun w : V => w = v)
      rw [Fintype.card_subtype_eq] at h1
      have h2 : Fintype.card V' = Fintype.card {w : V // ¬ w = v} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    -- Check if any dart at `v` pairs with another dart at `v`.
    by_cases hloop : ∃ i : Fin 4, (M.alpha (v, i)).1 = v
    · -- Self-loop at `v`: either adjacent `(v, i) ↔ (v, i+1)` or opposite `(v, i) ↔ (v, i+2)`.
      rcases hloop with ⟨i₀, hi₀⟩
      have hpair : M.alpha (v, i₀) = (v, (M.alpha (v, i₀)).2) := Prod.ext hi₀ rfl
      have hne_idx : (M.alpha (v, i₀)).2 ≠ i₀ := fun h =>
        M.no_fixed (v, i₀) (hpair.trans (Prod.ext rfl h))
      -- Helper to transfer result back after rotating `v` by `k`.
      have from_rot : ∀ k : Fin 4,
          (faceCount4 (rotateMap4 M v k) ≤ n + 1 + 2 * compCount4 (rotateMap4 M v k) ∧
           (faceCount4 (rotateMap4 M v k) = n + 1 + 2 * compCount4 (rotateMap4 M v k) →
              IsCheckerboard4 (rotateMap4 M v k))) →
          faceCount4 M ≤ n + 1 + 2 * compCount4 M ∧
          (faceCount4 M = n + 1 + 2 * compCount4 M → IsCheckerboard4 M) := by
        intro k h
        rcases rotateMap4_invariants M v k with ⟨hf, hc, hcb⟩
        rw [hf, hc] at h
        exact ⟨h.1, fun heq => hcb (h.2 heq)⟩
      -- Classify the difference `j - i₀` in `Fin 4`: either 1, 3 (adjacent) or 2 (opposite).
      let diff : Fin 4 := (M.alpha (v, i₀)).2 - i₀
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne_idx
      by_cases hadj : diff = 1 ∨ diff = 3
      · -- Adjacent self-loop: rotate so that `M₁.alpha (v, 0) = (v, 1)`.
        let k : Fin 4 := if diff = 1 then -i₀ else -(i₀ + 3)
        apply from_rot k
        let M₁ := rotateMap4 M v k
        change faceCount4 M₁ ≤ n + 1 + 2 * compCount4 M₁ ∧
          (faceCount4 M₁ = n + 1 + 2 * compCount4 M₁ → IsCheckerboard4 M₁)
        have h01 : M₁.alpha (v, 0) = (v, 1) := by
          rcases hadj with h1 | h3
          · have hk : k = -i₀ := if_pos h1
            have hidx : (M.alpha (v, i₀)).2 = i₀ + 1 := by
              have := eq_add_of_sub_eq h1; simpa [add_comm] using this
            have hma : M.alpha (v, i₀) = (v, i₀ + 1) := hpair.trans (Prod.ext rfl hidx)
            simp only [M₁, rotateMap4, Equiv.permCongr_apply]
            rw [hk]
            have hsymm : (rotEquiv v (-i₀)).symm (v, 0) = (v, i₀) := by simp [rotEquiv]
            rw [hsymm, hma]
            simp [rotEquiv]
          · have h1 : diff ≠ 1 := by rw [h3]; decide
            have hk : k = -(i₀ + 3) := if_neg h1
            have hidx : (M.alpha (v, i₀)).2 = i₀ + 3 := by
              have := eq_add_of_sub_eq h3; simpa [add_comm] using this
            have hrev : M.alpha (v, i₀ + 3) = (v, i₀) := by
              rw [← hidx, ← hpair, M.invol]
            simp only [M₁, rotateMap4, Equiv.permCongr_apply]
            rw [hk]
            have hsymm : (rotEquiv v (-(i₀ + 3))).symm (v, 0) = (v, i₀ + 3) := by
              simp [rotEquiv]
            rw [hsymm, hrev]
            simp only [rotEquiv, Equiv.coe_fn_mk, ite_true]
            refine Prod.ext rfl ?_
            have : -(3 : Fin 4) = 1 := by decide
            ring_nf; simp [this]
        have h10 : M₁.alpha (v, 1) = (v, 0) := by rw [← h01, M₁.invol]
        by_cases h23 : M₁.alpha (v, 2) = (v, 3)
        · -- Subcase B1: isolated figure-eight component `{v} × Fin 4` (`F = F' + 3, C = C' + 1`).
          have h32 : M₁.alpha (v, 3) = (v, 2) := by rw [← h23, M₁.invol]
          have hclosed : ∀ d : V' × Fin 4, (M₁.alpha (embD v d)).1 ≠ v := by
            intro d h
            rcases hpair' : M₁.alpha (embD v d) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hpair').symm
            subst w
            have hinv := congr_arg M₁.alpha hpair'
            rw [M₁.invol] at hinv
            have hbad : (embD v d).1 = v := by
              rw [hinv]
              rcases fin4_cases idx with rfl | rfl | rfl | rfl <;> simp [h01, h10, h23, h32]
            exact d.1.2 hbad
          let α' : Equiv.Perm (V' × Fin 4) :=
            { toFun := fun d => (⟨(M₁.alpha (embD v d)).1, hclosed d⟩, (M₁.alpha (embD v d)).2)
              invFun := fun d => (⟨(M₁.alpha (embD v d)).1, hclosed d⟩, (M₁.alpha (embD v d)).2)
              left_inv := fun d => by apply embD_inj v; exact M₁.invol (embD v d)
              right_inv := fun d => by apply embD_inj v; exact M₁.invol (embD v d) }
          let M' : Map4 V' :=
            { alpha := α'
              invol := fun d => by apply embD_inj v; exact M₁.invol (embD v d)
              no_fixed := fun d h => M₁.no_fixed (embD v d) (congr_arg (embD v) h) }
          have hphi_emb : ∀ d : V' × Fin 4, phi4 M₁ (embD v d) = embD v (phi4 M' d) := by
            intro d; simp [phi4, M', α', embD, rho4]
          have hphi_0 : phi4 M₁ (v, 0) = (v, 0) := by simp [phi4, h01, rho4]
          have hphi_2 : phi4 M₁ (v, 2) = (v, 2) := by simp [phi4, h23, rho4]
          have hphi_1 : phi4 M₁ (v, 1) = (v, 3) := by simp [phi4, h10, rho4]; decide
          have hphi_3 : phi4 M₁ (v, 3) = (v, 1) := by simp [phi4, h32, rho4]
          -- Compute `faceCount4 M₁ = faceCount4 M' + 3` and `compCount4 M₁ = compCount4 M' + 1`.
          have hsame_v_phi : ∀ x y, SameOrb (phi4 M₁) x y → (x.1 = v ↔ y.1 = v) := by
            intro x y h
            induction h with
            | rel a b hab =>
              subst hab
              rcases a with ⟨w, i⟩
              by_cases ha : w = v
              · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                  simp [hphi_0, hphi_1, hphi_2, hphi_3]
              · have he := hphi_emb (⟨w, ha⟩, i)
                dsimp [embD] at he
                rw [he]
                exact iff_of_false ha (phi4 M' (⟨w, ha⟩, i)).1.2
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have hsame_emb_phi : ∀ x y : V' × Fin 4,
              SameOrb (phi4 M₁) (embD v x) (embD v y) ↔ SameOrb (phi4 M') x y := by
            intro x y
            rw [sameOrb_iff_pow, sameOrb_iff_pow]
            have hpow : ∀ k, (phi4 M₁ ^ k) (embD v x) = embD v ((phi4 M' ^ k) x) := by
              intro k; induction k with
              | zero => rfl
              | succ k ihk => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
                  Equiv.Perm.mul_apply, ihk, hphi_emb]
            constructor
            · rintro ⟨k, hk⟩; exact ⟨k, embD_inj v ((hpow k).symm.trans hk)⟩
            · rintro ⟨k, hk⟩; exact ⟨k, (hpow k).trans (congr_arg (embD v) hk)⟩
          have hf_eq : faceCount4 M₁ = faceCount4 M' + 3 := by
            unfold faceCount4 cycleCount
            let S3 := Quotient (permSetoid (phi4 M')) ⊕ Fin 3
            have heqv : Quotient (permSetoid (phi4 M₁)) ≃ S3 :=
              { toFun := Quotient.lift (fun z =>
                  if h : z.1 = v then
                    Sum.inr (match z.2 with | 0 => 0 | 2 => 1 | _ => 2)
                  else Sum.inl (Quotient.mk (permSetoid (phi4 M')) (⟨z.1, h⟩, z.2))) (by
                  intro a b hab
                  have hviff := hsame_v_phi a b hab
                  by_cases ha : a.1 = v
                  · have hb : b.1 = v := hviff.mp ha
                    simp only [dif_pos ha, dif_pos hb]
                    apply congr_arg Sum.inr
                    rcases (sameOrb_iff_pow (phi4 M₁) a b).mp hab with ⟨k, rfl⟩
                    have ha' : a = (v, a.2) := Prod.ext ha rfl
                    rw [ha']
                    clear ha hb hab hviff
                    induction k with
                    | zero => rfl
                    | succ k ihk =>
                      rw [pow_succ', Equiv.Perm.mul_apply]
                      have hstep : ∀ i : Fin 4,
                          (match (phi4 M₁ (v, i)).2 with | 0 => (0 : Fin 3) | 2 => 1 | _ => 2) =
                          (match i with | 0 => 0 | 2 => 1 | _ => 2) := by
                        intro i; fin_cases i <;> simp [hphi_0, hphi_1, hphi_2, hphi_3]
                      have hfst : ((phi4 M₁ ^ k) (v, a.2)).1 = v :=
                        (hsame_v_phi (v, a.2) _ ((sameOrb_iff_pow _ _ _).mpr ⟨k, rfl⟩)).mp rfl
                      have hpairk : (phi4 M₁ ^ k) (v, a.2) = (v, ((phi4 M₁ ^ k) (v, a.2)).2) :=
                        Prod.ext hfst rfl
                      rw [hpairk, hstep]
                      exact ihk
                  · have hb : b.1 ≠ v := mt hviff.mpr ha
                    simp only [dif_neg ha, dif_neg hb]
                    exact congr_arg Sum.inl (Quotient.sound ((hsame_emb_phi _ _).mp hab)))
                invFun := fun s =>
                  match s with
                  | Sum.inl q =>
                    Quotient.lift (fun d => Quotient.mk (permSetoid (phi4 M₁)) (embD v d))
                      (fun x y h => Quotient.sound ((hsame_emb_phi x y).mpr h)) q
                  | Sum.inr r =>
                    match r with
                    | 0 => Quotient.mk (permSetoid (phi4 M₁)) (v, 0)
                    | 1 => Quotient.mk (permSetoid (phi4 M₁)) (v, 2)
                    | 2 => Quotient.mk (permSetoid (phi4 M₁)) (v, 1)
                left_inv := fun q => by
                  induction q using Quotient.ind with
                  | _ z =>
                    rcases z with ⟨w, i⟩
                    dsimp
                    by_cases h : w = v
                    · subst w; rw [dif_pos rfl]
                      rcases fin4_cases i with rfl | rfl | rfl | rfl
                      · rfl
                      · rfl
                      · rfl
                      · exact Quotient.sound (Relation.EqvGen.rel _ _ hphi_1)
                    · rw [dif_neg h]; rfl
                right_inv := fun s => by
                  cases s with
                  | inl q =>
                    induction q using Quotient.ind with
                    | _ d =>
                      rcases d with ⟨⟨w, hw⟩, i⟩
                      simp only [Quotient.lift_mk, embD, dif_neg hw]
                  | inr r => fin_cases r <;> simp [Quotient.lift_mk] }
            rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sum,
              Fintype.card_fin, ← Nat.card_eq_fintype_card]
          have hsame_v_comp : ∀ x y, SameComp4 M₁ x y → (x.1 = v ↔ y.1 = v) := by
            intro x y h
            induction h with
            | rel a b hab =>
              rcases hab with rfl | rfl
              · simp [rho4]
              · rcases a with ⟨w, i⟩
                by_cases ha : w = v
                · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                    simp [h01, h10, h23, h32]
                · exact iff_of_false ha (hclosed (⟨w, ha⟩, i))
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have hsame_emb_comp : ∀ x y : V' × Fin 4,
              SameComp4 M₁ (embD v x) (embD v y) ↔ SameComp4 M' x y := by
            intro x y
            constructor
            · intro h
              have haux : ∀ a b, SameComp4 M₁ a b →
                  ∀ (ha : a.1 ≠ v) (hb : b.1 ≠ v),
                  SameComp4 M' (⟨a.1, ha⟩, a.2) (⟨b.1, hb⟩, b.2) := by
                intro a b hab
                induction hab with
                | rel u w huw =>
                  intro hu hw
                  rcases huw with rfl | rfl
                  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                  · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                | refl _ => intro _ _; exact Relation.EqvGen.refl _
                | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
                | trans u w z huw _ ih1 ih2 =>
                  intro hu hz
                  have hw : w.1 ≠ v := mt (hsame_v_comp u w huw).mpr hu
                  exact Relation.EqvGen.trans _ _ _ (ih1 hu hw) (ih2 hw hz)
              exact haux _ _ h x.1.2 y.1.2
            · intro h
              induction h with
              | rel u w huw =>
                rcases huw with rfl | rfl
                · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have hc_eq : compCount4 M₁ = compCount4 M' + 1 := by
            unfold compCount4
            have heqv : Quotient (connSetoid4 M₁) ≃ Option (Quotient (connSetoid4 M')) :=
              { toFun := Quotient.lift (fun z =>
                  if h : z.1 = v then none
                  else some (Quotient.mk (connSetoid4 M') (⟨z.1, h⟩, z.2))) (by
                  intro a b hab
                  have hv := hsame_v_comp a b hab
                  by_cases ha : a.1 = v
                  · simp [dif_pos ha, dif_pos (hv.mp ha)]
                  · simp only [dif_neg ha, dif_neg (mt hv.mpr ha)]
                    exact congr_arg some (Quotient.sound ((hsame_emb_comp _ _).mp hab)))
                invFun := fun o =>
                  match o with
                  | none => Quotient.mk (connSetoid4 M₁) (v, 0)
                  | some q => Quotient.lift (fun d => Quotient.mk (connSetoid4 M₁) (embD v d))
                      (fun x y h => Quotient.sound ((hsame_emb_comp x y).mpr h)) q
                left_inv := fun q => by
                  induction q using Quotient.ind with
                  | _ z =>
                    rcases z with ⟨w, i⟩
                    dsimp
                    by_cases h : w = v
                    · subst w; rw [dif_pos rfl]
                      exact Quotient.sound (sameComp4_vertex M₁ v 0 i)
                    · rw [dif_neg h]; rfl
                right_inv := fun o => by
                  cases o with
                  | none => simp
                  | some q =>
                    induction q using Quotient.ind with
                    | _ d =>
                      rcases d with ⟨⟨w, hw⟩, i⟩
                      simp only [Quotient.lift_mk, embD, dif_neg hw] }
            rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option,
              ← Nat.card_eq_fintype_card]
          rcases ih V' M' hcard' with ⟨hle', hcb'⟩
          refine ⟨by omega, fun heq => ?_⟩
          rcases hcb' (by omega) with ⟨col', hphi', halpha'⟩
          let col (z : V × Fin 4) : Bool :=
            if h : z.1 = v then
              match z.2 with | 0 => true | 2 => true | _ => false
            else col' (⟨z.1, h⟩, z.2)
          have hcol_emb : ∀ d : V' × Fin 4, col (embD v d) = col' d := fun d => dif_neg d.1.2
          refine ⟨col, ?_, ?_⟩
          · rintro ⟨w, i⟩
            by_cases h : w = v
            · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                simp [col, hphi_0, hphi_1, hphi_2, hphi_3]
            · let d : V' × Fin 4 := (⟨w, h⟩, i)
              change col (phi4 M₁ (embD v d)) = col (embD v d)
              rw [hphi_emb d, hcol_emb, hcol_emb]
              exact hphi' d
          · rintro ⟨w, i⟩
            by_cases h : w = v
            · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                simp [col, h01, h10, h23, h32]
            · let d : V' × Fin 4 := (⟨w, h⟩, i)
              change col (M₁.alpha (embD v d)) = !col (embD v d)
              have hma : M₁.alpha (embD v d) = embD v (M'.alpha d) := rfl
              rw [hma, hcol_emb, hcol_emb]
              exact halpha' d
        · -- Subcase B2: `M₁.alpha (v, 0) = (v, 1)`, and `a₂, a₃ ∈ D'`.
          have ha2_ne : (M₁.alpha (v, 2)).1 ≠ v := by
            intro h
            rcases hp : M₁.alpha (v, 2) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            rcases fin4_cases idx with rfl | rfl | rfl | rfl
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h01] at this
              exact (by decide : (2 : Fin 4) ≠ 1) (congr_arg Prod.snd this)
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h10] at this
              exact (by decide : (2 : Fin 4) ≠ 0) (congr_arg Prod.snd this)
            · exact M₁.no_fixed (v, 2) hp
            · exact h23 hp
          have ha3_ne : (M₁.alpha (v, 3)).1 ≠ v := by
            intro h
            rcases hp : M₁.alpha (v, 3) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            rcases fin4_cases idx with rfl | rfl | rfl | rfl
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h01] at this
              exact (by decide : (3 : Fin 4) ≠ 1) (congr_arg Prod.snd this)
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h10] at this
              exact (by decide : (3 : Fin 4) ≠ 0) (congr_arg Prod.snd this)
            · have := congr_arg M₁.alpha hp; rw [M₁.invol] at this; exact h23 this.symm
            · exact M₁.no_fixed (v, 3) hp
          let a₂ : V' × Fin 4 := (⟨(M₁.alpha (v, 2)).1, ha2_ne⟩, (M₁.alpha (v, 2)).2)
          let a₃ : V' × Fin 4 := (⟨(M₁.alpha (v, 3)).1, ha3_ne⟩, (M₁.alpha (v, 3)).2)
          have ha2_eq : M₁.alpha (v, 2) = embD v a₂ := rfl
          have ha3_eq : M₁.alpha (v, 3) = embD v a₃ := rfl
          have ha2_inv : M₁.alpha (embD v a₂) = (v, 2) := by rw [← ha2_eq, M₁.invol]
          have ha3_inv : M₁.alpha (embD v a₃) = (v, 3) := by rw [← ha3_eq, M₁.invol]
          have ha23_ne : a₂ ≠ a₃ := fun h => by
            have := congr_arg (fun d => M₁.alpha (embD v d)) h
            rw [ha2_inv, ha3_inv] at this
            exact (by decide : (2 : Fin 4) ≠ 3) (congr_arg Prod.snd this)
          have hother : ∀ d : V' × Fin 4, d ≠ a₂ → d ≠ a₃ → (M₁.alpha (embD v d)).1 ≠ v := by
            intro d hd2 hd3 h
            rcases hp : M₁.alpha (embD v d) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            have hinv := congr_arg M₁.alpha hp; rw [M₁.invol] at hinv
            rcases fin4_cases idx with rfl | rfl | rfl | rfl
            · rw [h01] at hinv; exact embD_ne v d 1 hinv
            · rw [h10] at hinv; exact embD_ne v d 0 hinv
            · rw [ha2_eq] at hinv; exact hd2 (embD_inj v hinv)
            · rw [ha3_eq] at hinv; exact hd3 (embD_inj v hinv)
          let α'Fun (d : V' × Fin 4) : V' × Fin 4 :=
            if h2 : d = a₂ then a₃
            else if h3 : d = a₃ then a₂
            else (⟨(M₁.alpha (embD v d)).1, hother d h2 h3⟩, (M₁.alpha (embD v d)).2)
          have hα'_invol : Function.Involutive α'Fun := by
            intro d
            by_cases hd2 : d = a₂
            · subst hd2; simp [α'Fun, ha23_ne.symm]
            · by_cases hd3 : d = a₃
              · subst hd3; simp [α'Fun]
              · have h1 : α'Fun d = (⟨(M₁.alpha (embD v d)).1, hother d hd2 hd3⟩,
                    (M₁.alpha (embD v d)).2) := by simp [α'Fun, hd2, hd3]
                have hne2 : α'Fun d ≠ a₂ := fun h => by
                  have := congr_arg (fun x => M₁.alpha (embD v x)) h
                  rw [h1, ha2_inv] at this
                  dsimp [embD] at this; rw [M₁.invol] at this
                  exact embD_ne v d 2 this
                have hne3 : α'Fun d ≠ a₃ := fun h => by
                  have := congr_arg (fun x => M₁.alpha (embD v x)) h
                  rw [h1, ha3_inv] at this
                  dsimp [embD] at this; rw [M₁.invol] at this
                  exact embD_ne v d 3 this
                have houter : α'Fun (α'Fun d) =
                    (⟨(M₁.alpha (embD v (α'Fun d))).1, hother (α'Fun d) hne2 hne3⟩,
                     (M₁.alpha (embD v (α'Fun d))).2) := by simp [α'Fun, hne2, hne3]
                have hs1 : embD v (α'Fun d) = M₁.alpha (embD v d) := by rw [h1]; rfl
                have hs2 : embD v (α'Fun (α'Fun d)) = M₁.alpha (embD v (α'Fun d)) := by
                  rw [houter]; rfl
                apply embD_inj v
                rw [hs2, hs1]
                exact M₁.invol (embD v d)
          let M' : Map4 V' :=
            { alpha := hα'_invol.toPerm α'Fun
              invol := hα'_invol
              no_fixed := fun d h => by
                change α'Fun d = d at h
                by_cases hd2 : d = a₂
                · subst hd2; simp [α'Fun] at h; exact ha23_ne h.symm
                · by_cases hd3 : d = a₃
                  · subst hd3; simp [α'Fun, ha23_ne.symm] at h; exact ha23_ne h
                  · apply M₁.no_fixed (embD v d)
                    have := congr_arg (embD v) h
                    simpa [α'Fun, hd2, hd3, embD] using this }
          have hphi_0 : phi4 M₁ (v, 0) = (v, 0) := by simp [phi4, h01, rho4]
          have hphi_1 : phi4 M₁ (v, 1) = (v, 3) := by simp [phi4, h10, rho4]; decide
          have hphi_2 : phi4 M₁ (v, 2) = embD v ((rho4 V')⁻¹ a₂) := by
            change (rho4 V)⁻¹ (M₁.alpha (v, 2)) = _; rw [ha2_eq]; rfl
          have hphi_3 : phi4 M₁ (v, 3) = embD v ((rho4 V')⁻¹ a₃) := by
            change (rho4 V)⁻¹ (M₁.alpha (v, 3)) = _; rw [ha3_eq]; rfl
          have hphi_a2 : phi4 M₁ (embD v a₂) = (v, 1) := by simp [phi4, ha2_inv, rho4]
          have hphi_a3 : phi4 M₁ (embD v a₃) = (v, 2) := by simp [phi4, ha3_inv, rho4]
          have hphi'_a2 : phi4 M' a₂ = (rho4 V')⁻¹ a₃ := by
            simp [phi4, M', α'Fun]
          have hphi'_a3 : phi4 M' a₃ = (rho4 V')⁻¹ a₂ := by
            simp [phi4, M', α'Fun, ha23_ne.symm]
          have hphi_other : ∀ d, d ≠ a₂ → d ≠ a₃ → phi4 M₁ (embD v d) = embD v (phi4 M' d) := by
            intro d hd2 hd3
            simp [phi4, M', α'Fun, hd2, hd3, embD, rho4]
          have hf_eq : faceCount4 M₁ = faceCount4 M' + 1 := by
            apply cycleCount_skip_one_fixed v (phi4 M₁) (phi4 M') hphi_0
            · intro d
              by_cases hd2 : d = a₂
              · subst hd2
                have h1 : SameOrb (phi4 M₁) (embD v a₂) (v, 1) :=
                  Relation.EqvGen.rel _ _ hphi_a2
                have h2 : SameOrb (phi4 M₁) (v, 1) (v, 3) := Relation.EqvGen.rel _ _ hphi_1
                have h3 : SameOrb (phi4 M₁) (v, 3) (embD v (phi4 M' a₂)) := by
                  rw [hphi'_a2]; exact Relation.EqvGen.rel _ _ hphi_3
                exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
              · by_cases hd3 : d = a₃
                · subst hd3
                  have h1 : SameOrb (phi4 M₁) (embD v a₃) (v, 2) :=
                    Relation.EqvGen.rel _ _ hphi_a3
                  have h2 : SameOrb (phi4 M₁) (v, 2) (embD v (phi4 M' a₃)) := by
                    rw [hphi'_a3]; exact Relation.EqvGen.rel _ _ hphi_2
                  exact Relation.EqvGen.trans _ _ _ h1 h2
                · exact Relation.EqvGen.rel _ _ (hphi_other d hd2 hd3)
            · intro d hne
              by_cases hd2 : d = a₂
              · subst hd2; rw [hphi_a2] at hne; exact (hne rfl).elim
              · by_cases hd3 : d = a₃
                · subst hd3; rw [hphi_a3] at hne; exact (hne rfl).elim
                · exact hphi_other d hd2 hd3
            · intro d i hdi
              by_cases hd2 : d = a₂
              · subst hd2; rw [hphi_a2] at hdi
                have hi : i = 1 := (congr_arg Prod.snd hdi).symm; subst hi
                exact ⟨phi4 M' a₂, Relation.EqvGen.rel _ _ rfl,
                  Or.inr ⟨3, hphi_1, by rw [hphi'_a2]; exact hphi_3⟩⟩
              · by_cases hd3 : d = a₃
                · subst hd3; rw [hphi_a3] at hdi
                  have hi : i = 2 := (congr_arg Prod.snd hdi).symm; subst hi
                  exact ⟨phi4 M' a₃, Relation.EqvGen.rel _ _ rfl,
                    Or.inl (by rw [hphi'_a3]; exact hphi_2)⟩
                · rw [hphi_other d hd2 hd3] at hdi
                  exact (embD_ne v _ i hdi).elim
            · intro i hi0
              fin_cases i
              · exact (hi0 rfl).elim
              · exact ⟨(rho4 V')⁻¹ a₃, Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel _ _ hphi_1) (Relation.EqvGen.rel _ _ hphi_3)⟩
              · exact ⟨(rho4 V')⁻¹ a₂, Relation.EqvGen.rel _ _ hphi_2⟩
              · exact ⟨(rho4 V')⁻¹ a₃, Relation.EqvGen.rel _ _ hphi_3⟩
          have hc_eq : compCount4 M' = compCount4 M₁ := by
            apply compCount4_same_of_equiv v M₁ M'
            · exact ⟨a₂, Relation.EqvGen.trans _ _ _ (sameComp4_vertex M₁ v 0 2)
                (Relation.EqvGen.rel _ _ (Or.inr ha2_eq))⟩
            · intro x y
              constructor
              · intro h
                induction h with
                | rel u w huw =>
                  rcases huw with rfl | rfl
                  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                  · change SameComp4 M₁ (embD v u) (embD v (α'Fun u))
                    by_cases hu2 : u = a₂
                    · subst hu2; simp only [α'Fun, dif_pos rfl]
                      exact Relation.EqvGen.trans _ _ _
                        (Relation.EqvGen.rel _ _ (Or.inr ha2_inv))
                        (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M₁ v 2 3)
                          (Relation.EqvGen.rel _ _ (Or.inr ha3_eq)))
                    · by_cases hu3 : u = a₃
                      · subst hu3; simp only [α'Fun, dif_neg ha23_ne.symm]
                        exact Relation.EqvGen.trans _ _ _
                          (Relation.EqvGen.rel _ _ (Or.inr ha3_inv))
                          (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M₁ v 3 2)
                            (Relation.EqvGen.rel _ _ (Or.inr ha2_eq)))
                      · exact Relation.EqvGen.rel _ _ (Or.inr (by simp [α'Fun, hu2, hu3, embD]))
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
              · intro h
                let proj (z : V × Fin 4) : V' × Fin 4 :=
                  if hz : z.1 = v then a₂ else (⟨z.1, hz⟩, z.2)
                have hproj_emb : ∀ d : V' × Fin 4, proj (embD v d) = d := fun d => dif_neg d.1.2
                have hproj_v : ∀ i : Fin 4, proj (v, i) = a₂ := fun _ => dif_pos rfl
                have hproj : ∀ z₁ z₂, SameComp4 M₁ z₁ z₂ → SameComp4 M' (proj z₁) (proj z₂) := by
                  intro z₁ z₂ h12
                  induction h12 with
                  | rel u w huw =>
                    rcases huw with rfl | rfl
                    · rcases u with ⟨u1, u2⟩
                      have hrho_u : rho4 V (u1, u2) = (u1, u2 + 1) := rfl
                      rw [hrho_u]
                      by_cases hu : u1 = v
                      · subst u1; rw [hproj_v, hproj_v]; exact Relation.EqvGen.refl _
                      · simp only [proj, dif_neg hu]
                        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                    · rcases u with ⟨u1, u2⟩
                      by_cases hu : u1 = v
                      · subst u1; rw [hproj_v]
                        rcases fin4_cases u2 with rfl | rfl | rfl | rfl
                        · rw [h01, hproj_v]; exact Relation.EqvGen.refl _
                        · rw [h10, hproj_v]; exact Relation.EqvGen.refl _
                        · rw [ha2_eq, hproj_emb]; exact Relation.EqvGen.refl _
                        · rw [ha3_eq, hproj_emb]
                          exact Relation.EqvGen.rel _ _ (Or.inr (by simp [M', α'Fun]))
                      · let u' : V' × Fin 4 := (⟨u1, hu⟩, u2)
                        change SameComp4 M' (proj (embD v u')) (proj (M₁.alpha (embD v u')))
                        rw [hproj_emb]
                        by_cases hu2 : u' = a₂
                        · have hma : M₁.alpha (embD v u') = (v, 2) := by rw [hu2]; exact ha2_inv
                          rw [hma, hproj_v, hu2]; exact Relation.EqvGen.refl _
                        · by_cases hu3 : u' = a₃
                          · have hma : M₁.alpha (embD v u') = (v, 3) := by rw [hu3]; exact ha3_inv
                            rw [hma, hproj_v, hu3]
                            exact Relation.EqvGen.rel _ _
                              (Or.inr (by simp [M', α'Fun, ha23_ne.symm]))
                          · have hne := hother u' hu2 hu3
                            have hma : proj (M₁.alpha (embD v u')) = M'.alpha u' := by
                              simp [proj, hne, M', α'Fun, hu2, hu3]
                            rw [hma]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                  | refl _ => exact Relation.EqvGen.refl _
                  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
                simpa [hproj_emb] using hproj _ _ h
          rcases ih V' M' hcard' with ⟨hle', hcb'⟩
          refine ⟨by omega, fun heq => ?_⟩
          rcases hcb' (by omega) with ⟨col', hphi', halpha'⟩
          have hcol23 : col' a₃ = !col' a₂ := by
            have := halpha' a₂; simpa [M', α'Fun] using this
          let col (z : V × Fin 4) : Bool :=
            if h : z.1 = v then
              match z.2 with | 0 => !col' a₂ | 1 => col' a₂ | 2 => col' a₃ | 3 => col' a₂
            else col' (⟨z.1, h⟩, z.2)
          have hcol_emb : ∀ d : V' × Fin 4, col (embD v d) = col' d := fun d => dif_neg d.1.2
          refine ⟨col, ?_, ?_⟩
          · rintro ⟨w, i⟩
            by_cases h : w = v
            · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl
              · rw [hphi_0]
              · rw [hphi_1]; simp [col]
              · rw [hphi_2, hcol_emb]
                have := hphi' a₃; rw [hphi'_a3] at this; simpa [col] using this
              · rw [hphi_3, hcol_emb]
                have := hphi' a₂; rw [hphi'_a2] at this; simpa [col] using this
            · let d : V' × Fin 4 := (⟨w, h⟩, i)
              change col (phi4 M₁ (embD v d)) = col (embD v d)
              rw [hcol_emb]
              by_cases hd2 : d = a₂
              · have hp : phi4 M₁ (embD v d) = (v, 1) := by rw [hd2]; exact hphi_a2
                rw [hp, hd2]; simp [col]
              · by_cases hd3 : d = a₃
                · have hp : phi4 M₁ (embD v d) = (v, 2) := by rw [hd3]; exact hphi_a3
                  rw [hp, hd3]; simp [col]
                · rw [hphi_other d hd2 hd3, hcol_emb]; exact hphi' d
          · rintro ⟨w, i⟩
            by_cases h : w = v
            · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl
              · rw [h01]; simp [col]
              · rw [h10]; simp [col]
              · rw [ha2_eq, hcol_emb]; simp [col, hcol23]
              · rw [ha3_eq, hcol_emb]; simp [col, hcol23]
            · let d : V' × Fin 4 := (⟨w, h⟩, i)
              change col (M₁.alpha (embD v d)) = !col (embD v d)
              rw [hcol_emb]
              by_cases hd2 : d = a₂
              · have ha : M₁.alpha (embD v d) = (v, 2) := by rw [hd2]; exact ha2_inv
                rw [ha, hd2]; simp [col, hcol23]
              · by_cases hd3 : d = a₃
                · have ha : M₁.alpha (embD v d) = (v, 3) := by rw [hd3]; exact ha3_inv
                  rw [ha, hd3]; simp [col, hcol23]
                · have hne := hother d hd2 hd3
                  have ha : M₁.alpha (embD v d) = embD v (M'.alpha d) := by
                    simp [M', α'Fun, hd2, hd3, embD]
                  rw [ha, hcol_emb]; exact halpha' d
      · -- Opposite self-loop (`diff = 2`): rotate so that `M₁.alpha (v, 0) = (v, 2)`.
        have hdiff2 : diff = 2 := by
          rcases fin4_cases diff with h | h | h | h
          · exact (hdiff_ne h).elim
          · exact (hadj (Or.inl h)).elim
          · exact h
          · exact (hadj (Or.inr h)).elim
        apply from_rot (-i₀)
        let M₁ := rotateMap4 M v (-i₀)
        change faceCount4 M₁ ≤ n + 1 + 2 * compCount4 M₁ ∧
          (faceCount4 M₁ = n + 1 + 2 * compCount4 M₁ → IsCheckerboard4 M₁)
        have h02 : M₁.alpha (v, 0) = (v, 2) := by
          have hidx : (M.alpha (v, i₀)).2 = i₀ + 2 := by
            have := eq_add_of_sub_eq hdiff2; simpa [add_comm] using this
          have hma : M.alpha (v, i₀) = (v, i₀ + 2) := hpair.trans (Prod.ext rfl hidx)
          simp only [M₁, rotateMap4, Equiv.permCongr_apply]
          have hsymm : (rotEquiv v (-i₀)).symm (v, 0) = (v, i₀) := by simp [rotEquiv]
          rw [hsymm, hma]
          simp [rotEquiv]
        have h20 : M₁.alpha (v, 2) = (v, 0) := by rw [← h02, M₁.invol]
        by_cases h13 : M₁.alpha (v, 1) = (v, 3)
        · -- Subcase C1: isolated non-planar 1-vertex component (`F = F' + 1, C = C' + 1`).
          have h31 : M₁.alpha (v, 3) = (v, 1) := by rw [← h13, M₁.invol]
          have hclosed : ∀ d : V' × Fin 4, (M₁.alpha (embD v d)).1 ≠ v := by
            intro d h
            rcases hp : M₁.alpha (embD v d) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            have hinv := congr_arg M₁.alpha hp; rw [M₁.invol] at hinv
            have hbad : (embD v d).1 = v := by
              rw [hinv]; rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
                simp [h02, h20, h13, h31]
            exact d.1.2 hbad
          let α' : Equiv.Perm (V' × Fin 4) :=
            { toFun := fun d => (⟨(M₁.alpha (embD v d)).1, hclosed d⟩, (M₁.alpha (embD v d)).2)
              invFun := fun d => (⟨(M₁.alpha (embD v d)).1, hclosed d⟩, (M₁.alpha (embD v d)).2)
              left_inv := fun d => by apply embD_inj v; exact M₁.invol (embD v d)
              right_inv := fun d => by apply embD_inj v; exact M₁.invol (embD v d) }
          let M' : Map4 V' :=
            { alpha := α'
              invol := fun d => by apply embD_inj v; exact M₁.invol (embD v d)
              no_fixed := fun d h => M₁.no_fixed (embD v d) (congr_arg (embD v) h) }
          have hphi_emb : ∀ d : V' × Fin 4, phi4 M₁ (embD v d) = embD v (phi4 M' d) := by
            intro d; simp [phi4, M', α', embD, rho4]
          have hphi_0 : phi4 M₁ (v, 0) = (v, 1) := by simp [phi4, h02, rho4]
          have hphi_1 : phi4 M₁ (v, 1) = (v, 2) := by simp [phi4, h13, rho4]
          have hphi_2 : phi4 M₁ (v, 2) = (v, 3) := by simp [phi4, h20, rho4]; decide
          have hphi_3 : phi4 M₁ (v, 3) = (v, 0) := by simp [phi4, h31, rho4]
          have hsame_v_phi : ∀ x y, SameOrb (phi4 M₁) x y → (x.1 = v ↔ y.1 = v) := by
            intro x y h
            induction h with
            | rel a b hab =>
              subst hab
              rcases a with ⟨w, i⟩
              by_cases ha : w = v
              · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                  simp [hphi_0, hphi_1, hphi_2, hphi_3]
              · have he := hphi_emb (⟨w, ha⟩, i); dsimp [embD] at he
                rw [he]; exact iff_of_false ha (phi4 M' (⟨w, ha⟩, i)).1.2
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have hsame_emb_phi : ∀ x y : V' × Fin 4,
              SameOrb (phi4 M₁) (embD v x) (embD v y) ↔ SameOrb (phi4 M') x y := by
            intro x y; rw [sameOrb_iff_pow, sameOrb_iff_pow]
            have hpow : ∀ k, (phi4 M₁ ^ k) (embD v x) = embD v ((phi4 M' ^ k) x) := by
              intro k; induction k with
              | zero => rfl
              | succ k ihk => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
                  Equiv.Perm.mul_apply, ihk, hphi_emb]
            exact ⟨fun ⟨k, hk⟩ => ⟨k, embD_inj v ((hpow k).symm.trans hk)⟩,
              fun ⟨k, hk⟩ => ⟨k, (hpow k).trans (congr_arg (embD v) hk)⟩⟩
          have hf_eq : faceCount4 M₁ = faceCount4 M' + 1 := by
            unfold faceCount4 cycleCount
            have heqv :
                Quotient (permSetoid (phi4 M₁)) ≃ Option (Quotient (permSetoid (phi4 M'))) :=
              { toFun := Quotient.lift (fun z =>
                  if h : z.1 = v then none
                  else some (Quotient.mk (permSetoid (phi4 M')) (⟨z.1, h⟩, z.2))) (by
                  intro a b hab
                  have hv := hsame_v_phi a b hab
                  by_cases ha : a.1 = v
                  · simp [dif_pos ha, dif_pos (hv.mp ha)]
                  · simp only [dif_neg ha, dif_neg (mt hv.mpr ha)]
                    exact congr_arg some (Quotient.sound ((hsame_emb_phi _ _).mp hab)))
                invFun := fun o =>
                  match o with
                  | none => Quotient.mk (permSetoid (phi4 M₁)) (v, 0)
                  | some q => Quotient.lift (fun d => Quotient.mk (permSetoid (phi4 M₁)) (embD v d))
                      (fun x y h => Quotient.sound ((hsame_emb_phi x y).mpr h)) q
                left_inv := fun q => by
                  induction q using Quotient.ind with
                  | _ z =>
                    rcases z with ⟨w, i⟩
                    dsimp
                    by_cases h : w = v
                    · subst w; rw [dif_pos rfl]; apply Quotient.sound
                      rcases fin4_cases i with rfl | rfl | rfl | rfl
                      · exact Relation.EqvGen.refl _
                      · exact Relation.EqvGen.rel _ _ hphi_0
                      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_0)
                          (Relation.EqvGen.rel _ _ hphi_1)
                      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hphi_3)
                    · rw [dif_neg h]; rfl
                right_inv := fun o => by
                  cases o with
                  | none => simp
                  | some q =>
                    induction q using Quotient.ind with
                    | _ d =>
                      rcases d with ⟨⟨w, hw⟩, i⟩
                      simp only [Quotient.lift_mk, embD, dif_neg hw] }
            rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option,
              ← Nat.card_eq_fintype_card]
          have hsame_v_comp : ∀ x y, SameComp4 M₁ x y → (x.1 = v ↔ y.1 = v) := by
            intro x y h
            induction h with
            | rel a b hab =>
              rcases hab with rfl | rfl
              · simp [rho4]
              · rcases a with ⟨w, i⟩
                by_cases ha : w = v
                · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
                    simp [h02, h20, h13, h31]
                · exact iff_of_false ha (hclosed (⟨w, ha⟩, i))
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have hsame_emb_comp : ∀ x y : V' × Fin 4,
              SameComp4 M₁ (embD v x) (embD v y) ↔ SameComp4 M' x y := by
            intro x y
            constructor
            · intro h
              have haux : ∀ a b, SameComp4 M₁ a b →
                  ∀ (ha : a.1 ≠ v) (hb : b.1 ≠ v),
                  SameComp4 M' (⟨a.1, ha⟩, a.2) (⟨b.1, hb⟩, b.2) := by
                intro a b hab
                induction hab with
                | rel u w huw =>
                  intro hu hw
                  rcases huw with rfl | rfl
                  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                  · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                | refl _ => intro _ _; exact Relation.EqvGen.refl _
                | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
                | trans u w z huw _ ih1 ih2 =>
                  intro hu hz
                  have hw : w.1 ≠ v := mt (hsame_v_comp u w huw).mpr hu
                  exact Relation.EqvGen.trans _ _ _ (ih1 hu hw) (ih2 hw hz)
              exact haux _ _ h x.1.2 y.1.2
            · intro h
              induction h with
              | rel u w huw =>
                rcases huw with rfl | rfl
                · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have hc_eq : compCount4 M₁ = compCount4 M' + 1 := by
            unfold compCount4
            have heqv : Quotient (connSetoid4 M₁) ≃ Option (Quotient (connSetoid4 M')) :=
              { toFun := Quotient.lift (fun z =>
                  if h : z.1 = v then none
                  else some (Quotient.mk (connSetoid4 M') (⟨z.1, h⟩, z.2))) (by
                  intro a b hab
                  have hv := hsame_v_comp a b hab
                  by_cases ha : a.1 = v
                  · simp [dif_pos ha, dif_pos (hv.mp ha)]
                  · simp only [dif_neg ha, dif_neg (mt hv.mpr ha)]
                    exact congr_arg some (Quotient.sound ((hsame_emb_comp _ _).mp hab)))
                invFun := fun o =>
                  match o with
                  | none => Quotient.mk (connSetoid4 M₁) (v, 0)
                  | some q => Quotient.lift (fun d => Quotient.mk (connSetoid4 M₁) (embD v d))
                      (fun x y h => Quotient.sound ((hsame_emb_comp x y).mpr h)) q
                left_inv := fun q => by
                  induction q using Quotient.ind with
                  | _ z =>
                    rcases z with ⟨w, i⟩
                    dsimp
                    by_cases h : w = v
                    · subst w; rw [dif_pos rfl]
                      exact Quotient.sound (sameComp4_vertex M₁ v 0 i)
                    · rw [dif_neg h]; rfl
                right_inv := fun o => by
                  cases o with
                  | none => simp
                  | some q =>
                    induction q using Quotient.ind with
                    | _ d =>
                      rcases d with ⟨⟨w, hw⟩, i⟩
                      simp only [Quotient.lift_mk, embD, dif_neg hw] }
            rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option,
              ← Nat.card_eq_fintype_card]
          rcases ih V' M' hcard' with ⟨hle', _⟩
          exact ⟨by omega, fun heq => by omega⟩
        · -- Subcase C2: `M₁.alpha (v, 0) = (v, 2)`, `a₁, a₃ ∈ D'`. Strictly `F < n + 1 + 2C`.
          have ha1_ne : (M₁.alpha (v, 1)).1 ≠ v := by
            intro h
            rcases hp : M₁.alpha (v, 1) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            rcases fin4_cases idx with rfl | rfl | rfl | rfl
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h02] at this
              exact (by decide : (1 : Fin 4) ≠ 2) (congr_arg Prod.snd this)
            · exact M₁.no_fixed (v, 1) hp
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h20] at this
              exact (by decide : (1 : Fin 4) ≠ 0) (congr_arg Prod.snd this)
            · exact h13 hp
          have ha3_ne : (M₁.alpha (v, 3)).1 ≠ v := by
            intro h
            rcases hp : M₁.alpha (v, 3) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            rcases fin4_cases idx with rfl | rfl | rfl | rfl
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h02] at this
              exact (by decide : (3 : Fin 4) ≠ 2) (congr_arg Prod.snd this)
            · have := congr_arg M₁.alpha hp; rw [M₁.invol] at this; exact h13 this.symm
            · have := congr_arg M₁.alpha hp; rw [M₁.invol, h20] at this
              exact (by decide : (3 : Fin 4) ≠ 0) (congr_arg Prod.snd this)
            · exact M₁.no_fixed (v, 3) hp
          let a₁ : V' × Fin 4 := (⟨(M₁.alpha (v, 1)).1, ha1_ne⟩, (M₁.alpha (v, 1)).2)
          let a₃ : V' × Fin 4 := (⟨(M₁.alpha (v, 3)).1, ha3_ne⟩, (M₁.alpha (v, 3)).2)
          have ha1_eq : M₁.alpha (v, 1) = embD v a₁ := rfl
          have ha3_eq : M₁.alpha (v, 3) = embD v a₃ := rfl
          have ha1_inv : M₁.alpha (embD v a₁) = (v, 1) := by rw [← ha1_eq, M₁.invol]
          have ha3_inv : M₁.alpha (embD v a₃) = (v, 3) := by rw [← ha3_eq, M₁.invol]
          have ha13_ne : a₁ ≠ a₃ := fun h => by
            have := congr_arg (fun d => M₁.alpha (embD v d)) h
            rw [ha1_inv, ha3_inv] at this
            exact (by decide : (1 : Fin 4) ≠ 3) (congr_arg Prod.snd this)
          have hother : ∀ d : V' × Fin 4, d ≠ a₁ → d ≠ a₃ → (M₁.alpha (embD v d)).1 ≠ v := by
            intro d hd1 hd3 h
            rcases hp : M₁.alpha (embD v d) with ⟨w, idx⟩
            have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
            subst w
            have hinv := congr_arg M₁.alpha hp; rw [M₁.invol] at hinv
            rcases fin4_cases idx with rfl | rfl | rfl | rfl
            · rw [h02] at hinv; exact embD_ne v d 2 hinv
            · rw [ha1_eq] at hinv; exact hd1 (embD_inj v hinv)
            · rw [h20] at hinv; exact embD_ne v d 0 hinv
            · rw [ha3_eq] at hinv; exact hd3 (embD_inj v hinv)
          let α'Fun (d : V' × Fin 4) : V' × Fin 4 :=
            if h1 : d = a₁ then a₃
            else if h3 : d = a₃ then a₁
            else (⟨(M₁.alpha (embD v d)).1, hother d h1 h3⟩, (M₁.alpha (embD v d)).2)
          have hα'_invol : Function.Involutive α'Fun := by
            intro d
            by_cases hd1 : d = a₁
            · subst hd1; simp [α'Fun, ha13_ne.symm]
            · by_cases hd3 : d = a₃
              · subst hd3; simp [α'Fun]
              · have h1 : α'Fun d = (⟨(M₁.alpha (embD v d)).1, hother d hd1 hd3⟩,
                    (M₁.alpha (embD v d)).2) := by simp [α'Fun, hd1, hd3]
                have hne1 : α'Fun d ≠ a₁ := fun h => by
                  have := congr_arg (fun x => M₁.alpha (embD v x)) h
                  rw [h1, ha1_inv] at this; dsimp [embD] at this; rw [M₁.invol] at this
                  exact embD_ne v d 1 this
                have hne3 : α'Fun d ≠ a₃ := fun h => by
                  have := congr_arg (fun x => M₁.alpha (embD v x)) h
                  rw [h1, ha3_inv] at this; dsimp [embD] at this; rw [M₁.invol] at this
                  exact embD_ne v d 3 this
                have houter : α'Fun (α'Fun d) =
                    (⟨(M₁.alpha (embD v (α'Fun d))).1, hother (α'Fun d) hne1 hne3⟩,
                     (M₁.alpha (embD v (α'Fun d))).2) := by simp [α'Fun, hne1, hne3]
                have hs1 : embD v (α'Fun d) = M₁.alpha (embD v d) := by rw [h1]; rfl
                have hs2 : embD v (α'Fun (α'Fun d)) = M₁.alpha (embD v (α'Fun d)) := by
                  rw [houter]; rfl
                apply embD_inj v
                rw [hs2, hs1]
                exact M₁.invol (embD v d)
          let M' : Map4 V' :=
            { alpha := hα'_invol.toPerm α'Fun
              invol := hα'_invol
              no_fixed := fun d h => by
                change α'Fun d = d at h
                by_cases hd1 : d = a₁
                · subst hd1; simp [α'Fun] at h; exact ha13_ne h.symm
                · by_cases hd3 : d = a₃
                  · subst hd3; simp [α'Fun, ha13_ne.symm] at h; exact ha13_ne h
                  · apply M₁.no_fixed (embD v d)
                    have := congr_arg (embD v) h
                    simpa [α'Fun, hd1, hd3, embD] using this }
          let phiRed : Equiv.Perm (V' × Fin 4) := phi4 M' * Equiv.swap a₁ a₃
          have hphi_0 : phi4 M₁ (v, 0) = (v, 1) := by simp [phi4, h02, rho4]
          have hphi_1 : phi4 M₁ (v, 1) = embD v ((rho4 V')⁻¹ a₁) := by
            change (rho4 V)⁻¹ (M₁.alpha (v, 1)) = _; rw [ha1_eq]; rfl
          have hphi_2 : phi4 M₁ (v, 2) = (v, 3) := by simp [phi4, h20, rho4]; decide
          have hphi_3 : phi4 M₁ (v, 3) = embD v ((rho4 V')⁻¹ a₃) := by
            change (rho4 V)⁻¹ (M₁.alpha (v, 3)) = _; rw [ha3_eq]; rfl
          have hphi_a1 : phi4 M₁ (embD v a₁) = (v, 0) := by simp [phi4, ha1_inv, rho4]
          have hphi_a3 : phi4 M₁ (embD v a₃) = (v, 2) := by simp [phi4, ha3_inv, rho4]
          have hred_a1 : phiRed a₁ = (rho4 V')⁻¹ a₁ := by
            simp [phiRed, phi4, M', α'Fun, ha13_ne.symm]
          have hred_a3 : phiRed a₃ = (rho4 V')⁻¹ a₃ := by
            simp [phiRed, phi4, M', α'Fun]
          have hred_other : ∀ d, d ≠ a₁ → d ≠ a₃ → phi4 M₁ (embD v d) = embD v (phiRed d) := by
            intro d hd1 hd3
            simp [phiRed, phi4, M', α'Fun, Equiv.swap_apply_of_ne_of_ne hd1 hd3, hd1, hd3, embD,
              rho4]
          have hf_red : faceCount4 M₁ = cycleCount phiRed := by
            apply cycleCount_skip_none v (phi4 M₁) phiRed
            · intro d
              by_cases hd1 : d = a₁
              · subst hd1
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_a1)
                  (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_0)
                    (Relation.EqvGen.rel _ _ (by rw [hred_a1]; exact hphi_1)))
              · by_cases hd3 : d = a₃
                · subst hd3
                  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_a3)
                    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_2)
                      (Relation.EqvGen.rel _ _ (by rw [hred_a3]; exact hphi_3)))
                · exact Relation.EqvGen.rel _ _ (hred_other d hd1 hd3)
            · intro d hne
              by_cases hd1 : d = a₁
              · subst hd1; rw [hphi_a1] at hne; exact (hne rfl).elim
              · by_cases hd3 : d = a₃
                · subst hd3; rw [hphi_a3] at hne; exact (hne rfl).elim
                · exact hred_other d hd1 hd3
            · intro d i hdi
              by_cases hd1 : d = a₁
              · subst hd1; rw [hphi_a1] at hdi
                have hi : i = 0 := (congr_arg Prod.snd hdi).symm; subst hi
                exact ⟨phiRed a₁, Relation.EqvGen.rel _ _ rfl,
                  Or.inr ⟨1, hphi_0, by rw [hred_a1]; exact hphi_1⟩⟩
              · by_cases hd3 : d = a₃
                · subst hd3; rw [hphi_a3] at hdi
                  have hi : i = 2 := (congr_arg Prod.snd hdi).symm; subst hi
                  exact ⟨phiRed a₃, Relation.EqvGen.rel _ _ rfl,
                    Or.inr ⟨3, hphi_2, by rw [hred_a3]; exact hphi_3⟩⟩
                · rw [hred_other d hd1 hd3] at hdi; exact (embD_ne v _ i hdi).elim
            · intro i
              fin_cases i
              · exact ⟨(rho4 V')⁻¹ a₁, Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel _ _ hphi_0) (Relation.EqvGen.rel _ _ hphi_1)⟩
              · exact ⟨(rho4 V')⁻¹ a₁, Relation.EqvGen.rel _ _ hphi_1⟩
              · exact ⟨(rho4 V')⁻¹ a₃, Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel _ _ hphi_2) (Relation.EqvGen.rel _ _ hphi_3)⟩
              · exact ⟨(rho4 V')⁻¹ a₃, Relation.EqvGen.rel _ _ hphi_3⟩
          have hc_eq : compCount4 M' = compCount4 M₁ := by
            apply compCount4_same_of_equiv v M₁ M'
            · exact ⟨a₁, Relation.EqvGen.trans _ _ _ (sameComp4_vertex M₁ v 0 1)
                (Relation.EqvGen.rel _ _ (Or.inr ha1_eq))⟩
            · intro x y
              constructor
              · intro h
                induction h with
                | rel u w huw =>
                  rcases huw with rfl | rfl
                  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                  · change SameComp4 M₁ (embD v u) (embD v (α'Fun u))
                    by_cases hu1 : u = a₁
                    · subst hu1; simp only [α'Fun, dif_pos rfl]
                      exact Relation.EqvGen.trans _ _ _
                        (Relation.EqvGen.rel _ _ (Or.inr ha1_inv))
                        (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M₁ v 1 3)
                          (Relation.EqvGen.rel _ _ (Or.inr ha3_eq)))
                    · by_cases hu3 : u = a₃
                      · subst hu3; simp only [α'Fun, dif_neg ha13_ne.symm]
                        exact Relation.EqvGen.trans _ _ _
                          (Relation.EqvGen.rel _ _ (Or.inr ha3_inv))
                          (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M₁ v 3 1)
                            (Relation.EqvGen.rel _ _ (Or.inr ha1_eq)))
                      · exact Relation.EqvGen.rel _ _ (Or.inr (by simp [α'Fun, hu1, hu3, embD]))
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
              · intro h
                let proj (z : V × Fin 4) : V' × Fin 4 :=
                  if hz : z.1 = v then a₁ else (⟨z.1, hz⟩, z.2)
                have hproj_emb : ∀ d : V' × Fin 4, proj (embD v d) = d := fun d => dif_neg d.1.2
                have hproj_v : ∀ i : Fin 4, proj (v, i) = a₁ := fun _ => dif_pos rfl
                have hproj : ∀ z₁ z₂, SameComp4 M₁ z₁ z₂ → SameComp4 M' (proj z₁) (proj z₂) := by
                  intro z₁ z₂ h12
                  induction h12 with
                  | rel u w huw =>
                    rcases huw with rfl | rfl
                    · rcases u with ⟨u1, u2⟩
                      have hrho_u : rho4 V (u1, u2) = (u1, u2 + 1) := rfl
                      rw [hrho_u]
                      by_cases hu : u1 = v
                      · subst u1; rw [hproj_v, hproj_v]; exact Relation.EqvGen.refl _
                      · simp only [proj, dif_neg hu]
                        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                    · rcases u with ⟨u1, u2⟩
                      by_cases hu : u1 = v
                      · subst u1; rw [hproj_v]
                        rcases fin4_cases u2 with rfl | rfl | rfl | rfl
                        · rw [h02, hproj_v]; exact Relation.EqvGen.refl _
                        · rw [ha1_eq, hproj_emb]; exact Relation.EqvGen.refl _
                        · rw [h20, hproj_v]; exact Relation.EqvGen.refl _
                        · rw [ha3_eq, hproj_emb]
                          exact Relation.EqvGen.rel _ _ (Or.inr (by simp [M', α'Fun]))
                      · let u' : V' × Fin 4 := (⟨u1, hu⟩, u2)
                        change SameComp4 M' (proj (embD v u')) (proj (M₁.alpha (embD v u')))
                        rw [hproj_emb]
                        by_cases hu1 : u' = a₁
                        · have hma : M₁.alpha (embD v u') = (v, 1) := by rw [hu1]; exact ha1_inv
                          rw [hma, hproj_v, hu1]; exact Relation.EqvGen.refl _
                        · by_cases hu3 : u' = a₃
                          · have hma : M₁.alpha (embD v u') = (v, 3) := by rw [hu3]; exact ha3_inv
                            rw [hma, hproj_v, hu3]
                            exact Relation.EqvGen.rel _ _
                              (Or.inr (by simp [M', α'Fun, ha13_ne.symm]))
                          · have hne := hother u' hu1 hu3
                            have hma : proj (M₁.alpha (embD v u')) = M'.alpha u' := by
                              simp [proj, hne, M', α'Fun, hu1, hu3]
                            rw [hma]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                  | refl _ => exact Relation.EqvGen.refl _
                  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
                simpa [hproj_emb] using hproj _ _ h
          rcases ih V' M' hcard' with ⟨hle', hcb'⟩
          by_cases hlt' : faceCount4 M' < n + 2 * compCount4 M'
          · have hbound : cycleCount phiRed ≤ faceCount4 M' + 1 := by
              by_cases hs : SameOrb (phi4 M') a₁ a₃
              · have hup := (cycleCount_swap_same (phi4 M') ha13_ne hs).2
                change cycleCount phiRed = faceCount4 M' + 1 at hup
                omega
              · have hdn := (cycleCount_swap_diff (phi4 M') hs).2
                change cycleCount phiRed + 1 = faceCount4 M' at hdn
                omega
            exact ⟨by omega, fun heq => by omega⟩
          · have heq' : faceCount4 M' = n + 2 * compCount4 M' := by omega
            rcases hcb' heq' with ⟨col', hphi', halpha'⟩
            have hcol_ne : col' a₃ ≠ col' a₁ := by
              have hma : M'.alpha a₁ = a₃ := by simp [M', α'Fun]
              have := halpha' a₁
              rw [hma] at this
              rw [this]; cases col' a₁ <;> decide
            have hcol_inv : ∀ x y, SameOrb (phi4 M') x y → col' x = col' y := by
              intro x y h
              induction h with
              | rel a b hab => subst hab; exact (hphi' a).symm
              | refl _ => rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
            have hdiff' : ¬ SameOrb (phi4 M') a₁ a₃ :=
              fun h => hcol_ne (hcol_inv a₁ a₃ h).symm
            have hdrop := (cycleCount_swap_diff (phi4 M') hdiff').2
            change cycleCount phiRed + 1 = faceCount4 M' at hdrop
            exact ⟨by omega, fun heq => by omega⟩
    · -- Subcase A: no self-loop at `v`! All 4 neighbors `a₀, a₁, a₂, a₃` lie in `D'`.
      push Not at hloop
      let a₀ : V' × Fin 4 := (⟨(M.alpha (v, 0)).1, hloop 0⟩, (M.alpha (v, 0)).2)
      let a₁ : V' × Fin 4 := (⟨(M.alpha (v, 1)).1, hloop 1⟩, (M.alpha (v, 1)).2)
      let a₂ : V' × Fin 4 := (⟨(M.alpha (v, 2)).1, hloop 2⟩, (M.alpha (v, 2)).2)
      let a₃ : V' × Fin 4 := (⟨(M.alpha (v, 3)).1, hloop 3⟩, (M.alpha (v, 3)).2)
      have ha0_eq : M.alpha (v, 0) = embD v a₀ := rfl
      have ha1_eq : M.alpha (v, 1) = embD v a₁ := rfl
      have ha2_eq : M.alpha (v, 2) = embD v a₂ := rfl
      have ha3_eq : M.alpha (v, 3) = embD v a₃ := rfl
      have ha0_inv : M.alpha (embD v a₀) = (v, 0) := by rw [← ha0_eq, M.invol]
      have ha1_inv : M.alpha (embD v a₁) = (v, 1) := by rw [← ha1_eq, M.invol]
      have ha2_inv : M.alpha (embD v a₂) = (v, 2) := by rw [← ha2_eq, M.invol]
      have ha3_inv : M.alpha (embD v a₃) = (v, 3) := by rw [← ha3_eq, M.invol]
      have h01_ne : a₀ ≠ a₁ := fun h => by
        have := congr_arg (fun d => M.alpha (embD v d)) h
        rw [ha0_inv, ha1_inv] at this; exact (by decide : (0 : Fin 4) ≠ 1) (congr_arg Prod.snd this)
      have h02_ne : a₀ ≠ a₂ := fun h => by
        have := congr_arg (fun d => M.alpha (embD v d)) h
        rw [ha0_inv, ha2_inv] at this; exact (by decide : (0 : Fin 4) ≠ 2) (congr_arg Prod.snd this)
      have h03_ne : a₀ ≠ a₃ := fun h => by
        have := congr_arg (fun d => M.alpha (embD v d)) h
        rw [ha0_inv, ha3_inv] at this; exact (by decide : (0 : Fin 4) ≠ 3) (congr_arg Prod.snd this)
      have h12_ne : a₁ ≠ a₂ := fun h => by
        have := congr_arg (fun d => M.alpha (embD v d)) h
        rw [ha1_inv, ha2_inv] at this; exact (by decide : (1 : Fin 4) ≠ 2) (congr_arg Prod.snd this)
      have h13_ne : a₁ ≠ a₃ := fun h => by
        have := congr_arg (fun d => M.alpha (embD v d)) h
        rw [ha1_inv, ha3_inv] at this; exact (by decide : (1 : Fin 4) ≠ 3) (congr_arg Prod.snd this)
      have h23_ne : a₂ ≠ a₃ := fun h => by
        have := congr_arg (fun d => M.alpha (embD v d)) h
        rw [ha2_inv, ha3_inv] at this; exact (by decide : (2 : Fin 4) ≠ 3) (congr_arg Prod.snd this)
      have hother : ∀ d : V' × Fin 4, d ≠ a₀ → d ≠ a₁ → d ≠ a₂ → d ≠ a₃ →
          (M.alpha (embD v d)).1 ≠ v := by
        intro d hd0 hd1 hd2 hd3 h
        rcases hp : M.alpha (embD v d) with ⟨w, idx⟩
        have hw : w = v := by rw [← h]; exact (congr_arg Prod.fst hp).symm
        subst w
        have hinv := congr_arg M.alpha hp; rw [M.invol] at hinv
        rcases fin4_cases idx with rfl | rfl | rfl | rfl
        · rw [ha0_eq] at hinv; exact hd0 (embD_inj v hinv)
        · rw [ha1_eq] at hinv; exact hd1 (embD_inj v hinv)
        · rw [ha2_eq] at hinv; exact hd2 (embD_inj v hinv)
        · rw [ha3_eq] at hinv; exact hd3 (embD_inj v hinv)
      let α'Fun (d : V' × Fin 4) : V' × Fin 4 :=
        if h0 : d = a₀ then a₁
        else if h1 : d = a₁ then a₀
        else if h2 : d = a₂ then a₃
        else if h3 : d = a₃ then a₂
        else (⟨(M.alpha (embD v d)).1, hother d h0 h1 h2 h3⟩, (M.alpha (embD v d)).2)
      have hα'_invol : Function.Involutive α'Fun := by
        intro d
        by_cases hd0 : d = a₀
        · subst hd0; simp [α'Fun, h01_ne.symm]
        · by_cases hd1 : d = a₁
          · subst hd1; simp [α'Fun]
          · by_cases hd2 : d = a₂
            · subst hd2
              have ha2 : α'Fun a₂ = a₃ := by simp [α'Fun, h02_ne.symm, h12_ne.symm]
              rw [ha2]; simp [α'Fun, h03_ne.symm, h13_ne.symm, h23_ne.symm]
            · by_cases hd3 : d = a₃
              · subst hd3
                have ha3 : α'Fun a₃ = a₂ := by
                  simp [α'Fun, h03_ne.symm, h13_ne.symm, h23_ne.symm]
                rw [ha3]; simp [α'Fun, h02_ne.symm, h12_ne.symm]
              · have h1 : α'Fun d = (⟨(M.alpha (embD v d)).1, hother d hd0 hd1 hd2 hd3⟩,
                    (M.alpha (embD v d)).2) := by simp [α'Fun, hd0, hd1, hd2, hd3]
                have hne : ∀ (a : V' × Fin 4) (i : Fin 4), M.alpha (embD v a) = (v, i) →
                    α'Fun d ≠ a := by
                  intro a i hai h
                  have := congr_arg (fun x => M.alpha (embD v x)) h
                  rw [h1, hai] at this; dsimp [embD] at this; rw [M.invol] at this
                  exact embD_ne v d i this
                have hn0 := hne a₀ 0 ha0_inv
                have hn1 := hne a₁ 1 ha1_inv
                have hn2 := hne a₂ 2 ha2_inv
                have hn3 := hne a₃ 3 ha3_inv
                have houter : α'Fun (α'Fun d) =
                    (⟨(M.alpha (embD v (α'Fun d))).1, hother (α'Fun d) hn0 hn1 hn2 hn3⟩,
                     (M.alpha (embD v (α'Fun d))).2) := by simp [α'Fun, hn0, hn1, hn2, hn3]
                have hs1 : embD v (α'Fun d) = M.alpha (embD v d) := by rw [h1]; rfl
                have hs2 : embD v (α'Fun (α'Fun d)) = M.alpha (embD v (α'Fun d)) := by
                  rw [houter]; rfl
                apply embD_inj v
                rw [hs2, hs1]
                exact M.invol (embD v d)
      let M' : Map4 V' :=
        { alpha := hα'_invol.toPerm α'Fun
          invol := hα'_invol
          no_fixed := fun d h => by
            change α'Fun d = d at h
            by_cases hd0 : d = a₀
            · subst hd0; simp [α'Fun] at h; exact h01_ne h.symm
            · by_cases hd1 : d = a₁
              · subst hd1; simp [α'Fun, h01_ne.symm] at h; exact h01_ne h
              · by_cases hd2 : d = a₂
                · subst hd2; simp [α'Fun, h02_ne.symm, h12_ne.symm] at h; exact h23_ne h.symm
                · by_cases hd3 : d = a₃
                  · subst hd3; simp [α'Fun, h03_ne.symm, h13_ne.symm, h23_ne.symm] at h
                    exact h23_ne h
                  · apply M.no_fixed (embD v d)
                    have := congr_arg (embD v) h
                    simpa [α'Fun, hd0, hd1, hd2, hd3, embD] using this }
      let phiRed : Equiv.Perm (V' × Fin 4) := phi4 M' * Equiv.swap a₀ a₂
      have hphi_0 : phi4 M (v, 0) = embD v ((rho4 V')⁻¹ a₀) := by
        change (rho4 V)⁻¹ (M.alpha (v, 0)) = _; rw [ha0_eq]; rfl
      have hphi_1 : phi4 M (v, 1) = embD v ((rho4 V')⁻¹ a₁) := by
        change (rho4 V)⁻¹ (M.alpha (v, 1)) = _; rw [ha1_eq]; rfl
      have hphi_2 : phi4 M (v, 2) = embD v ((rho4 V')⁻¹ a₂) := by
        change (rho4 V)⁻¹ (M.alpha (v, 2)) = _; rw [ha2_eq]; rfl
      have hphi_3 : phi4 M (v, 3) = embD v ((rho4 V')⁻¹ a₃) := by
        change (rho4 V)⁻¹ (M.alpha (v, 3)) = _; rw [ha3_eq]; rfl
      have hphi_a0 : phi4 M (embD v a₀) = (v, 3) := by simp [phi4, ha0_inv, rho4]; decide
      have hphi_a1 : phi4 M (embD v a₁) = (v, 0) := by simp [phi4, ha1_inv, rho4]
      have hphi_a2 : phi4 M (embD v a₂) = (v, 1) := by simp [phi4, ha2_inv, rho4]
      have hphi_a3 : phi4 M (embD v a₃) = (v, 2) := by simp [phi4, ha3_inv, rho4]
      have hphi'_a0 : phi4 M' a₀ = (rho4 V')⁻¹ a₁ := by simp [phi4, M', α'Fun]
      have hphi'_a1 : phi4 M' a₁ = (rho4 V')⁻¹ a₀ := by simp [phi4, M', α'Fun, h01_ne.symm]
      have hphi'_a2 : phi4 M' a₂ = (rho4 V')⁻¹ a₃ := by
        simp [phi4, M', α'Fun, h02_ne.symm, h12_ne.symm]
      have hphi'_a3 : phi4 M' a₃ = (rho4 V')⁻¹ a₂ := by
        simp [phi4, M', α'Fun, h03_ne.symm, h13_ne.symm, h23_ne.symm]
      have hred_a0 : phiRed a₀ = (rho4 V')⁻¹ a₃ := by
        simp [phiRed, Equiv.Perm.mul_apply, hphi'_a2]
      have hred_a1 : phiRed a₁ = (rho4 V')⁻¹ a₀ := by
        simp [phiRed, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01_ne.symm h12_ne,
          hphi'_a1]
      have hred_a2 : phiRed a₂ = (rho4 V')⁻¹ a₁ := by
        simp [phiRed, Equiv.Perm.mul_apply, hphi'_a0]
      have hred_a3 : phiRed a₃ = (rho4 V')⁻¹ a₂ := by
        simp [phiRed, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne h03_ne.symm h23_ne.symm, hphi'_a3]
      have hred_other : ∀ d, d ≠ a₀ → d ≠ a₁ → d ≠ a₂ → d ≠ a₃ →
          phi4 M (embD v d) = embD v (phiRed d) := by
        intro d hd0 hd1 hd2 hd3
        simp [phiRed, phi4, M', α'Fun, Equiv.swap_apply_of_ne_of_ne hd0 hd2,
          hd0, hd1, hd2, hd3, embD, rho4]
      have hf_red : faceCount4 M = cycleCount phiRed := by
        apply cycleCount_skip_none v (phi4 M) phiRed
        · intro d
          by_cases hd0 : d = a₀
          · subst hd0
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_a0)
              (Relation.EqvGen.rel _ _ (by rw [hred_a0]; exact hphi_3))
          · by_cases hd1 : d = a₁
            · subst hd1
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_a1)
                (Relation.EqvGen.rel _ _ (by rw [hred_a1]; exact hphi_0))
            · by_cases hd2 : d = a₂
              · subst hd2
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_a2)
                  (Relation.EqvGen.rel _ _ (by rw [hred_a2]; exact hphi_1))
              · by_cases hd3 : d = a₃
                · subst hd3
                  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hphi_a3)
                    (Relation.EqvGen.rel _ _ (by rw [hred_a3]; exact hphi_2))
                · exact Relation.EqvGen.rel _ _ (hred_other d hd0 hd1 hd2 hd3)
        · intro d hne
          by_cases hd0 : d = a₀
          · subst hd0; rw [hphi_a0] at hne; exact (hne rfl).elim
          · by_cases hd1 : d = a₁
            · subst hd1; rw [hphi_a1] at hne; exact (hne rfl).elim
            · by_cases hd2 : d = a₂
              · subst hd2; rw [hphi_a2] at hne; exact (hne rfl).elim
              · by_cases hd3 : d = a₃
                · subst hd3; rw [hphi_a3] at hne; exact (hne rfl).elim
                · exact hred_other d hd0 hd1 hd2 hd3
        · intro d i hdi
          by_cases hd0 : d = a₀
          · subst hd0; rw [hphi_a0] at hdi
            have hi : i = 3 := (congr_arg Prod.snd hdi).symm; subst hi
            exact ⟨phiRed a₀, Relation.EqvGen.rel _ _ rfl,
              Or.inl (by rw [hred_a0]; exact hphi_3)⟩
          · by_cases hd1 : d = a₁
            · subst hd1; rw [hphi_a1] at hdi
              have hi : i = 0 := (congr_arg Prod.snd hdi).symm; subst hi
              exact ⟨phiRed a₁, Relation.EqvGen.rel _ _ rfl,
                Or.inl (by rw [hred_a1]; exact hphi_0)⟩
            · by_cases hd2 : d = a₂
              · subst hd2; rw [hphi_a2] at hdi
                have hi : i = 1 := (congr_arg Prod.snd hdi).symm; subst hi
                exact ⟨phiRed a₂, Relation.EqvGen.rel _ _ rfl,
                  Or.inl (by rw [hred_a2]; exact hphi_1)⟩
              · by_cases hd3 : d = a₃
                · subst hd3; rw [hphi_a3] at hdi
                  have hi : i = 2 := (congr_arg Prod.snd hdi).symm; subst hi
                  exact ⟨phiRed a₃, Relation.EqvGen.rel _ _ rfl,
                    Or.inl (by rw [hred_a3]; exact hphi_2)⟩
                · rw [hred_other d hd0 hd1 hd2 hd3] at hdi; exact (embD_ne v _ i hdi).elim
        · intro i
          fin_cases i
          · exact ⟨(rho4 V')⁻¹ a₀, Relation.EqvGen.rel _ _ hphi_0⟩
          · exact ⟨(rho4 V')⁻¹ a₁, Relation.EqvGen.rel _ _ hphi_1⟩
          · exact ⟨(rho4 V')⁻¹ a₂, Relation.EqvGen.rel _ _ hphi_2⟩
          · exact ⟨(rho4 V')⁻¹ a₃, Relation.EqvGen.rel _ _ hphi_3⟩
      -- Helper to lift any checkerboard 2-coloring of `M'` with `col' a₂ = col' a₀` to `M`.
      have lift_col : ∀ col' : V' × Fin 4 → Bool,
          (∀ d, col' (phi4 M' d) = col' d) → (∀ d, col' (M'.alpha d) = !col' d) →
          col' a₂ = col' a₀ → IsCheckerboard4 M := by
        intro col' hphi' halpha' h20
        have hc1 : col' a₁ = !col' a₀ := by
          have := halpha' a₀; simpa [M', α'Fun] using this
        have hc3 : col' a₃ = !col' a₀ := by
          have hma : M'.alpha a₂ = a₃ := by simp [M', α'Fun, h02_ne.symm, h12_ne.symm]
          have := halpha' a₂
          rw [hma] at this
          rw [this, h20]
        let col (z : V × Fin 4) : Bool :=
          if h : z.1 = v then
            match z.2 with | 0 => !col' a₀ | 1 => col' a₀ | 2 => !col' a₀ | 3 => col' a₀
          else col' (⟨z.1, h⟩, z.2)
        have hcol_emb : ∀ d : V' × Fin 4, col (embD v d) = col' d := fun d => dif_neg d.1.2
        refine ⟨col, ?_, ?_⟩
        · rintro ⟨w, i⟩
          by_cases h : w = v
          · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl
            · rw [hphi_0, hcol_emb]
              have := hphi' a₁; rw [hphi'_a1, hc1] at this; simpa [col] using this
            · rw [hphi_1, hcol_emb]
              have := hphi' a₀; rw [hphi'_a0] at this; simpa [col] using this
            · rw [hphi_2, hcol_emb]
              have := hphi' a₃; rw [hphi'_a3, hc3] at this; simpa [col] using this
            · rw [hphi_3, hcol_emb]
              have := hphi' a₂; rw [hphi'_a2, h20] at this; simpa [col] using this
          · let d : V' × Fin 4 := (⟨w, h⟩, i)
            change col (phi4 M (embD v d)) = col (embD v d)
            rw [hcol_emb]
            by_cases hd0 : d = a₀
            · have hp : phi4 M (embD v d) = (v, 3) := by rw [hd0]; exact hphi_a0
              rw [hp, hd0]; simp [col]
            · by_cases hd1 : d = a₁
              · have hp : phi4 M (embD v d) = (v, 0) := by rw [hd1]; exact hphi_a1
                rw [hp, hd1]; simp [col, hc1]
              · by_cases hd2 : d = a₂
                · have hp : phi4 M (embD v d) = (v, 1) := by rw [hd2]; exact hphi_a2
                  rw [hp, hd2]; simp [col, h20]
                · by_cases hd3 : d = a₃
                  · have hp : phi4 M (embD v d) = (v, 2) := by rw [hd3]; exact hphi_a3
                    rw [hp, hd3]; simp [col, hc3]
                  · have he := hred_other d hd0 hd1 hd2 hd3
                    have hpe : phiRed d = phi4 M' d := by
                      simp [phiRed, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd0 hd2]
                    rw [hpe] at he; rw [he, hcol_emb]; exact hphi' d
        · rintro ⟨w, i⟩
          by_cases h : w = v
          · subst w; rcases fin4_cases i with rfl | rfl | rfl | rfl
            · rw [ha0_eq, hcol_emb]; simp [col]
            · rw [ha1_eq, hcol_emb]; simp [col, hc1]
            · rw [ha2_eq, hcol_emb]; simp [col, h20]
            · rw [ha3_eq, hcol_emb]; simp [col, hc3]
          · let d : V' × Fin 4 := (⟨w, h⟩, i)
            change col (M.alpha (embD v d)) = !col (embD v d)
            rw [hcol_emb]
            by_cases hd0 : d = a₀
            · have ha : M.alpha (embD v d) = (v, 0) := by rw [hd0]; exact ha0_inv
              rw [ha, hd0]; simp [col]
            · by_cases hd1 : d = a₁
              · have ha : M.alpha (embD v d) = (v, 1) := by rw [hd1]; exact ha1_inv
                rw [ha, hd1]; simp [col, hc1]
              · by_cases hd2 : d = a₂
                · have ha : M.alpha (embD v d) = (v, 2) := by rw [hd2]; exact ha2_inv
                  rw [ha, hd2]; simp [col, h20]
                · by_cases hd3 : d = a₃
                  · have ha : M.alpha (embD v d) = (v, 3) := by rw [hd3]; exact ha3_inv
                    rw [ha, hd3]; simp [col, hc3]
                  · have hne := hother d hd0 hd1 hd2 hd3
                    have ha : M.alpha (embD v d) = embD v (M'.alpha d) := by
                      simp [M', α'Fun, hd0, hd1, hd2, hd3, embD]
                    rw [ha, hcol_emb]; exact halpha' d
      -- Connectivity of `M'` vs `M`:
      have hcomp_imp : ∀ x y : V' × Fin 4, SameComp4 M' x y →
          SameComp4 M (embD v x) (embD v y) := by
        intro x y h
        induction h with
        | rel u w huw =>
          rcases huw with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          · change SameComp4 M (embD v u) (embD v (α'Fun u))
            by_cases hu0 : u = a₀
            · subst hu0; simp only [α'Fun, dif_pos rfl]
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ha0_inv))
                (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v 0 1)
                  (Relation.EqvGen.rel _ _ (Or.inr ha1_eq)))
            · by_cases hu1 : u = a₁
              · subst hu1; simp only [α'Fun, dif_neg h01_ne.symm]
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ha1_inv))
                  (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v 1 0)
                    (Relation.EqvGen.rel _ _ (Or.inr ha0_eq)))
              · by_cases hu2 : u = a₂
                · subst hu2; simp only [α'Fun, dif_neg h02_ne.symm, dif_neg h12_ne.symm]
                  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ha2_inv))
                    (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v 2 3)
                      (Relation.EqvGen.rel _ _ (Or.inr ha3_eq)))
                · by_cases hu3 : u = a₃
                  · subst hu3
                    simp only [α'Fun, dif_neg h03_ne.symm, dif_neg h13_ne.symm,
                      dif_neg h23_ne.symm]
                    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ha3_inv))
                      (Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v 3 2)
                        (Relation.EqvGen.rel _ _ (Or.inr ha2_eq)))
                  · exact Relation.EqvGen.rel _ _
                      (Or.inr (by simp [α'Fun, hu0, hu1, hu2, hu3, embD]))
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      rcases ih V' M' hcard' with ⟨hle', hcb'⟩
      by_cases hc02 : SameComp4 M' a₀ a₂
      · -- `C' = C`: `a₀` and `a₂` stay connected in `M'`.
        have hc_eq : compCount4 M' = compCount4 M := by
          apply compCount4_same_of_equiv v M M'
          · exact ⟨a₀, Relation.EqvGen.rel _ _ (Or.inr ha0_eq)⟩
          · intro x y
            refine ⟨hcomp_imp x y, fun h => ?_⟩
            let proj (z : V × Fin 4) : V' × Fin 4 :=
              if hz : z.1 = v then a₀ else (⟨z.1, hz⟩, z.2)
            have hproj_emb : ∀ d : V' × Fin 4, proj (embD v d) = d := fun d => dif_neg d.1.2
            have hproj_v : ∀ i : Fin 4, proj (v, i) = a₀ := fun _ => dif_pos rfl
            have h01' : SameComp4 M' a₀ a₁ := Relation.EqvGen.rel _ _ (Or.inr (by simp [M', α'Fun]))
            have h23' : SameComp4 M' a₂ a₃ := Relation.EqvGen.rel _ _
              (Or.inr (by simp [M', α'Fun, h02_ne.symm, h12_ne.symm]))
            have h03' : SameComp4 M' a₀ a₃ := Relation.EqvGen.trans _ _ _ hc02 h23'
            have hproj : ∀ z₁ z₂, SameComp4 M z₁ z₂ → SameComp4 M' (proj z₁) (proj z₂) := by
              intro z₁ z₂ h12
              induction h12 with
              | rel u w huw =>
                rcases huw with rfl | rfl
                · rcases u with ⟨u1, u2⟩
                  have hrho_u : rho4 V (u1, u2) = (u1, u2 + 1) := rfl
                  rw [hrho_u]
                  by_cases hu : u1 = v
                  · subst u1; rw [hproj_v, hproj_v]; exact Relation.EqvGen.refl _
                  · simp only [proj, dif_neg hu]
                    exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                · rcases u with ⟨u1, u2⟩
                  by_cases hu : u1 = v
                  · subst u1; rw [hproj_v]
                    rcases fin4_cases u2 with rfl | rfl | rfl | rfl
                    · rw [ha0_eq, hproj_emb]; exact Relation.EqvGen.refl _
                    · rw [ha1_eq, hproj_emb]; exact h01'
                    · rw [ha2_eq, hproj_emb]; exact hc02
                    · rw [ha3_eq, hproj_emb]; exact h03'
                  · let u' : V' × Fin 4 := (⟨u1, hu⟩, u2)
                    change SameComp4 M' (proj (embD v u')) (proj (M.alpha (embD v u')))
                    rw [hproj_emb]
                    by_cases hu0 : u' = a₀
                    · have hma : M.alpha (embD v u') = (v, 0) := by rw [hu0]; exact ha0_inv
                      rw [hma, hproj_v, hu0]; exact Relation.EqvGen.refl _
                    · by_cases hu1 : u' = a₁
                      · have hma : M.alpha (embD v u') = (v, 1) := by rw [hu1]; exact ha1_inv
                        rw [hma, hproj_v, hu1]; exact Relation.EqvGen.symm _ _ h01'
                      · by_cases hu2 : u' = a₂
                        · have hma : M.alpha (embD v u') = (v, 2) := by rw [hu2]; exact ha2_inv
                          rw [hma, hproj_v, hu2]; exact Relation.EqvGen.symm _ _ hc02
                        · by_cases hu3 : u' = a₃
                          · have hma : M.alpha (embD v u') = (v, 3) := by rw [hu3]; exact ha3_inv
                            rw [hma, hproj_v, hu3]; exact Relation.EqvGen.symm _ _ h03'
                          · have hne := hother u' hu0 hu1 hu2 hu3
                            have hma : proj (M.alpha (embD v u')) = M'.alpha u' := by
                              simp [proj, hne, M', α'Fun, hu0, hu1, hu2, hu3]
                            rw [hma]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            simpa [hproj_emb] using hproj _ _ h
        by_cases hs : SameOrb (phi4 M') a₀ a₂
        · have hf_eq : faceCount4 M = faceCount4 M' + 1 := by
            rw [hf_red]; exact (cycleCount_swap_same (phi4 M') h02_ne hs).2
          refine ⟨by omega, fun heq => ?_⟩
          rcases hcb' (by omega) with ⟨col', hphi', halpha'⟩
          have hcol_inv : ∀ x y, SameOrb (phi4 M') x y → col' x = col' y := by
            intro x y h
            induction h with
            | rel a b hab => subst hab; exact (hphi' a).symm
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          exact lift_col col' hphi' halpha' (hcol_inv a₀ a₂ hs).symm
        · have hf_eq : faceCount4 M + 1 = faceCount4 M' := by
            rw [hf_red]; exact (cycleCount_swap_diff (phi4 M') hs).2
          exact ⟨by omega, fun heq => by omega⟩
      · -- `C' = C + 1`: `a₀` and `a₂` are in different components of `M'`.
        have hdiff_phi : ¬ SameOrb (phi4 M') a₀ a₂ :=
          fun h => hc02 (sameOrb_phi4_imp_sameComp4 M' h)
        have hf_eq : faceCount4 M + 1 = faceCount4 M' := by
          rw [hf_red]; exact (cycleCount_swap_diff (phi4 M') hdiff_phi).2
        have hc_eq : compCount4 M' = compCount4 M + 1 := by
          -- Every `M`-connection in `D'` outside the `{a₀, a₂}`-supercomponent stays in `M'`;
          -- quotienting `connSetoid4 M'` collapses `⟦a₀⟧` and `⟦a₂⟧` into one component.
          have h01' : SameComp4 M' a₀ a₁ := Relation.EqvGen.rel _ _ (Or.inr (by simp [M', α'Fun]))
          have h23' : SameComp4 M' a₂ a₃ := Relation.EqvGen.rel _ _
            (Or.inr (by simp [M', α'Fun, h02_ne.symm, h12_ne.symm]))
          have hM_iff : ∀ x y : V' × Fin 4,
              SameComp4 M (embD v x) (embD v y) ↔
                SameComp4 M' x y ∨
                  ((SameComp4 M' x a₀ ∨ SameComp4 M' x a₂) ∧
                    (SameComp4 M' y a₀ ∨ SameComp4 M' y a₂)) := by
            intro x y
            constructor
            · intro h
              let r (z : V × Fin 4) : Prop :=
                if hz : z.1 = v then True
                else SameComp4 M' (⟨z.1, hz⟩, z.2) a₀ ∨ SameComp4 M' (⟨z.1, hz⟩, z.2) a₂
              -- Define `projQ : V × Fin 4 → Option (Quotient (connSetoid4 M'))` mapping the
              -- `{a₀, a₂, v}`-supercomponent to `none`, and every other `d` to `some ⟦d⟧`.
              let projQ (z : V × Fin 4) : Option (Quotient (connSetoid4 M')) :=
                if hz : z.1 = v then none
                else if SameComp4 M' (⟨z.1, hz⟩, z.2) a₀ ∨ SameComp4 M' (⟨z.1, hz⟩, z.2) a₂ then
                  none
                else some (Quotient.mk (connSetoid4 M') (⟨z.1, hz⟩, z.2))
              have hprojQ_v : ∀ i : Fin 4, projQ (v, i) = none := fun _ => dif_pos rfl
              have hprojQ_emb : ∀ d : V' × Fin 4, projQ (embD v d) =
                  if SameComp4 M' d a₀ ∨ SameComp4 M' d a₂ then none
                  else some (Quotient.mk (connSetoid4 M') d) := fun d => dif_neg d.1.2
              have h00 : SameComp4 M' a₀ a₀ ∨ SameComp4 M' a₀ a₂ := Or.inl (Relation.EqvGen.refl _)
              have h10' : SameComp4 M' a₁ a₀ ∨ SameComp4 M' a₁ a₂ :=
                Or.inl (Relation.EqvGen.symm _ _ h01')
              have h22 : SameComp4 M' a₂ a₀ ∨ SameComp4 M' a₂ a₂ := Or.inr (Relation.EqvGen.refl _)
              have h32' : SameComp4 M' a₃ a₀ ∨ SameComp4 M' a₃ a₂ :=
                Or.inr (Relation.EqvGen.symm _ _ h23')
              have hprojQ : ∀ z₁ z₂, SameComp4 M z₁ z₂ → projQ z₁ = projQ z₂ := by
                intro z₁ z₂ h12
                induction h12 with
                | rel u w huw =>
                  rcases huw with rfl | rfl
                  · rcases u with ⟨u1, u2⟩
                    have hrho_u : rho4 V (u1, u2) = (u1, u2 + 1) := rfl
                    rw [hrho_u]
                    by_cases hu : u1 = v
                    · subst u1; rw [hprojQ_v, hprojQ_v]
                    · let u' : V' × Fin 4 := (⟨u1, hu⟩, u2)
                      change projQ (embD v u') = projQ (embD v (rho4 V' u'))
                      rw [hprojQ_emb, hprojQ_emb]
                      have hstep : SameComp4 M' u' (rho4 V' u') :=
                        Relation.EqvGen.rel _ _ (Or.inl rfl)
                      have hiff : (SameComp4 M' u' a₀ ∨ SameComp4 M' u' a₂) ↔
                          (SameComp4 M' (rho4 V' u') a₀ ∨ SameComp4 M' (rho4 V' u') a₂) :=
                        ⟨fun h => h.elim
                          (fun h0 => Or.inl (Relation.EqvGen.trans _ _ _
                            (Relation.EqvGen.symm _ _ hstep) h0))
                          (fun h2 => Or.inr (Relation.EqvGen.trans _ _ _
                            (Relation.EqvGen.symm _ _ hstep) h2)),
                         fun h => h.elim
                          (fun h0 => Or.inl (Relation.EqvGen.trans _ _ _ hstep h0))
                          (fun h2 => Or.inr (Relation.EqvGen.trans _ _ _ hstep h2))⟩
                      by_cases h02 : SameComp4 M' u' a₀ ∨ SameComp4 M' u' a₂
                      · rw [if_pos h02, if_pos (hiff.mp h02)]
                      · rw [if_neg h02, if_neg (mt hiff.mpr h02)]
                        exact congr_arg some (Quotient.sound hstep)
                  · rcases u with ⟨u1, u2⟩
                    by_cases hu : u1 = v
                    · subst u1; rw [hprojQ_v]
                      rcases fin4_cases u2 with rfl | rfl | rfl | rfl
                      · rw [ha0_eq, hprojQ_emb, if_pos h00]
                      · rw [ha1_eq, hprojQ_emb, if_pos h10']
                      · rw [ha2_eq, hprojQ_emb, if_pos h22]
                      · rw [ha3_eq, hprojQ_emb, if_pos h32']
                    · let u' : V' × Fin 4 := (⟨u1, hu⟩, u2)
                      change projQ (embD v u') = projQ (M.alpha (embD v u'))
                      rw [hprojQ_emb]
                      by_cases hu0 : u' = a₀
                      · have hma : M.alpha (embD v u') = (v, 0) := by rw [hu0]; exact ha0_inv
                        rw [hma, hprojQ_v, hu0, if_pos h00]
                      · by_cases hu1 : u' = a₁
                        · have hma : M.alpha (embD v u') = (v, 1) := by rw [hu1]; exact ha1_inv
                          rw [hma, hprojQ_v, hu1, if_pos h10']
                        · by_cases hu2 : u' = a₂
                          · have hma : M.alpha (embD v u') = (v, 2) := by rw [hu2]; exact ha2_inv
                            rw [hma, hprojQ_v, hu2, if_pos h22]
                          · by_cases hu3 : u' = a₃
                            · have hma : M.alpha (embD v u') = (v, 3) := by rw [hu3]; exact ha3_inv
                              rw [hma, hprojQ_v, hu3, if_pos h32']
                            · have hma : M.alpha (embD v u') = embD v (M'.alpha u') := by
                                simp [M', α'Fun, hu0, hu1, hu2, hu3, embD]
                              rw [hma, hprojQ_emb]
                              have hstep : SameComp4 M' u' (M'.alpha u') :=
                                Relation.EqvGen.rel _ _ (Or.inr rfl)
                              have hiff : (SameComp4 M' u' a₀ ∨ SameComp4 M' u' a₂) ↔
                                  (SameComp4 M' (M'.alpha u') a₀ ∨
                                   SameComp4 M' (M'.alpha u') a₂) :=
                                ⟨fun h => h.elim
                                  (fun h0 => Or.inl (Relation.EqvGen.trans _ _ _
                                    (Relation.EqvGen.symm _ _ hstep) h0))
                                  (fun h2 => Or.inr (Relation.EqvGen.trans _ _ _
                                    (Relation.EqvGen.symm _ _ hstep) h2)),
                                 fun h => h.elim
                                  (fun h0 => Or.inl (Relation.EqvGen.trans _ _ _ hstep h0))
                                  (fun h2 => Or.inr (Relation.EqvGen.trans _ _ _ hstep h2))⟩
                              by_cases h02 : SameComp4 M' u' a₀ ∨ SameComp4 M' u' a₂
                              · rw [if_pos h02, if_pos (hiff.mp h02)]
                              · rw [if_neg h02, if_neg (mt hiff.mpr h02)]
                                exact congr_arg some (Quotient.sound hstep)
                | refl _ => rfl
                | symm _ _ _ ih => exact ih.symm
                | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
              have heq := hprojQ _ _ h
              simp only [projQ, embD, dif_neg x.1.2, dif_neg y.1.2] at heq
              by_cases hx : SameComp4 M' x a₀ ∨ SameComp4 M' x a₂
              · rw [if_pos hx] at heq
                by_cases hy : SameComp4 M' y a₀ ∨ SameComp4 M' y a₂
                · exact Or.inr ⟨hx, hy⟩
                · rw [if_neg hy] at heq; exact absurd heq (by simp)
              · rw [if_neg hx] at heq
                by_cases hy : SameComp4 M' y a₀ ∨ SameComp4 M' y a₂
                · rw [if_pos hy] at heq; exact absurd heq (by simp)
                · rw [if_neg hy] at heq
                  exact Or.inl (Quotient.exact (Option.some.inj heq))
            · rintro (hxy | ⟨hx, hy⟩)
              · exact hcomp_imp x y hxy
              · have ha0v : SameComp4 M (embD v a₀) (v, 0) :=
                  Relation.EqvGen.rel _ _ (Or.inr ha0_inv)
                have ha2v : SameComp4 M (embD v a₂) (v, 0) :=
                  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ha2_inv))
                    (sameComp4_vertex M v 2 0)
                have hxv : SameComp4 M (embD v x) (v, 0) :=
                  hx.elim (fun h => Relation.EqvGen.trans _ _ _ (hcomp_imp _ _ h) ha0v)
                    (fun h => Relation.EqvGen.trans _ _ _ (hcomp_imp _ _ h) ha2v)
                have hyv : SameComp4 M (embD v y) (v, 0) :=
                  hy.elim (fun h => Relation.EqvGen.trans _ _ _ (hcomp_imp _ _ h) ha0v)
                    (fun h => Relation.EqvGen.trans _ _ _ (hcomp_imp _ _ h) ha2v)
                exact Relation.EqvGen.trans _ _ _ hxv (Relation.EqvGen.symm _ _ hyv)
          unfold compCount4
          have heqv : Quotient (connSetoid4 M') ≃ Option (Quotient (connSetoid4 M)) :=
            { toFun := Quotient.lift (fun d =>
                if SameComp4 M' d a₂ then none
                else some (Quotient.mk (connSetoid4 M) (embD v d))) (by
                intro x y hxy
                have hiff : SameComp4 M' x a₂ ↔ SameComp4 M' y a₂ :=
                  ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) h,
                   fun h => Relation.EqvGen.trans _ _ _ hxy h⟩
                by_cases hx : SameComp4 M' x a₂
                · rw [if_pos hx, if_pos (hiff.mp hx)]
                · rw [if_neg hx, if_neg (mt hiff.mpr hx)]
                  exact congr_arg some (Quotient.sound (hcomp_imp x y hxy)))
              invFun := fun o =>
                match o with
                | none => Quotient.mk (connSetoid4 M') a₂
                | some q => Quotient.lift (fun z =>
                    if hz : z.1 = v then Quotient.mk (connSetoid4 M') a₀
                    else if SameComp4 M' (⟨z.1, hz⟩, z.2) a₂ then
                      Quotient.mk (connSetoid4 M') a₀
                    else Quotient.mk (connSetoid4 M') (⟨z.1, hz⟩, z.2)) (by
                    intro z₁ z₂ h12
                    rcases z₁ with ⟨w₁, i₁⟩
                    rcases z₂ with ⟨w₂, i₂⟩
                    dsimp only
                    have ha0v : SameComp4 M (embD v a₀) (v, 0) :=
                      Relation.EqvGen.rel _ _ (Or.inr ha0_inv)
                    by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
                    · subst w₁; subst w₂; rw [dif_pos rfl, dif_pos rfl]
                    · subst w₁; rw [dif_pos rfl, dif_neg h2]
                      have hz1 : SameComp4 M (embD v a₀) (v, i₁) :=
                        Relation.EqvGen.trans _ _ _ ha0v (sameComp4_vertex M v 0 i₁)
                      have hm := (hM_iff a₀ (⟨w₂, h2⟩, i₂)).mp
                        (Relation.EqvGen.trans _ _ _ hz1 h12)
                      by_cases h2a : SameComp4 M' (⟨w₂, h2⟩, i₂) a₂
                      · rw [if_pos h2a]
                      · rw [if_neg h2a]; apply Quotient.sound
                        rcases hm with h | ⟨_, h | h⟩
                        · exact h
                        · exact Relation.EqvGen.symm _ _ h
                        · exact (h2a h).elim
                    · subst w₂; rw [dif_neg h1, dif_pos rfl]
                      have hz2 : SameComp4 M (v, i₂) (embD v a₀) :=
                        Relation.EqvGen.trans _ _ _ (sameComp4_vertex M v i₂ 0)
                          (Relation.EqvGen.symm _ _ ha0v)
                      have hm := (hM_iff (⟨w₁, h1⟩, i₁) a₀).mp
                        (Relation.EqvGen.trans _ _ _ h12 hz2)
                      by_cases h1a : SameComp4 M' (⟨w₁, h1⟩, i₁) a₂
                      · rw [if_pos h1a]
                      · rw [if_neg h1a]; apply Quotient.sound
                        rcases hm with h | ⟨h | h, _⟩
                        · exact h
                        · exact h
                        · exact (h1a h).elim
                    · rw [dif_neg h1, dif_neg h2]
                      have hm := (hM_iff (⟨w₁, h1⟩, i₁) (⟨w₂, h2⟩, i₂)).mp h12
                      by_cases h1a : SameComp4 M' (⟨w₁, h1⟩, i₁) a₂ <;>
                        by_cases h2a : SameComp4 M' (⟨w₂, h2⟩, i₂) a₂
                      · rw [if_pos h1a, if_pos h2a]
                      · rw [if_pos h1a, if_neg h2a]; apply Quotient.sound
                        rcases hm with h | ⟨_, h | h⟩
                        · exact (h2a (Relation.EqvGen.trans _ _ _
                            (Relation.EqvGen.symm _ _ h) h1a)).elim
                        · exact Relation.EqvGen.symm _ _ h
                        · exact (h2a h).elim
                      · rw [if_neg h1a, if_pos h2a]; apply Quotient.sound
                        rcases hm with h | ⟨h | h, _⟩
                        · exact (h1a (Relation.EqvGen.trans _ _ _ h h2a)).elim
                        · exact h
                        · exact (h1a h).elim
                      · rw [if_neg h1a, if_neg h2a]; apply Quotient.sound
                        rcases hm with h | ⟨h | h, h' | h'⟩
                        · exact h
                        · exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h')
                        · exact (h2a h').elim
                        · exact (h1a h).elim
                        · exact (h1a h).elim) q
              left_inv := fun q => by
                induction q using Quotient.ind with
                | _ d =>
                  rcases d with ⟨⟨w, hw⟩, i⟩
                  dsimp
                  by_cases hd : SameComp4 M' (⟨w, hw⟩, i) a₂
                  · rw [if_pos hd]; exact Quotient.sound (Relation.EqvGen.symm _ _ hd)
                  · rw [if_neg hd]
                    simp only [Quotient.lift_mk, embD, dif_neg hw, if_neg hd]
              right_inv := fun o => by
                cases o with
                | none => simp [SameComp4, connSetoid4]
                | some q =>
                  induction q using Quotient.ind with
                  | _ z =>
                    rcases z with ⟨w, i⟩
                    dsimp
                    by_cases hz : w = v
                    · subst w; rw [dif_pos rfl]; dsimp
                      rw [if_neg hc02]; apply congr_arg some; apply Quotient.sound
                      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ha0_inv))
                        (sameComp4_vertex M v 0 i)
                    · rw [dif_neg hz]
                      by_cases hza : SameComp4 M' (⟨w, hz⟩, i) a₂
                      · rw [if_pos hza]; dsimp; rw [if_neg hc02]
                        apply congr_arg some; apply Quotient.sound
                        exact (hM_iff a₀ (⟨w, hz⟩, i)).mpr
                          (Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr hza⟩)
                      · rw [if_neg hza]; dsimp; rw [if_neg hza]; rfl }
          rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option,
            ← Nat.card_eq_fintype_card]
        refine ⟨by omega, fun heq => ?_⟩
        rcases hcb' (by omega) with ⟨col', hphi', halpha'⟩
        -- Flip `col'` on the component of `a₂` in `M'` if `col' a₂ ≠ col' a₀`.
        let col'' (d : V' × Fin 4) : Bool :=
          if SameComp4 M' a₂ d then (if col' a₂ = col' a₀ then col' d else !col' d)
          else col' d
        have h20 : col'' a₂ = col'' a₀ := by
          have ha2 : SameComp4 M' a₂ a₂ := Relation.EqvGen.refl _
          have ha0 : ¬ SameComp4 M' a₂ a₀ := fun h => hc02 (Relation.EqvGen.symm _ _ h)
          simp only [col'', if_pos ha2, if_neg ha0]
          by_cases h : col' a₂ = col' a₀
          · simp [h]
          · rw [if_neg h]; cases h1 : col' a₂ <;> cases h2 : col' a₀ <;> simp_all
        have hphi'' : ∀ d, col'' (phi4 M' d) = col'' d := by
          intro d
          have hstep : SameComp4 M' d (phi4 M' d) :=
            sameOrb_phi4_imp_sameComp4 M' (Relation.EqvGen.rel _ _ rfl)
          have hiff : SameComp4 M' a₂ (phi4 M' d) ↔ SameComp4 M' a₂ d :=
            ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hstep),
             fun h => Relation.EqvGen.trans _ _ _ h hstep⟩
          by_cases h : SameComp4 M' a₂ d
          · simp only [col'', if_pos h, if_pos (hiff.mpr h), hphi' d]
          · simp only [col'', if_neg h, if_neg (mt hiff.mp h), hphi' d]
        have halpha'' : ∀ d, col'' (M'.alpha d) = !col'' d := by
          intro d
          have hstep : SameComp4 M' d (M'.alpha d) := Relation.EqvGen.rel _ _ (Or.inr rfl)
          have hiff : SameComp4 M' a₂ (M'.alpha d) ↔ SameComp4 M' a₂ d :=
            ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hstep),
             fun h => Relation.EqvGen.trans _ _ _ h hstep⟩
          by_cases h : SameComp4 M' a₂ d
          · simp only [col'', if_pos h, if_pos (hiff.mpr h), halpha' d]
            by_cases hc : col' a₂ = col' a₀ <;> simp [hc]
          · simp only [col'', if_neg h, if_neg (mt hiff.mp h), halpha' d]
        exact lift_col col'' hphi'' halpha'' h20

/-! ### Section 3: Checkerboard graphs, state-circle dichotomy, and adequacy bijection -/

/-- A multigraph on finite vertex type `V` with edge set `Fin n`. -/
structure MGraph (V : Type) (n : ℕ) where
  u : Fin n → V
  v : Fin n → V

def mgRel {V : Type} {n : ℕ} (H : MGraph V n) (S : Finset (Fin n)) (x y : V) : Prop :=
  ∃ e ∈ S, (H.u e = x ∧ H.v e = y) ∨ (H.u e = y ∧ H.v e = x)

def mgSetoid {V : Type} {n : ℕ} (H : MGraph V n) (S : Finset (Fin n)) : Setoid V :=
  ⟨Relation.EqvGen (mgRel H S), Relation.EqvGen.is_equivalence _⟩

def mgSameComp {V : Type} {n : ℕ} (H : MGraph V n) (S : Finset (Fin n)) (x y : V) : Prop :=
  (mgSetoid H S).r x y

def mgCompCount {V : Type} {n : ℕ} (H : MGraph V n) (S : Finset (Fin n)) : ℕ :=
  Nat.card (Quotient (mgSetoid H S))

lemma mgSameComp_mono {V : Type} {n : ℕ} (H : MGraph V n) {S T : Finset (Fin n)}
    (hST : S ⊆ T) {x y : V} (h : mgSameComp H S x y) : mgSameComp H T x y := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨e, he, h⟩
    exact Relation.EqvGen.rel _ _ ⟨e, hST he, h⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma mgCompCount_empty {V : Type} [Fintype V] {n : ℕ} (H : MGraph V n) :
    mgCompCount H ∅ = Fintype.card V := by
  unfold mgCompCount
  have heqv : Quotient (mgSetoid H ∅) ≃ V :=
    { toFun := Quotient.lift id (by
        intro x y h
        induction h with
        | rel _ _ hr => rcases hr with ⟨e, he, _⟩; exact (Finset.notMem_empty e he).elim
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      invFun := Quotient.mk _
      left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card]

lemma mgCompCount_insert_same {V : Type} [Fintype V] {n : ℕ} (H : MGraph V n)
    (S : Finset (Fin n)) (e : Fin n) (hs : mgSameComp H S (H.u e) (H.v e)) :
    mgCompCount H (insert e S) = mgCompCount H S := by
  unfold mgCompCount
  have hiff : ∀ x y, mgSameComp H (insert e S) x y ↔ mgSameComp H S x y := by
    intro x y
    refine ⟨fun h => ?_, mgSameComp_mono H (Finset.subset_insert e S)⟩
    induction h with
    | rel a b hab =>
      rcases hab with ⟨e', he', hr⟩
      rcases Finset.mem_insert.mp he' with rfl | heS
      · rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs
        · exact Relation.EqvGen.symm _ _ hs
      · exact Relation.EqvGen.rel _ _ ⟨e', heS, hr⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  apply Nat.card_congr
  exact
    { toFun := Quotient.lift (Quotient.mk _) (fun x y h => Quotient.sound ((hiff x y).mp h))
      invFun := Quotient.lift (Quotient.mk _) (fun x y h => Quotient.sound ((hiff x y).mpr h))
      left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
      right_inv := fun q => by induction q using Quotient.ind with | _ x => rfl }

lemma mgCompCount_insert_diff {V : Type} [Fintype V] {n : ℕ} (H : MGraph V n)
    (S : Finset (Fin n)) (e : Fin n) (hd : ¬ mgSameComp H S (H.u e) (H.v e)) :
    mgCompCount H (insert e S) + 1 = mgCompCount H S := by
  classical
  have hiff : ∀ x y, mgSameComp H (insert e S) x y ↔
      mgSameComp H S x y ∨
        ((mgSameComp H S x (H.u e) ∨ mgSameComp H S x (H.v e)) ∧
          (mgSameComp H S y (H.u e) ∨ mgSameComp H S y (H.v e))) := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with ⟨e', he', hr⟩
        rcases Finset.mem_insert.mp he' with rfl | heS
        · rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
          · exact Or.inr ⟨Or.inr (Relation.EqvGen.refl _), Or.inl (Relation.EqvGen.refl _)⟩
        · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e', heS, hr⟩)
      | refl _ => exact Or.inl (Relation.EqvGen.refl _)
      | symm _ _ _ ih =>
        rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr ⟨h2, h1⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨ha, hb⟩ <;> rcases ih2 with h2 | ⟨hb', hc⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr ⟨hb'.elim (fun t => Or.inl (Relation.EqvGen.trans _ _ _ h1 t))
            (fun t => Or.inr (Relation.EqvGen.trans _ _ _ h1 t)), hc⟩
        · exact Or.inr ⟨ha, hb.elim
            (fun t => Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) t))
            (fun t => Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) t))⟩
        · exact Or.inr ⟨ha, hc⟩
    · rintro (h | ⟨hx, hy⟩)
      · exact mgSameComp_mono H (Finset.subset_insert e S) h
      · have huv : mgSameComp H (insert e S) (H.u e) (H.v e) :=
          Relation.EqvGen.rel _ _ ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩
        have hxu : mgSameComp H (insert e S) x (H.u e) :=
          hx.elim (mgSameComp_mono H (Finset.subset_insert e S))
            (fun t => Relation.EqvGen.trans _ _ _ (mgSameComp_mono H (Finset.subset_insert e S) t)
              (Relation.EqvGen.symm _ _ huv))
        have hyu : mgSameComp H (insert e S) y (H.u e) :=
          hy.elim (mgSameComp_mono H (Finset.subset_insert e S))
            (fun t => Relation.EqvGen.trans _ _ _ (mgSameComp_mono H (Finset.subset_insert e S) t)
              (Relation.EqvGen.symm _ _ huv))
        exact Relation.EqvGen.trans _ _ _ hxu (Relation.EqvGen.symm _ _ hyu)
  unfold mgCompCount
  have heqv : Quotient (mgSetoid H S) ≃ Option (Quotient (mgSetoid H (insert e S))) :=
    { toFun := Quotient.lift (fun x =>
        if mgSameComp H S x (H.v e) then none
        else some (Quotient.mk (mgSetoid H (insert e S)) x)) (by
        intro x y hxy
        have hi : mgSameComp H S x (H.v e) ↔ mgSameComp H S y (H.v e) :=
          ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) h,
           fun h => Relation.EqvGen.trans _ _ _ hxy h⟩
        by_cases hx : mgSameComp H S x (H.v e)
        · rw [if_pos hx, if_pos (hi.mp hx)]
        · rw [if_neg hx, if_neg (mt hi.mpr hx)]
          exact congr_arg some (Quotient.sound (mgSameComp_mono H (Finset.subset_insert e S) hxy)))
      invFun := fun o =>
        match o with
        | none => Quotient.mk (mgSetoid H S) (H.v e)
        | some q => Quotient.lift (fun x =>
            if mgSameComp H S x (H.v e) then Quotient.mk (mgSetoid H S) (H.u e)
            else Quotient.mk (mgSetoid H S) x) (by
            intro x y hxy
            have hm := (hiff x y).mp hxy
            by_cases hx : mgSameComp H S x (H.v e) <;> by_cases hy : mgSameComp H S y (H.v e)
            · rw [if_pos hx, if_pos hy]
            · rw [if_pos hx, if_neg hy]; apply Quotient.sound
              rcases hm with h | ⟨_, h | h⟩
              · exact (hy (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hx)).elim
              · exact Relation.EqvGen.symm _ _ h
              · exact (hy h).elim
            · rw [if_neg hx, if_pos hy]; apply Quotient.sound
              rcases hm with h | ⟨h | h, _⟩
              · exact (hx (Relation.EqvGen.trans _ _ _ h hy)).elim
              · exact h
              · exact (hx h).elim
            · rw [if_neg hx, if_neg hy]; apply Quotient.sound
              rcases hm with h | ⟨h | h, h' | h'⟩
              · exact h
              · exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h')
              · exact (hy h').elim
              · exact (hx h).elim
              · exact (hx h).elim) q
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ x =>
          dsimp
          by_cases hx : mgSameComp H S x (H.v e)
          · rw [if_pos hx]; exact Quotient.sound (Relation.EqvGen.symm _ _ hx)
          · rw [if_neg hx]; dsimp; rw [if_neg hx]
      right_inv := fun o => by
        cases o with
        | none => simp [mgSameComp, mgSetoid]
        | some q =>
          induction q using Quotient.ind with
          | _ x =>
            dsimp
            by_cases hx : mgSameComp H S x (H.v e)
            · rw [if_pos hx]; dsimp; rw [if_neg hd]
              apply congr_arg some; apply Quotient.sound
              exact (hiff (H.u e) x).mpr
                (Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr hx⟩)
            · rw [if_neg hx]; dsimp; rw [if_neg hx] }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card (α := Option _), Fintype.card_option,
    ← Nat.card_eq_fintype_card]

/-- Flipping a single crossing `e` cannot yield no self-loop at `e` in BOTH `σ` and `flip σ e`. -/
lemma not_both_no_loop {n : ℕ} (G : PlanarLinkShadow n) (σ : Fin n → Bool) (e : Fin n) :
    ¬ (¬ SameStateCircle G σ (e, 0) (e, 2) ∧
       ¬ SameStateCircle G (Function.update σ e (!σ e)) (e, 0) (e, 2)) := by
  rintro ⟨h1, h2⟩
  let σ' := Function.update σ e (!σ e)
  have hres_invol : ∀ τ : Fin n → Bool, Function.Involutive (resolveDart τ) := by
    intro τ d
    rcases d with ⟨w, i⟩
    cases hτ : τ w <;> rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [resolveDart, hτ]
  let sPerm : Equiv.Perm (Fin n × Fin 4) := (hres_invol σ).toPerm (resolveDart σ)
  -- Follow `t = sPerm * G.alpha` from `(e, 0)` to its first return to `{e} × Fin 4`.
  let t : Equiv.Perm (Fin n × Fin 4) := sPerm * G.alpha
  have ht_apply : ∀ d, t d = resolveDart σ (G.alpha d) := fun _ => rfl
  have ht_pos : 0 < orderOf t := orderOf_pos t
  have hex : ∃ k : ℕ, 0 < k ∧ ((t ^ k) (e, 0)).1 = e :=
    ⟨orderOf t, ht_pos, by rw [pow_orderOf_eq_one]; rfl⟩
  let k₀ := Nat.find hex
  have hk₀_pos : 0 < k₀ := (Nat.find_spec hex).1
  have hk₀_e : ((t ^ k₀) (e, 0)).1 = e := (Nat.find_spec hex).2
  have hk₀_min : ∀ j, 0 < j → j < k₀ → ((t ^ j) (e, 0)).1 ≠ e :=
    fun j hj hlt h => Nat.find_min hex hlt ⟨hj, h⟩
  -- Look at `d_out := G.alpha ((t ^ (k₀ - 1)) (e, 0))`!
  -- Since `t ((t ^ (k₀ - 1)) (e, 0)) = resolveDart σ d_out = (t ^ k₀) (e, 0)` has `.1 = e`,
  -- and `resolveDart σ` preserves `.1`, we have `d_out.1 = e`!
  let prev := (t ^ (k₀ - 1)) (e, 0)
  let d_out := G.alpha prev
  have hres_fst : ∀ (τ : Fin n → Bool) (d : Fin n × Fin 4), (resolveDart τ d).1 = d.1 := by
    intro τ ⟨w, i⟩; unfold resolveDart; cases τ w <;> fin_cases i <;> rfl
  have hd_out_e : d_out.1 = e := by
    have h1 : resolveDart σ d_out = (t ^ k₀) (e, 0) := by
      change t ((t ^ (k₀ - 1)) (e, 0)) = _
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk₀_pos]
    rw [← hres_fst σ d_out, h1, hk₀_e]
  -- `(e, 0)` reaches `d_out` in both `σ` and `σ'` without applying `resolveDart` at `e`.
  have hconn_both : ∀ τ : Fin n → Bool, (∀ w, w ≠ e → τ w = σ w) →
      SameStateCircle G τ (e, 0) d_out := by
    intro τ hτ
    have hprev : ∀ j, j ≤ k₀ - 1 → SameStateCircle G τ (e, 0) ((t ^ j) (e, 0)) := by
      intro j hj
      induction j with
      | zero => exact Relation.EqvGen.refl _
      | succ j ih =>
        have hstep1 : SameStateCircle G τ ((t ^ j) (e, 0)) (G.alpha ((t ^ j) (e, 0))) :=
          Relation.EqvGen.rel _ _ (Or.inr rfl)
        have hne_e : (G.alpha ((t ^ j) (e, 0))).1 ≠ e := by
          have hj1 : 0 < j + 1 := Nat.succ_pos j
          have hj2 : j + 1 < k₀ := by omega
          have := hk₀_min (j + 1) hj1 hj2
          rw [pow_succ', Equiv.Perm.mul_apply, ht_apply, hres_fst] at this
          exact this
        have hres_eq : resolveDart τ (G.alpha ((t ^ j) (e, 0))) =
            resolveDart σ (G.alpha ((t ^ j) (e, 0))) := by
          unfold resolveDart; rw [hτ _ hne_e]
        have hstep2 : SameStateCircle G τ (G.alpha ((t ^ j) (e, 0))) ((t ^ (j + 1)) (e, 0)) := by
          rw [pow_succ', Equiv.Perm.mul_apply, ht_apply, ← hres_eq]
          exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        exact Relation.EqvGen.trans _ _ _ (ih (by omega))
          (Relation.EqvGen.trans _ _ _ hstep1 hstep2)
    exact Relation.EqvGen.trans _ _ _ (hprev (k₀ - 1) (le_refl _))
      (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have hc1 : SameStateCircle G σ (e, 0) d_out := hconn_both σ (fun _ _ => rfl)
  have hc2 : SameStateCircle G σ' (e, 0) d_out :=
    hconn_both σ' (fun w hw => Function.update_of_ne hw _ σ)
  -- Show `d_out ≠ (e, 0)`!
  have hd_out_ne0 : d_out ≠ (e, 0) := by
    intro h0
    by_cases hk1 : k₀ = 1
    · have hp1 : prev = (e, 0) := by simp [prev, hk1]
      change G.alpha prev = (e, 0) at h0
      rw [hp1] at h0
      exact G.alpha_no_fixed (e, 0) h0
    · -- Dihedral reflection `G.alpha * t = t⁻¹ * G.alpha` forces a fixed point of `G.alpha`
      -- or `resolveDart σ` at the midpoint of the return path, contradicting fixed-point-freeness.
      have hno_fix_s : ∀ d, resolveDart σ d ≠ d := by
        rintro ⟨w, i⟩ h
        unfold resolveDart at h
        cases hσ : σ w <;> rw [hσ] at h <;>
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          (have hs := congr_arg Prod.snd h; dsimp at hs; revert hs; decide)
      have ht_inv : ∀ x, t⁻¹ x = G.alpha (sPerm x) := by
        intro x
        apply t.injective
        change t (t.symm x) = sPerm (G.alpha (G.alpha (sPerm x)))
        rw [Equiv.apply_symm_apply, G.alpha_involutive]
        exact (hres_invol σ x).symm
      have hconj : ∀ j : ℕ, G.alpha ((t ^ j) (e, 0)) = (t⁻¹ ^ j) (G.alpha (e, 0)) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ' t j, pow_succ' t⁻¹ j, Equiv.Perm.mul_apply t, Equiv.Perm.mul_apply t⁻¹,
            ← ih, ht_inv]
          rfl
      have hrev : (t ^ (k₀ - 1)) (e, 0) = G.alpha (e, 0) := by
        have := congr_arg G.alpha h0; simpa [d_out, G.alpha_involutive _] using this
      -- Even `k₀ - 1 = 2r` fixes `G.alpha`; odd `k₀ - 1 = 2r + 1` fixes `resolveDart σ`.
      have hpow_inv : ∀ r : ℕ, (t ^ r) ((t⁻¹ ^ r) (G.alpha (e, 0))) = G.alpha (e, 0) := by
        intro r; rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel]; rfl
      rcases Nat.even_or_odd (k₀ - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hmid : G.alpha ((t ^ r) (e, 0)) = (t ^ r) (e, 0) := by
          have h1 : (t ^ (r + r)) (e, 0) = G.alpha (e, 0) := by rw [← hr]; exact hrev
          rw [pow_add, Equiv.Perm.mul_apply] at h1
          have h2 : (t ^ r) (e, 0) = (t⁻¹ ^ r) (G.alpha (e, 0)) := by
            apply (t ^ r).injective; rw [h1, hpow_inv]
          rw [hconj r, ← h2]
        exact G.alpha_no_fixed _ hmid
      · have hmid : resolveDart σ (G.alpha ((t ^ r) (e, 0))) = G.alpha ((t ^ r) (e, 0)) := by
          have h1 : (t ^ (2 * r + 1)) (e, 0) = G.alpha (e, 0) := by rw [← hr]; exact hrev
          have h2 : (t ^ (r + 1)) (e, 0) = (t⁻¹ ^ r) (G.alpha (e, 0)) := by
            apply (t ^ r).injective
            rw [hpow_inv, ← Equiv.Perm.mul_apply, ← pow_add]
            have : r + (r + 1) = 2 * r + 1 := by omega
            rw [this]; exact h1
          rw [← hconj r] at h2
          rw [pow_succ', Equiv.Perm.mul_apply] at h2
          exact h2
        exact hno_fix_s _ hmid
  -- Now `d_out = (e, i)` with `i ∈ {1, 2, 3}`!
  rcases hd_out : d_out with ⟨w_out, i_out⟩
  have hw_out : w_out = e := by rw [← hd_out_e, hd_out]
  subst w_out
  have hi_ne0 : i_out ≠ 0 := fun h => hd_out_ne0 (hd_out.trans (Prod.ext rfl h))
  rw [hd_out] at hc1 hc2
  rcases fin4_cases i_out with rfl | rfl | rfl | rfl
  · exact (hi_ne0 rfl).elim
  · -- `d_out = (e, 1)`: in whichever of `σ, σ'` has `true` at `e`, `resolveDart` pairs `(1, 2)`!
    cases hσe : σ e
    · have hσ'e : σ' e = true := by simp [σ', hσe]
      have h12 : SameStateCircle G σ' (e, 1) (e, 2) :=
        Relation.EqvGen.rel _ _ (Or.inl (by simp [resolveDart, hσ'e]))
      exact h2 (Relation.EqvGen.trans _ _ _ hc2 h12)
    · have h12 : SameStateCircle G σ (e, 1) (e, 2) :=
        Relation.EqvGen.rel _ _ (Or.inl (by simp [resolveDart, hσe]))
      exact h1 (Relation.EqvGen.trans _ _ _ hc1 h12)
  · -- `d_out = (e, 2)`: direct contradiction with `h1`!
    exact h1 hc1
  · -- `d_out = (e, 3)`: in whichever of `σ, σ'` has `false` at `e`, `resolveDart` pairs `(3, 2)`!
    cases hσe : σ e
    · have h32 : SameStateCircle G σ (e, 3) (e, 2) :=
        Relation.EqvGen.rel _ _ (Or.inl (by simp [resolveDart, hσe]))
      exact h1 (Relation.EqvGen.trans _ _ _ hc1 h32)
    · have hσ'e : σ' e = false := by simp [σ', hσe]
      have h32 : SameStateCircle G σ' (e, 3) (e, 2) :=
        Relation.EqvGen.rel _ _ (Or.inl (by simp [resolveDart, hσ'e]))
      exact h2 (Relation.EqvGen.trans _ _ _ hc2 h32)

/-! ### Section 4: Graph-theoretic adequacy set bound `n * |A(H)| ≤ 2 * 2^n` -/

def IsAdequateEdgeSet {V : Type} {n : ℕ} (H : MGraph V n) (S : Finset (Fin n)) : Prop :=
  (∀ e ∈ S, mgSameComp H (S.erase e) (H.u e) (H.v e)) ∧
  (∀ e ∉ S, ¬ mgSameComp H S (H.u e) (H.v e))

open Classical in
lemma adequateEdgeSet_overlap_le_two {V : Type} {n : ℕ} (H : MGraph V n) (T : Finset (Fin n)) :
    (Finset.univ.filter (fun e : Fin n =>
      IsAdequateEdgeSet H (symmDiff T {e}))).card ≤ 2 := by
  classical
  have h_in : ∀ e₁ ∈ T, ∀ e₂ ∈ T,
      IsAdequateEdgeSet H (symmDiff T {e₁}) →
      IsAdequateEdgeSet H (symmDiff T {e₂}) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ h1 h2
    by_contra hne
    have hsd1 : symmDiff T {e₁} = T.erase e₁ := by
      ext x; simp [Finset.mem_symmDiff, Finset.mem_erase]
      by_cases hx : x = e₁ <;> simp [hx, he₁]
    have hsd2 : symmDiff T {e₂} = T.erase e₂ := by
      ext x; simp [Finset.mem_symmDiff, Finset.mem_erase]
      by_cases hx : x = e₂ <;> simp [hx, he₂]
    rw [hsd1] at h1; rw [hsd2] at h2
    have he1_not : e₁ ∉ T.erase e₁ := Finset.notMem_erase e₁ T
    have hnot_conn : ¬ mgSameComp H (T.erase e₁) (H.u e₁) (H.v e₁) := h1.2 e₁ he1_not
    have he1_in2 : e₁ ∈ T.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁⟩
    have hconn2 : mgSameComp H ((T.erase e₂).erase e₁) (H.u e₁) (H.v e₁) := h2.1 e₁ he1_in2
    have hsub : (T.erase e₂).erase e₁ ⊆ T.erase e₁ := by
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_of_mem_erase hx.2⟩
    exact hnot_conn (mgSameComp_mono H hsub hconn2)
  have h_out : ∀ e₁ ∉ T, ∀ e₂ ∉ T,
      IsAdequateEdgeSet H (symmDiff T {e₁}) →
      IsAdequateEdgeSet H (symmDiff T {e₂}) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ h1 h2
    by_contra hne
    have hsd1 : symmDiff T {e₁} = insert e₁ T := by
      ext x; simp [Finset.mem_symmDiff]
      by_cases hx : x = e₁ <;> simp [hx, he₁]
    have hsd2 : symmDiff T {e₂} = insert e₂ T := by
      ext x; simp [Finset.mem_symmDiff]
      by_cases hx : x = e₂ <;> simp [hx, he₂]
    rw [hsd1] at h1; rw [hsd2] at h2
    have hconn1 : mgSameComp H ((insert e₁ T).erase e₁) (H.u e₁) (H.v e₁) :=
      h1.1 e₁ (Finset.mem_insert_self e₁ T)
    rw [Finset.erase_insert he₁] at hconn1
    have he1_not2 : e₁ ∉ insert e₂ T := by simp [hne, he₁]
    have hnot_conn2 : ¬ mgSameComp H (insert e₂ T) (H.u e₁) (H.v e₁) := h2.2 e₁ he1_not2
    exact hnot_conn2 (mgSameComp_mono H (Finset.subset_insert e₂ T) hconn1)
  let F := Finset.univ.filter (fun e : Fin n => IsAdequateEdgeSet H (symmDiff T {e}))
  let F1 := F.filter (fun e => e ∈ T)
  let F2 := F.filter (fun e => e ∉ T)
  have hF1 : F1.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    simp only [F1, F, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h_in a ha.2 b hb.2 ha.1 hb.1)
  have hF2 : F2.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    simp only [F2, F, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h_out a ha.2 b hb.2 ha.1 hb.1)
  have hpart : F.card = F1.card + F2.card := by
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : F1 ∪ F2 = F := by
      ext x; simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
      by_cases hx : x ∈ T <;> simp [hx]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change F.card ≤ 2
  omega

open Classical in
lemma adequateEdgeSet_card_bound {V : Type} {n : ℕ} (H : MGraph V n) :
    n * (Finset.univ.filter (fun S : Finset (Fin n) => IsAdequateEdgeSet H S)).card ≤
      2 * 2 ^ n := by
  classical
  let A := Finset.univ.filter (fun S : Finset (Fin n) => IsAdequateEdgeSet H S)
  let P := (Finset.univ : Finset (Finset (Fin n) × Fin n)).filter
    (fun p => IsAdequateEdgeSet H p.1)
  let Q := (Finset.univ : Finset (Finset (Fin n) × Fin n)).filter
    (fun p => IsAdequateEdgeSet H (symmDiff p.1 {p.2}))
  have hP_card : P.card = n * A.card := by
    have hprod : P = A ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨S, e⟩; simp [P, A]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (symmDiff p.1 {p.2}, p.2)) ?_ ?_ ?_
    · rintro ⟨S, e⟩ hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [symmDiff_symmDiff_cancel_right]
    · rintro ⟨S₁, e₁⟩ _ ⟨S₂, e₂⟩ _ heq
      have he : e₁ = e₂ := congr_arg Prod.snd heq
      subst he
      have hs : symmDiff S₁ {e₁} = symmDiff S₂ {e₁} := congr_arg Prod.fst heq
      have := congr_arg (fun X => symmDiff X {e₁}) hs
      simp only [symmDiff_symmDiff_cancel_right] at this
      exact Prod.ext this rfl
    · rintro ⟨T, e⟩ hq
      refine ⟨(symmDiff T {e}, e), ?_, ?_⟩
      · simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
      · simp
  have hQ_le : Q.card ≤ 2 * 2 ^ n := by
    have hsum : Q.card = ∑ T : Finset (Fin n),
        (Finset.univ.filter (fun e : Fin n => IsAdequateEdgeSet H (symmDiff T {e}))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨T, e⟩ hq
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hq ⊢
        exact hq
      · rintro ⟨T₁, e₁⟩ _ ⟨T₂, e₂⟩ _ h
        exact Prod.ext (congr_arg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
      · rintro ⟨T, e⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        exact ⟨(T, e), by simp [Q, hs], rfl⟩
    rw [hsum]
    calc ∑ T : Finset (Fin n),
          (Finset.univ.filter (fun e : Fin n => IsAdequateEdgeSet H (symmDiff T {e}))).card
        ≤ ∑ _T : Finset (Fin n), 2 :=
          Finset.sum_le_sum fun T _ => adequateEdgeSet_overlap_le_two H T
      _ = (Finset.univ : Finset (Finset (Fin n))).card * 2 := by simp
      _ = 2 * 2 ^ n := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, mul_comm]
  change n * A.card ≤ 2 * 2 ^ n
  omega

/-! ### Section 5: Main bound `semiAdequateFrac G ≤ 4 / n` and disproof of `main` -/

lemma planarLinkShadow_pos {n : ℕ} (G : PlanarLinkShadow n) : 0 < n := by
  classical
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  have hfc : faceCount G.alpha = 0 := by
    unfold faceCount
    have : IsEmpty (Quotient (faceSetoid G.alpha)) :=
      ⟨Quotient.ind (fun d => Fin.elim0 d.1)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have := G.planar
  omega

lemma semiAdequateFrac_le_four_div {n : ℕ} (G : PlanarLinkShadow n) :
    semiAdequateFrac G ≤ (4 : ℝ) / (n : ℝ) := by
  classical
  have hn_pos : 0 < n := planarLinkShadow_pos G
  -- Wrap `G` as a `Map4 (Fin n)` and extract its checkerboard 2-coloring!
  let M : Map4 (Fin n) := ⟨G.alpha, G.alpha_involutive, G.alpha_no_fixed⟩
  have hrho : rho4 (Fin n) = dartNext n := by apply Equiv.ext; rintro ⟨v, i⟩; rfl
  have hphi_eq : phi4 M = (dartNext n)⁻¹ * G.alpha := by rw [phi4, hrho]
  have hf_eq : faceCount4 M = n + 2 := by
    have : faceCount4 M = faceCount G.alpha := by
      unfold faceCount4 cycleCount faceCount
      apply Nat.card_congr
      have hrel : ∀ x y, (permSetoid (phi4 M)).r x y ↔ (faceSetoid G.alpha).r x y := by
        intro x y
        change Relation.EqvGen (fun a b => phi4 M a = b) x y ↔
          Relation.EqvGen (faceRel G.alpha) x y
        rw [hphi_eq]
        rfl
      exact
        { toFun := Quotient.lift (Quotient.mk _) (fun x y h => Quotient.sound ((hrel x y).mp h))
          invFun := Quotient.lift (Quotient.mk _) (fun x y h => Quotient.sound ((hrel x y).mpr h))
          left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
          right_inv := fun q => by induction q using Quotient.ind with | _ x => rfl }
    rw [this, G.planar]
  have hc_eq : compCount4 M = 1 := by
    unfold compCount4
    have hne : Nonempty (Quotient (connSetoid4 M)) :=
      ⟨Quotient.mk _ (⟨0, hn_pos⟩, 0)⟩
    have hsub : Subsingleton (Quotient (connSetoid4 M)) := by
      refine ⟨fun q₁ q₂ => ?_⟩
      induction q₁ using Quotient.ind with
      | _ x =>
        induction q₂ using Quotient.ind with
        | _ y =>
          apply Quotient.sound
          change Relation.EqvGen (fun a b => rho4 (Fin n) a = b ∨ G.alpha a = b) x y
          rw [hrho]
          exact G.connected x y
    exact Nat.card_unique
  have hcb : IsCheckerboard4 M :=
    (euler_and_checkerboard n (Fin n) M (Fintype.card_fin n)).2 (by rw [hf_eq, hc_eq])
  rcases hcb with ⟨col, hcol_phi, hcol_alpha⟩
  -- Around each crossing `v`, `col (v, i + 1) = !col (v, i)`.
  have hcol_succ : ∀ (v : Fin n) (i : Fin 4), col (v, i + 1) = !col (v, i) := by
    intro v i
    have h1 := hcol_phi (G.alpha (v, i + 1))
    have hphi_a : phi4 M (G.alpha (v, i + 1)) = (v, i) := by
      simp [phi4, M, G.alpha_involutive _, rho4, add_sub_cancel_right]
    rw [hphi_a, hcol_alpha] at h1
    cases h : col (v, i + 1) <;> simp [h] at h1 <;> simp [h1]
  have hcol_02 : ∀ v : Fin n, col (v, 2) = col (v, 0) := by
    intro v
    have h1 := hcol_succ v 0
    have h2 := hcol_succ v 1
    have h2' : (1 : Fin 4) + 1 = 2 := rfl
    have h1' : (0 : Fin 4) + 1 = 1 := rfl
    rw [h1'] at h1; rw [h2', h1] at h2; simpa using h2
  have hcol_13 : ∀ v : Fin n, col (v, 3) = col (v, 1) := by
    intro v
    have h1 := hcol_succ v 1
    have h2 := hcol_succ v 2
    have h2' : (1 : Fin 4) + 1 = 2 := rfl
    have h3' : (2 : Fin 4) + 1 = 3 := rfl
    rw [h2'] at h1; rw [h3', h1] at h2; simpa using h2
  -- Split `Face` into Black (`col = false`) and White (`col = true`).
  let Face := Quotient (permSetoid (phi4 M))
  let faceOf (d : Fin n × Fin 4) : Face := Quotient.mk (permSetoid (phi4 M)) d
  let faceCol : Face → Bool := Quotient.lift col (by
    intro a b hab
    induction hab with
    | rel x y hxy => subst hxy; exact (hcol_phi x).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  let BFace := {f : Face // faceCol f = false}
  let WFace := {f : Face // faceCol f = true}
  have hcard_BW : Fintype.card BFace + Fintype.card WFace = n + 2 := by
    have h1 := Fintype.card_subtype_compl (fun f : Face => faceCol f = false)
    have hB : Fintype.card BFace = Fintype.card {f : Face // faceCol f = false} :=
      Fintype.card_congr (Equiv.refl _)
    have h2 : Fintype.card WFace = Fintype.card {f : Face // ¬ faceCol f = false} :=
      Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ => ⟨f, by simp [hf]⟩
          invFun := fun ⟨f, hf⟩ => ⟨f, by cases h : faceCol f <;> simp_all⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hle : Fintype.card {f : Face // faceCol f = false} ≤ Fintype.card Face :=
      Fintype.card_subtype_le _
    have hF : Fintype.card Face = n + 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hf_eq
    omega
  -- Black and white checkerboard multigraphs `HB`, `HW` with edge set `Fin n`.
  have hcol_b1 : ∀ v : Fin n,
      faceCol (faceOf (if col (v, 0) = false then (v, 0) else (v, 1))) = false := by
    intro v
    by_cases h : col (v, 0) = false
    · simp [faceCol, faceOf, h]
    · have h1 := hcol_succ v 0
      have h0t : col (v, 0) = true := by cases hc : col (v, 0) <;> simp_all
      simp [faceCol, faceOf, h, show (0 : Fin 4) + 1 = 1 from rfl] at h1 ⊢
      simp [h1]
  have hcol_b2 : ∀ v : Fin n,
      faceCol (faceOf (if col (v, 0) = false then (v, 2) else (v, 3))) = false := by
    intro v
    by_cases h : col (v, 0) = false
    · simp [faceCol, faceOf, h, hcol_02]
    · have h1 := hcol_succ v 0
      have h0t : col (v, 0) = true := by cases hc : col (v, 0) <;> simp_all
      simp only [faceCol, faceOf, if_neg h, Quotient.lift_mk, hcol_13]
      have : (0 : Fin 4) + 1 = 1 := rfl
      rw [this, h0t] at h1; exact h1
  have hcol_w1 : ∀ v : Fin n,
      faceCol (faceOf (if col (v, 0) = true then (v, 0) else (v, 1))) = true := by
    intro v
    by_cases h : col (v, 0) = true
    · simp [faceCol, faceOf, h]
    · have h1 := hcol_succ v 0
      have h0f : col (v, 0) = false := by cases hc : col (v, 0) <;> simp_all
      simp only [faceCol, faceOf, if_neg h, Quotient.lift_mk]
      have : (0 : Fin 4) + 1 = 1 := rfl
      rw [this, h0f] at h1; exact h1
  have hcol_w2 : ∀ v : Fin n,
      faceCol (faceOf (if col (v, 0) = true then (v, 2) else (v, 3))) = true := by
    intro v
    by_cases h : col (v, 0) = true
    · simp [faceCol, faceOf, h, hcol_02]
    · have h1 := hcol_succ v 0
      have h0f : col (v, 0) = false := by cases hc : col (v, 0) <;> simp_all
      simp only [faceCol, faceOf, if_neg h, Quotient.lift_mk, hcol_13]
      have : (0 : Fin 4) + 1 = 1 := rfl
      rw [this, h0f] at h1; exact h1
  let HB : MGraph BFace n :=
    { u := fun v => ⟨faceOf (if col (v, 0) = false then (v, 0) else (v, 1)), hcol_b1 v⟩
      v := fun v => ⟨faceOf (if col (v, 0) = false then (v, 2) else (v, 3)), hcol_b2 v⟩ }
  let HW : MGraph WFace n :=
    { u := fun v => ⟨faceOf (if col (v, 0) = true then (v, 0) else (v, 1)), hcol_w1 v⟩
      v := fun v => ⟨faceOf (if col (v, 0) = true then (v, 2) else (v, 3)), hcol_w2 v⟩ }
  -- Dart maps `bFaceOf : D → BFace` and `wFaceOf : D → WFace`.
  let bFaceOf (d : Fin n × Fin 4) : BFace :=
    if h : col d = false then ⟨faceOf d, h⟩
    else ⟨faceOf (G.alpha d), by
      change col (G.alpha d) = false
      rw [hcol_alpha]; cases hc : col d <;> simp_all⟩
  let wFaceOf (d : Fin n × Fin 4) : WFace :=
    if h : col d = true then ⟨faceOf d, h⟩
    else ⟨faceOf (G.alpha d), by
      change col (G.alpha d) = true
      rw [hcol_alpha]; cases hc : col d <;> simp_all⟩
  have hbFace_alpha : ∀ d, bFaceOf (G.alpha d) = bFaceOf d := by
    intro d
    apply Subtype.ext
    by_cases h : col d = false
    · have ha : col (G.alpha d) = true := by rw [hcol_alpha, h]; rfl
      simp [bFaceOf, h, ha, G.alpha_involutive _]
    · have ha : col (G.alpha d) = false := by
        rw [hcol_alpha]; cases hc : col d <;> simp_all
      simp [bFaceOf, h, ha]
  have hwFace_alpha : ∀ d, wFaceOf (G.alpha d) = wFaceOf d := by
    intro d
    apply Subtype.ext
    by_cases h : col d = true
    · have ha : col (G.alpha d) = false := by rw [hcol_alpha, h]; rfl
      simp [wFaceOf, h, ha, G.alpha_involutive _]
    · have ha : col (G.alpha d) = true := by
        rw [hcol_alpha]; cases hc : col d <;> simp_all
      simp [wFaceOf, h, ha]
  have hface_alpha_succ : ∀ (v : Fin n) (i : Fin 4),
      faceOf (G.alpha (v, i + 1)) = faceOf (v, i) := by
    intro v i
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _
      (by simp [phi4, M, G.alpha_involutive _, rho4, add_sub_cancel_right])
  -- Compute `bFaceOf` and `wFaceOf` on the 4 darts `(v, 0), (v, 1), (v, 2), (v, 3)`.
  have hbFace_vals : ∀ v : Fin n,
      (col (v, 0) = false →
        bFaceOf (v, 0) = HB.u v ∧ bFaceOf (v, 1) = HB.u v ∧
        bFaceOf (v, 2) = HB.v v ∧ bFaceOf (v, 3) = HB.v v) ∧
      (col (v, 0) = true →
        bFaceOf (v, 0) = HB.v v ∧ bFaceOf (v, 1) = HB.u v ∧
        bFaceOf (v, 2) = HB.u v ∧ bFaceOf (v, 3) = HB.v v) := by
    intro v
    have h1 := hcol_succ v 0
    have h2 := hcol_02 v
    have h3 := hcol_13 v
    constructor
    · intro h0
      have hc1 : col (v, 1) = true := by
        have : (0 : Fin 4) + 1 = 1 := rfl; rw [this, h0] at h1; exact h1
      have hc2 : col (v, 2) = false := by rw [h2, h0]
      have hc3 : col (v, 3) = true := by rw [h3, hc1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext
      · simp [bFaceOf, HB, h0]
      · simp [bFaceOf, HB, hc1, h0]; exact hface_alpha_succ v 0
      · simp [bFaceOf, HB, hc2, h0]
      · simp [bFaceOf, HB, hc3, h0]; exact hface_alpha_succ v 2
    · intro h0
      have hc1 : col (v, 1) = false := by
        have : (0 : Fin 4) + 1 = 1 := rfl; rw [this, h0] at h1; exact h1
      have hc2 : col (v, 2) = true := by rw [h2, h0]
      have hc3 : col (v, 3) = false := by rw [h3, hc1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext
      · simp [bFaceOf, HB, h0]; exact hface_alpha_succ v 3
      · simp [bFaceOf, HB, hc1, h0]
      · simp [bFaceOf, HB, hc2, h0]; exact hface_alpha_succ v 1
      · simp [bFaceOf, HB, hc3, h0]
  have hwFace_vals : ∀ v : Fin n,
      (col (v, 0) = true →
        wFaceOf (v, 0) = HW.u v ∧ wFaceOf (v, 1) = HW.u v ∧
        wFaceOf (v, 2) = HW.v v ∧ wFaceOf (v, 3) = HW.v v) ∧
      (col (v, 0) = false →
        wFaceOf (v, 0) = HW.v v ∧ wFaceOf (v, 1) = HW.u v ∧
        wFaceOf (v, 2) = HW.u v ∧ wFaceOf (v, 3) = HW.v v) := by
    intro v
    have h1 := hcol_succ v 0
    have h2 := hcol_02 v
    have h3 := hcol_13 v
    constructor
    · intro h0
      have hc1 : col (v, 1) = false := by
        have : (0 : Fin 4) + 1 = 1 := rfl; rw [this, h0] at h1; exact h1
      have hc2 : col (v, 2) = true := by rw [h2, h0]
      have hc3 : col (v, 3) = false := by rw [h3, hc1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext
      · simp [wFaceOf, HW, h0]
      · simp [wFaceOf, HW, hc1, h0]; exact hface_alpha_succ v 0
      · simp [wFaceOf, HW, hc2, h0]
      · simp [wFaceOf, HW, hc3, h0]; exact hface_alpha_succ v 2
    · intro h0
      have hc1 : col (v, 1) = true := by
        have : (0 : Fin 4) + 1 = 1 := rfl; rw [this, h0] at h1; exact h1
      have hc2 : col (v, 2) = false := by rw [h2, h0]
      have hc3 : col (v, 3) = true := by rw [h3, hc1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext
      · simp [wFaceOf, HW, h0]; exact hface_alpha_succ v 3
      · simp [wFaceOf, HW, hc1, h0]
      · simp [wFaceOf, HW, hc2, h0]; exact hface_alpha_succ v 1
      · simp [wFaceOf, HW, hc3, h0]
  -- Prove `HB` and `HW` are connected (`mgCompCount HB univ = 1`, `mgCompCount HW univ = 1`).
  have hHB_conn : mgCompCount HB Finset.univ = 1 := by
    unfold mgCompCount
    have hne : Nonempty (Quotient (mgSetoid HB Finset.univ)) :=
      ⟨Quotient.mk _ (HB.u ⟨0, hn_pos⟩)⟩
    have hsub : Subsingleton (Quotient (mgSetoid HB Finset.univ)) := by
      refine ⟨fun q₁ q₂ => ?_⟩
      induction q₁ using Quotient.ind with
      | _ b₁ =>
        induction q₂ using Quotient.ind with
        | _ b₂ =>
          apply Quotient.sound
          rcases Quotient.exists_rep b₁.1 with ⟨d₁, hd₁⟩
          rcases Quotient.exists_rep b₂.1 with ⟨d₂, hd₂⟩
          have hb1 : bFaceOf d₁ = b₁ := by
            apply Subtype.ext
            have hc : col d₁ = false := by
              have := b₁.2; rw [← hd₁] at this; exact this
            simp [bFaceOf, hc, faceOf, hd₁]
          have hb2 : bFaceOf d₂ = b₂ := by
            apply Subtype.ext
            have hc : col d₂ = false := by
              have := b₂.2; rw [← hd₂] at this; exact this
            simp [bFaceOf, hc, faceOf, hd₂]
          rw [← hb1, ← hb2]
          have hconn := G.connected d₁ d₂
          clear hd₁ hd₂ hb1 hb2
          induction hconn with
          | rel x y hxy =>
            rcases hxy with rfl | rfl
            · rcases x with ⟨v, i⟩
              have hv := hbFace_vals v
              cases h0 : col (v, 0)
              · rcases hv.1 h0 with ⟨e0, e1, e2, e3⟩
                rcases fin4_cases i with rfl | rfl | rfl | rfl
                · change mgSameComp HB _ (bFaceOf (v, 0)) (bFaceOf (v, 1))
                  rw [e0, e1]; exact Relation.EqvGen.refl _
                · change mgSameComp HB _ (bFaceOf (v, 1)) (bFaceOf (v, 2))
                  rw [e1, e2]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inl ⟨rfl, rfl⟩⟩
                · change mgSameComp HB _ (bFaceOf (v, 2)) (bFaceOf (v, 3))
                  rw [e2, e3]; exact Relation.EqvGen.refl _
                · change mgSameComp HB _ (bFaceOf (v, 3)) (bFaceOf (v, 0))
                  rw [e3, e0]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inr ⟨rfl, rfl⟩⟩
              · rcases hv.2 h0 with ⟨e0, e1, e2, e3⟩
                rcases fin4_cases i with rfl | rfl | rfl | rfl
                · change mgSameComp HB _ (bFaceOf (v, 0)) (bFaceOf (v, 1))
                  rw [e0, e1]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inr ⟨rfl, rfl⟩⟩
                · change mgSameComp HB _ (bFaceOf (v, 1)) (bFaceOf (v, 2))
                  rw [e1, e2]; exact Relation.EqvGen.refl _
                · change mgSameComp HB _ (bFaceOf (v, 2)) (bFaceOf (v, 3))
                  rw [e2, e3]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inl ⟨rfl, rfl⟩⟩
                · change mgSameComp HB _ (bFaceOf (v, 3)) (bFaceOf (v, 0))
                  rw [e3, e0]; exact Relation.EqvGen.refl _
            · rw [hbFace_alpha]
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    exact Nat.card_unique
  have hHW_conn : mgCompCount HW Finset.univ = 1 := by
    unfold mgCompCount
    have hne : Nonempty (Quotient (mgSetoid HW Finset.univ)) :=
      ⟨Quotient.mk _ (HW.u ⟨0, hn_pos⟩)⟩
    have hsub : Subsingleton (Quotient (mgSetoid HW Finset.univ)) := by
      refine ⟨fun q₁ q₂ => ?_⟩
      induction q₁ using Quotient.ind with
      | _ w₁ =>
        induction q₂ using Quotient.ind with
        | _ w₂ =>
          apply Quotient.sound
          rcases Quotient.exists_rep w₁.1 with ⟨d₁, hd₁⟩
          rcases Quotient.exists_rep w₂.1 with ⟨d₂, hd₂⟩
          have hw1 : wFaceOf d₁ = w₁ := by
            apply Subtype.ext
            have hc : col d₁ = true := by
              have := w₁.2; rw [← hd₁] at this; exact this
            simp [wFaceOf, hc, faceOf, hd₁]
          have hw2 : wFaceOf d₂ = w₂ := by
            apply Subtype.ext
            have hc : col d₂ = true := by
              have := w₂.2; rw [← hd₂] at this; exact this
            simp [wFaceOf, hc, faceOf, hd₂]
          rw [← hw1, ← hw2]
          have hconn := G.connected d₁ d₂
          clear hd₁ hd₂ hw1 hw2
          induction hconn with
          | rel x y hxy =>
            rcases hxy with rfl | rfl
            · rcases x with ⟨v, i⟩
              have hv := hwFace_vals v
              cases h0 : col (v, 0)
              · rcases hv.2 h0 with ⟨e0, e1, e2, e3⟩
                rcases fin4_cases i with rfl | rfl | rfl | rfl
                · change mgSameComp HW _ (wFaceOf (v, 0)) (wFaceOf (v, 1))
                  rw [e0, e1]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inr ⟨rfl, rfl⟩⟩
                · change mgSameComp HW _ (wFaceOf (v, 1)) (wFaceOf (v, 2))
                  rw [e1, e2]; exact Relation.EqvGen.refl _
                · change mgSameComp HW _ (wFaceOf (v, 2)) (wFaceOf (v, 3))
                  rw [e2, e3]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inl ⟨rfl, rfl⟩⟩
                · change mgSameComp HW _ (wFaceOf (v, 3)) (wFaceOf (v, 0))
                  rw [e3, e0]; exact Relation.EqvGen.refl _
              · rcases hv.1 h0 with ⟨e0, e1, e2, e3⟩
                rcases fin4_cases i with rfl | rfl | rfl | rfl
                · change mgSameComp HW _ (wFaceOf (v, 0)) (wFaceOf (v, 1))
                  rw [e0, e1]; exact Relation.EqvGen.refl _
                · change mgSameComp HW _ (wFaceOf (v, 1)) (wFaceOf (v, 2))
                  rw [e1, e2]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inl ⟨rfl, rfl⟩⟩
                · change mgSameComp HW _ (wFaceOf (v, 2)) (wFaceOf (v, 3))
                  rw [e2, e3]; exact Relation.EqvGen.refl _
                · change mgSameComp HW _ (wFaceOf (v, 3)) (wFaceOf (v, 0))
                  rw [e3, e0]
                  exact Relation.EqvGen.rel _ _ ⟨v, Finset.mem_univ v, Or.inr ⟨rfl, rfl⟩⟩
            · rw [hwFace_alpha]
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    exact Nat.card_unique
  -- Bijection between states `σ : Fin n → Bool` and black edge sets `S : Finset (Fin n)`:
  -- `v ∈ S ↔ σ v ≠ col (v, 0)`.
  let sigmaOf (S : Finset (Fin n)) : Fin n → Bool :=
    fun v => if v ∈ S then !col (v, 0) else col (v, 0)
  let setOf (σ : Fin n → Bool) : Finset (Fin n) :=
    Finset.univ.filter (fun v => σ v ≠ col (v, 0))
  have hsigma_set : ∀ σ, sigmaOf (setOf σ) = σ := by
    intro σ; funext v
    simp only [sigmaOf, setOf, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : σ v <;> cases h2 : col (v, 0) <;> simp
  have hset_sigma : ∀ S, setOf (sigmaOf S) = S := by
    intro S; ext v
    simp only [sigmaOf, setOf, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ S <;> cases h2 : col (v, 0) <;> simp [hv]
  -- Core projection lemmas: state circles of `sigmaOf S` project into `S`-components of `HB`
  -- and into `Sᶜ`-components of `HW`.
  have hcircle_to_HB : ∀ (S : Finset (Fin n)) (x y : Fin n × Fin 4),
      SameStateCircle G (sigmaOf S) x y → mgSameComp HB S (bFaceOf x) (bFaceOf y) := by
    intro S x y h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · rcases a with ⟨v, i⟩
        have hv := hbFace_vals v
        by_cases hvS : v ∈ S
        · have hσ : sigmaOf S v = !col (v, 0) := if_pos hvS
          cases h0 : col (v, 0)
          · rcases hv.1 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = true := by rw [hσ, h0]; rfl
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp only [resolveDart, hs, ite_true]
            · rw [e0, e3]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e1, e2]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e2, e1]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inr ⟨rfl, rfl⟩⟩
            · rw [e3, e0]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inr ⟨rfl, rfl⟩⟩
          · rcases hv.2 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = false := by rw [hσ, h0]; rfl
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
              simp only [resolveDart, hs, Bool.false_eq_true, ite_false]
            · rw [e0, e1]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inr ⟨rfl, rfl⟩⟩
            · rw [e1, e0]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e2, e3]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e3, e2]; exact Relation.EqvGen.rel _ _ ⟨v, hvS, Or.inr ⟨rfl, rfl⟩⟩
        · have hσ : sigmaOf S v = col (v, 0) := if_neg hvS
          cases h0 : col (v, 0)
          · rcases hv.1 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = false := by rw [hσ, h0]
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
              simp only [resolveDart, hs, Bool.false_eq_true, ite_false]
            · rw [e0, e1]; exact Relation.EqvGen.refl _
            · rw [e1, e0]; exact Relation.EqvGen.refl _
            · rw [e2, e3]; exact Relation.EqvGen.refl _
            · rw [e3, e2]; exact Relation.EqvGen.refl _
          · rcases hv.2 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = true := by rw [hσ, h0]
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp only [resolveDart, hs, ite_true]
            · rw [e0, e3]; exact Relation.EqvGen.refl _
            · rw [e1, e2]; exact Relation.EqvGen.refl _
            · rw [e2, e1]; exact Relation.EqvGen.refl _
            · rw [e3, e0]; exact Relation.EqvGen.refl _
      · rw [hbFace_alpha]; exact Relation.EqvGen.refl _
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcircle_to_HW : ∀ (S : Finset (Fin n)) (x y : Fin n × Fin 4),
      SameStateCircle G (sigmaOf S) x y → mgSameComp HW Sᶜ (wFaceOf x) (wFaceOf y) := by
    intro S x y h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · rcases a with ⟨v, i⟩
        have hv := hwFace_vals v
        by_cases hvS : v ∈ S
        · have hσ : sigmaOf S v = !col (v, 0) := if_pos hvS
          cases h0 : col (v, 0)
          · rcases hv.2 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = true := by rw [hσ, h0]; rfl
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp only [resolveDart, hs, ite_true]
            · rw [e0, e3]; exact Relation.EqvGen.refl _
            · rw [e1, e2]; exact Relation.EqvGen.refl _
            · rw [e2, e1]; exact Relation.EqvGen.refl _
            · rw [e3, e0]; exact Relation.EqvGen.refl _
          · rcases hv.1 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = false := by rw [hσ, h0]; rfl
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
              simp only [resolveDart, hs, Bool.false_eq_true, ite_false]
            · rw [e0, e1]; exact Relation.EqvGen.refl _
            · rw [e1, e0]; exact Relation.EqvGen.refl _
            · rw [e2, e3]; exact Relation.EqvGen.refl _
            · rw [e3, e2]; exact Relation.EqvGen.refl _
        · have hσ : sigmaOf S v = col (v, 0) := if_neg hvS
          have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
          cases h0 : col (v, 0)
          · rcases hv.2 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = false := by rw [hσ, h0]
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
              simp only [resolveDart, hs, Bool.false_eq_true, ite_false]
            · rw [e0, e1]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inr ⟨rfl, rfl⟩⟩
            · rw [e1, e0]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e2, e3]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e3, e2]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inr ⟨rfl, rfl⟩⟩
          · rcases hv.1 h0 with ⟨e0, e1, e2, e3⟩
            have hs : sigmaOf S v = true := by rw [hσ, h0]
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp only [resolveDart, hs, ite_true]
            · rw [e0, e3]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e1, e2]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inl ⟨rfl, rfl⟩⟩
            · rw [e2, e1]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inr ⟨rfl, rfl⟩⟩
            · rw [e3, e0]; exact Relation.EqvGen.rel _ _ ⟨v, hvSc, Or.inr ⟨rfl, rfl⟩⟩
      · rw [hwFace_alpha]; exact Relation.EqvGen.refl _
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  -- Key consequence: separating endpoints in `HB` (for `S`) or `HW` (for `Sᶜ`) forbids a
  -- state-circle self-loop at `e` in `sigmaOf S`.
  have hB_diff_no_loop : ∀ (S : Finset (Fin n)) (e : Fin n),
      ¬ mgSameComp HB S (HB.u e) (HB.v e) →
      ¬ SameStateCircle G (sigmaOf S) (e, 0) (e, 2) := by
    intro S e hdiff hc
    have h := hcircle_to_HB S (e, 0) (e, 2) hc
    cases h0 : col (e, 0)
    · rcases (hbFace_vals e).1 h0 with ⟨e0, _, e2, _⟩
      rw [e0, e2] at h; exact hdiff h
    · rcases (hbFace_vals e).2 h0 with ⟨e0, _, e2, _⟩
      rw [e0, e2] at h; exact hdiff (Relation.EqvGen.symm _ _ h)
  have hW_diff_no_loop : ∀ (S : Finset (Fin n)) (e : Fin n),
      ¬ mgSameComp HW Sᶜ (HW.u e) (HW.v e) →
      ¬ SameStateCircle G (sigmaOf S) (e, 0) (e, 2) := by
    intro S e hdiff hc
    have h := hcircle_to_HW S (e, 0) (e, 2) hc
    cases h0 : col (e, 0)
    · rcases (hwFace_vals e).2 h0 with ⟨e0, _, e2, _⟩
      rw [e0, e2] at h; exact hdiff (Relation.EqvGen.symm _ _ h)
    · rcases (hwFace_vals e).1 h0 with ⟨e0, _, e2, _⟩
      rw [e0, e2] at h; exact hdiff h
  have hsigma_insert : ∀ (S : Finset (Fin n)) (e : Fin n), e ∉ S →
      sigmaOf (insert e S) = Function.update (sigmaOf S) e (!(sigmaOf S e)) := by
    intro S e he; funext v
    by_cases hve : v = e
    · subst hve; simp [sigmaOf, he]
    · simp [sigmaOf, hve]
  -- Step inequality: for every `S` and `e ∉ S`,
  -- `(kB S - kB (insert e S)) + (kW (insert e S) - kW S) ≤ 1`!
  -- Here `kB S := mgCompCount HB S` and `kW S := mgCompCount HW Sᶜ`.
  have hstep_le : ∀ (S : Finset (Fin n)) (e : Fin n), e ∉ S →
      mgCompCount HB S + mgCompCount HW (insert e S)ᶜ ≤
        mgCompCount HB (insert e S) + mgCompCount HW Sᶜ + 1 ∧
      mgCompCount HB (insert e S) ≤ mgCompCount HB S ∧
      mgCompCount HW Sᶜ ≤ mgCompCount HW (insert e S)ᶜ := by
    intro S e he
    have hcomp_eq : Sᶜ = insert e (insert e S)ᶜ := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert]
      by_cases hxe : x = e
      · subst hxe; simp [he]
      · simp [hxe]
    by_cases hB : mgSameComp HB S (HB.u e) (HB.v e)
    · have hkB := mgCompCount_insert_same HB S e hB
      by_cases hW : mgSameComp HW (insert e S)ᶜ (HW.u e) (HW.v e)
      · have hkW : mgCompCount HW Sᶜ = mgCompCount HW (insert e S)ᶜ := by
          rw [hcomp_eq]; exact mgCompCount_insert_same HW _ e hW
        omega
      · have hkW : mgCompCount HW Sᶜ + 1 = mgCompCount HW (insert e S)ᶜ := by
          rw [hcomp_eq]; exact mgCompCount_insert_diff HW _ e hW
        omega
    · have hkB := mgCompCount_insert_diff HB S e hB
      have hW : mgSameComp HW (insert e S)ᶜ (HW.u e) (HW.v e) := by
        by_contra hWn
        have h1 := hB_diff_no_loop S e hB
        have h2 := hW_diff_no_loop (insert e S) e hWn
        rw [hsigma_insert S e he] at h2
        exact not_both_no_loop G (sigmaOf S) e ⟨h1, h2⟩
      have hkW : mgCompCount HW Sᶜ = mgCompCount HW (insert e S)ᶜ := by
        rw [hcomp_eq]; exact mgCompCount_insert_same HW _ e hW
      omega
  -- Chain inequality for any `S ⊆ T`:
  -- `(kB S - kB T) + (kW T - kW S) ≤ (T \ S).card`.
  have hchain : ∀ (S T : Finset (Fin n)), S ⊆ T →
      mgCompCount HB S + mgCompCount HW Tᶜ ≤
        mgCompCount HB T + mgCompCount HW Sᶜ + (T \ S).card ∧
      mgCompCount HB T ≤ mgCompCount HB S ∧
      mgCompCount HW Sᶜ ≤ mgCompCount HW Tᶜ := by
    intro S T hST
    have haux : ∀ (k : ℕ) (S T : Finset (Fin n)), S ⊆ T → (T \ S).card = k →
        mgCompCount HB S + mgCompCount HW Tᶜ ≤
          mgCompCount HB T + mgCompCount HW Sᶜ + k ∧
        mgCompCount HB T ≤ mgCompCount HB S ∧
        mgCompCount HW Sᶜ ≤ mgCompCount HW Tᶜ := by
      intro k
      induction k with
      | zero =>
        intro S T hST h0
        have heq : S = T := Finset.Subset.antisymm hST
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
        subst heq; exact ⟨by omega, le_refl _, le_refl _⟩
      | succ k ih =>
        intro S T hST hk
        have hne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨e, he⟩
        rw [Finset.mem_sdiff] at he
        have hsub : insert e S ⊆ T := Finset.insert_subset he.1 hST
        have hcard_sdiff : (T \ insert e S).card = k := by
          have : T \ insert e S = (T \ S).erase e := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr he), hk]
          rfl
        have hs1 := hstep_le S e he.2
        have hs2 := ih (insert e S) T hsub hcard_sdiff
        exact ⟨by omega, by omega, by omega⟩
    exact haux (T \ S).card S T hST rfl
  -- Exact equality at EVERY step `(S, e)` with `e ∉ S`!
  have hstep_eq : ∀ (S : Finset (Fin n)) (e : Fin n), e ∉ S →
      mgCompCount HB S + mgCompCount HW (insert e S)ᶜ =
        mgCompCount HB (insert e S) + mgCompCount HW Sᶜ + 1 := by
    intro S e he
    have hc1 := hchain ∅ S (Finset.empty_subset S)
    have hc2 := hstep_le S e he
    have hc3 := hchain (insert e S) Finset.univ (Finset.subset_univ _)
    have hcard_sum : (S \ ∅).card + 1 + (Finset.univ \ insert e S).card = n := by
      have hdisj : Disjoint (Finset.univ \ insert e S) (insert e S) := Finset.sdiff_disjoint
      have hunion : (Finset.univ \ insert e S) ∪ insert e S = Finset.univ :=
        Finset.sdiff_union_of_subset (Finset.subset_univ _)
      have hcu := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem he] at hcu
      rw [Finset.sdiff_empty]
      omega
    have hB0 : mgCompCount HB ∅ = Fintype.card BFace := mgCompCount_empty HB
    have hW1 : mgCompCount HW (Finset.univ : Finset (Fin n))ᶜ = Fintype.card WFace := by
      rw [Finset.compl_univ]; exact mgCompCount_empty HW
    have hW0 : mgCompCount HW (∅ : Finset (Fin n))ᶜ = 1 := by
      rw [Finset.compl_empty]; exact hHW_conn
    rw [hB0, hW0] at hc1
    rw [hHB_conn, hW1] at hc3
    omega
  -- Therefore `IsAdequateState G σ → IsAdequateEdgeSet HB (setOf σ)`!
  have hadeq_imp : ∀ σ : Fin n → Bool, IsAdequateState G σ → IsAdequateEdgeSet HB (setOf σ) := by
    intro σ hσ
    let S := setOf σ
    have hσ_eq : sigmaOf S = σ := hsigma_set σ
    constructor
    · intro e heS
      let S' := S.erase e
      have heS' : e ∉ S' := Finset.notMem_erase e S
      have hins : insert e S' = S := Finset.insert_erase heS
      by_contra hdiff
      have hno1 := hB_diff_no_loop S' e hdiff
      have hno2 : ¬ SameStateCircle G (sigmaOf (insert e S')) (e, 0) (e, 2) := by
        rw [hins, hσ_eq]; exact hσ e
      rw [hsigma_insert S' e heS'] at hno2
      exact not_both_no_loop G (sigmaOf S') e ⟨hno1, hno2⟩
    · intro e heS hsame
      have hkB := mgCompCount_insert_same HB S e hsame
      have htot := hstep_eq S e heS
      have hcomp_eq : Sᶜ = insert e (insert e S)ᶜ := by
        ext x; simp only [Finset.mem_compl, Finset.mem_insert]
        by_cases hxe : x = e
        · subst hxe; simp; exact heS
        · simp [hxe]
      have hW_diff : ¬ mgSameComp HW (insert e S)ᶜ (HW.u e) (HW.v e) := by
        intro hW
        have hkW : mgCompCount HW Sᶜ = mgCompCount HW (insert e S)ᶜ := by
          rw [hcomp_eq]; exact mgCompCount_insert_same HW _ e hW
        omega
      have hno2 := hW_diff_no_loop (insert e S) e hW_diff
      rw [hsigma_insert S e heS, hσ_eq] at hno2
      exact not_both_no_loop G σ e ⟨hσ e, hno2⟩
  -- Deduce `n * |SA| ≤ 2 * 2^n`, hence `n * |SS| ≤ 4 * 2^n`.
  let SA := Finset.univ.filter (fun σ : Fin n → Bool => IsAdequateState G σ)
  let SB := Finset.univ.filter (fun σ : Fin n → Bool => IsAdequateState G (fun v => !σ v))
  let SS := Finset.univ.filter (fun σ : Fin n → Bool => IsSemiAdequate G σ)
  let AH := Finset.univ.filter (fun S : Finset (Fin n) => IsAdequateEdgeSet HB S)
  have hSA_le : SA.card ≤ AH.card := by
    refine Finset.card_le_card_of_injOn setOf ?_ ?_
    · intro σ hσ
      simp only [SA, AH, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hadeq_imp σ hσ
    · intro σ₁ _ σ₂ _ h
      have := congr_arg sigmaOf h
      rwa [hsigma_set, hsigma_set] at this
  have hSB_eq : SB.card = SA.card := by
    refine Finset.card_bij (fun σ _ => fun v => !σ v) ?_ ?_ ?_
    · intro σ hσ; simp only [SB, SA, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact hσ
    · intro σ₁ _ σ₂ _ h
      funext v
      have := congr_fun h v
      cases h1 : σ₁ v <;> cases h2 : σ₂ v <;> simp_all
    · intro σ hσ
      refine ⟨fun v => !σ v, ?_, by funext v; simp⟩
      simp only [SB, SA, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa using hσ
  have hSS_sub : SS ⊆ SA ∪ SB := by
    intro σ hσ
    simp only [SS, SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ
  have hSS_le : SS.card ≤ 2 * AH.card := by
    have h1 := Finset.card_le_card hSS_sub
    have h2 := Finset.card_union_le SA SB
    omega
  have hbound_nat : n * SS.card ≤ 4 * 2 ^ n := by
    have hAH : n * AH.card ≤ 2 * 2 ^ n := adequateEdgeSet_card_bound HB
    have hmul : n * SS.card ≤ n * (2 * AH.card) := Nat.mul_le_mul_left n hSS_le
    linarith
  have hcard_eq : Nat.card {σ : Fin n → Bool // IsSemiAdequate G σ} = SS.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold semiAdequateFrac
  rw [hcard_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [div_le_div_iff₀ h2pos hn_rpos]
  have hcast : ((n * SS.card : ℕ) : ℝ) ≤ ((4 * 2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hbound_nat
  push_cast at hcast
  linarith

end

end MO136746Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136746.main) := by
  rintro ⟨c, hc, h⟩
  rcases h (Nat.ceil ((4 : ℝ) / c) + 1) with ⟨n, hn, G, hGc⟩
  have hle := MO136746Proof.semiAdequateFrac_le_four_div G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hlt : (4 : ℝ) / (n : ℝ) < c := by
    rw [div_lt_iff₀ hn_pos]
    have hceil : (4 : ℝ) / c ≤ (Nat.ceil ((4 : ℝ) / c) : ℝ) := Nat.le_ceil _
    have hn_r : (Nat.ceil ((4 : ℝ) / c) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h4c : (4 : ℝ) / c < (n : ℝ) := by linarith
    have := (div_lt_iff₀ hc).mp h4c
    linarith
  linarith
