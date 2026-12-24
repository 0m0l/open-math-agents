import OMAReductions.R_oeis_a002106_R1_H2_R1

-- Step oeis-a002106.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002106.R1.H2.R1
-- Credit: @kkvirani
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a002106.R1.H1.lean (helper lemmas card_conj_eq, card_eq_of_conjRel, card_eq_n_mul_stab, conj_transitive, a_eq_card_of_reps)
-- H1 := OMA.S_oeis_a002106.a 7 = 7

open OMA.S_oeis_a002106
open Equiv

namespace OMA_a7

/-! ### General conjugacy & cardinality helpers -/

private lemma card_conj_eq {n : ℕ} (g : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) :
    Nat.card (H.map (MulAut.conj g : Perm (Fin n) →* Perm (Fin n))) = Nat.card H :=
  Nat.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv.symm

private lemma card_eq_of_conjRel {n : ℕ} {p q : T n} (h : conjRel n p q) :
    Nat.card p.1 = Nat.card q.1 := by
  obtain ⟨g, hg⟩ := h
  rw [← hg]
  exact (card_conj_eq g p.1).symm

private lemma card_eq_n_mul_stab {n : ℕ} [NeZero n] (H : T n) :
    Nat.card H.1 = n * Nat.card (MulAction.stabilizer H.1 (0 : Fin n)) := by
  have horb : MulAction.orbit H.1 (0 : Fin n) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    obtain ⟨h, hh, hxy⟩ := H.2 0 y
    exact ⟨⟨h, hh⟩, hxy⟩
  have e1 : (H.1 ⧸ MulAction.stabilizer H.1 (0 : Fin n)) ≃ MulAction.orbit H.1 (0 : Fin n) :=
    (MulAction.orbitEquivQuotientStabilizer H.1 (0 : Fin n)).symm
  have e2 : MulAction.orbit H.1 (0 : Fin n) ≃ Fin n := by
    rw [horb]
    exact Equiv.Set.univ (Fin n)
  have hidx : (MulAction.stabilizer H.1 (0 : Fin n)).index = n := by
    rw [Subgroup.index_eq_card, Nat.card_congr (e1.trans e2), Nat.card_fin]
  have hmul := (MulAction.stabilizer H.1 (0 : Fin n)).card_mul_index
  rw [hidx, mul_comm] at hmul
  exact hmul.symm

private lemma a_eq_card_of_reps {n k : ℕ} (reps : Fin k → T n)
    (hdiff : ∀ i j : Fin k, i ≠ j → ¬ conjRel n (reps i) (reps j))
    (hcov : ∀ p : T n, ∃ i : Fin k, conjRel n p (reps i)) :
    a n = k := by
  classical
  let pick (p : T n) : Fin k := Classical.choose (hcov p)
  have hpick (p : T n) : conjRel n p (reps (pick p)) := Classical.choose_spec (hcov p)
  have hwd : ∀ p q : T n, (conjSetoid n).r p q → pick p = pick q := by
    intro p q hpq
    by_contra hne
    have hp := (conjSetoid n).iseqv.symm (hpick p)
    have hq := hpick q
    exact hdiff _ _ hne ((conjSetoid n).iseqv.trans hp ((conjSetoid n).iseqv.trans hpq hq))
  let e : Quotient (conjSetoid n) ≃ Fin k :=
    { toFun := Quotient.lift pick hwd
      invFun := fun i => Quotient.mk (conjSetoid n) (reps i)
      left_inv := Quotient.ind fun p => Quotient.sound ((conjSetoid n).iseqv.symm (hpick p))
      right_inv := fun i => by
        change pick (reps i) = i
        by_contra hne
        exact hdiff i (pick (reps i)) (Ne.symm hne) (hpick (reps i)) }
  unfold a
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ### Arithmetic helpers on Fin 7 -/

private def ofNat7 (k : ℕ) : Fin 7 := ⟨k % 7, Nat.mod_lt _ (by decide)⟩

private def inv7 : Fin 7 → Fin 7
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 6
  | _ => 0

private lemma ofNat7_zero : ofNat7 0 = 0 := rfl
private lemma ofNat7_succ (k : ℕ) : ofNat7 (k + 1) = ofNat7 k + 1 := by
  apply Fin.ext
  change (k + 1) % 7 = (k % 7 + 1) % 7
  omega

private lemma ofNat7_val (x : Fin 7) : ofNat7 x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

private lemma inv7_ne_zero {a : Fin 7} (ha : a ≠ 0) : inv7 a ≠ 0 := by
  fin_cases a <;> first | exact absurd rfl ha | decide

private lemma mul_inv7_self {a : Fin 7} (ha : a ≠ 0) : a * inv7 a = 1 := by
  fin_cases a <;> first | exact absurd rfl ha | decide

private lemma inv7_mul_self {a : Fin 7} (ha : a ≠ 0) : inv7 a * a = 1 := by
  fin_cases a <;> first | exact absurd rfl ha | decide

private lemma fin7_mul_ne_zero {a b : Fin 7} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl ha | exact absurd rfl hb | decide

private lemma fin7_aff_left_inv {a b x : Fin 7} (ha : a ≠ 0) :
    inv7 a * (a * x + b - b) = x := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;>
    first | exact absurd rfl ha | decide

private lemma fin7_aff_right_inv {a b y : Fin 7} (ha : a ≠ 0) :
    a * (inv7 a * (y - b)) + b = y := by
  fin_cases a <;> fin_cases b <;> fin_cases y <;>
    first | exact absurd rfl ha | decide

private lemma fin7_add_assoc : ∀ a b c : Fin 7, a + b + c = a + (b + c) := by decide
private lemma fin7_mul_assoc : ∀ a b c : Fin 7, a * (b * c) = a * b * c := by decide
private lemma fin7_mul_add : ∀ a b c : Fin 7, a * (b + c) = a * b + a * c := by decide

private lemma fin7_aff_comp {a1 b1 a2 b2 x : Fin 7} :
    a1 * (a2 * x + b2) + b1 = (a1 * a2) * x + (a1 * b2 + b1) := by
  rw [fin7_mul_add, fin7_mul_assoc, fin7_add_assoc]

private lemma fin7_aff_inv_eq {a b y : Fin 7} (ha : a ≠ 0) :
    a * (inv7 a * y + -(inv7 a * b)) + b = y := by
  fin_cases a <;> fin_cases b <;> fin_cases y <;>
    first | exact absurd rfl ha | decide

private lemma perm_apply_inv (g : Perm (Fin 7)) (x : Fin 7) : g (g⁻¹ x) = x := by
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

private lemma perm_inv_apply (g : Perm (Fin 7)) (x : Fin 7) : g⁻¹ (g x) = x := by
  rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]

/-! ### Standard 7-cycle and affine permutations on Fin 7 -/

private def sigma7 : Perm (Fin 7) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

private lemma sigma7_apply (x : Fin 7) : sigma7 x = x + 1 := rfl
private lemma sigma7_inv_apply (x : Fin 7) : sigma7⁻¹ x = x - 1 := rfl

private lemma sigma7_pow_apply (k : ℕ) (x : Fin 7) : (sigma7 ^ k) x = x + ofNat7 k := by
  induction k with
  | zero =>
    rw [pow_zero, Perm.one_apply, ofNat7_zero]
    fin_cases x <;> decide
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, sigma7_apply, ofNat7_succ]
    exact fin7_add_assoc x (ofNat7 k) 1

private lemma sigma7_pow7 : sigma7 ^ 7 = 1 :=
  Perm.ext fun x => by
    rw [sigma7_pow_apply, Perm.one_apply]
    fin_cases x <;> decide

private lemma sigma7_orderOf : orderOf sigma7 = 7 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨sigma7_pow7, fun m hm0 hm7 => ?_⟩
  intro h
  have h0 : (sigma7 ^ m) 0 = 0 := by rw [h]; rfl
  rw [sigma7_pow_apply] at h0
  have h0' : ofNat7 m = 0 := by
    have : (0 : Fin 7) + ofNat7 m = ofNat7 m := by
      generalize ofNat7 m = y; fin_cases y <;> decide
    rwa [this] at h0
  have : m % 7 = 0 := congrArg Fin.val h0'
  omega

private def negPerm : Perm (Fin 7) where
  toFun x := -x
  invFun x := -x
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

private lemma negPerm_apply (x : Fin 7) : negPerm x = -x := rfl
private lemma negPerm_inv : negPerm⁻¹ = negPerm := Perm.ext fun _ => rfl

private lemma conj_negPerm_sigma7 : MulAut.conj negPerm sigma7 = sigma7⁻¹ :=
  Perm.ext fun x => by
    simp only [MulAut.conj_apply, Perm.mul_apply, negPerm_inv, negPerm_apply, sigma7_apply,
      sigma7_inv_apply]
    fin_cases x <;> decide

private def affPerm (a b : Fin 7) (ha : a ≠ 0) : Perm (Fin 7) where
  toFun x := a * x + b
  invFun y := inv7 a * (y - b)
  left_inv x := fin7_aff_left_inv ha
  right_inv y := fin7_aff_right_inv ha

private lemma affPerm_apply (a b : Fin 7) (ha : a ≠ 0) (x : Fin 7) :
    affPerm a b ha x = a * x + b := rfl

private def isAffPred (P : Fin 7 → Prop) (g : Perm (Fin 7)) : Prop :=
  ∃ a b : Fin 7, P a ∧ ∀ x : Fin 7, g x = a * x + b

private def AGL17 : Subgroup (Perm (Fin 7)) where
  carrier := {g | isAffPred (fun a => a ≠ 0) g}
  one_mem' := ⟨1, 0, by decide, fun x => by fin_cases x <;> decide⟩
  mul_mem' := by
    rintro g h ⟨a1, b1, ha1, hg⟩ ⟨a2, b2, ha2, hh⟩
    refine ⟨a1 * a2, a1 * b2 + b1, fin7_mul_ne_zero ha1 ha2, fun x => ?_⟩
    rw [Perm.mul_apply, hg, hh]
    exact fin7_aff_comp
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    refine ⟨inv7 a, -(inv7 a * b), inv7_ne_zero ha, fun y => ?_⟩
    apply g.injective
    rw [perm_apply_inv, hg]
    exact (fin7_aff_inv_eq ha).symm

private def C7 : Subgroup (Perm (Fin 7)) where
  carrier := {g | isAffPred (fun a => a = 1) g}
  one_mem' := ⟨1, 0, rfl, fun x => by fin_cases x <;> decide⟩
  mul_mem' := by
    rintro g h ⟨a1, b1, rfl, hg⟩ ⟨a2, b2, rfl, hh⟩
    refine ⟨1, b2 + b1, rfl, fun x => ?_⟩
    rw [Perm.mul_apply, hg, hh]
    have hmul : ∀ x b1 b2 : Fin 7, 1 * (1 * x + b2) + b1 = 1 * x + (b2 + b1) := by decide
    exact hmul x b1 b2
  inv_mem' := by
    rintro g ⟨a, b, rfl, hg⟩
    refine ⟨1, -b, rfl, fun y => ?_⟩
    apply g.injective
    rw [perm_apply_inv, hg]
    have hinv : ∀ y b : Fin 7, y = 1 * (1 * y + -b) + b := by decide
    exact hinv y b

private def D7 : Subgroup (Perm (Fin 7)) where
  carrier := {g | isAffPred (fun a => a = 1 ∨ a = 6) g}
  one_mem' := ⟨1, 0, Or.inl rfl, fun x => by fin_cases x <;> decide⟩
  mul_mem' := by
    rintro g h ⟨a1, b1, ha1, hg⟩ ⟨a2, b2, ha2, hh⟩
    refine ⟨a1 * a2, a1 * b2 + b1, ?_, fun x => ?_⟩
    · rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> decide
    · rw [Perm.mul_apply, hg, hh]; exact fin7_aff_comp
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
    have hinv : inv7 a = a := by rcases ha with rfl | rfl <;> decide
    refine ⟨inv7 a, -(inv7 a * b), hinv.symm ▸ ha, fun y => ?_⟩
    apply g.injective
    rw [perm_apply_inv, hg]
    exact (fin7_aff_inv_eq ha0).symm

private def F21 : Subgroup (Perm (Fin 7)) where
  carrier := {g | isAffPred (fun a => a = 1 ∨ a = 2 ∨ a = 4) g}
  one_mem' := ⟨1, 0, Or.inl rfl, fun x => by fin_cases x <;> decide⟩
  mul_mem' := by
    rintro g h ⟨a1, b1, ha1, hg⟩ ⟨a2, b2, ha2, hh⟩
    refine ⟨a1 * a2, a1 * b2 + b1, ?_, fun x => ?_⟩
    · rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with rfl | rfl | rfl <;> decide
    · rw [Perm.mul_apply, hg, hh]; exact fin7_aff_comp
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl | rfl <;> decide
    refine ⟨inv7 a, -(inv7 a * b), ?_, fun y => ?_⟩
    · rcases ha with rfl | rfl | rfl <;> decide
    · apply g.injective
      rw [perm_apply_inv, hg]
      exact (fin7_aff_inv_eq ha0).symm

private lemma sigma7_mem_C7 : sigma7 ∈ C7 := ⟨1, 1, rfl, fun x => by fin_cases x <;> decide⟩
private lemma sigma7_mem_D7 : sigma7 ∈ D7 := ⟨1, 1, Or.inl rfl, fun x => by fin_cases x <;> decide⟩
private lemma sigma7_mem_F21 : sigma7 ∈ F21 := ⟨1, 1, Or.inl rfl, fun x => by fin_cases x <;> decide⟩
private lemma sigma7_mem_AGL17 : sigma7 ∈ AGL17 :=
  ⟨1, 1, by decide, fun x => by fin_cases x <;> decide⟩

private lemma trans_of_sigma7_mem {H : Subgroup (Perm (Fin 7))} (hs : sigma7 ∈ H) :
    TransitiveSubgroup 7 H := by
  intro x y
  refine ⟨sigma7 ^ (y - x).val, H.pow_mem hs _, ?_⟩
  rw [sigma7_pow_apply, ofNat7_val]
  have hsub : ∀ x y : Fin 7, x + (y - x) = y := by decide
  exact hsub x y

private lemma aff_eq_unique {a1 b1 a2 b2 : Fin 7}
    (h : ∀ x : Fin 7, a1 * x + b1 = a2 * x + b2) : a1 = a2 ∧ b1 = b2 := by
  have h0 := h 0
  have h1 := h 1
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; revert h0 h1; decide)

private lemma card_aff_sub (P : Fin 7 → Prop) [DecidablePred P]
    (H : Subgroup (Perm (Fin 7))) (hP0 : ∀ a, P a → a ≠ 0)
    (hH : ∀ g, g ∈ H ↔ isAffPred P g) :
    Nat.card H = (Finset.univ.filter P).card * 7 := by
  let S := Finset.univ.filter P
  let f : (S × Fin 7) → H := fun ⟨⟨a, ha⟩, b⟩ =>
    ⟨affPerm a b (hP0 a (Finset.mem_filter.mp ha).2),
      (hH _).mpr ⟨a, b, (Finset.mem_filter.mp ha).2, fun _ => rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a1, ha1⟩, b1⟩ ⟨⟨a2, ha2⟩, b2⟩ heq
      have hfun : ∀ x, a1 * x + b1 = a2 * x + b2 := fun x =>
        congrArg (fun p : H => p.1 x) heq
      obtain ⟨rfl, rfl⟩ := aff_eq_unique hfun
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨a, b, ha, hgx⟩ := (hH g).mp hg
      refine ⟨⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, b⟩, ?_⟩
      apply Subtype.ext
      exact Perm.ext fun x => (hgx x).symm
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_prod,
    Nat.card_eq_fintype_card (α := S), Fintype.card_coe, Nat.card_fin]

private lemma card_C7 : Nat.card C7 = 7 := by
  have h := card_aff_sub (fun a => a = 1) C7 (by rintro a rfl; decide) (fun _ => Iff.rfl)
  have hc : (Finset.univ.filter (fun a : Fin 7 => a = 1)).card = 1 := by decide
  rw [h, hc]

private lemma card_D7 : Nat.card D7 = 14 := by
  have h := card_aff_sub (fun a => a = 1 ∨ a = 6) D7 (by rintro a (rfl | rfl) <;> decide)
    (fun _ => Iff.rfl)
  have hc : (Finset.univ.filter (fun a : Fin 7 => a = 1 ∨ a = 6)).card = 2 := by decide
  rw [h, hc]

private lemma card_F21 : Nat.card F21 = 21 := by
  have h := card_aff_sub (fun a => a = 1 ∨ a = 2 ∨ a = 4) F21
    (by rintro a (rfl | rfl | rfl) <;> decide) (fun _ => Iff.rfl)
  have hc : (Finset.univ.filter (fun a : Fin 7 => a = 1 ∨ a = 2 ∨ a = 4)).card = 3 := by decide
  rw [h, hc]

private lemma card_AGL17 : Nat.card AGL17 = 42 := by
  have h := card_aff_sub (fun a => a ≠ 0) AGL17 (fun _ ha => ha) (fun _ => Iff.rfl)
  have hc : (Finset.univ.filter (fun a : Fin 7 => a ≠ 0)).card = 6 := by decide
  rw [h, hc]

/-! ### Fano plane groups H_pos and H_neg (PSL(3, 2), order 168) -/

private def fanoLines : Finset (Finset (Fin 7)) :=
  Finset.univ.image (fun b : Fin 7 => ({b, b + 1, b + 3} : Finset (Fin 7)))

private def fanoLinesNeg : Finset (Finset (Fin 7)) :=
  Finset.univ.image (fun b : Fin 7 => ({b, b + 6, b + 4} : Finset (Fin 7)))

private def H_pos : Subgroup (Perm (Fin 7)) where
  carrier := {g | ∀ B ∈ fanoLines, B.image g ∈ fanoLines}
  one_mem' := fun B hB => by simpa using hB
  mul_mem' := fun {g h} hg hh B hB => by
    have : B.image (g * h) = (B.image h).image g := by
      ext x; simp [Perm.mul_apply]
    rw [this]
    exact hg _ (hh B hB)
  inv_mem' := fun {g} hg => by
    have hinj : Set.InjOn (fun B : Finset (Fin 7) => B.image g) fanoLines := by
      intro B1 _ B2 _ heq
      ext x
      have := congrArg (fun S => g x ∈ S) heq
      simpa [g.injective.eq_iff] using this
    have hsurj : fanoLines.image (fun B => B.image g) = fanoLines :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun B hB => hg B hB)
        (by rw [Finset.card_image_of_injOn hinj])
    intro B hB
    rw [← hsurj] at hB
    obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
    have : (B0.image (g : Perm (Fin 7))).image (g⁻¹ : Perm (Fin 7)) = B0 := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [perm_inv_apply] using hy
      · intro hx; exact ⟨g x, ⟨x, hx, rfl⟩, perm_inv_apply g x⟩
    rw [this]
    exact hB0

private def H_neg : Subgroup (Perm (Fin 7)) :=
  H_pos.map (MulAut.conj negPerm : Perm (Fin 7) →* Perm (Fin 7))

private lemma sigma7_mem_H_pos : sigma7 ∈ H_pos := by
  intro B hB
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
  refine Finset.mem_image.mpr ⟨b + 1, Finset.mem_univ _, ?_⟩
  fin_cases b <;> decide

private lemma mem_H_neg_iff (g : Perm (Fin 7)) :
    g ∈ H_neg ↔ ∀ B ∈ fanoLinesNeg, B.image g ∈ fanoLinesNeg := by
  have hmap : ∀ B : Finset (Fin 7), B ∈ fanoLinesNeg ↔ B.image negPerm ∈ fanoLines := by
    intro B
    simp only [fanoLinesNeg, fanoLines, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨-b, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, negPerm_apply]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨b, Or.inl rfl, rfl⟩
        · exact ⟨b + 6, Or.inr (Or.inl rfl), by fin_cases b <;> decide⟩
        · exact ⟨b + 4, Or.inr (Or.inr rfl), by fin_cases b <;> decide⟩
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by fin_cases b <;> decide))
        · exact Or.inr (Or.inr (by fin_cases b <;> decide))
    · rintro ⟨b, hb⟩
      refine ⟨-b, ?_⟩
      have hB : B = (B.image negPerm).image negPerm := by
        ext x
        simp only [Finset.mem_image, negPerm_apply]
        constructor
        · intro hx; exact ⟨-x, ⟨x, hx, rfl⟩, by fin_cases x <;> decide⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          have : -(-y) = y := by fin_cases y <;> decide
          rwa [this]
      rw [hB, ← hb]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, negPerm_apply]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨b, Or.inl rfl, rfl⟩
        · exact ⟨b + 1, Or.inr (Or.inl rfl), by fin_cases b <;> decide⟩
        · exact ⟨b + 3, Or.inr (Or.inr rfl), by fin_cases b <;> decide⟩
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by fin_cases b <;> decide))
        · exact Or.inr (Or.inr (by fin_cases b <;> decide))
  constructor
  · rintro ⟨h, hh, rfl⟩ B hB
    rw [hmap]
    have h1 : (B.image (MulAut.conj negPerm h)).image negPerm = (B.image negPerm).image h := by
      ext x
      simp only [Finset.mem_image, MulAut.conj_apply, Perm.mul_apply, negPerm_inv, negPerm_apply]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨-y, ⟨y, hy, rfl⟩, by generalize h (-y) = z; fin_cases z <;> decide⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨-(h (-y)), ⟨y, hy, rfl⟩, by generalize h (-y) = z; fin_cases z <;> decide⟩
    change (B.image (MulAut.conj negPerm h)).image negPerm ∈ fanoLines
    rw [h1]
    exact hh _ ((hmap B).mp hB)
  · intro hg
    refine ⟨MulAut.conj negPerm g, ?_, ?_⟩
    · intro B hB
      have hB' : B.image negPerm ∈ fanoLinesNeg := by
        rw [hmap]
        have : (B.image negPerm).image negPerm = B := by
          ext x
          simp only [Finset.mem_image, negPerm_apply]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            have : -(-y) = y := by fin_cases y <;> decide
            rwa [this]
          · intro hx; exact ⟨-x, ⟨x, hx, rfl⟩, by fin_cases x <;> decide⟩
        rwa [this]
      have h2 := (hmap _).mp (hg _ hB')
      have h3 : ((B.image negPerm).image g).image negPerm = B.image (MulAut.conj negPerm g) := by
        ext x
        simp only [Finset.mem_image, MulAut.conj_apply, Perm.mul_apply, negPerm_inv, negPerm_apply]
        constructor
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨g (-y), ⟨-y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      rwa [h3] at h2
    · exact Perm.ext fun x => by
        change (MulAut.conj negPerm (MulAut.conj negPerm g)) x = g x
        simp only [MulAut.conj_apply, Perm.mul_apply, negPerm_inv, negPerm_apply]
        have hx : -(-x) = x := by fin_cases x <;> decide
        rw [hx]
        generalize g x = z; fin_cases z <;> decide

/-! ### Fast kernel-decidable permutation representation P7 -/

private structure P7 where
  v0 : Fin 7
  v1 : Fin 7
  v2 : Fin 7
  v3 : Fin 7
  v4 : Fin 7
  v5 : Fin 7
  v6 : Fin 7
  deriving DecidableEq

private def P7.ap (p : P7) : Fin 7 → Fin 7
  | ⟨0, _⟩ => p.v0
  | ⟨1, _⟩ => p.v1
  | ⟨2, _⟩ => p.v2
  | ⟨3, _⟩ => p.v3
  | ⟨4, _⟩ => p.v4
  | ⟨5, _⟩ => p.v5
  | ⟨6, _⟩ => p.v6

private def P7.ofPerm (g : Perm (Fin 7)) : P7 :=
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6⟩

private def P7.mul (p q : P7) : P7 :=
  ⟨p.ap q.v0, p.ap q.v1, p.ap q.v2, p.ap q.v3, p.ap q.v4, p.ap q.v5, p.ap q.v6⟩

private def P7.one : P7 := ⟨0, 1, 2, 3, 4, 5, 6⟩

private def P7.sig (k : Fin 7) : P7 :=
  ⟨k, 1 + k, 2 + k, 3 + k, 4 + k, 5 + k, 6 + k⟩

private def P7.findPre (p : P7) (y : Fin 7) : Fin 7 :=
  if p.v0 = y then 0 else
  if p.v1 = y then 1 else
  if p.v2 = y then 2 else
  if p.v3 = y then 3 else
  if p.v4 = y then 4 else
  if p.v5 = y then 5 else 6

private def P7.inv (p : P7) : P7 :=
  ⟨p.findPre 0, p.findPre 1, p.findPre 2, p.findPre 3, p.findPre 4, p.findPre 5, p.findPre 6⟩

private lemma P7.ap_ofPerm (g : Perm (Fin 7)) (x : Fin 7) : (P7.ofPerm g).ap x = g x := by
  fin_cases x <;> rfl

private lemma P7.ext_ap {p q : P7} (h : ∀ x, p.ap x = q.ap x) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  dsimp [P7.ap] at h0 h1 h2 h3 h4 h5 h6
  subst h0 h1 h2 h3 h4 h5 h6; rfl

private lemma P7.ofPerm_mul (g h : Perm (Fin 7)) :
    P7.ofPerm (g * h) = P7.mul (P7.ofPerm g) (P7.ofPerm h) := by
  apply P7.ext_ap; intro x
  rw [P7.ap_ofPerm]
  fin_cases x <;> exact (P7.ap_ofPerm g _).symm

private lemma P7.ofPerm_sig (k : ℕ) :
    P7.ofPerm (sigma7 ^ k) = P7.sig (ofNat7 k) := by
  apply P7.ext_ap; intro x
  rw [P7.ap_ofPerm, sigma7_pow_apply]
  generalize ofNat7 k = y
  fin_cases x <;> fin_cases y <;> decide

private lemma P7.ofPerm_inv (g : Perm (Fin 7)) :
    P7.ofPerm g⁻¹ = (P7.ofPerm g).inv := by
  apply P7.ext_ap; intro y
  rw [P7.ap_ofPerm]
  have hfp : (P7.ofPerm g).findPre y = g⁻¹ y := by
    have hg : g (g⁻¹ y) = y := perm_apply_inv g y
    unfold P7.findPre P7.ofPerm
    dsimp
    by_cases h0 : g 0 = y
    · rw [if_pos h0]; exact (g.injective (h0.trans hg.symm))
    · rw [if_neg h0]
      by_cases h1 : g 1 = y
      · rw [if_pos h1]; exact (g.injective (h1.trans hg.symm))
      · rw [if_neg h1]
        by_cases h2 : g 2 = y
        · rw [if_pos h2]; exact (g.injective (h2.trans hg.symm))
        · rw [if_neg h2]
          by_cases h3 : g 3 = y
          · rw [if_pos h3]; exact (g.injective (h3.trans hg.symm))
          · rw [if_neg h3]
            by_cases h4 : g 4 = y
            · rw [if_pos h4]; exact (g.injective (h4.trans hg.symm))
            · rw [if_neg h4]
              by_cases h5 : g 5 = y
              · rw [if_pos h5]; exact (g.injective (h5.trans hg.symm))
              · rw [if_neg h5]
                have h6 : g⁻¹ y = 6 := by
                  generalize hz : g⁻¹ y = z
                  rw [hz] at hg
                  fin_cases z <;> dsimp at hg ⊢ <;>
                    first
                    | rfl
                    | exact absurd hg h0
                    | exact absurd hg h1
                    | exact absurd hg h2
                    | exact absurd hg h3
                    | exact absurd hg h4
                    | exact absurd hg h5
                exact h6.symm
  fin_cases y <;> simpa [P7.inv, P7.ap] using hfp.symm

private def P7.movedCount (p : P7) : ℕ :=
  (if p.v0 == 0 then 0 else 1) +
  (if p.v1 == 1 then 0 else 1) +
  (if p.v2 == 2 then 0 else 1) +
  (if p.v3 == 3 then 0 else 1) +
  (if p.v4 == 4 then 0 else 1) +
  (if p.v5 == 5 then 0 else 1) +
  (if p.v6 == 6 then 0 else 1)

private def P7.is23 (p : P7) : Bool :=
  let c := p.movedCount
  c == 2 || c == 3

private def isFanoTriplePos (x y z : Fin 7) : Bool :=
  let s := x + y + z
  let b := 5 * s + 1
  (x == b && ((y == b + 1 && z == b + 3) || (y == b + 3 && z == b + 1))) ||
  (y == b && ((x == b + 1 && z == b + 3) || (x == b + 3 && z == b + 1))) ||
  (z == b && ((x == b + 1 && y == b + 3) || (x == b + 3 && y == b + 1)))

private def isFanoTripleNeg (x y z : Fin 7) : Bool :=
  isFanoTriplePos (-x) (-y) (-z)

private def P7.isHPos (p : P7) : Bool :=
  isFanoTriplePos p.v0 p.v1 p.v3 &&
  isFanoTriplePos p.v1 p.v2 p.v4 &&
  isFanoTriplePos p.v2 p.v3 p.v5 &&
  isFanoTriplePos p.v3 p.v4 p.v6 &&
  isFanoTriplePos p.v4 p.v5 p.v0 &&
  isFanoTriplePos p.v5 p.v6 p.v1 &&
  isFanoTriplePos p.v6 p.v0 p.v2

private def P7.isHNeg (p : P7) : Bool :=
  isFanoTripleNeg p.v0 p.v6 p.v4 &&
  isFanoTripleNeg p.v1 p.v0 p.v5 &&
  isFanoTripleNeg p.v2 p.v1 p.v6 &&
  isFanoTripleNeg p.v3 p.v2 p.v0 &&
  isFanoTripleNeg p.v4 p.v3 p.v1 &&
  isFanoTripleNeg p.v5 p.v4 p.v2 &&
  isFanoTripleNeg p.v6 p.v5 p.v3

private def P7.isAGL (p : P7) : Bool :=
  let a := p.v1 - p.v0
  let b := p.v0
  a != 0 &&
  p.v2 == a * 2 + b &&
  p.v3 == a * 3 + b &&
  p.v4 == a * 4 + b &&
  p.v5 == a * 5 + b &&
  p.v6 == a * 6 + b

private lemma isFanoTriplePos_iff (x y z : Fin 7) :
    isFanoTriplePos x y z = true ↔ ({x, y, z} : Finset (Fin 7)) ∈ fanoLines := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma P7.isHPos_iff (g : Perm (Fin 7)) :
    (P7.ofPerm g).isHPos = true ↔ g ∈ H_pos := by
  have h1 : g ∈ H_pos ↔ ∀ b : Fin 7, ({g b, g (b + 1), g (b + 3)} : Finset (Fin 7)) ∈ fanoLines := by
    constructor
    · intro hg b
      have hmem : ({b, b + 1, b + 3} : Finset (Fin 7)) ∈ fanoLines :=
        Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      have himg := hg _ hmem
      have heq : ({b, b + 1, b + 3} : Finset (Fin 7)).image g = {g b, g (b + 1), g (b + 3)} := by
        ext x; simp
      rwa [heq] at himg
    · intro h B hB
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      have heq : ({b, b + 1, b + 3} : Finset (Fin 7)).image g = {g b, g (b + 1), g (b + 3)} := by
        ext x; simp
      rw [heq]; exact h b
  have hf : (∀ b : Fin 7, ({g b, g (b + 1), g (b + 3)} : Finset (Fin 7)) ∈ fanoLines) ↔
      ({g 0, g 1, g 3} : Finset (Fin 7)) ∈ fanoLines ∧
      ({g 1, g 2, g 4} : Finset (Fin 7)) ∈ fanoLines ∧
      ({g 2, g 3, g 5} : Finset (Fin 7)) ∈ fanoLines ∧
      ({g 3, g 4, g 6} : Finset (Fin 7)) ∈ fanoLines ∧
      ({g 4, g 5, g 0} : Finset (Fin 7)) ∈ fanoLines ∧
      ({g 5, g 6, g 1} : Finset (Fin 7)) ∈ fanoLines ∧
      ({g 6, g 0, g 2} : Finset (Fin 7)) ∈ fanoLines := by
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ b
      fin_cases b <;> assumption
  rw [h1, hf]
  simp only [P7.isHPos, P7.ofPerm, Bool.and_eq_true, isFanoTriplePos_iff]
  tauto

private lemma isFanoTripleNeg_iff (x y z : Fin 7) :
    isFanoTripleNeg x y z = true ↔ ({x, y, z} : Finset (Fin 7)) ∈ fanoLinesNeg := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma P7.isHNeg_iff (g : Perm (Fin 7)) :
    (P7.ofPerm g).isHNeg = true ↔ g ∈ H_neg := by
  rw [mem_H_neg_iff]
  have h1 : (∀ B ∈ fanoLinesNeg, B.image g ∈ fanoLinesNeg) ↔
      ∀ b : Fin 7, ({g b, g (b + 6), g (b + 4)} : Finset (Fin 7)) ∈ fanoLinesNeg := by
    constructor
    · intro hg b
      have hmem : ({b, b + 6, b + 4} : Finset (Fin 7)) ∈ fanoLinesNeg :=
        Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      have himg := hg _ hmem
      have heq : ({b, b + 6, b + 4} : Finset (Fin 7)).image g = {g b, g (b + 6), g (b + 4)} := by
        ext x; simp
      rwa [heq] at himg
    · intro h B hB
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      have heq : ({b, b + 6, b + 4} : Finset (Fin 7)).image g = {g b, g (b + 6), g (b + 4)} := by
        ext x; simp
      rw [heq]; exact h b
  have hf : (∀ b : Fin 7, ({g b, g (b + 6), g (b + 4)} : Finset (Fin 7)) ∈ fanoLinesNeg) ↔
      ({g 0, g 6, g 4} : Finset (Fin 7)) ∈ fanoLinesNeg ∧
      ({g 1, g 0, g 5} : Finset (Fin 7)) ∈ fanoLinesNeg ∧
      ({g 2, g 1, g 6} : Finset (Fin 7)) ∈ fanoLinesNeg ∧
      ({g 3, g 2, g 0} : Finset (Fin 7)) ∈ fanoLinesNeg ∧
      ({g 4, g 3, g 1} : Finset (Fin 7)) ∈ fanoLinesNeg ∧
      ({g 5, g 4, g 2} : Finset (Fin 7)) ∈ fanoLinesNeg ∧
      ({g 6, g 5, g 3} : Finset (Fin 7)) ∈ fanoLinesNeg := by
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ b
      fin_cases b <;> assumption
  rw [h1, hf]
  simp only [P7.isHNeg, P7.ofPerm, Bool.and_eq_true, isFanoTripleNeg_iff]
  tauto

private lemma P7.isAGL_iff (g : Perm (Fin 7)) :
    (P7.ofPerm g).isAGL = true ↔ g ∈ AGL17 := by
  constructor
  · intro h
    simp only [P7.isAGL, P7.ofPerm, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨ha, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨g 1 - g 0, g 0, ha, fun x => ?_⟩
    have h0 : ∀ u v : Fin 7, v = (u - v) * 0 + v := by decide
    have h1 : ∀ u v : Fin 7, u = (u - v) * 1 + v := by decide
    fin_cases x
    · exact h0 (g 1) (g 0)
    · exact h1 (g 1) (g 0)
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · rintro ⟨a, b, ha, hg⟩
    simp only [P7.isAGL, P7.ofPerm, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    have h0' : ∀ u v : Fin 7, u * 0 + v = v := by decide
    have h1' : ∀ u v : Fin 7, (u * 1 + v) - v = u := by decide
    have h0 : g 0 = b := (hg 0).trans (h0' a b)
    have h1 : g 1 - g 0 = a := by
      rw [h0, hg 1]; exact h1' a b
    rw [h1, h0]
    exact ⟨⟨⟨⟨⟨ha, hg 2⟩, hg 3⟩, hg 4⟩, hg 5⟩, hg 6⟩

/-! ### Enumerating all 720 permutations fixing 0 -/

private def insertEverywhere (x : Fin 7) : List (Fin 7) → List (List (Fin 7))
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

private def listPerms : List (Fin 7) → List (List (Fin 7))
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap (insertEverywhere x)

private lemma mem_insertEverywhere (x : Fin 7) (l1 l2 : List (Fin 7)) :
    l1 ++ x :: l2 ∈ insertEverywhere x (l1 ++ l2) := by
  induction l1 with
  | nil =>
    cases l2 with
    | nil => simp [insertEverywhere]
    | cons y ys => simp [insertEverywhere]
  | cons y ys ih =>
    simp only [List.cons_append, insertEverywhere, List.mem_cons, List.mem_map]
    right
    exact ⟨ys ++ x :: l2, ih, rfl⟩

private lemma mem_listPerms_of_perm {xs l : List (Fin 7)} (h : l.Perm xs) :
    l ∈ listPerms xs := by
  induction xs generalizing l with
  | nil =>
    rw [List.perm_nil.mp h]
    simp [listPerms]
  | cons x xs ih =>
    have hx : x ∈ l := h.symm.subset (List.mem_cons_self ..)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
    have h' : (l1 ++ l2).Perm xs := by
      have h1 : (x :: (l1 ++ l2)).Perm (l1 ++ x :: l2) := List.perm_middle.symm
      exact (h1.trans h).cons_inv
    simp only [listPerms, List.mem_flatMap]
    exact ⟨l1 ++ l2, ih h', mem_insertEverywhere x l1 l2⟩

private def listToP7 : List (Fin 7) → P7
  | [a1, a2, a3, a4, a5, a6] => ⟨0, a1, a2, a3, a4, a5, a6⟩
  | _ => P7.one

private def allP7_0 : List P7 :=
  (listPerms [1, 2, 3, 4, 5, 6]).map listToP7

private lemma ofPerm_mem_allP7_0 (g : Perm (Fin 7)) (hg0 : g 0 = 0) :
    P7.ofPerm g ∈ allP7_0 := by
  let l : List (Fin 7) := [g 1, g 2, g 3, g 4, g 5, g 6]
  have hl_nodup : l.Nodup := by
    have h1 : ([1, 2, 3, 4, 5, 6] : List (Fin 7)).Nodup := by decide
    simpa [l] using h1.map g.injective
  have hl_sub : ∀ x ∈ l, x ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7)) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact fun h => by have := g.injective (h.trans hg0.symm); revert this; decide
    fin_cases x
    · exact absurd rfl hx0
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hl_perm : l.Perm [1, 2, 3, 4, 5, 6] := by
    rw [List.perm_iff_count]
    intro x
    have h12 : ([1, 2, 3, 4, 5, 6] : List (Fin 7)).Nodup := by decide
    have hmem_iff : x ∈ l ↔ x ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7)) := by
      constructor
      · exact hl_sub x
      · intro hx
        have hgx0 : g⁻¹ x ≠ 0 := fun h => by
          have : x = 0 := by
            calc x = g (g⁻¹ x) := (perm_apply_inv g x).symm
              _ = g 0 := by rw [h]
              _ = 0 := hg0
          subst this; revert hx; decide
        have hmem_pre : g⁻¹ x ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7)) := by
          generalize g⁻¹ x = y at hgx0 ⊢
          fin_cases y <;> dsimp at hgx0 ⊢
          · exact absurd rfl hgx0
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
        have : l = ([1, 2, 3, 4, 5, 6] : List (Fin 7)).map g := rfl
        rw [this]
        exact List.mem_map.mpr ⟨g⁻¹ x, hmem_pre, perm_apply_inv g x⟩
    by_cases hx : x ∈ l
    · rw [List.count_eq_one_of_mem hl_nodup hx,
        List.count_eq_one_of_mem h12 (hmem_iff.mp hx)]
    · rw [List.count_eq_zero.mpr hx,
        List.count_eq_zero.mpr (mt hmem_iff.mpr hx)]
  have hmem := mem_listPerms_of_perm hl_perm
  refine List.mem_map.mpr ⟨l, hmem, ?_⟩
  simp [l, listToP7, P7.ofPerm, hg0]

/-! ### Cardinality of H_pos = 168 -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma card_H_pos_stab :
    Nat.card (MulAction.stabilizer H_pos (0 : Fin 7)) = 24 := by
  let L := allP7_0.filter P7.isHPos
  have hL_len : L.length = 24 := by decide
  have hL_nodup : L.Nodup := by decide
  let toL : MulAction.stabilizer H_pos (0 : Fin 7) → {p : P7 // p ∈ L} :=
    fun ⟨⟨g, hgH⟩, hg0⟩ =>
      ⟨P7.ofPerm g, List.mem_filter.mpr ⟨ofPerm_mem_allP7_0 g hg0, (P7.isHPos_iff g).mpr hgH⟩⟩
  have htoL_inj : Function.Injective toL := by
    rintro ⟨⟨g1, _⟩, _⟩ ⟨⟨g2, _⟩, _⟩ h
    apply Subtype.ext; apply Subtype.ext; refine Perm.ext fun x => ?_
    have hval := congrArg (fun z : {p : P7 // p ∈ L} => z.1.ap x) h
    simpa [toL, P7.ap_ofPerm] using hval
  have htoL_surj : Function.Surjective toL := by
    rintro ⟨p, hp⟩
    have hmem : p ∈ allP7_0 := (List.mem_filter.mp hp).1
    have hpos : p.isHPos = true := (List.mem_filter.mp hp).2
    have hbij : Function.Bijective p.ap := by
      have hall : allP7_0.all (fun q =>
        ([q.v0, q.v1, q.v2, q.v3, q.v4, q.v5, q.v6] : List (Fin 7)).Nodup) = true := by decide
      have hnd : ([p.v0, p.v1, p.v2, p.v3, p.v4, p.v5, p.v6] : List (Fin 7)).Nodup := by
        simpa using (List.all_eq_true.mp hall p hmem)
      have hinj : Function.Injective p.ap := by
        intro x y hxy
        let l : List (Fin 7) := [p.v0, p.v1, p.v2, p.v3, p.v4, p.v5, p.v6]
        have hidx : ∀ i : Fin 7, l[i.val]'(by simp [l]) = p.ap i := by
          intro i; fin_cases i <;> rfl
        have hl : l[x.val]'(by simp [l]) = l[y.val]'(by simp [l]) := by
          rw [hidx x, hidx y, hxy]
        have hfin : (⟨x.val, by simp [l]⟩ : Fin l.length) = ⟨y.val, by simp [l]⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) hl
        exact Fin.ext (congrArg Fin.val hfin)
      exact Finite.injective_iff_bijective.mp hinj
    let g : Perm (Fin 7) := Equiv.ofBijective p.ap hbij
    have hg_ofPerm : P7.ofPerm g = p := by
      apply P7.ext_ap; intro x; rw [P7.ap_ofPerm]; rfl
    have hg0 : g 0 = 0 := by
      have hall0 : allP7_0.all (fun q => q.v0 == 0) = true := by decide
      have hv0 : p.v0 = 0 := by simpa using (List.all_eq_true.mp hall0 p hmem)
      exact hv0
    have hgH : g ∈ H_pos := (P7.isHPos_iff g).mp (hg_ofPerm ▸ hpos)
    refine ⟨⟨⟨g, hgH⟩, hg0⟩, ?_⟩
    exact Subtype.ext hg_ofPerm
  have heq : Nat.card {p : P7 // p ∈ L} = L.length := by
    let gL : Fin L.length → {p : P7 // p ∈ L} := fun i => ⟨L[i.val], List.getElem_mem i.isLt⟩
    have hgL : Function.Bijective gL := by
      constructor
      · intro i j hij
        have hv : L[i.val] = L[j.val] := congrArg Subtype.val hij
        exact (List.nodup_iff_injective_getElem.mp hL_nodup) hv
      · rintro ⟨p, hp⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [← Nat.card_fin L.length]
    exact (Nat.card_congr (Equiv.ofBijective gL hgL)).symm
  rw [Nat.card_congr (Equiv.ofBijective toL ⟨htoL_inj, htoL_surj⟩), heq, hL_len]

private lemma card_H_pos : Nat.card H_pos = 168 := by
  have h := card_eq_n_mul_stab ⟨H_pos, trans_of_sigma7_mem sigma7_mem_H_pos⟩
  change Nat.card H_pos = 7 * Nat.card (MulAction.stabilizer H_pos (0 : Fin 7)) at h
  rw [h, card_H_pos_stab]

private lemma card_A7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
  have hm := (alternatingGroup (Fin 7)).card_mul_index
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hm
  have h5040 : Nat.factorial 7 = 5040 := by decide
  omega

private lemma card_S7 : Nat.card (⊤ : Subgroup (Perm (Fin 7))) = 5040 := by
  rw [Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_perm, Nat.card_fin]
  decide

private lemma sigma7_mem_A7 : sigma7 ∈ alternatingGroup (Fin 7) := by
  rw [Perm.mem_alternatingGroup]
  decide

/-! ### The 7 canonical representatives and pairwise non-conjugacy -/

private def G7_reps : Fin 7 → T 7 :=
  ![⟨C7, trans_of_sigma7_mem sigma7_mem_C7⟩,
    ⟨D7, trans_of_sigma7_mem sigma7_mem_D7⟩,
    ⟨F21, trans_of_sigma7_mem sigma7_mem_F21⟩,
    ⟨AGL17, trans_of_sigma7_mem sigma7_mem_AGL17⟩,
    ⟨H_pos, trans_of_sigma7_mem sigma7_mem_H_pos⟩,
    ⟨alternatingGroup (Fin 7), trans_of_sigma7_mem sigma7_mem_A7⟩,
    ⟨⊤, trans_of_sigma7_mem (Subgroup.mem_top _)⟩]

private lemma G7_reps_card (i : Fin 7) :
    Nat.card (G7_reps i).1 = (![7, 14, 21, 42, 168, 2520, 5040] : Fin 7 → ℕ) i := by
  fin_cases i
  · exact card_C7
  · exact card_D7
  · exact card_F21
  · exact card_AGL17
  · exact card_H_pos
  · exact card_A7
  · exact card_S7

private lemma G7_reps_diff : ∀ i j : Fin 7, i ≠ j → ¬ conjRel 7 (G7_reps i) (G7_reps j) := by
  intro i j hij hrel
  have hc := card_eq_of_conjRel hrel
  rw [G7_reps_card i, G7_reps_card j] at hc
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### Conjugating any transitive subgroup of S_7 so that sigma7 belongs to it -/

private lemma exists_conj_sigma7_mem (H : T 7) :
    ∃ g : Perm (Fin 7), sigma7 ∈ H.1.map (MulAut.conj g : Perm (Fin 7) →* Perm (Fin 7)) := by
  classical
  have hdvd : 7 ∣ Nat.card H.1 := by
    rw [card_eq_n_mul_stab H]
    exact dvd_mul_right 7 _
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨⟨τ, hτH⟩, hord⟩ :=
    exists_prime_orderOf_dvd_card (G := H.1) 7 (by rw [← Nat.card_eq_fintype_card]; exact hdvd)
  have hord' : orderOf τ = 7 :=
    (orderOf_injective H.1.subtype Subtype.val_injective ⟨τ, hτH⟩).trans hord
  have hpow7 : τ ^ 7 = 1 := by
    have h := pow_orderOf_eq_one τ
    rwa [hord'] at h
  have hpow_mod : ∀ n : ℕ, τ ^ n = τ ^ (n % 7) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, hpow7, one_pow, one_mul]
  have hnofix : ∀ x : Fin 7, τ x ≠ x := by
    intro x hx
    let e : {y : Fin 7 // y ≠ x} ≃ Fin 6 :=
      Fintype.equivOfCardEq (by
        simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin])
    let τ' : Perm {y : Fin 7 // y ≠ x} :=
      { toFun := fun ⟨y, hy⟩ => ⟨τ y, fun h => hy (τ.injective (h.trans hx.symm))⟩
        invFun := fun ⟨y, hy⟩ => ⟨τ⁻¹ y, fun h => hy (by
          have := congrArg τ h; rw [perm_apply_inv, hx] at this; exact this)⟩
        left_inv := fun ⟨y, _⟩ => by ext; simp [perm_inv_apply]
        right_inv := fun ⟨y, _⟩ => by ext; simp [perm_apply_inv] }
    have hpow : τ ^ 720 = 1 := by
      have hcard : Fintype.card (Perm {y : Fin 7 // y ≠ x}) = 720 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.permCongr e), Nat.card_perm, Nat.card_fin]
        decide
      have h720 : τ' ^ 720 = 1 := by rw [← hcard]; exact pow_card_eq_one
      refine Perm.ext fun y => ?_
      by_cases hy : y = x
      · subst hy
        have hfix : ∀ k : ℕ, (τ ^ k) y = y := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hx]
        exact hfix 720
      · have hval : ∀ k : ℕ, ((τ' ^ k) ⟨y, hy⟩).val = (τ ^ k) y := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
            exact congrArg τ ih
        have := congrArg (fun f : Perm {y : Fin 7 // y ≠ x} => (f ⟨y, hy⟩).val) h720
        simpa [hval] using this
    have hd : orderOf τ ∣ 720 := orderOf_dvd_of_pow_eq_one hpow
    rw [hord'] at hd
    revert hd; decide
  have hinj : Function.Injective (fun k : Fin 7 => (τ ^ k.val) 0) := by
    have haux : ∀ i j : Fin 7, (τ ^ i.val) 0 = (τ ^ j.val) 0 → i.val < j.val → False := by
      intro i j hij hlt
      let d := j.val - i.val
      have hd0 : 0 < d := by omega
      have hd7 : d < 7 := by omega
      have hfix_d : (τ ^ d) 0 = 0 := by
        have hj : j.val = i.val + d := by omega
        rw [hj, pow_add, Perm.mul_apply] at hij
        exact (τ ^ i.val).injective hij.symm
      have ⟨u, huv⟩ : ∃ u : ℕ, (d * u) % 7 = 1 := by
        interval_cases d
        · exact ⟨1, by decide⟩
        · exact ⟨4, by decide⟩
        · exact ⟨5, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨6, by decide⟩
      have hfix_pow : ∀ k : ℕ, ((τ ^ d) ^ k) 0 = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix_d]
      have h1 : (τ ^ (d * u)) 0 = 0 := by rw [pow_mul]; exact hfix_pow u
      rw [hpow_mod (d * u), huv, pow_one] at h1
      exact hnofix 0 h1
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact haux i j hij hlt
    · exact haux j i hij.symm hgt
  let e : Perm (Fin 7) := Equiv.ofBijective (fun k : Fin 7 => (τ ^ k.val) 0)
    (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e⁻¹, τ, hτH, Perm.ext fun k => ?_⟩
  change (MulAut.conj e⁻¹ τ) k = sigma7 k
  simp only [MulAut.conj_apply, Perm.mul_apply, inv_inv]
  apply e.injective
  rw [perm_apply_inv]
  change τ ((τ ^ k.val) 0) = (τ ^ (k + 1).val) 0
  rw [← Perm.mul_apply, ← pow_succ']
  have hmod : (k.val + 1) % 7 = (k + 1).val := rfl
  rw [hpow_mod (k.val + 1), hmod]

/-! ### Case 1: H ≤ AGL17 -/

private lemma classify_le_AGL17 {H : Subgroup (Perm (Fin 7))} (hs : sigma7 ∈ H)
    (hle : H ≤ AGL17) :
    H = C7 ∨ H = D7 ∨ H = F21 ∨ H = AGL17 := by
  have htrans : ∀ b : Fin 7, affPerm 1 b (by decide) ∈ H := by
    intro b
    have : affPerm 1 b (by decide) = sigma7 ^ b.val := Perm.ext fun x => by
      rw [affPerm_apply, sigma7_pow_apply, ofNat7_val]
      have h1 : ∀ x b : Fin 7, 1 * x + b = x + b := by decide
      exact h1 x b
    rw [this]
    exact H.pow_mem hs _
  have hmem_iff : ∀ a b : Fin 7, (ha : a ≠ 0) →
      (affPerm a b ha ∈ H ↔ affPerm a 0 ha ∈ H) := by
    intro a b ha
    have hmul : affPerm a b ha = affPerm 1 b (by decide) * affPerm a 0 ha :=
      Perm.ext fun x => by
        rw [Perm.mul_apply, affPerm_apply, affPerm_apply, affPerm_apply]
        have h2 : ∀ a b x : Fin 7, a * x + b = 1 * (a * x + 0) + b := by decide
        exact h2 a b x
    rw [hmul]
    exact ⟨fun h => by
      have := H.mul_mem (H.inv_mem (htrans b)) h
      simpa [mul_assoc] using this,
      fun h => H.mul_mem (htrans b) h⟩
  have h2 : affPerm 2 0 (by decide) ∈ H → affPerm 4 0 (by decide) ∈ H := by
    intro h
    have : affPerm 4 0 (by decide) = affPerm 2 0 (by decide) * affPerm 2 0 (by decide) :=
      Perm.ext fun x => by fin_cases x <;> decide
    rw [this]; exact H.mul_mem h h
  have h4 : affPerm 4 0 (by decide) ∈ H → affPerm 2 0 (by decide) ∈ H := by
    intro h
    have : affPerm 2 0 (by decide) = affPerm 4 0 (by decide) * affPerm 4 0 (by decide) :=
      Perm.ext fun x => by fin_cases x <;> decide
    rw [this]; exact H.mul_mem h h
  have h3 : affPerm 3 0 (by decide) ∈ H →
      affPerm 2 0 (by decide) ∈ H ∧ affPerm 6 0 (by decide) ∈ H := by
    intro h
    have h9 : affPerm 2 0 (by decide) = affPerm 3 0 (by decide) * affPerm 3 0 (by decide) :=
      Perm.ext fun x => by fin_cases x <;> decide
    have h27 : affPerm 6 0 (by decide) = affPerm 2 0 (by decide) * affPerm 3 0 (by decide) :=
      Perm.ext fun x => by fin_cases x <;> decide
    have h2m : affPerm 2 0 (by decide) ∈ H := h9 ▸ H.mul_mem h h
    exact ⟨h2m, h27 ▸ H.mul_mem h2m h⟩
  have h5 : affPerm 5 0 (by decide) ∈ H →
      affPerm 4 0 (by decide) ∈ H ∧ affPerm 6 0 (by decide) ∈ H := by
    intro h
    have h25 : affPerm 4 0 (by decide) = affPerm 5 0 (by decide) * affPerm 5 0 (by decide) :=
      Perm.ext fun x => by fin_cases x <;> decide
    have h125 : affPerm 6 0 (by decide) = affPerm 4 0 (by decide) * affPerm 5 0 (by decide) :=
      Perm.ext fun x => by fin_cases x <;> decide
    have h4m : affPerm 4 0 (by decide) ∈ H := h25 ▸ H.mul_mem h h
    exact ⟨h4m, h125 ▸ H.mul_mem h4m h⟩
  by_cases hm6 : affPerm 6 0 (by decide) ∈ H
  · by_cases hm2 : affPerm 2 0 (by decide) ∈ H
    · right; right; right
      ext g; constructor
      · exact fun hg => hle hg
      · rintro ⟨a, b, ha, hg⟩
        have hg_eq : g = affPerm a b ha := Perm.ext fun x => hg x
        rw [hg_eq, hmem_iff]
        fin_cases a <;> dsimp
        · exact absurd rfl ha
        · simpa using htrans 0
        · exact hm2
        · have : affPerm 3 0 (by decide) = affPerm 6 0 (by decide) * affPerm 4 0 (by decide) :=
            Perm.ext fun x => by fin_cases x <;> decide
          rw [this]; exact H.mul_mem hm6 (h2 hm2)
        · exact h2 hm2
        · have : affPerm 5 0 (by decide) = affPerm 6 0 (by decide) * affPerm 2 0 (by decide) :=
            Perm.ext fun x => by fin_cases x <;> decide
          rw [this]; exact H.mul_mem hm6 hm2
        · exact hm6
    · right; left
      ext g; constructor
      · intro hg
        obtain ⟨a, b, ha, hgx⟩ := hle hg
        have hg_eq : g = affPerm a b ha := Perm.ext fun x => hgx x
        have haH : affPerm a 0 ha ∈ H := (hmem_iff a b ha).mp (hg_eq ▸ hg)
        refine ⟨a, b, ?_, hgx⟩
        fin_cases a <;> dsimp at ha haH ⊢
        · exact absurd rfl ha
        · exact Or.inl rfl
        · exact absurd haH hm2
        · exact absurd (h3 haH).1 hm2
        · exact absurd (h4 haH) hm2
        · exact absurd (h4 (h5 haH).1) hm2
        · exact Or.inr rfl
      · rintro ⟨a, b, ha, hgx⟩
        have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
        have hg_eq : g = affPerm a b ha0 := Perm.ext fun x => hgx x
        rw [hg_eq, hmem_iff]
        rcases ha with rfl | rfl
        · simpa using htrans 0
        · exact hm6
  · by_cases hm2 : affPerm 2 0 (by decide) ∈ H
    · right; right; left
      ext g; constructor
      · intro hg
        obtain ⟨a, b, ha, hgx⟩ := hle hg
        have hg_eq : g = affPerm a b ha := Perm.ext fun x => hgx x
        have haH : affPerm a 0 ha ∈ H := (hmem_iff a b ha).mp (hg_eq ▸ hg)
        refine ⟨a, b, ?_, hgx⟩
        fin_cases a <;> dsimp at ha haH ⊢
        · exact absurd rfl ha
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd (h3 haH).2 hm6
        · exact Or.inr (Or.inr rfl)
        · exact absurd (h5 haH).2 hm6
        · exact absurd haH hm6
      · rintro ⟨a, b, ha, hgx⟩
        have ha0 : a ≠ 0 := by rcases ha with rfl | rfl | rfl <;> decide
        have hg_eq : g = affPerm a b ha0 := Perm.ext fun x => hgx x
        rw [hg_eq, hmem_iff]
        rcases ha with rfl | rfl | rfl
        · simpa using htrans 0
        · exact hm2
        · exact h2 hm2
    · left
      ext g; constructor
      · intro hg
        obtain ⟨a, b, ha, hgx⟩ := hle hg
        have hg_eq : g = affPerm a b ha := Perm.ext fun x => hgx x
        have haH : affPerm a 0 ha ∈ H := (hmem_iff a b ha).mp (hg_eq ▸ hg)
        refine ⟨a, b, ?_, hgx⟩
        fin_cases a <;> dsimp at ha haH ⊢ <;>
          first
          | rfl
          | exact absurd rfl ha
          | exact absurd haH hm2
          | exact absurd (h3 haH).1 hm2
          | exact absurd (h4 haH) hm2
          | exact absurd (h4 (h5 haH).1) hm2
          | exact absurd haH hm6
      · rintro ⟨a, b, rfl, hgx⟩
        have hg_eq : g = affPerm 1 b (by decide) := Perm.ext fun x => hgx x
        rw [hg_eq]
        exact htrans b

/-! ### Case 2: sigma7 + a 2-cycle or 3-cycle generates ≥ A_7 -/

private def cyc3 (a b c : Fin 7) : Perm (Fin 7) := swap a b * swap b c

private lemma cyc3_apply_1 {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) :
    cyc3 a b c a = b := by
  simp [cyc3, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left]

private lemma cyc3_apply_2 {a b c : Fin 7} (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c b = c := by
  simp [cyc3, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma cyc3_apply_3 {a b c : Fin 7} :
    cyc3 a b c c = a := by
  simp [cyc3, Perm.mul_apply, swap_apply_right]

private lemma cyc3_apply_other {a b c x : Fin 7} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    cyc3 a b c x = x := by
  simp [cyc3, Perm.mul_apply, swap_apply_of_ne_of_ne hb hc, swap_apply_of_ne_of_ne ha hb]

private lemma eq_cyc3_of_card_moved_eq_three (w : Perm (Fin 7))
    (h3 : (Finset.univ.filter (fun x : Fin 7 => w x ≠ x)).card = 3) :
    ∃ a b c : Fin 7, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ w = cyc3 a b c := by
  set S : Finset (Fin 7) := Finset.univ.filter (fun x => w x ≠ x)
  obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.mp h3
  have hwa_ne : w a ≠ a := (Finset.mem_filter.mp (by rw [hSabc]; simp : a ∈ S)).2
  have hwb_ne : w b ≠ b := (Finset.mem_filter.mp (by rw [hSabc]; simp : b ∈ S)).2
  have hwc_ne : w c ≠ c := (Finset.mem_filter.mp (by rw [hSabc]; simp : c ∈ S)).2
  have hwa_mem : w a ∈ ({a, b, c} : Finset (Fin 7)) := by
    have hm : w a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (w a), fun h => hwa_ne (w.injective h)⟩
    rwa [hSabc] at hm
  have hwb_mem : w b ∈ ({a, b, c} : Finset (Fin 7)) := by
    have hm : w b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (w b), fun h => hwb_ne (w.injective h)⟩
    rwa [hSabc] at hm
  have hwc_mem : w c ∈ ({a, b, c} : Finset (Fin 7)) := by
    have hm : w c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (w c), fun h => hwc_ne (w.injective h)⟩
    rwa [hSabc] at hm
  have hfix : ∀ x, x ≠ a → x ≠ b → x ≠ c → w x = x := by
    intro x hxa hxb hxc
    by_contra hne
    have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hSabc] at this
    simp [hxa, hxb, hxc] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwa_mem hwb_mem hwc_mem
  rcases hwa_mem with hwa | hwa | hwa
  · exact absurd hwa hwa_ne
  · have hwb : w b = c := by
      rcases hwb_mem with h | h | h
      · rcases hwc_mem with hc | hc | hc
        · exact absurd (w.injective (hc.trans h.symm)) hbc.symm
        · exact absurd (w.injective (hc.trans hwa.symm)) hac.symm
        · exact absurd hc hwc_ne
      · exact absurd h hwb_ne
      · exact h
    have hwc : w c = a := by
      rcases hwc_mem with h | h | h
      · exact h
      · exact absurd (w.injective (h.trans hwa.symm)) hac.symm
      · exact absurd h hwc_ne
    have hw_eq : w = cyc3 a b c := Perm.ext fun x => by
      by_cases hx1 : x = a
      · subst hx1; rw [hwa, cyc3_apply_1 hab hac]
      · by_cases hx2 : x = b
        · subst hx2; rw [hwb, cyc3_apply_2 hac hbc]
        · by_cases hx3 : x = c
          · subst hx3; rw [hwc, cyc3_apply_3]
          · rw [hfix x hx1 hx2 hx3, cyc3_apply_other hx1 hx2 hx3]
    exact ⟨a, b, c, hab, hac, hbc, hw_eq⟩
  · have hwc : w c = b := by
      rcases hwc_mem with h | h | h
      · rcases hwb_mem with hb | hb | hb
        · exact absurd (w.injective (hb.trans h.symm)) hbc
        · exact absurd hb hwb_ne
        · exact absurd (w.injective (hb.trans hwa.symm)) hab.symm
      · exact h
      · exact absurd h hwc_ne
    have hwb : w b = a := by
      rcases hwb_mem with h | h | h
      · exact h
      · exact absurd h hwb_ne
      · exact absurd (w.injective (h.trans hwa.symm)) hab.symm
    have hw_eq : w = cyc3 a c b := Perm.ext fun x => by
      by_cases hx1 : x = a
      · subst hx1; rw [hwa, cyc3_apply_1 hac hab]
      · by_cases hx2 : x = c
        · subst hx2; rw [hwc, cyc3_apply_2 hab hbc.symm]
        · by_cases hx3 : x = b
          · subst hx3; rw [hwb, cyc3_apply_3]
          · rw [hfix x hx1 hx3 hx2, cyc3_apply_other hx1 hx2 hx3]
    exact ⟨a, c, b, hac, hab, hbc.symm, hw_eq⟩

private lemma mem_A7_of_sigma7_and_cyc012 {H : Subgroup (Perm (Fin 7))}
    (hs : sigma7 ∈ H) (h012 : cyc3 0 1 2 ∈ H) :
    alternatingGroup (Fin 7) ≤ H := by
  have hconsec : ∀ k : Fin 7, cyc3 k (k + 1) (k + 2) ∈ H := by
    intro k
    have heq : cyc3 k (k + 1) (k + 2) = sigma7 ^ k.val * cyc3 0 1 2 * (sigma7 ^ k.val)⁻¹ := by
      fin_cases k <;> decide
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.pow_mem hs _) h012) (H.inv_mem (H.pow_mem hs _))
  have h013 : cyc3 0 1 3 ∈ H := by
    have : cyc3 0 1 3 = cyc3 2 3 4 * cyc3 0 1 2 * (cyc3 2 3 4)⁻¹ := by decide
    rw [this]; exact H.mul_mem (H.mul_mem (hconsec 2) h012) (H.inv_mem (hconsec 2))
  have h014 : cyc3 0 1 4 ∈ H := by
    have : cyc3 0 1 4 = cyc3 3 4 5 * cyc3 0 1 3 * (cyc3 3 4 5)⁻¹ := by decide
    rw [this]; exact H.mul_mem (H.mul_mem (hconsec 3) h013) (H.inv_mem (hconsec 3))
  have h015 : cyc3 0 1 5 ∈ H := by
    have : cyc3 0 1 5 = cyc3 4 5 6 * cyc3 0 1 4 * (cyc3 4 5 6)⁻¹ := by decide
    rw [this]; exact H.mul_mem (H.mul_mem (hconsec 4) h014) (H.inv_mem (hconsec 4))
  have h016 : cyc3 0 1 6 ∈ H := by
    have : cyc3 0 1 6 = (sigma7 ^ 6) * cyc3 0 1 2 * (sigma7 ^ 6)⁻¹ := by decide
    rw [this]; exact H.mul_mem (H.mul_mem (H.pow_mem hs 6) h012) (H.inv_mem (H.pow_mem hs 6))
  have h01k : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → cyc3 0 1 k ∈ H := by
    intro k hk0 hk1
    fin_cases k <;> dsimp at hk0 hk1 ⊢
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · exact h012
    · exact h013
    · exact h014
    · exact h015
    · exact h016
  have hall3 : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → cyc3 a b c ∈ H := by
    have h0xy : ∀ x y : Fin 7, x ≠ 0 → y ≠ 0 → x ≠ y → cyc3 0 x y ∈ H := by
      intro x y hx0 hy0 hxy
      by_cases hx1 : x = 1
      · subst hx1; exact h01k y hy0 hxy.symm
      · by_cases hy1 : y = 1
        · subst hy1
          have : cyc3 0 x 1 = (cyc3 0 1 x)⁻¹ := by
            fin_cases x <;> dsimp at hx0 hx1 ⊢ <;>
              first | exact absurd rfl hx0 | exact absurd rfl hx1 | decide
          rw [this]; exact H.inv_mem (h01k x hx0 hx1)
        · have : cyc3 0 x y = (cyc3 0 1 x)⁻¹ * (cyc3 0 1 y)⁻¹ * cyc3 0 1 x := by
            fin_cases x <;> fin_cases y <;> dsimp at hx0 hy0 hx1 hy1 hxy ⊢ <;>
              first | exact absurd rfl hx0 | exact absurd rfl hy0 | exact absurd rfl hx1
                    | exact absurd rfl hy1 | exact absurd rfl hxy | decide
          rw [this]
          exact H.mul_mem (H.mul_mem (H.inv_mem (h01k x hx0 hx1)) (H.inv_mem (h01k y hy0 hy1)))
            (h01k x hx0 hx1)
    intro a b c hab hac hbc
    by_cases ha0 : a = 0
    · subst ha0; exact h0xy b c hab.symm hac.symm hbc
    · by_cases hb0 : b = 0
      · subst hb0
        have : cyc3 a 0 c = cyc3 0 c a := by
          fin_cases a <;> fin_cases c <;> dsimp at ha0 hbc hac ⊢ <;>
            first | exact absurd rfl ha0 | exact absurd rfl hbc | exact absurd rfl hac | decide
        rw [this]; exact h0xy c a hbc.symm ha0 hac.symm
      · by_cases hc0 : c = 0
        · subst hc0
          have : cyc3 a b 0 = cyc3 0 a b := by
            fin_cases a <;> fin_cases b <;> dsimp at ha0 hb0 hab ⊢ <;>
              first | exact absurd rfl ha0 | exact absurd rfl hb0 | exact absurd rfl hab | decide
          rw [this]; exact h0xy a b ha0 hb0 hab
        · have : cyc3 a b c = cyc3 0 b c * (cyc3 0 a b)⁻¹ * (cyc3 0 b c)⁻¹ := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp at ha0 hb0 hc0 hab hac hbc ⊢ <;>
              first | exact absurd rfl ha0 | exact absurd rfl hb0 | exact absurd rfl hc0
                    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
          rw [this]
          exact H.mul_mem (H.mul_mem (h0xy b c hb0 hc0 hbc) (H.inv_mem (h0xy a b ha0 hb0 hab)))
            (H.inv_mem (h0xy b c hb0 hc0 hbc))
  rw [← Perm.closure_three_cycles_eq_alternating]
  rw [Subgroup.closure_le]
  intro g hg
  have hsup : (Finset.univ.filter (fun x : Fin 7 => g x ≠ x)).card = 3 := by
    have hEq : Finset.univ.filter (fun x : Fin 7 => g x ≠ x) = g.support := by
      ext x; simp [Perm.mem_support]
    rw [hEq]
    exact hg.card_support
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := eq_cyc3_of_card_moved_eq_three g hsup
  exact hall3 a b c hab hac hbc

private lemma mem_A7_of_sigma7_and_23 {H : Subgroup (Perm (Fin 7))}
    (hs : sigma7 ∈ H) {w : Perm (Fin 7)} (hwH : w ∈ H)
    (hw23 : (P7.ofPerm w).is23 = true) :
    alternatingGroup (Fin 7) ≤ H := by
  have h3_exists : ∃ a b c : Fin 7, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ cyc3 a b c ∈ H := by
    let S : Finset (Fin 7) := Finset.univ.filter (fun x => w x ≠ x)
    have hcard_eq : S.card = (P7.ofPerm w).movedCount := by
      simp only [S, P7.movedCount, P7.ofPerm]
      rw [Finset.card_filter, Fin.sum_univ_seven]
      simp [beq_iff_eq]
    have hS : S.card = 2 ∨ S.card = 3 := by
      rw [hcard_eq]
      simpa [P7.is23] using hw23
    rcases hS with h2 | h3
    · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
      have hwa : w a = b := by
        have haS : a ∈ S := by rw [hSab]; simp
        have hwa_ne : w a ≠ a := (Finset.mem_filter.mp haS).2
        have hwaS : w a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hwa_ne (w.injective h)⟩
        rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hwaS
        exact hwaS.resolve_left hwa_ne
      have hwb : w b = a := by
        have hbS : b ∈ S := by rw [hSab]; simp
        have hwb_ne : w b ≠ b := (Finset.mem_filter.mp hbS).2
        have hwbS : w b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hwb_ne (w.injective h)⟩
        rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hwbS
        exact hwbS.resolve_right hwb_ne
      have hw_eq : w = swap a b := Perm.ext fun x => by
        by_cases hx : x = a
        · subst hx; simp [hwa]
        · by_cases hxb : x = b
          · subst hxb; simp [hwb]
          · have hxS : x ∉ S := by rw [hSab]; simp [hx, hxb]
            have hwx : w x = x := by
              by_contra hne
              exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [hwx, swap_apply_of_ne_of_ne hx hxb]
      subst hw_eq
      let d : Fin 7 := b - a
      let c : Fin 7 := b + d
      have hac : a ≠ c := by
        fin_cases a <;> fin_cases b <;> dsimp [c, d] at hab ⊢ <;>
          first | exact absurd rfl hab | decide
      have hbc : b ≠ c := by
        fin_cases a <;> fin_cases b <;> dsimp [c, d] at hab ⊢ <;>
          first | exact absurd rfl hab | decide
      have hconj : sigma7 ^ d.val * swap a b * (sigma7 ^ d.val)⁻¹ = swap b c := by
        fin_cases a <;> fin_cases b <;> dsimp [c, d] at hab ⊢ <;>
          first | exact absurd rfl hab | decide
      have hsw2 : swap b c ∈ H :=
        hconj ▸ H.mul_mem (H.mul_mem (H.pow_mem hs _) hwH) (H.inv_mem (H.pow_mem hs _))
      exact ⟨a, b, c, hab, hac, hbc, H.mul_mem hwH hsw2⟩
    · obtain ⟨a, b, c, hab, hac, hbc, hw_eq⟩ := eq_cyc3_of_card_moved_eq_three w h3
      exact ⟨a, b, c, hab, hac, hbc, hw_eq ▸ hwH⟩
  obtain ⟨a, b, c, hab, hac, hbc, hcH⟩ := h3_exists
  let x : Fin 7 := b - a
  let y : Fin 7 := c - a
  have hx0 : x ≠ 0 := by
    fin_cases a <;> fin_cases b <;> dsimp [x] at hab ⊢ <;> first | exact absurd rfl hab | decide
  have hy0 : y ≠ 0 := by
    fin_cases a <;> fin_cases c <;> dsimp [y] at hac ⊢ <;> first | exact absurd rfl hac | decide
  have hxy : x ≠ y := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp [x, y] at hbc ⊢ <;>
      first | exact absurd rfl hbc | decide
  have h0xy : cyc3 0 x y ∈ H := by
    have hconj : (sigma7 ^ a.val)⁻¹ * cyc3 a b c * (sigma7 ^ a.val) = cyc3 0 x y := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp [x, y] at hab hac hbc ⊢ <;>
        first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
    rw [← hconj]
    exact H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hs _)) hcH) (H.pow_mem hs _)
  let m : Perm (Fin 7) := affPerm (inv7 x) 0 (inv7_ne_zero hx0)
  let H' : Subgroup (Perm (Fin 7)) := H.map (MulAut.conj m : Perm (Fin 7) →* Perm (Fin 7))
  have hs' : sigma7 ∈ H' := by
    have hmem : sigma7 ^ x.val ∈ H := H.pow_mem hs _
    have hconj : MulAut.conj m (sigma7 ^ x.val) = sigma7 := Perm.ext fun z => by
      simp only [MulAut.conj_apply, Perm.mul_apply, sigma7_pow_apply, ofNat7_val, sigma7_apply]
      have hlin : ∀ u w : Fin 7, u ≠ 0 → inv7 u * (w + u) + 0 = (inv7 u * w + 0) + 1 := by
        intro u w hu
        fin_cases u <;> fin_cases w <;> first | exact absurd rfl hu | decide
      have hm_step : m (m⁻¹ z + x) = m (m⁻¹ z) + 1 := hlin x (m⁻¹ z) hx0
      rw [hm_step, perm_apply_inv]
    rw [← hconj]
    exact Subgroup.mem_map_of_mem _ hmem
  let k : Fin 7 := inv7 x * y
  have hk0 : k ≠ 0 := fin7_mul_ne_zero (inv7_ne_zero hx0) hy0
  have hk1 : k ≠ 1 := by
    have hlem : ∀ u v : Fin 7, u ≠ 0 → v ≠ 0 → u ≠ v → inv7 u * v ≠ 1 := by decide
    exact hlem x y hx0 hy0 hxy
  have h01k : cyc3 0 1 k ∈ H' := by
    have hconj_swap : ∀ a b : Fin 7, MulAut.conj m (swap a b) = swap (m a) (m b) := fun a b =>
      Perm.ext fun z => by
        simp only [MulAut.conj_apply, Perm.mul_apply]
        by_cases h1 : z = m a
        · subst h1; rw [perm_inv_apply, swap_apply_left, swap_apply_left]
        · by_cases h2 : z = m b
          · subst h2; rw [perm_inv_apply, swap_apply_right, swap_apply_right]
          · have h1' : m⁻¹ z ≠ a := fun h => h1 (by rw [← h, perm_apply_inv])
            have h2' : m⁻¹ z ≠ b := fun h => h2 (by rw [← h, perm_apply_inv])
            rw [swap_apply_of_ne_of_ne h1' h2', perm_apply_inv, swap_apply_of_ne_of_ne h1 h2]
    have hm0 : m 0 = 0 := by
      change inv7 x * 0 + 0 = 0
      have : ∀ u : Fin 7, inv7 u * 0 + 0 = 0 := by decide
      exact this x
    have hmx : m x = 1 := by
      change inv7 x * x + 0 = 1
      have : ∀ u : Fin 7, u ≠ 0 → inv7 u * u + 0 = 1 := by decide
      exact this x hx0
    have hmy : m y = k := by
      change inv7 x * y + 0 = inv7 x * y
      have : ∀ w : Fin 7, w + 0 = w := by decide
      exact this (inv7 x * y)
    have hconj : MulAut.conj m (cyc3 0 x y) = cyc3 0 1 k := by
      simp only [cyc3, map_mul, hconj_swap, hm0, hmx, hmy]
    rw [← hconj]
    exact Subgroup.mem_map_of_mem _ h0xy
  have h012_of_k : ∀ t : Fin 7, t ≠ 0 → t ≠ 1 → cyc3 0 1 t ∈ H' → cyc3 0 1 2 ∈ H' := by
    intro t ht0 ht1 h01t
    fin_cases t <;> dsimp at ht0 ht1 h01t ⊢
    · exact absurd rfl ht0
    · exact absurd rfl ht1
    · exact h01t
    · have h1eq : sigma7 ^ 6 * cyc3 0 1 3 * (sigma7 ^ 6)⁻¹ = cyc3 6 0 2 := by decide
      have h1 : cyc3 6 0 2 ∈ H' :=
        h1eq ▸ H'.mul_mem (H'.mul_mem (H'.pow_mem hs' 6) h01t) (H'.inv_mem (H'.pow_mem hs' 6))
      have h2eq : cyc3 0 1 2 = cyc3 0 1 3 * cyc3 6 0 2 * (cyc3 0 1 3)⁻¹ * (cyc3 6 0 2)⁻¹ := by decide
      rw [h2eq]
      exact H'.mul_mem (H'.mul_mem (H'.mul_mem h01t h1) (H'.inv_mem h01t)) (H'.inv_mem h1)
    · have h1eq : sigma7 * cyc3 0 1 4 * sigma7⁻¹ = cyc3 1 2 5 := by decide
      have h1 : cyc3 1 2 5 ∈ H' :=
        h1eq ▸ H'.mul_mem (H'.mul_mem hs' h01t) (H'.inv_mem hs')
      have h2eq : cyc3 0 1 2 = cyc3 1 2 5 * (cyc3 0 1 4)⁻¹ * (cyc3 1 2 5)⁻¹ * cyc3 0 1 4 := by decide
      rw [h2eq]
      exact H'.mul_mem (H'.mul_mem (H'.mul_mem h1 (H'.inv_mem h01t)) (H'.inv_mem h1)) h01t
    · have h1eq : sigma7 ^ 2 * cyc3 0 1 5 * (sigma7 ^ 2)⁻¹ = cyc3 2 3 0 := by decide
      have h1 : cyc3 2 3 0 ∈ H' :=
        h1eq ▸ H'.mul_mem (H'.mul_mem (H'.pow_mem hs' 2) h01t) (H'.inv_mem (H'.pow_mem hs' 2))
      have h2eq : cyc3 0 1 2 = cyc3 0 1 5 * cyc3 2 3 0 * (cyc3 0 1 5)⁻¹ * (cyc3 2 3 0)⁻¹ := by decide
      rw [h2eq]
      exact H'.mul_mem (H'.mul_mem (H'.mul_mem h01t h1) (H'.inv_mem h01t)) (H'.inv_mem h1)
    · have : cyc3 0 1 2 = sigma7 * cyc3 0 1 6 * sigma7⁻¹ := by decide
      rw [this]
      exact H'.mul_mem (H'.mul_mem hs' h01t) (H'.inv_mem hs')
  have h012' : cyc3 0 1 2 ∈ H' := h012_of_k k hk0 hk1 h01k
  have hA7' : alternatingGroup (Fin 7) ≤ H' := mem_A7_of_sigma7_and_cyc012 hs' h012'
  intro g hg
  have hconj_mem : MulAut.conj m g ∈ H' := by
    apply hA7'
    rw [Perm.mem_alternatingGroup] at hg ⊢
    simp [MulAut.conj_apply, map_mul, hg]
  obtain ⟨h, hh, heq⟩ := hconj_mem
  have : h = g := (MulAut.conj m).injective heq
  exact this ▸ hh

private lemma eq_A7_or_top_of_A7_le {H : Subgroup (Perm (Fin 7))}
    (hle : alternatingGroup (Fin 7) ≤ H) :
    H = alternatingGroup (Fin 7) ∨ H = ⊤ := by
  have hdvd : H.index ∣ (alternatingGroup (Fin 7)).index := Subgroup.index_dvd_of_le hle
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · right; exact Subgroup.index_eq_one.mp h1
  · left
    have hc : Nat.card H = Nat.card (alternatingGroup (Fin 7)) := by
      have hm1 := H.card_mul_index
      have hm2 := (alternatingGroup (Fin 7)).card_mul_index
      rw [h2] at hm1
      rw [alternatingGroup.index_eq_two] at hm2
      omega
    exact (Subgroup.eq_of_le_of_card_ge hle hc.le).symm

/-! ### The 20-word kernel check over all 720 elements of S_6 -/

private def P7.sq (p : P7) : P7 := P7.mul p p
private def P7.pow4 (p : P7) : P7 := let q := p.sq; q.sq
private def P7.commSigSq (p : P7) (k : Fin 7) : P7 :=
  let c := P7.mul (P7.mul p (P7.sig k)) (P7.mul p.inv (P7.sig (-k)))
  c.sq
private def P7.gs4 (p : P7) (k : Fin 7) : P7 := (P7.mul p (P7.sig k)).pow4
private def P7.gsgs2 (p : P7) (k m : Fin 7) : P7 :=
  (P7.mul (P7.mul p (P7.sig k)) (P7.mul p (P7.sig m))).sq

private def P7.hits23 (p : P7) : Bool :=
  (p.gs4 2).is23 ||
  (p.gs4 4).is23 ||
  (p.gs4 1).is23 ||
  (p.sq.commSigSq 1).is23 ||
  (p.commSigSq 2).is23 ||
  (p.sq.commSigSq 3).is23 ||
  p.sq.is23 ||
  (p.gsgs2 1 5).is23 ||
  (p.gsgs2 4 6).is23 ||
  (p.sq.commSigSq 2).is23 ||
  (p.gsgs2 2 3).is23 ||
  (p.gsgs2 1 3).is23 ||
  (p.gsgs2 3 5).is23 ||
  (p.gsgs2 4 5).is23 ||
  (p.gsgs2 1 2).is23 ||
  (p.gsgs2 5 6).is23 ||
  (p.gsgs2 2 4).is23 ||
  (p.gsgs2 1 4).is23 ||
  (p.gsgs2 3 6).is23 ||
  (p.gsgs2 2 5).is23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma allP7_0_classified :
    allP7_0.all (fun p => p.isAGL || p.isHPos || p.isHNeg || p.hits23) = true := by
  decide

private lemma perm_hits23_mem_A7 {H : Subgroup (Perm (Fin 7))} (hs : sigma7 ∈ H)
    {g : Perm (Fin 7)} (hgH : g ∈ H) (hhit : (P7.ofPerm g).hits23 = true) :
    alternatingGroup (Fin 7) ≤ H := by
  have hgs4 : ∀ k : Fin 7, ((P7.ofPerm g).gs4 k).is23 = true → alternatingGroup (Fin 7) ≤ H := by
    intro k hk
    let u := g * sigma7 ^ k.val
    let w := (u * u) * (u * u)
    have huH : u ∈ H := H.mul_mem hgH (H.pow_mem hs _)
    have hwH : w ∈ H := H.mul_mem (H.mul_mem huH huH) (H.mul_mem huH huH)
    have hof : P7.ofPerm w = (P7.ofPerm g).gs4 k := by
      simp only [w, u, P7.ofPerm_mul, P7.ofPerm_sig, ofNat7_val]
      rfl
    exact mem_A7_of_sigma7_and_23 hs hwH (hof.symm ▸ hk)
  have hcomm : ∀ (q : Perm (Fin 7)), q ∈ H → ∀ k : Fin 7,
      ((P7.ofPerm q).commSigSq k).is23 = true → alternatingGroup (Fin 7) ≤ H := by
    intro q hqH k hk
    let c := (q * sigma7 ^ k.val) * (q⁻¹ * sigma7 ^ (-k).val)
    let w := c * c
    have hcH : c ∈ H := H.mul_mem (H.mul_mem hqH (H.pow_mem hs _))
      (H.mul_mem (H.inv_mem hqH) (H.pow_mem hs _))
    have hwH : w ∈ H := H.mul_mem hcH hcH
    have hof : P7.ofPerm w = (P7.ofPerm q).commSigSq k := by
      simp only [w, c, P7.ofPerm_mul, P7.ofPerm_inv, P7.ofPerm_sig, ofNat7_val]
      rfl
    exact mem_A7_of_sigma7_and_23 hs hwH (hof.symm ▸ hk)
  have hgsgs : ∀ k m : Fin 7, ((P7.ofPerm g).gsgs2 k m).is23 = true →
      alternatingGroup (Fin 7) ≤ H := by
    intro k m hkm
    let c := (g * sigma7 ^ k.val) * (g * sigma7 ^ m.val)
    let w := c * c
    have hcH : c ∈ H := H.mul_mem (H.mul_mem hgH (H.pow_mem hs _))
      (H.mul_mem hgH (H.pow_mem hs _))
    have hwH : w ∈ H := H.mul_mem hcH hcH
    have hof : P7.ofPerm w = (P7.ofPerm g).gsgs2 k m := by
      simp only [w, c, P7.ofPerm_mul, P7.ofPerm_sig, ofNat7_val]
      rfl
    exact mem_A7_of_sigma7_and_23 hs hwH (hof.symm ▸ hkm)
  have hsq_ofPerm : P7.ofPerm (g * g) = (P7.ofPerm g).sq := by
    rw [P7.ofPerm_mul]; rfl
  simp only [P7.hits23, Bool.or_eq_true, or_assoc] at hhit
  rcases hhit with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hgs4 2 h
  · exact hgs4 4 h
  · exact hgs4 1 h
  · exact hcomm (g * g) (H.mul_mem hgH hgH) 1 (hsq_ofPerm.symm ▸ h)
  · exact hcomm g hgH 2 h
  · exact hcomm (g * g) (H.mul_mem hgH hgH) 3 (hsq_ofPerm.symm ▸ h)
  · exact mem_A7_of_sigma7_and_23 hs (H.mul_mem hgH hgH) (hsq_ofPerm.symm ▸ h)
  · exact hgsgs 1 5 h
  · exact hgsgs 4 6 h
  · exact hcomm (g * g) (H.mul_mem hgH hgH) 2 (hsq_ofPerm.symm ▸ h)
  · exact hgsgs 2 3 h
  · exact hgsgs 1 3 h
  · exact hgsgs 3 5 h
  · exact hgsgs 4 5 h
  · exact hgsgs 1 2 h
  · exact hgsgs 5 6 h
  · exact hgsgs 2 4 h
  · exact hgsgs 1 4 h
  · exact hgsgs 3 6 h
  · exact hgsgs 2 5 h

private lemma mem_classification_at_zero {H : Subgroup (Perm (Fin 7))} (hs : sigma7 ∈ H)
    {g : Perm (Fin 7)} (hgH : g ∈ H) (hg0 : g 0 = 0) :
    g ∈ AGL17 ∨ g ∈ H_pos ∨ g ∈ H_neg ∨ alternatingGroup (Fin 7) ≤ H := by
  have hmem := ofPerm_mem_allP7_0 g hg0
  have hall := List.all_eq_true.mp allP7_0_classified (P7.ofPerm g) hmem
  simp only [Bool.or_eq_true, or_assoc] at hall
  rcases hall with h | h | h | h
  · exact Or.inl ((P7.isAGL_iff g).mp h)
  · exact Or.inr (Or.inl ((P7.isHPos_iff g).mp h))
  · exact Or.inr (Or.inr (Or.inl ((P7.isHNeg_iff g).mp h)))
  · exact Or.inr (Or.inr (Or.inr (perm_hits23_mem_A7 hs hgH h)))

/-! ### Case 3: Subgroups of H_pos containing sigma7 and not contained in F21 equal H_pos -/

private lemma normalizer_sigma7_eq_AGL17 (g : Perm (Fin 7))
    (h : g * sigma7 * g⁻¹ ∈ Subgroup.zpowers sigma7) : g ∈ AGL17 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  have hpow : sigma7 ^ k = sigma7 ^ (k % 7).toNat := by
    have h7 : sigma7 ^ (7 : ℤ) = 1 := by exact_mod_cast sigma7_pow7
    have hdiv : k = 7 * (k / 7) + k % 7 := (Int.mul_ediv_add_emod k 7).symm
    have hnn : 0 ≤ k % 7 := Int.emod_nonneg k (by decide)
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, h7, one_zpow, one_mul, ← Int.toNat_of_nonneg hnn, zpow_natCast]
  rw [hpow] at hk
  let a : Fin 7 := ofNat7 (k % 7).toNat
  have hstep : ∀ x : Fin 7, g (x + 1) = g x + a := by
    intro x
    have h1 := congrArg (fun f : Perm (Fin 7) => f (g x)) hk
    simp only [Perm.mul_apply, perm_inv_apply, sigma7_apply, sigma7_pow_apply] at h1
    exact h1.symm
  have ha0 : a ≠ 0 := by
    intro ha
    have : g 1 = g 0 := by
      have h0 := hstep 0
      rw [ha] at h0
      have hz : g 0 + 0 = g 0 := by generalize g 0 = z; fin_cases z <;> decide
      rwa [hz] at h0
    exact absurd (g.injective this) (by decide)
  refine ⟨a, g 0, ha0, fun x => ?_⟩
  have h0 : ∀ a b : Fin 7, b = a * 0 + b := by decide
  have hs7 : ∀ a b c : Fin 7, a * b + c + a = a * (b + 1) + c := by decide
  have hnat : ∀ n : ℕ, g (ofNat7 n) = a * ofNat7 n + g 0 := by
    intro n; induction n with
    | zero =>
      rw [ofNat7_zero]
      exact h0 a (g 0)
    | succ n ih =>
      rw [ofNat7_succ, hstep, ih]
      exact hs7 a (ofNat7 n) (g 0)
  simpa [ofNat7_val] using hnat x.val

private lemma H_pos_inter_AGL17_le_F21 : H_pos ⊓ AGL17 ≤ F21 := by
  intro g ⟨hgH, hgA⟩
  obtain ⟨a, b, ha0, hgx⟩ := hgA
  have h0 : g = affPerm a b ha0 := Perm.ext fun x => hgx x
  have haH : affPerm a 0 ha0 ∈ H_pos := by
    have h1 : affPerm a 0 ha0 = (sigma7 ^ b.val)⁻¹ * g := Perm.ext fun x => by
      rw [Perm.mul_apply, h0, affPerm_apply, affPerm_apply]
      apply (sigma7 ^ b.val).injective
      rw [perm_apply_inv, sigma7_pow_apply, ofNat7_val]
      have hadd : ∀ u v : Fin 7, u + 0 + v = u + v := by decide
      exact hadd (a * x) b
    rw [h1]
    exact H_pos.mul_mem (H_pos.inv_mem (H_pos.pow_mem sigma7_mem_H_pos _)) hgH
  have hbool : (P7.ofPerm (affPerm a 0 ha0)).isHPos = true := (P7.isHPos_iff _).mpr haH
  refine ⟨a, b, ?_, hgx⟩
  fin_cases a <;> dsimp at ha0 hbool ⊢
  · exact absurd rfl ha0
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · have h3 : (P7.ofPerm (affPerm 3 0 (by decide))).isHPos = false := by decide
    rw [h3] at hbool; exact absurd hbool (by decide)
  · exact Or.inr (Or.inr rfl)
  · have h5 : (P7.ofPerm (affPerm 5 0 (by decide))).isHPos = false := by decide
    rw [h5] at hbool; exact absurd hbool (by decide)
  · have h6 : (P7.ofPerm (affPerm 6 0 (by decide))).isHPos = false := by decide
    rw [h6] at hbool; exact absurd hbool (by decide)

private def q4_H_pos : Perm (Fin 7) where
  toFun := P7.ap ⟨0, 2, 3, 6, 5, 4, 1⟩
  invFun := P7.ap ⟨0, 6, 1, 2, 5, 4, 3⟩
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

private lemma q4_mem_H_pos : q4_H_pos ∈ H_pos := by
  rw [← P7.isHPos_iff]
  decide

private lemma q4_orderOf : orderOf q4_H_pos = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm0 hm4 => ?_⟩
  interval_cases m <;> decide

set_option maxHeartbeats 800000 in
private lemma eq_H_pos_of_le_H_pos {K : Subgroup (Perm (Fin 7))} (hK : K ≤ H_pos)
    (hs : sigma7 ∈ K) {g : Perm (Fin 7)} (hgK : g ∈ K) (hgF : g ∉ F21) :
    K = H_pos := by
  classical
  have hK_dvd : Nat.card K ∣ 168 := by
    rw [← card_H_pos]
    exact Subgroup.card_dvd_of_le hK
  have h7_dvd : 7 ∣ Nat.card K := by
    have h := card_eq_n_mul_stab ⟨K, trans_of_sigma7_mem hs⟩
    change Nat.card K = 7 * Nat.card (MulAction.stabilizer K (0 : Fin 7)) at h
    rw [h]; exact dvd_mul_right 7 _
  have hP_card : Nat.card (Subgroup.zpowers (⟨sigma7, hs⟩ : K)) = 7 := by
    rw [Nat.card_zpowers, (orderOf_injective K.subtype Subtype.val_injective ⟨sigma7, hs⟩).symm]
    exact sigma7_orderOf
  have hK_not_49 : ¬ 49 ∣ Nat.card K := by
    intro h49
    have : 49 ∣ 168 := dvd_trans h49 hK_dvd
    revert this; decide
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hP_pgrp : IsPGroup 7 (Subgroup.zpowers (⟨sigma7, hs⟩ : K)) :=
    IsPGroup.of_card (n := 1) (by rw [hP_card]; decide)
  have hP_idx : ¬ 7 ∣ (Subgroup.zpowers (⟨sigma7, hs⟩ : K)).index := by
    intro h
    have hmul := (Subgroup.zpowers (⟨sigma7, hs⟩ : K)).card_mul_index
    rw [hP_card] at hmul
    obtain ⟨t, ht⟩ := h
    rw [ht] at hmul
    exact hK_not_49 ⟨t, by omega⟩
  let P_K : Sylow 7 K := hP_pgrp.toSylow hP_idx
  have hn7_mod : Nat.card (Sylow 7 K) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 K
  have hn7_dvd : Nat.card (Sylow 7 K) ∣ P_K.toSubgroup.index := P_K.card_dvd_index
  have hidx_mul : 7 * P_K.toSubgroup.index = Nat.card K := by
    have := P_K.toSubgroup.card_mul_index
    change Nat.card (Subgroup.zpowers (⟨sigma7, hs⟩ : K)) * _ = _ at this
    rwa [hP_card] at this
  have hn7_ne1 : Nat.card (Sylow 7 K) ≠ 1 := by
    intro h1
    have huniq : ∀ Q : Sylow 7 K, Q = P_K := by
      intro Q
      have hsub : Subsingleton (Sylow 7 K) :=
        (Nat.card_eq_one_iff_unique.mp h1).1
      exact Subsingleton.elim Q P_K
    have hconj_eq : (⟨g, hgK⟩ : K) • P_K = P_K := huniq _
    have hnorm : (⟨g, hgK⟩ : K) ∈ Subgroup.normalizer (P_K : Set K) :=
      Sylow.smul_eq_iff_mem_normalizer.mp hconj_eq
    have hconj : (⟨g, hgK⟩ : K) * ⟨sigma7, hs⟩ * (⟨g, hgK⟩ : K)⁻¹ ∈ P_K.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp hnorm ⟨sigma7, hs⟩).mp (Subgroup.mem_zpowers _)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj
    have hm' : g * sigma7 * g⁻¹ ∈ Subgroup.zpowers sigma7 := by
      refine ⟨m, ?_⟩
      have := congrArg Subtype.val hm
      simpa using this
    have hgA : g ∈ AGL17 := normalizer_sigma7_eq_AGL17 g hm'
    exact hgF (H_pos_inter_AGL17_le_F21 ⟨hK hgK, hgA⟩)
  have hn7_dvd24 : Nat.card (Sylow 7 K) ∣ 24 := by
    have hidx24 : P_K.toSubgroup.index ∣ 24 := by
      obtain ⟨t, ht⟩ := hK_dvd
      rw [← hidx_mul, mul_assoc] at ht
      exact ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ht⟩
    exact dvd_trans hn7_dvd hidx24
  have hn7_eq8 : Nat.card (Sylow 7 K) = 8 := by
    have hle24 : Nat.card (Sylow 7 K) ≤ 24 := Nat.le_of_dvd (by decide) hn7_dvd24
    have hpos : 0 < Nat.card (Sylow 7 K) := Nat.card_pos
    have hmod : Nat.card (Sylow 7 K) % 7 = 1 := hn7_mod
    have : Nat.card (Sylow 7 K) = 8 ∨ Nat.card (Sylow 7 K) = 15 ∨ Nat.card (Sylow 7 K) = 22 := by omega
    rcases this with h | h | h
    · exact h
    · exfalso; rw [h] at hn7_dvd24; revert hn7_dvd24; decide
    · exfalso; rw [h] at hn7_dvd24; revert hn7_dvd24; decide
  have h8_dvd_idx : 8 ∣ P_K.toSubgroup.index := hn7_eq8 ▸ hn7_dvd
  have h56_dvd : 56 ∣ Nat.card K := by
    obtain ⟨t, ht⟩ := h8_dvd_idx
    rw [ht] at hidx_mul
    exact ⟨t, by omega⟩
  have hK_cases : Nat.card K = 56 ∨ Nat.card K = 168 := by
    obtain ⟨t, ht⟩ := h56_dvd
    have ht3 : t ∣ 3 := by
      obtain ⟨s, hs'⟩ := hK_dvd
      rw [ht, mul_assoc] at hs'
      exact ⟨s, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 56) hs'⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp ht3 with rfl | rfl
    · left; omega
    · right; omega
  rcases hK_cases with h56 | h168
  · exfalso
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨Q⟩ : Nonempty (Sylow 2 K) := inferInstance
    have hQ_card : Nat.card Q.toSubgroup = 8 := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
      have h8dvd : 2 ^ 3 ∣ 2 ^ k := by
        rw [← hk]; exact Q.pow_dvd_card_of_pow_dvd_card (by rw [h56]; decide)
      have hdvd56 : 2 ^ k ∣ 56 := by
        rw [← hk, ← h56]; exact Q.toSubgroup.card_subgroup_dvd_card
      have hk3 : k = 3 := by
        have hge : 3 ≤ k := by
          by_contra hlt
          have hklt : k < 3 := by omega
          interval_cases k <;> revert h8dvd <;> decide
        have hle : k ≤ 3 := by
          by_contra hgt
          have h4 : 4 ≤ k := by omega
          have : 2 ^ 4 ∣ 56 := dvd_trans (Nat.pow_dvd_pow 2 h4) hdvd56
          revert this; decide
        omega
      rw [hk, hk3]; decide
    have hP7_card : ∀ P : Sylow 7 K, Nat.card P.toSubgroup = 7 := by
      intro P
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
      have h7dvd : 7 ^ 1 ∣ 7 ^ k := by
        rw [← hk]; exact P.pow_dvd_card_of_pow_dvd_card (by rw [h56]; decide)
      have hdvd56 : 7 ^ k ∣ 56 := by
        rw [← hk, ← h56]; exact P.toSubgroup.card_subgroup_dvd_card
      have hk1 : k = 1 := by
        have hge : 1 ≤ k := by
          by_contra hlt
          have h0 : k = 0 := by omega
          subst h0; revert h7dvd; decide
        have hle : k ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ k := by omega
          have : 7 ^ 2 ∣ 56 := dvd_trans (Nat.pow_dvd_pow 7 h2) hdvd56
          revert this; decide
        omega
      rw [hk, hk1, pow_one]
    have hord_ne7 : ∀ x ∈ Q.toSubgroup, orderOf x ≠ 7 := by
      intro x hx h7
      have h8 : orderOf (⟨x, hx⟩ : Q.toSubgroup) ∣ Nat.card Q.toSubgroup := orderOf_dvd_natCard _
      have hord_eq : orderOf (⟨x, hx⟩ : Q.toSubgroup) = orderOf x :=
        (orderOf_injective Q.toSubgroup.subtype Subtype.val_injective ⟨x, hx⟩).symm
      rw [hQ_card, hord_eq, h7] at h8
      revert h8; decide
    have hS7_count : (Finset.univ.filter (fun x : K => orderOf x = 7)).card ≥ 48 := by
      let f : (P : Sylow 7 K) × {x : P.toSubgroup // x ≠ 1} → K := fun ⟨_, x⟩ => x.1.1
      have hf_ord : ∀ z, orderOf (f z) = 7 := by
        rintro ⟨P, ⟨x, hx⟩⟩
        have hPc : Nat.card P.toSubgroup = 7 := hP7_card P
        have hd : orderOf x ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard x
        rw [hPc] at hd
        rcases (Nat.dvd_prime Nat.prime_seven).mp hd with h1 | h7
        · exact absurd (orderOf_eq_one_iff.mp h1) hx
        · exact (orderOf_injective P.toSubgroup.subtype Subtype.val_injective x).trans h7
      have hf_inj : Function.Injective f := by
        rintro ⟨P1, ⟨x1, hx1⟩⟩ ⟨P2, ⟨x2, hx2⟩⟩ heq
        have hx_eq : x1.1 = x2.1 := heq
        have hP1c : Nat.card P1.toSubgroup = 7 := hP7_card P1
        have hP2c : Nat.card P2.toSubgroup = 7 := hP7_card P2
        have hord1 : orderOf x1.1 = 7 := hf_ord ⟨P1, ⟨x1, hx1⟩⟩
        have hle1 : Subgroup.zpowers x1.1 ≤ P1.toSubgroup := Subgroup.zpowers_le.mpr x1.2
        have hle2 : Subgroup.zpowers x1.1 ≤ P2.toSubgroup := Subgroup.zpowers_le.mpr (hx_eq ▸ x2.2)
        have hzc : Nat.card (Subgroup.zpowers x1.1) = 7 := by rw [Nat.card_zpowers, hord1]
        have hP1eq : Subgroup.zpowers x1.1 = P1.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hle1 (by rw [hzc, hP1c])
        have hP2eq : Subgroup.zpowers x1.1 = P2.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hle2 (by rw [hzc, hP2c])
        have hPeq : P1 = P2 := Sylow.ext (hP1eq.symm.trans hP2eq)
        subst hPeq
        have : x1 = x2 := Subtype.ext hx_eq
        subst this; rfl
      have hcard_dom : Fintype.card ((P : Sylow 7 K) × {x : P.toSubgroup // x ≠ 1}) = 48 := by
        rw [Fintype.card_sigma]
        have hfiber : ∀ P : Sylow 7 K, Fintype.card {x : P.toSubgroup // x ≠ 1} = 6 := by
          intro P
          have hPc : Fintype.card P.toSubgroup = 7 := by
            rw [← Nat.card_eq_fintype_card]; exact hP7_card P
          simp only [ne_eq]
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hPc]
        simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hn7_eq8]
      have hsub : (Finset.univ.image f) ⊆ Finset.univ.filter (fun x : K => orderOf x = 7) := by
        intro x hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ord z⟩
      calc 48 = Fintype.card ((P : Sylow 7 K) × {x : P.toSubgroup // x ≠ 1}) := hcard_dom.symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (Finset.univ.filter (fun x : K => orderOf x = 7)).card := Finset.card_le_card hsub
    have hQ_char : ∀ x : K, x ∈ Q.toSubgroup ↔ orderOf x ≠ 7 := by
      have hsub : (Finset.univ.filter (fun x : K => x ∈ Q.toSubgroup)) ⊆
          (Finset.univ.filter (fun x : K => orderOf x ≠ 7)) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord_ne7 x (Finset.mem_filter.mp hx).2⟩
      have hcard_Q : (Finset.univ.filter (fun x : K => x ∈ Q.toSubgroup)).card = 8 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hQ_card
      have hcard_ne7 : (Finset.univ.filter (fun x : K => orderOf x ≠ 7)).card ≤ 8 := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
          (p := fun x : K => orderOf x = 7)
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h56] at hsum
        simp only [ne_eq]
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x
      have := congrArg (fun S => x ∈ S) heq
      simpa using this
    let Q_H : Subgroup H_pos := Q.toSubgroup.map (Subgroup.inclusion hK)
    have hQH_card : Nat.card Q_H = 8 := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (Subgroup.inclusion_injective hK)).toEquiv.symm,
        hQ_card]
    have hQH_pgrp : IsPGroup 2 Q_H := IsPGroup.of_card (n := 3) (by rw [hQH_card]; decide)
    have hQH_idx : ¬ 2 ∣ Q_H.index := by
      have hmul := Q_H.card_mul_index
      rw [hQH_card, card_H_pos] at hmul
      have hidx : Q_H.index = 21 := by omega
      rw [hidx]; decide
    let Q_syl : Sylow 2 H_pos := hQH_pgrp.toSylow hQH_idx
    have h4_ord : orderOf (⟨q4_H_pos, q4_mem_H_pos⟩ : H_pos) = 4 := by
      have h1 : orderOf (⟨q4_H_pos, q4_mem_H_pos⟩ : H_pos) = orderOf q4_H_pos :=
        (orderOf_injective H_pos.subtype Subtype.val_injective ⟨q4_H_pos, q4_mem_H_pos⟩).symm
      rw [h1, q4_orderOf]
    have h4_pgrp : IsPGroup 2 (Subgroup.zpowers (⟨q4_H_pos, q4_mem_H_pos⟩ : H_pos)) :=
      IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, h4_ord]; decide)
    obtain ⟨R_syl, hleR⟩ := h4_pgrp.exists_le_sylow
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (M := H_pos) R_syl Q_syl
    have hex4 : ∃ x ∈ Q.toSubgroup, orderOf x = 4 := by
      let y : H_pos := MulAut.conj c ⟨q4_H_pos, q4_mem_H_pos⟩
      have hyR : (⟨q4_H_pos, q4_mem_H_pos⟩ : H_pos) ∈ R_syl.toSubgroup :=
        hleR (Subgroup.mem_zpowers _)
      have hyQ : y ∈ Q_H := by
        have h1 : y ∈ ((c • R_syl : Sylow 2 H_pos) : Subgroup H_pos) := by
          rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
          exact Subgroup.mem_map_of_mem _ hyR
        rw [hc] at h1
        exact h1
      obtain ⟨x, hxQ, hxy⟩ := hyQ
      refine ⟨x, hxQ, ?_⟩
      have hord_y : orderOf y = 4 := by
        calc orderOf y = orderOf (⟨q4_H_pos, q4_mem_H_pos⟩ : H_pos) :=
              orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective _
          _ = 4 := h4_ord
      have : orderOf (Subgroup.inclusion hK x) = orderOf x :=
        orderOf_injective (Subgroup.inclusion hK) (Subgroup.inclusion_injective hK) x
      rw [← this, hxy, hord_y]
    obtain ⟨x4, hx4Q, hx4_ord⟩ := hex4
    let sK : K := ⟨sigma7, hs⟩
    have hconj_Q : ∀ (k : ℕ), sK ^ k * x4 * (sK ^ k)⁻¹ ∈ Q.toSubgroup := by
      intro k
      rw [hQ_char]
      have : orderOf (sK ^ k * x4 * (sK ^ k)⁻¹) = orderOf x4 :=
        orderOf_injective (MulAut.conj (sK ^ k)).toMonoidHom (MulAut.conj (sK ^ k)).injective x4
      rw [this, hx4_ord]; decide
    have hconj_ne1 : ∀ k : ℕ, sK ^ k * x4 * (sK ^ k)⁻¹ ≠ 1 := by
      intro k h1
      have : x4 = 1 := by
        have := congrArg (fun z => (sK ^ k)⁻¹ * z * sK ^ k) h1
        simpa [mul_assoc] using this
      rw [this, orderOf_one] at hx4_ord; revert hx4_ord; decide
    have hconj_inj : Function.Injective (fun k : Fin 7 => sK ^ k.val * x4 * (sK ^ k.val)⁻¹) := by
      have haux : ∀ i j : Fin 7,
          sK ^ i.val * x4 * (sK ^ i.val)⁻¹ = sK ^ j.val * x4 * (sK ^ j.val)⁻¹ →
          i.val < j.val → False := by
        intro i j hij hlt
        let d := j.val - i.val
        have hd0 : 0 < d := by omega
        have hd7 : d < 7 := by omega
        have hcomm_d : sK ^ d * x4 * (sK ^ d)⁻¹ = x4 := by
          have hj : j.val = i.val + d := by omega
          rw [hj, pow_add, mul_inv_rev] at hij
          have := congrArg (fun z => (sK ^ i.val)⁻¹ * z * sK ^ i.val) hij
          simpa [mul_assoc] using this.symm
        have ⟨u, huv⟩ : ∃ u : ℕ, (d * u) % 7 = 1 := by
          interval_cases d
          · exact ⟨1, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨2, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨6, by decide⟩
        have hcomm_pow : ∀ m : ℕ, (sK ^ d) ^ m * x4 * ((sK ^ d) ^ m)⁻¹ = x4 := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', mul_inv_rev]
            calc sK ^ d * (sK ^ d) ^ m * x4 * (((sK ^ d) ^ m)⁻¹ * (sK ^ d)⁻¹)
                = sK ^ d * ((sK ^ d) ^ m * x4 * ((sK ^ d) ^ m)⁻¹) * (sK ^ d)⁻¹ := by group
              _ = sK ^ d * x4 * (sK ^ d)⁻¹ := by rw [ih]
              _ = x4 := hcomm_d
        have hcomm_s : sK * x4 * sK⁻¹ = x4 := by
          have h1 := hcomm_pow u
          rw [← pow_mul] at h1
          have hsK7 : sK ^ 7 = 1 := Subtype.ext (by simpa [sK] using sigma7_pow7)
          have hpow_du : sK ^ (d * u) = sK := by
            conv_lhs => rw [← Nat.div_add_mod (d * u) 7, pow_add, pow_mul, hsK7, one_pow, one_mul, huv, pow_one]
          rwa [hpow_du] at h1
        have hcomm_perm : x4.1 * sigma7 * x4.1⁻¹ = sigma7 := by
          have h1 := congrArg Subtype.val hcomm_s
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, sK] at h1
          have h2 : sigma7 * x4.1 = x4.1 * sigma7 := by
            calc sigma7 * x4.1 = sigma7 * x4.1 * sigma7⁻¹ * sigma7 := by group
              _ = x4.1 * sigma7 := by rw [h1]
          calc x4.1 * sigma7 * x4.1⁻¹ = sigma7 * x4.1 * x4.1⁻¹ := by rw [← h2]
            _ = sigma7 := by group
        have hx4_C7 : x4.1 ∈ C7 := by
          have hstep : ∀ z : Fin 7, x4.1 (z + 1) = x4.1 z + 1 := by
            intro z
            have := congrArg (fun f : Perm (Fin 7) => f (x4.1 z)) hcomm_perm
            simp only [Perm.mul_apply, perm_inv_apply, sigma7_apply] at this
            exact this
          refine ⟨1, x4.1 0, rfl, fun z => ?_⟩
          have h0 : ∀ z : Fin 7, z = 1 * 0 + z := by decide
          have hsucc : ∀ a b : Fin 7, 1 * a + b + 1 = 1 * (a + 1) + b := by decide
          have hnat : ∀ n : ℕ, x4.1 (ofNat7 n) = 1 * ofNat7 n + x4.1 0 := by
            intro n; induction n with
            | zero =>
              rw [ofNat7_zero]
              exact h0 (x4.1 0)
            | succ n ih =>
              rw [ofNat7_succ, hstep, ih]
              exact hsucc (ofNat7 n) (x4.1 0)
          simpa [ofNat7_val] using hnat z.val
        have hd7 : orderOf (⟨x4.1, hx4_C7⟩ : C7) ∣ Nat.card C7 := orderOf_dvd_natCard _
        have hord_c7 : orderOf (⟨x4.1, hx4_C7⟩ : C7) = orderOf x4.1 :=
          (orderOf_injective C7.subtype Subtype.val_injective ⟨x4.1, hx4_C7⟩).symm
        rw [card_C7, hord_c7] at hd7
        have hx4_ord1 : orderOf x4.1 = 4 :=
          (orderOf_injective K.subtype Subtype.val_injective x4).trans hx4_ord
        rw [hx4_ord1] at hd7; revert hd7; decide
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact haux i j hij hlt
      · exact haux j i hij.symm hgt
    let orb : Finset K := Finset.univ.image (fun k : Fin 7 => sK ^ k.val * x4 * (sK ^ k.val)⁻¹)
    have horb_card : orb.card = 7 := by
      rw [Finset.card_image_of_injective _ hconj_inj, Finset.card_univ, Fintype.card_fin]
    have horb_sub : orb ⊆ (Finset.univ.filter (fun z : K => z ∈ Q.toSubgroup ∧ z ≠ 1)) := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj_Q k.val, hconj_ne1 k.val⟩
    have hQ1_card : (Finset.univ.filter (fun z : K => z ∈ Q.toSubgroup ∧ z ≠ 1)).card = 7 := by
      have h1 : (Finset.univ.filter (fun z : K => z ∈ Q.toSubgroup)).card = 8 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hQ_card
      have h2 : Finset.univ.filter (fun z : K => z ∈ Q.toSubgroup ∧ z ≠ 1) =
          (Finset.univ.filter (fun z : K => z ∈ Q.toSubgroup)).erase 1 := by
        ext z; simp [and_comm]
      rw [h2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.toSubgroup.one_mem⟩), h1]
    have horb_eq := Finset.eq_of_subset_of_card_le horb_sub (by omega)
    have hx4sq_mem : x4 ^ 2 ∈ orb := by
      rw [horb_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.toSubgroup.pow_mem hx4Q 2, ?_⟩
      intro h1
      have hd : orderOf x4 ∣ 2 := orderOf_dvd_of_pow_eq_one h1
      rw [hx4_ord] at hd; revert hd; decide
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx4sq_mem
    have hsq2 : (x4 ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      change x4 ^ 4 = 1
      rw [← hx4_ord]; exact pow_orderOf_eq_one x4
    have hord_dvd : orderOf (x4 ^ 2) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq2
    have hord4 : orderOf (sK ^ k.val * x4 * (sK ^ k.val)⁻¹) = 4 := by
      have : orderOf (sK ^ k.val * x4 * (sK ^ k.val)⁻¹) = orderOf x4 :=
        orderOf_injective (MulAut.conj (sK ^ k.val)).toMonoidHom (MulAut.conj (sK ^ k.val)).injective x4
      rw [this, hx4_ord]
    rw [← hk, hord4] at hord_dvd
    revert hord_dvd; decide
  · exact Subgroup.eq_of_le_of_card_ge hK (by rw [h168, card_H_pos])

/-! ### Pushing any element outside H_pos into hits23 via u1 ∈ H_pos -/

private def u1_P7 : P7 := ⟨0, 1, 4, 3, 2, 6, 5⟩
private def u1_perm : Perm (Fin 7) := swap 2 4 * swap 5 6

private lemma u1_ofPerm : P7.ofPerm u1_perm = u1_P7 := by decide
private lemma u1_mem_H_pos : u1_perm ∈ H_pos := by rw [← P7.isHPos_iff, u1_ofPerm]; decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma allP7_0_u1_pushes :
    allP7_0.all (fun p => p.isHPos || p.hits23 || (P7.mul u1_P7 p).hits23) = true := by
  decide

private lemma classify_with_H_pos {H : Subgroup (Perm (Fin 7))} (hs : sigma7 ∈ H)
    (hHp : H_pos ≤ H) :
    H = H_pos ∨ alternatingGroup (Fin 7) ≤ H := by
  by_cases hle : H ≤ H_pos
  · exact Or.inl (le_antisymm hle hHp)
  · right
    have hex : ∃ h ∈ H, h ∉ H_pos := by
      by_contra hall; push Not at hall; exact hle hall
    obtain ⟨h, hhH, hhN⟩ := hex
    let g : Perm (Fin 7) := (sigma7 ^ (h 0).val)⁻¹ * h
    have hgH : g ∈ H := H.mul_mem (H.inv_mem (H.pow_mem hs _)) hhH
    have hgN : g ∉ H_pos := fun hgP => hhN (by
      have : h = sigma7 ^ (h 0).val * g := by simp [g]
      rw [this]; exact H_pos.mul_mem (H_pos.pow_mem sigma7_mem_H_pos _) hgP)
    have hg0 : g 0 = 0 := by
      apply (sigma7 ^ (h 0).val).injective
      rw [Perm.mul_apply, perm_apply_inv, sigma7_pow_apply, ofNat7_val]
      generalize h 0 = z; fin_cases z <;> decide
    have hmem := ofPerm_mem_allP7_0 g hg0
    have hok := List.all_eq_true.mp allP7_0_u1_pushes (P7.ofPerm g) hmem
    simp only [Bool.or_eq_true, or_assoc] at hok
    rcases hok with h1 | h2 | h3
    · exact absurd ((P7.isHPos_iff g).mp h1) hgN
    · exact perm_hits23_mem_A7 hs hgH h2
    · have hu1g : u1_perm * g ∈ H := H.mul_mem (hHp u1_mem_H_pos) hgH
      have hof : P7.ofPerm (u1_perm * g) = P7.mul u1_P7 (P7.ofPerm g) := by
        rw [P7.ofPerm_mul, u1_ofPerm]
      exact perm_hits23_mem_A7 hs hu1g (hof.symm ▸ h3)

/-! ### Complete classification of transitive subgroups containing sigma7 -/

private lemma classify_sigma7_mem (H : Subgroup (Perm (Fin 7))) (hs : sigma7 ∈ H) :
    ∃ i : Fin 7, conjRel 7 ⟨H, trans_of_sigma7_mem hs⟩ (G7_reps i) := by
  by_cases hA : H ≤ AGL17
  · rcases classify_le_AGL17 hs hA with rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by ext x; simp [G7_reps, Subgroup.mem_map]⟩
    · exact ⟨1, 1, by ext x; simp [G7_reps, Subgroup.mem_map]⟩
    · exact ⟨2, 1, by ext x; simp [G7_reps, Subgroup.mem_map]⟩
    · exact ⟨3, 1, by ext x; simp [G7_reps, Subgroup.mem_map]⟩
  · have hex : ∃ h ∈ H, h ∉ AGL17 := by
      by_contra hall; push Not at hall; exact hA hall
    obtain ⟨h, hhH, hhNA⟩ := hex
    let g : Perm (Fin 7) := (sigma7 ^ (h 0).val)⁻¹ * h
    have hgH : g ∈ H := H.mul_mem (H.inv_mem (H.pow_mem hs _)) hhH
    have hgNA : g ∉ AGL17 := fun hgA => hhNA (by
      have : h = sigma7 ^ (h 0).val * g := by simp [g]
      rw [this]; exact AGL17.mul_mem (AGL17.pow_mem sigma7_mem_AGL17 _) hgA)
    have hg0 : g 0 = 0 := by
      apply (sigma7 ^ (h 0).val).injective
      rw [Perm.mul_apply, perm_apply_inv, sigma7_pow_apply, ofNat7_val]
      generalize h 0 = z; fin_cases z <;> decide
    rcases mem_classification_at_zero hs hgH hg0 with h1 | h2 | h3 | h4
    · exact absurd h1 hgNA
    · have hgNF : g ∉ F21 := fun hgF => hgNA (by
        obtain ⟨a, b, ha, hgx⟩ := hgF
        exact ⟨a, b, by rcases ha with rfl | rfl | rfl <;> decide, hgx⟩)
      have hK_eq : H ⊓ H_pos = H_pos :=
        eq_H_pos_of_le_H_pos inf_le_right ⟨hs, sigma7_mem_H_pos⟩ ⟨hgH, h2⟩ hgNF
      have hHp : H_pos ≤ H := by
        intro x hx
        rw [← hK_eq] at hx
        exact hx.1
      rcases classify_with_H_pos hs hHp with rfl | hA7
      · exact ⟨4, 1, by ext x; simp [G7_reps]⟩
      · rcases eq_A7_or_top_of_A7_le hA7 with rfl | rfl
        · exact ⟨5, 1, by ext x; simp [G7_reps]⟩
        · exact ⟨6, 1, by ext x; simp [G7_reps]⟩
    · let H' : Subgroup (Perm (Fin 7)) := H.map (MulAut.conj negPerm : Perm (Fin 7) →* Perm (Fin 7))
      have hs' : sigma7 ∈ H' := by
        have : MulAut.conj negPerm sigma7⁻¹ = sigma7 := by
          rw [map_inv, conj_negPerm_sigma7, inv_inv]
        rw [← this]
        exact Subgroup.mem_map_of_mem _ (H.inv_mem hs)
      let g' : Perm (Fin 7) := MulAut.conj negPerm g
      have hg'H : g' ∈ H' := Subgroup.mem_map_of_mem _ hgH
      have hg'P : g' ∈ H_pos := by
        obtain ⟨x, hxP, hxg⟩ := h3
        have hneg2 : negPerm * negPerm = 1 := Perm.ext fun z => by
          simp only [Perm.mul_apply, Perm.one_apply, negPerm_apply]
          fin_cases z <;> decide
        have : g' = x := by
          have h1 : g' = MulAut.conj negPerm (MulAut.conj negPerm x) := by
            change MulAut.conj negPerm g = _
            rw [← hxg]; rfl
          rw [h1, MulAut.conj_apply, MulAut.conj_apply, negPerm_inv]
          calc negPerm * (negPerm * x * negPerm) * negPerm
              = (negPerm * negPerm) * x * (negPerm * negPerm) := by group
            _ = x := by rw [hneg2, one_mul, mul_one]
        rwa [this]
      have hg'NF : g' ∉ F21 := by
        intro hg'F
        obtain ⟨a, b, ha, hgx⟩ := hg'F
        apply hgNA
        refine ⟨a, -b, by rcases ha with rfl | rfl | rfl <;> decide, fun x => ?_⟩
        have h1 := hgx (-x)
        simp only [g', MulAut.conj_apply, Perm.mul_apply, negPerm_inv, negPerm_apply] at h1
        have hx : -(-x) = x := by fin_cases x <;> decide
        rw [hx] at h1
        have h2 := congrArg (fun z : Fin 7 => -z) h1
        have hgx' : -(-(g x)) = g x := by generalize g x = w; fin_cases w <;> decide
        rw [hgx'] at h2
        rw [h2]
        have hneg : ∀ a b x : Fin 7, -(a * (-x) + b) = a * x + (-b) := by decide
        exact hneg a b x
      have hK_eq : H' ⊓ H_pos = H_pos :=
        eq_H_pos_of_le_H_pos inf_le_right ⟨hs', sigma7_mem_H_pos⟩ ⟨hg'H, hg'P⟩ hg'NF
      have hHp : H_pos ≤ H' := fun x hx => by
        rw [← hK_eq] at hx
        exact hx.1
      rcases classify_with_H_pos hs' hHp with hEq | hA7
      · exact ⟨4, negPerm, hEq⟩
      · rcases eq_A7_or_top_of_A7_le hA7 with hEq | hEq
        · exact ⟨5, negPerm, hEq⟩
        · exact ⟨6, negPerm, hEq⟩
    · rcases eq_A7_or_top_of_A7_le h4 with rfl | rfl
      · exact ⟨5, 1, by ext x; simp [G7_reps]⟩
      · exact ⟨6, 1, by ext x; simp [G7_reps]⟩

private lemma G7_reps_cov : ∀ p : T 7, ∃ i : Fin 7, conjRel 7 p (G7_reps i) := by
  intro p
  obtain ⟨g, hsg⟩ := exists_conj_sigma7_mem p
  let H' := p.1.map (MulAut.conj g : Perm (Fin 7) →* Perm (Fin 7))
  obtain ⟨i, h, hh⟩ := classify_sigma7_mem H' hsg
  refine ⟨i, h * g, ?_⟩
  have hcomp : (MulAut.conj (h * g) : Perm (Fin 7) →* Perm (Fin 7)) =
      (MulAut.conj h : Perm (Fin 7) →* Perm (Fin 7)).comp (MulAut.conj g : Perm (Fin 7) →* Perm (Fin 7)) := by
    ext x; simp [MulAut.conj_apply, mul_assoc]
  rw [hcomp, ← Subgroup.map_map]
  exact hh

end OMA_a7

theorem OMA.solution : OMA.R_oeis_a002106_R1_H2_R1.H1 :=
  OMA_a7.a_eq_card_of_reps OMA_a7.G7_reps OMA_a7.G7_reps_diff OMA_a7.G7_reps_cov
