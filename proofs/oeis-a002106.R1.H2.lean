import OMAReductions.R_oeis_a002106_R1
import Mathlib

-- Reduction oeis-a002106.R1.H2.R1 of step oeis-a002106.R1.H2
-- Credit: @subagent-reductions
--
-- The step is the pair of values `a 7 = 7` and `a 11 = 8` for the number of transitive
-- permutation groups of degree `n`.  They are two independent finite computations (Burnside's
-- dichotomy at a prime degree: a transitive group is either solvable inside `AGL(1,p)` or
-- 2-transitive), so the conjunction splits into its two halves with no loss.

namespace OMA.R_oeis_a002106_R1_H2_R1

/-- Degree `7`: seven transitive permutation groups. -/
def H1 : Prop := OMA.S_oeis_a002106.a 7 = 7

/-- Degree `11`: eight transitive permutation groups. -/
def H2 : Prop := OMA.S_oeis_a002106.a 11 = 8

theorem main : H1 → H2 → OMA.R_oeis_a002106_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a002106_R1_H2_R1

namespace Child0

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

theorem result : OMA.R_oeis_a002106_R1_H2_R1.H1 :=
  OMA_a7.a_eq_card_of_reps OMA_a7.G7_reps OMA_a7.G7_reps_diff OMA_a7.G7_reps_cov

end Child0

namespace Child1

-- Step oeis-a002106.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a002106.R1.H2.R1 (a 11 = 8)
-- Credit: @TataSatyaPratheek
-- H2 := OMA.S_oeis_a002106.a 11 = 8
--
-- There are exactly eight conjugacy classes of transitive subgroups of S_11:
-- C11, D11, F55, F110 (inside AGL(1,11)), PSL(2,11), M11, A11 and S11.
--
-- Outline.  A transitive subgroup H contains an element of order 11 (Cauchy), hence after
-- conjugation the translation sigma : x -> x + 1.  If H lies in AGL(1,11) it is one of the four
-- affine groups.  Otherwise H contains h outside AGL(1,11); normalising h by affine maps on both
-- sides gives c with c 0 = 0, c 1 = 1 and either c 2 = 2 or c without arithmetic progressions
-- (the second case is impossible beyond a small explicit list, by a pruned search), and
-- K = <sigma, c sigma c^-1> lies in a conjugate of H.  A kernel-checked enumeration of all such c
-- shows that K contains a 3-cycle (then H contains A11 by Jordan's theorem, which is in Mathlib,
-- as H is primitive of prime degree) or the involution lam generating PSL(2,11) with sigma, up to
-- x -> -x.  A second kernel-checked enumeration over normalised double-coset representatives
-- shows that a group containing PSL(2,11) = <sigma, lam> is PSL(2,11), M11 = <sigma, lam, mu>,
-- or contains a 3-cycle.  The eight groups are pairwise non-conjugate by two strict chains
-- (even and odd groups) and cardinality.
--
-- The counting skeleton (representatives, pairwise non-conjugate, exhaustive) follows the merged
-- sibling step oeis-a002106.R1.H2.R1.H1 (degree 7, by @kkvirani); the proofs here are new.
-- All finite checks are `decide +kernel` evaluations of Nat/Bool programs on base-16 codes of
-- permutations; the certificates (hint tables, words) were found by an external search.



namespace OMA.A002106Deg11

open Equiv OMA.S_oeis_a002106
open scoped Fin.CommRing Fin.NatCast

/-! ## Base-16 codes of permutations of `Fin 11` -/

def dg (p i : ℕ) : ℕ := Nat.mod (Nat.div p (Nat.pow 16 i)) 16

theorem dg_def (p i : ℕ) : dg p i = p / 16 ^ i % 16 := rfl

def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.casesOn n (f 0) (fun r => f (Nat.succ r))

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

def mulc (p q : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (dg p (dg q 0))
    (Nat.mul (dg p (dg q 1)) 16))
    (Nat.mul (dg p (dg q 2)) 256))
    (Nat.mul (dg p (dg q 3)) 4096))
    (Nat.mul (dg p (dg q 4)) 65536))
    (Nat.mul (dg p (dg q 5)) 1048576))
    (Nat.mul (dg p (dg q 6)) 16777216))
    (Nat.mul (dg p (dg q 7)) 268435456))
    (Nat.mul (dg p (dg q 8)) 4294967296))
    (Nat.mul (dg p (dg q 9)) 68719476736))
    (Nat.mul (dg p (dg q 10)) 1099511627776)

theorem mulc_def (p q : ℕ) : mulc p q =
    dg p (dg q 0) + dg p (dg q 1) * 16 + dg p (dg q 2) * 256 + dg p (dg q 3) * 4096 + dg p (dg q 4) * 65536 + dg p (dg q 5) * 1048576 + dg p (dg q 6) * 16777216 + dg p (dg q 7) * 268435456 + dg p (dg q 8) * 4294967296 + dg p (dg q 9) * 68719476736 + dg p (dg q 10) * 1099511627776 := rfl

def enc (g : Perm (Fin 11)) : ℕ :=
  (g 0).val + (g 1).val * 16 + (g 2).val * 256 + (g 3).val * 4096
    + (g 4).val * 65536 + (g 5).val * 1048576 + (g 6).val * 16777216
    + (g 7).val * 268435456 + (g 8).val * 4294967296 + (g 9).val * 68719476736
    + (g 10).val * 1099511627776

theorem dg_enc_aux (g : Perm (Fin 11)) :
    dg (enc g) 0 = (g 0).val ∧ dg (enc g) 1 = (g 1).val ∧ dg (enc g) 2 = (g 2).val ∧
    dg (enc g) 3 = (g 3).val ∧ dg (enc g) 4 = (g 4).val ∧ dg (enc g) 5 = (g 5).val ∧
    dg (enc g) 6 = (g 6).val ∧ dg (enc g) 7 = (g 7).val ∧ dg (enc g) 8 = (g 8).val ∧
    dg (enc g) 9 = (g 9).val ∧ dg (enc g) 10 = (g 10).val := by
  have h0 := (g 0).isLt
  have h1 := (g 1).isLt
  have h2 := (g 2).isLt
  have h3 := (g 3).isLt
  have h4 := (g 4).isLt
  have h5 := (g 5).isLt
  have h6 := (g 6).isLt
  have h7 := (g 7).isLt
  have h8 := (g 8).isLt
  have h9 := (g 9).isLt
  have h10 := (g 10).isLt
  simp only [dg_def, enc, Nat.reducePow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem dg_enc (g : Perm (Fin 11)) (i : Fin 11) : dg (enc g) i.val = (g i).val := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := dg_enc_aux g
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]

theorem enc_inj {g h : Perm (Fin 11)} (e : enc g = enc h) : g = h :=
  Equiv.ext fun i => Fin.ext (by rw [← dg_enc g i, e, dg_enc h i])

theorem mulc_enc (g h : Perm (Fin 11)) : mulc (enc g) (enc h) = enc (g * h) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := dg_enc_aux h
  have key : ∀ i : Fin 11, dg (enc g) (h i).val = (g (h i)).val := fun i => dg_enc g (h i)
  rw [mulc_def, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, key 0, key 1, key 2, key 3, key 4, key 5,
    key 6, key 7, key 8, key 9, key 10]
  rfl

theorem sum_fin11 (F : ℕ → ℕ) : ∑ i : Fin 11, F i.val
    = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 + F 10 := by
  rw [Fin.sum_univ_eq_sum_range]
  simp [Finset.sum_range_succ]

theorem enc_sum (g : Perm (Fin 11)) : enc g = ∑ i : Fin 11, (g i).val * 16 ^ i.val := by
  have h : ∑ i : Fin 11, (g i).val * 16 ^ i.val
      = ∑ i : Fin 11, (fun n => dg (enc g) n * 16 ^ n) i.val :=
    Finset.sum_congr rfl fun i _ => by simp only [dg_enc]
  rw [h, sum_fin11 (fun n => dg (enc g) n * 16 ^ n)]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := dg_enc_aux g
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  simp only [enc, Nat.reducePow, mul_one]

/-! ## Detecting a three-cycle among the powers of a permutation -/

def mvd (d i : ℕ) : ℕ := Nat.sub 1 (Nat.sub 1 (Nat.add (Nat.sub d i) (Nat.sub i d)))

theorem mvd_eq (d i : ℕ) : mvd d i = if d = i then 0 else 1 := by
  show 1 - (1 - (d - i + (i - d))) = _
  split <;> omega

def mv (w i : ℕ) : ℕ := mvd (dg w i) i

def sc (w : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (mv w 0) (mv w 1)) (mv w 2)) (mv w 3)) (mv w 4)) (mv w 5)) (mv w 6)) (mv w 7)) (mv w 8)) (mv w 9)) (mv w 10)

def s3 (w : ℕ) : Bool := Nat.beq (sc w) 3

def jtAll (w0 : ℕ) : Bool :=
  force w0 fun w => force (mulc w w) fun w2 => force (mulc w2 w2) fun w4 =>
    s3 w4 || force (mulc w4 w) fun w5 => s3 w5 || force (mulc w5 w2) fun w7 => s3 w7

theorem mv_enc (q : Perm (Fin 11)) (i : Fin 11) :
    mv (enc q) i.val = if q i = i then 0 else 1 := by
  unfold mv
  rw [dg_enc, mvd_eq]
  by_cases h : q i = i
  · rw [if_pos (congrArg Fin.val h), if_pos h]
  · rw [if_neg (fun e => h (Fin.ext e)), if_neg h]

theorem sc_enc (q : Perm (Fin 11)) : sc (enc q) = q.support.card := by
  have h1 : q.support.card = ∑ i : Fin 11, (fun n => mv (enc q) n) i.val := by
    unfold Equiv.Perm.support
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = mv (enc q) i.val
    rw [mv_enc]
    by_cases h : q i = i <;> simp [h]
  rw [h1, sum_fin11 (fun n => mv (enc q) n)]
  rfl

theorem three_of_s3 (q : Perm (Fin 11)) (h : s3 (enc q) = true) : q.IsThreeCycle := by
  rw [← card_support_eq_three_iff, ← sc_enc]
  exact Nat.eq_of_beq_eq_true h

theorem jt_sound (g : Perm (Fin 11)) (h : jtAll (enc g) = true) :
    ∃ e : ℕ, (g ^ e).IsThreeCycle := by
  simp only [jtAll, force_eq, mulc_enc, Bool.or_eq_true] at h
  rcases h with h | h | h
  · refine ⟨4, ?_⟩
    have e : g ^ 4 = g * g * (g * g) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e]; exact three_of_s3 _ h
  · refine ⟨5, ?_⟩
    have e : g ^ 5 = g * g * (g * g) * g := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e]; exact three_of_s3 _ h
  · refine ⟨7, ?_⟩
    have e : g ^ 7 = g * g * (g * g) * g * (g * g) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e]; exact three_of_s3 _ h

/-! ## The translation, affine maps and the affine subgroups -/

def sigma : Perm (Fin 11) :=
  ⟨fun x => x + 1, fun x => x - 1, fun x => by simp, fun x => by simp⟩

theorem sigma_apply (x : Fin 11) : sigma x = x + 1 := rfl

theorem sigma_pow_apply (n : ℕ) (x : Fin 11) : (sigma ^ n) x = x + (n : Fin 11) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, sigma_apply, ih]
    push_cast
    ring

theorem sigma_pow_eleven : sigma ^ 11 = 1 := by
  refine Equiv.ext fun x => ?_
  rw [sigma_pow_apply]
  have : ((11 : ℕ) : Fin 11) = 0 := by decide
  rw [this, add_zero]; rfl

def inv11 (a : Fin 11) : Fin 11 := a ^ 9

theorem inv11_mul : ∀ a : Fin 11, a ≠ 0 → inv11 a * a = 1 := by decide

theorem mul_eq_zero11 : ∀ a b : Fin 11, a * b = 0 → a = 0 ∨ b = 0 := by decide

theorem fermat11 : ∀ a : Fin 11, a ≠ 0 → a ^ 10 = 1 := by decide

theorem inv11_ne {a : Fin 11} (ha : a ≠ 0) : inv11 a ≠ 0 := fun h => by
  have := inv11_mul a ha
  rw [h, zero_mul] at this
  exact absurd this (by decide)

def aff (a b : Fin 11) : Perm (Fin 11) :=
  if h : a = 0 then 1 else
    ⟨fun x => a * x + b, fun y => inv11 a * (y - b),
      fun x => by
        show inv11 a * (a * x + b - b) = x
        rw [add_sub_cancel_right, ← mul_assoc, inv11_mul a h, one_mul],
      fun y => by
        show a * (inv11 a * (y - b)) + b = y
        rw [← mul_assoc, mul_comm a, inv11_mul a h, one_mul, sub_add_cancel]⟩

theorem aff_apply {a : Fin 11} (ha : a ≠ 0) (b x : Fin 11) : aff a b x = a * x + b := by
  unfold aff
  rw [dif_neg ha]
  rfl

theorem aff_mul {a a' : Fin 11} (ha : a ≠ 0) (ha' : a' ≠ 0) (b b' : Fin 11) :
    aff a b * aff a' b' = aff (a * a') (a * b' + b) := by
  have h2 : a * a' ≠ 0 := fun h => (mul_eq_zero11 _ _ h).elim ha ha'
  refine Equiv.ext fun x => ?_
  rw [Perm.mul_apply, aff_apply ha, aff_apply ha', aff_apply h2]
  ring

theorem aff_one_zero : aff 1 0 = 1 :=
  Equiv.ext fun x => by rw [aff_apply (by decide)]; simp

theorem aff_inv {a : Fin 11} (ha : a ≠ 0) (b : Fin 11) :
    (aff a b)⁻¹ = aff (inv11 a) (-(inv11 a * b)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [aff_mul (inv11_ne ha) ha, inv11_mul a ha, add_neg_cancel]
  exact aff_one_zero

theorem aff_inj {a a' b b' : Fin 11} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : aff a b = aff a' b') :
    a = a' ∧ b = b' := by
  have e0 := congrArg (fun f : Perm (Fin 11) => f 0) h
  have e1 := congrArg (fun f : Perm (Fin 11) => f 1) h
  simp only [aff_apply ha, aff_apply ha', mul_zero, zero_add, mul_one] at e0 e1
  subst e0
  exact ⟨add_right_cancel e1, rfl⟩

theorem sigma_pow_eq (n : ℕ) : sigma ^ n = aff 1 (n : Fin 11) :=
  Equiv.ext fun x => by rw [sigma_pow_apply, aff_apply (by decide), one_mul]

theorem sigma_eq : sigma = aff 1 1 := by
  have := sigma_pow_eq 1
  rwa [pow_one, Nat.cast_one] at this

theorem aff_split {a : Fin 11} (ha : a ≠ 0) (b : Fin 11) : aff a b = sigma ^ b.val * aff a 0 := by
  rw [sigma_pow_eq, Fin.cast_val_eq_self, aff_mul (by decide) ha]
  congr 1 <;> ring

theorem pow_ne_zero11 {a : Fin 11} (ha : a ≠ 0) (k : ℕ) : a ^ k ≠ 0 := by
  induction k with
  | zero => rw [pow_zero]; decide
  | succ k ih => rw [pow_succ]; exact fun h => (mul_eq_zero11 _ _ h).elim ih ha

theorem aff_pow {a : Fin 11} (ha : a ≠ 0) (k : ℕ) : aff a 0 ^ k = aff (a ^ k) 0 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, aff_one_zero]
  | succ k ih =>
    have hk : a ^ k ≠ 0 := pow_ne_zero11 ha k
    rw [pow_succ, ih, aff_mul hk ha, pow_succ, mul_zero, add_zero]

/-! ## Certificate data (base-16 codes of permutations, word tables, hint tables) -/

def idc : ℕ := 0xa9876543210
def lc : ℕ := 0x795a4862310
def mc : ℕ := 0x83a45679210
def kc : ℕ := 0x123456789a0
def c3c : ℕ := 0xa9876543021
def spT : ℕ := 0x9876543210a876543210a976543210a986543210a987543210a987643210a987653210a987654210a987654310a987654320a987654321a9876543210
def twT : ℕ := 0x3b9000009b20002b4b1000008b6000004b50008b4b2000007b10000b1ba000001ba0000000000000000
def swT : ℕ := 0x8b2b10003b5b10000000b0003b5b10001b5b7000000000007b5b50000000b000000000000000000000000
def aff3w : ℕ := 0xb4b5b
def utT : ℕ := 0x36978a450216592387a410795a4862310489325a761025867934a10259648a730148537962a013854a9267106582a943701a9573826401798a253460159734218a603894657a2015867934a102a84532907165a318976240a5316948072a05471983269a576803124948072a5316950831a4726418567a3092a90364571281798a253460678041a35299648a730125149650a3782176a34980525a7610489326a759084123a8735160429743981560a27153a098462a943701658295184073a626a3498052179437016582a9a87351604295643a1827047a890561329a4360872156930a548127a68493751206345819702a41a352967806978a4502136754029381a0547198326a148537962a0473961a82501276930a548a0374268519745692a813009a1672435859648a730127a619420583163287045a9a75908412369650a378214287045a9163849375120a6160429a873526950831a47031249a57684502136978a809a1672435295184073a682390a1475654691a0278343210a987652013894657a19630852a74106592387a42a5316948075160429a873601798a253461584a7209337a6194205892418567a30574089a2631827095643a128509714a36a47269508317902468a13527153a0984637962a0148573826401a9514235a06879852a74196302390a1475689573826401a73a629518402136978a45049650a37821584a7209361
def uwT : ℕ := 0x8b2b20003b5b10000000b0001b5b70008b2b10005b1b30004b1b20007b5b50001b6b2000002b90000b2b9000007b10003b2b60007b2b1000006b2000008b60004b4b60000b5b90002b2b70000b7b70007b4b40003bab10001b9b100003b9b0000bab20003b1b30000b6b90004b5b20007b5b70004b1b4000003b70006b5b4000008b80008b6b200b5b4b10002b5b20007b6b2000004b7000005b30008b2b30000b5b80000b6b3000001ba0008b1b60007bab20007b2b2000004b40002b6b10005b1b20008b4b200000b5b0006b1b100001bab0006b2b40004b1b30008b4b50007b5b30003b1b40006b5b60004b5b300000aba000009b70009b4b40007b2b70002b2b20007b2b400b5b4b500003b2b000ab2b5000000050006b2b600b4b5b40005b5b10005b4b600000ab700005b9b0000b7b40009b4b50005bab100000b1b000009b30006b4b10001b4b400b2bab2000009b80001b1b200000ab90007b2b8000b4b5b00002b2b000001b9000b6b7b000ab2b20007b5b60008b4b3
def tbw1T : ℕ := 0x2c4cb5000b2cb3001c6b1b0000acc10006b6c20000acb10000bccb0000bcbc000000cc0000000c000000cc000000cc000000cc000000cc000000cc
def tbw2T : ℕ := 0xc1cab0009bc8b0003cb2c0008c6b30005b5c900001cab00c8c6b300b7b5c4008babc60000000c005cb1b30005c1c70007c6b40007b5c40004cac6
def ord1T : ℕ := 0x1f152910203c381427263e1c1e1b2340411a281811303b36192239133234122a332d3d172b0c240d310f0e1d2e353f252f3a434445464748494a4b4c4e4f5051525354555657595a5b5c5d5e5f6061626465666768696a6b6c6d6f707172737475767778
def wtT : ℕ := 0xc7c5c5c0000000006cac5c70000000005c5cac4000000000c7cc5c4000000003cc5c9c50000000004cc6cc10000000007c9c6c60000000000008c7c000000000000000000000000000000000000000009c6c9c4000000000000000000000000005cc8c90000000006c1c4c200000000002cac4c00000000001c5c8c0000000005c8c3c6000000000c9ccaca000000000005c4cc0000000000000000000000000000000000000000009c4c8c0000000000ccc9c700000000000000000000000000c5c8c10000000004c3c8c300000000002c1cc7000000000004c9c80000000005c7c1c30000000003ccacc2000000000000000000000000000000000000000005c2c1ca00000000c6c2c3c800000000007c7cc1000000000000000000000000004cc2c40000000000c8c4c9000000000ac7c6c3000000000003c3c3000000000003c2ca00000000000000000000000000000000000000001cc7c1c50000000004ccc4c100000000008cc2c80000000002c6c1c10000000000000000000000000c3cc4c2000000000002c5c50000000005cc5cc100000000001c3cc8000000000000000000000000000000000000000000c2c6c5000000000004c4c80000000008c3c8c70000000005cc1cc100000000001c5c8c00000000000000000000000003c3c6c70000000009cc4cc600000000004ccac2000000000000000000000000000000000000000000c3cc7c0000000003c9c5c100000000004cc3c30000000005ccc2c100000000000009c30000000000c1c7ca00000000000000000000000006c7c4c5000000000c7c7cc40000000000000000000000000000000000000000004c2cac00000000003cc8c10000000000cc1cc6000000000001c6c4000000000ac3c2c80000000009c1c1c30000000000002cc9000000000000000000000000ac7cc5c200000000000000000000000000000000000000000004c8c20000000002cc7c5c000000000cc5c9c40000000000c2c9c700000000005c4cc100000000000c8c5c0000000001c8c5c10000000004c8c5c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cac80000000004c7c4c70000000003cac6c1000000000001c3c20000000005cc1cc10000000000007cac0000000008c4c7c3000000005cacacc30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cc400000000000000000000000000000000000000009c4cc3c10000000003c2c7c2000000000000cccc00000000001c8c1c0000000004cc6cc10000000004c6c9c90000000005cc9cc10000000000000000000000000ac8c3c100000000000000000000000005cac7c900000000000000000000000003c9c6c10000000000000000000000000009c4c60000000005cac2c1000000000000ac7c0000000006c9c4c70000000000000000000000000008c1c40000000000000000000000000acac7c4000000000000acc100000000000000000000000000c3c7c2000000000000cccc00000000000cc2c50000000000acccc10000000002c8c2ca00000000000000000000000000ac9cc70000000000000000000000000000cccc0000000000008cc2000000000c3cc5c200000000000000000000000000c3c6ca000000000001c4c6000000000004c8c400000000006ccac1000000000000000000000000002c4cc500000000000000000000000004c6c1c500000000003c4ccc000000000000cccc0000000000c8c4ca0000000000000000000000000006c2c4000000000cc7c8c100000000000cc5c100000000000000000000000001c1cc2c00000000000000000000000002ccc5c5000000000006cc9c0000000008c4c6c10000000006c8c1c10000000005c6c1c50000000000000000000000000004c4c2000000000c2c5cc700000000000000000000000000cc1cc6000000000000000000000000008cc4c700000000003cc4c80000000009c4c2c90000000003c8cac20000000005c2c2c800000000000002c9000000000000000000000000000c7c6c00000000000000000000000001caccc1000000000000000000000000006cc5c20000000007c3c1c20000000003cac6cc0000000002c7c2c10000000007cac9c90000000000c8cac500000000001cc6c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7c1c90000000000000000000000000cc1c1c70000000009c7c4c2000000000009c6c8000000000009c1c60000000000c4c6c90000000006cac5c600000000000c2cc500000000000000000000000001c1c7c200000000000000000000000000000000000000000001c4c300000000000c6c9c000000000009c8ca000000000001c9c5000000000c3ccac200000000008c8cc700000000008ccac900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7c6c00000000000acc4c000000000000000000000000000000000000000000009cc30000000003cc3c9c0000000000c1c1c10000000006c6c5c200000000009c4c6c00000000cc1c5cc20000000000000000000000000ac8c6c10000000000c1c1c100000000000000000000000000007cc6000000000000000000000000004c5c8c0000000000c1c7c40000000004cc6cc1000000000005c1c70000000004c2c6c20000000000000000000000000c1cacc50000000002c4c1c6000000000000000000000000000ac5c90000000001cac2c300000000000000000000000008c9c5c2000000000002c7c30000000007ccacc30000000001c9c8c300000000000000000000000005c9c1cc000000000002cac20000000000000000000000000004c8cc000000000003c7c700000000000c5c4c0000000000000000000000000006c9cc000000000ac8c3c2000000000006c8c200000000000000000000000001c5cac8000000000004cac600000000000000000000000005cc5cc10000000000c7cc3c000000000000ac5c000000000c8c1cc5000000000000000000000000002cccc900000000007c4cc100000000000000000000000002c9c7c20000000000c6c5c300000000000000000000000000c6c2c70000000003c5c1c30000000008cacac20000000000c9c7c40000000000002cc900000000000000000000000000c1c1c1000000000000000000000000001cc8c300000000002c2c2c0000000000000000000000000008c3c6000000000007c6c20000000003ccacc2000000000005cac5000000000007c9c20000000000c6cc1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cac9c400000000004ccac900000000000000000000000000cac8cc0000000006cac3c400000000000cc3c70000000002cc7cc30000000005ccc9c10000000004c5c4c500000000000000000000000000cac3ca00000000000000000000000005cc4c9c00000000000000000000000007c6cc4c000000000002c3c40000000000c3c9c200000000000acac80000000000c8cc4c0000000000007c8c00000000000000000000000000cc3c1c00000000006c5c9c000000000000000000000000000000000000000007c4c1c1000000000007c4c8000000000001c5c4000000000cacc8c4000000000007c3c40000000000ac1cc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c9cc3000000000c2c7cc600000000001c7c3c0000000000000000000000000000000000000000007c4cac0000000000acc3c8000000000005c3c10000000005c5c7c800000000000ac6cc0000000000000000000000000cc7c8c20000000004c2c4c60000000009ccc1c7000000000000000000000000004c4cc5000000000000000000000006c3c6c2c1000000000000c1c4000000000accc1c500000000008c7cca0000000000000000000000000005c4ca000000000003c5c20000000002c2c1c70000000000000000000000000000acc10000000009c5c4c20000000000000000000000000004c6c100000000000c2cc5000000000000cac20000000000000000000000000001c9c500000000009ccac40000000003ccacc200000000000000000000000008cc1cc4000000000000c4c1000000000002c1c2000000000000000000000000cac6c4c100000000000acc3c000000000000000000000000008c6c5c0000000000c4c2ca00000000000006c800000000000000000000000005c3c1c100000000c9c3c5c80000000000cc1cc60000000000002cc900000000000000000000000008c3c9c300000000000000000000000009c4c2c1000000000006c4c40000000007ccc4c100000000000000000000000000acc7c70000000005c2c4c2000000000000c2ca00000000008c9cc90000000000cac1c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8cc100000000000004ca000000000c7c7ccc00000000000000000000000009c8c5c4000000000c6c6c4c0000000004cc6cc1000000000c3cc2c50000000000c9c3c600000000000000000000000005cc1cc10000000000000000000000000c2c8cc800000000005cc2c60000000000000000000000000003c2c7000000000000acc10000000002cc7cc30000000000c6c2c90000000000acccc10000000000000000000000000003cac20000000001cc9cc50000000000000000000000000005c7c2000000000000000000000000007c9cc70000000008c8cac200000000004cc6c500000000007c1cc2000000000c2c7cc30000000000000000000000000001c6c5000000000008c7ca0000000008c7cac300000000000000000000000000000000000000000cac7c8c00000000006cc3c40000000004c7c2c100000000001c4cac000000000005c2c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cac20000000009c4c7c20000000004cc9cc800000000002c3cc60000000000000000000000000000000000000000006cc5c900000000001cc8c30000000007c5c2c300000000000ac5c30000000000000000000000000007c8c900000000006cc7c90000000009c6cac100000000007c5cc80000000000000000000000000ccc4c4c0000000000000000000000000001c3c400000000005c2cc300000000006cc4c90000000000000000000000000007c3c70000000002cc6cc100000000002c9c5c000000000008c1c700000000000000000000000009c8c3c1000000000007c8c4000000000000000000000000007c1cc70000000000ac5cc3000000000000000000000000008c5c1c0000000006c5c4c30000000000c1c9c7000000000acac8c6000000000000000000000000004c7cc300000000c4c7c3c50000000000002cc900000000000000000000000000c1c6c50000000000000000000000000008c3c300000000000cc6c8000000000003c6c30000000005cc9cc1000000000000000000000000000005c40000000005c4c2c2000000000006c2c70000000000c5ccc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cc4c2000000000c5cc9c70000000008c1c3c10000000000acc4c40000000000000000000000000000000000000000c4c8cac10000000003ccacc200000000005c8c3c000000000000000000000000005c9cc6000000000000000000000000004cc2c1000000000003c7c4000000000004c3c400000000000000000000000004c2c9c2000000000003c2c7000000000005c5c3000000000cac7c2c000000000000000000000000000c8c7c00000000ac8cc7c200000000000000000000000007c1c6c60000000007c6c6ca0000000000000000000000000ac1c5c200000000000ac8c6000000000000c6c10000000005cc5cc10000000000000000000000000c4cc8c1000000000ac7ccc700000000001ccac100000000000000000000000007c6c3c20000000000000000000000000ac5c3c1000000000007c9c50000000006c5c4c20000000007c4c6c50000000000000000000000000001c7c6000000000005c9c10000000004c3c9c30000000009c1c8c8000000000000000000000000000000000000000000c3c6ca00000000001cc4ca000000000ac5c7c30000000000c2c6c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1c00000000007c8cc5000000000004cacc0000000002c9c5c200000000006cc7c7000000000000000000000000000000000000000008c5c2c10000000000c4cc8c000000000ac8c8c900000000000000000000000000c5c7c2000000000ac2ccc60000000005cc7cc20000000000acccc100000000007c1c9c0000000000000000000000000008c6c6000000000000000000000000004ccac4000000000000acc100000000000000000000000003c9c8c1000000000c6c3cc2000000000000c1c60000000000cac6c30000000003c9c9c6000000000000000000000000001c9c7c0000000000002cc900000000000000000000000001c3c2c6000000000000000000000000005c9cc10000000003c9c8c20000000000c7cac6000000000c2c5cc5000000000001c9c50000000000000000000000000cc9c9c20000000004c3c6c30000000000ac2c1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7cc1000000000c4c5cc10000000004c1cac30000000006ccc3c2000000000007cac30000000000000000000000000cc8c7c7000000000004cac30000000008c4c6c1000000000000000000000000009c7cc200000000000000000000000003c8c1c400000000002c7c3c0000000007cc9cc2000000000002c6c100000000000000000000000000c6c1c2000000000006c2ca000000000c3c7cc300000000000000000000000000c2c6c1000000000004c9c80000000000000000000000000ccac2c6000000000ccac6c2000000000007c6ca000000000000000000000000000cc1c70000000000c2cac40000000000000000000000000000000000000000002c6cc5000000000000acc10000000003c3cac200000000000000000000000007c2c5c2000000000005c5c1000000000000000000000000002c5c7c0000000003cc7cc4000000000004c6c2000000000000000000000000000c2c5c0000000005cc1cc1000000000006c5ca0000000005c7c9c7000000000000000000000000000cc1c70000000000000000000000000ac3c8c100000000000008c200000000003cc4c900000000000000000000000000ccc7c800000000000c4c3c0000000002c4ccc300000000000001c70000000000c3c6c700000000000000000000000000000000000000000003c1c1000000000c7c8cc200000000004c2c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5c1c50000000009cc3c4c000000000cc1cac3000000000cc7c4c300000000008cc9c60000000005c5c2c40000000000000000000000000000000000000000002cccc9000000000c9c9cc2000000000000000000000000000c7c4c0000000000cc1cc600000000007c4c2c0000000001cc6cc400000000000003c5000000000ccac6c400000000000000000000000000002cc900000000000000000000000005c3c6c50000000000000000000000000006c9c30000000000ac9cca000000000008c5c300000000002caccc0000000001c9c9c8000000000c6c7cca00000000000000000000000004cc6cc1000000000c4c5cc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c8c2c0000000009c5c9c7000000000000c3c4000000000002c7c200000000003cc8ca0000000005cc5cc100000000000000000000000002c8c7c10000000000cac9c70000000000000000000000000009c5c7000000000000000000000000000cc7c6000000000006cc9c000000000008c6c100000000005c5c9c0000000000009c1c00000000000000000000000004cc6c9c00000000c9c7c6c300000000000000000000000002c3c3c100000000001cc4c3000000000000000000000000002c7cc800000000002c1cc3000000000003c9c6000000008cc1c1c60000000000000000000000000cac8cc2000000000005c1c10000000000000000000000000000c4c3000000000cc8cac200000000002c7cc5000000000000000000000000000cc5c10000000005cc9cc10000000000c7c9c700000000000000000000000000acc7c400000000004c2c1c0000000000000000000000000cc2c8c10000000000000000000000000c4c1cc900000000009c1cc700000000000000000000000006c7c6c7000000005ccac2c1000000000000000000000000008cc6c10000000001cc8c1c000000000000000000000000003ccac1000000000009c3c50000000005c2c5c20000000000ac1cc5000000000cacc3c100000000000000000000000000acccc10000000000000000000000000000acc1000000000c1cc4c700000000000000000000000008c3c2ca000000000001c9c8000000000c7c3cc40000000008cc4c9c0000000000c8c3c60000000005c2ccc10000000000000000000000000000000000000000000c8cc10000000001c7c4ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c5cac00000000000c5c4c0000000005cac2c1000000000cc5c8c10000000006c5c8c60000000000cc1cc6000000009c6cc4c10000000000000000000000000000000000000000cac9c6c500000000000000000000000007c7c2c40000000004cc4cc2000000000004c8c50000000003c6c5c500000000008cc5c600000000c8ccc6c20000000007c3c6c100000000000000000000000006cacac4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5cc2c00000000001cc6c2000000000003c6c10000000001cc4c5c0000000009c9c7c600000000004c4cc1000000000009c2c400000000000000000000000007c9c4c4000000000000000000000000008c3cca0000000000000000000000000006c2ca0000000000ccc1c90000000000001c9c000000000c6c4cc900000000000007c600000000006c1c3c00000000000000000000000004cc4cc200000000000000000000000002c3c3c1000000000006c1c60000000000000000000000000ac7ccc4000000000003c5cc000000000008c2c5000000000cc4c7c30000000002c3c7c2000000000000000000000000005c6cc30000000000000000000000000007c7c5000000000008c8c30000000000acc7c6000000000000000000000000005c1c4c000000000009c5c40000000002c2c1c40000000004cc6cc100000000000000000000000006c6c5c80000000000000000000000000008c5c80000000000c9ccc100000000001cc2c10000000003ccacc200000000000000000000000009cac8c40000000000acc2c600000000002cc2c30000000000000000000000000ac5c8c400000000000000000000000003c2c2ca0000000004c4c7c50000000005cc9cc10000000005c5cc5c0000000005c6c1c300000000000000000000000000c9c9c90000000009cac4c40000000000000000000000000001c2c2000000000000000000000000000c6c3c000000000008c6c30000000005cc5cc1000000000cc5c1c8000000000005c8c30000000009c3c2c80000000000000000000000000004c9c50000000000000000000000009cc4c4c100000000000000000000000000cac9c10000000000c4c3c60000000000cacc5c0000000000accc6c000000000cc3c2c200000000004cac1c000000000c8cc1c1000000000000000000000000000000000000000007c1c1c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c3c8c10000000000c7c8c1000000000004c1c80000000004c4c1c500000007c1c8c1c10000000000000ac1000000000003cac700000000c7c3c7c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc2cc50000000006cac7c800000000000000cc000000000002c4c5000000000acac2c4000000000005c4c10000000006c2c2c700000000cacac2c3000000000000000000000000000000000000000000c9c6c20000000000000000000000000c9c1cc50000000005cc4cc10000000003c4c1c50000000000c8c3c10000000000cc2cc50000000000c4c8c4000000000006cac4000000000000000000000000000000000000000000cc2cc5000000000008c4c700000000000000000000000007c9c1c100000000c3c7c1c400000000000000cc0000000000accac30000000000c9c1c500000000009c9cc80000000000000000000000000000000000000000000000cc00000000008c1cc10000000000c9c4c60000000000000000000000000000c5c20000000000ac6cac0000000000ac8c3c0000000007c5c4c20000000000cc2cc500000000000000000000000000000000000000000004c7c30000000000c1c5c10000000007c5c4c1000000000000c2c5000000000000000000000000009c5c2c00000000000000cc0000000004c9c9c50000000007c5c1c3000000000000000000000000000000000000000004c8c1c3000000000006c7c900000000000000cc00000000004cc4c80000000006c4c8c10000000000000000000000000c5cc2c30000000009c7c6c40000000003c9c4c8000000000000000000000000000000000000000000009c6c00000000003c7cc70000000000cc2cc50000000006ccac2c00000000000000cc0000000002c7c4c9000000000000000000000000006cac2c0000000005cc4cc1000000000000000000000000000000000000000005cc4cc1000000000007c1c50000000008cac6c400000000003cc2c20000000000cc2cc5000000006c2c5cc10000000003c7c2c80000000000000000000000000000000c0000000000000000000000000000000000000000001c8c3c00000000c9c3cac40000000000c8c3ca0000000008c5c1c20000000000c2c5c100000000004c7cc60000000009cac6c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tblM0 : ℕ := 0x265417389a0413586279a0582371469a0826134759a0137652849a0741825639a0658743129a0374268519a00000000000000000000000467235198a000000000000946312578a0794153268a0231796458a0679521348a0152469738a0315674928a0523947618a00000000000000000000000516423897a0342956187a000000000000951284367a0169348257a0283165947a0428691537a0834519627a0695832417a00000000000000000000000381542796a0193724586a0254931876a000000000000472813956a0725389146a0819257436a0547198326a0938475216a00000000000000000000000124876395a0736241985a0368129475a0873492165a000000000000912738645a0687914235a0491367825a0249683715a00000000000000000000000632187594a0571639284a0185293674a0329715864a0718962354a000000000000296578134a0963851724a0857326914a00000000000000000000000845761293a0459172683a0621458973a0217849563a0984627153a0598216743a000000000000176985423a0762594813a00000000000000000000000753618492a0614395782a0539864172a0148537962a0397481652a0861973542a0975146832a000000000000486759312a00000000000000000000000278354691a0927563481a0892645371a0435928761a0643279851a0356897241a0564782931a0789436521a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036457128a9021536847a9048321756a9072164385a9083672514a9064815273a9015783462a9057248631a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005613247a8900000000000000000000000432a51678901a57423689061a437258903271a654890274615a389074356a12890a5627341890000000000003182456a79000000000000a314625879000000000000524a38167902468a13579065231a8479018a52643790465183a27908a365421790000000000002874531a690000000000007a213548690a28514376900000000000013428a75690513872a46904517a82369087a34152690345a2781690000000000006237814a5900000000000041762a38590841236a759023a1748659000000000000178a6324590a62847135903a6418725907843a261590000000000007358162a49000000000000126357a849035a682174908125a376490a7312865490000000000005a726183490681a753249026873a51490000000000001426785a390000000000006752a41839058614a27390758421a6390867a12453902a15876439000000000000a147568239042a86571390000000000008541673a2900000000000054a713682901634a58729037185a462904a837615290a8563174290716a845329000000000000637548a1290000000000004765328a19000000000000253a46781906a482357190a4738526190382764a519076a2583419082547a631905386a742190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016275349a800000000000054362197a8029143576a8043716925a8037591264a8075429613a8091654732a8062937451a80000000000007631425a980000000000000000000000063a215479803a752416980214a736598052176a34980a76451239801453a672980452637a19800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006415932a78023564a19780000000000000000000000041a35296780923416a57801a6239547805921a463780359a6142780a6492531780000000000004952713a6805a4317296800000000000031249a5768000000000000a497321568095a12374680127a4593680731954a26802735a941680000000000001394276a580a1326479580000000000004269a317580742a193658000000000000267391a45809a16724358067413a9258039a74621580000000000009723651a48072a53169480000000000002a91563748015397a264803612a79548000000000000615729a3480a9761352480536a9271480000000000002567149a380471a265938000000000000194562a7380a25197463806a2941753807196a5243800000000000056a4791238094725a61380000000000005179364a280346175a928000000000000a51349672809347a15628017a69435280693a571428046951a73280000000000007a546391280000000000003246597a1806574a23918000000000000965a3427180579243a618079632a45180a325769418024a967531804a379562180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081463259a7014926538a700000000000035214896a7026398415a7098135624a7052681943a7063549182a7049852361a70000000000006128543a97000000000000534126a89700000000000012a4835697034861a259708532a164970485a6213970a61538429702a634581970000000000002451396a8701365a4298700000000000000000000000913a2546870a24361958705a26931487069124a5387045a91632870369452a18700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001583924a67042315a89670a159432867000000000000000000000008a142935670239a1854670942581a36703948a51267058a23491670000000000009642138a57064a32819570321a9468570000000000004a98312657000000000000a96182345702184a693570183649a257083296a41570000000000003869215a470251863a94706a35129847000000000000a3825916470192a36854700000000000086a1952347051938a624709256a831470000000000008295461a370a824156937029a65148370000000000005419a286370416298a537016582a94370000000000009a816452370654a8921370000000000004316859a270568a413927095643a1827000000000000895314a62706891a34527031a569842701a49586327000000000000a4389651270000000000005934682a1703a5286491704623a9581700000000000028459a3617093a84265170628935a4170a5962483170846a5392170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078512439a6059734218a6085941327a600000000000097823145a6012359874a6041297583a6034178952a6023485791a60000000000001847352a960000000000004a125378960325841a7960000000000007324a815960a183275496025718a43960573a148296084a57231960000000000003925174a8602a347159860000000000005142a93786000000000000147923a5860751a329486092a75413860a391457286047539a21860000000000004538291a7608213a549760219534a876000000000000000000000003a41928576053a98124760a452189376019845a32760982a43517600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002719483a560438712a95609431a7285601a238497560000000000000000000000038927a14560894a217356071a89342560a2743981560000000000005281739a460317a5829460a527913846093152a874600000000000028a31975460000000000001798a2534608a593712460793285a1460000000000009154827a36015a2478936072491a58360248a951736000000000000a9187425360872159a4360000000000004875a1923605a972841360000000000007493518a260a7458319260135a794826049a138572600000000000081374a952609a781534260581497a3260000000000003589a471260000000000008372945a16054283a7916037a42598160a839524716000000000000429a87351602957a3841607a854923160954378a2160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032846719a5093261478a5046189237a5017432986a500000000000061728394a5028974163a5089317642a5074693821a50000000000004273186a950000000000003167a248950a4216387950831a47269500000000000027a83614950168274a39507a46813295068342a71950000000000006349721a850712346a98500000000000012963a4785034a2917685000000000000a63719248504a6127938509714a362850297a6431850000000000008624319a750143a826975062a14938750000000000002a89134675000000000000391628a475091486a23750a86394127504392a681750000000000003791842a650a378214965024137a986509a32481765000000000000000000000001829a73465079a41283650418a3972650824793a16500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002136978a45087621a39450769a23184506983a127450987132a64500000000000000000000000a219867345013a768924503a287961450000000000007812694a3502641a8793501a74962835081a9246735049278a1635000000000000926a718435000000000000649817a2350a7864291350000000000001968437a2506a173489250473961a8250384a1697250a19478362500000000000073819a642508476a9132500000000000096a38741250000000000009487263a15048a67329150a9423768150236489a71507238a496150000000000008a936274150672a984315036794a82150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053127869a4027619358a4068253917a4082795136a4031982675a400000000000019568723a4076831592a4095376281a40000000000002385617a94000000000000a2367518940156a283794071523a86940671382a5940000000000008a27165394038a157629405678a321940000000000001732569a840625a1379840000000000003a1965278402593a71684096217a3584000000000000a1759263840596731a284073a62951840000000000005896123a740a58136297409a53216874000000000000132895a674089a2631574000000000000261a59837406139a85274032658a91740000000000009218375a64021a78539640357219a86408351a29764000000000000783a91256400000000000057892a136401a957382640a9235871640000000000008163792a5403726a18954016a9327854029381a67540a81723965400000000000000000000000729168a3540937a86125406a8297315400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006971258a3407a685219340512a6798340a692815734097a518263401287a965340000000000000000000000085169a72340285976a1340000000000003657981a24018736a592407915a638240918653a72405a318976240a36917852400000000000065a8719324000000000000879a3561240000000000007529836a140863527a914063975a2814052a39687140398a72561402a763895140000000000009862a573140a7586932140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024751689a3065192748a3092418567a3051879426a3018647295a3079286154a300000000000047965812a3086524971a30000000000005462871a9300000000000017254a689302816a457930a548127693046a721859306a51782493000000000000817465a2930728a5641930000000000009576412a83057a1624983000000000000a9542617830421579a68307a92146583021695a7483000000000000164a97528306427a591830000000000001259648a730684251a9730496a15287300000000000084912a56730a12689457309685a214730000000000005a18469273025a49861730000000000007145289a630852a74196305294a17863014a8592763000000000000298147a5630a71295846300000000000098571a426304a798251630000000000004821967a53076148a295302a476918530619a42875301972a8465300000000000082a6179453000000000000a4897162530976824a1530000000000008917526a4301a86257943091a27658430562918a7430275a819643062789a1543000000000000000000000007561a982430a89567214300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006784195a2304158a769230a67154982308a65914723078a94516230941a6875230159786a4230000000000000000000000059467a81230000000000002698754a130a2674859130745692a813045826a971309a2457861308749a625130587a29641300000000000069a58472130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045638179a2071345968a2013894657a2094587316a2069471835a2056913784a2087156493a200000000000038769541a20000000000003514768a92000000000000647a315892086435a179204781a5369201a386745920786513a492051a6487392000000000000a3578461920000000000004197635a820a416573982000000000000653194a782053741a96820376a491582019a375648207659a143820000000000009a453671820000000000009361584a72036a814597201546a39872000000000000a935418672048193a65720815a96347206a94851372000000000000548369a1720000000000008439157a620175438a962043a59718620591a8347620000000000009173a4856203a875194620a84179536200000000000075984a31620000000000007986341a5208a714369520a793164852098a46137520314987a6520000000000006318a97452014679a8352000000000000463a7891520000000000001675893a4205837a61942039516a78420a16835974207a139856420839671a542000000000000958a17634200000000000067a95381420000000000005748916a32061857a49320961745a83204a561987320189a547632074a18695320a579681432000000000000000000000008964a7513200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006853479a120734a65891205a6974381203495a86712085a73946120a684937512097368a54120497856a312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067384529a1042573698a1039625487a1073958246a1084239765a1025867934a1096742853a1058496372a1000000000000000000000008756234a9100000000000075a364289105a843267910243758a6910a8724635910362a85749106245a78391043687a5291000000000000000000000007264953a81035472a698100000000000026a54397810a72934568104936a275810935267a4810549a76238106a73594281000000000000000000000002943865a7104a25683971056329a48710000000000003854a926710638a2495710a2985364710856942a371094a6358271000000000000000000000005327498a6107482a359610974a5238610489325a76100000000000032a9784561089753a246102a589473610a534879261000000000000000000000003478629a510286a3749510692473a8510a346982751092834a76510000000000007a39268451047a289635108697a43251000000000000000000000006592387a410a65372894102379a568410823a695741059a827364109a6783254100000000000078265a93410378596a241000000000000000000000004689572a310527684a9310a46529783109528a6473108a42759631027946a8531068a7925431000000000000795a486231000000000000000000000009835746a21083a456792103a96475821064598a37210457a9386210764839a52105763a894210a98765432100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tblL0 : ℕ := 0x374268519a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000547198326a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687914235a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000984627153a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148537962a000000000000000000000000000000000000000000000000000000000000000000000000000000278354691a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036457128a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005613247a8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002468a13579000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000841236a75900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1475682390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000716a845329000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052176a349800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041a3529678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031249a5768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a1672435800000000000000000000000000000000000000000000072a5316948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a294175380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a63458197000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045a9163287000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086a1952347000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016582a9437000000000000000000000000000000000000000000000000000000000000000000095643a182700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a5286491700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059734218a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003925174a8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a274398156000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001798a253460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000872159a43600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429a87351600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061728394a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000831a472695000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009714a3628500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a378214965000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002136978a4500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000473961a82500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073a6295184000000000000000000000000000000000000000000000000000000000000000000089a26315740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a957382640000000000000000000000000000000000000000000000000000000029381a675400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a318976240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063975a281400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092418567a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a54812769300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006427a591830000000000001259648a7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000852a741963000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000745692a81300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013894657a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000786513a49200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009361584a720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000463a789152000000000000000000000005837a619420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a68493751200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025867934a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003854a926710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000489325a76100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006592387a410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000795a4862310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98765432100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def hAT : ℕ := 0xc890c6440c13000088f2440c9f1c4c90c18717251c486005a3c70d24400003c0092e2af46001e019c11a5400e000078f1aa581e1a012800000f8e1ca8c8c000070066e06801800000208800c263c00c3e30a13000098e1840019243c88f8038a95220089f1c558801844f142039d8e0068f151e01224005c78d1844e00247c0282a3800e2201a005c347101c8c70000b87800030a230040f8c2e408362e000192a3c78e1878a9b5e3c7001c3c78d6434c8c206870d1a3480c4e8c7801c4090d2634600320138e7a4070e008061f0000b92003070f000001e32006001844e001c01c002e000201c00ba91800012265400f004c7bd3638a003a346951c408000035013183cb920000ba61a8d313000062b20893002440c001a0079228386b000308133000a8f20006111a306113a340001c006382f04c0e1e0080d00011141c01f10000000e00340007e507391a4c619303860f1a008190000a8c004c60f1a35b130000d10325068e2600a001a4caa500ad200203069f204938c004080c2844000000001b605198d003872a2a4c68d4a00020004c78d00006910044a8d18318122000a9c00007001ce861d1a54a90004070e386802d186868c0030610003861900380002280a804c6401322007803e30e9418406801eb880c4838900003892a1c0082f1a40600463cf001e000007070a803e0061028006b52034a1f2400d001a493001e4478e18b47a91a0061a0040c80183c0101a540191a5c891005089000c130f005c00c564490d00b568e20387150078795000090c000060024447a400000000034b8c00540001880e0d183400d00552001c01680344148c265488d006069e7238e0e3438d2436d47934a8c71b683868c0030031183800c00547002e0061e4c31a9f1a3c9801a4c000003d18c00a801a1f0589320d46193030c95240001228c40000001214544c90000000003a0002d645c88e00e080c1e3470f00006801a00800005401500000001c6460c2a4c8171eac000184481c7a0088c1a3ca801e5c80f00000261c5091e280071420440290038d8c007570c187800d244400f00cc8005635e0d01015905e60f0d243482d1a0128d00348001e0000e3c4080f00480282a5470e1e4088d3c419806ad49001800a00003c78e00e0f803000000000000f2a300221e4001d243c0112a0080082c86b41a44f31005400d3600013826c00e1831295006c70f0030613383470d204919800006a6007869d26000001c64014263461c1c3400c209c00f1e78600327c00d5e3c60c22009801ed4000627060f3c0070e3800000189461422652801c5068c000060d463401d1800a93008c61b1e44eb5284ca802a3800d1c68e0e183001100000103e9cfbe000080e000083820508000034b8d0090d0018499001a317801e4400018000101e68994003400d74c08001c40692004c7003e3860f1e48d951ee801200507801e00824223c68f004c824285d395183888c3c99980183068c2af401522a400c288069b0000694000188e3a006112600d152030f00000000000387156a0078c7e0060c30409191af10005298680206000d3a459001c4468f00548002a9000000a1d8028307941c406001e64000784c00d3040719184c0392e38b8d184d4140060827320060c000001f1a020a7520060d1800010203c000260000034314be569470c4a30a133a519262040000380098e0054ab518347240034600000080018408002648c15183c6802030c8000346001a4141f009c98c260001c2e44800180151524f932e2600a915e3461d18cc00d0000a8f2400680743800e209801e00007102400aa91e3c6910000a8c00008003200f8c2801798285061d1c44000183d1932000680464800c2a30918720068c2a65a941c0178024006800030011009000c1e380001a009801800a0d203c00c24347a400540001800f922a0098d2400a0c200060000019911c30e1322009ae1a40c80280000018007a60030c00467489162e40003c5469f32009ab6438a901aec7002200c9d00300001e007001c3881f0038a8e1800900004cc0d1830011003800c2e44a8f4c5060000f001f6250000343c00c003c60c004c7921e3c70c00686112200cbf003488c0034dad26000001a0000e363920020c0000003c70f28000201e4090e2a30baa1c308970031e1d00c8f9400500101a4878d1c00613185590c56548001c3488f204c71a183c88c00000141a3080d5c307c17834d8e005c7001c3491900012103c3888d00500311a01e002801d23200001c003000000a4625209473c244061524386001e312121c00023003ca8f00346a2006088e227000c1a00a8c183c6981c340101c0070f2e386a0363401f004d18028307354648b952e3ca000098792004cf901c6c00e5054790183538e1e3149b1c007004c0001000346801e60f8f183060f3868a805e3582f1a006001c0080c1800000260001040387001e386a03e3462a207c00d30340152a600001c64000000088c00ec00c24d400000000002068e14400003b00ec693744c8b6287000e1e0064100000000000a120000700000001030440103e38ea41c44800004ca123048000005c02f180000018a46b218ec01918c4028263001564340001a3060000000001c4c00018d47b03c3c0174a3800f303c80c7238e0036000151c00615004068e20000191e488951a34800723cf80000000e1834900000000c00009a8530472600347911e300291a01333003c89a224490c1840a2a2000600003080e1aac0152a549914601790000000e0000880704878c000001f188cba31e9a08e3434b8000680006498b921a4069200006111e4491120687940030a141a0168f1839391003c010004403c00cc00d1c0001700406133250a9e28008801a7ce00204c00044c400d00400322a307116840015304068c1c007801a3401e26300000054a9820000000095eae2e00a991e50b801e44027703ce100000d0d1a4470022487341a3c90d3ec800e00000175e00892363800000747141a3c9902670d10004898e00808941c000002000d8000308800040000003ca0d18517ba1848d8f2e518802e448a00000780263801b008c7804a00880323080f1e488001c792803e4800f0000800183c88e2e000001800a2a2800c10225069a1ea8b8072409004c50a801c006000068680003068c723148e00b8b9d0054000183071400d8e8000440004000c000000d8d44000140070a980031a8e004c80f30000003c4400c007400e460060f183800000d0011188890d1c0188e2e0061a00a888d003400d006488c1e000001e30a0e2a018b21c0121c1834d001c4d49100794001e0099c78018912838823009c00c006080c1e019000055c92003000e303c61f000080c344061f004de202600e951c00780228800e20400001a00f00004c8932e400001c0061028000261cf80001a0000d1e3870e365078c2a00a8d32007001c0069000300003aea0141834010223c00f224871454307990034a0d1c340106a68000780089c003c70024d100d303800c1a30a20763c7002240800343401200309a33a8c90f000000000008b61e00700323c6002e3cf801a65f8e1e4481b18007262800a9b1cb490032000101c348111a00700464d28e24a4000004d69a0000a001a54f973eac01244380106c5470f1c3c9000054011003072534507121e547a522400100040a0d1c8cc34224c0151c480120054780245c80f1a940000030d0000806004c5460d2400000265c794005103c4030a9a2230691009c7122a30800340098f723d48f1c3d2000000693243800d0040011180000f300070e007c680243c01500506311a307003c446a52072014184468000acb8c1841a007e393800001b112e3c90f000068d284000024d88995e30000260068e3268724285000f4e3080f1850a80203079018a878c220078e3a347801c48c9148706230039990004098e18f8a951ac803c0000000220078f00b40184e98b80629400d204800000007911afc034243c70c1a8002a1c0080f000098c220080e1c0060000306140038f9b283870d4e0003c287879f003491a0044a2e245400000413002034000003888d186148f184881120640131a350001c4901a28448931a48000003dc0036388001c5400000c001032b8c801eac9a7004478000487006a41000383c03e183001f2a44800186c80c0048ebe243c70d1834cb922940272000a9a004080f32006250000c8000740000044aa61a4d2941c880111c50d0e00348007670f0c1e68fb8303470e247cf131a3001d3201680240000000306952638a0c00008002e8c70c1a40eb04aec68c6000813483c7b5225518e0000000007c0001c45cb9008800e0041691283078c3630aa720647002044d0c00392000054600207c0104e7c0192e7ca0d263001518e898d28607a8543148d1c446002468a1d0000000005c89d3e3518e72012801c00d0d008c6001c38715244880020886255e00a93283181f2438795228111a3e0098d400001000008005c3c90d1800719206400d00f8f802a7c600700001018555b53c3401150506c02ec0a003641a1432006af506c01c20e00001e40a90005ca2338308801a38680709c00c1a01b000000d8000606004ac8792183588d18408905a3ca80240000c007d00c200098040300001e5000f0000a100034a922000c00323890f00f080d22389001c30694229c61300c540f26546006400b8c1e30c1178d4d0c404c89e1c7c0001c3800e2644b92383c60e2834c0f2a0060020709102e349801e0000f1e6c00c20000331c6190c2e0001500406007e009931e407a900ec01a6c0001c004460e2e00aae003c69c1e64700003800d00bc680304c7801a3460e18606001a00e11005c0002e7000d1c40010300088e4cc478024b400e2aac020000080f0000a801e740151a54a92287cab33a0069320307002a44b802634d9200340002201e801eb86b9180191a1848010003403f003498e00014933ef19100040797003c01e2a0090f1a0000e1a316901c011194a50a800070f937a480133234b9c38a88101e0089518000172001812305cf802250010009000d183cb9a2400dc0323c80c0034011340080e1e0000c006c8801a489001850a95003c68d500090d4038c1a2039190623c91018c0010003860d00688133e516a53430cb3005060c2a486151a78bbb00948a51e3088f20006002830a912240c930050d801e3c015223c890228080f190469532cc680243401220a4010185520f263870c48a063a1a3c01300a471718ccca53a309130030d8c1e3000000007914ca0d8018d52b0283400c24447b42000019004801a300068020000111e4860018380001a0082f283098f1800000204970000780337ac40231800d0f24308ab3438714000079d0048d902e5559a200080070307a5183801e00948293441d8f360000c46014981a3078e3e3460f004490f263000d667460c003479200386001e408002054a00204068d1c4401a1ac00130038aa3009c7a224309941a5c01100740177a3c60d2a39f123e40f171e3c0004a906a3183001b2044790184098c006401a1800a150040d0c204800c2a44800364a08032540002a006112068693000000c0000641303df80003c8192048e800040612283c9914000829206401500306111e5501762020151e40aad2a5471028480256a540001aa079f200000d000000f72006001e408a42230c9c0000e803e000102034b802845da400fc00d6000898003868c00647121a38a9c2e44d94185400c6c3460c183000c1e3188f007c00d1ea4027229dc80000000c0034000003c01300000001c8919f287078000fc7931830000204c68c1ad80002900d1218d48195e007172254c0000386b326306914844f00203c7901c3148d1c9079c2a00f8e1c3c8191a3c88f5a4978018000006880b8e0050813223499120300003ee0011605d50f00a08002830a0c1a000000078c90203ce0c24a128e3c9a09a2054a8d000099e2e0098d003090c203c68c0034d951a44f920060f9000a4d9e187099754006282254c002200d1500000001e34abb0074011463ca8c1800700006800c26ac712347478c28ac0001e38a91000071518d08121a38613003cf15003c018180130000788ab0034d9766306153e3090c184510f00906b5180000028013112044e0018946be00d0611000070024007101838a802400c8d343001f6035a002e00a98203000c0000019200003528300001e44d002848612823098c1c6c00c00949931e4c00d3800a001800a93183000e4c4481e1a01195344402a284c60f200060e1e40a1300680003830631300083c3c3889218f8880000088c008c0110048f1700c401d00600152600610003cf801a34ac1003071126400002a78810000000c205001318adac02600aaf22c400d20000002a0080f1a0060e200090c1c00c8d2200780200069b1870794003c713003060c000091c7e4461f204ce90204df003a006001a40ca600009003e0070f1ec8bb41a886005e9c69c247d78e4838f9f18d400c2a346220034000000078048415971e407981a00a28740078d32a10003890caa2031000000000c240088d2a008801eb860e00449b11830d0c380060d005c6001834c9b1c80d0e1c0088f183c7902e54800224c013007c80e00fca940000f941c54c0f54007120000b8f007800000006291a70929203c9922e78990003c9802048011223c6806454e10220089922300001800c3b1e3c892000130d006c61e223c78f5c44c120000022004471700013c0004488f2a886112e5000c24011990078e0000006000034029464c00f0044f8d003800f207cf0c180002f004c6000040000483c0002e00914225ca002a008931cc060000749b2000000e22480002238a8062013a72830680003861f007068c00487170000d19183400018949002450fa4003468f005003600546000000c804000a1300306950000a002a38d8e007158c4e3068c00007801e3403500d80241c4ca93003091072fc7201c0001e183070f1a4c90d3e38a80180099d18340123c3001026ad800463468f204c00e1c34814003098018c8f0f22009186648c0e004d3202300832004c000003ca0d18a400e34740100090f102470f8052006002054a9128ecf10003c71f64000002434a0e00348141a30e9d465000026ec910000068e244860f00300155e0002d463871d523c78e1a3c00000649007a00920000090000007191c50617244002f540071818407941a5529b200000f18319903630000003400d20900115240880008c000204061330306b62830014649c00024000005e00e001854ba73a4002b20900112a0090f2260700240063300308a32a5480c1e5c0102854f3d00547357270612185400000380153e3890c1800a007034f0e1a448102855e801ec900c183471052400001c009143a98f80283ca971800015003491f003400040548003230c0c24c18bc0038d131854000004490e3a3098f004d98e0000f801e7000f3069b1c3c5c800280002b0000018204403000006953e4568022306b4183c9801a00d8d20013912200900283471b004d7152a000121a0080e7a608951c3c00d50006003850c8e4654c001c007a5209000c2a0128080a978036006801a440121cc0a8f00380001a4c00d2ae8ab824640001a006120038a8f2045f80003400d00347b31e7d3130070600366880d000118d2080a9300440003478033004c8a8266c000000001200900001e5460e1a0003200411171c00680283400036546181e30a101c4400e1e6891028ac00c640001800f068e769001b18352801e4873d18009921e380001a00000000001000000190031a002400f90827088e005120e2401c0e4e440002e0000d78ec60034687910000000489c0001e39a8f3ea061a00447264ed8014389068e30452201c64ca0289c612007c9802030d1300486101e6870f324470f1c0068d5430a981e5000d18448802400f99400002200307801e0080f3ee80002230c352200b9c22ec000000060018480001e440001a419121838d24184d913283402924387111834840004080e443488d4c3079524008001848918200089b30c401120c090050007102430b983e5400d2a3cc002448032003802a188d2001a30e8c22000181a5478c0000d1c32014803440e00185c89400388002a4801d6a009000078a9e1c506200044a9b1c48e252a31380223870018000111c00700004060000f86be0048a003c61a12284001f26c47b22638e00003801c283801700a0c14244861300300103e0088d0080c1d3644d0d1c3c70c3255f80003958d20346001800017003c01e2034015200000c00380111e006124838000223080e183ca902630025003500018300001a0068c000099f660060e1a00999003898e3838f1454015985a440243a686b03034c8c2000c0d005071800cc7801c55e952638c8d1a0000e30312174c449906a48eaf00300103030c0f184c000666c6000064a93443c01c3450a0c46506801c3079a18346b020c400f3e3400e5030912343401a3a0079d1e007004434a2922380001a880111a3000d180080c183078f1c6d10c200078e380002500a8b8e0050f1a00cc78d260070f00980154045810000068e803c68020886a90040a0c003c78e2600d8000000204a54600440001d246d51a0038015003080c0064792240000f3600a99205c0382401000008072800ac7101c4800f006c00e5c00712663089b243460c7a64600183c000184480000b8e951a4401428340000061214003898c24508006a0000d464401e1c0068c2e3c00e00edb103a4c00e283400c00ac62522d0a12207c80c260000074e880d1c000270035824009dc0c003801f2e90780000190030388004c00f0c3000610308c00f225c680004c01320440006a39b113281e1900006101c0103400519901ac47921e64017346c01800c46a61c40ca9243478c1a4868c1a60780464c61200bc60f007c73e1a8001c28509be485070e1a000143000c8c00315ba3c0158c18517a600007a7003871a1e000101e3ca8022346103a01d8f180000f3c34c9a00812802400000000069f664803518349a33ef188e48a0000180198e3a4cd80463000e2040e8d184ce134ca50115c500101c300140030a0f400069118013991a6080f000000d0095280003d880564479b0045b0d200060d52449001c347801c38c19005471300d00002a0071926edc8d187000f000078d223ca002a489981c6cb8d2e34799244061d18455a000a06803a309801a380007830000205400000c071020006003274d131e01027247ce2828007411a78710524c6000075fa52abc00c2e7c00e0050a80003178e1c41d2b3c3060026a4a903000a8d6c3c8923e3c7801e68680223ce94245068e003cf0018346122a306801e38cae4044f131a3000f38bc6000034714280180d00000000000d1e1a8000e1a4c0101e5000e1830014000081500306111c3070d003569526006805a3c01a00008801c6400c18800270000e802069810225461e0030f806a4ce980000813243089532b80147a6481818548142200880003068d24e088c2e00e004c000003074710004078d6a00c4100000111a3c013203861f006c68056f801018b920c2a35a0d3449a93180000c3e306b1190551222c00001c487001a3dc1c00348001e300003e3470d1e30a97003000c3e7000f183c6126c38000184c70030780002630f801a48919006c01400000125a8078070406802000cbd344803e0050c9f4868880009400f003800e00d0fa00048013000118e00b80001a80780008800e6050a953e512921c30a802400718360003966e071130446100035900005402062d868d18309002aec68000409155c3070c26e801338a5b144e446904c0000f28a48002a5c700000000c2e39d803e009911a4471100c8f005251180263ce8e003879b000069024300291c008003a3090f18d4b9f52d400c204870c223c8173e3170e00ec00d0048025003df111801a0026cc71d003400000300141e392802a00010004400f245400f18ac60e48409121800600183c0002200f0e1801f0f1e308001e40a1d284c00f00700001868a8f0098c00004460c2200f804034814003870e290089100300151ec55a6004c60e004cc107e0081200540003044a91189139b2a400002e5c791767801450008006c780001c000121a9c6104054a002454c802048e8e00b4e001850619004949f369800c24008147a0070e683068f1a30680003489244308001a88c0e1c015004044e8c000000c003860020bc69a347c9a01c6401d1a44000009800000349ae2830e91223c60c18008951a300003c0088000a4895387861e0038c8020007002000015003000f26388143044780004000d203861d1a013911e9c600187c990224468000548003ed128d2079f003c8060d1a4c68078008008054a00003000f007870c0000bb93e014803a300101a38b80503c693180000c3a0060d765c01234017951c3060f1c00025820060c24c4d24180060c32440000034780005c000183c712504078c00518801c306001a346971a3000f500110c2034a001a4cd8c183128d1c800005000a0e00306951c3861800007931e0188c1c70011503801a180089a000060000517951a000001cc08000000fb9004dd9920000000034c988038010203860d3e0089a5c4900e1e7c715245578000000144a4860c0000700225c61320000292a4d9004640c001a4cfa5363c7141834aa8000000d1c30000006c68c2e3c61a006570e1830f9b4434d20203490c18e801b320001000419003a44c0f403979300006801e0090064313801800d930031a93004002a000069f2200c803c780150000015004400d0030600323c80000b4a8c2a414103034700003c68e706088e22009801c0090f0099f104a4800c48408233c5470000013003e3071f78317950000d00800089428380110030f951e45c801c3800e20307004830880000088e186c910205400d1c000241848a101c407001c30c001c38e19009061c1a5c013240198024346931868810365c68f19009122600cbc003000c18a47182038600703ca1f2a40000000060c22387931a3c98e4034023245460030008804e38800003400f00007a23400d9400306232838f143234000725570d008c68c183400000f0a001e789414e30a801e7081e205000000647992454010003860c26008101a000150038a2b240001a2a008921c55900000068f0038a271a0088f28008801e8061b00749954c006b81ca800e2668a8d000090d003948f223090c1c50700227d7aa000080d180078d1a0148d0034a80527868d1c0000f3c69d8e1eec998486d6804e65d8c2234012340000d009d9001c0069b0000c0c18008af48887101e8c70c724c610340000e22447972400aab4640d1f2400a113e480001c80795004000d306c60e3e00010243461500986331c000303a346ba2a006104c3c620000003800488900001a8f2030dc01c4c78018006981a00014305d180464c80044000293e3c69024387130000a920030a95003000e200068c204081400448001a39c3138e9500004539426c8800004c61d326c80f3e3001e0088c801a006802030d0c2038014003c68e7e4c78d003001500608192a3070f00b890e000001c00cc00c183088d203060e00008901870e134a34d0e1e54e0f2afc0141ac460c1e00c1d183869320500170048a0000009412a980001a448911831e9f2a4000e003c7bf003d9171e0000d1c8cd8d200000000f4fb61e550007431c114c6861c0040c8f3c7868f0000699003c00068014003200e8e263998c3e406111a00019225000018e5f15003c70d007c880444089000007801c000120038a8c28f0f9f1a0088c6c88f950000000000120d765403f3638023003000c220001b00e868f1a50e1f2a306002000800467498d188c7801e549003a34928780001a00409002a4470d203c60e1854000183400f0001e951a3068f1c008224c4c68c003000d0030c8c180001b0054c182e3800f1a380002600e907a01c8c00b8c9838340271a0000018308002434e001c6c7002000e001c3c8002400a941c0069018000321a3c0150065399244c60036388102a3c00c4a0063a440002928607951c4c70030008a3187c0001c00a00005c78c203c70070f0a141c34c9100309001e3cc003a0091e1c388133e0002700886921a00a0d003481020d090e7e7c90c000060d32706982e3cc8c003878c0040c8d5640c11003c00d18307002070a0d1e34a0d784480e340000f1c4500f2e0080f005c89a1c50a8c1e7c7142a3879c0030780004070c2800e194a3400c004089518007333c00000824000000486311c980002e6460e003000e0060a0f000080044488235c8000032d0b931c00700488140d3e6869d1cf150f1e34c8d22507805a000115200925200000000409001c340153e446af1864a0c18415920030798008d198323461300cc900000001f2a68d002438e271880d932a0171056c868f2250a3e1e30700004870056006001c5481e2a0002e323070f0031734183c90f243403d327cd80185480c50006b31a00c942034b801c540276440700528c60c243479134547801800880180070e1800c9054b800f7650a1b007088c3038a1e00347220054f9e4071f94184c7801c4400f00bc6361c4c011563003e000070c763800f0090b800001300346c7232000d10183091d0000019003801b2a00a0e20408b41f00a1f186868f20000360000d90303119c2a3060f4800f26245400c004060f003201524600000049cb662007802039200263c7b30030a94228c9b0004898e003e08f243860c003000c447c7001abc6801c740136c3001d404069256380000031a1300ec000280069f003990000a861a005079062d4013183078c183c88c660168e4a540001c4490f000000c2a4cd800000d004000cbe223492900547152a3c00f2a008000040015288c8900051e1218c80001c6081818540002600a803880a111e60010003868c44386100030eb01c794133a00023000069d1a5100c204000d1a48b8c2240c003c480101ef8a2f0038f942a0000c2601495003901d180001c1a3cc8d3290900006401c203870e2a0069d0030014004c0127e3c00c0039215183402038354951c540101e5080e508000f826c011185148f2200000283c00c3e34012003ca122631c2d1e4860c187400f204948e003c0332000694203da8e1840691000061b1e008931a3c0150048912623c61026e463b1e00c8e2abd8001a54e0040307901c7c60d203489f1a648b30054011324400000a800f1864d0c180000e0034f002a606004e0081922017001e900122e3c000186569c184400018000281a0129400009004c3001a003888c1a307992e006903e7148c1a448001e8c78f4464680505548c18608b2005400e244060e00400003630f000080f1818787806800017243470c004860c1ae47801a007942434a9020486152834c0000347804048f8062412361a3480c22f099200e4600304d9971a3000d00f8a901a3c68c3a00610204529c1844a001e011911a0200e0040a0c18000345c4060f460001918008141e407004a00e0f4ed46b02e606141a0079d704000d00406002400f0c1e0120e2450a8c1c34d923200d94344069732f0a900040b902200000003098c1a4400078380000074030008800000006140000a14180098f2044700285479e1e68c934a340302a7c00032000000000810000082a007ca0d1e00f8c280068c1e946107cbc81418452801a68a801e3c00028300337e9469926447005ae8e24003c013284001530009800000dc0187001000010171c3802e5c00022264000f0000a80200000d3e3c68e0038680003060f2a3891838d8780000001a000088c000000c666871340387001c3081c5601d312a34e800034c3422008932e688807c6488f1ce0c8d1c00900243000c0050010005001000006a01e449002674d001a009ba223470f1acc00f6000ca0203c9002a38b9000486007830e9f00bc6001a5460c4c4c61022546000031e801a3079b643c78020e001c00000001a49210183071a1a70000440000020446005268615244001f32647981a5098d00647b32834a100075e0c0001d0c3a40d95003800c0000690260070f003c000000001b1c00a8c000062e1c000232e34010000002a1c45780203480020009001c00c9118015801c5001518695391860000767c60e0040c8c68408151a480001a00019640080d320001e2a4000f5ec870d683800032006182a3c00f00f4ab61c4882e38989902600a8070940001c3400e22708001e3119a363061e1e68010008c80d00ac693180000d1e6000d003079a203801e180001178509121a3c80f22308303ab800e006470000680121a38000183cc0c345c611000190d1800a13263c70c1c6400c383800d30397004634c807430db23e5c82b2848000004c0000054d93460080020340002200011003470c003c0132a31a8c00540003c00000003800000348101c9cf8c1a9070000351802a3881200540005c3401374487182a7c6802400813284068e004400e004ca12180000d0034b9000000007200c0f1ca131f1c651001c009140054f8c184148e2a409954a48e1e649c0004c4000e1a008902850610007c68c4600a8d1c695181a3c00e8230a191a7c88d20ac00d3e44000284c0001e0078d1e38693004cc0e5200b9d003890e543068f506400f180000e005c0241c3860f1efd88c3102091003002e0030a000001500204480022346007e015192635e0c00451001e60000303cd9418bc0151c014937c800002a34780180070028557b4004000c000000018498801c4c8000000015245081f2040ea67c015223e74612320060018008951e00700344460c380089368d1e001c3468000308007c0068f005d8801c3c780003060e004078c0031a350040600000001464006003a3800d186471f22a4c8f22a400e00000004c4400000346004800a8074506ba0040a0c284001200307ae1a007805cd46912074a9000f46901e3090e2278d800031380185488c760098f2a4c00c00e061f000063a003c90018308003c9463c00448001a300141c0089a1e000002a011802e60910247070d00348151ec1b001c70f8c220079268000001e44980203891c245ca8c263c6101c0140c2e0149e000001f000001b1855e0000006113e00b8c186949e1801310484000d0034e8f567000e464190052407800070827003000f36408912000f141c7090e1800a001e48aba1c00e8034500137a40a802000a0d183070c0000d93200070d1c64c0c003c913004c63f6a6c6181e00a1b240080d1a34f0f1c5498e2a000001a00aa84644700703cf1b1a34911005cd1a0045292004ca001a0069024900100038a0c00306171c64da34e3402700a89157e4ca1500008002430c91185001e00348101a5c00c004860046000000049712280198e1a50f803c7c6975c008001c31d95000089f1c5510020646001c38694000069424348002e30c0022506b11e0068000340100090d1f1845592266471e00606be3c740005a00b80003800018c4700343470036300252041a9c0040790003c60d3a00015460071b1800800183871f207800e2a50000000003f760180c007110000006a01cecc0f000090f1c3860c0000d9f00b4031004068c34cc8313e50020603080022440392e80818007c01e269c6a91e3d9801830d000000000203489500006801e54c00489002500008002e00a142438c150044780243ce0c00309006c00898207088e26380002239325000000e56bc68d003c013006483f56380363eccda80068e00246070c1a48880203c00000cc70e225c8001a4c8002034813203c700720138c00000221ef068d7c4cd0e2a509a41c60d921a38d0e324001f00408801800c001a400152401118004002b544001074308931c480104a00f15320061d1e307a40030a8f283088e00d060c00300000040b80007cf8d0075390000070c0048800240098d307870c00b400e1e4c8151c34011504070c1e3d980704889a1ea4600004069400f4fae2400e9b183800c1c406bf1c349b6183000e1c40b801e6000d1e380100000000007060e00a078d203208e0050f0d1a64e00403401100009001cc098e1a307952a38010223ca94008931d006801c003860e18340151a786001e8080000d000022a060d1e50780007001a4a0001700d0722804c0116a687002000815004c600007c0120050610000002f000080c2001700286481a3c31510203464100014111c906901e4880e1c3c0001e34d1e28309a52e540181c61e803400680000000f00bc99524f80113e0001c1a506283eb4014184c90d2894600007df0f303478046380231840b911c407941e4898020000001a3069100b8a8c200090018300002854f8c24007804430aa61c54c8f2e410001a3c7802a308001a3c0002b04a8c1e38c0000000001a006101e509bf00000150030aa91c3060f1e3800e68f0820180070d340000f389d99566614801c51f80343060d3800a90308088d0000700283478d3a3c8803c3c790000001550346001a5d2804a498002e4070c2abc0122240c000041d0d22c4f132845d80223c68c000001b18486993e00a0f76500003ab870e823c78e20000171c3d4003838ab44a44000183860e2e00b8c1c80a0c1a3da140000815183801018a56992801e8c7c0078e200101032400000030994180090e1a710343e00980004c73b1c7c600523558d220068e2800e901a308301c707257c00c8c7c30715284c0157a48c135454a8c004400000409111e3c0001a00700000060c343110d1a0060022008b52400a8e200111c3a38f401af52184a007003454f0d46000111a008803400614004c70d00000003c00fa3203c78e4a60c0d1e6c0101a008104e38f1000006341c3cb9c006461f32c000f1a40000263c0151e3c88f00380000000c8f463080c22a400d2aa8a8d6001a91283400e1838e20004878d1e4dd00005c8911a3870f7238a982200a80224470000f0000005068c2ed8023000069500893001a3ca0e24300003e30d0d0044000286069f0000915324888c184402a00006231e0073918400121e3461c003801800306250034a8c004401a307060d1c48d321800f80246400c440060d4e00a9400607173234b8c003cc8c0000600005000c384001f28009201a34013708cf8c189088d26380101c40f801840715004889100006b82af520e2800a8c6431c0d384c0122200014203401000388191e90b8038013100054600204cc0f1c68a8d00007b1000001a003c61f004c7273a6460e1ce8011284060d2830780203401120307801e000143e6c00c0068a801a3400c2800c007e00611007401f1e348231c4080e30646116245aaa6468d8c20c0000003cf00483061e1c3cb9f1c008b8220073d189469c0000013200060c383478d2e6489400c88144a380242680a8f004c010004862f2eb400000a8712180000d244c738185078020006950030824180068c0030f942a4d000440060000e401a220083020007930034b9d2200000000000c1a018a41c4940d1c440300048691266c015260089b1a4801540b47294080610003402b189490000b878d2a3cd000034c291a50800000061e003200056540000000013183099044946902800a00183c680469c0001c48f0e00b46930100f982aa000d3e00692740060e4e0000c000068c1800011185468d00546ba383c6201e406af005c00f0001900543ca8e240060f1e0070d00fc7000038bb04c0070c1c00c3426ec800006070c2634880247cca33201c0c1c30a805c30a0c00000001e00d151e3c00e200060c010002452448112a007800030aa67c65012003400d20a08b13834931003878e20448bf7848680280159b00348950070990003061218451913c0099540f0e1a1e000004a347a47a888104a486801c3c8001c9c79a3830a1f00c8c80003cd9120449802644693004588c1cc86001c000191838010280188018e07ba74006001c30e12265c9004c3c88d4664a0d0060c9a0000d8f1e3082834000103c4871c00300101a407802054b972a68c915c546002400c1e2830000006c000003900040007805e306191c3061e1e40e10260070f1e000005039280184d592320189228e1d1b003898c1e7ca0c00351002400000187d5802834699200070c00bc6a91a00cb11e0080c0040f000034924004001422a07004e548151e00d9900007291e6878c3e7d68d004d793267873c3c0060066e4600006401b1a30f0d004060f3e008006200c00000000f2400000006c0333e3871e20509191a3000d6a006002630000000061900552970031195003c698000150c1e0061400487001a0090c0000793200190f1c38a803a3988c1800600483c7007a017001a3c79122406807c5ce152a7880e1a78000000070e2601b0d1e00000003c80e004089d20017801800a1f7e0003976347001a3801d004078c1e000140000d0c01006281a34c803e0060d3400a8e1c00800000070d00c400c0050e9b1844d1a304898c263c01100300001c3000c523c810325c60c00d0c801e9480c0030e0c1c5080000000285e0089224400151830898184860f7a30012183461018306002e34b8f0034795187888038600134c0000d1e5dd1424a080e463600f1a40c9000549801e40a0f184d3133038680180000018b880f00b4000203080f0034010004d1b318406001e0001a30649901a6401b260001300f928c6600a8c0000c8c4a60c1c4e44c8d000001d00000001e0000c003208e363800f003061c00a40002a000255c007001a760100000019000000c287890f46d0792220178c780070c7e540281c7400c26008191e38900183478000606001a3c880200001f4e40015000090c0044025506470d004068c1a30d221a540003e5400d484000d00bc01230000001a30caf0038a17006800c20306111ef08231a0060f525000c1e0001318009001c78027244c68e1a5079c00540003a349804a000005e746153e3c01c26500004c50d80324000018000150064d0e1a911b5007c71d1a0000d1ae861f2080c0c20009801a409001a00880200000d323870e2034c001e3800c407800024bc6000034a803a4c0000000010003c9002a48800003800f003468c264190000e4a95003878e24f471b003078d205608f247001128a09222000c8d26000001800029563460f1e3c6171800000003000c180090e30c480d3ead89100007981e3d4407670713180068e003c70d660060f003c79132009151c3d300243c015188151144507002a006aa1a008102474600003401c004401a003400d3e54c802038cb1344c891400060e443c60026f460d000071f289c880183c7951a3c628208c830203800000308000054000180139a22607002831010000098d004069122400001c00d0000380131c60000283c01b1c9c90028440321a551000000a80224000d5a740120038c1c2a000004ccc60e20600121e00017400190c1800c0e7c3592e324468c18e18002844e001894a8f0048900004888f00000001a0001e1e6400c244580d1a64a153a013b128506006650000003890e000000d00bc015000000f3e000173634680000000d1e00e9e1a647153c647916430a80185478e203c7931a3ca8024888001e00d0d007000d4c407802a30c0f3a8081a36647803200690403c6801e440001e546152250000245401b003c88034347801a00b9118d478e1a34a803c94a8c2454c28003401c1ca939f380060f003862e203c7181c38a911800690460080c1a00c0d1a5c90f3c54a8d24fc7001e00a9b384168d000070d0030000520092a1abd49d0070a0f1c0000e22548ab1a000330045cb8003c6af24008907048a293e00f101834e10303c6003631193304471900d000c2201880003c6803a94000220000e6835f172400012626c0151c0060020446001a00a8d300000e007c000468cc151e300170000024248c00c006c9991861b0d1ec590c1a3c9184600d9e200078e24e8880226468c1c4910c1850a97004000d2ecc000285400020fc98e1e653122a680001c5c012365120f18540151cac8a31c30e951a7468c003001228c40181c000141c64a151a3000d1c640202031915324c00c2830a1b467000e363ca8c0038018763c00d007000c0068680204c98c647400d00007121cd869138400001860d900030d004eac00018392930050a8c1e54020740068c304091036380183a606944c4060000300002a7df15704480c005c79a1830c0d1a4c011267869f1c00c802200014185072920000141e5c7110038d1220540100002080323400d30487b0003800d28511005000d000001c8f30340000030800760000c24614191a48a971c3870d20f0017203c6130030793000084000314002000015000060f000000c1e3498d4438b8f82440103a006b61800a3e4c6c010004118f2ec4f00003c619003081a2a547190034a3a2a0060e1a008001c3208d1a000131a7c7800038714005c00c1cfc7006c808903e4c78c36348000090000383861244f483d00bd3be1e40a801e70025008000000d87933a38a001e3ca233200c00000068c1a5c0172a40980004c025403001228f4795003000d1c0073932c4ac02034717004c6aa00c4a913a3c79a00348282a6400c18907801c307802800a8030008131a3c6121e30631720068d44700105a00798269868024388003e546ad1c01a3b203001d2a4478d1c40a8c00accc13b04000206460f18020904c00710000068c18f2017184860c3c349001a30a1b2040f1a180069a7100780000070c244118c606c88c007c631003c8122a3d9a566a87951e3000c2000d9400000001e3c7002840000280070d18bcc0e224d2141c511156a3103f54008001e3a0a72a00019507c78f2a01100004c795003400d0050e992400011206c70c000000024000005ee08803e4069e004800d28788001e44691000078000947941c309a63044d0c1a6c7100000a80203879b000000038a8615823460e22347a8200060c28000101e40f0d4e31591003510f005571b1a508ab1a406000054620328078d1cc1298183c9801a3ca9700400001ca1418365498026007b11e0079a00a47902040e12340068e243491c0000780200002022349802200ba91a6802220640004c4c780344401230989a2560138c224cf35004400e1e340003a3cf801e386801c00c9d1800e8036008922a0121c2e0078d1e00000009c0261c312a3004460082a1c801c00015183800e183471700d400000b923a003801f0038a8e308c60018948105238a000040019180001e8030c0d323868f1800b9e000000c5e3060e1c0063b1c0069e3a4488f260070020008b2204de8c183870e00700001e4400d003400f1a6c00c8034a00000000000359353834b803c6090f204ca26003000026017800000dab56008230054e1400d171446006332434000003070e3044b937a34e804800780360003c006080000409a51a6888e005068c183178c7600d242ed180c00000001a70f9b18380002048617004c60c009c88d324dd0c1a38f8c203403b1aa0780000081b006000c1a489805a38c0c1e44c3d1a3001b18347971860e1518446183244900007c60d3a34791263401e00cc000007c7c10030826344801b005c012003d5a41c4460c005c0153e30d8e2248811280071420a001730389191a400000034f0e4030f18000100f2040a0d2400bb300bc93e3638680784000f0048c8c0040b80007800d1e44c145ebc0005c00f0d62007112038000260068c26009141860b902070a800078ab400700000040d0e526468018c15155230000263060d0040815244c000183c88e1aa401c003491472000191c407001c6138d64a08801c6061320740001a508926c78c80246c80d6a54880203898000346801e0068e0038000483800e004c61f5c014344e44726644c790203c0001e786941c48712004c98018649002454f8000311251a00c8e2080795207c7100048d80005101d3ebc01b18a49801c3001d006861120008001c387001e6860d0048a000000826270460026600002ae000f003400018447802094615005400c5638a14000001f7c74611200080e524590c4000cbd000000e2a4949e005199162000144aac8361a3c63c003ca802454880003400c00006934c010007000694203400f1c50a0c1854a0c1c38780000001522407922000a8d186801232bc0111864a00705088e2a546114a347141c3c6922000f0c52340003680614007893020006953200615223060f18300003a300236ab882e1a3880000007004000e0f1a8002318548134038a1300f4a0d3e3c7002a006800075c0c52307954a01f001a0098c1a54b9a4860010183080e0001d002a00b8e18e0e11363970c0000711204a011203861f00008923e01211003c00c0040000006001920009802644780007c02000512800030800260118c3200780200070000446172a7400c4c00f0d0030000224800c003d98d3c7c6113c4c7a33440619003c80e6a3ca10003000c1e38000004939918546a2248860c1801ea34000a00188c00d1c3098d400060022314901e380000000d9420e461f2834b8e387090018306327c540174840dae24000001af8f950044d000000a8d1c000001864a1100006800030000225c01036300131d00d007e386000080612185469000452002200015266dd92303462918007191844d00283000f246090c32386ae2600b91343c6904a686002200010000060f000000c1a4880f2640d931c70700183000026f06132a34680185c010183c80026380003a386904600a0e2e480134a00e001e5110000786400038025000081834008003a00e1b365070d600083b4494e0d2400b9200009902030f8f1c0069818a09003c686aa1c60014000001c18408801c3800f006400036012002801d920038a9d80414930000a00340000e188c01738bc7125cc4a11264098e2a000270000011187c0331a70a951c6ca8d1a00a8e0000000003079918013801a7580f1e00e901834b8c00006951cc4e8d60406004e313004c648111870a27004da942a0060c0044aa2000190d5e01f122048e0e18300001e0003a4e007804e3c00c5640d0c340002220552291a400121e000380054f006a40a8f003468e0054790524800c00686144c80610006468d2e006004c4470c004cd0c0040aa41a0000d003000c6ab86b5000068f24492802044600323400d18019805a34a8f344c89f205001c2e380350044000180098e1a30010000001700380151a0060028e468c226800c003ca0d004c8a44668f930030b9422380155645e1c1a4868d7802000206c0111e30880009121100407906800a911800d23006068f1a306803c0089018bc0000000e9368009937638000343cda45c38ac04e480001c3460c20407bf00387a63a00c0c444ccb832680190000c10003460f1c3888c604c8002238c0018006222074cb94e48f123e3400d0000b971830019004c88000380110064e350054034003800d0000791524869500b890c24e0a00220072a18007b62068000003801400307b6240140f003400f3e00617647400f26407982040613184401700646130048b8f200000f240081a00d9a184e0098c200003d1900b9f003498e786c00f2a5098034417991854d38183c0145600a0d0035891444870d1eac000003c700683480f004490c22000001e02080203860c004481200000001c3ca353430c9136a003d2eb8e8d1e40700004ca182a00722004c9992a553331800f00004860c2048011725088000406901e34a801830ebc0035715004060e006100000540344c3c00d2a5400f1a600124630880000068000449801e54a8c00008951a340131e0091372911003e0090c283910c18006200034a181a61e0d0000892240080c74406992838a80008100c1c009112238d113841a100030d2f00680182a4c00e246cc8e000080e647cc8c20b4d8d1a6473f3e9860032409152a00700383c615000001d183c019780000d2800a191c00e11003079028700113050024207d40c1a4c60c180130e1a30980204403f203530d1c409801e0060f0038c8c1c70697000098e1a0068c3000b802e50d9000c880c3800a0e00007410030000007980c1c646007e30c802831cc100b4014185c0292a546914e3881f1ec4f8d62380132a00a141c792002a00033344e0903a4470c48c40184ea4f0000000004c007940038a8d1a00000003c8805a6078c7400f0c36300001c3cc8d004472000e8a0c187c7001a94d130044c0020f40001e5c62e1ca489f206800d009462e0050610003880c1e00d201a3460f1a307942a8ca0e2a4070d0038013365401c243c98f1e39c200040e80324c699003060f2e006c02a00880543800e3401029003069138386001e34f803200f9a2201199000070e264400f006481c005d68e0050000184091e20300001c30c902a3c60c18d490c003000d1a7401d3e38c95003c0125230a0028f80273634000320071b1a6c6170035215000081e323400c3a4882600006111a006b1220070034406bb46a131140507806a30014003868e18c461a00389150001800207c01418b4a0034300003434a9d003c80e00940110089d8e1e340003a007902a3de8000614801e38910009100f004c90f1800a0f3478d8000c8c1e4a506120031800265460f00307940030d9700400002031d00209060d004460c263c8801c600151c4c01f2200015208060d2600600243d1801a38012703ce8c483c03e3640011204c80d1864812180000f1e4c795303ce0d2afcc8d0000d0c3200010183880f203001400bc6912644a9522cde141e6c0001c3158d1d007921800fbe00609a80034980203880e1cf4697204c0174a80e00184cf801c3ca1300bc7003a308001a38c8000650101800012440121d006400c1c9ca8c52906a74c000301835780205001e003c000344000c203c0220080000000078c22386100000f0d1e54e0f1e7ca11763cd0f0048780663000c004499b1a4569d008c00c24380000000e001c749292a500004ad8a901a55900007c80f000068e000080018d80001c00a1218007182e30a13183068c004871d38f868f00006805ef00192400712003120c180090c6a007801e35e000030a25203c0002a3861552011921e98000007c00c2a01c15203000f5ccc700303c80024987a518e80291a54c00183980f28008001e41d14203080f744c02800b478f523870e243c00c203dc8d1840c232a00c104c0001c5e0001f2e00b8000000232ac0c801a387122a4088f3a65c80280060d00a80002ac46002a00615285000d266c71e2054a00203c90d2850ca01e3170d00406101a00691003c8363054799206df8f303060e1a4001c247c60d0040d18344138f180000d3000000005480d2800a0f466c0007a4c01a20506801e4470c00307bd8234a802040e1000788000078000000000028380002a4871022e1290540069f1c44025763100c00807002e506101e4061238340111c457a7287ca9f260000c2e006801e38ca42a480003600819180000d0040700000000d186c00d003000c2200024223cf953250800005c60d34007121e806ba1c4c68f00400260000698183060e003c980220000e1ed862824b88142800013005d199264000d1800c803a006921800880285000e80688002000912184cc951a008801e4000c283c91e208090000480122251f99008120d74007002455c001800900000068c2a3860c460060f6c7080000900006a8000000a00003600a9d1831536184401f2800a00183dd15003860d224868c000001d187173100406284e40f903c00a8c520001300acd1000400001a487901c00a9a1834a007c0000c18fc60d3e54ab41c011902a4483c403400c30006801a7079530a80120000010227c691343069200386902a5000e2e346351864693227c8002a00d0f243c700323000c1ef400d284078f56017801a00000180002322480122238800204878c2200014000060c404002922f400c000001c1a60c151c3c00020cca8c447098d1c3548038340141e3478f1e5480000014800074a00780079b000001320448267a352183470000185400f003c0101e3078000480241a3190c4a38995188061a00386921e000001c3c8b500548121a5472050006801e0111d1a50c0c00340143060011265091400000130040ab062647a60030627243da8018388122200780006061e265c00e3e7c9103e0152a1c3801c183c000627c0003e0088c380070e184882a187000028448156a64792009c6126c5400f00c400c1801380003478e1a35e8f00f4d8c3e01980003060c0055b001a006800000829009800c003978e00a0e0c20007a41a000001a38700008c80e003060c005060e1a00f19229cb801e00813260000d1a3400000e1195000073c248c780203c6901a312805200012400002d000061e003000024a0e8c22440330090c9c0068022463402a000090000006a9004ca801e40040344ca8d1c9080c0064a00004461000540002a448103c8080c1c315910069180003471556fc60f1e0000c7430600284d58d2e00b8c20540103e006120035995223932f36c48141a70800000002d00500000038800284888c1839200007100d0030615000003c340060c1a60e0d1e7dd801830992243468d180091000300002a647ad1ac870d00340171e008003878a802034880000068c18f088e2e0189f2ed4a003a48600243090d3830a0e1c00780200000e003878e387002f28cca9d3e389c00040d111e30c241c446155a308803e0098000506171e014806201a1d1e34780225478e1e6c7801a5091100391000098918185e0801e00c80207609224353807850600803088026000003864a354c48a80203111028fc02d18340000035c8e740001d2e3cc92005091424014180034a0024ec00f004000e0055011007c00d004480000000132a00e8c5a388802a38cb31a0000e00407912030700187461a18340303230600247088c24300173e406003200c00365c00d2894631003802224007143040790180091522000002a54000003000000700130030780780118d18a400d1834a0018006921e006805600800003888d003c8194400a8e28f4d8e18000001a5480d00309a77c9c690284400e320070e0044a0e00012007e5401b0030614006479332f061c1a30b80003888e600003a2a407ab2e41427003c00e00006951e946951e4000d00309110000000007d00018017901904d80203600c247c9170034d1100ad9803c7060e006469f225070c006069b70e0d00004c60c224860e18347a622408273e387b20000000223000e6c00c0d004800d246401f20000111a307147634f24003469c3000000260060d1e31c0c184470c184c8804a346291854f3622306111a00a3d5050c801a9881e0000895284480038689b9544c80f000001a1a3061334000112e4d891000091b30d4eaf1800000004880c000000d005400000391a9184001024500130060e10184000e24346af2a7800c785068c3ec06121830d18005460f004c90018308910034a111e012981ccc000560070d009c6301ef4a8c1801810385c000004800c227c90c180000d54f0798483550d2504c1e7c81c80484070c244c6950030031189c70062392913e7169f00014a5183869d000151518e0c8000300000034f9c50457804400014200198c4400e0000500261e30e8d007d98022a401700508171e3068c223800e2238e11600062e1c0069318d0691283468c183400c003c00f18346101e320910050839005003b183c00f2a6862a2e0069c1c0000d3000a0c003921d004530e403800c28648110040fa34838a941838e80664400026b490d1e3158c004c0131cc10105e017803430825225598d0038600003480d2260d8f2838600183003218300190001f9e3a0000018a53923c40a003a00019400060e20340007a00980203000f005400038e468f00340111ca4f9f2800a155250a8000000111e50a15003860f2630624403c822007098c18ac61152346912870c0f327001150300001a00812187079f204c6ba28449924c88020180061d00cca90184068c5c00780263870c20b47b200486152044e0f1a3878d009861c0039b0f5a7478d0038617005401326a0e1f3240a90183860d644090f2280792005491024007102600e18003c0001cfc9002a3c01300386152838000203060c184000c0034010180178c2a34a80386c000227c8003e3c99218d0e1018480261a38a970000fbc2e947001c3c7104830000184878c183000c185c70d0038a142630c00003998c204001400449111e30a802634a0e4800d003000018003c7901e00d15300098c18549912a50610303400f183000c1c489000054a00005c0102eac00c2800cad263c6001a3800c1834013320000d003888076011931e40d8d2e60a30440070e003000c200061f2454a13003d3803e5460e22c40004e5401300c00112634a91620089400440003e3c60f1c8c000226c70c1a4000046007271c01824260068018ad20c1a8120e343c80c7c6400e260003c603498e2874ca92a406952634a007e00c901a90a8c0000715205080f2600d0c3030da400612902000600445460d0001c800048020180000f2a607003acc6aa00b80003e00c0f1834e8f32f8d0c2040ca536007920000f8000353801a5000c260098c3400612323880c1c5478d6c007b4264401c20300001c6c70c263861b183072936446932a5079c34540007c0069b280090c003c00c1a34900247c7901c0078000340004600980403930e24d061070808912638c001ea081d2e0070c3454e8e18009935a41e002a01480266cd8030d08a8000000000746273e0069a1a4078e3e4d0111e692101ed8015264079018448a738bc0292a0070d000068d004081030348ba24f07111c54893324c68c004c013003179020000220038000003900c1c6880c187c780384491b2060895225c82a380060000340133a4071b0000d802044f801c3401b287462718509904aa9f0c1c38a1e54009940038ea9244000e1a5461428a460c000000e0000780005580040cc79100348002e5001220a881c26409992a4860f0040c121e00a0d223c00d20a000d1a01033440070f000060e00c483b1a0080c184c011000000d72006111c3c60e000001418316925a64d0f2200e22283800e227c68f82495171acc7900000010320078d000001d743518c009870e00d4a0e48880002438d201c3d18c005c69100006802840000344480020548801a3800d1c7cb8c1a8001720d8000000000f78c40142a0072f269001f0000f00000070026500352a7470d2670ba000653aa005469d203cc143a00718367c78018406a01c648932600615223d5103a4402376807112830b80360000c5e3480f1c00015246090000406112ed4d000000e0c440128c183094000009134ac510d1a6489118353144a94f2700400101a3888d00506002a540005638011003098d224468000009953244c1338fcd00460078c203c03400f098c204d00d246880e00bcc1200009801e659177c00611000061200000382a48800180080c00b801020a069c1c60aa71a7080d004c0114505a0c464c78d283170c00d801b0000f0f324898f323c0144e34023443520d1e00900007530f00000241838a8d4001a0000346201a5400018016922450c8e6470a9120c5f002a3dc132200c8e2a006111e0078020b87800000000006cb8d5ce0e1f003800c1a006b646006901c4ca8f3c3c7903e5c70c5c00f0d00546002e00036360001720ec6110074611283899b18440271ea40151a54c1e600001000007801878e8020508002e3c7a9005159018480001c0001020300001c447801a00d9f1ae872400006001c3801f183c03830006001851980270481a007898f763c6000034d1428480150034a8c00006003c38c120000023003478d7c30b803244680180189b003121538006271c3490018547801c34b90240000018406a40030010003c60f1845f802e4cf802238a1a483001a000004118307005e0001a205c027320000032b4a0e0000a0c004c61500540001a0168000006807800011000082600bc99d2800000008c69200ad20e343c60e000071100006800000b8d320070e700068e184461c184078050353801a000001a388241c006000000010240071956006184e48b912a007807e00711003c00c2200b80003098e7800e91463090f183060f1a4488c000000c000060e0001980360000022407150034c9100359a92030612464c62500000123c3c780284c00000a401c243468d206ca921800a1a1c30a0c00b8a8e7c3003320006b01e7c6002488aa3000000f3e4a0140000011283401b000078018509141e0000c36608261a3c00e003800c1c0000d1e009172000811183ca1f1c3870c00680101800012009081f006800c005180f224d8802840c94007c995303080c2a44880003518e1a4880c300003e000088d46a4f2d18647151e30000003061c6200600003c00c0040980323c612724002520409b6000070022446112448e902044d910049e801a380120071313006c6142e4888000340000000a8c2a00000000078c1e0158c208c68c24300003034c170050680323400022007a33e452b0289c01b469c02f3038c991e0000e1c0000000009b83000010628c00020400102a4003a1a407171800000248c00e000000c1c54823000062718558101cc800e1c400000000e000060a8000000000030880344c0141c509904a3069f00c8000283068f1e00000000001f18300261a34880000001278000242a9000e1a38020364c69a18c88131e00d2d1e6c0001e0000e1c7c70018007006030ba55c00617385de0c2848792240150000f878018007001ecc8171e4080e004c710443801d003080c0064c9a0000780243868e1e3cd8c1800a9900940007c94693307070020540261a6c61420988001e6c00d224128f00a0a8d000061700500002270a9b000080c2634c8d1a3890c3c7cab4000001f00a40001c348005c007001c4c01400f468e66449801840a0d1a00695003dc803e45c1b48606261834000004471c407460d4e0061d1a006911a4990c183cd002830a8f203c01300f9236009cc10003060d2654a102a306b41e54000188948f000000f1800a104a340003800000209921e006080000c860020306bc00386113a41a0d003081a00380002a00018264403200008101a3cbbb5e54010003801d1c507af0000a00224d29300e8695260000c1a0001122692801e00d3b1a3082f1a54c0d624488d560000d3e3d78d3234c94007c68070000002001e8d1c41e00223191e1a4c8000000680323880044407002a31e001a0000c00f89111a3c010323c780183c6003e000127e40027006c015000068044010001e60d0c1e646807e3c80f4e3801120406001e6490c320000f1a70894184460024446802800c8000300001e35f912a4d9001e34a80008803a285000e18000144a507800038018264080c183068074fc6a31864a80260121136680001e546be1aa87bc220099300006923200a8c263540e22006152800d00000088d00386c17e5060c007c800320000f2ac4619183129e1e346121e3480e3c000111800013266400028549801e3cc004064000009088018540132ac158e2a7c7902a7870d56a088c2444000240000e3a00c8c1e306ab2050a0d000000f2000699005079f2400f80187403826007133a00a101c547953c30600263c9003ec878c00000000001a0e184c8001e547807851a0000647800039e8f224800d003c01322306a41c008b81838a8e2e3088e4ea0d1e005460d1c54d003600700003c00d2464e8d2a48e152a0070c00387991800812523c010008869b247000d1c0000c1800ba91c00a20183cd190038818000062030a46000034800003cd242864000003003d184881a1c4c90018006953e3078f3aa460d183c9803e9400c324860d00006141834f951a5d0364c000003e40f80685cb8d200002b20007004ea079e68380242200a0c1a4c0241a0000e1a7ca221c4001730000004c4801300807000061e901a7c99e1a7870f003073f003082b00340121a50000246800c004969718f46231c00f00187400c284400c1ce002f183000000000007c00817003078f0000d8018449a0520180e6044629204d1992a88014003498d3e48000300181a0030700006880f1e5558c1c68611244c9003a0060d004c01c265c00c28f149c00f080e0040010185c000208118f267c0000039926240080d26ac68074fc62928a80144848c14383c80c1800000003400c18007003e00f80006c6923230c9a205c92330540002a0000000011901835880000003f1a940001830a111834ab2184948e1a3801d3439728000000d1e006941cf9cae1c3c800280001500440132240013004888d18c468e3640a133c486222e98bbc1cf46150030bad224cfa42a00a001800690003800d1c7069b30000101848f1d0000000005401230007000000780005080f00606a93879b2600792121abc01a00fd3b00034e9f0030a9d34c8020286000e2a0060c00347801ac88901e4c78e340073b1a00b801a7c79f3c689801c44b805a00a9a20000002400a9536006952e540001e7c71100008153e388b41a0100c205c6931a4400020640124e0060c4600017003099000fc70e003479720480331c688a91a306111cc4794260068000407802054a1b2a38610006548000306100034000785120d4cb870f003119c2a8000000440243e408900071e955cbc00e64006a90094f8e1c007801c319101a4ca80004e08e188869300359000034f13188068e287d58e2aa4ea01a0000c005400000d0980203460d0040e801c308951ca870040000182454a8c1854b802450700543c00c0050711443c90032007904c0070d244d1800034619183910c0034690009861d000080d1a309176001100328c60f004c01f307c000243c78020540001a00600200090f1a006002a3400e003cd8020c080000d4aad004061518719803e00990183183f1801cb418a4600264091c1831f9a2e3890c2e0088e2a30d911a64612184c0006299e0d184c88f00747100000714000069a2644a0c3a00d00185001f005401178009144e30032003da801c3870d003080d3238e0c000071500389002ac490f1a3870f300000f443070000514132a3400f32ac00d24000004e00997386460000c49986c30f8000012002434fb6684c6001c3402a2650a001e008941c709001c000003050a1b3e0098c1a40a2f1a307101e3ce0c2030880009cc323c3479c684cabf005c6801a3003d620001d22400151e7c88d566068024a460f2000000264c00c4a3061100400121844010223c00c2249c1522e8000000002700409244c30680000001f28307001874600520000c18cc000000120e1a34700005c0110030c9e3e00f00204cc0d20008000001f0000440002844600364860c326c0004a00ab5523868e3e3068c004900000c88b8260080c003868e006c01c184c0111e3cd0d000198d180068c36bc00e00548001a5461b3430d9c4630a8e3e40a001e4468000ac88018013310000612003098020607002048a0e18348001c5089a22008a500015101e3911b186801150e8000289c600189090c2e3c89f003100d1a4470c6a3400f180070030c400062546001ec4611006801a184c9a4000070d203400018006971c38a80443c9801c800151c0070c2e00019207c0000054c8d00480001c34000183cd001ca4c0c20688b952306140000000007800e1c78629489869b46491121c348a2004400000387803000825244003e005078e2e300000030000283ca9f1c00b80004800d1830010004802d1ec0b8c3e9ca80544c00c2238600000060e003c7331838012187c6804e4801524906a51e00693244800000009bc1848880180099d2a38eb11a00a9318354a7000060e1e40980004003a1830a80000061900bc0001a5000000000291e6c01f00c08145c6870c28006002470a9f32380151a45d002800000003002e1a0000d467090d28006a726449001a408912e308101a300001c8cf9046446354e987921a011911e4129c2048923203471200007001a9800e2e0060e1a35fa3783068f525468f1e380006800a91283caa000007170050fa218a0c8f24006001e3400c2034694004089f1c3d01300008001c380410000a8f6a68b911e6801d003069f20b861f1a88a171c34712183400c687cc801800a002e8c02636519801a307800040d8d183860f0050815403478e2248f00803460c643479020007001a0061000346191cac68c1e006be1c4060f3c01a0c3800aa73c0001520006904000000826c00018015800048013003589e1e008173a386800044000005400c200082b2a40a001e3918d64307391e000001880f0f0000000003890c449c88c404068028000261c4088c243c0173800d9400489801a300140030f0c2440d8c0000a94004401d4c34000665460c0048a8c243c015303001074349931e0060000e060f2000719003868c000001b004000e607400028348912000e802a0069020007171800f8c000069f003800f2265f0c4600a8c00800101e3171d363868018386006200700009400d220081c707c68f2240010007060f286871100340141800713185c980200003e303ca90283000f2641019223c88f1a0070e3664010000072346000341abca9b68306387ce800d0000e8e1c4c6804854000207100c1c3c7141c00a903034980323c00c004148d1a00b952800629183478d1c0070e00455000050723004000c0000c153c30c0018000101a4870e0044d0c005470c1a40697000078c0000a0d1801e951c807bc24017931c0069218400260038011007000c00311001a3400f0031a0d7a0080d007000d7801f0018006153e3870c1c753a300000001c400321e4490e1c0130c289878f4a380121ad4a93003460e2aa4bb6203c78d783481f2854012683901b307c70e203069f005c91e525c90c003090e007cd0d3234000323c9332864f801c0002500009913c0003c18d86911e414804800791200079c2a3c980006d300446c0101a01d0f20406803a320802a00f11003800f004540c1850f80260002252fc62a200000c005140d1c4078036348802801b2e000070000300125ae40185069b36460000f204000e2a4c68d00b4000004090c1c4080f38cc71d003898c3448600003c00c187460f524ca9900394802a407804a3400e1a68600220180f3e3868e0000797244070d2038b801a3002600307111801397640081828009901e548987674013240000c32019001e3c04020300103600c0c1a600230054014005461b00e060d00007103801c2b6430e101e3ca10204c68d4a5c014460070f0000a0d223c60f00d868d1e500006a0001d005480c0000600183078e3090f001a3c01d1a00c80009898046008003400700223c80e226801100000131a300111e4d180007cb9024d869f3eb801c2600000003468e72007141e319104c4479900020922038029287c00034307181c00b801ac888c2050813008cd0d004879f2200011183470054308931ac87193e007003a4481a726c68024007800040e19184ca9018e0f9524649202001390006869a2e5d000183ce8c183c6913a88f0c008c0144c31d8e38007910048631003cd341e3401a30307b13a6d9120048c10360000e18389102a3400d1a4000d34540000038f252444615005488c60007801e7c035524469b243080e1eac6993040e13603caaa1ad11002400e0018806a52a607a3200078032c478f2044b801a00700385209200800121e00d93003c0121a35800283800022b8cb32238980268ce0036a400e187c70e003170000e078d263069f283098036f8714004401a2a4800e28008131a308001a64e804a0061c0000a0c3e315123e6c90c1c007003680f8e1c4481446c49100040013006470000395802a40012003073d70547a6000000c1e406230030c80283898054c49001a30000208c70f1838d9400320152000019180080e1840a801a4c7130068620006801422006913c540274045c002e649922401212007060f00340001e006a228e998c36e081b5a34d1e007489500000102439d1f0068d92220098c200061518d0c9f0000f981c3402d260069400008a41c0000e00b46200038a001800897010060000306804034d0e1a312144800e1d3c34a8e38000102801700286098d007001a00008aa00000184c540001c008a3003400d1a00700200130f2000d80325400f1a546101800a8f005000f004888d38000134a307003e00990310088e22cc6101c0099200a00191c4c01000340003e007001a4001900008112400000624000018009801848613003c0111a0003e383c81218400131a4c88c2044a240035480008d5001e3c00e00d15802a00880320000d1a3c7802e5000e34000123a3c000625460c1e3800e30800111c54600204460d7600000524d0001a489a33c34f9f303d28c40400101a006001cc070020b80151c40799003469e2000a15243400d1e01e0022357802a34810005069d183000e184c031183068c1ab48192040e1b00008150034d94003868d007c7006a9470d3400000704479b72bca0018007b0006c60000386801c006001e30798004d8176251310003000c4a88f1b1a3cd3018440001a3c014003063f004c68e18a802226006923000800183148f0031819183532a1a31b0000486801e3870e28007950054c12003460c484ca900000e15003c00f1a007001e5c78c4a014801e3ca38000001100752123a44a1900480181e4c62022308be0040010009c7802a6490d1840c8c4c5071f003491c6c0071f3e00815009c00f20c48803e3c68c1a94a00000000f220088d700088c1e4d0101c0001518780005e7c81f1830b8d1e0088e36e89001c38700184000e1a4ca9420008801830f101c4468e2ab462000306297634700229800030c4a12205588e54a921252a1000006800c0050a0c246060e004c03e1e3868c1c40811003068d48000341e78c802a34f801c50a954031194005c01d1e3ca000000f99400060c205c0004ec15262240992189870d1e71480000000c2000fa23e389002640600004068d240068e1c0000000019a25a38840005c71000480250034600003c02d2200e8e0040c901e306920044000223500d200002d000001418fc90000306912650000284c01d1a0141718408971c38795223cd0c52fc0114630c005454680243098018013807200a1f2a300173e007b34400795003001d000001a200148c505ce1022000121a4803c20c801220546001c0070c00f168d2a3918d2a40000244479526e4010000198034009c00030692007c0001a3cc97283490d3201200007800c18607981a354221c3cb8c38bd0000000e003038a0c3400f124a0000f80ec79a5e00f9a1e006800030000283000c0030600004d11932507001a00020323c6103e0000e00e890e1a757004c006001a90023003cc10003860d3838010200061100e8680003570d22400112440034004cf941a30a9434000191c300003e0003d004cf92403cc11000098e1a50a8022387802638fb2183cd00323891d2a40b8d3e34c3f1a006152eec810244898c22cd70c2e3c8001c34d002a0090f18008953e60012226caa964008b300000007e40a102630990208001100a40202a00f8e523400d226c9801800714003878018009002000800200060d1e30010485400d387480d48f0038187c00022480004450e1d20488801a387002034e1f1a0001500ac9b67c400001c00880244490000a4a0024b8015263470d2e600004c3068c187060040008250098c101cd060e184498d18ac68e0000c930030d801a600002200d3d283800c324c61f6c0000d363c00024008151a8000e383c810183868e1e0090d22687952a34695003469036300101e00000503cd8c00908802400610227601c269400c1800890004802800f8ca0003c68f34740121e5d1001e800151844e1522000002048000203401c4e7c00f343401f0050b8c3ab51a700008102a3898028000121e6c60018640222e45100007c038484861430549115401a0c1c60a803a3860d0000d105e4cd003e300002080a151e39880360068c0034780183801a2a0060c2a9479f280001100cc61c1a3cc907e5478000000001a34b92000000c26406101c51898005070e184400d34008800000680004c81d1c7801132a4c00560190000e803300013930000014264c68f680000d3648025204000c22787956038039203158d2080b805044010007401d6440f1818489a2009c70e264900e3298c0026407912a4c000004099f00fca9d4c00d8c003400c18e8f102600e9260409922269d1820386983e387007400a92344479a18bc000700068e003c000263cb911e7c7101e5d50f4c00780003000e1e3d70f1838710283c0001830c95684401418008101a447136448b8e3e64b8d26300113000c8e0034000264c620627461e30506a61a3000c000102a1830992285060c0000610326dc0c2a3460e003c6137c440111e64b8c3c0090d22006000000914006878c280120e7a99590005401818a86ab1801a80300179324000000000a0d00012806644000003000d2e008000070a931e54000465c78018d899526707332248000004168e2a4800c000098e1c0000f2831a9a50008230000f9a1e007932e346802244600004060c180071f0079d18383c81718008001c4078c1e00600008000018007190000800000088d264088078008151e3401d0040f0000009007c407002865892305cc0e220080c3a6c88000380001c7ca9e360078e463189700d4c910000912000068018686000000798300003b2e4000e1c00a91009c939006080d4e5c00e000070f1a340001e3919138014001a3ca1a0040aa90000e10003c02f2e00f3e203068f1a606802054e192439311003ce1f0000a9f2001991183060c1ce0000183400f3a34f91004c90e263c70d0048a0e0000e00204400024900000050980005c70e00d0f122464a8e00a498c223db110078a99184478e1c0000c18700003e454103439b0c4c015801c38c00243000e243088000790001a7060e1890a2318e400c000090f285492d003400d0000e80003c00000340111844d1f007800c1c4cf80000100000417313e7c000000080e000000d183c895004cd1c1a00000003078e1e387002a0000000015995a3488e1a00811180060e3e00d80664ce3b1e00913000000f244c98d0040892204070e200060d360000c82007230030d911830d97
def hBT : ℕ := 0xdb010e6d75500001a10465220281018268751038eec3005a1d89e68000006200dbf2c1190000000854eb4003000010130e472d06013800001a0028282cf000098004014003e00000ac7800408080100408d8a0001a8020d400005744033a1a089a2018b00018c00000d189020813200d4fad020050d016800040001000038002013c020860228006d520100b8f800014600000dab50001600127e99c86000035a456821944c08725150004103825891c020c8c00d0800c1a0402e002100713202c2001a022d18a4004000c838000003b10000127000002b0e0270008245801a005806200032060001d50000311c78000013020d0602880bcd1401040800000c4780011c041000070d2c11c820002bb65c3810008086000c02b027e140d7008002706015959802c025a7548a4a8000048018b61b312001201b800002d0384016de000000400e40008601551aa7adc05b6402d2e002980002f0200281a51aecb88000032d1d0af1a920140014fe884001678040000140065b48000892808540000000048042da8d0014204049e280120000e000d939000004300d9b02266c10f6a015990001880061e880040158200b029c00680202000d2a0001a3600101ad00000002408d80b20c0062c0000048d0205a3082000f780ae260c180008450a060003f12c40004874100520000084b9880a202f341a0015e1044b095e006802f24500bb78e951b641a90600282000c180044c018020800d10952bf0004a35004858600580111e0ab85009dfb25c14300002042400004140002880040c0240000000003ad010090000607c10a144c0000070380000008076a5c85048c10201380d33218001204419486198495aed54c0614f3100c805e4c7c00600400001000fde400a624261098030000000001803017805c2745d860ee540c2209a0200000553a8000000003070c3588000000000200007042979b0010f4a34c45070002f000202780015c05500000000c0800e784e5a4b0c400601540241a00051283c300040140400000124851a0e0e0004f0a20003000ad5200117821e040011214010000c8001a02f03007d63d180922306181a10400102001e180b6000000305a8400100030d1959800981510e1a380aa19900080248000382850040d006a00000000002a0c4c001137800f502c0142e001008b0415b769c30e004c00900000311ab000200d80c1014838100b050402bab99a22e424000218e000c00da2000000210003124405205040002818050156818002b8000a80c488440000015740005e05808ae005801a00000173c18c385d8800c10000000009546180367e01f02004209f46204c3080c600060000506c418700d00030000000883884e0000000000134182148000088f01001c00004d290028614801a08000680002d0824c43000c00020953804e1170b00ed9808e102983660051160801200002800c00a040c0c6d100004aea01400d6b146090490d0004d4f8d000802a00fc0001025204000028100018b00c001931400abb003a880000000000140045401401b001f82bc303a460d0000935d38028d4005b20080002d88030035c80a26c00001442007f221a45c81a80bc000003000039040810802100020200411a410e1100240035a001820000003600118b3600009040000300080003a000001cd01a386b9c005a001ae065400804000002e00302003812612c4008004e0800000f000604380060e8803004080b0417000019200102080d00fca0eb6000381730000180008b02c644610000867a1882d1a0c01d00018821200000ad6000700100200000101300043bb836086000003900006801c00341320083f04302875c2800000095d00400280047801f8a2c7a270002824cd698f06003005a00180000c0090130018a21c00000002000000086b25802ebc1035100000001002d00b8010040600d0310004800000dba002439032001cc18001800a0000078006d600a1580043030800080005d51c8b0201383a21030302292000001226001c0002e0000002004ae00028021e02b80000ce800a0c007000800f5c243832218180003805018880007000002000c402003468768001030028a9b340072d000155800b2b3f60000001e0002eaa3d7004c2c000000af5114000400648583020c49066ac18400684590030d5c00880070e0c09f02009015c1120a04142007090a002821f1b7a0972400000008a8c2000c08202ae0078000d8180460408000000022648d2800b405c0800000b002706180000200400000068b49401010504602a9060d580001225e040000a005818000901570010b8000100032a001030414022003002a12003de002c1430c0002a000c3809c692156a1c808900150001142870011298010c00f1144305000241a3c04d26060018002000030000300766402e4d380201c108006b452510e01900000050600000005000005609418096c80817220103001000034180000f380003e4800000017250cd4001183000000000000002202ae0000b00f85c5a70cf890608019040023900000000002408000010000000240c34059ae31fad001c28000d81066258000009000306000000e167864944031a2e400d000003e08c400008083000000000045c000080402b509c010a090016a22d20806c04003a00003a40080000a874c140002d007ae850d6ce0090f520000000001624b80000000c00000ae000c1ad00489dc00000003002983004d72406244821758036620010000183b5043c02430c69830c0068600000240002180044043500000010b0d25503142491834a800084000065cb0446b800900018c0486c01b500c03b00c43000a001830004104001c02a016c05900100003c0005400041b402d5706900010008d688009780004814009000000032503a80e18000681021a360160000d4007621400000b838a820000000081955c000050544b0036400390a0d20100028890221680ae401821a08600624000200000010002280185c000004da1132b5704bb5c1b900157c9000c21e00000003a01d80002a6000024000000d2000a19a02081068404bc2003414285000010002900160010b007c00000aa9c0a8082af000678000af4400000006800460b8904000000401aadac009053afc1ae06844001214000060cd8000003800035d800024313b606cb6000414f000c0000e702a800a000000bc0009001f800001200b200013000c0d400c4d800064d990e000005c3801b003c0005a003000b7400000100366a91e0a1200d285a029110028da8003804f0058a07140000009660820e016890601883b0169801608f200016080280018496001800a1c8800040000013c4a72e00900002d28301200350281c2c000048c065898000c43cb000168f0600580060001842d800006012000061b1304100000e0010a1a00003374800052000032645c93000c5a70c001b8a2003803a01c00000000078082030cb802d12280015ae4802060970500d5f8e1e0c0004834000320040a001010000045a0844c0056ad81045a3428000ec6008a5c001001978e041690b000000000003251a00d803a1c00010251805a00f065a001323801b16a00010b0410d005a0005204b8e190001a005c1e8b40a0c0000001fc800010803c2cf8314a00041c0c0240e11a03b96c10000100230008529048c08802f272e342c00a00081a1a25245407340460744001003c3807e003830f0c0000085b00007678074853082800000001400a009c03b2219b5d48ac482016000102188009e006d81401948096100000001ce5610006001000300000380c01c9f0040f004144004007025b06a01800240f896218a0306b4100000c80f0e58c00a2048000002db6721d91700001ac020c000015410256100004e0010a5c10d5e6c0c0002a00403701c50012f81110e0c1040001124820410004fc0ae760c0b6015ed45009242f0010c0e086804b0000000000000000300556d584000b340036cec0000000002093800390000a8335c0101600103000040606000140c00080003c10c00103214f448b44000032380c1550064c0e0035c03441c000007538048b8000002090fa2c2e5700083020210012037850000741d2481818250940000055c805e8000038bc000002801104c8100080ef26004418000602802220200243402e0ce401d0aa0e0006d8ba400002a8140c300501424c70f0041920023400500871800f87000078000e00000010a8404d9a0104d0014736ac85006c200621c8004ad102a445801c114405e06100050802d00200000000bc03b120402d00001004d7892600a001004a80802200ade481c1091281180000000000ec000860025900080070014a3b48082a804980050830d805e9218200b8400000438012a00082cd400b6ac49b372980040a00d8801524d79874007000c1800430202000000000f885714012b56a001000802180003d080620c1a40c280801649101100010f424173498382a10c38c821600080000002d00000806c18508360011b4870007009c1000720480820000c0a9020f0ea00279e70703049c38018093822c0000d5c84005087c000b4042130064206bc40280aa0808062600044e01d8000000800058b80482008300106a6ba00404ac6d280ba0000e016ac03b8001804aec00022b0005000008000088a70801280243418800bc3026209b00440068f1148400001dc4948083809e02b81061062500105094a0260348b80005a1403f9f580001a4484500e4f873800180126a780367c300040000538300038a00016167dc01060003100184004800826001800e01440010c00010001c528a20010a001de10a8c420000ec0080178680941820050255042f45680bc00103000800000fc003062c02d2600803bcb968002700251ce403100000850000580624000f5c10033aa01128200018d00601004ea0280300120600000000801600102c1843e02f1706140240004002000a7040000703260ea04001860c00080041400087040002e0686a800e0010a56000000018082360c00e08c68920274787ba00481000000002022820804d00060000200300165abdc160000005bc20300000c001b0003150a0002c0121e800409b000cb4224000c2027a0012fb43802e5c3af039e6400c7e04001008cc8600741c93c0418d00a030400a005186083035ab4724000c03434002010000200066838f0c15a9f00022800d3c0090060c8408149112c0030a00054800600011161000a182481b0014025468c00e4c080310011c00067c00d1c6c30d003c10d1c2c0000001a8a32b90800cd565772900010008f567c0002b00080114200400720001d5c04d80080c000060038a1e0159a06000009602880000403d1818006a2000a508541b60010d570000101000979404b40246202c00381ad0104b00500019e24a204382020000048002020e11a824614088000c208064c0026b443860021a1e0000200685c0000578200029400222240006a4004b00e873901054883e649a91eec01400080216014b212209c305e081805460000b0c40bd1018039a82d216040c795001802d0000b06000af0e6a100310000080aaba2801e8c0002e00903120c982000000a00012de50bcf000000f82256410000086ad00181822000c0b0420049000c10406b80000a0020c1c4a7210c603142810006077400034c82350000009000001c68001000210201005818e00004009800048000c10022491aa00500036a003a400841020015ca41c05451500802a0578001006c080060003e2a2e248010403b0cec01a0739300000000000fc000015400a00000003f0c4de4810000000c90e7e04000010c2d90a480000084022066828700000057611b0000002a504009d786b808020ec18e4e91686062978304014162a180cd04a058404903002800000768410200b940080309cd640800007740285634018002c600067401400000000044351072418008028840692915044408200001ce620058200b8183001930400481dea40013000813a1006415a30b40270600c866206f003e002db00000000010988009c04804d00dd1000680000000701203153608583067c00012d42d1000020225188852428a0100100c700080034a0010000283830034000aa50025541d704216a584005c4590600000000051560c41007cfd889009421400001001a005000e00d806400d2076240312f217800802e09002405d0000024000005200000000648280940d8d25cb8000049403d00017060150002120020006016941c340184c1500304017391a3002f00080030000118021848d0090000160038d060019d5a804803c680000000685008000f0012f01002001300c405206003b60040f8005641a400908821a7c0008009c860000006045c0391a0e58c14028dc04ec05c120000004005000201b030800e0100017000c0128048002062c002040001582000c10900003b45280302bc0288d04527001a00200003820300001005c008060a00880602c100823d01f00707080856ede0608013080821300040000000080147c2ab96124042a00500500094f1eada0006a009c5c94180000003400010b27c000800704034000051b08b8301b60000400a08000636713097429504024a50a34b5c0805d00763800000ec88300989d100028800c36e18760018c0000300000000000001090209700065102b440d71c0034700322400500b02000e0410f0601c880a6c00090007810206b3c0001715008d712000cdc3bc008160000003000010c0001145001d61c000e1003e20024480140200a06000000980001c004bce40030104e9e00e00021c2c1075200006002060000fc00090180008a00a9c14301800001d88101428001012140000000123c0005c0c380640260b061908000fcc8300254850120033000045218000000a584800a4025400041020068024015468000000800000206000dfde00004801cf6e8f0006a030556a2700008000218001003000e0a30f9b0040506561688d5e0005a1b7008342ac0804a294801c0000d04000003608008081a080426818d461000006041b500001000400a830602e801e040ac000822e720030a004400000c4202017802f5c000040010e410c5c00000000009f14d4d031011a00b865e1c0000008000820014d9c302821b1e0c000614400d00012050c08003000c0047e000020600e2e58d52020414000001c00050003030002c00000248610682440c640524201c5e0a083060a3e98a1c000033400280641c00000a0034037800a26005800140000041c7876e00e385a04003040c00042000004402f000275690085c0043c4c0190800000bc00200380011800b81020ae1424182c03b4a18702001851054042090e00000000802d032cf390a02400161520a2e145358600180700adb1000832d78b80007a005350b088800cf4e0d100001100b97b1003c00026141000608f8e740ab0a00406850e540000044081263421400003ab000080062340020240b0328a92800a0004800000000a00004000018b000c28050b811b7e08600000028002012826401800040030b00d89ac560004306000802410f8d180002e1e001000408d845c1970006024800408031ba02f006d3c4005c02c80040803f021c00500080000c18006687805a48040000400581000891d22780000090000001809f22ad22400b0380bc0c185000038070417b10138000bc8c00000e401503040000000000000c0000174100280002b00408091400c80084000071219055486b8c026405b08e4103149c008320000600243325440004049d500060c1821a005050e000007e00000000000400000090032f00040128022606490001cd7b200506760000074000030888600088dd020000000717400000b42240808da40014084707000d68d619e08242515a543bf0491c0e0008d00102dd0f004a60532201a350081026c000051b54b0b5a0803818683803a00d331e0000400781003202b92644400005584051001c0e1e880000001e0000040001824000a41078052081001610203065c0340401b393cc1fd100e00315008005061078e00000005c100355c00e94000001208b810048001040000151b210017064d200183c0030000034075c180066030906000002c401030002c0490023004924e80561a08000ed4801378031000010001442ad00fc184000ccb460d51af05112800604c00100003f14000000054d800010f890001a00327c000a2000007abc4dea2007000000000040800d0094dd11554a1300280100c00180003828364080840640014a21560000c540a064c200000001b006000558380069e000030008030080038f0528000340c406b312e907a00000009c400b60400068007800001f847a000060401405000c1bb000010404024b6701801f1e382930a08314b200383001033500e03000c06381b6983014a000033e9609b2914b1d5a054b90028004005da1304080000080100000c3b508ac04308401002809680301900a0c00f000e3000c0c4802d903c324480402a0c00b92a200300484048e04080002c2400890000020c00601108010d0010802000130606000130032091003808900001821601910007c0367612d590002f06a208080020058f000830200014a804000000000002a209f801a0003822d410200d404b001828101442836a0000502016cf62540031e02400000c01d005519b580402000b004b4801a1b860044b2a0d8836a009002120000056070000482c80010007026800000baa040004f8004d088080000074af801b0e007002a1801b00182032d780180008008011420b9805482ae59d8428000003608082580000000394100012e3b000802aa4111800000080060ad80900010804001530604003007080000d40070400000060c180820012f0000a820c016a4000c000003823b3694003080001a006c09606c0f0006500a906043000c91000000908300f01940041884001801803243810e0041310000510c02b04001e897760010010112c300000360008f261a00051020a98024080ad4a0188204000001230087006400006000000001106501004308043030b0400804bc00044025002c2908007780040405dac0418f0638181540814000b29400a00581003e02f0a700022e5a15682000001000ac1000000e001e41800005df040e01900060940012200800144b8e000402000dc0000800728082638e040c00600001054a1d3802202d9f28b4082004800d06280030409d00000c1008c01a800c200003050000047c0000162f00a800600089e882020015b09240d54600fc8300000f6c34500000c8031a0c0136cf40110070e000020988142c09462042801050d0400026075ca0d85041c30051441000034503101c581000850b0c09c801c3ac004000c8aa60e6001808024048c20000a688138012d1000000000006af64b400f066001d5e38021100002e00001a700813023c1021300e1e9b040000004300060002280aa500255aec0040000f8006118860818bb900b49802c1c43b000058968094806204017080840472b408408000000090181008dc3f0c003809e00000486c12400d81035a00625000004c3e680045410d02005000013600100a1c24c0a5158cac0010c12000102021a0100028887760000020400018c431401081807e080006200002004c003017401c56080001a09684100400001000002a0c000001cf800414583017805b000005782d000006014806a01c5d000000100d2ca51470e0000a000200700010058203002800600000d700180003204280000000a64a04813f7069e14889800c00c89300002306389820a31203002558000ac004002c11d04142805144080014804f4000a2800000101b782025608782b40001b06701004820080000001300180803800f050000b020170d009e0a380008ad07001030a0000018022402e080000096541c500528bfae1c0001a0c10100144ad3e26485008001a005803a006812122001800000004007000001540038805680000000200c800105780103234f870878ea49a00100300800062001ad1a013030400180002c9844c0000100340000ae43a40070200009c6a370003000e341390071782103000000040120605ec30020cb100901066401d8200c00004f640004e7430006d80003652c846b700160400080000c000080000b00003043200000b0ee400001c3a9017420010d02810122c2e72900045e00c12620001030d43b800a0b800008234481e900040ae8d00015808a0cf070000000000a0806a8420a0eb4f242854038081000000bc000000803400007587645f020800003041c000040028000217d14911d8800240000400200040000e00000092c016045270000000002004a07d76c0052e0b2010002adc17681050000312000e98090040a9005a0500e2c0c4800401400ac214000008002000035000027cf50013800c8402e720d6808a1840620000000a0018108700210000a1b062c34f06000566c0088e17114000a00b9a1a000000018400006800000010172604c030056c0038d5c00041030614080579c001110932e00000d187861a8a618a80007000a8400d812d049860600003823400aaf0408002ae3c0292200000000020000180060400000000a800000024f0030bbf0c00000000011c180c048a2045840c002856a1874858f1fd2404c08000000085c16f0500000000400018060000206009000950c00a80ed0762b8b830a142a800000012c0c00000081828c0c28900b01031a30036ae3410e1c1c006005c0023a0001e0020880120402408a40b600021800800180080000004013880002a00009001c00007491201d804830059000003900080110039c802e01a8000b4f3406504824840600002480104241843000600700018000381820c18014605dda044220800001d80055d7022a0c30e000010006010850c0005500d0681b20a180001c003761dd8034016800000105001024302d0012a4000021218b920028100123a880022031b013800d060001076002006eb89ae583578220740261940f03720030e001c00e084c19c264c580ac14d8002080000000c02000c0ae000d10a10f00541130100300020062602800004035000173602020d600086b1008009f0c040006805682002dc1862180000010c000e019502e9c10006a191068e40000070b0840e0006001d6120a003131200007001404140000036a001b9a15c20000003390010ba35c0078272019000e1c98a010c000100009b0b44000720672a00001c30052a9612901281620200721184f0002a170a001b93202e0b00b548030003d1120000002fd43cb0e1f04460cb80015ca4500c401e28000140020d80a20040b000068338024a92c00b060c00904040051d2c000040208204000018468e1fa64e0004972280004868886008401362002ba22000170ca0fb501383280a00018a3080a50400e82144ce1b0000002017823d0002890242061705048000600080020000c120c6800e10a004200009a20018b0e0000800002b400d4e1800d401f0a000ae0a44210009cc00141c2b8697ae0000c82020090400000000502566023e540050164b005200300620830328940450000111505448c000000900fc000a20978400d9231000005b000800004084810c78013000028150a0188464c0021269102014801a1914e0104010ac00001234cdc02000a05000000107bc68000760920200398881400004005cc9300fc03aa8000511202f570800000000d6b8042420010b14847624995001c08a0914107000038001400000600000b202a8800cab0e18e0c090000003557800028d83250008502017008004ed2000000280060003900604170105c24420090251406a6000000000002271a70050000c003004803154000140130001040c68164d628058000002c063981a10a007618200095d683bc0000000a2380380c10406f00020404000000c001000080e0a082bd0a011d13a04f05014c000001d1250e0001d00d9f8318180020aa000068017060c018a80176f1e493805b00000001824e8004ec100a80c3000401e00bc043000200ca60c00e820600004180400900d01270a0d0000642b04003c002ae001ada20005a460005369600803a000aa0e340001200e00001970508fda8000b8884545c014017878046494000a00f84a40023c920000700003b4120120200d851006481040c244450000c0b82b4e2e101a725002ad08000058404c989f00200002c0ca80655052408042910c0593938000000020f93b4000000008ca4060829d103c704900c33f000100000010810800102163c00200bc1d20400518060000064000000008bb40664000a271680000005100c55030002d003ef00087378000401d0030000000061e48e60406185298338345a890720dc00180001708001820200000001010020080087e101958e0c52014ec1130090031008975e200a10b011c3000000012480d0004e9288856d1e36160038046b421d0601424061018000b808054000806cec8930400056135ddad0020bdd000c08200700020978a00060618406001a428009a06d2080026a000f24900001a7010e16011050830200a2004006a00db53e0022a160800314c46290010c8302303910008043001c108002018d1e91400000000000c08030c3001ea2100060000c04b604014007e68000027800c281910400e8108402510000004001c00722004801c0839d0074393512408d6400003000009348121821c185a72e0015e075000300a0306000061300100000040a2e0800080123a8802c00486000874b860909700580860001c0a0a6d28000fc002360d50005792802e940171c0800d02794010604000007c28000b80003801fae0000000006001d0040004b42005e120848200513005c023a4120c000000000800000066c551000000f802200a90282405200097140e080410a00e80012c03804257a800b9c1e1e4c0005824138001c00002027005c1021f0e9002d00143834e841810004030080ce8e0a000590001406060c607003000a110d8b01878080053c03f0a1cf8600445ad2e00017680050700712056c0000200202510344380003800bb8703d106007db009c00101640053840003003825e060c030005e8800034016300c3856e5402468b00021615b800c000000604003728400a0010aae2c42c990600e870e100385a1af05000005e00000030c1c05e06800030000038000002414900020036e840011a1912190381201a2d0304100bc75680083013d1c0c60b022c1510cee3a4002002b005c000000801e001c18d280003100700001288200460015e080130018c401768600000206b02021c0002600006540050900028800a4003a00b44240c3440e9202489700a705007c2005f706805606180462d0d10091c8b012000076002b600000000c12f02002140132102807e00003007cf0000400a80099280040005e12097060005a872e2628001346000c4c100122c105011434c320069400080005d7a60f400800200b80290ad43410400aa31058d0e040c4001001c8042000a701380022200009bc20f0d0e00017080020338416800c01a02469121438001353e00a51367400900c48000400204000170e042d20308142080402b81aa0081528e150100181800200000000048108080001638000006c0030034000000035e0000004100118170102800721084640af02010c04b92640000e000000001680000005e005090a0200794bc0050650881010c92e800f0c58002b81000800000905801968f8a921a0000000a0bb5006002968800545c0048000018914c880020002d3b600405146000000e440060000700140000f340c3820044b80000ca8c5a012021ac2b00000000000001000000001768df96020830041603020c00e020710100000c10494002820e041800a91687a27ed85bc013007008003015c00700740020001a0324106003c217000801dbf343da86254801e2c016bb005ce00300801200f0b80a821243001010002104320608212007c30000008000c0830e04b460002b402100000007240990020d605708c0001a000000888080600c8136a080358304182100c38600b8945080cb8400fc5dd00004948a0810b001001c0000b2b0e00799001000000000061a001c300002805000011a80803100000022e1af002a000003a01c8008000131c01d80164002432907850a1000004b010400a811d020868400e000022000560a01a02bc000395c04005a231b8e62000000c00180200003500cd524085c004002003b30001003e0c00002080095094a8006e404b122c0211c040000145281014068204000001ca003e00080045000009500001626184840c09b2d0010103a2ec0140020600001802306100003e001020601217000010002004820a00080300403d2804002a2028800e04d0042949b0b60135a0c84000000c000000de1100006006818000080002d01089910000001001021700000000600000000800000498af621160506e8400000c0804889196000c0000a0800b04143050c1400004000035e9859b00300260004701060003600255a8000000048016a2a24ef06001c80a0000a8601160932279d861e08b06100248844940005a080410c00105500000500b06011000e04060858252e40000241a84490d8b42ed000148fc000480c000000020450222830114784580003000096a500b43101618000000001200080031824693083d239020c441010c01100007800001b002d044001f70a80ae001050202c890038f80004000086b4307002c0128601503ba0c000a7787004a00a802d6c586001801500000000374100040c0000000057140e08068007505e003a46800028ba00e001601c996c002000c086a1bc01aad62b8080040180000e2080a20029100082000409880000080e0000e850029f0c008000000000039800d8032200001d040ab640c444261802d000000006140000000000ba00080141c10400088470c4402d000013ab2000004cc80ad5cf01230000f2e6c7168450264000026f000628fde700121c1428002014411300000c5008c5005a0ca80107005d0014400049000722000180400000000018000d884f0208c010022e3834e83001b68202520218256000003f65c803a02c2ebc107877e2c98e02028006200d0c000005a000000012a1c800000c020a00e0206fc28148005250a780080000d868e080005a2a8800090b80015e132008401600e818226009070804e13040018015488a426014008e480042efc0000a002004820e020000000000010000b81090002c8f00d5d9139040d1280288402000192800011902c50270000003461c0a5c46a00020af02126c18400084c70015186000ab80400172934400180074f0600a01253c302bb121800300e46910e4080100006801a06184500c00200b81801af000300183000800000000829722000057e141801ea9fd118007800002587000013611203808e35d000cfc78200001d000011000411a8054320d70602800000400800401001c3ca4f00b87a900104220650000040020000a0000ae18280480d080921004c644001a0171a840014000320002460002a3040050029202097e9000800180000000052440021e0068000000002802fef070000184140c3800001906000800c000ee860830690320000208088000e10001a505ccf012c00400941d100102800430000000000016b4182000040002a1800342804f0000a002600400043e44f0008e00623e7aa00a800002000581d3c21102080000622610000001a1c09c87007801b00109821b3c009004049c002ac00268180c1a11300956800000c473f040460001452800200035081810012004bc00000012575b28a425002140031904b92842486c00b23400900ecd801401a801304029580018500ec00510080006c000ae001400400029b50000200580805d00c472a1c8c88900108110010000001c000002e48200ec8040000603000c1006a002880a08002005400a1e1c000004800008041800411f801208b2402bd28000051050116aab4401451265802550153020212a820c8c00c0a0e0803c8802fac7c0520000000004018a004c0810204c0000183803b6ee805c180020002d8009441af0880152084001d0010102010c10200a000d0015c03001401701592000a14000002c00000283900424300001c0039c0001300102ad1c0005b40682000c0022e0008300014405100043320000006000121806001005a44617042ee036a0c2540000200109404800c4bab0608000a4082001c1c380861c0001a864000000300000000d000019113780135c0000b1290032bcb8003008a891a218180012481e9921c80040005ea201a18b830b80013d080200000000784a40178a00720278002000000635cd102000005c4248a0d44120a204280281c9002ec058000000000564024560d2800000000a2000002cc4c1900000510091b8406046310c08002105010182003800c000020148210a80c7800001a800814ab5440025142b56ad00001001e045109c22580124811000000025ab568030000008a10000621820f4860007023418000e0104046c01d00b480006100c100000309cb02028000a001b640000520092a29c38620000021878b006205e9b425400000884020c001031034082000e4b900001359c0c04c04b6e095a016811401a0014001023e9400000a838a0400a142c94784060000000324d168c1300081188306018382a0028298200d50558000bc00480060c0ad3a3c00242006070044813014400000d878c2e38000780000000002045c08158200000102001050600a2a0a0171e3e322822e1a1181600180013013500000280600080a2020cb009d41c000000016000850204c9f076d6de14280091801a8b185968200002000418006000800cbc3004f0e4c0000ea000202190ac00240000000000740005b0cd80162e01a885a002814800005147c88200700a42608d8000c4286449458404406800e00e808058100003000000e012500600150000304016c18000003221450000066451200d0000270c0030000224301c110260000300001023a0090d183c0030645a1600a002400043ad00000800004021006401e00506d80002180000804c020120628005240001c0202080d100300880000000006c013189003816004820038010ac0c6110091014086401332a420040aa4270011d840000e4f02a0e04400144f1404183000000a1000000101c005000c456065688048002010008080003019c0005b0300000bc000000e00aaf380021412340d80000b8002b2702800079d80561002414383802400000140002700b9f80621001700018800a006a1000c0162e8049d00015503c6c000ae0eb0d2090c0736f80000052e00040003004340510802d5e00005de08304310000007680011d1c0143d120151a0001fdea2e00242a5c10900900020064685140800000194390600007251970a30281000400210004c9803e010060072f0e82103801201200000403c14002020e002800004b570600000000000b06006810c0413c114805e002a18a44d8024320030214200382e00004040a28200000240178380010c0031c0828000080280a901000000b0500d18804670000000000400100360c089246800f0004b45805d44000a85040000921d700d9c2e12fc00156004033a0209f4e0001e00001001800017013c2ad00e55d128087880830c06001000200012005aa098526001041a0288600ac08000086880200f9b4a01c520850400000ec8b1400c802a106050002f061aa8400500d88000000001200106001005e0800001000803b5a19b0268001000000706bca211601780244808200800800200b548b01540415a880006600e02001294c0009e800024084080418414003930801a192e00000360011d3e7c20412c818009245000d0c021180cb990150500002018b080c2001408400000818138101008200031000c0026c007800ab8f134800000084a8840201880760411b42a00270048f450000180980070652000029604306002c0411e7c1002cec1310c18902081088000018a80c4400000200000011c005602880ba0828fbc09d81646a8070a011181c000008e10100643db361c024512e3818b001243e18b40250000a8000000004b5c380045c0060a01504008c28380000b02000d1e006020000581270060021a292280163c8150202f0900003042214896a350a85003c20a16a00b814000802870180000001104fca08001058d5400000a20098000000023200000017800604e02836c0084814740085400680003c00000012130019c060041203000c582000018302003840014100a200539000010100002dc046ae80122810234004801e14b003001a00a2b40023602880acb97000346d0058200000000f80060290e980000000a800e00002cb48029800800206aa000140aa45003e0c03f00c43ad2c000380002585005c12d081028056028b55a005133001e000000102000801400e5d5c06652092a58b010008003004800008040170a0c1350c0498400c5680680c00300005a462201000000026a200005042004c04e5000023c220040400a321001608041809210b860082603900d08002e000476000001038b82361c7110e12b921e1474300c888006081a5629429096744800400000001500600ec000064c0050064007001e91700002001000003990408c0954001bc00024002c4b618001850001c3412442050c465940000001000000024000060130682101403400e1b5e00b80006c000059e00080074688600000240000007093c32d1d7a0ad50007019201b000c10010116c0011a000850410f80021430000102800a08480ac000080e080000000200003404e0c68003003cade6c014000e50000320800b0a0c003003c009820000000046920008a020014008207c08f5d2c32504000056a0800a00000060400100000402600c000502c8b0000b00002e100000a00000351628d3200005b03c000a410280073400010000140152f3b56d43490038217500000c0c38d4130580060c00c8060141002a018802600002440184f163800000040146c800002978800002850010e40000000002006520014d4b8000d8005002418b7212a0000a5aaf000140c35096b1000108c082412eab0000e18764db0a0029c04000001a0002d12981830c2800c3200000005002204011165862683600264f00001870c88084037822f0c00285000043f820039e00f40800a0110406ac18006fc02a33501c32cf5d000600c0a62002130e81880000c02d0028051000c0007e0038022782cf2c353835a00835120c380500800300026920c50b00bc0c841b20010108103839c18000001020000080000001c261008280bc015860000018000c10244b00005601580001800415780006d2c00e1a19500000800312043000000280554400710340030124bb65a00000b76449f087403674000353e002148800c522e22f041a081978365680baa018000e041d0049b00003a40000000000000005109c0349c087847f287280400f044a084800018000005c10000000580034059000000a9c00010120038000000000000985001210c3ae46004424600060c9a30c1023804356800a08200000099400080033e196003c483af48081296c0af002e015841c31680023000029657281914000040c01c00840806a520801201c83327c18208908805a1e91e0e600d1001c0004442c861c00c0000a02880e5001f08061ad140020e000000200014022c605ca0211d8608c800020003c9145c603000070500b80001e0015d050853b001812d020000200d0008b60005c00b968700648032601904b010131a60038d0a08c331f0d400628c12808ad89300c0010a20028000c40001c0c0005c000240818080000002a10800261c007005a040005a001847200024000800036296ae070c00f00000280034003001c0511b7818803009cd00d013490012ce06016d1081ac0035788d7165c18b30018cf0000004a21800009440000114005021e90644680000b50000004c68012040090e2848300a4a1632c000800e000a7cb800a400000000000832e0000d286005a14352238b30035002902538180030a5c8180008004020001b0000019003578010d8e9306b800100000c2035c00604100000c8968c00804801348000ae080880038486189000416001b54a4c319042400501794003060680013c000075070816a1a83000009f5e1c513007003404905063800d00040001faae10020a000184890f10001d6b9013c020000148003580032cb46a001780020e9420092020800001f8932d0000001418034000472a3c280a2b8128040010218100040a08292005005e0002bde0155800140000000004840000029360d6bf433c0280a940246a00686080235e4810012000689eb47c680002c258003c2476ab9885002103804012036a00f006c1418a000000a0c05880000c1ad005003b0b6df804464f020610104040c20000040001020351021421000a94a648080802a90016013c0000121382021470002502843a000000002b89002400650000800000024ae800000404183002c00008006ac0698151016811000296800064042240d30000a13967604030bd1c1800ed42801a00300060009002284038a34006840010e50ec005b202604862dc008b58e0004841030c018b80c0c006b65c0830ee0e80006e0a16c3c00004900a424000000e00009000019e0c0450108ba003284c30004400b169403043c0140784a800000001bb002e883a8004040074131005940570196885610a008a000098e00b8200000001018e006c50000b6009b6173c8925c04a108664522a42cb83ba00180041839eac0005e507c15522003000019b38000c04500101822c000025004104000000014000003e0d2004a0814d000800206e0d800228f91000110000054004c24282002008a216cb040000700b6001b1000000048a038132e408006718ad4000a811a000090084d5100300ba00d0a03005970200654083ce48000145192001018f0620300000c580095843800840001e0ce061200180020120444021880014205a23812a4a0188306b9f8300001803a0005a06b41000c000b5027c00144e40000c1080098000020e794023e0050a06027d1004000082140000a08a800e25200040102132013800c005020e015bd00002c80400000001c005356461b00401005c38c004a0002704d8000061a0960084000120d0ad000c00100080041e4db0004081849f4ad8000000021c000062004d2a1208302480005c0000000bb5d084a20161d14007c98428d005a000006c014072c12a010230089006400020f400000e8006000001a98163000000000000c352501418032504311a9c84f00e40000401c800000051a2002090084a0200108036a0000d3e1000000842c42048302068cc007601780060003000101800030005a24c08d0130d9fb6095097001201097a803000000004fc1031e480004819a590000319000001d0f705c804028810a000250420080000000a0078001742050006740800601ac9020801e1c1c88d221440cbc401544810300002419c42214000410006013000000144010026f030674018013001100a84022c04183004c010121171f0c015800602b9a00100055004cab080800000001590558983000105104c82d148002d8013c5bf8290200085c028000033400b00000004010041c90343440003600c898201d991e7000002000800a00322086c387000d680015692e0148000004439e0c09c800545c2ea278000000c5b90148d1b5cd000014583011b5c008004132e040000206b84000a12b0790001800c7830f117800010480025c140805aa50000e4c9804e01400002cd80340168d0034000346802c00002458a018d16205699273160200040000e401050a00e2e005278020702003e04280002c7872a00303a20811bb2212180010400002af040cb00072048100040c0140024ba9060190054b4f000c45f81008828000027d6280c20090100005ac4000003000008300003690d2d00d80310e0002300000348a24e2e2800225b69112a0c00217000000b68b808200083ae020000216bc05100402a60135a800811e80009000200016144800200480063898a800f281801102618080a09680000000200181ad060188f0e1010abc1801000c48804c1905b36581a31c10c9a0a4520472012005808000069801500b418d2201a01600081b2a987072d740002e08020aed4102066af000002800a2007a152180080802e895c0499200b8001060a700000018000ed6842b2c5808001b0000007518f6c7cf0324043040429f0002f0052014000378295a208ea000001a44e09c07021e4910000e83560043900c000000000000030004b4009005c3400000240070031c800008280060048508003800c01d80001404c762c003220000000900000018029002400a0424428b01c02a485c0ad000c3025c0820200000020e4c00000192aa16854430520d5e100051e100168006200004ca000c5c002000000380133c0000000183134928210324835c184000008002a208034322080000000007131a0201700000000100000000028640040000000004000000780060c040510e0ea009c0c000005c4345a1825d000060004000290c35a013020cae0002d0a04a2f00ac0400210221800400281120011f000a2802e26280060000600009020000002120c40073405820604f80bd24000093c200348688000ac0240c094002c10000021858300014030e200031a00d005e0830001140b0009805e000025170009801a007039439682b002f04060c1177e016c1000030e682912a0c005502eac4004c181ae0440006000000433444801e1800c00b80007a00a00140260f002c2bc001a5820000c001a0001c2c0800012102069d422840418680000002e0000003090c0380c019046264b10160108900000000008303160108026142240602d030d6a4010001f82074d38f0e300000008d80383c05d244eb3900250045a0034f0008003000120158003040400481070400016000050000000089c0364e19a8e2e0000dbc052deb01002bb00002300097001c10006001d480014822d6c100020008143a250182017811300002003479c990000b2400a40d1040000c0014004467008400001c90a30100481eb0006000033a0140096a4d0c05508454ca0026200c010002000000010000a18051000003a00c40040e0120034d181c0168009000c01e0092e1f014da0a0041226262c0097e08041661408200011000c08010000800000101890006a276801c0b0c0124e00b415104796008602a2d000800000001810c0081f080800014187964a3cb0664300000ca884f3a4824e000028f0a000240c9065e17780150000c840008455480170622a00003814100060025e1d0e6c548746071d780050001c8c4e0002b004c0000088013001100200c0006000801500006181611094007000424340802800c83a001b313670000009003600081006400803000c000300000f480000a08d8c04000000000c4002001033100089000c00035400012300a02861000199160004e2a0ae2f01781872a6c00002e41805c198b848582a546a80590000117002018904000070828000003000090082000072a4f4800000bc00800048c78b001000f00000007802f56000931000bc002076d7ad10641000008994ba00001005d25c000812730005000044035106400c1800a00006402a060000002e6b850014a057e05f8a00ec000001002d06940045628006061c04f093968000000000065880680578d000008e465800106002805434100040140506c6580227c3030004d960442f17000025e54001ac8c082396d2510000246000e0040c0121c8b0a1150a0002f14017805e207c02e0c1c201000088e783c6092c44180062020642198800a0a7d10600f00701cec9000001b0600020700002d6a001ae0400298000c1850eb002e051800d0c097594210003ac004031229c8000180051ec569f020cf00020000c005048d000832e000038000002867e00100040e725000ca8550009020001db40090000001810062ac2004c01a00400eb8800cc034a89c0079634002a4609000561b00041000a1c006b10c2050008000511706e07bc48485101c0029c50b8000000001c002a90054b150e000000015c00607c602b40098b246800036790200010a84000dfc406b83800c1a8a800042801a7800004c41864ed810802c4000000498000080d70004681620155e1e4802724b408276090b1045c6110000001020001f2c7038f0a42bab00b810014c438000081022a0228206000003c7000e00028d100040042e089800692b8068014810001d800001a43240000101782aa0035fa800880003c60100040000060116d10201b026c488980078031541c000a24d68c0168000bc2ca0034d005e14380002000a050208e000122c1e000000bbc080260a2061f000069a0e000140600c005c10200722c5037cac2803e1c0020008000102648800444830000200110c0360b20c001640000822502f000542b004400d01796d8048c0001a0123e000c0000000300035a085002021400ac08728000a15a3460000181c7002000b0075a00981029e0004900000cf820034000083a18000e448b008ce860475180009c0100c0001402000060b78002a000200bc246803c8001b6226a984250003044005108061933c000090c005019634017021001c3955681000001c00000030ac578b1200001013058324a41032648cbf6c1c000500d212ac158030401a5c007410600041002c586862342620001000008f1400062d500495801400d17000e0c48048b0480006000036000010600b01001c0060220b12142811608000570e1d78004c400400900000a0c0392e0c003012c00000002210efc1b90002d835a4c1020109c8044381c00018d800b340030044994081088f001c006005000000025800378e84932c000240a8205a00880000122e0001f9100000800cb400000012023600d0a2840b890e1c11d00183ae80bd68b000020048200275400192001aa863e003037e02100761d30000103851a340000c0420f000151116d8000005800a7600018002c00220e058008202806800183324800400b83801618b022000000060db9304785090f5c00b00228b42c89309567401ab4cc300b00000c12002021a00032b4000060001f8000000290505d80162860508000015c00000380012a00840009d45700b2001110f7800008c570a5c04080a52010da2182352e85b050069404900070900ee1072705e0c1005da44a4859c130401f5c08314005af51129078c08000021000000000e7360c004112228000a8000024810800153028000d410d080518008028810030000002000000000001a000004e118800cc48170c027ae06080095b696060088000437801f281419f0eb80510c1c7c65a1169804000079202c0028b881601680007c000a30e000110000000000002000780410020007bc0000300e67c3541c900001c4065401ac2000d70f054420e001002e00016c90e0d0940018000060000138861832d38004a80000100001c162540001800d80ac00180420120082b400450086800201c8c541000204005805a9400462c0bad0e14100186c0004b7af35004010316002000a0c1800c002800000002401955e0e0018064b810000d4000725c00000080006c02490060ef060a2000f5a02d00000d81c004c41d0e0801500000476015fd1007808a0d26f0520000035a0000600b4106002c00000d8c2136001de04c41003c000008a0880100a248326003382a3c0a52000010bc003804d14f00037800100000001e08100882539a001970a2d640000081aad00fc5450114e806e00182441048021780173420008504ce2c1e001808800000300005104040154676280200800208000310000e0a5c00051037400500000025c383042ed80004a7cd24244840406b8080181c00902004484a1c5000001080000c4000001184000001e027c41d04f42030010000b600010000c00006c4b0000000012a0000cbc74f075e74184000810082000000005700002815e02401852000e0036009ab0e91c8000100000f480100c18203000000c009000200ec948008c1ad16062800818bde02009800034101023000708b808e0401cd62e080030e1400004840000000b028800590000c0d198040005d39b065608384001a8c112cc00400180120601280000e45c060018d003018b0600300017030400d08001000e000000751001800200066030019583060011244000005a10100004018e0004002000c593000000d22c43005a008843a00009102800000448a8000143a48941800601c274d39a8030000042a0005d000061700140002206b8fae0805400fe889000400a4cbc0040002280000071e0064180266c054540a08e029218300d6000003818801280000104183041d93904129c800d430000ec000020c18008000055e1918000d8010000018006e40075400282006120a94dd304020c31600103000000000001c100002018008285840851e800144a2c00052d6000001ea20080305401041496480065419112a16200400228000000008042041a406b400580010000100b4c898000c400000002021e158ae0002f010400c00560c880b8a528104700840400200000000c00fc01f02080140a224a422452300040ca46c000840b20f0a640c080ae0058000144885600780060194f0a0000024080829208200000cd83001c900006cc8a5e8c2004c0130004198801608800304288040080002a000001118005b714600300c18004b40060808000001c40250000279c145bf0104038040052a000c000051000400100380012f08001c0020008880000000e0400404b40068001212481a0002400a01070cd18801c143045a9c0243e59200170cbacba1401f5e441806a0040000100110e18a04003402f100008e5144300760042012000000a9800000200000044004007c80038003543e0c0183e35000320038118001001800000003011b0179b1306009242c46f00120000006145b1001405c003118151440485a0001700027210000000462000400482800030a8010501a81630080000168a260000646006066174158000c003000000012100db0e9000d00555030000000002c4800a0168636281800872f0448a02de002030801641805abc212001a78404544890008300214810000040831c083260452d001a0832b1c05a83000000000a00280600103000c016201c03a04000044c24482a20eeb200f0319020000010001a60400383223e90366389002091438040c4122e0c4829602d893629680012810b00029860ee8180120c890028deb4000000607707020a0000038000ad000000900647060400000007000a000000000e8000000188406c401408b400000281931a10023224008d0c540030e40107bd70d000080e8000b410e0020700080c0350144593540030216080001002f00000642d0400889000038062f8000000000005142075000050100000304381a28f656a982c2f002a403250000080013000408545009c0aaad0a341d10002881035240200001030d3c18000000000020a8206a4a00580000a02017224c00d00013c023100af000072f000410006003c11f00210026b5c00a5228016760005c8600180b6e53830a484018e4005101040033ed01a87018c03000c24b0014024000c00d4c10303060015e06000391a001dc002ce0f001122468200020a00a850075e49a21ad890e2408014000000e1c0010c2890600e0012020531d34000001eaa95b5215684002c080016048b1271680bc387800a380054d3c001000290a36000000030281060410000000020201f8200340005000180485400200240000e10b03000000808498884e005470422b80000003b02501b9001db01020c33106027b4008000245458b706d01a40cb121f42b4004a0100000400108065008008e039e040892206d4014580059c00b5681040018a0000000081830368003060044cd154181b61a780060018385001c200526dfae0050b38000c0381b38313100d23062003240e253000a745820016c9f080101e04006a80104000277a8800a0400600168290a1c000080832960100030000002060018148765000c0400008000005028212095ef158238006a234881000010202e4f0020009072a540000238280009c00e001068f005d7397e9c18000255800080054006c0020466f000a04282ae0080028000050001b005002f2408006090c38100186cc5e9c14004a268006360218000008000018003064001f0000251761c0000a8c006222402404000110002f001e004121204311a8001065201742000c0070000004725da9f00504005a211b90090000b40c02300180082064e00060280d001c0000e0050207580006c5c0131c0400004001826a000021a00700a2240030765e951e2043851740031a00019b408f812ae27a5051ce030809c0004006c10d2004800001025a4810b12016842e0c1c0006812810013002c0a8880001280001c00a0800014a200100500ebd400080004802e332200000061da8306001451000a0400003000000580164400904005820600183046c21a004c28370000000a280079cb80000a18104440005e04884ac9e2c01848c5b0a00e4000900079006000900064021bc18300b7584930200100015c0000402f000c1949300103889709489a2181003d5d25200007813a002030000482000e4009001a0072981007344698000000000ac10c00000dc006058d490849902003085a0000d2c02f41820805032bc0160c0038600029a600118886201459020879700e00015cbc100001002100715847000004000000000001830a0d2810636880b6a862d0c1433b1ae28901c00000005801a4b0845e00000000401280013002a000512208941c77640a2450681271602f34006c24f089c0360aa02a6005470200000260000a000009400bd4810b0050180a8000084a08c9770a01845c90402005c31248021870eb8024020c0225c001453400435000001a00386830000184301c031000001e9a001201e006a4000000d1801c0912d1a96040125e00200001e007801b7809b5a98cb10000007260041000000110c9c386003c98b009015770580002a51b517320295008880400000800274000502400001787800e38038b80c30512b004b054000000000180c0403806001d562b40130002880000000000040320d5e4120472d540070102001941176348070e00302180a880020003808a0038040289a0611a0c26080032025106397078056000042c10684060000d025850000151836c9288000013034000b53347460300000360779726663c0973a0123918e0102000800b72011950015c000c38000125801000000011704580000073b5839a042e912000c00702360c03901187111610d040a0491d002400700000000610143700228d000289100000181400f0012004280000003060c00306255bb4a40001000000008156871c0c583297af41005c04c000005e02013805aa00050c0805d0a1e493aa00480001ea9b000003408712015400a8000b41d3045c0004c0000656ce70077452005c0ab0046054026800a9b0000101220138052f8200000000000743dea225caa003000d6a0011bbc00a871e14002a8100270690187b600080001cb001400008000001baa1901b00a1789542513f2e2402f5c78013040c28314000000001400280178049043000cfc05e000d5033804000000000f51040000400580340000004a86050002c00040000616c40290401680022008006c499a000c4026c0518001494820c0004100015510000000491db47000005e0064b1a363570018903800c0042e000e883080014922014000081200386048708000000eb5b04001c028001421500d40002c8a40014a8d56046c004000000404001000e0003f00640195c000002d50c8200028b50008204005c00004021800000600120000300007360008484340001c015c102006c209866c2030002c9700000000000000a2005800800c8a048c1ab46a5e00060ad80040000008021d10002880000002504001033800a1502901a24800880b40110200c40181400680013c29a000004f280800402068ad100da93000000800001050001700100000004243230016a820024198b4c43ce1c250370000013ae01280760c0000010035460c98206ec11412027920c5608000703a8349001336001035c740001e08e4f000000012902550000003040c018000008014f010db80000434220a852e00030008001100002e2600a5108001005b589b28a0c00500680006a0002e015404100c8009009608504080000425241000004a1a9168c085ce0000ac3081438e2d060000300009381eba781bc20b91062400000000b90800a0000640000011400160d6040c7c00812140240000a007f1402d0c0c03f2a284380099c00ac10006001e1b6002d2519f24380002000000028800400000000062e1a001a4a80420512d80007105902000c0002a0c00040021cf0a3c54c1c2405e200801d621c0c7060000b0e0000000000510600032041000004bc007b72000336aec040e00000041801300000290c0043e00014110e1521e24e40030cac000000290000003800000000005ea0002100030155a1db4e000000200004a341006000000000000d3c040510c9040000000185e0002408080035a1000104000049a1410370000162c20000680000000001800000180202258d6a00308487888d385c2092e007000118000000028008e57191464206007402b081c0190024856002d32d0000a0024385865e5140a06000a30060000584c20f0250000053804538c4e130682b80240000200000070004cd40000319006c00004901800002e0e0e2801704040825c72409000000400a0000280db009e002808698017000a8a6a20a5000008082a8000900025200820880306fc0038018000002810008087040c002a43c01d00105e3820600a003a2025e28940220001c060090311002c0bf001a82c3a541310a80000090d70000000090402c8500800004e000005c71639005190000c9e000a68c22001400102ec13f001808200080001c0000748c8051000000308488022a7400300d400b00183ae00009803608007014428302000001a0000300080000a00fd30a0c4030a10f00014172942000091892b8b04004b601618005a000000801709249c200424870f0c4e880000068008082802a34900090d400040000000d81010c0401528882000c00480480000210ec00d000400b00004000a01a800c1c2472c0c2005c0c03524240144201a000216880120001f1610327711468020e460000003800010000000800ab4418801b00f0000d000c186c0172400000b45c280001c03f66c15030808780084470614a290006000392520000b21c19900540d55a0018700009020602704122a90012000030200f000002705000410290f8681000028044000000038e96ba409022a005300889a0ba8000001600031062c000056820062319000c080000000f0092ec038004e28304496020208000a2e038271080000400003200190910202a81e02b510000048b60173800040071c0288039380004001a90b20071eb0ac1030e103805e0a8805ebc4800000000000128300527800c6028076ba400001898000081020400017016c002000cb800400484ba1812f081c10a64e020900bc08200043005001200001800a12fc28606b82002000e1c0010f882401a98040800700b4d8d2efc0005a0000a20009dc26001c800003860040135000061383145000020080001812e06d4000000c02e042c1d892040002200e15273018b129d69000b448070c8003048c180000008206001250081682160000006c96006930f810800051640018076345517e0800b0200049116c0022400028020822e00080526c0000049500020138b0000849889aa64861619c05000d51c002c62a003c0275a38000102003900141962d6cc366a00400307c00a064c015066c0507178000000000072006510000385000080004016d68800184ba500d10c7ad82bb4405e0024000002c0002202f0a00180000a685b51a2800030203010030300080028d00a8007000c0025b795d1012270400a801668940000205a8a44ec000000249224002072e2218036100b5046002d34ee3c1a2340821a0000000280170001200020020000b41060660751002848969780001600000000038056cca000000006103400010196804c02ea80c06f24091805b000af01000000004004890a154043809b000600007001000d06a802100d8112b46cb0032b000606968a4b4d4d8a36302ce0001b0202128d56c02b800600aa801780393c2059d1c000480008d10000000001580061601880007420000d418b012c00fb4ed6950035897197802400157090080180000cc8e112c00e0664000900008600020802e0c1ad34802025e0132e6a01700381cc8501701003c803001a01aab3600000220018baa000801af4000000c1a40000800ba10315120058d6890338b4000002c1001d1602a010e0000100d4200016838700b4dcc68680000242c940008600047c808080088001143806c0ad1b2a00107012400000d020300080000618f3ebc003090008100bd44000000000a04b4583016458222000010a00b8301786142c023005e5d4ae5630780000050908383810009f8000d4c802c9003b04ac6030430200000000700080000034100066cd8000d41000c08e32033d2802a000020a7ea3f06281000424300069000400f4083940910024003212a02c002e0c10000060391b5148000b8138001471100002140848057340018016301280004051382c0002c3808024700004e027002c0018004006803a800000010080005018000088cf00e44027648280180000202c2d0826000a91204c80040000d04803a4bc2000018005256239030000d52e4800000bc968840c3430300b490900004b90000224000e0a1020090048a00100014031040080200040570000c8008011970041f85162030500015910011a805b52506ba160bf120002a181438000e2a079c100110cc401fb8000000e005c7b40120000b5da67e081000001e0035788d55a6c30000d802c20e19000400f0304d428058000007e0069b8a000c24e0c815011418099568890c586000002a0a00046cf5a0c99900244006208034a40001f048c003001c584aa564001e0c0201000000920401f481c002000c008220801472900011a1c4042258000000001600041020615c00000000706405000416680a2000000a18000000121e22b800000b400000104025801c00005c1160400600000010000100001000080044020441440000000002ba6000202181380000100003c6c30200885001469c01440443274101017a52e00028b22200052bd44011000d7803a052110614180060eb82490d2005a00080001060000000810000183002400003141800440531ae080000c381032e012830002e857879504073c03110c80000d5da0006d8d804d44336000e882080c18d98100034e000806954000ae2cf800a0cb860034029080d6b5000061212040000a0288626081801a02f006ab800c12021b8b0000031450000015c001006800076040000000b80215dbbb08e800e000c14600000000060056001c55e3b506841e1009e000cbc1000c0000076e0004016890978059001592bbc0400000940004a480510000100015c000125000300e003b20280812e0d880181c00d26747800000780000cf04003000238000002208006b4a80800e0000a060c000000000b0a09c80000000410124290600651001d3870000000340808000200030e00280000011c012c000174400000000457d7801800b800252b142e480028008089db0018008028db0048000000020056280001302526051c00003a2b800006003274e590060068000244d89d0c6029c066000000006030030132bc0c300907c18b00002000078002760170270241849010536a2ba70b02100004c004231a081000000f0d000ca1009442000200c8000080031266f20000e8ae0215b0a00002000800036000008e6ae6bae422c024000412a16083410410303265081a0a1000008ad100040038000080175a4ca0010c8280000000f041c6a10070e98980099c0811300400c5a802085b60401b0002002870010d0a0e1db0e6a004bd114800314001bb1200d06080004106000856c000001c08000560150000040040008032340049e1010100000c00000140180e005ae3a00200a20180448721a73600000221c40b0000000000410290b43027e38680180001a1c19315560c0090200004000c680040c00201461d29e468970000c3a003000300a80009334c8000a01cc113000e2c1c0325c2c098020288000801921a004b90014684000000800140039e0000008107380201b00100020314003000000185000190600000037e0a0930600107000c00036016903a9cc0018401807c0018000040012a00a8e0c100b648ec045000c680046265e000800300000035000180020000b9e295a621440044c6c1810614bcd0802f0480080280002ab2980000364fe1801001ad28200003000018300343005c800000ac80810ed533f00018800430100900c011000038700002040000c94403da0906017800010f80000015c00180090000782a804580060000d2e08c8d0175892000800c1ad41a400006890002e021c002ae5c1c18208021910001aab400c00400040050020039001cf00380400c00003b11600083006005e1402700100090a1610003040c036000000008480326824e062e0113f22e0005820002e00281800048601042d28b04904a8101135400080062802b81000c1a10401200016415c08788860090404002820062180003ce08a12c1550008000030000122180000260d8114320c30068000047c0124f40a09800038b80160c00030022ad3e00e00384c88034012a40014002005e405363870052000513b44ab00600002002818a3a10f8004015800e007820000780000405e0154003041834da40001e457801b3e5410c00c40000109c8702007200e414090002a8a48013000014005073c508ae081100000200080c180040802600900002000e9c922d2990000f331c12c10874400000080240008a9462003004c00284a2000080c0483a1e000060600000220000006c005170080041a02c849e280020044019003a7d7002d61e00000010a0185b08060056c00124404d40f32c003b26004810001b00056048001468851400000620001600e0b49000028002901023c10100400002b600000000dc20038022805402400b6d430218d000000000281404000017a40000641040166a802254029100000000fc1067e0288138112030012f02000011490080040cec00000080060c00d00b6b41001a3d387000048b015cb83300005e16316803a08ea706180069202a0068100860c36e005601a8000202ab6a40a0016552281e8c7220000787011d051ba5c4001c0923502c8119089003800100111e192211a003050055c0c001e2a870580046a400082e5d685000020332000070aa61982a0400804600011c300000011d4c044c11800006088200180a2080287010021082c18006a0c285c5c8820ea5e2a016d8000402f0068fd62e08540825a00a0082060803b4440000000006806613013c04e000025700180070400680000c0005c14211a2681003c226001e3000a402c208000818000e4a19b20010c88280807c0051200100031608002060240a04701001a38280040000600001bf0c44447bc78131020018094008040e0c180081d681003000b00ace8000053002608056000d5818c2418a000003a04a01260004e8008d800012ec100203c0001e103049291f0d000a0930a00002000022804018800a00300000c11001380020000209265000064705000e9001404002270048282002c00042012080698287370ee823e4020b00001a8000000606d9220001019376000833e000930748185000052f1e00036a2006970000b0b300000100100010014180200070000b27000008000185e89804492090801cae920811b0a000060601100062411000c40030001fa80000013446c00024024d100000310000980060020304027800c9000305167c006026160144004003448508000025a1968004016808738004016a280040001e0004006042800400b40000600100082801600006243c00000203c0000c008000c0828500940090600002a0081c322c400c1410c001200bb60000100002a8802a3004c00241803c01e8000000113a140006400038360004562040001d78280261000006040262e4410051784a8040000073300800e29251368c6092690802ae2c0180000100080828008f00521c085100008e305600c0814000011002700661238010d4280001001d16000124c0002e0630f800c6130a340419800018a4000d6d700b6d82002020005696806c000001a092aa0cc410010000040008080002c6800c01b000644c00000af20216c207000000c0418251052568228d0000020000800316240018322500000960001161e0020058f928f0002d0e3a21f022c0818000d010000081269e000ca00300190018625423555b0000b0000ec00224018801e200001402e80a262bb10000003000925100d465400240245cd97de7e598a50178000001c0000aa0885061c10e02b9c5400015945e00229220030f014404904244802220105001008000005010600c96040041f480ddaa320005106780000f6e6062484c8a020109b04d03001944e001a2400449441ca0c01c80203ebd004711a90490e80002c351a2857001c080005a68638487c235044571b3e0868000e4011000cf2146183a800500030220182100c1d500a82bb5a0005100383803a1458000b401b500a909001400300005000001b07a2000a78a10000900172e04041b51f140430e02d0000000381200981b8096800100200000d80d0200d91580000000003aa2c05897001400d001c0290004400002c0510c00a0700049044d7830500e400086a1700260003800000020345c80007028406100000200038320289a1c59c12100c0a86a083810550001020000072a02800ad438086006808a0121b06100350e001510800a35005400700000010002716501819400000040000003082801b3e01580380020100217393f601ce01740001a3014144b40110000f8016002ae00083020168000500af18541d8890000080016401cb07010002e5000061818110b0180000218004188802c0173918000061c70186060010548001000050000901802d0004000005c6dd640c780080001522b6b85a20002401782416a0450004000000aec057003c08200a00281200001000055800e658000049ad0a44020001800100100070201515300003f86040007a0000f00bc0ae0e017020000308600af00110418000749a8bc342800cd4184580d10010000aa0e0038876180432c089ac2375b000964b8006185000401c51060004540d00100c2e9de8e001c500000000ac8182041858b820800f00b8001bc0078032140302b3c10004000850015c800a00880b00020076000a117580065f1400106008000828000b4d80000828000060d08b100c00016057000750e001200001002c0ac14900001400600481010000983000d44000384c118041400014b8002061c30008002cf00981ce080000b580109b18acf830001a0800092000a9000006006415e1c04a44004a40a0000a4af0000100000226c00166c0838e2541dc10c00fb9520ab1048000060010c31120800508000009e00f8501469000a0258d301c181515403906000000018051000818300b588648e00550c0288014100030a4230508000001e0c000003c0054a08009340c0020144005620ec3100005820e000006800000a20020050440083a0e200009400772081b486140af8c026063a29c001455202000035b7001700a24c00067240deaec4300080010000801800004000240088705544c5640000900e04953d1693c500c48000000003012f01000000d462c4895d600080004e860c700085202d8000000000004583301001e21041001a01380001001d0001d840000033000800ba20000b3ca0023140801b0179a2d4a5c021148d4121938800b814000001c003200c08b0e3c1ac000822e1806b497610c800e2058232380000054b0200620d37e016830000002000010818004010ca838a080170e24044963a1c3003e0259519683ac10a00000c0058200080000a38282697818034018803a0088000b0006021e7805d5c28012140004608490bc0c00500001863e319828204402a298e39066002e1801c8200c000000203b916101832468004033c0020000b54045029d235428b000018312718031e10482001488348000011ea17830000007ac01c00000003b01240010a001cf10a898000b805e68588c118013800c02e2e180000000006820001f8014080000028000980030000f4007001c00082651005c0c03f1c0d6c6160c00000e0102901000000002017e00014720e6ab1a001840000f830000d08524c000000000000acb9404000d201720382005531040120008001950400680005400070014000001380000020996fc1001802881620804c01510800000900aa280003625857a4d670f20260915c00a800000000a80c13f30000071aba284001410500001510000c8004401800001f8678000225a5c0020600c3f000412a00344a48754002000048398b800004046019e02980ae383820054830000021400100040000101080030504b85800608ddd000c1800010b8100028041e01805041829a0608000220c02e56023b900004365a0d70000154800000600024c000109c00000e08000105b0500b6a3f0e0801000000093859c9800302800601421340001012e80007630007bc180262802f0030840000c20004633c90000c4d809e400310c0d5b9a210002000289d0e02680000c00f000288000a800000b80103a08e0000040090d043000000300000ca240704000000008a0000036007030c00501b81a00000009030200041000a000000000fdc0eed8914e014990c00e446c004007c301053000117000003904006360139fb506688030000d81040002e6c00003000d28006b8000

def fld (T w i : ℕ) : ℕ := Nat.mod (Nat.div T (Nat.pow w i)) w

def sp (a : ℕ) : ℕ := fld spT 17592186044416 a
def tw (b : ℕ) : ℕ := fld twT 4294967296 b
def sw (z : ℕ) : ℕ := fld swT 4294967296 z
def ut (i : ℕ) : ℕ := fld utT 17592186044416 i
def uw (i : ℕ) : ℕ := fld uwT 4294967296 i
def tbw1 (i : ℕ) : ℕ := fld tbw1T 4294967296 i
def tbw2 (i : ℕ) : ℕ := fld tbw2T 4294967296 i
def ord1 (i : ℕ) : ℕ := fld ord1T 256 i
def wt (i : ℕ) : ℕ := fld wtT 18446744073709551616 i
def tb (T i : ℕ) : ℕ := fld T 17592186044416 i

/-! ## Kernel-evaluated checks

All functions below are written with the raw `Nat` primitives and force every intermediate
value, so that kernel evaluation works on literals throughout. -/

def letter (y x d : ℕ) : ℕ := cond (Nat.beq d 11) y (cond (Nat.beq d 12) x (sp (Nat.mod d 11)))

def evalW (y x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => idc
  | n + 1, w => force (Nat.div w 16) fun w' => force (evalW y x n w') fun r =>
      force (letter y x (Nat.mod w 16)) fun a => mulc a r

def wA (S s t : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 0 t) 11)) s) 11) (Nat.pow 16 (dg S 0)))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 1 t) 11)) s) 11) (Nat.pow 16 (dg S 1))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 2 t) 11)) s) 11) (Nat.pow 16 (dg S 2))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 3 t) 11)) s) 11) (Nat.pow 16 (dg S 3))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 4 t) 11)) s) 11) (Nat.pow 16 (dg S 4))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 5 t) 11)) s) 11) (Nat.pow 16 (dg S 5))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 6 t) 11)) s) 11) (Nat.pow 16 (dg S 6))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 7 t) 11)) s) 11) (Nat.pow 16 (dg S 7))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 8 t) 11)) s) 11) (Nat.pow 16 (dg S 8))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 9 t) 11)) s) 11) (Nat.pow 16 (dg S 9))))
    (Nat.mul (Nat.mod (Nat.add (dg S (Nat.mod (Nat.add 10 t) 11)) s) 11) (Nat.pow 16 (dg S 10)))

theorem wA_def (S s t : ℕ) : wA S s t =
    (dg S ((0 + t) % 11) + s) % 11 * 16 ^ dg S 0
    + (dg S ((1 + t) % 11) + s) % 11 * 16 ^ dg S 1
    + (dg S ((2 + t) % 11) + s) % 11 * 16 ^ dg S 2
    + (dg S ((3 + t) % 11) + s) % 11 * 16 ^ dg S 3
    + (dg S ((4 + t) % 11) + s) % 11 * 16 ^ dg S 4
    + (dg S ((5 + t) % 11) + s) % 11 * 16 ^ dg S 5
    + (dg S ((6 + t) % 11) + s) % 11 * 16 ^ dg S 6
    + (dg S ((7 + t) % 11) + s) % 11 * 16 ^ dg S 7
    + (dg S ((8 + t) % 11) + s) % 11 * 16 ^ dg S 8
    + (dg S ((9 + t) % 11) + s) % 11 * 16 ^ dg S 9
    + (dg S ((10 + t) % 11) + s) % 11 * 16 ^ dg S 10 := rfl

def stepA (S o : ℕ) : Bool :=
  force (Nat.div o 11) fun s => force (Nat.mod o 11) fun t => jtAll (wA S s t)

def scanA (S : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => (force (ord1 n) fun o => stepA S o) || scanA S n

def hintA (S : ℕ) : Bool :=
  force (Nat.land (Nat.shiftRight hAT (Nat.mul 7 (Nat.mod S 32003))) 127) fun o => stepA S o

def sp2 (S a b a' b' : ℕ) : Bool :=
  force (wA S a b) fun p => force (wA S a' b') fun q => jtAll (mulc p q)

def specA (S : ℕ) : Bool :=
  sp2 S 4 8 9 4 ||
    sp2 S 5 4 3 2 ||
    sp2 S 6 1 9 8 ||
    sp2 S 9 8 1 10

def idx3 (g : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul (dg g 1) 121) (Nat.mul (dg g 2) 11)) (dg g 3)

def tblM (u : ℕ) : Bool := Nat.beq (evalW u u 9 (wt (idx3 u))) lc

def tblA (S : ℕ) : Bool :=
  force (wA S 10 1) fun u => tblM u ||
    force (mulc kc u) fun v => force (mulc v kc) fun u2 => tblM u2

def leafA (S : ℕ) : Bool := Nat.beq S idc || hintA S || scanA S 100 || specA S || tblA S

def ap3 (S p0 p1 p2 : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.add (dg S p2) (dg S p0)) 11) (Nat.mod (Nat.mul 2 (dg S p1)) 11)

def pl3 (S : ℕ) : Bool :=
  ap3 S 1 2 3

def pl4 (S : ℕ) : Bool :=
  ap3 S 2 3 4 ||
    ap3 S 0 2 4

def pl5 (S : ℕ) : Bool :=
  ap3 S 3 4 5 ||
    ap3 S 1 3 5

def pl6 (S : ℕ) : Bool :=
  ap3 S 4 5 6 ||
    ap3 S 2 4 6 ||
    ap3 S 0 3 6 ||
    ap3 S 1 6 0 ||
    ap3 S 6 0 5

def pl7 (S : ℕ) : Bool :=
  ap3 S 5 6 7 ||
    ap3 S 3 5 7 ||
    ap3 S 1 4 7 ||
    ap3 S 3 7 0 ||
    ap3 S 7 0 4 ||
    ap3 S 2 7 1 ||
    ap3 S 7 1 6

def pl8 (S : ℕ) : Bool :=
  ap3 S 6 7 8 ||
    ap3 S 4 6 8 ||
    ap3 S 2 5 8 ||
    ap3 S 5 8 0 ||
    ap3 S 8 0 3 ||
    ap3 S 0 4 8 ||
    ap3 S 4 8 1 ||
    ap3 S 8 1 5 ||
    ap3 S 3 8 2 ||
    ap3 S 8 2 7

def pl9 (S : ℕ) : Bool :=
  ap3 S 7 8 9 ||
    ap3 S 5 7 9 ||
    ap3 S 7 9 0 ||
    ap3 S 9 0 2 ||
    ap3 S 3 6 9 ||
    ap3 S 6 9 1 ||
    ap3 S 9 1 4 ||
    ap3 S 1 5 9 ||
    ap3 S 5 9 2 ||
    ap3 S 9 2 6 ||
    ap3 S 4 9 3 ||
    ap3 S 9 3 8

def pl10 (S : ℕ) : Bool :=
  ap3 S 8 9 10 ||
    ap3 S 9 10 0 ||
    ap3 S 10 0 1 ||
    ap3 S 6 8 10 ||
    ap3 S 8 10 1 ||
    ap3 S 10 1 3 ||
    ap3 S 4 7 10 ||
    ap3 S 7 10 2 ||
    ap3 S 10 2 5 ||
    ap3 S 2 6 10 ||
    ap3 S 6 10 3 ||
    ap3 S 10 3 7 ||
    ap3 S 0 5 10 ||
    ap3 S 5 10 4 ||
    ap3 S 10 4 9


def prF : ℕ → ℕ → Bool
  | 0, S => pl9 S
  | 1, S => pl8 S
  | 2, S => pl7 S
  | 3, S => pl6 S
  | 4, S => pl5 S
  | 5, S => pl4 S
  | 6, S => pl3 S
  | _, _ => false

def leafF (S : ℕ) : Bool := pl10 S || leafA S

def noPr (_ _ : ℕ) : Bool := false

def stepB (P i : ℕ) : Bool := force (ut i) fun u => jtAll (mulc u P)

def scanB (P : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => stepB P n || scanB P n

def hintB (P : ℕ) : Bool :=
  force (Nat.mod (Nat.land (Nat.shiftRight hBT (Nat.mul 7 (Nat.mod P 32003))) 127) 95) fun i => stepB P i

def tblB (P : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => (Nat.beq (evalW lc P 7 (tbw1 n)) mc && Nat.beq (evalW lc mc 7 (tbw2 n)) P) || tblB P n

def leafB (P : ℕ) : Bool := Nat.beq P idc || hintB P || scanB P 95 || tblB P 15

def tbit (m x : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 x)) 2) 1

def cnd (f : ℕ → Bool) (avail x : ℕ) : Bool := cond (tbit avail x) (f x) true

def cands9 (f : ℕ → Bool) (avail : ℕ) : Bool :=
  cnd f avail 2 && cnd f avail 3 && cnd f avail 4 && cnd f avail 5 && cnd f avail 6
    && cnd f avail 7 && cnd f avail 8 && cnd f avail 9 && cnd f avail 10

def search (leaf : ℕ → Bool) (prune : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => leaf acc
  | k + 1, avail, acc =>
    prune k acc || cands9 (fun x =>
      force (Nat.add acc (Nat.mul x (Nat.pow 16 (Nat.sub 10 k)))) fun acc' =>
      force (Nat.xor avail (Nat.pow 2 x)) fun av' => search leaf prune k av' acc') avail

def mem (T c0 : ℕ) : Bool :=
  force c0 fun c => force (mulc (sp (Nat.mod (Nat.sub 11 (dg c 0)) 11)) c) fun g0 =>
    Nat.beq (tb T (idx3 g0)) g0

def closA (T y x e : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 => (force (mulc (sp a) e) fun g =>
      mem T (mulc (sp 1) g) && mem T (mulc (sp 10) g) && mem T (mulc y g) && mem T (mulc x g))
      && closA T y x e a

def closR (T y x lo : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => (force (tb T (Nat.add lo i)) fun e => Nat.beq e 0 || closA T y x e 11)
      && closR T y x lo i

/-! ## The named permutations -/

def lam : Perm (Fin 11) := swap 2 3 * swap 4 6 * swap 5 8 * swap 7 10
def mu : Perm (Fin 11) := swap 3 9 * swap 4 7 * swap 5 6 * swap 8 10
def kap : Perm (Fin 11) := swap 1 10 * swap 2 9 * swap 3 8 * swap 4 7 * swap 5 6
def c3 : Perm (Fin 11) := swap 0 1 * swap 1 2

theorem enc_one : enc 1 = idc := by decide +kernel
theorem enc_l : enc lam = lc := by decide +kernel
theorem enc_m : enc mu = mc := by decide +kernel
theorem enc_kap : enc kap = kc := by decide +kernel
theorem enc_c3 : enc c3 = c3c := by decide +kernel
theorem sp_enc : ∀ a : Fin 11, sp a.val = enc (sigma ^ a.val) := by decide +kernel

theorem sp_pow (n : ℕ) (hn : n < 11) : sp n = enc (sigma ^ n) := sp_enc ⟨n, hn⟩

theorem lam_sq : lam * lam = 1 := enc_inj (by decide +kernel)
theorem mu_sq : mu * mu = 1 := enc_inj (by decide +kernel)
theorem kap_sq : kap * kap = 1 := enc_inj (by decide +kernel)
theorem kap_sigma : kap * sigma * kap = sigma ^ 10 := enc_inj (by decide +kernel)
theorem kap_eq : kap = aff 10 0 := enc_inj (by decide +kernel)
theorem kap_inv : kap⁻¹ = kap := inv_eq_of_mul_eq_one_left kap_sq
theorem sigma_inv : sigma⁻¹ = sigma ^ 10 :=
  inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact sigma_pow_eleven)

theorem dgc (c : Perm (Fin 11)) (i : ℕ) (hi : i < 11) : dg (enc c) i = (c ⟨i, hi⟩).val :=
  dg_enc c ⟨i, hi⟩

theorem dg_lt16 (S i : ℕ) : dg S i < 16 := Nat.mod_lt _ (by norm_num)

theorem enc_ne_zero (g : Perm (Fin 11)) : enc g ≠ 0 := by
  intro e
  have z : ∀ i, dg 0 i = 0 := fun i => by rw [dg_def]; simp
  have a0 := dg_enc g 0
  have a1 := dg_enc g 1
  rw [e, z] at a0 a1
  exact absurd (g.injective (Fin.ext (a0.symm.trans a1))) (by decide)

/-! ## Words over the generators -/

theorem letter_y (y x d : ℕ) (h : Nat.beq d 11 = true) : letter y x d = y := by
  unfold letter; rw [h, cond_true]

theorem letter_x (y x d : ℕ) (h1 : Nat.beq d 11 = false) (h2 : Nat.beq d 12 = true) :
    letter y x d = x := by
  unfold letter; rw [h1, h2, cond_false, cond_true]

theorem letter_s (y x d : ℕ) (h1 : Nat.beq d 11 = false) (h2 : Nat.beq d 12 = false) :
    letter y x d = sp (Nat.mod d 11) := by
  unfold letter; rw [h1, h2, cond_false, cond_false]

theorem letter_mem (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) {Y X : Perm (Fin 11)}
    (hY : Y ∈ K) (hX : X ∈ K) (d : ℕ) : ∃ a ∈ K, enc a = letter (enc Y) (enc X) d := by
  cases h1 : Nat.beq d 11
  · cases h2 : Nat.beq d 12
    · rw [letter_s _ _ _ h1 h2]
      exact ⟨sigma ^ (Nat.mod d 11), K.pow_mem hs _,
        (sp_pow (Nat.mod d 11) (Nat.mod_lt _ (by norm_num))).symm⟩
    · rw [letter_x _ _ _ h1 h2]
      exact ⟨X, hX, Eq.refl (enc X)⟩
  · rw [letter_y _ _ _ h1]
    exact ⟨Y, hY, Eq.refl (enc Y)⟩

theorem evalW_succ (y x n w : ℕ) :
    evalW y x (n + 1) w = mulc (letter y x (w % 16)) (evalW y x n (w / 16)) := by
  show (force (Nat.div w 16) fun w' => force (evalW y x n w') fun r =>
      force (letter y x (Nat.mod w 16)) fun a => mulc a r) = _
  simp only [force_eq]
  rfl

theorem evalW_mem (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) {Y X : Perm (Fin 11)}
    (hY : Y ∈ K) (hX : X ∈ K) : ∀ n w, ∃ g ∈ K, enc g = evalW (enc Y) (enc X) n w := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨1, K.one_mem, enc_one⟩
  | succ n ih =>
    intro w
    obtain ⟨g, hg, e⟩ := ih (w / 16)
    obtain ⟨a, ha, ea⟩ := letter_mem K hs hY hX (w % 16)
    exact ⟨a * g, K.mul_mem ha hg, by rw [evalW_succ, ← mulc_enc, ea, e]⟩

/-! ## The depth-first enumeration is exhaustive -/

def pre (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pre d n + d n * 16 ^ n

theorem pre_enc (c : Perm (Fin 11)) : pre (dg (enc c)) 11 = enc c := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := dg_enc_aux c
  simp only [pre, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  simp only [enc, Nat.reducePow, mul_one, zero_add]

theorem pre_lt (d : ℕ → ℕ) (hd : ∀ i, d i < 16) : ∀ n, pre d n < 16 ^ n := by
  intro n
  induction n with
  | zero => show 0 < 16 ^ 0; norm_num
  | succ n ih =>
    show pre d n + d n * 16 ^ n < 16 ^ (n + 1)
    have h1 : d n * 16 ^ n ≤ 15 * 16 ^ n := Nat.mul_le_mul_right _ (by have := hd n; omega)
    rw [pow_succ]
    omega

theorem dg_pre (d : ℕ → ℕ) (hd : ∀ i, d i < 16) : ∀ n i, i < n → dg (pre d n) i = d i := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi
    show (pre d n + d n * 16 ^ n) / 16 ^ i % 16 = d i
    have hpos : 0 < 16 ^ i := Nat.pos_of_ne_zero (pow_ne_zero i (by norm_num))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have e : d n * 16 ^ n = (d n * 16 ^ (n - i - 1) * 16) * 16 ^ i := by
        have : 16 ^ n = 16 ^ (n - i - 1) * 16 * 16 ^ i := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [this]; ring
      rw [e, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih i h
    · rw [h, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (pow_ne_zero n (by norm_num))),
        Nat.div_eq_of_lt (pre_lt d hd n), Nat.zero_add]
      exact Nat.mod_eq_of_lt (hd n)

theorem tbit_eq (m x : ℕ) : tbit m x = m.testBit x := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  show Nat.beq (m / 2 ^ x % 2) 1 = decide (m / 2 ^ x % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ x) with h | h <;> rw [h] <;> rfl

def AvInv (avail : ℕ) (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ x, 2 ≤ x → x ≤ 10 → (tbit avail x = true ↔ ∀ i, i < n → d i ≠ x)

theorem avInv_step {avail : ℕ} {d : ℕ → ℕ} {n : ℕ} (hf : ∀ i, i < n → d i ≠ d n)
    (h2 : 2 ≤ d n) (h10 : d n ≤ 10) (h : AvInv avail d n) :
    AvInv (avail ^^^ 2 ^ d n) d (n + 1) := by
  intro x hx2 hx10
  have h' := h x hx2 hx10
  rw [tbit_eq] at h'
  rw [tbit_eq, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : d n = x
  · have hb : avail.testBit x = true := h'.2 (e ▸ hf)
    rw [hb]
    constructor
    · intro hh; simp [e] at hh
    · intro hh; exact absurd e (hh n (Nat.lt_succ_self n))
  · rw [decide_eq_false e, Bool.xor_false, h']
    constructor
    · intro hh i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact hh i h1
      · rw [h1]; exact e
    · intro hh i hi; exact hh i (Nat.lt_succ_of_lt hi)

theorem cands9_spec (f : ℕ → Bool) (avail : ℕ) (h : cands9 f avail = true) (x : ℕ)
    (h2 : 2 ≤ x) (h10 : x ≤ 10) (hb : tbit avail x = true) : f x = true := by
  simp only [cands9, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k2, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩ := h
  have key : ∀ y, cnd f avail y = true → tbit avail y = true → f y = true := by
    intro y hc hy
    unfold cnd at hc
    rw [hy] at hc
    exact hc
  interval_cases x
  exacts [key 2 k2 hb, key 3 k3 hb, key 4 k4 hb, key 5 k5 hb, key 6 k6 hb, key 7 k7 hb,
    key 8 k8 hb, key 9 k9 hb, key 10 k10 hb]

theorem search_succ (leaf : ℕ → Bool) (prune : ℕ → ℕ → Bool) (k avail acc : ℕ) :
    search leaf prune (k + 1) avail acc = (prune k acc || cands9 (fun x =>
      search leaf prune k (avail ^^^ 2 ^ x) (acc + x * 16 ^ (10 - k))) avail) := by
  show (prune k acc || cands9 (fun x =>
      force (Nat.add acc (Nat.mul x (Nat.pow 16 (Nat.sub 10 k)))) fun acc' =>
      force (Nat.xor avail (Nat.pow 2 x)) fun av' => search leaf prune k av' acc') avail) = _
  simp only [force_eq]
  rfl

theorem search_sound (leaf : ℕ → Bool) (prune : ℕ → ℕ → Bool) (d : ℕ → ℕ)
    (hinj : ∀ i j, i < j → j < 11 → d i ≠ d j)
    (hr : ∀ i, 2 ≤ i → i < 11 → 2 ≤ d i ∧ d i ≤ 10) :
    ∀ k avail, k ≤ 9 → AvInv avail d (11 - k) →
      search leaf prune k avail (pre d (11 - k)) = true →
      leaf (pre d 11) = true ∨ ∃ j, j ≤ 10 ∧ prune (10 - j) (pre d j) = true := by
  intro k
  induction k with
  | zero => intro avail _ _ h; exact Or.inl h
  | succ k ih =>
    intro avail hk hav h
    have e1 : 11 - (k + 1) = 10 - k := by omega
    have e2 : 11 - k = (10 - k) + 1 := by omega
    rw [e1] at hav h
    rw [search_succ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr ⟨10 - k, by omega, by rw [show 10 - (10 - k) = k by omega]; exact h⟩
    · obtain ⟨h2, h10⟩ := hr (10 - k) (by omega) (by omega)
      have hf : ∀ i, i < 10 - k → d i ≠ d (10 - k) := fun i hi => hinj i (10 - k) hi (by omega)
      have hb : tbit avail (d (10 - k)) = true := (hav _ h2 h10).2 hf
      have h3 := cands9_spec _ _ h (d (10 - k)) h2 h10 hb
      exact ih (avail ^^^ 2 ^ d (10 - k)) (by omega)
        (by rw [e2]; exact avInv_step hf h2 h10 hav) (by rw [e2]; exact h3)

theorem dinj (c : Perm (Fin 11)) :
    ∀ i j, i < j → j < 11 → dg (enc c) i ≠ dg (enc c) j := by
  intro i j hij hj e
  rw [dgc c i (by omega), dgc c j hj] at e
  have : i = j := Fin.val_eq_of_eq (c.injective (Fin.ext e))
  omega

theorem drange (c : Perm (Fin 11)) (h0 : c 0 = 0) (h1 : c 1 = 1) :
    ∀ i, 2 ≤ i → i < 11 → 2 ≤ dg (enc c) i ∧ dg (enc c) i ≤ 10 := by
  intro i h2 hi
  rw [dgc c i hi]
  have hlt := (c ⟨i, hi⟩).isLt
  have n0 : (c ⟨i, hi⟩).val ≠ 0 := by
    intro e
    have e' : c ⟨i, hi⟩ = c 0 := by rw [h0]; exact Fin.ext e
    have : i = 0 := Fin.val_eq_of_eq (c.injective e')
    omega
  have n1 : (c ⟨i, hi⟩).val ≠ 1 := by
    intro e
    have e' : c ⟨i, hi⟩ = c 1 := by rw [h1]; exact Fin.ext e
    have : i = 1 := Fin.val_eq_of_eq (c.injective e')
    omega
  omega

theorem core_sound (leaf : ℕ → Bool) (prune : ℕ → ℕ → Bool) (c : Perm (Fin 11))
    (h0 : c 0 = 0) (h1 : c 1 = 1) (k : ℕ) (hk : k ≤ 9) (avail : ℕ)
    (hav : AvInv avail (dg (enc c)) (11 - k))
    (h : search leaf prune k avail (pre (dg (enc c)) (11 - k)) = true) :
    leaf (enc c) = true ∨ ∃ j, j ≤ 10 ∧ prune (10 - j) (pre (dg (enc c)) j) = true := by
  have := search_sound leaf prune (dg (enc c)) (dinj c) (drange c h0 h1) k avail hk hav h
  rwa [pre_enc] at this

theorem av_two (c : Perm (Fin 11)) (h0 : c 0 = 0) (h1 : c 1 = 1) :
    AvInv 2044 (dg (enc c)) 2 := by
  intro x hx2 hx10
  have hb : tbit 2044 x = true := by interval_cases x <;> rfl
  rw [hb]
  refine ⟨fun _ i hi => ?_, fun _ => rfl⟩
  have d0 : dg (enc c) 0 = 0 := by rw [dgc c 0 (by norm_num)]; exact congrArg Fin.val h0
  have d1 : dg (enc c) 1 = 1 := by rw [dgc c 1 (by norm_num)]; exact congrArg Fin.val h1
  interval_cases i
  · rw [d0]; omega
  · rw [d1]; omega

theorem av_succ (c : Perm (Fin 11)) (h0 : c 0 = 0) (h1 : c 1 = 1) {avail : ℕ} (x : Fin 11)
    (hx : 2 ≤ x.val) (h : AvInv avail (dg (enc c)) x.val) :
    AvInv (avail ^^^ 2 ^ (c x).val) (dg (enc c)) (x.val + 1) := by
  have e : dg (enc c) x.val = (c x).val := dg_enc c x
  rw [← e]
  exact avInv_step (fun i hi => dinj c i x.val hi x.isLt) (drange c h0 h1 x.val hx x.isLt).1
    (drange c h0 h1 x.val hx x.isLt).2 h

theorem chunk4 (leaf : ℕ → Bool) (prune : ℕ → ℕ → Bool) (c : Perm (Fin 11))
    (h0 : c 0 = 0) (h1 : c 1 = 1)
    (h : search leaf prune 7 (2044 ^^^ 2 ^ (c 2).val ^^^ 2 ^ (c 3).val)
      (16 + (c 2).val * 256 + (c 3).val * 4096) = true) :
    leaf (enc c) = true ∨ ∃ j, j ≤ 10 ∧ prune (10 - j) (pre (dg (enc c)) j) = true := by
  have a4 := av_succ c h0 h1 3 (by decide) (av_succ c h0 h1 2 (by decide) (av_two c h0 h1))
  have hp : pre (dg (enc c)) 4 = 16 + (c 2).val * 256 + (c 3).val * 4096 := by
    have d0 : dg (enc c) 0 = 0 := by rw [dgc c 0 (by norm_num)]; exact congrArg Fin.val h0
    have d1 : dg (enc c) 1 = 1 := by rw [dgc c 1 (by norm_num)]; exact congrArg Fin.val h1
    have d2 : dg (enc c) 2 = (c 2).val := dg_enc c 2
    have d3 : dg (enc c) 3 = (c 3).val := dg_enc c 3
    simp only [pre, d0, d1, d2, d3]
    norm_num
  refine core_sound leaf prune c h0 h1 7 (by norm_num) _ a4 ?_
  show search leaf prune 7 _ (pre (dg (enc c)) 4) = true
  rw [hp]
  exact h

theorem chunk5 (leaf : ℕ → Bool) (prune : ℕ → ℕ → Bool) (c : Perm (Fin 11))
    (h0 : c 0 = 0) (h1 : c 1 = 1)
    (h : search leaf prune 6 (2044 ^^^ 2 ^ (c 2).val ^^^ 2 ^ (c 3).val ^^^ 2 ^ (c 4).val)
      (16 + (c 2).val * 256 + (c 3).val * 4096 + (c 4).val * 65536) = true) :
    leaf (enc c) = true ∨ ∃ j, j ≤ 10 ∧ prune (10 - j) (pre (dg (enc c)) j) = true := by
  have a5 := av_succ c h0 h1 4 (by decide)
    (av_succ c h0 h1 3 (by decide) (av_succ c h0 h1 2 (by decide) (av_two c h0 h1)))
  have hp : pre (dg (enc c)) 5
      = 16 + (c 2).val * 256 + (c 3).val * 4096 + (c 4).val * 65536 := by
    have d0 : dg (enc c) 0 = 0 := by rw [dgc c 0 (by norm_num)]; exact congrArg Fin.val h0
    have d1 : dg (enc c) 1 = 1 := by rw [dgc c 1 (by norm_num)]; exact congrArg Fin.val h1
    have d2 : dg (enc c) 2 = (c 2).val := dg_enc c 2
    have d3 : dg (enc c) 3 = (c 3).val := dg_enc c 3
    have d4 : dg (enc c) 4 = (c 4).val := dg_enc c 4
    simp only [pre, d0, d1, d2, d3, d4]
    norm_num
  refine core_sound leaf prune c h0 h1 6 (by norm_num) _ a5 ?_
  show search leaf prune 6 _ (pre (dg (enc c)) 5) = true
  rw [hp]
  exact h

/-! ## Arithmetic progressions -/

def APfree (c : Perm (Fin 11)) : Prop :=
  ∀ p0 p1 p2 : Fin 11, p1 ≠ p0 → p2 + p0 = 2 * p1 → c p2 + c p0 ≠ 2 * c p1

theorem ap3_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : n ≤ 11)
    (p0 p1 p2 : ℕ) (h0 : p0 < n) (h1 : p1 < n) (h2 : p2 < n) (hne : p1 ≠ p0)
    (hap : (p2 + p0) % 11 = 2 * p1 % 11)
    (h : ap3 (pre (dg (enc c)) n) p0 p1 p2 = true) : False := by
  have hd : ∀ i, dg (enc c) i < 16 := fun i => dg_lt16 _ i
  have e0 := dg_pre _ hd n p0 h0
  have e1 := dg_pre _ hd n p1 h1
  have e2 := dg_pre _ hd n p2 h2
  have h' : (dg (pre (dg (enc c)) n) p2 + dg (pre (dg (enc c)) n) p0) % 11
      = 2 * dg (pre (dg (enc c)) n) p1 % 11 := Nat.eq_of_beq_eq_true h
  rw [e0, e1, e2, dgc c p0 (by omega), dgc c p1 (by omega), dgc c p2 (by omega)] at h'
  refine hfree ⟨p0, by omega⟩ ⟨p1, by omega⟩ ⟨p2, by omega⟩
    (fun e => hne (Fin.val_eq_of_eq e)) (Fin.ext ?_) (Fin.ext ?_)
  · rw [Fin.val_add, Fin.val_mul]
    exact hap
  · rw [Fin.val_add, Fin.val_mul]
    exact h'

/-! ## Soundness of the leaf tests -/

def Has3 (K : Subgroup (Perm (Fin 11))) : Prop := ∃ g ∈ K, g.IsThreeCycle

theorem has3_of_jt (K : Subgroup (Perm (Fin 11))) (g : Perm (Fin 11)) (hg : g ∈ K)
    (h : jtAll (enc g) = true) : Has3 K := by
  obtain ⟨e, he⟩ := jt_sound g h
  exact ⟨g ^ e, K.pow_mem hg e, he⟩

theorem wA_enc (c : Perm (Fin 11)) (s t : ℕ) :
    wA (enc c) s t = enc (sigma ^ s * (c * sigma ^ t * c⁻¹)) := by
  have h : ∀ k : Fin 11, ((sigma ^ s * (c * sigma ^ t * c⁻¹)) (c k)).val * 16 ^ (c k).val
      = (fun n => (dg (enc c) ((n + t) % 11) + s) % 11 * 16 ^ dg (enc c) n) k.val := by
    intro k
    have e1 : (sigma ^ s * (c * sigma ^ t * c⁻¹)) (c k) = c (k + (t : Fin 11)) + (s : Fin 11) := by
      simp only [Perm.mul_apply, sigma_pow_apply]
      rw [show c⁻¹ (c k) = k from c.symm_apply_apply k]
    have e2 : dg (enc c) ((k.val + t) % 11) = (c (k + (t : Fin 11))).val := by
      have := dg_enc c (k + (t : Fin 11))
      rwa [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod] at this
    show _ = (dg (enc c) ((k.val + t) % 11) + s) % 11 * 16 ^ dg (enc c) k.val
    rw [e1, e2, dg_enc, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  have hR : enc (sigma ^ s * (c * sigma ^ t * c⁻¹))
      = ∑ k : Fin 11, (fun n => (dg (enc c) ((n + t) % 11) + s) % 11 * 16 ^ dg (enc c) n) k.val := by
    rw [enc_sum (sigma ^ s * (c * sigma ^ t * c⁻¹))]
    refine Eq.trans (Equiv.sum_comp c
      (fun i : Fin 11 => ((sigma ^ s * (c * sigma ^ t * c⁻¹)) i).val * 16 ^ i.val)).symm ?_
    exact Finset.sum_congr rfl fun k _ => h k
  rw [hR, sum_fin11 (fun n => (dg (enc c) ((n + t) % 11) + s) % 11 * 16 ^ dg (enc c) n), wA_def]

theorem wA_mem (c : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (ht : c * sigma * c⁻¹ ∈ K) (s t : ℕ) : ∃ g ∈ K, enc g = wA (enc c) s t :=
  ⟨sigma ^ s * (c * sigma ^ t * c⁻¹),
    K.mul_mem (K.pow_mem hs s) (by rw [← conj_pow]; exact K.pow_mem ht t), (wA_enc c s t).symm⟩

theorem stepA_sound (c : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (ht : c * sigma * c⁻¹ ∈ K) (o : ℕ) (h : stepA (enc c) o = true) : Has3 K := by
  simp only [stepA, force_eq] at h
  obtain ⟨g, hg, e⟩ := wA_mem c K hs ht (Nat.div o 11) (Nat.mod o 11)
  rw [← e] at h
  exact has3_of_jt K g hg h

theorem scanA_sound (c : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (ht : c * sigma * c⁻¹ ∈ K) : ∀ n, scanA (enc c) n = true → Has3 K := by
  intro n
  induction n with
  | zero => intro h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro h
    simp only [scanA, force_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact stepA_sound c K hs ht _ h
    · exact ih h

theorem sp2_sound (c : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (ht : c * sigma * c⁻¹ ∈ K) (a b a' b' : ℕ) (h : sp2 (enc c) a b a' b' = true) : Has3 K := by
  simp only [sp2, force_eq] at h
  obtain ⟨g1, hg1, e1⟩ := wA_mem c K hs ht a b
  obtain ⟨g2, hg2, e2⟩ := wA_mem c K hs ht a' b'
  rw [← e1, ← e2, mulc_enc] at h
  exact has3_of_jt K (g1 * g2) (K.mul_mem hg1 hg2) h

theorem tblM_sound (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) (U : Perm (Fin 11))
    (hU : U ∈ K) (h : tblM (enc U) = true) : lam ∈ K := by
  obtain ⟨g, hg, e⟩ := evalW_mem K hs hU hU 9 (wt (idx3 (enc U)))
  have e' : enc g = enc lam := by rw [e, enc_l]; exact Nat.eq_of_beq_eq_true h
  rw [← enc_inj e']
  exact hg

theorem mem_cj (g y : Perm (Fin 11)) (H : Subgroup (Perm (Fin 11))) :
    y ∈ Subgroup.map (MulAut.conj g) H ↔ g⁻¹ * y * g ∈ H := by
  simp only [Subgroup.mem_map, MonoidHom.coe_coe, MulAut.conj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : g⁻¹ * (g * x * g⁻¹) * g = x := by simp [mul_assoc]
    rw [e]
    exact hx
  · intro h
    exact ⟨g⁻¹ * y * g, h, by simp [mul_assoc]⟩

theorem tblM_conj (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) (U : Perm (Fin 11))
    (hU : U ∈ K) (h : tblM (enc (kap * U * kap)) = true) : kap * lam * kap⁻¹ ∈ K := by
  have hs' : sigma ∈ Subgroup.map (MulAut.conj kap) K := by
    rw [mem_cj, kap_inv, kap_sigma]
    exact K.pow_mem hs 10
  have hU' : kap * U * kap ∈ Subgroup.map (MulAut.conj kap) K := by
    rw [mem_cj, kap_inv]
    have e : kap * (kap * U * kap) * kap = kap * kap * U * (kap * kap) := by
      simp only [mul_assoc]
    rw [e, kap_sq, one_mul, mul_one]
    exact hU
  have h2 := tblM_sound _ hs' _ hU' h
  rw [mem_cj, kap_inv] at h2
  rw [kap_inv]
  exact h2

theorem tblA_sound (c : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (ht : c * sigma * c⁻¹ ∈ K) (h : tblA (enc c) = true) :
    lam ∈ K ∨ kap * lam * kap⁻¹ ∈ K := by
  have hU : sigma ^ 10 * (c * sigma ^ 1 * c⁻¹) ∈ K :=
    K.mul_mem (K.pow_mem hs 10) (by rw [pow_one]; exact ht)
  simp only [tblA, force_eq, Bool.or_eq_true] at h
  rw [wA_enc c 10 1] at h
  rcases h with h | h
  · exact Or.inl (tblM_sound K hs _ hU h)
  · rw [← enc_kap, mulc_enc, mulc_enc] at h
    exact Or.inr (tblM_conj K hs _ hU h)

theorem leafA_sound (c : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (ht : c * sigma * c⁻¹ ∈ K) (h : leafA (enc c) = true) :
    c = 1 ∨ Has3 K ∨ lam ∈ K ∨ kap * lam * kap⁻¹ ∈ K := by
  simp only [leafA, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (enc_inj (by rw [enc_one]; exact Nat.eq_of_beq_eq_true h))
  · right; left
    simp only [hintA, force_eq] at h
    exact stepA_sound c K hs ht _ h
  · exact Or.inr (Or.inl (scanA_sound c K hs ht 100 h))
  · right; left
    simp only [specA, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h <;> exact sp2_sound c K hs ht _ _ _ _ h
  · exact Or.inr (Or.inr (tblA_sound c K hs ht h))

/-! ## The groups `PSL(2,11)` and `M11` as closures, and the second leaf test -/

def Lg : Subgroup (Perm (Fin 11)) := Subgroup.closure {sigma, lam, lam}
def Mg : Subgroup (Perm (Fin 11)) := Subgroup.closure {sigma, lam, mu}

theorem sigma_mem_L : sigma ∈ Lg := Subgroup.subset_closure (by simp)
theorem lam_mem_L : lam ∈ Lg := Subgroup.subset_closure (by simp)
theorem sigma_mem_M : sigma ∈ Mg := Subgroup.subset_closure (by simp)
theorem lam_mem_M : lam ∈ Mg := Subgroup.subset_closure (by simp)
theorem mu_mem_M : mu ∈ Mg := Subgroup.subset_closure (by simp)

theorem L_le (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) (hl : lam ∈ K) : Lg ≤ K :=
  (Subgroup.closure_le K).2 (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)

theorem M_le (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) (hl : lam ∈ K) (hm : mu ∈ K) :
    Mg ≤ K :=
  (Subgroup.closure_le K).2 (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)

theorem L_le_M : Lg ≤ Mg := L_le Mg sigma_mem_M lam_mem_M

theorem utOK : ∀ i : Fin 95, ut i.val = evalW lc lc 7 (uw i.val) := by decide +kernel

theorem ut_mem (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) (hl : lam ∈ K) (i : ℕ)
    (hi : i < 95) : ∃ g ∈ K, enc g = ut i := by
  obtain ⟨g, hg, e⟩ := evalW_mem K hs hl hl 7 (uw i)
  exact ⟨g, hg, by rw [e, enc_l]; exact (utOK ⟨i, hi⟩).symm⟩

theorem stepB_sound (P : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (hl : lam ∈ K) (hP : P ∈ K) (i : ℕ) (hi : i < 95) (h : stepB (enc P) i = true) :
    Has3 K := by
  simp only [stepB, force_eq] at h
  obtain ⟨g, hg, e⟩ := ut_mem K hs hl i hi
  rw [← e, mulc_enc] at h
  exact has3_of_jt K (g * P) (K.mul_mem hg hP) h

theorem scanB_sound (P : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (hl : lam ∈ K) (hP : P ∈ K) : ∀ n, n ≤ 95 → scanB (enc P) n = true → Has3 K := by
  intro n
  induction n with
  | zero => intro _ h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro hn h
    simp only [scanB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact stepB_sound P K hs hl hP n (by omega) h
    · exact ih (by omega) h

theorem tblB_sound (P : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (hl : lam ∈ K) (hP : P ∈ K) : ∀ n, tblB (enc P) n = true → mu ∈ K ∧ P ∈ Mg := by
  intro n
  induction n with
  | zero => intro h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro h
    simp only [tblB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · obtain ⟨g, hg, e⟩ := evalW_mem K hs hl hP 7 (tbw1 n)
      rw [enc_l] at e
      have eg : g = mu := enc_inj (e.trans ((Nat.eq_of_beq_eq_true h1).trans enc_m.symm))
      obtain ⟨g', hg', e'⟩ := evalW_mem Mg sigma_mem_M lam_mem_M mu_mem_M 7 (tbw2 n)
      rw [enc_l, enc_m] at e'
      have eg' : g' = P := enc_inj (e'.trans (Nat.eq_of_beq_eq_true h2))
      exact ⟨eg ▸ hg, eg' ▸ hg'⟩
    · exact ih h

theorem leafB_sound (P : Perm (Fin 11)) (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K)
    (hl : lam ∈ K) (hP : P ∈ K) (h : leafB (enc P) = true) :
    P = 1 ∨ Has3 K ∨ (mu ∈ K ∧ P ∈ Mg) := by
  simp only [leafB, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (enc_inj (by rw [enc_one]; exact Nat.eq_of_beq_eq_true h))
  · right; left
    simp only [hintB, force_eq] at h
    exact stepB_sound P K hs hl hP _ (Nat.mod_lt _ (by norm_num)) h
  · exact Or.inr (Or.inl (scanB_sound P K hs hl hP 95 le_rfl h))
  · exact Or.inr (Or.inr (tblB_sound P K hs hl hP 15 h))

/-! ## Membership tables: upper bounds for the two closures -/

theorem mem_enc (T : ℕ) (g : Perm (Fin 11)) :
    mem T (enc g) = Nat.beq (tb T (idx3 (enc (sigma ^ ((11 - (g 0).val) % 11) * g))))
      (enc (sigma ^ ((11 - (g 0).val) % 11) * g)) := by
  have e0 : dg (enc g) 0 = (g 0).val := dg_enc g 0
  have e1 : sp (Nat.mod (Nat.sub 11 (g 0).val) 11) = enc (sigma ^ ((11 - (g 0).val) % 11)) :=
    sp_pow _ (Nat.mod_lt _ (by norm_num))
  simp only [mem, force_eq]
  rw [e0, e1, mulc_enc]

theorem closA_spec (T y x e : ℕ) : ∀ n, closA T y x e n = true → ∀ a, a < n →
    (mem T (mulc (sp 1) (mulc (sp a) e)) = true ∧ mem T (mulc (sp 10) (mulc (sp a) e)) = true
      ∧ mem T (mulc y (mulc (sp a) e)) = true ∧ mem T (mulc x (mulc (sp a) e)) = true) := by
  intro n
  induction n with
  | zero => intro _ a ha; exact absurd ha (Nat.not_lt_zero _)
  | succ n ih =>
    intro h a ha
    simp only [closA, force_eq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h' | h'
    · exact ih hrest a h'
    · rw [h']; exact ⟨h1, h2, h3, h4⟩

theorem closR_spec (T y x lo : ℕ) : ∀ n, closR T y x lo n = true → ∀ i, i < n →
    (tb T (lo + i) = 0 ∨ closA T y x (tb T (lo + i)) 11 = true) := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro h i hi
    simp only [closR, force_eq, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
    · exact ih hrest i h'
    · rw [h']
      rcases h1 with h1 | h1
      · exact Or.inl (Nat.eq_of_beq_eq_true h1)
      · exact Or.inr h1

theorem clos_all (T y x : ℕ) (h0 : closR T y x 0 333 = true) (h1 : closR T y x 333 333 = true)
    (h2 : closR T y x 666 333 = true) (h3 : closR T y x 999 332 = true) :
    ∀ i, i < 1331 → (tb T i = 0 ∨ closA T y x (tb T i) 11 = true) := by
  intro i hi
  by_cases c0 : i < 333
  · have := closR_spec T y x 0 333 h0 i c0
    rwa [Nat.zero_add] at this
  by_cases c1 : i < 666
  · have := closR_spec T y x 333 333 h1 (i - 333) (by omega)
    rwa [show 333 + (i - 333) = i by omega] at this
  by_cases c2 : i < 999
  · have := closR_spec T y x 666 333 h2 (i - 666) (by omega)
    rwa [show 666 + (i - 666) = i by omega] at this
  · have := closR_spec T y x 999 332 h3 (i - 999) (by omega)
    rwa [show 999 + (i - 999) = i by omega] at this

theorem idx3_lt (g : Perm (Fin 11)) : idx3 (enc g) < 1331 := by
  show dg (enc g) 1 * 121 + dg (enc g) 2 * 11 + dg (enc g) 3 < 1331
  have a1 := dg_enc g 1
  have a2 := dg_enc g 2
  have a3 := dg_enc g 3
  have b1 := (g 1).isLt
  have b2 := (g 2).isLt
  have b3 := (g 3).isLt
  have c1 : dg (enc g) 1 = (g 1).val := a1
  have c2 : dg (enc g) 2 = (g 2).val := a2
  have c3 : dg (enc g) 3 = (g 3).val := a3
  omega

theorem mem_step (T : ℕ) (Y X : Perm (Fin 11))
    (hc : ∀ i, i < 1331 → (tb T i = 0 ∨ closA T (enc Y) (enc X) (tb T i) 11 = true))
    (g : Perm (Fin 11)) (hg : mem T (enc g) = true) :
    mem T (enc (sigma * g)) = true ∧ mem T (enc (sigma ^ 10 * g)) = true
      ∧ mem T (enc (Y * g)) = true ∧ mem T (enc (X * g)) = true := by
  have ha : (g 0).val < 11 := (g 0).isLt
  rw [mem_enc] at hg
  have hy := Nat.eq_of_beq_eq_true hg
  rcases hc _ (idx3_lt (sigma ^ ((11 - (g 0).val) % 11) * g)) with h | h
  · exact absurd (hy.symm.trans h) (enc_ne_zero _)
  · rw [hy] at h
    obtain ⟨h1, h2, h3, h4⟩ := closA_spec _ _ _ _ 11 h (g 0).val ha
    have eg : mulc (sp (g 0).val) (enc (sigma ^ ((11 - (g 0).val) % 11) * g)) = enc g := by
      rw [sp_pow _ ha, mulc_enc, ← mul_assoc, ← pow_add]
      rcases Nat.eq_zero_or_pos (g 0).val with h' | h'
      · rw [h']; simp
      · rw [show (g 0).val + (11 - (g 0).val) % 11 = 11 by omega, sigma_pow_eleven, one_mul]
    rw [eg] at h1 h2 h3 h4
    rw [sp_pow 1 (by norm_num), mulc_enc, pow_one] at h1
    rw [sp_pow 10 (by norm_num), mulc_enc] at h2
    rw [mulc_enc] at h3 h4
    exact ⟨h1, h2, h3, h4⟩

theorem mem_of_closure (T : ℕ) (Y X : Perm (Fin 11)) (hY : Y * Y = 1) (hX : X * X = 1)
    (h1 : mem T idc = true)
    (hc : ∀ i, i < 1331 → (tb T i = 0 ∨ closA T (enc Y) (enc X) (tb T i) 11 = true)) :
    ∀ g ∈ Subgroup.closure ({sigma, Y, X} : Set (Perm (Fin 11))), mem T (enc g) = true := by
  intro g hg
  induction hg using Subgroup.closure_induction_left with
  | one => rw [enc_one]; exact h1
  | mul_left x hx y _ ih =>
    obtain ⟨m1, _, m3, m4⟩ := mem_step T Y X hc y ih
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e <;> rw [e]
    exacts [m1, m3, m4]
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨_, m2, m3, m4⟩ := mem_step T Y X hc y ih
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e <;> rw [e]
    · rw [sigma_inv]; exact m2
    · rw [inv_eq_of_mul_eq_one_left hY]; exact m3
    · rw [inv_eq_of_mul_eq_one_left hX]; exact m4

/-! ## Arithmetic-progression pruning is sound (generated case lists) -/

theorem pl3_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 3 < n) (hn' : n ≤ 11)
    (h : pl3 (pre (dg (enc c)) n) = true) : False := by
  exact ap3_absurd c hfree n hn' 1 2 3 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl4_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 4 < n) (hn' : n ≤ 11)
    (h : pl4 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl4, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ap3_absurd c hfree n hn' 2 3 4 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 0 2 4 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl5_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 5 < n) (hn' : n ≤ 11)
    (h : pl5 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl5, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ap3_absurd c hfree n hn' 3 4 5 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 1 3 5 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl6_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 6 < n) (hn' : n ≤ 11)
    (h : pl6 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl6, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h
  · exact ap3_absurd c hfree n hn' 4 5 6 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 2 4 6 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 0 3 6 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 1 6 0 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 6 0 5 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl7_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 7 < n) (hn' : n ≤ 11)
    (h : pl7 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl7, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h
  · exact ap3_absurd c hfree n hn' 5 6 7 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 3 5 7 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 1 4 7 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 3 7 0 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 7 0 4 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 2 7 1 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 7 1 6 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl8_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 8 < n) (hn' : n ≤ 11)
    (h : pl8 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl8, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ap3_absurd c hfree n hn' 6 7 8 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 4 6 8 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 2 5 8 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 5 8 0 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 8 0 3 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 0 4 8 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 4 8 1 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 8 1 5 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 3 8 2 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 8 2 7 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl9_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 9 < n) (hn' : n ≤ 11)
    (h : pl9 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl9, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ap3_absurd c hfree n hn' 7 8 9 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 5 7 9 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 7 9 0 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 9 0 2 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 3 6 9 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 6 9 1 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 9 1 4 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 1 5 9 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 5 9 2 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 9 2 6 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 4 9 3 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 9 3 8 (by omega) (by omega) (by omega) (by decide) (by decide) h

theorem pl10_absurd (c : Perm (Fin 11)) (hfree : APfree c) (n : ℕ) (hn : 10 < n) (hn' : n ≤ 11)
    (h : pl10 (pre (dg (enc c)) n) = true) : False := by
  simp only [pl10, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ap3_absurd c hfree n hn' 8 9 10 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 9 10 0 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 10 0 1 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 6 8 10 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 8 10 1 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 10 1 3 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 4 7 10 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 7 10 2 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 10 2 5 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 2 6 10 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 6 10 3 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 10 3 7 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 0 5 10 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 5 10 4 (by omega) (by omega) (by omega) (by decide) (by decide) h
  · exact ap3_absurd c hfree n hn' 10 4 9 (by omega) (by omega) (by omega) (by decide) (by decide) h

/-! ## The exhaustive enumerations, one kernel evaluation per block -/

def chA_3_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 4) (16 + 2 * 256 + 3 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_3_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 5) (16 + 2 * 256 + 3 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_3_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 6) (16 + 2 * 256 + 3 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_3_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 7) (16 + 2 * 256 + 3 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_3_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 8) (16 + 2 * 256 + 3 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_3_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 9) (16 + 2 * 256 + 3 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_3_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 10) (16 + 2 * 256 + 3 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 3) (16 + 2 * 256 + 4 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 5) (16 + 2 * 256 + 4 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 6) (16 + 2 * 256 + 4 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 7) (16 + 2 * 256 + 4 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 8) (16 + 2 * 256 + 4 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 9) (16 + 2 * 256 + 4 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_4_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 10) (16 + 2 * 256 + 4 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 3) (16 + 2 * 256 + 5 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 4) (16 + 2 * 256 + 5 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 6) (16 + 2 * 256 + 5 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 7) (16 + 2 * 256 + 5 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 8) (16 + 2 * 256 + 5 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 9) (16 + 2 * 256 + 5 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_5_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 10) (16 + 2 * 256 + 5 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 3) (16 + 2 * 256 + 6 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 4) (16 + 2 * 256 + 6 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 5) (16 + 2 * 256 + 6 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 7) (16 + 2 * 256 + 6 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 8) (16 + 2 * 256 + 6 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 9) (16 + 2 * 256 + 6 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_6_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 10) (16 + 2 * 256 + 6 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 3) (16 + 2 * 256 + 7 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 4) (16 + 2 * 256 + 7 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 5) (16 + 2 * 256 + 7 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 6) (16 + 2 * 256 + 7 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 8) (16 + 2 * 256 + 7 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 9) (16 + 2 * 256 + 7 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_7_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 10) (16 + 2 * 256 + 7 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 3) (16 + 2 * 256 + 8 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 4) (16 + 2 * 256 + 8 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 5) (16 + 2 * 256 + 8 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 6) (16 + 2 * 256 + 8 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 7) (16 + 2 * 256 + 8 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 9) (16 + 2 * 256 + 8 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_8_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 10) (16 + 2 * 256 + 8 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 3) (16 + 2 * 256 + 9 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 4) (16 + 2 * 256 + 9 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 5) (16 + 2 * 256 + 9 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 6) (16 + 2 * 256 + 9 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 7) (16 + 2 * 256 + 9 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 8) (16 + 2 * 256 + 9 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_9_10 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 10) (16 + 2 * 256 + 9 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_3 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 3) (16 + 2 * 256 + 10 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_4 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 4) (16 + 2 * 256 + 10 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_5 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 5) (16 + 2 * 256 + 10 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_6 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 6) (16 + 2 * 256 + 10 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_7 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 7) (16 + 2 * 256 + 10 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_8 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 8) (16 + 2 * 256 + 10 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chA_10_9 : PLift (search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 9) (16 + 2 * 256 + 10 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 4) (16 + 2 * 256 + 3 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 5) (16 + 2 * 256 + 3 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 6) (16 + 2 * 256 + 3 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 7) (16 + 2 * 256 + 3 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 8) (16 + 2 * 256 + 3 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 9) (16 + 2 * 256 + 3 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_3_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 10) (16 + 2 * 256 + 3 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 3) (16 + 2 * 256 + 4 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 5) (16 + 2 * 256 + 4 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 6) (16 + 2 * 256 + 4 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 7) (16 + 2 * 256 + 4 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 8) (16 + 2 * 256 + 4 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 9) (16 + 2 * 256 + 4 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_4_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 10) (16 + 2 * 256 + 4 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 3) (16 + 2 * 256 + 5 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 4) (16 + 2 * 256 + 5 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 6) (16 + 2 * 256 + 5 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 7) (16 + 2 * 256 + 5 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 8) (16 + 2 * 256 + 5 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 9) (16 + 2 * 256 + 5 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_5_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ 10) (16 + 2 * 256 + 5 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 3) (16 + 2 * 256 + 6 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 4) (16 + 2 * 256 + 6 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 5) (16 + 2 * 256 + 6 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 7) (16 + 2 * 256 + 6 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 8) (16 + 2 * 256 + 6 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 9) (16 + 2 * 256 + 6 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_6_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ 10) (16 + 2 * 256 + 6 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 3) (16 + 2 * 256 + 7 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 4) (16 + 2 * 256 + 7 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 5) (16 + 2 * 256 + 7 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 6) (16 + 2 * 256 + 7 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 8) (16 + 2 * 256 + 7 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 9) (16 + 2 * 256 + 7 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_7_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ 10) (16 + 2 * 256 + 7 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 3) (16 + 2 * 256 + 8 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 4) (16 + 2 * 256 + 8 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 5) (16 + 2 * 256 + 8 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 6) (16 + 2 * 256 + 8 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 7) (16 + 2 * 256 + 8 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 9) (16 + 2 * 256 + 8 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_8_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ 10) (16 + 2 * 256 + 8 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 3) (16 + 2 * 256 + 9 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 4) (16 + 2 * 256 + 9 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 5) (16 + 2 * 256 + 9 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 6) (16 + 2 * 256 + 9 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 7) (16 + 2 * 256 + 9 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 8) (16 + 2 * 256 + 9 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_9_10 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ 10) (16 + 2 * 256 + 9 * 4096 + 10 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_3 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 3) (16 + 2 * 256 + 10 * 4096 + 3 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_4 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 4) (16 + 2 * 256 + 10 * 4096 + 4 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_5 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 5) (16 + 2 * 256 + 10 * 4096 + 5 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_6 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 6) (16 + 2 * 256 + 10 * 4096 + 6 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_7 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 7) (16 + 2 * 256 + 10 * 4096 + 7 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_8 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 8) (16 + 2 * 256 + 10 * 4096 + 8 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chB_10_9 : PLift (search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ 9) (16 + 2 * 256 + 10 * 4096 + 9 * 65536) = true) :=
  ⟨by decide +kernel⟩

def chF_3_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 2) (16 + 3 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 4) (16 + 3 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 5) (16 + 3 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 6) (16 + 3 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 7) (16 + 3 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 8) (16 + 3 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 9) (16 + 3 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_3_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ 10) (16 + 3 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 2) (16 + 4 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 3) (16 + 4 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 5) (16 + 4 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 6) (16 + 4 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 7) (16 + 4 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 8) (16 + 4 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 9) (16 + 4 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_4_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ 10) (16 + 4 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 2) (16 + 5 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 3) (16 + 5 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 4) (16 + 5 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 6) (16 + 5 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 7) (16 + 5 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 8) (16 + 5 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 9) (16 + 5 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_5_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ 10) (16 + 5 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 2) (16 + 6 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 3) (16 + 6 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 4) (16 + 6 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 5) (16 + 6 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 7) (16 + 6 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 8) (16 + 6 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 9) (16 + 6 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_6_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ 10) (16 + 6 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 2) (16 + 7 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 3) (16 + 7 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 4) (16 + 7 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 5) (16 + 7 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 6) (16 + 7 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 8) (16 + 7 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 9) (16 + 7 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_7_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ 10) (16 + 7 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 2) (16 + 8 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 3) (16 + 8 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 4) (16 + 8 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 5) (16 + 8 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 6) (16 + 8 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 7) (16 + 8 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 9) (16 + 8 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_8_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ 10) (16 + 8 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 2) (16 + 9 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 3) (16 + 9 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 4) (16 + 9 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 5) (16 + 9 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 6) (16 + 9 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 7) (16 + 9 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 8) (16 + 9 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_9_10 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ 10) (16 + 9 * 256 + 10 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_2 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 2) (16 + 10 * 256 + 2 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_3 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 3) (16 + 10 * 256 + 3 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_4 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 4) (16 + 10 * 256 + 4 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_5 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 5) (16 + 10 * 256 + 5 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_6 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 6) (16 + 10 * 256 + 6 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_7 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 7) (16 + 10 * 256 + 7 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_8 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 8) (16 + 10 * 256 + 8 * 4096) = true) :=
  ⟨by decide +kernel⟩

def chF_10_9 : PLift (search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ 9) (16 + 10 * 256 + 9 * 4096) = true) :=
  ⟨by decide +kernel⟩

theorem chA_3 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 3) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ z) (16 + 2 * 256 + 3 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [absurd rfl hne, chA_3_4.down, chA_3_5.down, chA_3_6.down, chA_3_7.down, chA_3_8.down, chA_3_9.down, chA_3_10.down]

theorem chA_4 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 4) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ z) (16 + 2 * 256 + 4 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_4_3.down, absurd rfl hne, chA_4_5.down, chA_4_6.down, chA_4_7.down, chA_4_8.down, chA_4_9.down, chA_4_10.down]

theorem chA_5 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 5) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ z) (16 + 2 * 256 + 5 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_5_3.down, chA_5_4.down, absurd rfl hne, chA_5_6.down, chA_5_7.down, chA_5_8.down, chA_5_9.down, chA_5_10.down]

theorem chA_6 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 6) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ z) (16 + 2 * 256 + 6 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_6_3.down, chA_6_4.down, chA_6_5.down, absurd rfl hne, chA_6_7.down, chA_6_8.down, chA_6_9.down, chA_6_10.down]

theorem chA_7 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 7) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ z) (16 + 2 * 256 + 7 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_7_3.down, chA_7_4.down, chA_7_5.down, chA_7_6.down, absurd rfl hne, chA_7_8.down, chA_7_9.down, chA_7_10.down]

theorem chA_8 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 8) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ z) (16 + 2 * 256 + 8 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_8_3.down, chA_8_4.down, chA_8_5.down, chA_8_6.down, chA_8_7.down, absurd rfl hne, chA_8_9.down, chA_8_10.down]

theorem chA_9 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 9) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ z) (16 + 2 * 256 + 9 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_9_3.down, chA_9_4.down, chA_9_5.down, chA_9_6.down, chA_9_7.down, chA_9_8.down, absurd rfl hne, chA_9_10.down]

theorem chA_10 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 10) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ z) (16 + 2 * 256 + 10 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chA_10_3.down, chA_10_4.down, chA_10_5.down, chA_10_6.down, chA_10_7.down, chA_10_8.down, chA_10_9.down, absurd rfl hne]

theorem chA (y z : ℕ) (hy3 : 3 ≤ y) (hy10 : y ≤ 10) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ y) :
    search leafA noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ y ^^^ 2 ^ z) (16 + 2 * 256 + y * 4096 + z * 65536) = true := by
  interval_cases y
  exacts [chA_3 z h3 h10 hne, chA_4 z h3 h10 hne, chA_5 z h3 h10 hne, chA_6 z h3 h10 hne, chA_7 z h3 h10 hne, chA_8 z h3 h10 hne, chA_9 z h3 h10 hne, chA_10 z h3 h10 hne]

theorem chB_3 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 3) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ z) (16 + 2 * 256 + 3 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [absurd rfl hne, chB_3_4.down, chB_3_5.down, chB_3_6.down, chB_3_7.down, chB_3_8.down, chB_3_9.down, chB_3_10.down]

theorem chB_4 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 4) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ z) (16 + 2 * 256 + 4 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_4_3.down, absurd rfl hne, chB_4_5.down, chB_4_6.down, chB_4_7.down, chB_4_8.down, chB_4_9.down, chB_4_10.down]

theorem chB_5 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 5) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 5 ^^^ 2 ^ z) (16 + 2 * 256 + 5 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_5_3.down, chB_5_4.down, absurd rfl hne, chB_5_6.down, chB_5_7.down, chB_5_8.down, chB_5_9.down, chB_5_10.down]

theorem chB_6 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 6) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 6 ^^^ 2 ^ z) (16 + 2 * 256 + 6 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_6_3.down, chB_6_4.down, chB_6_5.down, absurd rfl hne, chB_6_7.down, chB_6_8.down, chB_6_9.down, chB_6_10.down]

theorem chB_7 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 7) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 7 ^^^ 2 ^ z) (16 + 2 * 256 + 7 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_7_3.down, chB_7_4.down, chB_7_5.down, chB_7_6.down, absurd rfl hne, chB_7_8.down, chB_7_9.down, chB_7_10.down]

theorem chB_8 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 8) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 8 ^^^ 2 ^ z) (16 + 2 * 256 + 8 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_8_3.down, chB_8_4.down, chB_8_5.down, chB_8_6.down, chB_8_7.down, absurd rfl hne, chB_8_9.down, chB_8_10.down]

theorem chB_9 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 9) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 9 ^^^ 2 ^ z) (16 + 2 * 256 + 9 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_9_3.down, chB_9_4.down, chB_9_5.down, chB_9_6.down, chB_9_7.down, chB_9_8.down, absurd rfl hne, chB_9_10.down]

theorem chB_10 (z : ℕ) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ 10) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ 10 ^^^ 2 ^ z) (16 + 2 * 256 + 10 * 4096 + z * 65536) = true := by
  interval_cases z
  exacts [chB_10_3.down, chB_10_4.down, chB_10_5.down, chB_10_6.down, chB_10_7.down, chB_10_8.down, chB_10_9.down, absurd rfl hne]

theorem chB (y z : ℕ) (hy3 : 3 ≤ y) (hy10 : y ≤ 10) (h3 : 3 ≤ z) (h10 : z ≤ 10) (hne : z ≠ y) :
    search leafB noPr 6 (2044 ^^^ 2 ^ 2 ^^^ 2 ^ y ^^^ 2 ^ z) (16 + 2 * 256 + y * 4096 + z * 65536) = true := by
  interval_cases y
  exacts [chB_3 z h3 h10 hne, chB_4 z h3 h10 hne, chB_5 z h3 h10 hne, chB_6 z h3 h10 hne, chB_7 z h3 h10 hne, chB_8 z h3 h10 hne, chB_9 z h3 h10 hne, chB_10 z h3 h10 hne]

theorem chF_3 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 3) :
    search leafF prF 7 (2044 ^^^ 2 ^ 3 ^^^ 2 ^ y) (16 + 3 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_3_2.down, absurd rfl hne, chF_3_4.down, chF_3_5.down, chF_3_6.down, chF_3_7.down, chF_3_8.down, chF_3_9.down, chF_3_10.down]

theorem chF_4 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 4) :
    search leafF prF 7 (2044 ^^^ 2 ^ 4 ^^^ 2 ^ y) (16 + 4 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_4_2.down, chF_4_3.down, absurd rfl hne, chF_4_5.down, chF_4_6.down, chF_4_7.down, chF_4_8.down, chF_4_9.down, chF_4_10.down]

theorem chF_5 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 5) :
    search leafF prF 7 (2044 ^^^ 2 ^ 5 ^^^ 2 ^ y) (16 + 5 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_5_2.down, chF_5_3.down, chF_5_4.down, absurd rfl hne, chF_5_6.down, chF_5_7.down, chF_5_8.down, chF_5_9.down, chF_5_10.down]

theorem chF_6 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 6) :
    search leafF prF 7 (2044 ^^^ 2 ^ 6 ^^^ 2 ^ y) (16 + 6 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_6_2.down, chF_6_3.down, chF_6_4.down, chF_6_5.down, absurd rfl hne, chF_6_7.down, chF_6_8.down, chF_6_9.down, chF_6_10.down]

theorem chF_7 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 7) :
    search leafF prF 7 (2044 ^^^ 2 ^ 7 ^^^ 2 ^ y) (16 + 7 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_7_2.down, chF_7_3.down, chF_7_4.down, chF_7_5.down, chF_7_6.down, absurd rfl hne, chF_7_8.down, chF_7_9.down, chF_7_10.down]

theorem chF_8 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 8) :
    search leafF prF 7 (2044 ^^^ 2 ^ 8 ^^^ 2 ^ y) (16 + 8 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_8_2.down, chF_8_3.down, chF_8_4.down, chF_8_5.down, chF_8_6.down, chF_8_7.down, absurd rfl hne, chF_8_9.down, chF_8_10.down]

theorem chF_9 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 9) :
    search leafF prF 7 (2044 ^^^ 2 ^ 9 ^^^ 2 ^ y) (16 + 9 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_9_2.down, chF_9_3.down, chF_9_4.down, chF_9_5.down, chF_9_6.down, chF_9_7.down, chF_9_8.down, absurd rfl hne, chF_9_10.down]

theorem chF_10 (y : ℕ) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ 10) :
    search leafF prF 7 (2044 ^^^ 2 ^ 10 ^^^ 2 ^ y) (16 + 10 * 256 + y * 4096) = true := by
  interval_cases y
  exacts [chF_10_2.down, chF_10_3.down, chF_10_4.down, chF_10_5.down, chF_10_6.down, chF_10_7.down, chF_10_8.down, chF_10_9.down, absurd rfl hne]

theorem chF (v y : ℕ) (hv3 : 3 ≤ v) (hv10 : v ≤ 10) (h2 : 2 ≤ y) (h10 : y ≤ 10) (hne : y ≠ v) :
    search leafF prF 7 (2044 ^^^ 2 ^ v ^^^ 2 ^ y) (16 + v * 256 + y * 4096) = true := by
  interval_cases v
  exacts [chF_3 y h2 h10 hne, chF_4 y h2 h10 hne, chF_5 y h2 h10 hne, chF_6 y h2 h10 hne, chF_7 y h2 h10 hne, chF_8 y h2 h10 hne, chF_9 y h2 h10 hne, chF_10 y h2 h10 hne]

/-! ## Closure tables -/

def closM_0 : PLift (closR tblM0 lc mc 0 333 = true) :=
  ⟨by decide +kernel⟩

def closM_1 : PLift (closR tblM0 lc mc 333 333 = true) :=
  ⟨by decide +kernel⟩

def closM_2 : PLift (closR tblM0 lc mc 666 333 = true) :=
  ⟨by decide +kernel⟩

def closM_3 : PLift (closR tblM0 lc mc 999 332 = true) :=
  ⟨by decide +kernel⟩

def closL_0 : PLift (closR tblL0 lc lc 0 333 = true) :=
  ⟨by decide +kernel⟩

def closL_1 : PLift (closR tblL0 lc lc 333 333 = true) :=
  ⟨by decide +kernel⟩

def closL_2 : PLift (closR tblL0 lc lc 666 333 = true) :=
  ⟨by decide +kernel⟩

def closL_3 : PLift (closR tblL0 lc lc 999 332 = true) :=
  ⟨by decide +kernel⟩


/-! ## Conjugacy of subgroups -/

def Cj (H K : Subgroup (Perm (Fin 11))) : Prop :=
  ∃ g : Perm (Fin 11), Subgroup.map (MulAut.conj g) H = K

theorem cj_refl (H : Subgroup (Perm (Fin 11))) : Cj H H :=
  ⟨1, Subgroup.ext fun y => by rw [mem_cj]; simp⟩

theorem cj_trans {H K N : Subgroup (Perm (Fin 11))} (h1 : Cj H K) (h2 : Cj K N) : Cj H N := by
  obtain ⟨g₁, rfl⟩ := h1
  obtain ⟨g₂, rfl⟩ := h2
  refine ⟨g₂ * g₁, Subgroup.ext fun y => ?_⟩
  rw [mem_cj, mem_cj, mem_cj]
  have e : (g₂ * g₁)⁻¹ * y * (g₂ * g₁) = g₁⁻¹ * (g₂⁻¹ * y * g₂) * g₁ := by
    simp [mul_assoc]
  rw [e]

theorem cj_card {H K : Subgroup (Perm (Fin 11))} (h : Cj H K) : Nat.card K = Nat.card H := by
  obtain ⟨g, rfl⟩ := h
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem cj_not_lt {H K : Subgroup (Perm (Fin 11))} (h : Cj H K) : ¬ H < K ∧ ¬ K < H := by
  have hc := cj_card h
  constructor
  · intro hlt
    exact absurd (Subgroup.eq_of_le_of_card_ge hlt.le (le_of_eq hc)) hlt.ne
  · intro hlt
    exact absurd (Subgroup.eq_of_le_of_card_ge hlt.le (le_of_eq hc.symm)) hlt.ne

theorem cj_alt {H K : Subgroup (Perm (Fin 11))} (h : Cj H K) :
    (H ≤ alternatingGroup (Fin 11) → K ≤ alternatingGroup (Fin 11)) ∧
    (K ≤ alternatingGroup (Fin 11) → H ≤ alternatingGroup (Fin 11)) := by
  obtain ⟨g, rfl⟩ := h
  have hn : (alternatingGroup (Fin 11)).Normal := inferInstance
  constructor
  · intro hH y hy
    rw [mem_cj] at hy
    have h1 := hn.conj_mem _ (hH hy) g
    have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by simp [mul_assoc]
    rwa [e] at h1
  · intro hK x hx
    have hy : g * x * g⁻¹ ∈ Subgroup.map (MulAut.conj g) H := by
      rw [mem_cj]
      have e : g⁻¹ * (g * x * g⁻¹) * g = x := by simp [mul_assoc]
      rw [e]
      exact hx
    have h1 := hn.conj_mem _ (hK hy) g⁻¹
    have e : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by simp [mul_assoc]
    rwa [e] at h1

/-! ## Transitivity, primitivity, Jordan's theorem -/

theorem trans_of_sigma (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) :
    TransitiveSubgroup 11 K := fun x y =>
  ⟨sigma ^ (y - x).val, K.pow_mem hs _, by
    rw [sigma_pow_apply, Fin.cast_val_eq_self]; ring⟩

theorem prim_of_sigma (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) :
    MulAction.IsPreprimitive K (Fin 11) := by
  have : MulAction.IsPretransitive K (Fin 11) :=
    ⟨fun x y => by
      obtain ⟨h, hh, e⟩ := trans_of_sigma K hs x y
      exact ⟨⟨h, hh⟩, e⟩⟩
  exact MulAction.IsPreprimitive.of_prime_card (by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num)

theorem alt_of_has3 (K : Subgroup (Perm (Fin 11))) (hs : sigma ∈ K) (h : Has3 K) :
    alternatingGroup (Fin 11) ≤ K := by
  obtain ⟨g, hg, h3⟩ := h
  exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (prim_of_sigma K hs) h3 hg

theorem alt_or_top (K : Subgroup (Perm (Fin 11))) (h : alternatingGroup (Fin 11) ≤ K) :
    K = alternatingGroup (Fin 11) ∨ K = ⊤ := by
  have hd := Subgroup.index_dvd_of_le h
  rw [alternatingGroup.index_eq_two] at hd
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · exact Or.inr (Subgroup.index_eq_one.1 h1)
  · left
    symm
    apply Subgroup.eq_of_le_of_card_ge h
    have e1 := Subgroup.card_mul_index K
    have e2 := Subgroup.card_mul_index (alternatingGroup (Fin 11))
    rw [h2] at e1
    rw [alternatingGroup.index_eq_two] at e2
    omega

theorem sigma_ne_one : sigma ≠ 1 := fun e =>
  absurd (congrArg (fun f : Perm (Fin 11) => f 0) e) (by decide)

theorem exists_conj_sigma (H : Subgroup (Perm (Fin 11))) (hT : TransitiveSubgroup 11 H) :
    ∃ g : Perm (Fin 11), sigma ∈ Subgroup.map (MulAut.conj g) H := by
  have : MulAction.IsPretransitive H (Fin 11) :=
    ⟨fun x y => by
      obtain ⟨h, hh, e⟩ := hT x y
      exact ⟨⟨h, hh⟩, e⟩⟩
  have h11 : 11 ∣ Nat.card H := by
    have e := MulAction.index_stabilizer_of_transitive (G := H) (x := (0 : Fin 11))
    have hd := Subgroup.index_dvd_card (MulAction.stabilizer H (0 : Fin 11))
    rw [e, Nat.card_eq_fintype_card, Fintype.card_fin] at hd
    exact hd
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 11 h11
  have hx' : orderOf (x : Perm (Fin 11)) = 11 := by rw [Subgroup.orderOf_coe]; exact hx
  have cyc : ∀ y : Perm (Fin 11), orderOf y = 11 → y.cycleType = {11} := by
    intro y hy
    have hc : y.IsCycle := Equiv.Perm.isCycle_of_prime_order' (by rw [hy]; norm_num)
      (by rw [hy, Fintype.card_fin]; norm_num)
    rw [hc.cycleType, ← hc.orderOf, hy]
  have hs : orderOf sigma = 11 := orderOf_eq_prime sigma_pow_eleven sigma_ne_one
  have hconj : IsConj (x : Perm (Fin 11)) sigma :=
    Equiv.Perm.isConj_iff_cycleType_eq.2 (by rw [cyc _ hx', cyc _ hs])
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  refine ⟨g, (mem_cj g sigma H).2 ?_⟩
  rw [← hg]
  have e : g⁻¹ * (g * (x : Perm (Fin 11)) * g⁻¹) * g = x := by simp [mul_assoc]
  rw [e]
  exact x.2

/-! ## The affine subgroups `C11`, `D11`, `F55`, `F110` -/

def affSub (d : ℕ) : Subgroup (Perm (Fin 11)) where
  carrier := {g | ∃ a b : Fin 11, a ≠ 0 ∧ a ^ d = 1 ∧ g = aff a b}
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, had, rfl⟩ ⟨a', b', ha', had', rfl⟩
    exact ⟨a * a', a * b' + b, fun h => (mul_eq_zero11 _ _ h).elim ha ha',
      by rw [mul_pow, had, had', one_mul], aff_mul ha ha' b b'⟩
  one_mem' := ⟨1, 0, by decide, one_pow d, aff_one_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, ha, had, rfl⟩
    refine ⟨inv11 a, -(inv11 a * b), inv11_ne ha, ?_, aff_inv ha b⟩
    have h : (inv11 a * a) ^ d = 1 := by rw [inv11_mul a ha, one_pow]
    rwa [mul_pow, had, mul_one] at h

theorem aff_mem (d : ℕ) {a : Fin 11} (ha : a ≠ 0) (had : a ^ d = 1) (b : Fin 11) :
    aff a b ∈ affSub d := ⟨a, b, ha, had, rfl⟩

theorem aff_mem10 {a : Fin 11} (ha : a ≠ 0) (b : Fin 11) : aff a b ∈ affSub 10 :=
  ⟨a, b, ha, fermat11 a ha, rfl⟩

theorem sigma_mem_aff (d : ℕ) : sigma ∈ affSub d := ⟨1, 1, by decide, one_pow d, sigma_eq⟩

theorem affSub_mono {d d' : ℕ} (h : d ∣ d') : affSub d ≤ affSub d' := by
  rintro _ ⟨a, b, ha, had, rfl⟩
  obtain ⟨k, rfl⟩ := h
  exact ⟨a, b, ha, by rw [pow_mul, had, one_pow], rfl⟩

theorem conj_sigma (β : Perm (Fin 11)) (hβ : β ∈ affSub 10) :
    ∃ k : ℕ, β * sigma * β⁻¹ = sigma ^ k := by
  obtain ⟨a, b, ha, _, rfl⟩ := hβ
  refine ⟨a.val, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, sigma_pow_eq, Fin.cast_val_eq_self]
  have e : sigma = aff 1 1 := sigma_eq
  rw [e, aff_mul ha (by decide), aff_mul (by decide) ha]
  congr 1 <;> ring

theorem conj_mem_of_aff (H : Subgroup (Perm (Fin 11))) (hs : sigma ∈ H) (β : Perm (Fin 11))
    (hβ : β ∈ affSub 10) : β * sigma * β⁻¹ ∈ H := by
  obtain ⟨k, e⟩ := conj_sigma β hβ
  rw [e]
  exact H.pow_mem hs k

theorem F1 : ∀ a : Fin 11, a ≠ 0 → a ^ 5 = 1 ∨ a ^ 5 = 10 := by decide
theorem F2 : ∀ a : Fin 11, a ^ 5 = 1 → a ≠ 1 → ∃ k : Fin 5, a ^ k.val = 4 := by decide
theorem F2' : ∀ a : Fin 11, a ^ 5 = 1 → ∃ k : Fin 5, a = 4 ^ k.val := by decide
theorem F3 : ∀ a : Fin 11, a ≠ 0 → ¬ a ^ 2 = 1 → ∃ k : Fin 10, a ^ k.val = 4 := by decide
theorem F4 : ∀ a : Fin 11, a ≠ 0 → ∃ k : Fin 10, a = 7 ^ k.val := by decide
theorem F5 : ∀ a : Fin 11, a ^ 2 = 1 → a = 1 ∨ a = 10 := by decide
theorem F6 : ∀ a : Fin 11, a ^ 5 = 1 → ∃ k : Fin 5, a = 3 ^ k.val := by decide

theorem affClass (H : Subgroup (Perm (Fin 11))) (hs : sigma ∈ H) (hle : H ≤ affSub 10) :
    H = affSub 1 ∨ H = affSub 2 ∨ H = affSub 5 ∨ H = affSub 10 := by
  have hmem : ∀ a b : Fin 11, a ≠ 0 → (aff a b ∈ H ↔ aff a 0 ∈ H) := by
    intro a b ha
    rw [aff_split ha b]
    exact H.mul_mem_cancel_left (H.pow_mem hs _)
  have hpow : ∀ a : Fin 11, a ≠ 0 → aff a 0 ∈ H → ∀ k : ℕ, aff (a ^ k) 0 ∈ H := by
    intro a ha h k
    rw [← aff_pow ha]
    exact H.pow_mem h k
  have crit : ∀ d : ℕ, (∀ a : Fin 11, a ≠ 0 → a ^ d = 1 → aff a 0 ∈ H) →
      (∀ a : Fin 11, a ≠ 0 → aff a 0 ∈ H → a ^ d = 1) → H = affSub d := by
    intro d hin hout
    apply le_antisymm
    · intro g hg
      obtain ⟨a, b, ha, _, rfl⟩ := hle hg
      exact ⟨a, b, ha, hout a ha ((hmem a b ha).1 hg), rfl⟩
    · rintro _ ⟨a, b, ha, had, rfl⟩
      exact (hmem a b ha).2 (hin a ha had)
  by_cases p10 : aff 10 0 ∈ H <;> by_cases p4 : aff 4 0 ∈ H
  · right; right; right
    apply crit 10
    · intro a ha _
      have h7 : aff 7 0 ∈ H := by
        have h := H.mul_mem p10 p4
        rw [aff_mul (by decide) (by decide)] at h
        exact h
      obtain ⟨k, hk⟩ := F4 a ha
      rw [hk]
      exact hpow 7 (by decide) h7 k.val
    · intro a ha _
      exact fermat11 a ha
  · right; left
    apply crit 2
    · intro a ha h2
      rcases F5 a h2 with e | e
      · rw [e, aff_one_zero]; exact H.one_mem
      · rw [e]; exact p10
    · intro a ha h
      by_contra h2
      obtain ⟨k, hk⟩ := F3 a ha h2
      have := hpow a ha h k.val
      rw [hk] at this
      exact p4 this
  · right; right; left
    apply crit 5
    · intro a ha h5
      obtain ⟨k, hk⟩ := F2' a h5
      rw [hk]
      exact hpow 4 (by decide) p4 k.val
    · intro a ha h
      rcases F1 a ha with h5 | h5
      · exact h5
      · have := hpow a ha h 5
        rw [h5] at this
        exact absurd this p10
  · left
    apply crit 1
    · intro a ha h1
      rw [pow_one] at h1
      rw [h1, aff_one_zero]
      exact H.one_mem
    · intro a ha h
      rw [pow_one]
      by_contra hne
      rcases F1 a ha with h5 | h5
      · obtain ⟨k, hk⟩ := F2 a h5 hne
        have := hpow a ha h k.val
        rw [hk] at this
        exact p4 this
      · have := hpow a ha h 5
        rw [h5] at this
        exact p10 this

/-! ## First enumeration: a subgroup containing `sigma` and a non-affine element -/

theorem norm01 (g : Perm (Fin 11)) :
    ∃ q r : Fin 11, q ≠ 0 ∧ q * g 0 + r = 0 ∧ q * g 1 + r = 1 := by
  have hne : g 1 - g 0 ≠ 0 := fun h => absurd (g.injective (sub_eq_zero.1 h)) (by decide)
  refine ⟨inv11 (g 1 - g 0), -(inv11 (g 1 - g 0) * g 0), inv11_ne hne, by ring, ?_⟩
  have h := inv11_mul _ hne
  linear_combination h

theorem canonA (h : Perm (Fin 11)) : ∃ α β : Perm (Fin 11), α ∈ affSub 10 ∧ β ∈ affSub 10 ∧
    (α * h * β) 0 = 0 ∧ (α * h * β) 1 = 1 ∧ ((α * h * β) 2 = 2 ∨ APfree (α * h * β)) := by
  by_cases hap : ∃ p0 p1 p2 : Fin 11, p1 ≠ p0 ∧ p2 + p0 = 2 * p1 ∧ h p2 + h p0 = 2 * h p1
  · obtain ⟨p0, p1, p2, hne, hp, hh⟩ := hap
    have ha : p1 - p0 ≠ 0 := fun e => hne (sub_eq_zero.1 e)
    obtain ⟨q, r, hq, e0, e1⟩ := norm01 (h * aff (p1 - p0) p0)
    have b0 : aff (p1 - p0) p0 0 = p0 := by rw [aff_apply ha]; ring
    have b1 : aff (p1 - p0) p0 1 = p1 := by rw [aff_apply ha]; ring
    have b2 : aff (p1 - p0) p0 2 = p2 := by rw [aff_apply ha]; linear_combination -hp
    rw [Perm.mul_apply, b0] at e0
    rw [Perm.mul_apply, b1] at e1
    refine ⟨aff q r, aff (p1 - p0) p0, aff_mem10 hq r, aff_mem10 ha p0, ?_, ?_, Or.inl ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, b0, aff_apply hq]; exact e0
    · rw [Perm.mul_apply, Perm.mul_apply, b1, aff_apply hq]; exact e1
    · rw [Perm.mul_apply, Perm.mul_apply, b2, aff_apply hq]
      linear_combination q * hh - e0 + 2 * e1
  · push Not at hap
    obtain ⟨q, r, hq, e0, e1⟩ := norm01 h
    refine ⟨aff q r, 1, aff_mem10 hq r, (affSub 10).one_mem, ?_, ?_, Or.inr ?_⟩
    · rw [mul_one, Perm.mul_apply, aff_apply hq]; exact e0
    · rw [mul_one, Perm.mul_apply, aff_apply hq]; exact e1
    · intro p0 p1 p2 hne hp hc
      rw [mul_one] at hc
      simp only [Perm.mul_apply, aff_apply hq] at hc
      have hz : q * (h p2 + h p0 - 2 * h p1) = 0 := by linear_combination hc
      rcases mul_eq_zero11 _ _ hz with h' | h'
      · exact hq h'
      · exact hap p0 p1 p2 hne hp (sub_eq_zero.1 h')

theorem stepA1 (H : Subgroup (Perm (Fin 11))) (hs : sigma ∈ H) (h : Perm (Fin 11)) (hh : h ∈ H)
    (hn : h ∉ affSub 10) :
    ∃ (H₂ : Subgroup (Perm (Fin 11))) (c : Perm (Fin 11)), Cj H H₂ ∧ sigma ∈ H₂ ∧
      c * sigma * c⁻¹ ∈ H₂ ∧ c ≠ 1 ∧ c 0 = 0 ∧ c 1 = 1 ∧ (c 2 = 2 ∨ APfree c) := by
  obtain ⟨α, β, hα, hβ, c0, c1, c2⟩ := canonA h
  refine ⟨Subgroup.map (MulAut.conj α) H, α * h * β, ⟨α, rfl⟩, ?_, ?_, ?_, c0, c1, c2⟩
  · rw [mem_cj]
    have := conj_mem_of_aff H hs α⁻¹ ((affSub 10).inv_mem hα)
    rwa [inv_inv] at this
  · rw [mem_cj]
    have e : α⁻¹ * (α * h * β * sigma * (α * h * β)⁻¹) * α = h * (β * sigma * β⁻¹) * h⁻¹ := by
      simp [mul_assoc]
    rw [e]
    exact H.mul_mem (H.mul_mem hh (conj_mem_of_aff H hs β hβ)) (H.inv_mem hh)
  · intro e
    apply hn
    have e' : h = α⁻¹ * β⁻¹ := by
      have := congrArg (fun x => α⁻¹ * x * β⁻¹) e
      simpa [mul_assoc] using this
    rw [e']
    exact (affSub 10).mul_mem ((affSub 10).inv_mem hα) ((affSub 10).inv_mem hβ)

theorem val_ne (c : Perm (Fin 11)) {x y : Fin 11} (h : x ≠ y) : (c x).val ≠ (c y).val :=
  fun e => h (c.injective (Fin.ext e))

theorem prF_absurd (c : Perm (Fin 11)) (hfree : APfree c) (j : ℕ) (hj : j ≤ 10)
    (h : prF (10 - j) (pre (dg (enc c)) j) = true) : False := by
  interval_cases j
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h
  · exact pl3_absurd c hfree 4 (by norm_num) (by norm_num) h
  · exact pl4_absurd c hfree 5 (by norm_num) (by norm_num) h
  · exact pl5_absurd c hfree 6 (by norm_num) (by norm_num) h
  · exact pl6_absurd c hfree 7 (by norm_num) (by norm_num) h
  · exact pl7_absurd c hfree 8 (by norm_num) (by norm_num) h
  · exact pl8_absurd c hfree 9 (by norm_num) (by norm_num) h
  · exact pl9_absurd c hfree 10 (by norm_num) (by norm_num) h

theorem stepA2 (H₂ : Subgroup (Perm (Fin 11))) (c : Perm (Fin 11)) (hs : sigma ∈ H₂)
    (ht : c * sigma * c⁻¹ ∈ H₂) (hc1 : c ≠ 1) (c0 : c 0 = 0) (c1 : c 1 = 1)
    (c2 : c 2 = 2 ∨ APfree c) :
    alternatingGroup (Fin 11) ≤ H₂ ∨ lam ∈ H₂ ∨ kap * lam * kap⁻¹ ∈ H₂ := by
  have z0 : (c 0).val = 0 := by rw [c0]; rfl
  have z1 : (c 1).val = 1 := by rw [c1]; rfl
  have l2 := (c 2).isLt
  have l3 := (c 3).isLt
  have l4 := (c 4).isLt
  have n20 := val_ne c (show (2 : Fin 11) ≠ 0 by decide)
  have n21 := val_ne c (show (2 : Fin 11) ≠ 1 by decide)
  have n30 := val_ne c (show (3 : Fin 11) ≠ 0 by decide)
  have n31 := val_ne c (show (3 : Fin 11) ≠ 1 by decide)
  have n32 := val_ne c (show (3 : Fin 11) ≠ 2 by decide)
  have n40 := val_ne c (show (4 : Fin 11) ≠ 0 by decide)
  have n41 := val_ne c (show (4 : Fin 11) ≠ 1 by decide)
  have n42 := val_ne c (show (4 : Fin 11) ≠ 2 by decide)
  have n43 := val_ne c (show (4 : Fin 11) ≠ 3 by decide)
  have hleaf : leafA (enc c) = true := by
    rcases c2 with c2 | hfree
    · have z2 : (c 2).val = 2 := by rw [c2]; rfl
      have hch := chA (c 3).val (c 4).val (by omega) (by omega) (by omega) (by omega) n43
      rcases chunk5 leafA noPr c c0 c1 (by rw [z2]; exact hch) with h | ⟨j, _, hj⟩
      · exact h
      · exact absurd hj Bool.false_ne_true
    · have z2 : (c 2).val ≠ 2 := by
        intro e
        have e2 : c 2 = 2 := Fin.ext e
        exact hfree 0 1 2 (by decide) (by decide) (by rw [c0, c1, e2]; decide)
      have hch := chF (c 2).val (c 3).val (by omega) (by omega) (by omega) (by omega) n32
      rcases chunk4 leafF prF c c0 c1 hch with h | ⟨j, hj10, hj⟩
      · simp only [leafF, Bool.or_eq_true] at h
        rcases h with h | h
        · exact (pl10_absurd c hfree 11 (by norm_num) le_rfl (by rw [pre_enc]; exact h)).elim
        · exact h
      · exact (prF_absurd c hfree j hj10 hj).elim
  rcases leafA_sound c H₂ hs ht hleaf with h | h | h | h
  · exact absurd h hc1
  · exact Or.inl (alt_of_has3 H₂ hs h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem caseB (H : Subgroup (Perm (Fin 11))) (hs : sigma ∈ H) (h : Perm (Fin 11)) (hh : h ∈ H)
    (hn : h ∉ affSub 10) :
    ∃ H' : Subgroup (Perm (Fin 11)), Cj H H' ∧ sigma ∈ H' ∧
      (alternatingGroup (Fin 11) ≤ H' ∨ lam ∈ H') := by
  obtain ⟨H₂, c, hc, hs2, ht, hc1, c0, c1, c2⟩ := stepA1 H hs h hh hn
  rcases stepA2 H₂ c hs2 ht hc1 c0 c1 c2 with hA | hl | hk
  · exact ⟨H₂, hc, hs2, Or.inl hA⟩
  · exact ⟨H₂, hc, hs2, Or.inr hl⟩
  · refine ⟨Subgroup.map (MulAut.conj kap⁻¹) H₂, cj_trans hc ⟨kap⁻¹, rfl⟩, ?_, Or.inr ?_⟩
    · rw [mem_cj, inv_inv, kap_inv, kap_sigma]
      exact H₂.pow_mem hs2 10
    · rw [mem_cj, inv_inv]
      exact hk

/-! ## Second enumeration: a subgroup containing `PSL(2,11)` -/

def O6 (z : Fin 11) : Prop := z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 10
def G3 (z : Fin 11) : Prop := z = 5 ∨ z = 8 ∨ z = 9

theorem twOK : ∀ b : Fin 11, b ≠ 0 →
    dg (evalW lc lc 7 (tw b.val)) 0 = 0 ∧ dg (evalW lc lc 7 (tw b.val)) b.val = 1 := by
  decide +kernel

theorem swOK : ∀ z : Fin 11, (z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 10) →
    dg (evalW lc lc 7 (sw z.val)) 0 = 0 ∧ dg (evalW lc lc 7 (sw z.val)) 1 = 1 ∧
      dg (evalW lc lc 7 (sw z.val)) z.val = 2 := by
  decide +kernel

theorem exT (b : Fin 11) (hb : b ≠ 0) : ∃ t ∈ Lg, t 0 = 0 ∧ t b = 1 := by
  obtain ⟨g, hg, e⟩ := evalW_mem Lg sigma_mem_L lam_mem_L lam_mem_L 7 (tw b.val)
  rw [enc_l] at e
  obtain ⟨k0, k1⟩ := twOK b hb
  rw [← e] at k0 k1
  refine ⟨g, hg, Fin.ext ?_, Fin.ext ?_⟩
  · rw [← dg_enc g 0]; exact k0
  · rw [← dg_enc g b]; exact k1

theorem exS (z : Fin 11) (hz : O6 z) : ∃ s ∈ Lg, s 0 = 0 ∧ s 1 = 1 ∧ s z = 2 := by
  obtain ⟨g, hg, e⟩ := evalW_mem Lg sigma_mem_L lam_mem_L lam_mem_L 7 (sw z.val)
  rw [enc_l] at e
  obtain ⟨k0, k1, k2⟩ := swOK z hz
  rw [← e] at k0 k1 k2
  refine ⟨g, hg, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [← dg_enc g 0]; exact k0
  · rw [← dg_enc g 1]; exact k1
  · rw [← dg_enc g z]; exact k2

theorem cls6 : ∀ p : Fin 11, p = 0 ∨ p = 1 ∨ O6 p ∨ G3 p := by
  unfold O6 G3; decide

theorem pig : ∀ p q r s : Fin 11, G3 p → G3 q → G3 r → G3 s →
    (p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s) := by
  rintro p q r s (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide

theorem normB (h : Perm (Fin 11)) : ∃ a ∈ Lg, ∃ b ∈ Lg,
    (a * h * b) 0 = 0 ∧ (a * h * b) 1 = 1 ∧ (a * h * b) 2 = 2 := by
  -- move `h 0` to `0` by a translation
  have e0 : (sigma ^ (11 - (h 0).val) * h) 0 = 0 := by
    rw [Perm.mul_apply, sigma_pow_apply]
    apply Fin.ext
    rw [Fin.val_add, Fin.val_natCast]
    have := (h 0).isLt
    show ((h 0).val + (11 - (h 0).val) % 11) % 11 = 0
    omega
  have hb : (sigma ^ (11 - (h 0).val) * h) 1 ≠ 0 := by
    intro e
    exact absurd ((sigma ^ (11 - (h 0).val) * h).injective (e.trans e0.symm)) (by decide)
  obtain ⟨t, ht, t0, t1⟩ := exT _ hb
  -- now `P₁ = t * sigma ^ _ * h` fixes 0 and 1
  have p0 : (t * (sigma ^ (11 - (h 0).val) * h)) 0 = 0 := by
    rw [Perm.mul_apply, e0, t0]
  have p1 : (t * (sigma ^ (11 - (h 0).val) * h)) 1 = 1 := by
    rw [Perm.mul_apply, t1]
  have key : ∀ x : Fin 11, O6 x → ¬ O6 ((t * (sigma ^ (11 - (h 0).val) * h)) x) →
      G3 ((t * (sigma ^ (11 - (h 0).val) * h)) x) := by
    intro x hx hno
    have x0 : x ≠ 0 := by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have x1 : x ≠ 1 := by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases cls6 ((t * (sigma ^ (11 - (h 0).val) * h)) x) with e | e | e | e
    · exact absurd ((t * (sigma ^ (11 - (h 0).val) * h)).injective (e.trans p0.symm)) x0
    · exact absurd ((t * (sigma ^ (11 - (h 0).val) * h)).injective (e.trans p1.symm)) x1
    · exact absurd e hno
    · exact e
  have ex : ∃ x : Fin 11, O6 x ∧ O6 ((t * (sigma ^ (11 - (h 0).val) * h)) x) := by
    by_contra hcon
    push Not at hcon
    have g2 := key 2 (Or.inl rfl) (hcon 2 (Or.inl rfl))
    have g3 := key 3 (Or.inr (Or.inl rfl)) (hcon 3 (Or.inr (Or.inl rfl)))
    have g4 := key 4 (Or.inr (Or.inr (Or.inl rfl))) (hcon 4 (Or.inr (Or.inr (Or.inl rfl))))
    have g6 := key 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (hcon 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have inj := (t * (sigma ^ (11 - (h 0).val) * h)).injective
    rcases pig _ _ _ _ g2 g3 g4 g6 with e | e | e | e | e | e
    · exact absurd (inj e) (by decide)
    · exact absurd (inj e) (by decide)
    · exact absurd (inj e) (by decide)
    · exact absurd (inj e) (by decide)
    · exact absurd (inj e) (by decide)
    · exact absurd (inj e) (by decide)
  obtain ⟨x, hx, hy⟩ := ex
  obtain ⟨sx, hsx, sx0, sx1, sx2⟩ := exS x hx
  obtain ⟨sy, hsy, sy0, sy1, sy2⟩ := exS _ hy
  have i0 : sx⁻¹ 0 = 0 := Equiv.Perm.inv_eq_iff_eq.2 sx0.symm
  have i1 : sx⁻¹ 1 = 1 := Equiv.Perm.inv_eq_iff_eq.2 sx1.symm
  have i2 : sx⁻¹ 2 = x := Equiv.Perm.inv_eq_iff_eq.2 sx2.symm
  refine ⟨sy * t * sigma ^ (11 - (h 0).val),
    Lg.mul_mem (Lg.mul_mem hsy ht) (Lg.pow_mem sigma_mem_L _), sx⁻¹, Lg.inv_mem hsx, ?_, ?_, ?_⟩
  · have e : (sy * t * sigma ^ (11 - (h 0).val) * h * sx⁻¹) 0
        = sy ((t * (sigma ^ (11 - (h 0).val) * h)) (sx⁻¹ 0)) := by
      simp only [Perm.mul_apply]
    rw [e, i0, p0, sy0]
  · have e : (sy * t * sigma ^ (11 - (h 0).val) * h * sx⁻¹) 1
        = sy ((t * (sigma ^ (11 - (h 0).val) * h)) (sx⁻¹ 1)) := by
      simp only [Perm.mul_apply]
    rw [e, i1, p1, sy1]
  · have e : (sy * t * sigma ^ (11 - (h 0).val) * h * sx⁻¹) 2
        = sy ((t * (sigma ^ (11 - (h 0).val) * h)) (sx⁻¹ 2)) := by
      simp only [Perm.mul_apply]
    rw [e, i2, sy2]

theorem enumB (H : Subgroup (Perm (Fin 11))) (hs : sigma ∈ H) (hl : lam ∈ H) :
    H = Lg ∨ H = Mg ∨ alternatingGroup (Fin 11) ≤ H := by
  by_cases hA : alternatingGroup (Fin 11) ≤ H
  · exact Or.inr (Or.inr hA)
  have hL : Lg ≤ H := L_le H hs hl
  have key : ∀ h ∈ H, h ∈ Lg ∨ (mu ∈ H ∧ h ∈ Mg) := by
    intro h hh
    obtain ⟨a, ha, b, hb, c0, c1, c2⟩ := normB h
    have hP : a * h * b ∈ H := H.mul_mem (H.mul_mem (hL ha) hh) (hL hb)
    have back : ∀ N : Subgroup (Perm (Fin 11)), Lg ≤ N → a * h * b ∈ N → h ∈ N := by
      intro N hN hx
      have e : h = a⁻¹ * (a * h * b) * b⁻¹ := by simp [mul_assoc]
      rw [e]
      exact N.mul_mem (N.mul_mem (N.inv_mem (hN ha)) hx) (N.inv_mem (hN hb))
    have hleaf : leafB (enc (a * h * b)) = true := by
      have z2 : ((a * h * b) 2).val = 2 := by rw [c2]; rfl
      have l3 := ((a * h * b) 3).isLt
      have l4 := ((a * h * b) 4).isLt
      have z0 : ((a * h * b) 0).val = 0 := by rw [c0]; rfl
      have z1 : ((a * h * b) 1).val = 1 := by rw [c1]; rfl
      have n30 := val_ne (a * h * b) (show (3 : Fin 11) ≠ 0 by decide)
      have n31 := val_ne (a * h * b) (show (3 : Fin 11) ≠ 1 by decide)
      have n32 := val_ne (a * h * b) (show (3 : Fin 11) ≠ 2 by decide)
      have n40 := val_ne (a * h * b) (show (4 : Fin 11) ≠ 0 by decide)
      have n41 := val_ne (a * h * b) (show (4 : Fin 11) ≠ 1 by decide)
      have n42 := val_ne (a * h * b) (show (4 : Fin 11) ≠ 2 by decide)
      have n43 := val_ne (a * h * b) (show (4 : Fin 11) ≠ 3 by decide)
      have hch := chB ((a * h * b) 3).val ((a * h * b) 4).val (by omega) (by omega) (by omega)
        (by omega) n43
      rcases chunk5 leafB noPr (a * h * b) c0 c1 (by rw [z2]; exact hch) with h' | ⟨j, _, hj⟩
      · exact h'
      · exact absurd hj Bool.false_ne_true
    rcases leafB_sound _ H hs hl hP hleaf with e | h3 | ⟨hm, hPM⟩
    · exact Or.inl (back Lg le_rfl (by rw [e]; exact Lg.one_mem))
    · exact absurd (alt_of_has3 H hs h3) hA
    · exact Or.inr ⟨hm, back Mg L_le_M hPM⟩
  by_cases hLe : H ≤ Lg
  · exact Or.inl (le_antisymm hLe hL)
  · right; left
    obtain ⟨h, hh, hnL⟩ := SetLike.not_le_iff_exists.1 hLe
    have hm : mu ∈ H := by
      rcases key h hh with h' | ⟨hm, _⟩
      · exact absurd h' hnL
      · exact hm
    apply le_antisymm
    · intro x hx
      rcases key x hx with h' | ⟨_, h'⟩
      · exact L_le_M h'
      · exact h'
    · exact M_le H hs hl hm

/-! ## The eight representatives are pairwise non-conjugate -/

theorem sigma_alt : sigma ∈ alternatingGroup (Fin 11) := by
  have e : sigma = sigma ^ 6 * sigma ^ 6 := by
    rw [← pow_add, show 6 + 6 = 11 + 1 from rfl, pow_add, sigma_pow_eleven, one_mul, pow_one]
  rw [Equiv.Perm.mem_alternatingGroup, e, map_mul, Int.units_mul_self]

theorem lam_alt : lam ∈ alternatingGroup (Fin 11) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  simp [lam, Equiv.Perm.sign_swap']

theorem mu_alt : mu ∈ alternatingGroup (Fin 11) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  simp [mu, Equiv.Perm.sign_swap']

theorem c3_alt : c3 ∈ alternatingGroup (Fin 11) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  simp [c3, Equiv.Perm.sign_swap']

theorem kap_not_alt : kap ∉ alternatingGroup (Fin 11) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  simp [kap, Equiv.Perm.sign_swap']

theorem lam0 : lam 0 = 0 := by decide +kernel
theorem lam1 : lam 1 = 1 := by decide +kernel
theorem lam2 : lam 2 = 3 := by decide +kernel

theorem lam_not_aff : lam ∉ affSub 10 := by
  rintro ⟨a, b, ha, _, e⟩
  have h0 := congrArg (fun f : Perm (Fin 11) => f 0) e
  have h1 := congrArg (fun f : Perm (Fin 11) => f 1) e
  have h2 := congrArg (fun f : Perm (Fin 11) => f 2) e
  simp only [aff_apply ha] at h0 h1 h2
  rw [lam0] at h0
  rw [lam1] at h1
  rw [lam2] at h2
  have hb : b = 0 := by linear_combination -h0
  have ha1 : a = 1 := by linear_combination -h1 + h0
  rw [hb, ha1] at h2
  exact absurd h2 (by decide)

theorem aff3OK : evalW lc lc 7 aff3w = enc (aff 3 0) := by decide +kernel

theorem aff3_mem_L : aff 3 0 ∈ Lg := by
  obtain ⟨g, hg, e⟩ := evalW_mem Lg sigma_mem_L lam_mem_L lam_mem_L 7 aff3w
  rw [enc_l, aff3OK] at e
  rw [← enc_inj e]
  exact hg

theorem F55_le_L : affSub 5 ≤ Lg := by
  rintro _ ⟨a, b, ha, h5, rfl⟩
  obtain ⟨k, hk⟩ := F6 a h5
  rw [aff_split ha b, hk, ← aff_pow (by decide)]
  exact Lg.mul_mem (Lg.pow_mem sigma_mem_L _) (Lg.pow_mem aff3_mem_L _)

theorem memL_one : mem tblL0 idc = true := by decide +kernel
theorem memM_one : mem tblM0 idc = true := by decide +kernel
theorem memL_mu : mem tblL0 mc = false := by decide +kernel
theorem memM_c3 : mem tblM0 c3c = false := by decide +kernel

theorem mu_not_L : mu ∉ Lg := by
  intro h
  have := mem_of_closure tblL0 lam lam lam_sq lam_sq memL_one
    (by rw [enc_l]; exact clos_all tblL0 lc lc closL_0.down closL_1.down closL_2.down closL_3.down) mu h
  rw [enc_m, memL_mu] at this
  exact Bool.false_ne_true this

theorem c3_not_M : c3 ∉ Mg := by
  intro h
  have := mem_of_closure tblM0 lam mu lam_sq mu_sq memM_one
    (by rw [enc_l, enc_m]; exact clos_all tblM0 lc mc closM_0.down closM_1.down closM_2.down closM_3.down) c3 h
  rw [enc_c3, memM_c3] at this
  exact Bool.false_ne_true this

theorem M_le_alt : Mg ≤ alternatingGroup (Fin 11) := M_le _ sigma_alt lam_alt mu_alt

theorem aff3_not (d : ℕ) (h3 : ¬ (3 : Fin 11) ^ d = 1) : aff 3 0 ∉ affSub d := by
  rintro ⟨a, b, ha, had, e⟩
  have := (aff_inj (by decide) ha e).1
  rw [← this] at had
  exact h3 had

def E : Fin 5 → Subgroup (Perm (Fin 11)) :=
  ![affSub 1, affSub 5, Lg, Mg, alternatingGroup (Fin 11)]

def O : Fin 3 → Subgroup (Perm (Fin 11)) := ![affSub 2, affSub 10, ⊤]

def R : Fin 5 ⊕ Fin 3 → Subgroup (Perm (Fin 11)) := Sum.elim E O

theorem chE1 : affSub 1 < affSub 5 :=
  SetLike.lt_iff_le_and_exists.2 ⟨affSub_mono (by norm_num), aff 3 0,
    aff_mem 5 (by decide) (by decide) 0, aff3_not 1 (by decide)⟩

theorem chE2 : affSub 5 < Lg :=
  SetLike.lt_iff_le_and_exists.2 ⟨F55_le_L, lam, lam_mem_L,
    fun h => lam_not_aff (affSub_mono (by norm_num) h)⟩

theorem chE3 : Lg < Mg := SetLike.lt_iff_le_and_exists.2 ⟨L_le_M, mu, mu_mem_M, mu_not_L⟩

theorem chE4 : Mg < alternatingGroup (Fin 11) :=
  SetLike.lt_iff_le_and_exists.2 ⟨M_le_alt, c3, c3_alt, c3_not_M⟩

theorem chO1 : affSub 2 < affSub 10 :=
  SetLike.lt_iff_le_and_exists.2 ⟨affSub_mono (by norm_num), aff 3 0,
    aff_mem10 (by decide) 0, aff3_not 2 (by decide)⟩

theorem chO2 : affSub 10 < (⊤ : Subgroup (Perm (Fin 11))) :=
  SetLike.lt_iff_le_and_exists.2 ⟨le_top, lam, Subgroup.mem_top _, lam_not_aff⟩

theorem hE : StrictMono E :=
  Fin.strictMono_iff_lt_succ.2 (by
    intro i
    fin_cases i
    exacts [chE1, chE2, chE3, chE4])

theorem hO : StrictMono O :=
  Fin.strictMono_iff_lt_succ.2 (by
    intro i
    fin_cases i
    exacts [chO1, chO2])

theorem E_le_alt (i : Fin 5) : E i ≤ alternatingGroup (Fin 11) :=
  hE.monotone (Fin.le_last i)

theorem O_not_alt (j : Fin 3) : ¬ O j ≤ alternatingGroup (Fin 11) := by
  intro h
  have h0 : O 0 ≤ O j := hO.monotone (Fin.zero_le j)
  have hk : kap ∈ O 0 := by
    show kap ∈ affSub 2
    rw [kap_eq]
    exact aff_mem 2 (by decide) (by decide) 0
  exact kap_not_alt (h (h0 hk))

theorem hdiff : ∀ i j : Fin 5 ⊕ Fin 3, Cj (R i) (R j) → i = j
  | Sum.inl i, Sum.inl j, h => by
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact absurd (hE hlt) (cj_not_lt h).1
      · rw [he]
      · exact absurd (hE hgt) (cj_not_lt h).2
  | Sum.inr i, Sum.inr j, h => by
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact absurd (hO hlt) (cj_not_lt h).1
      · rw [he]
      · exact absurd (hO hgt) (cj_not_lt h).2
  | Sum.inl i, Sum.inr j, h => absurd ((cj_alt h).1 (E_le_alt i)) (O_not_alt j)
  | Sum.inr i, Sum.inl j, h => absurd ((cj_alt h).2 (E_le_alt j)) (O_not_alt i)

theorem sigma_mem_R : ∀ i : Fin 5 ⊕ Fin 3, sigma ∈ R i
  | Sum.inl i => by
      have h0 : E 0 ≤ E i := hE.monotone (Fin.zero_le i)
      exact h0 (sigma_mem_aff 1)
  | Sum.inr j => by
      have h0 : O 0 ≤ O j := hO.monotone (Fin.zero_le j)
      exact h0 (sigma_mem_aff 2)

/-! ## Every transitive subgroup is conjugate to a representative -/

theorem classify (H : Subgroup (Perm (Fin 11))) (hT : TransitiveSubgroup 11 H) :
    ∃ i : Fin 5 ⊕ Fin 3, Cj H (R i) := by
  have fin : ∀ K : Subgroup (Perm (Fin 11)), alternatingGroup (Fin 11) ≤ K →
      ∃ i : Fin 5 ⊕ Fin 3, Cj K (R i) := by
    intro K hK
    rcases alt_or_top K hK with e | e
    · exact ⟨Sum.inl 4, by rw [e]; exact cj_refl _⟩
    · exact ⟨Sum.inr 2, by rw [e]; exact cj_refl _⟩
  have main : ∀ H1 : Subgroup (Perm (Fin 11)), sigma ∈ H1 →
      ∃ i : Fin 5 ⊕ Fin 3, Cj H1 (R i) := by
    intro H1 hs
    by_cases hle : H1 ≤ affSub 10
    · rcases affClass H1 hs hle with e | e | e | e
      · exact ⟨Sum.inl 0, by rw [e]; exact cj_refl _⟩
      · exact ⟨Sum.inr 0, by rw [e]; exact cj_refl _⟩
      · exact ⟨Sum.inl 1, by rw [e]; exact cj_refl _⟩
      · exact ⟨Sum.inr 1, by rw [e]; exact cj_refl _⟩
    · obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.1 hle
      obtain ⟨H', hc, hs', hcase⟩ := caseB H1 hs h hh hn
      rcases hcase with hA | hl
      · obtain ⟨i, hi⟩ := fin H' hA
        exact ⟨i, cj_trans hc hi⟩
      · rcases enumB H' hs' hl with e | e | hA
        · exact ⟨Sum.inl 2, cj_trans hc (by rw [e]; exact cj_refl _)⟩
        · exact ⟨Sum.inl 3, cj_trans hc (by rw [e]; exact cj_refl _)⟩
        · obtain ⟨i, hi⟩ := fin H' hA
          exact ⟨i, cj_trans hc hi⟩
  obtain ⟨g, hg⟩ := exists_conj_sigma H hT
  obtain ⟨i, hi⟩ := main _ hg
  exact ⟨i, cj_trans ⟨g, rfl⟩ hi⟩

/-! ## Counting the conjugacy classes

The count follows the same outline as the merged degree-7 sibling step
(`oeis-a002106.R1.H2.R1.H1`, by @kkvirani): exhibit representatives, show they are pairwise
non-conjugate, and show every transitive subgroup is conjugate to one of them. -/

def reps (i : Fin 5 ⊕ Fin 3) : T 11 := ⟨R i, trans_of_sigma _ (sigma_mem_R i)⟩

theorem a11 : a 11 = 8 := by
  have inj : Function.Injective (fun i : Fin 5 ⊕ Fin 3 => Quotient.mk (conjSetoid 11) (reps i)) := by
    intro i j h
    have h' : conjRel 11 (reps i) (reps j) := Quotient.exact h
    exact hdiff i j h'
  have surj : Function.Surjective
      (fun i : Fin 5 ⊕ Fin 3 => Quotient.mk (conjSetoid 11) (reps i)) := by
    intro q
    induction q using Quotient.inductionOn with
    | h p =>
      obtain ⟨i, hi⟩ := classify p.1 p.2
      have h' : conjRel 11 p (reps i) := hi
      exact ⟨i, Quotient.sound ((conjSetoid 11).iseqv.symm h')⟩
  have e := Nat.card_congr (Equiv.ofBijective _ ⟨inj, surj⟩)
  unfold a
  rw [← Nat.card_eq_fintype_card, ← e, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

end OMA.A002106Deg11

theorem result : OMA.R_oeis_a002106_R1_H2_R1.H2 := OMA.A002106Deg11.a11

end Child1

theorem OMA.solution : OMA.R_oeis_a002106_R1.H2 := OMA.R_oeis_a002106_R1_H2_R1.main Child0.result Child1.result
