import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of `Erdos1160.erdos_1160.R2.H4.R1.H1.R1.H1`

Proves `Erdos1160.g (2 * p ^ 2) ≤ Erdos1160.g (2 ^ m)` for every odd prime `p` and every `m ≥ 3`
with `2 ^ (m - 1) < 2 * p ^ 2 < 2 ^ m`.

* **Upper bound (`g (2 * p ^ 2) ≤ 5`):** The Sylow `p`-subgroup `P` has index `2` (hence is normal)
  and order `p ^ 2` (hence is abelian). An element `t` of order `2` acts on `P` by an involution
  `α`. If `P` is cyclic (`C_{p²}`), `α` maps a generator to `±1` (`2` classes). If `P` has
  exponent `p` (`C_p × C_p`), `p` odd splits `P = V₊ × V₋` via `x = (x · α x)^h · (x · (α x)⁻¹)^h`
  with `h = (p + 1) / 2`, giving `|V₊| ∈ {1, p, p ^ 2}` (`3` classes).
* **Lower bound (`7 ≤ g (2 ^ m)` for `m ≥ 5`):** Seven explicit abelian `2`-groups separated by
  `(c₂, c₄)`, where `cₖ = |{x : G // x ^ k = 1}|`.
-/

namespace Erdos1160R2H4R1H1H1

open CategoryTheory Erdos1160

private def classes (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

private theorem mk_eq_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

private theorem mulEquiv_of_mk_eq {G H : FiniteGrp.{0}}
    (h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H) :
    Nonempty (G ≃* H) := by
  obtain ⟨iso⟩ := Quotient.exact h
  exact ⟨((inducedFunctor FiniteGrp.toGrp).mapIso iso).groupIsoToMulEquiv⟩

private theorem classes_finite (n : ℕ) : (classes n).Finite := by
  classical
  let G (c : classes n) : FiniteGrp.{0} := c.property.choose
  have rep (c : classes n) : Nat.card (G c) = n ∧ Quotient.mk _ (G c) = c.val :=
    c.property.choose_spec
  let label (c : classes n) : G c ≃ Fin n := (Finite.equivFin _).trans (finCongr (rep c).1)
  let table (c : classes n) (x y : Fin n) := label c ((label c).symm x * (label c).symm y)
  have hinj : Function.Injective table := by
    intro c d h
    let e : G c ≃* G d :=
      { (label c).trans (label d).symm with
        map_mul' := fun x y => by
          apply (label d).injective
          simpa [table] using congrFun (congrFun h (label c x)) (label c y) }
    apply Subtype.ext
    rw [← (rep c).2, ← (rep d).2]
    exact mk_eq_of_mulEquiv e
  exact Set.finite_coe_iff.mp (Finite.of_injective table hinj)

private theorem le_g_of_inv {n : ℕ} {α β : Type*} [Fintype α]
    (f : α → FiniteGrp.{0}) (hcard : ∀ a, Nat.card (f a) = n)
    (inv : FiniteGrp.{0} → β)
    (hinv : ∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → inv G = inv H)
    (hinj : Function.Injective (fun a => inv (f a))) :
    Fintype.card α ≤ g n := by
  change Fintype.card α ≤ (classes n).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  have : Finite ↥(classes n) := (classes_finite n).to_subtype
  let emb : α → classes n := fun a => ⟨Quotient.mk _ (f a), f a, hcard a, rfl⟩
  refine Nat.card_le_card_of_injective emb fun a b h => hinj ?_
  exact hinv _ _ (mulEquiv_of_mk_eq (congrArg Subtype.val h))

private theorem g_le_of_matches {n : ℕ} {α : Type*} [Finite α]
    (M : FiniteGrp.{0} → α → Prop)
    (hex : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ a : α, M G a)
    (hsep : ∀ (G H : FiniteGrp.{0}) (a : α),
      Nat.card G = n → Nat.card H = n → M G a → M H a → Nonempty (G ≃* H)) :
    g n ≤ Nat.card α := by
  classical
  change (classes n).ncard ≤ Nat.card α
  rw [← Nat.card_coe_set_eq]
  let toA : classes n → α := fun c => (hex c.property.choose c.property.choose_spec.1).choose
  refine Nat.card_le_card_of_injective toA fun c₁ c₂ h => ?_
  have h1 := (hex c₁.property.choose c₁.property.choose_spec.1).choose_spec
  have h2 := (hex c₂.property.choose c₂.property.choose_spec.1).choose_spec
  dsimp only [toA] at h
  rw [← h] at h2
  obtain ⟨e⟩ := hsep _ _ _ c₁.property.choose_spec.1 c₂.property.choose_spec.1 h1 h2
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
  exact mk_eq_of_mulEquiv e

/- ## Part 1: Lower bound `7 ≤ g (2 ^ m)` for all `m ≥ 5` -/

private noncomputable def powCard (G : Type*) [Group G] (k : ℕ) : ℕ :=
  Nat.card {x : G // x ^ k = 1}

private theorem powCard_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    powCard G k = powCard H k := by
  unfold powCard
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

private theorem powCard_prod (G H : Type*) [Group G] [Group H] (k : ℕ) :
    powCard (G × H) k = powCard G k * powCard H k := by
  unfold powCard
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => (⟨p.1.1, by simpa using congrArg Prod.fst p.2⟩,
                         ⟨p.1.2, by simpa using congrArg Prod.snd p.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }

private abbrev C2 (k : ℕ) : Type := Multiplicative (ZMod (2 ^ k))

private theorem card_C2 (k : ℕ) : Nat.card (C2 k) = 2 ^ k := by
  haveI : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem powCard_C2_le (a b : ℕ) (hb : b ≤ a) :
    powCard (C2 a) (2 ^ b) = 2 ^ b := by
  haveI : NeZero (2 ^ a) := ⟨(Nat.two_pow_pos a).ne'⟩
  have hsplit : 2 ^ b * 2 ^ (a - b) = 2 ^ a := by rw [← pow_add, Nat.add_sub_of_le hb]
  have hpos : 0 < 2 ^ (a - b) := Nat.two_pow_pos (a - b)
  unfold powCard
  let phi : Fin (2 ^ b) → {x : C2 a // x ^ (2 ^ b) = 1} := fun i =>
    ⟨Multiplicative.ofAdd ((i.1 * 2 ^ (a - b) : ℕ) : ZMod (2 ^ a)), by
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      have hz : ((2 ^ b * (i.1 * 2 ^ (a - b)) : ℕ) : ZMod (2 ^ a)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ⟨i.1, by rw [← hsplit]; ring⟩
      simpa [nsmul_eq_mul, Nat.cast_mul] using hz⟩
  refine (Nat.card_congr (Equiv.ofBijective phi ⟨?_, ?_⟩)).symm.trans (Nat.card_fin (2 ^ b))
  · intro i j hij
    have hv := congrArg (fun p : {x : C2 a // x ^ (2 ^ b) = 1} => (Multiplicative.toAdd p.1).val) hij
    dsimp only [phi] at hv
    have hi : i.1 * 2 ^ (a - b) < 2 ^ a := by
      calc i.1 * 2 ^ (a - b) < 2 ^ b * 2 ^ (a - b) := Nat.mul_lt_mul_of_pos_right i.2 hpos
        _ = 2 ^ a := hsplit
    have hj : j.1 * 2 ^ (a - b) < 2 ^ a := by
      calc j.1 * 2 ^ (a - b) < 2 ^ b * 2 ^ (a - b) := Nat.mul_lt_mul_of_pos_right j.2 hpos
        _ = 2 ^ a := hsplit
    simp only [toAdd_ofAdd] at hv
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hv)
  · rintro ⟨x, hx⟩
    let z : ZMod (2 ^ a) := Multiplicative.toAdd x
    have hz0 : ((2 ^ b * z.val : ℕ) : ZMod (2 ^ a)) = 0 := by
      have h' := congrArg Multiplicative.toAdd hx
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h'
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact h'
    have hdvd : 2 ^ b * 2 ^ (a - b) ∣ 2 ^ b * z.val :=
      hsplit.symm ▸ (ZMod.natCast_eq_zero_iff _ _).mp hz0
    obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos b)).mp hdvd
    have hqlt : q < 2 ^ b := by
      by_contra! hge
      have := z.val_lt
      have : 2 ^ a ≤ z.val := by
        calc 2 ^ a = 2 ^ b * 2 ^ (a - b) := hsplit.symm
          _ ≤ q * 2 ^ (a - b) := Nat.mul_le_mul_right _ hge
          _ = z.val := by rw [hq, mul_comm]
      omega
    refine ⟨⟨q, hqlt⟩, Subtype.ext ?_⟩
    apply Multiplicative.toAdd.injective
    change ((q * 2 ^ (a - b) : ℕ) : ZMod (2 ^ a)) = z
    rw [mul_comm, ← hq, ZMod.natCast_zmod_val]

private theorem powCard_C2_one_four : powCard (C2 1) 4 = 2 := by
  unfold powCard
  have hall : ∀ x : C2 1, x ^ 4 = 1 := fun x => by
    have h2 : x ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      have : ∀ z : ZMod 2, 2 • z = 0 := by decide
      exact this _
    calc x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [h2, one_pow]
  have e : {x : C2 1 // x ^ 4 = 1} ≃ C2 1 :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hall x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_C2]; norm_num

private noncomputable def inv24 (G : FiniteGrp.{0}) : ℕ × ℕ := (powCard G 2, powCard G 4)

private theorem seven_le_g_two_pow {m : ℕ} (hm : 5 ≤ m) : 7 ≤ g (2 ^ m) := by
  let r := m - 5
  have hrm : r + 5 = m := Nat.sub_add_cancel hm
  let fam : Fin 7 → FiniteGrp.{0}
    | ⟨0, _⟩ => FiniteGrp.of (C2 (r + 5))
    | ⟨1, _⟩ => FiniteGrp.of (C2 (r + 4) × C2 1)
    | ⟨2, _⟩ => FiniteGrp.of (C2 (r + 3) × C2 2)
    | ⟨3, _⟩ => FiniteGrp.of (C2 (r + 3) × C2 1 × C2 1)
    | ⟨4, _⟩ => FiniteGrp.of (C2 (r + 2) × C2 2 × C2 1)
    | ⟨5, _⟩ => FiniteGrp.of (C2 (r + 2) × C2 1 × C2 1 × C2 1)
    | ⟨6, _⟩ => FiniteGrp.of (C2 (r + 1) × C2 1 × C2 1 × C2 1 × C2 1)
  have hcard : ∀ i : Fin 7, Nat.card (fam i) = 2 ^ m := fun i => by
    fin_cases i
    · show Nat.card (C2 (r + 5)) = 2 ^ m; rw [card_C2]; exact congrArg (2 ^ ·) (by omega)
    · show Nat.card (C2 (r + 4) × C2 1) = 2 ^ m
      simp only [Nat.card_prod, card_C2, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    · show Nat.card (C2 (r + 3) × C2 2) = 2 ^ m
      simp only [Nat.card_prod, card_C2, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    · show Nat.card (C2 (r + 3) × C2 1 × C2 1) = 2 ^ m
      simp only [Nat.card_prod, card_C2, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    · show Nat.card (C2 (r + 2) × C2 2 × C2 1) = 2 ^ m
      simp only [Nat.card_prod, card_C2, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    · show Nat.card (C2 (r + 2) × C2 1 × C2 1 × C2 1) = 2 ^ m
      simp only [Nat.card_prod, card_C2, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    · show Nat.card (C2 (r + 1) × C2 1 × C2 1 × C2 1 × C2 1) = 2 ^ m
      simp only [Nat.card_prod, card_C2, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hp2 : ∀ k, 1 ≤ k → powCard (C2 k) 2 = 2 := fun k hk => by
    simpa using powCard_C2_le k 1 hk
  have hp4 : ∀ k, 2 ≤ k → powCard (C2 k) 4 = 4 := fun k hk => by
    simpa using powCard_C2_le k 2 hk
  have h0 : inv24 (fam ⟨0, by decide⟩) = (2, 4) := by
    show (powCard (C2 (r + 5)) 2, powCard (C2 (r + 5)) 4) = (2, 4)
    rw [hp2 (r + 5) (by omega), hp4 (r + 5) (by omega)]
  have h1 : inv24 (fam ⟨1, by decide⟩) = (4, 8) := by
    show (powCard (C2 (r + 4) × C2 1) 2, powCard (C2 (r + 4) × C2 1) 4) = (4, 8)
    rw [powCard_prod, powCard_prod, hp2 (r + 4) (by omega), hp2 1 le_rfl,
      hp4 (r + 4) (by omega), powCard_C2_one_four]
  have h2 : inv24 (fam ⟨2, by decide⟩) = (4, 16) := by
    show (powCard (C2 (r + 3) × C2 2) 2, powCard (C2 (r + 3) × C2 2) 4) = (4, 16)
    rw [powCard_prod, powCard_prod, hp2 (r + 3) (by omega), hp2 2 (by omega),
      hp4 (r + 3) (by omega), hp4 2 le_rfl]
  have h3 : inv24 (fam ⟨3, by decide⟩) = (8, 16) := by
    show (powCard (C2 (r + 3) × C2 1 × C2 1) 2, powCard (C2 (r + 3) × C2 1 × C2 1) 4) = (8, 16)
    simp only [powCard_prod, hp2 (r + 3) (by omega), hp2 1 le_rfl,
      hp4 (r + 3) (by omega), powCard_C2_one_four]
  have h4 : inv24 (fam ⟨4, by decide⟩) = (8, 32) := by
    show (powCard (C2 (r + 2) × C2 2 × C2 1) 2, powCard (C2 (r + 2) × C2 2 × C2 1) 4) = (8, 32)
    simp only [powCard_prod, hp2 (r + 2) (by omega), hp2 2 (by omega), hp2 1 le_rfl,
      hp4 (r + 2) (by omega), hp4 2 le_rfl, powCard_C2_one_four]
  have h5 : inv24 (fam ⟨5, by decide⟩) = (16, 32) := by
    show (powCard (C2 (r + 2) × C2 1 × C2 1 × C2 1) 2,
          powCard (C2 (r + 2) × C2 1 × C2 1 × C2 1) 4) = (16, 32)
    simp only [powCard_prod, hp2 (r + 2) (by omega), hp2 1 le_rfl,
      hp4 (r + 2) (by omega), powCard_C2_one_four]
  have h6 : (inv24 (fam ⟨6, by decide⟩)).1 = 32 := by
    show powCard (C2 (r + 1) × C2 1 × C2 1 × C2 1 × C2 1) 2 = 32
    simp only [powCard_prod, hp2 (r + 1) (by omega), hp2 1 le_rfl]
  have hinv : ∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → inv24 G = inv24 H := by
    rintro G H ⟨e⟩
    exact Prod.ext (powCard_congr e 2) (powCard_congr e 4)
  have hf_val : ∀ i : Fin 7, (inv24 (fam i)).1 =
      match i.1 with | 0 => 2 | 1 => 4 | 2 => 4 | 3 => 8 | 4 => 8 | 5 => 16 | _ => 32 := fun i => by
    fin_cases i
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.fst h3
    · exact congrArg Prod.fst h4
    · exact congrArg Prod.fst h5
    · exact h6
  have hs_val : ∀ i : Fin 7, (inv24 (fam i)).2 =
      match i.1 with | 0 => 4 | 1 => 8 | 2 => 16 | 3 => 16 | 4 => 32 | 5 => 32 | _ => (inv24 (fam ⟨6, by decide⟩)).2 := fun i => by
    fin_cases i
    · exact congrArg Prod.snd h0
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.snd h3
    · exact congrArg Prod.snd h4
    · exact congrArg Prod.snd h5
    · rfl
  have hinj : Function.Injective (fun i => inv24 (fam i)) := by
    intro i j hij
    have hf : (inv24 (fam i)).1 = (inv24 (fam j)).1 := congrArg Prod.fst hij
    have hs : (inv24 (fam i)).2 = (inv24 (fam j)).2 := congrArg Prod.snd hij
    rw [hf_val i, hf_val j] at hf
    rw [hs_val i, hs_val j] at hs
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    apply Fin.ext
    dsimp only at hf hs ⊢
    interval_cases iv <;> interval_cases jv <;> simp only at hf hs <;> first | rfl | omega
  simpa using le_g_of_inv fam hcard inv24 hinv hinj

/- ## Part 2: Power indexing by `ZMod n` and group theory helpers -/

private theorem pow_mod_of_pow_eq_one {G : Type*} [Group G] {x : G} {n : ℕ}
    (hx : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hx, one_pow, one_mul]

private theorem zmod_pow_add {G : Type*} [Group G] {x : G} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (i j : ZMod n) : x ^ i.val * x ^ j.val = x ^ (i + j).val := by
  rw [← pow_add, ZMod.val_add, pow_mod_of_pow_eq_one hx]

private theorem zmod_pow_inj {G : Type*} [Group G] {x : G} {n : ℕ} [NeZero n]
    (hx : orderOf x = n) {i j : ZMod n} (h : x ^ i.val = x ^ j.val) : i = j := by
  apply ZMod.val_injective n
  have hmod : i.val % orderOf x = j.val % orderOf x := pow_eq_pow_iff_modEq.mp h
  have hi : i.val < orderOf x := by rw [hx]; exact i.val_lt
  have hj : j.val < orderOf x := by rw [hx]; exact j.val_lt
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

private theorem zmod_pow_neg {G : Type*} [Group G] {x : G} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (i : ZMod n) : (x ^ i.val)⁻¹ = x ^ (-i).val := by
  apply inv_eq_of_mul_eq_one_right
  rw [zmod_pow_add hx, add_neg_cancel, ZMod.val_zero, pow_zero]

private theorem conj_sign_pow {G : Type*} [Group G] {t x : G} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (s : Bool)
    (hconj : t * x * t⁻¹ = if s then x⁻¹ else x) (i : ZMod n) :
    t * x ^ i.val * t⁻¹ = x ^ (if s then -i else i).val := by
  have h : t * x ^ i.val * t⁻¹ = (t * x * t⁻¹) ^ i.val := by
    rw [conj_pow]
  rw [h, hconj]
  cases s
  · rfl
  · simp only [ite_true, inv_pow, zmod_pow_neg hx]

private theorem zmod_prime_sq_sq_eq_one {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (c : ZMod (p ^ 2)) (hc : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
  haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hz : ((c.val : ℤ) ^ 2 - 1 : ℤ) = ((c.val : ℤ) - 1) * ((c.val : ℤ) + 1) := by ring
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ (c.val : ℤ) ^ 2 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hc, sub_self]
  rw [hz] at hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_both : ¬ ((p : ℤ) ∣ (c.val : ℤ) - 1 ∧ (p : ℤ) ∣ (c.val : ℤ) + 1) := by
    rintro ⟨h1, h2⟩
    have hsub : (p : ℤ) ∣ ((c.val : ℤ) + 1) - ((c.val : ℤ) - 1) := dvd_sub h2 h1
    have h2' : (p : ℤ) ∣ 2 := by simpa using hsub
    have h2N : p ∣ 2 := Int.ofNat_dvd.mp h2'
    have h3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
    have := Nat.le_of_dvd (by decide) h2N
    omega
  by_cases h1 : (p : ℤ) ∣ (c.val : ℤ) - 1
  · left
    have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((c.val : ℤ) + 1) := by
      rw [Nat.cast_pow]
      exact (hpZ.coprime_iff_not_dvd.mpr fun h2 => hp_not_both ⟨h1, h2⟩).pow_left
    have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ (c.val : ℤ) - 1 :=
      hcop.dvd_of_dvd_mul_right hdvd
    have h0 : (((c.val : ℤ) - 1 : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.mp h0
  · right
    have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((c.val : ℤ) - 1) := by
      rw [Nat.cast_pow]
      exact (hpZ.coprime_iff_not_dvd.mpr h1).pow_left
    have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (c.val : ℤ) + 1 :=
      hcop.dvd_of_dvd_mul_left hdvd
    have h0 : (((c.val : ℤ) + 1 : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact eq_neg_of_add_eq_zero_left h0

private theorem comm_of_card_prime_sq {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ^ 2) : ∀ x y : P, x * y = y * x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p P := IsPGroup.of_card hP
  have hntP : Nontrivial P := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hP]; nlinarith [hp.two_le]
  have hntZ : Nontrivial (Subgroup.center P) := hpg.center_nontrivial
  have hZpos : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.mpr hntZ
  have hZdvd : Nat.card (Subgroup.center P) ∣ p ^ 2 :=
    hP ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center P)
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hZdvd
  have hk1 : k = 1 ∨ k = 2 := by
    by_cases h0 : k = 0
    · rw [h0, pow_zero] at hk; omega
    · omega
  rcases hk1 with rfl | rfl
  · have hQcard : Nat.card (P ⧸ Subgroup.center P) = p := by
      have hm := Subgroup.card_mul_index (Subgroup.center P)
      rw [hk, pow_one, hP, Subgroup.index_eq_card] at hm
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith [sq p])
    have hcyc : IsCyclic (P ⧸ Subgroup.center P) := isCyclic_of_prime_card hQcard
    obtain ⟨q, hq⟩ := hcyc.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgen : ∀ x : P, ∃ (n : ℤ) (z : P), z ∈ Subgroup.center P ∧ x = g ^ n * z := by
      intro x
      obtain ⟨n, hn⟩ := hq (QuotientGroup.mk x)
      have hmem : (g ^ n)⁻¹ * x ∈ Subgroup.center P := by
        apply QuotientGroup.eq.mp
        simpa [map_zpow] using hn
      exact ⟨n, (g ^ n)⁻¹ * x, hmem, by group⟩
    intro x y
    obtain ⟨n₁, z₁, hz₁, rfl⟩ := hgen x
    obtain ⟨n₂, z₂, hz₂, rfl⟩ := hgen y
    have c1 : z₁ * g ^ n₂ = g ^ n₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ _).symm
    have c2 : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ _).symm
    have c3 : g ^ n₁ * z₂ = z₂ * g ^ n₁ := Subgroup.mem_center_iff.mp hz₂ _
    calc g ^ n₁ * z₁ * (g ^ n₂ * z₂)
        = g ^ n₁ * (z₁ * g ^ n₂) * z₂ := by group
      _ = g ^ n₁ * (g ^ n₂ * z₁) * z₂ := by rw [c1]
      _ = (g ^ n₁ * g ^ n₂) * (z₁ * z₂) := by group
      _ = (g ^ n₂ * g ^ n₁) * (z₂ * z₁) := by rw [← zpow_add, add_comm n₁ n₂, zpow_add, c2]
      _ = g ^ n₂ * (g ^ n₁ * z₂) * z₁ := by group
      _ = g ^ n₂ * (z₂ * g ^ n₁) * z₁ := by rw [c3]
      _ = g ^ n₂ * z₂ * (g ^ n₁ * z₁) := by group
  · have htop : Subgroup.center P = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [hk, hP])
    intro x y
    exact Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top y) x

/- ## Part 3: Upper bound `g (2 * p ^ 2) ≤ 5` -/

private def MatchesCyc (p : ℕ) (s : Bool) (G : Type*) [Group G] : Prop :=
  ∃ x t : G, orderOf x = p ^ 2 ∧ orderOf t = 2 ∧
    t ∉ Subgroup.zpowers x ∧ t * x * t⁻¹ = if s then x⁻¹ else x

private def MatchesElem (p : ℕ) (s₁ s₂ : Bool) (G : Type*) [Group G] : Prop :=
  ∃ x y t : G, orderOf x = p ∧ orderOf y = p ∧ orderOf t = 2 ∧
    x * y = y * x ∧ y ∉ Subgroup.zpowers x ∧
    t ∉ Subgroup.zpowers x ⊔ Subgroup.zpowers y ∧
    t * x * t⁻¹ = (if s₁ then x⁻¹ else x) ∧
    t * y * t⁻¹ = (if s₂ then y⁻¹ else y)

private theorem mulEquiv_of_matchesCyc {p : ℕ} (hp : p.Prime) {s : Bool}
    {G₁ G₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (h1 : Nat.card G₁ = 2 * p ^ 2) (h2 : Nat.card G₂ = 2 * p ^ 2)
    (m1 : MatchesCyc p s G₁) (m2 : MatchesCyc p s G₂) :
    Nonempty (G₁ ≃* G₂) := by
  haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  rcases m1 with ⟨x₁, t₁, hx₁, ht₁, hnt₁, hc₁⟩
  rcases m2 with ⟨x₂, t₂, hx₂, ht₂, hnt₂, hc₂⟩
  have hxp₁ : x₁ ^ (p ^ 2) = 1 := hx₁ ▸ pow_orderOf_eq_one x₁
  have hxp₂ : x₂ ^ (p ^ 2) = 1 := hx₂ ▸ pow_orderOf_eq_one x₂
  have htp₁ : t₁ * t₁ = 1 := by have h := pow_orderOf_eq_one t₁; rw [ht₁, sq] at h; exact h
  have htp₂ : t₂ * t₂ = 1 := by have h := pow_orderOf_eq_one t₂; rw [ht₂, sq] at h; exact h
  let mkNF : ∀ {G : Type} [Group G] [Finite G] (x t : G),
      Nat.card G = 2 * p ^ 2 → orderOf x = p ^ 2 → t ∉ Subgroup.zpowers x →
      ZMod (p ^ 2) × Bool ≃ G := fun {G} _ _ x t hG hx hnt => by
    let f : ZMod (p ^ 2) × Bool → G := fun q => x ^ q.1.val * if q.2 then t else 1
    have hinj : Function.Injective f := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hab
      dsimp only [f] at hab
      have hsame : a = b := by
        cases a <;> cases b
        · rfl
        · exfalso; apply hnt
          rw [show t = x ^ ((i.val : ℤ) - j.val) by
            simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hab
            calc t = (x ^ j.val)⁻¹ * (x ^ j.val * t) := by group
              _ = (x ^ j.val)⁻¹ * x ^ i.val := by rw [← hab]
              _ = x ^ (-(j.val : ℤ)) * x ^ (i.val : ℤ) := by rw [zpow_neg, zpow_natCast, zpow_natCast]
              _ = x ^ ((i.val : ℤ) - j.val) := by rw [← zpow_add]; congr 1; ring]
          exact Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩
        · exfalso; apply hnt
          rw [show t = x ^ ((j.val : ℤ) - i.val) by
            simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hab
            calc t = (x ^ i.val)⁻¹ * (x ^ i.val * t) := by group
              _ = (x ^ i.val)⁻¹ * x ^ j.val := by rw [hab]
              _ = x ^ (-(i.val : ℤ)) * x ^ (j.val : ℤ) := by rw [zpow_neg, zpow_natCast, zpow_natCast]
              _ = x ^ ((j.val : ℤ) - i.val) := by rw [← zpow_add]; congr 1; ring]
          exact Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩
        · rfl
      subst hsame
      have hpow : x ^ i.val = x ^ j.val := mul_right_cancel hab
      exact Prod.ext (zmod_pow_inj hx hpow) rfl
    letI : Fintype G := Fintype.ofFinite G
    have hcard : Fintype.card (ZMod (p ^ 2) × Bool) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G), hG, Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm]
    exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  let e₁ := mkNF x₁ t₁ h1 hx₁ hnt₁
  let e₂ := mkNF x₂ t₂ h2 hx₂ hnt₂
  have hmul : ∀ {G : Type} [Group G] (x t : G) (hxp : x ^ (p ^ 2) = 1) (htp : t * t = 1)
      (hc : t * x * t⁻¹ = if s then x⁻¹ else x) (i j : ZMod (p ^ 2)) (a b : Bool),
      (x ^ i.val * if a then t else 1) * (x ^ j.val * if b then t else 1) =
        x ^ (i + if a then (if s then -j else j) else j).val *
          if xor a b then t else 1 := by
    intro G _ x t hxp htp hc i j a b
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right htp
    cases a
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, ← mul_assoc, zmod_pow_add hxp]
    · simp only [Bool.true_xor, ↓reduceIte]
      have hsw : t * x ^ j.val = x ^ (if s then -j else j).val * t := by
        have := conj_sign_pow hxp s hc j
        calc t * x ^ j.val = (t * x ^ j.val * t⁻¹) * t := by group
          _ = x ^ (if s then -j else j).val * t := by rw [this]
      cases b
      · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, mul_one]
        calc x ^ i.val * t * x ^ j.val = x ^ i.val * (t * x ^ j.val) := by group
          _ = x ^ i.val * (x ^ (if s then -j else j).val * t) := by rw [hsw]
          _ = (x ^ i.val * x ^ (if s then -j else j).val) * t := by group
          _ = _ := by rw [zmod_pow_add hxp]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        calc x ^ i.val * t * (x ^ j.val * t) = x ^ i.val * (t * x ^ j.val) * t := by group
          _ = x ^ i.val * (x ^ (if s then -j else j).val * t) * t := by rw [hsw]
          _ = (x ^ i.val * x ^ (if s then -j else j).val) * (t * t) := by group
          _ = _ := by rw [zmod_pow_add hxp, htp, mul_one]
  refine ⟨{ e₁.symm.trans e₂ with map_mul' := fun u v => ?_ }⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := e₁.surjective u
  obtain ⟨⟨j, b⟩, rfl⟩ := e₁.surjective v
  simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hL : e₁ (i, a) * e₁ (j, b) = e₁ (i + if a then (if s then -j else j) else j, xor a b) :=
    hmul x₁ t₁ hxp₁ htp₁ hc₁ i j a b
  have hR : e₂ (i, a) * e₂ (j, b) = e₂ (i + if a then (if s then -j else j) else j, xor a b) :=
    hmul x₂ t₂ hxp₂ htp₂ hc₂ i j a b
  rw [hL, e₁.symm_apply_apply, ← hR]

private theorem mulEquiv_of_matchesElem {p : ℕ} (hp : p.Prime) {s₁ s₂ : Bool}
    {G₁ G₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (h1 : Nat.card G₁ = 2 * p ^ 2) (h2 : Nat.card G₂ = 2 * p ^ 2)
    (m1 : MatchesElem p s₁ s₂ G₁) (m2 : MatchesElem p s₁ s₂ G₂) :
    Nonempty (G₁ ≃* G₂) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rcases m1 with ⟨x₁, y₁, t₁, hx₁, hy₁, ht₁, hxy₁, hny₁, hnt₁, hcx₁, hcy₁⟩
  rcases m2 with ⟨x₂, y₂, t₂, hx₂, hy₂, ht₂, hxy₂, hny₂, hnt₂, hcx₂, hcy₂⟩
  have hxp₁ : x₁ ^ p = 1 := hx₁ ▸ pow_orderOf_eq_one x₁
  have hxp₂ : x₂ ^ p = 1 := hx₂ ▸ pow_orderOf_eq_one x₂
  have hyp₁ : y₁ ^ p = 1 := hy₁ ▸ pow_orderOf_eq_one y₁
  have hyp₂ : y₂ ^ p = 1 := hy₂ ▸ pow_orderOf_eq_one y₂
  have htp₁ : t₁ * t₁ = 1 := by have h := pow_orderOf_eq_one t₁; rw [ht₁, sq] at h; exact h
  have htp₂ : t₂ * t₂ = 1 := by have h := pow_orderOf_eq_one t₂; rw [ht₂, sq] at h; exact h
  let mkNF : ∀ {G : Type} [Group G] [Finite G] (x y t : G),
      Nat.card G = 2 * p ^ 2 → orderOf x = p → orderOf y = p →
      x * y = y * x → y ∉ Subgroup.zpowers x →
      t ∉ Subgroup.zpowers x ⊔ Subgroup.zpowers y →
      (ZMod p × ZMod p) × Bool ≃ G := fun {G} _ _ x y t hG hx hy hxy hny hnt => by
    let f : (ZMod p × ZMod p) × Bool → G :=
      fun q => x ^ q.1.1.val * y ^ q.1.2.val * if q.2 then t else 1
    have hmemP : ∀ (i j : ZMod p), x ^ i.val * y ^ j.val ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y :=
      fun i j => Subgroup.mul_mem _
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), zpow_natCast x i.val⟩))
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨(j.val : ℤ), zpow_natCast y j.val⟩))
    have hinj : Function.Injective f := by
      rintro ⟨⟨i₁, j₁⟩, a⟩ ⟨⟨i₂, j₂⟩, b⟩ hab
      dsimp only [f] at hab
      have hsame : a = b := by
        cases a <;> cases b
        · rfl
        · exfalso; apply hnt
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hab
          have ht : t = (x ^ i₂.val * y ^ j₂.val)⁻¹ * (x ^ i₁.val * y ^ j₁.val) := by
            calc t = (x ^ i₂.val * y ^ j₂.val)⁻¹ * (x ^ i₂.val * y ^ j₂.val * t) := by group
              _ = _ := by rw [← hab]
          rw [ht]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmemP i₂ j₂)) (hmemP i₁ j₁)
        · exfalso; apply hnt
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hab
          have ht : t = (x ^ i₁.val * y ^ j₁.val)⁻¹ * (x ^ i₂.val * y ^ j₂.val) := by
            calc t = (x ^ i₁.val * y ^ j₁.val)⁻¹ * (x ^ i₁.val * y ^ j₁.val * t) := by group
              _ = _ := by rw [hab]
          rw [ht]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmemP i₁ j₁)) (hmemP i₂ j₂)
        · rfl
      subst hsame
      have hxy_eq : x ^ i₁.val * y ^ j₁.val = x ^ i₂.val * y ^ j₂.val := mul_right_cancel hab
      have hy_in : y ^ (j₁ - j₂).val ∈ Subgroup.zpowers x := by
        have hcomm : Commute x y := hxy
        have h1 : y ^ (j₁ - j₂).val = x ^ (i₂ - i₁).val := by
          rw [sub_eq_add_neg, ← zmod_pow_add (hy ▸ pow_orderOf_eq_one y),
            ← zmod_pow_neg (hy ▸ pow_orderOf_eq_one y),
            sub_eq_add_neg, ← zmod_pow_add (hx ▸ pow_orderOf_eq_one x),
            ← zmod_pow_neg (hx ▸ pow_orderOf_eq_one x)]
          have hc' : Commute (x ^ i₁.val)⁻¹ (x ^ i₂.val) :=
            (Commute.pow_pow_self x i₁.val i₂.val).inv_left
          calc y ^ j₁.val * (y ^ j₂.val)⁻¹
              = (x ^ i₁.val)⁻¹ * (x ^ i₁.val * y ^ j₁.val) * (y ^ j₂.val)⁻¹ := by group
            _ = (x ^ i₁.val)⁻¹ * (x ^ i₂.val * y ^ j₂.val) * (y ^ j₂.val)⁻¹ := by rw [hxy_eq]
            _ = (x ^ i₁.val)⁻¹ * x ^ i₂.val := by group
            _ = x ^ i₂.val * (x ^ i₁.val)⁻¹ := hc'.eq
        rw [h1]; exact Subgroup.mem_zpowers_iff.mpr ⟨((i₂ - i₁).val : ℤ), zpow_natCast x _⟩
      have hj : j₁ = j₂ := by
        by_contra hne
        have hd0 : (j₁ - j₂).val ≠ 0 := fun h0 => hne (sub_eq_zero.mp (ZMod.val_injective p (h0.trans ZMod.val_zero.symm)))
        have hcop : Nat.Coprime (j₁ - j₂).val p :=
          (hp.coprime_iff_not_dvd.mpr fun hd =>
            hd0 (Nat.eq_zero_of_dvd_of_lt hd (j₁ - j₂).val_lt)).symm
        have huv := Nat.gcd_eq_gcd_ab (j₁ - j₂).val p
        rw [hcop.gcd_eq_one, Nat.cast_one] at huv
        let u : ℤ := Nat.gcdA (j₁ - j₂).val p
        let v : ℤ := Nat.gcdB (j₁ - j₂).val p
        have hyin : y ∈ Subgroup.zpowers x := by
          have hyp : y ^ p = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
          have : y = (y ^ (j₁ - j₂).val) ^ u := by
            calc y = y ^ (1 : ℤ) := (zpow_one y).symm
              _ = y ^ (((j₁ - j₂).val : ℤ) * u + (p : ℤ) * v) := by rw [← huv]
              _ = (y ^ (j₁ - j₂).val) ^ u * (y ^ p) ^ v := by
                    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
              _ = (y ^ (j₁ - j₂).val) ^ u := by rw [hyp, one_zpow, mul_one]
          rw [this]; exact Subgroup.zpow_mem _ hy_in u
        exact hny hyin
      subst hj
      have hpow : x ^ i₁.val = x ^ i₂.val := mul_right_cancel hxy_eq
      exact Prod.ext (Prod.ext (zmod_pow_inj hx hpow) rfl) rfl
    letI : Fintype G := Fintype.ofFinite G
    have hcard : Fintype.card ((ZMod p × ZMod p) × Bool) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G), hG, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, Fintype.card_bool]; ring
    exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  let e₁ := mkNF x₁ y₁ t₁ h1 hx₁ hy₁ hxy₁ hny₁ hnt₁
  let e₂ := mkNF x₂ y₂ t₂ h2 hx₂ hy₂ hxy₂ hny₂ hnt₂
  have hmul : ∀ {G : Type} [Group G] (x y t : G)
      (hxp : x ^ p = 1) (hyp : y ^ p = 1) (htp : t * t = 1) (hxy : x * y = y * x)
      (hcx : t * x * t⁻¹ = if s₁ then x⁻¹ else x)
      (hcy : t * y * t⁻¹ = if s₂ then y⁻¹ else y)
      (i₁ j₁ i₂ j₂ : ZMod p) (a b : Bool),
      (x ^ i₁.val * y ^ j₁.val * if a then t else 1) *
        (x ^ i₂.val * y ^ j₂.val * if b then t else 1) =
      x ^ (i₁ + if a then (if s₁ then -i₂ else i₂) else i₂).val *
        y ^ (j₁ + if a then (if s₂ then -j₂ else j₂) else j₂).val *
        if xor a b then t else 1 := by
    intro G _ x y t hxp hyp htp hxy hcx hcy i₁ j₁ i₂ j₂ a b
    have hcomm : ∀ (u v : ZMod p), y ^ u.val * x ^ v.val = x ^ v.val * y ^ u.val := fun u v =>
      ((Commute.pow_pow (show Commute x y from hxy) v.val u.val).symm).eq
    cases a
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
      calc x ^ i₁.val * y ^ j₁.val * (x ^ i₂.val * y ^ j₂.val * if b then t else 1)
          = x ^ i₁.val * (y ^ j₁.val * x ^ i₂.val) * y ^ j₂.val * if b then t else 1 := by group
        _ = x ^ i₁.val * (x ^ i₂.val * y ^ j₁.val) * y ^ j₂.val * if b then t else 1 := by
              rw [hcomm]
        _ = (x ^ i₁.val * x ^ i₂.val) * (y ^ j₁.val * y ^ j₂.val) * if b then t else 1 := by group
        _ = _ := by rw [zmod_pow_add hxp, zmod_pow_add hyp]
    · simp only [Bool.true_xor, ↓reduceIte]
      let i₂' := if s₁ then -i₂ else i₂
      let j₂' := if s₂ then -j₂ else j₂
      have hsx : t * x ^ i₂.val = x ^ i₂'.val * t := by
        calc t * x ^ i₂.val = (t * x ^ i₂.val * t⁻¹) * t := by group
          _ = x ^ i₂'.val * t := by rw [conj_sign_pow hxp s₁ hcx i₂]
      have hsy : t * y ^ j₂.val = y ^ j₂'.val * t := by
        calc t * y ^ j₂.val = (t * y ^ j₂.val * t⁻¹) * t := by group
          _ = y ^ j₂'.val * t := by rw [conj_sign_pow hyp s₂ hcy j₂]
      have hcore : (x ^ i₁.val * y ^ j₁.val * t) * (x ^ i₂.val * y ^ j₂.val) =
          x ^ (i₁ + i₂').val * y ^ (j₁ + j₂').val * t := by
        calc x ^ i₁.val * y ^ j₁.val * t * (x ^ i₂.val * y ^ j₂.val)
            = x ^ i₁.val * y ^ j₁.val * (t * x ^ i₂.val) * y ^ j₂.val := by group
          _ = x ^ i₁.val * y ^ j₁.val * x ^ i₂'.val * (t * y ^ j₂.val) := by rw [hsx]; group
          _ = x ^ i₁.val * (y ^ j₁.val * x ^ i₂'.val) * y ^ j₂'.val * t := by rw [hsy]; group
          _ = x ^ i₁.val * (x ^ i₂'.val * y ^ j₁.val) * y ^ j₂'.val * t := by rw [hcomm]
          _ = (x ^ i₁.val * x ^ i₂'.val) * (y ^ j₁.val * y ^ j₂'.val) * t := by group
          _ = _ := by rw [zmod_pow_add hxp, zmod_pow_add hyp]
      cases b
      · simpa only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, mul_one] using hcore
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        calc x ^ i₁.val * y ^ j₁.val * t * (x ^ i₂.val * y ^ j₂.val * t)
            = (x ^ i₁.val * y ^ j₁.val * t * (x ^ i₂.val * y ^ j₂.val)) * t := by group
          _ = x ^ (i₁ + i₂').val * y ^ (j₁ + j₂').val * (t * t) := by rw [hcore]; group
          _ = _ := by rw [htp, mul_one]
  refine ⟨{ e₁.symm.trans e₂ with map_mul' := fun u v => ?_ }⟩
  obtain ⟨⟨⟨i₁, j₁⟩, a⟩, rfl⟩ := e₁.surjective u
  obtain ⟨⟨⟨i₂, j₂⟩, b⟩, rfl⟩ := e₁.surjective v
  simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hL : e₁ ((i₁, j₁), a) * e₁ ((i₂, j₂), b) =
      e₁ ((i₁ + if a then (if s₁ then -i₂ else i₂) else i₂,
           j₁ + if a then (if s₂ then -j₂ else j₂) else j₂), xor a b) :=
    hmul x₁ y₁ t₁ hxp₁ hyp₁ htp₁ hxy₁ hcx₁ hcy₁ i₁ j₁ i₂ j₂ a b
  have hR : e₂ ((i₁, j₁), a) * e₂ ((i₂, j₂), b) =
      e₂ ((i₁ + if a then (if s₁ then -i₂ else i₂) else i₂,
           j₁ + if a then (if s₂ then -j₂ else j₂) else j₂), xor a b) :=
    hmul x₂ y₂ t₂ hxp₂ hyp₂ htp₂ hxy₂ hcx₂ hcy₂ i₁ j₁ i₂ j₂ a b
  rw [hL, e₁.symm_apply_apply, ← hR]

private theorem g_two_mul_prime_sq_le_five {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    g (2 * p ^ 2) ≤ 5 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
  have hp2ne : p ≠ 2 := by omega
  let M : FiniteGrp.{0} → Fin 5 → Prop
    | G, ⟨0, _⟩ => MatchesCyc p false G
    | G, ⟨1, _⟩ => MatchesCyc p true G
    | G, ⟨2, _⟩ => MatchesElem p false false G
    | G, ⟨3, _⟩ => MatchesElem p false true G
    | G, ⟨4, _⟩ => MatchesElem p true true G
  suffices h : g (2 * p ^ 2) ≤ Nat.card (Fin 5) by simpa using h
  refine g_le_of_matches M (fun G hG => ?_) (fun G₁ G₂ c h1 h2 m1 m2 => ?_)
  · classical
    letI : Fintype G := Fintype.ofFinite G
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hPcard : Nat.card P = p ^ 2 := by
      rw [P.card_eq_multiplicity, hG,
        Nat.factorization_mul (by decide) (pow_ne_zero 2 hp.ne_zero),
        Finsupp.add_apply, Nat.prime_two.factorization,
        Finsupp.single_eq_of_ne hp2ne, Nat.factorization_pow,
        Finsupp.smul_apply, hp.factorization,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add]
    have hPidx : (P : Subgroup G).index = 2 := by
      have hm := Subgroup.card_mul_index (P : Subgroup G)
      rw [show Nat.card (P : Subgroup G) = p ^ 2 from hPcard, hG] at hm
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linarith)
    have hPnorm : (P : Subgroup G).Normal := Subgroup.normal_of_index_eq_two hPidx
    have h2dvd : 2 ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, hG]; exact ⟨p ^ 2, rfl⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
    have ht_notP : t ∉ (P : Subgroup G) := by
      intro htP
      have hdvd : orderOf (⟨t, htP⟩ : P) ∣ p ^ 2 := hPcard ▸ orderOf_dvd_natCard _
      rw [Subgroup.orderOf_mk, ht] at hdvd
      have := Nat.prime_two.dvd_of_dvd_pow hdvd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this
      exact hp2ne this.symm
    have htt : t * t = 1 := by have h := pow_orderOf_eq_one t; rw [ht, sq] at h; exact h
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
    have hPcomm : ∀ u v : P, u * v = v * u := comm_of_card_prime_sq hp hPcard
    let α : P → P := fun u => ⟨t * u.1 * t⁻¹, hPnorm.conj_mem u.1 u.2 t⟩
    have hα_mul : ∀ u v : P, α (u * v) = α u * α v := fun u v => Subtype.ext (by
      change t * (u.1 * v.1) * t⁻¹ = (t * u.1 * t⁻¹) * (t * v.1 * t⁻¹); group)
    have hα_inv : ∀ u : P, α u⁻¹ = (α u)⁻¹ := fun u => Subtype.ext (by
      change t * u.1⁻¹ * t⁻¹ = (t * u.1 * t⁻¹)⁻¹; group)
    have hα_inv2 : ∀ u : P, α (α u) = u := fun u => Subtype.ext (by
      change t * (t * u.1 * t⁻¹) * t⁻¹ = u.1
      rw [hti]; calc t * (t * u.1 * t) * t = (t * t) * u.1 * (t * t) := by group
        _ = u.1 := by rw [htt, one_mul, mul_one])
    by_cases hcyc : ∃ x : P, orderOf x = p ^ 2
    · obtain ⟨x, hx⟩ := hcyc
      have htop : Subgroup.zpowers x = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx]; exact hPcard.symm)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (α x))
      let c : ZMod (p ^ 2) := k
      have hαx : α x = x ^ c.val := by
        rw [← hk, ← zpow_mod_orderOf, hx]
        have hnn : 0 ≤ k % (p ^ 2 : ℕ) := Int.emod_nonneg k (by positivity)
        have hlt : (k % (p ^ 2 : ℕ)).toNat < p ^ 2 := by
          have := Int.emod_lt_of_pos k (show (0 : ℤ) < (p ^ 2 : ℕ) by positivity)
          omega
        have hval : c.val = (k % (p ^ 2 : ℕ)).toNat := by
          rw [← ZMod.val_natCast_of_lt hlt]
          congr 1
          dsimp only [c]
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
        rw [hval, ← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hα2 : x ^ (c ^ 2).val = x ^ (1 : ZMod (p ^ 2)).val := by
        have h1 : α (α x) = x ^ (c.val * c.val) := by
          rw [hαx]
          have hpow : ∀ n : ℕ, α (x ^ n) = (α x) ^ n := fun n => by
            induction n with
            | zero => simp only [pow_zero]; exact Subtype.ext (by change t * 1 * t⁻¹ = 1; group)
            | succ n ih => rw [pow_succ, hα_mul, ih, pow_succ]
          rw [hpow, hαx, ← pow_mul]
        rw [hα_inv2] at h1
        have : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
        have hxpow : x ^ (p ^ 2) = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
        rw [show c ^ 2 = c * c from sq c, ZMod.val_mul, pow_mod_of_pow_eq_one hxpow, ← h1, ZMod.val_one, pow_one]
      have hc2 : c ^ 2 = 1 := by
        apply ZMod.val_injective (p ^ 2)
        have hmod : (c ^ 2).val % orderOf x = (1 : ZMod (p ^ 2)).val % orderOf x :=
          pow_eq_pow_iff_modEq.mp hα2
        have hlt1 : (c ^ 2).val < orderOf x := by rw [hx]; exact (c ^ 2).val_lt
        have hlt2 : (1 : ZMod (p ^ 2)).val < orderOf x := by rw [hx]; exact (1 : ZMod (p ^ 2)).val_lt
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      have hxG : orderOf x.1 = p ^ 2 := by rwa [← Subgroup.orderOf_mk]
      have hntx : t ∉ Subgroup.zpowers x.1 := fun hm => ht_notP (by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hm
        rw [← hn]; exact Subgroup.zpow_mem _ x.2 n)
      have : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
      rcases zmod_prime_sq_sq_eq_one hp hodd c hc2 with hc1 | hcm1
      · refine ⟨0, x.1, t, hxG, ht, hntx, ?_⟩
        rw [hc1, ZMod.val_one, pow_one] at hαx
        exact congrArg Subtype.val hαx
      · refine ⟨1, x.1, t, hxG, ht, hntx, ?_⟩
        have hxpow : x ^ (p ^ 2) = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
        rw [hcm1, ← zmod_pow_neg hxpow 1, ZMod.val_one, pow_one] at hαx
        exact congrArg Subtype.val hαx
    · push Not at hcyc
      have hexp : ∀ u : P, u ^ p = 1 := fun u => by
        have hd : orderOf u ∣ p ^ 2 := hPcard ▸ orderOf_dvd_natCard u
        obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
        have hklt : k < 2 := by
          by_contra! hge
          exact hcyc u (by rw [hk, show k = 2 by omega])
        have hd1 : orderOf u ∣ p := by
          rw [hk]; simpa using pow_dvd_pow p (by omega : k ≤ 1)
        exact orderOf_dvd_iff_pow_eq_one.mp hd1
      let Vp : Subgroup P :=
        { carrier := {u | α u = u}
          one_mem' := Subtype.ext (by change t * 1 * t⁻¹ = 1; group)
          mul_mem' := fun hu hv => by show α (_ * _) = _; rw [hα_mul, hu, hv]
          inv_mem' := fun hu => by show α _⁻¹ = _; rw [hα_inv, hu] }
      let Vm : Subgroup P :=
        { carrier := {u | α u = u⁻¹}
          one_mem' := Subtype.ext (by change t * 1 * t⁻¹ = 1⁻¹; group)
          mul_mem' := fun hu hv => by
            show α (_ * _) = (_ * _)⁻¹
            rw [hα_mul, hu, hv, mul_inv_rev, hPcomm]
          inv_mem' := fun hu => by show α _⁻¹ = _⁻¹⁻¹; rw [hα_inv, hu] }
      have hdisj : Vp ⊓ Vm = ⊥ := by
        rw [eq_bot_iff]
        rintro u ⟨hup, hum⟩
        have hu2 : u ^ 2 = 1 := by
          have : u = u⁻¹ := hup.symm.trans hum
          calc u ^ 2 = u * u := sq u
            _ = u * u⁻¹ := by conv_rhs => rw [← this]
            _ = 1 := mul_inv_cancel u
        have hcop : Nat.Coprime 2 p :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
            hp2ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
        have h1 : orderOf u = 1 :=
          Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hu2)
            (orderOf_dvd_of_pow_eq_one (hexp u))
        exact orderOf_eq_one_iff.mp h1
      have hpow_mul : ∀ (u v : P) (n : ℕ), (u * v) ^ n = u ^ n * v ^ n := fun u v n =>
        (show Commute u v from hPcomm u v).mul_pow n
      have hα_pow : ∀ (u : P) (n : ℕ), α (u ^ n) = (α u) ^ n := fun u n => by
        induction n with
        | zero => simp only [pow_zero]; exact Subtype.ext (by change t * 1 * t⁻¹ = 1; group)
        | succ n ih => rw [pow_succ, hα_mul, ih, pow_succ]
      have hdecomp : ∀ u : P, ∃ a : Vp, ∃ b : Vm, a.1 * b.1 = u := fun u => by
        let h := (p + 1) / 2
        have h2h : 2 * h = p + 1 := by obtain ⟨k, hk⟩ := hodd; omega
        let up := (u * α u) ^ h
        let um := (u * (α u)⁻¹) ^ h
        have hup : up ∈ Vp := by
          show α ((u * α u) ^ h) = (u * α u) ^ h
          rw [hα_pow, hα_mul, hα_inv2, hPcomm]
        have hum : um ∈ Vm := by
          show α ((u * (α u)⁻¹) ^ h) = ((u * (α u)⁻¹) ^ h)⁻¹
          rw [hα_pow, hα_mul, hα_inv, hα_inv2, ← inv_pow, mul_inv_rev, inv_inv, hPcomm]
        refine ⟨⟨up, hup⟩, ⟨um, hum⟩, ?_⟩
        dsimp only [up, um]
        rw [← hpow_mul]
        have hin : u * α u * (u * (α u)⁻¹) = u ^ 2 := by
          calc u * α u * (u * (α u)⁻¹) = u * (α u * u) * (α u)⁻¹ := by group
            _ = u * (u * α u) * (α u)⁻¹ := by rw [hPcomm (α u) u]
            _ = u * u := by group
            _ = u ^ 2 := (sq u).symm
        rw [hin, ← pow_mul, h2h, pow_succ, hexp u, one_mul]
      have hprod_card : Nat.card Vp * Nat.card Vm = p ^ 2 := by
        let mulMap : Vp × Vm → P := fun q => q.1.1 * q.2.1
        have hbij : Function.Bijective mulMap := by
          constructor
          · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
            dsimp only [mulMap] at hab
            have hmem : a₂.1⁻¹ * a₁.1 ∈ Vp ⊓ Vm := by
              refine ⟨Vp.mul_mem (Vp.inv_mem a₂.2) a₁.2, ?_⟩
              have heq : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
                calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
                  _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hab]
                  _ = b₂.1 * b₁.1⁻¹ := by group
              rw [heq]; exact Vm.mul_mem b₂.2 (Vm.inv_mem b₁.2)
            rw [hdisj, Subgroup.mem_bot] at hmem
            have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
            subst ha
            exact Prod.ext rfl (Subtype.ext (mul_left_cancel hab))
          · intro u
            obtain ⟨a, b, hab⟩ := hdecomp u
            exact ⟨(a, b), hab⟩
        rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective mulMap hbij)]
        exact hPcard
      have hord_p : ∀ u : P, u ≠ 1 → orderOf u = p := fun u hu =>
        ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr hu)).mp
          (orderOf_dvd_of_pow_eq_one (hexp u))).symm
      have pick_basis : ∃ x y : P, orderOf x = p ∧ orderOf y = p ∧ y ∉ Subgroup.zpowers x := by
        haveI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
          (by rw [hPcard]; nlinarith [hp.two_le])
        obtain ⟨x, hx1⟩ := exists_ne (1 : P)
        have hox : orderOf x = p := hord_p x hx1
        have hne_top : Subgroup.zpowers x ≠ ⊤ := fun h => by
          have := congrArg (fun H : Subgroup P => Nat.card H) h
          rw [Nat.card_zpowers, hox, Nat.card_congr Subgroup.topEquiv.toEquiv, hPcard] at this
          nlinarith [hp.two_le]
        have hex : ∃ y : P, y ∉ Subgroup.zpowers x := by
          by_contra hall; push Not at hall
          exact hne_top (eq_top_iff.mpr fun y _ => hall y)
        obtain ⟨y, hy⟩ := hex
        have hy1 : y ≠ 1 := fun h => hy (h ▸ Subgroup.one_mem _)
        exact ⟨x, y, hox, hord_p y hy1, hy⟩
      have mk_elem : ∀ (x y : P) (s₁ s₂ : Bool),
          orderOf x = p → orderOf y = p → y ∉ Subgroup.zpowers x →
          α x = (if s₁ then x⁻¹ else x) → α y = (if s₂ then y⁻¹ else y) →
          MatchesElem p s₁ s₂ G := fun x y s₁ s₂ hox hoy hny hcx hcy => by
        refine ⟨x.1, y.1, t, by rwa [← Subgroup.orderOf_mk], by rwa [← Subgroup.orderOf_mk], ht,
          congrArg Subtype.val (hPcomm x y), fun hm => hny ?_, fun hm => ht_notP ?_, ?_, ?_⟩
        · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hm
          exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext (by simpa using hn)⟩
        · have hle : Subgroup.zpowers x.1 ⊔ Subgroup.zpowers y.1 ≤ (P : Subgroup G) :=
            sup_le (Subgroup.zpowers_le.mpr x.2) (Subgroup.zpowers_le.mpr y.2)
          exact hle hm
        · have h' := congrArg Subtype.val hcx
          cases s₁ <;> simpa [α] using h'
        · have h' := congrArg Subtype.val hcy
          cases s₂ <;> simpa [α] using h'
      have hVpdvd : Nat.card Vp ∣ p ^ 2 := ⟨Nat.card Vm, hprod_card.symm⟩
      obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hVpdvd
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hVmtop : Vm = ⊤ := Subgroup.eq_top_of_card_eq _ (by
          rw [hk, pow_zero, one_mul] at hprod_card; rw [hprod_card]; exact hPcard.symm)
        obtain ⟨x, y, hox, hoy, hny⟩ := pick_basis
        have hxVm : x ∈ Vm := hVmtop ▸ Subgroup.mem_top x
        have hyVm : y ∈ Vm := hVmtop ▸ Subgroup.mem_top y
        exact ⟨4, mk_elem x y true true hox hoy hny hxVm hyVm⟩
      · have hVmcard : Nat.card Vm = p := by
          rw [hk, pow_one] at hprod_card
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith [sq p])
        have : Nontrivial Vp := Finite.one_lt_card_iff_nontrivial.mp (by rw [hk, pow_one]; omega)
        have : Nontrivial Vm := Finite.one_lt_card_iff_nontrivial.mp (by rw [hVmcard]; omega)
        obtain ⟨x, hx1⟩ := exists_ne (1 : Vp)
        obtain ⟨y, hy1⟩ := exists_ne (1 : Vm)
        have hxn : x.1 ≠ 1 := fun h => hx1 (Subtype.ext h)
        have hyn : y.1 ≠ 1 := fun h => hy1 (Subtype.ext h)
        have hny : y.1 ∉ Subgroup.zpowers x.1 := fun hm => by
          have hyp : y.1 ∈ Vp := (Subgroup.zpowers_le.mpr x.2) hm
          have hbot : y.1 ∈ Vp ⊓ Vm := ⟨hyp, y.2⟩
          rw [hdisj, Subgroup.mem_bot] at hbot
          exact hyn hbot
        exact ⟨3, mk_elem x.1 y.1 false true (hord_p x.1 hxn) (hord_p y.1 hyn) hny x.2 y.2⟩
      · have hVptop : Vp = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hk]; exact hPcard.symm)
        obtain ⟨x, y, hox, hoy, hny⟩ := pick_basis
        have hxVp : x ∈ Vp := hVptop ▸ Subgroup.mem_top x
        have hyVp : y ∈ Vp := hVptop ▸ Subgroup.mem_top y
        exact ⟨2, mk_elem x y false false hox hoy hny hxVp hyVp⟩
  · fin_cases c
    · exact mulEquiv_of_matchesCyc hp h1 h2 m1 m2
    · exact mulEquiv_of_matchesCyc hp h1 h2 m1 m2
    · exact mulEquiv_of_matchesElem hp h1 h2 m1 m2
    · exact mulEquiv_of_matchesElem hp h1 h2 m1 m2
    · exact mulEquiv_of_matchesElem hp h1 h2 m1 m2

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1.H1 := by
  intro p m hp hodd hm _ hhi
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
  have h18 : 16 < 2 * p ^ 2 := by nlinarith
  have hm5 : 5 ≤ m := by
    by_contra! hlt
    have hpow : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact (g_two_mul_prime_sq_le_five hp hodd).trans
    ((by decide : 5 ≤ 7).trans (seven_le_g_two_pow hm5))

end Erdos1160R2H4R1H1H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1.H1 :=
  Erdos1160R2H4R1H1H1.main_proof
