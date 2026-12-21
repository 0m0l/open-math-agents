import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of `Erdos1160.erdos_1160.R2.H4.R1.H1.R1.H2`

Proves `Erdos1160.g (2 * (p * q)) ≤ Erdos1160.g (2 ^ m)` for all odd primes `p < q` and every
`m ≥ 3` with `2 ^ (m - 1) < 2 * (p * q) < 2 ^ m`.

* **Upper bound (`g (2 * (p * q)) ≤ 6`):** An element of order `2` acts by left multiplication as a
  product of `p * q` (odd) disjoint transpositions, so the sign homomorphism cuts out a normal
  subgroup `K` of index `2` and order `p * q`. The Sylow `q`-subgroup `Q` of `K` is unique
  (`p < q`), hence normal in `G`. By Schur-Zassenhaus, `G` admits a complement `H` of order
  `2 * p`, which is either cyclic (`C_{2p}`) or dihedral (`D_{2p}`). Conjugation actions on
  `Q ≅ C_q` lie in the cyclic group `(ZMod q)ˣ`: `D_{2p}` forces `x` to act trivially (`2` classes
  for `y ↦ ±1`), while `C_{2p}` gives `2` orbits for `x` (trivial or order `p`, collapsed via
  `Aut(C_p)` since `(ZMod q)ˣ` is cyclic) times `2` choices for `y` (`4` classes).
* **Lower bound (`7 ≤ g (2 ^ m)` for `m ≥ 5`):** Seven explicit abelian `2`-groups separated by
  `(c₂, c₄)`, where `cₖ = |{x : G // x ^ k = 1}|`.
-/

namespace Erdos1160R2H4R1H1H2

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

/- ## Part 2: Cayley's index-2 subgroup and cyclic uniqueness helpers -/

private theorem sign_fpf_involution {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (s : Finset α) (σ : Equiv.Perm α),
      (∀ x, σ (σ x) = x) →
      (∀ x ∈ s, σ x ≠ x ∧ σ x ∈ s) →
      (∀ x ∉ s, σ x = x) →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (s.card / 2) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro σ hinv hs hout
    by_cases he : s = ∅
    · subst he
      have h1 : σ = 1 := Equiv.ext fun x => hout x (by simp)
      simp [h1]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have ⟨hab, hb⟩ := hs a ha
      let b := σ a
      let s' := (s.erase b).erase a
      have hss : s' ⊂ s := by
        refine (Finset.erase_subset a _ |>.trans (Finset.erase_subset b s)).ssubset_of_ne ?_
        intro heq
        have : a ∈ s' := by dsimp only [s']; rw [heq]; exact ha
        exact (Finset.notMem_erase a _) this
      have hcard : s.card = s'.card + 2 := by
        have hba : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab.symm, ha⟩
        have h1 := Finset.card_erase_add_one hba
        have h2 := Finset.card_erase_add_one hb
        dsimp only [s', b] at *; omega
      let τ : Equiv.Perm α := Equiv.swap a b * σ
      have hτa : τ a = a := by simp [τ, b]
      have hτb : τ b = b := by simp [τ, b, hinv a]
      have hτo : ∀ x, x ≠ a → x ≠ b → τ x = σ x := fun x hxa hxb => by
        have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
        have hsxb : σ x ≠ b := fun h => hxa (σ.injective h)
        change Equiv.swap a b (σ x) = σ x
        exact Equiv.swap_apply_of_ne_of_ne hsxa hsxb
      have hτinv : ∀ x, τ (τ x) = x := fun x => by
        by_cases hxa : x = a
        · simp [hxa, hτa]
        · by_cases hxb : x = b
          · simp [hxb, hτb]
          · rw [hτo x hxa hxb]
            have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
            have hsxb : σ x ≠ b := fun h => hxa (σ.injective h)
            rw [hτo (σ x) hsxa hsxb, hinv x]
      have hτs : ∀ x ∈ s', τ x ≠ x ∧ τ x ∈ s' := fun x hx => by
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
        have hsxb : σ x ≠ b := fun h => hxa (σ.injective h)
        rw [hτo x hxa hxb]
        exact ⟨(hs x hxs).1, Finset.mem_erase.mpr ⟨hsxa, Finset.mem_erase.mpr ⟨hsxb, (hs x hxs).2⟩⟩⟩
      have hτout : ∀ x ∉ s', τ x = x := fun x hx => by
        by_cases hxa : x = a
        · rw [hxa, hτa]
        · by_cases hxb : x = b
          · rw [hxb, hτb]
          · have hxs : x ∉ s := fun h =>
              hx (Finset.mem_erase.mpr ⟨hxa, Finset.mem_erase.mpr ⟨hxb, h⟩⟩)
            rw [hτo x hxa hxb, hout x hxs]
      have hih := ih s' hss τ hτinv hτs hτout
      have hσ : σ = Equiv.swap a b * τ := by
        dsimp only [τ]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [hσ, map_mul, Equiv.Perm.sign_swap hab.symm, hih, hcard,
        show (s'.card + 2) / 2 = s'.card / 2 + 1 by omega, pow_succ, mul_comm]

private theorem exists_normal_index_two {G : Type*} [Group G] [Finite G] {u : ℕ}
    (hodd : Odd u) (hG : Nat.card G = 2 * u) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = u := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ Fintype.card G := by rw [← Nat.card_eq_fintype_card, hG]; exact ⟨u, rfl⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have ht1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
  have htt : t * t = 1 := by have h := pow_orderOf_eq_one t; rw [ht, sq] at h; exact h
  let φ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hφt : φ t = -1 := by
    change Equiv.Perm.sign (MulAction.toPerm t) = -1
    have hsign := sign_fpf_involution (Finset.univ : Finset G) (MulAction.toPerm t)
      (fun x => by change t * (t * x) = x; rw [← mul_assoc, htt, one_mul])
      (fun x _ => ⟨fun h => ht1 (mul_right_cancel (by simpa using h : t * x = 1 * x)),
        Finset.mem_univ _⟩)
      (fun x hx => (hx (Finset.mem_univ x)).elim)
    rw [hsign, Finset.card_univ, ← Nat.card_eq_fintype_card, hG,
      show 2 * u / 2 = u by omega]
    exact hodd.neg_one_pow
  have hsurj : Function.Surjective φ := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨t, hφt⟩
  refine ⟨φ.ker, φ.normal_ker, ?_⟩
  have hm := Subgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = 2 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, Nat.card_eq_fintype_card]
    decide
  rw [hidx, hG] at hm
  omega

private theorem pow_mod_of_pow_eq_one {G : Type*} [Group G] {x : G} {n : ℕ}
    (hx : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hx, one_pow, one_mul]

private theorem zmod_pow_add {G : Type*} [Group G] {x : G} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (i j : ZMod n) : x ^ i.val * x ^ j.val = x ^ (i + j).val := by
  rw [← pow_add, ZMod.val_add, pow_mod_of_pow_eq_one hx]

private theorem zmod_pow_mul {G : Type*} [Group G] {x : G} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (i j : ZMod n) : (x ^ i.val) ^ j.val = x ^ (i * j).val := by
  rw [← pow_mul, ZMod.val_mul, pow_mod_of_pow_eq_one hx]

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

private theorem conj_zmod_pow {G : Type*} [Group G] {g z : G} {q : ℕ} [NeZero q]
    (hz : z ^ q = 1) (c : ZMod q) (hc : g * z * g⁻¹ = z ^ c.val) (i : ZMod q) :
    g * z ^ i.val * g⁻¹ = z ^ (c * i).val := by
  rw [← conj_pow, hc, zmod_pow_mul hz]

private theorem conj_iter_zmod_pow {G : Type*} [Group G] {g z : G} {q : ℕ} [NeZero q]
    (hz : z ^ q = 1) (c : ZMod q) (hc : g * z * g⁻¹ = z ^ c.val) (k : ℕ) (i : ZMod q) :
    g ^ k * z ^ i.val * (g ^ k)⁻¹ = z ^ (c ^ k * i).val := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    calc g ^ (k + 1) * z ^ i.val * (g ^ (k + 1))⁻¹
        = g * (g ^ k * z ^ i.val * (g ^ k)⁻¹) * g⁻¹ := by rw [pow_succ']; group
      _ = g * z ^ (c ^ k * i).val * g⁻¹ := by rw [ih i]
      _ = z ^ (c * (c ^ k * i)).val := conj_zmod_pow hz c hc _
      _ = z ^ (c ^ (k + 1) * i).val := by rw [pow_succ', mul_assoc]

private theorem cyclic_same_prime_order_pow {A : Type*} [CommGroup A] [Finite A] [IsCyclic A]
    {p : ℕ} (hp : p.Prime) {a₁ a₂ : A} (h1 : orderOf a₁ = p) (h2 : orderOf a₂ = p) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ a₁ ^ k = a₂ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
  have hordg : orderOf g = Nat.card A := by
    rw [← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hpdvd : p ∣ orderOf g := hordg ▸ (h1 ▸ orderOf_dvd_natCard a₁)
  obtain ⟨m, hm⟩ := hpdvd
  have hsub : ∀ a : A, a ^ p = 1 → a ∈ Subgroup.zpowers (g ^ m) := fun a hap => by
    obtain ⟨r, hr⟩ := hg a
    have hrp : (orderOf g : ℤ) ∣ r * p := by
      change g ^ r = a at hr
      have : g ^ (r * p) = 1 := by rw [zpow_mul, hr, zpow_natCast, hap]
      exact orderOf_dvd_iff_zpow_eq_one.mpr this
    rw [hm] at hrp
    have hmp : (m : ℤ) ∣ r := by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [Nat.cast_mul, mul_comm (p : ℤ) (m : ℤ)] at hrp
      exact (mul_dvd_mul_iff_right hp0).mp hrp
    obtain ⟨t, rfl⟩ := hmp
    exact Subgroup.mem_zpowers_iff.mpr ⟨t, by rw [← zpow_natCast, ← zpow_mul]; exact hr⟩
  have hord_gm : orderOf (g ^ m) = p := by
    have hmpos : 0 < m := by
      by_contra! h0
      have : orderOf g = 0 := by rw [hm, show m = 0 by omega, mul_zero]
      exact (orderOf_pos g).ne' this
    rw [orderOf_pow, hm, Nat.gcd_eq_right (dvd_mul_left m p), Nat.mul_div_cancel _ hmpos]
  have hle : Subgroup.zpowers a₁ ≤ Subgroup.zpowers (g ^ m) :=
    Subgroup.zpowers_le.mpr (hsub a₁ (h1 ▸ pow_orderOf_eq_one a₁))
  have heq : Subgroup.zpowers a₁ = Subgroup.zpowers (g ^ m) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, h1, hord_gm])
  have ha2 : a₂ ∈ Subgroup.zpowers a₁ := heq ▸ hsub a₂ (h2 ▸ pow_orderOf_eq_one a₂)
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp ha2
  rw [← zpow_mod_orderOf, h1] at ht
  let k := (t % (p : ℕ)).toNat
  have hpposZ : (0 : ℤ) < (p : ℕ) := by exact_mod_cast hp.pos
  have hnn : 0 ≤ t % (p : ℕ) := Int.emod_nonneg t hpposZ.ne'
  have hklt : k < p := by
    have := Int.emod_lt_of_pos t hpposZ
    omega
  have hak : a₁ ^ k = a₂ := by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]; exact ht
  have hk0 : k ≠ 0 := fun h0 => by
    rw [h0, pow_zero] at hak
    rw [← hak, orderOf_one] at h2
    exact hp.ne_one h2.symm
  exact ⟨k, by omega, hklt, hak⟩

private theorem unique_sylow_of_lt {G : Type*} [Group G] [Finite G] {q r : ℕ}
    (hq : q.Prime) (hrq : r < q) (hG : Nat.card G = r * q) (Q : Sylow q G) :
    Nat.card Q = q ∧ (Q : Subgroup G).Normal ∧ Subsingleton (Sylow q G) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hrpos : 0 < r := by
    by_contra! h0
    have : Nat.card G = 0 := by rw [hG, show r = 0 by omega, zero_mul]
    exact Nat.card_pos.ne' this
  have hnotq : ¬ q ∣ r := fun hd => by have := Nat.le_of_dvd hrpos hd; omega
  have hQcard : Nat.card Q = q := by
    rw [Q.card_eq_multiplicity, hG,
      Nat.factorization_mul hrpos.ne' hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnotq, hq.factorization_self, zero_add, pow_one]
  have hQidx : (Q : Subgroup G).index = r := by
    have hm := Subgroup.card_mul_index (Q : Subgroup G)
    rw [show Nat.card (Q : Subgroup G) = q from hQcard, hG] at hm
    exact Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)
  have hdvd : Nat.card (Sylow q G) ∣ r := hQidx ▸ Q.card_dvd_index
  have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
  have hpos : 0 < Nat.card (Sylow q G) := Nat.card_pos
  have hle : Nat.card (Sylow q G) ≤ r := Nat.le_of_dvd hrpos hdvd
  have h1 : Nat.card (Sylow q G) = 1 := by
    change Nat.card (Sylow q G) % q = 1 % q at hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq.one_lt] at hmod
    exact hmod
  haveI : Subsingleton (Sylow q G) := (Finite.card_le_one_iff_subsingleton).mp h1.le
  exact ⟨hQcard, Q.normal_of_subsingleton, inferInstance⟩

/- ## Part 3: Unified presentation and `g (2 * (p * q)) ≤ 6` -/

private def HasGen (p q : ℕ) (dih : Bool) (a b : (ZMod q)ˣ) (G : Type*) [Group G] : Prop :=
  ∃ z x y : G, orderOf z = q ∧ orderOf x = p ∧ orderOf y = 2 ∧
    a ^ p = 1 ∧ b ^ 2 = 1 ∧
    (dih = true → a = 1) ∧
    x ∉ Subgroup.zpowers z ∧
    y ∉ Subgroup.zpowers z ⊔ Subgroup.zpowers x ∧
    x * z * x⁻¹ = z ^ (a : ZMod q).val ∧
    y * z * y⁻¹ = z ^ (b : ZMod q).val ∧
    y * x * y⁻¹ = if dih then x⁻¹ else x

private theorem mulEquiv_of_hasGen {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {dih : Bool} {a b : (ZMod q)ˣ}
    {G₁ G₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (h1 : Nat.card G₁ = 2 * (p * q)) (h2 : Nat.card G₂ = 2 * (p * q))
    (g1 : HasGen p q dih a b G₁) (g2 : HasGen p q dih a b G₂) :
    Nonempty (G₁ ≃* G₂) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  rcases g1 with ⟨z₁, x₁, y₁, hz₁, hx₁, hy₁, hap, hbp, hda, hnx₁, hny₁, hxz₁, hyz₁, hyx₁⟩
  rcases g2 with ⟨z₂, x₂, y₂, hz₂, hx₂, hy₂, _, _, _, hnx₂, hny₂, hxz₂, hyz₂, hyx₂⟩
  have hzp₁ : z₁ ^ q = 1 := hz₁ ▸ pow_orderOf_eq_one z₁
  have hzp₂ : z₂ ^ q = 1 := hz₂ ▸ pow_orderOf_eq_one z₂
  have hxp₁ : x₁ ^ p = 1 := hx₁ ▸ pow_orderOf_eq_one x₁
  have hxp₂ : x₂ ^ p = 1 := hx₂ ▸ pow_orderOf_eq_one x₂
  have hyp₁ : y₁ * y₁ = 1 := by have h := pow_orderOf_eq_one y₁; rw [hy₁, sq] at h; exact h
  have hyp₂ : y₂ * y₂ = 1 := by have h := pow_orderOf_eq_one y₂; rw [hy₂, sq] at h; exact h
  let mkNF : ∀ {G : Type} [Group G] [Finite G] (z x y : G),
      Nat.card G = 2 * (p * q) → orderOf z = q → orderOf x = p →
      x ∉ Subgroup.zpowers z → y ∉ Subgroup.zpowers z ⊔ Subgroup.zpowers x →
      (ZMod q × ZMod p) × Bool ≃ G := fun {G} _ _ z x y hG hz hx hnx hny => by
    let f : (ZMod q × ZMod p) × Bool → G :=
      fun w => z ^ w.1.1.val * x ^ w.1.2.val * if w.2 then y else 1
    have hmemK : ∀ (i : ZMod q) (j : ZMod p),
        z ^ i.val * x ^ j.val ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers x := fun i j =>
      Subgroup.mul_mem _
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), zpow_natCast z i.val⟩))
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨(j.val : ℤ), zpow_natCast x j.val⟩))
    have hinj : Function.Injective f := by
      rintro ⟨⟨i₁, j₁⟩, ε₁⟩ ⟨⟨i₂, j₂⟩, ε₂⟩ heq
      dsimp only [f] at heq
      have hε : ε₁ = ε₂ := by
        cases ε₁ <;> cases ε₂
        · rfl
        · exfalso; apply hny
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at heq
          have hy : y = (z ^ i₂.val * x ^ j₂.val)⁻¹ * (z ^ i₁.val * x ^ j₁.val) := by
            calc y = (z ^ i₂.val * x ^ j₂.val)⁻¹ * (z ^ i₂.val * x ^ j₂.val * y) := by group
              _ = _ := by rw [← heq]
          rw [hy]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmemK i₂ j₂)) (hmemK i₁ j₁)
        · exfalso; apply hny
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at heq
          have hy : y = (z ^ i₁.val * x ^ j₁.val)⁻¹ * (z ^ i₂.val * x ^ j₂.val) := by
            calc y = (z ^ i₁.val * x ^ j₁.val)⁻¹ * (z ^ i₁.val * x ^ j₁.val * y) := by group
              _ = _ := by rw [heq]
          rw [hy]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmemK i₁ j₁)) (hmemK i₂ j₂)
        · rfl
      subst hε
      have hzx : z ^ i₁.val * x ^ j₁.val = z ^ i₂.val * x ^ j₂.val := mul_right_cancel heq
      have hx_in : x ^ (j₁ - j₂).val ∈ Subgroup.zpowers z := by
        have : x ^ (j₁ - j₂).val = z ^ (i₂ - i₁).val := by
          rw [sub_eq_add_neg, ← zmod_pow_add (hx ▸ pow_orderOf_eq_one x),
            ← zmod_pow_neg (hx ▸ pow_orderOf_eq_one x),
            sub_eq_add_neg, ← zmod_pow_add (hz ▸ pow_orderOf_eq_one z),
            ← zmod_pow_neg (hz ▸ pow_orderOf_eq_one z)]
          have hc : Commute (z ^ i₁.val)⁻¹ (z ^ i₂.val) :=
            (Commute.pow_pow_self z i₁.val i₂.val).inv_left
          calc x ^ j₁.val * (x ^ j₂.val)⁻¹
              = (z ^ i₁.val)⁻¹ * (z ^ i₁.val * x ^ j₁.val) * (x ^ j₂.val)⁻¹ := by group
            _ = (z ^ i₁.val)⁻¹ * (z ^ i₂.val * x ^ j₂.val) * (x ^ j₂.val)⁻¹ := by rw [hzx]
            _ = (z ^ i₁.val)⁻¹ * z ^ i₂.val := by group
            _ = z ^ i₂.val * (z ^ i₁.val)⁻¹ := hc.eq
        rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨((i₂ - i₁).val : ℤ), zpow_natCast z _⟩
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
        apply hnx
        have hxp' : x ^ p = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
        have : x = (x ^ (j₁ - j₂).val) ^ u := by
          calc x = x ^ (1 : ℤ) := (zpow_one x).symm
            _ = x ^ (((j₁ - j₂).val : ℤ) * u + (p : ℤ) * v) := by rw [← huv]
            _ = (x ^ (j₁ - j₂).val) ^ u * (x ^ p) ^ v := by
                  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            _ = (x ^ (j₁ - j₂).val) ^ u := by rw [hxp', one_zpow, mul_one]
        rw [this]; exact Subgroup.zpow_mem _ hx_in u
      subst hj
      have hpow : z ^ i₁.val = z ^ i₂.val := mul_right_cancel hzx
      exact Prod.ext (Prod.ext (zmod_pow_inj hz hpow) rfl) rfl
    letI : Fintype G := Fintype.ofFinite G
    have hcard : Fintype.card ((ZMod q × ZMod p) × Bool) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G), hG, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, ZMod.card, Fintype.card_bool]; ring
    exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  let e₁ := mkNF z₁ x₁ y₁ h1 hz₁ hx₁ hnx₁ hny₁
  let e₂ := mkNF z₂ x₂ y₂ h2 hz₂ hx₂ hnx₂ hny₂
  have hmul : ∀ {G : Type} [Group G] (z x y : G)
      (hzp : z ^ q = 1) (hxp : x ^ p = 1) (hyp : y * y = 1)
      (hxz : x * z * x⁻¹ = z ^ (a : ZMod q).val)
      (hyz : y * z * y⁻¹ = z ^ (b : ZMod q).val)
      (hyx : y * x * y⁻¹ = if dih then x⁻¹ else x)
      (i₁ i₂ : ZMod q) (j₁ j₂ : ZMod p) (ε₁ ε₂ : Bool),
      (z ^ i₁.val * x ^ j₁.val * if ε₁ then y else 1) *
        (z ^ i₂.val * x ^ j₂.val * if ε₂ then y else 1) =
      z ^ (i₁ + (a : ZMod q) ^ j₁.val * ((if ε₁ then (b : ZMod q) else 1) * i₂)).val *
        x ^ (j₁ + if ε₁ then (if dih then -j₂ else j₂) else j₂).val *
        if xor ε₁ ε₂ then y else 1 := by
    intro G _ z x y hzp hxp hyp hxz hyz hyx i₁ i₂ j₁ j₂ ε₁ ε₂
    have hsx : ∀ (k : ZMod p) (w : ZMod q),
        x ^ k.val * z ^ w.val = z ^ ((a : ZMod q) ^ k.val * w).val * x ^ k.val := fun k w => by
      calc x ^ k.val * z ^ w.val = (x ^ k.val * z ^ w.val * (x ^ k.val)⁻¹) * x ^ k.val := by group
        _ = z ^ ((a : ZMod q) ^ k.val * w).val * x ^ k.val := by
              rw [conj_iter_zmod_pow hzp (a : ZMod q) hxz k.val w]
    cases ε₁
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
      calc z ^ i₁.val * x ^ j₁.val * (z ^ i₂.val * x ^ j₂.val * if ε₂ then y else 1)
          = z ^ i₁.val * (x ^ j₁.val * z ^ i₂.val) * x ^ j₂.val * if ε₂ then y else 1 := by group
        _ = z ^ i₁.val * (z ^ ((a : ZMod q) ^ j₁.val * i₂).val * x ^ j₁.val) * x ^ j₂.val *
              if ε₂ then y else 1 := by rw [hsx]
        _ = (z ^ i₁.val * z ^ ((a : ZMod q) ^ j₁.val * i₂).val) *
              (x ^ j₁.val * x ^ j₂.val) * if ε₂ then y else 1 := by group
        _ = _ := by rw [zmod_pow_add hzp, zmod_pow_add hxp]
    · simp only [Bool.true_xor, ↓reduceIte]
      have hsyz : y * z ^ i₂.val = z ^ ((b : ZMod q) * i₂).val * y := by
        calc y * z ^ i₂.val = (y * z ^ i₂.val * y⁻¹) * y := by group
          _ = z ^ ((b : ZMod q) * i₂).val * y := by rw [conj_zmod_pow hzp (b : ZMod q) hyz i₂]
      have hsyx : y * x ^ j₂.val = x ^ (if dih then -j₂ else j₂).val * y := by
        have hcj : y * x ^ j₂.val * y⁻¹ = x ^ (if dih then -j₂ else j₂).val := by
          rw [← conj_pow, hyx]
          cases dih
          · rfl
          · simp only [ite_true, inv_pow, zmod_pow_neg hxp]
        calc y * x ^ j₂.val = (y * x ^ j₂.val * y⁻¹) * y := by group
          _ = _ := by rw [hcj]
      have hcore : (z ^ i₁.val * x ^ j₁.val * y) * (z ^ i₂.val * x ^ j₂.val) =
          z ^ (i₁ + (a : ZMod q) ^ j₁.val * ((b : ZMod q) * i₂)).val *
            x ^ (j₁ + if dih then -j₂ else j₂).val * y := by
        calc z ^ i₁.val * x ^ j₁.val * y * (z ^ i₂.val * x ^ j₂.val)
            = z ^ i₁.val * x ^ j₁.val * (y * z ^ i₂.val) * x ^ j₂.val := by group
          _ = z ^ i₁.val * (x ^ j₁.val * z ^ ((b : ZMod q) * i₂).val) * (y * x ^ j₂.val) := by
                rw [hsyz]; group
          _ = z ^ i₁.val * (z ^ ((a : ZMod q) ^ j₁.val * ((b : ZMod q) * i₂)).val * x ^ j₁.val) *
                (x ^ (if dih then -j₂ else j₂).val * y) := by rw [hsx, hsyx]
          _ = (z ^ i₁.val * z ^ ((a : ZMod q) ^ j₁.val * ((b : ZMod q) * i₂)).val) *
                (x ^ j₁.val * x ^ (if dih then -j₂ else j₂).val) * y := by group
          _ = _ := by rw [zmod_pow_add hzp, zmod_pow_add hxp]
      cases ε₂
      · simpa only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, mul_one] using hcore
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        calc z ^ i₁.val * x ^ j₁.val * y * (z ^ i₂.val * x ^ j₂.val * y)
            = (z ^ i₁.val * x ^ j₁.val * y * (z ^ i₂.val * x ^ j₂.val)) * y := by group
          _ = z ^ (i₁ + (a : ZMod q) ^ j₁.val * ((b : ZMod q) * i₂)).val *
                x ^ (j₁ + if dih then -j₂ else j₂).val * (y * y) := by rw [hcore]; group
          _ = _ := by rw [hyp, mul_one]
  refine ⟨{ e₁.symm.trans e₂ with map_mul' := fun u v => ?_ }⟩
  obtain ⟨⟨⟨i₁, j₁⟩, ε₁⟩, rfl⟩ := e₁.surjective u
  obtain ⟨⟨⟨i₂, j₂⟩, ε₂⟩, rfl⟩ := e₁.surjective v
  simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hL : e₁ ((i₁, j₁), ε₁) * e₁ ((i₂, j₂), ε₂) =
      e₁ ((i₁ + (a : ZMod q) ^ j₁.val * ((if ε₁ then (b : ZMod q) else 1) * i₂),
           j₁ + if ε₁ then (if dih then -j₂ else j₂) else j₂), xor ε₁ ε₂) :=
    hmul z₁ x₁ y₁ hzp₁ hxp₁ hyp₁ hxz₁ hyz₁ hyx₁ i₁ i₂ j₁ j₂ ε₁ ε₂
  have hR : e₂ ((i₁, j₁), ε₁) * e₂ ((i₂, j₂), ε₂) =
      e₂ ((i₁ + (a : ZMod q) ^ j₁.val * ((if ε₁ then (b : ZMod q) else 1) * i₂),
           j₁ + if ε₁ then (if dih then -j₂ else j₂) else j₂), xor ε₁ ε₂) :=
    hmul z₂ x₂ y₂ hzp₂ hxp₂ hyp₂ hxz₂ hyz₂ hyx₂ i₁ i₂ j₁ j₂ ε₁ ε₂
  rw [hL, e₁.symm_apply_apply, ← hR]

private theorem zmod_prime_unit_sq_eq_one {q : ℕ} (hq : q.Prime) (u : (ZMod q)ˣ)
    (hu : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h : (u : ZMod q) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  rcases sq_eq_one_iff.mp h with h1 | h1
  · left; exact Units.ext h1
  · right; exact Units.ext h1

private theorem g_two_mul_pq_le_six {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p < q) :
    g (2 * (p * q)) ≤ 6 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hpo; have := hp.two_le; omega
  have hq5 : 5 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
  let M : FiniteGrp.{0} → Fin 3 × Bool → Prop
    | G, (⟨0, _⟩, s) => HasGen p q false 1 (if s then -1 else 1) G
    | G, (⟨1, _⟩, s) => ∃ a : (ZMod q)ˣ, a ≠ 1 ∧ HasGen p q false a (if s then -1 else 1) G
    | G, (⟨2, _⟩, s) => HasGen p q true 1 (if s then -1 else 1) G
  suffices h : g (2 * (p * q)) ≤ Nat.card (Fin 3 × Bool) by simpa using h
  refine g_le_of_matches M (fun G hG => ?_) (fun G₁ G₂ code h1 h2 m1 m2 => ?_)
  · classical
    obtain ⟨K, hKnorm, hKcard⟩ := exists_normal_index_two (hpo.mul hqo) hG
    obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow q K))
    obtain ⟨hQ0card, hQ0norm, hQ0sub⟩ := unique_sylow_of_lt hq hpq hKcard Q0
    let Q : Subgroup G := (Q0 : Subgroup K).map K.subtype
    have hQcard : Nat.card Q = q := by
      dsimp only [Q]
      rw [Nat.card_congr ((Q0 : Subgroup K).equivMapOfInjective K.subtype K.subtype_injective).symm.toEquiv]
      exact hQ0card
    have hQnorm : Q.Normal := by
      refine ⟨fun g hg x => ?_⟩
      rcases hg with ⟨k, hk, rfl⟩
      have hconjK : x * k.1 * x⁻¹ ∈ K := hKnorm.conj_mem k.1 k.2 x
      let R : Subgroup K :=
        ((Q0 : Subgroup K).map K.subtype).comap (K.subtype)
      let cK : MulAut K :=
        { toFun := fun u => ⟨x * u.1 * x⁻¹, hKnorm.conj_mem u.1 u.2 x⟩
          invFun := fun u => ⟨x⁻¹ * u.1 * x, by
            simpa using hKnorm.conj_mem u.1 u.2 x⁻¹⟩
          left_inv := fun u => Subtype.ext (by change x⁻¹ * (x * u.1 * x⁻¹) * x = u.1; group)
          right_inv := fun u => Subtype.ext (by change x * (x⁻¹ * u.1 * x) * x⁻¹ = u.1; group)
          map_mul' := fun u v => Subtype.ext (by
            change x * (u.1 * v.1) * x⁻¹ = (x * u.1 * x⁻¹) * (x * v.1 * x⁻¹); group) }
      let Q0' : Subgroup K := (Q0 : Subgroup K).map cK.toMonoidHom
      have hQ0'card : Nat.card Q0' = q := by
        dsimp only [Q0']
        rw [Nat.card_congr ((Q0 : Subgroup K).equivMapOfInjective cK.toMonoidHom cK.injective).symm.toEquiv]
        exact hQ0card
      have hQ0'eq : Q0' = (Q0 : Subgroup K) := by
        have hpg : IsPGroup q Q0' := IsPGroup.of_card (by rw [hQ0'card, pow_one])
        obtain ⟨Q1, hle⟩ := hpg.exists_le_sylow
        have hQ1eq : Q1 = Q0 := @Subsingleton.elim _ hQ0sub Q1 Q0
        subst hQ1eq
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hQ0'card, hQ0card])
      have hmemQ0 : cK k ∈ (Q0 : Subgroup K) := hQ0'eq ▸ ⟨k, hk, rfl⟩
      exact ⟨cK k, hmemQ0, rfl⟩
    have hQidx : Q.index = 2 * p := by
      have hm := Subgroup.card_mul_index Q
      rw [hQcard, hG] at hm
      exact Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)
    have hcopQ : Nat.Coprime (Nat.card Q) Q.index := by
      rw [hQcard, hQidx]
      exact Nat.Coprime.mul_right
        ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega))
        ((Nat.coprime_primes hq hp).mpr hpq.ne')
    obtain ⟨H, hHQ⟩ := Subgroup.exists_right_complement'_of_coprime hcopQ
    have hHcard : Nat.card H = 2 * p := by
      have hm := hHQ.card_mul_card
      rw [hQcard, hG] at hm
      exact Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
    -- Classify H of order 2 * p
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow p H))
    obtain ⟨hP0card, hP0norm, _⟩ := unique_sylow_of_lt hp (by omega : 2 < p) hHcard P0
    have hQcyc : IsCyclic Q := isCyclic_of_prime_card hQcard
    obtain ⟨z0, hz0⟩ := hQcyc.exists_generator
    have hz_ord : orderOf z0.1 = q := by
      have htop : Subgroup.zpowers z0 = ⊤ := eq_top_iff.mpr fun w _ => hz0 w
      have h0 : orderOf z0 = q := by
        rw [← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hQcard]
      rwa [← Subgroup.orderOf_mk]
    have hQ_eq : Subgroup.zpowers z0.1 = Q :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z0.2)
        (by rw [Nat.card_zpowers, hz_ord, hQcard])
    have hP0cyc : IsCyclic P0 := isCyclic_of_prime_card hP0card
    obtain ⟨x0, hx0⟩ := hP0cyc.exists_generator
    have hx_ord : orderOf x0.1.1 = p := by
      have : orderOf x0 = p := by
        have htop : Subgroup.zpowers x0 = ⊤ := eq_top_iff.mpr fun w _ => hx0 w
        rw [← Nat.card_zpowers, htop,
          Nat.card_congr Subgroup.topEquiv.toEquiv, hP0card]
      rwa [← Subgroup.orderOf_mk, ← Subgroup.orderOf_mk]
    letI : Fintype H := Fintype.ofFinite H
    have h2H : 2 ∣ Fintype.card H := by rw [← Nat.card_eq_fintype_card, hHcard]; exact ⟨p, rfl⟩
    obtain ⟨y0, hy0⟩ := exists_prime_orderOf_dvd_card 2 h2H
    have hy_ord : orderOf y0.1 = 2 := by rwa [← Subgroup.orderOf_mk]
    have hnx : x0.1.1 ∉ Subgroup.zpowers z0.1 := fun hm => by
      rw [hQ_eq] at hm
      have hd : orderOf (⟨x0.1.1, hm⟩ : Q) ∣ q := hQcard ▸ orderOf_dvd_natCard _
      rw [Subgroup.orderOf_mk, hx_ord] at hd
      exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have hny : y0.1 ∉ Subgroup.zpowers z0.1 ⊔ Subgroup.zpowers x0.1.1 := fun hm => by
      have hzK : z0.1 ∈ K := by
        rcases z0.2 with ⟨k, _, hk⟩; exact hk ▸ k.2
      have hxK : x0.1.1 ∈ K := by
        have hidx : Nat.card (G ⧸ K) = 2 := by
          have hmK := Subgroup.card_mul_index K
          rw [hKcard, hG, Subgroup.index_eq_card] at hmK
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) (by linarith)
        have hq2 : (QuotientGroup.mk x0.1.1 : G ⧸ K) ^ 2 = 1 := hidx ▸ pow_card_eq_one'
        have hqp : (QuotientGroup.mk x0.1.1 : G ⧸ K) ^ p = 1 := by
          change (QuotientGroup.mk' K x0.1.1) ^ p = 1
          have hxp' : x0.1.1 ^ p = 1 := (congrArg (x0.1.1 ^ ·) hx_ord.symm).trans (pow_orderOf_eq_one x0.1.1)
          rw [← map_pow, hxp', map_one]
        have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
        have h1 : (QuotientGroup.mk x0.1.1 : G ⧸ K) = 1 :=
          orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
            (orderOf_dvd_of_pow_eq_one hq2) (orderOf_dvd_of_pow_eq_one hqp))
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hleK : Subgroup.zpowers z0.1 ⊔ Subgroup.zpowers x0.1.1 ≤ K :=
        sup_le (Subgroup.zpowers_le.mpr hzK) (Subgroup.zpowers_le.mpr hxK)
      have hyK : y0.1 ∈ K := hleK hm
      have hd : orderOf (⟨y0.1, hyK⟩ : K) ∣ p * q := hKcard ▸ orderOf_dvd_natCard _
      rw [Subgroup.orderOf_mk, hy_ord] at hd
      have h2pq : ¬ 2 ∣ p * q := fun h => by
        rcases Nat.prime_two.dvd_mul.mp h with h | h
        · exact (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h)
        · exact (by omega : 2 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h)
      exact h2pq hd
    -- Extract conjugation exponent helper on prime cyclic normal subgroup
    have conj_exp : ∀ {r : ℕ} (hr : r.Prime) (g w : G), orderOf w = r →
        g * w * g⁻¹ ∈ Subgroup.zpowers w →
        ∃ c : (ZMod r)ˣ, g * w * g⁻¹ = w ^ (c : ZMod r).val := by
      intro r hr g w hw hmem
      haveI : Fact r.Prime := ⟨hr⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      let c0 : ZMod r := k
      have hcw : g * w * g⁻¹ = w ^ c0.val := by
        rw [← hk, ← zpow_mod_orderOf, hw]
        have hrposZ : (0 : ℤ) < (r : ℕ) := by exact_mod_cast hr.pos
        have hnn : 0 ≤ k % (r : ℕ) := Int.emod_nonneg k hrposZ.ne'
        have hlt : (k % (r : ℕ)).toNat < r := by
          have := Int.emod_lt_of_pos k hrposZ; omega
        have hval : c0.val = (k % (r : ℕ)).toNat := by
          rw [← ZMod.val_natCast_of_lt hlt]
          congr 1
          dsimp only [c0]
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
        rw [hval, ← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hne0 : c0 ≠ 0 := fun h0 => by
        rw [h0, ZMod.val_zero, pow_zero] at hcw
        have hw1 : w = 1 := by
          calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
            _ = 1 := by rw [hcw]; group
        rw [hw1, orderOf_one] at hw
        exact hr.ne_one hw.symm
      exact ⟨Units.mk0 c0 hne0, hcw⟩
    obtain ⟨a, ha⟩ := conj_exp hq x0.1.1 z0.1 hz_ord (by rw [hQ_eq]; exact hQnorm.conj_mem z0.1 z0.2 x0.1.1)
    obtain ⟨b, hb⟩ := conj_exp hq y0.1 z0.1 hz_ord (by rw [hQ_eq]; exact hQnorm.conj_mem z0.1 z0.2 y0.1)
    have hP0_eq : Subgroup.zpowers x0.1 = (P0 : Subgroup H) :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x0.2) (by
        rw [Nat.card_zpowers, hP0card]
        have : orderOf x0.1 = p := by rwa [← Subgroup.orderOf_mk] at hx_ord
        exact this.ge)
    have hyx_mem : y0.1 * x0.1.1 * y0.1⁻¹ ∈ Subgroup.zpowers x0.1.1 := by
      have hmH : y0 * x0.1 * y0⁻¹ ∈ (P0 : Subgroup H) := hP0norm.conj_mem x0.1 x0.2 y0
      have hmH' : y0 * x0.1 * y0⁻¹ ∈ Subgroup.zpowers x0.1 := by rwa [hP0_eq]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmH'
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩
    obtain ⟨d, hd⟩ := conj_exp hp y0.1 x0.1.1 hx_ord hyx_mem
    have hzp : z0.1 ^ q = 1 := hz_ord ▸ pow_orderOf_eq_one z0.1
    have hxp : x0.1.1 ^ p = 1 := (congrArg (x0.1.1 ^ ·) hx_ord.symm).trans (pow_orderOf_eq_one x0.1.1)
    have unit_pow_eq_one : ∀ {r : ℕ} (hr : r.Prime) (g w : G) (n : ℕ) (u : (ZMod r)ˣ),
        orderOf w = r → g ^ n = 1 → g * w * g⁻¹ = w ^ (u : ZMod r).val → u ^ n = 1 := by
      intro r hr g w n u hw hgn hgw
      have : NeZero r := ⟨hr.ne_zero⟩
      have : Fact (1 < r) := ⟨hr.one_lt⟩
      have hwp : w ^ r = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
      have h1 := conj_iter_zmod_pow hwp (u : ZMod r) hgw n 1
      rw [hgn, one_mul, inv_one, mul_one, mul_one, ZMod.val_one, pow_one] at h1
      apply Units.ext
      exact zmod_pow_inj hw (by simpa [Units.val_pow_eq_pow_val, ZMod.val_one] using h1.symm)
    have hap : a ^ p = 1 := unit_pow_eq_one hq x0.1.1 z0.1 p a hz_ord hxp ha
    have hbp : b ^ 2 = 1 := unit_pow_eq_one hq y0.1 z0.1 2 b hz_ord
      (hy_ord ▸ pow_orderOf_eq_one y0.1) hb
    have hdp : d ^ 2 = 1 := unit_pow_eq_one hp y0.1 x0.1.1 2 d hx_ord
      (hy_ord ▸ pow_orderOf_eq_one y0.1) hd
    rcases zmod_prime_unit_sq_eq_one hq b hbp with rfl | rfl <;>
    rcases zmod_prime_unit_sq_eq_one hp d hdp with rfl | rfl
    · -- b = 1, d = 1
      by_cases ha1 : a = 1
      · subst ha1
        exact ⟨(0, false), z0.1, x0.1.1, y0.1, hz_ord, hx_ord, hy_ord, by simp, by simp,
          by simp, hnx, hny, ha, hb, by simpa [ZMod.val_one] using hd⟩
      · exact ⟨(1, false), a, ha1, z0.1, x0.1.1, y0.1, hz_ord, hx_ord, hy_ord, hap, by simp,
          by simp, hnx, hny, ha, hb, by simpa [ZMod.val_one] using hd⟩
    · -- b = 1, d = -1 (dihedral => a = 1)
      have hyx_inv : y0.1 * x0.1.1 * y0.1⁻¹ = x0.1.1⁻¹ := by
        rw [hd]; change x0.1.1 ^ (-(1 : ZMod p)).val = x0.1.1⁻¹
        rw [← zmod_pow_neg hxp 1, ZMod.val_one, pow_one]
      have ha_inv : a = a⁻¹ := by
        have h1 : x0.1.1⁻¹ * z0.1 * (x0.1.1⁻¹)⁻¹ = z0.1 ^ (a : ZMod q).val := by
          have hyz1 : y0.1 * z0.1 * y0.1⁻¹ = z0.1 := by simpa [ZMod.val_one] using hb
          have hyzi : y0.1⁻¹ * z0.1 * y0.1 = z0.1 := by
            calc y0.1⁻¹ * z0.1 * y0.1 = y0.1⁻¹ * (y0.1 * z0.1 * y0.1⁻¹) * y0.1 := by rw [hyz1]
              _ = z0.1 := by group
          calc x0.1.1⁻¹ * z0.1 * (x0.1.1⁻¹)⁻¹
              = (y0.1 * x0.1.1 * y0.1⁻¹) * z0.1 * (y0.1 * x0.1.1 * y0.1⁻¹)⁻¹ := by rw [hyx_inv]
            _ = y0.1 * (x0.1.1 * (y0.1⁻¹ * z0.1 * y0.1) * x0.1.1⁻¹) * y0.1⁻¹ := by group
            _ = y0.1 * z0.1 ^ (a : ZMod q).val * y0.1⁻¹ := by rw [hyzi, ha]
            _ = z0.1 ^ (a : ZMod q).val := by rw [← conj_pow, hyz1]
        have h2 : z0.1 ^ ((a * a : (ZMod q)ˣ) : ZMod q).val = z0.1 ^ (1 : ZMod q).val := by
          have := conj_zmod_pow hzp (a : ZMod q) ha (a : ZMod q)
          rw [← h1] at this
          simpa [Units.val_mul, ZMod.val_one, mul_assoc] using this.symm
        have ha2 : a ^ 2 = 1 := by
          rw [sq]; exact Units.ext (zmod_pow_inj hz_ord h2)
        exact eq_inv_of_mul_eq_one_left (by simpa [sq] using ha2)
      have ha1 : a = 1 := by
        have ha2 : a ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel a]; rw [← ha_inv]
        have hcop : Nat.Coprime 2 p :=
          (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
          (orderOf_dvd_of_pow_eq_one ha2) (orderOf_dvd_of_pow_eq_one hap))
      subst ha1
      exact ⟨(2, false), z0.1, x0.1.1, y0.1, hz_ord, hx_ord, hy_ord, by simp, by simp,
        fun _ => rfl, hnx, hny, ha, hb, by simpa using hyx_inv⟩
    · -- b = -1, d = 1
      by_cases ha1 : a = 1
      · subst ha1
        exact ⟨(0, true), z0.1, x0.1.1, y0.1, hz_ord, hx_ord, hy_ord, by simp, by simp,
          by simp, hnx, hny, ha, hb, by simpa [ZMod.val_one] using hd⟩
      · exact ⟨(1, true), a, ha1, z0.1, x0.1.1, y0.1, hz_ord, hx_ord, hy_ord, hap, by simp,
          by simp, hnx, hny, ha, hb, by simpa [ZMod.val_one] using hd⟩
    · -- b = -1, d = -1 (dihedral => a = 1)
      have hyx_inv : y0.1 * x0.1.1 * y0.1⁻¹ = x0.1.1⁻¹ := by
        rw [hd]; change x0.1.1 ^ (-(1 : ZMod p)).val = x0.1.1⁻¹
        rw [← zmod_pow_neg hxp 1, ZMod.val_one, pow_one]
      have hyz_inv : y0.1 * z0.1 * y0.1⁻¹ = z0.1⁻¹ := by
        rw [hb]; change z0.1 ^ (-(1 : ZMod q)).val = z0.1⁻¹
        rw [← zmod_pow_neg hzp 1, ZMod.val_one, pow_one]
      have hyzi : y0.1⁻¹ * z0.1 * y0.1 = z0.1⁻¹ := by
        have htt : y0.1 * y0.1 = 1 := by have h := pow_orderOf_eq_one y0.1; rw [hy_ord, sq] at h; exact h
        have hti : y0.1⁻¹ = y0.1 := inv_eq_of_mul_eq_one_right htt
        rw [hti]; simpa [hti] using hyz_inv
      have h1 : x0.1.1⁻¹ * z0.1 * (x0.1.1⁻¹)⁻¹ = z0.1 ^ (a : ZMod q).val := by
        calc x0.1.1⁻¹ * z0.1 * (x0.1.1⁻¹)⁻¹
            = (y0.1 * x0.1.1 * y0.1⁻¹) * z0.1 * (y0.1 * x0.1.1 * y0.1⁻¹)⁻¹ := by rw [hyx_inv]
          _ = y0.1 * (x0.1.1 * (y0.1⁻¹ * z0.1 * y0.1) * x0.1.1⁻¹) * y0.1⁻¹ := by group
          _ = y0.1 * (x0.1.1 * z0.1 * x0.1.1⁻¹)⁻¹ * y0.1⁻¹ := by rw [hyzi]; group
          _ = (y0.1 * z0.1 ^ (a : ZMod q).val * y0.1⁻¹)⁻¹ := by rw [ha]; group
          _ = ((z0.1⁻¹) ^ (a : ZMod q).val)⁻¹ := by rw [← conj_pow, hyz_inv]
          _ = z0.1 ^ (a : ZMod q).val := by rw [inv_pow, inv_inv]
      have h2 : z0.1 ^ ((a * a : (ZMod q)ˣ) : ZMod q).val = z0.1 ^ (1 : ZMod q).val := by
        have := conj_zmod_pow hzp (a : ZMod q) ha (a : ZMod q)
        rw [← h1] at this
        simpa [Units.val_mul, ZMod.val_one, mul_assoc] using this.symm
      have ha2 : a ^ 2 = 1 := by
        rw [sq]; exact Units.ext (zmod_pow_inj hz_ord h2)
      have ha1 : a = 1 := by
        have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
          (orderOf_dvd_of_pow_eq_one ha2) (orderOf_dvd_of_pow_eq_one hap))
      subst ha1
      exact ⟨(2, true), z0.1, x0.1.1, y0.1, hz_ord, hx_ord, hy_ord, by simp, by simp,
        fun _ => rfl, hnx, hny, ha, hb, by simpa using hyx_inv⟩
  · rcases code with ⟨i, s⟩
    fin_cases i
    · exact mulEquiv_of_hasGen hp hq h1 h2 m1 m2
    · rcases m1 with ⟨a₁, ha₁, z₁, x₁, y₁, hz₁, hx₁, hy₁, hap₁, hbp₁, _, hnx₁, hny₁, hxz₁, hyz₁, hyx₁⟩
      rcases m2 with ⟨a₂, ha₂, g2⟩
      have hap₂ : a₂ ^ p = 1 := by rcases g2 with ⟨_, _, _, _, _, _, h, _⟩; exact h
      have hoa₁ : orderOf a₁ = p :=
        ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr ha₁)).mp (orderOf_dvd_of_pow_eq_one hap₁)).symm
      have hoa₂ : orderOf a₂ = p :=
        ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr ha₂)).mp (orderOf_dvd_of_pow_eq_one hap₂)).symm
      obtain ⟨k, hk1, hkp, hka⟩ := cyclic_same_prime_order_pow hp hoa₁ hoa₂
      have hcop : Nat.Coprime k p :=
        (hp.coprime_iff_not_dvd.mpr fun hd =>
          (by omega : k ≠ 0) (Nat.eq_zero_of_dvd_of_lt hd hkp)).symm
      have hxk_ord : orderOf (x₁ ^ k) = p := by
        rw [orderOf_pow, hx₁, hcop.symm.gcd_eq_one, Nat.div_one]
      have hxk_zp : Subgroup.zpowers (x₁ ^ k) = Subgroup.zpowers x₁ :=
        Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x₁) k))
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hxk_ord, hx₁])
      have hnxk : x₁ ^ k ∉ Subgroup.zpowers z₁ := fun hm =>
        hnx₁ ((hxk_zp ▸ Subgroup.zpowers_le.mpr hm) (Subgroup.mem_zpowers x₁))
      have hxz' : x₁ ^ k * z₁ * (x₁ ^ k)⁻¹ = z₁ ^ (a₂ : ZMod q).val := by
        have h := conj_iter_zmod_pow (hz₁ ▸ pow_orderOf_eq_one z₁) (a₁ : ZMod q) hxz₁ k 1
        simpa [ZMod.val_one, ← Units.val_pow_eq_pow_val, hka] using h
      have hyx' : y₁ * x₁ ^ k * y₁⁻¹ = x₁ ^ k := by
        rw [← conj_pow]; simp only [Bool.false_eq_true, ↓reduceIte] at hyx₁; rw [hyx₁]
      exact mulEquiv_of_hasGen hp hq h1 h2
        ⟨z₁, x₁ ^ k, y₁, hz₁, hxk_ord, hy₁, hap₂, hbp₁, by simp, hnxk,
          by rwa [hxk_zp], hxz', hyz₁, by simpa using hyx'⟩ g2
    · exact mulEquiv_of_hasGen hp hq h1 h2 m1 m2

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1.H2 := by
  intro p q m hp hq hpo hqo hpq hm _ hhi
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hpo; have := hp.two_le; omega
  have hq5 : 5 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
  have h30 : 16 < 2 * (p * q) := by nlinarith
  have hm5 : 5 ≤ m := by
    by_contra! hlt
    have hpow : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact (g_two_mul_pq_le_six hp hq hpo hqo hpq).trans
    ((by decide : 6 ≤ 7).trans (seven_le_g_two_pow hm5))

end Erdos1160R2H4R1H1H2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1.H2 :=
  Erdos1160R2H4R1H1H2.main_proof
