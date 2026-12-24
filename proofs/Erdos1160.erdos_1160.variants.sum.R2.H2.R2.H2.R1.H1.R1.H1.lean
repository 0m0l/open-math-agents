import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H2.R1.H1.R1.H1`:
eventually in `m`, every `n ∈ Finset.Ico 1 (2 ^ m)` with
`14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3` satisfies
`g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))`.

Credits:
- Higman lower bound `higman_lower`: adapted from
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean` (@jakearlen879).
- Cubic Cayley permutation bound: @Narden91.
-/

open CategoryTheory Filter Finset Erdos1160
open scoped BigOperators commutatorElement

namespace Erdos1160.R2H2R2H2R1H1H1

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

lemma finiteGrp_iso_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) :
    Nonempty (X ≅ Y) :=
  ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := X.toGrp) (Y := Y.toGrp) e)⟩

lemma card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv f)
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

lemma exists_log_generators {G : Type*} [Group G] [Finite G] (hpos : 1 ≤ Nat.card G) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ Nat.log 2 (Nat.card G) := by
  classical
  have haux : ∀ k (A : Subgroup G), A.index = k →
      ∃ T : Finset G, A ⊔ Subgroup.closure (T : Set G) = ⊤ ∧ 2 ^ T.card ≤ A.index := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hidx
      by_cases htop : A = ⊤
      · exact ⟨∅, by simp [htop], by simp [htop]⟩
      have hex : ∃ x : G, x ∉ A := by
        by_contra! hall
        exact htop (top_unique fun x _ => hall x)
      obtain ⟨x, hx⟩ := hex
      let B := A ⊔ Subgroup.closure ({x} : Set G)
      have hlt : A < B := by
        refine lt_of_le_of_ne le_sup_left (fun he => hx ?_)
        rw [he]
        exact (le_sup_right : Subgroup.closure ({x} : Set G) ≤ B)
          (Subgroup.subset_closure (Set.mem_singleton x))
      obtain ⟨T, hgen, hcard⟩ := ih B.index (hidx ▸ Subgroup.index_strictAnti hlt) B rfl
      refine ⟨insert x T, ?_, ?_⟩
      · rw [Finset.coe_insert, ← Set.singleton_union, Subgroup.closure_union, ← sup_assoc]
        exact hgen
      · have hrel0 : A.relIndex B ≠ 0 := by
          change (A.subgroupOf B).index ≠ 0
          exact Subgroup.index_ne_zero_of_finite
        have hrel1 : A.relIndex B ≠ 1 := fun h => hlt.not_ge (Subgroup.relIndex_eq_one.mp h)
        have hrel2 : 2 ≤ A.relIndex B := by omega
        calc 2 ^ (insert x T).card
            ≤ 2 ^ (T.card + 1) := Nat.pow_le_pow_right (by decide) (Finset.card_insert_le x T)
          _ = 2 * 2 ^ T.card := by rw [pow_succ, Nat.mul_comm]
          _ ≤ A.relIndex B * B.index := Nat.mul_le_mul hrel2 hcard
          _ = A.index := Subgroup.relIndex_mul_index hlt.le
  obtain ⟨S, hgen, hpow⟩ := haux (⊥ : Subgroup G).index ⊥ rfl
  rw [bot_sup_eq] at hgen
  rw [Subgroup.index_bot] at hpow
  exact ⟨S, hgen, Nat.le_log_of_pow_le (by decide) hpow⟩

lemma g_le_factorial_pow_log {n : ℕ} (hn : 1 ≤ n) :
    g n ≤ (n.factorial) ^ (Nat.log 2 n) := by
  classical
  let d := Nat.log 2 n
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  have hfinS : Finite S := (classes_finite n).to_subtype
  have hgen_fn : ∀ x : S, ∃ f : Fin d → (Quotient.out x.1 : FiniteGrp.{0}),
      Subgroup.closure (Set.range f) = ⊤ := by
    intro x
    have hcard : Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = n := card_out x.2
    obtain ⟨T, hTgen, hTcard⟩ := exists_log_generators (G := (Quotient.out x.1 : FiniteGrp.{0}))
      (by omega)
    rw [hcard] at hTcard
    rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · refine ⟨fun _ => 1, ?_⟩
      apply top_unique
      rw [← hTgen]
      exact Subgroup.closure_mono (by simp)
    · let eT : Fin T.card ≃ ↥T := T.equivFin.symm
      let f : Fin d → (Quotient.out x.1 : FiniteGrp.{0}) := fun i =>
        if h : i.val < T.card then (eT ⟨i.val, h⟩).val else t₀
      refine ⟨f, top_unique ?_⟩
      rw [← hTgen]
      apply Subgroup.closure_mono
      intro g hg
      let j : Fin T.card := T.equivFin ⟨g, hg⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hTcard⟩, ?_⟩
      dsimp only [f]
      rw [dif_pos j.isLt]
      have hjeq : (⟨j.val, j.isLt⟩ : Fin T.card) = j := Fin.ext rfl
      rw [hjeq]
      change (T.equivFin.symm (T.equivFin ⟨g, hg⟩)).val = g
      simp
  let emb (x : S) : (Quotient.out x.1 : FiniteGrp.{0}) →* Equiv.Perm (Fin n) :=
    let e : (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n :=
      (Finite.equivFin _).trans (finCongr (card_out x.2))
    { toFun := fun g => e.symm.trans ((Equiv.mulLeft g).trans e)
      map_one' := by ext k; simp
      map_mul' := fun g₁ g₂ => by ext k; simp [mul_assoc] }
  have hemb_inj (x : S) : Function.Injective (emb x) := by
    intro g₁ g₂ h
    let e : (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n :=
      (Finite.equivFin _).trans (finCongr (card_out x.2))
    have h1 := congrArg (fun p : Equiv.Perm (Fin n) => e.symm (p (e 1))) h
    simpa [emb, e] using h1
  let code (x : S) : Fin d → Equiv.Perm (Fin n) :=
    fun i => emb x ((hgen_fn x).choose i)
  have hcode_inj : Function.Injective code := by
    intro x y hxy
    have hrange_eq (z : S) :
        (emb z).range = Subgroup.closure (Set.range (code z)) := by
      rw [MonoidHom.range_eq_map, ← (hgen_fn z).choose_spec, MonoidHom.map_closure, ← Set.range_comp]
      rfl
    have heq_sub : (emb x).range = (emb y).range := by
      rw [hrange_eq x, hrange_eq y, hxy]
    let e₁ : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (emb x).range :=
      MulEquiv.ofBijective (emb x).rangeRestrict
        ⟨fun a b h => hemb_inj x (congrArg Subtype.val h), (emb x).rangeRestrict_surjective⟩
    let e₂ : (Quotient.out y.1 : FiniteGrp.{0}) ≃* (emb y).range :=
      MulEquiv.ofBijective (emb y).rangeRestrict
        ⟨fun a b h => hemb_inj y (congrArg Subtype.val h), (emb y).rangeRestrict_surjective⟩
    let eSub : ↥(emb x).range ≃* ↥(emb y).range := MulEquiv.subgroupCongr heq_sub
    let iso_mul : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      (e₁.trans eSub).trans e₂.symm
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv iso_mul)
      _ = y.1 := Quotient.out_eq _
  change S.ncard ≤ _
  rw [← Nat.card_coe_set_eq]
  have hle := Nat.card_le_card_of_injective code hcode_inj
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_perm] using hle

lemma g_le_two_pow_cayley {n : ℕ} (hn : 1 ≤ n) :
    g n ≤ 2 ^ (n * (Nat.log 2 n + 1) ^ 2) := by
  have h1 := g_le_factorial_pow_log hn
  have hfac : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hpow : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  calc g n ≤ (n.factorial) ^ (Nat.log 2 n) := h1
    _ ≤ (n ^ n) ^ (Nat.log 2 n) := Nat.pow_le_pow_left hfac _
    _ ≤ ((2 ^ (Nat.log 2 n + 1)) ^ n) ^ (Nat.log 2 n) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow n) _
    _ = 2 ^ ((Nat.log 2 n + 1) * n * Nat.log 2 n) := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ ≤ 2 ^ (n * (Nat.log 2 n + 1) ^ 2) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le n, Nat.zero_le (Nat.log 2 n)])

lemma card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ g n * Nat.card C := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let : Finite S := (classes_finite n).to_subtype
  let cls (a : A) : S := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let representative (c : Set.range cls) : A := c.property.choose
  let mark (c : Set.range cls) (a : A) (h : cls a = c.val) : C :=
    code a (representative c) (((inducedFunctor FiniteGrp.toGrp).mapIso
      (Classical.choice (Quotient.exact (congrArg Subtype.val
        (h.trans c.property.choose_spec.symm))))).groupIsoToMulEquiv)
  let encode (a : A) : S × C := (cls a, mark ⟨cls a, a, rfl⟩ a rfl)
  have injective : Function.Injective encode := by
    intro a b h
    have hc : cls a = cls b := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls b, b, rfl⟩ b rfl at hm
    have hr : (⟨cls a, a, rfl⟩ : Set.range cls) = ⟨cls b, b, rfl⟩ := Subtype.ext hc
    have hm' : mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls a, a, rfl⟩ b hc.symm := by
      have step (c : Set.range cls) (he : (⟨cls a, a, rfl⟩ : Set.range cls) = c)
          (hb : cls b = c.val) : mark ⟨cls a, a, rfl⟩ b hc.symm = mark c b hb := by
        subst c; rfl
      exact hm.trans (step _ hr rfl).symm
    exact sep _ _ _ _ _ hm'
  change Nat.card A ≤ S.ncard * Nat.card C
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

lemma triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

set_option maxHeartbeats 800000 in
lemma sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤ g (2 ^ (d + s)) * 2 ^ (d * d) := by
  let Slot := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
  let Param := Slot → (Fin s → ZMod 2)
  let basis {k : ℕ} (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1
  let entry (t : Param) (i j : Fin d) : Fin s → ZMod 2 :=
    if h : j < i then t (.inl ⟨i, ⟨j.val, h⟩⟩)
    else if i = j then
      if hl : i.val < s then basis ⟨i.val, hl⟩
      else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
    else 0
  let form (t : Param) (a b : Fin d → ZMod 2) : Fin s → ZMod 2 :=
    fun k => ∑ i, ∑ j, a i * b j * entry t i j k
  have form_zero_left (t : Param) (b : Fin d → ZMod 2) : form t 0 b = 0 := by
    funext k; simp [form]
  have form_zero_right (t : Param) (a : Fin d → ZMod 2) : form t a 0 = 0 := by
    funext k; simp [form]
  have form_add_left (t : Param) (a₁ a₂ b : Fin d → ZMod 2) :
      form t (a₁ + a₂) b = form t a₁ b + form t a₂ b := by
    funext k; simp [form, add_mul, Finset.sum_add_distrib]
  have form_add_right (t : Param) (a b₁ b₂ : Fin d → ZMod 2) :
      form t a (b₁ + b₂) = form t a b₁ + form t a b₂ := by
    funext k; simp [form, mul_add, add_mul, Finset.sum_add_distrib]
  have form_neg_left (t : Param) (a b : Fin d → ZMod 2) : form t (-a) b = -form t a b := by
    funext k; simp [form]
  have form_neg_right (t : Param) (a b : Fin d → ZMod 2) : form t a (-b) = -form t a b := by
    funext k; simp [form]
  have double_zero {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
    funext j; exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)
  let Carrier := PProd (Fin d → ZMod 2) (Fin s → ZMod 2)
  have pprod_ext {x y : Carrier} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
    cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
  let equivProd : Carrier ≃ (Fin d → ZMod 2) × (Fin s → ZMod 2) :=
    { toFun := fun x => (x.1, x.2)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hfin : Finite Carrier := Finite.of_equiv _ equivProd.symm
  let grp (t : Param) : Group Carrier :=
    letI : Mul Carrier := ⟨fun x y => ⟨x.1 + y.1, x.2 + y.2 + form t x.1 y.1⟩⟩
    letI : One Carrier := ⟨⟨0, 0⟩⟩
    letI : Inv Carrier := ⟨fun x => ⟨-x.1, -x.2 + form t x.1 x.1⟩⟩
    { mul_assoc := fun x y z => pprod_ext
        (by change (x.1 + y.1) + z.1 = x.1 + (y.1 + z.1); abel)
        (by change (x.2 + y.2 + form t x.1 y.1) + z.2 + form t (x.1 + y.1) z.1 =
              x.2 + (y.2 + z.2 + form t y.1 z.1) + form t x.1 (y.1 + z.1)
            rw [form_add_left, form_add_right]; abel)
      one_mul := fun x => pprod_ext
        (by change 0 + x.1 = x.1; simp)
        (by change 0 + x.2 + form t 0 x.1 = x.2; simp [form_zero_left])
      mul_one := fun x => pprod_ext
        (by change x.1 + 0 = x.1; simp)
        (by change x.2 + 0 + form t x.1 0 = x.2; simp [form_zero_right])
      inv_mul_cancel := fun x => pprod_ext
        (by change -x.1 + x.1 = 0; abel)
        (by change (-x.2 + form t x.1 x.1) + x.2 + form t (-x.1) x.1 = 0
            rw [form_neg_left]; abel) }
  let bundled (t : Param) : FiniteGrp.{0} :=
    @FiniteGrp.of Carrier (grp t) hfin
  have hord (t : Param) : Nat.card (bundled t) = 2 ^ (d + s) := by
    change Nat.card Carrier = 2 ^ (d + s)
    rw [Nat.card_congr equivProd]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
  have eval_basis (t : Param) (i j : Fin d) : form t (basis i) (basis j) = entry t i j := by
    funext k
    change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
    simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
  have entry_fixed (t : Param) (i : Fin s) :
      entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
    simp [entry, i.isLt]
  have entry_upper (t : Param) {i j : Fin d} (h : i < j) : entry t i j = 0 := by
    simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]
  have entry_inj {t u : Param} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
    funext k
    rcases k with ⟨i, j⟩ | k
    · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
      have hj : j' < i := j.isLt
      simpa [entry, hj, j'] using h i j'
    · have hk : s + k.val < d := by have := k.isLt; omega
      let i : Fin d := ⟨s + k.val, hk⟩
      have hi : ¬ i.val < s := by simp [i]
      simpa [entry, hi, i] using h i i
  have comm_eq (t : Param) (x y : bundled t) :
      (⁅x, y⁆ : bundled t) = (⟨0, form t x.1 y.1 - form t y.1 x.1⟩ : Carrier) := by
    rw [commutatorElement_def]
    apply pprod_ext
    · change ((x.1 + y.1) + -x.1) + -y.1 = 0; abel
    · change (((x.2 + y.2 + form t x.1 y.1) + (-x.2 + form t x.1 x.1) + form t (x.1 + y.1) (-x.1))
        + (-y.2 + form t y.1 y.1) + form t ((x.1 + y.1) + -x.1) (-y.1)) =
        form t x.1 y.1 - form t y.1 x.1
      rw [form_add_left, form_neg_right, form_neg_right,
          show (x.1 + y.1) + -x.1 = y.1 by abel, form_neg_right]
      abel
  have sq_eq_of_base (t : Param) {a b : bundled t} (hab : a.1 = b.1) : a * a = b * b := by
    apply pprod_ext
    · change a.1 + a.1 = b.1 + b.1; rw [hab]
    · change a.2 + a.2 + form t a.1 a.1 = b.2 + b.2 + form t b.1 b.1
      rw [double_zero, double_zero, zero_add, zero_add, hab]
  let gen (t : Param) (i : Fin d) : bundled t := ⟨basis i, 0⟩
  let Z (t : Param) (z : Fin s → ZMod 2) : bundled t := ⟨0, z⟩
  have gen_sq (t : Param) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
    apply pprod_ext
    · exact double_zero (basis i)
    · change 0 + 0 + form t (basis i) (basis i) = entry t i i
      rw [zero_add, zero_add, eval_basis]
  have gen_comm (t : Param) (i j : Fin d) (h : j < i) :
      ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
    rw [comm_eq]
    apply pprod_ext
    · rfl
    · change form t (basis i) (basis j) - form t (basis j) (basis i) = entry t i j
      rw [eval_basis, eval_basis, entry_upper t h, sub_zero]
  have Z_add (t : Param) (u v : Fin s → ZMod 2) : Z t (u + v) = Z t u * Z t v := by
    apply pprod_ext
    · change 0 = (0 : Fin d → ZMod 2) + 0; simp
    · change u + v = u + v + form t 0 0; rw [form_zero_left, add_zero]
  let code (a r : Param) (e : bundled a ≃* bundled r) (i : Fin d) : Fin d → ZMod 2 :=
    (e (gen a i)).1
  have sep (a b r : Param) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b := by
    have hb : ∀ i : Fin d, (e (gen a i)).1 = (f (gen b i)).1 := congrFun h
    have hsquare (i : Fin d) : e (Z a (entry a i i)) = f (Z b (entry b i i)) := by
      rw [← gen_sq, ← gen_sq, map_mul, map_mul]
      exact sq_eq_of_base r (hb i)
    have hfix (i : Fin s) : e (Z a (basis i)) = f (Z b (basis i)) := by
      simpa only [entry_fixed a i, entry_fixed b i] using hsquare (Fin.castLE hs i)
    have hagree (w : Fin s → ZMod 2) : e (Z a w) = f (Z b w) := by
      have hz : e (Z a 0) = f (Z b 0) := e.map_one.trans f.map_one.symm
      induction w using Pi.single_induction with
      | zero => exact hz
      | add u v hu hv =>
        calc e (Z a (u + v)) = e (Z a u * Z a v) := congrArg e (Z_add a u v)
          _ = e (Z a u) * e (Z a v) := map_mul e _ _
          _ = f (Z b u) * f (Z b v) := by rw [hu, hv]
          _ = f (Z b u * Z b v) := (map_mul f _ _).symm
          _ = f (Z b (u + v)) := congrArg f (Z_add b u v).symm
      | single i x =>
        have bit : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
        rcases bit x with rfl | rfl
        · simpa only [Pi.single_zero] using hz
        · exact hfix i
    have recover {v w : Fin s → ZMod 2} (hv : e (Z a v) = f (Z b w)) : v = w :=
      congrArg PProd.snd (f.injective ((hagree v).symm.trans hv))
    apply entry_inj
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [entry_upper a hij, entry_upper b hij]
    · exact recover (hsquare i)
    · apply recover
      rw [← gen_comm a i j hji, ← gen_comm b i j hji, map_commutatorElement, map_commutatorElement,
          comm_eq, comm_eq, hb i, hb j]
  have hcount := card_le_of_relative_codes bundled hord code sep
  have hparam : Nat.card Param = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
    change Nat.card (Slot → Fin s → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
    dsimp only [Slot]
    rw [Nat.card_sum, triangular_card, Nat.card_fin]
    congr 2; omega
  rw [hparam] at hcount
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at hcount
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using hcount

lemma higman_converted (m d s : ℕ) (hs : s ≤ d) (horder : d + s = m)
    (hexp : 2 * m ^ 3 + (d * d) * 27 ≤ (s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((d * d) * 27)) _ (Nat.pow_pos (by decide))
  calc
    2 ^ (2 * m ^ 3) * 2 ^ ((d * d) * 27) = 2 ^ (2 * m ^ 3 + (d * d) * 27) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (g (2 ^ m) ^ 27 * 2 ^ ((d * d) * 27)) * 2 ^ (12 * m ^ 2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

lemma higman_lower :
    ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  intro m hm
  let k := m / 3 - 1
  have cases_m : m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 := by
    dsimp [k]; omega
  have teven (u : ℕ) : (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have todd (u : ℕ) : (2 * u + 1) * (2 * u + 1 - 1) / 2 = (2 * u + 1) * u := by
    rw [show 2 * u + 1 - 1 = 2 * u by omega,
        show (2 * u + 1) * (2 * u) = (2 * u + 1) * u * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
  have even_pred : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rcases cases_m with h | h | h
  · apply higman_converted m (2 * (k + 1)) (k + 1) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 1) =
          (k + 1) * (2 * k + 1) + (k + 1) by omega]
    exact le_of_eq (by ring)
  · apply higman_converted m (2 * (k + 1)) (k + 2) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 2) =
          (k + 1) * (2 * k + 1) + k by omega]
    exact Nat.le.intro (k := 27 * k + 10) (by ring)
  · apply higman_converted m (2 * (k + 1) + 1) (k + 2) (by omega) (by omega)
    rw [h, todd,
        show (2 * (k + 1) + 1) * (k + 1) + (2 * (k + 1) + 1) - (k + 2) =
          (2 * (k + 1) + 1) * (k + 1) + (k + 1) by omega]
    exact Nat.le.intro (k := 18 * k + 23) (by ring)

end Erdos1160.R2H2R2H2R1H1H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1_H1_R1.H1 := by
  refine Filter.eventually_atTop.mpr ⟨187, fun m hm n hn hcub => ?_⟩
  have hn_pos : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hlow := Erdos1160.R2H2R2H2R1H1H1.higman_lower (m - 2) (by omega)
  have hup := Erdos1160.R2H2R2H2R1H1H1.g_le_two_pow_cayley hn_pos
  let E := n * (Nat.log 2 n + 1) ^ 2
  let t := m - 2
  have ht : 185 ≤ t := by omega
  have hexp : 27 * E + 12 * t ^ 2 ≤ 2 * t ^ 3 := by
    have h14 : 14 * E ≤ t ^ 3 := by dsimp [E, t]; linarith
    have ht2 : 168 * t ^ 2 ≤ t ^ 3 := by nlinarith
    have hmul : 14 * (27 * E + 12 * t ^ 2) ≤ 14 * (2 * t ^ 3) := by nlinarith
    omega
  have hg : Erdos1160.g n ≤ Erdos1160.g (2 ^ t) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (12 * t ^ 2)) _ (Nat.two_pow_pos _)
    calc Erdos1160.g n ^ 27 * 2 ^ (12 * t ^ 2)
        ≤ (2 ^ E) ^ 27 * 2 ^ (12 * t ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hup 27)
      _ = 2 ^ (27 * E + 12 * t ^ 2) := by rw [← pow_mul, ← pow_add, Nat.mul_comm E 27]
      _ ≤ 2 ^ (2 * t ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ Erdos1160.g (2 ^ t) ^ 27 * 2 ^ (12 * t ^ 2) := hlow
  exact hg.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
