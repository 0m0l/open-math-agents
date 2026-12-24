import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Flat reduction closing `Erdos1160.erdos_1160.variants.sum.R1.H1.R2.H2.R1.H2.R1.H1`:
eventually, the orders in `(2^(m-1), 2^m)` with exact 2-part `2^(m-4)` (namely
`9, 11, 13, 15` times `2^(m-4)`) satisfy `8 * ∑ g n ≤ ∑_{k < m} g (2^k)`.

The key new saving over `variants.sum.R3.H2.R2` is `H4`: for every odd `q ≥ 5`,
`2 ^ (q.primeFactorsList.length + 1) ≤ q`, so the Sylow-core quotient generator
bound shifts from `Nat.log 2 q` down to `Nat.log 2 q - 1`. For `q ∈ {9, 11, 13, 15}`,
`Nat.log 2 q - 1 = 2 < 3 = (m - 1) - (m - 4)`, which recovers positive quadratic
slack `+2 * a^2` when comparing `g (2^(m-4) * q)` directly against `g (2^(m-1))`.

Credits:
- Moment template (`exponent_budget`, `compare_moment`, `comparison_from_templates`):
  adapted from `reductions/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.lean` (@Pasx71).
- Three-population automorphism moment split (`H1`, `H2`, `H3`, `total_moment`):
  adapted from `reductions/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H1.R1.lean`
  (@michelzerasafadaum-gif).
- Higman-type lower bound `higman_lower_all`: adapted from
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean` (@jakearlen879,
  inlined as lemmas with `Prod` carrier and no extra top-level definitions).
-/

open CategoryTheory Filter Finset Erdos1160
open scoped BigOperators commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-- Automorphism moment on the Frattini strip with `K = ⊥` (class-two exponent-four part). -/
def H1 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K=⊥}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

/-- Automorphism moment on the Frattini strip with nontrivial small `K`. -/
def H2 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K≠⊥ ∧ 2^(192*((t+1)*1000)) * Nat.card K ≤ Nat.card F}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

/-- Automorphism moment outside the Frattini strip or with large `K`. -/
def H3 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

/-- Sharp odd-cofactor Sylow-core template bound saving one dyadic step (`Nat.log 2 q - 1`). -/
def H4 : Prop :=
  let W := fun d a : ℕ => Nat.card
    ((c : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^a}) × (Fin d → MulAut c.property.choose))
  ∀ q : ℕ, Odd q → 5 ≤ q → ∃ R E : ℕ, ∀ᶠ k : ℕ in atTop,
    g (2^k*q) ≤ 2^(E*(k+1)) *
      ∑ d ∈ Finset.range (R+1), W d (k + (Nat.log 2 q - 1) - d)

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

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
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

lemma card_le_three_subtypes {U : Type*} [Finite U] (A B D : U → Prop)
    (cover : ∀ u, A u ∨ B u ∨ D u) :
    Nat.card U ≤ Nat.card {u // A u} + Nat.card {u // B u} + Nat.card {u // D u} := by
  classical
  let label (u : U) : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} :=
    if ha : A u then .inl (.inl ⟨u, ha⟩)
    else if hb : B u then .inl (.inr ⟨u, hb⟩)
    else .inr ⟨u, (cover u).resolve_left ha |>.resolve_left hb⟩
  let forget : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} → U :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have hf : Function.LeftInverse forget label := by
    intro u; dsimp [label]; split_ifs <;> rfl
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective label hf.injective

lemma total_moment (h1 : H1) (h2 : H2) (h3 : H3) : ∀ t : ℕ, ∃ C : ℕ, ∀ᶠ a : ℕ in atTop,
    Nat.card ((c : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^a}) × (Fin t → MulAut c.property.choose)) ^ 27
      * 2^(9*a^2) ≤ 2^(2*a^3+6*t*a^2+C*a) := by
  classical
  intro t
  obtain ⟨C₁, h₁⟩ := h1 t
  obtain ⟨C₂, h₂⟩ := h2 t
  obtain ⟨C₃, h₃⟩ := h3 t
  let C := max (max C₁ C₂) C₃
  have hall : ∀ b : ℕ,
      Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2^b}),
        (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) ^ 27
        * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+(C+54)*(b+1)) := by
    intro b
    let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^b}
    let G (x : X) : FiniteGrp.{0} := x.property.choose
    let U := (x : X) × (Fin t → MulAut (G x))
    let strip (u : U) := let d := Nat.log 2 (frattini (G u.1)).index
      1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F (x : X) := Subgroup.closure (Set.range fun v : G x => v*v)
    let K (x : X) := Subgroup.closure (Set.range (fun v : F x => v.val*v.val) ∪
      Set.range (fun z : F x × G x => ⁅z.1.val,z.2⁆))
    let w (u : U) := 2^(192*((t+1)*1000)) * Nat.card (K u.1)
    let A (u : U) := strip u ∧ K u.1 = ⊥
    let B (u : U) := strip u ∧ K u.1 ≠ ⊥ ∧ w u ≤ Nat.card (F u.1)
    let D (u : U) := ¬strip u ∨ Nat.card (F u.1) < w u
    let W := 2^(2*b^3+6*t*b^2+C*(b+1))
    let I₁ := Nat.card {u : U // A u}
    let I₂ := Nat.card {u : U // B u}
    let I₃ := Nat.card {u : U // D u}
    let M := max (max I₁ I₂) I₃
    let : Finite X := (classes_finite (2^b)).to_subtype
    let (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
      Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
    have cover : Nat.card U ≤ 4*M := by
      have bound := card_le_three_subtypes A B D (by
        intro u
        dsimp only [A, B, D]
        by_cases hs : strip u
        · by_cases hk : K u.1 = ⊥
          · exact .inl ⟨hs, hk⟩
          · by_cases hw : w u ≤ Nat.card (F u.1)
            · exact .inr (.inl ⟨hs, hk, hw⟩)
            · exact .inr (.inr (.inr (Nat.lt_of_not_ge hw)))
        · exact .inr (.inr (.inl hs)))
      change Nat.card U ≤ I₁ + I₂ + I₃ at bound
      dsimp only [M]; omega
    have raise (L : ℕ) (hl : L ≤ C) : 2^(2*b^3+6*t*b^2+L*(b+1)) ≤ W :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
    have cap : M^27 * 2^(9*b^2) ≤ W := by
      have ha : I₁^27 * 2^(9*b^2) ≤ W :=
        (h₁ b).trans (raise _ ((le_max_left ..).trans (le_max_left ..)))
      have hb : I₂^27 * 2^(9*b^2) ≤ W :=
        (h₂ b).trans (raise _ ((le_max_right ..).trans (le_max_left ..)))
      have hd : I₃^27 * 2^(9*b^2) ≤ W :=
        (h₃ b).trans (raise _ (le_max_right ..))
      have hf : M = I₁ ∨ M = I₂ ∨ M = I₃ := by dsimp only [M]; omega
      rcases hf with e | e | e <;> rw [e] <;> assumption
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cover 27)).trans
    rw [mul_pow, show (4 : ℕ)^27 = 2^54 by decide, Nat.mul_assoc]
    apply (Nat.mul_le_mul_left (2^54) cap).trans
    dsimp only [W]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le b])
  refine ⟨2*(C+54), eventually_atTop.mpr ⟨1, fun a ha => ?_⟩⟩
  exact (hall a).trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith only [Nat.mul_le_mul_left (C+54) ha]))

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
    ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (13 * m ^ 2) := by
  refine eventually_atTop.mpr ⟨3, fun m hm => ?_⟩
  have h12 : 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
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
  exact h12.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

lemma index_le_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp := Nat.two_pow_pos n
    omega

set_option maxHeartbeats 1000000 in
lemma exponent_budget (a d δ D C E R k m : ℕ)
    (hm : m = a + δ) (hd : d + 1 ≤ δ) (hδ : δ ≤ D) (hk : k ≤ a + R)
    (ha : 26 * D + C + 27 + 27 * E +
      (13 * D ^ 2 + 27 * D + 27 * E * (R + 1) + 27 * (R + 1)) + 1 ≤ a) :
    2 * a ^ 3 + 6 * d * a ^ 2 + C * a + 27 * (m + E * (k + 1) + R + 1) + 13 * m ^ 2 ≤
      2 * m ^ 3 + 9 * a ^ 2 := by
  have hda := Nat.mul_le_mul_right (a ^ 2) (Nat.mul_le_mul_left 6 hd)
  have hδa := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 26 hδ)
  have hδsq := Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hδ 2)
  have identity :
      2 * m ^ 3 + 9 * a ^ 2 + 26 * δ * a + 13 * δ ^ 2 + 4 * a ^ 2 =
        2 * a ^ 3 + 6 * δ * a ^ 2 + 6 * a * δ ^ 2 + 2 * δ ^ 3 + 13 * m ^ 2 := by
    rw [hm]; ring
  have gap : 2 * a ^ 3 + 6 * d * a ^ 2 + 13 * m ^ 2 + 2 * a ^ 2 ≤
      2 * m ^ 3 + 9 * a ^ 2 + 26 * D * a + 13 * D ^ 2 := by
    nlinarith only [identity, hda, hδa, hδsq, Nat.zero_le (a * δ ^ 2), Nat.zero_le (δ ^ 3)]
  have hlinear : 26 * D + C + 27 + 27 * E ≤ a := by omega
  have hquadratic := Nat.mul_le_mul_right a hlinear
  have hconstant : 13 * D ^ 2 + 27 * D + 27 * E * (R + 1) + 27 * (R + 1) ≤ a := by omega
  have hself : a ≤ a ^ 2 := by simpa only [pow_two] using Nat.le_mul_self a
  have hma : m ≤ a + D := by omega
  have hek := Nat.mul_le_mul_left E (show k + 1 ≤ a + R + 1 by omega)
  have budget : C * a + 27 * (m + E * (k + 1) + R + 1) + 26 * D * a + 13 * D ^ 2 ≤ 2 * a ^ 2 := by
    nlinarith only [hquadratic, hconstant, hself, hma, hek]
  nlinarith only [gap, budget]

lemma compare_moment (N b a m d C z : ℕ)
    (hu : N ^ 27 * 2 ^ (9 * a ^ 2) ≤ 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a))
    (hl : 2 ^ (2 * m ^ 3) ≤ b ^ 27 * 2 ^ (13 * m ^ 2))
    (he : 2 * a ^ 3 + 6 * d * a ^ 2 + C * a + 27 * z + 13 * m ^ 2 ≤ 2 * m ^ 3 + 9 * a ^ 2) :
    2 ^ z * N ≤ b := by
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (9 * a ^ 2 + 13 * m ^ 2)) _ (Nat.two_pow_pos _)
  calc
    (2 ^ z * N) ^ 27 * 2 ^ (9 * a ^ 2 + 13 * m ^ 2) =
        (N ^ 27 * 2 ^ (9 * a ^ 2)) * 2 ^ (27 * z + 13 * m ^ 2) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm z 27]; simp only [pow_add]; ring
    _ ≤ 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a) * 2 ^ (27 * z + 13 * m ^ 2) :=
      Nat.mul_le_mul_right _ hu
    _ = 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a + 27 * z + 13 * m ^ 2) := by
      rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (2 * m ^ 3 + 9 * a ^ 2) := Nat.pow_le_pow_right (by decide) he
    _ = 2 ^ (2 * m ^ 3) * 2 ^ (9 * a ^ 2) := pow_add ..
    _ ≤ (b ^ 27 * 2 ^ (13 * m ^ 2)) * 2 ^ (9 * a ^ 2) := Nat.mul_le_mul_right _ hl
    _ = b ^ 27 * 2 ^ (9 * a ^ 2 + 13 * m ^ 2) := by rw [pow_add]; ring

set_option maxHeartbeats 1000000 in
lemma comparison_sharp (W : ℕ → ℕ → ℕ)
    (moments : ∀ d : ℕ, ∃ C : ℕ, ∀ᶠ a : ℕ in atTop,
      W d a ^ 27 * 2 ^ (9 * a ^ 2) ≤ 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a))
    (templates : ∀ q : ℕ, Odd q → 5 ≤ q → ∃ R E : ℕ, ∀ᶠ k : ℕ in atTop,
      g (2 ^ k * q) ≤ 2 ^ (E * (k + 1)) *
        ∑ d ∈ Finset.range (R + 1), W d (k + (Nat.log 2 q - 1) - d))
    (lower : ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (13 * m ^ 2))
    (q : ℕ) (hq : Odd q) (hq5 : 5 ≤ q) (hq16 : q < 16) :
    ∀ᶠ k : ℕ in atTop, 32 * g (2 ^ k * q) ≤ g (2 ^ (k + 3)) := by
  classical
  obtain ⟨R, E, ht⟩ := templates q hq hq5
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp ht
  obtain ⟨Klow, hKlow⟩ := eventually_atTop.mp lower
  have moments' : ∀ d : ℕ, ∃ C N : ℕ, ∀ a : ℕ, N ≤ a →
      W d a ^ 27 * 2 ^ (9 * a ^ 2) ≤ 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a) := by
    intro d
    obtain ⟨C, hC⟩ := moments d
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    exact ⟨C, N, hN⟩
  choose Cs Ns bounds using moments'
  let C := (Finset.range (R + 1)).sup Cs
  let N0 := (Finset.range (R + 1)).sup Ns
  let L := Nat.log 2 q - 1
  let r := 3
  let D := r + R
  let B := 26 * D + C + 27 + 27 * E
  let T := 13 * D ^ 2 + 27 * D + 27 * E * (R + 1) + 27 * (R + 1)
  have hlog_lt : Nat.log 2 q < 4 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; exact hq16)
  have hL : L < r := by dsimp only [L, r]; omega
  refine eventually_atTop.mpr ⟨K0 + Klow + N0 + R + B + T + 2, fun k hk => ?_⟩
  have hcount := hK0 k (by omega)
  have hlower := hKlow (k + r) (by omega)
  obtain ⟨d, hd, hmax⟩ := (Finset.range (R + 1)).exists_max_image
    (fun d => W d (k + L - d)) ⟨0, by simp⟩
  have hdR : d ≤ R := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd
  let a := k + L - d
  let δ := r - L + d
  let m := k + r
  have had : a + d = k + L := Nat.sub_add_cancel (by omega)
  have hm : m = a + δ := by dsimp only [m, δ]; omega
  have hδ : d + 1 ≤ δ := by dsimp only [δ]; omega
  have hδD : δ ≤ D := by dsimp only [δ, D]; omega
  have hka : k ≤ a + R := by omega
  have hCd : Cs d ≤ C := Finset.le_sup hd
  have hNd : Ns d ≤ N0 := Finset.le_sup hd
  have hu : W d a ^ 27 * 2 ^ (9 * a ^ 2) ≤ 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a) := by
    apply (bounds d a (by omega)).trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right a hCd) _
  have he : 2 * a ^ 3 + 6 * d * a ^ 2 + C * a + 27 * (m + E * (k + 1) + R + 1) + 13 * m ^ 2 ≤
      2 * m ^ 3 + 9 * a ^ 2 := by
    apply exponent_budget a d δ D C E R k m hm hδ hδD hka
    change B + T + 1 ≤ a; omega
  have hcompare := compare_moment (W d a) (g (2 ^ m)) a m d C
    (m + E * (k + 1) + R + 1) hu hlower he
  have hsum : (∑ j ∈ Finset.range (R + 1), W j (k + L - j)) ≤ (R + 1) * W d a := by
    calc _ ≤ ∑ _j ∈ Finset.range (R + 1), W d a := Finset.sum_le_sum hmax
      _ = _ := by simp
  have h32 : 32 ≤ 2 ^ (k + r) := by
    calc (32 : ℕ) = 2 ^ 5 := by decide
      _ ≤ 2 ^ (k + r) := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
  calc
    32 * g (2 ^ k * q) ≤ 2 ^ (k + r) * g (2 ^ k * q) := Nat.mul_le_mul_right _ h32
    _ ≤ 2 ^ m * (2 ^ (E * (k + 1)) * ((R + 1) * W d a)) :=
      Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_left _ hsum))
    _ ≤ 2 ^ m * (2 ^ (E * (k + 1)) * (2 ^ (R + 1) * W d a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (index_le_pow (R + 1))))
    _ = 2 ^ (m + E * (k + 1) + R + 1) * W d a := by simp only [pow_add]; ring
    _ ≤ g (2 ^ m) := hcompare

lemma window_sum_le (m : ℕ) (hm : 4 ≤ m) :
    ∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
        (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => 2 ^ (m - 4) ∣ n), g n ≤
      g (2 ^ (m - 4) * 9) + g (2 ^ (m - 4) * 11) +
        g (2 ^ (m - 4) * 13) + g (2 ^ (m - 4) * 15) := by
  let k := m - 4
  have hsub : ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
      (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => 2 ^ (m - 4) ∣ n) ⊆
      ({9, 11, 13, 15} : Finset ℕ).image (fun q => 2 ^ k * q) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at hn ⊢
    obtain ⟨⟨⟨hlo, hhi⟩, hndvd⟩, q, rfl⟩ := hn
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 : 2 ^ (m - 1) = 2 ^ k * 8 := by
      rw [show m - 1 = k + 3 by dsimp [k]; omega, pow_add]; norm_num
    have h2 : 2 ^ m = 2 ^ k * 16 := by
      rw [show m = k + 4 by dsimp [k]; omega, pow_add]; norm_num
    have h3 : 2 ^ (m - 3) = 2 ^ k * 2 := by
      rw [show m - 3 = k + 1 by dsimp [k]; omega, pow_add]; norm_num
    have hqlo : 8 < q := by nlinarith
    have hqhi : q < 16 := by nlinarith
    have hqodd : ¬ 2 ∣ q := by
      rintro ⟨t, rfl⟩
      apply hndvd
      rw [h3]
      exact ⟨t, by dsimp [k]; ring⟩
    exact ⟨q, by omega, rfl⟩
  have hinj : Function.Injective (fun q => 2 ^ k * q) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h
  calc
    _ ≤ ∑ n ∈ ({9, 11, 13, 15} : Finset ℕ).image (fun q => 2 ^ k * q), g n :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∑ q ∈ ({9, 11, 13, 15} : Finset ℕ), g (2 ^ k * q) :=
      Finset.sum_image (fun x _ y _ h => hinj h)
    _ = g (2 ^ k * 9) + g (2 ^ k * 11) + g (2 ^ k * 13) + g (2 ^ k * 15) := by
      simp [add_assoc]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have hmom := total_moment h1 h2 h3
  have hlow := higman_lower
  have h9 := comparison_sharp _ hmom h4 hlow 9 ⟨4, rfl⟩ (by decide) (by decide)
  have h11 := comparison_sharp _ hmom h4 hlow 11 ⟨5, rfl⟩ (by decide) (by decide)
  have h13 := comparison_sharp _ hmom h4 hlow 13 ⟨6, rfl⟩ (by decide) (by decide)
  have h15 := comparison_sharp _ hmom h4 hlow 15 ⟨7, rfl⟩ (by decide) (by decide)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (((h9.and h11).and h13).and h15)
  refine eventually_atTop.mpr ⟨K + 4, fun m hm => ?_⟩
  obtain ⟨⟨⟨b9, b11⟩, b13⟩, b15⟩ := hK (m - 4) (by omega)
  have hwin := window_sum_le m (by omega)
  have hpow_eq : m - 4 + 3 = m - 1 := by omega
  rw [hpow_eq] at b9 b11 b13 b15
  have h8 : 8 * (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
      (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => 2 ^ (m - 4) ∣ n), g n) ≤
      g (2 ^ (m - 1)) := by omega
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  exact h8.trans (Finset.single_le_sum (f := fun k => g (2 ^ k)) (fun _ _ => Nat.zero_le _) hmem)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1_H1_R1
