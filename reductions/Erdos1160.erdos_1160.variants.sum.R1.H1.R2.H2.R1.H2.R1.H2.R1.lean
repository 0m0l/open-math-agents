import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Flat reduction for `Erdos1160.erdos_1160.variants.sum.R1.H1.R2.H2.R1.H2.R1.H2`:
eliminates every fixed dyadic depth `s ≥ 4` simultaneously.

Given the three-population automorphism moment split (`H1`, `H2`, `H3`) and `H4`
(that for *some* fixed depth `s ≥ 4`, window orders not divisible by `2^(m-s)`
contribute at most `1/16` of the cumulative 2-group count), every remaining
intermediate slice `n = 2^(m-s) * u` with `u ∈ (2^(s-1), 2^s)` and `¬ 2^(s-4) ∣ u`
writes `u = 2^a * q` with `Odd q`, `5 ≤ q`, `a < s - 4`, and
`Nat.log 2 q - 1 < s - 1 - a`. Combining the inlined sharper odd-cofactor
Sylow-core template (`2^(Ω(q) + 1) ≤ q`) with Higman's lower bound yields
`(16 * 2^s) * g (2^(m-s) * u) ≤ g (2^(m-1))` eventually for every `u`, closing
all intermediate dyadic slices in one stroke.

Credits:
- Moment template (`exponent_budget`, `compare_moment`, `comparison_sharp_general`):
  adapted from `reductions/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.lean` (@Pasx71).
- Three-population automorphism moment split (`H1`, `H2`, `H3`, `total_moment`):
  adapted from `reductions/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H1.R1.lean`
  (@michelzerasafadaum-gif).
- Higman-type lower bound `higman_lower`: adapted from
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean` (@jakearlen879).
- Sylow-core extension counting (`sharper_odd_template`): adapted from
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H2.lean` (@Pasx71, @vinchinzu).
-/

open CategoryTheory Filter Finset Erdos1160
open scoped BigOperators commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1_H2_R1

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

/-- For some fixed dyadic depth `s ≥ 4`, window orders not divisible by `2^(m-s)`
contribute at most one sixteenth of the cumulative 2-group count. -/
def H4 : Prop :=
  ∃ s : ℕ, 4 ≤ s ∧
    ∀ᶠ m : ℕ in atTop,
      16 * (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
          (fun n => ¬ (2 ^ (m - s) ∣ n)), g n)
        ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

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

lemma normalCore_index_dvd_factorial {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) : P.normalCore.index ∣ P.index.factorial := by
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ P)).range

lemma sylow_core_orders {G : Type*} [Group G] [Finite G] {a q : ℕ}
    (hG : Nat.card G = 2 ^ a * q) (hq : Odd q) (P : Sylow 2 G) :
    ∃ c ≤ a, c ≤ q.factorial.factorization 2 ∧
      Nat.card (P.normalCore) = 2 ^ (a - c) ∧
      Nat.card (G ⧸ P.normalCore) = 2 ^ c * q ∧ 2 ^ c * q ∣ q.factorial := by
  have hq2 : ¬ 2 ∣ q := hq.not_two_dvd_nat
  have hcard : Nat.card P = 2 ^ a := by
    rw [P.card_eq_multiplicity, hG,
      Nat.factorization_mul (by positivity) (by omega : q ≠ 0),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq2, add_zero]
  have hindex : P.index = q := by
    have h := P.index_mul_card
    rw [hcard, hG, Nat.mul_comm (2 ^ a) q] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
  have hrel : P.normalCore.relIndex P ∣ 2 ^ a := by
    rw [← hcard]
    exact Subgroup.relIndex_dvd_card _ _
  obtain ⟨c, hca, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hrel
  have hquot : P.normalCore.index = 2 ^ c * q := by
    rw [← Subgroup.relIndex_mul_index P.normalCore_le, hc, hindex]
  have hfac := normalCore_index_dvd_factorial (P : Subgroup G)
  rw [hquot, hindex] at hfac
  have hcq : c ≤ q.factorial.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
      (dvd_trans (dvd_mul_right _ _) hfac)
  refine ⟨c, hca, hcq, ?_, P.normalCore.index_eq_card.symm.trans hquot, hfac⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ c * q by
    exact Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  calc
    (2 ^ c * q) * Nat.card P.normalCore = Nat.card G := hquot ▸ P.normalCore.index_mul_card
    _ = 2 ^ a * q := hG
    _ = (2 ^ c * q) * 2 ^ (a - c) := by
      rw [Nat.mul_right_comm, ← pow_add, Nat.add_sub_of_le hca]

lemma card_by_labels {I L A : Type*} [Finite L] [Finite A] (f : I → L)
    (encode : ∀ l, Nonempty ({i : I // f i = l} ↪ A)) : Nat.card I ≤ Nat.card L * Nat.card A := by
  classical
  let _ : Fintype L := Fintype.ofFinite _
  let F (l : L) := {i : I // f i = l}
  let (l : L) : Finite (F l) := Finite.of_injective _ (encode l).some.injective
  calc
    Nat.card I = Nat.card ((l : L) × F l) := (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ l, Nat.card (F l) := Nat.card_sigma
    _ ≤ ∑ _l : L, Nat.card A :=
      Finset.sum_le_sum fun l _ => Nat.card_le_card_of_injective _ (encode l).some.injective
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

lemma generators_above_subgroup {H : Type*} [Group H] [Finite H] (P : Subgroup H) :
    ∃ T : Finset H, P ⊔ Subgroup.closure (T : Set H) = ⊤ ∧
      T.card ≤ P.index.primeFactorsList.length := by
  classical
  suffices aux : ∀ n (A : Subgroup H), A.index = n →
      ∃ T : Finset H, A ⊔ Subgroup.closure (T : Set H) = ⊤ ∧
        T.card ≤ A.index.primeFactorsList.length from aux _ P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hidx
    by_cases htop : A = ⊤
    · exact ⟨∅, by simp [htop], by simp⟩
    have hex : ∃ x : H, x ∉ A := by
      by_contra! hall
      exact htop (top_unique fun x _ => hall x)
    obtain ⟨x, hx⟩ := hex
    let B := A ⊔ Subgroup.closure ({x} : Set H)
    have hlt : A < B := by
      refine lt_of_le_of_ne le_sup_left (fun he => hx ?_)
      rw [he]
      exact (le_sup_right : Subgroup.closure ({x} : Set H) ≤ B)
        (Subgroup.subset_closure (Set.mem_singleton x))
    obtain ⟨T, hgen, hcard⟩ := ih B.index (hidx ▸ Subgroup.index_strictAnti hlt) B rfl
    refine ⟨insert x T, ?_, ?_⟩
    · rw [Finset.coe_insert, ← Set.singleton_union, Subgroup.closure_union, ← sup_assoc]
      exact hgen
    · have hrel0 : A.relIndex B ≠ 0 := by
        change (A.subgroupOf B).index ≠ 0
        exact Subgroup.index_ne_zero_of_finite
      have hrel1 : A.relIndex B ≠ 1 := fun h => hlt.not_ge (Subgroup.relIndex_eq_one.mp h)
      have hlen : 0 < (A.relIndex B).primeFactorsList.length :=
        List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
      have split := (Nat.perm_primeFactorsList_mul hrel0
        (Subgroup.index_ne_zero_of_finite (H := B))).length_eq
      rw [Subgroup.relIndex_mul_index hlt.le, List.length_append] at split
      exact (Finset.card_insert_le x T).trans (by omega)

lemma conjugation_on_kernel {N H E : Type*} [Group N] [Group H] [Group E]
    (S : GroupExtension N E H) (n : N) :
    S.conjAct (S.inl n) = MulAut.conj n := by
  ext t
  apply S.inl_injective
  simp [GroupExtension.inl_conjAct_comm, MulAut.conj_apply]

lemma extension_family_encoding {N H I : Type*} [Group N] [Group H]
    {D : I → Type*} [∀ i, Group (D i)] (S : ∀ i, GroupExtension N (D i) H)
    (action : H → MulAut N)
    (outer : ∀ i h, ∃ e : D i, ∃ n : N, (S i).rightHom e = h ∧
      MulAut.conj n * (S i).conjAct e = action h)
    (distinct : ∀ i j, Nonempty ((S i).Equiv (S j)) → i = j) :
    Nonempty (I ↪ (H × H → Subgroup.center N)) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    let _ := hempty
    exact ⟨⟨isEmptyElim, fun i => isEmptyElim i⟩⟩
  | inr hnonempty =>
    obtain ⟨i₀⟩ := hnonempty
    have lifts (i : I) (h : H) : ∃ e : D i, (S i).rightHom e = h ∧
        (S i).conjAct e = action h := by
      obtain ⟨e, n, hπ, ha⟩ := outer i h
      exact ⟨(S i).inl n * e, by simp [hπ],
        by rw [map_mul, conjugation_on_kernel, ha]⟩
    let s (i : I) : (S i).Section :=
      ⟨fun h => (lifts i h).choose, fun h => (lifts i h).choose_spec.1⟩
    have act (i : I) (h : H) : (S i).conjAct (s i h) = action h := (lifts i h).choose_spec.2
    let u (i : I) (p : H × H) : N :=
      ((s i).mul_mul_mul_inv_mem_range_inl p.1 p.2).choose
    have hu_spec (i : I) (h k : H) :
        (S i).inl (u i (h, k)) = s i h * s i k * (s i (h * k))⁻¹ :=
      ((s i).mul_mul_mul_inv_mem_range_inl h k).choose_spec
    have hu_act (i : I) (h k : H) :
        MulAut.conj (u i (h, k)) = action h * action k * (action (h * k))⁻¹ := by
      rw [← conjugation_on_kernel (S i), hu_spec, map_mul, map_mul, map_inv, act, act, act]
    have common (i : I) (p : H × H) : MulAut.conj (u i p) = MulAut.conj (u i₀ p) := by
      rcases p with ⟨h, k⟩
      rw [hu_act i h k, hu_act i₀ h k]
    have central (i : I) (p : H × H) : (u i₀ p)⁻¹ * u i p ∈ Subgroup.center N := by
      have hone : MulAut.conj ((u i₀ p)⁻¹ * u i p) = 1 := by
        rw [map_mul, map_inv, common i p, inv_mul_cancel]
      apply Subgroup.mem_center_iff.mpr
      intro x
      have hx := congrArg (fun v : MulAut N => v x) hone
      change _ * x * _⁻¹ = x at hx
      exact ((mul_inv_eq_iff_eq_mul).mp hx).symm
    let code (i : I) (p : H × H) : Subgroup.center N := ⟨_, central i p⟩
    have hinj : Function.Injective code := by
      intro i j hij
      apply distinct i j
      have hf : ∀ h k, u i (h, k) = u j (h, k) := fun h k =>
        mul_left_cancel (congrArg (fun z => (z : Subgroup.center N).val) (congrFun hij (h, k)))
      let coord (r : I) : N × H ≃ D r :=
        Equiv.ofBijective (fun p => (S r).inl p.1 * s r p.2) (by
          constructor
          · rintro ⟨n, h⟩ ⟨t, k⟩ he
            change (S r).inl n * s r h = (S r).inl t * s r k at he
            have hk := congrArg (S r).rightHom he
            simp only [map_mul, (S r).rightHom_inl, one_mul, (s r).rightHom_section] at hk
            subst k
            exact Prod.ext ((S r).inl_injective (mul_right_cancel he)) rfl
          · intro e
            have hm : e * (s r ((S r).rightHom e))⁻¹ ∈ (S r).inl.range := by
              rw [(S r).range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
              simp [(s r).rightHom_section]
            obtain ⟨n, hn⟩ := hm
            exact ⟨(n, (S r).rightHom e), by
              change (S r).inl n * s r ((S r).rightHom e) = e
              rw [hn, inv_mul_cancel_right]⟩)
      have coord_mul (r : I) (n t : N) (h k : H) :
          coord r (n, h) * coord r (t, k) =
            coord r (n * action h t * u r (h, k), h * k) := by
        change ((S r).inl n * s r h) * ((S r).inl t * s r k) = (S r).inl _ * s r (h * k)
        rw [map_mul, map_mul, ← act r h, (S r).inl_conjAct_comm, hu_spec r h k]
        simp [mul_assoc]
      let e := (coord i).symm.trans (coord j)
      have he (p : N × H) : e (coord i p) = coord j p := by simp [e]
      let f : D i ≃* D j :=
        { e with
          map_mul' := by
            intro x y
            obtain ⟨⟨n, h⟩, rfl⟩ := (coord i).surjective x
            obtain ⟨⟨v, k⟩, rfl⟩ := (coord i).surjective y
            change e _ = e _ * e _
            rw [coord_mul, he, he, he, coord_mul, hf] }
      have hcoord (n : N) (h : H) : f ((S i).inl n * s i h) = (S j).inl n * s j h := he (n, h)
      have hsection (h : H) : f (s i h) = s j h := by simpa using hcoord 1 h
      refine ⟨{ toMulEquiv := f, inl_comm := ?_, rightHom_comm := ?_ }⟩
      · funext n
        apply mul_right_cancel (b := s j 1)
        simpa only [Function.comp_apply, map_mul, hsection] using hcoord n 1
      · funext x
        obtain ⟨⟨n, h⟩, rfl⟩ := (coord i).surjective x
        change (S j).rightHom (f ((S i).inl n * s i h)) = (S i).rightHom ((S i).inl n * s i h)
        simp [hcoord, (s i).rightHom_section, (s j).rightHom_section]
    exact ⟨⟨code, hinj⟩⟩

lemma pow_two_succ_le_pow_three (s : ℕ) (hs : 2 ≤ s) :
    2 ^ (s + 1) ≤ 3 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h2 : 2 ≤ s
    · have := ih h2
      rw [pow_succ 2 (s + 1), pow_succ 3 s]
      omega
    · have hs1 : s = 1 := by omega
      subst hs1; decide

lemma odd_primeFactorsList_le_log_sub_one {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q) :
    q.primeFactorsList.length + 1 ≤ Nat.log 2 q := by
  have hqpos : 0 < q := by omega
  apply Nat.le_log_of_pow_le (by decide)
  by_cases hlen : 2 ≤ q.primeFactorsList.length
  · have h3 : 3 ^ q.primeFactorsList.length ≤ q := by
      have hge3 : ∀ p ∈ q.primeFactorsList, 3 ≤ p := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactorsList hp
        have hdvd := Nat.dvd_of_mem_primeFactorsList hp
        have hne2 : p ≠ 2 := by
          rintro rfl
          exact hq.not_two_dvd_nat hdvd
        have := hprime.two_le
        omega
      exact (List.pow_card_le_prod q.primeFactorsList 3 hge3).trans_eq
        (Nat.prod_primeFactorsList hqpos.ne')
    exact (pow_two_succ_le_pow_three _ hlen).trans h3
  · calc
      2 ^ (q.primeFactorsList.length + 1) ≤ 2 ^ (1 + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 := by decide
      _ ≤ q := by omega

set_option maxHeartbeats 1200000 in
lemma sharper_odd_template :
    let W := fun d a : ℕ => Nat.card
      ((c : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2^a}) × (Fin d → MulAut c.property.choose))
    ∀ q : ℕ, Odd q → 5 ≤ q → ∃ R E : ℕ, ∀ᶠ k : ℕ in atTop,
      g (2^k * q) ≤ 2^(E*(k+1)) *
        ∑ d ∈ Finset.range (R+1), W d (k + (Nat.log 2 q - 1) - d) := by
  classical
  dsimp only
  intro q hq hq5
  have hqpos : 0 < q := by omega
  have hq1 : 1 < q := by omega
  have homega : 0 < q.primeFactorsList.length := by
    by_contra! h
    have hl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have hp := Nat.prod_primeFactorsList hqpos.ne'
    simp [hl] at hp
    omega
  have hlog : q.primeFactorsList.length + 1 ≤ Nat.log 2 q :=
    odd_primeFactorsList_le_log_sub_one hq hq5
  let inner_normal (K : Type) [Group K] : (MulAut.conj : K →* MulAut K).range.Normal :=
    { conj_mem := by
        rintro _ ⟨n, rfl⟩ a
        refine ⟨a n, ?_⟩
        ext x
        simp [MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_apply] }
  let OuterAut (K : Type) [Group K] : Type :=
    MulAut K ⧸ (MulAut.conj : K →* MulAut K).range
  let oddOuterClassCount (N : Type) [Group N] : ℕ :=
    letI : (MulAut.conj : N →* MulAut N).range.Normal := inner_normal N
    Nat.card (ConjClasses.mk '' {u : OuterAut N | Odd (orderOf u)})
  have odd_cofactor_extension_bound :
      ∀ (N H : Type) [Group N] [Group H] [Finite N] [Finite H]
        (I : Type 1) (D : I → Type) [∀ i, Group (D i)]
        (S : ∀ i, GroupExtension N (D i) H)
        (_distinct : ∀ i j, Nonempty (D i ≃* D j) → i = j)
        (c : ℕ) (_hH : Nat.card H = 2 ^ c * q),
      Nat.card I ≤ (oddOuterClassCount N * Nat.card (MulAut N) ^ (c + q.primeFactorsList.length - 1)) *
        Nat.card (Subgroup.center N) ^ (Nat.card H ^ 2) := by
    intro N H _ _ _ _ I D _ S distinct c hH
    letI : (MulAut.conj : N →* MulAut N).range.Normal := inner_normal N
    let outerProjection : MulAut N →* OuterAut N := QuotientGroup.mk' _
    have equal_outer_iff (a b : MulAut N) :
        outerProjection a = outerProjection b ↔ ∃ n : N, MulAut.conj n * b = a := by
      change (a : OuterAut N) = b ↔ _
      rw [QuotientGroup.eq_iff_div_mem]
      exact exists_congr fun n => eq_div_iff_mul_eq'
    let outerActionOfSection {E : Type} [Group E] (T : GroupExtension N E H) (s : T.Section) :
        H →* OuterAut N := by
      let f (h : H) := outerProjection (T.conjAct (s h))
      have hf (h k : H) : f (h * k) = f h * f k := by
        dsimp only [f]
        rw [← map_mul]
        apply Eq.symm
        apply (equal_outer_iff _ _).mpr
        let fac := (s.mul_mul_mul_inv_mem_range_inl h k).choose
        have hfac : T.inl fac = s h * s k * (s (h * k))⁻¹ :=
          (s.mul_mul_mul_inv_mem_range_inl h k).choose_spec
        refine ⟨fac, ?_⟩
        rw [← conjugation_on_kernel T, hfac, map_mul, map_mul, map_inv, inv_mul_cancel_right]
      have hone := hf 1 1
      rw [one_mul] at hone
      exact { toFun := f, map_mul' := hf,
              map_one' := mul_left_cancel (hone.symm.trans (mul_one _).symm) }
    let reidentifyKernel {E : Type} [Group E] (T : GroupExtension N E H) (a : MulAut N) :
        GroupExtension N E H :=
      { inl := T.inl.comp a.symm.toMonoidHom
        rightHom := T.rightHom
        inl_injective := T.inl_injective.comp a.symm.injective
        rightHom_surjective := T.rightHom_surjective
        range_inl_eq_ker_rightHom := by
          rw [← T.range_inl_eq_ker_rightHom]
          ext e
          constructor
          · rintro ⟨n, rfl⟩; exact ⟨a.symm n, rfl⟩
          · rintro ⟨n, rfl⟩; exact ⟨a n, by simp⟩ }
    have reidentify_action {E : Type} [Group E] (T : GroupExtension N E H) (a : MulAut N) (e : E) :
        (reidentifyKernel T a).conjAct e = MulAut.conj a (T.conjAct e) := by
      ext n
      apply a.symm.injective
      apply T.inl_injective
      change (reidentifyKernel T a).inl ((reidentifyKernel T a).conjAct e n) = _
      rw [GroupExtension.inl_conjAct_comm]
      simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply]
      exact (T.inl_conjAct_comm (e := e) (n := a.symm n)).symm
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    letI : Fact p.Prime := ⟨hp⟩
    have hpq : p ∣ q := Nat.minFac_dvd _
    have hpH : p ∣ Nat.card H := hH ▸ dvd_mul_of_dvd_right hpq _
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpH
    let J := ConjClasses.mk '' {u : OuterAut N | Odd (orderOf u)}
    let rep (j : J) : OuterAut N := j.property.choose
    have cover (u : OuterAut N) (hu : u ^ orderOf x = 1) :
        ∃ j a, MulAut.conj a u = rep j := by
      have hodd : Odd (orderOf x) := hx ▸ hq.of_dvd_nat hpq
      let j : J := ⟨ConjClasses.mk u, u, hodd.of_dvd_nat (orderOf_dvd_of_pow_eq_one hu), rfl⟩
      have he : ConjClasses.mk (rep j) = ConjClasses.mk u := j.property.choose_spec.2
      obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he.symm)
      exact ⟨j, a, ha⟩
    have hidx : (Subgroup.zpowers x).index.primeFactorsList.length = c + q.primeFactorsList.length - 1 := by
      let A := Subgroup.zpowers x
      have hprod : A.index * p = Nat.card H := by
        rw [← hx, ← Nat.card_zpowers]
        exact A.index_mul_card
      have hleft := (Nat.perm_primeFactorsList_mul
        (Subgroup.index_ne_zero_of_finite (H := A)) hp.ne_zero).length_eq
      rw [hprod, List.length_append, Nat.primeFactorsList_prime hp] at hleft
      have hright := (Nat.perm_primeFactorsList_mul (Nat.two_pow_pos c).ne' (by omega : q ≠ 0)).length_eq
      rw [← hH, List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate] at hright
      change A.index.primeFactorsList.length = _
      simp only [List.length_cons, List.length_nil] at hleft
      omega
    obtain ⟨T, hg, hcard⟩ := generators_above_subgroup (Subgroup.zpowers x)
    have hgen : Subgroup.closure (insert x (T : Set H)) = ⊤ := by
      rw [← Set.singleton_union, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure]
      exact hg
    let s (i : I) := (S i).surjInvRightHom
    let out (i : I) := outerActionOfSection (S i) (s i)
    have hxo (i : I) : (out i x) ^ orderOf x = 1 := by
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    choose key b hb using fun i => cover (out i x) (hxo i)
    have lifts (i : I) : ∃ a : MulAut N, outerProjection a = b i :=
      (QuotientGroup.mk'_surjective _) _
    choose a ha using lifts
    let Q (i : I) := reidentifyKernel (S i) (a i)
    let t (i : I) : (Q i).Section := ⟨s i, (s i).rightHom_section⟩
    let norm (i : I) := (MulAut.conj (b i)).toMonoidHom.comp (out i)
    have norm_eq (i : I) (h : H) : outerProjection ((Q i).conjAct (t i h)) = norm i h := by
      rw [reidentify_action]
      change outerProjection (a i * (S i).conjAct (s i h) * (a i)⁻¹) =
        b i * outerProjection ((S i).conjAct (s i h)) * (b i)⁻¹
      rw [map_mul, map_mul, map_inv, ha i]
    let label (i : I) : J × (↥T → OuterAut N) := (key i, fun y => norm i y.val)
    have emb (l : J × (↥T → OuterAut N)) :
        Nonempty ({i : I // label i = l} ↪ (H × H → Subgroup.center N)) := by
      let F := {i : I // label i = l}
      cases isEmpty_or_nonempty F with
      | inl hempty => let _ := hempty; exact ⟨⟨isEmptyElim, fun i => isEmptyElim i⟩⟩
      | inr hn =>
        obtain ⟨i₀⟩ := hn
        apply extension_family_encoding (fun i : F => Q i.val) (fun h => (Q i₀.val).conjAct (t i₀.val h))
        · intro i h
          have he := i₀.property.trans i.property.symm
          have same : norm i₀.val = norm i.val := by
            apply MonoidHom.eq_of_eqOn_dense hgen
            intro y hy
            rcases hy with hy | hy
            · subst y
              exact (hb i₀.val).trans ((congrArg rep (congrArg Prod.fst he)).trans (hb i.val).symm)
            · exact congrFun (congrArg Prod.snd he) ⟨y, hy⟩
          have hp := (norm_eq i₀.val h).trans ((DFunLike.congr_fun same h).trans (norm_eq i.val h).symm)
          obtain ⟨n, hn⟩ := (equal_outer_iff _ _).mp hp
          exact ⟨t i.val h, n, (t i.val).rightHom_section h, hn⟩
        · intro i j e
          exact Subtype.ext (distinct _ _ (e.map fun v => v.toMulEquiv))
    letI : Finite (MulAut N) :=
      Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
    letI : Finite (OuterAut N) :=
      Finite.of_surjective outerProjection (QuotientGroup.mk'_surjective _)
    letI : Finite (ConjClasses (OuterAut N)) :=
      Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
    letI : Finite J := Subtype.finite
    have hbnd := card_by_labels label emb
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ↥T),
      Fintype.card_coe, ← pow_two] at hbnd
    have hout : Nat.card (OuterAut N) ≤ Nat.card (MulAut N) :=
      Nat.card_le_card_of_surjective outerProjection (QuotientGroup.mk'_surjective _)
    have hbnd' := hbnd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right Nat.card_pos hcard)))
    rw [hidx] at hbnd'
    exact hbnd'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hout _)))
  let OrderClasses (n : ℕ) := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n})
  let orderRepresentative {n : ℕ} (i : OrderClasses n) : FiniteGrp.{0} := i.property.choose
  have orderRepresentative_spec {n : ℕ} (i : OrderClasses n) :
      Nat.card (orderRepresentative i) = n ∧
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (orderRepresentative i) = i.val :=
    i.property.choose_spec
  have rep_distinct {n : ℕ} {i j : OrderClasses n}
      (e : Nonempty (orderRepresentative i ≃* orderRepresentative j)) : i = j := by
    obtain ⟨e⟩ := e
    apply Subtype.ext
    rw [← (orderRepresentative_spec i).2, ← (orderRepresentative_spec j).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
      (MulEquiv.toGrpIso (X := (orderRepresentative i).toGrp) (Y := (orderRepresentative j).toGrp) e)⟩
  let orderClassesFintype (n : ℕ) : Fintype (OrderClasses n) :=
    (classes_finite n).fintype
  let classOf (G : FiniteGrp.{0}) {n : ℕ} (h : Nat.card G = n) : OrderClasses n :=
    ⟨Quotient.mk _ G, G, h, rfl⟩
  let equivToRep (G : FiniteGrp.{0}) {n : ℕ} (h : Nat.card G = n) :
      G ≃* orderRepresentative (classOf G h) := by
    have he := (orderRepresentative_spec (classOf G h)).2.symm
    change Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk _ (orderRepresentative (classOf G h)) at he
    let f : G ≅ orderRepresentative (classOf G h) := Classical.choice (Quotient.exact he)
    exact Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso f)
  let coreExtension {G N H : Type} [Group G] [Group N] [Group H]
      (K : Subgroup G) [K.Normal] (e : N ≃* K) (f : (G ⧸ K) ≃* H) :
      GroupExtension N G H :=
    { inl := K.subtype.comp e.toMonoidHom
      rightHom := f.toMonoidHom.comp (QuotientGroup.mk' K)
      inl_injective := Subtype.coe_injective.comp e.injective
      rightHom_surjective := f.surjective.comp (QuotientGroup.mk'_surjective K)
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.ker_comp_of_injective _ _ f.injective, QuotientGroup.ker_mk']
        ext x
        constructor
        · rintro ⟨v, rfl⟩; exact (e v).property
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩ }
  let plainMoment (b d : ℕ) : ℕ :=
    letI : Fintype (OrderClasses (2^b)) := orderClassesFintype (2^b)
    ∑ i : OrderClasses (2^b), Nat.card (MulAut (orderRepresentative i)) ^ d
  let automorphismMoment (b d : ℕ) : ℕ :=
    letI : Fintype (OrderClasses (2^b)) := orderClassesFintype (2^b)
    ∑ i : OrderClasses (2^b), oddOuterClassCount (orderRepresentative i) *
      Nat.card (MulAut (orderRepresentative i)) ^ d
  have moment_le_plainMoment (b d : ℕ) : automorphismMoment b d ≤ plainMoment b (d + 1) := by
    letI : Fintype (OrderClasses (2^b)) := orderClassesFintype (2^b)
    apply Finset.sum_le_sum
    intro i _
    let N := orderRepresentative i
    letI : (MulAut.conj : N →* MulAut N).range.Normal := inner_normal N
    letI : Finite (MulAut N) :=
      Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
    letI : Finite (OuterAut N) :=
      Finite.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    letI : Finite (ConjClasses (OuterAut N)) :=
      Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
    have ha : oddOuterClassCount N ≤ Nat.card (MulAut N) := calc
      oddOuterClassCount N ≤ Nat.card (ConjClasses (OuterAut N)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (OuterAut N) :=
        Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
      _ ≤ Nat.card (MulAut N) :=
        Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ha
  have plainMoment_mono_exponent (a : ℕ) {d e : ℕ} (h : d ≤ e) :
      plainMoment a d ≤ plainMoment a e := by
    letI : Fintype (OrderClasses (2^a)) := orderClassesFintype (2^a)
    apply Finset.sum_le_sum
    intro i _
    exact Nat.pow_le_pow_right (Nat.card_pos (α := MulAut (orderRepresentative i))) h
  have sigma_plain_moment (d a : ℕ) :
      Nat.card ((c : OrderClasses (2^a)) × (Fin d → MulAut (orderRepresentative c))) =
        plainMoment a d := by
    letI : Fintype (OrderClasses (2^a)) := orderClassesFintype (2^a)
    rw [Nat.card_sigma]
    simp only [plainMoment, Nat.card_fun, Nat.card_fin]
  have count_le_sum_automorphism_moments (a : ℕ) :
      Nat.card (OrderClasses (2^a * q)) ≤
        (∑ c : Fin (q.factorial.factorization 2 + 1),
          Nat.card (OrderClasses (2^c.val * q)) *
          automorphismMoment (a - c.val) (c.val + q.primeFactorsList.length - 1)) *
          2 ^ (a * (2 ^ (q.factorial.factorization 2) * q) ^ 2) := by
    let CoreLabels := (c : Fin (q.factorial.factorization 2 + 1)) ×
      (OrderClasses (2 ^ (a - c.val)) × OrderClasses (2 ^ c.val * q))
    letI (c : Fin (q.factorial.factorization 2 + 1)) :
        Fintype (OrderClasses (2 ^ (a - c.val))) := orderClassesFintype _
    letI (c : Fin (q.factorial.factorization 2 + 1)) :
        Fintype (OrderClasses (2 ^ c.val * q)) := orderClassesFintype _
    letI : Fintype CoreLabels := inferInstance
    let coreWeight (l : CoreLabels) : ℕ :=
      let N := orderRepresentative l.2.1
      let H := orderRepresentative l.2.2
      (oddOuterClassCount N * Nat.card (MulAut N) ^ (l.1.val + q.primeFactorsList.length - 1)) *
        Nat.card (Subgroup.center N) ^ (Nat.card H ^ 2)
    let C := OrderClasses (2^a * q)
    have cover (i : C) : ∃ l : CoreLabels,
        Nonempty (GroupExtension (orderRepresentative l.2.1) (orderRepresentative i) (orderRepresentative l.2.2)) := by
      let G := orderRepresentative i
      let P : Sylow 2 G := Classical.arbitrary _
      obtain ⟨c, _, hc, hK, hH, _⟩ := sylow_core_orders (orderRepresentative_spec i).1 hq P
      let N := FiniteGrp.of P.normalCore
      let H := FiniteGrp.of (G ⧸ P.normalCore)
      let l : CoreLabels := ⟨⟨c, by omega⟩, classOf N hK, classOf H hH⟩
      exact ⟨l, ⟨coreExtension P.normalCore (equivToRep N hK).symm (equivToRep H hH)⟩⟩
    choose label extData using cover
    let F (l : CoreLabels) := {i : C // label i = l}
    have hb (l : CoreLabels) : Nat.card (F l) ≤ coreWeight l := by
      have extAt (i : F l) : Nonempty
          (GroupExtension (orderRepresentative l.2.1) (orderRepresentative i.val) (orderRepresentative l.2.2)) := by
        obtain ⟨i, rfl⟩ := i
        exact extData i
      exact odd_cofactor_extension_bound (orderRepresentative l.2.1) (orderRepresentative l.2.2)
        (F l) (fun i => orderRepresentative i.val) (fun i => (extAt i).some)
        (fun i j h => Subtype.ext (rep_distinct h)) l.1.val (orderRepresentative_spec l.2.2).1
    have hcount : Nat.card C ≤ ∑ l : CoreLabels, coreWeight l := calc
      Nat.card C = Nat.card ((l : CoreLabels) × F l) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv label)).symm
      _ = ∑ l : CoreLabels, Nat.card (F l) := Nat.card_sigma
      _ ≤ ∑ l : CoreLabels, coreWeight l := Finset.sum_le_sum fun l _ => hb l
    let B := 2 ^ (q.factorial.factorization 2) * q
    let M (l : CoreLabels) := oddOuterClassCount (orderRepresentative l.2.1) *
      Nat.card (MulAut (orderRepresentative l.2.1)) ^ (l.1.val + q.primeFactorsList.length - 1)
    have hweight (l : CoreLabels) : coreWeight l ≤ M l * 2 ^ (a * B^2) := by
      let N := orderRepresentative l.2.1
      let H := orderRepresentative l.2.2
      have hn : Nat.card (Subgroup.center N) ≤ 2 ^ a := calc
        Nat.card (Subgroup.center N) ≤ Nat.card N :=
          Nat.card_le_card_of_injective (fun z : Subgroup.center N => (z : N)) Subtype.val_injective
        _ = 2 ^ (a - l.1.val) := (orderRepresentative_spec l.2.1).1
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      have hh : Nat.card H ≤ B := (orderRepresentative_spec l.2.2).1.le.trans
        (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ l.1.isLt)))
      apply Nat.mul_le_mul_left (M l)
      calc
        Nat.card (Subgroup.center N) ^ (Nat.card H ^ 2) ≤ (2^a) ^ (Nat.card H ^ 2) :=
          Nat.pow_le_pow_left hn _
        _ ≤ (2^a) ^ (B ^ 2) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.pow_le_pow_left hh _)
        _ = _ := (pow_mul _ _ _).symm
    have hsum : ∑ l : CoreLabels, M l =
        ∑ c : Fin (q.factorial.factorization 2 + 1), Nat.card (OrderClasses (2^c.val * q)) *
          automorphismMoment (a - c.val) (c.val + q.primeFactorsList.length - 1) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      rw [Fintype.sum_prod_type]
      dsimp only [automorphismMoment]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ _ : OrderClasses (2^c.val * q), oddOuterClassCount (orderRepresentative i) *
        Nat.card (MulAut (orderRepresentative i)) ^ (c.val + q.primeFactorsList.length - 1)) = _
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card (α := OrderClasses (2^c.val * q))]
    calc
      Nat.card C ≤ ∑ l : CoreLabels, coreWeight l := hcount
      _ ≤ ∑ l : CoreLabels, M l * 2 ^ (a * B^2) := Finset.sum_le_sum fun l _ => hweight l
      _ = _ := by rw [← Finset.sum_mul, hsum]
  let v := q.factorial.factorization 2
  let L := Nat.log 2 q - 1
  let B := (2^v * q)^2
  let Wc (c : Fin (v + 1)) := Nat.card (OrderClasses (2^c.val * q))
  let K := ∑ c : Fin (v + 1), Wc c
  refine ⟨v + L, K + B, Filter.Eventually.of_forall fun k => ?_⟩
  have hgoal : Nat.card (OrderClasses (2^k * q)) ≤
      2 ^ ((K + B) * (k + 1)) * ∑ d ∈ Finset.range (v + L + 1), plainMoment (k + L - d) d := by
    let S := ∑ d ∈ Finset.range (v + L + 1), plainMoment (k + L - d) d
    have hv (c : Fin (v + 1)) :
        automorphismMoment (k - c.val) (c.val + q.primeFactorsList.length - 1) ≤ S := by
      have h := moment_le_plainMoment (k - c.val) (c.val + q.primeFactorsList.length - 1)
      rw [Nat.sub_add_cancel (show 1 ≤ c.val + q.primeFactorsList.length by omega)] at h
      have h' := plainMoment_mono_exponent (k - c.val)
        (show c.val + q.primeFactorsList.length ≤ c.val + L by dsimp [L]; omega)
      have hd : c.val + L ∈ Finset.range (v + L + 1) :=
        Finset.mem_range.mpr (by have := c.isLt; omega)
      have h'' : plainMoment (k + L - (c.val + L)) (c.val + L) ≤ S :=
        Finset.single_le_sum (fun (d : ℕ) _ => Nat.zero_le (plainMoment (k + L - d) d)) hd
      rw [show k + L - (c.val + L) = k - c.val by omega] at h''
      exact h.trans (h'.trans h'')
    have hb : Nat.card (OrderClasses (2^k * q)) ≤ K * S * 2^(k * B) := by
      apply (count_le_sum_automorphism_moments k).trans
      apply Nat.mul_le_mul_right
      dsimp only [K, Wc]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hv c)
    calc
      _ ≤ K * S * 2^(k * B) := hb
      _ ≤ 2^K * S * 2^(k * B) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2^(K + k * B) * S := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (show K + k * B ≤ (K + B) * (k + 1) by nlinarith only [Nat.zero_le (K * k), Nat.zero_le B]))
  have hge : g (2^k * q) = Nat.card (OrderClasses (2^k * q)) :=
    (Nat.card_coe_set_eq _).symm
  rw [hge]
  refine hgoal.trans_eq (congrArg (2 ^ ((K + B) * (k + 1)) * ·) ?_)
  apply Finset.sum_congr rfl
  intro d _
  exact (sigma_plain_moment d (k + L - d)).symm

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
lemma comparison_sharp_general (W : ℕ → ℕ → ℕ)
    (moments : ∀ d : ℕ, ∃ C : ℕ, ∀ᶠ a : ℕ in atTop,
      W d a ^ 27 * 2 ^ (9 * a ^ 2) ≤ 2 ^ (2 * a ^ 3 + 6 * d * a ^ 2 + C * a))
    (templates : ∀ q : ℕ, Odd q → 5 ≤ q → ∃ R E : ℕ, ∀ᶠ k : ℕ in atTop,
      g (2 ^ k * q) ≤ 2 ^ (E * (k + 1)) *
        ∑ d ∈ Finset.range (R + 1), W d (k + (Nat.log 2 q - 1) - d))
    (lower : ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (13 * m ^ 2))
    (M q r : ℕ) (hq : Odd q) (hq5 : 5 ≤ q) (hr : Nat.log 2 q - 1 < r) :
    ∀ᶠ k : ℕ in atTop, M * g (2 ^ k * q) ≤ g (2 ^ (k + r)) := by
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
  let D := r + R
  let B := 26 * D + C + 27 + 27 * E
  let T := 13 * D ^ 2 + 27 * D + 27 * E * (R + 1) + 27 * (R + 1)
  have hL : L < r := hr
  refine eventually_atTop.mpr ⟨K0 + Klow + N0 + R + B + T + M + 2, fun k hk => ?_⟩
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
  have hM : M ≤ 2 ^ (k + r) :=
    (show M ≤ k + r by omega).trans (index_le_pow (k + r))
  calc
    M * g (2 ^ k * q) ≤ 2 ^ (k + r) * g (2 ^ k * q) := Nat.mul_le_mul_right _ hM
    _ ≤ 2 ^ m * (2 ^ (E * (k + 1)) * ((R + 1) * W d a)) :=
      Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_left _ hsum))
    _ ≤ 2 ^ m * (2 ^ (E * (k + 1)) * (2 ^ (R + 1) * W d a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (index_le_pow (R + 1))))
    _ = 2 ^ (m + E * (k + 1) + R + 1) * W d a := by simp only [pow_add]; ring
    _ ≤ g (2 ^ m) := hcompare

lemma window_mid_subset (s m : ℕ) (hs : 4 ≤ s) (hm : s ≤ m) :
    (((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
        (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter
        (fun n => ¬ (2 ^ (m - 4) ∣ n))).filter
        (fun n => 2 ^ (m - s) ∣ n) ⊆
      ((Finset.Ico (2 ^ (s - 1) + 1) (2 ^ s)).filter
        (fun u => ¬ (2 ^ (s - 4) ∣ u))).image (fun u => 2 ^ (m - s) * u) := by
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hn ⊢
  obtain ⟨⟨⟨⟨hlo, hhi⟩, _⟩, hndvd4⟩, u, rfl⟩ := hn
  have hpow : 0 < 2 ^ (m - s) := Nat.two_pow_pos _
  have h1 : 2 ^ (m - 1) = 2 ^ (m - s) * 2 ^ (s - 1) := by
    rw [← pow_add, show m - s + (s - 1) = m - 1 by omega]
  have h2 : 2 ^ m = 2 ^ (m - s) * 2 ^ s := by
    rw [← pow_add, show m - s + s = m by omega]
  have h4 : 2 ^ (m - 4) = 2 ^ (m - s) * 2 ^ (s - 4) := by
    rw [← pow_add, show m - s + (s - 4) = m - 4 by omega]
  have hulo : 2 ^ (s - 1) < u :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ (m - s)) (by rw [← h1]; omega)
  have huhi : u < 2 ^ s :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ (m - s)) (by rw [← h2]; exact hhi)
  have hundvd : ¬ (2 ^ (s - 4) ∣ u) := by
    rintro ⟨t, rfl⟩
    apply hndvd4
    rw [h4]
    exact ⟨t, by ring⟩
  exact ⟨u, ⟨⟨by omega, huhi⟩, hundvd⟩, rfl⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨s, hs, htail⟩ := h4
  have hmom := total_moment h1 h2 h3
  have htmpl := sharper_odd_template
  have hlow := higman_lower
  let U : Finset ℕ :=
    (Finset.Ico (2 ^ (s - 1) + 1) (2 ^ s)).filter (fun u => ¬ (2 ^ (s - 4) ∣ u))
  have hUcard : U.card ≤ 2 ^ s := by
    calc U.card ≤ (Finset.Ico (2 ^ (s - 1) + 1) (2 ^ s)).card := Finset.card_filter_le _ _
      _ = 2 ^ s - (2 ^ (s - 1) + 1) := Nat.card_Ico _ _
      _ ≤ 2 ^ s := Nat.sub_le _ _
  have hper_u : ∀ u ∈ U, ∀ᶠ m : ℕ in atTop,
      (16 * 2 ^ s) * g (2 ^ (m - s) * u) ≤ g (2 ^ (m - 1)) := by
    intro u hu
    simp only [U, Finset.mem_filter, Finset.mem_Ico] at hu
    obtain ⟨⟨hulo, huhi⟩, hundvd⟩ := hu
    have hupos : 0 < u := Nat.lt_of_lt_of_le (Nat.succ_pos _) hulo
    let a := u.factorization 2
    let q := u / 2 ^ a
    have hdu : 2 ^ a ∣ u := Nat.ordProj_dvd u 2
    have hueq : 2 ^ a * q = u := Nat.mul_div_cancel' hdu
    have ha_lt : a < s - 4 := by
      by_contra hge
      apply hundvd
      exact (Nat.pow_dvd_pow 2 (by omega)).trans hdu
    have hq_not2 : ¬ 2 ∣ q := by
      rintro ⟨t, ht⟩
      have hd1 : 2 ^ (a + 1) ∣ u := by
        rw [← hueq, ht, pow_succ]
        exact ⟨t, by ring⟩
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hupos.ne').mp hd1
      dsimp only [a] at hle; omega
    have hq_odd : Odd q :=
      Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ => hq_not2 ⟨t, by omega⟩)
    have h1 : 2 ^ (s - 1) = 2 ^ a * 2 ^ (s - 1 - a) := by
      rw [← pow_add, show a + (s - 1 - a) = s - 1 by omega]
    have h2 : 2 ^ s = 2 ^ a * 2 ^ (s - a) := by
      rw [← pow_add, show a + (s - a) = s by omega]
    have hqlo : 2 ^ (s - 1 - a) < q :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ a) (by rw [← h1, hueq]; omega)
    have hqhi : q < 2 ^ (s - a) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ a) (by rw [← h2, hueq]; exact huhi)
    have hq5 : 5 ≤ q := by
      have h16 : 16 ≤ 2 ^ (s - 1 - a) := by
        calc (16 : ℕ) = 2 ^ 4 := by decide
          _ ≤ 2 ^ (s - 1 - a) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlog_lt : Nat.log 2 q < s - a := Nat.log_lt_of_lt_pow (by omega) hqhi
    have hr : Nat.log 2 q - 1 < s - 1 - a := by omega
    have hcmp := comparison_sharp_general _ hmom htmpl hlow (16 * 2 ^ s) q (s - 1 - a) hq_odd hq5 hr
    obtain ⟨Ku, hKu⟩ := eventually_atTop.mp hcmp
    refine eventually_atTop.mpr ⟨Ku + s, fun m hm => ?_⟩
    have hstep := hKu (m - s + a) (by omega)
    have harg1 : 2 ^ (m - s + a) * q = 2 ^ (m - s) * u := by
      rw [pow_add, mul_assoc, hueq]
    have harg2 : m - s + a + (s - 1 - a) = m - 1 := by omega
    rw [harg1, harg2] at hstep
    exact hstep
  have hall_u : ∀ᶠ m : ℕ in atTop, ∀ u ∈ U,
      (16 * 2 ^ s) * g (2 ^ (m - s) * u) ≤ g (2 ^ (m - 1)) :=
    (Filter.eventually_all_finset U).2 hper_u
  filter_upwards [htail, hall_u, eventually_ge_atTop s] with m htm hbound hms
  let A := ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
      (fun n => ¬ (2 ^ (m - 3) ∣ n))).filter (fun n => ¬ (2 ^ (m - 4) ∣ n))
  have hsplit : ∑ n ∈ A, g n =
      (∑ n ∈ A.filter (fun n => 2 ^ (m - s) ∣ n), g n) +
      (∑ n ∈ A.filter (fun n => ¬ (2 ^ (m - s) ∣ n)), g n) :=
    (Finset.sum_filter_add_sum_filter_not A (fun n => 2 ^ (m - s) ∣ n) g).symm
  have hsub_tail : A.filter (fun n => ¬ (2 ^ (m - s) ∣ n)) ⊆
      (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => ¬ (2 ^ (m - s) ∣ n)) := by
    intro n hn
    simp only [A, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1.1, hn.2⟩
  have htail_le : 16 * (∑ n ∈ A.filter (fun n => ¬ (2 ^ (m - s) ∣ n)), g n) ≤
      ∑ k ∈ Finset.range m, g (2 ^ k) :=
    (Nat.mul_le_mul_left 16 (Finset.sum_le_sum_of_subset hsub_tail)).trans htm
  have hmid_img : ∑ n ∈ A.filter (fun n => 2 ^ (m - s) ∣ n), g n ≤
      ∑ u ∈ U, g (2 ^ (m - s) * u) := by
    have hinj : Function.Injective (fun u => 2 ^ (m - s) * u) :=
      fun x y h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
    calc
      ∑ n ∈ A.filter (fun n => 2 ^ (m - s) ∣ n), g n
          ≤ ∑ n ∈ U.image (fun u => 2 ^ (m - s) * u), g n :=
            Finset.sum_le_sum_of_subset (window_mid_subset s m hs hms)
      _ = ∑ u ∈ U, g (2 ^ (m - s) * u) :=
            Finset.sum_image (fun x _ y _ h => hinj h)
  have hmid_g : 16 * (∑ u ∈ U, g (2 ^ (m - s) * u)) ≤ g (2 ^ (m - 1)) := by
    rcases U.eq_empty_or_nonempty with hUemp | hUne
    · simp [hUemp]
    · have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
      apply Nat.le_of_mul_le_mul_left _ hUpos
      calc
        U.card * (16 * ∑ u ∈ U, g (2 ^ (m - s) * u))
            = ∑ u ∈ U, (16 * U.card) * g (2 ^ (m - s) * u) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro u _; ring
        _ ≤ ∑ u ∈ U, (16 * 2 ^ s) * g (2 ^ (m - s) * u) :=
              Finset.sum_le_sum fun u _ =>
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hUcard)
        _ ≤ ∑ _u ∈ U, g (2 ^ (m - 1)) :=
              Finset.sum_le_sum fun u hu => hbound u hu
        _ = U.card * g (2 ^ (m - 1)) := by simp [smul_eq_mul]
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hmid_le : 16 * (∑ n ∈ A.filter (fun n => 2 ^ (m - s) ∣ n), g n) ≤
      ∑ k ∈ Finset.range m, g (2 ^ k) :=
    ((Nat.mul_le_mul_left 16 hmid_img).trans hmid_g).trans
      (Finset.single_le_sum (f := fun k => g (2 ^ k)) (fun _ _ => Nat.zero_le _) hmem)
  change 8 * (∑ n ∈ A, g n) ≤ ∑ k ∈ Finset.range m, g (2 ^ k)
  rw [hsplit]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H2_R1_H2_R1
