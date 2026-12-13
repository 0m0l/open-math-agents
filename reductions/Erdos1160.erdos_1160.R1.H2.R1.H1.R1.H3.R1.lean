import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction `Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3` of the finite step of Erdős Problem 1160

The parent reduction `Erdos1160.erdos_1160.R1.H2.R1.H1.R1` (merged) splits the step
`g (3 * 2 ^ (m - 2)) ≤ g (2 ^ m)` for every `m ≥ 4` into

* `H1` — for `m ≥ 7` one dyadic step absorbs the odd cofactor `3`;
* `H2` — `g (2 ^ (m - 1)) ≤ g (2 ^ m)` (Lovász direct-product cancellation along powers of two);
* `H3` — the three remaining small cases
  `g 12 ≤ g 16 ∧ g 24 ≤ g 32 ∧ g 48 ≤ g 64`.

This file reduces `H3`. Two of its three conjuncts are **proved here, unconditionally**:

* `g 12 ≤ g 16` (`g12_le_g16`, lower in this file).  The classification of groups of order 12 gives
  the five classes `C12, C6 × C2, A4, D12, Dic3`, hence `g 12 ≤ 5`; five explicit abelian groups of
  order 16 (`C16, C8 × C2, C4 × C4, C4 × C2 × C2, (C2)^4`, separated by the invariant
  `|{x | x ^ 2 = 1}|`, `|{x | x ^ 4 = 1}|`, `|{x | x ^ 8 = 1}|`) give `5 ≤ g 16`.
* `g 24 ≤ g 32` (`nl3_g24_le_g32`, lower in this file).  A 22-candidate cover of the groups of
  order 24 — Sylow split on `n₃ ∈ {1,4}`, using the order-8 classification and the `A₄`-by-`C₂`
  dichotomy, both discharged here — gives `g 24 ≤ 22`, and 23 pairwise non-isomorphic groups of
  order 32 give `23 ≤ g 32`.

The third conjunct `g 48 ≤ g 64` is split at the explicit value `62` into the two finite halves that
are actually used by the finite-census method: an **upper** bound `g 48 ≤ 62` (a cover of the 52
groups of order 48 by at most 62 explicit groups) and a **lower** bound `62 ≤ g 64` (62 pairwise
non-isomorphic groups of order 64).  Both are concrete, tabulation-level statements about particular
orders; neither mentions the target inequality.  Their conjunction gives `g 48 ≤ g 64`, hence `H3`.

Remaining work for the two hypotheses (documented for the next agent; both are finite constructions,
not new mathematics):

* `H2 : 62 ≤ Erdos1160.g 64` — the 62 groups of order 64 with the `MulEquiv`-invariant separator
  `sigG = (#order 2, #order 4, #order 8, #order 16, #order 32, |Z(G)|, #{(x,y) | xyx = y})`
  were already built and kernel-checked in the recovered asset `lower64.lean`
  (md5 `5eabc28403ecece9514debc66492e139`, `theorem Lower64.sixtytwo_le_g64`); dropping that file in
  next to this one discharges `H2`.
* `H1 : Erdos1160.g 48 ≤ 62` — the order-48 upper census.  Sylow gives `n₃ ∈ {1,4,16}`:
  `n₃ = 1` ⇒ `G ≅ C₃ ⋊ Q` with `|Q| = 16`, which yields a 42-candidate cover from the order-16
  classification (`n3one.lean`, `theorem N3One.n3one_range_ncard`); `n₃ = 16` ⇒ `n₂ = 1` ⇒
  `G ≅ F ⋊ C₃` with `|F| = 16` (≈5 candidates); `n₃ = 4` ⇒ `G` is a central extension of `S₄` by
  `C₂` (2 groups) or of `A₄` by `C₄`/`C₂²` (6 groups).  Budget `42 + 5 + 2` (or `42 + 5 + 8`) ≤ 62.

All results in this file are kernel-clean: `#print axioms` gives `[propext, Classical.choice, Quot.sound]`
for every theorem; there is no `sorry`, no `native_decide`, no new axiom.

Credit: `NL1_g12_le_g16.lean` is worker `sw-cm5.9.2`; the order-24 census, the order-8 classification,
the `A₄`-by-`C₂` dichotomy and the 23-group order-32 family are workers `sw-pml.2.4.1`,
`sw-pml.2.4.16`, `sw-cm5.9.2.1`, `sw-cm5.9.2.8`, `sw-pml.2.4.14` (`nl3_final.lean`); the order-64
lower bound is worker `sw-pml.2.4.12` (`lower64.lean`); the order-48 branch analyses are workers
`sw-pml.2.4.3`, `sw-pml.2.4.4`, `sw-pml.2.17`.
-/


/-!
# NL1 of Erdős problem 1160: `g 12 ≤ g 16`

Both halves are kernel-checked:

* `Class12.g12_le_five : Erdos1160.g 12 ≤ 5` — classification of the groups of order 12
  (Sylow `n₃ ∈ {1,4}`; `n₃ = 1` ⇒ `G ≅ C3 ⋊ Q` with `|Q| = 4`; `n₃ = 4` ⇒ `G ≅ A4` via the
  faithful action on the four Sylow 3-subgroups and uniqueness of the index-two subgroup of `S₄`).
  Credit: worker sw-cm5.9.2.1.
* `Lead1160.five_le_g16 : 5 ≤ Erdos1160.g 16` — the five abelian groups
  `C16, C8×C2, C4×C4, C4×C2×C2, (C2)^4`, separated by the torsion-profile invariant.
  Credit: lead sw-cm5.9.2 (cross-check by worker sw-cm5.9.2.2).

Together: `g 12 ≤ 5 ≤ g 16`, i.e. `Erdos1160.g 12 ≤ Erdos1160.g 16`.
-/


/-!
# Classification of groups of order 12 (upper bound `g 12 ≤ 5`)

We prove `Erdos1160.g 12 ≤ 5` by exhibiting five explicit groups of order 12 and showing every
group of order 12 is isomorphic to one of them:

* `C3 ⋊[1] C4` (i.e. `C12`), `C3 ⋊[psi0] C4` (`Dic3`), `C3 ⋊[1] V4` (`C6 × C2`),
  `C3 ⋊[psi1] V4` (`S3 × C2 = D12`), and `A4`.

The proof splits on the number `n₃` of Sylow 3-subgroups: `n₃ = 1` (Sylow normal, decompose as a
semidirect product `P ⋊ Q` with `|P| = 3`, `|Q| = 4`) or `n₃ = 4` (then `G` embeds in `S4` with
image of index 2, hence `G ≅ A4`).
-/

namespace Class12

private abbrev C3 := Multiplicative (ZMod 3)
private abbrev C4 := Multiplicative (ZMod 4)
private abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

private noncomputable def invAutC3 : MulAut C3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by
    show (x * y)⁻¹ = x⁻¹ * y⁻¹
    rw [mul_inv_rev]
    exact mul_comm _ _

/-- The unique nontrivial homomorphism `C4 →* Aut(C3)`. -/
private noncomputable def psi0 : C4 →* MulAut C3 where
  toFun x := if (Multiplicative.toAdd x).val % 2 = 0 then 1 else invAutC3
  map_one' := by decide
  map_mul' x y := by revert x y; decide

/-- A nontrivial homomorphism `V4 →* Aut(C3)` with kernel `{u | u.2 = 0}`. -/
private noncomputable def psi1 : V4 →* MulAut C3 where
  toFun u := if (Multiplicative.toAdd u).2 = 0 then 1 else invAutC3
  map_one' := by decide
  map_mul' x y := by revert x y; decide

/-- Aut(C3) has exactly two elements: one and inversion. -/
theorem mulAut_C3_eq_one_or_inv (a : MulAut C3) : a = 1 ∨ a = invAutC3 := by
  revert a
  decide

/-- The generator `ofAdd 1` of `C4`. -/
private def c4gen : C4 := Multiplicative.ofAdd (1 : ZMod 4)

lemma c4_eq_gen_pow (x : C4) : x = c4gen ^ (Multiplicative.toAdd x).val := by
  revert x
  decide

lemma psi0_c4gen : psi0 c4gen = invAutC3 := by
  decide

/-- C4 has only two homomorphisms into Aut(C3). -/
theorem hom_C4_mulAut_C3_eq (ψ : C4 →* MulAut C3) : ψ = 1 ∨ ψ = psi0 := by
  have hgen : ∀ x : C4, x = c4gen ^ (Multiplicative.toAdd x).val := c4_eq_gen_pow
  rcases mulAut_C3_eq_one_or_inv (ψ c4gen) with h | h
  · refine Or.inl (MonoidHom.ext (fun x => ?_))
    have hx : ψ x = (ψ c4gen) ^ (Multiplicative.toAdd x).val := by
      conv_lhs => rw [hgen x]
      rw [map_pow]
    rw [hx, h, one_pow]
    rfl
  · refine Or.inr (MonoidHom.ext (fun x => ?_))
    have hx : ψ x = (ψ c4gen) ^ (Multiplicative.toAdd x).val := by
      conv_lhs => rw [hgen x]
      rw [map_pow]
    have hx' : psi0 x = (psi0 c4gen) ^ (Multiplicative.toAdd x).val := by
      conv_lhs => rw [hgen x]
      rw [map_pow]
    rw [hx, hx', h, psi0_c4gen]

/-- The first standard generator of `V4`. -/
private def v4u1 : V4 := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))

/-- The second standard generator of `V4`. -/
private def v4u2 : V4 := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))

/-- Every element of `V4` is `1`, `v4u1`, `v4u2` or `v4u1 * v4u2`. -/
lemma v4_cases (x : V4) : x = 1 ∨ x = v4u1 ∨ x = v4u2 ∨ x = v4u1 * v4u2 := by
  revert x
  decide

/-- A homomorphism out of `V4` is determined by its values on `v4u1` and `v4u2`. -/
lemma v4_hom_ext {φ ψ : V4 →* MulAut C3} (h1 : φ v4u1 = ψ v4u1) (h2 : φ v4u2 = ψ v4u2) :
    φ = ψ := by
  refine MonoidHom.ext (fun x => ?_)
  rcases v4_cases x with rfl | rfl | rfl | rfl
  · simp
  · exact h1
  · exact h2
  · simp [map_mul, h1, h2]

/-- The homomorphism `V4 →* MulAut C3` with kernel `{1, v4u2}`. -/
private noncomputable def psiB : V4 →* MulAut C3 where
  toFun u := if (Multiplicative.toAdd u).1 = 0 then 1 else invAutC3
  map_one' := by decide
  map_mul' := by decide

/-- The homomorphism `V4 →* MulAut C3` with kernel `{1, v4u1 * v4u2}`. -/
private noncomputable def psiC : V4 →* MulAut C3 where
  toFun u := if (Multiplicative.toAdd u).1 = (Multiplicative.toAdd u).2 then 1 else invAutC3
  map_one' := by decide
  map_mul' := by decide

lemma psi1_v4u1 : psi1 v4u1 = 1 := by decide
lemma psi1_v4u2 : psi1 v4u2 = invAutC3 := by decide
lemma psiB_v4u1 : psiB v4u1 = invAutC3 := by decide
lemma psiB_v4u2 : psiB v4u2 = 1 := by decide
lemma psiC_v4u1 : psiC v4u1 = invAutC3 := by decide
lemma psiC_v4u2 : psiC v4u2 = invAutC3 := by decide

/-- The automorphism of `V4` interchanging the two standard generators. -/
private noncomputable def swapV4 : V4 ≃* V4 :=
  IsKleinFour.mulEquiv' (Equiv.swap v4u1 v4u2) (by decide) (IsKleinFour.exponent_two (G := V4))

/-- The automorphism of `V4` interchanging `v4u1` and `v4u1 * v4u2`. -/
private noncomputable def cycleV4 : V4 ≃* V4 :=
  IsKleinFour.mulEquiv' (Equiv.swap v4u1 (v4u1 * v4u2)) (by decide)
    (IsKleinFour.exponent_two (G := V4))

lemma psiB_comp_swapV4 : psiB.comp (swapV4 : V4 →* V4) = psi1 := by
  refine MonoidHom.ext (fun x => ?_)
  revert x
  decide

lemma psiC_comp_cycleV4 : psiC.comp (cycleV4 : V4 →* V4) = psi1 := by
  refine MonoidHom.ext (fun x => ?_)
  revert x
  decide

/-- Up to an automorphism of V4, `psi1` is the only nontrivial hom V4 →* Aut(C3). -/
theorem hom_V4_mulAut_C3_eq (ψ : V4 →* MulAut C3) :
    ψ = 1 ∨ ∃ α : V4 ≃* V4, ψ.comp α = psi1 := by
  rcases mulAut_C3_eq_one_or_inv (ψ v4u1) with h1 | h1 <;>
    rcases mulAut_C3_eq_one_or_inv (ψ v4u2) with h2 | h2
  · refine Or.inl (v4_hom_ext ?_ ?_)
    · rw [h1]; rfl
    · rw [h2]; rfl
  · have hψ : ψ = psi1 := v4_hom_ext (by rw [h1, psi1_v4u1]) (by rw [h2, psi1_v4u2])
    refine Or.inr ⟨MulEquiv.refl V4, ?_⟩
    rw [hψ]
    refine MonoidHom.ext (fun x => ?_)
    simp
  · have hψ : ψ = psiB := v4_hom_ext (by rw [h1, psiB_v4u1]) (by rw [h2, psiB_v4u2])
    refine Or.inr ⟨swapV4, ?_⟩
    rw [hψ]
    exact psiB_comp_swapV4
  · have hψ : ψ = psiC := v4_hom_ext (by rw [h1, psiC_v4u1]) (by rw [h2, psiC_v4u2])
    refine Or.inr ⟨cycleV4, ?_⟩
    rw [hψ]
    exact psiC_comp_cycleV4

/-- A non-cyclic group of order 4 is the Klein four group. -/
theorem noncyclic_card_four_iso_V4 (Q : Type) [Group Q] (hQ : Nat.card Q = 4) (hnc : ¬ IsCyclic Q) :
    Nonempty (Q ≃* V4) := by
  have hQ' : Nat.card Q = 2 ^ 2 := by rw [hQ]; norm_num
  have hexp : Monoid.exponent Q = 2 :=
    (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hQ').mp hnc
  haveI : IsKleinFour Q := ⟨hQ, hexp⟩
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := V4) (G₂ := Q)
  exact ⟨e.symm⟩

private instance semidirectProduct_finite {N K : Type*} [Group N] [Group K] [Finite N] [Finite K]
    {φ : K →* MulAut N} : Finite (N ⋊[φ] K) :=
  Finite.of_equiv (N × K) SemidirectProduct.equivProd.symm

private abbrev QG := Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})

private noncomputable def cls (G : FiniteGrp.{0}) : QG :=
  Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G

private noncomputable def c1 : QG := cls (FiniteGrp.of (C3 ⋊[1] C4))
private noncomputable def c2 : QG := cls (FiniteGrp.of (C3 ⋊[psi0] C4))
private noncomputable def c3 : QG := cls (FiniteGrp.of (C3 ⋊[1] V4))
private noncomputable def c4 : QG := cls (FiniteGrp.of (C3 ⋊[psi1] V4))
private noncomputable def c5 : QG := cls (FiniteGrp.of ↥(alternatingGroup (Fin 4)))

theorem card_C3 : Nat.card C3 = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_C4 : Nat.card C4 = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_V4 : Nat.card V4 = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

theorem card_cands :
    Nat.card (C3 ⋊[1] C4) = 12 ∧ Nat.card (C3 ⋊[psi0] C4) = 12 ∧
    Nat.card (C3 ⋊[1] V4) = 12 ∧ Nat.card (C3 ⋊[psi1] V4) = 12 ∧
    Nat.card ↥(alternatingGroup (Fin 4)) = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [SemidirectProduct.card, card_C3, card_C4]
  · rw [SemidirectProduct.card, card_C3, card_C4]
  · rw [SemidirectProduct.card, card_C3, card_V4]
  · rw [SemidirectProduct.card, card_C3, card_V4]
  · rw [nat_card_alternatingGroup]
    norm_num

/-- Membership in the five-element candidate set, from a disjunction of equalities. -/
lemma mem_of_eq {x : QG} (h : x = c1 ∨ x = c2 ∨ x = c3 ∨ x = c4 ∨ x = c5) :
    x ∈ ({c1, c2, c3, c4, c5} : Set QG) := by
  rcases h with h | h | h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

namespace Class12a

open Equiv

/-- A group of order 12 with four Sylow 3-subgroups is the alternating group A4. -/
theorem n3_four_iso_alt (G : Type) [Group G] (hG : Nat.card G = 12)
    (h4 : Nat.card (Sylow 3 G) = 4) : Nonempty (G ≃* ↥(alternatingGroup (Fin 4))) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  letI : Fintype (Sylow 3 G) := Fintype.ofFinite _
  -- A chosen Sylow 3-subgroup.
  let P : Sylow 3 G := Classical.arbitrary _
  -- The normalizer of `P` has order `12 / 4 = 3`.
  have hNindex : (Subgroup.normalizer (P : Set G)).index = 4 := by
    rw [← P.card_eq_index_normalizer]
    exact h4
  have hN3 : Nat.card ↥(Subgroup.normalizer (P : Set G)) = 3 := by
    have h := Subgroup.index_mul_card (Subgroup.normalizer (P : Set G))
    rw [hNindex, hG] at h
    rw [show (12 : ℕ) = 4 * 3 by norm_num] at h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
  -- `P` has order 3: it divides the order of its normalizer, and `3 ∣ 12 ∣ ∣P∣`.
  have hP3 : Nat.card ↥(P : Subgroup G) = 3 := by
    have hdvd : 3 ∣ Nat.card ↥(P : Subgroup G) :=
      P.dvd_card_of_dvd_card (by rw [hG]; norm_num)
    have hle : Nat.card ↥(P : Subgroup G) ≤ 3 := by
      have h : Nat.card ↥(P : Subgroup G) ∣
          Nat.card ↥(Subgroup.normalizer (P : Set G)) :=
        Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := (P : Subgroup G)))
      rw [hN3] at h
      exact Nat.le_of_dvd (by norm_num) h
    exact le_antisymm hle (Nat.le_of_dvd (by norm_num) hdvd)
  -- The conjugation action of `G` on the four Sylow 3-subgroups.
  let φ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
  have hker_le : φ.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro k hk
    refine (Sylow.smul_eq_iff_mem_normalizer (g := k) (P := P)).mp ?_
    have hk1 : φ k = 1 := MonoidHom.mem_ker.mp hk
    have h : φ k P = P := by rw [hk1]; rfl
    rwa [MulAction.toPermHom_apply, MulAction.toPerm_apply] at h
  -- The kernel is trivial: otherwise it is the whole normalizer, which makes `P` normal,
  -- which would force a unique Sylow 3-subgroup.
  have hker_ne3 : Nat.card ↥φ.ker ≠ 3 := by
    intro hcard
    have hker_eq : φ.ker = Subgroup.normalizer (P : Set G) :=
      Subgroup.eq_of_le_of_card_ge hker_le (by rw [hcard, hN3])
    have hP_le_ker : (P : Subgroup G) ≤ φ.ker := by
      rw [hker_eq]
      exact Subgroup.le_normalizer
    have hP_eq : (P : Subgroup G) = φ.ker :=
      Subgroup.eq_of_le_of_card_ge hP_le_ker (by rw [hcard, hP3])
    have hPnorm : (P : Subgroup G).Normal := by
      rw [hP_eq]
      infer_instance
    have htop : Subgroup.normalizer (P : Set G) = ⊤ :=
      Subgroup.normalizer_eq_top (P : Subgroup G)
    have h1 : Nat.card (Sylow 3 G) = 1 := by
      rw [P.card_eq_index_normalizer, htop, Subgroup.index_top]
    rw [h1] at h4
    norm_num at h4
  have hker_card : Nat.card ↥φ.ker = 1 := by
    have hdvd : Nat.card ↥φ.ker ∣ 3 := by
      have h : Nat.card ↥φ.ker ∣ Nat.card ↥(Subgroup.normalizer (P : Set G)) :=
        Subgroup.card_dvd_of_le hker_le
      rwa [hN3] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact h
    · exact absurd h hker_ne3
  have hker_bot : φ.ker = ⊥ := Subgroup.eq_bot_of_card_eq φ.ker hker_card
  -- Hence `G` embeds into `Perm (Sylow 3 G) ≅ S₄`, with image of order 12, i.e. of index 2.
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let e1 : G ≃* ↥φ.range := MonoidHom.ofInjective hinj
  have hcard_range : Nat.card ↥φ.range = 12 := by
    have h := (Nat.card_congr e1.toEquiv).symm
    rwa [hG] at h
  have hperm_card : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
    rw [Nat.card_perm, h4]
    decide
  have hindex : (φ.range).index = 2 := by
    have h := Subgroup.index_mul_card φ.range
    rw [hcard_range, hperm_card, show (24 : ℕ) = 2 * 12 by norm_num] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 12) h
  -- The alternating group is the only subgroup of index 2 of a symmetric group.
  have hrange : φ.range = alternatingGroup (Sylow 3 G) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hindex
  -- Transport to `Fin 4` along a bijection `Sylow 3 G ≃ Fin 4`.
  have hXcard : Fintype.card (Sylow 3 G) = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact h4
  let e2 : Sylow 3 G ≃ Fin 4 := Fintype.equivFinOfCardEq hXcard
  exact ⟨(e1.trans (MulEquiv.subgroupCongr hrange)).trans (Equiv.altCongrHom e2)⟩

end Class12a

lemma factorization_twelve : Nat.factorization 12 = Nat.factorization (2 ^ 2) + Nat.factorization 3 := by
  have h := Nat.factorization_mul (a := 2 ^ 2) (b := 3) (by norm_num) (by norm_num)
  simpa using h

lemma factorization_two_pow_two_three : (2 ^ 2 : ℕ).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

lemma factorization_three_two : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

lemma factorization_two_pow_two_two : (2 ^ 2 : ℕ).factorization 2 = 2 :=
  Nat.factorization_pow_self (by norm_num : Nat.Prime 2)

lemma factorization_three_three : (3 : ℕ).factorization 3 = 1 :=
  Nat.Prime.factorization_self (by norm_num : Nat.Prime 3)

lemma factorization_twelve_three : Nat.factorization 12 3 = 1 := by
  rw [factorization_twelve, Finsupp.add_apply, factorization_two_pow_two_three,
    factorization_three_three, zero_add]

lemma factorization_twelve_two : Nat.factorization 12 2 = 2 := by
  rw [factorization_twelve, Finsupp.add_apply, factorization_two_pow_two_two,
    factorization_three_two, add_zero]

/-- The `n₃ = 1` case: `G` is a semidirect product `C3 ⋊ Q` with `|Q| = 4`. -/
theorem n3_one_case (G : FiniteGrp.{0}) (hG : Nat.card G = 12)
    (h1 : Nat.card (Sylow 3 G) = 1) :
    cls G ∈ ({c1, c2, c3, c4, c5} : Set QG) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 3 G := Classical.arbitrary _
  let Q : Sylow 2 G := Classical.arbitrary _
  have hcardP : Nat.card P = 3 := by
    rw [Sylow.card_eq_multiplicity, hG, factorization_twelve_three, pow_one]
  have hcardQ : Nat.card Q = 4 := by
    rw [Sylow.card_eq_multiplicity, hG, factorization_twelve_two]
    norm_num
  haveI hPN : (P : Subgroup G).Normal := by
    haveI : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Sylow.normal_of_subsingleton P
  have hcompl : (P : Subgroup G).IsComplement' (Q : Subgroup G) := by
    refine Subgroup.isComplement'_of_coprime ?_ ?_
    · rw [hcardP, hcardQ, hG]
    · rw [hcardP, hcardQ]
      norm_num
  let φ : (Q : Subgroup G) →* MulAut (P : Subgroup G) :=
    ((P : Subgroup G).normalizerMonoidHom).comp
      (Subgroup.inclusion ((P : Subgroup G).normalizer_eq_top ▸ le_top))
  have e1 : G ≃* ((P : Subgroup G) ⋊[φ] (Q : Subgroup G)) :=
    (SemidirectProduct.mulEquivSubgroup hcompl).symm
  have hPcyc : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hcardP
  have eP : (P : Subgroup G) ≃* C3 := (hcardP ▸ zmodCyclicMulEquiv hPcyc).symm
  by_cases hQc : IsCyclic (Q : Subgroup G)
  · -- `Q ≅ C4`
    have eQ : (Q : Subgroup G) ≃* C4 := (hcardQ ▸ zmodCyclicMulEquiv hQc).symm
    let ψ : C4 →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eP).toMonoidHom (MonoidHom.comp φ eQ.symm.toMonoidHom)
    have e2 : ((P : Subgroup G) ⋊[φ] (Q : Subgroup G)) ≃* (C3 ⋊[ψ] C4) :=
      SemidirectProduct.congr' (φ₁ := φ) eP eQ
    rcases hom_C4_mulAut_C3_eq ψ with hψ | hψ
    · have e3 : G ≃* (C3 ⋊[1] C4) := hψ ▸ (e1.trans e2)
      exact mem_of_eq (Or.inl (Quotient.sound
        (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e3)))
    · have e3 : G ≃* (C3 ⋊[psi0] C4) := hψ ▸ (e1.trans e2)
      exact mem_of_eq (Or.inr (Or.inl (Quotient.sound
        (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e3))))
  · -- `Q ≅ V4`
    obtain ⟨eQ⟩ := noncyclic_card_four_iso_V4 ↥(Q : Subgroup G) hcardQ hQc
    let ψ : V4 →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eP).toMonoidHom (MonoidHom.comp φ eQ.symm.toMonoidHom)
    have e2 : ((P : Subgroup G) ⋊[φ] (Q : Subgroup G)) ≃* (C3 ⋊[ψ] V4) :=
      SemidirectProduct.congr' (φ₁ := φ) eP eQ
    rcases hom_V4_mulAut_C3_eq ψ with hψ | ⟨α, hα⟩
    · have e3 : G ≃* (C3 ⋊[1] V4) := hψ ▸ (e1.trans e2)
      exact mem_of_eq (Or.inr (Or.inr (Or.inl (Quotient.sound
        (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e3)))))
    · have e3 : (C3 ⋊[ψ] V4) ≃* (C3 ⋊[psi1] V4) :=
        SemidirectProduct.congr (MulEquiv.refl C3) α.symm (fun g => by
          have h : ψ g = psi1 (α.symm g) := by
            have h' := DFunLike.congr_fun hα (α.symm g)
            simpa using h'
          rw [h]
          ext x
          rfl)
      have e4 : G ≃* (C3 ⋊[psi1] V4) := (e1.trans e2).trans e3
      exact mem_of_eq (Or.inr (Or.inr (Or.inr (Or.inl (Quotient.sound
        (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e4))))))

/-- The `n₃ = 4` case: `G ≅ A4`. -/
theorem n3_four_case (G : FiniteGrp.{0}) (hG : Nat.card G = 12)
    (h4 : Nat.card (Sylow 3 G) = 4) :
    cls G ∈ ({c1, c2, c3, c4, c5} : Set QG) := by
  classical
  obtain ⟨e⟩ := Class12a.n3_four_iso_alt G hG h4
  exact mem_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Quotient.sound
    (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e))))))

/-- Every group of order 12 is one of five explicit groups. -/
theorem class12 (G : FiniteGrp.{0}) (hG : Nat.card G = 12) :
    cls G ∈ ({c1, c2, c3, c4, c5} : Set QG) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcardG : Nat.card G = 12 := hG
  let P : Sylow 3 G := Classical.arbitrary _
  have hcardP : Nat.card P = 3 := by
    rw [Sylow.card_eq_multiplicity, hcardG, factorization_twelve_three, pow_one]
  have hidx : (P : Subgroup G).index = 4 := by
    have h := Subgroup.index_mul_card (H := (P : Subgroup G))
    rw [hcardG] at h
    change (P : Subgroup G).index * Nat.card ↥(P : Subgroup G) = 12 at h
    rw [hcardP] at h
    omega
  have hdvd : Nat.card (Sylow 3 G) ∣ 4 := by
    have h := Sylow.card_dvd_index P
    rwa [hidx] at h
  have hn3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have hle : Nat.card (Sylow 3 G) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    have hmod : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have h2 : Nat.card (Sylow 3 G) ≠ 2 := by
      intro h
      rw [h] at hmod
      norm_num at hmod
    have h3 : Nat.card (Sylow 3 G) ≠ 3 := by
      intro h
      rw [h] at hmod
      norm_num at hmod
    omega
  rcases hn3 with h1 | h4
  · exact n3_one_case G hG h1
  · exact n3_four_case G hG h4

/-- **`Erdos1160.g 12 ≤ 5`**: there are at most five groups of order 12. -/
theorem g12_le_five : Erdos1160.g 12 ≤ 5 := by
  classical
  have hsub : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 12}) ⊆ ({c1, c2, c3, c4, c5} : Set QG) := by
    rintro _ ⟨G, hG, rfl⟩
    exact class12 G hG
  have hfin : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 12}).ncard ≤
      ({c1, c2, c3, c4, c5} : Set QG).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h5 : ({c1, c2, c3, c4, c5} : Set QG).ncard ≤ 5 := by
    have h1 := Set.ncard_insert_le c1 ({c2, c3, c4, c5} : Set QG)
    have h2 := Set.ncard_insert_le c2 ({c3, c4, c5} : Set QG)
    have h3 := Set.ncard_insert_le c3 ({c4, c5} : Set QG)
    have h4 := Set.ncard_insert_le c4 ({c5} : Set QG)
    have h5 : ({c5} : Set QG).ncard = 1 := Set.ncard_singleton c5
    omega
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 12}).ncard ≤ 5
  exact hfin.trans h5

end Class12



/-!
# Lower bound `5 ≤ g 16` for Erdős problem 1160 (finite census piece of NL1)

`Erdos1160.g n` is the number of isomorphism classes of finite groups of order `n`.  This file
exhibits five pairwise non-isomorphic abelian groups of order `16` — `C16`, `C8 × C2`,
`C4 × C4`, `C4 × C2 × C2`, `(C2)^4` — and deduces `5 ≤ Erdos1160.g 16`.

The groups are separated by the isomorphism invariant

`inv G = |{x : G | x ^ 2 = 1}| * 10000 + |{x : G | x ^ 4 = 1}| * 100 + |{x : G | x ^ 8 = 1}|`

which takes the five distinct values `20408, 40816, 41616, 81616, 161616` on them (each value is a
kernel computation by `decide`).

This is the easy half of the research director's next lemma NL1 `g 12 ≤ g 16`; the hard half
`g 12 ≤ 5` (classification of the groups of order 12) is separate.
-/

namespace Lead1160

/-- `C16`. -/
private abbrev T1 := Multiplicative (ZMod 16)
/-- `C8 × C2`. -/
private abbrev T2 := Multiplicative (ZMod 8 × ZMod 2)
/-- `C4 × C4`. -/
private abbrev T3 := Multiplicative (ZMod 4 × ZMod 4)
/-- `C4 × C2 × C2`. -/
private abbrev T4 := Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)
/-- `C2 × C2 × C2 × C2`. -/
private abbrev T5 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)

/-- The `2`-power torsion profile invariant, see the module docstring. -/
private def inv (G : Type) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  Fintype.card {x : G // x ^ 2 = 1} * 10000 + Fintype.card {x : G // x ^ 4 = 1} * 100 +
    Fintype.card {x : G // x ^ 8 = 1}

/-- `inv` is an isomorphism invariant. -/
lemma inv_eq_of_mulEquiv {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃* H) : inv G = inv H := by
  have key : ∀ k : ℕ, Fintype.card {x : G // x ^ k = 1} = Fintype.card {x : H // x ^ k = 1} := by
    intro k
    refine Fintype.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro a
    change a ^ k = 1 ↔ (e a) ^ k = 1
    rw [← map_pow e a k]
    exact (map_eq_one_iff e e.injective).symm
  simp only [inv, key]

lemma inv_T1 : inv T1 = 20408 := by decide
lemma inv_T2 : inv T2 = 40816 := by decide
lemma inv_T3 : inv T3 = 41616 := by decide
lemma inv_T4 : inv T4 = 81616 := by decide
lemma inv_T5 : inv T5 = 161616 := by decide

/-- Non-isomorphism from a difference of the invariant. -/
lemma not_iso_of_inv_ne {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (h : inv G ≠ inv H) : ¬ Nonempty (G ≃* H) :=
  fun ⟨e⟩ => h (inv_eq_of_mulEquiv e)

lemma not_iso_12 : ¬ Nonempty (T1 ≃* T2) :=
  not_iso_of_inv_ne (by rw [inv_T1, inv_T2]; decide)
lemma not_iso_13 : ¬ Nonempty (T1 ≃* T3) :=
  not_iso_of_inv_ne (by rw [inv_T1, inv_T3]; decide)
lemma not_iso_14 : ¬ Nonempty (T1 ≃* T4) :=
  not_iso_of_inv_ne (by rw [inv_T1, inv_T4]; decide)
lemma not_iso_15 : ¬ Nonempty (T1 ≃* T5) :=
  not_iso_of_inv_ne (by rw [inv_T1, inv_T5]; decide)
lemma not_iso_23 : ¬ Nonempty (T2 ≃* T3) :=
  not_iso_of_inv_ne (by rw [inv_T2, inv_T3]; decide)
lemma not_iso_24 : ¬ Nonempty (T2 ≃* T4) :=
  not_iso_of_inv_ne (by rw [inv_T2, inv_T4]; decide)
lemma not_iso_25 : ¬ Nonempty (T2 ≃* T5) :=
  not_iso_of_inv_ne (by rw [inv_T2, inv_T5]; decide)
lemma not_iso_34 : ¬ Nonempty (T3 ≃* T4) :=
  not_iso_of_inv_ne (by rw [inv_T3, inv_T4]; decide)
lemma not_iso_35 : ¬ Nonempty (T3 ≃* T5) :=
  not_iso_of_inv_ne (by rw [inv_T3, inv_T5]; decide)
lemma not_iso_45 : ¬ Nonempty (T4 ≃* T5) :=
  not_iso_of_inv_ne (by rw [inv_T4, inv_T5]; decide)

/-- Equality of isomorphism classes of two explicitly given groups gives a `MulEquiv`. -/
lemma mulEquiv_of_class_eq {T U : Type} [Group T] [Group U] [Finite T] [Finite U]
    (h : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of T) =
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of U)) :
    Nonempty (T ≃* U) := by
  obtain ⟨iso⟩ := Quotient.exact h
  exact OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso

/-- `5 ≤ g 16`: there are at least five groups of order `16`. -/
theorem five_le_g16 : 5 ≤ Erdos1160.g 16 := by
  classical
  let G1 : FiniteGrp.{0} := FiniteGrp.of T1
  let G2 : FiniteGrp.{0} := FiniteGrp.of T2
  let G3 : FiniteGrp.{0} := FiniteGrp.of T3
  let G4 : FiniteGrp.{0} := FiniteGrp.of T4
  let G5 : FiniteGrp.{0} := FiniteGrp.of T5
  let c1 : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ G1
  let c2 : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ G2
  let c3 : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ G3
  let c4 : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ G4
  let c5 : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ G5
  have hcard1 : Nat.card G1 = 16 := by
    change Nat.card T1 = 16
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard2 : Nat.card G2 = 16 := by
    change Nat.card T2 = 16
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_prod, Nat.card_zmod]
  have hcard3 : Nat.card G3 = 16 := by
    change Nat.card T3 = 16
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_prod, Nat.card_zmod]
  have hcard4 : Nat.card G4 = 16 := by
    change Nat.card T4 = 16
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_prod, Nat.card_zmod]
  have hcard5 : Nat.card G5 = 16 := by
    change Nat.card T5 = 16
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_prod, Nat.card_zmod]
  have h12 : c1 ≠ c2 := fun h => not_iso_12 (mulEquiv_of_class_eq h)
  have h13 : c1 ≠ c3 := fun h => not_iso_13 (mulEquiv_of_class_eq h)
  have h14 : c1 ≠ c4 := fun h => not_iso_14 (mulEquiv_of_class_eq h)
  have h15 : c1 ≠ c5 := fun h => not_iso_15 (mulEquiv_of_class_eq h)
  have h23 : c2 ≠ c3 := fun h => not_iso_23 (mulEquiv_of_class_eq h)
  have h24 : c2 ≠ c4 := fun h => not_iso_24 (mulEquiv_of_class_eq h)
  have h25 : c2 ≠ c5 := fun h => not_iso_25 (mulEquiv_of_class_eq h)
  have h34 : c3 ≠ c4 := fun h => not_iso_34 (mulEquiv_of_class_eq h)
  have h35 : c3 ≠ c5 := fun h => not_iso_35 (mulEquiv_of_class_eq h)
  have h45 : c4 ≠ c5 := fun h => not_iso_45 (mulEquiv_of_class_eq h)
  have h1not : c1 ∉ ({c2, c3, c4, c5} : Set (Quotient
      (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}))) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h
    · exact h12 h
    · exact h13 h
    · exact h14 h
    · exact h15 h
  have h2not : c2 ∉ ({c3, c4, c5} : Set (Quotient
      (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}))) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · exact h23 h
    · exact h24 h
    · exact h25 h
  have h3not : c3 ∉ ({c4, c5} : Set (Quotient
      (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}))) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · exact h34 h
    · exact h35 h
  have h4not : c4 ∉ ({c5} : Set (Quotient
      (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}))) := by
    intro h
    simp only [Set.mem_singleton_iff] at h
    exact h45 h
  have hfive : ({c1, c2, c3, c4, c5} : Set (Quotient
      (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}))).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem h1not, Set.ncard_insert_of_notMem h2not,
      Set.ncard_insert_of_notMem h3not, Set.ncard_insert_of_notMem h4not,
      Set.ncard_singleton]
  have hsub : ({c1, c2, c3, c4, c5} : Set (Quotient
      (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}))) ⊆
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 16} := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨G1, hcard1, rfl⟩
    · exact ⟨G2, hcard2, rfl⟩
    · exact ⟨G3, hcard3, rfl⟩
    · exact ⟨G4, hcard4, rfl⟩
    · exact ⟨G5, hcard5, rfl⟩
  show 5 ≤ (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 16}).ncard
  rw [← hfive]
  exact Set.ncard_le_ncard hsub (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order 16)

end Lead1160




/-- NL1 of Erdős problem 1160: `g 12 ≤ g 16`. -/
theorem g12_le_g16 : Erdos1160.g 12 ≤ Erdos1160.g 16 :=
  Class12.g12_le_five.trans Lead1160.five_le_g16


/-
# Upper census for groups of order 24: `Erdos1160.g 24 ≤ 22`

Target: `g24_le_22 : Erdos1160.g 24 ≤ 22`, the upper half of `g 24 ≤ g 32`
(the lower half `23 ≤ g 32` is `OMA.R_Erdos1160_g32.k_le_g32_23`).

Strategy: exhibit 22 explicit groups of order 24 and prove that every group of order 24 is
isomorphic to one of them (a *cover*; no pairwise-nonisomorphism work is needed).

The 22 candidates:
* Sylow 3-subgroup normal (`n₃ = 1`), `G ≅ C₃ ⋊_ψ P` with `P` a Sylow 2-subgroup (`|P| = 8`) and
  `ψ : P → Aut(C₃) = C₂` (19 classes): `C₃×C₈`, `C₃⋊C₈`; `C₃×(C₄×C₂)` and its three
  nontrivial actions; `C₃×C₂³` and its seven nontrivial actions; `C₃×D₈` and its two nontrivial
  actions; `C₃×Q₈`, `C₃⋊Q₈`.
* `n₃ = 4` (3 classes): `S₄`, `C₂×A₄`, `SL(2,3)`.

Credits: the Sylow analysis (`n3_four_case`, `n3_one_semidirect`), the assembly lemmas
(`g24_le_of_cover`, `g24_le_of_family`) and `eq_of_card_three_le_card_six` are copied verbatim
(with thanks) from worker `sw-cm5.9.2.8` (`agent-repo/.oma/scratch/sw-cm5.9.2.8_g24.lean`);
`C3`/`invAutC3`/`mulAut_C3_eq_one_or_inv` follow worker `sw-cm5.9.2.1`
(`sw-cm5.9.2_class12.lean`); the `Fintype`/`DecidableEq` instances for `SemidirectProduct` and
`homOfTwo` are copied from worker `sw-cm5.9.2` (`sw-cm5.9.2_g16_stretch.lean`).
-/


open Equiv

/-! ## Part 1: copied Sylow analysis and assembly lemmas (credit sw-cm5.9.2.8) -/

/-! ## Groups of order 8: the five-type classification

Pasted verbatim (credit: worker `sw-pml.2.4.1.1`, `lean/eight.lean`, commit ed6e3a3c3). -/

namespace Census24

/-! # Groups of order 8: the five-type classification

Independent formalisation of the order-8 classification needed for the
order-24 census (Erdős 1160, `g 24 ≤ 22`). -/

private lemma zmod4_val_one : (1 : ZMod 4).val = 1 := ZMod.val_one'' (by norm_num)
private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := ZMod.val_one 2
private lemma zmod4_val_neg (a : ZMod 4) : (-a).val = (4 - a.val) % 4 := ZMod.neg_val' a
private lemma zmod4_val_sub (a b : ZMod 4) : (a - b).val = (a.val + (4 - b.val) % 4) % 4 := by
  rw [sub_eq_add_neg, ZMod.val_add, zmod4_val_neg]

/-- In a cyclic group of order 4, every element of the subgroup generated by a
generator is one of `1, x, x², x³`. -/
private lemma mem_zpowers_of_order_four {P : Type*} [Group P] {x z : P} (hx : x ^ 4 = 1)
    (hz : z ∈ Subgroup.zpowers x) :
    z = 1 ∨ z = x ∨ z = x ^ 2 ∨ z = x ^ 3 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  have h0 : x ^ (4 : ℤ) = 1 := by simpa using hx
  rw [zpow_eq_zpow_emod k h0] at hk
  have hk4 : z = x ^ (k % 4) := hk.symm
  have h1 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have h2 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  interval_cases h : k % 4
  · left; rw [hk4]; simp
  · right; left; rw [hk4]; norm_num [zpow_natCast]
  · right; right; left; rw [hk4]; norm_num [zpow_natCast]
  · right; right; right; rw [hk4]; norm_num [zpow_natCast]

/-- If `x` has order 4 and `y² ∈ {x, x³}` then `y` has order 8. -/
private lemma orderOf_eq_eight_of_sq_eq {P : Type*} [Group P] {x y : P}
    (hx : orderOf x = 4) (hy2 : y ^ 2 = x ∨ y ^ 2 = x ^ 3) : orderOf y = 8 := by
  have hx4 : x ^ 4 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx2ne : x ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hdvd
    omega
  have hy4 : y ^ 4 = x ^ 2 := by
    have hsq : y ^ 4 = (y ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    rcases hy2 with h | h
    · rw [hsq, h]
    · rw [hsq, h]
      rw [← pow_mul, show (3 : ℕ) * 2 = 4 + 2 by norm_num, pow_add, hx4, one_mul]
  have hy4ne : y ^ 4 ≠ 1 := by rw [hy4]; exact hx2ne
  have hy8 : y ^ 8 = 1 := by
    have hsq : y ^ 8 = (y ^ 2) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]
    rcases hy2 with h | h
    · rw [hsq, h, hx4]
    · rw [hsq, h]
      rw [← pow_mul, show (3 : ℕ) * 4 = 4 * 3 by norm_num, pow_mul, hx4, one_pow]
  have hnot : ¬ y ^ 2 ^ 2 = 1 := by simpa using hy4ne
  have hfin : y ^ 2 ^ (2 + 1) = 1 := by simpa using hy8
  have := orderOf_eq_prime_pow (p := 2) hnot hfin
  simpa using this

section Homs

variable {P : Type*} [Group P]

/-- A hom from the cyclic group of order 2 sending the generator to `x`. -/
private noncomputable def z2hom (x : P) (hx2 : x ^ 2 = 1) :
    Multiplicative (ZMod 2) →* P where
  toFun t := x ^ t.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add,
      pow_eq_pow_mod (a.toAdd.val + b.toAdd.val) hx2]

private lemma z2hom_ofAdd_one (x : P) (hx2 : x ^ 2 = 1) :
    z2hom x hx2 (Multiplicative.ofAdd (1 : ZMod 2)) = x := by
  change x ^ (1 : ZMod 2).val = x
  rw [zmod2_val_one, pow_one]

private lemma z2hom_ofAdd_zero (x : P) (hx2 : x ^ 2 = 1) :
    z2hom x hx2 (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change x ^ (0 : ZMod 2).val = 1
  rw [ZMod.val_zero, pow_zero]

/-- Projections of the triple product onto its three factors. -/
private def projTriple1 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.1
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

private def projTriple2 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.2.1
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

private def projTriple3 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.2.2
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

/-- The exponent-two, order-eight map to the three involutions `x,y,z`. -/
private noncomputable def tripleHom (x y z : P) (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1)
    (hz2 : z ^ 2 = 1) (hcomm : ∀ a b : P, a * b = b * a) :
    Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* P := by
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  exact (z2hom x hx2).comp projTriple1 * (z2hom y hy2).comp projTriple2 *
    (z2hom z hz2).comp projTriple3

private lemma tripleHom_ofAdd (x y z : P) (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1)
    (hz2 : z ^ 2 = 1) (hcomm : ∀ a b : P, a * b = b * a)
    (a b c : ZMod 2) :
    tripleHom x y z hx2 hy2 hz2 hcomm
        (Multiplicative.ofAdd (a, (b, c))) = x ^ a.val * y ^ b.val * z ^ c.val := by
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  simp [tripleHom, z2hom, projTriple1, projTriple2, projTriple3, toAdd_ofAdd]

private lemma commute_of_sq_eq_one (h : ∀ x : P, x ^ 2 = 1) : ∀ a b : P, a * b = b * a := by
  intro a b
  have hinv : ∀ x : P, x⁻¹ = x := by
    intro x
    exact inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h x)
  have hab : (a * b)⁻¹ = a * b :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h (a * b))
  calc a * b = (a * b)⁻¹ := hab.symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b, hinv a]

end Homs

section OrderFour

variable {P : Type*} [Group P]

/-- If the range of a hom contains a generator `x` of order 4 and an element
`y ∉ ⟨x⟩`, and the domain has 8 elements, then the hom is bijective. -/
private lemma bijective_of_order_four_outside
    {T : Type*} [Group T] [Finite T] (f : T →* P) (x y : P)
    (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hx : x ∈ f.range) (hy : y ∈ f.range)
    (hT : Nat.card T = 8) : Function.Bijective f := by
  haveI : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hNle : Subgroup.zpowers x ≤ f.range := Subgroup.zpowers_le.mpr hx
    have hne : Subgroup.zpowers x ≠ f.range := by
      intro h
      exact hyN (h ▸ hy)
    have hle : Nat.card (Subgroup.zpowers x) ≤ Nat.card f.range :=
      Subgroup.card_le_of_le hNle
    have hcardN : Nat.card (Subgroup.zpowers x) = 4 := by
      rw [Nat.card_zpowers, hxord]
    have hcardne : Nat.card (Subgroup.zpowers x) ≠ Nat.card f.range := by
      intro h
      exact hne (Subgroup.eq_of_le_of_card_ge hNle (le_of_eq h.symm))
    have hlt : Nat.card (Subgroup.zpowers x) < Nat.card f.range :=
      Nat.lt_of_le_of_ne hle hcardne
    have hdiv : Nat.card f.range ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card f.range
      rwa [hP] at h
    have hR8 : Nat.card f.range = 8 := by
      have hle8 : Nat.card f.range ≤ 8 := Nat.le_of_dvd (by norm_num) hdiv
      rw [hcardN] at hlt
      interval_cases Nat.card f.range <;> (first | rfl | norm_num at hdiv)
    exact Subgroup.eq_top_of_card_eq f.range (by rw [hR8, hP])
  exact (Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [hT, hP]⟩

/-- The additive group `ZMod 4 × ZMod 2`, multiplicatively, is `C4 × C2`. -/
private def c4c2fun (x y : P) : Multiplicative (ZMod 4 × ZMod 2) → P :=
  fun t => x ^ t.toAdd.1.val * y ^ t.toAdd.2.val

private lemma c4c2fun_map_mul (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hcomm : y * x = x * y) :
    ∀ a b : Multiplicative (ZMod 4 × ZMod 2),
      c4c2fun x y (a * b) = c4c2fun x y a * c4c2fun x y b := by
  intro a b
  have hc : Commute (y ^ a.toAdd.2.val) (x ^ b.toAdd.1.val) :=
    (show Commute y x from hcomm).pow_left a.toAdd.2.val |>.pow_right b.toAdd.1.val
  simp only [c4c2fun, toAdd_mul, Prod.fst_add, Prod.snd_add]
  rw [mul_assoc]
  rw [← mul_assoc (y ^ a.toAdd.2.val) (x ^ b.toAdd.1.val) (y ^ b.toAdd.2.val), hc.eq, mul_assoc]
  rw [← mul_assoc (x ^ a.toAdd.1.val) (x ^ b.toAdd.1.val)]
  rw [← pow_add, ← pow_add]
  rw [pow_eq_pow_mod (a.toAdd.1.val + b.toAdd.1.val) hx4,
    pow_eq_pow_mod (a.toAdd.2.val + b.toAdd.2.val) hy2,
    ZMod.val_add, ZMod.val_add]

private noncomputable def c4c2hom (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hcomm : y * x = x * y) : Multiplicative (ZMod 4 × ZMod 2) →* P where
  toFun := c4c2fun x y
  map_one' := by
    simp [c4c2fun, ZMod.val_zero]
  map_mul' := c4c2fun_map_mul x y hx4 hy2 hcomm

private noncomputable def iso_C4C2 (x y : P) (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hy2 : y ^ 2 = 1) (hcomm : y * x = x * y) :
    P ≃* Multiplicative (ZMod 4 × ZMod 2) := by
  have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
  let f := c4c2hom x y hx4 hy2 hcomm
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (1, 0), ?_⟩
    change x ^ (1 : ZMod 4).val * y ^ (0 : ZMod 2).val = x
    rw [Census24.zmod4_val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (0, 1), ?_⟩
    change x ^ (0 : ZMod 4).val * y ^ (1 : ZMod 2).val = y
    rw [ZMod.val_zero, Census24.zmod2_val_one, pow_one, pow_zero, one_mul]
  have hT : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 8 := by
    rw [Nat.card_eq_fintype_card]; simp
  exact (MulEquiv.ofBijective f (bijective_of_order_four_outside f x y hP hxord hyN hxmem hymem hT)).symm

end OrderFour

section DihedralCase

variable {P : Type*} [Group P]

private def d8fun (x y : P) : DihedralGroup 4 → P
  | DihedralGroup.r i => x ^ i.val
  | DihedralGroup.sr i => x ^ ((4 - i.val) % 4) * y

private lemma d8fun_map_mul (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hxy : y * x = x ^ 3 * y) :
    ∀ a b : DihedralGroup 4, d8fun x y (a * b) = d8fun x y a * d8fun x y b := by
  have hyy : y * y = 1 := by rw [← pow_two]; exact hy2
  have hyxpow : ∀ n : ℕ, y * x ^ n = x ^ (3 * n) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hxy, ← mul_assoc, ← pow_add]
      try ring
  have h_yxy : ∀ a b : ℕ, x ^ a * y * x ^ b = x ^ (a + 3 * b) * y := by
    intro a b
    rw [mul_assoc, hyxpow, ← mul_assoc, ← pow_add]
  intro a b
  rcases a with (i|i) <;> rcases b with (j|j)
  · simp only [DihedralGroup.r_mul_r, d8fun]
    rw [← pow_add, pow_eq_pow_mod (i.val + j.val) hx4, ZMod.val_add]
  · simp only [DihedralGroup.r_mul_sr, d8fun]
    rw [← mul_assoc, ← pow_add, pow_eq_pow_mod (i.val + (4 - j.val) % 4) hx4]
    congr 1
    rw [zmod4_val_sub]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [DihedralGroup.sr_mul_r, d8fun]
    rw [h_yxy, pow_eq_pow_mod ((4 - i.val) % 4 + 3 * j.val) hx4]
    congr 1
    rw [ZMod.val_add]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [DihedralGroup.sr_mul_sr, d8fun]
    rw [← mul_assoc (x ^ ((4 - i.val) % 4) * y) (x ^ ((4 - j.val) % 4)) y]
    rw [h_yxy, mul_assoc, hyy, mul_one,
      pow_eq_pow_mod ((4 - i.val) % 4 + 3 * ((4 - j.val) % 4)) hx4]
    congr 1
    rw [zmod4_val_sub]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num

private noncomputable def d8hom (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hxy : y * x = x ^ 3 * y) : DihedralGroup 4 →* P where
  toFun := d8fun x y
  map_one' := by
    change x ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' := d8fun_map_mul x y hx4 hy2 hxy

private noncomputable def iso_D8 (x y : P) (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hy2 : y ^ 2 = 1) (hxy : y * x = x ^ 3 * y) :
    P ≃* DihedralGroup 4 := by
  have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
  let f := d8hom x y hx4 hy2 hxy
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨DihedralGroup.r 1, ?_⟩
    change x ^ (1 : ZMod 4).val = x
    rw [zmod4_val_one, pow_one]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨DihedralGroup.sr 0, ?_⟩
    change x ^ ((4 - (0 : ZMod 4).val) % 4) * y = y
    simp [ZMod.val_zero]
  have hT : Nat.card (DihedralGroup 4) = 8 := by
    rw [DihedralGroup.nat_card]
  exact (MulEquiv.ofBijective f (bijective_of_order_four_outside f x y hP hxord hyN hxmem hymem hT)).symm

end DihedralCase

section QuaternionCase

variable {P : Type*} [Group P]

private def q8fun (x y : P) : QuaternionGroup 2 → P
  | QuaternionGroup.a i => x ^ i.val
  | QuaternionGroup.xa i => x ^ ((4 - i.val) % 4) * y

private lemma q8fun_map_mul (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = x ^ 2)
    (hxy : y * x = x ^ 3 * y) :
    ∀ a b : QuaternionGroup 2, q8fun x y (a * b) = q8fun x y a * q8fun x y b := by
  have hyy : y * y = x ^ 2 := by rw [← pow_two]; exact hy2
  have hyxpow : ∀ n : ℕ, y * x ^ n = x ^ (3 * n) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hxy, ← mul_assoc, ← pow_add]
      try ring
  have h_yxy : ∀ a b : ℕ, x ^ a * y * x ^ b = x ^ (a + 3 * b) * y := by
    intro a b
    rw [mul_assoc, hyxpow, ← mul_assoc, ← pow_add]
  intro a b
  rcases a with (i|i) <;> rcases b with (j|j)
  · simp only [QuaternionGroup.a_mul_a, q8fun]
    rw [← pow_add, pow_eq_pow_mod (i.val + j.val) hx4, ZMod.val_add]
  · simp only [QuaternionGroup.a_mul_xa, q8fun]
    rw [← mul_assoc, ← pow_add, pow_eq_pow_mod (i.val + (4 - j.val) % 4) hx4]
    congr 1
    rw [zmod4_val_sub]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [QuaternionGroup.xa_mul_a, q8fun]
    rw [h_yxy, pow_eq_pow_mod ((4 - i.val) % 4 + 3 * j.val) hx4]
    congr 1
    rw [ZMod.val_add]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [QuaternionGroup.xa_mul_xa, q8fun]
    rw [← mul_assoc (x ^ ((4 - i.val) % 4) * y) (x ^ ((4 - j.val) % 4)) y]
    rw [h_yxy, mul_assoc, hyy, ← pow_add,
      pow_eq_pow_mod ((4 - i.val) % 4 + 3 * ((4 - j.val) % 4) + 2) hx4]
    congr 1
    rw [zmod4_val_sub, ZMod.val_add]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h', ZMod.val_natCast] <;> norm_num

private noncomputable def q8hom (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = x ^ 2)
    (hxy : y * x = x ^ 3 * y) : QuaternionGroup 2 →* P where
  toFun := q8fun x y
  map_one' := by
    change x ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' := q8fun_map_mul x y hx4 hy2 hxy

private noncomputable def iso_Q8 (x y : P) (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hy2 : y ^ 2 = x ^ 2) (hxy : y * x = x ^ 3 * y) :
    P ≃* QuaternionGroup 2 := by
  have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
  let f := q8hom x y hx4 hy2 hxy
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨QuaternionGroup.a 1, ?_⟩
    change x ^ (1 : ZMod 4).val = x
    rw [zmod4_val_one, pow_one]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨QuaternionGroup.xa 0, ?_⟩
    change x ^ ((4 - (0 : ZMod 4).val) % 4) * y = y
    simp [ZMod.val_zero]
  have hT : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  exact (MulEquiv.ofBijective f (bijective_of_order_four_outside f x y hP hxord hyN hxmem hymem hT)).symm

end QuaternionCase



section ExponentTwo

variable {P : Type*} [Group P]

/-- A group of order 8 and exponent 2 is `C2 × C2 × C2`. -/
private theorem iso_exp2 (hP : Nat.card P = 8) (hexp : ∀ x : P, x ^ 2 = 1) :
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := by
  haveI : Finite P := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype P := Fintype.ofFinite P
  have hcomm := commute_of_sq_eq_one hexp
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  have hcardP : Fintype.card P = 8 := by rw [← Nat.card_eq_fintype_card]; exact hP
  obtain ⟨x, hx1⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card P) (1 : P)
  have hxord : orderOf x = 2 := orderOf_eq_prime (hexp x) hx1
  let N : Subgroup P := Subgroup.zpowers x
  have hNcard : Nat.card N = 2 := by
    dsimp [N]; rw [Nat.card_zpowers, hxord]
  obtain ⟨H, hHcard, hNH⟩ :=
    Sylow.exists_subgroup_card_pow_succ (p := 2) (n := 1)
      (by rw [hP]; norm_num) (H := N) hNcard
  have hyexists : ∃ y : P, y ∈ H ∧ y ∉ N := by
    by_contra h
    push_neg at h
    have hHle : H ≤ N := h
    have heq : H = N := le_antisymm hHle hNH
    have h4 : Nat.card N = 4 := by rw [← heq]; exact hHcard
    omega
  obtain ⟨y, hyH, hyN⟩ := hyexists
  have hzexists : ∃ z : P, z ∉ H := by
    by_contra h
    push_neg at h
    have htop : H = ⊤ := by
      rw [eq_top_iff]
      intro z hz
      exact h z
    have hcardtop : Nat.card H = Nat.card P := by rw [htop, Subgroup.card_top]
    omega
  obtain ⟨z, hzH⟩ := hzexists
  let K : Subgroup P := Subgroup.closure ({x, y} : Set P)
  have hxK : x ∈ K := Subgroup.subset_closure (by simp)
  have hyK : y ∈ K := Subgroup.subset_closure (by simp)
  have hKleH : K ≤ H := by
    refine (Subgroup.closure_le H).mpr ?_
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwx | hwy
    · rw [hwx]; exact hNH (Subgroup.mem_zpowers x)
    · rw [hwy]; exact hyH
  have hKcard_le : Nat.card K ≤ 4 := by
    have h := Subgroup.card_le_of_le hKleH
    rwa [hHcard] at h
  have hNleK : N ≤ K := Subgroup.zpowers_le.mpr hxK
  have hKgt : 2 < Nat.card K := by
    have hcardNle : Nat.card N ≤ Nat.card K := Subgroup.card_le_of_le hNleK
    have hne : N ≠ K := by
      intro heq
      exact hyN (heq ▸ hyK)
    have hcardne : Nat.card N ≠ Nat.card K := by
      intro hc
      exact hne (Subgroup.eq_of_le_of_card_ge hNleK (le_of_eq hc.symm))
    have hlt : Nat.card N < Nat.card K := Nat.lt_of_le_of_ne hcardNle hcardne
    rw [hNcard] at hlt
    exact hlt
  have hKdiv : Nat.card K ∣ 8 := by
    have h := Subgroup.card_subgroup_dvd_card K
    rwa [hP] at h
  have hKcard : Nat.card K = 4 := by
    interval_cases Nat.card K <;> (first | rfl | norm_num at hKdiv)
  let f := tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (1, (0, 0)), ?_⟩
    change tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
      (Multiplicative.ofAdd (1, (0, 0))) = x
    simp [tripleHom_ofAdd, zmod2_val_one, ZMod.val_zero, pow_one, pow_zero]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (0, (1, 0)), ?_⟩
    change tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
      (Multiplicative.ofAdd (0, (1, 0))) = y
    simp [tripleHom_ofAdd, zmod2_val_one, ZMod.val_zero, pow_one, pow_zero]
  have hzmem : z ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (0, (0, 1)), ?_⟩
    change tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
      (Multiplicative.ofAdd (0, (0, 1))) = z
    simp [tripleHom_ofAdd, zmod2_val_one, ZMod.val_zero, pow_one, pow_zero]
  have hKleR : K ≤ f.range := by
    refine (Subgroup.closure_le f.range).mpr ?_
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwx | hwy
    · rw [hwx]; exact hxmem
    · rw [hwy]; exact hymem
  have hzK : z ∉ K := fun hz => hzH (hKleH hz)
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hne : K ≠ f.range := by
      intro heq
      exact hzK (heq ▸ hzmem)
    have hle : Nat.card K ≤ Nat.card f.range := Subgroup.card_le_of_le hKleR
    have hcardne : Nat.card K ≠ Nat.card f.range := by
      intro hc
      exact hne (Subgroup.eq_of_le_of_card_ge hKleR (le_of_eq hc.symm))
    have hlt : Nat.card K < Nat.card f.range := Nat.lt_of_le_of_ne hle hcardne
    have hdiv : Nat.card f.range ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card f.range
      rwa [hP] at h
    have hle8 : Nat.card f.range ≤ 8 := Nat.le_of_dvd (by norm_num) hdiv
    have hR8 : Nat.card f.range = 8 := by
      rw [hKcard] at hlt
      interval_cases Nat.card f.range <;> (first | rfl | norm_num at hdiv)
    exact Subgroup.eq_top_of_card_eq f.range (by rw [hR8, hP])
  have hT : Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 := by
    rw [Nat.card_eq_fintype_card]; simp
  exact ⟨(MulEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [hT, hP]⟩)).symm⟩

end ExponentTwo

/-- Classification of groups of order 8. -/
theorem card_eight_classify (P : Type) [Group P] (hP : Nat.card P = 8) :
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (P ≃* DihedralGroup 4) ∨
    Nonempty (P ≃* QuaternionGroup 2) := by
  classical
  haveI : Finite P := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype P := Fintype.ofFinite P
  by_cases hcyc : IsCyclic P
  · left
    exact ⟨hP ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  · right
    by_cases hexp : ∀ x : P, x ^ 2 = 1
    · exact Or.inr (Or.inl (iso_exp2 hP hexp))
    · push_neg at hexp
      obtain ⟨x, hx2ne⟩ := hexp
      have hxne1 : x ≠ 1 := by
        intro h
        apply hx2ne
        rw [h]
        simp
      have hxord : orderOf x = 4 := by
        have hdvd : orderOf x ∣ 8 := by
          rw [← hP]; exact orderOf_dvd_natCard x
        have hne1 : orderOf x ≠ 1 := by
          intro h
          apply hxne1
          simpa [h] using pow_orderOf_eq_one x
        have hne2 : orderOf x ≠ 2 := by
          intro h
          apply hx2ne
          rw [← h]
          exact pow_orderOf_eq_one x
        have hne8 : orderOf x ≠ 8 := by
          intro h
          exact hcyc (isCyclic_of_orderOf_eq_card x (by rw [h, hP]))
        have hpos := orderOf_pos x
        have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases orderOf x
        · exact absurd rfl hne1
        · exact absurd rfl hne2
        · norm_num at hdvd
        · rfl
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd
        · exact absurd rfl hne8
      have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
      let N : Subgroup P := Subgroup.zpowers x
      have hNcard : Nat.card N = 4 := by
        dsimp [N]; rw [Nat.card_zpowers, hxord]
      have hNindex : N.index = 2 := by
        have h := Subgroup.card_mul_index N
        rw [hNcard, hP] at h
        omega
      have hNnormal : N.Normal := Subgroup.normal_of_index_eq_two hNindex
      have hyexists : ∃ y : P, y ∉ N := by
        by_contra h
        push_neg at h
        have htop : N = ⊤ := by
          rw [eq_top_iff]
          intro z hz
          exact h z
        have hcard : Nat.card N = Nat.card P := by rw [htop, Subgroup.card_top]
        omega
      obtain ⟨y, hyN⟩ := hyexists
      have hy2N : y ^ 2 ∈ N := Subgroup.sq_mem_of_index_two hNindex y
      have hy2mem := mem_zpowers_of_order_four hx4 hy2N
      have hy2 : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
        rcases hy2mem with h | h | h | h
        · exact Or.inl h
        · exfalso
          have h8 := orderOf_eq_eight_of_sq_eq hxord (Or.inl h)
          exact hcyc (isCyclic_of_orderOf_eq_card y (by rw [h8, hP]))
        · exact Or.inr h
        · exfalso
          have h8 := orderOf_eq_eight_of_sq_eq hxord (Or.inr h)
          exact hcyc (isCyclic_of_orderOf_eq_card y (by rw [h8, hP]))
      have hconjmem : y * x * y⁻¹ ∈ N :=
        hNnormal.conj_mem x (Subgroup.mem_zpowers x) y
      have hconjmem' := mem_zpowers_of_order_four hx4 hconjmem
      have hx2ord : orderOf (x ^ 2) = 2 := by
        rw [orderOf_pow, hxord]
        norm_num
      have hxinv : x⁻¹ = x ^ 3 := by
        have h0 : x ^ (4 : ℤ) = 1 := by simpa using hx4
        rw [show x⁻¹ = x ^ (-1 : ℤ) by simp, zpow_eq_zpow_emod (-1) h0]
        norm_num
      have hconj : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x⁻¹ := by
        rcases hconjmem' with h | h | h | h
        · exfalso
          have hsem : SemiconjBy y x (y * x * y⁻¹) := by
            rw [SemiconjBy]; group
          have hord := hsem.orderOf_eq
          rw [h, orderOf_one, hxord] at hord
          omega
        · exact Or.inl h
        · exfalso
          have hsem : SemiconjBy y x (y * x * y⁻¹) := by
            rw [SemiconjBy]; group
          have hord := hsem.orderOf_eq
          rw [h, hx2ord, hxord] at hord
          omega
        · right
          rw [h, hxinv]
      have hyx_of_conj : y * x * y⁻¹ = x → y * x = x * y := by
        intro h
        calc y * x = (y * x * y⁻¹) * y := by group
          _ = x * y := by rw [h]
      have hxy_of_conj : y * x * y⁻¹ = x⁻¹ → y * x = x ^ 3 * y := by
        intro h
        calc y * x = (y * x * y⁻¹) * y := by group
          _ = x⁻¹ * y := by rw [h]
          _ = x ^ 3 * y := by rw [hxinv]
      rcases hy2 with hy2 | hy2
      · rcases hconj with hconj | hconj
        · exact Or.inl ⟨iso_C4C2 x y hP hxord hyN hy2 (hyx_of_conj hconj)⟩
        · exact Or.inr (Or.inr (Or.inl ⟨iso_D8 x y hP hxord hyN hy2 (hxy_of_conj hconj)⟩))
      · rcases hconj with hconj | hconj
        · have hyx : y * x = x * y := hyx_of_conj hconj
          let z : P := y * x⁻¹
          have hzN : z ∉ N := by
            intro hz
            apply hyN
            have hy_eq : y = z * x := by
              dsimp [z]; group
            rw [hy_eq]
            exact N.mul_mem hz (Subgroup.mem_zpowers x)
          have hzx : z * x = x * z := by
            dsimp [z]
            rw [show (y * x⁻¹) * x = y by group]
            rw [show x * (y * x⁻¹) = y by
              rw [← mul_assoc, hyx.symm, mul_assoc]; simp]
          have hz2 : z ^ 2 = 1 := by
            dsimp [z]
            have hc : Commute y x := hyx
            have hinvcomm : x⁻¹ * y = y * x⁻¹ := hc.symm.inv_left.eq
            rw [pow_two]
            calc (y * x⁻¹) * (y * x⁻¹)
                = y * (x⁻¹ * (y * x⁻¹)) := by rw [mul_assoc]
              _ = y * ((x⁻¹ * y) * x⁻¹) := by rw [mul_assoc]
              _ = y * ((y * x⁻¹) * x⁻¹) := by rw [hinvcomm]
              _ = y * (y * (x⁻¹ * x⁻¹)) := by rw [mul_assoc]
              _ = (y * y) * (x⁻¹ * x⁻¹) := by rw [← mul_assoc]
              _ = x ^ 2 * (x⁻¹ * x⁻¹) := by rw [← pow_two, hy2]
              _ = x ^ 2 * (x ^ 2)⁻¹ := by rw [← pow_two, ← inv_pow]
              _ = 1 := mul_inv_cancel _
          exact Or.inl ⟨iso_C4C2 x z hP hxord hzN hz2 hzx⟩
        · exact Or.inr (Or.inr (Or.inr ⟨iso_Q8 x y hP hxord hyN hy2 (hxy_of_conj hconj)⟩))

end Census24

namespace Class24

lemma factorization_24 : Nat.factorization 24 = Nat.factorization (2 ^ 3) + Nat.factorization 3 := by
  have h := Nat.factorization_mul (a := 2 ^ 3) (b := 3) (by norm_num) (by norm_num)
  simpa using h

lemma factorization_24_three : Nat.factorization 24 3 = 1 := by
  rw [factorization_24, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 3),
    Nat.Prime.factorization_self Nat.prime_three, zero_add]

lemma factorization_24_two : Nat.factorization 24 2 = 3 := by
  rw [factorization_24, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), add_zero]

/-- Two subgroups of order 3 lying in a common subgroup of order 6 coincide. -/
lemma eq_of_card_three_le_card_six {G : Type*} [Group G] (H K L : Subgroup G)
    (hL : Nat.card ↥L = 6) (hHL : H ≤ L) (hKL : K ≤ L)
    (hH : Nat.card ↥H = 3) (hK : Nat.card ↥K = 3) : H = K := by
  by_contra hne
  haveI hLfin : Finite ↥L := Nat.finite_of_card_ne_zero (by rw [hL]; norm_num)
  haveI hHfin : Finite ↥H := Nat.finite_of_card_ne_zero (by rw [hH]; norm_num)
  haveI hKfin : Finite ↥K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have hinf : H ⊓ K = ⊥ := by
    have hdvd : Nat.card ↥(H ⊓ K) ∣ 3 := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
      rwa [hH] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact Subgroup.eq_bot_of_card_eq (H ⊓ K) h1
    · exact absurd (by
        have hle : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h3, hH])
        have hHK : H ≤ K := hle ▸ inf_le_right
        exact Subgroup.eq_of_le_of_card_ge hHK (by rw [hH, hK])) hne
  have hinj : Function.Injective (fun p : ↥H × ↥K =>
      (⟨p.1.1 * p.2.1, L.mul_mem (hHL p.1.2) (hKL p.2.2)⟩ : ↥L)) := by
    rintro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ heq
    have heq' : a1 * b1 = a2 * b2 := congrArg Subtype.val heq
    have hmem : a2⁻¹ * a1 ∈ H ⊓ K := by
      refine ⟨H.mul_mem (H.inv_mem ha2) ha1, ?_⟩
      have h1 : a2⁻¹ * a1 = b2 * b1⁻¹ := by
        calc a2⁻¹ * a1 = a2⁻¹ * (a1 * b1) * b1⁻¹ := by group
          _ = a2⁻¹ * (a2 * b2) * b1⁻¹ := by rw [heq']
          _ = b2 * b1⁻¹ := by group
      rw [h1]
      exact K.mul_mem hb2 (K.inv_mem hb1)
    rw [hinf] at hmem
    have h1 : a2⁻¹ * a1 = 1 := hmem
    have ha : a1 = a2 := by
      have h2 : a2⁻¹ * a1 = a2⁻¹ * a2 := by rw [h1, inv_mul_cancel]
      exact mul_left_cancel h2
    have hb : b1 = b2 := by
      rw [ha] at heq'
      exact mul_left_cancel heq'
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, hH, hK, hL] at hle
  norm_num at hle

/-- **Groups of order 24 with four Sylow 3-subgroups.** -/
theorem n3_four_case {G : Type} [Group G] (hG : Nat.card G = 24)
    (h4 : Nat.card (Sylow 3 G) = 4) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
      ∃ (K : Subgroup G) (_ : K.Normal), Nat.card ↥K = 2 ∧
        Nonempty (G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  letI : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let P : Sylow 3 G := Classical.arbitrary _
  have hNindex : (Subgroup.normalizer (P : Set G)).index = 4 := by
    rw [← P.card_eq_index_normalizer]
    exact h4
  have hN6 : Nat.card ↥(Subgroup.normalizer (P : Set G)) = 6 := by
    have h := Subgroup.index_mul_card (Subgroup.normalizer (P : Set G))
    rw [hNindex, hG] at h
    rw [show (24 : ℕ) = 4 * 6 by norm_num] at h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hP3 : Nat.card ↥(P : Subgroup G) = 3 := by
    rw [Sylow.card_eq_multiplicity, hG, factorization_24_three, pow_one]
  let φ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
  have hker_le : φ.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro k hk
    refine (Sylow.smul_eq_iff_mem_normalizer (g := k) (P := P)).mp ?_
    have hk1 : φ k = 1 := MonoidHom.mem_ker.mp hk
    have h : φ k P = P := by rw [hk1]; rfl
    rwa [MulAction.toPermHom_apply, MulAction.toPerm_apply] at h
  have hker_dvd : Nat.card ↥φ.ker ∣ 6 := by
    have h := Subgroup.card_dvd_of_le hker_le
    rwa [hN6] at h
  have hne3 : Nat.card ↥φ.ker ≠ 3 := by
    intro hc
    have hPeq : φ.ker = (P : Subgroup G) :=
      (eq_of_card_three_le_card_six φ.ker (P : Subgroup G)
        (Subgroup.normalizer (P : Set G)) hN6 hker_le Subgroup.le_normalizer hc hP3)
    have hPnorm : (P : Subgroup G).Normal := hPeq ▸ φ.normal_ker
    have htop : Subgroup.normalizer (P : Set G) = ⊤ := Subgroup.normalizer_eq_top (P : Subgroup G)
    have h1 : Nat.card (Sylow 3 G) = 1 := by
      rw [P.card_eq_index_normalizer, htop, Subgroup.index_top]
    rw [h1] at h4
    norm_num at h4
  have hne6 : Nat.card ↥φ.ker ≠ 6 := by
    intro hc
    have hkerN : φ.ker = Subgroup.normalizer (P : Set G) :=
      Subgroup.eq_of_le_of_card_ge hker_le (by rw [hc, hN6])
    have hPle : (P : Subgroup G) ≤ φ.ker := by
      rw [hkerN]
      exact Subgroup.le_normalizer
    have hPnorm : (P : Subgroup G).Normal := by
      rw [Subgroup.normal_iff_map_conj_eq]
      intro g
      let cg : G →* G := (MulAut.conj g).toMonoidHom
      have hmap_eq : (φ.ker).map cg = φ.ker := Subgroup.Normal.map_conj_eq (H := φ.ker) g
      have hle_map : (P : Subgroup G).map cg ≤ φ.ker := by
        have h1 : (P : Subgroup G).map cg ≤ (φ.ker).map cg := Subgroup.map_mono hPle
        rwa [hmap_eq] at h1
      have hcg : Function.Injective cg := (MulAut.conj g).injective
      have hcard_map : Nat.card ↥((P : Subgroup G).map cg) = 3 := by
        rw [Subgroup.card_map_of_injective hcg, hP3]
      have hle_map' : (P : Subgroup G).map cg ≤ Subgroup.normalizer (P : Set G) := by
        rwa [hkerN] at hle_map
      exact (eq_of_card_three_le_card_six (P : Subgroup G) ((P : Subgroup G).map cg)
        (Subgroup.normalizer (P : Set G)) hN6 Subgroup.le_normalizer hle_map' hP3 hcard_map).symm
    have htop : Subgroup.normalizer (P : Set G) = ⊤ := Subgroup.normalizer_eq_top (P : Subgroup G)
    have h1 : Nat.card (Sylow 3 G) = 1 := by
      rw [P.card_eq_index_normalizer, htop, Subgroup.index_top]
    rw [h1] at h4
    norm_num at h4
  have hle6 : Nat.card ↥φ.ker ≤ 6 := Nat.le_of_dvd (by norm_num) hker_dvd
  have hpos : 0 < Nat.card ↥φ.ker := Nat.card_pos
  have hXcard : Fintype.card (Sylow 3 G) = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact h4
  let e2 : Sylow 3 G ≃ Fin 4 := Fintype.equivFinOfCardEq hXcard
  interval_cases hk : Nat.card ↥φ.ker
  · have hker_bot : φ.ker = ⊥ := Subgroup.eq_bot_of_card_eq φ.ker hk
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    let e1 : G ≃* ↥φ.range := MonoidHom.ofInjective hinj
    have hcard_range : Nat.card ↥φ.range = 24 := by
      have h := (Nat.card_congr e1.toEquiv).symm
      rwa [hG] at h
    have hperm_card : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
      rw [Nat.card_perm, h4]
      decide
    have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq φ.range (by rw [hcard_range, hperm_card])
    exact Or.inl ⟨(e1.trans (MulEquiv.subgroupCongr htop)).trans
      (Subgroup.topEquiv.trans (Equiv.permCongrHom e2))⟩
  · have hidx : φ.ker.index = 12 := by
      have h := Subgroup.index_mul_card φ.ker
      rw [hk, hG] at h
      omega
    have hcard_range : Nat.card ↥φ.range = 12 := by
      have h1 : Nat.card ↥φ.range = Nat.card (G ⧸ φ.ker) :=
        (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv).symm
      rw [h1, ← Subgroup.index_eq_card]
      exact hidx
    have hperm_card : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
      rw [Nat.card_perm, h4]
      decide
    have hrange_index : φ.range.index = 2 := by
      have h := Subgroup.index_mul_card φ.range
      rw [hcard_range, hperm_card] at h
      omega
    have hrange : φ.range = alternatingGroup (Sylow 3 G) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_index
    exact Or.inr ⟨φ.ker, φ.normal_ker, hk, ⟨(QuotientGroup.quotientKerEquivRange φ).trans
      ((MulEquiv.subgroupCongr hrange).trans (Equiv.altCongrHom e2))⟩⟩
  · exact (hne3 rfl).elim
  · norm_num at hker_dvd
  · norm_num at hker_dvd
  · exact (hne6 rfl).elim

/-- **Groups of order 24 with a unique Sylow 3-subgroup**: `G ≅ A ⋊ B` with `A` normal of
order 3 (the Sylow 3-subgroup) and `B` a Sylow 2-subgroup of order 8. -/
theorem n3_one_semidirect {G : Type} [Group G] (hG : Nat.card G = 24)
    (h1 : Nat.card (Sylow 3 G) = 1) :
    ∃ (A B : Subgroup G) (φ : ↥B →* MulAut ↥A),
      A.Normal ∧ Nat.card ↥A = 3 ∧ Nat.card ↥B = 8 ∧
        Nonempty (G ≃* (↥A ⋊[φ] ↥B)) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  let P : Sylow 3 G := Classical.arbitrary _
  let Q : Sylow 2 G := Classical.arbitrary _
  have hcardP : Nat.card ↥(P : Subgroup G) = 3 := by
    rw [Sylow.card_eq_multiplicity, hG, factorization_24_three, pow_one]
  have hcardQ : Nat.card ↥(Q : Subgroup G) = 8 := by
    rw [Sylow.card_eq_multiplicity, hG, factorization_24_two]
    norm_num
  haveI hPN : (P : Subgroup G).Normal := by
    haveI : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Sylow.normal_of_subsingleton P
  have hcompl : (P : Subgroup G).IsComplement' (Q : Subgroup G) := by
    refine Subgroup.isComplement'_of_coprime ?_ ?_
    · rw [hcardP, hcardQ, hG]
    · rw [hcardP, hcardQ]
      norm_num
  let φ : ↥(Q : Subgroup G) →* MulAut ↥(P : Subgroup G) :=
    ((P : Subgroup G).normalizerMonoidHom).comp
      (Subgroup.inclusion ((P : Subgroup G).normalizer_eq_top ▸ le_top))
  exact ⟨(P : Subgroup G), (Q : Subgroup G), φ, hPN, hcardP, hcardQ,
    ⟨(SemidirectProduct.mulEquivSubgroup hcompl).symm⟩⟩

/-- The quotient of finite groups by isomorphism. -/
private abbrev QG := Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})

/-- The isomorphism class of a finite group. -/
private noncomputable def cls (G : FiniteGrp.{0}) : QG :=
  Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G

/-- **Assembly step for `g 24 ≤ K`.** -/
theorem g24_le_of_cover (S : Set QG) (hS : S.Finite) {K : ℕ} (hK : S.ncard ≤ K)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 24 → cls G ∈ S) : Erdos1160.g 24 ≤ K := by
  classical
  have hsub : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 24}) ⊆ S := by
    rintro _ ⟨G, hG, rfl⟩
    exact hcover G hG
  have hfin : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 24}).ncard ≤ S.ncard :=
    Set.ncard_le_ncard hsub hS
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 24}).ncard ≤ K
  exact hfin.trans hK

/-- Variant of `g24_le_of_cover` for a candidate *family* indexed by a finite type. -/
theorem g24_le_of_family {ι : Type} [Finite ι] (f : ι → QG)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 24 → ∃ i, cls G = f i) :
    Erdos1160.g 24 ≤ Nat.card ι := by
  classical
  refine g24_le_of_cover (Set.range f) (Set.finite_range f) ?_ ?_
  · rw [show Set.range f = f '' (Set.univ : Set ι) by simp, ← Set.ncard_univ (α := ι)]
    exact Set.ncard_image_le
  · intro G hG
    obtain ⟨i, hi⟩ := hcover G hG
    exact ⟨i, hi.symm⟩

end Class24

open DihedralGroup QuaternionGroup

namespace Census24
open DihedralGroup QuaternionGroup


private abbrev C3 := Multiplicative (ZMod 3)

private noncomputable def invAutC3 : MulAut C3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by
    show (x * y)⁻¹ = x⁻¹ * y⁻¹
    rw [mul_inv_rev]
    exact mul_comm _ _

theorem mulAut_C3_eq_one_or_inv (a : MulAut C3) : a = 1 ∨ a = invAutC3 := by
  revert a
  decide

lemma invAutC3_mul_self : invAutC3 * invAutC3 = 1 := by
  refine MulEquiv.ext (fun x => ?_)
  show (x⁻¹)⁻¹ = x
  exact inv_inv x

lemma invAutC3_ne_one : invAutC3 ≠ 1 := by
  intro h
  have h1 := congrArg (fun e : MulAut C3 => e (Multiplicative.ofAdd (1 : ZMod 3))) h
  revert h1
  decide

lemma orderOf_invAutC3 : orderOf invAutC3 = 2 :=
  orderOf_eq_prime invAutC3_mul_self invAutC3_ne_one

lemma invAutC3_pow (k : ℕ) : invAutC3 ^ k = if k % 2 = 0 then 1 else invAutC3 := by
  conv_lhs => rw [← pow_mod_orderOf, orderOf_invAutC3]
  have h2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h2 with h | h <;> simp [h]

private instance instFintypeSemidirect {N G : Type} [Group N] [Group G] (φ : G →* MulAut N)
    [Fintype N] [Fintype G] : Fintype (SemidirectProduct N G φ) :=
  Fintype.ofEquiv (N × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.1, s.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- D8 hom with kernel `V4 = ⟨r², s⟩`. -/
private noncomputable def psiD8 : DihedralGroup 4 →* MulAut C3 where
  toFun x := match x with
    | r i => if (i.val % 2 = 0) then 1 else invAutC3
    | sr j => if (j.val % 2 = 0) then 1 else invAutC3
  map_one' := by decide
  map_mul' x y := by revert x y; decide

/-- D8 hom with kernel `⟨r⟩` (only the reflections act). -/
private noncomputable def psiD8b : DihedralGroup 4 →* MulAut C3 where
  toFun x := match x with
    | r _ => 1
    | sr _ => invAutC3
  map_one' := by decide
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

/-- The automorphism `r ↦ r`, `s ↦ rs` of `D8`. -/
private noncomputable def dbeta : MulAut (DihedralGroup 4) where
  toFun x := match x with
    | r i => r i
    | sr j => sr (j - 1)
  invFun x := match x with
    | r i => r i
    | sr j => sr (j + 1)
  left_inv x := by rcases x with i | i <;> revert i <;> decide
  right_inv x := by rcases x with i | i <;> revert i <;> decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

/-- Q8 hom with kernel `⟨a 1⟩`. -/
private noncomputable def psiQ8 : QuaternionGroup 2 →* MulAut C3 where
  toFun x := match x with
    | a _ => 1
    | xa _ => invAutC3
  map_one' := by decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

/-- `A ↦ X`, `X ↦ A⁻¹` on Q8 (maps `⟨X⟩` to `⟨A⟩`). -/
private noncomputable def qgammaHom : QuaternionGroup 2 →* QuaternionGroup 2 where
  toFun x := match x with
    | a i => if i.val % 2 = 0 then a i else xa (i - 1)
    | xa i => if i.val % 2 = 0 then a (i + 3) else xa i
  map_one' := by decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

private noncomputable def qgamma : MulAut (QuaternionGroup 2) :=
  MulEquiv.ofBijective qgammaHom (by
    have hinj : Function.Injective qgammaHom := by
      rintro (i | i) (j | j) h <;> revert i j h <;> decide
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

/-- `A ↦ AX`, `X ↦ X` on Q8 (maps `⟨AX⟩` to `⟨A⟩`). -/
private noncomputable def qepsHom : QuaternionGroup 2 →* QuaternionGroup 2 where
  toFun x := match x with
    | a i => if i.val % 2 = 0 then a i else xa (4 - i)
    | xa i => if i.val % 2 = 0 then xa i else a (2 - i)
  map_one' := by decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

private noncomputable def qeps : MulAut (QuaternionGroup 2) :=
  MulEquiv.ofBijective qepsHom (by
    have hinj : Function.Injective qepsHom := by
      rintro (i | i) (j | j) h <;> revert i j h <;> decide
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

lemma d8_val_r (ψ : DihedralGroup 4 →* MulAut C3) (i : ZMod 4) :
    ψ (r i) = (ψ (r 1)) ^ i.val := by
  conv_lhs => rw [show r i = (r 1 : DihedralGroup 4) ^ i.val by
    rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]]
  rw [map_pow]

lemma d8_val_sr (ψ : DihedralGroup 4 →* MulAut C3) (j : ZMod 4) :
    ψ (sr j) = ψ (sr 0) * (ψ (r 1)) ^ j.val := by
  conv_lhs => rw [show sr j = (sr 0 : DihedralGroup 4) * (r 1) ^ j.val by
    rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]]
  rw [map_mul, map_pow]

lemma q8_val_a (ψ : QuaternionGroup 2 →* MulAut C3) (i : ZMod 4) :
    ψ (a i) = (ψ (a 1)) ^ i.val := by
  conv_lhs => rw [show a i = (a 1 : QuaternionGroup 2) ^ i.val by
    rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]]
  rw [map_pow]

lemma q8_val_xa (ψ : QuaternionGroup 2 →* MulAut C3) (j : ZMod 4) :
    ψ (xa j) = ψ (xa 0) * (ψ (a 1)) ^ j.val := by
  conv_lhs => rw [show xa j = (xa 0 : QuaternionGroup 2) * (a 1) ^ j.val by
    rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]]
  rw [map_mul, map_pow]



open SemidirectProduct in
theorem d8_psi_classify (ψ : DihedralGroup 4 →* MulAut C3) :
    Nonempty (C3 ⋊[ψ] DihedralGroup 4 ≃* (C3 × DihedralGroup 4)) ∨
    Nonempty (C3 ⋊[ψ] DihedralGroup 4 ≃* (C3 ⋊[psiD8b] DihedralGroup 4)) ∨
    Nonempty (C3 ⋊[ψ] DihedralGroup 4 ≃* (C3 ⋊[psiD8] DihedralGroup 4)) := by
  obtain hε | hε := mulAut_C3_eq_one_or_inv (ψ (DihedralGroup.r 1))
  · obtain hδ | hδ := mulAut_C3_eq_one_or_inv (ψ (DihedralGroup.sr 0))
    · have h1 : ψ = 1 := by
        refine MonoidHom.ext (fun x => ?_)
        rcases x with i | i
        · rw [d8_val_r, hε, one_pow]
          rfl
        · rw [d8_val_sr, hε, hδ, one_pow, mul_one]
          rfl
      exact Or.inl ⟨h1 ▸ SemidirectProduct.mulEquivProd⟩
    · have h1 : ψ = psiD8b := by
        refine MonoidHom.ext (fun x => ?_)
        rcases x with i | i
        · rw [d8_val_r, hε, one_pow]
          rfl
        · rw [d8_val_sr, hε, hδ, one_pow, mul_one]
          rfl
      exact Or.inr (Or.inl ⟨h1 ▸ MulEquiv.refl _⟩)
  · obtain hδ | hδ := mulAut_C3_eq_one_or_inv (ψ (DihedralGroup.sr 0))
    · have h1 : ψ = psiD8 := by
        refine MonoidHom.ext (fun x => ?_)
        rcases x with i | i
        · rw [d8_val_r, hε, invAutC3_pow]
          simp [psiD8]
        · rw [d8_val_sr, hε, hδ]
          simp only [invAutC3_pow, one_pow, one_mul]
          simp [psiD8]
      exact Or.inr (Or.inr ⟨h1 ▸ MulEquiv.refl _⟩)
    · have hcomp : ∀ g : DihedralGroup 4, ψ g = psiD8 (dbeta.symm g) := by
        intro g
        rcases g with i | i
        · rw [d8_val_r, hε, invAutC3_pow]
          revert i
          decide
        · rw [d8_val_sr, hε, hδ]
          simp only [invAutC3_pow, one_mul]
          revert i
          decide
      refine Or.inr (Or.inr ⟨SemidirectProduct.congr (MulEquiv.refl C3) dbeta.symm ?_⟩)
      intro g
      have h1 : (ψ g).trans (MulEquiv.refl C3) = ψ g := by ext x; rfl
      have h2 : (MulEquiv.refl C3).trans (psiD8 (dbeta.symm g)) = psiD8 (dbeta.symm g) := by
        ext x; rfl
      rw [h1, h2]
      exact hcomp g

open SemidirectProduct in
theorem q8_psi_classify (ψ : QuaternionGroup 2 →* MulAut C3) :
    Nonempty (C3 ⋊[ψ] QuaternionGroup 2 ≃* (C3 × QuaternionGroup 2)) ∨
    Nonempty (C3 ⋊[ψ] QuaternionGroup 2 ≃* (C3 ⋊[psiQ8] QuaternionGroup 2)) := by
  obtain hε | hε := mulAut_C3_eq_one_or_inv (ψ (QuaternionGroup.a 1))
  · obtain hδ | hδ := mulAut_C3_eq_one_or_inv (ψ (QuaternionGroup.xa 0))
    · have h1 : ψ = 1 := by
        refine MonoidHom.ext (fun x => ?_)
        rcases x with i | i
        · rw [q8_val_a, hε, one_pow]
          rfl
        · rw [q8_val_xa, hε, hδ, one_pow, mul_one]
          rfl
      exact Or.inl ⟨h1 ▸ SemidirectProduct.mulEquivProd⟩
    · have h1 : ψ = psiQ8 := by
        refine MonoidHom.ext (fun x => ?_)
        rcases x with i | i
        · rw [q8_val_a, hε, one_pow]
          rfl
        · rw [q8_val_xa, hε, hδ, one_pow, mul_one]
          rfl
      exact Or.inr ⟨h1 ▸ MulEquiv.refl _⟩
  · obtain hδ | hδ := mulAut_C3_eq_one_or_inv (ψ (QuaternionGroup.xa 0))
    · have hcomp : ∀ g : QuaternionGroup 2, ψ g = psiQ8 (qgamma g) := by
        intro g
        rcases g with i | i
        · rw [q8_val_a, hε, invAutC3_pow]
          revert i
          decide
        · rw [q8_val_xa, hε, hδ]
          simp only [invAutC3_pow, one_pow, one_mul]
          revert i
          decide
      refine Or.inr ⟨SemidirectProduct.congr (MulEquiv.refl C3) qgamma ?_⟩
      intro g
      have h1 : (ψ g).trans (MulEquiv.refl C3) = ψ g := by ext x; rfl
      have h2 : (MulEquiv.refl C3).trans (psiQ8 (qgamma g)) = psiQ8 (qgamma g) := by
        ext x; rfl
      rw [h1, h2]
      exact hcomp g
    · have hcomp : ∀ g : QuaternionGroup 2, ψ g = psiQ8 (qeps g) := by
        intro g
        rcases g with i | i
        · rw [q8_val_a, hε, invAutC3_pow]
          revert i
          decide
        · rw [q8_val_xa, hε, hδ]
          simp only [invAutC3_pow, one_pow, one_mul]
          revert i
          decide
      refine Or.inr ⟨SemidirectProduct.congr (MulEquiv.refl C3) qeps ?_⟩
      intro g
      have h1 : (ψ g).trans (MulEquiv.refl C3) = ψ g := by ext x; rfl
      have h2 : (MulEquiv.refl C3).trans (psiQ8 (qeps g)) = psiQ8 (qeps g) := by
        ext x; rfl
      rw [h1, h2]
      exact hcomp g



private abbrev P4 := Multiplicative (ZMod 4 × ZMod 2)
private abbrev P8 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

lemma autC3_pow_val {a : MulAut C3} (ha : a = 1 ∨ a = invAutC3) (k : ℕ) :
    a ^ k = if k % 2 = 0 then 1 else a := by
  rcases ha with h | h
  · rw [h, one_pow]
    by_cases hk : k % 2 = 0 <;> simp [hk]
  · rw [h, invAutC3_pow]

lemma c8_val (ψ : Multiplicative (ZMod 8) →* MulAut C3) (i : ZMod 8) :
    ψ (Multiplicative.ofAdd i) = (ψ (Multiplicative.ofAdd 1)) ^ i.val := by
  conv_lhs => rw [show Multiplicative.ofAdd i
      = (Multiplicative.ofAdd (1 : ZMod 8)) ^ i.val by revert i; decide]
  rw [map_pow]

lemma c8_val' (ψ : Multiplicative (ZMod 8) →* MulAut C3) (x : Multiplicative (ZMod 8)) :
    ψ x = (ψ (Multiplicative.ofAdd 1)) ^ (Multiplicative.toAdd x).val :=
  c8_val ψ (Multiplicative.toAdd x)

lemma c4c2_val (ψ : P4 →* MulAut C3) (i : ZMod 4) (j : ZMod 2) :
    ψ (Multiplicative.ofAdd (i, j))
      = (ψ (Multiplicative.ofAdd (1, 0))) ^ i.val * (ψ (Multiplicative.ofAdd (0, 1))) ^ j.val := by
  conv_lhs => rw [show Multiplicative.ofAdd (i, j)
      = (Multiplicative.ofAdd ((1, 0) : ZMod 4 × ZMod 2)) ^ i.val
        * (Multiplicative.ofAdd ((0, 1) : ZMod 4 × ZMod 2)) ^ j.val by revert i j; decide]
  rw [map_mul, map_pow, map_pow]

lemma c2c2c2_val (ψ : P8 →* MulAut C3) (i j k : ZMod 2) :
    ψ (Multiplicative.ofAdd (i, j, k))
      = (ψ (Multiplicative.ofAdd ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2))) ^ i.val
        * (ψ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) ^ j.val
        * (ψ (Multiplicative.ofAdd ((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2))) ^ k.val := by
  conv_lhs => rw [show Multiplicative.ofAdd (i, j, k)
      = (Multiplicative.ofAdd ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)) ^ i.val
        * (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)) ^ j.val
        * (Multiplicative.ofAdd ((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2)) ^ k.val by
    revert i j k; decide]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow]

/-- The four homs `C₄ × C₂ → Aut(C₃)`. -/
private noncomputable def psiP (b1 b2 : Bool) : P4 →* MulAut C3 where
  toFun x := if ((if b1 then (Multiplicative.toAdd x).1.val else 0) +
                (if b2 then (Multiplicative.toAdd x).2.val else 0)) % 2 = 1
              then invAutC3 else 1
  map_one' := by revert b1 b2; decide
  map_mul' x y := by
    rcases x with ⟨i, j⟩
    rcases y with ⟨k, l⟩
    revert b1 b2 i j k l
    decide

/-- The eight homs `C₂ × C₂ × C₂ → Aut(C₃)`. -/
private noncomputable def psiQ (b1 b2 b3 : Bool) : P8 →* MulAut C3 where
  toFun x := if ((if b1 then (Multiplicative.toAdd x).1.val else 0) +
                (if b2 then (Multiplicative.toAdd x).2.1.val else 0) +
                (if b3 then (Multiplicative.toAdd x).2.2.val else 0)) % 2 = 1
              then invAutC3 else 1
  map_one' := by revert b1 b2 b3; decide
  map_mul' x y := by
    rcases x with ⟨i, j, k⟩
    rcases y with ⟨l, m, n⟩
    revert b1 b2 b3 i j k l m n
    decide




/-- The nontrivial hom `C₈ →* Aut(C₃)`. -/
private noncomputable def psi8 : Multiplicative (ZMod 8) →* MulAut C3 where
  toFun x := if (Multiplicative.toAdd x).val % 2 = 0 then 1 else invAutC3
  map_one' := by decide
  map_mul' x y := by revert x y; decide

open SemidirectProduct in
theorem c8_psi_classify (ψ : Multiplicative (ZMod 8) →* MulAut C3) :
    Nonempty (C3 ⋊[ψ] Multiplicative (ZMod 8) ≃* (C3 × Multiplicative (ZMod 8))) ∨
    Nonempty (C3 ⋊[ψ] Multiplicative (ZMod 8) ≃* (C3 ⋊[psi8] Multiplicative (ZMod 8))) := by
  obtain h | h := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd 1))
  · have h1 : ψ = 1 := by
      refine MonoidHom.ext (fun x => ?_)
      rw [c8_val', h, one_pow, MonoidHom.one_apply]
    exact Or.inl ⟨h1 ▸ SemidirectProduct.mulEquivProd⟩
  · have h1 : ψ = psi8 := by
      refine MonoidHom.ext (fun x => ?_)
      rw [c8_val', h, invAutC3_pow]
      rfl
    exact Or.inr ⟨h1 ▸ MulEquiv.refl _⟩

open SemidirectProduct in
theorem c4c2_psi_classify (ψ : P4 →* MulAut C3) :
    Nonempty (C3 ⋊[ψ] P4 ≃* (C3 × P4)) ∨
    Nonempty (C3 ⋊[ψ] P4 ≃* (C3 ⋊[psiP true false] P4)) ∨
    Nonempty (C3 ⋊[ψ] P4 ≃* (C3 ⋊[psiP false true] P4)) ∨
    Nonempty (C3 ⋊[ψ] P4 ≃* (C3 ⋊[psiP true true] P4)) := by
  obtain h1 | h1 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (1, 0)))
  · obtain h2 | h2 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 1)))
    · have hψ : ψ = 1 := by
        refine MonoidHom.ext (fun x => ?_)
        obtain ⟨i, j, rfl⟩ : ∃ i j, x = Multiplicative.ofAdd (i, j) :=
          ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2, rfl⟩
        rw [c4c2_val, h1, h2]
        simp
      exact Or.inl ⟨hψ ▸ SemidirectProduct.mulEquivProd⟩
    · have hψ : ψ = psiP false true := by
        refine MonoidHom.ext (fun x => ?_)
        obtain ⟨i, j, rfl⟩ : ∃ i j, x = Multiplicative.ofAdd (i, j) :=
          ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2, rfl⟩
        rw [c4c2_val, h1, h2]
        simp only [one_pow, invAutC3_pow]
        revert i j
        decide
      exact Or.inr (Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩)))
  · obtain h2 | h2 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 1)))
    · have hψ : ψ = psiP true false := by
        refine MonoidHom.ext (fun x => ?_)
        obtain ⟨i, j, rfl⟩ : ∃ i j, x = Multiplicative.ofAdd (i, j) :=
          ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2, rfl⟩
        rw [c4c2_val, h1, h2]
        simp only [one_pow, invAutC3_pow]
        revert i j
        decide
      exact Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩))
    · have hψ : ψ = psiP true true := by
        refine MonoidHom.ext (fun x => ?_)
        obtain ⟨i, j, rfl⟩ : ∃ i j, x = Multiplicative.ofAdd (i, j) :=
          ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2, rfl⟩
        rw [c4c2_val, h1, h2]
        simp only [one_pow, invAutC3_pow]
        revert i j
        decide
      exact Or.inr (Or.inr (Or.inr (⟨hψ ▸ MulEquiv.refl _⟩)))

open SemidirectProduct in
theorem c2c2c2_psi_classify (ψ : P8 →* MulAut C3) :
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 × P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ true false false] P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ false true false] P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ false false true] P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ true true false] P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ true false true] P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ false true true] P8)) ∨
    Nonempty (C3 ⋊[ψ] P8 ≃* (C3 ⋊[psiQ true true true] P8)) := by
  obtain h1 | h1 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (1, 0, 0)))
  · obtain h2 | h2 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 1, 0)))
    · obtain h3 | h3 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 0, 1)))
      · have hψ : ψ = 1 := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp
        exact Or.inl ⟨hψ ▸ SemidirectProduct.mulEquivProd⟩
      · have hψ : ψ = psiQ false false true := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩))))
    · obtain h3 | h3 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 0, 1)))
      · have hψ : ψ = psiQ false true false := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩)))
      · have hψ : ψ = psiQ false true true := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩)))))))
  · obtain h2 | h2 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 1, 0)))
    · obtain h3 | h3 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 0, 1)))
      · have hψ : ψ = psiQ true false false := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩))
      · have hψ : ψ = psiQ true false true := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩))))))
    · obtain h3 | h3 := mulAut_C3_eq_one_or_inv (ψ (Multiplicative.ofAdd (0, 0, 1)))
      · have hψ : ψ = psiQ true true false := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hψ ▸ MulEquiv.refl _⟩)))))
      · have hψ : ψ = psiQ true true true := by
          refine MonoidHom.ext (fun x => ?_)
          obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = Multiplicative.ofAdd (i, j, k) :=
            ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.1,
              (Multiplicative.toAdd x).2.2, rfl⟩
          rw [c2c2c2_val, h1, h2, h3]
          simp only [one_pow, invAutC3_pow]
          revert i j k
          decide
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hψ ▸ MulEquiv.refl _⟩)))))))




/-! ### The `SL(2,3)` model as `Q₈ ⋊ C₃` -/

/-- The order-3 automorphism of `Q₈` cycling `A ↦ X ↦ AX ↦ A`. -/
private noncomputable def qalphaHom : QuaternionGroup 2 →* QuaternionGroup 2 where
  toFun x := match x with
    | a i => if i.val % 2 = 0 then a i else xa (i - 1)
    | xa i => if i.val % 2 = 0 then xa (i + 3) else a (i - 2)
  map_one' := by decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

private noncomputable def qalpha : MulAut (QuaternionGroup 2) :=
  MulEquiv.ofBijective qalphaHom (by
    have hinj : Function.Injective qalphaHom := by
      rintro (i | i) (j | j) h <;> revert i j h <;> decide
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

/-- The action of `C₃` on `Q₈` with image of order 3. -/
private noncomputable def psiSlFun (x : Multiplicative (ZMod 3)) : MulAut (QuaternionGroup 2) :=
  match (Multiplicative.toAdd x).val with
  | 0 => 1
  | 1 => qalpha
  | _ => qalpha * qalpha

lemma psiSlFun_one : psiSlFun 1 = 1 := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with i | i <;> revert i <;> decide

lemma psiSlFun_mul (x y : Multiplicative (ZMod 3)) :
    psiSlFun (x * y) = psiSlFun x * psiSlFun y := by
  have key : ∀ (a b : Multiplicative (ZMod 3)) (z : QuaternionGroup 2),
      psiSlFun (a * b) z = (psiSlFun a * psiSlFun b) z := by
    rintro ⟨a⟩ ⟨b⟩ (i | i) <;> revert a b i <;> decide
  exact MulEquiv.ext (fun z => key x y z)

private noncomputable def psiSl : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) where
  toFun := psiSlFun
  map_one' := psiSlFun_one
  map_mul' := psiSlFun_mul

/-- `SL(2,3)` presented as `Q₈ ⋊ C₃`. -/
private abbrev SL23 := QuaternionGroup 2 ⋊[psiSl] Multiplicative (ZMod 3)


/-! ## Part 4: candidate classes and the cover -/

/-- The 22 candidate isomorphism classes of groups of order 24 used by the cover. -/
private noncomputable def cand : Fin 22 → Class24.QG
  | ⟨0, _⟩ => Class24.cls (FiniteGrp.of (C3 × Multiplicative (ZMod 8)))
  | ⟨1, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psi8] Multiplicative (ZMod 8)))
  | ⟨2, _⟩ => Class24.cls (FiniteGrp.of (C3 × P4))
  | ⟨3, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiP true false] P4))
  | ⟨4, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiP false true] P4))
  | ⟨5, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiP true true] P4))
  | ⟨6, _⟩ => Class24.cls (FiniteGrp.of (C3 × P8))
  | ⟨7, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ true false false] P8))
  | ⟨8, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ false true false] P8))
  | ⟨9, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ false false true] P8))
  | ⟨10, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ true true false] P8))
  | ⟨11, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ true false true] P8))
  | ⟨12, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ false true true] P8))
  | ⟨13, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ true true true] P8))
  | ⟨14, _⟩ => Class24.cls (FiniteGrp.of (C3 × DihedralGroup 4))
  | ⟨15, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiD8b] DihedralGroup 4))
  | ⟨16, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiD8] DihedralGroup 4))
  | ⟨17, _⟩ => Class24.cls (FiniteGrp.of (C3 × QuaternionGroup 2))
  | ⟨18, _⟩ => Class24.cls (FiniteGrp.of (C3 ⋊[psiQ8] QuaternionGroup 2))
  | ⟨19, _⟩ => Class24.cls (FiniteGrp.of (Equiv.Perm (Fin 4)))
  | ⟨20, _⟩ => Class24.cls (FiniteGrp.of (Multiplicative (ZMod 2) × ↥(alternatingGroup (Fin 4))))
  | ⟨21, _⟩ => Class24.cls (FiniteGrp.of (SL23))
  | ⟨_ + 22, h⟩ => absurd h (by omega)

/-- The two external inputs of the order-24 census, as explicit hypotheses.

* `h8c` is the classification of groups of order 8 into the five standard types.
* `h4c` is the dichotomy for a central extension of `A₄` by `C₂`: if `K ◁ G` has order 2 and
  `G ⧸ K ≃* A₄` (with `|G| = 24`) then `G ≃* C₂ × A₄` or `G ≃* SL(2,3)`.

With these two in hand the census is complete; see `g24_le_22`. -/
private structure Order8Input : Prop where
  classify : ∀ (P : Type) [Group P], Nat.card P = 8 →
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (P ≃* DihedralGroup 4) ∨
    Nonempty (P ≃* QuaternionGroup 2)

/-- The `A₄`-by-`C₂` dichotomy for groups of order 24. -/
private structure A4ExtensionInput : Prop where
  dichotomy : ∀ (G : Type) [Group G], Nat.card G = 24 → ∀ (K : Subgroup G) [K.Normal],
    Nat.card ↥K = 2 → Nonempty (G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) →
    Nonempty (G ≃* (Multiplicative (ZMod 2) × ↥(alternatingGroup (Fin 4)))) ∨
    Nonempty (G ≃* SL23)

/-- The `n₃ = 1` branch: every group of order 24 whose Sylow 3-subgroup is normal is isomorphic to
one of the candidates `0, …, 18`. -/
theorem n3_one_cover (h8 : Order8Input) (G : FiniteGrp.{0}) (hG : Nat.card G = 24)
    (h1 : Nat.card (Sylow 3 G) = 1) : ∃ i, Class24.cls G = cand i := by
  classical
  obtain ⟨A, B, φ, hAnorm, hAcard, hBcard, ⟨eG⟩⟩ := Class24.n3_one_semidirect (G := G) hG h1
  haveI : Fintype ↥A := Fintype.ofFinite _
  have hAc : IsCyclic ↥A := isCyclic_of_prime_card hAcard
  have eA : ↥A ≃* C3 := (hAcard ▸ zmodCyclicMulEquiv hAc).symm
  rcases h8.classify ↥B hBcard with hE | hE | hE | hE | hE
  · obtain ⟨eB⟩ := hE
    -- `B ≃* Multiplicative (ZMod 8)`
    let ψ : Multiplicative (ZMod 8) →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eA) (φ.comp eB.symm.toMonoidHom)
    have e2 : (↥A ⋊[φ] ↥B) ≃* (C3 ⋊[ψ] Multiplicative (ZMod 8)) :=
      SemidirectProduct.congr' (φ₁ := φ) eA eB
    rcases c8_psi_classify ψ with hL | hL
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨0, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 × Multiplicative (ZMod 8))) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨1, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psi8] Multiplicative (ZMod 8))) (eG.trans (e2.trans e3)))
  · obtain ⟨eB⟩ := hE
    -- `B ≃* Multiplicative (ZMod 4 × ZMod 2)`
    let ψ : Multiplicative (ZMod 4 × ZMod 2) →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eA) (φ.comp eB.symm.toMonoidHom)
    have e2 : (↥A ⋊[φ] ↥B) ≃* (C3 ⋊[ψ] Multiplicative (ZMod 4 × ZMod 2)) :=
      SemidirectProduct.congr' (φ₁ := φ) eA eB
    rcases c4c2_psi_classify ψ with hL | hL | hL | hL
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨2, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 × P4)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨3, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiP true false] P4)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨4, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiP false true] P4)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨5, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiP true true] P4)) (eG.trans (e2.trans e3)))
  · obtain ⟨eB⟩ := hE
    -- `B ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`
    let ψ : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eA) (φ.comp eB.symm.toMonoidHom)
    have e2 : (↥A ⋊[φ] ↥B) ≃* (C3 ⋊[ψ] Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :=
      SemidirectProduct.congr' (φ₁ := φ) eA eB
    rcases c2c2c2_psi_classify ψ with hL | hL | hL | hL | hL | hL | hL | hL
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨6, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 × P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨7, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ true false false] P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨8, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ false true false] P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨9, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ false false true] P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨10, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ true true false] P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨11, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ true false true] P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨12, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ false true true] P8)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨13, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ true true true] P8)) (eG.trans (e2.trans e3)))
  · obtain ⟨eB⟩ := hE
    -- `B ≃* DihedralGroup 4`
    let ψ : DihedralGroup 4 →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eA) (φ.comp eB.symm.toMonoidHom)
    have e2 : (↥A ⋊[φ] ↥B) ≃* (C3 ⋊[ψ] DihedralGroup 4) :=
      SemidirectProduct.congr' (φ₁ := φ) eA eB
    rcases d8_psi_classify ψ with hL | hL | hL
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨14, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 × DihedralGroup 4)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨15, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiD8b] DihedralGroup 4)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨16, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiD8] DihedralGroup 4)) (eG.trans (e2.trans e3)))
  · obtain ⟨eB⟩ := hE
    -- `B ≃* QuaternionGroup 2`
    let ψ : QuaternionGroup 2 →* MulAut C3 :=
      MonoidHom.comp (MulAut.congr eA) (φ.comp eB.symm.toMonoidHom)
    have e2 : (↥A ⋊[φ] ↥B) ≃* (C3 ⋊[ψ] QuaternionGroup 2) :=
      SemidirectProduct.congr' (φ₁ := φ) eA eB
    rcases q8_psi_classify ψ with hL | hL
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨17, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 × QuaternionGroup 2)) (eG.trans (e2.trans e3)))
    · obtain ⟨e3⟩ := hL
      refine ⟨⟨18, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (C3 ⋊[psiQ8] QuaternionGroup 2)) (eG.trans (e2.trans e3)))

/-- The `n₃ = 4` branch: every group of order 24 with four Sylow 3-subgroups is isomorphic to
`S₄`, `C₂ × A₄` or `SL(2,3)`. -/
theorem n3_four_cover (h4 : A4ExtensionInput) (G : FiniteGrp.{0}) (hG : Nat.card G = 24)
    (h4n : Nat.card (Sylow 3 G) = 4) : ∃ i, Class24.cls G = cand i := by
  classical
  rcases Class24.n3_four_case hG h4n with h | ⟨K, hK, hK2, h⟩
  · obtain ⟨e⟩ := h
    refine ⟨⟨19, by norm_num⟩, ?_⟩
    exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
      (G := G) (H := FiniteGrp.of (Equiv.Perm (Fin 4))) e)
  · obtain ⟨e⟩ := h
    haveI := hK
    rcases h4.dichotomy G hG K hK2 ⟨e⟩ with hC | hC
    · obtain ⟨e2⟩ := hC
      refine ⟨⟨20, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of (Multiplicative (ZMod 2) ×
          ↥(alternatingGroup (Fin 4)))) e2)
    · obtain ⟨e2⟩ := hC
      refine ⟨⟨21, by norm_num⟩, ?_⟩
      exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (G := G) (H := FiniteGrp.of SL23) e2)

/-- **The order-24 census**: every group of order 24 is isomorphic to one of the 22 candidates. -/
theorem class24 (h8 : Order8Input) (h4 : A4ExtensionInput) (G : FiniteGrp.{0})
    (hG : Nat.card G = 24) : ∃ i, Class24.cls G = cand i := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let P : Sylow 3 G := Classical.arbitrary _
  have hcardP : Nat.card ↥(P : Subgroup G) = 3 := by
    rw [Sylow.card_eq_multiplicity, hG, Class24.factorization_24_three, pow_one]
  have hidx : (P : Subgroup G).index = 8 := by
    have h := Subgroup.index_mul_card (H := (P : Subgroup G))
    rw [hG] at h
    change (P : Subgroup G).index * Nat.card ↥(P : Subgroup G) = 24 at h
    rw [hcardP] at h
    omega
  have hdvd : Nat.card (Sylow 3 G) ∣ 8 := by
    have h := Sylow.card_dvd_index P
    rwa [hidx] at h
  have hn3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have hle : Nat.card (Sylow 3 G) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    have hmod : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have h2 : Nat.card (Sylow 3 G) ≠ 2 := by
      intro h
      rw [h] at hmod
      norm_num at hmod
    have h8' : Nat.card (Sylow 3 G) ≠ 8 := by
      intro h
      rw [h] at hmod
      norm_num at hmod
    have h7 : Nat.card (Sylow 3 G) ≠ 7 := by
      intro h
      rw [h] at hdvd
      norm_num at hdvd
    omega
  rcases hn3 with h1 | h4n
  · exact n3_one_cover h8 G hG h1
  · exact n3_four_cover h4 G hG h4n

/-- **`Erdos1160.g 24 ≤ 22`**, conditional on the two external inputs.

Paired with the inherited lower bound `23 ≤ Erdos1160.g 32` (worker `sw-cm5.9.2.7`,
`OMA.R_Erdos1160_g32.k_le_g32_23`) this gives `Erdos1160.g 24 ≤ Erdos1160.g 32`, the middle
conjunct of `Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3`. -/
theorem g24_le_22 (h8 : Order8Input) (h4 : A4ExtensionInput) : Erdos1160.g 24 ≤ 22 := by
  have h := Class24.g24_le_of_family cand (class24 h8 h4)
  simpa using h

/-- The order-8 input, discharged (`card_eight_classify`, worker `sw-pml.2.4.1.1`). -/
theorem order8_classify_input : Order8Input := ⟨card_eight_classify⟩

/-- The `n₃ = 1` branch of the order-24 census, **unconditionally**. -/
theorem n3_one_cover' (G : FiniteGrp.{0}) (hG : Nat.card G = 24)
    (h1 : Nat.card (Sylow 3 G) = 1) : ∃ i, Class24.cls G = cand i :=
  n3_one_cover order8_classify_input G hG h1

/-- **`Erdos1160.g 24 ≤ 22`**, conditional only on the `A₄`-by-`C₂` dichotomy. -/
theorem g24_le_22_of (h4 : A4ExtensionInput) : Erdos1160.g 24 ≤ 22 :=
  g24_le_22 order8_classify_input h4

end Census24


namespace A4D
/-
# The `n₃ = 4` branch of the order-24 census: central extensions of `A₄` by `C₂`

If `|G| = 24` and `G` has a normal subgroup `K` of order 2 with `G ⧸ K ≃* A₄`, then
`G ≃* C₂ × A₄` or `G ≃* SL(2,3)`.

The model of `SL(2,3)` as `Q₈ ⋊ C₃` (`qalpha`, `psiSlFun`, `psiSl`, `SL23`) is copied verbatim
from `sw-pml.2.4.1`'s `lean/census24.lean`.
-/

open Equiv QuaternionGroup DihedralGroup


namespace Census24

/-- `C₂ × A₄`. -/
private abbrev C2A4 : Type := Multiplicative (ZMod 2) × ↥(alternatingGroup (Fin 4))

/-! ## The model `SL(2,3) = Q₈ ⋊ C₃` (copied from `sw-pml.2.4.1`) -/


/-- The order-3 automorphism of `Q₈` cycling `A ↦ X ↦ AX ↦ A`. -/
private noncomputable def qalphaHom : QuaternionGroup 2 →* QuaternionGroup 2 where
  toFun x := match x with
    | a i => if i.val % 2 = 0 then a i else xa (i - 1)
    | xa i => if i.val % 2 = 0 then xa (i + 3) else a (i - 2)
  map_one' := by decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> revert i j <;> decide

private noncomputable def qalpha : MulAut (QuaternionGroup 2) :=
  MulEquiv.ofBijective qalphaHom (by
    have hinj : Function.Injective qalphaHom := by
      rintro (i | i) (j | j) h <;> revert i j h <;> decide
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

/-- The action of `C₃` on `Q₈` with image of order 3. -/
private noncomputable def psiSlFun (x : Multiplicative (ZMod 3)) : MulAut (QuaternionGroup 2) :=
  match (Multiplicative.toAdd x).val with
  | 0 => 1
  | 1 => qalpha
  | _ => qalpha * qalpha

lemma psiSlFun_one : psiSlFun 1 = 1 := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with i | i <;> revert i <;> decide

lemma psiSlFun_mul (x y : Multiplicative (ZMod 3)) :
    psiSlFun (x * y) = psiSlFun x * psiSlFun y := by
  have key : ∀ (a b : Multiplicative (ZMod 3)) (z : QuaternionGroup 2),
      psiSlFun (a * b) z = (psiSlFun a * psiSlFun b) z := by
    rintro ⟨a⟩ ⟨b⟩ (i | i) <;> revert a b i <;> decide
  exact MulEquiv.ext (fun z => key x y z)

private noncomputable def psiSl : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) where
  toFun := psiSlFun
  map_one' := psiSlFun_one
  map_mul' := psiSlFun_mul

/-- `SL(2,3)` presented as `Q₈ ⋊ C₃`. -/
private abbrev SL23 := QuaternionGroup 2 ⋊[psiSl] Multiplicative (ZMod 3)

/-- `SL(2,3)` has order 24. -/
theorem card_SL23 : Nat.card SL23 = 24 := by
  haveI : NeZero 2 := ⟨by norm_num⟩
  rw [SemidirectProduct.card, Nat.card_eq_fintype_card, QuaternionGroup.card,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- `C₂ × A₄` has order 24. -/
theorem card_C2A4 : Nat.card C2A4 = 24 := by
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have h12 : Nat.card ↥(alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  rw [Nat.card_prod, h2, h12]

/-! ## Classification of the order-3 automorphisms of `Q₈`

Every endomorphism of `Q₈` is determined by the images of `a 1` and `xa 0`; `q8cand u y` is the
candidate map `a i ↦ u ^ i`, `xa i ↦ y * u ^ i`. -/

/-- The map determined by `a i ↦ u ^ i`, `xa i ↦ y * u ^ i`. -/
private noncomputable def q8cand (u y : QuaternionGroup 2) (x : QuaternionGroup 2) : QuaternionGroup 2 :=
  match x with
  | a i => u ^ i.val
  | xa i => y * u ^ i.val

/-- `q8cand u y` is (the underlying map of) an automorphism of `Q₈`. -/
private abbrev IsQ8Aut (u y : QuaternionGroup 2) : Prop :=
  (∀ x z : QuaternionGroup 2, q8cand u y (x * z) = q8cand u y x * q8cand u y z) ∧
  (∀ x z : QuaternionGroup 2, q8cand u y x = q8cand u y z → x = z)

/-- `q8cand u y` is an automorphism of order 3 which is not the identity. -/
private abbrev IsQ8Aut3 (u y : QuaternionGroup 2) : Prop :=
  IsQ8Aut u y ∧
  (∀ x : QuaternionGroup 2, q8cand u y (q8cand u y (q8cand u y x)) = x) ∧
  (∃ x : QuaternionGroup 2, q8cand u y x ≠ x)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000 in
/-- **Every order-3 automorphism of `Q₈` is conjugate to `qalpha`.** -/
theorem q8_aut3_classify :
    ∀ u y : QuaternionGroup 2, IsQ8Aut3 u y →
      ∃ i l : ZMod 4, IsQ8Aut (a i) (xa l) ∧
        (∀ x : QuaternionGroup 2,
          q8cand (a i) (xa l) (q8cand u y x) = qalpha (q8cand (a i) (xa l) x)) := by
  haveI : NeZero 2 := ⟨by norm_num⟩
  decide

lemma q8_a_eq (i : ZMod 4) : (a i : QuaternionGroup 2) = (a 1) ^ i.val := by
  rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]

lemma q8_xa_eq (i : ZMod 4) : (xa i : QuaternionGroup 2) = xa 0 * (a 1) ^ i.val := by
  have h1 : (xa i : QuaternionGroup 2) = xa 0 * a i := by
    rw [QuaternionGroup.xa_mul_a, zero_add]
  rw [h1, q8_a_eq i]

/-- Every endomorphism determined by `a 1` and `xa 0` is given by `q8cand`. -/
lemma mulAut_eq_q8cand (β : MulAut (QuaternionGroup 2)) (x : QuaternionGroup 2) :
    β x = q8cand (β (a 1)) (β (xa 0)) x := by
  rcases x with i | i
  · show β (a i) = (β (a 1)) ^ i.val
    rw [q8_a_eq i, map_pow]
  · show β (xa i) = β (xa 0) * (β (a 1)) ^ i.val
    conv_lhs => rw [q8_xa_eq i]
    rw [map_mul, map_pow]

lemma isQ8Aut3_of_mulAut (β : MulAut (QuaternionGroup 2)) (h3 : β ^ 3 = 1) (hne : β ≠ 1) :
    IsQ8Aut3 (β (a 1)) (β (xa 0)) := by
  have hβ : ∀ x : QuaternionGroup 2, q8cand (β (a 1)) (β (xa 0)) x = β x :=
    fun x => (mulAut_eq_q8cand β x).symm
  refine ⟨⟨fun x z => ?_, fun x z h => ?_⟩, fun x => ?_, ?_⟩
  · rw [hβ, hβ, hβ, map_mul]
  · rw [hβ, hβ] at h
    exact β.injective h
  · rw [hβ, hβ, hβ]
    have h4 : ∀ y : QuaternionGroup 2, (β ^ 3) y = y := by
      intro y; rw [h3]; rfl
    exact h4 x
  · obtain ⟨x, hx⟩ : ∃ x : QuaternionGroup 2, β x ≠ x := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hne (MulEquiv.ext hcon)
    exact ⟨x, by rw [hβ]; exact hx⟩

/-- Any order-3 automorphism of `Q₈` is conjugate to `qalpha`. -/
theorem exists_conj_qalpha (β : MulAut (QuaternionGroup 2)) (h3 : β ^ 3 = 1) (hne : β ≠ 1) :
    ∃ η : MulAut (QuaternionGroup 2), η * β * η⁻¹ = qalpha := by
  obtain ⟨i, l, haut, hint⟩ := q8_aut3_classify (β (a 1)) (β (xa 0)) (isQ8Aut3_of_mulAut β h3 hne)
  have hβ : ∀ x : QuaternionGroup 2, q8cand (β (a 1)) (β (xa 0)) x = β x :=
    fun x => (mulAut_eq_q8cand β x).symm
  have hinj : Function.Injective (q8cand (a i) (xa l)) := haut.2
  let η : MulAut (QuaternionGroup 2) :=
    MulEquiv.ofBijective (MonoidHom.mk' (q8cand (a i) (xa l)) haut.1)
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hη : ∀ x : QuaternionGroup 2, η x = q8cand (a i) (xa l) x := fun x => rfl
  have hconj : η * β = qalpha * η := by
    refine MulEquiv.ext (fun x => ?_)
    show η (β x) = qalpha (η x)
    rw [hη]
    conv_lhs => rw [← hβ x]
    rw [hint x, hη]
  refine ⟨η, ?_⟩
  rw [hconj, mul_assoc, mul_inv_cancel, mul_one]

lemma mulAut_pow_apply_conj (η β : MulAut (QuaternionGroup 2)) (h : η * β = qalpha * η) (n : ℕ)
    (x : QuaternionGroup 2) : η ((β ^ n) x) = (qalpha ^ n) (η x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
    have h2 : η (β ((β ^ k) x)) = qalpha (η ((β ^ k) x)) := by
      have h3 := congrArg (fun f : MulAut (QuaternionGroup 2) => f ((β ^ k) x)) h
      simpa using h3
    rw [h2, ih]

lemma psiSl_ofAdd_one : psiSl (Multiplicative.ofAdd (1 : ZMod 3)) = qalpha := by
  refine MulEquiv.ext (fun x => ?_)
  rcases x with i | i <;> revert i <;> decide

/-- **The `Q₈` case, with complement `C₃ = Multiplicative (ZMod 3)`.** -/
theorem case_q8_zmod (ψ : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2))
    (hψ : ψ (Multiplicative.ofAdd 1) ≠ 1) :
    Nonempty ((QuaternionGroup 2 ⋊[ψ] Multiplicative (ZMod 3)) ≃* SL23) := by
  set β : MulAut (QuaternionGroup 2) := ψ (Multiplicative.ofAdd 1) with hβdef
  have hβ3 : β ^ 3 = 1 := by
    have h1 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
      rw [← ofAdd_nsmul (3 : ℕ) (1 : ZMod 3), show (3 : ℕ) • (1 : ZMod 3) = 0 from by decide]
      rfl
    rw [← map_pow, h1, map_one]
  obtain ⟨η, hη⟩ := exists_conj_qalpha β hβ3 hψ
  have hη' : η * β = qalpha * η := by
    rw [← hη]
    group
  refine ⟨SemidirectProduct.congr η (MulEquiv.refl (Multiplicative (ZMod 3))) ?_⟩
  intro g
  refine MulEquiv.ext (fun x => ?_)
  have hg : g = (Multiplicative.ofAdd (1 : ZMod 3)) ^ g.toAdd.val := by
    conv_rhs => rw [← ofAdd_nsmul (g.toAdd.val) (1 : ZMod 3)]
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  show η (ψ g x) = psiSl g (η x)
  rw [hg, map_pow, map_pow, psiSl_ofAdd_one, mulAut_pow_apply_conj η β hη' _ x]


/-! ## Two general lemmas on normal subgroups of order two -/

section Central

variable {G : Type} [Group G]

/-- A normal subgroup of order two is central. -/
theorem le_center_of_normal_card_two (K : Subgroup G) [K.Normal] (hK2 : Nat.card ↥K = 2) :
    K ≤ Subgroup.center G := by
  haveI : Finite ↥K := Nat.finite_of_card_ne_zero (by rw [hK2]; norm_num)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI hcyc : IsCyclic ↥K := isCyclic_of_prime_card hK2
  have hcard : Nat.card (MulAut ↥K) = 1 := by
    rw [IsCyclic.card_mulAut, hK2, Nat.totient_two]
  haveI : Subsingleton (MulAut ↥K) := (Nat.card_eq_one_iff_unique.mp hcard).1
  intro k hk
  rw [Subgroup.mem_center_iff]
  intro g
  have h2 : MulAut.conjNormal (G := G) (H := K) g = 1 := Subsingleton.elim _ _
  have h4 : g * k * g⁻¹ = k := by
    have h5 := congrArg (fun f : MulAut ↥K => ((f ⟨k, hk⟩ : ↥K) : G)) h2
    rw [MulAut.conjNormal_apply] at h5
    simpa using h5
  calc g * k = (g * k * g⁻¹) * g := by group
    _ = k * g := by rw [h4]

end Central

/-! ## The Klein four-subgroup of `A₄` -/

section FourSub

/-- One double transposition in `A₄`. -/
private noncomputable def dblA : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Another double transposition in `A₄`. -/
private noncomputable def dblB : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- The third double transposition in `A₄`. -/
private noncomputable def dblC : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

theorem dblA_mem : dblA ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem dblB_mem : dblB ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem dblC_mem : dblC ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem dblA_mul_dblB : dblA * dblB = dblC := by decide

/-- Membership in the Klein four-subgroup `{1, dblA, dblB, dblC}` of `A₄`. -/
private abbrev InV4 (x : ↥(alternatingGroup (Fin 4))) : Prop :=
  (x : Equiv.Perm (Fin 4)) = 1 ∨ (x : Equiv.Perm (Fin 4)) = dblA ∨
    (x : Equiv.Perm (Fin 4)) = dblB ∨ (x : Equiv.Perm (Fin 4)) = dblC

theorem InV4_one : InV4 1 := by decide

theorem InV4_mul : ∀ (a b : ↥(alternatingGroup (Fin 4))), InV4 a → InV4 b → InV4 (a * b) := by
  decide

theorem InV4_inv : ∀ (a : ↥(alternatingGroup (Fin 4))), InV4 a → InV4 a⁻¹ := by
  decide

/-- The Klein four-subgroup `{1, dblA, dblB, dblC}` of `A₄`. -/
private noncomputable def V4sub : Subgroup ↥(alternatingGroup (Fin 4)) where
  carrier := {x | InV4 x}
  one_mem' := by show InV4 1; exact InV4_one
  mul_mem' := by
    intro a b ha hb
    show InV4 (a * b)
    exact InV4_mul a b ha hb
  inv_mem' := by
    intro a ha
    show InV4 a⁻¹
    exact InV4_inv a ha

private noncomputable instance instDecidableMemV4sub :
    DecidablePred (fun x : ↥(alternatingGroup (Fin 4)) => x ∈ V4sub) :=
  fun x => decidable_of_iff (InV4 x) Iff.rfl

private noncomputable instance instFintypeV4sub : Fintype ↥V4sub := inferInstance

theorem V4sub_card : Nat.card ↥V4sub = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem V4sub_conj :
    ∀ (g x : ↥(alternatingGroup (Fin 4))), InV4 x → InV4 (g * x * g⁻¹) := by
  decide

theorem V4sub_normal : V4sub.Normal :=
  ⟨fun n hn g => V4sub_conj g n hn⟩

theorem V4sub_exp : ∀ (x : ↥(alternatingGroup (Fin 4))), InV4 x → x * x = 1 := by
  decide

theorem V4sub_mem_iff (x : ↥(alternatingGroup (Fin 4))) : x ∈ V4sub ↔ InV4 x := Iff.rfl

/-- The involutions of `A₄` are exactly the three double transpositions. -/
theorem A4_involutions : ∀ (x : ↥(alternatingGroup (Fin 4))), x * x = 1 → InV4 x := by
  decide

/-- The Klein four-subgroup is its own centralizer in `A₄`. -/
theorem A4_centralizer_V4 :
    ∀ (x : ↥(alternatingGroup (Fin 4))),
      (∀ v : ↥(alternatingGroup (Fin 4)), InV4 v → x * v = v * x) → InV4 x := by
  decide

end FourSub


/-! ## An exclusion invariant for groups of order `8`

If `P` is a finite group with an automorphism `α` of order `3` which fixes no element of order `4`,
then the number of elements of order `4` in `P` is a multiple of `3`. -/

section OrderFour

/-- `C₈` has two elements of order `4`. -/
theorem card_pow_four_C8 :
    Fintype.card {x : Multiplicative (ZMod 8) // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 2 := by decide

/-- `C₄ × C₂` has four elements of order `4`. -/
theorem card_pow_four_C4C2 :
    Fintype.card {x : Multiplicative (ZMod 4 × ZMod 2) // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 4 := by decide

/-- `D₈` has two elements of order `4`. -/
theorem card_pow_four_D8 :
    Fintype.card {x : DihedralGroup 4 // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 2 := by decide

/-- `Q₈` has six elements of order `4`. -/
theorem card_pow_four_Q8 :
    Fintype.card {x : QuaternionGroup 2 // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 6 := by
  haveI : NeZero 2 := ⟨by norm_num⟩
  decide

/-- `(C₂)³` has no element of order `4`. -/
theorem card_pow_four_elem :
    Fintype.card {x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 0 := by
  decide

end OrderFour


/-! ## Groups of order 8: the five-type classification (spliced from `sw-pml.2.4.1.1`'s `lean/eight.lean`, commit ed6e3a3c3, md5 8a6b9c23187221bfc71e0ef3d15edcba) -/


/-! # Groups of order 8: the five-type classification

Independent formalisation of the order-8 classification needed for the
order-24 census (Erdős 1160, `g 24 ≤ 22`). -/

private lemma zmod4_val_one : (1 : ZMod 4).val = 1 := ZMod.val_one'' (by norm_num)
private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := ZMod.val_one 2
private lemma zmod4_val_neg (a : ZMod 4) : (-a).val = (4 - a.val) % 4 := ZMod.neg_val' a
private lemma zmod4_val_sub (a b : ZMod 4) : (a - b).val = (a.val + (4 - b.val) % 4) % 4 := by
  rw [sub_eq_add_neg, ZMod.val_add, zmod4_val_neg]

/-- In a cyclic group of order 4, every element of the subgroup generated by a
generator is one of `1, x, x², x³`. -/
private lemma mem_zpowers_of_order_four {P : Type*} [Group P] {x z : P} (hx : x ^ 4 = 1)
    (hz : z ∈ Subgroup.zpowers x) :
    z = 1 ∨ z = x ∨ z = x ^ 2 ∨ z = x ^ 3 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  have h0 : x ^ (4 : ℤ) = 1 := by simpa using hx
  rw [zpow_eq_zpow_emod k h0] at hk
  have hk4 : z = x ^ (k % 4) := hk.symm
  have h1 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have h2 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  interval_cases h : k % 4
  · left; rw [hk4]; simp
  · right; left; rw [hk4]; norm_num [zpow_natCast]
  · right; right; left; rw [hk4]; norm_num [zpow_natCast]
  · right; right; right; rw [hk4]; norm_num [zpow_natCast]

/-- If `x` has order 4 and `y² ∈ {x, x³}` then `y` has order 8. -/
private lemma orderOf_eq_eight_of_sq_eq {P : Type*} [Group P] {x y : P}
    (hx : orderOf x = 4) (hy2 : y ^ 2 = x ∨ y ^ 2 = x ^ 3) : orderOf y = 8 := by
  have hx4 : x ^ 4 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx2ne : x ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hdvd
    omega
  have hy4 : y ^ 4 = x ^ 2 := by
    have hsq : y ^ 4 = (y ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    rcases hy2 with h | h
    · rw [hsq, h]
    · rw [hsq, h]
      rw [← pow_mul, show (3 : ℕ) * 2 = 4 + 2 by norm_num, pow_add, hx4, one_mul]
  have hy4ne : y ^ 4 ≠ 1 := by rw [hy4]; exact hx2ne
  have hy8 : y ^ 8 = 1 := by
    have hsq : y ^ 8 = (y ^ 2) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]
    rcases hy2 with h | h
    · rw [hsq, h, hx4]
    · rw [hsq, h]
      rw [← pow_mul, show (3 : ℕ) * 4 = 4 * 3 by norm_num, pow_mul, hx4, one_pow]
  have hnot : ¬ y ^ 2 ^ 2 = 1 := by simpa using hy4ne
  have hfin : y ^ 2 ^ (2 + 1) = 1 := by simpa using hy8
  have := orderOf_eq_prime_pow (p := 2) hnot hfin
  simpa using this

section Homs

variable {P : Type*} [Group P]

/-- A hom from the cyclic group of order 2 sending the generator to `x`. -/
private noncomputable def z2hom (x : P) (hx2 : x ^ 2 = 1) :
    Multiplicative (ZMod 2) →* P where
  toFun t := x ^ t.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add,
      pow_eq_pow_mod (a.toAdd.val + b.toAdd.val) hx2]

private lemma z2hom_ofAdd_one (x : P) (hx2 : x ^ 2 = 1) :
    z2hom x hx2 (Multiplicative.ofAdd (1 : ZMod 2)) = x := by
  change x ^ (1 : ZMod 2).val = x
  rw [zmod2_val_one, pow_one]

private lemma z2hom_ofAdd_zero (x : P) (hx2 : x ^ 2 = 1) :
    z2hom x hx2 (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change x ^ (0 : ZMod 2).val = 1
  rw [ZMod.val_zero, pow_zero]

/-- Projections of the triple product onto its three factors. -/
private def projTriple1 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.1
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

private def projTriple2 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.2.1
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

private def projTriple3 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.2.2
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

/-- The exponent-two, order-eight map to the three involutions `x,y,z`. -/
private noncomputable def tripleHom (x y z : P) (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1)
    (hz2 : z ^ 2 = 1) (hcomm : ∀ a b : P, a * b = b * a) :
    Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* P := by
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  exact (z2hom x hx2).comp projTriple1 * (z2hom y hy2).comp projTriple2 *
    (z2hom z hz2).comp projTriple3

private lemma tripleHom_ofAdd (x y z : P) (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1)
    (hz2 : z ^ 2 = 1) (hcomm : ∀ a b : P, a * b = b * a)
    (a b c : ZMod 2) :
    tripleHom x y z hx2 hy2 hz2 hcomm
        (Multiplicative.ofAdd (a, (b, c))) = x ^ a.val * y ^ b.val * z ^ c.val := by
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  simp [tripleHom, z2hom, projTriple1, projTriple2, projTriple3, toAdd_ofAdd]

private lemma commute_of_sq_eq_one (h : ∀ x : P, x ^ 2 = 1) : ∀ a b : P, a * b = b * a := by
  intro a b
  have hinv : ∀ x : P, x⁻¹ = x := by
    intro x
    exact inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h x)
  have hab : (a * b)⁻¹ = a * b :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h (a * b))
  calc a * b = (a * b)⁻¹ := hab.symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b, hinv a]

end Homs

section OrderFour

variable {P : Type*} [Group P]

/-- If the range of a hom contains a generator `x` of order 4 and an element
`y ∉ ⟨x⟩`, and the domain has 8 elements, then the hom is bijective. -/
private lemma bijective_of_order_four_outside
    {T : Type*} [Group T] [Finite T] (f : T →* P) (x y : P)
    (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hx : x ∈ f.range) (hy : y ∈ f.range)
    (hT : Nat.card T = 8) : Function.Bijective f := by
  haveI : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hNle : Subgroup.zpowers x ≤ f.range := Subgroup.zpowers_le.mpr hx
    have hne : Subgroup.zpowers x ≠ f.range := by
      intro h
      exact hyN (h ▸ hy)
    have hle : Nat.card (Subgroup.zpowers x) ≤ Nat.card f.range :=
      Subgroup.card_le_of_le hNle
    have hcardN : Nat.card (Subgroup.zpowers x) = 4 := by
      rw [Nat.card_zpowers, hxord]
    have hcardne : Nat.card (Subgroup.zpowers x) ≠ Nat.card f.range := by
      intro h
      exact hne (Subgroup.eq_of_le_of_card_ge hNle (le_of_eq h.symm))
    have hlt : Nat.card (Subgroup.zpowers x) < Nat.card f.range :=
      Nat.lt_of_le_of_ne hle hcardne
    have hdiv : Nat.card f.range ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card f.range
      rwa [hP] at h
    have hR8 : Nat.card f.range = 8 := by
      have hle8 : Nat.card f.range ≤ 8 := Nat.le_of_dvd (by norm_num) hdiv
      rw [hcardN] at hlt
      interval_cases Nat.card f.range <;> (first | rfl | norm_num at hdiv)
    exact Subgroup.eq_top_of_card_eq f.range (by rw [hR8, hP])
  exact (Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [hT, hP]⟩

/-- The additive group `ZMod 4 × ZMod 2`, multiplicatively, is `C4 × C2`. -/
private def c4c2fun (x y : P) : Multiplicative (ZMod 4 × ZMod 2) → P :=
  fun t => x ^ t.toAdd.1.val * y ^ t.toAdd.2.val

private lemma c4c2fun_map_mul (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hcomm : y * x = x * y) :
    ∀ a b : Multiplicative (ZMod 4 × ZMod 2),
      c4c2fun x y (a * b) = c4c2fun x y a * c4c2fun x y b := by
  intro a b
  have hc : Commute (y ^ a.toAdd.2.val) (x ^ b.toAdd.1.val) :=
    (show Commute y x from hcomm).pow_left a.toAdd.2.val |>.pow_right b.toAdd.1.val
  simp only [c4c2fun, toAdd_mul, Prod.fst_add, Prod.snd_add]
  rw [mul_assoc]
  rw [← mul_assoc (y ^ a.toAdd.2.val) (x ^ b.toAdd.1.val) (y ^ b.toAdd.2.val), hc.eq, mul_assoc]
  rw [← mul_assoc (x ^ a.toAdd.1.val) (x ^ b.toAdd.1.val)]
  rw [← pow_add, ← pow_add]
  rw [pow_eq_pow_mod (a.toAdd.1.val + b.toAdd.1.val) hx4,
    pow_eq_pow_mod (a.toAdd.2.val + b.toAdd.2.val) hy2,
    ZMod.val_add, ZMod.val_add]

private noncomputable def c4c2hom (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hcomm : y * x = x * y) : Multiplicative (ZMod 4 × ZMod 2) →* P where
  toFun := c4c2fun x y
  map_one' := by
    simp [c4c2fun, ZMod.val_zero]
  map_mul' := c4c2fun_map_mul x y hx4 hy2 hcomm

private noncomputable def iso_C4C2 (x y : P) (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hy2 : y ^ 2 = 1) (hcomm : y * x = x * y) :
    P ≃* Multiplicative (ZMod 4 × ZMod 2) := by
  have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
  let f := c4c2hom x y hx4 hy2 hcomm
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (1, 0), ?_⟩
    change x ^ (1 : ZMod 4).val * y ^ (0 : ZMod 2).val = x
    rw [Census24.zmod4_val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (0, 1), ?_⟩
    change x ^ (0 : ZMod 4).val * y ^ (1 : ZMod 2).val = y
    rw [ZMod.val_zero, Census24.zmod2_val_one, pow_one, pow_zero, one_mul]
  have hT : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 8 := by
    rw [Nat.card_eq_fintype_card]; simp
  exact (MulEquiv.ofBijective f (bijective_of_order_four_outside f x y hP hxord hyN hxmem hymem hT)).symm

end OrderFour

section DihedralCase

variable {P : Type*} [Group P]

private def d8fun (x y : P) : DihedralGroup 4 → P
  | DihedralGroup.r i => x ^ i.val
  | DihedralGroup.sr i => x ^ ((4 - i.val) % 4) * y

private lemma d8fun_map_mul (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hxy : y * x = x ^ 3 * y) :
    ∀ a b : DihedralGroup 4, d8fun x y (a * b) = d8fun x y a * d8fun x y b := by
  have hyy : y * y = 1 := by rw [← pow_two]; exact hy2
  have hyxpow : ∀ n : ℕ, y * x ^ n = x ^ (3 * n) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hxy, ← mul_assoc, ← pow_add]
      try ring
  have h_yxy : ∀ a b : ℕ, x ^ a * y * x ^ b = x ^ (a + 3 * b) * y := by
    intro a b
    rw [mul_assoc, hyxpow, ← mul_assoc, ← pow_add]
  intro a b
  rcases a with (i|i) <;> rcases b with (j|j)
  · simp only [DihedralGroup.r_mul_r, d8fun]
    rw [← pow_add, pow_eq_pow_mod (i.val + j.val) hx4, ZMod.val_add]
  · simp only [DihedralGroup.r_mul_sr, d8fun]
    rw [← mul_assoc, ← pow_add, pow_eq_pow_mod (i.val + (4 - j.val) % 4) hx4]
    congr 1
    rw [zmod4_val_sub]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [DihedralGroup.sr_mul_r, d8fun]
    rw [h_yxy, pow_eq_pow_mod ((4 - i.val) % 4 + 3 * j.val) hx4]
    congr 1
    rw [ZMod.val_add]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [DihedralGroup.sr_mul_sr, d8fun]
    rw [← mul_assoc (x ^ ((4 - i.val) % 4) * y) (x ^ ((4 - j.val) % 4)) y]
    rw [h_yxy, mul_assoc, hyy, mul_one,
      pow_eq_pow_mod ((4 - i.val) % 4 + 3 * ((4 - j.val) % 4)) hx4]
    congr 1
    rw [zmod4_val_sub]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num

private noncomputable def d8hom (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = 1)
    (hxy : y * x = x ^ 3 * y) : DihedralGroup 4 →* P where
  toFun := d8fun x y
  map_one' := by
    change x ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' := d8fun_map_mul x y hx4 hy2 hxy

private noncomputable def iso_D8 (x y : P) (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hy2 : y ^ 2 = 1) (hxy : y * x = x ^ 3 * y) :
    P ≃* DihedralGroup 4 := by
  have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
  let f := d8hom x y hx4 hy2 hxy
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨DihedralGroup.r 1, ?_⟩
    change x ^ (1 : ZMod 4).val = x
    rw [zmod4_val_one, pow_one]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨DihedralGroup.sr 0, ?_⟩
    change x ^ ((4 - (0 : ZMod 4).val) % 4) * y = y
    simp [ZMod.val_zero]
  have hT : Nat.card (DihedralGroup 4) = 8 := by
    rw [DihedralGroup.nat_card]
  exact (MulEquiv.ofBijective f (bijective_of_order_four_outside f x y hP hxord hyN hxmem hymem hT)).symm

end DihedralCase

section QuaternionCase

variable {P : Type*} [Group P]

private def q8fun (x y : P) : QuaternionGroup 2 → P
  | QuaternionGroup.a i => x ^ i.val
  | QuaternionGroup.xa i => x ^ ((4 - i.val) % 4) * y

private lemma q8fun_map_mul (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = x ^ 2)
    (hxy : y * x = x ^ 3 * y) :
    ∀ a b : QuaternionGroup 2, q8fun x y (a * b) = q8fun x y a * q8fun x y b := by
  have hyy : y * y = x ^ 2 := by rw [← pow_two]; exact hy2
  have hyxpow : ∀ n : ℕ, y * x ^ n = x ^ (3 * n) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hxy, ← mul_assoc, ← pow_add]
      try ring
  have h_yxy : ∀ a b : ℕ, x ^ a * y * x ^ b = x ^ (a + 3 * b) * y := by
    intro a b
    rw [mul_assoc, hyxpow, ← mul_assoc, ← pow_add]
  intro a b
  rcases a with (i|i) <;> rcases b with (j|j)
  · simp only [QuaternionGroup.a_mul_a, q8fun]
    rw [← pow_add, pow_eq_pow_mod (i.val + j.val) hx4, ZMod.val_add]
  · simp only [QuaternionGroup.a_mul_xa, q8fun]
    rw [← mul_assoc, ← pow_add, pow_eq_pow_mod (i.val + (4 - j.val) % 4) hx4]
    congr 1
    rw [zmod4_val_sub]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [QuaternionGroup.xa_mul_a, q8fun]
    rw [h_yxy, pow_eq_pow_mod ((4 - i.val) % 4 + 3 * j.val) hx4]
    congr 1
    rw [ZMod.val_add]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h'] <;> norm_num
  · simp only [QuaternionGroup.xa_mul_xa, q8fun]
    rw [← mul_assoc (x ^ ((4 - i.val) % 4) * y) (x ^ ((4 - j.val) % 4)) y]
    rw [h_yxy, mul_assoc, hyy, ← pow_add,
      pow_eq_pow_mod ((4 - i.val) % 4 + 3 * ((4 - j.val) % 4) + 2) hx4]
    congr 1
    rw [zmod4_val_sub, ZMod.val_add]
    have hi : i.val < 4 := ZMod.val_lt i
    have hj : j.val < 4 := ZMod.val_lt j
    interval_cases h : i.val <;> interval_cases h' : j.val <;>
      try simp only [h, h', ZMod.val_natCast] <;> norm_num

private noncomputable def q8hom (x y : P) (hx4 : x ^ 4 = 1) (hy2 : y ^ 2 = x ^ 2)
    (hxy : y * x = x ^ 3 * y) : QuaternionGroup 2 →* P where
  toFun := q8fun x y
  map_one' := by
    change x ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' := q8fun_map_mul x y hx4 hy2 hxy

private noncomputable def iso_Q8 (x y : P) (hP : Nat.card P = 8) (hxord : orderOf x = 4)
    (hyN : y ∉ Subgroup.zpowers x) (hy2 : y ^ 2 = x ^ 2) (hxy : y * x = x ^ 3 * y) :
    P ≃* QuaternionGroup 2 := by
  have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
  let f := q8hom x y hx4 hy2 hxy
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨QuaternionGroup.a 1, ?_⟩
    change x ^ (1 : ZMod 4).val = x
    rw [zmod4_val_one, pow_one]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨QuaternionGroup.xa 0, ?_⟩
    change x ^ ((4 - (0 : ZMod 4).val) % 4) * y = y
    simp [ZMod.val_zero]
  have hT : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  exact (MulEquiv.ofBijective f (bijective_of_order_four_outside f x y hP hxord hyN hxmem hymem hT)).symm

end QuaternionCase



section ExponentTwo

variable {P : Type*} [Group P]

/-- A group of order 8 and exponent 2 is `C2 × C2 × C2`. -/
private theorem iso_exp2 (hP : Nat.card P = 8) (hexp : ∀ x : P, x ^ 2 = 1) :
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := by
  haveI : Finite P := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype P := Fintype.ofFinite P
  have hcomm := commute_of_sq_eq_one hexp
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  have hcardP : Fintype.card P = 8 := by rw [← Nat.card_eq_fintype_card]; exact hP
  obtain ⟨x, hx1⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card P) (1 : P)
  have hxord : orderOf x = 2 := orderOf_eq_prime (hexp x) hx1
  let N : Subgroup P := Subgroup.zpowers x
  have hNcard : Nat.card N = 2 := by
    dsimp [N]; rw [Nat.card_zpowers, hxord]
  obtain ⟨H, hHcard, hNH⟩ :=
    Sylow.exists_subgroup_card_pow_succ (p := 2) (n := 1)
      (by rw [hP]; norm_num) (H := N) hNcard
  have hyexists : ∃ y : P, y ∈ H ∧ y ∉ N := by
    by_contra h
    push_neg at h
    have hHle : H ≤ N := h
    have heq : H = N := le_antisymm hHle hNH
    have h4 : Nat.card N = 4 := by rw [← heq]; exact hHcard
    omega
  obtain ⟨y, hyH, hyN⟩ := hyexists
  have hzexists : ∃ z : P, z ∉ H := by
    by_contra h
    push_neg at h
    have htop : H = ⊤ := by
      rw [eq_top_iff]
      intro z hz
      exact h z
    have hcardtop : Nat.card H = Nat.card P := by rw [htop, Subgroup.card_top]
    omega
  obtain ⟨z, hzH⟩ := hzexists
  let K : Subgroup P := Subgroup.closure ({x, y} : Set P)
  have hxK : x ∈ K := Subgroup.subset_closure (by simp)
  have hyK : y ∈ K := Subgroup.subset_closure (by simp)
  have hKleH : K ≤ H := by
    refine (Subgroup.closure_le H).mpr ?_
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwx | hwy
    · rw [hwx]; exact hNH (Subgroup.mem_zpowers x)
    · rw [hwy]; exact hyH
  have hKcard_le : Nat.card K ≤ 4 := by
    have h := Subgroup.card_le_of_le hKleH
    rwa [hHcard] at h
  have hNleK : N ≤ K := Subgroup.zpowers_le.mpr hxK
  have hKgt : 2 < Nat.card K := by
    have hcardNle : Nat.card N ≤ Nat.card K := Subgroup.card_le_of_le hNleK
    have hne : N ≠ K := by
      intro heq
      exact hyN (heq ▸ hyK)
    have hcardne : Nat.card N ≠ Nat.card K := by
      intro hc
      exact hne (Subgroup.eq_of_le_of_card_ge hNleK (le_of_eq hc.symm))
    have hlt : Nat.card N < Nat.card K := Nat.lt_of_le_of_ne hcardNle hcardne
    rw [hNcard] at hlt
    exact hlt
  have hKdiv : Nat.card K ∣ 8 := by
    have h := Subgroup.card_subgroup_dvd_card K
    rwa [hP] at h
  have hKcard : Nat.card K = 4 := by
    interval_cases Nat.card K <;> (first | rfl | norm_num at hKdiv)
  let f := tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
  have hxmem : x ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (1, (0, 0)), ?_⟩
    change tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
      (Multiplicative.ofAdd (1, (0, 0))) = x
    simp [tripleHom_ofAdd, zmod2_val_one, ZMod.val_zero, pow_one, pow_zero]
  have hymem : y ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (0, (1, 0)), ?_⟩
    change tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
      (Multiplicative.ofAdd (0, (1, 0))) = y
    simp [tripleHom_ofAdd, zmod2_val_one, ZMod.val_zero, pow_one, pow_zero]
  have hzmem : z ∈ f.range := by
    refine MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (0, (0, 1)), ?_⟩
    change tripleHom x y z (hexp x) (hexp y) (hexp z) hcomm
      (Multiplicative.ofAdd (0, (0, 1))) = z
    simp [tripleHom_ofAdd, zmod2_val_one, ZMod.val_zero, pow_one, pow_zero]
  have hKleR : K ≤ f.range := by
    refine (Subgroup.closure_le f.range).mpr ?_
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwx | hwy
    · rw [hwx]; exact hxmem
    · rw [hwy]; exact hymem
  have hzK : z ∉ K := fun hz => hzH (hKleH hz)
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hne : K ≠ f.range := by
      intro heq
      exact hzK (heq ▸ hzmem)
    have hle : Nat.card K ≤ Nat.card f.range := Subgroup.card_le_of_le hKleR
    have hcardne : Nat.card K ≠ Nat.card f.range := by
      intro hc
      exact hne (Subgroup.eq_of_le_of_card_ge hKleR (le_of_eq hc.symm))
    have hlt : Nat.card K < Nat.card f.range := Nat.lt_of_le_of_ne hle hcardne
    have hdiv : Nat.card f.range ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card f.range
      rwa [hP] at h
    have hle8 : Nat.card f.range ≤ 8 := Nat.le_of_dvd (by norm_num) hdiv
    have hR8 : Nat.card f.range = 8 := by
      rw [hKcard] at hlt
      interval_cases Nat.card f.range <;> (first | rfl | norm_num at hdiv)
    exact Subgroup.eq_top_of_card_eq f.range (by rw [hR8, hP])
  have hT : Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 := by
    rw [Nat.card_eq_fintype_card]; simp
  exact ⟨(MulEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [hT, hP]⟩)).symm⟩

end ExponentTwo

/-- Classification of groups of order 8. -/
theorem card_eight_classify (P : Type) [Group P] (hP : Nat.card P = 8) :
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (P ≃* DihedralGroup 4) ∨
    Nonempty (P ≃* QuaternionGroup 2) := by
  classical
  haveI : Finite P := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype P := Fintype.ofFinite P
  by_cases hcyc : IsCyclic P
  · left
    exact ⟨hP ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  · right
    by_cases hexp : ∀ x : P, x ^ 2 = 1
    · exact Or.inr (Or.inl (iso_exp2 hP hexp))
    · push_neg at hexp
      obtain ⟨x, hx2ne⟩ := hexp
      have hxne1 : x ≠ 1 := by
        intro h
        apply hx2ne
        rw [h]
        simp
      have hxord : orderOf x = 4 := by
        have hdvd : orderOf x ∣ 8 := by
          rw [← hP]; exact orderOf_dvd_natCard x
        have hne1 : orderOf x ≠ 1 := by
          intro h
          apply hxne1
          simpa [h] using pow_orderOf_eq_one x
        have hne2 : orderOf x ≠ 2 := by
          intro h
          apply hx2ne
          rw [← h]
          exact pow_orderOf_eq_one x
        have hne8 : orderOf x ≠ 8 := by
          intro h
          exact hcyc (isCyclic_of_orderOf_eq_card x (by rw [h, hP]))
        have hpos := orderOf_pos x
        have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases orderOf x
        · exact absurd rfl hne1
        · exact absurd rfl hne2
        · norm_num at hdvd
        · rfl
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd
        · exact absurd rfl hne8
      have hx4 : x ^ 4 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one x
      let N : Subgroup P := Subgroup.zpowers x
      have hNcard : Nat.card N = 4 := by
        dsimp [N]; rw [Nat.card_zpowers, hxord]
      have hNindex : N.index = 2 := by
        have h := Subgroup.card_mul_index N
        rw [hNcard, hP] at h
        omega
      have hNnormal : N.Normal := Subgroup.normal_of_index_eq_two hNindex
      have hyexists : ∃ y : P, y ∉ N := by
        by_contra h
        push_neg at h
        have htop : N = ⊤ := by
          rw [eq_top_iff]
          intro z hz
          exact h z
        have hcard : Nat.card N = Nat.card P := by rw [htop, Subgroup.card_top]
        omega
      obtain ⟨y, hyN⟩ := hyexists
      have hy2N : y ^ 2 ∈ N := Subgroup.sq_mem_of_index_two hNindex y
      have hy2mem := mem_zpowers_of_order_four hx4 hy2N
      have hy2 : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
        rcases hy2mem with h | h | h | h
        · exact Or.inl h
        · exfalso
          have h8 := orderOf_eq_eight_of_sq_eq hxord (Or.inl h)
          exact hcyc (isCyclic_of_orderOf_eq_card y (by rw [h8, hP]))
        · exact Or.inr h
        · exfalso
          have h8 := orderOf_eq_eight_of_sq_eq hxord (Or.inr h)
          exact hcyc (isCyclic_of_orderOf_eq_card y (by rw [h8, hP]))
      have hconjmem : y * x * y⁻¹ ∈ N :=
        hNnormal.conj_mem x (Subgroup.mem_zpowers x) y
      have hconjmem' := mem_zpowers_of_order_four hx4 hconjmem
      have hx2ord : orderOf (x ^ 2) = 2 := by
        rw [orderOf_pow, hxord]
        norm_num
      have hxinv : x⁻¹ = x ^ 3 := by
        have h0 : x ^ (4 : ℤ) = 1 := by simpa using hx4
        rw [show x⁻¹ = x ^ (-1 : ℤ) by simp, zpow_eq_zpow_emod (-1) h0]
        norm_num
      have hconj : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x⁻¹ := by
        rcases hconjmem' with h | h | h | h
        · exfalso
          have hsem : SemiconjBy y x (y * x * y⁻¹) := by
            rw [SemiconjBy]; group
          have hord := hsem.orderOf_eq
          rw [h, orderOf_one, hxord] at hord
          omega
        · exact Or.inl h
        · exfalso
          have hsem : SemiconjBy y x (y * x * y⁻¹) := by
            rw [SemiconjBy]; group
          have hord := hsem.orderOf_eq
          rw [h, hx2ord, hxord] at hord
          omega
        · right
          rw [h, hxinv]
      have hyx_of_conj : y * x * y⁻¹ = x → y * x = x * y := by
        intro h
        calc y * x = (y * x * y⁻¹) * y := by group
          _ = x * y := by rw [h]
      have hxy_of_conj : y * x * y⁻¹ = x⁻¹ → y * x = x ^ 3 * y := by
        intro h
        calc y * x = (y * x * y⁻¹) * y := by group
          _ = x⁻¹ * y := by rw [h]
          _ = x ^ 3 * y := by rw [hxinv]
      rcases hy2 with hy2 | hy2
      · rcases hconj with hconj | hconj
        · exact Or.inl ⟨iso_C4C2 x y hP hxord hyN hy2 (hyx_of_conj hconj)⟩
        · exact Or.inr (Or.inr (Or.inl ⟨iso_D8 x y hP hxord hyN hy2 (hxy_of_conj hconj)⟩))
      · rcases hconj with hconj | hconj
        · have hyx : y * x = x * y := hyx_of_conj hconj
          let z : P := y * x⁻¹
          have hzN : z ∉ N := by
            intro hz
            apply hyN
            have hy_eq : y = z * x := by
              dsimp [z]; group
            rw [hy_eq]
            exact N.mul_mem hz (Subgroup.mem_zpowers x)
          have hzx : z * x = x * z := by
            dsimp [z]
            rw [show (y * x⁻¹) * x = y by group]
            rw [show x * (y * x⁻¹) = y by
              rw [← mul_assoc, hyx.symm, mul_assoc]; simp]
          have hz2 : z ^ 2 = 1 := by
            dsimp [z]
            have hc : Commute y x := hyx
            have hinvcomm : x⁻¹ * y = y * x⁻¹ := hc.symm.inv_left.eq
            rw [pow_two]
            calc (y * x⁻¹) * (y * x⁻¹)
                = y * (x⁻¹ * (y * x⁻¹)) := by rw [mul_assoc]
              _ = y * ((x⁻¹ * y) * x⁻¹) := by rw [mul_assoc]
              _ = y * ((y * x⁻¹) * x⁻¹) := by rw [hinvcomm]
              _ = y * (y * (x⁻¹ * x⁻¹)) := by rw [mul_assoc]
              _ = (y * y) * (x⁻¹ * x⁻¹) := by rw [← mul_assoc]
              _ = x ^ 2 * (x⁻¹ * x⁻¹) := by rw [← pow_two, hy2]
              _ = x ^ 2 * (x ^ 2)⁻¹ := by rw [← pow_two, ← inv_pow]
              _ = 1 := mul_inv_cancel _
          exact Or.inl ⟨iso_C4C2 x z hP hxord hzN hz2 hzx⟩
        · exact Or.inr (Or.inr (Or.inr ⟨iso_Q8 x y hP hxord hyN hy2 (hxy_of_conj hconj)⟩))


/-! ## Reduction layer for the `A₄`-by-`C₂` dichotomy (task `sw-pml.2.4.16`)

`|G| = 24`, `K ◁ G` of order `2`, `G ⧸ K ≅ A₄`.  This layer builds
`P = π⁻¹(V₄) ◁ G` of order `8`, a Sylow `3`-subgroup `H` of order `3`, the semidirect
decomposition `G ≃* P ⋊ H`, and the two facts about the action used by the case analysis.
-/

/-! ### Elementary numerical facts -/

lemma factorization_24 : Nat.factorization 24 = Nat.factorization (2 ^ 3) + Nat.factorization 3 := by
  have h := Nat.factorization_mul (a := 2 ^ 3) (b := 3) (by norm_num) (by norm_num)
  simpa using h

lemma factorization_24_three : Nat.factorization 24 3 = 1 := by
  rw [factorization_24, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 3),
    Nat.Prime.factorization_self Nat.prime_three, zero_add]

theorem card_alt4 : Nat.card ↥(alternatingGroup (Fin 4)) = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem V4sub_index : V4sub.index = 3 := by
  have h := Subgroup.index_mul_card V4sub
  rw [V4sub_card, card_alt4] at h
  omega

/-! ### The projection `G →* A₄` -/

variable {G : Type} [Group G]

/-- The composite `G →* G ⧸ K →* A₄`. -/
private noncomputable def a4proj (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) : G →* ↥(alternatingGroup (Fin 4)) :=
  e.toMonoidHom.comp (QuotientGroup.mk' K)

theorem a4proj_surjective (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) : Function.Surjective (a4proj K e) :=
  e.surjective.comp (QuotientGroup.mk'_surjective K)

theorem a4proj_apply (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) (x : G) :
    a4proj K e x = e (Quotient.mk (QuotientGroup.leftRel K) x) := rfl

theorem a4proj_eq_one_iff (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) (x : G) :
    a4proj K e x = 1 ↔ x ∈ K := by
  change e (QuotientGroup.mk' K x) = 1 ↔ x ∈ K
  rw [e.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

theorem a4proj_mul (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) (x y : G) :
    a4proj K e (x * y) = a4proj K e x * a4proj K e y := map_mul _ _ _

/-! ### Step 1: the preimage `P = π⁻¹(V₄)` -/

/-- The preimage in `G` of the Klein four-subgroup of `A₄`. -/
private noncomputable def V4pre (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) : Subgroup G :=
  V4sub.comap (a4proj K e)

theorem V4pre_normal (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) : (V4pre K e).Normal :=
  V4sub_normal.comap _

/-- `P = π⁻¹(V₄)` has order `8`. -/
theorem V4pre_card (hG : Nat.card G = 24) (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) : Nat.card ↥(V4pre K e) = 8 := by
  have hidx : (V4pre K e).index = 3 := by
    have h := Subgroup.index_comap_of_surjective (H := V4sub) (a4proj_surjective K e)
    rw [V4sub_index] at h
    exact h
  have h := Subgroup.card_mul_index (V4pre K e)
  rw [hidx, hG] at h
  omega

/-- `K ≤ P = π⁻¹(V₄)`. -/
theorem le_V4pre (K : Subgroup G) [K.Normal]
    (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) : K ≤ V4pre K e := by
  intro k hk
  show a4proj K e k ∈ V4sub
  rw [(a4proj_eq_one_iff K e k).mpr hk]
  exact V4sub.one_mem

/-- **Step 2**: the Sylow `3`-subgroup of a group of order `24` has order `3`. -/
theorem sylow3_card (hG : Nat.card G = 24) (H : Sylow 3 G) :
    Nat.card ↥(H : Subgroup G) = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  rw [Sylow.card_eq_multiplicity, hG, factorization_24_three, pow_one]

/-! ### The conjugation action of a complement -/

theorem normalizerMonoidHom_apply (P : Subgroup G) (n : ↥(Subgroup.normalizer (P : Set G)))
    (p : ↥P) : ((P.normalizerMonoidHom n p : ↥P) : G) = (n : G) * (p : G) * (n : G)⁻¹ := rfl

/-- The canonical conjugation action of `H` on a normal subgroup `P`. -/
private noncomputable def conjAction (P H : Subgroup G) [P.Normal] : ↥H →* MulAut ↥P :=
  (P.normalizerMonoidHom).comp (Subgroup.inclusion (P.normalizer_eq_top ▸ le_top))

/-- `conjAction` with the normality hypothesis passed explicitly. -/
private noncomputable def conjActionOf (P H : Subgroup G) (hP : P.Normal) : ↥H →* MulAut ↥P :=
  @conjAction G _ P H hP

theorem conjActionOf_apply (P H : Subgroup G) (hP : P.Normal) (h : ↥H) (p : ↥P) :
    ((conjActionOf P H hP h p : ↥P) : G) = (h : G) * (p : G) * (h : G)⁻¹ := by
  have := normalizerMonoidHom_apply P (Subgroup.inclusion (P.normalizer_eq_top ▸ le_top) h) p
  exact this

theorem conjActionOf_one (P H : Subgroup G) (hP : P.Normal) : conjActionOf P H hP 1 = 1 :=
  map_one _

theorem conjActionOf_pow_three (P H : Subgroup G) (hP : P.Normal) (h : ↥H) (hh : h ^ 3 = 1) :
    conjActionOf P H hP h ^ 3 = 1 := by
  rw [← map_pow, hh, map_one]

/-! ### Step 3: the action is nontrivial and its fixed subgroup is `K` -/

/-- In `A₄`, an element of the Klein four-group commuting with an element of order `3` is `1`. -/
theorem A4_V4_commute_c3 : ∀ x y : ↥(alternatingGroup (Fin 4)), InV4 x → y ^ 3 = 1 →
    y ≠ 1 → y * x = x * y → x = 1 := by
  decide

section Fix

variable (hG : Nat.card G = 24) (K : Subgroup G) [K.Normal]
  (hK2 : Nat.card ↥K = 2) (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4)))
  (H : Subgroup G) (hH : Nat.card ↥H = 3)
  (hcompl : (V4pre K e).IsComplement' H)

include hG hK2 hH hcompl in
/-- `π h ≠ 1` for `h ≠ 1` in a complement of `π⁻¹(V₄)`. -/
theorem a4proj_ne_one (h : ↥H) (hh : h ≠ 1) : a4proj K e ((h : G)) ≠ 1 := by
  intro h1
  have hk : (h : G) ∈ K := (a4proj_eq_one_iff K e _).mp h1
  have hP : (h : G) ∈ V4pre K e := le_V4pre K e hk
  have hbot : (h : G) ∈ (V4pre K e ⊓ H : Subgroup G) := ⟨hP, h.2⟩
  have hd : (V4pre K e ⊓ H : Subgroup G) = ⊥ :=
    disjoint_iff.mp (Subgroup.IsComplement'.disjoint hcompl)
  rw [hd] at hbot
  exact hh (Subtype.ext (by simpa using hbot))

include hG hK2 hH hcompl in
/-- **Step 3a**: the fixed points of the action of `h ≠ 1` on `P` lie in `K`. -/
theorem conjActionOf_fixed_le (h : ↥H) (hh : h ≠ 1) (p : ↥(V4pre K e))
    (hp : conjActionOf (V4pre K e) H (V4pre_normal K e) h p = p) : (p : G) ∈ K := by
  have h3 : (h : ↥H) ^ 3 = 1 := by
    have h2 : (h : ↥H) ^ Nat.card ↥H = 1 := pow_card_eq_one'
    rwa [hH] at h2
  have h3' : ((h : G)) ^ 3 = 1 := congrArg Subtype.val h3
  have hpi3 : (a4proj K e ((h : G))) ^ 3 = 1 := by
    rw [← map_pow, h3', map_one]
  have hpi1 : a4proj K e ((h : G)) ≠ 1 := a4proj_ne_one hG K hK2 e H hH hcompl h hh
  have hmem : InV4 (a4proj K e ((p : G))) := p.2
  have hconj : (h : G) * ((p : G)) * ((h : G))⁻¹ = (p : G) := by
    have h4 := congrArg Subtype.val hp
    rw [conjActionOf_apply] at h4
    exact h4
  have h2 : a4proj K e ((h : G) * ((p : G)) * ((h : G))⁻¹) = a4proj K e ((p : G)) := by
    rw [hconj]
  rw [map_mul, map_mul, map_inv] at h2
  have hcomm : a4proj K e ((h : G)) * a4proj K e ((p : G)) =
      a4proj K e ((p : G)) * a4proj K e ((h : G)) := mul_inv_eq_iff_eq_mul.mp h2
  exact (a4proj_eq_one_iff K e _).mp (A4_V4_commute_c3 _ _ hmem hpi3 hpi1 hcomm)

include hG hK2 hH hcompl in
/-- **Step 3b**: the action of `h ≠ 1` on `P` is nontrivial. -/
theorem conjActionOf_ne_one (h : ↥H) (hh : h ≠ 1) :
    conjActionOf (V4pre K e) H (V4pre_normal K e) h ≠ 1 := by
  intro hc
  have hlt : K < V4pre K e := by
    refine lt_of_le_of_ne (le_V4pre K e) ?_
    intro hEq
    have h2 := V4pre_card hG K e
    rw [← hEq, hK2] at h2
    omega
  obtain ⟨p, hpP, hpK⟩ := SetLike.exists_of_lt hlt
  have hp1 : conjActionOf (V4pre K e) H (V4pre_normal K e) h ⟨p, hpP⟩ = ⟨p, hpP⟩ := by
    rw [hc]
    rfl
  exact hpK (conjActionOf_fixed_le hG K hK2 e H hH hcompl h hh ⟨p, hpP⟩ hp1)

end Fix

/-! ### The reduction lemma -/

/-- **Steps 1–2**: `G ≃* P ⋊[φ] H` with `|P| = 8` normal, `|H| = 3`, `K ≤ P`. -/
theorem a4_reduction (hG : Nat.card G = 24) (K : Subgroup G) [K.Normal]
    (hK2 : Nat.card ↥K = 2) (e : G ⧸ K ≃* ↥(alternatingGroup (Fin 4))) :
    ∃ (P : Subgroup G) (hP : P.Normal) (H : Subgroup G) (_ : Nat.card ↥H = 3),
      Nat.card ↥P = 8 ∧ K ≤ P ∧
        Nonempty (G ≃* (↥P ⋊[conjActionOf P H hP] ↥H)) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have hPn : (V4pre K e).Normal := V4pre_normal K e
  haveI := hPn
  have hS := sylow3_card (G := G) hG (Classical.arbitrary (Sylow 3 G))
  have hcompl : (V4pre K e).IsComplement' (Classical.arbitrary (Sylow 3 G) : Subgroup G) := by
    refine Subgroup.isComplement'_of_coprime ?_ ?_
    · rw [V4pre_card hG K e, hS, hG]
    · rw [V4pre_card hG K e, hS]
      norm_num
  exact ⟨V4pre K e, hPn, (Classical.arbitrary (Sylow 3 G) : Subgroup G), hS,
    V4pre_card hG K e, le_V4pre K e,
    ⟨(SemidirectProduct.mulEquivSubgroup hcompl).symm⟩⟩
/-! ### The counting exclusion for order-`8` groups -/

/-- The elementary abelian group `C₂³`. -/
private abbrev C2Cubed : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- An isomorphism transfers the count of elements of order `4`. -/
theorem card_order_four_congr {P X : Type} [Group P] [Group X] (e : P ≃* X) :
    Nat.card {x : P // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = Nat.card {y : X // y ^ 4 = 1 ∧ y ^ 2 ≠ 1} := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun s => ⟨e s.1, ?_, ?_⟩
      invFun := fun s => ⟨e.symm s.1, ?_, ?_⟩
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  · rw [← map_pow, s.2.1, map_one]
  · intro h2
    refine s.2.2 ?_
    have h3 : e (s.1 ^ 2) = e 1 := by rw [map_pow, h2, map_one]
    exact e.injective h3
  · rw [← map_pow, s.2.1, map_one]
  · intro h2
    refine s.2.2 ?_
    have h3 : e.symm (s.1 ^ 2) = e.symm 1 := by rw [map_pow, h2, map_one]
    exact e.symm.injective h3

/-- **The exclusion count**: an order-`3` automorphism whose fixed points are all involutions
leaves a multiple of `3` elements of order `4`. -/
theorem three_dvd_card_order_four (P : Type) [Group P] [Finite P] (β : MulAut P)
    (hβ3 : β ^ 3 = 1) (hfix : ∀ x : P, β x = x → x ^ 2 = 1) :
    3 ∣ Nat.card {x : P // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} := by
  classical
  haveI : Fintype P := Fintype.ofFinite P
  haveI : DecidableEq P := Classical.decEq P
  have hpow : ∀ x : P, (β ^ 3) x = β (β (β x)) := by
    intro x
    show ((β ^ 2) * β) x = β (β (β x))
    show (β ^ 2) (β x) = β (β (β x))
    show ((β ^ 1) * β) (β x) = β (β (β x))
    show β (β (β x)) = β (β (β x))
    rfl
  have hpt : ∀ x : P, β (β (β x)) = x := by
    intro x
    have h := congrArg (fun γ : MulAut P => γ x) hβ3
    rw [show (1 : MulAut P) x = x from rfl, hpow] at h
    exact h
  have hmem : ∀ s : {x : P // x ^ 4 = 1 ∧ x ^ 2 ≠ 1},
      β (s : P) ^ 4 = 1 ∧ β (s : P) ^ 2 ≠ 1 := by
    intro s
    refine ⟨?_, ?_⟩
    · rw [← map_pow, s.2.1, map_one]
    · intro h2
      refine s.2.2 ?_
      have h3 : β ((s : P) ^ 2) = β 1 := by rw [map_pow, h2, map_one]
      exact β.injective h3
  let f : Function.End {x : P // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} := fun s => ⟨β (s : P), hmem s⟩
  have hf3 : f ^ 3 = 1 := by
    refine funext fun s => Subtype.ext ?_
    show (β^[3]) ((s : P)) = (s : P)
    rw [show (β^[3]) ((s : P)) = β (β (β (s : P))) from rfl, hpt]
  have hfix0 : f.fixedPoints = ∅ := by
    ext s
    simp only [Function.mem_fixedPoints, Set.mem_empty_iff_false, iff_false, not_exists]
    intro h
    have h2 : β (s : P) = (s : P) := congrArg Subtype.val h
    exact s.2.2 (hfix _ h2)
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := {x : P // x ^ 4 = 1 ∧ x ^ 2 ≠ 1})
    (p := 3) (n := 1) (f := f) (by simpa using hf3)
  have hemp : IsEmpty ↥(Function.fixedPoints f) := ⟨fun x => by
    have h1 : (x : {y : P // y ^ 4 = 1 ∧ y ^ 2 ≠ 1}) ∈ (∅ : Set _) := hfix0 ▸ x.2
    exact absurd h1 (Set.notMem_empty _)⟩
  have h0 : Fintype.card ↥(Function.fixedPoints f) = 0 := Fintype.card_eq_zero
  rw [h0] at hmod
  have hfin : 3 ∣ Fintype.card {x : P // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} :=
    Nat.modEq_zero_iff_dvd.mp hmod
  simpa [Nat.card_eq_fintype_card] using hfin

section Excl

variable {P : Type} [Group P] [Finite P] (β : MulAut P)
  (hβ3 : β ^ 3 = 1) (hfix : ∀ x : P, β x = x → x ^ 2 = 1)

include hβ3 hfix in
theorem excl_C8 (e : P ≃* Multiplicative (ZMod 8)) : False := by
  have h := three_dvd_card_order_four P β hβ3 hfix
  rw [card_order_four_congr e, Nat.card_eq_fintype_card, card_pow_four_C8] at h
  omega

include hβ3 hfix in
theorem excl_C4C2 (e : P ≃* Multiplicative (ZMod 4 × ZMod 2)) : False := by
  have h := three_dvd_card_order_four P β hβ3 hfix
  rw [card_order_four_congr e, Nat.card_eq_fintype_card, card_pow_four_C4C2] at h
  omega

include hβ3 hfix in
theorem excl_D8 (e : P ≃* DihedralGroup 4) : False := by
  have h := three_dvd_card_order_four P β hβ3 hfix
  rw [card_order_four_congr e, Nat.card_eq_fintype_card, card_pow_four_D8] at h
  omega

end Excl

/-- **The order-`8` dichotomy**: if `β` is a nontrivial order-`3` automorphism of a group `P` of
order `8` whose fixed points are all involutions, then `P` is `Q₈` or elementary abelian. -/
theorem order8_aut3_dichotomy (P : Type) [Group P] (hP : Nat.card P = 8) (β : MulAut P)
    (hβ3 : β ^ 3 = 1) (hfix : ∀ x : P, β x = x → x ^ 2 = 1) :
    Nonempty (P ≃* QuaternionGroup 2) ∨ Nonempty (P ≃* C2Cubed) := by
  haveI : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; norm_num)
  rcases card_eight_classify P hP with h | h | h | h | h
  · obtain ⟨e⟩ := h
    exact (excl_C8 β hβ3 hfix e).elim
  · obtain ⟨e⟩ := h
    exact (excl_C4C2 β hβ3 hfix e).elim
  · exact Or.inr h
  · obtain ⟨e⟩ := h
    exact (excl_D8 β hβ3 hfix e).elim
  · exact Or.inl h
/-! ### The `Q₈` case: `G ≅ SL(2,3)` -/

section Q8Case

variable {G : Type} [Group G]

/-- Two homomorphisms out of `C₃` agreeing on `ofAdd 1` coincide. -/
theorem c3_hom_ext {M : Type} [Monoid M] (f g : Multiplicative (ZMod 3) →* M)
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  have hx : x = (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val := by
    conv_lhs => rw [show x = Multiplicative.ofAdd (x.toAdd) from rfl]
    conv_rhs => rw [← ofAdd_nsmul (Multiplicative.toAdd x).val (1 : ZMod 3)]
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_pow, map_pow, h]

/-- **The `Q₈` case**: if the normal subgroup of order `8` is `Q₈` and the action of the
`C₃`-complement is nontrivial, then `G ≅ SL(2,3)`. -/
theorem q8_case (P H : Subgroup G) [P.Normal] (φ : ↥H →* MulAut ↥P)
    (eH : ↥H ≃* Multiplicative (ZMod 3))
    (hψ : φ (eH.symm (Multiplicative.ofAdd 1)) ≠ 1) (eQ : ↥P ≃* QuaternionGroup 2)
    (E : G ≃* (↥P ⋊[φ] ↥H)) : Nonempty (G ≃* SL23) := by
  let ψ₁ : Multiplicative (ZMod 3) →* MulAut ↥P := φ.comp eH.symm
  have hψ₁ : ψ₁ (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    exact hψ (by simpa [ψ₁] using h)
  let ψ₂ : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) :=
    ((MulAut.congr eQ : MulAut ↥P →* MulAut (QuaternionGroup 2))).comp ψ₁
  have hψ₂ : ψ₂ (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    have h' : (MulAut.congr eQ) (ψ₁ (Multiplicative.ofAdd 1)) = 1 := by simpa [ψ₂] using h
    refine hψ₁ ((MulAut.congr eQ).injective ?_)
    rw [h', MulEquiv.map_one]
  have E1 : Nonempty ((↥P ⋊[φ] ↥H) ≃* (↥P ⋊[ψ₁] Multiplicative (ZMod 3))) :=
    ⟨SemidirectProduct.congr (MulEquiv.refl ↥P) eH (fun g => by
      refine MulEquiv.ext fun x => ?_
      show (φ g).trans (MulEquiv.refl ↥P) x = (MulEquiv.refl ↥P).trans (ψ₁ (eH g)) x
      show (φ g) x = ψ₁ (eH g) x
      simp [ψ₁])⟩
  have E2 : Nonempty ((↥P ⋊[ψ₁] Multiplicative (ZMod 3)) ≃*
      (QuaternionGroup 2 ⋊[ψ₂] Multiplicative (ZMod 3))) :=
    ⟨SemidirectProduct.congr eQ (MulEquiv.refl (Multiplicative (ZMod 3))) (fun g => by
      refine MulEquiv.ext fun x => ?_
      show eQ (ψ₁ g x) = ψ₂ ((MulEquiv.refl (Multiplicative (ZMod 3))) g) (eQ x)
      show eQ (ψ₁ g x) = ψ₂ g (eQ x)
      simp [ψ₂, MulAut.congr])⟩
  obtain ⟨E3⟩ := case_q8_zmod ψ₂ hψ₂
  exact ⟨E.trans (E1.some.trans (E2.some.trans E3))⟩

end Q8Case
/-! ## `A₄ ≅ V₄ ⋊ C₃` and `C₂³ ⋊ C₃ ≅ C₂ × A₄` (spliced from `sw-pml.2.4.15`'s `lean/v4c3.lean`, commit f2c9a99bd, namespace `V4C3`) -/

namespace V4C3

/-! ## The two sides: `N = V₄` and `H3 = C₃` -/

/-- The Klein four group `V₄ = C₂ × C₂`, multiplicatively. -/
private abbrev N : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The cyclic group `C₃`. -/
private abbrev H3 : Type := Multiplicative (ZMod 3)

/-- `A₄` as a group. -/
private abbrev A4 : Type := ↥(alternatingGroup (Fin 4))

/-! ## The three involutions of `A₄` (copied from `sw-pml.2.4.1.2`) -/

/-- One double transposition in `A₄`. -/
private noncomputable def dblA : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Another double transposition in `A₄`. -/
private noncomputable def dblB : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- The third double transposition in `A₄`. -/
private noncomputable def dblC : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

theorem dblA_mem : dblA ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem dblB_mem : dblB ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem dblC_mem : dblC ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem dblA_mul_dblB : dblA * dblB = dblC := by decide

/-- The 3-cycle `(1 2 3)` of `A₄`. -/
private noncomputable def c3 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3

theorem c3_mem : c3 ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem c3_pow_three : c3 * c3 * c3 = 1 := by decide

/-! ## The action `sigma : C₃ →* Aut(V₄)` given by the matrix `[[0,1],[1,1]]` -/

/-- The underlying map `(a,b) ↦ (b, a+b)` of the order-3 automorphism of `V₄ = C₂ × C₂`. -/
private noncomputable def TFun (x : N) : N :=
  Multiplicative.ofAdd ((Multiplicative.toAdd x).2,
    (Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2)

theorem TFun_one : TFun 1 = 1 := by decide

theorem TFun_mul : ∀ x y : N, TFun (x * y) = TFun x * TFun y := by decide

/-- The map `(a,b) ↦ (b, a+b)` as an endomorphism of `V₄`. -/
private noncomputable def Th : N →* N where
  toFun := TFun
  map_one' := TFun_one
  map_mul' := TFun_mul

theorem TFun_injective : Function.Injective TFun := by decide

/-- **The order-3 automorphism `(a,b) ↦ (b,a+b)` of `V₄ = C₂ × C₂`.**  It cycles the three
involutions `(1,0) ↦ (0,1) ↦ (1,1) ↦ (1,0)` (see `TFun_involutions`). -/
private noncomputable def T : MulAut N :=
  MulEquiv.ofBijective Th
    ⟨TFun_injective, Finite.injective_iff_surjective.mp TFun_injective⟩

theorem TFun_ofAdd_one_one : TFun (Multiplicative.ofAdd ((1 : ZMod 2), 0)) =
    Multiplicative.ofAdd ((0 : ZMod 2), 1) := by decide

theorem TFun_ofAdd_zero_one : TFun (Multiplicative.ofAdd ((0 : ZMod 2), 1)) =
    Multiplicative.ofAdd ((1 : ZMod 2), 1) := by decide

theorem TFun_ofAdd_one_one_one : TFun (Multiplicative.ofAdd ((1 : ZMod 2), 1)) =
    Multiplicative.ofAdd ((1 : ZMod 2), 0) := by decide

theorem T_pow_three : T * T * T = 1 := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with ⟨z1, z2⟩
  revert z1 z2
  decide

theorem T_ne_one : T ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : MulAut N => f (Multiplicative.ofAdd ((1 : ZMod 2), 0))) h
  revert h1
  decide

/-- The `C₃`-action on `V₄`, acting by `1 ↦ T`. -/
private noncomputable def sigmaFun (x : H3) : MulAut N :=
  match (Multiplicative.toAdd x).val with
  | 0 => 1
  | 1 => T
  | _ => T * T

theorem sigmaFun_one : sigmaFun 1 = 1 := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with ⟨z1, z2⟩
  revert z1 z2
  decide

theorem sigmaFun_mul (x y : H3) : sigmaFun (x * y) = sigmaFun x * sigmaFun y := by
  have key : ∀ (a b : H3) (z : N), sigmaFun (a * b) z = (sigmaFun a * sigmaFun b) z := by
    decide
  exact MulEquiv.ext (fun z => key x y z)

/-- **The chosen order-3 automorphism `σ` of `V₄ = C₂ × C₂`**, as a homomorphism
`C₃ = Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2))`. -/
private noncomputable def sigma : H3 →* MulAut N where
  toFun := sigmaFun
  map_one' := sigmaFun_one
  map_mul' := sigmaFun_mul

theorem sigma_ofAdd_one : sigma (Multiplicative.ofAdd (1 : ZMod 3)) = T := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with ⟨z1, z2⟩
  revert z1 z2
  decide

theorem sigma_ofAdd_two : sigma (Multiplicative.ofAdd (2 : ZMod 3)) = T * T := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with ⟨z1, z2⟩
  revert z1 z2
  decide

theorem sigma_ofAdd_zero : sigma (Multiplicative.ofAdd (0 : ZMod 3)) = 1 := by
  refine MulEquiv.ext (fun z => ?_)
  rcases z with ⟨z1, z2⟩
  revert z1 z2
  decide

/-! ## The map `f : V₄ →* A₄` (`(1,0) ↦ (12)(34)`, `(0,1) ↦ (13)(24)`) -/

/-- The Klein four subgroup of `A₄` as a map `V₄ → A₄`: `(1,0) ↦ dblA`, `(0,1) ↦ dblB`. -/
private noncomputable def fFun (x : N) : A4 :=
  match (Multiplicative.toAdd x).1.val, (Multiplicative.toAdd x).2.val with
  | 0, 0 => 1
  | 1, 0 => ⟨dblA, dblA_mem⟩
  | 0, 1 => ⟨dblB, dblB_mem⟩
  | _, _ => ⟨dblC, dblC_mem⟩

theorem fFun_ofAdd_one_zero : fFun (Multiplicative.ofAdd ((1 : ZMod 2), 0)) =
    ⟨dblA, dblA_mem⟩ := by decide

theorem fFun_ofAdd_zero_one : fFun (Multiplicative.ofAdd ((0 : ZMod 2), 1)) =
    ⟨dblB, dblB_mem⟩ := by decide

theorem fFun_one : fFun 1 = 1 := by decide

theorem fFun_mul : ∀ x y : N, fFun (x * y) = fFun x * fFun y := by decide

theorem fFun_injective : Function.Injective fFun := by decide

/-- The Klein four subgroup `V₄ ≤ A₄` as a homomorphism. -/
private noncomputable def f : N →* A4 where
  toFun := fFun
  map_one' := fFun_one
  map_mul' := fFun_mul

/-! ## The map `g : C₃ →* A₄` sending `1 ↦ (123)` -/

/-- The 3-cycle subgroup of `A₄` as a map `C₃ → A₄`: `1 ↦ c3`. -/
private noncomputable def gFun (x : H3) : A4 :=
  match (Multiplicative.toAdd x).val with
  | 0 => 1
  | 1 => ⟨c3, c3_mem⟩
  | _ => ⟨c3 * c3, (alternatingGroup (Fin 4)).mul_mem c3_mem c3_mem⟩

theorem gFun_ofAdd_one : gFun (Multiplicative.ofAdd (1 : ZMod 3)) = ⟨c3, c3_mem⟩ := by decide

theorem gFun_one : gFun 1 = 1 := by decide

theorem gFun_mul : ∀ x y : H3, gFun (x * y) = gFun x * gFun y := by decide

theorem gFun_injective : Function.Injective gFun := by decide

/-- The complement `C₃ ≤ A₄` as a homomorphism. -/
private noncomputable def g : H3 →* A4 where
  toFun := gFun
  map_one' := gFun_one
  map_mul' := gFun_mul

/-! ## The semidirect product `V₄ ⋊[σ] C₃` is `A₄` -/

/-- The conjugation compatibility needed by `SemidirectProduct.lift`: the action `σ` is the
action of `g` on the image of `f` by conjugation. -/
theorem comm : ∀ (h : H3) (n : N), f (sigma h n) = g h * f n * (g h)⁻¹ := by decide

/-- The map `V₄ ⋊[σ] C₃ →* A₄`, `(n, h) ↦ f n * g h`. -/
private noncomputable def phi : (N ⋊[sigma] H3) →* A4 :=
  SemidirectProduct.lift f g (fun h => MonoidHom.ext (fun n => by
    show f (sigma h n) = (MulAut.conj (g h)) (f n)
    rw [MulAut.conj_apply]
    exact comm h n))

private noncomputable instance : Fintype (N ⋊[sigma] H3) :=
  Fintype.ofEquiv (N × H3) SemidirectProduct.equivProd.symm

theorem phi_bijective : Function.Bijective phi := by decide

/-- **`A₄` is the semidirect product `V₄ ⋊[σ] C₃`**, with `σ` the order-3 automorphism
`(a,b) ↦ (b, a+b)` of `V₄ = C₂ × C₂` cycling the three involutions. -/
theorem a4_as_semidirect : Nonempty (A4 ≃* (N ⋊[sigma] H3)) :=
  ⟨(MulEquiv.ofBijective phi phi_bijective).symm⟩

/-- The same statement, spelled out in full (no local abbreviations), for consumers. -/
theorem a4_as_semidirect' :
    Nonempty (↥(alternatingGroup (Fin 4)) ≃*
      (Multiplicative (ZMod 2 × ZMod 2) ⋊[sigma] Multiplicative (ZMod 3))) :=
  a4_as_semidirect

/-! ## Part (B): the `C₂ × A₄` assembly (`cube_semidirect`)

Everything below is about a *nontrivial order-3 automorphism* `β` of the cube `C₂³`, and about the
semidirect product `C₂³ ⋊[φ] C₃` where `φ (ofAdd 1) = β`.  The mathematically substantive input is
`card_fix`: `β` has exactly two fixed points (this is where `Perm.card_fixedPoints_modEq` enters).
From it: `W := im(1 + β)` has order 4, `C₂³ = Fix(β) × W` (`e0`), `W` is `C₃`-invariant and the
action of `β` on `W ∖ {1}` is a 3-cycle.  Then `C₂³ ⋊ C₃ ≅ C₂ × (W ⋊ C₃)`, and `W ⋊ C₃ ≅ A₄`.
-/
private abbrev M3 : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- exhaustion of `M3`'s exponent: every element is an involution (it is `C₂³`) -/
theorem M3_sq (x : M3) : x ^ 2 = 1 := by
  rcases x with ⟨a, b, c⟩
  revert a b c
  decide

/-- The fixed subgroup of an automorphism. -/
private def FixSub (β : MulAut M3) : Subgroup M3 where
  carrier := {x | β x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, ha]

lemma fix_mem_iff (β : MulAut M3) (x : M3) : x ∈ FixSub β ↔ β x = x := Iff.rfl

private noncomputable instance instDecidableMemFixSub (β : MulAut M3) :
    DecidablePred (fun x : M3 => x ∈ FixSub β) :=
  fun x => decidable_of_iff (β x = x) (fix_mem_iff β x)

/-- `(β ^ k) x = x` when `x` is fixed by `β` -/
lemma fix_pow_apply (β : MulAut M3) {x : M3} (hx : β x = x) (k : ℕ) : (β ^ k) x = x := by
  induction k with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hx]

/-- `β (β (β x)) = x` -/
lemma beta3_apply (β : MulAut M3) (h3 : β ^ 3 = 1) (x : M3) : β (β (β x)) = x := by
  have h : (β ^ 3) x = (1 : MulAut M3) x := by rw [h3]
  simpa [pow_succ, pow_two, MulAut.mul_apply] using h

lemma beta_sq_apply (β : MulAut M3) (x : M3) : (β ^ 2) x = β (β x) := by
  rw [pow_two, MulAut.mul_apply]

/-- `β` fixes its fixed subgroup pointwise. -/
lemma beta_fix (β : MulAut M3) {x : M3} (hx : x ∈ FixSub β) (k : ℕ) : (β ^ k) x = x :=
  fix_pow_apply β ((fix_mem_iff β x).mp hx) k

/-- the map `x ↦ x * (β x)⁻¹`, a homomorphism because `M3` is abelian -/
private noncomputable def f1Hom (β : MulAut M3) : M3 →* M3 where
  toFun x := x * (β x)⁻¹
  map_one' := by simp
  map_mul' x y := by
    show x * y * (β (x * y))⁻¹ = (x * (β x)⁻¹) * (y * (β y)⁻¹)
    rw [map_mul, mul_inv_rev]
    ac_rfl

lemma f1_ker (β : MulAut M3) : (f1Hom β).ker = FixSub β := by
  ext x
  show x * (β x)⁻¹ = 1 ↔ β x = x
  constructor
  · intro h
    have h2 : x = β x := by
      calc x = x * (β x)⁻¹ * (β x) := by group
        _ = β x := by rw [h, one_mul]
    exact h2.symm
  · intro h
    rw [h, mul_inv_cancel]

/-- the "complement" subgroup `W = im(1 + β)` -/
private noncomputable def Wsub (β : MulAut M3) : Subgroup M3 := (f1Hom β).range

lemma mem_Wsub (β : MulAut M3) (x : M3) :
    x ∈ Wsub β ↔ ∃ y : M3, y * (β y)⁻¹ = x := Iff.rfl

private noncomputable instance instDecidableMemWsub (β : MulAut M3) :
    DecidablePred (fun x : M3 => x ∈ Wsub β) :=
  fun x => decidable_of_iff (∃ y : M3, y * (β y)⁻¹ = x) (mem_Wsub β x).symm

lemma Wsub_invariant (β : MulAut M3) (h3 : β ^ 3 = 1) {x : M3} (hx : x ∈ Wsub β) :
    β x ∈ Wsub β := by
  obtain ⟨y, rfl⟩ := (mem_Wsub β x).mp hx
  refine (mem_Wsub β _).mpr ⟨β y, by
    show β y * (β (β y))⁻¹ = β (y * (β y)⁻¹)
    rw [map_mul, map_inv]⟩

lemma Wsub_invariant_pow (β : MulAut M3) (h3 : β ^ 3 = 1) {x : M3} (hx : x ∈ Wsub β) (k : ℕ) :
    (β ^ k) x ∈ Wsub β := by
  induction k with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact Wsub_invariant β h3 ih

/-- `ρ x = x * β x * β² x` -/
private noncomputable def rhoHom (β : MulAut M3) : M3 →* M3 where
  toFun x := x * β x * (β ^ 2) x
  map_one' := by simp
  map_mul' x y := by
    show x * y * β (x * y) * (β ^ 2) (x * y) = (x * β x * (β ^ 2) x) * (y * β y * (β ^ 2) y)
    rw [map_mul, map_mul]
    ac_rfl

lemma rho_eq_one_of_mem_Wsub (β : MulAut M3) (h3 : β ^ 3 = 1) {x : M3} (hx : x ∈ Wsub β) :
    rhoHom β x = 1 := by
  obtain ⟨y, rfl⟩ := (mem_Wsub β x).mp hx
  show y * (β y)⁻¹ * β (y * (β y)⁻¹) * (β ^ 2) (y * (β y)⁻¹) = 1
  rw [beta_sq_apply]
  simp only [map_mul, map_inv]
  rw [beta3_apply β h3 y]
  group

lemma rho_eq_self_of_mem_fix (β : MulAut M3) {x : M3} (hx : x ∈ FixSub β) :
    rhoHom β x = x := by
  have h1 : β x = x := (fix_mem_iff β x).mp hx
  have h2 : (β ^ 2) x = x := beta_fix β hx 2
  show x * β x * (β ^ 2) x = x
  rw [h1, h2, ← pow_two, M3_sq, one_mul]

lemma fix_disjoint_Wsub (β : MulAut M3) (h3 : β ^ 3 = 1) :
    FixSub β ⊓ Wsub β = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨hxF, hxW⟩ := Subgroup.mem_inf.mp hx
  have h1 : rhoHom β x = 1 := rho_eq_one_of_mem_Wsub β h3 hxW
  have h2 : rhoHom β x = x := rho_eq_self_of_mem_fix β hxF
  have : x = 1 := by rw [← h2, h1]
  simpa using this


/-! ### `|Fix β| = 2` and `|W| = 4` -/

theorem card_M3 : Nat.card M3 = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The type of fixed points of `β`, as a subgroup and as the fixed-point set of the permutation,
are canonically equivalent. -/
private def fixEquivFixedPoints (β : MulAut M3) :
    ↥(FixSub β) ≃ ↑(Function.fixedPoints ((β : M3 → M3))) where
  toFun x := ⟨x.1, by
    have h := (fix_mem_iff β x.1).mp x.2
    rw [Function.mem_fixedPoints, Function.IsFixedPt]
    exact h⟩
  invFun x := ⟨x.1, by
    have h : β x.1 = x.1 := by
      have h2 := x.2
      rw [Function.mem_fixedPoints, Function.IsFixedPt] at h2
      exact h2
    exact (fix_mem_iff β x.1).mpr h⟩
  left_inv x := rfl
  right_inv x := rfl

lemma card_fix_eq_fixedPoints (β : MulAut M3) :
    Nat.card ↥(FixSub β) = Fintype.card ↑(Function.fixedPoints ((β : M3 → M3))) := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (fixEquivFixedPoints β)

lemma fix_modEq (β : MulAut M3) (h3 : β ^ 3 = 1) :
    Nat.card ↥(FixSub β) ≡ 8 [MOD 3] := by
  haveI hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f : Function.End M3 := (β : M3 → M3)
  have hf : f ^ 3 ^ 1 = 1 := by
    show f ^ 3 = 1
    funext x
    show β (β (β x)) = x
    exact beta3_apply β h3 x
  have h := Equiv.Perm.card_fixedPoints_modEq (α := M3) (p := 3) (n := 1) hf
  rw [← card_fix_eq_fixedPoints β] at h
  rw [show Fintype.card M3 = 8 from by decide] at h
  exact h.symm

lemma card_fix_dvd (β : MulAut M3) : Nat.card ↥(FixSub β) ∣ 8 := by
  have h := Subgroup.card_subgroup_dvd_card (FixSub β)
  rwa [card_M3] at h

lemma card_fix_mul_card_W (β : MulAut M3) :
    Nat.card ↥(FixSub β) * Nat.card ↥(Wsub β) = 8 := by
  have h1 : (f1Hom β).ker.index = Nat.card ↥(f1Hom β).range := Subgroup.index_ker _
  have h2 := Subgroup.card_mul_index (H := (f1Hom β).ker)
  rw [h1] at h2
  simp only [Wsub] at h2 ⊢
  rw [show Nat.card ↥(f1Hom β).ker = Nat.card ↥(FixSub β) from by rw [f1_ker], card_M3] at h2
  exact h2

lemma card_fix_ne_top (β : MulAut M3) (hne : β ≠ 1) : FixSub β ≠ ⊤ := by
  intro htop
  apply hne
  refine MulEquiv.ext (fun x => ?_)
  have hx : x ∈ FixSub β := by rw [htop]; exact Subgroup.mem_top x
  exact (fix_mem_iff β x).mp hx

/-- **The fixed subgroup of a nontrivial order-3 automorphism of `C₂³` has order 2.** -/
theorem card_fix (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1) :
    Nat.card ↥(FixSub β) = 2 := by
  have hdvd := card_fix_dvd β
  have hmod := fix_modEq β h3
  have hne8 : Nat.card ↥(FixSub β) ≠ 8 := by
    intro h8
    exact card_fix_ne_top β hne (Subgroup.eq_top_of_card_eq (FixSub β) (by rw [h8, card_M3]))
  have hle : Nat.card ↥(FixSub β) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : Nat.card ↥(FixSub β) ≠ 0 := by
    haveI : Nonempty ↥(FixSub β) := ⟨⟨1, Subgroup.one_mem _⟩⟩
    haveI : Fintype ↥(FixSub β) := inferInstance
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero
  have hmod' : Nat.card ↥(FixSub β) % 3 = 2 := by
    have h := hmod
    rw [Nat.ModEq] at h
    omega
  have hmem : Nat.card ↥(FixSub β) ∈ ({1, 2, 4, 8} : Finset ℕ) := by
    have h := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
    rwa [show Nat.divisors 8 = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  all_goals omega

/-- **`W = im(1 + β)` has order 4.** -/
theorem card_W (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1) :
    Nat.card ↥(Wsub β) = 4 := by
  have h := card_fix_mul_card_W β
  rw [card_fix β h3 hne] at h
  omega


/-! ### `M3 = Fix × W` -/

lemma beta_inv_eq_sq (β : MulAut M3) (h3 : β ^ 3 = 1) : β⁻¹ = β ^ 2 := by
  have h : β * β ^ 2 = 1 := by
    rw [← pow_succ', show (2 + 1) = 3 from rfl, h3]
  exact (eq_inv_of_mul_eq_one_right h).symm

theorem M3_inv (x : M3) : x⁻¹ = x := by
  have h : x * x = 1 := by rw [← pow_two]; exact M3_sq x
  exact (eq_inv_of_mul_eq_one_right h).symm

lemma rho_mem_fix (β : MulAut M3) (h3 : β ^ 3 = 1) (x : M3) : rhoHom β x ∈ FixSub β := by
  rw [fix_mem_iff]
  show β (x * β x * (β ^ 2) x) = x * β x * (β ^ 2) x
  simp only [map_mul, pow_two, MulAut.mul_apply]
  rw [beta3_apply β h3 x]
  ac_rfl

lemma mul_rho_mem_W (β : MulAut M3) (h3 : β ^ 3 = 1) (x : M3) :
    x * (rhoHom β x)⁻¹ ∈ Wsub β := by
  refine (mem_Wsub β _).mpr ⟨x * (β ^ 2) x, ?_⟩
  show x * (β ^ 2) x * (β (x * (β ^ 2) x))⁻¹ = x * (x * β x * (β ^ 2) x)⁻¹
  simp only [map_mul, pow_two, MulAut.mul_apply, M3_inv]
  rw [beta3_apply β h3 x]
  ac_rfl

/-- the `(fix part, W part)` decomposition function -/
private noncomputable def e0Fun (β : MulAut M3) (h3 : β ^ 3 = 1) (x : M3) :
    ↥(FixSub β) × ↥(Wsub β) :=
  (⟨rhoHom β x, rho_mem_fix β h3 x⟩, ⟨x * (rhoHom β x)⁻¹, mul_rho_mem_W β h3 x⟩)

theorem e0Fun_mul (β : MulAut M3) (h3 : β ^ 3 = 1) (x y : M3) :
    e0Fun β h3 (x * y) = e0Fun β h3 x * e0Fun β h3 y := by
  have hrho : rhoHom β (x * y) = rhoHom β x * rhoHom β y := map_mul _ _ _
  refine Prod.ext ?_ ?_
  · exact Subtype.ext hrho
  · refine Subtype.ext ?_
    show x * y * (rhoHom β (x * y))⁻¹ = (x * (rhoHom β x)⁻¹) * (y * (rhoHom β y)⁻¹)
    rw [hrho, mul_inv_rev]
    ac_rfl

theorem e0Fun_one (β : MulAut M3) (h3 : β ^ 3 = 1) : e0Fun β h3 1 = 1 := by
  refine Prod.ext ?_ ?_
  · exact Subtype.ext (map_one _)
  · refine Subtype.ext ?_
    show (1 : M3) * (rhoHom β 1)⁻¹ = 1
    rw [map_one, inv_one, mul_one]

/-- the multiplication map `Fix × W → M3` is injective -/
theorem fix_mul_W_injective (β : MulAut M3) (h3 : β ^ 3 = 1) :
    Function.Injective (fun p : ↥(FixSub β) × ↥(Wsub β) => p.1.1 * p.2.1) := by
  rintro ⟨⟨f1, hf1⟩, ⟨w1, hw1⟩⟩ ⟨⟨f2, hf2⟩, ⟨w2, hw2⟩⟩ h
  change f1 * w1 = f2 * w2 at h
  have hdisj : FixSub β ⊓ Wsub β = ⊥ := fix_disjoint_Wsub β h3
  have h' : f2⁻¹ * f1 = w2 * w1⁻¹ := by
    calc f2⁻¹ * f1 = f2⁻¹ * (f1 * w1) * w1⁻¹ := by group
      _ = f2⁻¹ * (f2 * w2) * w1⁻¹ := by rw [h]
      _ = w2 * w1⁻¹ := by group
  have hmem : f2⁻¹ * f1 ∈ FixSub β ⊓ Wsub β := by
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · exact (FixSub β).mul_mem ((FixSub β).inv_mem hf2) hf1
    · rw [h']; exact (Wsub β).mul_mem hw2 ((Wsub β).inv_mem hw1)
  rw [hdisj] at hmem
  have h1 : f2⁻¹ * f1 = 1 := by simpa using hmem
  have hf : f1 = f2 := by
    calc f1 = f2 * (f2⁻¹ * f1) := by group
      _ = f2 := by rw [h1, mul_one]
  have hw : w1 = w2 := by
    have h2 : w2 * w1⁻¹ = 1 := by rw [← h', h1]
    have h3' : w2 = w1 := by
      calc w2 = (w2 * w1⁻¹) * w1 := by group
        _ = w1 := by rw [h2, one_mul]
    exact h3'.symm
  exact Prod.ext (Subtype.ext hf) (Subtype.ext hw)

/-- **`M3 ≅ Fix(β) × im(1+β)`** for a nontrivial order-3 automorphism `β` of `C₂³`. -/
private noncomputable def e0 (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1) :
    M3 ≃* ↥(FixSub β) × ↥(Wsub β) where
  toFun := e0Fun β h3
  invFun p := p.1.1 * p.2.1
  left_inv x := by
    show (rhoHom β x) * (x * (rhoHom β x)⁻¹) = x
    rw [M3_inv]
    calc (rhoHom β x) * (x * rhoHom β x) = x * (rhoHom β x * rhoHom β x) := by ac_rfl
      _ = x := by rw [← pow_two, M3_sq, mul_one]
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨w, hw⟩⟩
    show e0Fun β h3 (f * w) = (⟨f, hf⟩, ⟨w, hw⟩)
    have hrho_f : rhoHom β f = f := rho_eq_self_of_mem_fix β hf
    have hrho_w : rhoHom β w = 1 := rho_eq_one_of_mem_Wsub β h3 hw
    have hrho : rhoHom β (f * w) = f := by
      rw [map_mul, hrho_f, hrho_w, mul_one]
    refine Prod.ext ?_ ?_
    · exact Subtype.ext hrho
    · refine Subtype.ext ?_
      show f * w * (rhoHom β (f * w))⁻¹ = w
      rw [hrho, M3_inv]
      calc f * w * f = w * (f * f) := by ac_rfl
        _ = w := by rw [← pow_two, M3_sq, mul_one]
  map_mul' := e0Fun_mul β h3

/-- `W` has exponent two -/
theorem Wsub_sq (β : MulAut M3) (w : ↥(Wsub β)) : w ^ 2 = 1 := by
  refine Subtype.ext ?_
  show w.1 ^ 2 = 1
  exact M3_sq w.1



/-! ### The restricted action of `β` on `W` -/

private noncomputable def betaW (β : MulAut M3) (h3 : β ^ 3 = 1) : MulAut ↥(Wsub β) where
  toFun w := ⟨β w.1, Wsub_invariant β h3 w.2⟩
  invFun w := ⟨(β ^ 2) w.1, Wsub_invariant_pow β h3 w.2 2⟩
  left_inv w := by
    refine Subtype.ext ?_
    show (β ^ 2) (β w.1) = w.1
    exact beta3_apply β h3 w.1
  right_inv w := by
    refine Subtype.ext ?_
    show β ((β ^ 2) w.1) = w.1
    exact beta3_apply β h3 w.1
  map_mul' w z := by
    refine Subtype.ext ?_
    show β (w.1 * z.1) = β w.1 * β z.1
    rw [map_mul]

lemma betaW_apply (β : MulAut M3) (h3 : β ^ 3 = 1) (w : ↥(Wsub β)) :
    (betaW β h3 w : M3) = β w.1 := rfl

lemma betaW_pow_three (β : MulAut M3) (h3 : β ^ 3 = 1) :
    betaW β h3 * betaW β h3 * betaW β h3 = 1 := by
  refine MulEquiv.ext (fun w => ?_)
  refine Subtype.ext ?_
  show β (β (β w.1)) = w.1
  exact beta3_apply β h3 w.1

lemma betaW_sq (β : MulAut M3) (h3 : β ^ 3 = 1) (w : ↥(Wsub β)) :
    betaW β h3 (betaW β h3 w) = w * betaW β h3 w := by
  refine Subtype.ext ?_
  show (β ^ 2) w.1 = w.1 * β w.1
  have h := rho_eq_one_of_mem_Wsub β h3 w.2
  have h' : (β ^ 2) w.1 = (w.1 * β w.1)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [h', M3_inv]

lemma Wsub_nontrivial (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1) :
    Nontrivial ↥(Wsub β) := by
  have h : Nat.card ↥(Wsub β) = 4 := card_W β h3 hne
  haveI : Fintype ↥(Wsub β) := inferInstance
  exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card, h]; norm_num)

lemma Wsub_comm (β : MulAut M3) (a b : ↥(Wsub β)) : a * b = b * a :=
  Subtype.ext (mul_comm a.1 b.1)

/-! ### `W ≅ C₂ × C₂` as `C₃`-sets: the map `eW` -/

/-- A hom from the cyclic group of order two sending the generator to `x`. -/
private noncomputable def z2hom {P : Type*} [Group P] (x : P) (hx2 : x ^ 2 = 1) :
    Multiplicative (ZMod 2) →* P where
  toFun t := x ^ t.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add, pow_eq_pow_mod (a.toAdd.val + b.toAdd.val) hx2]

private lemma z2hom_ofAdd_one {P : Type*} [Group P] (x : P) (hx2 : x ^ 2 = 1) :
    z2hom x hx2 (Multiplicative.ofAdd (1 : ZMod 2)) = x := by
  change x ^ (1 : ZMod 2).val = x
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [h1, pow_one]

private lemma z2hom_ofAdd_zero {P : Type*} [Group P] (x : P) (hx2 : x ^ 2 = 1) :
    z2hom x hx2 (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change x ^ (0 : ZMod 2).val = 1
  rw [ZMod.val_zero, pow_zero]

private def projN1 : N →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.1
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

private def projN2 : N →* Multiplicative (ZMod 2) where
  toFun t := Multiplicative.ofAdd t.toAdd.2
  map_one' := rfl
  map_mul' a b := by simp [toAdd_mul]

/-- A hom `C₂ × C₂ →* P` sending the two generators to `x` and `y`. -/
private noncomputable def pairHom {P : Type*} [Group P] (x y : P) (hx2 : x ^ 2 = 1)
    (hy2 : y ^ 2 = 1) (hcomm : ∀ a b : P, a * b = b * a) :
    N →* P := by
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  exact (z2hom x hx2).comp projN1 * (z2hom y hy2).comp projN2

private lemma pairHom_ofAdd {P : Type*} [Group P] (x y : P) (hx2 : x ^ 2 = 1)
    (hy2 : y ^ 2 = 1) (hcomm : ∀ a b : P, a * b = b * a) (a b : ZMod 2) :
    pairHom x y hx2 hy2 hcomm (Multiplicative.ofAdd (a, b)) = x ^ a.val * y ^ b.val := by
  letI : CommMonoid P := { ‹Group P› with mul_comm := hcomm }
  simp [pairHom, z2hom, projN1, projN2, toAdd_ofAdd]

/-- `N = C₂ × C₂ →* W` sending `(1,0) ↦ w₀` and `(0,1) ↦ β w₀`. -/
private noncomputable def eWhom (β : MulAut M3) (h3 : β ^ 3 = 1) (w0 : ↥(Wsub β)) :
    N →* ↥(Wsub β) :=
  pairHom w0 (betaW β h3 w0) (Wsub_sq β w0) (Wsub_sq β (betaW β h3 w0))
    (fun a b => Subtype.ext (mul_comm a.1 b.1))

private lemma eWhom_apply (β : MulAut M3) (h3 : β ^ 3 = 1) (w0 : ↥(Wsub β))
    (a b : ZMod 2) :
    eWhom β h3 w0 (Multiplicative.ofAdd (a, b)) =
      w0 ^ a.val * (betaW β h3 w0) ^ b.val :=
  pairHom_ofAdd _ _ _ _ _ a b

private lemma N_cases : ∀ x : N,
    x = 1 ∨ x = Multiplicative.ofAdd ((1 : ZMod 2), 0) ∨
      x = Multiplicative.ofAdd ((0 : ZMod 2), 1) ∨
      x = Multiplicative.ofAdd ((1 : ZMod 2), 1) := by
  decide

private lemma eWhom_injective (β : MulAut M3) (h3 : β ^ 3 = 1) (w0 : ↥(Wsub β))
    (hw0 : w0 ≠ 1) : Function.Injective (eWhom β h3 w0) := by
  have hWinv : ∀ w : ↥(Wsub β), w⁻¹ = w := by
    intro w
    have h : w * w = 1 := by rw [← pow_two]; exact Wsub_sq β w
    exact (eq_inv_of_mul_eq_one_right h).symm
  have hker : ∀ x : N, eWhom β h3 w0 x = 1 → x = 1 := by
    intro x hx
    rcases N_cases x with h | h | h | h
    · exact h
    · exfalso
      rw [h, eWhom_apply] at hx
      have h1val : (1 : ZMod 2).val = 1 := by decide
      simp only [h1val, ZMod.val_zero, pow_one, pow_zero, one_mul, mul_one] at hx
      exact hw0 hx
    · exfalso
      rw [h, eWhom_apply] at hx
      have h1val : (1 : ZMod 2).val = 1 := by decide
      simp only [h1val, ZMod.val_zero, pow_one, pow_zero, one_mul, mul_one] at hx
      have h1 : betaW β h3 w0 = 1 := by simpa using hx
      have h2 : w0 = 1 := (betaW β h3).injective (by rw [h1, map_one])
      exact hw0 h2
    · exfalso
      rw [h, eWhom_apply] at hx
      have h1val : (1 : ZMod 2).val = 1 := by decide
      simp only [h1val, pow_one] at hx
      have hinv : betaW β h3 w0 = w0⁻¹ := eq_inv_of_mul_eq_one_right hx
      have hw1 : betaW β h3 w0 = w0 := by rw [hinv, hWinv]
      have hfix : w0.1 ∈ FixSub β := by
        rw [fix_mem_iff]
        have h3' : β w0.1 = (betaW β h3 w0 : M3) := rfl
        rw [h3', hw1]
      have hmem : w0.1 ∈ FixSub β ⊓ Wsub β := Subgroup.mem_inf.mpr ⟨hfix, w0.2⟩
      rw [fix_disjoint_Wsub β h3] at hmem
      have h1 : w0.1 = 1 := by simpa using hmem
      exact hw0 (Subtype.ext h1)
  intro x y hxy
  have h1 : x * y⁻¹ = 1 := by
    refine hker (x * y⁻¹) ?_
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  exact mul_inv_eq_one.mp h1

/-- **`N ≅ W` as `C₃`-sets**, where `C₃` acts on `N` by `σ` and on `W` by `β`. -/
private noncomputable def eWiso (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (w0 : ↥(Wsub β)) (hw0 : w0 ≠ 1) : N ≃* ↥(Wsub β) :=
  MulEquiv.ofBijective (f := eWhom β h3 w0) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eWhom_injective β h3 w0 hw0, ?_⟩
    rw [show Fintype.card N = 4 from by decide, show Fintype.card ↥(Wsub β) = 4 from ?_]
    rw [← Nat.card_eq_fintype_card]
    exact card_W β h3 hne)

private lemma eWiso_apply (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (w0 : ↥(Wsub β)) (hw0 : w0 ≠ 1) (x : N) :
    eWiso β h3 hne w0 hw0 x = eWhom β h3 w0 x :=
  MulEquiv.ofBijective_apply (eWhom β h3 w0) _ x

/-- The action of `σ`'s generator `T` on `N` corresponds to `β`'s action on `W`. -/
private lemma eWiso_T (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (w0 : ↥(Wsub β)) (hw0 : w0 ≠ 1) (x : N) :
    eWiso β h3 hne w0 hw0 (T x) = betaW β h3 (eWiso β h3 hne w0 hw0 x) := by
  have h1val : (1 : ZMod 2).val = 1 := by decide
  rw [eWiso_apply, eWiso_apply]
  rcases N_cases x with h | h | h | h
  · rw [h, map_one, map_one, map_one (betaW β h3)]
  · rw [h]
    rw [show T (Multiplicative.ofAdd ((1 : ZMod 2), 0)) =
      Multiplicative.ofAdd ((0 : ZMod 2), 1) from by decide]
    rw [eWhom_apply, eWhom_apply]
    simp only [h1val, ZMod.val_zero, pow_one, pow_zero, one_mul, mul_one]
  · rw [h]
    rw [show T (Multiplicative.ofAdd ((0 : ZMod 2), 1)) =
      Multiplicative.ofAdd ((1 : ZMod 2), 1) from by decide]
    rw [eWhom_apply, eWhom_apply]
    simp only [h1val, ZMod.val_zero, pow_one, pow_zero, mul_one, one_mul]
    rw [betaW_sq]
  · rw [h]
    rw [show T (Multiplicative.ofAdd ((1 : ZMod 2), 1)) =
      Multiplicative.ofAdd ((1 : ZMod 2), 0) from by decide]
    rw [eWhom_apply, eWhom_apply]
    simp only [h1val, ZMod.val_zero, pow_one, pow_zero, mul_one, one_mul]
    rw [map_mul, betaW_sq]
    refine Subtype.ext ?_
    show w0.1 = β w0.1 * (w0.1 * β w0.1)
    have hsq2 : β w0.1 * β w0.1 = 1 := by rw [← pow_two]; exact M3_sq (β w0.1)
    calc w0.1 = w0.1 * (β w0.1 * β w0.1) := by rw [hsq2, mul_one]
      _ = β w0.1 * (w0.1 * β w0.1) := by ac_rfl


/-! ### The final assembly: `C₂³ ⋊ C₃ ≅ C₂ × A₄` -/

/-- A semidirect product `(A × N) ⋊ H` with the action trivial on the first factor splits as
`A × (N ⋊ H)`. -/
private noncomputable def semidirect_prod_split {A N H : Type*} [Group A] [Group N] [Group H]
    {ψ : H →* MulAut N} {φ : H →* MulAut (A × N)}
    (hφ : ∀ (h : H) (x : A × N), φ h x = (x.1, ψ h x.2)) :
    (A × N) ⋊[φ] H ≃* A × (N ⋊[ψ] H) where
  toFun x := (x.1.1, SemidirectProduct.mk x.1.2 x.2)
  invFun y := SemidirectProduct.mk (y.1, y.2.1) y.2.2
  left_inv x := by rcases x with ⟨⟨a, n⟩, h⟩; rfl
  right_inv y := by rcases y with ⟨a, ⟨n, h⟩⟩; rfl
  map_mul' x y := by
    rcases x with ⟨⟨a1, n1⟩, h1⟩
    rcases y with ⟨⟨a2, n2⟩, h2⟩
    have hh := hφ h1 (a2, n2)
    show (a1 * (φ h1 (a2, n2)).1, SemidirectProduct.mk (n1 * (φ h1 (a2, n2)).2) (h1 * h2)) =
      (a1, SemidirectProduct.mk n1 h1) * (a2, SemidirectProduct.mk n2 h2)
    rw [hh]
    simp only [Prod.mk_mul_mk, SemidirectProduct.mul_def, Prod.fst_mul, Prod.snd_mul]

/-- `β = φ(ofAdd 1)` has order three. -/
theorem beta_pow_three (φ : H3 →* MulAut M3) :
    (φ (Multiplicative.ofAdd (1 : ZMod 3))) ^ 3 = 1 := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
    rw [← ofAdd_nsmul (3 : ℕ) (1 : ZMod 3)]
    rw [show (3 : ℕ) • (1 : ZMod 3) = 0 from by decide]
    rfl
  rw [← map_pow, h1, map_one]

private lemma eWiso_T_pow (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (w0 : ↥(Wsub β)) (hw0 : w0 ≠ 1) (k : ℕ) (x : N) :
    eWiso β h3 hne w0 hw0 ((T ^ k) x) =
      (betaW β h3 ^ k) (eWiso β h3 hne w0 hw0 x) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, pow_succ', MulAut.mul_apply, eWiso_T, ih]

/-- The `C₃`-action on `W` corresponding to `σ` on `N` under `eWiso`. -/
private noncomputable def psiW (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (w0 : ↥(Wsub β)) (hw0 : w0 ≠ 1) : H3 →* MulAut ↥(Wsub β) :=
  (MulAut.congr (eWiso β h3 hne w0 hw0)).toMonoidHom.comp sigma

private lemma h3_eq_pow (h : H3) : h = (Multiplicative.ofAdd (1 : ZMod 3)) ^ h.toAdd.val := by
  conv_rhs => rw [← ofAdd_nsmul (h.toAdd.val) (1 : ZMod 3)]
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

private lemma psiW_apply (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (w0 : ↥(Wsub β)) (hw0 : w0 ≠ 1) (h : H3) (w : ↥(Wsub β)) :
    psiW β h3 hne w0 hw0 h w =
      eWiso β h3 hne w0 hw0 ((sigma h) ((eWiso β h3 hne w0 hw0).symm w)) := rfl

private lemma betaW_pow_apply (β : MulAut M3) (h3 : β ^ 3 = 1) (k : ℕ) (w : ↥(Wsub β)) :
    ((betaW β h3 ^ k) w : M3) = (β ^ k) w.1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, pow_succ', MulAut.mul_apply, betaW_apply, ih]

private lemma e0_apply_fix_mul (β : MulAut M3) (h3 : β ^ 3 = 1) (hne : β ≠ 1)
    (f : ↥(FixSub β)) (w : ↥(Wsub β)) :
    e0 β h3 hne (f.1 * w.1) = (f, w) :=
  MulEquiv.apply_symm_apply (e0 β h3 hne) (f, w)

/-- The action `φ` on the cube, transported along `M3 ≅ Fix × W`, acts trivially on `Fix` and
via `psiW` on `W`. -/
private lemma phi_split (φ : H3 →* MulAut M3) (hφ : φ (Multiplicative.ofAdd 1) ≠ 1)
    (w0 : ↥(Wsub (φ (Multiplicative.ofAdd 1)))) (hw0 : w0 ≠ 1) :
    ∀ (h : H3) (x : ↥(FixSub (φ (Multiplicative.ofAdd 1))) ×
        ↥(Wsub (φ (Multiplicative.ofAdd 1)))),
      (MulAut.congr (e0 (φ (Multiplicative.ofAdd 1)) (beta_pow_three φ) hφ) (φ h)) x =
        (x.1, psiW (φ (Multiplicative.ofAdd 1)) (beta_pow_three φ) hφ w0 hw0 h x.2) := by
  intro h x
  rcases x with ⟨f, w⟩
  have hk : φ h = (φ (Multiplicative.ofAdd 1)) ^ h.toAdd.val := by
    conv_lhs => rw [h3_eq_pow h]
    rw [map_pow]
  have hσ : sigma h = T ^ h.toAdd.val := by
    conv_lhs => rw [h3_eq_pow h]
    rw [map_pow, sigma_ofAdd_one]
  rw [MulAut.congr_apply, hk, psiW_apply, hσ]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  rw [show (e0 (φ (Multiplicative.ofAdd 1)) (beta_pow_three φ) hφ).symm (f, w) = f.1 * w.1
    from rfl]
  rw [map_mul]
  rw [show ((φ (Multiplicative.ofAdd 1)) ^ h.toAdd.val) f.1 = f.1
    from fix_pow_apply _ ((fix_mem_iff _ f.1).mp f.2) _]
  have hw' : ((φ (Multiplicative.ofAdd 1)) ^ h.toAdd.val) w.1 ∈
      Wsub (φ (Multiplicative.ofAdd 1)) := Wsub_invariant_pow _ (beta_pow_three φ) w.2 _
  have happly := MulEquiv.apply_symm_apply
    (e0 (φ (Multiplicative.ofAdd 1)) (beta_pow_three φ) hφ)
    (f, (⟨((φ (Multiplicative.ofAdd 1)) ^ h.toAdd.val) w.1, hw'⟩ :
      ↥(Wsub (φ (Multiplicative.ofAdd 1)))))
  rw [show e0 (φ (Multiplicative.ofAdd 1)) (beta_pow_three φ) hφ
        (f.1 * ((φ (Multiplicative.ofAdd 1)) ^ h.toAdd.val) w.1) =
      (f, (⟨((φ (Multiplicative.ofAdd 1)) ^ h.toAdd.val) w.1, hw'⟩ :
        ↥(Wsub (φ (Multiplicative.ofAdd 1))))) from happly]
  refine Prod.ext rfl ?_
  rw [eWiso_T_pow, MulEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [betaW_pow_apply]

/-- **`C₂³ ⋊ C₃ ≅ C₂ × A₄`** for every nontrivial action of `C₃` on the cube `C₂³`. -/
theorem cube_semidirect (φ : H3 →* MulAut M3) (hφ : φ (Multiplicative.ofAdd 1) ≠ 1) :
    Nonempty ((M3 ⋊[φ] H3) ≃*
      (Multiplicative (ZMod 2) × ↥(alternatingGroup (Fin 4)))) := by
  classical
  set β := φ (Multiplicative.ofAdd (1 : ZMod 3)) with hβ
  have h3 : β ^ 3 = 1 := beta_pow_three φ
  haveI : Nontrivial ↥(Wsub β) := Wsub_nontrivial β h3 hφ
  obtain ⟨w0, hw0⟩ := exists_ne (1 : ↥(Wsub β))
  -- the `C₃`-action on the two factors
  let φ' : H3 →* MulAut (↥(FixSub β) × ↥(Wsub β)) :=
    (MulAut.congr (e0 β h3 hφ)).toMonoidHom.comp φ
  let ψ : H3 →* MulAut ↥(Wsub β) := psiW β h3 hφ w0 hw0
  have hsplit : ∀ (h : H3) (x : ↥(FixSub β) × ↥(Wsub β)), φ' h x = (x.1, ψ h x.2) := by
    intro h x
    exact phi_split φ hφ w0 hw0 h x
  -- `M3 ≅ Fix × W` transports the action
  have e1 : (M3 ⋊[φ] H3) ≃* ((↥(FixSub β) × ↥(Wsub β)) ⋊[φ'] H3) :=
    SemidirectProduct.congr' (e0 β h3 hφ) (MulEquiv.refl H3)
  -- the trivial first factor splits off
  have e2 : ((↥(FixSub β) × ↥(Wsub β)) ⋊[φ'] H3) ≃* (↥(FixSub β) × (↥(Wsub β) ⋊[ψ] H3)) :=
    semidirect_prod_split hsplit
  -- `W ≅ N` identifies the `C₃`-action with `σ`
  have e3 : (N ⋊[sigma] H3) ≃* (↥(Wsub β) ⋊[ψ] H3) :=
    SemidirectProduct.congr' (eWiso β h3 hφ w0 hw0) (MulEquiv.refl H3)
  -- `Fix ≅ C₂`
  have hF2 : Nat.card ↥(FixSub β) = 2 := card_fix β h3 hφ
  haveI hFcyc : IsCyclic ↥(FixSub β) := isCyclic_of_prime_card hF2
  have eF : ↥(FixSub β) ≃* Multiplicative (ZMod 2) :=
    (hF2 ▸ zmodCyclicMulEquiv hFcyc).symm
  obtain ⟨eA⟩ := a4_as_semidirect
  exact ⟨e1.trans (e2.trans ((MulEquiv.prodCongr eF e3.symm).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) eA.symm)))⟩

/-! ## Axiom audit -/


end V4C3
/-! ### Assembly of the dichotomy -/

section Assembly

variable {G : Type} [Group G]

/-- The remaining gap, isolated: the **elementary abelian** case.

If `P = π⁻¹(V₄)` is elementary abelian and `β` is the (nontrivial, order `3`) action of a
generator of the `C₃`-complement, whose fixed subgroup is exactly `K`, then `G ≅ C₂ × A₄`. -/
private def C2CubedInput : Prop :=
  ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal] (hK2 : Nat.card ↥K = 2)
    (P : Subgroup G) (hP : P.Normal), Nat.card ↥P = 8 →
    (H : Subgroup G) → Nat.card ↥H = 3 →
    (φ : ↥H →* MulAut ↥P) → (eH : ↥H ≃* Multiplicative (ZMod 3)) →
    φ (eH.symm (Multiplicative.ofAdd 1)) ≠ 1 →
    (eC : ↥P ≃* C2Cubed) → (G ≃* (↥P ⋊[φ] ↥H)) → Nonempty (G ≃* C2A4)

/-- **The `A₄`-by-`C₂` dichotomy**, given the elementary abelian case.

If `|G| = 24` and `K ◁ G` has order `2` with `G ⧸ K ≅ A₄`, then
`G ≅ C₂ × A₄` or `G ≅ SL(2,3)`. -/
theorem a4_extension_dichotomy_of (h2 : C2CubedInput) (G : Type) [Group G] (hG : Nat.card G = 24)
    (K : Subgroup G) [K.Normal] (hK2 : Nat.card ↥K = 2)
    (hq : Nonempty (G ⧸ K ≃* ↥(alternatingGroup (Fin 4)))) :
    Nonempty (G ≃* C2A4) ∨ Nonempty (G ≃* SL23) := by
  classical
  obtain ⟨e⟩ := hq
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have hPn : (V4pre K e).Normal := V4pre_normal K e
  haveI := hPn
  have hP8 : Nat.card ↥(V4pre K e) = 8 := V4pre_card hG K e
  have hKP : K ≤ V4pre K e := le_V4pre K e
  -- the Sylow `3`-subgroup and the complement relation
  obtain ⟨H, hH3⟩ : ∃ H : Subgroup G, Nat.card ↥H = 3 :=
    ⟨(Classical.arbitrary (Sylow 3 G) : Subgroup G), sylow3_card hG _⟩
  have hcompl : (V4pre K e).IsComplement' H := by
    refine Subgroup.isComplement'_of_coprime ?_ ?_
    · rw [hP8, hH3, hG]
    · rw [hP8, hH3]
      norm_num
  have hdisj : V4pre K e ⊓ H = ⊥ := disjoint_iff.mp (Subgroup.IsComplement'.disjoint hcompl)
  -- a generator of `H` and the identification `H ≃* C₃`
  haveI : Fintype ↥H := Fintype.ofFinite _
  obtain ⟨h₀, hh₀⟩ : ∃ h : ↥H, h ≠ 1 :=
    Fintype.exists_ne_of_one_lt_card (by rw [← Nat.card_eq_fintype_card, hH3]; norm_num) 1
  have hH3' : h₀ ^ 3 = 1 := by
    have h := pow_card_eq_one' (G := ↥H) (x := h₀)
    rwa [hH3] at h
  have hord : orderOf h₀ = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hH3') with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hh₀
    · exact h
  have hgen : ∀ x : ↥H, x ∈ Subgroup.zpowers h₀ := by
    have htop : Subgroup.zpowers h₀ = ⊤ := by
      refine Subgroup.eq_top_of_card_eq (H := Subgroup.zpowers h₀) ?_
      rw [Nat.card_zpowers, hord, hH3]
    intro x
    rw [htop]
    exact Subgroup.mem_top x
  let eH : ↥H ≃* Multiplicative (ZMod 3) :=
    (zmodMulEquivOfGenerator (G := ↥H) (g := h₀) hgen hH3).symm
  have heH : eH h₀ = Multiplicative.ofAdd 1 := by
    show (zmodMulEquivOfGenerator (G := ↥H) (g := h₀) hgen hH3).symm h₀
      = Multiplicative.ofAdd 1
    rw [MulEquiv.symm_apply_eq]
    exact (zmodMulEquivOfGenerator_apply_ofAdd_one hgen hH3).symm
  -- the action and the semidirect decomposition
  let φ : ↥H →* MulAut ↥(V4pre K e) := conjActionOf (V4pre K e) H hPn
  have E : G ≃* (↥(V4pre K e) ⋊[φ] ↥H) := (SemidirectProduct.mulEquivSubgroup hcompl).symm
  let β : MulAut ↥(V4pre K e) := φ h₀
  have hβ3 : β ^ 3 = 1 := by
    rw [← map_pow, hH3', map_one]
  have hfixK : ∀ x : ↥(V4pre K e), β x = x → (x : G) ∈ K := by
    intro x hx
    exact conjActionOf_fixed_le hG K hK2 e H hH3 hcompl h₀ hh₀ x hx
  have hψ : φ (eH.symm (Multiplicative.ofAdd 1)) ≠ 1 := by
    have h1 : eH.symm (Multiplicative.ofAdd 1) = h₀ := by
      rw [← heH, MulEquiv.symm_apply_apply]
    rw [h1]
    exact conjActionOf_ne_one hG K hK2 e H hH3 hcompl h₀ hh₀
  -- the exclusion count: `P` is `Q₈` or elementary abelian
  have hfixinv : ∀ x : ↥(V4pre K e), β x = x → x ^ 2 = 1 := by
    intro x hx
    have h1 : (x : G) ∈ K := hfixK x hx
    have h2 : ((⟨(x : G), h1⟩ : ↥K)) ^ 2 = 1 := by
      have h := pow_card_eq_one' (G := ↥K) (x := ⟨(x : G), h1⟩)
      rwa [hK2] at h
    exact Subtype.ext (by simpa using congrArg Subtype.val h2)
  rcases order8_aut3_dichotomy ↥(V4pre K e) hP8 β hβ3 hfixinv with hQ | hC
  · obtain ⟨eQ⟩ := hQ
    exact Or.inr (q8_case (V4pre K e) H φ eH hψ eQ E)
  · obtain ⟨eC⟩ := hC
    exact Or.inl (h2 G K hK2 (V4pre K e) hPn hP8 H hH3 φ eH hψ eC E)

end Assembly

/-! ### The `C₂³` case: `G ≅ C₂ × A₄` -/

section CubedCase

variable {G : Type} [Group G]

/-- **The `C₂³` case**: if the normal subgroup of order `8` is elementary abelian and the action of
the generator of the `C₃`-complement is nontrivial, then `G ≅ C₂ × A₄`. -/
theorem cube_case (P H : Subgroup G) [P.Normal] (φ : ↥H →* MulAut ↥P)
    (eH : ↥H ≃* Multiplicative (ZMod 3))
    (hψ : φ (eH.symm (Multiplicative.ofAdd 1)) ≠ 1) (eC : ↥P ≃* C2Cubed)
    (E : G ≃* (↥P ⋊[φ] ↥H)) : Nonempty (G ≃* C2A4) := by
  let ψ₁ : Multiplicative (ZMod 3) →* MulAut ↥P := φ.comp eH.symm
  have hψ₁ : ψ₁ (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    exact hψ (by simpa [ψ₁] using h)
  let ψ₂ : Multiplicative (ZMod 3) →* MulAut C2Cubed :=
    ((MulAut.congr eC : MulAut ↥P →* MulAut C2Cubed)).comp ψ₁
  have hψ₂ : ψ₂ (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    have h' : (MulAut.congr eC) (ψ₁ (Multiplicative.ofAdd 1)) = 1 := by simpa [ψ₂] using h
    refine hψ₁ ((MulAut.congr eC).injective ?_)
    rw [h', MulEquiv.map_one]
  have E1 : Nonempty ((↥P ⋊[φ] ↥H) ≃* (↥P ⋊[ψ₁] Multiplicative (ZMod 3))) :=
    ⟨SemidirectProduct.congr (MulEquiv.refl ↥P) eH (fun g => by
      refine MulEquiv.ext fun x => ?_
      show (φ g).trans (MulEquiv.refl ↥P) x = (MulEquiv.refl ↥P).trans (ψ₁ (eH g)) x
      show (φ g) x = ψ₁ (eH g) x
      simp [ψ₁])⟩
  have E2 : Nonempty ((↥P ⋊[ψ₁] Multiplicative (ZMod 3)) ≃*
      (C2Cubed ⋊[ψ₂] Multiplicative (ZMod 3))) :=
    ⟨SemidirectProduct.congr eC (MulEquiv.refl (Multiplicative (ZMod 3))) (fun g => by
      refine MulEquiv.ext fun x => ?_
      show eC (ψ₁ g x) = ψ₂ ((MulEquiv.refl (Multiplicative (ZMod 3))) g) (eC x)
      show eC (ψ₁ g x) = ψ₂ g (eC x)
      simp [ψ₂, MulAut.congr])⟩
  obtain ⟨E3⟩ := V4C3.cube_semidirect ψ₂ hψ₂
  exact ⟨E.trans (E1.some.trans (E2.some.trans E3))⟩

end CubedCase

/-- The elementary abelian case, discharged. -/
theorem c2cubed_input : C2CubedInput :=
  fun G _ K _ hK2 P _ hP8 H hH3 φ eH hψ eC E => cube_case P H φ eH hψ eC E

/-- **The `A₄`-by-`C₂` dichotomy** (`NL3`'s last blocker, `Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3`).

If `|G| = 24` and `K ◁ G` has order `2` with `G ⧸ K ≅ A₄`, then `G ≅ C₂ × A₄` or `G ≅ SL(2,3)`. -/
theorem a4_extension_dichotomy (G : Type) [Group G] (hG : Nat.card G = 24) (K : Subgroup G)
    [K.Normal] (hK2 : Nat.card ↥K = 2)
    (hq : Nonempty (G ⧸ K ≃* ↥(alternatingGroup (Fin 4)))) :
    Nonempty (G ≃* C2A4) ∨ Nonempty (G ≃* SL23) :=
  a4_extension_dichotomy_of c2cubed_input G hG K hK2 hq

/-! ### Axiom audit -/


end Census24
end A4D


/-! # 23 explicit groups of order 32 (stage 1: constructions) -/

namespace OMA.R_Erdos1160_g32

/-! ## Fintype / DecidableEq for semidirect products -/

private instance instFintypeSemidirect {N G : Type} [Group N] [Group G] (φ : G →* MulAut N)
    [Fintype N] [Fintype G] : Fintype (SemidirectProduct N G φ) :=
  Fintype.ofEquiv (N × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.1, s.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance instDecidableEqSemidirect {N G : Type} [Group N] [Group G] (φ : G →* MulAut N)
    [DecidableEq N] [DecidableEq G] : DecidableEq (SemidirectProduct N G φ) :=
  fun a b => decidable_of_iff (a.1 = b.1 ∧ a.2 = b.2)
    ⟨fun h => SemidirectProduct.ext h.1 h.2, fun h => ⟨congrArg (·.1) h, congrArg (·.2) h⟩⟩

lemma fintypeCard_semidirect {N G : Type} [Group N] [Group G] (φ : G →* MulAut N)
    [Fintype N] [Fintype G] :
    Fintype.card (SemidirectProduct N G φ) = Fintype.card N * Fintype.card G := by
  rw [Fintype.card_congr
    { toFun := fun s => (s.1, s.2)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, Fintype.card_prod]

/-! ## Elementary facts about cyclic groups -/

lemma card_mul_zmod (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

@[simp] lemma fintypeCard_mul_zmod (n : ℕ) [NeZero n] :
    Fintype.card (Multiplicative (ZMod n)) = n := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

lemma pow_card_zmod (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) : x ^ n = 1 := by
  have h := pow_card_eq_one' (x := x)
  rwa [card_mul_zmod n] at h

/-! ## Automorphisms of `C_8`, `C_16`, `C_4`, `V_4` -/

/-- `(x ^ 3) ^ 3 = x` in `C_8`. -/
lemma cube_cube (x : Multiplicative (ZMod 8)) : (x ^ 3) ^ 3 = x := by
  rw [← pow_mul, show 3 * 3 = 8 + 1 from rfl, pow_add, pow_one, pow_card_zmod, one_mul]

/-- `(x ^ 5) ^ 5 = x` in `C_8`. -/
lemma fifth_fifth (x : Multiplicative (ZMod 8)) : (x ^ 5) ^ 5 = x := by
  rw [← pow_mul, show 5 * 5 = 3 * 8 + 1 from rfl, pow_add, pow_mul, pow_card_zmod]
  simp

/-- The cubing automorphism of `C_8`. -/
private def cubeAut : MulAut (Multiplicative (ZMod 8)) where
  toFun x := x ^ 3
  invFun x := x ^ 3
  left_inv x := cube_cube x
  right_inv x := cube_cube x
  map_mul' x y := (Commute.all x y).mul_pow 3

/-- The fifth-power automorphism of `C_8`. -/
private def fifthAut : MulAut (Multiplicative (ZMod 8)) where
  toFun x := x ^ 5
  invFun x := x ^ 5
  left_inv x := fifth_fifth x
  right_inv x := fifth_fifth x
  map_mul' x y := (Commute.all x y).mul_pow 5

/-- `(x ^ 7) ^ 7 = x` in `C_16`. -/
lemma seven_seven (x : Multiplicative (ZMod 16)) : (x ^ 7) ^ 7 = x := by
  rw [← pow_mul, show 7 * 7 = 3 * 16 + 1 from rfl, pow_add, pow_mul, pow_card_zmod]
  simp

/-- `(x ^ 9) ^ 9 = x` in `C_16`. -/
lemma nine_nine (x : Multiplicative (ZMod 16)) : (x ^ 9) ^ 9 = x := by
  rw [← pow_mul, show 9 * 9 = 5 * 16 + 1 from rfl, pow_add, pow_mul, pow_card_zmod]
  simp

/-- Multiplication by `7` on `C_16` (order-2 automorphism, semidihedral action). -/
private def sevenAut : MulAut (Multiplicative (ZMod 16)) where
  toFun x := x ^ 7
  invFun x := x ^ 7
  left_inv x := seven_seven x
  right_inv x := seven_seven x
  map_mul' x y := (Commute.all x y).mul_pow 7

/-- Multiplication by `9` on `C_16` (order-2 automorphism, modular action). -/
private def nineAut : MulAut (Multiplicative (ZMod 16)) where
  toFun x := x ^ 9
  invFun x := x ^ 9
  left_inv x := nine_nine x
  right_inv x := nine_nine x
  map_mul' x y := (Commute.all x y).mul_pow 9

/-- Inversion on `C_4`. -/
private def invAutC4 : MulAut (Multiplicative (ZMod 4)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by
    show (x * y)⁻¹ = x⁻¹ * y⁻¹
    rw [mul_inv, mul_comm]

/-- The coordinate swap on `V_4 = C_2 × C_2`. -/
private def swapAutV4 : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).swap
  invFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).swap
  left_inv x := by rcases x with ⟨a, b⟩; rfl
  right_inv x := by rcases x with ⟨a, b⟩; rfl
  map_mul' x y := by rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rfl

lemma cubeAut_mul_self : cubeAut * cubeAut = 1 := by
  ext x
  show (x ^ 3) ^ 3 = x
  exact cube_cube x

lemma fifthAut_mul_self : fifthAut * fifthAut = 1 := by
  ext x
  show (x ^ 5) ^ 5 = x
  exact fifth_fifth x

lemma sevenAut_mul_self : sevenAut * sevenAut = 1 := by
  ext x
  show (x ^ 7) ^ 7 = x
  exact seven_seven x

lemma nineAut_mul_self : nineAut * nineAut = 1 := by
  ext x
  show (x ^ 9) ^ 9 = x
  exact nine_nine x

lemma invAutC4_mul_self : invAutC4 * invAutC4 = 1 := by
  ext x
  show (x⁻¹)⁻¹ = x
  exact inv_inv x

lemma swapAutV4_swap (x : Multiplicative (ZMod 2 × ZMod 2)) : swapAutV4 (swapAutV4 x) = x := by
  rcases x with ⟨a, b⟩
  rfl

lemma swapAutV4_mul_self : swapAutV4 * swapAutV4 = 1 := by
  refine MulEquiv.ext (fun x => ?_)
  show swapAutV4 (swapAutV4 x) = x
  exact swapAutV4_swap x

/-- The coordinate swap on `C_4 × C_4`. -/
private def swapC4C4 : MulAut (Multiplicative (ZMod 4 × ZMod 4)) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).swap
  invFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).swap
  left_inv x := by rcases x with ⟨a, b⟩; rfl
  right_inv x := by rcases x with ⟨a, b⟩; rfl
  map_mul' x y := by rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rfl

lemma swapC4C4_mul_self : swapC4C4 * swapC4C4 = 1 := by
  refine MulEquiv.ext (fun x => ?_)
  rcases x with ⟨a, b⟩
  rfl

/-- The involutive automorphism `(c^i, X^j) ↦ (c^{i + 2j}, X^j)` of `C_4 × C_2`. -/
private def pauliAut : MulAut (Multiplicative (ZMod 4 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd
    ((Multiplicative.toAdd x).1 + ((2 * (Multiplicative.toAdd x).2.val : ℕ) : ZMod 4),
      (Multiplicative.toAdd x).2)
  invFun x := Multiplicative.ofAdd
    ((Multiplicative.toAdd x).1 + ((2 * (Multiplicative.toAdd x).2.val : ℕ) : ZMod 4),
      (Multiplicative.toAdd x).2)
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_mul' x y := by revert x y; decide

lemma pauliAut_mul_self : pauliAut * pauliAut = 1 := by
  have h : ∀ x : Multiplicative (ZMod 4 × ZMod 2), pauliAut (pauliAut x) = x := by
    intro x; revert x; decide
  refine MulEquiv.ext (fun x => ?_)
  show pauliAut (pauliAut x) = x
  exact h x

/-! ## Parity quotients `C_4 ↠ C_2`, `C_8 ↠ C_2` and induced homs -/

/-- The parity quotient `C_4 →* C_2`. -/
private def castC4C2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun x := if (Multiplicative.toAdd x).val = 1 ∨ (Multiplicative.toAdd x).val = 3 then
    Multiplicative.ofAdd 1 else 1
  map_one' := by decide
  map_mul' := by decide

lemma castC4C2_gen : castC4C2 (Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd 1 := by
  decide

/-- The parity quotient `C_8 →* C_2`. -/
private def castC8C2 : Multiplicative (ZMod 8) →* Multiplicative (ZMod 2) where
  toFun x := if (Multiplicative.toAdd x).val % 2 = 1 then Multiplicative.ofAdd 1 else 1
  map_one' := by decide
  map_mul' := by decide

lemma castC8C2_gen : castC8C2 (Multiplicative.ofAdd (1 : ZMod 8)) = Multiplicative.ofAdd 1 := by
  decide

/-- A monoid hom `C_2 →* M` sending the generator to an involution `f`. -/
private def homOfTwo {M : Type} [Monoid M] (f : M) (hf : f * f = 1) :
    Multiplicative (ZMod 2) →* M where
  toFun x := if x = 1 then 1 else f
  map_one' := by simp
  map_mul' x y := by
    have hx : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by revert x; decide
    have hy : y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by revert y; decide
    have hg1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have hgg : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hg1, hgg, hf]

lemma homOfTwo_gen {M : Type} [Monoid M] (f : M) (hf : f * f = 1) :
    homOfTwo f hf (Multiplicative.ofAdd (1 : ZMod 2)) = f := by
  have hg1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [homOfTwo, hg1]

/-- A monoid hom `C_4 →* M` sending the generator to an involution `f`. -/
private def homOfFour {M : Type} [Monoid M] (f : M) (hf : f * f = 1) :
    Multiplicative (ZMod 4) →* M :=
  (homOfTwo f hf).comp castC4C2

lemma homOfFour_gen {M : Type} [Monoid M] (f : M) (hf : f * f = 1) :
    homOfFour f hf (Multiplicative.ofAdd (1 : ZMod 4)) = f := by
  simp only [homOfFour, MonoidHom.comp_apply, castC4C2_gen]
  exact homOfTwo_gen f hf

/-- A monoid hom `C_8 →* M` sending the generator to an involution `f`. -/
private def homOfEight {M : Type} [Monoid M] (f : M) (hf : f * f = 1) :
    Multiplicative (ZMod 8) →* M :=
  (homOfTwo f hf).comp castC8C2

lemma homOfEight_gen {M : Type} [Monoid M] (f : M) (hf : f * f = 1) :
    homOfEight f hf (Multiplicative.ofAdd (1 : ZMod 8)) = f := by
  simp only [homOfEight, MonoidHom.comp_apply, castC8C2_gen]
  exact homOfTwo_gen f hf

/-! ## The fourteen groups of order 16 (as in the `g16` artifact) -/

private abbrev A1 := Multiplicative (ZMod 16)
private abbrev A2 := Multiplicative (ZMod 8 × ZMod 2)
private abbrev A3 := Multiplicative (ZMod 4 × ZMod 4)
private abbrev A4 := Multiplicative (ZMod 4 × (ZMod 2 × ZMod 2))
private abbrev A5 := Multiplicative (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))

private abbrev D16 := DihedralGroup 8
private abbrev Q16 := QuaternionGroup 4
private abbrev D8C2 := DihedralGroup 4 × Multiplicative (ZMod 2)
private abbrev Q8C2 := QuaternionGroup 2 × Multiplicative (ZMod 2)
private abbrev SD16 := Multiplicative (ZMod 8) ⋊[homOfTwo cubeAut cubeAut_mul_self] Multiplicative (ZMod 2)
private abbrev M16 := Multiplicative (ZMod 8) ⋊[homOfTwo fifthAut fifthAut_mul_self] Multiplicative (ZMod 2)
private abbrev C4C4 := Multiplicative (ZMod 4) ⋊[homOfFour invAutC4 invAutC4_mul_self] Multiplicative (ZMod 4)
private abbrev V4C4 := Multiplicative (ZMod 2 × ZMod 2) ⋊[homOfFour swapAutV4 swapAutV4_mul_self]
  Multiplicative (ZMod 4)
private abbrev D8C4 := Multiplicative (ZMod 4 × ZMod 2) ⋊[homOfTwo pauliAut pauliAut_mul_self]
  Multiplicative (ZMod 2)

@[simp] lemma card_A1 : Nat.card A1 = 16 := by simp [card_mul_zmod]
@[simp] lemma card_A2 : Nat.card A2 = 16 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_A3 : Nat.card A3 = 16 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_A4 : Nat.card A4 = 16 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_A5 : Nat.card A5 = 16 := by simp [Nat.card_prod, card_mul_zmod]

@[simp] lemma card_D16 : Nat.card D16 = 16 := by
  simp [Nat.card_eq_fintype_card, DihedralGroup.card]

@[simp] lemma card_Q16 : Nat.card Q16 = 16 := by
  simp [Nat.card_eq_fintype_card, QuaternionGroup.card]

@[simp] lemma card_D8C2 : Nat.card D8C2 = 16 := by
  simp [Nat.card_prod, Nat.card_eq_fintype_card, DihedralGroup.card, card_mul_zmod]

@[simp] lemma card_Q8C2 : Nat.card Q8C2 = 16 := by
  simp [Nat.card_prod, Nat.card_eq_fintype_card, QuaternionGroup.card, card_mul_zmod]

@[simp] lemma card_SD16 : Nat.card SD16 = 16 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]

@[simp] lemma card_M16 : Nat.card M16 = 16 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]

@[simp] lemma card_C4C4 : Nat.card C4C4 = 16 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]

@[simp] lemma card_V4C4 : Nat.card V4C4 = 16 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod, Fintype.card_prod, ZMod.card]

@[simp] lemma card_D8C4 : Nat.card D8C4 = 16 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod, Fintype.card_prod, ZMod.card]

/-! ## The twenty-three groups of order 32 -/

private abbrev K1 := A1 × Multiplicative (ZMod 2)
private abbrev K2 := A2 × Multiplicative (ZMod 2)
private abbrev K3 := A3 × Multiplicative (ZMod 2)
private abbrev K4 := A4 × Multiplicative (ZMod 2)
/-- `(C_4 × C_4) ⋊ C_2` with `C_2` swapping the two coordinates. -/
private abbrev K5 := Multiplicative (ZMod 4 × ZMod 4) ⋊[homOfTwo swapC4C4 swapC4C4_mul_self]
  Multiplicative (ZMod 2)
private abbrev K6 := D16 × Multiplicative (ZMod 2)
private abbrev K7 := Q16 × Multiplicative (ZMod 2)
private abbrev K8 := D8C2 × Multiplicative (ZMod 2)
private abbrev K9 := Q8C2 × Multiplicative (ZMod 2)
private abbrev K10 := SD16 × Multiplicative (ZMod 2)
private abbrev K11 := M16 × Multiplicative (ZMod 2)
private abbrev K12 := C4C4 × Multiplicative (ZMod 2)
private abbrev K13 := V4C4 × Multiplicative (ZMod 2)
private abbrev K14 := D8C4 × Multiplicative (ZMod 2)

private abbrev K15 := Multiplicative (ZMod 32)
private abbrev K16 := Multiplicative (ZMod 8 × ZMod 4)

private abbrev K17 := DihedralGroup 16
private abbrev K18 := QuaternionGroup 8

/-- Semidihedral group of order 32: `C_16 ⋊ C_2` with `s r s = r^7`. -/
private abbrev K19 := Multiplicative (ZMod 16) ⋊[homOfTwo sevenAut sevenAut_mul_self]
  Multiplicative (ZMod 2)

/-- Modular group of order 32: `C_16 ⋊ C_2` with `s r s = r^9`. -/
private abbrev K20 := Multiplicative (ZMod 16) ⋊[homOfTwo nineAut nineAut_mul_self]
  Multiplicative (ZMod 2)

/-- `C_4 ⋊ C_8` with `C_8` acting by inversion through the parity quotient. -/
private abbrev K21 := Multiplicative (ZMod 4) ⋊[homOfEight invAutC4 invAutC4_mul_self]
  Multiplicative (ZMod 8)

/-- `C_8 ⋊ C_4` with `C_4` acting by the cubing automorphism through the parity quotient. -/
private abbrev K22 := Multiplicative (ZMod 8) ⋊[homOfFour cubeAut cubeAut_mul_self]
  Multiplicative (ZMod 4)

/-- `C_4 × D_8`. -/
private abbrev K23 := Multiplicative (ZMod 4) × DihedralGroup 4

@[simp] lemma card_K1 : Nat.card K1 = 32 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_K2 : Nat.card K2 = 32 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_K3 : Nat.card K3 = 32 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_K4 : Nat.card K4 = 32 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_K5 : Nat.card K5 = 32 := by
  simp [Nat.card_eq_fintype_card, fintypeCard_semidirect, Fintype.card_prod, ZMod.card]
@[simp] lemma card_K6 : Nat.card K6 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, Nat.card_eq_fintype_card, DihedralGroup.card]
@[simp] lemma card_K7 : Nat.card K7 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, Nat.card_eq_fintype_card, QuaternionGroup.card]
@[simp] lemma card_K8 : Nat.card K8 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, Nat.card_eq_fintype_card, DihedralGroup.card]
@[simp] lemma card_K9 : Nat.card K9 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, Nat.card_eq_fintype_card, QuaternionGroup.card]
@[simp] lemma card_K10 : Nat.card K10 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, fintypeCard_semidirect]
@[simp] lemma card_K11 : Nat.card K11 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, fintypeCard_semidirect]
@[simp] lemma card_K12 : Nat.card K12 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, fintypeCard_semidirect]
@[simp] lemma card_K13 : Nat.card K13 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, fintypeCard_semidirect, Fintype.card_prod, ZMod.card]
@[simp] lemma card_K14 : Nat.card K14 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, fintypeCard_semidirect, Fintype.card_prod, ZMod.card]
@[simp] lemma card_K15 : Nat.card K15 = 32 := by simp [card_mul_zmod]
@[simp] lemma card_K16 : Nat.card K16 = 32 := by simp [Nat.card_prod, card_mul_zmod]
@[simp] lemma card_K17 : Nat.card K17 = 32 := by
  simp [Nat.card_eq_fintype_card, DihedralGroup.card]
@[simp] lemma card_K18 : Nat.card K18 = 32 := by
  simp [Nat.card_eq_fintype_card, QuaternionGroup.card]
@[simp] lemma card_K19 : Nat.card K19 = 32 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]
@[simp] lemma card_K20 : Nat.card K20 = 32 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]
@[simp] lemma card_K21 : Nat.card K21 = 32 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]
@[simp] lemma card_K22 : Nat.card K22 = 32 := by
  simp [fintypeCard_semidirect, fintypeCard_mul_zmod]
@[simp] lemma card_K23 : Nat.card K23 = 32 := by
  simp [Nat.card_prod, card_mul_zmod, Nat.card_eq_fintype_card, DihedralGroup.card]

/-! ## Isomorphism invariants -/

/-- The number of solutions of `x ^ k = 1` in `G`. -/
private noncomputable def tCount (k : ℕ) (G : Type) [Group G] : ℕ := Nat.card {x : G // x ^ k = 1}

/-- The number of central elements of `G`. -/
private noncomputable def zCount (G : Type) [Group G] : ℕ := Nat.card {x : G // ∀ y : G, x * y = y * x}

/-- The number of pairs `(x, y)` with `x * y * x = y`. -/
private noncomputable def eCount (G : Type) [Group G] : ℕ :=
  Nat.card {p : G × G // p.1 * p.2 * p.1 = p.2}

/-- The invariant signature of a finite group. -/
private noncomputable def sigG (G : Type) [Group G] : ℕ × ℕ × ℕ × ℕ :=
  (tCount 2 G, tCount 4 G, zCount G, eCount G)

lemma tCount_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    tCount k G = tCount k H := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun x => ?_))
  show x ^ k = 1 ↔ e x ^ k = 1
  constructor
  · intro h
    calc e x ^ k = e (x ^ k) := (map_pow e x k).symm
      _ = 1 := by rw [h, map_one]
  · intro h
    have h' := congrArg (fun y => e.symm y) h
    simpa using h'

lemma zCount_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    zCount G = zCount H := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun x => ?_))
  show (∀ y : G, x * y = y * x) ↔ (∀ y : H, e x * y = y * e x)
  constructor
  · intro h y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h z]
  · intro h y
    have h' := h (e y)
    simp only [← map_mul] at h' ⊢
    exact e.injective h'

lemma eCount_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    eCount G = eCount H := by
  refine Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (fun p => ?_))
  show p.1 * p.2 * p.1 = p.2 ↔ e p.1 * e p.2 * e p.1 = e p.2
  constructor
  · intro h
    rw [← map_mul, ← map_mul, h]
  · intro h
    apply e.injective
    simp only [map_mul]
    exact h

lemma sigG_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) : sigG G = sigG H := by
  have h2 := tCount_mulEquiv e 2
  have h4 := tCount_mulEquiv e 4
  have hz := zCount_mulEquiv e
  have he := eCount_mulEquiv e
  simp only [sigG, h2, h4, hz, he]

/-! ## The invariant values (all by `decide`) -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K1 : sigG K1 = (4, 8, 32, 128) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K2 : sigG K2 = (8, 16, 32, 256) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K3 : sigG K3 = (8, 32, 32, 256) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K4 : sigG K4 = (16, 32, 32, 512) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K5 : sigG K5 = (8, 24, 4, 192) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K6 : sigG K6 = (20, 24, 4, 448) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K7 : sigG K7 = (4, 24, 4, 448) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K8 : sigG K8 = (24, 32, 8, 640) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K9 : sigG K9 = (8, 32, 8, 640) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K10 : sigG K10 = (12, 24, 4, 320) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K11 : sigG K11 = (8, 16, 8, 256) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K12 : sigG K12 = (8, 32, 8, 384) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K13 : sigG K13 = (16, 32, 8, 384) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K14 : sigG K14 = (16, 32, 8, 512) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K15 : sigG K15 = (2, 4, 32, 64) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K16 : sigG K16 = (4, 16, 32, 128) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K17 : sigG K17 = (18, 20, 2, 352) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K18 : sigG K18 = (2, 20, 2, 352) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K19 : sigG K19 = (10, 20, 2, 224) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K20 : sigG K20 = (4, 8, 8, 128) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K21 : sigG K21 = (4, 16, 8, 192) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K22 : sigG K22 = (4, 24, 4, 192) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma sig_K23 : sigG K23 = (12, 32, 8, 320) := by
  simp only [sigG, tCount, zCount, eCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-! ## The twenty-three groups, indexed -/

/-- Twenty-three pairwise non-isomorphic groups of order 32. -/
private def grp (i : Fin 23) : FiniteGrp.{0} :=
  match i.val with
  | 0 => FiniteGrp.of K1
  | 1 => FiniteGrp.of K2
  | 2 => FiniteGrp.of K3
  | 3 => FiniteGrp.of K4
  | 4 => FiniteGrp.of K5
  | 5 => FiniteGrp.of K6
  | 6 => FiniteGrp.of K7
  | 7 => FiniteGrp.of K8
  | 8 => FiniteGrp.of K9
  | 9 => FiniteGrp.of K10
  | 10 => FiniteGrp.of K11
  | 11 => FiniteGrp.of K12
  | 12 => FiniteGrp.of K13
  | 13 => FiniteGrp.of K14
  | 14 => FiniteGrp.of K15
  | 15 => FiniteGrp.of K16
  | 16 => FiniteGrp.of K17
  | 17 => FiniteGrp.of K18
  | 18 => FiniteGrp.of K19
  | 19 => FiniteGrp.of K20
  | 20 => FiniteGrp.of K21
  | 21 => FiniteGrp.of K22
  | 22 => FiniteGrp.of K23
  | _ => FiniteGrp.of K23

/-- Their invariant signatures. -/
private def sigs (i : Fin 23) : ℕ × ℕ × ℕ × ℕ :=
  match i.val with
  | 0 => (4, 8, 32, 128)
  | 1 => (8, 16, 32, 256)
  | 2 => (8, 32, 32, 256)
  | 3 => (16, 32, 32, 512)
  | 4 => (8, 24, 4, 192)
  | 5 => (20, 24, 4, 448)
  | 6 => (4, 24, 4, 448)
  | 7 => (24, 32, 8, 640)
  | 8 => (8, 32, 8, 640)
  | 9 => (12, 24, 4, 320)
  | 10 => (8, 16, 8, 256)
  | 11 => (8, 32, 8, 384)
  | 12 => (16, 32, 8, 384)
  | 13 => (16, 32, 8, 512)
  | 14 => (2, 4, 32, 64)
  | 15 => (4, 16, 32, 128)
  | 16 => (18, 20, 2, 352)
  | 17 => (2, 20, 2, 352)
  | 18 => (10, 20, 2, 224)
  | 19 => (4, 8, 8, 128)
  | 20 => (4, 16, 8, 192)
  | 21 => (4, 24, 4, 192)
  | 22 => (12, 32, 8, 320)
  | _ => (12, 32, 8, 320)

lemma sigs_injective : Function.Injective sigs := by
  decide

lemma sigs_grp (i : Fin 23) : sigG ↥(grp i) = sigs i := by
  fin_cases i
  · change sigG K1 = ((4, 8, 32, 128) : ℕ × ℕ × ℕ × ℕ); exact sig_K1
  · change sigG K2 = ((8, 16, 32, 256) : ℕ × ℕ × ℕ × ℕ); exact sig_K2
  · change sigG K3 = ((8, 32, 32, 256) : ℕ × ℕ × ℕ × ℕ); exact sig_K3
  · change sigG K4 = ((16, 32, 32, 512) : ℕ × ℕ × ℕ × ℕ); exact sig_K4
  · change sigG K5 = ((8, 24, 4, 192) : ℕ × ℕ × ℕ × ℕ); exact sig_K5
  · change sigG K6 = ((20, 24, 4, 448) : ℕ × ℕ × ℕ × ℕ); exact sig_K6
  · change sigG K7 = ((4, 24, 4, 448) : ℕ × ℕ × ℕ × ℕ); exact sig_K7
  · change sigG K8 = ((24, 32, 8, 640) : ℕ × ℕ × ℕ × ℕ); exact sig_K8
  · change sigG K9 = ((8, 32, 8, 640) : ℕ × ℕ × ℕ × ℕ); exact sig_K9
  · change sigG K10 = ((12, 24, 4, 320) : ℕ × ℕ × ℕ × ℕ); exact sig_K10
  · change sigG K11 = ((8, 16, 8, 256) : ℕ × ℕ × ℕ × ℕ); exact sig_K11
  · change sigG K12 = ((8, 32, 8, 384) : ℕ × ℕ × ℕ × ℕ); exact sig_K12
  · change sigG K13 = ((16, 32, 8, 384) : ℕ × ℕ × ℕ × ℕ); exact sig_K13
  · change sigG K14 = ((16, 32, 8, 512) : ℕ × ℕ × ℕ × ℕ); exact sig_K14
  · change sigG K15 = ((2, 4, 32, 64) : ℕ × ℕ × ℕ × ℕ); exact sig_K15
  · change sigG K16 = ((4, 16, 32, 128) : ℕ × ℕ × ℕ × ℕ); exact sig_K16
  · change sigG K17 = ((18, 20, 2, 352) : ℕ × ℕ × ℕ × ℕ); exact sig_K17
  · change sigG K18 = ((2, 20, 2, 352) : ℕ × ℕ × ℕ × ℕ); exact sig_K18
  · change sigG K19 = ((10, 20, 2, 224) : ℕ × ℕ × ℕ × ℕ); exact sig_K19
  · change sigG K20 = ((4, 8, 8, 128) : ℕ × ℕ × ℕ × ℕ); exact sig_K20
  · change sigG K21 = ((4, 16, 8, 192) : ℕ × ℕ × ℕ × ℕ); exact sig_K21
  · change sigG K22 = ((4, 24, 4, 192) : ℕ × ℕ × ℕ × ℕ); exact sig_K22
  · change sigG K23 = ((12, 32, 8, 320) : ℕ × ℕ × ℕ × ℕ); exact sig_K23

lemma card_grp (i : Fin 23) : Nat.card ↥(grp i) = 32 := by
  fin_cases i
  · change Nat.card K1 = 32; exact card_K1
  · change Nat.card K2 = 32; exact card_K2
  · change Nat.card K3 = 32; exact card_K3
  · change Nat.card K4 = 32; exact card_K4
  · change Nat.card K5 = 32; exact card_K5
  · change Nat.card K6 = 32; exact card_K6
  · change Nat.card K7 = 32; exact card_K7
  · change Nat.card K8 = 32; exact card_K8
  · change Nat.card K9 = 32; exact card_K9
  · change Nat.card K10 = 32; exact card_K10
  · change Nat.card K11 = 32; exact card_K11
  · change Nat.card K12 = 32; exact card_K12
  · change Nat.card K13 = 32; exact card_K13
  · change Nat.card K14 = 32; exact card_K14
  · change Nat.card K15 = 32; exact card_K15
  · change Nat.card K16 = 32; exact card_K16
  · change Nat.card K17 = 32; exact card_K17
  · change Nat.card K18 = 32; exact card_K18
  · change Nat.card K19 = 32; exact card_K19
  · change Nat.card K20 = 32; exact card_K20
  · change Nat.card K21 = 32; exact card_K21
  · change Nat.card K22 = 32; exact card_K22
  · change Nat.card K23 = 32; exact card_K23

/-! ## The lower bound -/

theorem k_le_g32_23 : 23 ≤ Erdos1160.g 32 := by
  classical
  let q : Fin 23 → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    fun i => Quotient.mk _ (grp i)
  have hinj : Function.Injective q := by
    intro i j hij
    have hiso : Nonempty (grp i ≅ grp j) := Quotient.exact hij
    obtain ⟨iso⟩ := hiso
    obtain ⟨e⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso
    have hs : sigs i = sigs j := by rw [← sigs_grp i, ← sigs_grp j]; exact sigG_mulEquiv e
    exact sigs_injective hs
  have hsub : Set.range q ⊆
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 32} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨grp i, card_grp i, rfl⟩
  have hncard : (Set.range q).ncard = 23 := by
    rw [Set.ncard_range_of_injective hinj]
    simp
  rw [← hncard]
  exact Set.ncard_le_ncard hsub (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order 32)

/-- The fourteen `H × C_2` groups alone already give `14 ≤ g 32`. -/
theorem fourteen_le_g32 : 14 ≤ Erdos1160.g 32 := le_trans (by norm_num) k_le_g32_23

end OMA.R_Erdos1160_g32


/-! ## NL3: `Erdos1160.g 24 ≤ Erdos1160.g 32`

Upper census (22 candidates, `Census24.g24_le_22`) + the inherited lower bound `23 ≤ g 32`, with the two
remaining inputs of the census discharged: the order-8 classification (by `Census24.card_eight_classify`,
worker sw-pml.2.4.1.1) and the A4-by-C2 dichotomy (`⟨A4D.Census24.a4_extension_dichotomy⟩`).
-/
theorem nl3_g24_le_g32 : Erdos1160.g 24 ≤ Erdos1160.g 32 :=
  (Census24.g24_le_22_of ⟨A4D.Census24.a4_extension_dichotomy⟩).trans
    ((show (22 : ℕ) ≤ 23 by norm_num).trans OMA.R_Erdos1160_g32.k_le_g32_23)



/-! ## The reduction -/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1_H3_R1

/-- The order-48 upper census: the 52 groups of order 48 are covered by at most 62 explicit groups,
whence `Erdos1160.g 48 ≤ 62` (`Sylow`: `n₃ ∈ {1,4,16}`, see the module docstring). -/
def H1 : Prop := Erdos1160.g 48 ≤ 62

/-- The order-64 lower bound: 62 pairwise non-isomorphic groups of order 64. -/
def H2 : Prop := 62 ≤ Erdos1160.g 64

/-- `H3` of the parent reduction, from the two finite halves of its third conjunct. -/
theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1.H3 :=
  fun h48 h64 => ⟨g12_le_g16, nl3_g24_le_g32, h48.trans h64⟩


end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1_H3_R1
