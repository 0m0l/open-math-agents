import OMAReductions.R_Erdos949_erdos_949_R3_H3_R1
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GRewrite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Pigeonhole
/-
Erdős problem 949 | Necessary structure of a counterexample
Lean 4.36.0 and Mathlib v4.36.0
SPDX-License-Identifier: Apache-2.0

This file proves partial results. It does not prove Erdos949.erdos_949.
Search for "section Contributions" to skip the background.

Modified from the following Apache-2.0 sources.
* @longvvy, https://github.com/lefttosolve2/open-math-agents/pull/270748
  proofs/Erdos949.erdos_949.R2.H2.lean, blob 74af4a34e0d6540db53777d1fbf017efe8c5ccc0
* @MBimrose, https://github.com/lefttosolve2/open-math-agents/pull/237884
* Dominik-O22, https://github.com/Dominik-O22/erdos949-regular
  commit 28b52891590664d8e0c23e079aa73687eb366cf1

Changes in this copy include focused imports, Lean 4.36 compatibility,
removal of the OMA target and downstream applications, and addition of
the new sections and axiom checks below. The license is included at EOF.
-/


section PriorWork

-- Credit: @longvvy

/-!
# Erdős 949 with few full translation fibres

The regular-cardinal argument and the restriction to a rational subspace below
are adapted from @MBimrose, proofs/Erdos949.erdos_949.R3.H2.lean on origin/main.
The Erdos949Regular argument is by Dominik-O22/erdos949-regular, commit
28b52891590664d8e0c23e079aa73687eb366cf1, under the Apache License 2.0.
Here we retain the general vector-space theorem and combine the subspace
cases into a single lemma for every regular cardinal up to the continuum.

The background ends at narrow_of_rows, the gluing lemma of @longvvy.
-/

open Cardinal Set

universe u

namespace Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Every set avoiding `S` together with all its pairwise sums and doubles is small. -/
def NoGood (S : Set V) : Prop :=
  ∀ A : Set V, (∀ a ∈ A, a ∉ S) → (∀ a ∈ A, ∀ b ∈ A, a + b ∉ S) → #A < #V

def SumFree (S : Set V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

/-- Greedy construction: if small sets inside `C` can always be extended, there is a large good set. -/
lemma greedy (S C : Set V) (hg : NoGood S) (hC : ∀ x ∈ C, x ∉ S) (hC2 : ∀ x ∈ C, x + x ∉ S)
    (hext : ∀ X : Set V, #X < #V → ∃ x ∈ C, x ∉ X ∧ ∀ y ∈ X, y ∈ C → x + y ∉ S) : False := by
  obtain ⟨A, ⟨hAC, hA⟩, hmax⟩ := zorn_subset {A : Set V | A ⊆ C ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun B hB => (hc hB).1, ?_⟩, fun B hB => subset_sUnion_of_mem hB⟩
    rintro a ⟨B, hB, ha⟩ b ⟨B', hB', hb⟩
    rcases hch.total hB hB' with h | h
    · exact (hc hB').2 a (h ha) b hb
    · exact (hc hB).2 a ha b (h hb))
  obtain ⟨x, hxC, hxA, hx⟩ := hext A (hg A (fun a ha => hC a (hAC ha)) hA)
  apply hxA
  refine hmax (y := insert x A) ⟨insert_subset hxC hAC, ?_⟩ (subset_insert _ _) (mem_insert _ _)
  rintro a (rfl | ha) b (rfl | hb)
  · exact hC2 _ hxC
  · exact hx b hb (hAC hb)
  · rw [add_comm]; exact hx a ha (hAC ha)
  · exact hA a ha b hb

section Closure

variable (hreg : (#V).IsRegular) (hunc : ℵ₀ < #V)
include hreg hunc

lemma card_span_lt (X : Set V) (hX : #X < #V) : #(Submodule.span ℚ X) < #V := by
  have h1 : #(Submodule.span ℚ X) ≤ max (#X) ℵ₀ := by
    have hs : Function.Surjective (fun f : X →₀ ℚ => (⟨Finsupp.linearCombination ℚ (fun x : X => (x : V)) f, by
        exact (Finsupp.mem_span_iff_linearCombination ℚ X _).2 ⟨f, rfl⟩⟩ : Submodule.span ℚ X)) := by
      rintro ⟨y, hy⟩
      rw [Finsupp.mem_span_iff_linearCombination] at hy
      obtain ⟨f, hf⟩ := hy
      exact ⟨f, Subtype.ext hf⟩
    refine (mk_le_of_surjective hs).trans ?_
    rcases isEmpty_or_nonempty X with he | hne
    · have : #(X →₀ ℚ) ≤ ℵ₀ := by
        have : Unique (X →₀ ℚ) := inferInstance
        rw [mk_eq_one]; exact one_le_aleph0
      exact this.trans (le_max_right _ _)
    · rw [mk_finsupp_lift_of_infinite']
      simp
  exact h1.trans_lt (max_lt hX hunc)

lemma card_biUnion_lt {ι : Type u} (s : Set ι) (f : ι → Set V) (hs : #s < #V) (hf : ∀ i ∈ s, #(f i) < #V) :
    #(⋃ i ∈ s, f i : Set V) < #V := by
  rw [biUnion_eq_iUnion]
  refine (mk_iUnion_le_sum_mk).trans_lt ?_
  apply sum_lt_of_isRegular hreg hs
  intro i; exact hf i i.2

lemma card_iUnion_nat_lt (f : ℕ → Set V) (hf : ∀ i, #(f i) < #V) : #(⋃ i, f i : Set V) < #V := by
  have : (⋃ i, f i) = ⋃ i : ULift.{u} ℕ, f i.down := by
    ext x; simp only [mem_iUnion]; exact ⟨fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩, fun ⟨i, h⟩ => ⟨i.down, h⟩⟩
  rw [this]
  refine (mk_iUnion_le_sum_mk).trans_lt ?_
  apply sum_lt_of_isRegular hreg (by simpa using hunc)
  intro i; exact hf _

lemma card_union_lt (A B : Set V) (hA : #A < #V) (hB : #B < #V) : #(A ∪ B : Set V) < #V :=
  (mk_union_le A B).trans_lt (add_lt_of_lt hunc.le hA hB)

/-- Small sets lie in small subspaces closed under a small-valued operation. -/
lemma exists_closed (E : V → Set V) (hE : ∀ z, #(E z) < #V) (X : Set V) (hX : #X < #V) :
    ∃ W : Submodule ℚ V, X ⊆ W ∧ #W < #V ∧ ∀ z ∈ W, E z ⊆ W := by
  let step : Set V → Set V := fun Y => Submodule.span ℚ (Y ∪ ⋃ z ∈ Y, E z)
  let Wn : ℕ → Set V := fun n => step^[n] X
  have hmono : ∀ Y, Y ⊆ step Y := fun Y => (subset_union_left).trans Submodule.subset_span
  have hsucc : ∀ n, Wn (n + 1) = step (Wn n) := fun n => Function.iterate_succ_apply' step n X
  have hm : Monotone Wn := monotone_nat_of_le_succ fun n => by rw [hsucc]; exact hmono _
  have hcard : ∀ n, #(Wn n) < #V := by
    intro n
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [hsucc]
      exact card_span_lt hreg hunc _ (card_union_lt hreg hunc _ _ ih (card_biUnion_lt hreg hunc _ _ ih fun i _ => hE i))
  let W : Submodule ℚ V :=
    { carrier := ⋃ n, Wn n
      zero_mem' := mem_iUnion.2 ⟨1, by rw [hsucc]; exact Submodule.zero_mem _⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha
        obtain ⟨m, hm'⟩ := mem_iUnion.1 hb
        refine mem_iUnion.2 ⟨max n m + 1, ?_⟩
        rw [hsucc]
        exact Submodule.add_mem _ (hmono _ (hm (le_max_left n m) hn)) (hmono _ (hm (le_max_right n m) hm'))
      smul_mem' := by
        intro c a ha
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha
        refine mem_iUnion.2 ⟨n + 1, ?_⟩
        rw [hsucc]
        exact Submodule.smul_mem _ _ (hmono _ hn) }
  refine ⟨W, subset_iUnion Wn 0, card_iUnion_nat_lt hreg hunc Wn hcard, ?_⟩
  intro z hz y hy
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  refine mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [hsucc]
  exact Submodule.subset_span (Or.inr (mem_biUnion hn hy))

end Closure

/-- A set closed under midpoints and containing `0` and `d` contains the dyadic multiples of `d` in between. -/
lemma dyadic_mem (D : Set V) (hmid : ∀ x ∈ D, ∀ y ∈ D, (1 / 2 : ℚ) • (x + y) ∈ D) (d : V) (h0 : (0 : V) ∈ D) (hd : d ∈ D) :
    ∀ n k : ℕ, k ≤ 2 ^ n → ((k : ℚ) / 2 ^ n) • d ∈ D := by
  intro n
  induction n with
  | zero =>
    intro k hk
    interval_cases k
    · simpa using h0
    · simpa using hd
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have := ih m (by rw [pow_succ] at hk; omega)
      convert this using 2
      push_cast; rw [pow_succ]; field_simp
    · have h1 := ih m (by rw [pow_succ] at hk; omega)
      have h2 := ih (m + 1) (by rw [pow_succ] at hk; omega)
      have := hmid _ h1 _ h2
      convert this using 1
      rw [← add_smul, smul_smul]
      congr 1
      push_cast; rw [pow_succ]; field_simp; ring

/-- Missing midpoints. -/
def Ez (S : Set V) (z : V) : Set V := {b | b ∈ S ∧ b + z ∈ S ∧ b + (1 / 2 : ℚ) • z ∉ S}

def Brl (S : Set V) (r : ℚ) (l : V) : Set V := {a | a ∉ S ∧ a + a ∉ S ∧ a + l ∈ S ∧ r • (a - l) ∈ S}

/-- The fibre of `S` over the line through `e`, scaled by `q`. -/
def Xq (S : Set V) (W : Submodule ℚ V) (e : V) (q : ℚ) : Set V := {y | y ∈ W ∧ q • (e + y) ∈ S}

lemma half_add_half (z : V) : (1 / 2 : ℚ) • z + (1 / 2 : ℚ) • z = z := by rw [← add_smul]; norm_num

lemma Ez_small (S : Set V) (hS : SumFree S) (hg : NoGood S) (z : V) : #(Ez S z) < #V := by
  have hinj : Function.Injective (fun b : V => b + (1 / 2 : ℚ) • z) := add_left_injective _
  rw [← mk_image_eq (s := Ez S z) hinj]
  apply hg
  · rintro _ ⟨b, hb, rfl⟩; exact hb.2.2
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    have := hS b hb.1 (b' + z) hb'.2.1
    rwa [show b + (1 / 2 : ℚ) • z + (b' + (1 / 2 : ℚ) • z) = b + (b' + z) by module]

/-- Midpoint-closedness of the fibres. -/
lemma Xq_mid (S : Set V) (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W) (e : V) (he : e ∉ W) (q : ℚ) (hq : q ≠ 0) :
    ∀ x ∈ Xq S W e q, ∀ y ∈ Xq S W e q, (1 / 2 : ℚ) • (x + y) ∈ Xq S W e q := by
  rintro x ⟨hx, hxS⟩ y ⟨hy, hyS⟩
  refine ⟨W.smul_mem _ (W.add_mem hx hy), ?_⟩
  by_contra hc
  have hz : q • (y - x) ∈ W := W.smul_mem _ (W.sub_mem hy hx)
  have hb : q • (e + x) ∈ Ez S (q • (y - x)) := by
    refine ⟨hxS, ?_, ?_⟩
    · convert hyS using 1; module
    · convert hc using 2; module
  have hbW := hE _ hz hb
  apply he
  have : e = q⁻¹ • (q • (e + x)) - x := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]; abel
  rw [this]
  exact W.sub_mem (W.smul_mem _ hbW) hx

/-- If `d` is a difference of two elements of `X_q`, then no dyadic multiple of `q • d` in between lies in `S`. -/
lemma diff_not_mem (S : Set V) (hS : SumFree S) (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W) (e : V) (he : e ∉ W) (q : ℚ)
    (hq : q ≠ 0) (x y : V) (hx : x ∈ Xq S W e q) (hy : y ∈ Xq S W e q) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    q • (((k : ℚ) / 2 ^ n) • (x - y)) ∉ S := by
  intro hs
  -- the points `y + t (x - y)` stay in `X_q`
  have hmem : y + ((k : ℚ) / 2 ^ n) • (x - y) ∈ Xq S W e q := by
    have := dyadic_mem (V := V) {v | y + v ∈ Xq S W e q} (by
      intro u hu v hv
      have := Xq_mid S W hE e he q hq _ hu _ hv
      simp only [mem_ofPred_eq]
      convert this using 1; module) (x - y) (by simpa using hy) (by simpa using hx) n k hk
    exact this
  refine hS _ hs _ hy.2 ?_
  convert hmem.2 using 1; module

section Main

variable (S : Set V) (hS : SumFree S) (hg : NoGood S) (hreg : (#V).IsRegular) (hunc : ℵ₀ < #V)
include hS hg hreg hunc

lemma not_subset_of_small (B : Set V) (hB : ¬ #B < #V) (W : Submodule ℚ V) (hW : #W < #V) : ∃ a ∈ B, a ∉ W := by
  by_contra hc
  push Not at hc
  exact hB ((mk_le_mk_of_subset (show B ⊆ (W : Set V) from hc)).trans_lt hW)

/-- Lemma 2 for `r = k/2^n ≤ 1`. -/
lemma Brl_small_le (n k : ℕ) (hk : k ≤ 2 ^ n) (l : V) : #(Brl S ((k : ℚ) / 2 ^ n) l) < #V := by
  by_contra hB
  refine greedy S (Brl S ((k : ℚ) / 2 ^ n) l) hg (fun x hx => hx.1) (fun x hx => hx.2.1) ?_
  intro X hX
  obtain ⟨W, hXW, hW, hE⟩ := exists_closed hreg hunc (Ez S) (Ez_small S hS hg) (insert l X) (by
    rw [insert_eq]
    exact card_union_lt hreg hunc _ _ (by rw [mk_singleton]; exact one_lt_aleph0.trans hunc) hX)
  obtain ⟨a, ha, haW⟩ := not_subset_of_small S hS hg hreg hunc _ hB W hW
  have hlW : l ∈ W := hXW (mem_insert _ _)
  refine ⟨a, ha, fun h => haW (hXW (mem_insert_of_mem _ h)), ?_⟩
  intro y hyX hy hsum
  have hyW : y ∈ W := hXW (mem_insert_of_mem _ hyX)
  have hbW : a + l ∉ W := fun h => haW (by simpa using W.sub_mem h hlW)
  -- fibre over `e = a + l` with `q = 1`
  have h0 : (0 : V) ∈ Xq S W (a + l) 1 := ⟨W.zero_mem, by simpa using ha.2.2.1⟩
  have h1 : y - l ∈ Xq S W (a + l) 1 := ⟨W.sub_mem hyW hlW, by convert hsum using 1; module⟩
  have := diff_not_mem S hS W hE (a + l) hbW 1 one_ne_zero _ _ h1 h0 n k hk
  apply this
  simpa using hy.2.2.2

/-- Subspaces closed for the missing midpoints and for `B(2^{-n}, l)`, and large enough for the fibres to be nonempty. -/
lemma exists_nice : ∃ Z : Set V, #Z < #V ∧ ∀ W : Submodule ℚ V, Z ⊆ W → (∀ z ∈ W, Ez S z ⊆ W) → #W < #V →
    ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S := by
  -- `S` is nonempty
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have := hg univ (by simp [he]) (by simp [he])
    rw [mk_univ] at this
    exact lt_irrefl _ this
  obtain ⟨s₀, hs₀⟩ := hne
  have key : ∀ J : ℕ, ∃ Z : Set V, #Z < #V ∧ ∀ W : Submodule ℚ V, Z ⊆ W → (∀ z ∈ W, Ez S z ⊆ W) → #W < #V → ∀ e ∉ W,
      ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S := by
    intro J
    by_contra hc
    push Not at hc
    refine greedy S {x | x ∉ S ∧ x + x ∉ S} hg (fun x hx => hx.1) (fun x hx => hx.2) ?_
    intro X hX
    obtain ⟨W, hXW, hE, hW, e, he, hu⟩ := hc (insert s₀ X) (by
      rw [insert_eq]
      exact card_union_lt hreg hunc _ _ (by rw [mk_singleton]; exact one_lt_aleph0.trans hunc) hX)
    have h2 : (2 ^ J : ℚ) ≠ 0 := by positivity
    have hs₀W : s₀ ∈ W := hXW (mem_insert _ _)
    -- a point whose double is not in `S`
    obtain ⟨u, huW, hu2⟩ : ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) + (2 ^ J : ℚ) • (e + u) ∉ S := by
      by_contra hall
      push Not at hall
      have a1 := hall 0 W.zero_mem
      have a2 := hall ((2 ^ J * 2 : ℚ)⁻¹ • s₀) (W.smul_mem _ hs₀W)
      refine hS _ a1 _ hs₀ ?_
      have h3 : (2 ^ J : ℚ) • ((2 ^ J * 2 : ℚ)⁻¹ • s₀) = (1 / 2 : ℚ) • s₀ := by
        rw [smul_smul]; congr 1; field_simp
      rw [smul_add (2 ^ J : ℚ) e ((2 ^ J * 2 : ℚ)⁻¹ • s₀), h3] at a2
      rw [smul_add (2 ^ J : ℚ) e 0, smul_zero, add_zero]
      convert a2 using 1
      generalize (2 ^ J : ℚ) • e = w
      module
    refine ⟨(2 ^ J : ℚ) • (e + u), ⟨hu u huW, hu2⟩, ?_, ?_⟩
    · intro hx
      have hxW := hXW (mem_insert_of_mem _ hx)
      apply he
      have : e = (2 ^ J : ℚ)⁻¹ • ((2 ^ J : ℚ) • (e + u)) - u := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]; abel
      rw [this]
      exact W.sub_mem (W.smul_mem _ hxW) huW
    · intro y hy _ hsum
      have hyW := hXW (mem_insert_of_mem _ hy)
      refine hu (u + (2 ^ J : ℚ)⁻¹ • y) (W.add_mem huW (W.smul_mem _ hyW)) ?_
      convert hsum using 1
      rw [← add_assoc, smul_add (2 ^ J : ℚ) (e + u), smul_smul, mul_inv_cancel₀ h2, one_smul]
  choose Z hZ hZW using key
  exact ⟨⋃ J, Z J, card_iUnion_nat_lt hreg hunc Z hZ, fun W hW hE hc J => hZW J W ((subset_iUnion Z J).trans hW) hE hc⟩

omit hS hg hreg hunc in
/-- The midpoint rule between fibres of different scales. -/
lemma rule (W : Submodule ℚ V) (e : V) (he : e ∉ W) (q q' : ℚ) (hq : q ≠ 0) (hB : ∀ l ∈ W, Brl S (q' / q) l ⊆ W)
    (y z : V) (hy : y ∈ Xq S W e q) (hz : z ∈ Xq S W e q') :
    (1 / 2 : ℚ) • (y + z) ∈ Xq S W e q ∪ Xq S W e (2 * q) := by
  have hm : (1 / 2 : ℚ) • (y + z) ∈ W := W.smul_mem _ (W.add_mem hy.1 hz.1)
  by_contra hc
  rw [mem_union, not_or] at hc
  have hl : (q / 2 : ℚ) • (y - z) ∈ W := W.smul_mem _ (W.sub_mem hy.1 hz.1)
  have ha : q • (e + (1 / 2 : ℚ) • (y + z)) ∈ Brl S (q' / q) ((q / 2 : ℚ) • (y - z)) := by
    refine ⟨fun h => hc.1 ⟨hm, h⟩, fun h => hc.2 ⟨hm, ?_⟩, ?_, ?_⟩
    · convert h using 1; module
    · convert hy.2 using 1; module
    · have h1 : q • (e + (1 / 2 : ℚ) • (y + z)) - (q / 2 : ℚ) • (y - z) = q • (e + z) := by module
      rw [h1, smul_smul, div_mul_cancel₀ _ hq]
      exact hz.2
  have haW := hB _ hl ha
  apply he
  have : e = q⁻¹ • (q • (e + (1 / 2 : ℚ) • (y + z))) - (1 / 2 : ℚ) • (y + z) := by
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul]; abel
  rw [this]
  exact W.sub_mem (W.smul_mem _ haW) hm

omit [Module ℚ V] hS hg hreg hunc in
/-- Two of three equally spaced points lie in the same set. -/
lemma pigeon (X Y : Set V) (p d : V) (h0 : p ∈ X ∪ Y) (h1 : p + d ∈ X ∪ Y) (h2 : p + d + d ∈ X ∪ Y) :
    ∃ a b : V, ((a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y)) ∧ (a - b = d ∨ a - b = d + d) := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨p + d, p, Or.inl ⟨h1, h0⟩, Or.inl (by abel)⟩
  · exact ⟨p + d, p, Or.inl ⟨h1, h0⟩, Or.inl (by abel)⟩
  · exact ⟨p + d + d, p, Or.inl ⟨h2, h0⟩, Or.inr (by abel)⟩
  · exact ⟨p + d + d, p + d, Or.inr ⟨h2, h1⟩, Or.inl (by abel)⟩
  · exact ⟨p + d + d, p + d, Or.inl ⟨h2, h1⟩, Or.inl (by abel)⟩
  · exact ⟨p + d + d, p, Or.inr ⟨h2, h0⟩, Or.inr (by abel)⟩
  · exact ⟨p + d, p, Or.inr ⟨h1, h0⟩, Or.inl (by abel)⟩
  · exact ⟨p + d, p, Or.inr ⟨h1, h0⟩, Or.inl (by abel)⟩

/-- A small subspace closed for everything proved small so far. `All` collects the pairs `(n, k)` allowed for `B(k/2^n, l)`. -/
lemma exists_nice_closed (All : ℕ → ℕ → Prop) (hAll : ∀ n k, All n k → ∀ l, #(Brl S ((k : ℚ) / 2 ^ n) l) < #V) (X : Set V)
    (hX : #X < #V) :
    ∃ W : Submodule ℚ V, X ⊆ W ∧ #W < #V ∧ (∀ z ∈ W, Ez S z ⊆ W) ∧
      (∀ n k, All n k → ∀ l ∈ W, Brl S ((k : ℚ) / 2 ^ n) l ⊆ W) ∧
      (∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) := by
  classical
  obtain ⟨Z, hZ, hZW⟩ := exists_nice S hS hg hreg hunc
  obtain ⟨W, hXW, hW, hE⟩ := exists_closed hreg hunc
    (fun z => Ez S z ∪ ⋃ n : ℕ, ⋃ k : ℕ, if All n k then Brl S ((k : ℚ) / 2 ^ n) z else ∅) (by
      intro z
      refine card_union_lt hreg hunc _ _ (Ez_small S hS hg z) ?_
      refine card_iUnion_nat_lt hreg hunc _ fun n => card_iUnion_nat_lt hreg hunc _ fun k => ?_
      split_ifs with h
      · exact hAll n k h z
      · simpa using (pos_of_gt hunc)) (Z ∪ X) (card_union_lt hreg hunc _ _ hZ hX)
  have hE1 : ∀ z ∈ W, Ez S z ⊆ W := fun z hz => subset_union_left.trans (hE z hz)
  refine ⟨W, subset_union_right.trans hXW, hW, hE1, ?_, hZW W (subset_union_left.trans hXW) hE1 hW⟩
  intro n k h l hl b hb
  apply hE l hl
  right
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, ?_⟩⟩
  simpa only [if_pos h] using hb

/-- Dyadic multiples of differences in the fibre over an element of `S` avoid `S`. -/
lemma mult_not_mem (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W)
    (hB : ∀ n k : ℕ, k ≤ 2 ^ n → ∀ l ∈ W, Brl S ((k : ℚ) / 2 ^ n) l ⊆ W)
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) (e : V) (he : e ∉ W) (z₁ z₂ : V)
    (h1 : z₁ ∈ Xq S W e 1) (h2 : z₂ ∈ Xq S W e 1) (n k : ℕ) : ((k : ℚ) / 2 ^ n) • (z₁ - z₂) ∉ S := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 4 * k ≤ 2 ^ J := ⟨4 * k, Nat.lt_two_pow_self.le⟩
  obtain ⟨u, huW, hu⟩ := hN J e he
  have hu' : u ∈ Xq S W e (2 ^ J) := ⟨huW, hu⟩
  have hQ : (2 ^ J : ℚ) ≠ 0 := by positivity
  have hr : ∀ z ∈ Xq S W e 1, (1 / 2 : ℚ) • (u + z) ∈ Xq S W e (2 ^ J) ∪ Xq S W e (2 ^ (J + 1)) := by
    intro z hz
    have := rule S W e he (2 ^ J) 1 hQ (by simpa using hB J 1 Nat.one_le_two_pow) u z hu' hz
    rwa [pow_succ, mul_comm (2 ^ J : ℚ) 2]
  have hm := Xq_mid S W hE e he 1 one_ne_zero z₂ h2 z₁ h1
  obtain ⟨a, b, hab, hd⟩ := pigeon (Xq S W e (2 ^ J)) (Xq S W e (2 ^ (J + 1))) ((1 / 2 : ℚ) • (u + z₂))
    ((1 / 4 : ℚ) • (z₁ - z₂)) (hr _ h2) (by convert hr _ hm using 1; module) (by convert hr _ h1 using 1; module)
  have fin : ∀ J' : ℕ, J ≤ J' → a ∈ Xq S W e (2 ^ J') → b ∈ Xq S W e (2 ^ J') → ((k : ℚ) / 2 ^ n) • (z₁ - z₂) ∉ S := by
    intro J' hJ' ha hb
    have hQ' : (2 ^ J' : ℚ) ≠ 0 := by positivity
    have hle : 4 * k ≤ 2 ^ (n + J') := hJ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases hd with hd | hd
    · have := diff_not_mem S hS W hE e he (2 ^ J') hQ' a b ha hb (n + J') (4 * k) hle
      rw [hd, smul_smul, smul_smul] at this
      convert this using 2
      push_cast; rw [pow_add]; field_simp
    · have := diff_not_mem S hS W hE e he (2 ^ J') hQ' a b ha hb (n + J') (2 * k) (by omega)
      rw [hd, ← add_smul, smul_smul, smul_smul] at this
      convert this using 2
      push_cast; rw [pow_add]; field_simp; norm_num
      congr 1; ring
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact fin J le_rfl ha hb
  · exact fin (J + 1) (Nat.le_succ J) ha hb

/-- Lemma 2 for every dyadic `r ≥ 0`. -/
lemma Brl_small (n k : ℕ) (l : V) : #(Brl S ((k : ℚ) / 2 ^ n) l) < #V := by
  by_contra hB
  refine greedy S (Brl S ((k : ℚ) / 2 ^ n) l) hg (fun x hx => hx.1) (fun x hx => hx.2.1) ?_
  intro X hX
  obtain ⟨W, hXW, hW, hE, hB', hN⟩ := exists_nice_closed S hS hg hreg hunc (fun n k => k ≤ 2 ^ n)
    (fun n k h l => Brl_small_le S hS hg hreg hunc n k h l) (insert l X) (by
      rw [insert_eq]
      exact card_union_lt hreg hunc _ _ (by rw [mk_singleton]; exact one_lt_aleph0.trans hunc) hX)
  obtain ⟨a, ha, haW⟩ := not_subset_of_small S hS hg hreg hunc _ hB W hW
  have hlW : l ∈ W := hXW (mem_insert _ _)
  refine ⟨a, ha, fun h => haW (hXW (mem_insert_of_mem _ h)), ?_⟩
  intro y hyX hy hsum
  have hyW : y ∈ W := hXW (mem_insert_of_mem _ hyX)
  have hbW : a + l ∉ W := fun h => haW (by simpa using W.sub_mem h hlW)
  have h0 : (0 : V) ∈ Xq S W (a + l) 1 := ⟨W.zero_mem, by simpa using ha.2.2.1⟩
  have h1 : y - l ∈ Xq S W (a + l) 1 := ⟨W.sub_mem hyW hlW, by convert hsum using 1; module⟩
  have := mult_not_mem S hS hg hreg hunc W hE hB' hN (a + l) hbW _ _ h1 h0 n k
  apply this
  simpa using hy.2.2.2

/-- Sums `q (f + f')` with `f ∈ S` far away and `f' ∈ S` in the subspace avoid `S`, for `q = 2, 3, 5`. -/
lemma cross (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W) (hB : ∀ n k : ℕ, ∀ l ∈ W, Brl S ((k : ℚ) / 2 ^ n) l ⊆ W)
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) (f f' : V) (hf : f ∈ S) (hfW : f ∉ W) (hf' : f' ∈ S)
    (hfW' : f' ∈ W) (q : ℕ) : (q : ℚ) • (f + f') ∉ S := by
  intro hc
  have h0 : (0 : V) ∈ Xq S W f 1 := ⟨W.zero_mem, by simpa using hf⟩
  have hq : f' ∈ Xq S W f q := ⟨hfW', hc⟩
  have hhalf := rule S W f hfW 1 q one_ne_zero (by simpa using hB 0 q) 0 f' h0 hq
  rw [zero_add, mul_one] at hhalf
  obtain ⟨u, huW, hu⟩ := hN 2 f hfW
  have hu' : u ∈ Xq S W f 4 := ⟨huW, by convert hu using 2; norm_num⟩
  have hr : ∀ q' : ℕ, ∀ z ∈ Xq S W f q', (1 / 2 : ℚ) • (u + z) ∈ Xq S W f 4 ∪ Xq S W f 8 := by
    intro q' z hz
    have := rule S W f hfW 4 q' (by norm_num) (by
      have := hB 2 q'
      convert this using 5; norm_num) u z hu' hz
    convert this using 3; norm_num
  have m0 := hr 1 0 (by simpa using h0)
  have m1 : (1 / 2 : ℚ) • (u + (1 / 2 : ℚ) • f') ∈ Xq S W f 4 ∪ Xq S W f 8 := by
    rcases hhalf with h | h
    · exact hr 1 _ (by simpa using h)
    · exact hr 2 _ (by simpa using h)
  have m2 := hr q f' hq
  obtain ⟨a, b, hab, hd⟩ := pigeon (Xq S W f 4) (Xq S W f 8) ((1 / 2 : ℚ) • (u + 0)) ((1 / 4 : ℚ) • f') m0
    (by convert m1 using 1; module) (by convert m2 using 1; module)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hd with hd | hd
  · have := diff_not_mem S hS W hE f hfW 4 (by norm_num) a b ha hb 0 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 4 (by norm_num) a b ha hb 1 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 8 (by norm_num) a b ha hb 1 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 8 (by norm_num) a b ha hb 2 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module

/-- Elements of `S` with `q f` and `2 q f` outside `S` are few. -/
lemma Tq_small (q : ℕ) (hq : q ≠ 0) :
    #({f | f ∈ S ∧ (q : ℚ) • f ∉ S ∧ (2 * q : ℚ) • f ∉ S} : Set V) < #V := by
  by_contra hT
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine greedy S ((fun f : V => (q : ℚ) • f) '' {f | f ∈ S ∧ (q : ℚ) • f ∉ S ∧ (2 * q : ℚ) • f ∉ S}) hg ?_ ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩; exact hf.2.1
  · rintro _ ⟨f, hf, rfl⟩
    have h2 := hf.2.2
    change (q : ℚ) • f + (q : ℚ) • f ∉ S
    rwa [show (q : ℚ) • f + (q : ℚ) • f = (2 * q : ℚ) • f by module]
  · intro X hX
    obtain ⟨W, hXW, hW, hE, hB, hN⟩ := exists_nice_closed S hS hg hreg hunc (fun _ _ => True)
      (fun n k _ l => Brl_small S hS hg hreg hunc n k l) X hX
    obtain ⟨f, hf, hfW⟩ := not_subset_of_small S hS hg hreg hunc _ hT W hW
    have back : ∀ v : V, (q : ℚ) • v ∈ W → v ∈ W := by
      intro v hv
      have := W.smul_mem (q : ℚ)⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hq0, one_smul] at this
    refine ⟨(q : ℚ) • f, ⟨f, hf, rfl⟩, fun h => hfW (back f (hXW h)), ?_⟩
    rintro y hyX ⟨f', hf', rfl⟩
    have := cross S hS hg hreg hunc W hE (fun n k => hB n k trivial) hN f f' hf.1 hfW hf'.1 (back f' (hXW hyX)) q
    simpa [smul_add] using this

theorem no_counterexample : False := by
  -- `S` is not small
  have hSbig : ¬ #S < #V := by
    intro hsmall
    refine greedy S {x | x ∉ S ∧ x + x ∉ S} hg (fun x hx => hx.1) (fun x hx => hx.2) ?_
    intro X hX
    obtain ⟨W, hXW, hW, -⟩ := exists_closed hreg hunc (fun _ => ∅) (fun _ => by simpa using (pos_of_gt hunc)) (X ∪ S)
      (card_union_lt hreg hunc _ _ hX hsmall)
    obtain ⟨a, -, haW⟩ := not_subset_of_small S hS hg hreg hunc univ (by rw [mk_univ]; exact lt_irrefl _) W hW
    have hSW : S ⊆ W := subset_union_right.trans hXW
    have hXW' : X ⊆ W := subset_union_left.trans hXW
    refine ⟨a, ⟨fun h => haW (hSW h), fun h => haW ?_⟩, fun h => haW (hXW' h), ?_⟩
    · have := W.smul_mem (1 / 2 : ℚ) (hSW h)
      convert this using 1; module
    · intro y hy _ h
      exact haW (by simpa using W.sub_mem (hSW h) (hXW' hy))
  have hT : ∀ q : ℕ, q ≠ 0 → _ := fun q hq => Tq_small S hS hg hreg hunc q hq
  have hU := card_union_lt hreg hunc _ _ (card_union_lt hreg hunc _ _ (hT 2 (by norm_num)) (hT 3 (by norm_num))) (hT 5 (by norm_num))
  obtain ⟨f, hf, hfU⟩ : ∃ f ∈ S, f ∉ (({f | f ∈ S ∧ ((2 : ℕ) : ℚ) • f ∉ S ∧ (2 * ((2 : ℕ) : ℚ)) • f ∉ S} ∪
      {f | f ∈ S ∧ ((3 : ℕ) : ℚ) • f ∉ S ∧ (2 * ((3 : ℕ) : ℚ)) • f ∉ S}) ∪
      {f | f ∈ S ∧ ((5 : ℕ) : ℚ) • f ∉ S ∧ (2 * ((5 : ℕ) : ℚ)) • f ∉ S} : Set V) := by
    by_contra hc
    push Not at hc
    exact hSbig ((mk_le_mk_of_subset hc).trans_lt hU)
  simp only [mem_union, mem_ofPred_eq, not_or, not_and_or, not_not, hf, not_true_eq_false, false_or] at hfU
  obtain ⟨⟨h2, h3⟩, h5⟩ := hfU
  have add : ∀ a b : ℚ, a • f ∈ S → b • f ∈ S → (a + b) • f ∉ S := fun a b ha hb => by
    rw [add_smul]; exact hS _ ha _ hb
  have f1 : (1 : ℚ) • f ∈ S := by simpa using hf
  have n2 : (2 : ℚ) • f ∉ S := by have := add 1 1 f1 f1; norm_num at this; exact this
  have f4 : (4 : ℚ) • f ∈ S := by
    rcases h2 with h | h
    · exact absurd (by exact_mod_cast h) n2
    · norm_num at h; exact h
  have n3 : (3 : ℚ) • f ∉ S := fun h => by have := add 1 3 f1 h; norm_num at this; exact this f4
  have f6 : (6 : ℚ) • f ∈ S := by
    rcases h3 with h | h
    · exact absurd (by exact_mod_cast h) n3
    · norm_num at h; exact h
  have n5 : (5 : ℚ) • f ∉ S := by have := add 1 4 f1 f4; norm_num at this; exact this
  have f10 : (10 : ℚ) • f ∈ S := by
    rcases h5 with h | h
    · exact absurd (by exact_mod_cast h) n5
    · norm_num at h; exact h
  have := add 4 6 f4 f6
  norm_num at this
  exact this f10

end Main

end Erdos949Regular

open Cardinal Set
open scoped Pointwise

namespace E949RegularBelow

/-- The span of a set of cardinality `≤ k` has cardinality `≤ k` (for infinite `k`). -/
theorem span_card_le {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) {T : Set ℝ} (hT : #T ≤ k) :
    #(↑(Submodule.span ℚ T)) ≤ k := by
  by_contra hcon
  rw [not_le] at hcon
  have hinf : (ℵ₀ : Cardinal.{0}) < #(↑(Submodule.span ℚ T)) := lt_of_le_of_lt hk hcon
  have hdim : Module.rank ℚ (Submodule.span ℚ T) = #(↑(Submodule.span ℚ T)) :=
    Module.Free.rank_eq_mk_of_infinite_lt ℚ _ (by simpa using hinf)
  have hle : Module.rank ℚ (Submodule.span ℚ T) ≤ #T := rank_span_le (R := ℚ) T
  rw [hdim] at hle
  exact absurd (hle.trans hT) (not_le.2 hcon)

/-- For every infinite `k ≤ 𝔠` there is a ℚ-subspace of `ℝ` of cardinality `k`. -/
theorem exists_submodule_card_eq {k : Cardinal.{0}} (hk0 : ℵ₀ ≤ k) (hk𝔠 : k ≤ 𝔠) :
    ∃ V : Submodule ℚ ℝ, #(↑V) = k := by
  classical
  have : Nonempty (k.out ↪ ℝ) :=
    (Cardinal.le_def k.out ℝ).mp (by
      rw [Cardinal.mk_out]
      calc k ≤ 𝔠 := hk𝔠
        _ = #ℝ := Cardinal.mk_real.symm)
  let e : k.out ↪ ℝ := Classical.choice this
  have hTcard : #(Set.range e) = k := by
    have h := Cardinal.mk_image_embedding e (Set.univ : Set k.out)
    rw [Set.image_univ, Cardinal.mk_univ, Cardinal.mk_out] at h
    exact h
  refine ⟨Submodule.span ℚ (Set.range e), le_antisymm ?_ ?_⟩
  · exact span_card_le hk0 hTcard.le
  · have hsub : Set.range e ⊆ (↑(Submodule.span ℚ (Set.range e)) : Set ℝ) := Submodule.subset_span
    have hle := mk_le_mk_of_subset hsub
    rwa [hTcard] at hle

theorem regular_size (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (k : Cardinal.{0}) (hk0 : ℵ₀ < k) (hkreg : k.IsRegular) (hklt : k ≤ 𝔠) :
    ∃ A ⊆ Sᶜ, k ≤ #A ∧ A + A ⊆ Sᶜ := by
  obtain ⟨V, hV⟩ := exists_submodule_card_eq (le_of_lt hk0) hklt
  let S' : Set V := {v | (v : ℝ) ∈ S}
  have hS' : Erdos949Regular.SumFree S' := by
    intro a ha b hb hab
    exact hS _ ha _ hb hab
  have hgood : ¬ Erdos949Regular.NoGood S' := fun hg =>
    Erdos949Regular.no_counterexample S' hS' hg (by rw [hV]; exact hkreg) (by rw [hV]; exact hk0)
  rw [Erdos949Regular.NoGood] at hgood
  push Not at hgood
  obtain ⟨A, hA1, hA2, hAcard⟩ := hgood
  refine ⟨Subtype.val '' A, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hA1 v hv
  · rw [Cardinal.mk_image_eq (f := (Subtype.val : V → ℝ)) Subtype.coe_injective, ← hV]
    exact hAcard
  · rw [Set.add_subset_iff]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact hA2 v hv w hw

end E949RegularBelow

namespace E949Blocks


def Good (S A : Set ℝ) : Prop :=
  A ⊆ Sᶜ ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S

def Narrow (S C : Set ℝ) : Prop :=
  ∃ k : Cardinal.{0}, k < 𝔠 ∧ ∀ A ⊆ C, Good S A → #A ≤ k

def Limited (r : ℝ → Cardinal.{0}) (A : Set ℝ) : Prop :=
  ∃ k : Cardinal.{0}, k < 𝔠 ∧ ∀ x ∈ A, r x ≤ k

variable {S A B C : Set ℝ}

lemma Good.restrict (h : Good S A) (hBA : B ⊆ A) : Good S B :=
  ⟨hBA.trans h.1, fun x hx y hy => h.2 x (hBA hx) y (hBA hy)⟩

lemma cover_bound (X J : Set ℝ) (f : ℝ → Set ℝ) (k : Cardinal.{0})
    (h : ∀ x ∈ X, ∃ j ∈ J, x ∈ f j) (hb : ∀ j ∈ J, #(f j) ≤ k) :
    #X ≤ #J * k := by
  have hi : X ⊆ ⋃ j ∈ J, f j := by
    intro x hx
    obtain ⟨j, hj, hfj⟩ := h x hx
    exact mem_iUnion₂.mpr ⟨j, hj, hfj⟩
  exact (mk_le_mk_of_subset hi).trans ((mk_biUnion_le f J).trans
    (mul_le_mul' le_rfl (ciSup_le' fun j : J => hb j j.property)))

lemma exists_large (hc : ¬ Narrow S C) {k : Cardinal.{0}} (hk : k < 𝔠) :
    ∃ A ⊆ C, Good S A ∧ k < #A := by
  by_contra! h
  exact hc ⟨k, hk, h⟩

/-- We can take a large good set with uniformly bounded ranks. If the ranks on
some good set are cofinal, its elements index a small cover by rank cuts. -/
lemma large_limited (hs : ∀ A, Good S A → #A < 𝔠) (hc : ¬ Narrow S C)
    (r : ℝ → Cardinal.{0}) (hr : ∀ x, r x < 𝔠) {k : Cardinal.{0}} (hk : k < 𝔠) :
    ∃ A ⊆ C, Good S A ∧ Limited r A ∧ k < #A := by
  by_cases h : ∀ A : Set ℝ, Good S A → Limited r A
  · obtain ⟨A, ha, hg, hcard⟩ := exists_large hc hk
    exact ⟨A, ha, hg, h A hg, hcard⟩
  push Not at h
  obtain ⟨J, hj, hu⟩ := h
  obtain ⟨Y, hy, hg, hcard⟩ := exists_large hc
    (Cardinal.mul_lt_of_lt aleph0_lt_continuum.le (hs J hj) hk)
  let f (j : ℝ) := {x ∈ Y | r x ≤ r j}
  have hcov : ∀ x ∈ Y, ∃ j ∈ J, x ∈ f j := by
    intro x hx
    have he : ∃ j ∈ J, r x < r j := by
      by_contra! he
      exact hu ⟨r x, hr x, he⟩
    obtain ⟨j, hj', hlt⟩ := he
    exact ⟨j, hj', hx, hlt.le⟩
  by_contra hn
  apply hcard.not_ge
  apply cover_bound Y J f k hcov
  intro j _
  have hsub : f j ⊆ Y := fun _ hx => hx.1
  exact le_of_not_gt fun hlt =>
    hn ⟨f j, hsub.trans hy, hg.restrict hsub, ⟨r j, hr j, fun _ hx => hx.2⟩, hlt⟩

/-- A uniform bound on a good set in each neighbourhood implies a uniform
bound on good sets in the whole domain, assuming no continuum-sized witness.
The bounds may vary arbitrarily with the centre of the neighbourhood. -/
lemma narrow_of_rows (hs : ∀ A, Good S A → #A < 𝔠)
    (hrow : ∀ x ∈ C, Narrow S {y ∈ C | x + y ∈ S}) : Narrow S C := by
  classical
  by_contra hc
  have hchoose : ∀ x : ℝ, ∃ k : Cardinal.{0}, k < 𝔠 ∧
      (x ∈ C → ∀ A ⊆ {y ∈ C | x + y ∈ S}, Good S A → #A ≤ k) := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨k, hk, he⟩ := hrow x hx
      exact ⟨k, hk, fun _ => he⟩
    · exact ⟨ℵ₀, aleph0_lt_continuum, fun h => (hx h).elim⟩
  choose r hr hb using hchoose
  -- Every later block contains the previous block, and its size dominates
  -- every earlier rank. Thus even the union of a chain has bounded ranks.
  let Block := {A : Set ℝ // A ⊆ C ∧ Good S A ∧ Limited r A}
  let R : Block → Block → Prop := fun a b =>
    a.val ⊆ b.val ∧ ∀ x ∈ a.val, r x ≤ #b.val
  let c := maxChain R
  have hchain : IsChain R c := maxChain_spec.1
  let U : Set ℝ := ⋃ a ∈ c, a.val
  have incl (a : Block) (ha : a ∈ c) : a.val ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
    exact a.property.1 hxa
  have gu : Good S U := by
    constructor
    · intro x hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact a.property.2.1.1 hxa
    · intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
      obtain ⟨b, hb', hyb⟩ := mem_iUnion₂.mp hy
      by_cases e : a = b
      · subst b
        exact a.property.2.1.2 x hxa y hyb
      rcases hchain ha hb' e with h | h
      · exact b.property.2.1.2 x (h.1 hxa) y hyb
      · exact a.property.2.1.2 x hxa y (h.1 hyb)
  have small := hs U gu
  have limU : Limited r U := by
    by_cases h : ∀ x ∈ U, r x ≤ #U
    · exact ⟨#U, small, h⟩
    push Not at h
    obtain ⟨x, hx, hlt⟩ := h
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨m, hm, hm'⟩ := a.property.2.2
    refine ⟨m, hm, ?_⟩
    intro y hy
    obtain ⟨b, hb', hyb⟩ := mem_iUnion₂.mp hy
    by_cases e : a = b
    · subst b
      exact hm' y hyb
    rcases hchain ha hb' e with h | h
    · exact (hlt.not_ge ((h.2 x hxa).trans (mk_le_mk_of_subset (incl b hb')))).elim
    · exact hm' y (h.1 hyb)
  obtain ⟨m, hm, hmu⟩ := limU
  let k := max #U m
  have hk : k < 𝔠 := max_lt small hm
  have hbig := Cardinal.add_lt_of_lt aleph0_lt_continuum.le hk
    (Cardinal.mul_lt_of_lt aleph0_lt_continuum.le small hm)
  obtain ⟨Y, hy, gy, ly, hycard⟩ := large_limited hs hc r hr hbig
  -- Remove the forbidden neighbours of U from Y. Inside Y each row
  -- has size at most m, even when the row on all of C is much larger.
  let F (x : ℝ) := {y ∈ Y | x + y ∈ S}
  let Z := {y ∈ Y | ∀ x ∈ U, x + y ∉ S}
  have hz : Z ⊆ Y := fun _ h => h.1
  have hbad : #(Y \ Z : Set ℝ) ≤ #U * m := by
    apply cover_bound _ _ F
    · rintro y ⟨hy', hn⟩
      by_contra! hh
      exact hn ⟨hy', fun x hx hxy => hh x hx ⟨hy', hxy⟩⟩
    · intro x hx
      have hf : F x ⊆ {y ∈ C | x + y ∈ S} := fun _ h => ⟨hy h.1, h.2⟩
      exact (hb x (hUC hx) (F x) hf (gy.restrict (fun _ h => h.1))).trans (hmu x hx)
  have hZ : k < #Z := by
    by_contra! hle
    apply hycard.not_ge
    rw [← mk_sdiff_add_mk hz, add_comm]
    exact add_le_add hle hbad
  have gz := gy.restrict hz
  have gnew : Good S (U ∪ Z) := by
    refine ⟨union_subset gu.1 gz.1, ?_⟩
    rintro x (hx | hx) y (hy' | hy')
    · exact gu.2 x hx y hy'
    · exact hy'.2 x hx
    · rw [add_comm]
      exact hx.2 y hy'
    · exact gz.2 x hx y hy'
  obtain ⟨l, hl, hly⟩ := ly
  have lnew : Limited r (U ∪ Z) := by
    refine ⟨max m l, max_lt hm hl, ?_⟩
    rintro x (hx | hx)
    · exact (hmu x hx).trans (le_max_left _ _)
    · exact (hly x (hz hx)).trans (le_max_right _ _)
  let b : Block := ⟨U ∪ Z, union_subset hUC (hz.trans hy), gnew, lnew⟩
  have hcardb : k < #b.val :=
    hZ.trans_le (mk_le_mk_of_subset (show Z ⊆ U ∪ Z from subset_union_right))
  have hmore : IsChain R (insert b c) := by
    apply hchain.insert
    intro a ha _
    refine Or.inr ⟨(incl a ha).trans subset_union_left, ?_⟩
    intro x hx
    exact (hmu x (incl a ha hx)).trans ((le_max_right _ _).trans hcardb.le)
  have hbc : b ∈ c := by
    change b ∈ maxChain R
    rw [maxChain_spec.right hmore (subset_insert _ _)]
    exact mem_insert _ _
  exact hcardb.not_ge ((mk_le_mk_of_subset (incl b hbc)).trans (le_max_left _ _))


end E949Blocks

end PriorWork

section Contributions


/-!
## Repeated midpoints in the common neighbourhood of a prefix

The results below are specific to this note. They use the two background
ingredients above, regular_size and narrow_of_rows.
-/
open Cardinal Set
open scoped Pointwise
namespace E949Blocks
variable {S A B C : Set ℝ}


lemma Narrow.mono (h : Narrow S B) (hAB : A ⊆ B) : Narrow S A := by
  obtain ⟨k, hk, hb⟩ := h
  exact ⟨k, hk, fun X hx => hb X (hx.trans hAB)⟩

lemma Narrow.union (ha : Narrow S A) (hb : Narrow S B) : Narrow S (A ∪ B) := by
  obtain ⟨k, hk, hka⟩ := ha
  obtain ⟨l, hl, hlb⟩ := hb
  refine ⟨k + l, Cardinal.add_lt_of_lt aleph0_lt_continuum.le hk hl, ?_⟩
  intro X hx gx
  have hsub : X ⊆ (X ∩ A) ∪ (X ∩ B) := by
    intro x h
    rcases hx h with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  apply (mk_le_mk_of_subset hsub).trans
  apply (mk_union_le _ _).trans
  exact add_le_add (hka _ inter_subset_right (gx.restrict inter_subset_left))
    (hlb _ inter_subset_right (gx.restrict inter_subset_left))

/-- In a wide set, the centres whose forbidden neighbourhood is wide
also form a wide set. -/
lemma wide_centres (hs : ∀ A, Good S A → #A < 𝔠) (hC : ¬ Narrow S C) :
    ¬ Narrow S {x ∈ C | ¬ Narrow S {y ∈ C | x + y ∈ S}} := by
  intro hbad
  have hrest : Narrow S {x ∈ C | Narrow S {y ∈ C | x + y ∈ S}} := by
    apply narrow_of_rows hs
    intro x hx
    exact hx.2.mono (fun _ hy => ⟨hy.1.1, hy.2⟩)
  apply hC
  apply (hbad.union hrest).mono
  intro x hx
  by_cases h : Narrow S {y ∈ C | x + y ∈ S}
  · exact Or.inr ⟨hx, h⟩
  · exact Or.inl ⟨hx, h⟩


/-- Points that already meet the two one-variable requirements. -/
def Eligible (S : Set ℝ) : Set ℝ := {x | x ∉ S ∧ x + x ∉ S}

/-- The conclusion of problem 949 for the given S. -/
def Win (S : Set ℝ) : Prop := ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

/-- All earlier points must add into S with the next point. -/
def Next (S K : Set ℝ) : Set ℝ :=
  {x ∈ Eligible S | ∀ a ∈ K, x + a ∈ S}

/-- The least set containing K and closed under taking midpoints. -/
inductive Mid (K : Set ℝ) : ℝ → Prop
  | seed {x : ℝ} (h : x ∈ K) : Mid K x
  | avg {a b : ℝ} (ha : Mid K a) (hb : Mid K b) : Mid K ((a + b) / 2)

def Hull (K : Set ℝ) : Set ℝ := {a | Mid K a}

lemma small_if_no_win (hn : ¬ Win S) (A : Set ℝ) (g : Good S A) : #A < 𝔠 := by
  have h : #A ≤ 𝔠 := (mk_set_le A).trans_eq Cardinal.mk_real
  exact h.lt_of_ne fun he => hn ⟨A, g.1, he, Set.add_subset_iff.mpr g.2⟩

lemma narrow_of_small (S : Set ℝ) (h : #A < 𝔠) : Narrow S A :=
  ⟨#A, h, fun _ hA _ => mk_le_mk_of_subset hA⟩

lemma card_wide (h : ¬ Narrow S C) : #C = 𝔠 :=
  (show #C ≤ 𝔠 from (mk_set_le C).trans_eq Cardinal.mk_real).eq_of_not_lt (fun hlt => h (narrow_of_small S hlt))

lemma wide_remove (h : ¬ Narrow S A) (hb : #B < 𝔠) : ¬ Narrow S (A \ B) := by
  intro h'
  apply h
  apply (h'.union (narrow_of_small S hb)).mono
  intro x hx
  by_cases hxb : x ∈ B
  · exact Or.inr hxb
  · exact Or.inl ⟨hx, hxb⟩

lemma wide_start (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) : ¬ Narrow S (Next S ∅) := by
  rintro ⟨k, hk, hbound⟩
  let m := max k ℵ₀
  have h0 : ℵ₀ ≤ m := le_max_right _ _
  have hm : m < 𝔠 := max_lt hk aleph0_lt_continuum
  obtain ⟨A, ha, hc, hadd⟩ := E949RegularBelow.regular_size S hf (Order.succ m)
    (h0.trans_lt (Order.lt_succ _)) (isRegular_succ h0) (Order.succ_le_of_lt hm)
  rw [Set.add_subset_iff] at hadd
  have hsub : A ⊆ Next S ∅ := by
    intro x hx
    exact ⟨⟨ha hx, hadd x hx x hx⟩, fun a h => (notMem_empty a h).elim⟩
  exact (Order.lt_succ m).not_ge (hc.trans ((hbound A hsub ⟨ha, hadd⟩).trans (le_max_left _ _)))

lemma hull_span {K : Set ℝ} : Hull K ⊆ (Submodule.span ℚ K : Set ℝ) := by
  intro z hz
  change Mid K z at hz
  induction hz with
  | seed h => exact Submodule.subset_span h
  | @avg a b _ _ ha hb =>
    have h := (Submodule.span ℚ K).smul_mem (1/2 : ℚ) ((Submodule.span ℚ K).add_mem ha hb)
    rw [Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    rwa [show (a+b)/2 = (1/2:ℝ)*(a+b) by ring]

lemma hull_size {K : Set ℝ} (hk : #K ≤ ℵ₀) : #(Hull K) ≤ ℵ₀ :=
  (mk_le_mk_of_subset hull_span).trans (E949RegularBelow.span_card_le le_rfl hk)

/-- The set of failures for ONE fixed pair of endpoints is small. -/
def Bad (S : Set ℝ) (a b : ℝ) : Set ℝ :=
  {z | z+a ∈ S ∧ z+b ∈ S ∧ z+(a+b)/2 ∉ S}

lemma bad_small (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (a b : ℝ) : #(Bad S a b) < 𝔠 := by
  let f : ℝ → ℝ := fun z => z + (a+b)/2
  have hgood : Good S (f '' Bad S a b) := by
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.2.2
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [show f z + f w = z+a+(w+b) by unfold f; ring]
      exact hf _ hz.1 _ hw.2.1
  rw [← mk_image_eq (s := Bad S a b) (show Function.Injective f from add_left_injective _)]
  exact small_if_no_win hn _ hgood

/-- Only countable unions occur here. König's theorem suffices. -/
lemma wide_hull (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    {K : Set ℝ} (hk : #K ≤ ℵ₀) (hw : ¬ Narrow S (Next S K)) :
    ¬ Narrow S (Next S (Hull K)) := by
  let I : Type := ↥(Hull K) × ↥(Hull K)
  let F : I → Set ℝ := fun i => Bad S i.1.1 i.2.1
  have hi : #I ≤ ℵ₀ := by
    unfold I
    rw [mk_prod, lift_id]
    exact (mul_le_mul' (hull_size hk) (hull_size hk)).trans_eq (mul_eq_self le_rfl)
  have hcof : ℵ₀ < (𝔠 : Cardinal.{0}).ord.cof :=
    lt_cof_ord_power le_rfl (by norm_num : (1 : Cardinal.{0}) < 2)
  have hs : #(⋃ i, F i) < 𝔠 :=
    (mk_iUnion_le F).trans_lt (mul_lt_of_lt aleph0_le_continuum
      (hi.trans_lt aleph0_lt_continuum)
      (iSup_lt_of_lt_cof_ord (hi.trans_lt hcof) (fun i => bad_small hf hn _ _)))
  intro h
  apply wide_remove hw hs
  apply h.mono
  rintro z ⟨hz, hbad⟩
  refine ⟨hz.1, ?_⟩
  intro x hx
  change Mid K x at hx
  induction hx with
  | seed h => exact hz.2 _ h
  | @avg a b ha hb ia ib =>
    by_contra he
    apply hbad
    apply mem_iUnion.mpr
    refine ⟨(⟨a,ha⟩, ⟨b,hb⟩), ?_⟩
    exact ⟨ia, ib, he⟩

/-- Extensions outside the rational span preserve arbitrarily large good
subsets of the common neighbourhood, even after closing under midpoints. -/
def Extensions (S K : Set ℝ) : Set ℝ :=
  {x ∈ Next S K | x ∉ Submodule.span ℚ K ∧
    ¬ Narrow S (Next S (Hull (insert x K)))}

theorem wide_extensions (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    {K : Set ℝ} (hk : #K ≤ ℵ₀) (hw : ¬ Narrow S (Next S K)) :
    ¬ Narrow S (Extensions S K) := by
  have h := wide_centres (small_if_no_win hn) hw
  have hs : #((Submodule.span ℚ K : Set ℝ)) < 𝔠 :=
    (E949RegularBelow.span_card_le le_rfl hk).trans_lt aleph0_lt_continuum
  intro he
  apply wide_remove h hs
  apply he.mono
  rintro x ⟨⟨hx, hxw⟩, hsp⟩
  have hi : #(insert x K : Set ℝ) ≤ ℵ₀ :=
    mk_insert_le.trans ((add_le_add hk one_lt_aleph0.le).trans_eq (add_eq_self le_rfl))
  refine ⟨hx, hsp, wide_hull hf hn hi ?_⟩
  intro hsmall
  apply hxw
  apply hsmall.mono
  rintro z ⟨hz, hsum⟩
  refine ⟨hz.1, ?_⟩
  rintro a (rfl | ha)
  · rwa [add_comm]
  · exact hz.2 _ ha

theorem continuum_extensions (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    {K : Set ℝ} (hk : #K ≤ ℵ₀) (hw : ¬ Narrow S (Next S K)) :
    #(Extensions S K) = 𝔠 := card_wide (wide_extensions hf hn hk hw)


/-- Every finite prefix lives inside a midpoint-closed K n. The prefix
continues to have continuum many possible independent extensions. -/
def Tower (S : Set ℝ) (x : ℕ → ℝ) (K : ℕ → Set ℝ) : Prop :=
  K 0 = ∅ ∧ ∀ n : ℕ,
    K (n+1) = Hull (insert (x n) (K n)) ∧
    x n ∈ Extensions S (K n) ∧
    #(Extensions S (K n)) = 𝔠 ∧
    ¬ Narrow S (Next S (K n))

/-- A counterexample to Erdős 949 forces an infinite tower. -/
theorem tower_of_no_win (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S) :
    ∃ x K, Tower S x K := by
  classical
  let State := {K : Set ℝ // #K ≤ ℵ₀ ∧ ¬ Narrow S (Next S K)}
  have choose_one : ∀ t : State, ∃ x, x ∈ Extensions S t.val := by
    intro t
    by_contra! h
    have h0 : Extensions S t.val = ∅ := eq_empty_of_forall_notMem h
    have hc := continuum_extensions hf hn t.property.1 t.property.2
    rw [h0] at hc
    have hlt : #(∅ : Set ℝ) < (𝔠 : Cardinal.{0}) := by
      exact (show #(∅ : Set ℝ) ≤ ℵ₀ by simp).trans_lt aleph0_lt_continuum
    exact hlt.ne hc
  choose pick hpick using choose_one
  let advance (t : State) : State :=
    ⟨Hull (insert (pick t) t.val), hull_size
      (mk_insert_le.trans ((add_le_add t.property.1 one_lt_aleph0.le).trans_eq
        (add_eq_self le_rfl))), (hpick t).2.2⟩
  let t0 : State := ⟨∅, by simp, wide_start hf⟩
  let seq : ℕ → State := fun n => advance^[n] t0
  refine ⟨fun n => pick (seq n), fun n => (seq n).val, rfl, ?_⟩
  intro n
  have hstep : seq (n+1) = advance (seq n) := Function.iterate_succ_apply' advance n t0
  exact ⟨congrArg Subtype.val hstep, hpick (seq n),
    continuum_extensions hf hn (seq n).property.1 (seq n).property.2, (seq n).property.2⟩

lemma Tower.contains {x : ℕ → ℝ} {K : ℕ → Set ℝ} (ht : Tower S x K)
    {i n : ℕ} (hi : i < n) : x i ∈ K n := by
  change i+1 ≤ n at hi
  induction n, hi using Nat.le_induction with
  | base =>
    rw [(ht.2 i).1]
    exact Mid.seed (mem_insert _ _)
  | succ m _ ih =>
    rw [(ht.2 m).1]
    exact Mid.seed (mem_insert_of_mem _ ih)

lemma Tower.closed {x : ℕ → ℝ} {K : ℕ → Set ℝ} (ht : Tower S x K)
    {n : ℕ} {a b : ℝ} (ha : a ∈ K n) (hb : b ∈ K n) : (a + b)/2 ∈ K n := by
  cases n with
  | zero => rw [ht.1] at ha; exact (notMem_empty a ha).elim
  | succ m =>
    rw [(ht.2 m).1] at ha hb ⊢
    exact Mid.avg ha hb

/-- No auxiliary tower definitions occur in this consequence. -/
theorem triangular_obstruction (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S) :
    ∃ x : ℕ → ℝ, ∀ n : ℕ, x n ∉ S ∧ x n + x n ∉ S ∧
      x n ∉ Submodule.span ℚ (x '' Set.Iio n) ∧
      (∀ i < n, x n + x i ∈ S) ∧
      (∀ i < n, ∀ j < n, x n + (x i + x j)/2 ∈ S) ∧
      #({z : ℝ | z ∉ S ∧ z + z ∉ S ∧ ∀ i < n, z + x i ∈ S} : Set ℝ) = 𝔠 := by
  obtain ⟨x, K, ht⟩ := tower_of_no_win hf hn
  refine ⟨x, fun n => ?_⟩
  obtain ⟨_, hx, _, hwide⟩ := ht.2 n
  have hsub : x '' Set.Iio n ⊆ K n := by
    rintro _ ⟨i, hi, rfl⟩
    exact ht.contains hi
  refine ⟨hx.1.1.1, hx.1.1.2, fun h => hx.2.1 (Submodule.span_mono hsub h),
    fun i hi => hx.1.2 _ (ht.contains hi),
    fun i hi j hj => hx.1.2 _ (ht.closed (ht.contains hi) (ht.contains hj)), ?_⟩
  apply card_wide (S := S)
  intro h
  apply hwide
  apply h.mono
  intro z hz
  exact ⟨hz.1.1, hz.1.2, fun i hi => hz.2 _ (ht.contains hi)⟩

theorem win_of_no_tower (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h : ¬ ∃ x K, Tower S x K) : ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ :=
  Classical.byContradiction fun hn => h (tower_of_no_win hf hn)


/-- The specific half-translates on which good sets have no bound below
the continuum. The parameter itself is required to belong to S. -/
def Rich (S : Set ℝ) : Set ℝ :=
  {s ∈ S | ¬ Narrow S {z : ℝ | z + s/2 ∈ S}}

/-- Every counterexample has continuum many rich parameters in S. -/
theorem rich_of_no_win (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S) :
    #(Rich S) = 𝔠 := by
  have hempty : #(∅ : Set ℝ) ≤ ℵ₀ := by simp
  have hw := wide_extensions hf hn hempty (wide_start hf)
  obtain ⟨A, hA, _, hcard⟩ := exists_large hw aleph0_lt_continuum
  obtain ⟨x,hx⟩ : A.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hcard
    exact (not_lt_of_ge hempty) hcard
  let K := Hull (insert x ∅)
  have hxK : x ∈ K := Mid.seed (mem_insert _ _)
  have hk : #K ≤ ℵ₀ := hull_size (by simp)
  have hc : #(Extensions S K) = 𝔠 := continuum_extensions hf hn hk (hA hx).2.2
  have sub : (fun y : ℝ => y + x) '' Extensions S K ⊆ Rich S := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hy.1.2 x hxK, ?_⟩
    intro h
    apply hy.2.2
    apply h.mono
    intro z hz
    exact hz.2 _ (Mid.avg (Mid.seed (mem_insert _ _)) (Mid.seed (mem_insert_of_mem _ hxK)))
  refine le_antisymm ((mk_set_le _).trans_eq Cardinal.mk_real) ?_
  rw [← hc, ← mk_image_eq (s := Extensions S K) (add_left_injective x)]
  exact mk_le_mk_of_subset sub

/-- Sufficient condition with the bound allowed to depend on s. -/
theorem win_of_few_rich (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h : #(Rich S) < 𝔠) : ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ :=
  Classical.byContradiction fun hn => h.ne (rich_of_no_win hf hn)


/-- Large common neighbourhoods force the midpoint parameter to be
large as well. Small here always means a bound with respect to S. -/
lemma narrow_nonrich_row (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (t : ℝ) : Narrow S {y : ℝ | y + t ∈ S ∧ y + t ∉ Rich S} := by
  apply narrow_of_rows (small_if_no_win hn)
  intro x hx
  have hsmall : Narrow S {z : ℝ | z + (x + t)/2 ∈ S} := by
    by_contra h
    exact hx.2 ⟨hx.1, h⟩
  apply (hsmall.union (narrow_of_small S (bad_small hf hn x t))).mono
  rintro y ⟨hy, hxy⟩
  by_cases hm : y + (x + t)/2 ∈ S
  · exact Or.inl hm
  · exact Or.inr ⟨by rwa [add_comm], hy.1, hm⟩

/-- For EVERY shift and test set, pruning S to Rich S leaves the same
boundedness test. The good sets on both sides are measured against S. -/
theorem prune_translate (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (C : Set ℝ) (t : ℝ) :
    Narrow S {z ∈ C | z + t ∈ Rich S} ↔ Narrow S {z ∈ C | z + t ∈ S} := by
  constructor
  · intro h
    apply (h.union (narrow_nonrich_row hf hn t)).mono
    rintro z ⟨hz, hzt⟩
    by_cases hr : z + t ∈ Rich S
    · exact Or.inl ⟨hz, hr⟩
    · exact Or.inr ⟨hzt, hr⟩
  · intro h
    exact h.mono (fun _ hz => ⟨hz.1, hz.2.1⟩)

/-- A fixed-point identity. The forbidden set in Narrow stays fixed. -/
theorem rich_fixed (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S) :
    Rich S = {s ∈ S | ¬ Narrow S {z : ℝ | z + s/2 ∈ Rich S}} := by
  ext s
  have h := prune_translate hf hn univ (s/2)
  simp only [mem_univ, true_and] at h
  exact and_congr_right fun _ => not_congr h.symm

/-- A sufficient condition stated with an arbitrary subset of S.
Any continuum-sized subset must have a member where the indicated good sets
have a bound below the continuum. -/
theorem win_of_no_core (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h : ∀ R ⊆ S, #R = 𝔠 → ∃ s ∈ R, Narrow S {z : ℝ | z + s/2 ∈ R}) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  by_contra hn
  change ¬ Win S at hn
  obtain ⟨s, hs, hsmall⟩ :=
    h (Rich S) (fun _ hx => hx.1) (rich_of_no_win hf hn)
  rw [rich_fixed hf hn] at hs
  exact hs.2 hsmall

/-- Every eligible extension preserving width already has all its
prescribed sums in the pruned set. This includes repeated midpoints. -/
theorem extension_add_rich {K : Set ℝ} {x a : ℝ}
    (hx : x ∈ Extensions S K) (ha : a ∈ K) : x + a ∈ Rich S := by
  refine ⟨hx.1.2 a ha, ?_⟩
  intro h
  apply hx.2.2
  apply h.mono
  intro z hz
  exact hz.2 _ (Mid.avg (Mid.seed (mem_insert _ _)) (Mid.seed (mem_insert_of_mem _ ha)))

theorem tower_rich (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S) :
    ∃ x K, Tower S x K ∧ ∀ n, ∀ a ∈ K n, x n + a ∈ Rich S := by
  obtain ⟨x,K,h⟩ := tower_of_no_win hf hn
  exact ⟨x, K, h, fun n _ ha => extension_add_rich (h.2 n).2.1 ha⟩


/-- Localize the fixed-point obstruction to an arbitrary additive copy
of the reals. Both the translated sets and the parameters lie in the copy.
The reference set for goodness is still the original S. -/
theorem local_core (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (f : ℝ →+ ℝ) (hi : Function.Injective f) :
    ∃ R ⊆ S ∩ range f, #R = 𝔠 ∧
      ∀ s ∈ R, ¬ Narrow S {z ∈ range f | z + s/2 ∈ R} := by
  let T : Set ℝ := f ⁻¹' S
  have ft : ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T := by
    intro a ha b hb
    change f (a+b) ∉ S
    rw [map_add]
    exact hf _ ha _ hb
  have pushGood : ∀ A, Good T A → Good S (f '' A) := by
    intro A h
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact h.1 hx
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [← map_add]
      exact h.2 _ hx _ hy
  have nt : ¬ Win T := by
    rintro ⟨A, ha, hc, hsum⟩
    have g := pushGood A ⟨ha, Set.add_subset_iff.mp hsum⟩
    exact hn ⟨f '' A, g.1, (mk_image_eq hi).trans hc, Set.add_subset_iff.mpr g.2⟩
  refine ⟨f '' Rich T, ?_, (mk_image_eq hi).trans (rich_of_no_win ft nt), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, ⟨x,rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨k, hk, bound⟩
  rw [rich_fixed ft nt] at hx
  apply hx.2
  refine ⟨k, hk, ?_⟩
  intro A hA hgood
  rw [← mk_image_eq (s := A) hi]
  apply bound _ _ (pushGood A hgood)
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨⟨z,rfl⟩, z + x/2, hA hz, ?_⟩
  have half : f (x/2) = f x / 2 := by
    have h : f (x/2) + f (x/2) = f x := by
      rw [← map_add, show x/2 + x/2 = x by ring]
    linarith
  rw [map_add, half]

/-- A sufficient condition for 949. It only needs one additive copy,
and the bound may depend on both the subset and the point. -/
theorem win_of_local_bound (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (f : ℝ →+ ℝ) (hi : Function.Injective f)
    (h : ∀ R ⊆ S ∩ range f, #R = 𝔠 →
      ∃ s ∈ R, Narrow S {z ∈ range f | z + s/2 ∈ R}) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  by_contra hn
  obtain ⟨R, hR, hcard, hwide⟩ := local_core hf hn f hi
  obtain ⟨s, hs, hbound⟩ := h R hR hcard
  exact hwide s hs hbound

end E949Blocks

/-!
# Selecting midpoints with a common endpoint

This file concerns the selection step in the conditional argument for
Erdős problem 949. The ambient cardinal need not be regular.
-/

open Set Cardinal

namespace Erdos949Selection

universe u

/-- A symmetric relation on a regular-sized set has many loops,
a vertex with many partners, or a full-sized independent set. -/
theorem star_or_independent {V : Type u} {D : Set V} (hreg : (#D).IsRegular)
    (R : V → V → Prop) (hsym : ∀ x y, R x y → R y x) :
    #({x ∈ D | R x x} : Set V) = #D ∨
    (∃ x ∈ D, #({y ∈ D | R x y} : Set V) = #D) ∨
    ∃ A ⊆ D, #A = #D ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ R x y := by
  classical
  by_cases loops : #({x ∈ D | R x x} : Set V) = #D
  · exact Or.inl loops
  right
  by_cases star : ∃ x ∈ D, #({y ∈ D | R x y} : Set V) = #D
  · exact Or.inl star
  right
  let N (x : V) := {y ∈ D | R x y}
  obtain ⟨A, ⟨ha, hi⟩, hmax⟩ := by
    refine zorn_subset {A ⊆ D | ∀ x ∈ A, ∀ y ∈ A, ¬ R x y} ?_
    intro F hf hchain
    refine ⟨⋃ B ∈ F, B, ⟨?_, ?_⟩, Set.subset_iUnion₂⟩
    · exact Set.iUnion₂_subset fun B hb => (hf hb).1
    · intro x hx y hy
      obtain ⟨B, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨C, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨E, he, hbe, hce⟩ := hchain.directedOn _ hb _ hc
      exact (hf he).2 x (hbe hxb) y (hce hyc)
  refine ⟨A, ha, ?_, hi⟩
  apply le_antisymm (mk_subtype_mono ha)
  by_contra! small
  have hcov : D ⊆ A ∪ {x ∈ D | R x x} ∪ ⋃ x ∈ A, N x := by
    intro y hy
    by_cases loop : R y y
    · exact Or.inl (Or.inr ⟨hy,loop⟩)
    by_cases hit : ∃ x ∈ A, R x y
    · obtain ⟨x, hx, hxy⟩ := hit
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨x,hx,hy,hxy⟩)
    left
    left
    refine hmax ?_ (Set.subset_insert y A) (Set.mem_insert y A)
    refine ⟨Set.insert_subset hy ha, ?_⟩
    rintro x (rfl | hx) z (rfl | hz)
    · exact loop
    · exact fun h => hit ⟨_,hz,hsym _ _ h⟩
    · exact fun h => hit ⟨_,hx,h⟩
    · exact hi _ hx _ hz
  have hl : #({x ∈ D | R x x} : Set V) < #D :=
    lt_of_le_of_ne (mk_subtype_mono (fun _ h => h.1)) loops
  have hn : #(⋃ x ∈ A, N x : Set V) < #D := by
    rw [biUnion_eq_iUnion]
    refine (mk_iUnion_le_sum_mk).trans_lt ?_
    apply sum_lt_of_isRegular hreg small
    intro x
    apply lt_of_le_of_ne (mk_subtype_mono (fun _ h => h.1))
    exact fun eq => star ⟨x, ha x.property, eq⟩
  have hl' : #(A ∪ {x ∈ D | R x x} : Set V) < #D :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le small hl)
  exact (lt_irrefl _) <| (mk_subtype_mono hcov).trans_lt <|
    (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le hl' hn)

/-- If full-size avoidance is impossible and there are few diagonal hits,
a single endpoint works for a full-sized family of partners. -/
theorem fixed_endpoint {D C : Set ℝ} (hreg : (#D).IsRegular)
    (hdiag : #({x ∈ D | (x+x)/2 ∈ C} : Set ℝ) < #D)
    (hhit : ∀ A ⊆ D, #A = #D → ∃ x ∈ A, ∃ y ∈ A, (x+y)/2 ∈ C) :
    ∃ x ∈ D, ∃ B ⊆ D, #B = #D ∧ ∀ y ∈ B, (x+y)/2 ∈ C := by
  rcases star_or_independent hreg (fun x y => (x+y)/2 ∈ C)
    (by intro x y h; rwa [add_comm]) with eq | ⟨x,hx,hlarge⟩ | ⟨A,ha,hsize,hno⟩
  · exact (ne_of_lt hdiag eq).elim
  · exact ⟨x,hx,{y ∈ D | (x+y)/2 ∈ C},(fun _ h => h.1),hlarge,(fun _ h => h.2)⟩
  · obtain ⟨x,hx,y,hy,hxy⟩ := hhit A ha hsize
    exact (hno x hx y hy hxy).elim

/-- Subtracting midpoints with the same first endpoint halves the old difference. -/
theorem fixed_endpoint_sub (x a b : ℝ) : (x+a)/2 - (x+b)/2 = (a-b)/2 := by ring

end Erdos949Selection


end Contributions


/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/


/-!
# Erdős 949. A finite pair criterion
The result for 31 scales follows from the strengthened 28-scale theorem.
The initial block uses six halvings. Two tests choose q, one yields v,
and the final branch uses at most three more. See Verification.md.
The background file Erdos949.lean includes the upstream attribution.
-/

open Set Cardinal E949Blocks
namespace Scale31

def Base (p : ℕ) : Prop :=
  p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 8 ∨ p = 10 ∨ p = 16 ∨ p = 32

def Defect (S : Set ℝ) (d : ℝ) : Set ℝ :=
  {b | b ∈ S ∧ b + d ∈ S ∧ b + d / 2 ∉ S}

def Test31 (S : Set ℝ) : Prop :=
  ∀ c : Cardinal.{0}, c < 𝔠 → ∃ T : Set ℝ, c < #T ∧ ∃ ρ : Cardinal.{0}, ρ < 𝔠 ∧
    ∀ t ∈ T, ∀ u ∈ T, ∀ p : ℕ, Base p → ∀ a : ℕ, a ≤ 7 →
      #(Defect S ((p:ℝ) * 2^a * (t-u))) ≤ ρ

def Test28 (S : Set ℝ) : Prop :=
  ∀ c : Cardinal.{0}, c < 𝔠 → ∃ T : Set ℝ, c < #T ∧ ∃ ρ : Cardinal.{0}, ρ < 𝔠 ∧
    ∀ t ∈ T, ∀ u ∈ T, ∀ p : ℕ, Base p → ∀ a : ℕ, a ≤ 6 →
      #(Defect S ((p:ℝ) * 2^a * (t-u))) ≤ ρ

structure Block (S : Set ℝ) (w : Submodule ℚ ℝ) (n : ℕ) (D : Set ℝ) : Prop where
  outside : ∀ d ∈ D, d ∉ w
  diff : ∀ d ∈ D, ∀ e ∈ D, d - e ∈ w
  defects : ∀ d ∈ D, ∀ e ∈ D, ∀ p : ℕ, Base p → ∀ m : ℕ, m ≤ n →
    Defect S ((p:ℝ) / 2^m * (d-e)) ⊆ (w : Set ℝ)

def Sized (idx : ℝ → Cardinal.{0}) (w : Submodule ℚ ℝ) (D : Set ℝ) : Prop :=
  ∀ x : ℝ, idx x < #D → x ∈ w

end Scale31

/-!
# Exceptional sets at dyadic points of a segment

This module proves the uniform bound on good subsets of B(r,l) and the
fixed-difference exclusion for powers of two. The argument uses only finite
unions of small exceptional sets. No regularity assumption is needed.
-/

open Set Cardinal E949Blocks
namespace Scale31

def B (S : Set ℝ) (r l : ℝ) : Set ℝ :=
  {a | a ∉ S ∧ a + a ∉ S ∧ a + l ∈ S ∧ r * (a-l) ∈ S}

private lemma union_small {A C : Set ℝ} (h : #A < 𝔠) (k : #C < 𝔠) :
    #(A ∪ C : Set ℝ) < 𝔠 :=
  (mk_union_le A C).trans_lt (add_lt_of_lt aleph0_le_continuum h k)

/-- With two fixed endpoints, a translate containing both in S also contains
each specified dyadic point in S, with fewer than continuum many exceptions. -/
theorem dyadic_exception {S : Set ℝ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (a b : ℝ) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    #({u : ℝ | u + a ∈ S ∧ u + b ∈ S ∧
      u + (a + (k : ℝ)/2^n * (b-a)) ∉ S} : Set ℝ) < 𝔠 := by
  let F (z : ℝ) := {u : ℝ | u + a ∈ S ∧ u + b ∈ S ∧ u + (a + z) ∉ S}
  let D := {z : ℝ | #(F z) < 𝔠}
  have hmid : ∀ z ∈ D, ∀ w ∈ D, (1 / 2 : ℚ) • (z + w) ∈ D := by
    intro z hz w hw
    have sub : F ((1 / 2 : ℚ) • (z+w)) ⊆
        F z ∪ F w ∪ Bad S (a+z) (a+w) := by
      rintro u ⟨ha, hb, hu⟩
      by_cases hz' : u + (a+z) ∈ S
      · by_cases hw' : u + (a+w) ∈ S
        · refine Or.inr ⟨hz', hw', ?_⟩
          rw [show (a+z+(a+w))/2 = a + (1/2 : ℚ) • (z+w) by
            rw [Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
            ring]
          exact hu
        · exact Or.inl (Or.inr ⟨ha, hb, hw'⟩)
      · exact Or.inl (Or.inl ⟨ha, hb, hz'⟩)
    exact (mk_le_mk_of_subset sub).trans_lt
      (union_small (union_small hz hw) (bad_small hf hn _ _))
  have hempty : #(∅ : Set ℝ) < 𝔠 :=
    (show #(∅ : Set ℝ) ≤ ℵ₀ by simp).trans_lt aleph0_lt_continuum
  have h0 : (0 : ℝ) ∈ D := by
    change #(F 0) < 𝔠
    have h : F 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro u ⟨ha, _, hu⟩
      exact hu (by simpa using ha)
    rwa [h]
  have hd : b-a ∈ D := by
    change #(F (b-a)) < 𝔠
    have h : F (b-a) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro u ⟨_, hb, hu⟩
      apply hu
      rwa [show a + (b-a) = b by ring]
    rwa [h]
  have h := Erdos949Regular.dyadic_mem D hmid (b-a) h0 hd n k hk
  rw [Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at h
  exact h

/-- A dyadic distance in S forces the exceptional set bound for a pair. -/
theorem excluded_pair {S : Set ℝ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (a b : ℝ) (n k : ℕ) (hk : k ≤ 2 ^ n)
    (h : (k : ℝ)/2^n * (b-a) ∈ S) :
    #({u : ℝ | u + a ∈ S ∧ u + b ∈ S} : Set ℝ) < 𝔠 := by
  refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) (dyadic_exception hf hn a b n k hk)
  rintro u ⟨ha,hb⟩
  exact ⟨ha, hb, by rw [← add_assoc]; exact hf _ ha _ h⟩

/-- The good subsets of B admit a bound depending only on the two parameters. -/
theorem fine {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (n k : ℕ) (hk : k ≤ 2 ^ n) (l : ℝ) :
    Narrow S (B S ((k:ℝ)/2^n) l) := by
  apply narrow_of_rows (small_if_no_win hn)
  intro x hx
  apply narrow_of_small
  refine lt_of_le_of_lt (mk_le_mk_of_subset ?_)
    (excluded_pair hf hn l x n k hk hx.2.2.2)
  rintro y ⟨hy,hxy⟩
  exact ⟨hy.2.2.1, by rwa [add_comm]⟩

/-- The continuum cannot occur as the multiplicity of a difference that
is a power of two times a member of S. -/
theorem no_pair {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) {x : ℝ} (hx : x ∈ S) (n : ℕ) :
    #({b : ℝ | b ∈ S ∧ b + (2:ℝ)^n*x ∈ S} : Set ℝ) < 𝔠 := by
  have he : ((1:ℕ):ℝ)/2^n * ((2:ℝ)^n*x-0) = x := by
    simp only [Nat.cast_one, sub_zero]
    field_simp
  have h := excluded_pair hf hn 0 ((2:ℝ)^n*x) n 1 (Nat.one_le_pow _ _ (by decide))
    (he.symm ▸ hx : ((1:ℕ):ℝ)/2^n * ((2:ℝ)^n*x-0) ∈ S)
  simpa only [add_zero] using h

end Scale31

/-!
# Separation at scales 8, 16 and 32

Two simultaneous offsets at the same scale cannot be separated by a power
of two times x after scaling. The two terminal cases use one midpoint and
one three-quarter interpolation, each retaining continuum many parameters.
-/

open Set Cardinal E949Blocks
namespace Scale31

def Has (S P : Set ℝ) (p : ℕ) (v : ℝ) : Prop :=
  ∀ d ∈ P, (p:ℝ) * (d+v) ∈ S

private lemma scale_inj {p : ℕ} (hp : 0 < p) (a : ℝ) :
    Function.Injective (fun d : ℝ => (p:ℝ) * (d+a)) := by
  intro d e h
  have hne : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  exact add_right_cancel (mul_left_cancel₀ hne h)

theorem apart {S P : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (hP : #P = 𝔠) {x : ℝ} (hx : x ∈ S)
    {p : ℕ} (hp : 0 < p) {a b : ℝ} (ha : Has S P p a) (hb : Has S P p b)
    (n : ℕ) (he : (p:ℝ) * (b-a) = 2^n*x) : False := by
  have hs : (fun d : ℝ => (p:ℝ) * (d+a)) '' P ⊆
      {u : ℝ | u ∈ S ∧ u + (2:ℝ)^n*x ∈ S} := by
    rintro _ ⟨d, hd, rfl⟩
    refine ⟨ha _ hd, ?_⟩
    rw [← he, show (p:ℝ) * (d+a) + (p:ℝ) * (b-a) = (p:ℝ) * (d+b) by ring]
    exact hb _ hd
  have h := (mk_le_mk_of_subset hs).trans_lt (no_pair hf hn hx n)
  rw [mk_image_eq (scale_inj hp a), hP] at h
  exact (lt_irrefl _) h

private lemma shrink_dyadic {S P : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (hP : #P = 𝔠) {p : ℕ} (hp : 0 < p)
    {a b : ℝ} (ha : Has S P p a) (hb : Has S P p b)
    (n k : ℕ) (hk : k ≤ 2 ^ n) (c : ℝ) (he : c = a + (k:ℝ)/2^n * (b-a)) :
    ∃ Q ⊆ P, #Q = 𝔠 ∧ Has S Q p c := by
  let T := {d ∈ P | (p:ℝ) * (d+c) ∉ S}
  let f : ℝ → ℝ := fun d => (p:ℝ) * (d+a)
  have ht : #T < 𝔠 := by
    rw [← mk_image_eq (s := T) (show Function.Injective f from scale_inj hp a)]
    refine lt_of_le_of_lt (mk_le_mk_of_subset ?_)
      (dyadic_exception hf hn 0 ((p:ℝ)*(b-a)) n k hk)
    rintro _ ⟨d, hd, rfl⟩
    change d ∈ P ∧ (p:ℝ) * (d+c) ∉ S at hd
    refine ⟨by rw [add_zero]; exact ha _ hd.1, ?_, ?_⟩
    · rw [show f d + (p:ℝ) * (b-a) = (p:ℝ) * (d+b) by unfold f; ring]
      exact hb _ hd.1
    · rw [show f d + (0 + (k:ℝ)/2^n * ((p:ℝ) * (b-a) - 0)) =
            (p:ℝ) * (d+c) by unfold f; rw [he]; ring]
      exact hd.2
  refine ⟨P \ T, sdiff_subset, ?_, ?_⟩
  · have hi : P.Infinite := aleph0_le_mk_set.mp (aleph0_le_continuum.trans_eq hP.symm)
    exact (mk_sdiff_eq_left hi (ht.trans_eq hP.symm)).trans hP
  · rintro d ⟨hd,hd'⟩
    by_contra h
    exact hd' ⟨hd,h⟩

private lemma conclude8 {S P : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (hP : #P = 𝔠) {x : ℝ} (hx : x ∈ S)
    {v a b : ℝ} (h0 : Has S P 8 v) (h1 : Has S P 8 a) (h2 : Has S P 8 b)
    (he : 8 * ((v+b)/2 - (v+3*a)/4) = 2*x ∨
          8 * ((v+3*a)/4 - (v+b)/2) = 2*x) : False := by
  obtain ⟨Q, hQ, hcQ, hmid⟩ := shrink_dyadic hf hn hP (by decide : 0 < 8)
    h0 h2 1 1 (by decide) ((v+b)/2) (by norm_num; ring)
  have h0' : Has S Q 8 v := fun _ h => h0 _ (hQ h)
  have h1' : Has S Q 8 a := fun _ h => h1 _ (hQ h)
  obtain ⟨R, hR, hcR, hthree⟩ := shrink_dyadic hf hn hcQ (by decide : 0 < 8)
    h0' h1' 2 3 (by decide) ((v+3*a)/4) (by norm_num; ring)
  have hmid' : Has S R 8 ((v+b)/2) := fun _ h => hmid _ (hR h)
  rcases he with he | he
  · exact apart hf hn hcR hx (by decide : 0 < 8) hthree hmid' 1 (by simpa using he)
  · exact apart hf hn hcR hx (by decide : 0 < 8) hmid' hthree 1 (by simpa using he)

theorem final8 {S P : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (hP : #P = 𝔠) {x : ℝ} (hx : x ∈ S) (v : ℝ)
    (h0 : Has S P 8 v) (h1 : Has S P 8 (v/2))
    (h2 : Has S P 8 ((v+2*x)/4)) : False :=
  conclude8 hf hn hP hx h0 h1 h2 (Or.inl (by ring))

theorem final8b {S P : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (hP : #P = 𝔠) {x : ℝ} (hx : x ∈ S) (v : ℝ)
    (h0 : Has S P 8 v) (h1 : Has S P 8 ((v+x)/2))
    (h2 : Has S P 8 ((v+x)/4)) : False :=
  conclude8 hf hn hP hx h0 h1 h2 (Or.inr (by ring))

end Scale31

/-!
# Selecting a translate for a hereditary family

The bounded-rank and maximal-chain arguments below adapt @longvvy's
`E949Blocks.large_limited` and `E949Blocks.narrow_of_rows`, from
https://github.com/lefttosolve2/open-math-agents/pull/270748, under
Apache-2.0. The source and license are included in Erdos949.lean.

Here bounds on each row apply just to the prescribed family. The sets
in the maximal chain are allowed to leave the family while remaining
good. This permits families defined by additional geometric constraints.
-/

namespace Scale31
open Cardinal Set E949Blocks

private lemma family_limited
    (F : Set ℝ → Prop) (her : ∀ A B, A ⊆ B → F B → F A)
    (small : ∀ A, F A → #A < 𝔠)
    (large : ∀ k : Cardinal.{0}, k < 𝔠 → ∃ A, F A ∧ k < #A)
    (r : ℝ → Cardinal.{0}) (hr : ∀ x, r x < 𝔠) {k : Cardinal.{0}} (hk : k < 𝔠) :
    ∃ A, F A ∧ Limited r A ∧ k < #A := by
  by_cases h : ∀ A : Set ℝ, F A → Limited r A
  · obtain ⟨A, ha, hcard⟩ := large k hk
    exact ⟨A, ha, h A ha, hcard⟩
  push Not at h
  obtain ⟨J, hj, hu⟩ := h
  obtain ⟨Y, hy, hcard⟩ := large _
    (Cardinal.mul_lt_of_lt aleph0_lt_continuum.le (small J hj) hk)
  let f (j : ℝ) := {x ∈ Y | r x ≤ r j}
  have hcov : ∀ x ∈ Y, ∃ j ∈ J, x ∈ f j := by
    intro x hx
    have he : ∃ j ∈ J, r x < r j := by
      by_contra! he
      exact hu ⟨r x, hr x, he⟩
    obtain ⟨j, hj', hlt⟩ := he
    exact ⟨j, hj', hx, hlt.le⟩
  by_contra hn
  apply hcard.not_ge
  apply cover_bound Y J f k hcov
  intro j _
  have hsub : f j ⊆ Y := fun _ hx => hx.1
  exact le_of_not_gt fun hlt =>
    hn ⟨f j, her _ _ hsub hy, ⟨r j, hr j, fun _ hx => hx.2⟩, hlt⟩

/-- For an unbounded hereditary family of good sets, one point in its
support has neighbours containing members of unbounded sizes. -/
theorem family_row_mem {S : Set ℝ} (hn : ¬ Win S)
    (F : Set ℝ → Prop) (her : ∀ A B, A ⊆ B → F B → F A)
    (good : ∀ A, F A → Good S A)
    (large : ∀ k : Cardinal.{0}, k < 𝔠 → ∃ A, F A ∧ k < #A) :
    ∃ t : ℝ, (∃ B, F B ∧ t ∈ B) ∧ ∀ k : Cardinal.{0}, k < 𝔠 →
      ∃ A, F A ∧ k < #A ∧ ∀ a ∈ A, a+t ∈ S := by
  classical
  have hs := small_if_no_win hn
  let C := {t : ℝ | ∃ B, F B ∧ t ∈ B}
  by_contra hcontra
  have hchoose : ∀ x : ℝ, ∃ k : Cardinal.{0}, k < 𝔠 ∧
      (x ∈ C → ∀ A, F A → (∀ a ∈ A, a+x ∈ S) → #A ≤ k) := by
    intro x
    by_cases hx : x ∈ C
    · have miss : ¬ ∀ k : Cardinal.{0}, k < 𝔠 →
          ∃ A, F A ∧ k < #A ∧ ∀ a ∈ A, a+x ∈ S :=
        fun h => hcontra ⟨x, hx, h⟩
      push Not at miss
      obtain ⟨k, hk, h⟩ := miss
      refine ⟨k, hk, fun _ A ha hrow => ?_⟩
      by_contra! hlt
      obtain ⟨a, ha', he⟩ := h A ha hlt
      exact he (hrow a ha')
    · exact ⟨ℵ₀, aleph0_lt_continuum, fun h => (hx h).elim⟩
  choose r hr hb using hchoose
  -- Every later block contains the previous block, and its size dominates
  -- every earlier rank. Thus even the union of a chain has bounded ranks.
  let Block := {A : Set ℝ // A ⊆ C ∧ Good S A ∧ Limited r A}
  let R : Block → Block → Prop := fun a b =>
    a.val ⊆ b.val ∧ ∀ x ∈ a.val, r x ≤ #b.val
  let c := maxChain R
  have hchain : IsChain R c := maxChain_spec.1
  let U : Set ℝ := ⋃ a ∈ c, a.val
  have incl (a : Block) (ha : a ∈ c) : a.val ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
    exact a.property.1 hxa
  have gu : Good S U := by
    constructor
    · intro x hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact a.property.2.1.1 hxa
    · intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
      obtain ⟨b, hb', hyb⟩ := mem_iUnion₂.mp hy
      by_cases e : a = b
      · subst b
        exact a.property.2.1.2 x hxa y hyb
      rcases hchain ha hb' e with h | h
      · exact b.property.2.1.2 x (h.1 hxa) y hyb
      · exact a.property.2.1.2 x hxa y (h.1 hyb)
  have small := hs U gu
  have limU : Limited r U := by
    by_cases h : ∀ x ∈ U, r x ≤ #U
    · exact ⟨#U, small, h⟩
    push Not at h
    obtain ⟨x, hx, hlt⟩ := h
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨m, hm, hm'⟩ := a.property.2.2
    refine ⟨m, hm, ?_⟩
    intro y hy
    obtain ⟨b, hb', hyb⟩ := mem_iUnion₂.mp hy
    by_cases e : a = b
    · subst b
      exact hm' y hyb
    rcases hchain ha hb' e with h | h
    · exact (hlt.not_ge ((h.2 x hxa).trans (mk_le_mk_of_subset (incl b hb')))).elim
    · exact hm' y (h.1 hyb)
  obtain ⟨m, hm, hmu⟩ := limU
  let k := max #U m
  have hk : k < 𝔠 := max_lt small hm
  have hbig := Cardinal.add_lt_of_lt aleph0_lt_continuum.le hk
    (Cardinal.mul_lt_of_lt aleph0_lt_continuum.le small hm)
  obtain ⟨Y, fy, ly, hycard⟩ := family_limited F her (fun A h => hs A (good A h)) large r hr hbig
  have hy : Y ⊆ C := fun _ h => ⟨Y, fy, h⟩
  have gy : Good S Y := good Y fy
  -- Remove the forbidden neighbours of U from Y. Inside Y each row
  -- has size at most m, even when the row on all of C is much larger.
  let row (x : ℝ) := {y ∈ Y | x + y ∈ S}
  let Z := {y ∈ Y | ∀ x ∈ U, x + y ∉ S}
  have hz : Z ⊆ Y := fun _ h => h.1
  have hbad : #(Y \ Z : Set ℝ) ≤ #U * m := by
    apply cover_bound _ _ row
    · rintro y ⟨hy', hn⟩
      by_contra! hh
      exact hn ⟨hy', fun x hx hxy => hh x hx ⟨hy', hxy⟩⟩
    · intro x hx
      have hrow : F (row x) := her _ _ (fun _ h => h.1) fy
      exact (hb x (hUC hx) (row x) hrow (fun y h => by rw [add_comm]; exact h.2)).trans (hmu x hx)
  have hZ : k < #Z := by
    by_contra! hle
    apply hycard.not_ge
    rw [← mk_sdiff_add_mk hz, add_comm]
    exact add_le_add hle hbad
  have gz := gy.restrict hz
  have gnew : Good S (U ∪ Z) := by
    refine ⟨union_subset gu.1 gz.1, ?_⟩
    rintro x (hx | hx) y (hy' | hy')
    · exact gu.2 x hx y hy'
    · exact hy'.2 x hx
    · rw [add_comm]
      exact hx.2 y hy'
    · exact gz.2 x hx y hy'
  obtain ⟨l, hl, hly⟩ := ly
  have lnew : Limited r (U ∪ Z) := by
    refine ⟨max m l, max_lt hm hl, ?_⟩
    rintro x (hx | hx)
    · exact (hmu x hx).trans (le_max_left _ _)
    · exact (hly x (hz hx)).trans (le_max_right _ _)
  let b : Block := ⟨U ∪ Z, union_subset hUC (hz.trans hy), gnew, lnew⟩
  have hcardb : k < #b.val :=
    hZ.trans_le (mk_le_mk_of_subset (show Z ⊆ U ∪ Z from subset_union_right))
  have hmore : IsChain R (insert b c) := by
    apply hchain.insert
    intro a ha _
    refine Or.inr ⟨(incl a ha).trans subset_union_left, ?_⟩
    intro x hx
    exact (hmu x (incl a ha hx)).trans ((le_max_right _ _).trans hcardb.le)
  have hbc : b ∈ c := by
    change b ∈ maxChain R
    rw [maxChain_spec.right hmore (subset_insert _ _)]
    exact mem_insert _ _
  exact hcardb.not_ge ((mk_le_mk_of_subset (incl b hbc)).trans (le_max_left _ _))

/-- Without unary avoidance the centre may also be zero. -/
theorem family_row_origin {S : Set ℝ} (hn : ¬ Win S)
    (F : Set ℝ → Prop) (her : ∀ A B, A ⊆ B → F B → F A)
    (pairs : ∀ A, F A → ∀ x ∈ A, ∀ y ∈ A, x+y ∉ S)
    (large : ∀ k : Cardinal.{0}, k < 𝔠 → ∃ A, F A ∧ k < #A) :
    ∃ t : ℝ, (t = 0 ∨ ∃ B, F B ∧ t ∈ B) ∧ ∀ k : Cardinal.{0}, k < 𝔠 →
      ∃ A, F A ∧ k < #A ∧ ∀ a ∈ A, a+t ∈ S := by
  by_cases bound : ∃ m : Cardinal.{0}, m < 𝔠 ∧ ∀ A, F A → A ⊆ S → #A ≤ m
  · obtain ⟨m, hm, hb⟩ := bound
    let G := fun A : Set ℝ => F A ∧ A ⊆ Sᶜ
    have gh : ∀ A B, A ⊆ B → G B → G A :=
      fun _ _ h hg => ⟨her _ _ h hg.1, h.trans hg.2⟩
    have gg : ∀ A, G A → Good S A := fun A hg => ⟨hg.2, pairs A hg.1⟩
    have gl : ∀ k : Cardinal.{0}, k < 𝔠 → ∃ A, G A ∧ k < #A := by
      intro k hk
      obtain ⟨Y, fy, hy⟩ := large _ (Cardinal.add_lt_of_lt aleph0_lt_continuum.le hk hm)
      let Z := Y ∩ S
      have hz : Z ⊆ Y := inter_subset_left
      refine ⟨Y \ Z, ⟨her _ _ sdiff_subset fy, fun _ h hS => h.2 ⟨h.1,hS⟩⟩, ?_⟩
      by_contra! hle
      apply hy.not_ge
      rw [← mk_sdiff_add_mk hz]
      exact add_le_add hle (hb Z (her _ _ hz fy) inter_subset_right)
    obtain ⟨t, ⟨B, hg, hB⟩, h⟩ := family_row_mem hn G gh gg gl
    refine ⟨t, Or.inr ⟨B, hg.1, hB⟩, ?_⟩
    intro k hk
    obtain ⟨A, ha, hbig, hrow⟩ := h k hk
    exact ⟨A,ha.1,hbig,hrow⟩
  · push Not at bound
    refine ⟨0, Or.inl rfl, ?_⟩
    intro k hk
    obtain ⟨A, hA, hsub, hcard⟩ := bound k hk
    exact ⟨A,hA,hcard,fun a ha => by simpa using hsub ha⟩

/-- Select a translate without prescribing the centre. -/
theorem family_row {S : Set ℝ} (hn : ¬ Win S)
    (F : Set ℝ → Prop) (her : ∀ A B, A ⊆ B → F B → F A)
    (pairs : ∀ A, F A → ∀ x ∈ A, ∀ y ∈ A, x+y ∉ S)
    (large : ∀ k : Cardinal.{0}, k < 𝔠 → ∃ A, F A ∧ k < #A) :
    ∃ t : ℝ, ∀ k : Cardinal.{0}, k < 𝔠 →
      ∃ A, F A ∧ k < #A ∧ ∀ a ∈ A, a+t ∈ S := by
  obtain ⟨t, _, ht⟩ := family_row_origin hn F her pairs large
  exact ⟨t, ht⟩

end Scale31

namespace Scale31
open Cardinal Set

/-- The cardinality of the initial segment of a well-order of the
reals with the least possible order type. Every strict rank cut at k
has cardinality k. Only the upper bound is needed for the block. -/
theorem exists_idx :
    ∃ idx : ℝ → Cardinal.{0}, (∀ x, idx x < 𝔠) ∧
      ∀ k : Cardinal.{0}, k < 𝔠 → #({x : ℝ | idx x < k} : Set ℝ) ≤ k := by
  obtain ⟨r, hr, ht⟩ := Cardinal.exists_ord_eq ℝ
  let idx (x : ℝ) : Cardinal.{0} := (Ordinal.typein r x).card
  refine ⟨idx, fun x => (Cardinal.card_typein_lt x ht).trans_eq Cardinal.mk_real, ?_⟩
  intro k hk
  have hlt : k.ord < Ordinal.type r := by
    rw [← ht, Cardinal.ord_lt_ord, Cardinal.mk_real]
    exact hk
  let y := Ordinal.enum r ⟨k.ord, hlt⟩
  have hy : Ordinal.typein r y = k.ord := Ordinal.typein_enum r hlt
  have hsub : {x : ℝ | idx x < k} ⊆ {x : ℝ | r x y} := by
    intro x hx
    apply (Ordinal.typein_lt_typein r).mp
    rw [hy]
    exact Cardinal.lt_ord.mpr hx
  have heq : #({x : ℝ | r x y} : Set ℝ) = k := by
    change (Ordinal.typein r y).card = k
    rw [hy, Cardinal.card_ord]
  exact (mk_le_mk_of_subset hsub).trans_eq heq

end Scale31

open Set Cardinal E949Blocks
namespace Scale31

private lemma initial_span {T : Set ℝ} (hT : #T < 𝔠) :
    #(Submodule.span ℚ T) < 𝔠 :=
  (E949RegularBelow.span_card_le (le_max_left ℵ₀ #T) (le_max_right _ _)).trans_lt
    (max_lt aleph0_lt_continuum hT)

/- The next two lemmas adapt the transversal argument from Open Math Agents,
   Erdos949.erdos_949.R3.H1 (Apache-2.0, @Solitude1312), to E949Blocks.Good. -/
private lemma max_good (S : Set ℝ) : ∃ A : Set ℝ, Good S A ∧
    ∀ B, Good S B → A ⊆ B → B ⊆ A := by
  obtain ⟨A,hA,hmax⟩ := zorn_subset {A : Set ℝ | Good S A} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
    · rintro x ⟨B,hB,hx⟩
      exact (hc hB).1 hx
    · rintro x ⟨B,hB,hx⟩ y ⟨D,hD,hy⟩
      obtain ⟨E,hE,hB',hD'⟩ := hchain.directedOn _ hB _ hD
      exact (hc hE).2 _ (hB' hx) _ (hD' hy)
    · exact fun B hB x hx => ⟨B,hB,hx⟩)
  exact ⟨A,hA,hmax⟩

private lemma transversal {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S) :
    ∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H, x+h ∈ S := by
  have ne : S.Nonempty := by
    by_contra h
    apply hn
    refine ⟨Set.univ, ?_, by rw [mk_univ, Cardinal.mk_real], ?_⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨s,hs⟩ := ne
  obtain ⟨A,hA,hmax⟩ := max_good S
  let H := Submodule.span ℚ (insert s A)
  have hsmall := initial_span (T := insert s A)
    (mk_insert_le.trans_lt (add_lt_of_lt aleph0_le_continuum
      (small_if_no_win hn A hA) (one_lt_aleph0.trans aleph0_lt_continuum)))
  have hsH : s ∈ H := Submodule.subset_span (mem_insert ..)
  have haH : A ⊆ H := fun _ hx => Submodule.subset_span (mem_insert_of_mem s hx)
  refine ⟨H,hsmall,?_⟩
  intro x
  by_contra! hempty
  have double (h : ℝ) (hh : h ∈ H) : (x+h)+(x+h) ∈ S := by
    by_contra hblue
    let y := x+h
    have hy : y ∉ S := hempty h hh
    have hp (a) (ha : a ∈ A) : y+a ∉ S := by
      simpa [y,add_assoc] using hempty (h+a) (H.add_mem hh (haH ha))
    have hyA : y ∈ A := by
      apply hmax (insert y A) ?_ (subset_insert ..) (mem_insert ..)
      constructor
      · exact insert_subset hy hA.1
      · rintro z (rfl|hz) w (rfl|hw)
        · exact hblue
        · exact hp w hw
        · simpa [add_comm] using hp z hz
        · exact hA.2 z hz w hw
    have hxH : x ∈ H := by simpa [y] using H.sub_mem (haH hyA) hh
    exact hempty (s-x) (H.sub_mem hsH hxH) (by simpa using hs)
  have d0 := double 0 H.zero_mem
  have half : s/2 ∈ H := by
    simpa [Rat.smul_def,div_eq_inv_mul] using H.smul_mem (1/2 : ℚ) hsH
  have d1 := double (s/2) half
  have bad := hf _ (show x+x ∈ S by simpa using d0) _ hs
  apply bad
  convert d1 using 1; ring

/-- Collect just the defects of the listed integer scales and the given pairs. -/
private lemma pool {S U : Set ℝ} (hU : #U < 𝔠)
    {ρ : Cardinal.{0}} (hρ : ρ < 𝔠)
    (hbound : ∀ t ∈ U, ∀ u ∈ U, ∀ p : ℕ, Base p → ∀ a : ℕ, a ≤ 6 →
      #(Defect S ((p:ℝ) * 2^a * (t-u))) ≤ ρ) :
    ∃ P : Set ℝ, #P < 𝔠 ∧ ∀ t ∈ U, ∀ u ∈ U, ∀ p : ℕ, Base p → ∀ a : ℕ, a ≤ 6 →
      Defect S ((p:ℝ) * 2^a * (t-u)) ⊆ P := by
  let J : Type := {p : ℕ // Base p} × {a : ℕ // a ≤ 6}
  let I : Type := ↥U × ↥U × J
  have hJ : #J < 𝔠 := mk_le_aleph0.trans_lt aleph0_lt_continuum
  have hI : #I < 𝔠 := by
    unfold I
    simp only [mk_prod, lift_id]
    exact mul_lt_of_lt aleph0_le_continuum hU (mul_lt_of_lt aleph0_le_continuum hU hJ)
  let f : I → Set ℝ := fun i =>
    Defect S ((i.2.2.1.1:ℝ) * 2^i.2.2.2.1 * (i.1.1 - i.2.1.1))
  have hF : ∀ i : I, #(f i) ≤ ρ := fun i =>
    hbound _ i.1.2 _ i.2.1.2 _ i.2.2.1.2 _ i.2.2.2.2
  refine ⟨⋃ i, f i, (mk_iUnion_le f).trans_lt
    (mul_lt_of_lt aleph0_le_continuum hI ((ciSup_le' hF).trans_lt hρ)), ?_⟩
  intro t ht u hu p hp a ha
  exact subset_iUnion f (⟨t,ht⟩,⟨u,hu⟩,⟨p,hp⟩,⟨a,ha⟩)

private lemma initial_scale (t u : ℝ) (p m : ℕ) (hm : m ≤ 6) :
    (p:ℝ) / 2^m * (64 * (t-u)) = (p:ℝ) * 2^(6-m) * (t-u) := by
  rw [pow_sub₀ (2:ℝ) (by norm_num) hm]
  ring

private lemma scale64_mem {w : Submodule ℚ ℝ} {t : ℝ} (ht : t ∈ w) :
    64 * t ∈ w := by
  simpa [Rat.smul_def] using w.smul_mem (64 : ℚ) ht

private lemma union_lt {A B : Set ℝ} (ha : #A < 𝔠) (hb : #B < 𝔠) :
    #(A ∪ B : Set ℝ) < 𝔠 := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_le_continuum ha hb)


private lemma succ_small {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) {m : Cardinal.{0}} (h0 : ℵ₀ ≤ m) (hm : m < 𝔠) :
    Order.succ m < 𝔠 := by
  obtain ⟨G,hG,hsize,hadd⟩ := E949RegularBelow.regular_size S hf (Order.succ m)
    (h0.trans_lt (Order.lt_succ _)) (isRegular_succ h0) (Order.succ_le_of_lt hm)
  exact hsize.trans_lt (small_if_no_win hn G ⟨hG, Set.add_subset_iff.mp hadd⟩)

/-- After prescribing a small set X, large sets U and all their required
    defects can still fit with X in a proper rational subspace. -/
def Room31 (S : Set ℝ) : Prop :=
  ∀ X : Set ℝ, #X < 𝔠 → ∀ c : Cardinal.{0}, c < 𝔠 →
    ∃ (w : Submodule ℚ ℝ) (U : Set ℝ), w ≠ ⊤ ∧ X ⊆ w ∧ U ⊆ w ∧ c < #U ∧
      ∀ t ∈ U, ∀ u ∈ U, ∀ p : ℕ, Base p → ∀ a : ℕ, a ≤ 7 →
        Defect S ((p:ℝ) * 2^a * (t-u)) ⊆ (w : Set ℝ)

def Room28 (S : Set ℝ) : Prop :=
  ∀ X : Set ℝ, #X < 𝔠 → ∀ c : Cardinal.{0}, c < 𝔠 →
    ∃ (w : Submodule ℚ ℝ) (U : Set ℝ), w ≠ ⊤ ∧ X ⊆ w ∧ U ⊆ w ∧ c < #U ∧
      ∀ t ∈ U, ∀ u ∈ U, ∀ p : ℕ, Base p → ∀ a : ℕ, a ≤ 6 →
        Defect S ((p:ℝ) * 2^a * (t-u)) ⊆ (w : Set ℝ)

/-- A uniform size bound suffices even at singular continuum. -/
theorem room_of_test {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hn : ¬ Win S) (ht : Test28 S) : Room28 S := by
  intro X hX c hc
  let m := max c ℵ₀
  have hm : m < 𝔠 := max_lt hc aleph0_lt_continuum
  let L := Order.succ m
  have hL : m < L := Order.lt_succ _
  have hlt : L < 𝔠 := succ_small hf hn (le_max_right _ _) hm
  obtain ⟨T,hT,ρ,hρ,hbound⟩ := ht m hm
  obtain ⟨U,hUT,hU⟩ := le_mk_iff_exists_subset.mp (show L ≤ #T from Order.succ_le_of_lt hT)
  have hu : #U < 𝔠 := hU.trans_lt hlt
  obtain ⟨P,hP,hs⟩ := pool (S := S) hu hρ
    (fun t ht u hu => hbound t (hUT ht) u (hUT hu))
  let w := Submodule.span ℚ (X ∪ (U ∪ P))
  have hw : #w < 𝔠 := initial_span (union_lt hX (union_lt hu hP))
  have hwX : X ⊆ w := fun _ hx => Submodule.subset_span (Or.inl hx)
  have hwU : U ⊆ w := fun _ hx => Submodule.subset_span (Or.inr (Or.inl hx))
  have hwP : P ⊆ w := fun _ hx => Submodule.subset_span (Or.inr (Or.inr hx))
  refine ⟨w,U,?_,hwX,hwU,(le_max_left _ _).trans_lt (hL.trans_eq hU.symm),?_⟩
  · intro he
    have le : #(univ : Set ℝ) ≤ #w := mk_le_mk_of_subset
      (show (univ : Set ℝ) ⊆ w from fun x _ => Submodule.eq_top_iff'.mp he x)
    rw [mk_univ, mk_real] at le
    exact hw.not_ge le
  · intro t ht u hu p hp a ha
    exact (hs t ht u hu p hp a ha).trans hwP

/-- Dilate the original set by 64 to allow six successive midpoint replacements.
    Find many members of S in a common coset with one fixed transversal shift. -/
theorem initial_of_room {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (ht : Room28 S) (idx : ℝ → Cardinal.{0})
    (hidx : ∀ k : Cardinal.{0}, k < 𝔠 → #({x : ℝ | idx x < k} : Set ℝ) ≤ k)
    (c : Cardinal.{0}) (hc : c < 𝔠) :
    ∃ (w : Submodule ℚ ℝ) (D : Set ℝ), Block S w 6 D ∧ Sized idx w D ∧ D ⊆ S ∧
      (#D).IsRegular ∧ c < #D := by
  classical
  obtain ⟨H,hH,htr⟩ := transversal hf hn
  let m := max c (max #H ℵ₀)
  have hm : m < 𝔠 := max_lt hc (max_lt hH aleph0_lt_continuum)
  have h0 : ℵ₀ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  let L := Order.succ m
  have hL : m < L := Order.lt_succ _
  have hr : L.IsRegular := isRegular_succ h0
  have hlt : L < 𝔠 := succ_small hf hn h0 hm
  let J := {x : ℝ | idx x < L}
  obtain ⟨w,T,hw,hwX,hwT,hT,hs⟩ :=
    ht ((H : Set ℝ) ∪ J) (union_lt hH ((hidx _ hlt).trans_lt hlt)) m hm
  obtain ⟨U,hUT,hU⟩ := le_mk_iff_exists_subset.mp (show L ≤ #T from Order.succ_le_of_lt hT)
  have hwH : (H : Set ℝ) ⊆ w := fun _ hx => hwX (Or.inl hx)
  have hwJ : J ⊆ w := fun _ hx => hwX (Or.inr hx)
  have hwU : U ⊆ w := hUT.trans hwT
  obtain ⟨e,he⟩ : ∃ e : ℝ, e ∉ w := not_forall.mp (fun h => hw (Submodule.eq_top_iff'.mpr h))
  have choice : ∀ t : U, ∃ h : H, e + 64*t.val + h.val ∈ S := by
    intro t
    obtain ⟨x,hx,hmem⟩ := htr (e + 64*t.val)
    exact ⟨⟨x,hx⟩, hmem⟩
  choose f hfS using choice
  have hcof : #H < L.ord.cof := by
    rw [hr.cof_ord]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  obtain ⟨h,V,hVU,hbig,heq⟩ :=
    infinite_pigeonhole_set f L hU.ge hr.aleph0_le hcof
  have hv : #V = L := le_antisymm ((mk_le_mk_of_subset hVU).trans_eq hU) hbig
  let F : ℝ → ℝ := fun t => e + 64*t + h.val
  have inj : Function.Injective F := by
    intro t u htu
    dsimp [F] at htu
    linarith
  have hcard : #(F '' V) = L := (mk_image_eq inj).trans hv
  have hdiff : ∀ t u, F t - F u = 64 * (t-u) := by
    intro t u
    dsimp [F]
    ring
  refine ⟨w, F '' V, ?_, ?_, ?_, hcard.symm ▸ hr, (le_max_left _ _).trans_lt (hL.trans_eq hcard.symm)⟩
  · constructor
    · rintro _ ⟨t, ht, rfl⟩ hmem
      apply he
      have h1 := w.sub_mem hmem (hwH h.property)
      have h2 := w.sub_mem h1 (scale64_mem (hwU (hVU ht)))
      simpa [F] using h2
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu', rfl⟩
      rw [hdiff]
      exact scale64_mem (w.sub_mem (hwU (hVU ht)) (hwU (hVU hu')))
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu', rfl⟩ p hp n hn'
      rw [hdiff, initial_scale t u p n hn']
      exact hs t (hUT (hVU ht)) u (hUT (hVU hu')) p hp (6-n) (Nat.sub_le _ _)
  · intro x hx
    rw [hcard] at hx
    exact hwJ hx
  · rintro _ ⟨t, ht, rfl⟩
    have hmem := hfS ⟨t,hVU ht⟩
    rw [heq ht] at hmem
    exact hmem

theorem initial {S : Set ℝ} (hf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hn : ¬ Win S)
    (ht : Test28 S) (idx : ℝ → Cardinal.{0})
    (hidx : ∀ k : Cardinal.{0}, k < 𝔠 → #({x : ℝ | idx x < k} : Set ℝ) ≤ k)
    (c : Cardinal.{0}) (hc : c < 𝔠) :
    ∃ (w : Submodule ℚ ℝ) (D : Set ℝ), Block S w 6 D ∧ Sized idx w D ∧ D ⊆ S ∧
      (#D).IsRegular ∧ c < #D := by
  exact initial_of_room hf hn (room_of_test hf hn ht) idx hidx c hc

end Scale31

open Set Cardinal E949Blocks
namespace Scale31

structure Setting (S : Set ℝ) where
  free : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S
  fail : ¬ Win S
  idx : ℝ → Cardinal.{0}
  small : ∀ x, idx x < 𝔠

variable {S D A P Q : Set ℝ} {n m : ℕ} {w : Submodule ℚ ℝ}
variable {g : Setting S} {F G : Set ℝ → Prop}

def Cond (S : Set ℝ) (p : ℕ) (t : ℝ) : Set ℝ :=
  {d | (p:ℝ)*(d+t) ∈ S}

lemma half_mem {x : ℝ} (h : x ∈ w) : x/2 ∈ w := by
  simpa [Rat.smul_def, div_eq_inv_mul] using w.smul_mem (1/2 : ℚ) h

lemma Block.restrict (h : Block S w n D) (hs : A ⊆ D) : Block S w n A where
  outside _ hd := h.outside _ (hs hd)
  diff _ hd _ he := h.diff _ (hs hd) _ (hs he)
  defects _ hd _ he := h.defects _ (hs hd) _ (hs he)

lemma Block.lower (h : Block S w n D) (hm : m ≤ n) : Block S w m D where
  outside := h.outside
  diff := h.diff
  defects d hd e he p hp j hj := h.defects d hd e he p hp j (hj.trans hm)

noncomputable def mid (x y : ℝ) : ℝ := (x+y)/2

lemma mid_inj (x : ℝ) : Function.Injective (mid x) := by
  intro a b he
  unfold mid at he
  linarith

lemma Block.star (h : Block S w (n+1) D) {a : ℝ} (ha : a ∈ D) (hs : A ⊆ D) :
    Block S w n (mid a '' A) := by
  constructor
  · rintro _ ⟨d, hd, rfl⟩ hm
    apply h.outside a ha
    have ht := w.add_mem hm (half_mem (h.diff a ha d (hs hd)))
    rwa [show mid a d + (a-d)/2 = a by unfold mid; ring] at ht
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
    rw [show mid a d - mid a e = (d-e)/2 by unfold mid; ring]
    exact half_mem (h.diff d (hs hd) e (hs he))
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ p hp j hj
    rw [show (p:ℝ)/2^j * (mid a d - mid a e) =
        (p:ℝ)/2^(j+1) * (d-e) by unfold mid; rw [pow_succ]; ring]
    exact h.defects d (hs hd) e (hs he) p hp (j+1) (Nat.succ_le_succ hj)

lemma Block.mid_mem (h : Block S w n D) {p : ℕ} (hp : Base p)
    {t : ℝ} (ht : t ∈ w) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (ca : a ∈ Cond S p t) (cb : b ∈ Cond S p t) : mid a b ∈ Cond S p t := by
  by_contra hh
  have hpos : 0 < p := by unfold Base at hp; omega
  have hu : (p:ℝ) * (a+t) ∈ w := by
    apply h.defects b hb a ha p hp 0 (Nat.zero_le _)
    refine ⟨ca, ?_, ?_⟩
    · rw [show (p:ℝ)*(a+t) + p/2^0*(b-a) = p*(b+t) by ring]
      exact cb
    · rw [show (p:ℝ)*(a+t) + p/2^0*(b-a)/2 = p*(mid a b+t) by unfold mid; ring]
      exact hh
  have hx := w.smul_mem (1/(p:ℚ)) hu
  rw [Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    show (1/(p:ℝ)) * ((p:ℝ)*(a+t)) = a+t by
      have : (p:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp] at hx
  exact h.outside a ha (by simpa using w.sub_mem hx ht)

lemma Sized.sub {idx : ℝ → Cardinal.{0}} (h : Sized idx w D) (hle : #A ≤ #D) :
    Sized idx w A := fun x hx => h x (hx.trans_le hle)

/-- Arbitrarily large members supported in blocks. We keep the lower
bound on the parameter set tied to the size of each particular block. -/
def Big (g : Setting S) (n : ℕ) (F : Set ℝ → Prop) : Prop :=
  ∀ k : Cardinal.{0}, k < 𝔠 → ∃ w D, Block S w n D ∧ Sized g.idx w D ∧ F D ∧ k < #D

def Full (g : Setting S) (n : ℕ) (P : Set ℝ) : Prop := Big g n (fun D => D ⊆ P)

def Keep (g : Setting S) (P : Set ℝ) : Prop :=
  ∃ c : Cardinal.{0}, c < 𝔠 ∧ ∀ (n : ℕ) w D, Block S w n D → Sized g.idx w D →
    c < #D → D ⊆ P → ∀ a ∈ D, ∀ b ∈ D, mid a b ∈ P

lemma Keep.cond (g : Setting S) {p : ℕ} (hp : Base p) (t : ℝ) :
    Keep g (Cond S p t) := by
  refine ⟨g.idx t, g.small t, ?_⟩
  intro n w D h hsz hlt hsub a ha b hb
  exact h.mid_mem hp (hsz t hlt) ha hb (hsub ha) (hsub hb)

lemma Keep.start (g : Setting S) : Keep g S := by
  simpa [Cond] using Keep.cond g (show Base 1 from Or.inl rfl) 0

lemma Keep.inter (h : Keep g P) (h' : Keep g Q) : Keep g (P ∩ Q) := by
  obtain ⟨c,hc,hp⟩ := h
  obtain ⟨d,hd,hq⟩ := h'
  refine ⟨max c d, max_lt hc hd, ?_⟩
  intro n w D b sz hl hs x hx y hy
  exact ⟨hp n w D b sz ((le_max_left _ _).trans_lt hl)
    (hs.trans inter_subset_left) x hx y hy,
    hq n w D b sz ((le_max_right _ _).trans_lt hl) (hs.trans inter_subset_right) x hx y hy⟩

lemma Big.lower (h : Big g n F) (hm : m ≤ n) : Big g m F := by
  intro k hk
  obtain ⟨w,D,b,sz,hF,hD⟩ := h k hk
  exact ⟨w,D,b.lower hm,sz,hF,hD⟩

lemma Full.lower (h : Full g n P) (hm : m ≤ n) : Full g m P := Big.lower h hm

lemma Full.card (h : Full g n P) : #P = 𝔠 := by
  apply ((mk_set_le P).trans_eq Cardinal.mk_real).eq_of_not_lt
  intro hp
  obtain ⟨_,D,_,_,hs,hl⟩ := h #P hp
  exact hl.not_ge (mk_le_mk_of_subset hs)

lemma Full.reg (h : Full g n P) (k : Cardinal.{0}) (hk : k < 𝔠) :
    ∃ w D, Block S w n D ∧ Sized g.idx w D ∧ D ⊆ P ∧ k < #D ∧ (#D).IsRegular := by
  obtain ⟨w,D,b,sz,hp,hl⟩ := h (max k ℵ₀) (max_lt hk aleph0_lt_continuum)
  obtain ⟨A,ha,eq⟩ := le_mk_iff_exists_subset.mp (Order.succ_le_of_lt hl)
  refine ⟨w,A,b.restrict ha,sz.sub (mk_le_mk_of_subset ha),ha.trans hp,?_,?_⟩
  · rw [eq]; exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  · rw [eq]; exact isRegular_succ (le_max_right _ _)

/-- Either we can take the positive test, or we can avoid it at all
midpoints. Only the first choice can cost a level. -/
lemma choose_test (h : Full g (n+1) P) (kp : Keep g Q) (sub : P ⊆ Q) (C : Set ℝ) :
    Full g n (Q ∩ C) ∨ Big g (n+1)
      (fun D => D ⊆ P ∧ ∀ a ∈ D, ∀ b ∈ D, mid a b ∉ C) := by
  classical
  by_cases hy : Full g n (Q ∩ C)
  · exact Or.inl hy
  right
  unfold Full Big at hy
  push Not at hy
  obtain ⟨r,hr,ban⟩ := hy
  obtain ⟨c,hc,hmid⟩ := kp
  intro k hk
  obtain ⟨w,D,b,sz,hp,hl,reg⟩ :=
    h.reg (max k (max r c)) (max_lt hk (max_lt hr hc))
  have hkD := (le_max_left _ _).trans_lt hl
  have hrc := (le_max_right _ _).trans_lt hl
  have hrD := (le_max_left _ _).trans_lt hrc
  have hcD := (le_max_right _ _).trans_lt hrc
  have hm := hmid _ w D b sz hcD (hp.trans sub)
  rcases Erdos949Selection.star_or_independent reg (fun a b => mid a b ∈ C)
      (by intro a b ha; simpa [mid,add_comm] using ha) with he | ⟨a,ha,he⟩ | ⟨A,hA,eq,no⟩
  · let Y := {a ∈ D | mid a a ∈ C}
    have sy : Y ⊆ D := fun _ hy => hy.1
    have yy : Y ⊆ Q ∩ C := by
      intro a ha
      exact ⟨sub (hp ha.1), by simpa [mid,show ∀ z : ℝ, (z+z)/2 = z by intro; ring] using ha.2⟩
    exact ((ban w Y ((b.lower (Nat.le_succ _)).restrict sy)
      (sz.sub (mk_le_mk_of_subset sy)) yy).not_gt (hrD.trans_eq he.symm)).elim
  · let Y := {d ∈ D | mid a d ∈ C}
    have sy : Y ⊆ D := fun _ hy => hy.1
    have eq : #(mid a '' Y) = #D := (mk_image_eq (mid_inj a)).trans he
    have yy : mid a '' Y ⊆ Q ∩ C := by
      rintro _ ⟨d,hd,rfl⟩
      exact ⟨hm a ha d hd.1, hd.2⟩
    exact ((ban w _ (b.star ha sy) (sz.sub eq.le) yy).not_gt (hrD.trans_eq eq.symm)).elim
  · exact ⟨w,A,b.restrict hA,sz.sub eq.le,⟨hA.trans hp,no⟩,hkD.trans_eq eq.symm⟩

lemma split_full (h : Full g n P) (C : Set ℝ) :
    Full g n (P ∩ C) ∨ Full g n (P \ C) := by
  by_contra! bad
  unfold Full Big at bad
  obtain ⟨h1,h2⟩ := bad
  push Not at h1 h2
  obtain ⟨a,ha,ba⟩ := h1
  obtain ⟨b,hb,bb⟩ := h2
  obtain ⟨w,D,bl,sz,hp,hl⟩ := h (a+b) (add_lt_of_lt aleph0_le_continuum ha hb)
  have hcard := mk_le_mk_of_subset (show D ⊆ (D ∩ C) ∪ (D \ C) by
    intro d hd; by_cases hit : d ∈ C
    · exact Or.inl ⟨hd,hit⟩
    · exact Or.inr ⟨hd,hit⟩)
  apply hl.not_ge
  refine hcard.trans ((mk_union_le _ _).trans (add_le_add ?_ ?_))
  · exact ba w _ (bl.restrict inter_subset_left) (sz.sub (mk_le_mk_of_subset inter_subset_left))
      (fun _ hd => ⟨hp hd.1,hd.2⟩)
  · exact bb w _ (bl.restrict sdiff_subset) (sz.sub (mk_le_mk_of_subset sdiff_subset))
      (fun _ hd => ⟨hp hd.1,hd.2⟩)

end Scale31

namespace Scale31
open Set Cardinal E949Blocks

/-- Select one additive shift valid on arbitrarily large blocks. A nonzero
shift is the image of a point of the original support. The family F need
not be hereditary, since the conclusion only keeps the support P. -/
theorem extract {S P : Set ℝ} {g : Setting S} {n : ℕ} {F : Set ℝ → Prop}
    (h : Big g n F) (f : ℝ → ℝ) (hi : Function.Injective f)
    (hsub : ∀ D, F D → D ⊆ P)
    (pairs : ∀ D, F D → ∀ x ∈ D, ∀ y ∈ D, f x + f y ∉ S) :
    ∃ t : ℝ, (t = 0 ∨ ∃ d ∈ P, t = f d) ∧ Full g n (P ∩ {d | f d + t ∈ S}) := by
  let G := fun A : Set ℝ => ∃ w D, Block S w n D ∧ Sized g.idx w D ∧ F D ∧ A ⊆ f '' D
  have her : ∀ A B, A ⊆ B → G B → G A := by
    rintro A B hab ⟨w, D, b, sz, hD, hs⟩
    exact ⟨w, D, b, sz, hD, hab.trans hs⟩
  have hp : ∀ A, G A → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
    rintro A ⟨_, D, _, _, hD, hs⟩ x hx y hy
    obtain ⟨d, hd, rfl⟩ := hs hx
    obtain ⟨e, he, rfl⟩ := hs hy
    exact pairs D hD d hd e he
  have large : ∀ k : Cardinal.{0}, k < 𝔠 → ∃ A, G A ∧ k < #A := by
    intro k hk
    obtain ⟨w, D, b, sz, hD, hl⟩ := h k hk
    exact ⟨f '' D, ⟨w, D, b, sz, hD, Subset.rfl⟩, by rwa [mk_image_eq hi]⟩
  obtain ⟨t, ht, hrow⟩ := family_row_origin g.fail G her hp large
  refine ⟨t, ?_, ?_⟩
  · rcases ht with h0 | ⟨A, ⟨_, D, _, _, hD, hs⟩, ha⟩
    · exact Or.inl h0
    · obtain ⟨d, hd, he⟩ := hs ha
      exact Or.inr ⟨d, hsub D hD hd, he.symm⟩
  · intro k hk
    obtain ⟨A, ⟨w, D, b, sz, hD, hs⟩, hl, ha⟩ := hrow k hk
    let T := {d ∈ D | f d ∈ A}
    have hT : T ⊆ D := fun _ hd => hd.1
    have hA : A ⊆ f '' T := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := hs hx
      exact ⟨d, ⟨hd, hx⟩, rfl⟩
    refine ⟨w, T, b.restrict hT, sz.sub (mk_le_mk_of_subset hT), ?_, ?_⟩
    · exact fun d hd => ⟨hsub D hD hd.1, ha (f d) hd.2⟩
    · exact hl.trans_le ((mk_le_mk_of_subset hA).trans_eq (mk_image_eq hi))

end Scale31

open Set Cardinal E949Blocks
namespace Scale31
variable {S P Q : Set ℝ} {g : Setting S} {n : ℕ} {F : Set ℝ → Prop}

lemma Full.mids (h : Full g n P) (kp : Keep g P) :
    Big g n (fun D => D ⊆ P ∧ ∀ a ∈ D, ∀ b ∈ D, mid a b ∈ P) := by
  obtain ⟨c,hc,hm⟩ := kp
  intro k hk
  obtain ⟨w,D,b,sz,hs,hl⟩ := h (max k c) (max_lt hk hc)
  exact ⟨w,D,b,sz,⟨hs,hm _ w D b sz ((le_max_right _ _).trans_lt hl) hs⟩,
    (le_max_left _ _).trans_lt hl⟩

lemma Full.mono (h : Full g n P) (hs : P ⊆ Q) : Full g n Q := by
  intro k hk
  obtain ⟨w,D,b,sz,hD,hl⟩ := h k hk
  exact ⟨w,D,b,sz,hD.trans hs,hl⟩

def First (g : Setting S) : Prop :=
  ∃ (q : ℕ) (x : ℝ) (P : Set ℝ), (q=2 ∨ q=3 ∨ q=5) ∧ x ∈ S ∧ Full g 4 P ∧
    Keep g P ∧ P ⊆ S ∧ Has S P q x

lemma first_of {q : ℕ} (hq : q=2 ∨ q=3 ∨ q=5) (kp : Keep g P) (hs : P ⊆ S)
    (hu : ∀ a ∈ P, (q:ℝ)*a ∉ S) (h : Big g 4 F) (sub : ∀ D, F D → D ⊆ P)
    (pairs : ∀ D, F D → ∀ a ∈ D, ∀ b ∈ D, (q:ℝ)*a + q*b ∉ S) : First g := by
  have hn : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  obtain ⟨t,ht,hl⟩ := extract h (fun a => (q:ℝ)*a)
    (fun _ _ he => mul_left_cancel₀ hn he) sub pairs
  rcases ht with rfl | ⟨x,hx,rfl⟩
  · have he : P ∩ {a : ℝ | (q:ℝ)*a + 0 ∈ S} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      exact hu a ha.1 (by simpa using ha.2)
    have hc := hl.card
    have hlt : (ℵ₀ : Cardinal.{0}) < 𝔠 := aleph0_lt_continuum
    rw [← hc, he] at hlt
    simp at hlt
  · have hb : Base q := by unfold Base; omega
    refine ⟨q,x,P ∩ Cond S q x,hq,hs hx,hl.mono ?_,kp.inter (Keep.cond g hb x),
      inter_subset_left.trans hs,fun _ hd => hd.2⟩
    intro a ha
    refine ⟨ha.1,?_⟩
    change (q:ℝ)*(a+x) ∈ S
    rw [mul_add]
    exact ha.2

lemma at_zero {p : ℕ} {a : ℝ} (ha : a ∈ Cond S p 0) : (p:ℝ)*a ∈ S := by
  simpa [Cond] using ha

lemma choose_q (h : Full g 6 S) : First g := by
  have ks := Keep.start g
  rcases choose_test h ks Subset.rfl (Cond S 4 0) with h4 | no
  · have k4 := ks.inter (Keep.cond g (show Base 4 by unfold Base; omega) 0)
    rcases choose_test h4 k4 Subset.rfl (Cond S 6 0) with h6 | no
    · have k6 := k4.inter (Keep.cond g (show Base 6 by unfold Base; omega) 0)
      refine first_of (q:=5) (by decide) k6 (fun _ hd => hd.1.1) ?_
        (h6.mids k6) (fun _ hd => hd.1) ?_
      · intro d hd
        have hu := g.free d hd.1.1 _ (at_zero hd.1.2)
        rwa [show (↑(5:ℕ):ℝ)*d = d + (↑(4:ℕ):ℝ)*d by norm_num; ring]
      · intro D hd a ha b hb
        have hm := hd.2 a ha b hb
        have hu := g.free _ (at_zero hm.1.2) _ (at_zero hm.2)
        rwa [show (↑(5:ℕ):ℝ)*a + (↑(5:ℕ):ℝ)*b = (↑(4:ℕ):ℝ)*mid a b +
          (↑(6:ℕ):ℝ)*mid a b by unfold mid; norm_num; ring]
    · refine first_of (q:=3) (by decide) k4 inter_subset_left ?_
        (no.lower (show 4 ≤ 5 by decide)) (fun _ hd => hd.1) ?_
      · intro d hd h3
        apply g.free d hd.1 _ h3
        rw [show d + (↑(3:ℕ):ℝ)*d = (↑(4:ℕ):ℝ)*d by norm_num; ring]
        exact at_zero hd.2
      · intro D hd a ha b hb hab
        apply hd.2 a ha b hb
        change (↑(6:ℕ):ℝ)*(mid a b+0) ∈ S
        rw [show (↑(6:ℕ):ℝ)*(mid a b+0) = (↑(3:ℕ):ℝ)*a + (↑(3:ℕ):ℝ)*b by unfold mid; norm_num; ring]
        exact hab
  · refine first_of (q:=2) (by decide) ks Subset.rfl ?_
      (no.lower (show 4 ≤ 6 by decide)) (fun _ hd => hd.1) ?_
    · intro d hd
      rw [show (↑(2:ℕ):ℝ)*d = d+d by norm_num; ring]
      exact g.free d hd d hd
    · intro D hd a ha b hb hab
      apply hd.2 a ha b hb
      change (↑(4:ℕ):ℝ)*(mid a b+0) ∈ S
      rw [show (↑(4:ℕ):ℝ)*(mid a b+0) = (↑(2:ℕ):ℝ)*a + (↑(2:ℕ):ℝ)*b by unfold mid; norm_num; ring]
      exact hab

lemma get8 (h : Big g 3 F) (sub : ∀ D, F D → D ⊆ P) (z : ℝ)
    (pairs : ∀ D, F D → ∀ a ∈ D, ∀ b ∈ D, 16*mid a b + 2*z ∉ S) :
    ∃ v : ℝ, Full g 3 (P ∩ Cond S 8 v) := by
  obtain ⟨t,_,hl⟩ := extract h (fun d => 8*d+z)
    (by intro a b he; linarith) sub (by
      intro D hd a ha b hb
      rw [show 8*a+z+(8*b+z) = 16*mid a b + 2*z by unfold mid; ring]
      exact pairs D hd a ha b hb)
  refine ⟨(z+t)/8,hl.mono ?_⟩
  intro a ha
  refine ⟨ha.1,?_⟩
  change (↑(8:ℕ):ℝ)*(a+(z+t)/8) ∈ S
  rw [show (↑(8:ℕ):ℝ)*(a+(z+t)/8) = 8*a+z+t by norm_num; ring]
  exact ha.2

lemma reach (h : Full g 6 S) :
    ∃ (q : ℕ) (x v : ℝ) (P : Set ℝ), (q=2 ∨ q=3 ∨ q=5) ∧ x ∈ S ∧ Full g 3 P ∧
      Keep g P ∧ Has S P 1 0 ∧ Has S P q x ∧ Has S P 8 v := by
  obtain ⟨q,x,P,hq,hx,hp,kp,hs,hqx⟩ := choose_q h
  have hv : ∃ v : ℝ, Full g 3 (P ∩ Cond S 8 v) := by
    rcases choose_test hp kp Subset.rfl (Cond S 16 0) with yes | no
    · have k := kp.inter (Keep.cond g (show Base 16 by unfold Base; omega) 0)
      refine get8 (yes.mids k) (fun _ hd => hd.1.trans inter_subset_left) (x/2) ?_
      intro D hd a ha b hb
      have hu := g.free _ (at_zero (hd.2 a ha b hb).2) _ hx
      rw [show 2*(x/2) = x by ring]
      simpa using hu
    · refine get8 (no.lower (show 3 ≤ 4 by decide)) (fun _ hd => hd.1) 0 ?_
      intro D hd a ha b hb
      simpa [Cond] using hd.2 a ha b hb
  obtain ⟨v,hv⟩ := hv
  refine ⟨q,x,v,_,hq,hx,hv,kp.inter (Keep.cond g (show Base 8 by unfold Base; omega) v),
    fun d hd => ?_,fun d hd => hqx d hd.1,fun _ hd => hd.2⟩
  simpa using hs hd.1

end Scale31

open Set Cardinal E949Blocks
namespace Scale31

/-- Propagate two offsets to their midpoint. Passing to twice the scale
costs one level of the block. The original scale costs none. -/
theorem rule {S P : Set ℝ} {g : Setting S} {n p k j : ℕ} {a b : ℝ}
    (h : Full g (n+1) P) (kp : Keep g P)
    (ha : Has S P p a) (hb : Has S P k b) (hp : p = 2^j) (hk : k ≤ 2^j) :
    Full g (n+1) (P ∩ Cond S p ((a+b)/2)) ∨
    Full g n (P ∩ Cond S (2*p) ((a+b)/2)) := by
  rcases split_full h (Cond S p ((a+b)/2)) with hpos | hneg
  · exact Or.inl hpos
  right
  rcases choose_test hneg kp sdiff_subset (Cond S (2*p) ((a+b)/2)) with hdbl | hbad
  · exact hdbl
  exfalso
  let f : ℝ → ℝ := fun d => (p:ℝ) * (d+(a+b)/2)
  let l : ℝ := (p:ℝ) * (a-b)/2
  obtain ⟨c,hc,bd⟩ := fine g.free g.fail j k hk l
  obtain ⟨_,D,_,_,⟨hs,havoid⟩,hsize⟩ := hbad c hc
  have pp : (p:ℝ) = 2^j := by exact_mod_cast hp
  have pn : (p:ℝ) ≠ 0 := by rw [pp]; positivity
  have hinj : Function.Injective f := by
    intro d e he
    exact add_right_cancel (mul_left_cancel₀ pn he)
  have good : Good S (f '' D) := by
    constructor
    · rintro _ ⟨d,hd,rfl⟩
      exact (hs hd).2
    · rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he,rfl⟩
      rw [show f d + f e = ((2*p:ℕ):ℝ) * (mid d e + (a+b)/2) by
        unfold f mid; push_cast; ring]
      exact havoid d hd e he
  have sub : f '' D ⊆ B S ((k:ℝ)/2^j) l := by
    rintro _ ⟨d,hd,rfl⟩
    have hfd : f d ∈ f '' D := mem_image_of_mem f hd
    refine ⟨good.1 hfd, good.2 _ hfd _ hfd, ?_, ?_⟩
    · rw [show f d + l = (p:ℝ) * (d+a) by unfold f l; ring]
      exact ha d (hs hd).1
    · rw [show f d - l = (p:ℝ) * (d+b) by unfold f l; ring, ← pp,
          ← mul_assoc, div_mul_cancel₀ _ pn]
      exact hb d (hs hd).1
  have hle := bd _ sub good
  rw [mk_image_eq hinj] at hle
  exact hsize.not_ge hle

end Scale31

open Set Cardinal E949Blocks
namespace Scale31

variable {S P Q R : Set ℝ} {g : Setting S} {p q n j : ℕ} {x v a : ℝ}

lemma Has.sub (ha : Has S P p a) (hs : Q ⊆ P) : Has S Q p a :=
  fun d hd => ha d (hs hd)

structure State (g : Setting S) (q : ℕ) (x v : ℝ) (n : ℕ) (P : Set ℝ) : Prop where
  full : Full g n P
  keep : Keep g P
  one : Has S P 1 0
  qx : Has S P q x
  eight : Has S P 8 v

lemma State.add (st : State g q x v n P) {m : ℕ} (hp : Base p)
    (h : Full g m (P ∩ Cond S p a)) : State g q x v m (P ∩ Cond S p a) :=
  ⟨h,st.keep.inter (Keep.cond g hp a),st.one.sub inter_subset_left,
    st.qx.sub inter_subset_left,st.eight.sub inter_subset_left⟩

lemma Has.last : Has S (P ∩ Cond S p a) p a := fun _ hd => hd.2

/-- A pair of tests can spend two levels only on a contradictory branch. -/
lemma twice (st : State g q x v (n+2) P) (hx : x ∈ S) (hq : q ≤ 5)
    (ha : Has S P p a) (hp : p = 2^(j+1)) (hl : 5 ≤ p)
    (bp : Base p) (bd : Base (2*p)) :
    ∃ Q ⊆ P, State g q x v (n+1) Q ∧
      ((Has S Q p (a/2) ∧ Has S Q (2*p) ((a+x)/2)) ∨
       (Has S Q (2*p) (a/2) ∧ Has S Q p ((a+x)/2))) := by
  have h1 : 1 ≤ 2^(j+1) := by omega
  have h2 : q ≤ 2^(j+1) := by omega
  have he : (p:ℝ)*((a+x)/2-a/2) = 2^j*x := by
    rw [hp]; push_cast; rw [pow_succ]; ring
  have he' : ((2*p:ℕ):ℝ)*((a+x)/2-a/2) = 2^(j+1)*x := by
    rw [hp]; push_cast; ring
  have h := rule st.full st.keep ha st.one hp h1
  rw [add_zero] at h
  rcases h with h | h
  · have st' := st.add bp h
    rcases rule h st'.keep (ha.sub inter_subset_left) st'.qx hp h2 with same | diff
    · exact (apart g.free g.fail same.card hx (by omega : 0 < p)
        (Has.last.sub inter_subset_left) Has.last j he).elim
    · exact ⟨_, inter_subset_left.trans inter_subset_left, st'.add bd diff,
        Or.inl ⟨Has.last.sub inter_subset_left,Has.last⟩⟩
  · have st' := st.add bd h
    rcases rule h st'.keep (ha.sub inter_subset_left) st'.qx hp h2 with diff | same
    · exact ⟨_, inter_subset_left.trans inter_subset_left, st'.add bp diff,
        Or.inr ⟨Has.last.sub inter_subset_left,Has.last⟩⟩
    · exact (apart g.free g.fail same.card hx (by omega : 0 < 2*p)
        (Has.last.sub inter_subset_left) Has.last (j+1) he').elim

lemma secondary (st : State g q x v 2 P) (hx : x ∈ S) (hq : q ≤ 5)
    (ha : Has S P 16 a) :
    ∃ Q ⊆ P, State g q x v 1 Q ∧
      (Has S Q 16 (a/2) ∨ Has S Q 16 ((a+x)/2)) := by
  obtain ⟨Q,s,t,h⟩ := twice (n:=0) (j:=3) st hx hq ha rfl (by decide)
    (by unfold Base; omega) (by unfold Base; omega)
  exact ⟨Q,s,t,h.imp And.left And.right⟩

lemma deny16 {y z : ℝ} (hc : #Q = 𝔠) (hx : x ∈ S) (hy : Has S Q 16 y)
    (hz : Has S P 16 (z/2) ∨ Has S P 16 ((z+x)/2)) (hs : Q ⊆ P)
    (he : y = z/2 + x/4) (g : Setting S) : False := by
  rcases hz with h | h
  · exact apart g.free g.fail hc hx (by decide) (h.sub hs) hy 2
      (by rw [he]; norm_num; ring)
  · exact apart g.free g.fail hc hx (by decide) hy (h.sub hs) 2
      (by rw [he]; norm_num; ring)

lemma finish (st : State g q x v 3 P) (hx : x ∈ S) (hq : q ≤ 5) : False := by
  obtain ⟨A,_,s,h⟩ := twice (n:=1) (j:=2) st hx hq st.eight rfl (by decide)
    (by unfold Base; omega) (by unfold Base; omega)
  rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · obtain ⟨T,ht,t,hz⟩ := secondary s hx hq hb
    rcases rule (n:=0) (j:=3) t.full t.keep (ha.sub ht) t.qx rfl (by omega) with hy | hy
    · apply final8 g.free g.fail hy.card hx v (t.eight.sub inter_subset_left)
        ((ha.sub ht).sub inter_subset_left)
      rw [show (v+2*x)/4 = (v/2+x)/2 by ring]
      exact Has.last
    · exact deny16 hy.card hx Has.last hz inter_subset_left (by ring) g
  · obtain ⟨T,ht,t,hz⟩ := secondary s hx hq hb
    rcases rule (n:=0) (j:=3) t.full t.keep (ha.sub ht) t.one rfl (by decide) with hy | hy
    · apply final8b g.free g.fail hy.card hx v (t.eight.sub inter_subset_left)
        ((ha.sub ht).sub inter_subset_left)
      rw [show (v+x)/4 = ((v+x)/2+0)/2 by ring]
      exact Has.last
    · exact deny16 hy.card hx Has.last hz inter_subset_left (by ring) g

end Scale31

open Set Cardinal E949Blocks
namespace Scale31
variable {S : Set ℝ}

theorem win_of_room28 (hf : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) (ht : Room28 S) :
    Win S := by
  by_contra hn
  obtain ⟨idx,small,cuts⟩ := exists_idx
  let g : Setting S := ⟨hf,hn,idx,small⟩
  have h : Full g 6 S := by
    intro c hc
    obtain ⟨w,D,b,sz,hs,_,hl⟩ := initial_of_room hf hn ht idx cuts c hc
    exact ⟨w,D,b,sz,hs,hl⟩
  obtain ⟨q,x,v,P,hq,hx,hp,kp,h1,hqx,hv⟩ := reach h
  exact finish (g:=g) ⟨hp,kp,h1,hqx,hv⟩ hx (by omega)

theorem win_of_test28 (hf : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) (ht : Test28 S) :
    Win S := by
  by_contra hn
  exact hn (win_of_room28 hf (room_of_test hf hn ht))


end Scale31

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R3_H3_R1.H1 := by
  intro S hf ht
  exact Scale31.win_of_test28 hf ht
