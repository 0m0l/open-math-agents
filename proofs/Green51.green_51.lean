import FormalConjectures.GreensOpenProblems.«51»
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.FieldTheory.Finite.GaloisField

/-!
An exact binomial-sum formula. For each positive dimensional threshold, form the sets of
forbidden sums that meet every affine flat at or above that threshold. For each such set D,
use inclusion-exclusion over the pairs with sum in D: a collection E of forbidden pairs
forces all its endpoints into a candidate set, so the number of completions is a binomial
coefficient. The resulting obstruction count is zero exactly at the guaranteed thresholds.
Only the binomial arguments depend on the requested cardinality; no candidate dense sets
or their sumsets are needed to evaluate the formula.
-/

namespace OMA

open Finset
open scoped Pointwise

abbrev V (n : ℕ) := 𝔽₂ n

def endpoints {G : Type} [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image Prod.fst ∪ E.image Prod.snd

def edges {G : Type} [DecidableEq G] [Fintype G] [Add G] (D : Finset G) : Finset (G × G) :=
  univ.filter fun e => e.1 + e.2 ∈ D

def edgeCount {G : Type} [DecidableEq G] [Fintype G] [Add G] (D : Finset G) (m : ℕ) : ℤ :=
  ∑ E ∈ (edges D).powerset, (-1 : ℤ) ^ E.card *
    (if (endpoints E).card ≤ m then
      ((Fintype.card G - (endpoints E).card).choose (m - (endpoints E).card) : ℤ) else 0)

def flats (n k : ℕ) : Finset (Finset (V n)) :=
  (univ : Finset (V n)).powerset.filter fun S => 2 ^ k ≤ S.card ∧
    ∀ c ∈ (univ : Finset (ZMod 2)), ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, c • (x - y) + z ∈ S

def blockers (n k : ℕ) : Finset (Finset (V n)) :=
  (univ : Finset (V n)).powerset.filter fun D => ∀ S ∈ flats n k, ¬ Disjoint D S

def obstructions (n k m : ℕ) : ℕ :=
  ∑ D ∈ blockers n k, (edgeCount D m).toNat

lemma endpoints_subset {G : Type} [DecidableEq G] (E : Finset (G × G)) (A : Finset G) :
    endpoints E ⊆ A ↔ ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A := by
  constructor
  · intro h e he
    exact ⟨h (mem_union_left _ (mem_image_of_mem Prod.fst he)),
      h (mem_union_right _ (mem_image_of_mem Prod.snd he))⟩
  · intro h a ha
    rcases mem_union.mp ha with h₁ | h₂
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h₁
      exact (h e he).1
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h₂
      exact (h e he).2

lemma edgeCount_eq {G : Type} [DecidableEq G] [Fintype G] [Add G] (D : Finset G) (m : ℕ) :
    edgeCount D m = (((univ : Finset G).powersetCard m).filter
      (fun A => Disjoint D (A + A))).card := by
  let F (e : G × G) : Finset (Finset G) := univ.filter fun A => e.1 ∈ A ∧ e.2 ∈ A
  let w (A : Finset G) : ℤ := if A.card = m then 1 else 0
  have hw (S : Finset (Finset G)) : (∑ A ∈ S, w A) = ((S.filter fun A => A.card = m).card : ℤ) := by
    simp [w]
  have hi (E : Finset (G × G)) : ((E.inf F).filter fun A => A.card = m) =
      ((univ : Finset G).powersetCard m).filter (fun A => endpoints E ⊆ A) := by
    ext A
    simp [F, Finset.mem_inf, endpoints_subset, and_comm]
  have hc : ((edges D |>.inf fun e => (F e)ᶜ).filter fun A => A.card = m) =
      ((univ : Finset G).powersetCard m).filter (fun A => Disjoint D (A + A)) := by
    ext A
    simp only [mem_filter, Finset.mem_inf, mem_compl, F, mem_univ, true_and, edges,
      mem_powersetCard, subset_univ, Finset.disjoint_left, Finset.mem_add]
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨hm, ?_⟩
      rintro _ hD ⟨a, ha, b, hb, rfl⟩
      exact h (a, b) hD ⟨ha, hb⟩
    · rintro ⟨hm, h⟩
      refine ⟨?_, hm⟩
      rintro ⟨a, b⟩ he ⟨ha, hb⟩
      exact h he ⟨a, ha, b, hb, rfl⟩
  have H := Finset.inclusion_exclusion_sum_inf_compl (edges D) F w
  rw [hw, hc] at H
  unfold edgeCount
  rw [H]
  apply sum_congr rfl
  intro E _
  rw [hw, hi, smul_eq_mul]
  by_cases hb : (endpoints E).card ≤ m
  · rw [if_pos hb, card_filter_powersetCard_subset _ _ _ (subset_univ _) hb, card_univ]
  · rw [if_neg hb]
    have h0 : ((univ : Finset G).powersetCard m).filter (fun A => endpoints E ⊆ A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨hA, hsub⟩ := mem_filter.mp hA
      exact hb ((card_le_card hsub).trans_eq (mem_powersetCard.mp hA).2)
    simp [h0]

lemma affine_card {n : ℕ} {S : Finset (V n)} {T : AffineSubspace (ZMod 2) (V n)}
    (hST : ∀ x, x ∈ S ↔ x ∈ T) {p : V n} (hp : p ∈ S) :
    S.card = 2 ^ Module.finrank (ZMod 2) T.direction := by
  let e : ↥S ≃ ↥T.direction :=
    { toFun := fun x => ⟨(x : V n) - p, T.vsub_mem_direction ((hST _).mp x.2) ((hST _).mp hp)⟩
      invFun := fun v => ⟨(v : V n) + p, (hST _).mpr (T.vadd_mem_of_mem_direction v.2 ((hST _).mp hp))⟩
      left_inv := by intro x; apply Subtype.ext; exact sub_add_cancel _ _
      right_inv := by intro x; apply Subtype.ext; exact add_sub_cancel_right _ _ }
  calc
    S.card = Nat.card (↥S) := by simp [Nat.card_eq_fintype_card]
    _ = Nat.card (↥T.direction) := Nat.card_congr e
    _ = 2 ^ Module.finrank (ZMod 2) T.direction := (FiniteField.pow_finrank_eq_natCard 2 _).symm

lemma flat_in_iff {n k : ℕ} (hk : 0 < k) (B : Finset (V n)) :
    k ≤ maxCosetDim (ZMod 2) (V n) (B : Set (V n)) ↔ ∃ S ∈ flats n k, S ⊆ B := by
  classical
  let C : Set ℕ := { Module.finrank (ZMod 2) T.direction |
    (T : AffineSubspace (ZMod 2) (V n)) (_h : (T : Set (V n)) ⊆ (B : Set (V n))) }
  have hn : C.Nonempty := ⟨0, ⊥, by simp⟩
  have hb : BddAbove C := ⟨Module.finrank (ZMod 2) (V n), by
    rintro _ ⟨T, _, rfl⟩
    exact Submodule.finrank_le T.direction⟩
  change k ≤ sSup C ↔ _
  constructor
  · intro h
    obtain ⟨T, hTB, ht⟩ := Nat.sSup_mem hn hb
    have hkT : k ≤ Module.finrank (ZMod 2) T.direction := by
      first | exact ht ▸ h | exact ht.symm ▸ h
    have hne : (T : Set (V n)).Nonempty := by
      by_contra h0
      have ht0 : T = ⊥ := (AffineSubspace.coe_eq_bot_iff T).mp (Set.not_nonempty_iff_eq_empty.mp h0)
      rw [ht0, AffineSubspace.direction_bot, finrank_bot] at hkT
      omega
    obtain ⟨S, hST⟩ := (Set.toFinite (T : Set (V n))).exists_finset
    obtain ⟨p, hp⟩ := hne
    refine ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [affine_card hST ((hST p).mpr hp)]
        exact Nat.pow_le_pow_right (by decide) hkT
      · intro c _ x hx y hy z hz
        exact (hST _).mpr (T.smul_vsub_vadd_mem c ((hST _).mp hx) ((hST _).mp hy) ((hST _).mp hz))
    · exact fun x hx => hTB ((hST _).mp hx)
  · rintro ⟨S, hS, hSB⟩
    obtain ⟨hs, hc⟩ := (mem_filter.mp hS).2
    let T : AffineSubspace (ZMod 2) (V n) :=
      { carrier := (S : Set (V n))
        smul_vsub_vadd_mem' := by
          intro c x y z hx hy hz
          exact hc c (mem_univ _) x hx y hy z hz }
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hs)
    have hf := affine_card (T := T) (fun _ => Iff.rfl) hp
    have hkT : k ≤ Module.finrank (ZMod 2) T.direction := by
      rw [hf] at hs
      exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hs
    exact hkT.trans (le_csSup hb ⟨T, hSB, rfl⟩)

lemma obstructions_eq_zero {n k m : ℕ} (hk : 0 < k) :
    obstructions n k m = 0 ↔ ∀ A : Finset (V n), A.card = m →
      k ≤ maxCosetDim (ZMod 2) (V n) ((A + A : Finset (V n)) : Set (V n)) := by
  unfold obstructions
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [edgeCount_eq, Int.toNat_natCast]
  constructor
  · intro h A hm
    rw [flat_in_iff hk]
    by_contra hn
    let D : Finset (V n) := (A + A)ᶜ
    have hD : D ∈ blockers n k := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
      intro S hS hd
      apply hn
      refine ⟨S, hS, fun x hx => ?_⟩
      by_contra hnx
      exact (disjoint_left.mp hd) (mem_compl.mpr hnx) hx
    have h0 := h D hD
    have hA : A ∈ ((univ : Finset (V n)).powersetCard m).filter
        (fun A' => Disjoint D (A' + A')) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hm⟩, disjoint_left.mpr ?_⟩
      intro x hx hy
      exact (mem_compl.mp hx) hy
    exact (Finset.card_pos.mpr ⟨A, hA⟩).ne' h0
  · intro h D hD
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨ha, hd⟩ := mem_filter.mp hA
    obtain ⟨S, hS, hSA⟩ := (flat_in_iff hk _).mp (h A (mem_powersetCard.mp ha).2)
    exact (mem_filter.mp hD).2 S hS (Disjoint.mono_right hSA hd)

lemma dens_iff {n : ℕ} (α : ℝ) (A : Finset (V n)) :
    α ≤ (A.dens : ℝ) ↔ ⌈α * (Fintype.card (V n) : ℝ)⌉₊ ≤ A.card := by
  have hp : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Nat.ceil_le, dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast, le_div_iff₀ hp]

lemma dimension_bound {n : ℕ} (B : Set (V n)) : maxCosetDim (ZMod 2) (V n) B ≤ n := by
  apply (maxCosetDim_mono (ZMod 2) (V n) (Set.subset_univ _)).trans
  rw [maxCosetDim_univ]
  simp [V]

end OMA

noncomputable def OMA.answer : ℕ → ℝ → ℕ := fun n α =>
  let N := Fintype.card (OMA.V n)
  let m := ⌈α * (N : ℝ)⌉₊
  if N < m then 0 else ((Finset.range n).filter fun i => OMA.obstructions n (i + 1) m = 0).card

namespace OMA

open Finset
open scoped Pointwise

theorem finish : answer = Green51.guaranteedMaxCosetDim := by
  funext n α
  let N := Fintype.card (V n)
  let m := ⌈α * (N : ℝ)⌉₊
  let R : Set ℕ := { maxCosetDim (ZMod 2) (V n) ↑(A + A) |
    (A : Finset (V n)) (_h : α ≤ (A.dens : ℝ)) }
  have hdens (A : Finset (V n)) : α ≤ (A.dens : ℝ) ↔ m ≤ A.card := dens_iff α A
  change (if N < m then 0 else ((range n).filter fun i => obstructions n (i + 1) m = 0).card) = sInf R
  split_ifs with hlarge
  · have hR : R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨A, ha, _⟩
      exact (not_le_of_gt hlarge) ((hdens A).mp ha |>.trans (card_le_univ A))
    rw [hR, Nat.sInf_empty]
  · have hR : R.Nonempty := ⟨_, univ, (hdens univ).mpr (by simpa [N] using le_of_not_gt hlarge), rfl⟩
    obtain ⟨A₀, hA₀, he₀⟩ := Nat.sInf_mem hR
    have hv : sInf R ≤ n := by
      have hh := dimension_bound (n := n) ((A₀ + A₀ : Finset (V n)) : Set (V n))
      omega
    have hiff (k : ℕ) : k ≤ sInf R ↔ ∀ A : Finset (V n), A.card = m →
        k ≤ maxCosetDim (ZMod 2) (V n) ((A + A : Finset (V n)) : Set (V n)) := by
      constructor
      · intro hk A hm
        exact hk.trans (Nat.sInf_le (s := R) ⟨A, (hdens A).mpr (hm.ge), rfl⟩)
      · intro h
        obtain ⟨A, hA, hm⟩ := le_card_iff_exists_subset_card.mp ((hdens A₀).mp hA₀)
        have hle := (h A hm).trans (maxCosetDim_mono (ZMod 2) (V n) (A := ↑(A + A))
          (B := ↑(A₀ + A₀)) (by
            intro x hx
            exact add_subset_add hA hA hx))
        omega
    have hc : (range n).filter (fun i => obstructions n (i + 1) m = 0) = range (sInf R) := by
      ext i
      rw [mem_filter, mem_range, mem_range, obstructions_eq_zero (Nat.succ_pos i), ← hiff]
      omega
    rw [hc, card_range]

end OMA

theorem OMA.solution : Green51.green_51.answer = OMA.answer → type_of% @Green51.green_51 := by
  intro h
  rw [h]
  exact OMA.finish