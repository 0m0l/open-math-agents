import OMAStatements.S_mo_400854
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MO400854

open OMA.S_mo_400854

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Section 1: Extended Binary Golay Code `golayCode` -/

/-- Bitmask representation of the 12 rows of `golayGenerator`. -/
def golayRowMask (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 0xffe001
  | 1 => 0x477002
  | 2 => 0x8ed004
  | 3 => 0x1db008
  | 4 => 0x3b5010
  | 5 => 0x769020
  | 6 => 0xed1040
  | 7 => 0xda3080
  | 8 => 0xb47100
  | 9 => 0x68f200
  | 10 => 0xd1d400
  | _ => 0xa3b800

/-- Encode a 12-bit integer `u` into a 24-bit Golay codeword bitmask. -/
def encodeMask (u : ℕ) : ℕ :=
  (List.finRange 12).foldl
    (fun acc i => if (u >>> i.val) &&& 1 = 1 then acc ^^^ golayRowMask i else acc) 0

/-- Popcount of the low 24 bits of `x`. -/
def pop24 (x : ℕ) : ℕ :=
  (List.finRange 24).foldl (fun acc j => acc + ((x >>> j.val) &&& 1)) 0

/-- Convert a 24-bit mask to a vector in `Fin 24 → ZMod 2`. -/
def maskToVec (x : ℕ) : Fin 24 → ZMod 2 :=
  fun j => if (x >>> j.val) &&& 1 = 1 then 1 else 0

/-- Convert `u : ℕ` to a vector in `Fin 12 → ZMod 2`. -/
def natToVec12 (u : ℕ) : Fin 12 → ZMod 2 :=
  fun i => if (u >>> i.val) &&& 1 = 1 then 1 else 0

/-- Weight of a binary vector in `Fin 24 → ZMod 2`. -/
def wt (c : Fin 24 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j : Fin 24 => c j ≠ 0).card

/-- Encode `u : Fin 12 → ZMod 2` via `golayGenerator`. -/
def golayEncode (u : Fin 12 → ZMod 2) : Fin 24 → ZMod 2 :=
  fun j => ∑ i : Fin 12, u i * golayGenerator i j

private lemma golayRowMask_bit_val :
    ∀ i : Fin 12, ∀ j : Fin 24,
      (if (golayRowMask i >>> j.val) &&& 1 = 1 then (1 : ℕ) else 0) = (golayGenerator i j).val := by
  decide +kernel

private lemma golayRowMask_bit (i : Fin 12) (j : Fin 24) :
    maskToVec (golayRowMask i) j = golayGenerator i j := by
  apply ZMod.val_injective
  have h := golayRowMask_bit_val i j
  simp only [maskToVec]
  by_cases h1 : (golayRowMask i >>> j.val) &&& 1 = 1
  · simp only [h1, ↓reduceIte] at h ⊢; exact h
  · simp only [h1, ↓reduceIte] at h ⊢; exact h

private lemma golay_rows_orth :
    ∀ i k : Fin 12, ∑ j : Fin 24, golayGenerator i j * golayGenerator k j = 0 := by
  decide +kernel

private lemma golay_left_id :
    ∀ i : Fin 12, ∀ j : Fin 12,
      golayGenerator i ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
  decide +kernel

private lemma golay_all_ones_enc : encodeMask 4095 = 0xffffff := by
  decide +kernel

private lemma golay_octad0_enc : pop24 (encodeMask 3) = 8 := by
  decide +kernel

private lemma golay_rows_octad :
    ∀ i : Fin 12, i.val ≠ 0 → pop24 (golayRowMask i) = 8 := by
  decide +kernel

private def countWeightN (n w : ℕ) : ℕ :=
  (List.range n).foldl (fun acc u => if pop24 (encodeMask u) = w then acc + 1 else acc) 0

private lemma countWeightN_values :
    countWeightN 4096 0 = 1 ∧ countWeightN 4096 8 = 759 ∧ countWeightN 4096 12 = 2576 ∧
    countWeightN 4096 16 = 759 ∧ countWeightN 4096 24 = 1 := by
  decide +kernel

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma maskToVec_xor (a b : ℕ) (j : Fin 24) :
    maskToVec (a ^^^ b) j = maskToVec a j + maskToVec b j := by
  simp only [maskToVec, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  have ha : (a >>> j.val) &&& 1 = 0 ∨ (a >>> j.val) &&& 1 = 1 := by
    have := Nat.and_one_is_mod (a >>> j.val); omega
  have hb : (b >>> j.val) &&& 1 = 0 ∨ (b >>> j.val) &&& 1 = 1 := by
    have := Nat.and_one_is_mod (b >>> j.val); omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]; decide

private lemma maskToVec_zero (j : Fin 24) : maskToVec 0 j = 0 := by
  simp [maskToVec]

private lemma maskToVec_encodeMask (u : ℕ) (j : Fin 24) :
    maskToVec (encodeMask u) j = golayEncode (natToVec12 u) j := by
  have hfold : ∀ (l : List (Fin 12)) (acc : ℕ),
      maskToVec (l.foldl
        (fun a i => if (u >>> i.val) &&& 1 = 1 then a ^^^ golayRowMask i else a) acc) j =
      maskToVec acc j + (l.map (fun i => natToVec12 u i * golayGenerator i j)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      by_cases h : (u >>> i.val) &&& 1 = 1
      · simp only [h, ↓reduceIte, natToVec12, one_mul, maskToVec_xor, golayRowMask_bit]
        ring
      · simp only [h, ↓reduceIte, natToVec12, zero_mul, zero_add]
  have h0 := hfold (List.finRange 12) 0
  rw [maskToVec_zero, zero_add] at h0
  rw [encodeMask, h0, golayEncode]
  simpa [Finset.sum_toList] using
    (Fin.sum_univ_def (fun i : Fin 12 => natToVec12 u i * golayGenerator i j)).symm

private lemma testBit_eq_decide_mod (x n : ℕ) :
    x.testBit n = decide ((x >>> n) % 2 = 1) := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have : (x >>> n) % 2 = 0 ∨ (x >>> n) % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

private lemma natToVec12_injOn :
    Set.InjOn natToVec12 (Finset.range 4096 : Set ℕ) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 12
  · have h1 := congr_fun h ⟨n, hn⟩
    simp only [natToVec12, Nat.and_one_is_mod] at h1
    rw [testBit_eq_decide_mod, testBit_eq_decide_mod]
    by_cases ha1 : (a >>> n) % 2 = 1 <;> by_cases hb1 : (b >>> n) % 2 = 1
    · simp [ha1, hb1]
    · simp [ha1, hb1] at h1
    · simp [ha1, hb1] at h1
    · simp [ha1, hb1]
  · have hge : 12 ≤ n := by omega
    have hpow : 4096 ≤ 2 ^ n := by
      calc (4096 : ℕ) = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

private lemma natToVec12_surjOn :
    ∀ u : Fin 12 → ZMod 2, ∃ k ∈ Finset.range 4096, natToVec12 k = u := by
  have himg : ((Finset.range 4096).image natToVec12) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn natToVec12_injOn, Finset.card_range]
    simp
  intro u
  have : u ∈ (Finset.range 4096).image natToVec12 := by rw [himg]; exact Finset.mem_univ u
  exact Finset.mem_image.1 this

private lemma golayEncode_injective : Function.Injective golayEncode := by
  intro u v h
  funext i
  have h1 := congr_fun h ⟨i.val, by omega⟩
  simp only [golayEncode, golay_left_id] at h1
  simpa using h1

private lemma pop24_eq_wt (x : ℕ) : pop24 x = wt (maskToVec x) := by
  have hfold : ∀ (l : List (Fin 24)) (acc : ℕ),
      l.foldl (fun a j => a + ((x >>> j.val) &&& 1)) acc =
      acc + (l.filter (fun j => decide ((x >>> j.val) &&& 1 = 1))).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j tl ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons, ih]
      have hbit : (x >>> j.val) &&& 1 = 0 ∨ (x >>> j.val) &&& 1 = 1 := by
        have := Nat.and_one_is_mod (x >>> j.val); omega
      rcases hbit with h0 | h1
      · simp [h0]
      · simp [h1]; omega
  rw [pop24, hfold, zero_add, wt]
  have hfilt : (List.finRange 24).filter (fun j : Fin 24 => decide ((x >>> j.val) &&& 1 = 1)) =
      (List.finRange 24).filter (fun j : Fin 24 => decide (maskToVec x j ≠ 0)) := by
    congr 1; funext j
    simp only [maskToVec]
    by_cases h : (x >>> j.val) &&& 1 = 1 <;> simp [h]
  rw [hfilt]
  have hcard : (Finset.univ.filter fun j : Fin 24 => maskToVec x j ≠ 0).val =
      ((List.finRange 24).filter (fun j : Fin 24 => decide (maskToVec x j ≠ 0)) : Multiset (Fin 24)) := by
    change Multiset.filter (fun j : Fin 24 => maskToVec x j ≠ 0) (List.finRange 24 : Multiset (Fin 24)) = _
    rw [Multiset.filter_coe]
  rw [Finset.card, hcard, Multiset.coe_card]

private lemma list_range_filter_length (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter (fun u => decide (p u))).length = ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : p k
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

private lemma countWeightN_eq_card (n w : ℕ) :
    countWeightN n w = ((Finset.range n).filter fun u => wt (golayEncode (natToVec12 u)) = w).card := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a u => if pop24 (encodeMask u) = w then a + 1 else a) acc =
      acc + (l.filter (fun u => decide (pop24 (encodeMask u) = w))).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons u tl ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons, ih]
      by_cases h : pop24 (encodeMask u) = w
      · simp [h]; omega
      · simp [h]
  rw [countWeightN, hfold, zero_add, list_range_filter_length]
  have hwt : ∀ u : ℕ, wt (golayEncode (natToVec12 u)) = pop24 (encodeMask u) := by
    intro u
    rw [pop24_eq_wt]
    congr 1; funext j; exact (maskToVec_encodeMask u j).symm
  exact congrArg Finset.card (Finset.filter_congr fun u _ => by rw [hwt u])

private lemma golayCode_iff (c : Fin 24 → ZMod 2) :
    c ∈ golayCode ↔ ∃ u : Fin 12 → ZMod 2, golayEncode u = c := by
  change (∃ u, c = golayEncode u) ↔ ∃ u, golayEncode u = c
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩

private lemma golayCode_zero : (0 : Fin 24 → ZMod 2) ∈ golayCode := by
  rw [golayCode_iff]; exact ⟨0, by funext j; simp [golayEncode]⟩

private lemma golayCode_add {c₁ c₂ : Fin 24 → ZMod 2}
    (h₁ : c₁ ∈ golayCode) (h₂ : c₂ ∈ golayCode) : c₁ + c₂ ∈ golayCode := by
  rw [golayCode_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨u₁, rfl⟩; rcases h₂ with ⟨u₂, rfl⟩
  refine ⟨u₁ + u₂, ?_⟩
  funext j; simp [golayEncode, add_mul, Finset.sum_add_distrib]

private lemma golayCode_one : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ golayCode := by
  rw [golayCode_iff]
  refine ⟨natToVec12 4095, ?_⟩
  funext j
  rw [← maskToVec_encodeMask, golay_all_ones_enc]
  revert j; decide +kernel

private lemma golayCode_orth {c₁ c₂ : Fin 24 → ZMod 2}
    (h₁ : c₁ ∈ golayCode) (h₂ : c₂ ∈ golayCode) :
    ∑ j : Fin 24, c₁ j * c₂ j = 0 := by
  rw [golayCode_iff] at h₁ h₂
  rcases h₁ with ⟨u₁, rfl⟩; rcases h₂ with ⟨u₂, rfl⟩
  have h1 : ∑ j : Fin 24, golayEncode u₁ j * golayEncode u₂ j =
      ∑ k : Fin 12, ∑ i : Fin 12, u₁ i * u₂ k * ∑ j : Fin 24, golayGenerator i j * golayGenerator k j := by
    simp only [golayEncode, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [h1]
  apply Finset.sum_eq_zero; intro k _
  apply Finset.sum_eq_zero; intro i _
  rw [golay_rows_orth, mul_zero]

/-- Finset of all 4096 Golay codewords. -/
def golayFinset : Finset (Fin 24 → ZMod 2) :=
  (Finset.range 4096).image (fun u => golayEncode (natToVec12 u))

private lemma mem_golayFinset {c : Fin 24 → ZMod 2} : c ∈ golayFinset ↔ c ∈ golayCode := by
  simp only [golayFinset, Finset.mem_image, golayCode_iff]
  constructor
  · rintro ⟨u, _, rfl⟩; exact ⟨natToVec12 u, rfl⟩
  · rintro ⟨u, rfl⟩
    rcases natToVec12_surjOn u with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

private lemma golayEncode_natToVec12_injOn :
    Set.InjOn (fun u => golayEncode (natToVec12 u)) (Finset.range 4096 : Set ℕ) := by
  intro a ha b hb h
  exact natToVec12_injOn ha hb (golayEncode_injective h)

private lemma golayFinset_card : golayFinset.card = 4096 := by
  rw [golayFinset, Finset.card_image_of_injOn golayEncode_natToVec12_injOn, Finset.card_range]

private lemma golayFinset_filter_wt_card (w : ℕ) :
    (golayFinset.filter fun c => wt c = w).card = countWeightN 4096 w := by
  rw [countWeightN_eq_card, golayFinset]
  rw [Finset.filter_image]
  exact Finset.card_image_of_injOn (golayEncode_natToVec12_injOn.mono (by
    intro x hx; exact (Finset.mem_filter.1 hx).1))

private lemma golay_zero_card : (golayFinset.filter fun c => wt c = 0).card = 1 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.1

private lemma golay_octad_card : (golayFinset.filter fun c => wt c = 8).card = 759 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.1

private lemma golay_dodecad_card : (golayFinset.filter fun c => wt c = 12).card = 2576 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.2.1

private lemma golay_hexad_card : (golayFinset.filter fun c => wt c = 16).card = 759 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.2.2.1

private lemma golay_full_card : (golayFinset.filter fun c => wt c = 24).card = 1 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.2.2.2

private lemma golayCode_wt_mem {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    wt c = 0 ∨ wt c = 8 ∨ wt c = 12 ∨ wt c = 16 ∨ wt c = 24 := by
  let S0 := golayFinset.filter fun x => wt x = 0
  let S8 := golayFinset.filter fun x => wt x = 8
  let S12 := golayFinset.filter fun x => wt x = 12
  let S16 := golayFinset.filter fun x => wt x = 16
  let S24 := golayFinset.filter fun x => wt x = 24
  let S := S0 ∪ (S8 ∪ (S12 ∪ (S16 ∪ S24)))
  have hS_card : S.card = 4096 := by
    have hd1 : Disjoint S16 S24 := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [S16, S24, Finset.mem_filter] at hx hy; omega
    have hd2 : Disjoint S12 (S16 ∪ S24) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [S12, S16, S24, Finset.mem_filter, Finset.mem_union] at hx hy; omega
    have hd3 : Disjoint S8 (S12 ∪ (S16 ∪ S24)) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [S8, S12, S16, S24, Finset.mem_filter, Finset.mem_union] at hx hy; omega
    have hd4 : Disjoint S0 (S8 ∪ (S12 ∪ (S16 ∪ S24))) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [S0, S8, S12, S16, S24, Finset.mem_filter, Finset.mem_union] at hx hy; omega
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    rw [golay_zero_card, golay_octad_card, golay_dodecad_card, golay_hexad_card, golay_full_card]
  have hsub : S ⊆ golayFinset := by
    intro x hx
    simp only [S, S0, S8, S12, S16, S24, Finset.mem_union, Finset.mem_filter] at hx
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hSeq : S = golayFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, golayFinset_card])
  have hcS : c ∈ S := by rw [hSeq]; exact mem_golayFinset.2 hc
  simp only [S, S0, S8, S12, S16, S24, Finset.mem_union, Finset.mem_filter] at hcS
  rcases hcS with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

private lemma golayCode_four_dvd_wt {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    4 ∣ wt c := by
  rcases golayCode_wt_mem hc with h | h | h | h | h <;> rw [h] <;> decide

private lemma golayCode_min_wt {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) (hne : c ≠ 0) :
    8 ≤ wt c := by
  rcases golayCode_wt_mem hc with h | h | h | h | h
  · exfalso; apply hne; funext j
    have : j ∉ Finset.univ.filter (fun j : Fin 24 => c j ≠ 0) := by
      rw [Finset.card_eq_zero.1 h]; simp
    simpa using this
  · omega
  · omega
  · omega
  · omega

/-- `golayCode` as a `ZMod 2`-submodule. -/
def golaySubmodule : Submodule (ZMod 2) (Fin 24 → ZMod 2) where
  carrier := golayCode
  zero_mem' := golayCode_zero
  add_mem' := golayCode_add
  smul_mem' r c hc := by
    rcases zmod2_cases r with rfl | rfl
    · rw [zero_smul]; exact golayCode_zero
    · rw [one_smul]; exact hc

private def golayEncodeLin : (Fin 12 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) where
  toFun := golayEncode
  map_add' u v := by funext j; simp [golayEncode, add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    funext j; simp only [golayEncode, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

private lemma golaySubmodule_eq_range : golaySubmodule = LinearMap.range golayEncodeLin := by
  ext c; exact golayCode_iff c

private lemma golaySubmodule_finrank : Module.finrank (ZMod 2) golaySubmodule = 12 := by
  rw [golaySubmodule_eq_range, LinearMap.finrank_range_of_inj golayEncode_injective]
  simp

/-- Self-duality of `golayCode`. -/
private lemma golayCode_self_dual (c : Fin 24 → ZMod 2) :
    c ∈ golayCode ↔ ∀ i : Fin 12, ∑ j : Fin 24, golayGenerator i j * c j = 0 := by
  constructor
  · intro hc i
    have hrow : golayGenerator i ∈ golayCode := by
      rw [golayCode_iff]
      refine ⟨Pi.single i 1, ?_⟩
      funext j; simp [golayEncode, Pi.single_apply]
    exact golayCode_orth hrow hc
  · intro h
    let ev : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
      { toFun := fun v i => ∑ j : Fin 24, golayGenerator i j * v j
        map_add' := fun x y => by funext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring }
    have hle : golaySubmodule ≤ LinearMap.ker ev := by
      intro x hx
      rw [LinearMap.mem_ker]
      funext i
      have hrow : golayGenerator i ∈ golayCode := by
        rw [golayCode_iff]; exact ⟨Pi.single i 1, by funext j; simp [golayEncode, Pi.single_apply]⟩
      exact golayCode_orth hrow hx
    have hsurj : Function.Surjective ev := by
      intro y
      refine ⟨fun j => if h : j.val < 12 then y ⟨j.val, h⟩ else 0, ?_⟩
      funext i
      change ∑ j : Fin 24, golayGenerator i j * (if h : j.val < 12 then y ⟨j.val, h⟩ else 0) = y i
      have hsplit : ∑ j : Fin 24, golayGenerator i j * (if h : j.val < 12 then y ⟨j.val, h⟩ else 0) =
          ∑ k : Fin 12, golayGenerator i ⟨k.val, by omega⟩ * y k := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image fun k : Fin 12 => (⟨k.val, by omega⟩ : Fin 24))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (by
            intro a _ b _ hab
            dsimp only at hab
            exact Fin.ext (congrArg (@Fin.val 24) hab))]
          apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
        · intro j _ hj
          have hge : ¬ j.val < 12 := by
            intro hlt; apply hj; exact Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩
          simp [hge]
      rw [hsplit]
      simp [golay_left_id]
    have hfr_ker : Module.finrank (ZMod 2) (LinearMap.ker ev) = 12 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
      simp only [Module.finrank_pi, Fintype.card_fin] at h1
      omega
    have heq : golaySubmodule = LinearMap.ker ev :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [golaySubmodule_finrank, hfr_ker])
    have hc_ker : c ∈ LinearMap.ker ev := by
      rw [LinearMap.mem_ker]; funext i; exact h i
    rw [← heq] at hc_ker
    exact hc_ker

/-- Surjectivity of `golayCode` onto any 4-element subset `T`. -/
private lemma golayCode_surj_four (T : Finset (Fin 24)) (hT : T.card = 4) (f : Fin 24 → ZMod 2) :
    ∃ c ∈ golayCode, ∀ i ∈ T, c i = f i := by
  let M : Matrix (Fin 12) T (ZMod 2) := fun k i => golayGenerator k i.1
  have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    let wExt : Fin 24 → ZMod 2 := fun j => if hj : j ∈ T then w ⟨j, hj⟩ else 0
    have hw_mem : wExt ∈ golayCode := by
      rw [golayCode_self_dual]
      intro k
      have hk := congr_fun (LinearMap.mem_ker.1 hw) k
      have hsum : ∑ j : Fin 24, golayGenerator k j * wExt j = Matrix.mulVec M w k := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [← Finset.sum_coe_sort T]
          simp only [Matrix.mulVec, dotProduct, M]
          apply Finset.sum_congr rfl; intro i _; simp [wExt, i.2]
        · intro j _ hj; simp [wExt, hj]
      rw [hsum]; exact hk
    have hwt : wt wExt ≤ 4 := by
      calc wt wExt ≤ T.card := by
            apply Finset.card_le_card; intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_contra hnot; exact hj (by simp [wExt, hnot])
        _ = 4 := hT
    have hw0 : wExt = 0 := by
      by_contra hne
      have := golayCode_min_wt hw_mem hne
      omega
    funext i
    have := congr_fun hw0 i.1
    simpa [wExt, i.2] using this
  have hrank : M.rank = Fintype.card T := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at h1
    simpa [Matrix.rank] using h1
  have hrank_t : M.transpose.rank = Fintype.card T := by
    rw [Matrix.rank_transpose, hrank]
  have htop : LinearMap.range (Matrix.mulVecLin M.transpose) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank, Module.finrank_pi] using hrank_t
  have hmem : (fun i : T => f i.1) ∈ LinearMap.range (Matrix.mulVecLin M.transpose) := by
    rw [htop]; trivial
  rcases hmem with ⟨u, hu⟩
  refine ⟨golayEncode u, (golayCode_iff _).2 ⟨u, rfl⟩, fun i hi => ?_⟩
  have hi' := congr_fun hu ⟨i, hi⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M] at hi'
  rw [← hi', golayEncode]
  apply Finset.sum_congr rfl; intro k _
  change u k * golayGenerator k i = golayGenerator k i * u k
  ring

/-- Indicator vector in `Fin 24 → ZMod 2` of a `Finset (Fin 24)`. -/
def indVec (S : Finset (Fin 24)) : Fin 24 → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private lemma wt_indVec (S : Finset (Fin 24)) : wt (indVec S) = S.card := by
  unfold wt indVec
  congr 1; ext i; simp

private lemma indVec_symmDiff (A B : Finset (Fin 24)) :
    indVec (symmDiff A B) = indVec A + indVec B := by
  funext i
  simp only [indVec, Pi.add_apply, Finset.mem_symmDiff]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B
  · simp [ha, hb]; decide
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

private lemma indVec_union_of_disjoint {A B : Finset (Fin 24)} (h : Disjoint A B) :
    indVec (A ∪ B) = indVec A + indVec B := by
  funext i
  simp only [indVec, Pi.add_apply, Finset.mem_union]
  by_cases ha : i ∈ A
  · have hb : i ∉ B := Finset.disjoint_left.1 h ha
    simp [ha, hb]
  · by_cases hb : i ∈ B <;> simp [ha, hb]

private lemma indVec_injective : Function.Injective indVec := by
  intro A B h
  ext i
  have hi := congr_fun h i
  simp only [indVec] at hi
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb] at hi ⊢

/-- Support of a binary vector in `Fin 24 → ZMod 2`. -/
def suppVec (c : Fin 24 → ZMod 2) : Finset (Fin 24) :=
  Finset.univ.filter fun j => c j ≠ 0

private lemma indVec_suppVec (c : Fin 24 → ZMod 2) : indVec (suppVec c) = c := by
  funext i
  simp only [indVec, suppVec, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (c i) with h | h <;> simp [h]

private lemma card_suppVec (c : Fin 24 → ZMod 2) : (suppVec c).card = wt c := rfl

private lemma octad_sdiff_disjoint {A O₁ O₂ : Finset (Fin 24)}
    (hA : A.card = 4) (h1c : O₁.card = 8) (h1g : indVec O₁ ∈ golayCode) (hA1 : A ⊆ O₁)
    (h2c : O₂.card = 8) (h2g : indVec O₂ ∈ golayCode) (hA2 : A ⊆ O₂) (hne : O₁ ≠ O₂) :
    Disjoint (O₁ \ A) (O₂ \ A) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_sdiff] at hx₁ hx₂
  have hdiff_mem : indVec (symmDiff O₁ O₂) ∈ golayCode := by
    rw [indVec_symmDiff]; exact golayCode_add h1g h2g
  have hdiff_ne : indVec (symmDiff O₁ O₂) ≠ 0 := by
    intro h0; apply hne
    have h0' : indVec (symmDiff O₁ O₂) = indVec ∅ := h0.trans (by funext i; simp [indVec])
    exact symmDiff_eq_bot.1 (indVec_injective h0')
  have hwt8 : 8 ≤ (symmDiff O₁ O₂).card := by
    simpa [wt_indVec] using golayCode_min_wt hdiff_mem hdiff_ne
  have hinter_ge : 5 ≤ (O₁ ∩ O₂).card := by
    have hsub : insert x A ⊆ O₁ ∩ O₂ := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyA
      · exact Finset.mem_inter.2 ⟨hx₁.1, hx₂.1⟩
      · exact Finset.mem_inter.2 ⟨hA1 hyA, hA2 hyA⟩
    have hcard_ins : (insert x A).card = 5 := by
      rw [Finset.card_insert_of_notMem hx₁.2, hA]
    have hle := Finset.card_le_card hsub
    omega
  have hsymm_card : (symmDiff O₁ O₂).card + 2 * (O₁ ∩ O₂).card = O₁.card + O₂.card := by
    have h1' : (O₁ \ O₂).card + (O₁ ∩ O₂).card = O₁.card := Finset.card_sdiff_add_card_inter O₁ O₂
    have h2' : (O₂ \ O₁).card + (O₁ ∩ O₂).card = O₂.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter O₂ O₁
    have hsd : symmDiff O₁ O₂ = (O₁ \ O₂) ∪ (O₂ \ O₁) := rfl
    have hdisj_sd : Disjoint (O₁ \ O₂) (O₂ \ O₁) :=
      Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
    rw [hsd, Finset.card_union_of_disjoint hdisj_sd]
    omega
  omega

private lemma sextet_of_octads (octads : Finset (Finset (Fin 24)))
    (hoct_card : octads.card = 759)
    (hmem_oct : ∀ O ∈ octads, O.card = 8 ∧ indVec O ∈ golayCode)
    (T₀ : Finset (Fin 24)) (hT₀ : T₀.card = 4) :
    ∃ T : Fin 6 → Finset (Fin 24),
      T 0 = T₀ ∧
      (∀ k, (T k).card = 4) ∧
      Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      (Finset.univ.biUnion T = Finset.univ) ∧
      (∀ a b, a ≠ b → indVec (T a ∪ T b) ∈ golayCode) := by
  have hle5 : ∀ A : Finset (Fin 24), A.card = 4 → (octads.filter fun O => A ⊆ O).card ≤ 5 := by
    intro A hA
    let F := octads.filter fun O => A ⊆ O
    have hdisj : (F : Set (Finset (Fin 24))).PairwiseDisjoint (fun O => O \ A) := by
      intro O₁ hO₁ O₂ hO₂ hne
      simp only [Finset.mem_coe, F, Finset.mem_filter] at hO₁ hO₂
      have h1 := hmem_oct O₁ hO₁.1
      have h2 := hmem_oct O₂ hO₂.1
      exact octad_sdiff_disjoint hA h1.1 h1.2 hO₁.2 h2.1 h2.2 hO₂.2 hne
    have hbi_card : (F.biUnion fun O => O \ A).card = 4 * F.card := by
      rw [Finset.card_biUnion hdisj]
      have h4 : ∀ O ∈ F, (O \ A).card = 4 := by
        intro O hO
        rcases Finset.mem_filter.1 hO with ⟨hOoct, hAO⟩
        rw [Finset.card_sdiff_of_subset hAO, (hmem_oct O hOoct).1, hA]
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub : F.biUnion (fun O => O \ A) ⊆ Finset.univ \ A := by
      intro x hx
      rcases Finset.mem_biUnion.1 hx with ⟨O, _, hxOA⟩
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hxOA).2⟩
    have hle20 : (F.biUnion fun O => O \ A).card ≤ 20 := by
      calc (F.biUnion fun O => O \ A).card ≤ (Finset.univ \ A).card := Finset.card_le_card hsub
        _ = 24 - 4 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA]
        _ = 20 := by norm_num
    change F.card ≤ 5
    omega
  let fours := Finset.powersetCard 4 (Finset.univ : Finset (Fin 24))
  have hsum : ∑ A ∈ fours, (octads.filter fun O => A ⊆ O).card = ∑ A ∈ fours, 5 := by
    have h1 : ∑ A ∈ fours, (octads.filter fun O => A ⊆ O).card =
        ∑ O ∈ octads, (fours.filter fun A => A ⊆ O).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ O ∈ octads, (fours.filter fun A => A ⊆ O).card = 70 := by
      intro O hO
      have heq : fours.filter (fun A => A ⊆ O) = Finset.powersetCard 4 O := by
        ext A; simp only [fours, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact and_comm
      rw [heq, Finset.card_powersetCard, (hmem_oct O hO).1]; decide
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hoct_card, smul_eq_mul]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have heq5 : ∀ A ∈ fours, (octads.filter fun O => A ⊆ O).card = 5 := by
    have hall := Finset.sum_eq_sum_iff_of_le (s := fours)
      (f := fun A => (octads.filter fun O => A ⊆ O).card) (g := fun _ => 5)
      (fun A hA => hle5 A (Finset.mem_powersetCard.1 hA).2)
    exact hall.1 hsum
  have hT₀_mem : T₀ ∈ fours := Finset.mem_powersetCard.2 ⟨Finset.subset_univ T₀, hT₀⟩
  let F₀ := octads.filter fun O => T₀ ⊆ O
  have hF₀_card : F₀.card = 5 := heq5 T₀ hT₀_mem
  have heq5_equiv : Fin 5 ≃ F₀ := (Fintype.equivFinOfCardEq (by simpa using hF₀_card)).symm
  let T : Fin 6 → Finset (Fin 24) := fun k =>
    if hk : k.val = 0 then T₀ else (heq5_equiv ⟨k.val - 1, by omega⟩).1 \ T₀
  have hcardT : ∀ k, (T k).card = 4 := by
    intro k
    by_cases hk : k.val = 0
    · simp only [T, hk, ↓reduceDIte]; exact hT₀
    · simp only [T, hk, ↓reduceDIte]
      rcases Finset.mem_filter.1 (heq5_equiv ⟨k.val - 1, by omega⟩).2 with ⟨hOoct, hsub⟩
      rw [Finset.card_sdiff_of_subset hsub, (hmem_oct _ hOoct).1, hT₀]
  have hpairT : Pairwise (fun a b => Disjoint (T a) (T b)) := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exfalso; exact hab (Fin.ext (by omega))
    · simp only [T, ha, hb, ↓reduceDIte]; exact Finset.disjoint_sdiff
    · simp only [T, ha, hb, ↓reduceDIte]; exact Finset.disjoint_sdiff.symm
    · simp only [T, ha, hb, ↓reduceDIte]
      have hne_idx : (⟨a.val - 1, by omega⟩ : Fin 5) ≠ ⟨b.val - 1, by omega⟩ := by
        intro h; apply hab; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      have hne_O : (heq5_equiv ⟨a.val - 1, by omega⟩).1 ≠ (heq5_equiv ⟨b.val - 1, by omega⟩).1 :=
        fun h => hne_idx (heq5_equiv.injective (Subtype.ext h))
      have hO₁ := Finset.mem_filter.1 (heq5_equiv ⟨a.val - 1, by omega⟩).2
      have hO₂ := Finset.mem_filter.1 (heq5_equiv ⟨b.val - 1, by omega⟩).2
      have h1 := hmem_oct _ hO₁.1; have h2 := hmem_oct _ hO₂.1
      exact octad_sdiff_disjoint hT₀ h1.1 h1.2 hO₁.2 h2.1 h2.2 hO₂.2 hne_O
  refine ⟨T, by simp [T], hcardT, hpairT, ?_, ?_⟩
  · apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion (fun a _ b _ hab => hpairT hab)]
    rw [Finset.sum_congr rfl (fun k _ => hcardT k)]; simp
  · intro a b hab
    by_cases ha : a.val = 0
    · have hb : b.val ≠ 0 := fun h => hab (Fin.ext (by omega))
      simp only [T, ha, hb, ↓reduceDIte]
      rcases Finset.mem_filter.1 (heq5_equiv ⟨b.val - 1, by omega⟩).2 with ⟨hOoct, hsub⟩
      rw [Finset.union_sdiff_of_subset hsub]
      exact (hmem_oct _ hOoct).2
    · by_cases hb : b.val = 0
      · simp only [T, ha, hb, ↓reduceDIte]
        rcases Finset.mem_filter.1 (heq5_equiv ⟨a.val - 1, by omega⟩).2 with ⟨hOoct, hsub⟩
        rw [Finset.sdiff_union_of_subset hsub]
        exact (hmem_oct _ hOoct).2
      · have hdisj := hpairT hab
        simp only [T, ha, hb, ↓reduceDIte] at hdisj ⊢
        let O₁ := (heq5_equiv ⟨a.val - 1, by omega⟩).1
        let O₂ := (heq5_equiv ⟨b.val - 1, by omega⟩).1
        have hO₁ := Finset.mem_filter.1 (heq5_equiv ⟨a.val - 1, by omega⟩).2
        have hO₂ := Finset.mem_filter.1 (heq5_equiv ⟨b.val - 1, by omega⟩).2
        have heq_sd : (O₁ \ T₀) ∪ (O₂ \ T₀) = symmDiff O₁ O₂ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff]
          by_cases h1 : x ∈ O₁ <;> by_cases h2 : x ∈ O₂ <;> by_cases h3 : x ∈ T₀
          · simp [h1, h2, h3]
          · exfalso
            exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨h1, h3⟩)
              (Finset.mem_sdiff.2 ⟨h2, h3⟩)
          · exfalso; exact h2 (hO₂.2 h3)
          · simp [h1, h2, h3]
          · exfalso; exact h1 (hO₁.2 h3)
          · simp [h1, h2, h3]
          · exfalso; exact h1 (hO₁.2 h3)
          · simp [h1, h2, h3]
        rw [heq_sd, indVec_symmDiff]
        exact golayCode_add (hmem_oct O₁ hO₁.1).2 (hmem_oct O₂ hO₂.1).2

/-- Every 4-element subset `T₀` of `Fin 24` extends to a sextet. -/
private lemma golayCode_sextet (T₀ : Finset (Fin 24)) (hT₀ : T₀.card = 4) :
    ∃ T : Fin 6 → Finset (Fin 24),
      T 0 = T₀ ∧
      (∀ k, (T k).card = 4) ∧
      Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      (Finset.univ.biUnion T = Finset.univ) ∧
      (∀ a b, a ≠ b → indVec (T a ∪ T b) ∈ golayCode) := by
  refine sextet_of_octads ((golayFinset.filter fun c => wt c = 8).image suppVec) ?_ ?_ T₀ hT₀
  · rw [Finset.card_image_of_injOn (fun a _ b _ h => by
      rw [← indVec_suppVec a, ← indVec_suppVec b, h])]
    exact golay_octad_card
  · intro O hO
    rcases Finset.mem_image.1 hO with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcG, hwt⟩
    exact ⟨hwt, by rw [indVec_suppVec]; exact mem_golayFinset.1 hcG⟩

/-! ### Section 2: Leech Lattice Basic Properties and Polytope Symmetries -/

/-- Embed an integer vector into `Space = EuclideanSpace ℝ (Fin 24)`. -/
noncomputable def ofIntVec (x : Fin 24 → ℤ) : Space :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

private lemma ofIntVec_apply (x : Fin 24 → ℤ) (i : Fin 24) : ofIntVec x i = (x i : ℝ) := rfl

private lemma space_norm_sq (v : Space) : ‖v‖ ^ 2 = ∑ i : Fin 24, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl; intro i _
  rw [Real.norm_eq_abs, sq_abs]

private lemma space_inner (u v : Space) : inner ℝ u v = ∑ i : Fin 24, u i * v i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro i _
  simp [mul_comm]

private lemma space_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Space) (k : Fin 24) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]

private lemma ofIntVec_norm_sq (x : Fin 24 → ℤ) :
    ‖ofIntVec x‖ ^ 2 = ((∑ i : Fin 24, (x i) ^ 2 : ℤ) : ℝ) := by
  rw [space_norm_sq]
  push_cast
  rfl

private lemma ofIntVec_add (x y : Fin 24 → ℤ) :
    ofIntVec (x + y) = ofIntVec x + ofIntVec y := by
  ext i; simp [ofIntVec]

private lemma ofIntVec_neg (x : Fin 24 → ℤ) :
    ofIntVec (-x) = -ofIntVec x := by
  ext i; simp [ofIntVec]

private lemma ofIntVec_zero : ofIntVec 0 = 0 := by
  ext i; simp [ofIntVec]

private lemma ofIntVec_injective : Function.Injective ofIntVec := by
  intro x y h
  funext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrFun (congrArg WithLp.ofLp h) i
  exact Int.cast_injective hi

private lemma mem_leechLattice_iff (v : Space) :
    v ∈ leechLattice ↔ ∃ x : Fin 24 → ℤ, v = ofIntVec x ∧ InLeechInt x := by
  constructor
  · rintro ⟨x, hx, hL⟩
    refine ⟨x, ?_, hL⟩
    ext i; exact hx i
  · rintro ⟨x, rfl, hL⟩
    exact ⟨x, fun _ => rfl, hL⟩

private lemma ofIntVec_mem_leechLattice {x : Fin 24 → ℤ} :
    ofIntVec x ∈ leechLattice ↔ InLeechInt x := by
  rw [mem_leechLattice_iff]
  constructor
  · rintro ⟨y, hy, hL⟩; rwa [ofIntVec_injective hy]
  · intro hL; exact ⟨x, rfl, hL⟩

private lemma zmod2_intCast_eq_iff (a b : ℤ) :
    ((a : ZMod 2) = (b : ZMod 2)) ↔ a % 2 = b % 2 := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  omega

private lemma inLeechInt_zero : InLeechInt 0 := by
  refine ⟨0, Or.inl rfl, fun _ => by simp, ?_, by simp⟩
  have : (fun i : Fin 24 => ((((0 : Fin 24 → ℤ) i - 0) / 2 : ℤ) : ZMod 2)) = 0 := by funext i; simp
  rw [this]; exact golayCode_zero

private lemma inLeechInt_neg {x : Fin 24 → ℤ} (hx : InLeechInt x) : InLeechInt (-x) := by
  rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · intro i
    have hi := hpar i
    rcases hm with rfl | rfl <;> (simp only [Pi.neg_apply]; omega)
  · rcases hm with rfl | rfl
    · have heq : (fun i : Fin 24 => ((((-x) i - 0) / 2 : ℤ) : ZMod 2)) =
          (fun i : Fin 24 => (((x i - 0) / 2 : ℤ) : ZMod 2)) := by
        funext i
        rw [zmod2_intCast_eq_iff]
        have hi := hpar i; simp only [Pi.neg_apply, sub_zero]; omega
      rw [heq]; exact hcode
    · have heq : (fun i : Fin 24 => ((((-x) i - 1) / 2 : ℤ) : ZMod 2)) =
          (fun i : Fin 24 => (((x i - 1) / 2 : ℤ) : ZMod 2)) + (fun _ => 1) := by
        funext i
        simp only [Pi.add_apply]
        have h1 : (((x i - 1) / 2 : ℤ) : ZMod 2) + 1 = ((((x i - 1) / 2 + 1 : ℤ)) : ZMod 2) := by
          push_cast; rfl
        rw [h1, zmod2_intCast_eq_iff]
        have hi := hpar i; simp only [Pi.neg_apply]; omega
      rw [heq]; exact golayCode_add hcode golayCode_one
  · have hneg : (∑ i : Fin 24, (-x) i) = -(∑ i : Fin 24, x i) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg]
    rcases hm with rfl | rfl <;> omega

private lemma inLeechInt_add {x y : Fin 24 → ℤ} (hx : InLeechInt x) (hy : InLeechInt y) :
    InLeechInt (x + y) := by
  rcases hx with ⟨mx, hmx, hparx, hcodex, hsumx⟩
  rcases hy with ⟨my, hmy, hpary, hcodey, hsumy⟩
  have hsum_xy : ∑ i : Fin 24, (x + y) i = (∑ i : Fin 24, x i) + ∑ i : Fin 24, y i := by
    simp [Finset.sum_add_distrib]
  rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl
  · refine ⟨0, Or.inl rfl, fun i => by have := hparx i; have := hpary i; simp; omega, ?_, by omega⟩
    have heq : (fun i : Fin 24 => ((((x + y) i - 0) / 2 : ℤ) : ZMod 2)) =
        (fun i => (((x i - 0) / 2 : ℤ) : ZMod 2)) + (fun i => (((y i - 0) / 2 : ℤ) : ZMod 2)) := by
      funext i; simp only [Pi.add_apply]
      rw [← Int.cast_add, zmod2_intCast_eq_iff]
      have := hparx i; have := hpary i; omega
    rw [heq]; exact golayCode_add hcodex hcodey
  · refine ⟨1, Or.inr rfl, fun i => by have := hparx i; have := hpary i; simp; omega, ?_, by omega⟩
    have heq : (fun i : Fin 24 => ((((x + y) i - 1) / 2 : ℤ) : ZMod 2)) =
        (fun i => (((x i - 0) / 2 : ℤ) : ZMod 2)) + (fun i => (((y i - 1) / 2 : ℤ) : ZMod 2)) := by
      funext i; simp only [Pi.add_apply]
      rw [← Int.cast_add, zmod2_intCast_eq_iff]
      have := hparx i; have := hpary i; omega
    rw [heq]; exact golayCode_add hcodex hcodey
  · refine ⟨1, Or.inr rfl, fun i => by have := hparx i; have := hpary i; simp; omega, ?_, by omega⟩
    have heq : (fun i : Fin 24 => ((((x + y) i - 1) / 2 : ℤ) : ZMod 2)) =
        (fun i => (((x i - 1) / 2 : ℤ) : ZMod 2)) + (fun i => (((y i - 0) / 2 : ℤ) : ZMod 2)) := by
      funext i; simp only [Pi.add_apply]
      rw [← Int.cast_add, zmod2_intCast_eq_iff]
      have := hparx i; have := hpary i; omega
    rw [heq]; exact golayCode_add hcodex hcodey
  · refine ⟨0, Or.inl rfl, fun i => by have := hparx i; have := hpary i; simp; omega, ?_, by omega⟩
    have heq : (fun i : Fin 24 => ((((x + y) i - 0) / 2 : ℤ) : ZMod 2)) =
        ((fun i => (((x i - 1) / 2 : ℤ) : ZMod 2)) + (fun i => (((y i - 1) / 2 : ℤ) : ZMod 2))) +
        (fun _ => 1) := by
      funext i; simp only [Pi.add_apply]
      have h1 : (((x i - 1) / 2 : ℤ) : ZMod 2) + (((y i - 1) / 2 : ℤ) : ZMod 2) + 1 =
          ((((x i - 1) / 2 + (y i - 1) / 2 + 1 : ℤ)) : ZMod 2) := by push_cast; rfl
      rw [h1, zmod2_intCast_eq_iff]
      have := hparx i; have := hpary i; omega
    rw [heq]; exact golayCode_add (golayCode_add hcodex hcodey) golayCode_one

private def leechIntSubgroup : AddSubgroup (Fin 24 → ℤ) where
  carrier := { x | InLeechInt x }
  zero_mem' := inLeechInt_zero
  add_mem' := inLeechInt_add
  neg_mem' := inLeechInt_neg

private lemma inLeechInt_sub {x y : Fin 24 → ℤ} (hx : InLeechInt x) (hy : InLeechInt y) :
    InLeechInt (x - y) :=
  leechIntSubgroup.sub_mem hx hy

/-- Minimum nonzero squared norm in the Leech lattice is at least `32`. -/
private lemma inLeechInt_min_norm {x : Fin 24 → ℤ} (hx : InLeechInt x) (hne : x ≠ 0) :
    32 ≤ ∑ i : Fin 24, (x i) ^ 2 := by
  rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
  rcases hm with rfl | rfl
  · -- Even case
    let c : Fin 24 → ZMod 2 := fun i => (((x i - 0) / 2 : ℤ) : ZMod 2)
    by_cases hc : c = 0
    · -- All coordinates divisible by 4
      have h4 : ∀ i, 4 ∣ x i := by
        intro i
        have hi := hpar i
        have hci : (((x i - 0) / 2 : ℤ) : ZMod 2) = (0 : ℤ) := by
          simpa [c] using congr_fun hc i
        rw [zmod2_intCast_eq_iff] at hci
        omega
      let S := Finset.univ.filter fun i : Fin 24 => x i ≠ 0
      have hS_ne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne; funext i
        have : i ∉ S := by rw [hempty]; simp
        simpa [S] using this
      by_cases hcard : S.card = 1
      · rcases Finset.card_eq_one.1 hcard with ⟨i0, hi0⟩
        have hother : ∀ j : Fin 24, j ≠ i0 → x j = 0 := by
          intro j hj
          have : j ∉ S := by rw [hi0]; simp [hj]
          simpa [S] using this
        have hsum_eq : ∑ i : Fin 24, x i = x i0 := by
          rw [Finset.sum_eq_single i0]
          · intro j _ hj; exact hother j hj
          · intro h; exact absurd (Finset.mem_univ i0) h
        have h8 : 8 ∣ x i0 := by rw [hsum_eq] at hsum; omega
        have hne0 : x i0 ≠ 0 := by
          have : i0 ∈ S := by rw [hi0]; simp
          exact (Finset.mem_filter.1 this).2
        have hsq64 : 64 ≤ (x i0) ^ 2 := by
          rcases h8 with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; exact hne0 hk
          have hk1 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
          rw [hk]; nlinarith
        have hle : (x i0) ^ 2 ≤ ∑ i : Fin 24, (x i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i0)
        omega
      · have hge2 : 2 ≤ S.card := by
          have := hS_ne.card_pos; omega
        have h16 : ∀ i ∈ S, (16 : ℤ) ≤ (x i) ^ 2 := by
          intro i hi
          have hxi0 : x i ≠ 0 := (Finset.mem_filter.1 hi).2
          rcases h4 i with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; exact hxi0 hk
          have hk1 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
          rw [hk]; nlinarith
        calc (32 : ℤ) = 2 * 16 := by norm_num
          _ ≤ (S.card : ℤ) * 16 := by exact_mod_cast Nat.mul_le_mul_right 16 hge2
          _ = ∑ _i ∈ S, (16 : ℤ) := by simp
          _ ≤ ∑ i ∈ S, (x i) ^ 2 := Finset.sum_le_sum h16
          _ ≤ ∑ i : Fin 24, (x i) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (x i))
    · -- Nonzero Golay codeword: at least 8 coordinates have `x i ≡ 2 (mod 4)`, hence `(x i)^2 ≥ 4`
      have hwt8 : 8 ≤ wt c := golayCode_min_wt hcode hc
      let S := Finset.univ.filter fun i : Fin 24 => c i ≠ 0
      have h4sq : ∀ i ∈ S, (4 : ℤ) ≤ (x i) ^ 2 := by
        intro i hi
        have hci : c i ≠ 0 := (Finset.mem_filter.1 hi).2
        have hpar_i := hpar i
        have hne0 : x i ≠ 0 := by
          intro hx0; apply hci; simp [c, hx0]
        have h2 : x i ≤ -2 ∨ 2 ≤ x i := by omega
        rcases h2 with h2 | h2 <;> nlinarith
      calc (32 : ℤ) = 8 * 4 := by norm_num
        _ ≤ (S.card : ℤ) * 4 := by exact_mod_cast Nat.mul_le_mul_right 4 hwt8
        _ = ∑ _i ∈ S, (4 : ℤ) := by simp
        _ ≤ ∑ i ∈ S, (x i) ^ 2 := Finset.sum_le_sum h4sq
        _ ≤ ∑ i : Fin 24, (x i) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (x i))
  · -- Odd case: every `x i` is odd; cannot all be `±1` since then `∑ x i ≡ 0 (mod 8)`!
    let c : Fin 24 → ZMod 2 := fun i => (((x i - 1) / 2 : ℤ) : ZMod 2)
    have hge1 : ∀ i : Fin 24, (1 : ℤ) ≤ (x i) ^ 2 := by
      intro i; have := hpar i
      have hne0 : x i ≠ 0 := by omega
      rcases lt_or_gt_of_ne hne0 with h | h <;> nlinarith
    have hex : ∃ i0 : Fin 24, 9 ≤ (x i0) ^ 2 := by
      by_contra hall
      push Not at hall
      have hpm1 : ∀ i : Fin 24, x i = if c i = 0 then 1 else -1 := by
        intro i
        have h1 := hpar i
        have h9 : (x i) ^ 2 < 9 := hall i
        have hcases : x i = 1 ∨ x i = -1 := by
          have hb1 : -3 < x i := by nlinarith
          have hb2 : x i < 3 := by nlinarith
          omega
        rcases hcases with h | h
        · simp [c, h]
        · simp [c, h]
      have hsum_pm : ∑ i : Fin 24, x i = 24 - 2 * (wt c : ℤ) := by
        have hrewrite : ∀ i : Fin 24, x i = 1 - if c i ≠ 0 then (2 : ℤ) else 0 := by
          intro i; rw [hpm1 i]; by_cases h : c i = 0 <;> simp [h]
        simp_rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul]
        change (24 : ℤ) - (wt c : ℤ) * 2 = 24 - 2 * (wt c : ℤ)
        ring
      have h4dvd : 4 ∣ wt c := golayCode_four_dvd_wt hcode
      rcases h4dvd with ⟨k, hk⟩
      rw [hsum_pm, hk] at hsum
      omega
    rcases hex with ⟨i0, hi0⟩
    have hsplit : ∑ i : Fin 24, (x i) ^ 2 = (x i0) ^ 2 + ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ i0)).symm
    have hrest : (23 : ℤ) ≤ ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 := by
      calc (23 : ℤ) = ∑ _i ∈ Finset.univ.erase i0, (1 : ℤ) := by
            simp [Finset.card_erase_of_mem]
        _ ≤ ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 := Finset.sum_le_sum (fun i _ => hge1 i)
    omega

/-- Helper: integer vector with `4` at `i`, `±4` at `j`, `0` elsewhere. -/
def vec44 (i j : Fin 24) (s : ℤ) : Fin 24 → ℤ :=
  fun k => if k = i then 4 else if k = j then s else 0

private lemma vec44_inLeech {i j : Fin 24} (hij : i ≠ j) {s : ℤ} (hs : s = 4 ∨ s = -4) :
    InLeechInt (vec44 i j s) ∧ ∑ k : Fin 24, (vec44 i j s k) ^ 2 = 32 := by
  have hsum : ∑ k : Fin 24, vec44 i j s k = 4 + s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_eq_single j]
    · simp [vec44, hij.symm]
    · intro k hk hkj
      have hki : k ≠ i := (Finset.mem_erase.1 hk).1
      simp [vec44, hki, hkj]
    · intro hj; exact absurd (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩) hj
  have hsq : ∑ k : Fin 24, (vec44 i j s k) ^ 2 = 32 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_eq_single j]
    · simp only [vec44, ↓reduceIte, hij.symm]; rcases hs with rfl | rfl <;> norm_num
    · intro k hk hkj
      have hki : k ≠ i := (Finset.mem_erase.1 hk).1
      simp [vec44, hki, hkj]
    · intro hj; exact absurd (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩) hj
  refine ⟨⟨0, Or.inl rfl, ?_, ?_, ?_⟩, hsq⟩
  · intro k; simp only [vec44]; split_ifs <;> (rcases hs with rfl | rfl <;> norm_num)
  · have h0 : (fun k : Fin 24 => (((vec44 i j s k - 0) / 2 : ℤ) : ZMod 2)) = 0 := by
      funext k; simp only [vec44, Pi.zero_apply]
      split_ifs <;> (rcases hs with rfl | rfl <;> decide)
    rw [h0]; exact golayCode_zero
  · rw [hsum]; rcases hs with rfl | rfl <;> norm_num

/-- Helper: integer vector `(-3, 1^23)` with `-3` at `i`. -/
def vec31 (i : Fin 24) : Fin 24 → ℤ :=
  fun k => if k = i then -3 else 1

private lemma vec31_inLeech (i : Fin 24) :
    InLeechInt (vec31 i) ∧ ∑ k : Fin 24, (vec31 i k) ^ 2 = 32 := by
  have hsum : ∑ k : Fin 24, vec31 i k = 20 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, vec31 i k = 23 := by
      calc ∑ k ∈ Finset.univ.erase i, vec31 i k = ∑ _k ∈ Finset.univ.erase i, (1 : ℤ) :=
            Finset.sum_congr rfl (fun k hk => by simp [vec31, (Finset.mem_erase.1 hk).1])
        _ = 23 := by simp [Finset.card_erase_of_mem]
    rw [hrest]; simp [vec31]
  have hsq : ∑ k : Fin 24, (vec31 i k) ^ 2 = 32 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, (vec31 i k) ^ 2 = 23 := by
      calc ∑ k ∈ Finset.univ.erase i, (vec31 i k) ^ 2 = ∑ _k ∈ Finset.univ.erase i, (1 : ℤ) :=
            Finset.sum_congr rfl (fun k hk => by simp [vec31, (Finset.mem_erase.1 hk).1])
        _ = 23 := by simp [Finset.card_erase_of_mem]
    rw [hrest]; simp [vec31]
  refine ⟨⟨1, Or.inr rfl, ?_, ?_, ?_⟩, hsq⟩
  · intro k; simp only [vec31]; split_ifs <;> norm_num
  · have h0 : (fun k : Fin 24 => (((vec31 i k - 1) / 2 : ℤ) : ZMod 2)) = 0 := by
      funext k; simp only [vec31, Pi.zero_apply]; split_ifs <;> decide
    rw [h0]; exact golayCode_zero
  · rw [hsum]; norm_num

/-- Helper: `2` on the support of `c : Fin 24 → ZMod 2`, `0` elsewhere. -/
def vecTwo (c : Fin 24 → ZMod 2) : Fin 24 → ℤ :=
  fun k => if c k = 1 then 2 else 0

private lemma vecTwo_inLeech {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    InLeechInt (vecTwo c) := by
  refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
  · intro k; simp only [vecTwo]; split_ifs <;> norm_num
  · have heq : (fun k : Fin 24 => (((vecTwo c k - 0) / 2 : ℤ) : ZMod 2)) = c := by
      funext k; simp only [vecTwo]
      rcases zmod2_cases (c k) with h | h <;> simp [h]
    rw [heq]; exact hc
  · have hsum : ∑ k : Fin 24, vecTwo c k = 2 * (wt c : ℤ) := by
      have h1 : ∀ k : Fin 24, vecTwo c k = if c k ≠ 0 then 2 else 0 := by
        intro k; simp only [vecTwo]; rcases zmod2_cases (c k) with h | h <;> simp [h]
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      change (wt c : ℤ) * 2 = 2 * (wt c : ℤ); ring
    rcases golayCode_four_dvd_wt hc with ⟨k, hk⟩
    rw [hsum, hk]; omega

private lemma vecTwo_norm_sq (c : Fin 24 → ZMod 2) :
    ∑ k : Fin 24, (vecTwo c k) ^ 2 = 4 * (wt c : ℤ) := by
  have h1 : ∀ k : Fin 24, (vecTwo c k) ^ 2 = if c k ≠ 0 then (4 : ℤ) else 0 := by
    intro k; simp only [vecTwo]; rcases zmod2_cases (c k) with h | h <;> simp [h]
  simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  change (wt c : ℤ) * 4 = 4 * (wt c : ℤ); ring

/-- The minimal vectors (`‖v‖² = 32`) generate `leechIntSubgroup` as an additive subgroup. -/
private lemma leechInt_span_contact :
    ∀ x : Fin 24 → ℤ, InLeechInt x →
      x ∈ AddSubgroup.closure { y : Fin 24 → ℤ | InLeechInt y ∧ ∑ i : Fin 24, (y i) ^ 2 = 32 } := by
  let S : Set (Fin 24 → ℤ) := { y | InLeechInt y ∧ ∑ i : Fin 24, (y i) ^ 2 = 32 }
  let H := AddSubgroup.closure S
  -- Step 1: Every vector with `4 ∣ x i` and `8 ∣ ∑ x i` is in `H`!
  have h4div : ∀ x : Fin 24 → ℤ, (∀ i, 4 ∣ x i) → 8 ∣ (∑ i : Fin 24, x i) → x ∈ H := by
    intro x h4 h8
    let a : Fin 24 → ℤ := fun i => x i / 4
    have ha : ∀ i, x i = 4 * a i := fun i => by have := h4 i; simp only [a]; omega
    have hsum_even : 2 ∣ ∑ i : Fin 24, a i := by
      have : ∑ i : Fin 24, x i = 4 * ∑ i : Fin 24, a i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => ha i)
      rw [this] at h8; omega
    let t : ℤ := (∑ i : Fin 24, a i) / 2
    have ht : ∑ i : Fin 24, a i = 2 * t := by simp only [t]; omega
    -- `8 e_0 = (4 e_0 + 4 e_1) + (4 e_0 - 4 e_1) ∈ H`
    let e0_8 : Fin 24 → ℤ := fun k => if k = 0 then 8 else 0
    have he0_8 : e0_8 ∈ H := by
      have heq : e0_8 = vec44 0 1 4 + vec44 0 1 (-4) := by
        funext k; simp only [e0_8, vec44, Pi.add_apply]
        by_cases h0 : k = 0
        · simp [h0]
        · by_cases h1 : k = 1 <;> simp [h0, h1]
      rw [heq]
      exact H.add_mem (AddSubgroup.subset_closure (vec44_inLeech (by decide) (Or.inl rfl)))
        (AddSubgroup.subset_closure (vec44_inLeech (by decide) (Or.inr rfl)))
    have hrepr : x = (∑ i ∈ Finset.univ.erase (0 : Fin 24), a i • vec44 i 0 (-4)) + t • e0_8 := by
      funext k
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = 0
      · subst hk
        have hsum_er : ∑ i ∈ Finset.univ.erase (0 : Fin 24), a i * vec44 i 0 (-4) 0 =
            -4 * ∑ i ∈ Finset.univ.erase (0 : Fin 24), a i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
          simp [vec44, hi0.symm]; ring
        have ha_sum : a 0 + ∑ i ∈ Finset.univ.erase (0 : Fin 24), a i = 2 * t := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ 0), ht]
        rw [hsum_er]; simp only [e0_8, ↓reduceIte]
        have := ha 0; omega
      · have hsum_er : ∑ i ∈ Finset.univ.erase (0 : Fin 24), a i * vec44 i 0 (-4) k = 4 * a k := by
          rw [Finset.sum_eq_single k]
          · simp [vec44]; ring
          · intro i hi hik
            have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
            simp [vec44, Ne.symm hik, hk]
          · intro h; exact absurd (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) h
        rw [hsum_er]; simp [e0_8, hk, ha k]
    rw [hrepr]
    refine H.add_mem (H.sum_mem fun i hi => H.zsmul_mem ?_ _) (H.zsmul_mem he0_8 t)
    exact AddSubgroup.subset_closure (vec44_inLeech (Finset.mem_erase.1 hi).1 (Or.inr rfl))
  -- Step 2: Every `vecTwo c` for `c ∈ golayCode` is in `H`!
  have hrow_oct : ∀ i : Fin 12, i.val ≠ 0 → vecTwo (golayGenerator i) ∈ H := by
    intro i hi
    have hmem : golayGenerator i ∈ golayCode := by
      rw [golayCode_iff]; exact ⟨Pi.single i 1, by funext j; simp [golayEncode, Pi.single_apply]⟩
    have hwt : wt (golayGenerator i) = 8 := by
      have : golayGenerator i = maskToVec (golayRowMask i) := by
        funext j; exact (golayRowMask_bit i j).symm
      rw [this, ← pop24_eq_wt]; exact golay_rows_octad i hi
    exact AddSubgroup.subset_closure ⟨vecTwo_inLeech hmem, by rw [vecTwo_norm_sq, hwt]; norm_num⟩
  have hrow0 : vecTwo (golayGenerator 0) ∈ H := by
    let o0 : Fin 24 → ZMod 2 := golayGenerator 0 + golayGenerator 1
    have ho0_mem : o0 ∈ golayCode := by
      rw [golayCode_iff]
      refine ⟨natToVec12 3, ?_⟩
      funext j
      rw [← maskToVec_encodeMask]
      have : encodeMask 3 = golayRowMask 0 ^^^ golayRowMask 1 := by decide +kernel
      rw [this, maskToVec_xor, golayRowMask_bit, golayRowMask_bit]
      rfl
    have ho0_wt : wt o0 = 8 := by
      have heq : o0 = maskToVec (encodeMask 3) := by
        funext j
        have : encodeMask 3 = golayRowMask 0 ^^^ golayRowMask 1 := by decide +kernel
        rw [this, maskToVec_xor, golayRowMask_bit, golayRowMask_bit]; rfl
      rw [heq, ← pop24_eq_wt]; exact golay_octad0_enc
    have ho0_H : vecTwo o0 ∈ H :=
      AddSubgroup.subset_closure ⟨vecTwo_inLeech ho0_mem, by rw [vecTwo_norm_sq, ho0_wt]; norm_num⟩
    have h1_H : vecTwo (golayGenerator 1) ∈ H := hrow_oct 1 (by decide)
    -- `vecTwo (golayGenerator 0) = vecTwo o0 + vecTwo (golayGenerator 1) - (vecTwo o0 + vecTwo (golayGenerator 1) - vecTwo (golayGenerator 0))`
    let d := vecTwo (golayGenerator 0) - (vecTwo o0 + vecTwo (golayGenerator 1))
    have hd_L : InLeechInt d :=
      inLeechInt_sub (vecTwo_inLeech ((golayCode_iff _).2 ⟨Pi.single 0 1, by funext j; simp [golayEncode, Pi.single_apply]⟩))
        (inLeechInt_add (vecTwo_inLeech ho0_mem)
          (vecTwo_inLeech ((golayCode_iff _).2 ⟨Pi.single 1 1, by funext j; simp [golayEncode, Pi.single_apply]⟩)))
    have hd4 : ∀ j, 4 ∣ d j := by
      intro j
      simp only [d, Pi.sub_apply, Pi.add_apply, vecTwo, o0]
      rcases zmod2_cases (golayGenerator 0 j) with h0 | h0 <;>
        rcases zmod2_cases (golayGenerator 1 j) with h1 | h1 <;> simp [h0, h1] <;> decide
    have hd8 : 8 ∣ ∑ j : Fin 24, d j := by
      rcases hd_L with ⟨m, hm, hpar, _, hsum⟩
      have hm0 : m = 0 := by have := hpar 0; have := hd4 0; rcases hm with rfl | rfl <;> omega
      subst hm0; omega
    have heq : vecTwo (golayGenerator 0) = d + (vecTwo o0 + vecTwo (golayGenerator 1)) := by
      funext j; simp [d]
    rw [heq]
    exact H.add_mem (h4div d hd4 hd8) (H.add_mem ho0_H h1_H)
  have hrow_all : ∀ i : Fin 12, vecTwo (golayGenerator i) ∈ H := by
    intro i
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext hi
      subst this; exact hrow0
    · exact hrow_oct i hi
  have hvecTwo : ∀ c ∈ golayCode, vecTwo c ∈ H := by
    intro c hc
    rcases (golayCode_iff c).1 hc with ⟨u, rfl⟩
    let y : Fin 24 → ℤ := ∑ i : Fin 12, (u i).val • vecTwo (golayGenerator i)
    have hy_H : y ∈ H := H.sum_mem fun i _ => H.nsmul_mem (hrow_all i) _
    have hy_L : InLeechInt y := leechIntSubgroup.sum_mem fun i _ =>
      leechIntSubgroup.nsmul_mem (vecTwo_inLeech ((golayCode_iff _).2
        ⟨Pi.single i 1, by funext j; simp [golayEncode, Pi.single_apply]⟩)) _
    let d := vecTwo (golayEncode u) - y
    have hd_L : InLeechInt d := inLeechInt_sub (vecTwo_inLeech hc) hy_L
    have hd4 : ∀ j : Fin 24, 4 ∣ d j := by
      intro j
      -- Show `d j / 2 ≡ 0 (mod 2)`!
      have hdiv2 : ∀ v : Fin 24 → ℤ, (∀ k, 2 ∣ v k) → (4 ∣ v j ↔ (((v j / 2 : ℤ) : ZMod 2) = 0)) := by
        intro v hv; rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff]
        have := hv j; omega
      have h2d : ∀ k, 2 ∣ d k := by
        intro k
        simp only [d, y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        apply dvd_sub
        · simp only [vecTwo]; split_ifs <;> norm_num
        · exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (by simp only [vecTwo]; split_ifs <;> norm_num) _
      rw [hdiv2 d h2d]
      have hy_half : ((y j / 2 : ℤ) : ZMod 2) = golayEncode u j := by
        have hyj : y j = 2 * ∑ i : Fin 12, ((u i).val : ℤ) * (if golayGenerator i j = 1 then 1 else 0) := by
          simp only [y, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
          simp only [nsmul_eq_mul]
          apply Finset.sum_congr rfl; intro i _; simp only [vecTwo]; split_ifs <;> ring
        rw [hyj, Int.mul_ediv_cancel_left _ (by norm_num)]
        push_cast
        simp only [golayEncode]
        apply Finset.sum_congr rfl; intro i _
        rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (golayGenerator i j) with hg | hg <;>
          simp [hu, hg]
      have hc_half : ((vecTwo (golayEncode u) j / 2 : ℤ) : ZMod 2) = golayEncode u j := by
        simp only [vecTwo]; rcases zmod2_cases (golayEncode u j) with h | h <;> simp [h]
      have hd_half : ((d j / 2 : ℤ) : ZMod 2) = ((vecTwo (golayEncode u) j / 2 : ℤ) : ZMod 2) - ((y j / 2 : ℤ) : ZMod 2) := by
        have h1 : 2 ∣ vecTwo (golayEncode u) j := by simp only [vecTwo]; split_ifs <;> norm_num
        have h2 : 2 ∣ y j := by
          simp only [y, Finset.sum_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul]
          exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (by simp only [vecTwo]; split_ifs <;> norm_num) _
        have : d j / 2 = vecTwo (golayEncode u) j / 2 - y j / 2 := by
          simp only [d, Pi.sub_apply]; omega
        rw [this]; push_cast; rfl
      rw [hd_half, hc_half, hy_half, sub_self]
    have hd8 : 8 ∣ ∑ j : Fin 24, d j := by
      rcases hd_L with ⟨m, hm, hpar, _, hsum⟩
      have hm0 : m = 0 := by have := hpar 0; have := hd4 0; rcases hm with rfl | rfl <;> omega
      subst hm0; omega
    have heq : vecTwo (golayEncode u) = d + y := by funext j; simp [d]
    rw [heq]; exact H.add_mem (h4div d hd4 hd8) hy_H
  -- Step 3: Any even `x ∈ leechIntSubgroup` is in `H`, and any odd reduces by subtracting `vec31 0`!
  have heven : ∀ x : Fin 24 → ℤ, InLeechInt x → (∀ i, x i % 2 = 0) → x ∈ H := by
    intro x hx hpar0
    rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
    have hm0 : m = 0 := by have := hpar 0; have := hpar0 0; omega
    subst hm0
    let c : Fin 24 → ZMod 2 := fun i => (((x i - 0) / 2 : ℤ) : ZMod 2)
    let d := x - vecTwo c
    have hd_L : InLeechInt d := inLeechInt_sub ⟨0, Or.inl rfl, hpar, hcode, hsum⟩ (vecTwo_inLeech hcode)
    have hd4 : ∀ i, 4 ∣ d i := by
      intro i
      simp only [d, Pi.sub_apply, vecTwo]
      have h1 := hpar i
      rcases zmod2_cases (c i) with hc0 | hc1
      · simp only [hc0, zero_ne_one, ↓reduceIte, sub_zero]
        have : (((x i - 0) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := hc0
        rw [zmod2_intCast_eq_iff] at this; omega
      · simp only [hc1, ↓reduceIte]
        have : (((x i - 0) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := hc1
        rw [zmod2_intCast_eq_iff] at this; omega
    have hd8 : 8 ∣ ∑ i : Fin 24, d i := by
      rcases hd_L with ⟨m', hm', hpar', _, hsum'⟩
      have : m' = 0 := by have := hpar' 0; have := hd4 0; rcases hm' with rfl | rfl <;> omega
      subst this; omega
    have heq : x = d + vecTwo c := by funext i; simp [d]
    rw [heq]; exact H.add_mem (h4div d hd4 hd8) (hvecTwo c hcode)
  intro x hx
  rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
  rcases hm with rfl | rfl
  · exact heven x ⟨0, Or.inl rfl, hpar, hcode, hsum⟩ hpar
  · let x' := x - vec31 0
    have hx'_L : InLeechInt x' :=
      inLeechInt_sub ⟨1, Or.inr rfl, hpar, hcode, hsum⟩ (vec31_inLeech 0).1
    have hx'_even : ∀ i, x' i % 2 = 0 := by
      intro i; have := hpar i; simp only [x', Pi.sub_apply, vec31]; split_ifs <;> omega
    have heq : x = x' + vec31 0 := by funext i; simp [x']
    rw [heq]
    exact H.add_mem (heven x' hx'_L hx'_even) (AddSubgroup.subset_closure (vec31_inLeech 0))

/-- Strict convexity of Euclidean norm: the intersection of `convexHull ℝ S` with the sphere
`‖v‖² = r` equals `S` whenever `S` lies on that sphere. -/
private lemma sphere_inter_convexHull {S : Set Space} {r : ℝ}
    (hS : ∀ v ∈ S, ‖v‖ ^ 2 = r) :
    { v ∈ convexHull ℝ S | ‖v‖ ^ 2 = r } = S := by
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv_hull, hv_norm⟩
    rw [convexHull_eq] at hv_hull
    rcases hv_hull with ⟨ι, t, w, z, hw_nonneg, hw_sum, hz_mem, rfl⟩
    rw [Finset.centerMass_eq_of_sum_1 t z hw_sum] at hv_norm ⊢
    set v0 : Space := ∑ i ∈ t, w i • z i
    have hquad : ∑ i ∈ t, w i * ‖z i - v0‖ ^ 2 = 0 := by
      have hexp : ∀ i ∈ t, w i * ‖z i - v0‖ ^ 2 =
          w i * r - 2 * inner ℝ (w i • z i) v0 + w i * r := by
        intro i hi
        rw [norm_sub_sq_real, hS (z i) (hz_mem i hi), hv_norm, real_inner_smul_left]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner, hw_sum, one_mul]
      change r - 2 * inner ℝ v0 v0 + r = 0
      rw [real_inner_self_eq_norm_sq, hv_norm]
      ring
    have hall0 : ∀ i ∈ t, w i * ‖z i - v0‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw_nonneg i hi) (sq_nonneg _))).1 hquad
    have hex_pos : ∃ i ∈ t, w i ≠ 0 := by
      by_contra h
      push Not at h
      have : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero h
      linarith
    rcases hex_pos with ⟨i, hi, hwi⟩
    have hnorm0 : ‖z i - v0‖ ^ 2 = 0 := (mul_eq_zero.1 (hall0 i hi)).resolve_left hwi
    have hsub0 : z i - v0 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
    have heq : v0 = z i := (sub_eq_zero.1 hsub0).symm
    rw [heq]; exact hz_mem i hi
  · intro hv
    exact ⟨subset_convexHull ℝ S hv, hS v hv⟩

private lemma aut_polytope_iff_aut_vertices (g : Space ≃ₗᵢ[ℝ] Space) :
    g '' leechContactPolytope = leechContactPolytope ↔
    g '' leechContactVertices = leechContactVertices := by
  have hS : ∀ v ∈ leechContactVertices, ‖v‖ ^ 2 = 32 := fun _ hv => hv.2
  have hsph : { v ∈ leechContactPolytope | ‖v‖ ^ 2 = 32 } = leechContactVertices :=
    sphere_inter_convexHull hS
  constructor
  · intro hg
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hsph]
      refine ⟨?_, ?_⟩
      · rw [← hg]; exact ⟨x, subset_convexHull ℝ _ hx, rfl⟩
      · rw [g.norm_map]; exact hx.2
    · intro hy
      have hy_poly : y ∈ g '' leechContactPolytope := by
        rw [hg]; exact subset_convexHull ℝ _ hy
      rcases hy_poly with ⟨x, hx_poly, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [← hsph]
      exact ⟨hx_poly, by simpa [g.norm_map] using hy.2⟩
  · intro hg
    unfold leechContactPolytope
    have himg : g '' convexHull ℝ leechContactVertices = convexHull ℝ (g '' leechContactVertices) :=
      LinearMap.image_convexHull g.toLinearEquiv.toLinearMap leechContactVertices
    rw [himg, hg]

private lemma aut_vertices_iff_aut_lattice (g : Space ≃ₗᵢ[ℝ] Space) :
    g '' leechContactVertices = leechContactVertices ↔
    g '' leechLattice = leechLattice := by
  constructor
  · intro hg
    -- `g` maps `leechContactVertices` into `leechLattice`; since `leechLattice` is an additive subgroup
    -- generated by `leechContactVertices`, `g '' leechLattice ⊆ leechLattice` and same for `g.symm`!
    have hsub : ∀ f : Space ≃ₗᵢ[ℝ] Space,
        (∀ v ∈ leechContactVertices, f v ∈ leechLattice) →
        ∀ v ∈ leechLattice, f v ∈ leechLattice := by
      intro f hf v hv
      rcases (mem_leechLattice_iff v).1 hv with ⟨x, rfl, hx⟩
      have hmem := leechInt_span_contact x hx
      refine AddSubgroup.closure_induction
        (p := fun y _ => f (ofIntVec y) ∈ leechLattice) ?_ ?_ ?_ ?_ hmem
      · intro y hy
        apply hf
        refine ⟨ofIntVec_mem_leechLattice.2 hy.1, ?_⟩
        rw [ofIntVec_norm_sq, hy.2]; norm_num
      · rw [ofIntVec_zero, map_zero, ← ofIntVec_zero]
        exact ofIntVec_mem_leechLattice.2 inLeechInt_zero
      · intro a b _ _ ha hb
        rw [ofIntVec_add, map_add]
        rcases (mem_leechLattice_iff _).1 ha with ⟨ya, hya, hLa⟩
        rcases (mem_leechLattice_iff _).1 hb with ⟨yb, hyb, hLb⟩
        rw [hya, hyb, ← ofIntVec_add]
        exact ofIntVec_mem_leechLattice.2 (inLeechInt_add hLa hLb)
      · intro a _ ha
        rw [ofIntVec_neg, map_neg]
        rcases (mem_leechLattice_iff _).1 ha with ⟨ya, hya, hLa⟩
        rw [hya, ← ofIntVec_neg]
        exact ofIntVec_mem_leechLattice.2 (inLeechInt_neg hLa)
    have hfwd : ∀ v ∈ leechLattice, g v ∈ leechLattice :=
      hsub g (fun v hv => by
        have : g v ∈ g '' leechContactVertices := ⟨v, hv, rfl⟩
        rw [hg] at this; exact this.1)
    have hbwd : ∀ v ∈ leechLattice, g.symm v ∈ leechLattice :=
      hsub g.symm (fun v hv => by
        have : v ∈ g '' leechContactVertices := by rw [hg]; exact hv
        rcases this with ⟨u, hu, rfl⟩
        simpa using hu.1)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hfwd x hx
    · intro hy; exact ⟨g.symm y, hbwd y hy, g.apply_symm_apply y⟩
  · intro hg
    ext y
    constructor
    · rintro ⟨x, ⟨hxL, hxn⟩, rfl⟩
      refine ⟨?_, by rw [g.norm_map]; exact hxn⟩
      rw [← hg]; exact ⟨x, hxL, rfl⟩
    · rintro ⟨hyL, hyn⟩
      have hy_img : y ∈ g '' leechLattice := by rw [hg]; exact hyL
      rcases hy_img with ⟨x, hxL, rfl⟩
      exact ⟨x, ⟨hxL, by simpa [g.norm_map] using hyn⟩, rfl⟩

private lemma aut_polytope_iff_aut_lattice (g : Space ≃ₗᵢ[ℝ] Space) :
    g '' leechContactPolytope = leechContactPolytope ↔
    g '' leechLattice = leechLattice :=
  (aut_polytope_iff_aut_vertices g).trans (aut_vertices_iff_aut_lattice g)

private lemma baseSimplexVertices_norm_sq {v : Space} (hv : v ∈ baseSimplexVertices) :
    ‖v‖ ^ 2 = 32 := by
  rcases hv with (⟨i, j, hij, h⟩ | ⟨i, h⟩) | ⟨i, h⟩
  · have : v = ofIntVec (vec44 i j (-4)) := by
      ext k; rw [h k, ofIntVec_apply]; simp only [vec44]; split_ifs <;> norm_num
    rw [this, ofIntVec_norm_sq, (vec44_inLeech hij (Or.inr rfl)).2]; norm_num
  · have : v = ofIntVec (vec31 i) := by
      ext k; rw [h k, ofIntVec_apply]; simp only [vec31]; split_ifs <;> norm_num
    rw [this, ofIntVec_norm_sq, (vec31_inLeech i).2]; norm_num
  · have : v = -ofIntVec (vec31 i) := by
      ext k; rw [h k]; simp only [PiLp.neg_apply, ofIntVec_apply, vec31]; split_ifs <;> norm_num
    rw [this, norm_neg, ofIntVec_norm_sq, (vec31_inLeech i).2]; norm_num

private lemma image_baseExpandedSimplex_eq_iff (g h : Space ≃ₗᵢ[ℝ] Space) :
    g '' baseExpandedSimplex = h '' baseExpandedSimplex ↔
    g '' baseSimplexVertices = h '' baseSimplexVertices := by
  have hS : ∀ v ∈ baseSimplexVertices, ‖v‖ ^ 2 = 32 := fun _ hv => baseSimplexVertices_norm_sq hv
  have hgS : ∀ v ∈ g '' baseSimplexVertices, ‖v‖ ^ 2 = 32 := by
    rintro _ ⟨x, hx, rfl⟩; rw [g.norm_map]; exact hS x hx
  have hhS : ∀ v ∈ h '' baseSimplexVertices, ‖v‖ ^ 2 = 32 := by
    rintro _ ⟨x, hx, rfl⟩; rw [h.norm_map]; exact hS x hx
  have hgh : g '' baseExpandedSimplex = convexHull ℝ (g '' baseSimplexVertices) :=
    LinearMap.image_convexHull g.toLinearEquiv.toLinearMap baseSimplexVertices
  have hhh : h '' baseExpandedSimplex = convexHull ℝ (h '' baseSimplexVertices) :=
    LinearMap.image_convexHull h.toLinearEquiv.toLinearMap baseSimplexVertices
  constructor
  · intro heq
    rw [← sphere_inter_convexHull hgS, ← sphere_inter_convexHull hhS, ← hgh, ← hhh, heq]
  · intro heq
    rw [hgh, hhh, heq]

/-! ### Section 3: Stabilizer of `baseSimplexVertices`, Monomial Subgroup, and Fiber Size 2048 -/

/-- The Conway group `Co_0` as the subgroup of linear isometries preserving `leechLattice`. -/
def Co0 : Subgroup (Space ≃ₗᵢ[ℝ] Space) where
  carrier := { g | g '' leechLattice = leechLattice }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a ∘ b) '' leechLattice = leechLattice
    rw [Set.image_comp, hb, ha]
  inv_mem' {a} ha := by
    change a.symm '' leechLattice = leechLattice
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← ha] at hy
      rcases hy with ⟨z, hz, hzy⟩
      have : a.symm y = z := by rw [← hzy]; simp
      rw [this]; exact hz
    · intro hx
      refine ⟨a x, ?_, by simp⟩
      rw [← ha]; exact ⟨x, hx, rfl⟩

/-- The standard frame `F0 = {± 8 e_i : i ∈ Fin 24}`. -/
def F0 : Set Space :=
  { v | ∃ (i : Fin 24) (s : ℝ), (s = 8 ∨ s = -8) ∧ ∀ k, v k = if k = i then s else 0 }

/-- The `i`-th scaled basis vector `8 e_i`. -/
noncomputable def e8 (i : Fin 24) : Space :=
  WithLp.toLp 2 (fun k => if k = i then (8 : ℝ) else 0)

private lemma e8_mem_F0 (i : Fin 24) : e8 i ∈ F0 :=
  ⟨i, 8, Or.inl rfl, fun _ => rfl⟩

private lemma neg_e8_mem_F0 (i : Fin 24) : -e8 i ∈ F0 :=
  ⟨i, -8, Or.inr rfl, fun k => by simp only [PiLp.neg_apply, e8]; split_ifs <;> norm_num⟩

private lemma mem_F0_iff (v : Space) : v ∈ F0 ↔ ∃ i : Fin 24, v = e8 i ∨ v = -e8 i := by
  constructor
  · rintro ⟨i, s, rfl | rfl, h⟩
    · exact ⟨i, Or.inl (by ext k; exact h k)⟩
    · exact ⟨i, Or.inr (by ext k; rw [h k]; simp only [PiLp.neg_apply, e8]; split_ifs <;> norm_num)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact e8_mem_F0 i
    · exact neg_e8_mem_F0 i

/-- The monomial subgroup `Mon = Stab_{Co0}(F0)`. -/
def Mon : Subgroup (Space ≃ₗᵢ[ℝ] Space) where
  carrier := { g | g ∈ Co0 ∧ g '' F0 = F0 }
  one_mem' := ⟨Co0.one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨Co0.mul_mem ha.1 hb.1, by
    change (a ∘ b) '' F0 = F0; rw [Set.image_comp, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨Co0.inv_mem ha.1, by
    change a.symm '' F0 = F0
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← ha.2] at hy
      rcases hy with ⟨z, hz, hzy⟩
      rw [← hzy]; simpa using hz
    · intro hx; exact ⟨a x, by rw [← ha.2]; exact ⟨x, hx, rfl⟩, by simp⟩⟩

/-- The stabilizer `StabS0 = Stab_{Co0}(baseSimplexVertices)`. -/
def StabS0 : Subgroup (Space ≃ₗᵢ[ℝ] Space) where
  carrier := { g | g ∈ Co0 ∧ g '' baseSimplexVertices = baseSimplexVertices }
  one_mem' := ⟨Co0.one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨Co0.mul_mem ha.1 hb.1, by
    change (a ∘ b) '' baseSimplexVertices = baseSimplexVertices
    rw [Set.image_comp, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨Co0.inv_mem ha.1, by
    change a.symm '' baseSimplexVertices = baseSimplexVertices
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← ha.2] at hy
      rcases hy with ⟨z, hz, hzy⟩
      rw [← hzy]; simpa using hz
    · intro hx; exact ⟨a x, by rw [← ha.2]; exact ⟨x, hx, rfl⟩, by simp⟩⟩

/-- Centered vertices `qVec a` (`a : Fin 25`) of the regular `24`-simplex:
`qVec 0 = (4/5) • 1`, `qVec (succ i) = 4 e_i - (1/5) • 1`. -/
noncomputable def qVec (a : Fin 25) : Space :=
  Fin.cases
    (WithLp.toLp 2 (fun _ : Fin 24 => (4 / 5 : ℝ)))
    (fun i : Fin 24 => WithLp.toLp 2 (fun k : Fin 24 => (if k = i then (4 : ℝ) else 0) - 1 / 5))
    a

private lemma qVec_zero (k : Fin 24) : qVec 0 k = 4 / 5 := rfl

private lemma qVec_succ (i k : Fin 24) :
    qVec i.succ k = (if k = i then (4 : ℝ) else 0) - 1 / 5 := rfl

private lemma sum_qVec : ∑ a : Fin 25, qVec a = 0 := by
  ext k
  rw [Fin.sum_univ_succ, PiLp.add_apply, PiLp.zero_apply, space_sum_apply]
  simp only [qVec_zero, qVec_succ]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hite : ∑ i : Fin 24, (if k = i then (4 : ℝ) else 0) = 4 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hite]; norm_num

private lemma inner_qVec (a b : Fin 25) :
    inner ℝ (qVec a) (qVec b) = if a = b then (384 / 25 : ℝ) else -16 / 25 := by
  rw [space_inner]
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · simp only [qVec_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ↓reduceIte]
      norm_num
    · intro j
      simp only [qVec_zero, qVec_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ k ∈ Finset.univ.erase j, (4 / 5 : ℝ) * ((if k = j then (4 : ℝ) else 0) - 1 / 5) =
          23 * ((4 / 5 : ℝ) * (-1 / 5)) := by
        calc ∑ k ∈ Finset.univ.erase j, (4 / 5 : ℝ) * ((if k = j then (4 : ℝ) else 0) - 1 / 5)
            = ∑ _k ∈ Finset.univ.erase j, (4 / 5 : ℝ) * (-1 / 5) :=
              Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.1 hk).1]; ring
          _ = 23 * ((4 / 5 : ℝ) * (-1 / 5)) := by simp [Finset.card_erase_of_mem]
      rw [hrest]; simp; norm_num
  · intro i
    refine Fin.cases ?_ ?_ b
    · simp only [qVec_zero, qVec_succ, Fin.succ_ne_zero, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, ((if k = i then (4 : ℝ) else 0) - 1 / 5) * (4 / 5 : ℝ) =
          23 * ((-1 / 5 : ℝ) * (4 / 5)) := by
        calc ∑ k ∈ Finset.univ.erase i, ((if k = i then (4 : ℝ) else 0) - 1 / 5) * (4 / 5 : ℝ)
            = ∑ _k ∈ Finset.univ.erase i, (-1 / 5 : ℝ) * (4 / 5) :=
              Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.1 hk).1]; ring
          _ = 23 * ((-1 / 5 : ℝ) * (4 / 5)) := by simp [Finset.card_erase_of_mem]
      rw [hrest]; simp; norm_num
    · intro j
      simp only [qVec_succ, Fin.succ_inj]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i,
            ((if k = i then (4 : ℝ) else 0) - 1 / 5) * ((if k = i then (4 : ℝ) else 0) - 1 / 5) =
            23 * ((-1 / 5 : ℝ) * (-1 / 5)) := by
          calc _ = ∑ _k ∈ Finset.univ.erase i, (-1 / 5 : ℝ) * (-1 / 5) :=
                Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.1 hk).1]; ring
            _ = 23 * ((-1 / 5 : ℝ) * (-1 / 5)) := by simp [Finset.card_erase_of_mem]
        rw [hrest]; simp; norm_num
      · simp only [hij, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
            ((if k = i then (4 : ℝ) else 0) - 1 / 5) * ((if k = j then (4 : ℝ) else 0) - 1 / 5) =
            22 * ((-1 / 5 : ℝ) * (-1 / 5)) := by
          calc _ = ∑ _k ∈ (Finset.univ.erase i).erase j, (-1 / 5 : ℝ) * (-1 / 5) :=
                Finset.sum_congr rfl fun k hk => by
                  have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
                  have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
                  simp [hki, hkj]; ring
            _ = 22 * ((-1 / 5 : ℝ) * (-1 / 5)) := by
                have hc : ((Finset.univ.erase i).erase j).card = 22 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
                simp [hc]
        rw [hrest]; simp [hij, Ne.symm hij]; norm_num

private lemma inner_qVec_sub (a b c d : Fin 25) :
    inner ℝ (qVec a - qVec b) (qVec c - qVec d) =
      (if a = c then (16 : ℝ) else 0) - (if a = d then 16 else 0) -
      (if b = c then 16 else 0) + (if b = d then 16 else 0) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_qVec, inner_qVec, inner_qVec, inner_qVec]
  split_ifs <;> norm_num

private lemma qVec_sub_injective {a b c d : Fin 25} (hab : a ≠ b) (hcd : c ≠ d)
    (h : qVec a - qVec b = qVec c - qVec d) : a = c ∧ b = d := by
  have h32 : inner ℝ (qVec a - qVec b) (qVec c - qVec d) = 32 := by
    rw [h, inner_qVec_sub]
    simp [hcd, Ne.symm hcd]; norm_num
  rw [inner_qVec_sub] at h32
  by_cases hac : a = c <;> by_cases hbd : b = d
  · exact ⟨hac, hbd⟩
  · subst hac; simp only [↓reduceIte, hbd, hab] at h32; split_ifs at h32 <;> norm_num at h32
  · subst hbd; simp only [↓reduceIte, hac, hab] at h32; split_ifs at h32 <;> norm_num at h32
  · simp only [hac, hbd, ↓reduceIte] at h32; split_ifs at h32 <;> norm_num at h32

private lemma mem_baseSimplexVertices_iff (v : Space) :
    v ∈ baseSimplexVertices ↔ ∃ a b : Fin 25, a ≠ b ∧ v = qVec a - qVec b := by
  constructor
  · rintro ((⟨i, j, hij, h⟩ | ⟨i, h⟩) | ⟨i, h⟩)
    · refine ⟨i.succ, j.succ, fun heq => hij (Fin.succ_injective _ heq), ?_⟩
      ext k; rw [h k]; simp only [PiLp.sub_apply, qVec_succ]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]; norm_num
        · simp [hki, hkj]
    · refine ⟨0, i.succ, (Fin.succ_ne_zero i).symm, ?_⟩
      ext k; rw [h k]; simp only [PiLp.sub_apply, qVec_zero, qVec_succ]
      by_cases hki : k = i <;> simp [hki] <;> norm_num
    · refine ⟨i.succ, 0, Fin.succ_ne_zero i, ?_⟩
      ext k; rw [h k]; simp only [PiLp.sub_apply, qVec_zero, qVec_succ]
      by_cases hki : k = i <;> simp [hki] <;> norm_num
  · rintro ⟨a, b, hab, rfl⟩
    revert hab
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · intro hab; exact absurd rfl hab
      · intro j _
        left; right; refine ⟨j, fun k => ?_⟩
        simp only [PiLp.sub_apply, qVec_zero, qVec_succ]
        by_cases hkj : k = j <;> simp [hkj] <;> norm_num
    · intro i
      refine Fin.cases ?_ ?_ b
      · intro _; right; refine ⟨i, fun k => ?_⟩
        simp only [PiLp.sub_apply, qVec_zero, qVec_succ]
        by_cases hki : k = i <;> simp [hki] <;> norm_num
      · intro j hab
        have hij : i ≠ j := fun h => hab (congrArg Fin.succ h)
        left; left; refine ⟨i, j, hij, fun k => ?_⟩
        simp only [PiLp.sub_apply, qVec_succ]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm]; norm_num
          · simp [hki, hkj]

/-- Out-star `Pstar a = {qVec a - qVec b | b ≠ a}` and in-star `Nstar a = {qVec b - qVec a | b ≠ a}`. -/
def Pstar (a : Fin 25) : Set Space := { v | ∃ b : Fin 25, b ≠ a ∧ v = qVec a - qVec b }
def Nstar (a : Fin 25) : Set Space := { v | ∃ b : Fin 25, b ≠ a ∧ v = qVec b - qVec a }

private lemma Pstar_subset (a : Fin 25) : Pstar a ⊆ baseSimplexVertices := by
  rintro v ⟨b, hba, rfl⟩; exact (mem_baseSimplexVertices_iff _).2 ⟨a, b, hba.symm, rfl⟩

private lemma Nstar_subset (a : Fin 25) : Nstar a ⊆ baseSimplexVertices := by
  rintro v ⟨b, hba, rfl⟩; exact (mem_baseSimplexVertices_iff _).2 ⟨b, a, hba, rfl⟩

private lemma Pstar_ncard (a : Fin 25) : (Pstar a).ncard = 24 := by
  have heq : Pstar a = (fun b : Fin 25 => qVec a - qVec b) '' ((Finset.univ.erase a : Finset (Fin 25)) : Set (Fin 25)) := by
    ext v; simp [Pstar, eq_comm]
  rw [heq, Set.ncard_image_of_injOn]
  · rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  · intro b₁ hb₁ b₂ hb₂ h
    have h1 : a ≠ b₁ := (Finset.mem_erase.1 hb₁).1.symm
    have h2 : a ≠ b₂ := (Finset.mem_erase.1 hb₂).1.symm
    exact (qVec_sub_injective h1 h2 h).2

private lemma Nstar_ncard (a : Fin 25) : (Nstar a).ncard = 24 := by
  have heq : Nstar a = (fun b : Fin 25 => qVec b - qVec a) '' ((Finset.univ.erase a : Finset (Fin 25)) : Set (Fin 25)) := by
    ext v; simp [Nstar, eq_comm]
  rw [heq, Set.ncard_image_of_injOn]
  · rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  · intro b₁ hb₁ b₂ hb₂ h
    have h1 : b₁ ≠ a := (Finset.mem_erase.1 hb₁).1
    have h2 : b₂ ≠ a := (Finset.mem_erase.1 hb₂).1
    exact (qVec_sub_injective h1 h2 h).1

private lemma Pstar_finite (a : Fin 25) : (Pstar a).Finite := by
  have heq : Pstar a = (fun b : Fin 25 => qVec a - qVec b) '' ((Finset.univ.erase a : Finset (Fin 25)) : Set (Fin 25)) := by
    ext v; simp [Pstar, eq_comm]
  rw [heq]; exact Set.Finite.image _ (Finset.finite_toSet _)

private lemma Nstar_finite (a : Fin 25) : (Nstar a).Finite := by
  have heq : Nstar a = (fun b : Fin 25 => qVec b - qVec a) '' ((Finset.univ.erase a : Finset (Fin 25)) : Set (Fin 25)) := by
    ext v; simp [Nstar, eq_comm]
  rw [heq]; exact Set.Finite.image _ (Finset.finite_toSet _)

/-- Classification of 24-cliques of mutual inner product `16` in `baseSimplexVertices`. -/
private lemma clique24_eq_star {C : Set Space} (hCsub : C ⊆ baseSimplexVertices)
    (hCfin : C.Finite) (hCcard : C.ncard = 24)
    (hCip : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → inner ℝ u v = 16) :
    ∃ a : Fin 25, C = Pstar a ∨ C = Nstar a := by
  have hne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hne with ⟨v0, hv0⟩
  rcases (mem_baseSimplexVertices_iff v0).1 (hCsub hv0) with ⟨a, b, hab, rfl⟩
  -- Every `w ∈ C` lies in `Pstar a ∪ Nstar b`!
  have hmem_union : ∀ w ∈ C, w ∈ Pstar a ∨ w ∈ Nstar b := by
    intro w hw
    by_cases hweq : w = qVec a - qVec b
    · left; exact ⟨b, hab.symm, hweq⟩
    · have hip := hCip _ hv0 _ hw (Ne.symm hweq)
      rcases (mem_baseSimplexVertices_iff w).1 (hCsub hw) with ⟨c, d, hcd, rfl⟩
      rw [inner_qVec_sub] at hip
      by_cases hac : a = c
      · left; subst hac; exact ⟨d, hcd.symm, rfl⟩
      · by_cases hbd : b = d
        · right; subst hbd; exact ⟨c, hcd, rfl⟩
        · exfalso; simp only [hac, hbd, ↓reduceIte] at hip; split_ifs at hip <;> norm_num at hip
  -- Cannot contain both an element of `Pstar a \ {v0}` and an element of `Nstar b \ {v0}`!
  have hno_both : ∀ u ∈ C, u ∈ Pstar a → u ≠ qVec a - qVec b →
      ∀ w ∈ C, w ∈ Nstar b → w ≠ qVec a - qVec b → False := by
    rintro u hu ⟨c, hca, rfl⟩ hune w hw ⟨d, hdb, rfl⟩ hwne
    have hcb : c ≠ b := fun h => hune (by subst h; rfl)
    have hda : d ≠ a := fun h => hwne (by subst h; rfl)
    have huw : qVec a - qVec c ≠ qVec d - qVec b := fun h =>
      hda (qVec_sub_injective hca.symm hdb h).1.symm
    have hip := hCip _ hu _ hw huw
    rw [inner_qVec_sub] at hip
    simp only [Ne.symm hda, hab, hcb, ↓reduceIte] at hip
    split_ifs at hip <;> norm_num at hip
  by_cases hexP : ∃ u ∈ C, u ∈ Pstar a ∧ u ≠ qVec a - qVec b
  · rcases hexP with ⟨u, huC, huP, hune⟩
    have hsubP : C ⊆ Pstar a := by
      intro w hw
      rcases hmem_union w hw with hwP | hwN
      · exact hwP
      · by_cases hw0 : w = qVec a - qVec b
        · exact ⟨b, hab.symm, hw0⟩
        · exact absurd (hno_both u huC huP hune w hw hwN hw0) id
    exact ⟨a, Or.inl (Set.eq_of_subset_of_ncard_le hsubP (by rw [hCcard, Pstar_ncard]) (Pstar_finite a))⟩
  · push Not at hexP
    have hsubN : C ⊆ Nstar b := by
      intro w hw
      rcases hmem_union w hw with hwP | hwN
      · have hw0 := hexP w hw hwP
        exact ⟨a, hab, hw0⟩
      · exact hwN
    exact ⟨b, Or.inr (Set.eq_of_subset_of_ncard_le hsubN (by rw [hCcard, Nstar_ncard]) (Nstar_finite b))⟩

/-- Every `g ∈ StabS0` acts on `qVec` as `ε • (qVec ∘ σ)` for `ε ∈ {±1}` and `σ : Equiv.Perm (Fin 25)`. -/
private lemma stabS0_action {g : Space ≃ₗᵢ[ℝ] Space} (hg : g ∈ StabS0) :
    ∃ (ε : ℝ) (σ : Equiv.Perm (Fin 25)), (ε = 1 ∨ ε = -1) ∧
      ∀ a : Fin 25, g (qVec a) = ε • qVec (σ a) := by
  have hstar : ∀ a : Fin 25, ∃ c : Fin 25, g '' Pstar a = Pstar c ∨ g '' Pstar a = Nstar c := by
    intro a
    apply clique24_eq_star
    · rw [← hg.2]; exact Set.image_mono (Pstar_subset a)
    · exact (Pstar_finite a).image g
    · rw [Set.ncard_image_of_injective _ g.injective, Pstar_ncard]
    · rintro _ ⟨u, ⟨b₁, hb₁, rfl⟩, rfl⟩ _ ⟨v, ⟨b₂, hb₂, rfl⟩, rfl⟩ hne
      rw [g.inner_map_map, inner_qVec_sub]
      have hbne : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
      simp [hb₁.symm, hb₂.symm, hb₁, hb₂, hbne]
  have hPdisj : ∀ a b : Fin 25, a ≠ b → Disjoint (Pstar a) (Pstar b) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro v ⟨c, hca, rfl⟩ ⟨d, hdb, h⟩
    exact hab (qVec_sub_injective hca.symm hdb.symm h).1
  have hNdisj : ∀ a b : Fin 25, a ≠ b → Disjoint (Nstar a) (Nstar b) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro v ⟨c, hca, rfl⟩ ⟨d, hdb, h⟩
    exact hab (qVec_sub_injective hca hdb h).2
  have hPN_inter : ∀ a b : Fin 25, a ≠ b → Pstar a ∩ Nstar b = {qVec a - qVec b} := by
    intro a b hab
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨c, hca, rfl⟩, ⟨d, hdb, h⟩⟩
      have := qVec_sub_injective hca.symm hdb h
      rw [this.2]
    · rintro rfl; exact ⟨⟨b, hab.symm, rfl⟩, ⟨a, hab, rfl⟩⟩
  have hPN_disj_iff : ∀ a b : Fin 25, Disjoint (Pstar a) (Nstar b) ↔ a = b := by
    intro a b
    constructor
    · intro hd
      by_contra hab
      have : qVec a - qVec b ∈ Pstar a ∩ Nstar b := by rw [hPN_inter a b hab]; rfl
      exact Set.disjoint_left.1 hd this.1 this.2
    · rintro rfl
      rw [Set.disjoint_left]
      rintro v ⟨c, hca, rfl⟩ ⟨d, hda, h⟩
      exact hca (qVec_sub_injective hca.symm hda h).2
  -- Cannot mix `Pstar` and `Nstar` images!
  have hno_mix : ∀ a b c d : Fin 25, g '' Pstar a = Pstar c → g '' Pstar b = Nstar d → False := by
    intro a b c d ha hb
    have hab : a ≠ b := by
      intro h; subst h
      have hcd : Pstar c = Nstar d := ha.symm.trans hb
      have hsub : Pstar c ∩ Nstar d = Pstar c := by rw [← hcd, Set.inter_self]
      by_cases hcd' : c = d
      · subst hcd'
        have hemp : Pstar c = ∅ := by
          rw [← hsub]; exact Set.disjoint_iff_inter_eq_empty.1 ((hPN_disj_iff c c).2 rfl)
        have h24 := Pstar_ncard c
        rw [hemp, Set.ncard_empty] at h24; omega
      · have h1 := Pstar_ncard c
        rw [← hsub, hPN_inter c d hcd', Set.ncard_singleton] at h1; omega
    have hdisj_cd : Disjoint (Pstar c) (Nstar d) := by
      rw [← ha, ← hb]
      exact Set.disjoint_image_of_injective g.injective (hPdisj a b hab)
    have hcd : c = d := (hPN_disj_iff c d).1 hdisj_cd
    subst hcd
    -- Pick a third index `e ≠ a, b`
    have hex_e : ∃ e : Fin 25, e ≠ a ∧ e ≠ b := by
      have hlt : ({a, b} : Finset (Fin 25)).card < (Finset.univ : Finset (Fin 25)).card := by
        calc ({a, b} : Finset (Fin 25)).card ≤ 2 := Finset.card_le_two
          _ < 25 := by norm_num
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨e, _, he⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact ⟨e, he⟩
    rcases hex_e with ⟨e, hea, heb⟩
    rcases hstar e with ⟨f, hf | hf⟩
    · have hfc : f = c := (hPN_disj_iff f c).1 (by
        rw [← hf, ← hb]; exact Set.disjoint_image_of_injective g.injective (hPdisj e b heb))
      subst hfc
      have hdisj_self : Disjoint (Pstar f) (Pstar f) := by
        have hd := Set.disjoint_image_of_injective g.injective (hPdisj e a hea)
        rwa [hf, ha] at hd
      have hne : (Pstar f).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [Pstar_ncard]; norm_num)
      rcases hne with ⟨v, hv⟩; exact Set.disjoint_left.1 hdisj_self hv hv
    · have hfc : c = f := (hPN_disj_iff c f).1 (by
        rw [← ha, ← hf]; exact Set.disjoint_image_of_injective g.injective (hPdisj a e hea.symm))
      subst hfc
      have hdisj_self : Disjoint (Nstar c) (Nstar c) := by
        have hd := Set.disjoint_image_of_injective g.injective (hPdisj b e heb.symm)
        rwa [hb, hf] at hd
      have hne : (Nstar c).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [Nstar_ncard]; norm_num)
      rcases hne with ⟨v, hv⟩; exact Set.disjoint_left.1 hdisj_self hv hv
  -- Helper: `g '' Nstar a = - (g '' Pstar a)`
  have hneg_star : ∀ a : Fin 25, Nstar a = (fun v => -v) '' Pstar a := by
    intro a; ext v; simp only [Nstar, Pstar, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨b, hba, rfl⟩; exact ⟨qVec a - qVec b, ⟨b, hba, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨b, hba, rfl⟩, rfl⟩; exact ⟨b, hba, by abel⟩
  have hneg_P : ∀ a : Fin 25, Pstar a = (fun v => -v) '' Nstar a := by
    intro a; rw [hneg_star, ← Set.image_comp]; simp
  rcases hstar 0 with ⟨c0, hc0 | hc0⟩
  · -- Positive case (`ε = 1`)
    have hallP : ∀ a : Fin 25, ∃ c : Fin 25, g '' Pstar a = Pstar c := by
      intro a
      rcases hstar a with ⟨c, hc | hc⟩
      · exact ⟨c, hc⟩
      · exact absurd (hno_mix 0 a c0 c hc0 hc) id
    choose f hf using hallP
    have hfinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hd : Disjoint (Pstar (f a)) (Pstar (f b)) := by
        rw [← hf a, ← hf b]; exact Set.disjoint_image_of_injective g.injective (hPdisj a b hne)
      rw [hab] at hd
      rcases Set.nonempty_of_ncard_ne_zero (by rw [Pstar_ncard]; norm_num : (Pstar (f b)).ncard ≠ 0) with ⟨v, hv⟩
      exact Set.disjoint_left.1 hd hv hv
    let σ : Equiv.Perm (Fin 25) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
    have hσf : ∀ a, σ a = f a := fun _ => rfl
    have hN : ∀ b : Fin 25, g '' Nstar b = Nstar (σ b) := by
      intro b
      rw [hneg_star b, ← Set.image_comp]
      have hcomp : (⇑g ∘ fun v => -v) = (fun v => -v) ∘ ⇑g := by funext v; simp
      rw [hcomp, Set.image_comp, hf b, ← hneg_star]; rfl
    have hsub : ∀ a b : Fin 25, g (qVec a - qVec b) = qVec (σ a) - qVec (σ b) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hmem : g (qVec a - qVec b) ∈ g '' (Pstar a ∩ Nstar b) :=
          ⟨qVec a - qVec b, by rw [hPN_inter a b hab]; rfl, rfl⟩
        rw [Set.image_inter g.injective, hf a, ← hσf a, hN b,
          hPN_inter (σ a) (σ b) (fun h => hab (σ.injective h))] at hmem
        exact Set.mem_singleton_iff.1 hmem
    refine ⟨1, σ, Or.inl rfl, fun a => ?_⟩
    have hsum : (25 : ℝ) • g (qVec a) = (25 : ℝ) • qVec (σ a) := by
      have h1 : ∑ b : Fin 25, g (qVec a - qVec b) = (25 : ℝ) • g (qVec a) := by
        simp_rw [map_sub, Finset.sum_sub_distrib, ← map_sum, sum_qVec, map_zero, sub_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      have h2 : ∑ b : Fin 25, (qVec (σ a) - qVec (σ b)) = (25 : ℝ) • qVec (σ a) := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp σ qVec, sum_qVec, sub_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      rw [← h1, ← h2]
      exact Finset.sum_congr rfl fun b _ => hsub a b
    have h25 : (25 : ℝ) ≠ 0 := by norm_num
    simpa using smul_right_injective Space h25 hsum
  · -- Negative case (`ε = -1`)
    have hallN : ∀ a : Fin 25, ∃ c : Fin 25, g '' Pstar a = Nstar c := by
      intro a
      rcases hstar a with ⟨c, hc | hc⟩
      · exact absurd (hno_mix a 0 c c0 hc hc0) id
      · exact ⟨c, hc⟩
    choose f hf using hallN
    have hfinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hd : Disjoint (Nstar (f a)) (Nstar (f b)) := by
        rw [← hf a, ← hf b]; exact Set.disjoint_image_of_injective g.injective (hPdisj a b hne)
      rw [hab] at hd
      rcases Set.nonempty_of_ncard_ne_zero (by rw [Nstar_ncard]; norm_num : (Nstar (f b)).ncard ≠ 0) with ⟨v, hv⟩
      exact Set.disjoint_left.1 hd hv hv
    let σ : Equiv.Perm (Fin 25) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
    have hσf : ∀ a, σ a = f a := fun _ => rfl
    have hN : ∀ b : Fin 25, g '' Nstar b = Pstar (σ b) := by
      intro b
      rw [hneg_star b, ← Set.image_comp]
      have hcomp : (⇑g ∘ fun v => -v) = (fun v => -v) ∘ ⇑g := by funext v; simp
      rw [hcomp, Set.image_comp, hf b, ← hneg_P]; rfl
    have hsub : ∀ a b : Fin 25, g (qVec a - qVec b) = -(qVec (σ a) - qVec (σ b)) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hmem : g (qVec a - qVec b) ∈ g '' (Pstar a ∩ Nstar b) :=
          ⟨qVec a - qVec b, by rw [hPN_inter a b hab]; rfl, rfl⟩
        rw [Set.image_inter g.injective, hf a, ← hσf a, hN b, Set.inter_comm,
          hPN_inter (σ b) (σ a) (fun h => hab (σ.injective h.symm))] at hmem
        have := Set.mem_singleton_iff.1 hmem
        rw [this]; abel
    refine ⟨-1, σ, Or.inr rfl, fun a => ?_⟩
    have hsum : (25 : ℝ) • g (qVec a) = (25 : ℝ) • ((-1 : ℝ) • qVec (σ a)) := by
      have h1 : ∑ b : Fin 25, g (qVec a - qVec b) = (25 : ℝ) • g (qVec a) := by
        simp_rw [map_sub, Finset.sum_sub_distrib, ← map_sum, sum_qVec, map_zero, sub_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      have h2 : ∑ b : Fin 25, -(qVec (σ a) - qVec (σ b)) = (25 : ℝ) • ((-1 : ℝ) • qVec (σ a)) := by
        simp_rw [neg_sub, Finset.sum_sub_distrib, Equiv.sum_comp σ qVec, sum_qVec, zero_sub,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, neg_one_smul, smul_neg]
        rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      rw [← h1, ← h2]
      exact Finset.sum_congr rfl fun b _ => hsub a b
    exact smul_right_injective Space (by norm_num : (25 : ℝ) ≠ 0) hsum

/-- Key obstruction: any `g ∈ StabS0` fixes the special vertex `0` of the regular 24-simplex,
hence `StabS0 ≤ Mon`. -/
private lemma stabS0_le_Mon : StabS0 ≤ Mon := by
  intro g hg
  refine ⟨hg.1, ?_⟩
  rcases stabS0_action hg with ⟨ε, σ, hε, hact⟩
  -- Prove `σ 0 = 0` via the half-integer obstruction on `4 e_i + 4 e_j = q_i + q_j + (1/2) q_0`!
  have hσ0 : σ 0 = 0 := by
    by_contra hne0
    -- Write `σ 0 = k.succ`
    have h0_pos : 0 < (σ 0).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
    let k : Fin 24 := ⟨(σ 0).val - 1, by omega⟩
    have hk_eq : σ 0 = k.succ := Fin.ext (by simp [k]; omega)
    -- Pick two distinct `i, j : Fin 24` with `σ i.succ ≠ 0` and `σ j.succ ≠ 0`
    let bad : Finset (Fin 24) := Finset.univ.filter fun i : Fin 24 => σ i.succ = 0
    have hbad_le : bad.card ≤ 1 := by
      apply Finset.card_le_one.2
      intro i hi j hj
      exact Fin.succ_injective _ (σ.injective ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm))
    have hgood_ge : 2 ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ bad).card) with ⟨i, hi, j, hj, hij⟩
    have hi0 : σ i.succ ≠ 0 := by
      have := (Finset.mem_sdiff.1 hi).2; simpa [bad] using this
    have hj0 : σ j.succ ≠ 0 := by
      have := (Finset.mem_sdiff.1 hj).2; simpa [bad] using this
    let a : Fin 24 := ⟨(σ i.succ).val - 1, by have := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega⟩
    let b : Fin 24 := ⟨(σ j.succ).val - 1, by have := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h)); omega⟩
    have ha_eq : σ i.succ = a.succ := Fin.ext (by have := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); simp [a]; omega)
    have hb_eq : σ j.succ = b.succ := Fin.ext (by have := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h)); simp [b]; omega)
    -- Express `ofIntVec (vec44 i j 4) = qVec i.succ + qVec j.succ + (1/2 : ℝ) • qVec 0`
    have hvec : ofIntVec (vec44 i j 4) = qVec i.succ + qVec j.succ + (1 / 2 : ℝ) • qVec 0 := by
      ext m
      simp only [ofIntVec_apply, vec44, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qVec_succ, qVec_zero]
      by_cases hmi : m = i
      · subst hmi; simp [hij]; norm_num
      · by_cases hmj : m = j
        · subst hmj; simp [hij.symm]; norm_num
        · simp [hmi, hmj]; norm_num
    have hmemL : g (ofIntVec (vec44 i j 4)) ∈ leechLattice := by
      rw [← hg.1]
      exact ⟨ofIntVec (vec44 i j 4), ofIntVec_mem_leechLattice.2 (vec44_inLeech hij (Or.inl rfl)).1, rfl⟩
    rcases (mem_leechLattice_iff _).1 hmemL with ⟨y, hy, _⟩
    -- Pick `m : Fin 24` outside `{a, b, k}`
    have hlt3 : ({a, b, k} : Finset (Fin 24)).card < (Finset.univ : Finset (Fin 24)).card := by
      have h1 : ({a, b, k} : Finset (Fin 24)).card ≤ 3 := by
        calc ({a, b, k} : Finset (Fin 24)).card ≤ ({b, k} : Finset (Fin 24)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt3 with ⟨m, _, hm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hm with ⟨hma, hmb, hmk⟩
    have hcoord : (y m : ℝ) = ε * (-1 / 2 : ℝ) := by
      have hm_eq := congrFun (congrArg WithLp.ofLp hy) m
      rw [hvec, map_add, map_add, map_smul, hact i.succ, hact j.succ, hact 0, ha_eq, hb_eq, hk_eq] at hm_eq
      simp only [ofIntVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qVec_succ,
        hma, hmb, hmk, ↓reduceIte] at hm_eq
      linarith
    -- `y m : ℤ` cannot be `±1/2`!
    rcases hε with rfl | rfl
    · have h1 : ((2 * y m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : 2 * y m = -1 := Int.cast_injective h1
      omega
    · have h1 : ((2 * y m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : 2 * y m = 1 := Int.cast_injective h1
      omega
  -- Now `σ 0 = 0`, so `g (e8 i) = ε • e8 (π i)`!
  have hge8 : ∀ i : Fin 24, ∃ j : Fin 24, g (e8 i) = ε • e8 j := by
    intro i
    have hne : σ i.succ ≠ 0 := fun h => Fin.succ_ne_zero i (σ.injective (h.trans hσ0.symm))
    let j : Fin 24 := ⟨(σ i.succ).val - 1, by have := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)); omega⟩
    have hj_eq : σ i.succ = j.succ := Fin.ext (by have := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)); simp [j]; omega)
    refine ⟨j, ?_⟩
    have he8_q : e8 i = (2 : ℝ) • qVec i.succ + (1 / 2 : ℝ) • qVec 0 := by
      ext k
      simp only [e8, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qVec_succ, qVec_zero]
      by_cases hki : k = i <;> simp [hki] <;> norm_num
    have he8_j : e8 j = (2 : ℝ) • qVec j.succ + (1 / 2 : ℝ) • qVec 0 := by
      ext k
      simp only [e8, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qVec_succ, qVec_zero]
      by_cases hkj : k = j <;> simp [hkj] <;> norm_num
    rw [he8_q, map_add, map_smul, map_smul, hact i.succ, hact 0, hj_eq, hσ0, he8_j]
    rw [smul_add, smul_comm (2 : ℝ) ε, smul_comm (1 / 2 : ℝ) ε]
  -- Deduce `g '' F0 = F0` (by `g '' F0 ⊆ F0` and same finite cardinality 48)
  have hsubF0 : g '' F0 ⊆ F0 := by
    rintro _ ⟨v, hv, rfl⟩
    rcases (mem_F0_iff v).1 hv with ⟨i, rfl | rfl⟩
    · rcases hge8 i with ⟨j, hj⟩
      rw [hj]; rcases hε with rfl | rfl
      · simpa using e8_mem_F0 j
      · simpa using neg_e8_mem_F0 j
    · rw [map_neg]
      rcases hge8 i with ⟨j, hj⟩
      rw [hj]; rcases hε with rfl | rfl
      · simpa using neg_e8_mem_F0 j
      · simpa using e8_mem_F0 j
  have hF0_fin : F0.Finite := by
    have heq : F0 = (fun i : Fin 24 => e8 i) '' Set.univ ∪ (fun i : Fin 24 => -e8 i) '' Set.univ := by
      ext v; simp only [mem_F0_iff, Set.mem_union, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl | rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr rfl⟩
    rw [heq]; exact (Set.finite_univ.image _).union (Set.finite_univ.image _)
  exact Set.eq_of_subset_of_ncard_le hsubF0
    (by rw [Set.ncard_image_of_injective _ g.injective]) hF0_fin

/-- Diagonal sign-flip linear isometry on `Space` supported on `c : Fin 24 → ZMod 2`. -/
noncomputable def diagFlip (c : Fin 24 → ZMod 2) : Space ≃ₗᵢ[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := fun v => WithLp.toLp 2 (fun i => if c i = 1 then -v i else v i)
        invFun := fun v => WithLp.toLp 2 (fun i => if c i = 1 then -v i else v i)
        map_add' := fun u v => by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun r v => by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
        left_inv := fun v => by ext i; dsimp; split_ifs <;> ring
        right_inv := fun v => by ext i; dsimp; split_ifs <;> ring }
    norm_map' := fun v => by
      change ‖WithLp.toLp 2 (fun i => if c i = 1 then -v i else v i)‖ = ‖v‖
      have hsq : ‖WithLp.toLp 2 (fun i => if c i = 1 then -v i else v i)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [space_norm_sq, space_norm_sq]
        apply Finset.sum_congr rfl; intro i _; dsimp; split_ifs <;> ring
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => if c i = 1 then -v i else v i)), norm_nonneg v] }

private lemma diagFlip_apply (c : Fin 24 → ZMod 2) (v : Space) (i : Fin 24) :
    diagFlip c v i = if c i = 1 then -v i else v i := rfl

private lemma diagFlip_mul (c₁ c₂ : Fin 24 → ZMod 2) :
    diagFlip c₁ * diagFlip c₂ = diagFlip (c₁ + c₂) := by
  ext v i
  change diagFlip c₁ (diagFlip c₂ v) i = diagFlip (c₁ + c₂) v i
  simp only [diagFlip_apply, Pi.add_apply]
  rcases zmod2_cases (c₁ i) with h1 | h1 <;> rcases zmod2_cases (c₂ i) with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h1, h2, this]

private lemma diagFlip_inv (c : Fin 24 → ZMod 2) : (diagFlip c)⁻¹ = diagFlip c := by
  apply inv_eq_of_mul_eq_one_left
  rw [diagFlip_mul]
  ext v i
  have h0 : (c + c) i = 0 := by
    simp only [Pi.add_apply]; rcases zmod2_cases (c i) with h | h <;> simp [h] <;> decide
  simp [diagFlip_apply, h0]

private lemma diagFlip_mem_Mon {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    diagFlip c ∈ Mon := by
  have hL : ∀ x : Fin 24 → ℤ, InLeechInt x →
      InLeechInt (fun i => if c i = 1 then -x i else x i) := by
    intro x ⟨m, hm, hpar, hcode, hsum⟩
    let cx : Fin 24 → ZMod 2 := fun i => (((x i - m) / 2 : ℤ) : ZMod 2)
    have hdiff_sum : ∑ i : Fin 24, (if c i = 1 then -x i else x i) =
        (∑ i : Fin 24, x i) - 2 * ∑ i : Fin 24, (if c i = 1 then x i else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have horth_int : (∑ i : Fin 24, if c i = 1 ∧ cx i = 1 then (1 : ℤ) else 0) % 2 = 0 := by
      have horth : ∑ j : Fin 24, c j * cx j = 0 := golayCode_orth hc hcode
      have hcast : ((∑ i : Fin 24, if c i = 1 ∧ cx i = 1 then (1 : ℤ) else 0 : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sum, ← horth]
        apply Finset.sum_congr rfl; intro i _
        rcases zmod2_cases (c i) with h1 | h1 <;> rcases zmod2_cases (cx i) with h2 | h2 <;>
          simp [h1, h2]
      rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff] at hcast
      simpa using hcast
    rcases hm with rfl | rfl
    · refine ⟨0, Or.inl rfl, fun i => by dsimp; have := hpar i; split_ifs <;> omega, ?_, ?_⟩
      · have heq : (fun i : Fin 24 => ((((if c i = 1 then -x i else x i) - 0) / 2 : ℤ) : ZMod 2)) = cx := by
          funext i; rw [zmod2_intCast_eq_iff]
          have := hpar i; split_ifs <;> omega
        rw [heq]; exact hcode
      · -- `∑_{c i = 1} x i ≡ 2 * #{c i = 1 ∧ cx i = 1} ≡ 0 (mod 4)`!
        have hmod4 : (∑ i : Fin 24, if c i = 1 then x i else 0) % 4 = 0 := by
          have hterm : ∀ i : Fin 24,
              ((if c i = 1 then x i else 0) - 2 * (if c i = 1 ∧ cx i = 1 then (1 : ℤ) else 0)) % 4 = 0 := by
            intro i
            have hi := hpar i
            by_cases hci : c i = 1
            · rcases zmod2_cases (cx i) with h2 | h2
              · have : (((x i - 0) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := h2
                rw [zmod2_intCast_eq_iff] at this
                simp only [hci, h2, zero_ne_one, and_false, ↓reduceIte]; omega
              · have : (((x i - 0) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := h2
                rw [zmod2_intCast_eq_iff] at this
                simp only [hci, h2, and_self, ↓reduceIte]; omega
            · simp [hci]
          have hsub4 : 4 ∣ ∑ i : Fin 24, ((if c i = 1 then x i else 0) -
              2 * (if c i = 1 ∧ cx i = 1 then (1 : ℤ) else 0)) :=
            Finset.dvd_sum fun i _ => Int.dvd_of_emod_eq_zero (hterm i)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsub4
          omega
        rw [hdiff_sum]; omega
    · refine ⟨1, Or.inr rfl, fun i => by dsimp; have := hpar i; split_ifs <;> omega, ?_, ?_⟩
      · have heq : (fun i : Fin 24 => ((((if c i = 1 then -x i else x i) - 1) / 2 : ℤ) : ZMod 2)) = cx + c := by
          funext i
          simp only [Pi.add_apply]
          have hi := hpar i
          by_cases hci : c i = 1
          · simp only [hci, ↓reduceIte]
            have h1 : cx i + 1 = ((((x i - 1) / 2 + 1 : ℤ)) : ZMod 2) := by push_cast; rfl
            rw [h1, zmod2_intCast_eq_iff]; omega
          · have hc0 : c i = 0 := (zmod2_cases (c i)).resolve_right hci
            simp [hci, hc0, cx]
        rw [heq]; exact golayCode_add hcode hc
      · -- `∑_{c i = 1} x i ≡ wt c + 2 * #{c i = 1 ∧ cx i = 1} ≡ 0 (mod 4)`!
        have hmod4 : (∑ i : Fin 24, if c i = 1 then x i else 0) % 4 = 0 := by
          have hterm : ∀ i : Fin 24,
              ((if c i = 1 then x i else 0) -
                (if c i = 1 then (1 : ℤ) else 0) -
                2 * (if c i = 1 ∧ cx i = 1 then (1 : ℤ) else 0)) % 4 = 0 := by
            intro i
            have hi := hpar i
            by_cases hci : c i = 1
            · rcases zmod2_cases (cx i) with h2 | h2
              · have : (((x i - 1) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := h2
                rw [zmod2_intCast_eq_iff] at this
                simp only [hci, h2, zero_ne_one, and_false, ↓reduceIte]; omega
              · have : (((x i - 1) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := h2
                rw [zmod2_intCast_eq_iff] at this
                simp only [hci, h2, and_self, ↓reduceIte]; omega
            · simp [hci]
          have hsub4 : 4 ∣ ∑ i : Fin 24, ((if c i = 1 then x i else 0) -
              (if c i = 1 then (1 : ℤ) else 0) -
              2 * (if c i = 1 ∧ cx i = 1 then (1 : ℤ) else 0)) :=
            Finset.dvd_sum fun i _ => Int.dvd_of_emod_eq_zero (hterm i)
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsub4
          have hwt_eq : ∑ i : Fin 24, (if c i = 1 then (1 : ℤ) else 0) = (wt c : ℤ) := by
            have h1 : ∀ i : Fin 24, (if c i = 1 then (1 : ℤ) else 0) = if c i ≠ 0 then 1 else 0 := by
              intro i; rcases zmod2_cases (c i) with h | h <;> simp [h]
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
            simp [wt]
          rcases golayCode_four_dvd_wt hc with ⟨k, hk⟩
          rw [hwt_eq, hk] at hsub4
          omega
        rw [hdiff_sum]; omega
  have himgL : diagFlip c '' leechLattice = leechLattice := by
    have hsub : ∀ v ∈ leechLattice, diagFlip c v ∈ leechLattice := by
      intro v hv
      rcases (mem_leechLattice_iff v).1 hv with ⟨x, rfl, hx⟩
      have heq : diagFlip c (ofIntVec x) = ofIntVec (fun i => if c i = 1 then -x i else x i) := by
        ext i; simp only [diagFlip_apply, ofIntVec_apply]; split_ifs <;> simp
      rw [heq]; exact ofIntVec_mem_leechLattice.2 (hL x hx)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hsub x hx
    · intro hy
      refine ⟨diagFlip c y, hsub y hy, ?_⟩
      have hmul : diagFlip c (diagFlip c y) = ((diagFlip c)⁻¹ * diagFlip c) y := by
        rw [diagFlip_inv]; rfl
      rw [hmul, inv_mul_cancel]; rfl
  have himgF0 : diagFlip c '' F0 = F0 := by
    have hsub : ∀ v ∈ F0, diagFlip c v ∈ F0 := by
      intro v hv
      rcases (mem_F0_iff v).1 hv with ⟨i, rfl | rfl⟩
      · by_cases hci : c i = 1
        · have : diagFlip c (e8 i) = -e8 i := by
            ext k; simp only [diagFlip_apply, PiLp.neg_apply, e8]
            by_cases hki : k = i
            · subst hki; simp [hci]
            · simp [hki]
          rw [this]; exact neg_e8_mem_F0 i
        · have : diagFlip c (e8 i) = e8 i := by
            ext k; simp only [diagFlip_apply, e8]
            by_cases hki : k = i
            · subst hki; simp [hci]
            · simp [hki]
          rw [this]; exact e8_mem_F0 i
      · rw [map_neg]
        by_cases hci : c i = 1
        · have : diagFlip c (e8 i) = -e8 i := by
            ext k; simp only [diagFlip_apply, PiLp.neg_apply, e8]
            by_cases hki : k = i
            · subst hki; simp [hci]
            · simp [hki]
          rw [this, neg_neg]; exact e8_mem_F0 i
        · have : diagFlip c (e8 i) = e8 i := by
            ext k; simp only [diagFlip_apply, e8]
            by_cases hki : k = i
            · subst hki; simp [hci]
            · simp [hki]
          rw [this]; exact neg_e8_mem_F0 i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hsub x hx
    · intro hy
      refine ⟨diagFlip c y, hsub y hy, ?_⟩
      have hmul : diagFlip c (diagFlip c y) = ((diagFlip c)⁻¹ * diagFlip c) y := by
        rw [diagFlip_inv]; rfl
      rw [hmul, inv_mul_cancel]; rfl
  exact ⟨himgL, himgF0⟩

/-- Every `h ∈ Mon` factors as `(diagFlip c)⁻¹ * p` where `c ∈ golayCode` and `p ∈ StabS0`. -/
private lemma mon_factor {h : Space ≃ₗᵢ[ℝ] Space} (hh : h ∈ Mon) :
    ∃ c ∈ golayCode, diagFlip c * h ∈ StabS0 := by
  have he8 : ∀ i : Fin 24, ∃ j : Fin 24, h (e8 i) = e8 j ∨ h (e8 i) = -e8 j := fun i =>
    (mem_F0_iff _).1 (by rw [← hh.2]; exact ⟨e8 i, e8_mem_F0 i, rfl⟩)
  choose π hπ using he8
  have hπ_inj : Function.Injective π := by
    intro i₁ i₂ heq
    by_contra hne
    have horth : inner ℝ (h (e8 i₁)) (h (e8 i₂)) = 0 := by
      rw [h.inner_map_map, space_inner]
      apply Finset.sum_eq_zero; intro k _
      simp only [e8]
      by_cases h1 : k = i₁
      · subst h1; simp [hne]
      · simp [h1]
    have h64 : inner ℝ (e8 (π i₁)) (e8 (π i₁)) = 64 := by
      rw [space_inner, Finset.sum_eq_single (π i₁)]
      · simp [e8]; norm_num
      · intro k _ hk; simp [e8, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rcases hπ i₁ with h1 | h1 <;> rcases hπ i₂ with h2 | h2
    · rw [h1, h2, ← heq, h64] at horth; norm_num at horth
    · rw [h1, h2, ← heq, inner_neg_right, h64] at horth; norm_num at horth
    · rw [h1, h2, ← heq, inner_neg_left, h64] at horth; norm_num at horth
    · rw [h1, h2, ← heq, inner_neg_left, inner_neg_right, neg_neg, h64] at horth; norm_num at horth
  let σ : Equiv.Perm (Fin 24) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπ_inj)
  have hσ_apply : ∀ i, σ i = π i := fun _ => rfl
  let c : Fin 24 → ZMod 2 := fun j => if h (e8 (σ.symm j)) = -e8 j then 1 else 0
  have hc_mem : c ∈ golayCode := by
    have hv_L : h (ofIntVec (vec31 0)) ∈ leechLattice := by
      rw [← hh.1]; exact ⟨ofIntVec (vec31 0), ofIntVec_mem_leechLattice.2 (vec31_inLeech 0).1, rfl⟩
    rcases (mem_leechLattice_iff _).1 hv_L with ⟨y, hy, ⟨m, hm, hpar, hcode, _⟩⟩
    -- Express `ofIntVec (vec31 0) = ∑ i, (vec31 0 i / 8) • e8 i`
    have hdecomp : ofIntVec (vec31 0) = ∑ i : Fin 24, ((vec31 0 i : ℝ) / 8) • e8 i := by
      ext k
      rw [space_sum_apply]
      simp only [ofIntVec_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [e8]
      · intro i _ hik; simp [e8, hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hy_coord : ∀ j : Fin 24, y j = (if c j = 1 then -1 else 1) * vec31 0 (σ.symm j) := by
      intro j
      have hj := congrFun (congrArg WithLp.ofLp hy) j
      rw [hdecomp, map_sum, space_sum_apply] at hj
      simp only [ofIntVec_apply, map_smul, PiLp.smul_apply, smul_eq_mul] at hj
      have hterm : ∀ i : Fin 24,
          ((vec31 0 i : ℝ) / 8) * (h (e8 i) j) =
            if i = σ.symm j then (if c j = 1 then -1 else 1) * (vec31 0 (σ.symm j) : ℝ) else 0 := by
        intro i
        by_cases hi : i = σ.symm j
        · subst hi
          simp only [↓reduceIte]
          have hσj : π (σ.symm j) = j := σ.apply_symm_apply j
          rcases hπ (σ.symm j) with hpos | hneg
          · rw [hσj] at hpos
            have hne : h (e8 (σ.symm j)) ≠ -e8 j := by
              rw [hpos]; intro heq
              have := congrFun (congrArg WithLp.ofLp heq) j
              simp [e8] at this; norm_num at this
            have hcj0 : c j = 0 := by simp [c, hne]
            rw [hpos, hcj0]
            simp only [zero_ne_one, ↓reduceIte, e8]
            ring
          · rw [hσj] at hneg
            have hcj1 : c j = 1 := by simp [c, hneg]
            rw [hneg, hcj1]
            simp only [↓reduceIte, PiLp.neg_apply, e8]
            ring
        · simp only [hi, ↓reduceIte]
          have hne : π i ≠ j := fun heq => hi (σ.injective (by rw [hσ_apply, heq, σ.apply_symm_apply]))
          rcases hπ i with hpos | hneg
          · rw [hpos]; simp [e8, Ne.symm hne]
          · rw [hneg]; simp [e8, Ne.symm hne]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hj
      have hcast : (y j : ℝ) = (((if c j = 1 then -1 else 1) * vec31 0 (σ.symm j) : ℤ) : ℝ) := by
        rw [← hj]; push_cast; split_ifs <;> ring
      exact Int.cast_injective hcast
    have hm1 : m = 1 := by
      have h0 := hpar 0; rw [hy_coord 0] at h0
      simp only [vec31] at h0
      rcases hm with rfl | rfl
      · split_ifs at h0 <;> omega
      · rfl
    subst hm1
    have hceq : c = fun j => (((y j - 1) / 2 : ℤ) : ZMod 2) := by
      funext j
      rw [hy_coord j]
      simp only [vec31]
      by_cases hcj : c j = 1
      · simp only [hcj, ↓reduceIte]; split_ifs <;> decide
      · have hc0 : c j = 0 := (zmod2_cases (c j)).resolve_right hcj
        simp only [hc0, zero_ne_one, ↓reduceIte]; split_ifs <;> decide
    rw [hceq]; exact hcode
  refine ⟨c, hc_mem, ?_⟩
  let p := diagFlip c * h
  have hp_Co0 : p ∈ Co0 := Co0.mul_mem (diagFlip_mem_Mon hc_mem).1 hh.1
  have hp_e8 : ∀ i : Fin 24, p (e8 i) = e8 (σ i) := by
    intro i
    change diagFlip c (h (e8 i)) = e8 (σ i)
    have hsi : σ.symm (σ i) = i := σ.symm_apply_apply i
    rcases hπ i with hpos | hneg
    · rw [← hσ_apply] at hpos
      have hne : h (e8 (σ.symm (σ i))) ≠ -e8 (σ i) := by
        rw [hsi, hpos]; intro heq
        have := congrFun (congrArg WithLp.ofLp heq) (σ i)
        simp [e8] at this; norm_num at this
      have hc0 : c (σ i) = 0 := by
        change (if h (e8 (σ.symm (σ i))) = -e8 (σ i) then (1 : ZMod 2) else 0) = 0
        rw [if_neg hne]
      rw [hpos]
      ext k; simp only [diagFlip_apply, e8]
      by_cases hk : k = σ i
      · subst hk; simp [hc0]
      · simp [hk]
    · rw [← hσ_apply] at hneg
      have hc1 : c (σ i) = 1 := by
        change (if h (e8 (σ.symm (σ i))) = -e8 (σ i) then (1 : ZMod 2) else 0) = 1
        simp [hsi, hneg]
      rw [hneg]
      ext k; simp only [diagFlip_apply, PiLp.neg_apply, e8]
      by_cases hk : k = σ i
      · subst hk; simp [hc1]
      · simp [hk]
  have hp_coord : ∀ (v : Space) (j : Fin 24), p v j = v (σ.symm j) := by
    intro v j
    have hv : v = ∑ i : Fin 24, (v i / 8) • e8 i := by
      ext k; rw [space_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [e8]
      · intro i _ hik; simp [e8, hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_lhs => rw [hv]
    rw [map_sum, space_sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hp_e8]
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp [e8]
    · intro i _ hi
      have hne : σ i ≠ j := fun h => hi (σ.injective (by rw [h, σ.apply_symm_apply]))
      simp [e8, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp_S0 : p '' baseSimplexVertices = baseSimplexVertices := by
    have hsub : ∀ v ∈ baseSimplexVertices, p v ∈ baseSimplexVertices := by
      rintro v ((⟨i, j, hij, hv⟩ | ⟨i, hv⟩) | ⟨i, hv⟩)
      · left; left; refine ⟨σ i, σ j, fun h => hij (σ.injective h), fun k => ?_⟩
        rw [hp_coord, hv]
        by_cases h1 : k = σ i
        · subst h1; simp
        · have h1' : σ.symm k ≠ i := fun h => h1 (by rw [← h, σ.apply_symm_apply])
          by_cases h2 : k = σ j
          · subst h2; simp [h1']
          · have h2' : σ.symm k ≠ j := fun h => h2 (by rw [← h, σ.apply_symm_apply])
            simp [h1, h2, h1', h2']
      · left; right; refine ⟨σ i, fun k => ?_⟩
        rw [hp_coord, hv]
        by_cases h1 : k = σ i
        · subst h1; simp
        · have h1' : σ.symm k ≠ i := fun h => h1 (by rw [← h, σ.apply_symm_apply])
          simp [h1, h1']
      · right; refine ⟨σ i, fun k => ?_⟩
        rw [hp_coord, hv]
        by_cases h1 : k = σ i
        · subst h1; simp
        · have h1' : σ.symm k ≠ i := fun h => h1 (by rw [← h, σ.apply_symm_apply])
          simp [h1, h1']
    have hS0_fin : baseSimplexVertices.Finite := by
      have heq : baseSimplexVertices = (fun ab : Fin 25 × Fin 25 => qVec ab.1 - qVec ab.2) ''
          { ab : Fin 25 × Fin 25 | ab.1 ≠ ab.2 } := by
        ext v; rw [mem_baseSimplexVertices_iff]
        simp only [Set.mem_image, Set.mem_setOf_eq, Prod.exists]
        exact ⟨fun ⟨a, b, hab, h⟩ => ⟨a, b, hab, h.symm⟩, fun ⟨a, b, hab, h⟩ => ⟨a, b, hab, h.symm⟩⟩
      rw [heq]; exact (Set.toFinite _).image _
    exact Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 hsub)
      (by rw [Set.ncard_image_of_injective _ p.injective]) hS0_fin
  exact ⟨hp_Co0, hp_S0⟩

private lemma diagFlip_mem_StabS0_iff {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    diagFlip c ∈ StabS0 ↔ c = 0 ∨ c = (fun _ => 1) := by
  constructor
  · intro hS
    by_contra hnot
    push Not at hnot
    have hex1 : ∃ i : Fin 24, c i = 1 := by
      by_contra h0; push Not at h0
      apply hnot.1; funext i; exact (zmod2_cases (c i)).resolve_right (h0 i)
    have hex0 : ∃ j : Fin 24, c j = 0 := by
      by_contra h1; push Not at h1
      apply hnot.2; funext j; exact (zmod2_cases (c j)).resolve_left (h1 j)
    rcases hex1 with ⟨i, hi⟩
    rcases hex0 with ⟨j, hj⟩
    have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; exact one_ne_zero hj
    let v : Space := ofIntVec (vec44 i j (-4))
    have hv_mem : v ∈ baseSimplexVertices := by
      left; left; refine ⟨i, j, hij, fun k => ?_⟩
      simp only [v, ofIntVec_apply, vec44]; split_ifs <;> norm_num
    have hfv : diagFlip c v ∈ baseSimplexVertices := by
      rw [← hS.2]; exact ⟨v, hv_mem, rfl⟩
    have hcoord_i : diagFlip c v i = -4 := by
      simp [diagFlip_apply, hi, v, ofIntVec_apply, vec44]
    have hcoord_j : diagFlip c v j = -4 := by
      simp [diagFlip_apply, hj, v, ofIntVec_apply, vec44, hij.symm]
    rcases hfv with (⟨a, b, hab, h⟩ | ⟨a, h⟩) | ⟨a, h⟩
    · have hi' := h i; rw [hcoord_i] at hi'
      have hj' := h j; rw [hcoord_j] at hj'
      have hib : i = b := by
        by_cases h1 : i = a
        · simp [h1] at hi'; linarith
        · by_cases h2 : i = b
          · exact h2
          · simp [h1, h2] at hi'
      have hjb : j = b := by
        by_cases h1 : j = a
        · simp [h1] at hj'; linarith
        · by_cases h2 : j = b
          · exact h2
          · simp [h1, h2] at hj'
      exact hij (hib.trans hjb.symm)
    · have hi' := h i; rw [hcoord_i] at hi'; split_ifs at hi' <;> norm_num at hi'
    · have hi' := h i; rw [hcoord_i] at hi'; split_ifs at hi' <;> norm_num at hi'
  · rintro (rfl | rfl)
    · have : diagFlip 0 = 1 := by ext v i; simp [diagFlip_apply]
      rw [this]; exact StabS0.one_mem
    · have hneg : ∀ v : Space, diagFlip (fun _ => 1) v = -v := fun v => by
        ext i; simp [diagFlip_apply]
      refine ⟨(diagFlip_mem_Mon golayCode_one).1, ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hneg]
        rcases (mem_baseSimplexVertices_iff x).1 hx with ⟨a, b, hab, rfl⟩
        rw [mem_baseSimplexVertices_iff]
        exact ⟨b, a, hab.symm, by abel⟩
      · intro hy
        refine ⟨-y, ?_, by rw [hneg, neg_neg]⟩
        rcases (mem_baseSimplexVertices_iff y).1 hy with ⟨a, b, hab, rfl⟩
        rw [mem_baseSimplexVertices_iff]
        exact ⟨b, a, hab.symm, by abel⟩

/-- The orbit of the standard frame `F0` under `Co0`. -/
def frameOrbit : Set (Set Space) :=
  { F | ∃ g ∈ Co0, F = g '' F0 }

/-- The compound has cardinality `frameOrbit.ncard * 2048`. -/
private lemma compound_ncard_eq_frameOrbit_mul (hfin : frameOrbit.Finite) :
    compound.ncard = frameOrbit.ncard * 2048 := by
  classical
  let SOrbit : Set (Set Space) := { S | ∃ g ∈ Co0, S = g '' baseSimplexVertices }
  have hcomp_eq : compound.ncard = SOrbit.ncard := by
    have himg : compound = (convexHull ℝ) '' SOrbit := by
      ext P
      simp only [compound, SOrbit, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g '' baseSimplexVertices, ⟨g, (aut_polytope_iff_aut_lattice g).1 hg, rfl⟩, ?_⟩
        exact (LinearMap.image_convexHull g.toLinearEquiv.toLinearMap baseSimplexVertices).symm
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, (aut_polytope_iff_aut_lattice g).2 hg,
          (LinearMap.image_convexHull g.toLinearEquiv.toLinearMap baseSimplexVertices).symm⟩
    rw [himg]
    apply Set.InjOn.ncard_image
    rintro _ ⟨g, _, rfl⟩ _ ⟨h, _, rfl⟩ hconv
    have h1 : g '' baseExpandedSimplex = convexHull ℝ (g '' baseSimplexVertices) :=
      LinearMap.image_convexHull g.toLinearEquiv.toLinearMap baseSimplexVertices
    have h2 : h '' baseExpandedSimplex = convexHull ℝ (h '' baseSimplexVertices) :=
      LinearMap.image_convexHull h.toLinearEquiv.toLinearMap baseSimplexVertices
    exact (image_baseExpandedSimplex_eq_iff g h).1 (by rw [h1, h2, hconv])
  rw [hcomp_eq]
  let baseFiber : Set (Set Space) := { S | ∃ h ∈ Mon, S = h '' baseSimplexVertices }
  have hbase_eq : baseFiber = (fun c => diagFlip c '' baseSimplexVertices) '' golayCode := by
    ext S
    simp only [baseFiber, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rcases mon_factor hh with ⟨c, hc, hp⟩
      refine ⟨c, hc, ?_⟩
      have hmul : h = diagFlip c * (diagFlip c * h) := by
        rw [← mul_assoc]
        have h1 : diagFlip c * diagFlip c = 1 := by
          conv_lhs => rw [← diagFlip_inv c]
          exact inv_mul_cancel (diagFlip c)
        rw [h1, one_mul]
      conv_rhs => rw [hmul]
      change diagFlip c '' baseSimplexVertices = (diagFlip c ∘ (diagFlip c * h)) '' baseSimplexVertices
      rw [Set.image_comp, hp.2]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨diagFlip c, diagFlip_mem_Mon hc, rfl⟩
  have hbase_fin : baseFiber.Finite := by
    rw [hbase_eq]
    have hGfin : golayCode.Finite := by
      have : golayCode = (golayFinset : Set (Fin 24 → ZMod 2)) := by
        ext c; exact mem_golayFinset.symm
      rw [this]; exact Finset.finite_toSet _
    exact hGfin.image _
  have hbase_card : baseFiber.ncard = 2048 := by
    let f : (Fin 24 → ZMod 2) → Set Space := fun c => diagFlip c '' baseSimplexVertices
    have hpre : ∀ c ∈ golayFinset,
        (golayFinset.filter fun c' => f c' = f c) = {c, c + (fun _ => 1)} := by
      intro c hc
      have hcG : c ∈ golayCode := mem_golayFinset.1 hc
      ext c'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hc', heq⟩
        have hc'G : c' ∈ golayCode := mem_golayFinset.1 hc'
        have hstab : diagFlip (c + c') ∈ StabS0 := by
          refine ⟨(diagFlip_mem_Mon (golayCode_add hcG hc'G)).1, ?_⟩
          rw [← diagFlip_mul, ← diagFlip_inv c]
          change (⇑((diagFlip c)⁻¹) ∘ ⇑(diagFlip c')) '' baseSimplexVertices = baseSimplexVertices
          dsimp only [f] at heq
          rw [Set.image_comp, heq, ← Set.image_comp]
          have : ((⇑((diagFlip c)⁻¹)) ∘ ⇑(diagFlip c)) = id := by
            funext x; exact (diagFlip c).symm_apply_apply x
          rw [this, Set.image_id]
        rcases (diagFlip_mem_StabS0_iff (golayCode_add hcG hc'G)).1 hstab with h0 | h1
        · left; funext i
          have hi := congr_fun h0 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
          rcases zmod2_cases (c i) with hci | hci <;> rcases zmod2_cases (c' i) with hc'i | hc'i <;>
            simp [hci, hc'i] at hi ⊢
        · right; funext i
          have hi := congr_fun h1 i; simp only [Pi.add_apply] at hi
          rcases zmod2_cases (c i) with hci | hci <;> rcases zmod2_cases (c' i) with hc'i | hc'i
          · simp [hci, hc'i] at hi
          · simp [hci, hc'i]
          · simp [hci, hc'i]; decide
          · simp [hci, hc'i] at hi
      · rintro (rfl | rfl)
        · exact ⟨hc, rfl⟩
        · refine ⟨mem_golayFinset.2 (golayCode_add hcG golayCode_one), ?_⟩
          simp only [f, ← diagFlip_mul]
          change (diagFlip c ∘ diagFlip (fun _ => 1)) '' baseSimplexVertices = diagFlip c '' baseSimplexVertices
          rw [Set.image_comp, ((diagFlip_mem_StabS0_iff golayCode_one).2 (Or.inr rfl)).2]
    have hbase_img : (golayFinset.image f : Set (Set Space)) = baseFiber := by
      rw [hbase_eq, Finset.coe_image]
      have : (golayFinset : Set (Fin 24 → ZMod 2)) = golayCode := by ext c; exact mem_golayFinset
      rw [this]
    rw [← hbase_img, Set.ncard_coe_finset]
    have hdouble : golayFinset.card = ∑ S ∈ golayFinset.image f, (golayFinset.filter fun c => f c = S).card :=
      Finset.card_eq_sum_card_image f golayFinset
    have h2 : ∀ S ∈ golayFinset.image f, (golayFinset.filter fun c => f c = S).card = 2 := by
      intro S hS
      rcases Finset.mem_image.1 hS with ⟨c, hc, rfl⟩
      rw [hpre c hc, Finset.card_pair]
      intro heq
      have h0 := congr_fun heq 0
      simp only [Pi.add_apply] at h0
      rcases zmod2_cases (c 0) with h | h <;> simp [h] at h0
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, golayFinset_card] at hdouble
    omega
  have hrep : ∀ F : frameOrbit, ∃ g ∈ Co0, g '' F0 = F.1 := fun F =>
    let ⟨g, hg, hF⟩ := F.2; ⟨g, hg, hF.symm⟩
  choose gF hgF_Co0 hgF_eq using hrep
  have hSOrbit_biUnion : SOrbit = ⋃ F ∈ frameOrbit, { S | ∃ g ∈ Co0, g '' F0 = F ∧ S = g '' baseSimplexVertices } := by
    ext S
    simp only [SOrbit, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g '' F0, ⟨g, hg, rfl⟩, g, hg, rfl, rfl⟩
    · rintro ⟨_, _, g, hg, _, rfl⟩
      exact ⟨g, hg, rfl⟩
  have hfiber_eq : ∀ (F : Set Space) (hF : F ∈ frameOrbit),
      { S | ∃ g ∈ Co0, g '' F0 = F ∧ S = g '' baseSimplexVertices } =
      (fun S => (gF ⟨F, hF⟩) '' S) '' baseFiber := by
    intro F hF
    let g0 := gF ⟨F, hF⟩
    have hg0 : g0 ∈ Co0 := hgF_Co0 ⟨F, hF⟩
    have hg0F : g0 '' F0 = F := hgF_eq ⟨F, hF⟩
    ext S
    simp only [baseFiber, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨g, hg, hgF, rfl⟩
      have hmon : g0⁻¹ * g ∈ Mon := by
        refine ⟨Co0.mul_mem (Co0.inv_mem hg0) hg, ?_⟩
        change (⇑(g0⁻¹) ∘ ⇑g) '' F0 = F0
        rw [Set.image_comp, hgF, ← hg0F, ← Set.image_comp]
        have : (⇑(g0⁻¹) ∘ ⇑g0) = id := by funext x; exact g0.symm_apply_apply x
        rw [this, Set.image_id]
      refine ⟨(g0⁻¹ * g) '' baseSimplexVertices, ⟨g0⁻¹ * g, hmon, rfl⟩, ?_⟩
      change g0 '' ((g0⁻¹ * g) '' baseSimplexVertices) = g '' baseSimplexVertices
      rw [← Set.image_comp]
      have : (⇑g0 ∘ ⇑(g0⁻¹ * g)) = ⇑g := by
        funext x; change g0 (g0.symm (g x)) = g x; exact g0.apply_symm_apply (g x)
      rw [this]
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨g0 * h, Co0.mul_mem hg0 hh.1, ?_, ?_⟩
      · change (⇑g0 ∘ ⇑h) '' F0 = F; rw [Set.image_comp, hh.2, hg0F]
      · change g0 '' (h '' baseSimplexVertices) = (⇑g0 ∘ ⇑h) '' baseSimplexVertices
        rw [Set.image_comp]
  have hfiber_disj : ∀ F₁ F₂ : Set Space, F₁ ≠ F₂ →
      Disjoint { S | ∃ g ∈ Co0, g '' F0 = F₁ ∧ S = g '' baseSimplexVertices }
               { S | ∃ g ∈ Co0, g '' F0 = F₂ ∧ S = g '' baseSimplexVertices } := by
    intro F₁ F₂ hne
    rw [Set.disjoint_left]
    rintro S ⟨g₁, hg₁, h1, rfl⟩ ⟨g₂, hg₂, h2, hS⟩
    have hstab : g₁⁻¹ * g₂ ∈ StabS0 := by
      refine ⟨Co0.mul_mem (Co0.inv_mem hg₁) hg₂, ?_⟩
      change (⇑(g₁⁻¹) ∘ ⇑g₂) '' baseSimplexVertices = baseSimplexVertices
      rw [Set.image_comp, ← hS, ← Set.image_comp]
      have : (⇑(g₁⁻¹) ∘ ⇑g₁) = id := by funext x; exact g₁.symm_apply_apply x
      rw [this, Set.image_id]
    have hmon := stabS0_le_Mon hstab
    apply hne
    rw [← h1, ← h2]
    have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    conv_rhs => rw [hg2]
    change g₁ '' F0 = (⇑g₁ ∘ ⇑(g₁⁻¹ * g₂)) '' F0
    rw [Set.image_comp, hmon.2]
  let Fset := hfin.toFinset
  have hfiber_fin : ∀ F ∈ frameOrbit,
      ({ S | ∃ g ∈ Co0, g '' F0 = F ∧ S = g '' baseSimplexVertices } : Set (Set Space)).Finite := by
    intro F hF; rw [hfiber_eq F hF]; exact hbase_fin.image _
  have hfiber_card : ∀ F (hF : F ∈ frameOrbit),
      ({ S | ∃ g ∈ Co0, g '' F0 = F ∧ S = g '' baseSimplexVertices } : Set (Set Space)).ncard = 2048 := by
    intro F hF
    rw [hfiber_eq F hF, Set.ncard_image_of_injective _ (Set.image_injective.2 (gF ⟨F, hF⟩).injective),
      hbase_card]
  have hSOrbit_finset : SOrbit = (Fset.biUnion fun F =>
      if hF : F ∈ frameOrbit then (hfiber_fin F hF).toFinset else ∅ : Finset (Set Space)) := by
    ext S
    rw [hSOrbit_biUnion]
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Fset, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨F, hF, hS⟩
      refine ⟨F, hF, ?_⟩
      simp only [hF, ↓reduceDIte, Set.Finite.mem_toFinset]
      exact hS
    · rintro ⟨F, hF, hS⟩
      simp only [hF, ↓reduceDIte, Set.Finite.mem_toFinset] at hS
      exact ⟨F, hF, hS⟩
  rw [hSOrbit_finset, Set.ncard_coe_finset, Finset.card_biUnion]
  · have hsum : ∑ F ∈ Fset, (if hF : F ∈ frameOrbit then (hfiber_fin F hF).toFinset else ∅).card =
        ∑ _F ∈ Fset, 2048 := by
      apply Finset.sum_congr rfl
      intro F hF
      have hFm : F ∈ frameOrbit := (Set.Finite.mem_toFinset hfin).1 hF
      simp only [hFm, ↓reduceDIte]
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hfiber_card F hFm
    rw [hsum, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  · intro F₁ hF₁ F₂ hF₂ hne
    have h1 : F₁ ∈ frameOrbit := (Set.Finite.mem_toFinset hfin).1 hF₁
    have h2 : F₂ ∈ frameOrbit := (Set.Finite.mem_toFinset hfin).1 hF₂
    change Disjoint (if hF : F₁ ∈ frameOrbit then (hfiber_fin F₁ hF).toFinset else ∅)
      (if hF : F₂ ∈ frameOrbit then (hfiber_fin F₂ hF).toFinset else ∅)
    simp only [h1, h2, ↓reduceDIte]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Set.Finite.mem_toFinset] at hS₁ hS₂
    exact Set.disjoint_left.1 (hfiber_disj F₁ F₂ hne) hS₁ hS₂

/-! ### Section 4: Sextet Involutions `zetaSextet` ∈ `Co0` and Norm-64 Descent to `F0` -/

/-- A sextet is a partition of `Fin 24` into 6 tetrads whose pairwise unions are octads in `golayCode`. -/
structure Sextet where
  T : Fin 6 → Finset (Fin 24)
  card_eq : ∀ k, (T k).card = 4
  disj : Pairwise (fun a b => Disjoint (T a) (T b))
  cover : Finset.univ.biUnion T = Finset.univ
  octad : ∀ a b, a ≠ b → indVec (T a ∪ T b) ∈ golayCode

private lemma Sextet.exists_of_four (T₀ : Finset (Fin 24)) (hT₀ : T₀.card = 4) :
    ∃ S : Sextet, S.T 0 = T₀ := by
  rcases golayCode_sextet T₀ hT₀ with ⟨T, h0, hcard, hdisj, hcover, hoct⟩
  exact ⟨⟨T, hcard, hdisj, hcover, hoct⟩, h0⟩

/-- Unique tetrad index of `i : Fin 24` in sextet `S`. -/
private noncomputable def Sextet.idx (S : Sextet) (i : Fin 24) : Fin 6 :=
  Classical.choose (Finset.mem_biUnion.1 (by rw [S.cover]; exact Finset.mem_univ i))

private lemma Sextet.mem_idx (S : Sextet) (i : Fin 24) : i ∈ S.T (S.idx i) :=
  (Classical.choose_spec (Finset.mem_biUnion.1 (by rw [S.cover]; exact Finset.mem_univ i))).2

private lemma Sextet.idx_eq_of_mem (S : Sextet) {i : Fin 24} {k : Fin 6} (hi : i ∈ S.T k) :
    S.idx i = k := by
  by_contra hne
  exact Finset.disjoint_left.1 (S.disj hne) (S.mem_idx i) hi

private lemma Sextet.sum_univ {α : Type*} [AddCommMonoid α] (S : Sextet) (f : Fin 24 → α) :
    ∑ i : Fin 24, f i = ∑ k : Fin 6, ∑ i ∈ S.T k, f i := by
  rw [← Finset.sum_biUnion (fun a _ b _ hab => S.disj hab), S.cover]

/-- Conway's sextet involution `zetaSextet S : Space ≃ₗᵢ[ℝ] Space`. -/
noncomputable def zetaFun (S : Sextet) (v : Space) : Space :=
  WithLp.toLp 2 (fun i =>
    let k := S.idx i
    let s := ∑ j ∈ S.T k, v j
    if k = 0 then s / 2 - v i else v i - s / 2)

private lemma zetaFun_apply_zero (S : Sextet) (v : Space) {i : Fin 24} (hi : i ∈ S.T 0) :
    zetaFun S v i = (∑ j ∈ S.T 0, v j) / 2 - v i := by
  simp only [zetaFun, S.idx_eq_of_mem hi, ↓reduceIte]

private lemma zetaFun_apply_ne (S : Sextet) (v : Space) {i : Fin 24} {k : Fin 6}
    (hk : k ≠ 0) (hi : i ∈ S.T k) :
    zetaFun S v i = v i - (∑ j ∈ S.T k, v j) / 2 := by
  simp only [zetaFun, S.idx_eq_of_mem hi, hk, ↓reduceIte]

private lemma zetaFun_sum_tetrad (S : Sextet) (v : Space) (k : Fin 6) :
    ∑ i ∈ S.T k, zetaFun S v i = if k = 0 then ∑ j ∈ S.T 0, v j else -(∑ j ∈ S.T k, v j) := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have h1 : ∑ i ∈ S.T 0, zetaFun S v i = ∑ i ∈ S.T 0, ((∑ j ∈ S.T 0, v j) / 2 - v i) :=
      Finset.sum_congr rfl (fun i hi => zetaFun_apply_zero S v hi)
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq 0]
    simp only [nsmul_eq_mul]; norm_num; ring
  · simp only [hk, ↓reduceIte]
    have h1 : ∑ i ∈ S.T k, zetaFun S v i = ∑ i ∈ S.T k, (v i - (∑ j ∈ S.T k, v j) / 2) :=
      Finset.sum_congr rfl (fun i hi => zetaFun_apply_ne S v hk hi)
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k]
    simp only [nsmul_eq_mul]; norm_num; ring

private lemma zetaFun_invol (S : Sextet) (v : Space) : zetaFun S (zetaFun S v) = v := by
  ext i
  have hi : i ∈ S.T (S.idx i) := S.mem_idx i
  by_cases hk : S.idx i = 0
  · rw [hk] at hi
    rw [zetaFun_apply_zero S _ hi, zetaFun_sum_tetrad S v 0, if_pos rfl,
      zetaFun_apply_zero S v hi]
    ring
  · rw [zetaFun_apply_ne S _ hk hi, zetaFun_sum_tetrad S v (S.idx i), if_neg hk,
      zetaFun_apply_ne S v hk hi]
    ring

private lemma zetaFun_norm_sq (S : Sextet) (v : Space) : ‖zetaFun S v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [space_norm_sq, space_norm_sq, S.sum_univ, S.sum_univ]
  apply Finset.sum_congr rfl; intro k _
  set s := ∑ j ∈ S.T k, v j
  have hsq : ∀ i ∈ S.T k, (zetaFun S v i) ^ 2 = (v i) ^ 2 - s * v i + (s / 2) ^ 2 := by
    intro i hi
    by_cases hk : k = 0
    · subst hk; rw [zetaFun_apply_zero S v hi]; ring
    · rw [zetaFun_apply_ne S v hk hi]; ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, S.card_eq k]
  simp only [nsmul_eq_mul]; norm_num; ring

noncomputable def zetaSextet (S : Sextet) : Space ≃ₗᵢ[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := zetaFun S
        invFun := zetaFun S
        map_add' := fun u v => by
          ext i; simp only [zetaFun, PiLp.add_apply, Finset.sum_add_distrib]
          split_ifs <;> ring
        map_smul' := fun r v => by
          ext i; simp only [zetaFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
          split_ifs <;> ring
        left_inv := zetaFun_invol S
        right_inv := zetaFun_invol S }
    norm_map' := fun v => by
      change ‖zetaFun S v‖ = ‖v‖
      nlinarith [zetaFun_norm_sq S v, norm_nonneg (zetaFun S v), norm_nonneg v] }

/-- Integer action of `zetaSextet S` on an integer vector `x`. -/
noncomputable def zetaInt (S : Sextet) (x : Fin 24 → ℤ) : Fin 24 → ℤ :=
  fun i =>
    let k := S.idx i
    let s := ∑ j ∈ S.T k, x j
    if k = 0 then s / 2 - x i else x i - s / 2

private lemma zetaSextet_ofIntVec (S : Sextet) {x : Fin 24 → ℤ}
    (heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, x j) :
    zetaSextet S (ofIntVec x) = ofIntVec (zetaInt S x) := by
  ext i
  change zetaFun S (ofIntVec x) i = (zetaInt S x i : ℝ)
  simp only [zetaFun, zetaInt, ofIntVec_apply]
  have h2 : 2 ∣ ∑ j ∈ S.T (S.idx i), x j := heven (S.idx i)
  have hcast : (∑ j ∈ S.T (S.idx i), (x j : ℝ)) / 2 = (((∑ j ∈ S.T (S.idx i), x j) / 2 : ℤ) : ℝ) := by
    rw [← Int.cast_sum]
    rcases h2 with ⟨q, hq⟩
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast; ring
  rw [hcast]
  split_ifs <;> push_cast <;> rfl

/-- Helper: parity of `|T k ∩ suppVec c|` is the same for all 6 tetrads of a sextet when `c ∈ golayCode`. -/
private lemma Sextet.inter_parity_const (S : Sextet) {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode)
    (k : Fin 6) :
    (∑ j ∈ S.T k, if c j = 1 then (1 : ℤ) else 0) % 2 =
    (∑ j ∈ S.T 0, if c j = 1 then (1 : ℤ) else 0) % 2 := by
  by_cases hk : k = 0
  · subst hk; rfl
  · have horth := golayCode_orth (S.octad 0 k (Ne.symm hk)) hc
    have hsum_zmod : ∑ j ∈ S.T 0 ∪ S.T k, c j = 0 := by
      rw [← horth, ← Finset.sum_subset (Finset.subset_univ (S.T 0 ∪ S.T k))]
      · apply Finset.sum_congr rfl; intro j hj; simp [indVec, hj]
      · intro j _ hj; simp [indVec, hj]
    rw [Finset.sum_union (S.disj (Ne.symm hk))] at hsum_zmod
    have hcast : ∀ a : Fin 6, ((∑ j ∈ S.T a, if c j = 1 then (1 : ℤ) else 0 : ℤ) : ZMod 2) =
        ∑ j ∈ S.T a, c j := by
      intro a; rw [Int.cast_sum]
      apply Finset.sum_congr rfl; intro j _
      rcases zmod2_cases (c j) with h | h <;> simp [h]
    have h0 : ((∑ j ∈ S.T 0, if c j = 1 then (1 : ℤ) else 0 : ℤ) : ZMod 2) +
        ((∑ j ∈ S.T k, if c j = 1 then (1 : ℤ) else 0 : ℤ) : ZMod 2) = 0 := by
      rw [hcast 0, hcast k, hsum_zmod]
    rw [← Int.cast_add, show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff] at h0
    omega

/-- Helper: any function constant on each tetrad of `S` whose 6 values sum to `0` in `ZMod 2` is in `golayCode`. -/
private lemma Sextet.const_on_tetrads_mem_golay (S : Sextet) (δ : Fin 6 → ZMod 2)
    (hsum : ∑ k : Fin 6, δ k = 0) :
    (fun i : Fin 24 => δ (S.idx i)) ∈ golayCode := by
  have heq : (fun i : Fin 24 => δ (S.idx i)) =
      ∑ k ∈ Finset.univ.erase (0 : Fin 6), δ k • indVec (S.T 0 ∪ S.T k) := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : S.idx i = 0
    · have hiT0 : i ∈ S.T 0 := by rw [← hi0]; exact S.mem_idx i
      have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin 6), δ k * indVec (S.T 0 ∪ S.T k) i = δ k := by
        intro k _; simp [indVec, hiT0]
      rw [Finset.sum_congr rfl hterm, hi0]
      have h0 : δ 0 + ∑ k ∈ Finset.univ.erase (0 : Fin 6), δ k = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ 0), hsum]
      rcases zmod2_cases (δ 0) with h | h <;>
        rcases zmod2_cases (∑ k ∈ Finset.univ.erase (0 : Fin 6), δ k) with h' | h'
      · simp [h, h']
      · simp [h, h'] at h0
      · simp [h, h'] at h0
      · simp [h, h']
    · have hik : i ∈ S.T (S.idx i) := S.mem_idx i
      rw [Finset.sum_eq_single (S.idx i)]
      · simp [indVec, hik]
      · intro k hk hki
        have hnot0 : i ∉ S.T 0 := fun h => hi0 (S.idx_eq_of_mem h)
        have hnotk : i ∉ S.T k := fun h => hki (S.idx_eq_of_mem h).symm
        simp [indVec, hnot0, hnotk]
      · intro h; exact absurd (Finset.mem_erase.2 ⟨hi0, Finset.mem_univ _⟩) h
  rw [heq]
  exact golaySubmodule.sum_mem fun k hk =>
    golaySubmodule.smul_mem (δ k) (S.octad 0 k (Finset.mem_erase.1 hk).1.symm)

/-- Conway's theorem: `zetaInt S` preserves `InLeechInt` for every sextet `S`. -/
private lemma zetaInt_inLeech (S : Sextet) {x : Fin 24 → ℤ} (hx : InLeechInt x) :
    InLeechInt (zetaInt S x) := by
  rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
  let cx : Fin 24 → ZMod 2 := fun i => (((x i - m) / 2 : ℤ) : ZMod 2)
  let sumT : Fin 6 → ℤ := fun k => ∑ j ∈ S.T k, x j
  let p : ℤ := (∑ j ∈ S.T 0, if cx j = 1 then (1 : ℤ) else 0) % 2
  have hp_cases : p = 0 ∨ p = 1 := by simp only [p]; omega
  have hsumT_mod4 : ∀ k : Fin 6, sumT k % 4 = 2 * p := by
    intro k
    have hpar_k := S.inter_parity_const hcode k
    have hterm : ∀ j ∈ S.T k, (x j - m - 2 * (if cx j = 1 then (1 : ℤ) else 0)) % 4 = 0 := by
      intro j _
      have hj := hpar j
      rcases zmod2_cases (cx j) with hc0 | hc1
      · have : (((x j - m) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := hc0
        rw [zmod2_intCast_eq_iff] at this
        simp only [hc0, zero_ne_one, ↓reduceIte]; omega
      · have : (((x j - m) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := hc1
        rw [zmod2_intCast_eq_iff] at this
        simp only [hc1, ↓reduceIte]; omega
    have h4 : 4 ∣ ∑ j ∈ S.T k, (x j - m - 2 * (if cx j = 1 then (1 : ℤ) else 0)) :=
      Finset.dvd_sum fun j hj => Int.dvd_of_emod_eq_zero (hterm j hj)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k,
      ← Finset.mul_sum] at h4
    simp only [nsmul_eq_mul] at h4
    change 4 ∣ sumT k - 4 * m - 2 * ∑ j ∈ S.T k, (if cx j = 1 then (1 : ℤ) else 0) at h4
    change (∑ j ∈ S.T k, if cx j = 1 then (1 : ℤ) else 0) % 2 = p at hpar_k
    omega
  let m' : ℤ := (m + p) % 2
  have hm'_cases : m' = 0 ∨ m' = 1 := by simp only [m']; omega
  refine ⟨m', hm'_cases, ?_, ?_, ?_⟩
  · -- Parity of `zetaInt S x`
    intro i
    simp only [zetaInt]
    have h1 := hpar i
    have h2 := hsumT_mod4 (S.idx i)
    change (∑ j ∈ S.T (S.idx i), x j) % 4 = 2 * p at h2
    split_ifs <;> rcases hm with rfl | rfl <;> rcases hp_cases with hp | hp <;>
      simp only [m', hp] at h2 ⊢ <;> omega
  · -- Golay code membership: show `cy + cx` is constant on each tetrad with sum 0 in `ZMod 2`!
    let cy : Fin 24 → ZMod 2 := fun i => (((zetaInt S x i - m') / 2 : ℤ) : ZMod 2)
    let δ : Fin 6 → ZMod 2 := fun k =>
      if k = 0 then ((((sumT 0 / 2 - p) / 2 + (-m + p - m') / 2 : ℤ)) : ZMod 2)
      else ((((sumT k / 2 - p) / 2 + (m - p - m') / 2 : ℤ)) : ZMod 2)
    have hcy_eq : cy = cx + fun i => δ (S.idx i) := by
      funext i
      simp only [Pi.add_apply, cy, zetaInt, δ]
      have h1 := hpar i
      have h2 := hsumT_mod4 (S.idx i)
      by_cases hk : S.idx i = 0
      · simp only [hk, ↓reduceIte]
        rw [hk] at h2
        change (∑ j ∈ S.T 0, x j) % 4 = 2 * p at h2
        have hadd : cx i + ((((sumT 0 / 2 - p) / 2 + (-m + p - m') / 2 : ℤ)) : ZMod 2) =
            ((((x i - m) / 2 + (sumT 0 / 2 - p) / 2 + (-m + p - m') / 2 : ℤ)) : ZMod 2) := by
          simp only [cx]; push_cast; ring
        rw [hadd, zmod2_intCast_eq_iff]
        change ((∑ j ∈ S.T 0, x j) / 2 - x i - m') / 2 % 2 =
          ((x i - m) / 2 + ((∑ j ∈ S.T 0, x j) / 2 - p) / 2 + (-m + p - m') / 2) % 2
        rcases hm with rfl | rfl <;> rcases hp_cases with hp | hp <;>
          simp only [m', hp] at h2 ⊢ <;> omega
      · simp only [hk, ↓reduceIte]
        change (∑ j ∈ S.T (S.idx i), x j) % 4 = 2 * p at h2
        have hadd : cx i + ((((sumT (S.idx i) / 2 - p) / 2 + (m - p - m') / 2 : ℤ)) : ZMod 2) =
            ((((x i - m) / 2 + (sumT (S.idx i) / 2 - p) / 2 + (m - p - m') / 2 : ℤ)) : ZMod 2) := by
          simp only [cx]; push_cast; ring
        rw [hadd, zmod2_intCast_eq_iff]
        change (x i - (∑ j ∈ S.T (S.idx i), x j) / 2 - m') / 2 % 2 =
          ((x i - m) / 2 + ((∑ j ∈ S.T (S.idx i), x j) / 2 - p) / 2 + (m - p - m') / 2) % 2
        rcases hm with rfl | rfl <;> rcases hp_cases with hp | hp <;>
          simp only [m', hp] at h2 ⊢ <;> omega
    have hδ_sum : ∑ k : Fin 6, δ k = 0 := by
      have hcast_sum : ∑ k : Fin 6, δ k =
          (((∑ k : Fin 6, (sumT k / 2 - p) / 2) + (-m + p - m') / 2 + 5 * ((m - p - m') / 2) : ℤ) : ZMod 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 6), δ k =
            (((∑ k ∈ Finset.univ.erase (0 : Fin 6), (sumT k / 2 - p) / 2) + 5 * ((m - p - m') / 2) : ℤ) : ZMod 2) := by
          have h1 : ∀ k ∈ Finset.univ.erase (0 : Fin 6),
              δ k = (((sumT k / 2 - p) / 2 : ℤ) : ZMod 2) + (((m - p - m') / 2 : ℤ) : ZMod 2) := by
            intro k hk; simp only [δ, (Finset.mem_erase.1 hk).1, ↓reduceIte]; push_cast; rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const]
          have hc5 : (Finset.univ.erase (0 : Fin 6)).card = 5 := by simp [Finset.card_erase_of_mem]
          rw [hc5, nsmul_eq_mul]; push_cast; rfl
        rw [hrest]
        simp only [δ, ↓reduceIte]
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun k => (sumT k / 2 - p) / 2) (Finset.mem_univ 0)]
        push_cast; ring
      rw [hcast_sum, show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff]
      have hsum_x : ∑ k : Fin 6, sumT k = ∑ i : Fin 24, x i := (S.sum_univ x).symm
      have hdiv4 : 4 * ∑ k : Fin 6, (sumT k / 2 - p) / 2 = (∑ i : Fin 24, x i) - 12 * p := by
        rw [Finset.mul_sum, ← hsum_x]
        have hterm : ∀ k : Fin 6, 4 * ((sumT k / 2 - p) / 2) = sumT k - 2 * p := by
          intro k; have := hsumT_mod4 k; omega
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib, Finset.sum_const]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rcases hm with rfl | rfl <;> rcases hp_cases with hp | hp <;>
        simp only [m', hp] at hdiv4 hsum ⊢ <;> omega
    change cy ∈ golayCode
    rw [hcy_eq]
    exact golayCode_add hcode (S.const_on_tetrads_mem_golay δ hδ_sum)
  · -- Sum condition mod 8
    have hsum_y : ∑ i : Fin 24, zetaInt S x i = 2 * sumT 0 - ∑ i : Fin 24, x i := by
      rw [S.sum_univ (zetaInt S x), S.sum_univ x]
      have htet : ∀ k : Fin 6, ∑ i ∈ S.T k, zetaInt S x i = if k = 0 then sumT 0 else -sumT k := by
        intro k
        have h2 : 2 ∣ sumT k := by have := hsumT_mod4 k; omega
        by_cases hk : k = 0
        · subst hk
          have h1 : ∀ i ∈ S.T 0, zetaInt S x i = sumT 0 / 2 - x i := fun i hi => by
            simp only [zetaInt, S.idx_eq_of_mem hi, ↓reduceIte]; rfl
          rw [if_pos rfl, Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq 0]
          simp only [nsmul_eq_mul]; change 4 * (sumT 0 / 2) - sumT 0 = sumT 0; omega
        · have h1 : ∀ i ∈ S.T k, zetaInt S x i = x i - sumT k / 2 := fun i hi => by
            simp only [zetaInt, S.idx_eq_of_mem hi, hk, ↓reduceIte]; rfl
          rw [if_neg hk, Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k]
          simp only [nsmul_eq_mul]; change sumT k - 4 * (sumT k / 2) = -sumT k; omega
      rw [Finset.sum_congr rfl (fun k _ => htet k)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]
      rw [← Finset.add_sum_erase _ sumT (Finset.mem_univ (0 : Fin 6))]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 6), (if k = 0 then sumT 0 else -sumT k) =
          -(∑ k ∈ Finset.univ.erase (0 : Fin 6), sumT k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.1 hk).1]
      rw [hrest, if_pos rfl]; ring
    rw [hsum_y]
    have h0 := hsumT_mod4 0
    rcases hm with rfl | rfl <;> rcases hp_cases with hp | hp <;>
      simp only [m', hp] at h0 hsum ⊢ <;> omega

/-- Every sextet involution `zetaSextet S` belongs to `Co0`. -/
private lemma zetaSextet_mem_Co0 (S : Sextet) : zetaSextet S ∈ Co0 := by
  have hsub : ∀ v ∈ leechLattice, zetaSextet S v ∈ leechLattice := by
    intro v hv
    rcases (mem_leechLattice_iff v).1 hv with ⟨x, rfl, hx⟩
    have heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, x j := by
      intro k
      rcases hx with ⟨m, _, hpar, _, _⟩
      have h1 : ∀ j ∈ S.T k, (x j - m) % 2 = 0 := fun j _ => by have := hpar j; omega
      have h2 : 2 ∣ ∑ j ∈ S.T k, (x j - m) := Finset.dvd_sum fun j hj => Int.dvd_of_emod_eq_zero (h1 j hj)
      rw [Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k] at h2
      simp only [nsmul_eq_mul] at h2; omega
    rw [zetaSextet_ofIntVec S heven]
    exact ofIntVec_mem_leechLattice.2 (zetaInt_inLeech S hx)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hsub x hx
  · intro hy
    refine ⟨zetaSextet S y, hsub y hy, zetaFun_invol S y⟩

/-- Helper: integer sign-flip matching `diagFlip c`. -/
def signFlipInt (c : Fin 24 → ZMod 2) (x : Fin 24 → ℤ) : Fin 24 → ℤ :=
  fun i => if c i = 1 then -x i else x i

private lemma diagFlip_ofIntVec (c : Fin 24 → ZMod 2) (x : Fin 24 → ℤ) :
    diagFlip c (ofIntVec x) = ofIntVec (signFlipInt c x) := by
  ext i; simp only [diagFlip_apply, ofIntVec_apply, signFlipInt]; split_ifs <;> simp

private lemma signFlipInt_inLeech {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode)
    {x : Fin 24 → ℤ} (hx : InLeechInt x) : InLeechInt (signFlipInt c x) := by
  rw [← ofIntVec_mem_leechLattice, ← diagFlip_ofIntVec, ← (diagFlip_mem_Mon hc).1]
  exact ⟨ofIntVec x, ofIntVec_mem_leechLattice.2 hx, rfl⟩

private lemma signFlipInt_norm_sq (c : Fin 24 → ZMod 2) (x : Fin 24 → ℤ) :
    ∑ i : Fin 24, (signFlipInt c x i) ^ 2 = ∑ i : Fin 24, (x i) ^ 2 := by
  apply Finset.sum_congr rfl; intro i _; simp only [signFlipInt]; split_ifs <;> ring

private lemma zetaInt_norm_sq (S : Sextet) {x : Fin 24 → ℤ}
    (hx : InLeechInt x) : ∑ i : Fin 24, (zetaInt S x i) ^ 2 = ∑ i : Fin 24, (x i) ^ 2 := by
  have heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, x j := by
    intro k; rcases hx with ⟨m, _, hpar, _, _⟩
    have h2 : 2 ∣ ∑ j ∈ S.T k, (x j - m) :=
      Finset.dvd_sum fun j _ => Int.dvd_of_emod_eq_zero (by have := hpar j; omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k] at h2
    simp only [nsmul_eq_mul] at h2; omega
  have hreal : ((∑ i : Fin 24, (zetaInt S x i) ^ 2 : ℤ) : ℝ) = ((∑ i : Fin 24, (x i) ^ 2 : ℤ) : ℝ) := by
    rw [← ofIntVec_norm_sq, ← ofIntVec_norm_sq, ← zetaSextet_ofIntVec S heven]
    exact zetaFun_norm_sq S (ofIntVec x)
  exact Int.cast_injective hreal

/-- Descent Step 1: any norm-64 vector of shape `(4^4, 0^20)` reduces in 1 step to `F0`. -/
private lemma shape4444_to_F0 {x : Fin 24 → ℤ} (hx : InLeechInt x)
    (hnorm : ∑ i : Fin 24, (x i) ^ 2 = 64)
    (hvals : ∀ i : Fin 24, x i = 0 ∨ x i = 4 ∨ x i = -4) :
    ∃ g ∈ Co0, g (ofIntVec x) ∈ F0 := by
  let T₀ := Finset.univ.filter fun i : Fin 24 => x i ≠ 0
  have hT₀_card : T₀.card = 4 := by
    have hsum : ∑ i : Fin 24, (x i) ^ 2 = 16 * (T₀.card : ℤ) := by
      have h1 : ∀ i : Fin 24, (x i) ^ 2 = if x i ≠ 0 then 16 else 0 := by
        intro i; rcases hvals i with h | h | h <;> simp [h]
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      change (T₀.card : ℤ) * 16 = 16 * (T₀.card : ℤ); ring
    omega
  have hne : T₀.Nonempty := Finset.card_pos.1 (by omega)
  rcases hne with ⟨i0, hi0⟩
  -- Pick `c ∈ golayCode` so `y = signFlipInt c x` has `y i0 = -4` and `y i = 4` for `i ∈ T₀.erase i0`!
  let target : Fin 24 → ZMod 2 := fun i =>
    if i = i0 then (if x i = 4 then 1 else 0) else (if x i = -4 then 1 else 0)
  rcases golayCode_surj_four T₀ hT₀_card target with ⟨c, hc, hct⟩
  let y := signFlipInt c x
  have hy_T0 : ∀ i ∈ T₀, y i = if i = i0 then -4 else 4 := by
    intro i hi
    have hci := hct i hi
    have hxi0 : x i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hxi : x i = 4 ∨ x i = -4 := (hvals i).resolve_left hxi0
    simp only [y, signFlipInt, hci, target]
    by_cases h : i = i0
    · subst h; rcases hxi with h4 | h4 <;> simp [h4]
    · rcases hxi with h4 | h4 <;> simp [h, h4]
  have hy_out : ∀ i ∉ T₀, y i = 0 := by
    intro i hi
    have hxi0 : x i = 0 := by simpa [T₀] using hi
    simp [y, signFlipInt, hxi0]
  rcases Sextet.exists_of_four T₀ hT₀_card with ⟨S, hS0⟩
  have hsum0 : ∑ j ∈ S.T 0, y j = 8 := by
    rw [hS0, ← Finset.add_sum_erase _ _ hi0, hy_T0 i0 hi0, if_pos rfl]
    have hrest : ∑ j ∈ T₀.erase i0, y j = 12 := by
      have h1 : ∀ j ∈ T₀.erase i0, y j = 4 := fun j hj => by
        rw [hy_T0 j (Finset.mem_of_mem_erase hj), if_neg (Finset.mem_erase.1 hj).1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hi0, hT₀_card]
      norm_num
    omega
  have hsum_ne : ∀ k : Fin 6, k ≠ 0 → ∑ j ∈ S.T k, y j = 0 := by
    intro k hk
    apply Finset.sum_eq_zero; intro j hj
    apply hy_out j
    rw [← hS0]; exact Finset.disjoint_left.1 (S.disj hk) hj
  refine ⟨zetaSextet S * diagFlip c, Co0.mul_mem (zetaSextet_mem_Co0 S) (diagFlip_mem_Mon hc).1, ?_⟩
  change zetaSextet S (diagFlip c (ofIntVec x)) ∈ F0
  rw [diagFlip_ofIntVec]
  have heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, y j := by
    intro k; by_cases hk : k = 0
    · subst hk; rw [hsum0]; norm_num
    · rw [hsum_ne k hk]; norm_num
  rw [zetaSextet_ofIntVec S heven]
  have heq : ofIntVec (zetaInt S y) = e8 i0 := by
    ext j
    simp only [ofIntVec_apply, zetaInt, e8]
    by_cases hj : j ∈ T₀
    · have hidx : S.idx j = 0 := S.idx_eq_of_mem (by rwa [hS0])
      simp only [hidx, ↓reduceIte, hsum0, hy_T0 j hj]
      by_cases hj0 : j = i0 <;> simp [hj0] <;> norm_num
    · have hne0 : S.idx j ≠ 0 := fun h => hj (by rw [← hS0, ← h]; exact S.mem_idx j)
      have hj0 : j ≠ i0 := fun h => hj (h ▸ hi0)
      simp only [hne0, ↓reduceIte, hsum_ne _ hne0, hy_out j hj, hj0]
      norm_num
  rw [heq]; exact e8_mem_F0 i0

/-- Descent Step 2: any norm-64 vector of shape `(6, 2^7, 0^16)` reduces to `F0`. -/
private lemma shape627_to_F0 {x : Fin 24 → ℤ} (hx : InLeechInt x)
    (hnorm : ∑ i : Fin 24, (x i) ^ 2 = 64)
    {i0 : Fin 24} (hi0 : x i0 = 6 ∨ x i0 = -6)
    (hrest : ∀ i : Fin 24, i ≠ i0 → x i = 0 ∨ x i = 2 ∨ x i = -2) :
    ∃ g ∈ Co0, g (ofIntVec x) ∈ F0 := by
  let O := Finset.univ.filter fun i : Fin 24 => x i ≠ 0
  have hi0_mem : i0 ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rcases hi0 with h | h <;> omega⟩
  have hO_card : O.card = 8 := by
    have hsum : ∑ i : Fin 24, (x i) ^ 2 = 36 + 4 * ((O.erase i0).card : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hsq0 : (x i0) ^ 2 = 36 := by rcases hi0 with h | h <;> rw [h] <;> norm_num
      have h1 : ∀ i ∈ Finset.univ.erase i0, (x i) ^ 2 = if i ∈ O.erase i0 then (4 : ℤ) else 0 := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_erase.1 hi).1
        rcases hrest i hne with h | h | h <;> simp [O, hne, h]
      rw [hsq0, Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have hf : (Finset.univ.erase i0).filter (fun i => i ∈ O.erase i0) = O.erase i0 := by
        ext i; simp [Finset.mem_erase]
      rw [hf]; change 36 + ((O.erase i0).card : ℤ) * 4 = 36 + 4 * ((O.erase i0).card : ℤ); ring
    have hc := Finset.card_erase_of_mem hi0_mem
    omega
  have hO_code : indVec O ∈ golayCode := by
    rcases hx with ⟨m, hm, hpar, hcode, _⟩
    have hm0 : m = 0 := by
      have := hpar i0; rcases hi0 with h | h <;> rcases hm with rfl | rfl <;> omega
    subst hm0
    have heq : indVec O = fun i => (((x i - 0) / 2 : ℤ) : ZMod 2) := by
      funext i; simp only [indVec, O, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : i = i0
      · subst h; rcases hi0 with h6 | h6 <;> (simp [h6]; decide)
      · rcases hrest i h with h' | h' | h' <;> (simp [h']; try decide)
    rw [heq]; exact hcode
  -- Pick 3 elements of `O.erase i0` (card 7 ≥ 3) to form a 4-subset `T₀ ⊆ O` containing `i0`!
  have hcard_er : 3 ≤ (O.erase i0).card := by rw [Finset.card_erase_of_mem hi0_mem, hO_card]; norm_num
  rcases Finset.exists_subset_card_eq hcard_er with ⟨A, hAsub, hAcard⟩
  let T₀ := insert i0 A
  have hi0_notA : i0 ∉ A := fun h => (Finset.mem_erase.1 (hAsub h)).1 rfl
  have hT₀_card : T₀.card = 4 := by rw [Finset.card_insert_of_notMem hi0_notA, hAcard]
  have hT₀_sub : T₀ ⊆ O := Finset.insert_subset hi0_mem (hAsub.trans (Finset.erase_subset _ _))
  -- Flip signs via `c ∈ golayCode` so `y = signFlipInt c x` is `(6, 2, 2, 2)` on `T₀`!
  let target : Fin 24 → ZMod 2 := fun i => if x i < 0 then 1 else 0
  rcases golayCode_surj_four T₀ hT₀_card target with ⟨c, hc, hct⟩
  let y := signFlipInt c x
  have hy_L : InLeechInt y := signFlipInt_inLeech hc hx
  have hy_norm : ∑ i : Fin 24, (y i) ^ 2 = 64 := by rw [signFlipInt_norm_sq, hnorm]
  have hy_T0 : ∀ i ∈ T₀, y i = if i = i0 then 6 else 2 := by
    intro i hi
    have hci := hct i hi
    simp only [y, signFlipInt, hci, target]
    by_cases h : i = i0
    · subst h; rcases hi0 with h6 | h6 <;> simp [h6]
    · have hne0 : x i ≠ 0 := (Finset.mem_filter.1 (hT₀_sub hi)).2
      rcases (hrest i h).resolve_left hne0 with h2 | h2 <;> simp [h, h2]
  have hy_outO : ∀ i ∉ O, y i = 0 := fun i hi => by
    have : x i = 0 := by simpa [O] using hi
    simp [y, signFlipInt, this]
  have hy_inO_ne : ∀ i ∈ O, i ≠ i0 → y i = 2 ∨ y i = -2 := by
    intro i hi hne
    have hne0 : x i ≠ 0 := (Finset.mem_filter.1 hi).2
    rcases (hrest i hne).resolve_left hne0 with h2 | h2 <;> (simp only [y, signFlipInt, h2]; split_ifs <;> simp)
  -- Extend `T₀` to a sextet `S`: `O \ T₀` must equal one of the tetrads `S.T k₁` (`k₁ ≠ 0`)!
  rcases Sextet.exists_of_four T₀ hT₀_card with ⟨S, hS0⟩
  have hO_tet : ∃ k₁ : Fin 6, k₁ ≠ 0 ∧ O \ T₀ = S.T k₁ := by
    have hne_sdiff : (O \ T₀).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset hT₀_sub, hO_card, hT₀_card]; norm_num)
    rcases hne_sdiff with ⟨j1, hj1⟩
    let k₁ := S.idx j1
    have hk₁_ne : k₁ ≠ 0 := fun h => (Finset.mem_sdiff.1 hj1).2 (by rw [← hS0, ← h]; exact S.mem_idx j1)
    refine ⟨k₁, hk₁_ne, ?_⟩
    by_contra hne_set
    have hne_oct : O ≠ T₀ ∪ S.T k₁ := by
      intro h; apply hne_set
      have hdisj : Disjoint T₀ (S.T k₁) := by rw [← hS0]; exact S.disj hk₁_ne.symm
      rw [h, Finset.union_sdiff_cancel_left hdisj]
    have hdisj_sd := octad_sdiff_disjoint hT₀_card hO_card hO_code hT₀_sub
      (by rw [Finset.card_union_of_disjoint (by rw [← hS0]; exact S.disj hk₁_ne.symm), hT₀_card, S.card_eq k₁])
      (by rw [← hS0]; exact S.octad 0 k₁ hk₁_ne.symm)
      Finset.subset_union_left hne_oct
    have hj1_in2 : j1 ∈ (T₀ ∪ S.T k₁) \ T₀ :=
      Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (S.mem_idx j1), (Finset.mem_sdiff.1 hj1).2⟩
    exact Finset.disjoint_left.1 hdisj_sd hj1 hj1_in2
  rcases hO_tet with ⟨k₁, hk₁_ne, hOT⟩
  have hsum0 : ∑ j ∈ S.T 0, y j = 12 := by
    rw [hS0, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self i0 A),
      hy_T0 i0 (Finset.mem_insert_self i0 A), if_pos rfl]
    have h1 : ∀ j ∈ T₀.erase i0, y j = 2 := fun j hj => by
      rw [hy_T0 j (Finset.mem_of_mem_erase hj), if_neg (Finset.mem_erase.1 hj).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_insert_self i0 A),
      hT₀_card]; norm_num
  have hsum_other : ∀ k : Fin 6, k ≠ 0 → k ≠ k₁ → ∀ j ∈ S.T k, y j = 0 := by
    intro k hk0 hkk1 j hj
    apply hy_outO j
    intro hjO
    by_cases hjT : j ∈ T₀
    · have hj0 : j ∈ S.T 0 := by rwa [hS0]
      exact hk0 ((S.idx_eq_of_mem hj).symm.trans (S.idx_eq_of_mem hj0))
    · have : j ∈ S.T k₁ := by rw [← hOT]; exact Finset.mem_sdiff.2 ⟨hjO, hjT⟩
      exact hkk1 ((S.idx_eq_of_mem hj).symm.trans (S.idx_eq_of_mem this))
  have hsum_k1_mod8 : (∑ j ∈ S.T k₁, y j) % 8 = 4 := by
    have hsum_all : ∑ j : Fin 24, y j = 12 + ∑ j ∈ S.T k₁, y j := by
      rw [S.sum_univ y, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6)), hsum0]
      congr 1
      rw [Finset.sum_eq_single k₁]
      · intro k hk hkk1
        exact Finset.sum_eq_zero fun j hj => hsum_other k (Finset.mem_erase.1 hk).1 hkk1 j hj
      · intro h; exact absurd (Finset.mem_erase.2 ⟨hk₁_ne, Finset.mem_univ k₁⟩) h
    rcases hy_L with ⟨m, hm, hpar, _, hsum_y⟩
    have hm0 : m = 0 := by
      have := hpar i0; rw [hy_T0 i0 (Finset.mem_insert_self i0 A), if_pos rfl] at this
      rcases hm with rfl | rfl <;> omega
    subst hm0; rw [hsum_all] at hsum_y; omega
  have hsum_k1_cases : ∑ j ∈ S.T k₁, y j = 4 ∨ ∑ j ∈ S.T k₁, y j = -4 := by
    have hbd1 : -(8 : ℤ) ≤ ∑ j ∈ S.T k₁, y j := by
      calc -(8 : ℤ) = ∑ _j ∈ S.T k₁, (-2 : ℤ) := by rw [Finset.sum_const, S.card_eq k₁]; norm_num
        _ ≤ ∑ j ∈ S.T k₁, y j := Finset.sum_le_sum fun j hj => by
          have hjO : j ∈ O := (Finset.mem_sdiff.1 (hOT.symm ▸ hj)).1
          have hjne : j ≠ i0 := fun h => (Finset.mem_sdiff.1 (hOT.symm ▸ hj)).2 (h ▸ Finset.mem_insert_self i0 A)
          rcases hy_inO_ne j hjO hjne with h2 | h2 <;> omega
    have hbd2 : ∑ j ∈ S.T k₁, y j ≤ 8 := by
      calc ∑ j ∈ S.T k₁, y j ≤ ∑ _j ∈ S.T k₁, (2 : ℤ) := Finset.sum_le_sum fun j hj => by
            have hjO : j ∈ O := (Finset.mem_sdiff.1 (hOT.symm ▸ hj)).1
            have hjne : j ≠ i0 := fun h => (Finset.mem_sdiff.1 (hOT.symm ▸ hj)).2 (h ▸ Finset.mem_insert_self i0 A)
            rcases hy_inO_ne j hjO hjne with h2 | h2 <;> omega
        _ = 8 := by rw [Finset.sum_const, S.card_eq k₁]; norm_num
    omega
  -- Now `z = zetaInt S y` has all entries in `{0, 4, -4}`!
  let z := zetaInt S y
  have hz_L : InLeechInt z := zetaInt_inLeech S hy_L
  have hz_norm : ∑ i : Fin 24, (z i) ^ 2 = 64 := by rw [zetaInt_norm_sq S hy_L, hy_norm]
  have hz_vals : ∀ i : Fin 24, z i = 0 ∨ z i = 4 ∨ z i = -4 := by
    intro i
    simp only [z, zetaInt]
    by_cases h0 : S.idx i = 0
    · simp only [h0, ↓reduceIte, hsum0]
      have hiT : i ∈ T₀ := by rw [← hS0, ← h0]; exact S.mem_idx i
      rw [hy_T0 i hiT]; split_ifs <;> omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : S.idx i = k₁
      · rw [h1]
        have hiT : i ∈ S.T k₁ := by rw [← h1]; exact S.mem_idx i
        have hiO : i ∈ O := (Finset.mem_sdiff.1 (hOT.symm ▸ hiT)).1
        have hine : i ≠ i0 := fun h => (Finset.mem_sdiff.1 (hOT.symm ▸ hiT)).2 (h ▸ Finset.mem_insert_self i0 A)
        rcases hy_inO_ne i hiO hine with h2 | h2 <;> rcases hsum_k1_cases with hs | hs <;>
          (rw [h2, hs]; omega)
      · have hyi0 : y i = 0 := hsum_other (S.idx i) h0 h1 i (S.mem_idx i)
        have hsum0' : ∑ j ∈ S.T (S.idx i), y j = 0 :=
          Finset.sum_eq_zero fun j hj => hsum_other (S.idx i) h0 h1 j hj
        rw [hyi0, hsum0']; omega
  rcases shape4444_to_F0 hz_L hz_norm hz_vals with ⟨g₁, hg₁, hF⟩
  refine ⟨g₁ * (zetaSextet S * diagFlip c),
    Co0.mul_mem hg₁ (Co0.mul_mem (zetaSextet_mem_Co0 S) (diagFlip_mem_Mon hc).1), ?_⟩
  change g₁ (zetaSextet S (diagFlip c (ofIntVec x))) ∈ F0
  rw [diagFlip_ofIntVec]
  have heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, y j := by
    intro k; by_cases h0 : k = 0
    · subst h0; rw [hsum0]; norm_num
    · by_cases h1 : k = k₁
      · subst h1; rcases hsum_k1_cases with hs | hs <;> (rw [hs]; norm_num)
      · rw [Finset.sum_eq_zero fun j hj => hsum_other k h0 h1 j hj]; norm_num
  rw [zetaSextet_ofIntVec S heven]
  exact hF

/-- Descent Step 3: any odd norm-64 vector reduces in 1 step to `(6, 2^7, 0^16)` and hence to `F0`. -/
private lemma odd_norm64_to_F0 {x : Fin 24 → ℤ} (hx : InLeechInt x)
    (hnorm : ∑ i : Fin 24, (x i) ^ 2 = 64)
    (hodd : ∀ i : Fin 24, x i % 2 = 1) :
    ∃ g ∈ Co0, g (ofIntVec x) ∈ F0 := by
  -- Step 3a: flip signs by `cx ∈ golayCode` so every entry `y i ≡ 1 (mod 4)`!
  rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
  have hm1 : m = 1 := by have := hpar 0; have := hodd 0; rcases hm with rfl | rfl <;> omega
  subst hm1
  let cx : Fin 24 → ZMod 2 := fun i => (((x i - 1) / 2 : ℤ) : ZMod 2)
  let y := signFlipInt cx x
  have hy_L : InLeechInt y := signFlipInt_inLeech hcode ⟨1, Or.inr rfl, hpar, hcode, hsum⟩
  have hy_norm : ∑ i : Fin 24, (y i) ^ 2 = 64 := by rw [signFlipInt_norm_sq, hnorm]
  have hy_mod4 : ∀ i : Fin 24, y i % 4 = 1 := by
    intro i
    have hi := hpar i
    simp only [y, signFlipInt]
    rcases zmod2_cases (cx i) with h0 | h1
    · have : (((x i - 1) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := h0
      rw [zmod2_intCast_eq_iff] at this
      simp only [h0, zero_ne_one, ↓reduceIte]; omega
    · have : (((x i - 1) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := h1
      rw [zmod2_intCast_eq_iff] at this
      simp only [h1, ↓reduceIte]; omega
  -- Every `y i ∈ {1, -3, 5}`!
  have hy_vals : ∀ i : Fin 24, y i = 1 ∨ y i = -3 ∨ y i = 5 := by
    intro i
    have h4 := hy_mod4 i
    have hge1 : ∀ j : Fin 24, (1 : ℤ) ≤ (y j) ^ 2 := fun j => by
      have hj := hy_mod4 j; have hne : y j ≠ 0 := by omega
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have hle41 : (y i) ^ 2 ≤ 41 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => (y j) ^ 2) (Finset.mem_univ i)
      have hrest : (23 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by
        calc (23 : ℤ) = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by simp [Finset.card_erase_of_mem]
          _ ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := Finset.sum_le_sum fun j _ => hge1 j
      omega
    have hb1 : -7 < y i := by nlinarith
    have hb2 : y i < 7 := by nlinarith
    omega
  let S5 := Finset.univ.filter fun i : Fin 24 => y i = 5
  let S3 := Finset.univ.filter fun i : Fin 24 => y i = -3
  have hcnt : 3 * S5.card + S3.card = 5 := by
    have hsum_sq : ∑ i : Fin 24, (y i) ^ 2 = 24 + 24 * (S5.card : ℤ) + 8 * (S3.card : ℤ) := by
      have h1 : ∀ i : Fin 24, (y i) ^ 2 =
          1 + (if y i = 5 then (24 : ℤ) else 0) + (if y i = -3 then (8 : ℤ) else 0) := by
        intro i; rcases hy_vals i with h | h | h <;> simp [h]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_fin]
      change 24 * 1 + (S5.card : ℤ) * 24 + (S3.card : ℤ) * 8 = 24 + 24 * (S5.card : ℤ) + 8 * (S3.card : ℤ)
      ring
    omega
  -- Helper to finish once we have `c' ∈ golayCode`, `S : Sextet`, `z = zetaInt S (signFlipInt c' y)` of shape `(6, 2^7)`
  have hfinish : ∀ (c' : Fin 24 → ZMod 2) (hc' : c' ∈ golayCode) (S : Sextet) (i6 : Fin 24),
      let z := zetaInt S (signFlipInt c' y)
      (z i6 = 6 ∨ z i6 = -6) →
      (∀ i : Fin 24, i ≠ i6 → z i = 0 ∨ z i = 2 ∨ z i = -2) →
      ∃ g ∈ Co0, g (ofIntVec x) ∈ F0 := by
    intro c' hc' S i6 z hi6 hrest
    have hy'_L : InLeechInt (signFlipInt c' y) := signFlipInt_inLeech hc' hy_L
    have hz_L : InLeechInt z := zetaInt_inLeech S hy'_L
    have hz_norm : ∑ i : Fin 24, (z i) ^ 2 = 64 := by
      rw [zetaInt_norm_sq S hy'_L, signFlipInt_norm_sq, hy_norm]
    rcases shape627_to_F0 hz_L hz_norm hi6 hrest with ⟨g₁, hg₁, hF⟩
    refine ⟨g₁ * (zetaSextet S * (diagFlip c' * diagFlip cx)),
      Co0.mul_mem hg₁ (Co0.mul_mem (zetaSextet_mem_Co0 S)
        (Co0.mul_mem (diagFlip_mem_Mon hc').1 (diagFlip_mem_Mon hcode).1)), ?_⟩
    change g₁ (zetaSextet S (diagFlip c' (diagFlip cx (ofIntVec x)))) ∈ F0
    rw [diagFlip_ofIntVec, diagFlip_ofIntVec]
    have heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, signFlipInt c' y j := by
      intro k
      have h1 : ∀ j ∈ S.T k, (signFlipInt c' y j - 1) % 2 = 0 := fun j _ => by
        have := hy_mod4 j; simp only [signFlipInt]; split_ifs <;> omega
      have h2 : 2 ∣ ∑ j ∈ S.T k, (signFlipInt c' y j - 1) :=
        Finset.dvd_sum fun j hj => Int.dvd_of_emod_eq_zero (h1 j hj)
      rw [Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k] at h2
      simp only [nsmul_eq_mul] at h2; omega
    rw [zetaSextet_ofIntVec S heven]
    exact hF
  -- Two cases from `3 * S5.card + S3.card = 5`: `(1, 2)` or `(0, 5)`!
  have hcases : (S5.card = 1 ∧ S3.card = 2) ∨ (S5.card = 0 ∧ S3.card = 5) := by omega
  rcases hcases with ⟨h5, h3⟩ | ⟨h5, h3⟩
  · -- Case `(5, -3, -3, 1^21)`
    rcases Finset.card_eq_one.1 h5 with ⟨i5, hi5_eq⟩
    rcases Finset.card_eq_two.1 h3 with ⟨a, b, hab, h3_eq⟩
    have hi5_mem : i5 ∈ S5 := by rw [hi5_eq]; simp
    have ha_mem : a ∈ S3 := by rw [h3_eq]; simp
    have hb_mem : b ∈ S3 := by rw [h3_eq]; simp
    have hy5 : y i5 = 5 := (Finset.mem_filter.1 hi5_mem).2
    have hya : y a = -3 := (Finset.mem_filter.1 ha_mem).2
    have hyb : y b = -3 := (Finset.mem_filter.1 hb_mem).2
    have hi5a : i5 ≠ a := fun h => by subst h; omega
    have hi5b : i5 ≠ b := fun h => by subst h; omega
    -- Pick a 4th coordinate `i1 ∉ {i5, a, b}`
    have hlt3 : ({i5, a, b} : Finset (Fin 24)).card < (Finset.univ : Finset (Fin 24)).card := by
      calc ({i5, a, b} : Finset (Fin 24)).card ≤ ({a, b} : Finset (Fin 24)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ < 24 := by norm_num
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt3 with ⟨i1, _, hi1_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi1_not
    rcases hi1_not with ⟨hi1_5, hi1_a, hi1_b⟩
    have h51 : i5 ≠ i1 := Ne.symm hi1_5
    have ha1 : a ≠ i1 := Ne.symm hi1_a
    have hb1 : b ≠ i1 := Ne.symm hi1_b
    let T₀ : Finset (Fin 24) := {i5, a, b, i1}
    have hT₀_card : T₀.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hi5a, hi5b, h51]),
        Finset.card_insert_of_notMem (by simp [hab, ha1]),
        Finset.card_pair hb1]
    have hy_out : ∀ i ∉ T₀, y i = 1 := by
      intro i hi
      rcases hy_vals i with h1 | h3' | h5'
      · exact h1
      · exfalso; apply hi
        have : i ∈ S3 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h3'⟩
        rw [h3_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp [T₀]
      · exfalso; apply hi
        have : i ∈ S5 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5'⟩
        rw [hi5_eq] at this; simp only [Finset.mem_singleton] at this
        subst this; simp [T₀]
    have hy1 : y i1 = 1 := by
      rcases hy_vals i1 with h1 | h3' | h5'
      · exact h1
      · exfalso
        have : i1 ∈ S3 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h3'⟩
        rw [h3_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> contradiction
      · exfalso
        have : i1 ∈ S5 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5'⟩
        rw [hi5_eq] at this; simp only [Finset.mem_singleton] at this
        contradiction
    -- Pick `c' ∈ golayCode` flipping ONLY `i5` on `T₀`!
    rcases golayCode_surj_four T₀ hT₀_card (fun i => if i = i5 then 1 else 0) with ⟨c', hc', hc't⟩
    rcases Sextet.exists_of_four T₀ hT₀_card with ⟨S, hS0⟩
    have hc'0_sum : (∑ j ∈ S.T 0, if c' j = 1 then (1 : ℤ) else 0) % 2 = 1 := by
      rw [hS0]
      have h1 : ∀ j ∈ T₀, (if c' j = 1 then (1 : ℤ) else 0) = if j = i5 then 1 else 0 := fun j hj => by
        rw [hc't j hj]; by_cases hji : j = i5 <;> simp [hji]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos (by simp [T₀])]; norm_num
    have hc5 : c' i5 = 1 := by simpa using hc't i5 (by simp [T₀])
    have hca : c' a = 0 := by simpa [hi5a.symm] using hc't a (by simp [T₀])
    have hcb : c' b = 0 := by simpa [hi5b.symm] using hc't b (by simp [T₀])
    have hc1 : c' i1 = 0 := by simpa [hi1_5] using hc't i1 (by simp [T₀])
    have hsum0 : ∑ j ∈ S.T 0, signFlipInt c' y j = -10 := by
      rw [hS0]
      simp only [T₀]
      rw [Finset.sum_insert (by simp [hi5a, hi5b, h51]),
        Finset.sum_insert (by simp [hab, ha1]),
        Finset.sum_pair hb1]
      simp [signFlipInt, hc5, hca, hcb, hc1, hy5, hya, hyb, hy1]
    apply hfinish c' hc' S i1
    · -- `z i1 = -6`!
      right
      have hi1T : i1 ∈ S.T 0 := by rw [hS0]; simp [T₀]
      rw [zetaInt, S.idx_eq_of_mem hi1T, if_pos rfl, hsum0]
      simp [signFlipInt, hc1, hy1]
    · intro i hi
      by_cases hiT : i ∈ T₀
      · have hidx : S.idx i = 0 := S.idx_eq_of_mem (by rwa [hS0])
        rw [zetaInt, hidx, if_pos rfl, hsum0]
        simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hiT
        rcases hiT with rfl | rfl | rfl | rfl
        · simp [signFlipInt, hc5, hy5]
        · simp [signFlipInt, hca, hya]
        · simp [signFlipInt, hcb, hyb]
        · exact absurd rfl hi
      · -- `i ∈ S.T k` for `k ≠ 0`: all 4 entries of `y` on `S.T k` are `1`, and `|c' ∩ S.T k|` is odd!
        let k := S.idx i
        have hk0 : k ≠ 0 := fun h => hiT (by rw [← hS0, ← h]; exact S.mem_idx i)
        have hpar_k : (∑ j ∈ S.T k, if c' j = 1 then (1 : ℤ) else 0) % 2 = 1 := by
          rw [S.inter_parity_const hc' k, hc'0_sum]
        have hsum_k : ∑ j ∈ S.T k, signFlipInt c' y j =
            4 - 2 * ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) := by
          have h1 : ∀ j ∈ S.T k, signFlipInt c' y j = 1 - 2 * (if c' j = 1 then (1 : ℤ) else 0) := by
            intro j hj
            have hjnot : j ∉ T₀ := fun h => hk0 (S.idx_eq_of_mem hj |>.symm.trans (S.idx_eq_of_mem (by rwa [hS0])))
            simp only [signFlipInt, hy_out j hjnot]; split_ifs <;> norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k, ← Finset.mul_sum]
          simp only [nsmul_eq_mul]; ring
        have hbd1 : 0 ≤ ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
        have hbd2 : ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) ≤ 4 := by
          calc _ ≤ ∑ _j ∈ S.T k, (1 : ℤ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
            _ = 4 := by rw [Finset.sum_const, S.card_eq k]; norm_num
        have hs_cases : ∑ j ∈ S.T k, signFlipInt c' y j = 2 ∨ ∑ j ∈ S.T k, signFlipInt c' y j = -2 := by
          omega
        simp only [zetaInt, hk0, ↓reduceIte]
        have hyi : signFlipInt c' y i = 1 ∨ signFlipInt c' y i = -1 := by
          simp only [signFlipInt, hy_out i hiT]; split_ifs <;> simp
        rcases hyi with h1 | h1 <;> rcases hs_cases with hs | hs <;> (rw [h1, hs]; omega)
  · -- Case `(-3^5, 1^19)`
    have hcard4 : 4 ≤ S3.card := by omega
    rcases Finset.exists_subset_card_eq hcard4 with ⟨T₀, hT₀_sub, hT₀_card⟩
    have hrem_card : (S3 \ T₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hT₀_sub, h3, hT₀_card]
    rcases Finset.card_eq_one.1 hrem_card with ⟨i5, hi5_eq⟩
    have hi5_mem : i5 ∈ S3 \ T₀ := by rw [hi5_eq]; simp
    have hyi5 : y i5 = -3 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi5_mem).1).2
    have hi5_notT0 : i5 ∉ T₀ := (Finset.mem_sdiff.1 hi5_mem).2
    have hT0_ne : T₀.Nonempty := Finset.card_pos.1 (by omega)
    rcases hT0_ne with ⟨i1, hi1⟩
    have hy_T0 : ∀ i ∈ T₀, y i = -3 := fun i hi => (Finset.mem_filter.1 (hT₀_sub hi)).2
    have hy_out : ∀ i ∉ T₀, i ≠ i5 → y i = 1 := by
      intro i hi hne
      rcases hy_vals i with h1 | h3' | h5'
      · exact h1
      · exfalso
        have : i ∈ S3 \ T₀ := Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h3'⟩, hi⟩
        rw [hi5_eq] at this; exact hne (Finset.mem_singleton.1 this)
      · exfalso
        have : i ∈ S5 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5'⟩
        have hemp : S5 = ∅ := Finset.card_eq_zero.1 h5
        rw [hemp] at this; exact Finset.notMem_empty i this
    -- Pick `c' ∈ golayCode` flipping ONLY `i1` on `T₀`!
    rcases golayCode_surj_four T₀ hT₀_card (fun i => if i = i1 then 1 else 0) with ⟨c', hc', hc't⟩
    rcases Sextet.exists_of_four T₀ hT₀_card with ⟨S, hS0⟩
    have hc'0_sum : (∑ j ∈ S.T 0, if c' j = 1 then (1 : ℤ) else 0) % 2 = 1 := by
      rw [hS0]
      have h1 : ∀ j ∈ T₀, (if c' j = 1 then (1 : ℤ) else 0) = if j = i1 then 1 else 0 := fun j hj => by
        rw [hc't j hj]; by_cases hji : j = i1 <;> simp [hji]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos hi1]; norm_num
    have hsum0 : ∑ j ∈ S.T 0, signFlipInt c' y j = -6 := by
      rw [hS0, ← Finset.add_sum_erase _ _ hi1]
      have hc1 : c' i1 = 1 := by simpa using hc't i1 hi1
      have hrest : ∑ j ∈ T₀.erase i1, signFlipInt c' y j = -9 := by
        have h1 : ∀ j ∈ T₀.erase i1, signFlipInt c' y j = -3 := fun j hj => by
          have hne : j ≠ i1 := (Finset.mem_erase.1 hj).1
          have hcj : c' j = 0 := by simpa [hne] using hc't j (Finset.mem_of_mem_erase hj)
          simp [signFlipInt, hcj, hy_T0 j (Finset.mem_of_mem_erase hj)]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hi1, hT₀_card]; norm_num
      rw [hrest]; simp [signFlipInt, hc1, hy_T0 i1 hi1]
    apply hfinish c' hc' S i1
    · -- `z i1 = -6`!
      right
      have hi1T : i1 ∈ S.T 0 := by rw [hS0]; exact hi1
      have hc1 : c' i1 = 1 := by simpa using hc't i1 hi1
      rw [zetaInt, S.idx_eq_of_mem hi1T, if_pos rfl, hsum0]
      simp [signFlipInt, hc1, hy_T0 i1 hi1]
    · intro i hi
      by_cases hiT : i ∈ T₀
      · have hidx : S.idx i = 0 := S.idx_eq_of_mem (by rwa [hS0])
        have hci : c' i = 0 := by simpa [hi] using hc't i hiT
        rw [zetaInt, hidx, if_pos rfl, hsum0]
        left; simp [signFlipInt, hci, hy_T0 i hiT]
      · let k := S.idx i
        have hk0 : k ≠ 0 := fun h => hiT (by rw [← hS0, ← h]; exact S.mem_idx i)
        have hpar_k : (∑ j ∈ S.T k, if c' j = 1 then (1 : ℤ) else 0) % 2 = 1 := by
          rw [S.inter_parity_const hc' k, hc'0_sum]
        have hbd1 : 0 ≤ ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
        have hbd2 : ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) ≤ 4 := by
          calc _ ≤ ∑ _j ∈ S.T k, (1 : ℤ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
            _ = 4 := by rw [Finset.sum_const, S.card_eq k]; norm_num
        by_cases hi5k : i5 ∈ S.T k
        · -- `S.T k` contains `i5` (value `-3`) and 3 ones!
          let n1 := ∑ j ∈ (S.T k).erase i5, (if c' j = 1 then (1 : ℤ) else 0)
          have hn1_bd1 : 0 ≤ n1 := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
          have hn1_bd2 : n1 ≤ 3 := by
            calc n1 ≤ ∑ _j ∈ (S.T k).erase i5, (1 : ℤ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
              _ = 3 := by rw [Finset.sum_const, Finset.card_erase_of_mem hi5k, S.card_eq k]; norm_num
          have hsum_er : ∑ j ∈ (S.T k).erase i5, signFlipInt c' y j = 3 - 2 * n1 := by
            have h1 : ∀ j ∈ (S.T k).erase i5, signFlipInt c' y j = 1 - 2 * (if c' j = 1 then (1 : ℤ) else 0) := by
              intro j hj
              have hjne : j ≠ i5 := (Finset.mem_erase.1 hj).1
              have hjnot : j ∉ T₀ := fun h => hk0 (S.idx_eq_of_mem (Finset.mem_of_mem_erase hj) |>.symm.trans (S.idx_eq_of_mem (by rwa [hS0])))
              simp only [signFlipInt, hy_out j hjnot hjne]; split_ifs <;> norm_num
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_erase_of_mem hi5k, S.card_eq k, ← Finset.mul_sum]
            simp only [nsmul_eq_mul]; change 3 * 1 - 2 * n1 = 3 - 2 * n1; ring
          have hsum_k : ∑ j ∈ S.T k, signFlipInt c' y j = signFlipInt c' y i5 + (3 - 2 * n1) := by
            rw [← Finset.add_sum_erase _ _ hi5k, hsum_er]
          have hpar_split : (if c' i5 = 1 then (1 : ℤ) else 0) + n1 =
              ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) :=
            Finset.add_sum_erase _ (fun j => if c' j = 1 then (1 : ℤ) else 0) hi5k
          have hz_eq : zetaInt S (signFlipInt c' y) i =
              signFlipInt c' y i - (∑ j ∈ S.T k, signFlipInt c' y j) / 2 := by
            rw [zetaInt]; exact if_neg hk0
          rw [hz_eq, hsum_k]
          by_cases hii5 : i = i5
          · subst hii5
            rcases zmod2_cases (c' i) with hc0 | hc1
            · simp only [signFlipInt, hc0, zero_ne_one, ↓reduceIte, hyi5] at hpar_split ⊢; omega
            · simp only [signFlipInt, hc1, ↓reduceIte, hyi5] at hpar_split ⊢; omega
          · have hyi : signFlipInt c' y i = 1 ∨ signFlipInt c' y i = -1 := by
              simp only [signFlipInt, hy_out i hiT hii5]; split_ifs <;> simp
            rcases zmod2_cases (c' i5) with hc0 | hc1
            · have hsi5 : signFlipInt c' y i5 = -3 := by simp [signFlipInt, hc0, hyi5]
              simp only [hc0, zero_ne_one, ↓reduceIte] at hpar_split
              rw [hsi5]
              by_cases hn3 : n1 = 3
              · have hci1 : c' i = 1 := by
                  by_contra hci0
                  have hle2 : n1 ≤ 2 := by
                    have hi_er : i ∈ (S.T k).erase i5 := Finset.mem_erase.2 ⟨hii5, S.mem_idx i⟩
                    rw [show n1 = (if c' i = 1 then (1 : ℤ) else 0) +
                        ∑ j ∈ ((S.T k).erase i5).erase i, (if c' j = 1 then (1 : ℤ) else 0) from
                        (Finset.add_sum_erase _ _ hi_er).symm]
                    simp only [hci0, ↓reduceIte, zero_add]
                    calc _ ≤ ∑ _j ∈ ((S.T k).erase i5).erase i, (1 : ℤ) :=
                          Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
                      _ = 2 := by
                          rw [Finset.sum_const, Finset.card_erase_of_mem hi_er,
                            Finset.card_erase_of_mem hi5k, S.card_eq k]; norm_num
                  omega
                have hyi_neg : signFlipInt c' y i = -1 := by simp [signFlipInt, hci1, hy_out i hiT hii5]
                rw [hyi_neg]; omega
              · rcases hyi with h1 | h1 <;> (rw [h1]; omega)
            · have hsi5 : signFlipInt c' y i5 = 3 := by simp [signFlipInt, hc1, hyi5]
              simp only [hc1, ↓reduceIte] at hpar_split
              rw [hsi5]
              by_cases hn0 : n1 = 0
              · have hci0 : c' i = 0 := by
                  by_contra hci1'
                  have hci1 : c' i = 1 := (zmod2_cases (c' i)).resolve_left hci1'
                  have hge1 : 1 ≤ n1 := by
                    have hi_er : i ∈ (S.T k).erase i5 := Finset.mem_erase.2 ⟨hii5, S.mem_idx i⟩
                    rw [show n1 = (if c' i = 1 then (1 : ℤ) else 0) +
                        ∑ j ∈ ((S.T k).erase i5).erase i, (if c' j = 1 then (1 : ℤ) else 0) from
                        (Finset.add_sum_erase _ _ hi_er).symm]
                    simp only [hci1, ↓reduceIte]
                    have hnn : 0 ≤ ∑ j ∈ ((S.T k).erase i5).erase i, (if c' j = 1 then (1 : ℤ) else 0) :=
                      Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
                    omega
                  omega
                have hyi_pos : signFlipInt c' y i = 1 := by simp [signFlipInt, hci0, hy_out i hiT hii5]
                rw [hyi_pos]; omega
              · rcases hyi with h1 | h1 <;> (rw [h1]; omega)
        · -- `S.T k` does not contain `i5`: all 4 entries of `y` on `S.T k` are `1`!
          have hsum_k : ∑ j ∈ S.T k, signFlipInt c' y j =
              4 - 2 * ∑ j ∈ S.T k, (if c' j = 1 then (1 : ℤ) else 0) := by
            have h1 : ∀ j ∈ S.T k, signFlipInt c' y j = 1 - 2 * (if c' j = 1 then (1 : ℤ) else 0) := by
              intro j hj
              have hjne : j ≠ i5 := fun h => hi5k (h ▸ hj)
              have hjnot : j ∉ T₀ := fun h => hk0 (S.idx_eq_of_mem hj |>.symm.trans (S.idx_eq_of_mem (by rwa [hS0])))
              simp only [signFlipInt, hy_out j hjnot hjne]; split_ifs <;> norm_num
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, S.card_eq k, ← Finset.mul_sum]
            simp only [nsmul_eq_mul]; ring
          have hs_cases : ∑ j ∈ S.T k, signFlipInt c' y j = 2 ∨ ∑ j ∈ S.T k, signFlipInt c' y j = -2 := by
            omega
          have hz_eq : zetaInt S (signFlipInt c' y) i =
              signFlipInt c' y i - (∑ j ∈ S.T k, signFlipInt c' y j) / 2 := by
            rw [zetaInt]; exact if_neg hk0
          rw [hz_eq]
          have hine5 : i ≠ i5 := fun h => hi5k (h ▸ S.mem_idx i)
          have hyi : signFlipInt c' y i = 1 ∨ signFlipInt c' y i = -1 := by
            simp only [signFlipInt, hy_out i hiT hine5]; split_ifs <;> simp
          rcases hyi with h1 | h1 <;> rcases hs_cases with hs | hs <;> (rw [h1, hs]; omega)

/-- Descent Step 4 (Full Theorem): EVERY norm-64 vector in `Λ_24` can be mapped into `F0` by `Co0`. -/
private lemma norm64_reduces_to_F0 {x : Fin 24 → ℤ} (hx : InLeechInt x)
    (hnorm : ∑ i : Fin 24, (x i) ^ 2 = 64) :
    ∃ g ∈ Co0, g (ofIntVec x) ∈ F0 := by
  rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
  rcases hm with rfl | rfl
  · -- Even case
    let cx : Fin 24 → ZMod 2 := fun i => (((x i - 0) / 2 : ℤ) : ZMod 2)
    by_cases hcx : cx = 0
    · -- All coordinates divisible by 4, so `(x i / 4)^2` sums to 4!
      have h4 : ∀ i : Fin 24, 4 ∣ x i := fun i => by
        have hi := hpar i
        have : (((x i - 0) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := congr_fun hcx i
        rw [zmod2_intCast_eq_iff] at this; omega
      by_cases hex8 : ∃ i0 : Fin 24, x i0 = 8 ∨ x i0 = -8
      · rcases hex8 with ⟨i0, hi0⟩
        have hother : ∀ j : Fin 24, j ≠ i0 → x j = 0 := by
          intro j hj
          have hsq0 : (x i0) ^ 2 = 64 := by rcases hi0 with h | h <;> rw [h] <;> norm_num
          have hsum_er : ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 = 0 := by
            have := Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ i0)
            omega
          have hj0 : (x j) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 hsum_er j
              (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
          exact sq_eq_zero_iff.1 hj0
        refine ⟨1, Co0.one_mem, ?_⟩
        rcases hi0 with h8 | h8
        · have : ofIntVec x = e8 i0 := by
            ext k; simp only [ofIntVec_apply, e8]; by_cases hk : k = i0
            · subst hk; simp [h8]
            · simp [hk, hother k hk]
          simpa [this] using e8_mem_F0 i0
        · have : ofIntVec x = -e8 i0 := by
            ext k; simp only [ofIntVec_apply, PiLp.neg_apply, e8]; by_cases hk : k = i0
            · subst hk; simp [h8]
            · simp [hk, hother k hk]
          simpa [this] using neg_e8_mem_F0 i0
      · push Not at hex8
        have hvals : ∀ i : Fin 24, x i = 0 ∨ x i = 4 ∨ x i = -4 := by
          intro i
          have hle64 : (x i) ^ 2 ≤ 64 := by
            rw [← hnorm]; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          rcases h4 i with ⟨q, hq⟩
          have hqle : q ^ 2 ≤ 4 := by rw [hq] at hle64; nlinarith
          have hqb1 : -2 ≤ q := by nlinarith
          have hqb2 : q ≤ 2 := by nlinarith
          have hne8 := hex8 i
          omega
        exact shape4444_to_F0 ⟨0, Or.inl rfl, hpar, hcode, hsum⟩ hnorm hvals
    · -- Nonzero `cx ∈ golayCode`: cannot have `wt cx = 24` (norm would be ≥ 96 > 64), so `8 ≤ wt cx ≤ 16`!
      have hwt_lt24 : wt cx < 24 := by
        by_contra hge
        have h24 : wt cx = 24 := le_antisymm (by
          calc wt cx ≤ (Finset.univ : Finset (Fin 24)).card := Finset.card_filter_le _ _
            _ = 24 := by simp) (by omega)
        have hge4 : ∀ i : Fin 24, (4 : ℤ) ≤ (x i) ^ 2 := by
          intro i
          have hi : i ∈ suppVec cx := by
            have : suppVec cx = Finset.univ := Finset.eq_univ_of_card _ (by simpa [card_suppVec] using h24)
            rw [this]; exact Finset.mem_univ i
          have hci : cx i ≠ 0 := (Finset.mem_filter.1 hi).2
          have hpar_i := hpar i
          have hne0 : x i ≠ 0 := fun h => hci (by simp [cx, h])
          have h2 : x i ≤ -2 ∨ 2 ≤ x i := by omega
          rcases h2 with h2 | h2 <;> nlinarith
        have hge96 : (96 : ℤ) ≤ ∑ i : Fin 24, (x i) ^ 2 := by
          calc (96 : ℤ) = ∑ _i : Fin 24, (4 : ℤ) := by simp
            _ ≤ ∑ i : Fin 24, (x i) ^ 2 := Finset.sum_le_sum fun i _ => hge4 i
        omega
      have hwt_cases : wt cx = 8 ∨ wt cx = 12 ∨ wt cx = 16 := by
        have hmem : wt cx = 0 ∨ wt cx = 8 ∨ wt cx = 12 ∨ wt cx = 16 ∨ wt cx = 24 := golayCode_wt_mem hcode
        rcases hmem with h0 | h8 | h12 | h16 | h24
        · exfalso; exact hcx (by funext j; have := Finset.card_eq_zero.1 h0; simp only [Pi.zero_apply]; by_contra h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩) (by rw [this]; simp))
        · exact Or.inl h8
        · exact Or.inr (Or.inl h12)
        · exact Or.inr (Or.inr h16)
        · omega
      have hcard_in : 1 ≤ (suppVec cx).card := by
        rw [card_suppVec]; rcases hwt_cases with h | h | h <;> omega
      have hcard_out : 3 ≤ (Finset.univ \ suppVec cx).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, card_suppVec]
        rcases hwt_cases with h | h | h <;> omega
      rcases Finset.card_pos.1 (by omega : 0 < (suppVec cx).card) with ⟨a, ha⟩
      rcases Finset.exists_subset_card_eq hcard_out with ⟨B, hBsub, hBcard⟩
      have ha_notB : a ∉ B := fun h => (Finset.mem_sdiff.1 (hBsub h)).2 ha
      let T₀ := insert a B
      have hT₀_card : T₀.card = 4 := by rw [Finset.card_insert_of_notMem ha_notB, hBcard]
      rcases Sextet.exists_of_four T₀ hT₀_card with ⟨S, hS0⟩
      -- Since `|T₀ ∩ suppVec cx| = 1` is odd, `zetaInt S x` is ODD!
      have hx_L : InLeechInt x := ⟨0, Or.inl rfl, hpar, hcode, hsum⟩
      let y := zetaInt S x
      have hy_L : InLeechInt y := zetaInt_inLeech S hx_L
      have hy_norm : ∑ i : Fin 24, (y i) ^ 2 = 64 := by rw [zetaInt_norm_sq S hx_L, hnorm]
      have hy_odd : ∀ i : Fin 24, y i % 2 = 1 := by
        -- Show `(∑ j ∈ S.T 0, if cx j = 1 then 1 else 0) % 2 = 1`, hence `S.T k` sums to `2 mod 4`!
        have hp1 : (∑ j ∈ S.T 0, if cx j = 1 then (1 : ℤ) else 0) % 2 = 1 := by
          rw [hS0, Finset.sum_insert ha_notB]
          have hca : cx a = 1 := (zmod2_cases (cx a)).resolve_left (Finset.mem_filter.1 ha).2
          have hB0 : ∑ j ∈ B, (if cx j = 1 then (1 : ℤ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            have hnot : j ∉ suppVec cx := (Finset.mem_sdiff.1 (hBsub hj)).2
            have hcj0 : cx j = 0 := by simpa [suppVec] using hnot
            simp [hcj0]
          simp [hca, hB0]
        intro i
        have hpar_k : (∑ j ∈ S.T (S.idx i), if cx j = 1 then (1 : ℤ) else 0) % 2 = 1 := by
          rw [S.inter_parity_const hcode (S.idx i), hp1]
        have hsum_mod4 : (∑ j ∈ S.T (S.idx i), x j) % 4 = 2 := by
          have hterm : ∀ j ∈ S.T (S.idx i), (x j - 2 * (if cx j = 1 then (1 : ℤ) else 0)) % 4 = 0 := by
            intro j _
            have hj := hpar j
            rcases zmod2_cases (cx j) with h0 | h1
            · have : (((x j - 0) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := h0
              rw [zmod2_intCast_eq_iff] at this; simp only [h0, zero_ne_one, ↓reduceIte]; omega
            · have : (((x j - 0) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := h1
              rw [zmod2_intCast_eq_iff] at this; simp only [h1, ↓reduceIte]; omega
          have h4 : 4 ∣ ∑ j ∈ S.T (S.idx i), (x j - 2 * (if cx j = 1 then (1 : ℤ) else 0)) :=
            Finset.dvd_sum fun j hj => Int.dvd_of_emod_eq_zero (hterm j hj)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
          omega
        simp only [y, zetaInt]
        have hi := hpar i
        split_ifs <;> omega
      rcases odd_norm64_to_F0 hy_L hy_norm hy_odd with ⟨g₁, hg₁, hF⟩
      refine ⟨g₁ * zetaSextet S, Co0.mul_mem hg₁ (zetaSextet_mem_Co0 S), ?_⟩
      change g₁ (zetaSextet S (ofIntVec x)) ∈ F0
      have heven : ∀ k : Fin 6, 2 ∣ ∑ j ∈ S.T k, x j := fun k =>
        Finset.dvd_sum fun j _ => Int.dvd_of_emod_eq_zero (hpar j)
      rw [zetaSextet_ofIntVec S heven]
      exact hF
  · -- Odd case
    exact odd_norm64_to_F0 ⟨1, Or.inr rfl, hpar, hcode, hsum⟩ hnorm hpar

/-! ### Section 5: Disjointness of Frames & Exact Count of Norm-64 Vectors -/

/-- The set of norm-64 vectors in the Leech lattice. -/
def norm64Set : Set Space := { v ∈ leechLattice | ‖v‖ ^ 2 = 64 }

private lemma e8_norm_sq (i : Fin 24) : ‖e8 i‖ ^ 2 = 64 := by
  rw [space_norm_sq]
  have h1 : ∀ k : Fin 24, (e8 i k) ^ 2 = if k = i then (64 : ℝ) else 0 := fun k => by
    simp only [e8]; split_ifs <;> norm_num
  simp_rw [h1]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]

private lemma e8_mem_leechLattice (i : Fin 24) : e8 i ∈ leechLattice := by
  have heq : e8 i = ofIntVec (fun k => if k = i then (8 : ℤ) else 0) := by
    ext k; simp only [e8, ofIntVec_apply]; split_ifs <;> norm_num
  rw [heq, ofIntVec_mem_leechLattice]
  refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
  · intro k; dsimp only; split_ifs <;> norm_num
  · convert golayCode_zero using 1
    funext k; simp only [Pi.zero_apply]; split_ifs <;> decide
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]; norm_num

private lemma F0_subset_norm64Set : F0 ⊆ norm64Set := by
  intro v hv
  rcases (mem_F0_iff v).1 hv with ⟨i, rfl | rfl⟩
  · exact ⟨e8_mem_leechLattice i, e8_norm_sq i⟩
  · refine ⟨?_, by rw [norm_neg]; exact e8_norm_sq i⟩
    rcases (mem_leechLattice_iff _).1 (e8_mem_leechLattice i) with ⟨x, hx_eq, hx⟩
    rw [hx_eq]
    have hneg : -(ofIntVec x) = ofIntVec (fun k => -x k) := by
      ext k; simp [ofIntVec_apply]
    rw [hneg, ofIntVec_mem_leechLattice]
    exact leechIntSubgroup.neg_mem hx

private lemma F0_finite : F0.Finite := by
  have heq : F0 = (fun p : Fin 24 × Bool => if p.2 then e8 p.1 else -e8 p.1) '' Set.univ := by
    ext v; simp only [mem_F0_iff, Set.mem_image, Set.mem_univ, true_and, Prod.exists, Bool.exists_bool]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
  rw [heq]
  exact Set.finite_univ.image _

private lemma F0_ncard : F0.ncard = 48 := by
  let f : Fin 24 × Bool → Space := fun p => if p.2 then e8 p.1 else -e8 p.1
  have heq : F0 = f '' (Set.univ : Set (Fin 24 × Bool)) := by
    ext v; simp only [mem_F0_iff, Set.mem_image, Set.mem_univ, true_and, Prod.exists, Bool.exists_bool, f]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have hk := congr_fun (congrArg WithLp.ofLp h) i₁
      simp only [f, e8, PiLp.neg_apply] at hk
      cases b₁ <;> cases b₂ <;> simp [hne] at hk <;> norm_num at hk
    subst hi
    have hb : b₁ = b₂ := by
      have hk := congr_fun (congrArg WithLp.ofLp h) i₁
      simp only [f, e8] at hk
      cases b₁ <;> cases b₂ <;> simp at hk ⊢ <;> norm_num at hk
    subst hb; rfl
  rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Helper for frame disjointness: if `g ∈ Co0` sends `(sv : ℝ) • e8 j` to `(sk : ℝ) • e8 k`
with `i ≠ j` and `su, sv, sk ∈ {1, -1}`, then `g ((su : ℝ) • e8 i) ∈ F0`. -/
private lemma frame_eq_F0_aux {g : Space ≃ₗᵢ[ℝ] Space} (hg : g ∈ Co0)
    {i j k : Fin 24} (hij : i ≠ j) {su sv sk : ℤ}
    (hsu : su = 1 ∨ su = -1) (hsv : sv = 1 ∨ sv = -1) (hsk : sk = 1 ∨ sk = -1)
    (hgv : g ((sv : ℝ) • e8 j) = (sk : ℝ) • e8 k) :
    g ((su : ℝ) • e8 i) ∈ F0 := by
  let u : Space := (su : ℝ) • e8 i
  let v : Space := (sv : ℝ) • e8 j
  have hhalf_mem : ((1 / 2 : ℝ) • (u - v)) ∈ leechLattice := by
    have hvec : (1 / 2 : ℝ) • (u - v) =
        ofIntVec (fun r => (if r = i then 4 * su else 0) - (if r = j then 4 * sv else 0)) := by
      ext r
      simp only [u, v, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ofIntVec_apply, e8]
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exfalso; exact hij (hri.symm.trans hrj)
      · subst hri; simp [hij]; ring
      · subst hrj; simp [hij.symm]; ring
      · simp [hri, hrj]
    rw [hvec, ofIntVec_mem_leechLattice]
    refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
    · intro r; dsimp only; rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> split_ifs <;> norm_num
    · convert golayCode_zero using 1
      funext r; simp only [Pi.zero_apply]
      rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> split_ifs <;> decide
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ j)]
      rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> norm_num
  have hip0 : inner ℝ u v = 0 := by
    rw [space_inner]
    apply Finset.sum_eq_zero; intro r _
    simp only [u, v, PiLp.smul_apply, smul_eq_mul, e8]
    by_cases hri : r = i
    · subst hri; simp [hij]
    · simp [hri]
  have hnorm_half : ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2 = 32 := by
    rw [space_norm_sq]
    have h1 : ∀ r : Fin 24, (((1 / 2 : ℝ) • (u - v)) r) ^ 2 =
        (if r = i then (16 : ℝ) else 0) + (if r = j then (16 : ℝ) else 0) := by
      intro r
      simp only [u, v, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e8]
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exfalso; exact hij (hri.symm.trans hrj)
      · subst hri; simp only [↓reduceIte, hij, mul_zero, sub_zero, add_zero]
        rcases hsu with rfl | rfl <;> norm_num
      · subst hrj; simp only [↓reduceIte, hij.symm, mul_zero, zero_sub, zero_add]
        rcases hsv with rfl | rfl <;> norm_num
      · simp [hri, hrj]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ j)]
    norm_num
  have hg_half_mem : g ((1 / 2 : ℝ) • (u - v)) ∈ leechLattice := by
    rw [← hg]; exact ⟨_, hhalf_mem, rfl⟩
  rcases (mem_leechLattice_iff _).1 hg_half_mem with ⟨y, hy_eq, hy_L⟩
  have hy_norm : ∑ r : Fin 24, (y r) ^ 2 = 32 := by
    have hreal : ((∑ r : Fin 24, (y r) ^ 2 : ℤ) : ℝ) = (32 : ℝ) := by
      rw [← ofIntVec_norm_sq, ← hy_eq, g.norm_map, hnorm_half]
    exact Int.cast_injective (by exact_mod_cast hreal)
  have hgu_eq : g u = (sk : ℝ) • e8 k + (2 : ℝ) • ofIntVec y := by
    have h1 : g ((1 / 2 : ℝ) • (u - v)) = (1 / 2 : ℝ) • (g u - g v) := by
      rw [map_smul, map_sub]
    rw [← hgv, ← hy_eq, h1, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    change g u = g v + (g u - g v); abel
  have hip_g : inner ℝ (g u) ((sk : ℝ) • e8 k) = 0 := by rw [← hgv, g.inner_map_map, hip0]
  have hyk : y k = -4 * sk := by
    have hk0 : g u k = 0 := by
      rw [space_inner] at hip_g
      have h1 : ∀ r : Fin 24, g u r * ((sk : ℝ) • e8 k) r = if r = k then (8 * (sk : ℝ)) * g u k else 0 := fun r => by
        simp only [PiLp.smul_apply, smul_eq_mul, e8]; by_cases h : r = k <;> simp [h]; ring
      simp_rw [h1] at hip_g; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ k)] at hip_g
      rcases hsk with rfl | rfl <;> push_cast at hip_g <;> linarith
    have hk_rel := congr_fun (congrArg WithLp.ofLp hgu_eq) k
    simp only [hk0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e8, ↓reduceIte, ofIntVec_apply] at hk_rel
    have hreal : ((y k : ℤ) : ℝ) = ((-4 * sk : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective hreal
  rcases hy_L with ⟨m, hm, hpar, hcode, _⟩
  have hm0 : m = 0 := by
    rcases hm with rfl | rfl
    · rfl
    · have := hpar k; rcases hsk with rfl | rfl <;> omega
  subst hm0
  let cy : Fin 24 → ZMod 2 := fun r => (((y r - 0) / 2 : ℤ) : ZMod 2)
  have hcyk : cy k = 0 := by simp only [cy, hyk]; rcases hsk with rfl | rfl <;> decide
  have hcy0 : cy = 0 := by
    by_contra hne
    have hwt8 : 8 ≤ (suppVec cy).card := by rw [card_suppVec]; exact golayCode_min_wt hcode hne
    have hk_not : k ∉ suppVec cy := by simp [suppVec, hcyk]
    have hsub_er : suppVec cy ⊆ Finset.univ.erase k :=
      Finset.subset_erase.2 ⟨Finset.subset_univ _, hk_not⟩
    have hge4 : ∀ r ∈ suppVec cy, (4 : ℤ) ≤ (y r) ^ 2 := by
      intro r hr
      have hcr : cy r ≠ 0 := (Finset.mem_filter.1 hr).2
      have hr0 : y r ≠ 0 := fun h => hcr (by simp [cy, h])
      have hpar_r := hpar r
      have h2 : y r ≤ -2 ∨ 2 ≤ y r := by omega
      rcases h2 with h2 | h2 <;> nlinarith
    have hyk_sq : (y k) ^ 2 = 16 := by rw [hyk]; rcases hsk with rfl | rfl <;> norm_num
    have hge48 : (48 : ℤ) ≤ ∑ r : Fin 24, (y r) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h1 : ∑ r ∈ suppVec cy, (y r) ^ 2 ≤ ∑ r ∈ Finset.univ.erase k, (y r) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun _ _ _ => sq_nonneg _
      have h2 : (32 : ℤ) ≤ ∑ r ∈ suppVec cy, (y r) ^ 2 := by
        calc (32 : ℤ) ≤ 4 * ((suppVec cy).card : ℤ) := by omega
          _ = ∑ _r ∈ suppVec cy, (4 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ r ∈ suppVec cy, (y r) ^ 2 := Finset.sum_le_sum hge4
      linarith
    omega
  have h4div : ∀ r : Fin 24, 4 ∣ y r := by
    intro r
    have hcr : (((y r - 0) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := congr_fun hcy0 r
    rw [zmod2_intCast_eq_iff] at hcr
    have := hpar r; omega
  have hyk_sq : (y k) ^ 2 = 16 := by rw [hyk]; rcases hsk with rfl | rfl <;> norm_num
  have hsum_er : ∑ r ∈ Finset.univ.erase k, (y r) ^ 2 = 16 := by
    have := Finset.add_sum_erase Finset.univ (fun r : Fin 24 => (y r) ^ 2) (Finset.mem_univ k)
    linarith
  have hex : ∃ r0 ∈ Finset.univ.erase k, y r0 ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ r ∈ Finset.univ.erase k, (y r) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hall r hr]; norm_num
    omega
  rcases hex with ⟨r0, hr0_er, hr0_ne⟩
  have hyr0_sq : (y r0) ^ 2 = 16 := by
    rcases h4div r0 with ⟨q, hq⟩
    have hqne : q ≠ 0 := fun h => hr0_ne (by rw [hq, h]; ring)
    have hge16 : 16 ≤ (y r0) ^ 2 := by
      rw [hq]; have : q ≤ -1 ∨ 1 ≤ q := by omega
      rcases this with h | h <;> nlinarith
    have hle16 : (y r0) ^ 2 ≤ 16 := by
      rw [← hsum_er]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) hr0_er
    omega
  have hy_other : ∀ r : Fin 24, r ≠ k → r ≠ r0 → y r = 0 := by
    intro r hrk hrr0
    have hr_mem : r ∈ (Finset.univ.erase k).erase r0 :=
      Finset.mem_erase.2 ⟨hrr0, Finset.mem_erase.2 ⟨hrk, Finset.mem_univ r⟩⟩
    have hsum0 : ∑ t ∈ (Finset.univ.erase k).erase r0, (y t) ^ 2 = 0 := by
      have := Finset.add_sum_erase (Finset.univ.erase k) (fun t : Fin 24 => (y t) ^ 2) hr0_er
      rw [hsum_er, hyr0_sq] at this; linarith
    have hle0 : (y r) ^ 2 ≤ 0 := by
      rw [← hsum0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) hr_mem
    nlinarith
  have hyr0_cases : y r0 = 4 ∨ y r0 = -4 := by
    have : (y r0 - 4) * (y r0 + 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
  have hr0k : r0 ≠ k := (Finset.mem_erase.1 hr0_er).1
  rw [mem_F0_iff]
  rcases hyr0_cases with h4 | h4
  · refine ⟨r0, Or.inl ?_⟩
    ext r
    change (g u) r = e8 r0 r
    rw [hgu_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e8, ofIntVec_apply]
    by_cases hrk : r = k
    · subst hrk; simp only [↓reduceIte, hr0k.symm, hyk]; push_cast; ring
    · by_cases hrr0 : r = r0
      · subst hrr0; simp [hr0k, h4]; norm_num
      · simp [hrk, hrr0, hy_other r hrk hrr0]
  · refine ⟨r0, Or.inr ?_⟩
    ext r
    change (g u) r = (-e8 r0) r
    rw [hgu_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e8, PiLp.neg_apply, ofIntVec_apply]
    by_cases hrk : r = k
    · subst hrk; simp only [↓reduceIte, hr0k.symm, hyk]; push_cast; ring
    · by_cases hrr0 : r = r0
      · subst hrr0; simp [hr0k, h4]; norm_num
      · simp [hrk, hrr0, hy_other r hrk hrr0]

/-- Key frame-disjointness lemma: if `g ∈ Co0` maps some vector of `F0` into `F0`,
then `g '' F0 = F0`. -/
private lemma frame_eq_F0_of_inter {g : Space ≃ₗᵢ[ℝ] Space} (hg : g ∈ Co0)
    {v : Space} (hv : v ∈ F0) (hgv : g v ∈ F0) : g '' F0 = F0 := by
  have hsub : g '' F0 ⊆ F0 := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases huv1 : u = v
    · subst huv1; exact hgv
    by_cases huv2 : u = -v
    · subst huv2; rw [map_neg]
      rcases (mem_F0_iff (g v)).1 hgv with ⟨k, hk | hk⟩
      · rw [hk]; exact neg_e8_mem_F0 k
      · rw [hk, neg_neg]; exact e8_mem_F0 k
    have hF0_sign : ∀ w ∈ F0, ∃ (i : Fin 24) (s : ℤ), (s = 1 ∨ s = -1) ∧ w = (s : ℝ) • e8 i := by
      intro w hw
      rcases (mem_F0_iff w).1 hw with ⟨i, rfl | rfl⟩
      · exact ⟨i, 1, Or.inl rfl, by simp⟩
      · exact ⟨i, -1, Or.inr rfl, by simp⟩
    rcases hF0_sign u hu with ⟨i, su, hsu, hu_eq⟩
    rcases hF0_sign v hv with ⟨j, sv, hsv, hv_eq⟩
    rcases hF0_sign (g v) hgv with ⟨k, sk, hsk, hgv_eq⟩
    have hij : i ≠ j := by
      intro h; subst h
      rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl
      · exact huv1 (hu_eq.trans hv_eq.symm)
      · exact huv2 (by rw [hu_eq, hv_eq]; simp)
      · exact huv2 (by rw [hu_eq, hv_eq]; simp)
      · exact huv1 (hu_eq.trans hv_eq.symm)
    rw [hu_eq]
    rw [hv_eq] at hgv_eq
    exact frame_eq_F0_aux hg hij hsu hsv hsk hgv_eq
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_image_of_injective _ g.injective]) F0_finite

private lemma frameOrbit_pairwiseDisjoint : frameOrbit.PairwiseDisjoint id := by
  rintro F₁ ⟨g₁, hg₁, rfl⟩ F₂ ⟨g₂, hg₂, rfl⟩ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro w ⟨u, hu, rfl⟩ ⟨v, hv, hvw⟩
  have hgv : (g₁⁻¹ * g₂) v ∈ F0 := by
    change g₁.symm (g₂ v) ∈ F0
    rw [hvw, g₁.symm_apply_apply]
    exact hu
  have hfix : (g₁⁻¹ * g₂) '' F0 = F0 :=
    frame_eq_F0_of_inter (Co0.mul_mem (Co0.inv_mem hg₁) hg₂) hv hgv
  apply hne
  have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  conv_rhs => rw [hg2]
  change g₁ '' F0 = (⇑g₁ ∘ ⇑(g₁⁻¹ * g₂)) '' F0
  rw [Set.image_comp, hfix]

private lemma biUnion_frameOrbit_eq_norm64Set :
    (⋃ F ∈ frameOrbit, F) = norm64Set := by
  ext v
  simp only [Set.mem_iUnion, frameOrbit, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, u, hu, rfl⟩
    have hu64 := F0_subset_norm64Set hu
    refine ⟨?_, by rw [g.norm_map]; exact hu64.2⟩
    rw [← hg]; exact ⟨u, hu64.1, rfl⟩
  · intro hv
    rcases (mem_leechLattice_iff v).1 hv.1 with ⟨x, rfl, hx⟩
    have hnorm : ∑ i : Fin 24, (x i) ^ 2 = 64 := by
      have hreal : ((∑ i : Fin 24, (x i) ^ 2 : ℤ) : ℝ) = (64 : ℝ) := by
        rw [← ofIntVec_norm_sq]; exact hv.2
      exact Int.cast_injective (by exact_mod_cast hreal)
    rcases norm64_reduces_to_F0 hx hnorm with ⟨g, hg, hgF⟩
    refine ⟨⇑(g⁻¹) '' F0, ⟨g⁻¹, Co0.inv_mem hg, rfl⟩, g (ofIntVec x), hgF, ?_⟩
    exact g.symm_apply_apply (ofIntVec x)

/-! #### Counting the 7 disjoint families of norm-64 integer vectors -/

private lemma card_powerset_parity {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (r : ℕ) (hr : r < 2) :
    (s.powerset.filter fun T => T.card % 2 = r).card = 2 ^ (s.card - 1) := by
  rcases hs with ⟨a, ha⟩
  let A0 := s.powerset.filter fun T => T.card % 2 = 0
  let A1 := s.powerset.filter fun T => T.card % 2 = 1
  let φ : Finset α → Finset α := fun T => if a ∈ T then T.erase a else insert a T
  have hφ_inv : ∀ T, φ (φ T) = T := by
    intro T; by_cases h : a ∈ T
    · simp only [φ, if_pos h, Finset.notMem_erase, ↓reduceIte, Finset.insert_erase h]
    · simp only [φ, if_neg h, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert h]
  have hφ_sub : ∀ T, T ⊆ s → φ T ⊆ s := by
    intro T hT; by_cases h : a ∈ T
    · simp only [φ, if_pos h]; exact (Finset.erase_subset a T).trans hT
    · simp only [φ, if_neg h]; exact Finset.insert_subset_iff.2 ⟨ha, hT⟩
  have hφ_card : ∀ T, (φ T).card % 2 ≠ T.card % 2 := by
    intro T; by_cases h : a ∈ T
    · simp only [φ, if_pos h, Finset.card_erase_of_mem h]
      have : 1 ≤ T.card := Finset.card_pos.2 ⟨a, h⟩; omega
    · simp only [φ, if_neg h, Finset.card_insert_of_notMem h]; omega
  have heq : A0.card = A1.card := by
    apply Finset.card_bij (fun T _ => φ T)
    · intro T hT
      rcases Finset.mem_filter.1 hT with ⟨hTs, hpar⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hφ_sub T (Finset.mem_powerset.1 hTs)), ?_⟩
      have := hφ_card T; omega
    · intro T₁ _ T₂ _ h; rw [← hφ_inv T₁, ← hφ_inv T₂, h]
    · intro T hT
      rcases Finset.mem_filter.1 hT with ⟨hTs, hpar⟩
      refine ⟨φ T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hφ_sub T (Finset.mem_powerset.1 hTs)), ?_⟩, hφ_inv T⟩
      have := hφ_card T; omega
  have htot : A0.card + A1.card = 2 ^ s.card := by
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro T h0 h1
      have := (Finset.mem_filter.1 h0).2; have := (Finset.mem_filter.1 h1).2; omega
    have hun : A0 ∪ A1 = s.powerset := by
      ext T; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp : T.card % 2 = 0
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_powerset]
  have hpow : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
    have hpos : 1 ≤ s.card := Finset.card_pos.2 ⟨a, ha⟩
    conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ, mul_comm]
  have hr01 : r = 0 ∨ r = 1 := by omega
  rcases hr01 with rfl | rfl
  · change A0.card = 2 ^ (s.card - 1); omega
  · change A1.card = 2 ^ (s.card - 1); omega

private lemma suppVec_injective : Function.Injective suppVec := by
  intro c₁ c₂ h
  funext i
  have hi : i ∈ suppVec c₁ ↔ i ∈ suppVec c₂ := by rw [h]
  simp only [suppVec, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases zmod2_cases (c₁ i) with h1 | h1 <;> rcases zmod2_cases (c₂ i) with h2 | h2
  · rw [h1, h2]
  · exfalso; exact absurd h1 (hi.2 (by rw [h2]; decide))
  · exfalso; exact absurd h2 (hi.1 (by rw [h1]; decide))
  · rw [h1, h2]

private lemma sum_pm_const (a : ℤ) {s T : Finset (Fin 24)} (hTs : T ⊆ s) :
    ∑ k ∈ s, (if k ∈ T then -a else a) = a * (s.card : ℤ) - 2 * a * (T.card : ℤ) := by
  have h1 : ∀ k ∈ s, (if k ∈ T then -a else a) = a - (if k ∈ T then 2 * a else 0) := fun k _ => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 hTs, Finset.sum_const, nsmul_eq_mul]
  ring

def golay8Set : Set (Fin 24 → ZMod 2) := { c ∈ golayCode | wt c = 8 }
def golay12Set : Set (Fin 24 → ZMod 2) := { c ∈ golayCode | wt c = 12 }
def golay16Set : Set (Fin 24 → ZMod 2) := { c ∈ golayCode | wt c = 16 }
def powEven (s : Finset (Fin 24)) : Finset (Finset (Fin 24)) := s.powerset.filter fun T => T.card % 2 = 0
def powOdd (s : Finset (Fin 24)) : Finset (Finset (Fin 24)) := s.powerset.filter fun T => T.card % 2 = 1

/-- Shape 1: `(±8, 0^23)` (48 vectors). -/
def S_8 : Set (Fin 24 → ℤ) :=
  { x | ∃ (i : Fin 24) (b : Bool), x = fun k => if k = i then (if b then (8 : ℤ) else -8) else 0 }

/-- Shape 2: `(±4^4, 0^20)` (170016 vectors). -/
def S_4444 : Set (Fin 24 → ℤ) :=
  { x | ∃ (A : Finset (Fin 24)), A.card = 4 ∧ ∃ T ⊆ A,
    x = fun k => if k ∈ A then (if k ∈ T then (-4 : ℤ) else 4) else 0 }

/-- Shape 3: `(±6, ±2^7, 0^16)` (777216 vectors). -/
def S_627 : Set (Fin 24 → ℤ) :=
  { x | ∃ c ∈ golay8Set, ∃ i6 ∈ suppVec c, ∃ T ∈ powOdd (suppVec c),
    x = fun k => if k ∈ suppVec c then
      (if k = i6 then (if k ∈ T then (-6 : ℤ) else 6)
       else (if k ∈ T then (-2 : ℤ) else 2)) else 0 }

/-- Shape 4: `(±4^2, ±2^8, 0^14)` (46632960 vectors). -/
def S_4428 : Set (Fin 24 → ℤ) :=
  { x | ∃ c ∈ golay8Set, ∃ A : Finset (Fin 24), A ⊆ Finset.univ \ suppVec c ∧ A.card = 2 ∧
    ∃ TA ⊆ A, ∃ TO ∈ powEven (suppVec c),
    x = fun k => if k ∈ suppVec c then (if k ∈ TO then (-2 : ℤ) else 2)
      else if k ∈ A then (if k ∈ TA then (-4 : ℤ) else 4) else 0 }

/-- Shape 5: `(±4, ±2^12, 0^11)` (126615552 vectors). -/
def S_4212 : Set (Fin 24 → ℤ) :=
  { x | ∃ c ∈ golay12Set, ∃ i4 : Fin 24, i4 ∉ suppVec c ∧ ∃ s : Bool, ∃ TD ∈ powOdd (suppVec c),
    x = fun k => if k ∈ suppVec c then (if k ∈ TD then (-2 : ℤ) else 2)
      else if k = i4 then (if s then (4 : ℤ) else -4) else 0 }

/-- Shape 6: `(±2^16, 0^8)` (24870912 vectors). -/
def S_216 : Set (Fin 24 → ℤ) :=
  { x | ∃ c ∈ golay16Set, ∃ TH ∈ powEven (suppVec c),
    x = fun k => if k ∈ suppVec c then (if k ∈ TH then (-2 : ℤ) else 2) else 0 }

/-- Base odd vectors `≡ 1 (mod 4)` of shape `(5, -3^2, 1^21)` (6072 vectors). -/
def Y_532 : Set (Fin 24 → ℤ) :=
  { y | ∃ (i5 : Fin 24) (S3 : Finset (Fin 24)), S3 ⊆ Finset.univ.erase i5 ∧ S3.card = 2 ∧
    y = fun k => if k = i5 then (5 : ℤ) else if k ∈ S3 then -3 else 1 }

/-- Base odd vectors `≡ 1 (mod 4)` of shape `(-3^5, 1^19)` (42504 vectors). -/
def Y_35 : Set (Fin 24 → ℤ) :=
  { y | ∃ (S3 : Finset (Fin 24)), S3.card = 5 ∧
    y = fun k => if k ∈ S3 then (-3 : ℤ) else 1 }

/-- Shapes 7 & 8: all odd norm-64 vectors (198967296 vectors). -/
def S_odd : Set (Fin 24 → ℤ) :=
  { x | ∃ c ∈ golayCode, ∃ y ∈ Y_532 ∪ Y_35, x = signFlipInt c y }

/-- All norm-64 integer Leech vectors as an explicit union of 7 sets. -/
def norm64Int : Set (Fin 24 → ℤ) :=
  S_8 ∪ (S_4444 ∪ (S_627 ∪ (S_4428 ∪ (S_4212 ∪ (S_216 ∪ S_odd)))))

/-! #### Abstract-parameter finiteness and cardinality proofs (avoids unfolding large Finsets) -/

private lemma S_8_fin_card : S_8.Finite ∧ S_8.ncard = 48 := by
  let f : Fin 24 × Bool → (Fin 24 → ℤ) := fun p k => if k = p.1 then (if p.2 then 8 else -8) else 0
  have heq : S_8 = f '' (Set.univ : Set (Fin 24 × Bool)) := by
    ext x
    simp only [S_8, Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and, Prod.exists, f]
    exact ⟨fun ⟨i, b, hx⟩ => ⟨i, b, hx.symm⟩, fun ⟨i, b, hx⟩ => ⟨i, b, hx.symm⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi : i₁ = i₂ := by
      by_contra hne; have hk := congr_fun h i₁
      simp [f, hne] at hk; cases b₁ <;> norm_num at hk
    subst hi
    have hb : b₁ = b₂ := by
      have hk := congr_fun h i₁; simp only [f, ↓reduceIte] at hk
      cases b₁ <;> cases b₂ <;> simp at hk ⊢
    subst hb; rfl
  rw [heq]
  refine ⟨Set.finite_univ.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

private lemma S_4444_of_finset (F4 : Finset (Finset (Fin 24)))
    (hF4 : ∀ A, A ∈ F4 ↔ A.card = 4) :
    S_4444.Finite ∧ S_4444.ncard = F4.card * 16 := by
  let D := F4.sigma fun A => A.powerset
  let f : (Σ _ : Finset (Fin 24), Finset (Fin 24)) → (Fin 24 → ℤ) :=
    fun p k => if k ∈ p.1 then (if k ∈ p.2 then (-4 : ℤ) else 4) else 0
  have heq : S_4444 = f '' (D : Set _) := by
    ext x; simp only [S_4444, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, D,
      Finset.mem_sigma, Finset.mem_powerset, Sigma.exists, f]
    constructor
    · rintro ⟨A, hA, T, hT, rfl⟩; exact ⟨A, T, ⟨(hF4 A).2 hA, hT⟩, rfl⟩
    · rintro ⟨A, T, ⟨hA, hT⟩, rfl⟩; exact ⟨A, (hF4 A).1 hA, T, hT, rfl⟩
  have hinj : Set.InjOn f (D : Set _) := by
    rintro ⟨A₁, T₁⟩ h1 ⟨A₂, T₂⟩ h2 h
    have hT1 : T₁ ⊆ A₁ := Finset.mem_powerset.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 h1)).2
    have hT2 : T₂ ⊆ A₂ := Finset.mem_powerset.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 h2)).2
    have hA : A₁ = A₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hk1 : k ∈ A₁ <;> by_cases hk2 : k ∈ A₂
      · simp [hk1, hk2]
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2]
    subst hA
    have hT : T₁ = T₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkA : k ∈ A₁
      · simp only [hkA, ↓reduceIte] at hk
        by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂ <;> simp [hk1, hk2] at hk ⊢
      · exact ⟨fun h' => absurd (hT1 h') hkA, fun h' => absurd (hT2 h') hkA⟩
    subst hT; rfl
  rw [heq]
  refine ⟨(Finset.finite_toSet D).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_sigma]
  have h1 : ∀ A ∈ F4, A.powerset.card = 16 := fun A hA => by
    rw [Finset.card_powerset, (hF4 A).1 hA]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

private lemma S_4444_fin_card : S_4444.Finite ∧ S_4444.ncard = 170016 := by
  have h := S_4444_of_finset (Finset.powersetCard 4 (Finset.univ : Finset (Fin 24)))
    (fun A => by simp [Finset.mem_powersetCard])
  refine ⟨h.1, ?_⟩
  rw [h.2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private lemma S_627_of_finset (G8 : Finset (Fin 24 → ZMod 2))
    (hG8 : ∀ c, c ∈ G8 ↔ c ∈ golay8Set) :
    S_627.Finite ∧ S_627.ncard = G8.card * (8 * 128) := by
  let D := G8.sigma fun c => (suppVec c) ×ˢ powOdd (suppVec c)
  let f : (Σ _ : Fin 24 → ZMod 2, Fin 24 × Finset (Fin 24)) → (Fin 24 → ℤ) :=
    fun p k => if k ∈ suppVec p.1 then
      (if k = p.2.1 then (if k ∈ p.2.2 then (-6 : ℤ) else 6)
       else (if k ∈ p.2.2 then (-2 : ℤ) else 2)) else 0
  have heq : S_627 = f '' (D : Set _) := by
    ext x; simp only [S_627, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, D,
      Finset.mem_sigma, Finset.mem_product, Sigma.exists, Prod.exists, f]
    constructor
    · rintro ⟨c, hc, i6, hi6, T, hT, rfl⟩; exact ⟨c, i6, T, ⟨(hG8 c).2 hc, hi6, hT⟩, rfl⟩
    · rintro ⟨c, i6, T, ⟨hc, hi6, hT⟩, rfl⟩; exact ⟨c, (hG8 c).1 hc, i6, hi6, T, hT, rfl⟩
  have hinj : Set.InjOn f (D : Set _) := by
    rintro ⟨c₁, i₁, T₁⟩ h1 ⟨c₂, i₂, T₂⟩ h2 h
    have hp1 := (Finset.mem_sigma.1 (Finset.mem_coe.1 h1)).2
    have hp2 := (Finset.mem_sigma.1 (Finset.mem_coe.1 h2)).2
    have hi1 : i₁ ∈ suppVec c₁ := (Finset.mem_product.1 hp1).1
    have hT1 : T₁ ⊆ suppVec c₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hp1).2).1
    have hT2 : T₂ ⊆ suppVec c₂ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hp2).2).1
    have hsupp : suppVec c₁ = suppVec c₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hk1 : k ∈ suppVec c₁ <;> by_cases hk2 : k ∈ suppVec c₂
      · simp [hk1, hk2]
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2]
    have hc : c₁ = c₂ := suppVec_injective hsupp
    subst hc
    have hi : i₁ = i₂ := by
      by_contra hne; have hk := congr_fun h i₁; dsimp only [f] at hk
      simp only [hi1, ↓reduceIte, hne] at hk; split_ifs at hk <;> norm_num at hk
    subst hi
    have hT : T₁ = T₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkc : k ∈ suppVec c₁
      · simp only [hkc, ↓reduceIte] at hk
        by_cases hki : k = i₁
        · subst hki; simp only [↓reduceIte] at hk
          by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂ <;> simp [hk1, hk2] at hk ⊢
        · simp only [hki, ↓reduceIte] at hk
          by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂ <;> simp [hk1, hk2] at hk ⊢
      · exact ⟨fun h' => absurd (hT1 h') hkc, fun h' => absurd (hT2 h') hkc⟩
    subst hT; rfl
  rw [heq]
  refine ⟨(Finset.finite_toSet D).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_sigma]
  have h1 : ∀ c ∈ G8, ((suppVec c) ×ˢ powOdd (suppVec c)).card = 8 * 128 := by
    intro c hc
    have hwt : (suppVec c).card = 8 := by rw [card_suppVec]; exact ((hG8 c).1 hc).2
    rw [Finset.card_product, hwt, powOdd,
      card_powerset_parity (suppVec c) (Finset.card_pos.1 (by omega)) 1 (by omega), hwt]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

private lemma S_627_fin_card : S_627.Finite ∧ S_627.ncard = 777216 := by
  have h := S_627_of_finset (golayFinset.filter fun c => wt c = 8)
    (fun c => by simp [golay8Set, mem_golayFinset])
  refine ⟨h.1, ?_⟩
  rw [h.2, golay_octad_card]

private lemma S_4428_of_finset (G8 : Finset (Fin 24 → ZMod 2))
    (hG8 : ∀ c, c ∈ G8 ↔ c ∈ golay8Set) :
    S_4428.Finite ∧ S_4428.ncard = G8.card * (120 * (4 * 128)) := by
  let D := G8.sigma fun c => ((Finset.univ \ suppVec c).powersetCard 2).sigma
    fun A => A.powerset ×ˢ powEven (suppVec c)
  let f : (Σ _ : Fin 24 → ZMod 2, Σ _ : Finset (Fin 24), Finset (Fin 24) × Finset (Fin 24)) → (Fin 24 → ℤ) :=
    fun p k => if k ∈ suppVec p.1 then (if k ∈ p.2.2.2 then (-2 : ℤ) else 2)
      else if k ∈ p.2.1 then (if k ∈ p.2.2.1 then (-4 : ℤ) else 4) else 0
  have heq : S_4428 = f '' (D : Set _) := by
    ext x; simp only [S_4428, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, D,
      Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_product, Finset.mem_powerset,
      Sigma.exists, Prod.exists, f]
    constructor
    · rintro ⟨c, hc, A, hAsub, hA2, TA, hTA, TO, hTO, rfl⟩
      exact ⟨c, A, TA, TO, ⟨(hG8 c).2 hc, ⟨hAsub, hA2⟩, hTA, hTO⟩, rfl⟩
    · rintro ⟨c, A, TA, TO, ⟨hc, ⟨hAsub, hA2⟩, hTA, hTO⟩, rfl⟩
      exact ⟨c, (hG8 c).1 hc, A, hAsub, hA2, TA, hTA, TO, hTO, rfl⟩
  have hinj : Set.InjOn f (D : Set _) := by
    rintro ⟨c₁, A₁, TA₁, TO₁⟩ h1 ⟨c₂, A₂, TA₂, TO₂⟩ h2 h
    have h1b := (Finset.mem_sigma.1 (Finset.mem_coe.1 h1)).2
    have h2b := (Finset.mem_sigma.1 (Finset.mem_coe.1 h2)).2
    have hA1disj : ∀ k ∈ A₁, k ∉ suppVec c₁ := fun k hk =>
      (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 (Finset.mem_sigma.1 h1b).1).1 hk)).2
    have hA2disj : ∀ k ∈ A₂, k ∉ suppVec c₂ := fun k hk =>
      (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 (Finset.mem_sigma.1 h2b).1).1 hk)).2
    have hTA1 : TA₁ ⊆ A₁ := Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_sigma.1 h1b).2).1
    have hTA2 : TA₂ ⊆ A₂ := Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_sigma.1 h2b).2).1
    have hTO1 : TO₁ ⊆ suppVec c₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_sigma.1 h1b).2).2).1
    have hTO2 : TO₂ ⊆ suppVec c₂ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_sigma.1 h2b).2).2).1
    have hsupp : suppVec c₁ = suppVec c₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hk1 : k ∈ suppVec c₁ <;> by_cases hk2 : k ∈ suppVec c₂
      · simp [hk1, hk2]
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2]
    have hc : c₁ = c₂ := suppVec_injective hsupp
    subst hc
    have hA : A₁ = A₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkc : k ∈ suppVec c₁
      · exact ⟨fun h' => absurd hkc (hA1disj k h'), fun h' => absurd hkc (hA2disj k h')⟩
      · simp only [hkc, ↓reduceIte] at hk
        by_cases hk1 : k ∈ A₁ <;> by_cases hk2 : k ∈ A₂
        · simp [hk1, hk2]
        · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
        · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
        · simp [hk1, hk2]
    subst hA
    have hTA : TA₁ = TA₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkA : k ∈ A₁
      · simp only [hA1disj k hkA, ↓reduceIte, hkA] at hk
        by_cases hk1 : k ∈ TA₁ <;> by_cases hk2 : k ∈ TA₂ <;> simp [hk1, hk2] at hk ⊢
      · exact ⟨fun h' => absurd (hTA1 h') hkA, fun h' => absurd (hTA2 h') hkA⟩
    subst hTA
    have hTO : TO₁ = TO₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkc : k ∈ suppVec c₁
      · simp only [hkc, ↓reduceIte] at hk
        by_cases hk1 : k ∈ TO₁ <;> by_cases hk2 : k ∈ TO₂ <;> simp [hk1, hk2] at hk ⊢
      · exact ⟨fun h' => absurd (hTO1 h') hkc, fun h' => absurd (hTO2 h') hkc⟩
    subst hTO; rfl
  rw [heq]
  refine ⟨(Finset.finite_toSet D).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_sigma]
  have h1 : ∀ c ∈ G8,
      (((Finset.univ \ suppVec c).powersetCard 2).sigma
        fun A => A.powerset ×ˢ powEven (suppVec c)).card = 120 * (4 * 128) := by
    intro c hc
    have hwt : (suppVec c).card = 8 := by rw [card_suppVec]; exact ((hG8 c).1 hc).2
    rw [Finset.card_sigma]
    have h2 : ∀ A ∈ (Finset.univ \ suppVec c).powersetCard 2,
        (A.powerset ×ˢ powEven (suppVec c)).card = 4 * 128 := by
      intro A hA
      rw [Finset.card_product, Finset.card_powerset, (Finset.mem_powersetCard.1 hA).2,
        powEven, card_powerset_parity (suppVec c) (Finset.card_pos.1 (by omega)) 0 (by omega), hwt]; norm_num
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hwt]
    decide
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

private lemma S_4428_fin_card : S_4428.Finite ∧ S_4428.ncard = 46632960 := by
  have h := S_4428_of_finset (golayFinset.filter fun c => wt c = 8)
    (fun c => by simp [golay8Set, mem_golayFinset])
  refine ⟨h.1, ?_⟩
  rw [h.2, golay_octad_card]

private lemma S_4212_of_finset (G12 : Finset (Fin 24 → ZMod 2))
    (hG12 : ∀ c, c ∈ G12 ↔ c ∈ golay12Set) :
    S_4212.Finite ∧ S_4212.ncard = G12.card * (12 * 2 * 2048) := by
  let D := G12.sigma fun c => ((Finset.univ \ suppVec c) ×ˢ (Finset.univ : Finset Bool)) ×ˢ powOdd (suppVec c)
  let f : (Σ _ : Fin 24 → ZMod 2, (Fin 24 × Bool) × Finset (Fin 24)) → (Fin 24 → ℤ) :=
    fun p k => if k ∈ suppVec p.1 then (if k ∈ p.2.2 then (-2 : ℤ) else 2)
      else if k = p.2.1.1 then (if p.2.1.2 then (4 : ℤ) else -4) else 0
  have heq : S_4212 = f '' (D : Set _) := by
    ext x; simp only [S_4212, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, D,
      Finset.mem_sigma, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Sigma.exists, Prod.exists, f]
    constructor
    · rintro ⟨c, hc, i4, hi4, s, TD, hTD, rfl⟩
      exact ⟨c, i4, s, TD, ⟨(hG12 c).2 hc, ⟨hi4, trivial⟩, hTD⟩, rfl⟩
    · rintro ⟨c, i4, s, TD, ⟨hc, ⟨hi4, _⟩, hTD⟩, rfl⟩
      exact ⟨c, (hG12 c).1 hc, i4, hi4, s, TD, hTD, rfl⟩
  have hinj : Set.InjOn f (D : Set _) := by
    rintro ⟨c₁, ⟨i₁, s₁⟩, T₁⟩ h1 ⟨c₂, ⟨i₂, s₂⟩, T₂⟩ h2 h
    have hp1 := (Finset.mem_sigma.1 (Finset.mem_coe.1 h1)).2
    have hp2 := (Finset.mem_sigma.1 (Finset.mem_coe.1 h2)).2
    have hi1not : i₁ ∉ suppVec c₁ := (Finset.mem_sdiff.1 (Finset.mem_product.1 (Finset.mem_product.1 hp1).1).1).2
    have hT1 : T₁ ⊆ suppVec c₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hp1).2).1
    have hT2 : T₂ ⊆ suppVec c₂ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hp2).2).1
    have hsupp : suppVec c₁ = suppVec c₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hk1 : k ∈ suppVec c₁ <;> by_cases hk2 : k ∈ suppVec c₂
      · simp [hk1, hk2]
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2]
    have hc : c₁ = c₂ := suppVec_injective hsupp
    subst hc
    have hi : i₁ = i₂ := by
      by_contra hne; have hk := congr_fun h i₁; dsimp only [f] at hk
      simp only [hi1not, ↓reduceIte, hne] at hk; cases s₁ <;> norm_num at hk
    subst hi
    have hs : s₁ = s₂ := by
      have hk := congr_fun h i₁; dsimp only [f] at hk
      simp only [hi1not, ↓reduceIte] at hk; cases s₁ <;> cases s₂ <;> simp at hk ⊢
    subst hs
    have hT : T₁ = T₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkc : k ∈ suppVec c₁
      · simp only [hkc, ↓reduceIte] at hk
        by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂ <;> simp [hk1, hk2] at hk ⊢
      · exact ⟨fun h' => absurd (hT1 h') hkc, fun h' => absurd (hT2 h') hkc⟩
    subst hT; rfl
  rw [heq]
  refine ⟨(Finset.finite_toSet D).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_sigma]
  have h1 : ∀ c ∈ G12,
      (((Finset.univ \ suppVec c) ×ˢ (Finset.univ : Finset Bool)) ×ˢ powOdd (suppVec c)).card =
        12 * 2 * 2048 := by
    intro c hc
    have hwt : (suppVec c).card = 12 := by rw [card_suppVec]; exact ((hG12 c).1 hc).2
    rw [Finset.card_product, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hwt, Finset.card_univ, Fintype.card_bool,
      powOdd, card_powerset_parity (suppVec c) (Finset.card_pos.1 (by omega)) 1 (by omega), hwt]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

private lemma S_4212_fin_card : S_4212.Finite ∧ S_4212.ncard = 126615552 := by
  have h := S_4212_of_finset (golayFinset.filter fun c => wt c = 12)
    (fun c => by simp [golay12Set, mem_golayFinset])
  refine ⟨h.1, ?_⟩
  rw [h.2, golay_dodecad_card]

private lemma S_216_of_finset (G16 : Finset (Fin 24 → ZMod 2))
    (hG16 : ∀ c, c ∈ G16 ↔ c ∈ golay16Set) :
    S_216.Finite ∧ S_216.ncard = G16.card * 32768 := by
  let D := G16.sigma fun c => powEven (suppVec c)
  let f : (Σ _ : Fin 24 → ZMod 2, Finset (Fin 24)) → (Fin 24 → ℤ) :=
    fun p k => if k ∈ suppVec p.1 then (if k ∈ p.2 then (-2 : ℤ) else 2) else 0
  have heq : S_216 = f '' (D : Set _) := by
    ext x; simp only [S_216, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, D,
      Finset.mem_sigma, Sigma.exists, f]
    constructor
    · rintro ⟨c, hc, TH, hTH, rfl⟩; exact ⟨c, TH, ⟨(hG16 c).2 hc, hTH⟩, rfl⟩
    · rintro ⟨c, TH, ⟨hc, hTH⟩, rfl⟩; exact ⟨c, (hG16 c).1 hc, TH, hTH, rfl⟩
  have hinj : Set.InjOn f (D : Set _) := by
    rintro ⟨c₁, T₁⟩ h1 ⟨c₂, T₂⟩ h2 h
    have hT1 : T₁ ⊆ suppVec c₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 h1)).2).1
    have hT2 : T₂ ⊆ suppVec c₂ := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 h2)).2).1
    have hsupp : suppVec c₁ = suppVec c₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hk1 : k ∈ suppVec c₁ <;> by_cases hk2 : k ∈ suppVec c₂
      · simp [hk1, hk2]
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2] at hk; split_ifs at hk <;> norm_num at hk
      · simp [hk1, hk2]
    have hc : c₁ = c₂ := suppVec_injective hsupp
    subst hc
    have hT : T₁ = T₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hkc : k ∈ suppVec c₁
      · simp only [hkc, ↓reduceIte] at hk
        by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂ <;> simp [hk1, hk2] at hk ⊢
      · exact ⟨fun h' => absurd (hT1 h') hkc, fun h' => absurd (hT2 h') hkc⟩
    subst hT; rfl
  rw [heq]
  refine ⟨(Finset.finite_toSet D).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_sigma]
  have h1 : ∀ c ∈ G16, (powEven (suppVec c)).card = 32768 := by
    intro c hc
    have hwt : (suppVec c).card = 16 := by rw [card_suppVec]; exact ((hG16 c).1 hc).2
    rw [powEven, card_powerset_parity (suppVec c) (Finset.card_pos.1 (by omega)) 0 (by omega), hwt]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

private lemma S_216_fin_card : S_216.Finite ∧ S_216.ncard = 24870912 := by
  have h := S_216_of_finset (golayFinset.filter fun c => wt c = 16)
    (fun c => by simp [golay16Set, mem_golayFinset])
  refine ⟨h.1, ?_⟩
  rw [h.2, golay_hexad_card]

private lemma Y_532_of_finset (F2 : Fin 24 → Finset (Finset (Fin 24)))
    (hF2 : ∀ i5 S3, S3 ∈ F2 i5 ↔ S3 ⊆ Finset.univ.erase i5 ∧ S3.card = 2)
    (hcard : ∀ i5, (F2 i5).card = 253) :
    Y_532.Finite ∧ Y_532.ncard = 6072 := by
  let D := (Finset.univ : Finset (Fin 24)).sigma F2
  let f : (Σ _ : Fin 24, Finset (Fin 24)) → (Fin 24 → ℤ) :=
    fun p k => if k = p.1 then (5 : ℤ) else if k ∈ p.2 then -3 else 1
  have heq : Y_532 = f '' (D : Set _) := by
    ext y; simp only [Y_532, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, D,
      Finset.mem_sigma, Finset.mem_univ, true_and, Sigma.exists, f]
    constructor
    · rintro ⟨i5, S3, hsub, hc, rfl⟩; exact ⟨i5, S3, (hF2 i5 S3).2 ⟨hsub, hc⟩, rfl⟩
    · rintro ⟨i5, S3, h, rfl⟩; rcases (hF2 i5 S3).1 h with ⟨hsub, hc⟩; exact ⟨i5, S3, hsub, hc, rfl⟩
  have hinj : Set.InjOn f (D : Set _) := by
    rintro ⟨i₁, S₁⟩ h1 ⟨i₂, S₂⟩ h2 h
    have hi1not : i₁ ∉ S₁ := fun h' =>
      (Finset.mem_erase.1 (((hF2 i₁ S₁).1 (Finset.mem_sigma.1 (Finset.mem_coe.1 h1)).2).1 h')).1 rfl
    have hi2not : i₂ ∉ S₂ := fun h' =>
      (Finset.mem_erase.1 (((hF2 i₂ S₂).1 (Finset.mem_sigma.1 (Finset.mem_coe.1 h2)).2).1 h')).1 rfl
    have hi : i₁ = i₂ := by
      by_contra hne; have hk := congr_fun h i₁; dsimp only [f] at hk
      simp only [↓reduceIte, hne] at hk; split_ifs at hk <;> norm_num at hk
    subst hi
    have hS : S₁ = S₂ := by
      ext k; have hk := congr_fun h k; dsimp only [f] at hk
      by_cases hki : k = i₁
      · subst hki; exact ⟨fun h' => absurd h' hi1not, fun h' => absurd h' hi2not⟩
      · simp only [hki, ↓reduceIte] at hk
        by_cases hk1 : k ∈ S₁ <;> by_cases hk2 : k ∈ S₂ <;> simp [hk1, hk2] at hk ⊢
    subst hS; rfl
  rw [heq]
  refine ⟨(Finset.finite_toSet D).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_sigma]
  rw [Finset.sum_congr rfl (fun i5 _ => hcard i5), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_fin]

private lemma Y_532_fin_card : Y_532.Finite ∧ Y_532.ncard = 6072 :=
  Y_532_of_finset (fun i5 => (Finset.univ.erase i5).powersetCard 2)
    (fun i5 S3 => Finset.mem_powersetCard)
    (fun i5 => by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i5),
        Finset.card_univ, Fintype.card_fin]; decide)

private lemma Y_35_of_finset (F5 : Finset (Finset (Fin 24)))
    (hF5 : ∀ S3, S3 ∈ F5 ↔ S3.card = 5) :
    Y_35.Finite ∧ Y_35.ncard = F5.card := by
  let f : Finset (Fin 24) → (Fin 24 → ℤ) := fun S3 k => if k ∈ S3 then (-3 : ℤ) else 1
  have heq : Y_35 = f '' (F5 : Set _) := by
    ext y; simp only [Y_35, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, f]
    constructor
    · rintro ⟨S3, h5, rfl⟩; exact ⟨S3, (hF5 S3).2 h5, rfl⟩
    · rintro ⟨S3, h, rfl⟩; exact ⟨S3, (hF5 S3).1 h, rfl⟩
  have hinj : Function.Injective f := by
    intro S₁ S₂ h; ext k; have hk := congr_fun h k; dsimp only [f] at hk
    by_cases hk1 : k ∈ S₁ <;> by_cases hk2 : k ∈ S₂ <;> simp [hk1, hk2] at hk ⊢
  rw [heq]
  exact ⟨(Finset.finite_toSet F5).image _, by rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]⟩

private lemma Y_35_fin_card : Y_35.Finite ∧ Y_35.ncard = 42504 := by
  have h := Y_35_of_finset ((Finset.univ : Finset (Fin 24)).powersetCard 5)
    (fun S3 => by simp [Finset.mem_powersetCard])
  refine ⟨h.1, ?_⟩
  rw [h.2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private lemma Y_mod4 {y : Fin 24 → ℤ} (hy : y ∈ Y_532 ∪ Y_35) (k : Fin 24) : y k % 4 = 1 := by
  rcases hy with h | h
  · rcases h with ⟨i5, S3, _, _, rfl⟩; dsimp only; split_ifs <;> norm_num
  · rcases h with ⟨S3, _, rfl⟩; dsimp only; split_ifs <;> norm_num

private lemma S_odd_fin_card : S_odd.Finite ∧ S_odd.ncard = 198967296 := by
  have hGeq : golayCode = (golayFinset : Set (Fin 24 → ZMod 2)) := by
    ext c; exact mem_golayFinset.symm
  have hGfin : golayCode.Finite := by rw [hGeq]; exact Finset.finite_toSet _
  have hGcard : golayCode.ncard = 4096 := by rw [hGeq, Set.ncard_coe_finset, golayFinset_card]
  have hdisjY : Disjoint Y_532 Y_35 := by
    rw [Set.disjoint_left]; intro y h1 h2
    rcases h1 with ⟨i5, S3, _, _, rfl⟩
    rcases h2 with ⟨S3', _, heq⟩
    have hk := congr_fun heq i5
    simp only [↓reduceIte] at hk; split_ifs at hk <;> norm_num at hk
  let f : (Fin 24 → ZMod 2) × (Fin 24 → ℤ) → (Fin 24 → ℤ) := fun p => signFlipInt p.1 p.2
  have heq : S_odd = f '' (golayCode ×ˢ (Y_532 ∪ Y_35)) := by
    ext x; simp only [S_odd, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists, f]
    exact ⟨fun ⟨c, hc, y, hy, hx⟩ => ⟨c, y, ⟨hc, hy⟩, hx.symm⟩,
      fun ⟨c, y, ⟨hc, hy⟩, hx⟩ => ⟨c, hc, y, hy, hx.symm⟩⟩
  have hinj : Set.InjOn f (golayCode ×ˢ (Y_532 ∪ Y_35)) := by
    rintro ⟨c₁, y₁⟩ h1 ⟨c₂, y₂⟩ h2 h
    dsimp only [f] at h
    have hy1 := Y_mod4 h1.2
    have hy2 := Y_mod4 h2.2
    have hcx : ∀ (c : Fin 24 → ZMod 2) (y : Fin 24 → ℤ), (∀ k, y k % 4 = 1) →
        ∀ k, (((signFlipInt c y k - 1) / 2 : ℤ) : ZMod 2) = c k := by
      intro c y hy k
      have hk := hy k
      rcases zmod2_cases (c k) with h0 | h1
      · simp only [signFlipInt, h0, zero_ne_one, ↓reduceIte]
        rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff]; omega
      · simp only [signFlipInt, h1, ↓reduceIte]
        rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff]; omega
    have hc : c₁ = c₂ := by
      funext k; rw [← hcx c₁ y₁ hy1 k, ← hcx c₂ y₂ hy2 k, h]
    subst hc
    have hy : y₁ = y₂ := by
      funext k; have hk := congr_fun h k
      simp only [signFlipInt] at hk; split_ifs at hk <;> omega
    subst hy; rfl
  rw [heq]
  refine ⟨(hGfin.prod (Y_532_fin_card.1.union Y_35_fin_card.1)).image _, ?_⟩
  rw [Set.InjOn.ncard_image hinj, Set.ncard_prod, hGcard,
    Set.ncard_union_eq hdisjY Y_532_fin_card.1 Y_35_fin_card.1, Y_532_fin_card.2, Y_35_fin_card.2]

private lemma norm64Int_finite : norm64Int.Finite :=
  S_8_fin_card.1.union (S_4444_fin_card.1.union (S_627_fin_card.1.union
    (S_4428_fin_card.1.union (S_4212_fin_card.1.union (S_216_fin_card.1.union S_odd_fin_card.1)))))

/-- Characterization helpers for each of the 7 families. -/
private lemma mem_S_8_props {x : Fin 24 → ℤ} (hx : x ∈ S_8) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 0) ∧
      ((fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 0) ∧ (∃ k, (x k) ^ 2 = 64) := by
  rcases hx with ⟨i, b, rfl⟩
  have hcode : (fun k : Fin 24 => (((if k = i then (if b then (8 : ℤ) else -8) else 0) - 0) / 2 : ℤ) : Fin 24 → ZMod 2) = 0 := by
    funext k; simp only [Pi.zero_apply]; by_cases h : k = i <;> cases b <;> simp [h] <;> decide
  refine ⟨⟨0, Or.inl rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode]; exact golayCode_zero, ?_⟩,
    ?_, fun k => by dsimp only; split_ifs <;> norm_num, hcode, ⟨i, by cases b <;> simp⟩⟩
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]; cases b <;> norm_num
  · have h1 : ∀ k : Fin 24, (if k = i then (if b then (8 : ℤ) else -8) else 0) ^ 2 = if k = i then 64 else 0 := fun k => by
      by_cases h : k = i <;> cases b <;> simp [h]
    simp_rw [h1]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]

private lemma mem_S_4444_props {x : Fin 24 → ℤ} (hx : x ∈ S_4444) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 0) ∧
      ((fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 0) ∧ (∀ k, (x k) ^ 2 ≤ 16) := by
  rcases hx with ⟨A, hA4, T, hTA, rfl⟩
  have hcode : (fun k : Fin 24 => (((if k ∈ A then (if k ∈ T then (-4 : ℤ) else 4) else 0) - 0) / 2 : ℤ) : Fin 24 → ZMod 2) = 0 := by
    funext k; simp only [Pi.zero_apply]; split_ifs <;> decide
  refine ⟨⟨0, Or.inl rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode]; exact golayCode_zero, ?_⟩,
    ?_, fun k => by dsimp only; split_ifs <;> norm_num, hcode, fun k => by dsimp only; split_ifs <;> norm_num⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter, sum_pm_const 4 hTA, hA4]; omega
  · have h1 : ∀ k : Fin 24, (if k ∈ A then (if k ∈ T then (-4 : ℤ) else 4) else 0) ^ 2 = if k ∈ A then 16 else 0 := fun k => by
      split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hA4]; norm_num

private lemma mem_S_627_props {x : Fin 24 → ℤ} (hx : x ∈ S_627) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 0) ∧
      (wt (fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 8) ∧ (∃ k, (x k) ^ 2 = 36) := by
  rcases hx with ⟨c, ⟨hcG, hwt⟩, i6, hi6, T, hTm, rfl⟩
  have hOcard : (suppVec c).card = 8 := by rw [card_suppVec, hwt]
  have hTO : T ⊆ suppVec c := Finset.mem_powerset.1 (Finset.mem_filter.1 hTm).1
  have hTpar : T.card % 2 = 1 := (Finset.mem_filter.1 hTm).2
  have hcode : (fun k : Fin 24 => (((if k ∈ suppVec c then (if k = i6 then (if k ∈ T then (-6 : ℤ) else 6) else (if k ∈ T then -2 else 2)) else 0) - 0) / 2 : ℤ) : Fin 24 → ZMod 2) = c := by
    funext k
    by_cases hk : k ∈ suppVec c
    · have hck : c k = 1 := (zmod2_cases (c k)).resolve_left (Finset.mem_filter.1 hk).2
      simp only [hk, ↓reduceIte, hck]; split_ifs <;> decide
    · have hck : c k = 0 := by simpa [suppVec] using hk
      simp only [hk, ↓reduceIte, hck]; decide
  refine ⟨⟨0, Or.inl rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode]; exact hcG, ?_⟩,
    ?_, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode, hwt],
    ⟨i6, by dsimp only; simp only [hi6, ↓reduceIte]; split_ifs <;> norm_num⟩⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsplit : ∀ k ∈ suppVec c,
        (if k = i6 then (if k ∈ T then (-6 : ℤ) else 6) else (if k ∈ T then -2 else 2)) =
        (if k ∈ T then (-2 : ℤ) else 2) + (if k = i6 then (if k ∈ T then -4 else 4) else 0) := fun k _ => by
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_pm_const 2 hTO,
      Finset.sum_ite_eq', if_pos hi6, hOcard]
    split_ifs <;> omega
  · have h1 : ∀ k : Fin 24,
        (if k ∈ suppVec c then (if k = i6 then (if k ∈ T then (-6 : ℤ) else 6) else (if k ∈ T then -2 else 2)) else 0) ^ 2 =
        (if k ∈ suppVec c then (4 : ℤ) else 0) + (if k = i6 then 32 else 0) := fun k => by
      by_cases hk : k ∈ suppVec c
      · by_cases hki : k = i6
        · subst hki; simp only [hk, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hk, hki, ↓reduceIte]; split_ifs <;> norm_num
      · have hne : k ≠ i6 := fun h => hk (h ▸ hi6)
        simp [hk, hne]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hOcard, Finset.sum_ite_eq', if_pos (Finset.mem_univ i6)]
    norm_num

private lemma mem_S_4428_props {x : Fin 24 → ℤ} (hx : x ∈ S_4428) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 0) ∧
      (wt (fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 8) ∧ (∀ k, (x k) ^ 2 ≤ 16) := by
  rcases hx with ⟨c, ⟨hcG, hwt⟩, A, hAsub, hA2, TA, hTA, TO, hTOm, rfl⟩
  have hOcard : (suppVec c).card = 8 := by rw [card_suppVec, hwt]
  have hAdisj : Disjoint A (suppVec c) := Finset.disjoint_left.2 fun k hk =>
    (Finset.mem_sdiff.1 (hAsub hk)).2
  have hTO : TO ⊆ suppVec c := Finset.mem_powerset.1 (Finset.mem_filter.1 hTOm).1
  have hTOpar : TO.card % 2 = 0 := (Finset.mem_filter.1 hTOm).2
  have hcode : (fun k : Fin 24 => (((if k ∈ suppVec c then (if k ∈ TO then (-2 : ℤ) else 2)
      else if k ∈ A then (if k ∈ TA then -4 else 4) else 0) - 0) / 2 : ℤ) : Fin 24 → ZMod 2) = c := by
    funext k
    by_cases hk : k ∈ suppVec c
    · have hck : c k = 1 := (zmod2_cases (c k)).resolve_left (Finset.mem_filter.1 hk).2
      simp only [hk, ↓reduceIte, hck]; split_ifs <;> decide
    · have hck : c k = 0 := by simpa [suppVec] using hk
      simp only [hk, ↓reduceIte, hck]; split_ifs <;> decide
  refine ⟨⟨0, Or.inl rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode]; exact hcG, ?_⟩,
    ?_, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode, hwt],
    fun k => by dsimp only; split_ifs <;> norm_num⟩
  · have hsplit : ∀ k : Fin 24,
        (if k ∈ suppVec c then (if k ∈ TO then (-2 : ℤ) else 2)
         else if k ∈ A then (if k ∈ TA then -4 else 4) else 0) =
        (if k ∈ suppVec c then (if k ∈ TO then (-2 : ℤ) else 2) else 0) +
        (if k ∈ A then (if k ∈ TA then -4 else 4) else 0) := fun k => by
      by_cases hk : k ∈ suppVec c
      · have hkA : k ∉ A := Finset.disjoint_right.1 hAdisj hk
        simp [hk, hkA]
      · simp [hk]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_ite_mem, Finset.univ_inter, sum_pm_const 2 hTO, sum_pm_const 4 hTA, hOcard, hA2]
    omega
  · have h1 : ∀ k : Fin 24,
        (if k ∈ suppVec c then (if k ∈ TO then (-2 : ℤ) else 2)
         else if k ∈ A then (if k ∈ TA then -4 else 4) else 0) ^ 2 =
        (if k ∈ suppVec c then (4 : ℤ) else 0) + (if k ∈ A then 16 else 0) := fun k => by
      by_cases hk : k ∈ suppVec c
      · have hkA : k ∉ A := Finset.disjoint_right.1 hAdisj hk
        simp only [hk, hkA, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hk, ↓reduceIte]; split_ifs <;> norm_num
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hOcard, hA2]
    norm_num

private lemma mem_S_4212_props {x : Fin 24 → ℤ} (hx : x ∈ S_4212) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 0) ∧
      (wt (fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 12) := by
  rcases hx with ⟨c, ⟨hcG, hwt⟩, i4, hi4not, s, TD, hTDm, rfl⟩
  have hDcard : (suppVec c).card = 12 := by rw [card_suppVec, hwt]
  have hTD : TD ⊆ suppVec c := Finset.mem_powerset.1 (Finset.mem_filter.1 hTDm).1
  have hTDpar : TD.card % 2 = 1 := (Finset.mem_filter.1 hTDm).2
  have hcode : (fun k : Fin 24 => (((if k ∈ suppVec c then (if k ∈ TD then (-2 : ℤ) else 2)
      else if k = i4 then (if s then 4 else -4) else 0) - 0) / 2 : ℤ) : Fin 24 → ZMod 2) = c := by
    funext k
    by_cases hk : k ∈ suppVec c
    · have hck : c k = 1 := (zmod2_cases (c k)).resolve_left (Finset.mem_filter.1 hk).2
      simp only [hk, ↓reduceIte, hck]; split_ifs <;> decide
    · have hck : c k = 0 := by simpa [suppVec] using hk
      simp only [hk, ↓reduceIte, hck]; by_cases h : k = i4 <;> cases s <;> simp [h] <;> decide
  refine ⟨⟨0, Or.inl rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode]; exact hcG, ?_⟩,
    ?_, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode, hwt]⟩
  · have hsplit : ∀ k : Fin 24,
        (if k ∈ suppVec c then (if k ∈ TD then (-2 : ℤ) else 2)
         else if k = i4 then (if s then 4 else -4) else 0) =
        (if k ∈ suppVec c then (if k ∈ TD then (-2 : ℤ) else 2) else 0) +
        (if k = i4 then (if s then 4 else -4) else 0) := fun k => by
      by_cases hk : k ∈ suppVec c
      · have hne : k ≠ i4 := fun h => hi4not (h ▸ hk)
        simp [hk, hne]
      · simp [hk]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      sum_pm_const 2 hTD, hDcard, Finset.sum_ite_eq', if_pos (Finset.mem_univ i4)]
    cases s <;> omega
  · have h1 : ∀ k : Fin 24,
        (if k ∈ suppVec c then (if k ∈ TD then (-2 : ℤ) else 2)
         else if k = i4 then (if s then 4 else -4) else 0) ^ 2 =
        (if k ∈ suppVec c then (4 : ℤ) else 0) + (if k = i4 then 16 else 0) := fun k => by
      by_cases hk : k ∈ suppVec c
      · have hne : k ≠ i4 := fun h => hi4not (h ▸ hk)
        simp only [hk, hne, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases h : k = i4
        · subst h; cases s <;> simp [hk]
        · cases s <;> simp [hk, h]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hDcard, Finset.sum_ite_eq', if_pos (Finset.mem_univ i4)]
    norm_num

private lemma mem_S_216_props {x : Fin 24 → ℤ} (hx : x ∈ S_216) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 0) ∧
      (wt (fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 16) := by
  rcases hx with ⟨c, ⟨hcG, hwt⟩, TH, hTHm, rfl⟩
  have hHcard : (suppVec c).card = 16 := by rw [card_suppVec, hwt]
  have hTH : TH ⊆ suppVec c := Finset.mem_powerset.1 (Finset.mem_filter.1 hTHm).1
  have hTHpar : TH.card % 2 = 0 := (Finset.mem_filter.1 hTHm).2
  have hcode : (fun k : Fin 24 => (((if k ∈ suppVec c then (if k ∈ TH then (-2 : ℤ) else 2) else 0) - 0) / 2 : ℤ) : Fin 24 → ZMod 2) = c := by
    funext k
    by_cases hk : k ∈ suppVec c
    · have hck : c k = 1 := (zmod2_cases (c k)).resolve_left (Finset.mem_filter.1 hk).2
      simp only [hk, ↓reduceIte, hck]; split_ifs <;> decide
    · have hck : c k = 0 := by simpa [suppVec] using hk
      simp only [hk, ↓reduceIte, hck]; decide
  refine ⟨⟨0, Or.inl rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode]; exact hcG, ?_⟩,
    ?_, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode, hwt]⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter, sum_pm_const 2 hTH, hHcard]; omega
  · have h1 : ∀ k : Fin 24,
        (if k ∈ suppVec c then (if k ∈ TH then (-2 : ℤ) else 2) else 0) ^ 2 =
        if k ∈ suppVec c then 4 else 0 := fun k => by split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hHcard]; norm_num

private lemma mem_S_odd_props {x : Fin 24 → ℤ} (hx : x ∈ S_odd) :
    InLeechInt x ∧ (∑ k : Fin 24, (x k) ^ 2 = 64) ∧ (∀ k, x k % 2 = 1) := by
  rcases hx with ⟨c, hcG, y, hy, rfl⟩
  have hy_props : InLeechInt y ∧ ∑ k : Fin 24, (y k) ^ 2 = 64 := by
    have hmod4 := Y_mod4 hy
    have hcode0 : (fun k : Fin 24 => (((y k - 1) / 2 : ℤ) : ZMod 2)) = 0 := by
      funext k; simp only [Pi.zero_apply]
      rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, zmod2_intCast_eq_iff]
      have := hmod4 k; omega
    rcases hy with h532 | h35
    · rcases h532 with ⟨i5, S3, hSsub, hS3card, rfl⟩
      have hi5not : i5 ∉ S3 := fun h' => (Finset.mem_erase.1 (hSsub h')).1 rfl
      refine ⟨⟨1, Or.inr rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode0]; exact golayCode_zero, ?_⟩, ?_⟩
      · have h1 : ∀ k : Fin 24, (if k = i5 then (5 : ℤ) else if k ∈ S3 then -3 else 1) =
            1 + (if k = i5 then 4 else 0) - (if k ∈ S3 then 4 else 0) := fun k => by
          by_cases h : k = i5
          · subst h; simp [hi5not]
          · simp [h]; split_ifs <;> norm_num
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', if_pos (Finset.mem_univ i5),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS3card]
        norm_num
      · have h1 : ∀ k : Fin 24, (if k = i5 then (5 : ℤ) else if k ∈ S3 then -3 else 1) ^ 2 =
            1 + (if k = i5 then 24 else 0) + (if k ∈ S3 then 8 else 0) := fun k => by
          by_cases h : k = i5
          · subst h; simp [hi5not]
          · simp [h]; split_ifs <;> norm_num
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', if_pos (Finset.mem_univ i5),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS3card]
        norm_num
    · rcases h35 with ⟨S3, hS3card, rfl⟩
      refine ⟨⟨1, Or.inr rfl, fun k => by dsimp only; split_ifs <;> norm_num, by rw [hcode0]; exact golayCode_zero, ?_⟩, ?_⟩
      · have h1 : ∀ k : Fin 24, (if k ∈ S3 then (-3 : ℤ) else 1) = 1 - (if k ∈ S3 then 4 else 0) := fun k => by
          split_ifs <;> norm_num
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS3card]
        norm_num
      · have h1 : ∀ k : Fin 24, (if k ∈ S3 then (-3 : ℤ) else 1) ^ 2 = 1 + (if k ∈ S3 then 8 else 0) := fun k => by
          split_ifs <;> norm_num
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS3card]
        norm_num
  refine ⟨signFlipInt_inLeech hcG hy_props.1, by rw [signFlipInt_norm_sq, hy_props.2], fun k => ?_⟩
  have hk := Y_mod4 hy k
  simp only [signFlipInt]; split_ifs <;> omega

/-- Total count of norm-64 integer Leech vectors: `398034000`. -/
private lemma norm64Int_ncard : norm64Int.ncard = 398034000 := by
  have hd_216_odd : Disjoint S_216 S_odd := Set.disjoint_left.2 fun x h1 h2 => by
    have := (mem_S_216_props h1).2.2.1 0; have := (mem_S_odd_props h2).2.2 0; omega
  have hd_4212 : Disjoint S_4212 (S_216 ∪ S_odd) := Set.disjoint_left.2 fun x h1 h2 => by
    have p1 := mem_S_4212_props h1
    rcases h2 with h2 | h2
    · have := (mem_S_216_props h2).2.2.2; omega
    · have := (mem_S_odd_props h2).2.2 0; have := p1.2.2.1 0; omega
  have hd_4428 : Disjoint S_4428 (S_4212 ∪ (S_216 ∪ S_odd)) := Set.disjoint_left.2 fun x h1 h2 => by
    have p1 := mem_S_4428_props h1
    rcases h2 with h2 | h2 | h2
    · have := (mem_S_4212_props h2).2.2.2; omega
    · have := (mem_S_216_props h2).2.2.2; omega
    · have := (mem_S_odd_props h2).2.2 0; have := p1.2.2.1 0; omega
  have hd_627 : Disjoint S_627 (S_4428 ∪ (S_4212 ∪ (S_216 ∪ S_odd))) := Set.disjoint_left.2 fun x h1 h2 => by
    have p1 := mem_S_627_props h1
    rcases h2 with h2 | h2 | h2 | h2
    · rcases p1.2.2.2.2 with ⟨k, hk⟩; have := (mem_S_4428_props h2).2.2.2.2 k; omega
    · have := (mem_S_4212_props h2).2.2.2; omega
    · have := (mem_S_216_props h2).2.2.2; omega
    · have := (mem_S_odd_props h2).2.2 0; have := p1.2.2.1 0; omega
  have hd_4444 : Disjoint S_4444 (S_627 ∪ (S_4428 ∪ (S_4212 ∪ (S_216 ∪ S_odd)))) :=
    Set.disjoint_left.2 fun x h1 h2 => by
      have p1 := mem_S_4444_props h1
      have hwt0 : wt (fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 0 := by rw [p1.2.2.2.1]; simp [wt]
      rcases h2 with h2 | h2 | h2 | h2 | h2
      · have := (mem_S_627_props h2).2.2.2.1; omega
      · have := (mem_S_4428_props h2).2.2.2.1; omega
      · have := (mem_S_4212_props h2).2.2.2; omega
      · have := (mem_S_216_props h2).2.2.2; omega
      · have := (mem_S_odd_props h2).2.2 0; have := p1.2.2.1 0; omega
  have hd_8 : Disjoint S_8 (S_4444 ∪ (S_627 ∪ (S_4428 ∪ (S_4212 ∪ (S_216 ∪ S_odd))))) :=
    Set.disjoint_left.2 fun x h1 h2 => by
      have p1 := mem_S_8_props h1
      have hwt0 : wt (fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)) = 0 := by rw [p1.2.2.2.1]; simp [wt]
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
      · rcases p1.2.2.2.2 with ⟨k, hk⟩; have := (mem_S_4444_props h2).2.2.2.2 k; omega
      · have := (mem_S_627_props h2).2.2.2.1; omega
      · have := (mem_S_4428_props h2).2.2.2.1; omega
      · have := (mem_S_4212_props h2).2.2.2; omega
      · have := (mem_S_216_props h2).2.2.2; omega
      · have := (mem_S_odd_props h2).2.2 0; have := p1.2.2.1 0; omega
  have hf6 := S_216_fin_card.1.union S_odd_fin_card.1
  have hf5 := S_4212_fin_card.1.union hf6
  have hf4 := S_4428_fin_card.1.union hf5
  have hf3 := S_627_fin_card.1.union hf4
  have hf2 := S_4444_fin_card.1.union hf3
  rw [norm64Int,
    Set.ncard_union_eq hd_8 S_8_fin_card.1 hf2,
    Set.ncard_union_eq hd_4444 S_4444_fin_card.1 hf3,
    Set.ncard_union_eq hd_627 S_627_fin_card.1 hf4,
    Set.ncard_union_eq hd_4428 S_4428_fin_card.1 hf5,
    Set.ncard_union_eq hd_4212 S_4212_fin_card.1 hf6,
    Set.ncard_union_eq hd_216_odd S_216_fin_card.1 S_odd_fin_card.1,
    S_8_fin_card.2, S_4444_fin_card.2, S_627_fin_card.2, S_4428_fin_card.2,
    S_4212_fin_card.2, S_216_fin_card.2, S_odd_fin_card.2]

/-- Completeness: `x ∈ norm64Int ↔ InLeechInt x ∧ ∑ (x i)^2 = 64`. -/
private lemma mem_norm64Int_iff (x : Fin 24 → ℤ) :
    x ∈ norm64Int ↔ InLeechInt x ∧ ∑ k : Fin 24, (x k) ^ 2 = 64 := by
  constructor
  · intro hx
    rcases hx with h | h | h | h | h | h | h
    · exact ⟨(mem_S_8_props h).1, (mem_S_8_props h).2.1⟩
    · exact ⟨(mem_S_4444_props h).1, (mem_S_4444_props h).2.1⟩
    · exact ⟨(mem_S_627_props h).1, (mem_S_627_props h).2.1⟩
    · exact ⟨(mem_S_4428_props h).1, (mem_S_4428_props h).2.1⟩
    · exact ⟨(mem_S_4212_props h).1, (mem_S_4212_props h).2.1⟩
    · exact ⟨(mem_S_216_props h).1, (mem_S_216_props h).2.1⟩
    · exact ⟨(mem_S_odd_props h).1, (mem_S_odd_props h).2.1⟩
  · rintro ⟨hx, hnorm⟩
    rcases hx with ⟨m, hm, hpar, hcode, hsum⟩
    rcases hm with rfl | rfl
    · -- Even case
      let cx : Fin 24 → ZMod 2 := fun k => (((x k - 0) / 2 : ℤ) : ZMod 2)
      have hvals_in : ∀ k ∈ suppVec cx, (x k) ^ 2 = 4 ∨ (x k) ^ 2 = 36 := by
        intro k hk
        have hck : cx k ≠ 0 := (Finset.mem_filter.1 hk).2
        have hpar_k := hpar k
        have hmod4 : x k % 4 = 2 := by
          have hc1 : cx k = 1 := (zmod2_cases (cx k)).resolve_left hck
          have h1 : (((x k - 0) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := hc1
          rw [zmod2_intCast_eq_iff] at h1; omega
        have hle : (x k) ^ 2 ≤ 64 := by
          rw [← hnorm]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        have hb1 : -8 ≤ x k := by nlinarith
        have hb2 : x k ≤ 8 := by nlinarith
        have hcases : x k = -6 ∨ x k = -2 ∨ x k = 2 ∨ x k = 6 := by omega
        rcases hcases with h | h | h | h <;> rw [h] <;> norm_num
      have hvals_out : ∀ k ∉ suppVec cx, (x k) ^ 2 = 0 ∨ (x k) ^ 2 = 16 ∨ (x k) ^ 2 = 64 := by
        intro k hk
        have hck : cx k = 0 := by simpa [suppVec] using hk
        have hpar_k := hpar k
        have hmod4 : x k % 4 = 0 := by
          have h1 : (((x k - 0) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := hck
          rw [zmod2_intCast_eq_iff] at h1; omega
        have hle : (x k) ^ 2 ≤ 64 := by
          rw [← hnorm]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        have hb1 : -8 ≤ x k := by nlinarith
        have hb2 : x k ≤ 8 := by nlinarith
        have hcases : x k = -8 ∨ x k = -4 ∨ x k = 0 ∨ x k = 4 ∨ x k = 8 := by omega
        rcases hcases with h | h | h | h | h <;> rw [h] <;> norm_num
      let S6 := (suppVec cx).filter fun k => (x k) ^ 2 = 36
      let S4 := (Finset.univ \ suppVec cx).filter fun k => (x k) ^ 2 = 16
      let S8_set := (Finset.univ \ suppVec cx).filter fun k => (x k) ^ 2 = 64
      have hnorm_decomp : 4 * (wt cx : ℤ) + 32 * (S6.card : ℤ) + 16 * (S4.card : ℤ) + 64 * (S8_set.card : ℤ) = 64 := by
        have hterm : ∀ k : Fin 24, (x k) ^ 2 =
            (if k ∈ suppVec cx then (4 : ℤ) else 0) +
            (if k ∈ S6 then 32 else 0) +
            (if k ∈ S4 then 16 else 0) +
            (if k ∈ S8_set then 64 else 0) := by
          intro k
          by_cases hk : k ∈ suppVec cx
          · have hnot4 : k ∉ S4 := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 hk
            have hnot8 : k ∉ S8_set := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 hk
            rcases hvals_in k hk with h | h
            · have hnot6 : k ∉ S6 := fun h' => by have := (Finset.mem_filter.1 h').2; omega
              simp [hk, hnot6, hnot4, hnot8, h]
            · have h6 : k ∈ S6 := Finset.mem_filter.2 ⟨hk, h⟩
              simp [hk, h6, hnot4, hnot8, h]
          · have hnot6 : k ∉ S6 := fun h => hk (Finset.mem_filter.1 h).1
            have hsd : k ∈ Finset.univ \ suppVec cx := Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hk⟩
            rcases hvals_out k hk with h | h | h
            · have hnot4 : k ∉ S4 := fun h' => by have := (Finset.mem_filter.1 h').2; omega
              have hnot8 : k ∉ S8_set := fun h' => by have := (Finset.mem_filter.1 h').2; omega
              simp [hk, hnot6, hnot4, hnot8, h]
            · have h4 : k ∈ S4 := Finset.mem_filter.2 ⟨hsd, h⟩
              have hnot8 : k ∉ S8_set := fun h' => by have := (Finset.mem_filter.1 h').2; omega
              simp [hk, hnot6, h4, hnot8, h]
            · have hnot4 : k ∉ S4 := fun h' => by have := (Finset.mem_filter.1 h').2; omega
              have h8 : k ∈ S8_set := Finset.mem_filter.2 ⟨hsd, h⟩
              simp [hk, hnot6, hnot4, h8, h]
        have hsum_eq : ∑ k : Fin 24, (x k) ^ 2 =
            ∑ k : Fin 24, ((if k ∈ suppVec cx then (4 : ℤ) else 0) +
              (if k ∈ S6 then 32 else 0) + (if k ∈ S4 then 16 else 0) + (if k ∈ S8_set then 64 else 0)) :=
          Finset.sum_congr rfl fun k _ => hterm k
        rw [hnorm] at hsum_eq
        simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, card_suppVec] at hsum_eq
        linarith
      have hwt_mem : wt cx = 0 ∨ wt cx = 8 ∨ wt cx = 12 ∨ wt cx = 16 ∨ wt cx = 24 := golayCode_wt_mem hcode
      rcases hwt_mem with hwt | hwt | hwt | hwt | hwt
      · -- `wt cx = 0`
        have hsupp0 : suppVec cx = ∅ := Finset.card_eq_zero.1 (by rw [card_suppVec, hwt])
        have hS6_0 : S6.card = 0 := by
          have : S6 = ∅ := by simp [S6, hsupp0]
          rw [this]; simp
        have hcases : (S8_set.card = 1 ∧ S4.card = 0) ∨ (S8_set.card = 0 ∧ S4.card = 4) := by omega
        rcases hcases with ⟨h8c, h4c⟩ | ⟨h8c, h4c⟩
        · left
          rcases Finset.card_eq_one.1 h8c with ⟨i8, hi8⟩
          have hi8_mem : i8 ∈ S8_set := hi8.symm ▸ Finset.mem_singleton_self i8
          have hi8_sq : (x i8) ^ 2 = 64 := (Finset.mem_filter.1 hi8_mem).2
          have hi8_pm : x i8 = 8 ∨ x i8 = -8 := by
            have : (x i8 - 8) * (x i8 + 8) = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
          have hother : ∀ k : Fin 24, k ≠ i8 → x k = 0 := by
            intro k hk
            have hk_not : k ∉ suppVec cx := by rw [hsupp0]; simp
            rcases hvals_out k hk_not with h | h | h
            · nlinarith
            · exfalso
              have : k ∈ S4 := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_not⟩, h⟩
              rw [Finset.card_eq_zero.1 h4c] at this; exact Finset.notMem_empty k this
            · exfalso
              have : k ∈ S8_set := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_not⟩, h⟩
              rw [hi8] at this; exact hk (Finset.mem_singleton.1 this)
          refine ⟨i8, decide (x i8 = 8), ?_⟩
          funext k
          by_cases h : k = i8
          · subst h; rcases hi8_pm with h8 | h8 <;> simp [h8]
          · simp [h, hother k h]
        · right; left
          let T := S4.filter fun k => x k = -4
          refine ⟨S4, h4c, T, Finset.filter_subset _ _, ?_⟩
          funext k
          by_cases hk4 : k ∈ S4
          · have hsq : (x k) ^ 2 = 16 := (Finset.mem_filter.1 hk4).2
            have hpm : x k = 4 ∨ x k = -4 := by
              have : (x k - 4) * (x k + 4) = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
            rcases hpm with h4 | h4 <;> simp [T, hk4, h4]
          · have hk_not : k ∉ suppVec cx := by rw [hsupp0]; simp
            have hx0 : x k = 0 := by
              rcases hvals_out k hk_not with h | h | h
              · nlinarith
              · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_not⟩, h⟩) hk4
              · exfalso
                have : k ∈ S8_set := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_not⟩, h⟩
                rw [Finset.card_eq_zero.1 h8c] at this; exact Finset.notMem_empty k this
            simp [hk4, hx0]
      · -- `wt cx = 8`
        have hc8 : cx ∈ golay8Set := ⟨hcode, hwt⟩
        have hOcard : (suppVec cx).card = 8 := by rw [card_suppVec, hwt]
        have hS8_0 : S8_set.card = 0 := by omega
        have hcases : (S6.card = 1 ∧ S4.card = 0) ∨ (S6.card = 0 ∧ S4.card = 2) := by omega
        rcases hcases with ⟨h6c, h4c⟩ | ⟨h6c, h4c⟩
        · right; right; left
          rcases Finset.card_eq_one.1 h6c with ⟨i6, hi6_eq⟩
          have hi6_mem : i6 ∈ S6 := hi6_eq.symm ▸ Finset.mem_singleton_self i6
          have hi6_O : i6 ∈ suppVec cx := (Finset.mem_filter.1 hi6_mem).1
          have hi6_sq : (x i6) ^ 2 = 36 := (Finset.mem_filter.1 hi6_mem).2
          let T := (suppVec cx).filter fun k => x k < 0
          have hTO : T ⊆ suppVec cx := Finset.filter_subset _ _
          have hx_form : ∀ k : Fin 24, x k =
              if k ∈ suppVec cx then
                (if k = i6 then (if k ∈ T then (-6 : ℤ) else 6) else (if k ∈ T then -2 else 2))
              else 0 := by
            intro k
            by_cases hk : k ∈ suppVec cx
            · by_cases hki : k = i6
              · subst hki
                have hpm : x k = 6 ∨ x k = -6 := by
                  have : (x k - 6) * (x k + 6) = 0 := by linarith
                  rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
                rcases hpm with h | h <;> simp [T, hk, h]
              · have hsq4 : (x k) ^ 2 = 4 := by
                  rcases hvals_in k hk with h | h
                  · exact h
                  · exfalso
                    have : k ∈ S6 := Finset.mem_filter.2 ⟨hk, h⟩
                    rw [hi6_eq] at this; exact hki (Finset.mem_singleton.1 this)
                have hpm : x k = 2 ∨ x k = -2 := by
                  have : (x k - 2) * (x k + 2) = 0 := by linarith
                  rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
                rcases hpm with h | h <;> simp [T, hk, hki, h]
            · have hx0 : x k = 0 := by
                rcases hvals_out k hk with h | h | h
                · nlinarith
                · exfalso
                  have : k ∈ S4 := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                  rw [Finset.card_eq_zero.1 h4c] at this; exact Finset.notMem_empty k this
                · exfalso
                  have : k ∈ S8_set := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                  rw [Finset.card_eq_zero.1 hS8_0] at this; exact Finset.notMem_empty k this
              simp [hk, hx0]
          have hTpar : T.card % 2 = 1 := by
            have hsum_val : ∑ k : Fin 24, x k = 16 - 4 * (T.card : ℤ) + (if i6 ∈ T then -4 else 4) := by
              rw [Finset.sum_congr rfl fun k _ => hx_form k, Finset.sum_ite_mem, Finset.univ_inter]
              have hsplit : ∀ k ∈ suppVec cx,
                  (if k = i6 then (if k ∈ T then (-6 : ℤ) else 6) else (if k ∈ T then -2 else 2)) =
                  (if k ∈ T then (-2 : ℤ) else 2) + (if k = i6 then (if k ∈ T then -4 else 4) else 0) :=
                fun k _ => by split_ifs <;> norm_num
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_pm_const 2 hTO,
                Finset.sum_ite_eq', if_pos hi6_O, hOcard]; ring
            rw [hsum_val] at hsum; split_ifs at hsum <;> omega
          exact ⟨cx, hc8, i6, hi6_O, T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTO, hTpar⟩, funext hx_form⟩
        · right; right; right; left
          let TA := S4.filter fun k => x k = -4
          let TO := (suppVec cx).filter fun k => x k = -2
          have hTA : TA ⊆ S4 := Finset.filter_subset _ _
          have hTO : TO ⊆ suppVec cx := Finset.filter_subset _ _
          have hS4sub : S4 ⊆ Finset.univ \ suppVec cx := Finset.filter_subset _ _
          have hx_form : ∀ k : Fin 24, x k =
              if k ∈ suppVec cx then (if k ∈ TO then (-2 : ℤ) else 2)
              else if k ∈ S4 then (if k ∈ TA then -4 else 4) else 0 := by
            intro k
            by_cases hk : k ∈ suppVec cx
            · have hsq4 : (x k) ^ 2 = 4 := by
                rcases hvals_in k hk with h | h
                · exact h
                · exfalso
                  have : k ∈ S6 := Finset.mem_filter.2 ⟨hk, h⟩
                  rw [Finset.card_eq_zero.1 h6c] at this; exact Finset.notMem_empty k this
              have hpm : x k = 2 ∨ x k = -2 := by
                have : (x k - 2) * (x k + 2) = 0 := by linarith
                rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
              rcases hpm with h | h <;> simp [TO, hk, h]
            · by_cases hk4 : k ∈ S4
              · have hsq : (x k) ^ 2 = 16 := (Finset.mem_filter.1 hk4).2
                have hpm : x k = 4 ∨ x k = -4 := by
                  have : (x k - 4) * (x k + 4) = 0 := by linarith
                  rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
                rcases hpm with h | h <;> simp [TA, hk, hk4, h]
              · have hx0 : x k = 0 := by
                  rcases hvals_out k hk with h | h | h
                  · nlinarith
                  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩) hk4
                  · exfalso
                    have : k ∈ S8_set := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                    rw [Finset.card_eq_zero.1 hS8_0] at this; exact Finset.notMem_empty k this
                simp [hk, hk4, hx0]
          have hTOpar : TO.card % 2 = 0 := by
            have hAdisj : Disjoint S4 (suppVec cx) := Finset.disjoint_left.2 fun k hk =>
              (Finset.mem_sdiff.1 (hS4sub hk)).2
            have hsum_val : ∑ k : Fin 24, x k = (16 - 4 * (TO.card : ℤ)) + (8 - 8 * (TA.card : ℤ)) := by
              rw [Finset.sum_congr rfl fun k _ => hx_form k]
              have hsplit : ∀ k : Fin 24,
                  (if k ∈ suppVec cx then (if k ∈ TO then (-2 : ℤ) else 2)
                   else if k ∈ S4 then (if k ∈ TA then -4 else 4) else 0) =
                  (if k ∈ suppVec cx then (if k ∈ TO then (-2 : ℤ) else 2) else 0) +
                  (if k ∈ S4 then (if k ∈ TA then -4 else 4) else 0) := fun k => by
                by_cases hk : k ∈ suppVec cx
                · simp [hk, Finset.disjoint_right.1 hAdisj hk]
                · simp [hk]
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_ite_mem, Finset.univ_inter, sum_pm_const 2 hTO, sum_pm_const 4 hTA,
                hOcard, h4c]; ring
            rw [hsum_val] at hsum; omega
          exact ⟨cx, hc8, S4, hS4sub, h4c, TA, hTA, TO, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTO, hTOpar⟩, funext hx_form⟩
      · -- `wt cx = 12`
        right; right; right; right; left
        have hc12 : cx ∈ golay12Set := ⟨hcode, hwt⟩
        have hDcard : (suppVec cx).card = 12 := by rw [card_suppVec, hwt]
        have hS6_0 : S6.card = 0 := by omega
        have hS8_0 : S8_set.card = 0 := by omega
        have hS4_1 : S4.card = 1 := by omega
        rcases Finset.card_eq_one.1 hS4_1 with ⟨i4, hi4_eq⟩
        have hi4_mem : i4 ∈ S4 := hi4_eq.symm ▸ Finset.mem_singleton_self i4
        have hi4_sd : i4 ∈ Finset.univ \ suppVec cx := (Finset.mem_filter.1 hi4_mem).1
        have hi4_not : i4 ∉ suppVec cx := (Finset.mem_sdiff.1 hi4_sd).2
        have hi4_sq : (x i4) ^ 2 = 16 := (Finset.mem_filter.1 hi4_mem).2
        have hi4_pm : x i4 = 4 ∨ x i4 = -4 := by
          have : (x i4 - 4) * (x i4 + 4) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
        let TD := (suppVec cx).filter fun k => x k = -2
        have hTD : TD ⊆ suppVec cx := Finset.filter_subset _ _
        let s : Bool := decide (x i4 = 4)
        have hx_form : ∀ k : Fin 24, x k =
            if k ∈ suppVec cx then (if k ∈ TD then (-2 : ℤ) else 2)
            else if k = i4 then (if s then 4 else -4) else 0 := by
          intro k
          by_cases hk : k ∈ suppVec cx
          · have hsq4 : (x k) ^ 2 = 4 := by
              rcases hvals_in k hk with h | h
              · exact h
              · exfalso
                have : k ∈ S6 := Finset.mem_filter.2 ⟨hk, h⟩
                rw [Finset.card_eq_zero.1 hS6_0] at this; exact Finset.notMem_empty k this
            have hpm : x k = 2 ∨ x k = -2 := by
              have : (x k - 2) * (x k + 2) = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
            rcases hpm with h | h <;> simp [TD, hk, h]
          · by_cases hki : k = i4
            · subst hki; rcases hi4_pm with h | h <;> simp [s, hk, h]
            · have hx0 : x k = 0 := by
                rcases hvals_out k hk with h | h | h
                · nlinarith
                · exfalso
                  have : k ∈ S4 := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                  rw [hi4_eq] at this; exact hki (Finset.mem_singleton.1 this)
                · exfalso
                  have : k ∈ S8_set := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                  rw [Finset.card_eq_zero.1 hS8_0] at this; exact Finset.notMem_empty k this
              simp [hk, hki, hx0]
        have hTDpar : TD.card % 2 = 1 := by
          have hsum_val : ∑ k : Fin 24, x k = (24 - 4 * (TD.card : ℤ)) + (if s then 4 else -4) := by
            rw [Finset.sum_congr rfl fun k _ => hx_form k]
            have hsplit : ∀ k : Fin 24,
                (if k ∈ suppVec cx then (if k ∈ TD then (-2 : ℤ) else 2)
                 else if k = i4 then (if s then 4 else -4) else 0) =
                (if k ∈ suppVec cx then (if k ∈ TD then (-2 : ℤ) else 2) else 0) +
                (if k = i4 then (if s then 4 else -4) else 0) := fun k => by
              by_cases hk : k ∈ suppVec cx
              · simp [hk, show k ≠ i4 from fun h => hi4_not (h ▸ hk)]
              · simp [hk]
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              sum_pm_const 2 hTD, hDcard, Finset.sum_ite_eq', if_pos (Finset.mem_univ i4)]; ring
          rw [hsum_val] at hsum; cases s <;> omega
        exact ⟨cx, hc12, i4, hi4_not, s, TD, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTD, hTDpar⟩, funext hx_form⟩
      · -- `wt cx = 16`
        right; right; right; right; right; left
        have hc16 : cx ∈ golay16Set := ⟨hcode, hwt⟩
        have hHcard : (suppVec cx).card = 16 := by rw [card_suppVec, hwt]
        have hS6_0 : S6.card = 0 := by omega
        have hS4_0 : S4.card = 0 := by omega
        have hS8_0 : S8_set.card = 0 := by omega
        let TH := (suppVec cx).filter fun k => x k = -2
        have hTH : TH ⊆ suppVec cx := Finset.filter_subset _ _
        have hx_form : ∀ k : Fin 24, x k =
            if k ∈ suppVec cx then (if k ∈ TH then (-2 : ℤ) else 2) else 0 := by
          intro k
          by_cases hk : k ∈ suppVec cx
          · have hsq4 : (x k) ^ 2 = 4 := by
              rcases hvals_in k hk with h | h
              · exact h
              · exfalso
                have : k ∈ S6 := Finset.mem_filter.2 ⟨hk, h⟩
                rw [Finset.card_eq_zero.1 hS6_0] at this; exact Finset.notMem_empty k this
            have hpm : x k = 2 ∨ x k = -2 := by
              have : (x k - 2) * (x k + 2) = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> omega
            rcases hpm with h | h <;> simp [TH, hk, h]
          · have hx0 : x k = 0 := by
              rcases hvals_out k hk with h | h | h
              · nlinarith
              · exfalso
                have : k ∈ S4 := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                rw [Finset.card_eq_zero.1 hS4_0] at this; exact Finset.notMem_empty k this
              · exfalso
                have : k ∈ S8_set := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩, h⟩
                rw [Finset.card_eq_zero.1 hS8_0] at this; exact Finset.notMem_empty k this
            simp [hk, hx0]
        have hTHpar : TH.card % 2 = 0 := by
          have hsum_val : ∑ k : Fin 24, x k = 32 - 4 * (TH.card : ℤ) := by
            rw [Finset.sum_congr rfl fun k _ => hx_form k, Finset.sum_ite_mem, Finset.univ_inter,
              sum_pm_const 2 hTH, hHcard]; ring
          rw [hsum_val] at hsum; omega
        exact ⟨cx, hc16, TH, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTH, hTHpar⟩, funext hx_form⟩
      · omega
    · -- Odd case (`S_odd`)
      right; right; right; right; right; right
      let cx : Fin 24 → ZMod 2 := fun k => (((x k - 1) / 2 : ℤ) : ZMod 2)
      let y := signFlipInt cx x
      have hy_norm : ∑ k : Fin 24, (y k) ^ 2 = 64 := by rw [signFlipInt_norm_sq, hnorm]
      have hy_mod4 : ∀ k : Fin 24, y k % 4 = 1 := by
        intro k; have hpk := hpar k
        rcases zmod2_cases (cx k) with h0 | h1
        · have h1' : (((x k - 1) / 2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := h0
          rw [zmod2_intCast_eq_iff] at h1'; simp only [y, signFlipInt, h0, zero_ne_one, ↓reduceIte]; omega
        · have h1' : (((x k - 1) / 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := h1
          rw [zmod2_intCast_eq_iff] at h1'; simp only [y, signFlipInt, h1, ↓reduceIte]; omega
      have hy_vals : ∀ k : Fin 24, y k = 1 ∨ y k = -3 ∨ y k = 5 := by
        intro k
        have hk4 := hy_mod4 k
        have hge23 : (23 : ℤ) ≤ ∑ j ∈ Finset.univ.erase k, (y j) ^ 2 := by
          calc (23 : ℤ) = ∑ _j ∈ Finset.univ.erase k, (1 : ℤ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin]; norm_num
            _ ≤ ∑ j ∈ Finset.univ.erase k, (y j) ^ 2 := by
                apply Finset.sum_le_sum; intro j _
                have hj := hy_mod4 j
                have : y j ≤ -1 ∨ 1 ≤ y j := by omega
                rcases this with h | h <;> nlinarith
        have hle41 : (y k) ^ 2 ≤ 41 := by
          have := Finset.add_sum_erase Finset.univ (fun j : Fin 24 => (y j) ^ 2) (Finset.mem_univ k)
          linarith
        have hb1 : -6 ≤ y k := by nlinarith
        have hb2 : y k ≤ 6 := by nlinarith
        omega
      let S5 := Finset.univ.filter fun k : Fin 24 => y k = 5
      let S3 := Finset.univ.filter fun k : Fin 24 => y k = -3
      have hcnt : 3 * S5.card + S3.card = 5 := by
        have h1 : ∀ k : Fin 24, (y k) ^ 2 = 1 + (if y k = 5 then (24 : ℤ) else 0) + (if y k = -3 then 8 else 0) := fun k => by
          rcases hy_vals k with h | h | h <;> simp [h]
        have hsum_y : ∑ k : Fin 24, (y k) ^ 2 = 24 + 24 * (S5.card : ℤ) + 8 * (S3.card : ℤ) := by
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
          simp only [nsmul_eq_mul]; change 24 * 1 + (S5.card : ℤ) * 24 + (S3.card : ℤ) * 8 = _; ring
        omega
      have hy_mem : y ∈ Y_532 ∪ Y_35 := by
        have hcases : (S5.card = 1 ∧ S3.card = 2) ∨ (S5.card = 0 ∧ S3.card = 5) := by omega
        rcases hcases with ⟨h5, h3⟩ | ⟨h5, h3⟩
        · left
          rcases Finset.card_eq_one.1 h5 with ⟨i5, hi5⟩
          have hi5_mem : i5 ∈ S5 := hi5.symm ▸ Finset.mem_singleton_self i5
          have hyi5 : y i5 = 5 := (Finset.mem_filter.1 hi5_mem).2
          have hS3sub : S3 ⊆ Finset.univ.erase i5 := fun k hk =>
            Finset.mem_erase.2 ⟨fun h => by have := (Finset.mem_filter.1 hk).2; subst h; omega, Finset.mem_univ k⟩
          refine ⟨i5, S3, hS3sub, h3, ?_⟩
          funext k
          by_cases hki : k = i5
          · subst hki; simp [hyi5]
          · rcases hy_vals k with h1 | h3' | h5'
            · have hnot3 : k ∉ S3 := fun h => by have := (Finset.mem_filter.1 h).2; omega
              simp [hki, hnot3, h1]
            · have hk3 : k ∈ S3 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h3'⟩
              simp [hki, hk3, h3']
            · exfalso
              have : k ∈ S5 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5'⟩
              rw [hi5] at this; exact hki (Finset.mem_singleton.1 this)
        · right
          refine ⟨S3, h3, ?_⟩
          funext k
          rcases hy_vals k with h1 | h3' | h5'
          · have hnot3 : k ∉ S3 := fun h => by have := (Finset.mem_filter.1 h).2; omega
            simp [hnot3, h1]
          · have hk3 : k ∈ S3 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h3'⟩
            simp [hk3, h3']
          · exfalso
            have : k ∈ S5 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5'⟩
            rw [Finset.card_eq_zero.1 h5] at this; exact Finset.notMem_empty k this
      refine ⟨cx, hcode, y, hy_mem, ?_⟩
      funext k; simp only [y, signFlipInt]; split_ifs <;> ring

private lemma norm64Set_eq_image :
    norm64Set = ofIntVec '' norm64Int := by
  ext v
  simp only [norm64Set, Set.mem_setOf_eq, Set.mem_image, mem_norm64Int_iff]
  constructor
  · rintro ⟨hv, hnorm⟩
    rcases (mem_leechLattice_iff v).1 hv with ⟨x, rfl, hx⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hreal : ((∑ k : Fin 24, (x k) ^ 2 : ℤ) : ℝ) = (64 : ℝ) := by
      rw [← ofIntVec_norm_sq]; exact hnorm
    exact Int.cast_injective (by exact_mod_cast hreal)
  · rintro ⟨x, ⟨hx, hnorm⟩, rfl⟩
    refine ⟨ofIntVec_mem_leechLattice.2 hx, ?_⟩
    rw [ofIntVec_norm_sq, hnorm]; norm_num

private lemma norm64Set_finite : norm64Set.Finite := by
  rw [norm64Set_eq_image]; exact norm64Int_finite.image _

private lemma norm64Set_ncard : norm64Set.ncard = 398034000 := by
  rw [norm64Set_eq_image, Set.ncard_image_of_injective _ ofIntVec_injective, norm64Int_ncard]

private lemma frameOrbit_finite : frameOrbit.Finite := by
  have hsub : frameOrbit ⊆ norm64Set.powerset := by
    rintro F ⟨g, hg, rfl⟩ v ⟨u, hu, rfl⟩
    have hu64 := F0_subset_norm64Set hu
    refine ⟨?_, by rw [g.norm_map]; exact hu64.2⟩
    rw [← hg]; exact ⟨u, hu64.1, rfl⟩
  exact norm64Set_finite.powerset.subset hsub

private lemma frameOrbit_ncard : frameOrbit.ncard = 8292375 := by
  classical
  let Fset := frameOrbit_finite.toFinset
  have hF_fin : ∀ F ∈ frameOrbit, F.Finite := by
    rintro F ⟨g, _, rfl⟩; exact F0_finite.image _
  have hF_card : ∀ F ∈ frameOrbit, F.ncard = 48 := by
    rintro F ⟨g, _, rfl⟩; rw [Set.ncard_image_of_injective _ g.injective, F0_ncard]
  have hbi : norm64Set =
      (Fset.biUnion fun F => if hF : F ∈ frameOrbit then (hF_fin F hF).toFinset else ∅ : Finset Space) := by
    rw [← biUnion_frameOrbit_eq_norm64Set]
    ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Fset, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨F, hF, hvF⟩
      refine ⟨F, hF, ?_⟩; rw [dif_pos hF]; exact (Set.Finite.mem_toFinset _).2 hvF
    · rintro ⟨F, hF, hvF⟩
      rw [dif_pos hF] at hvF; exact ⟨F, hF, (Set.Finite.mem_toFinset _).1 hvF⟩
  have hdisj : (Fset : Set (Set Space)).PairwiseDisjoint
      (fun F => if hF : F ∈ frameOrbit then (hF_fin F hF).toFinset else ∅) := by
    intro F₁ hF₁ F₂ hF₂ hne
    have h1 : F₁ ∈ frameOrbit := (Set.Finite.mem_toFinset _).1 hF₁
    have h2 : F₂ ∈ frameOrbit := (Set.Finite.mem_toFinset _).1 hF₂
    change Disjoint _ _
    dsimp only
    rw [dif_pos h1, dif_pos h2, Finset.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.1 (frameOrbit_pairwiseDisjoint h1 h2 hne)
      ((Set.Finite.mem_toFinset _).1 hv1) ((Set.Finite.mem_toFinset _).1 hv2)
  have hcard_eq : norm64Set.ncard = frameOrbit.ncard * 48 := by
    rw [hbi, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    have hterm : ∀ F ∈ Fset, (if hF : F ∈ frameOrbit then (hF_fin F hF).toFinset else ∅).card = 48 := by
      intro F hF
      have hFm : F ∈ frameOrbit := (Set.Finite.mem_toFinset _).1 hF
      rw [dif_pos hFm, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hF_card F hFm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [norm64Set_ncard] at hcard_eq
  omega

/-! ### Section 6: Final Theorem -/

theorem main_proof : compound.ncard = 16982784000 := by
  rw [compound_ncard_eq_frameOrbit_mul frameOrbit_finite, frameOrbit_ncard]

end MO400854

theorem OMA.solution : type_of% @OMA.S_mo_400854.main := MO400854.main_proof
