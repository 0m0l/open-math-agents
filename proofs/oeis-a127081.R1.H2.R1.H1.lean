import OMAReductions.R_oeis_a127081_R1_H2_R1

/-!
One-sided kissing in dimension 24, following the Leech construction described
in section 4 of Musin, The one-sided kissing number in four dimensions.

The definitions and the proofs up to the minimum-norm bound are adapted
from statements/mo-400854.lean and proofs/mo-400854.lean in this repository
(commit ebe0aa3322911901b30d0ca83c686577aca54f5e). The subsequent argument constructs
the three families, counts their incidences with signed coordinate half-spaces,
and selects a common half-space by averaging.
-/

namespace OMA.LeechHalf

/-- Quadratic residues modulo `11` together with `0`. -/
def isQR0 (k : ℕ) : Bool :=
  k == 0 || k == 1 || k == 3 || k == 4 || k == 5 || k == 9

/-- The `12 × 12` bordered quadratic-residue parity block of the extended binary Golay code. -/
def golayB : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then 0 else 1
    else if j.val = 0 then
      1
    else if isQR0 ((j.val + 11 - i.val) % 11) then
      1
    else
      0

/-- Standard `[I_12 | B]` generator matrix of the `[24, 12, 8]` extended binary Golay code. -/
def golayGenerator : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  fun i j =>
    if h : j.val < 12 then
      if i.val = j.val then 1 else 0
    else
      golayB i ⟨j.val - 12, by omega⟩

/-- The `[24, 12, 8]` extended binary Golay code `C_24 ⊆ (ZMod 2)^24`. -/
def golayCode : Set (Fin 24 → ZMod 2) :=
  { c | ∃ u : Fin 12 → ZMod 2, c = fun j => ∑ i : Fin 12, u i * golayGenerator i j }

/-- Membership in the Leech lattice `Λ_24` in standard `√8`-scaled integer coordinates. -/
def InLeechInt (x : Fin 24 → ℤ) : Prop :=
  ∃ m : ℤ, (m = 0 ∨ m = 1) ∧
    (∀ i : Fin 24, x i % 2 = m) ∧
    (fun i : Fin 24 => (((x i - m) / 2 : ℤ) : ZMod 2)) ∈ golayCode ∧
    (∑ i : Fin 24, x i) % 8 = 4 * m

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

lemma golayRowMask_bit_val :
    ∀ i : Fin 12, ∀ j : Fin 24,
      (if (golayRowMask i >>> j.val) &&& 1 = 1 then (1 : ℕ) else 0) = (golayGenerator i j).val := by
  decide +kernel

lemma golayRowMask_bit (i : Fin 12) (j : Fin 24) :
    maskToVec (golayRowMask i) j = golayGenerator i j := by
  apply ZMod.val_injective
  have h := golayRowMask_bit_val i j
  simp only [maskToVec]
  by_cases h1 : (golayRowMask i >>> j.val) &&& 1 = 1
  · simp only [h1, ↓reduceIte] at h ⊢; exact h
  · simp only [h1, ↓reduceIte] at h ⊢; exact h

lemma golay_left_id :
    ∀ i : Fin 12, ∀ j : Fin 12,
      golayGenerator i ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
  decide +kernel

lemma golay_all_ones_enc : encodeMask 4095 = 0xffffff := by
  decide +kernel

def countWeightN (n w : ℕ) : ℕ :=
  (List.range n).foldl (fun acc u => if pop24 (encodeMask u) = w then acc + 1 else acc) 0

lemma countWeightN_values :
    countWeightN 4096 0 = 1 ∧ countWeightN 4096 8 = 759 ∧ countWeightN 4096 12 = 2576 ∧
    countWeightN 4096 16 = 759 ∧ countWeightN 4096 24 = 1 := by
  decide +kernel

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma maskToVec_xor (a b : ℕ) (j : Fin 24) :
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

lemma maskToVec_zero (j : Fin 24) : maskToVec 0 j = 0 := by
  simp [maskToVec]

lemma maskToVec_encodeMask (u : ℕ) (j : Fin 24) :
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

lemma testBit_eq_decide_mod (x n : ℕ) :
    x.testBit n = decide ((x >>> n) % 2 = 1) := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have : (x >>> n) % 2 = 0 ∨ (x >>> n) % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

lemma natToVec12_injOn :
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

lemma natToVec12_surjOn :
    ∀ u : Fin 12 → ZMod 2, ∃ k ∈ Finset.range 4096, natToVec12 k = u := by
  have himg : ((Finset.range 4096).image natToVec12) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn natToVec12_injOn, Finset.card_range]
    simp
  intro u
  have : u ∈ (Finset.range 4096).image natToVec12 := by rw [himg]; exact Finset.mem_univ u
  exact Finset.mem_image.1 this

lemma golayEncode_injective : Function.Injective golayEncode := by
  intro u v h
  funext i
  have h1 := congr_fun h ⟨i.val, by omega⟩
  simp only [golayEncode, golay_left_id] at h1
  simpa using h1

lemma pop24_eq_wt (x : ℕ) : pop24 x = wt (maskToVec x) := by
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

lemma list_range_filter_length (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter (fun u => decide (p u))).length = ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : p k
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

lemma countWeightN_eq_card (n w : ℕ) :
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

lemma golayCode_iff (c : Fin 24 → ZMod 2) :
    c ∈ golayCode ↔ ∃ u : Fin 12 → ZMod 2, golayEncode u = c := by
  change (∃ u, c = golayEncode u) ↔ ∃ u, golayEncode u = c
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩

lemma golayCode_zero : (0 : Fin 24 → ZMod 2) ∈ golayCode := by
  rw [golayCode_iff]; exact ⟨0, by funext j; simp [golayEncode]⟩

lemma golayCode_add {c₁ c₂ : Fin 24 → ZMod 2}
    (h₁ : c₁ ∈ golayCode) (h₂ : c₂ ∈ golayCode) : c₁ + c₂ ∈ golayCode := by
  rw [golayCode_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨u₁, rfl⟩; rcases h₂ with ⟨u₂, rfl⟩
  refine ⟨u₁ + u₂, ?_⟩
  funext j; simp [golayEncode, add_mul, Finset.sum_add_distrib]

lemma golayCode_one : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ golayCode := by
  rw [golayCode_iff]
  refine ⟨natToVec12 4095, ?_⟩
  funext j
  rw [← maskToVec_encodeMask, golay_all_ones_enc]
  revert j; decide +kernel

/-- Finset of all 4096 Golay codewords. -/
def golayFinset : Finset (Fin 24 → ZMod 2) :=
  (Finset.range 4096).image (fun u => golayEncode (natToVec12 u))

lemma mem_golayFinset {c : Fin 24 → ZMod 2} : c ∈ golayFinset ↔ c ∈ golayCode := by
  simp only [golayFinset, Finset.mem_image, golayCode_iff]
  constructor
  · rintro ⟨u, _, rfl⟩; exact ⟨natToVec12 u, rfl⟩
  · rintro ⟨u, rfl⟩
    rcases natToVec12_surjOn u with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

lemma golayEncode_natToVec12_injOn :
    Set.InjOn (fun u => golayEncode (natToVec12 u)) (Finset.range 4096 : Set ℕ) := by
  intro a ha b hb h
  exact natToVec12_injOn ha hb (golayEncode_injective h)

lemma golayFinset_card : golayFinset.card = 4096 := by
  rw [golayFinset, Finset.card_image_of_injOn golayEncode_natToVec12_injOn, Finset.card_range]

lemma golayFinset_filter_wt_card (w : ℕ) :
    (golayFinset.filter fun c => wt c = w).card = countWeightN 4096 w := by
  rw [countWeightN_eq_card, golayFinset]
  rw [Finset.filter_image]
  exact Finset.card_image_of_injOn (golayEncode_natToVec12_injOn.mono (by
    intro x hx; exact (Finset.mem_filter.1 hx).1))

lemma golay_zero_card : (golayFinset.filter fun c => wt c = 0).card = 1 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.1

lemma golay_octad_card : (golayFinset.filter fun c => wt c = 8).card = 759 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.1

lemma golay_dodecad_card : (golayFinset.filter fun c => wt c = 12).card = 2576 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.2.1

lemma golay_hexad_card : (golayFinset.filter fun c => wt c = 16).card = 759 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.2.2.1

lemma golay_full_card : (golayFinset.filter fun c => wt c = 24).card = 1 := by
  rw [golayFinset_filter_wt_card]; exact countWeightN_values.2.2.2.2

lemma golayCode_wt_mem {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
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

lemma golayCode_four_dvd_wt {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    4 ∣ wt c := by
  rcases golayCode_wt_mem hc with h | h | h | h | h <;> rw [h] <;> decide

lemma golayCode_min_wt {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) (hne : c ≠ 0) :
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

lemma zmod2_intCast_eq_iff (a b : ℤ) :
    ((a : ZMod 2) = (b : ZMod 2)) ↔ a % 2 = b % 2 := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  omega

lemma inLeechInt_zero : InLeechInt 0 := by
  refine ⟨0, Or.inl rfl, fun _ => by simp, ?_, by simp⟩
  have : (fun i : Fin 24 => ((((0 : Fin 24 → ℤ) i - 0) / 2 : ℤ) : ZMod 2)) = 0 := by funext i; simp
  rw [this]; exact golayCode_zero

lemma inLeechInt_neg {x : Fin 24 → ℤ} (hx : InLeechInt x) : InLeechInt (-x) := by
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

lemma inLeechInt_add {x y : Fin 24 → ℤ} (hx : InLeechInt x) (hy : InLeechInt y) :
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

def leechIntSubgroup : AddSubgroup (Fin 24 → ℤ) where
  carrier := { x | InLeechInt x }
  zero_mem' := inLeechInt_zero
  add_mem' := inLeechInt_add
  neg_mem' := inLeechInt_neg

lemma inLeechInt_sub {x y : Fin 24 → ℤ} (hx : InLeechInt x) (hy : InLeechInt y) :
    InLeechInt (x - y) :=
  leechIntSubgroup.sub_mem hx hy

/-- Minimum nonzero squared norm in the Leech lattice is at least `32`. -/
lemma inLeechInt_min_norm {x : Fin 24 → ℤ} (hx : InLeechInt x) (hne : x ≠ 0) :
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
          Finset.sum_const]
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

/-! ### The supports and signs of the two even families -/
open Finset

abbrev I := Fin 24
abbrev V := I → ℤ
abbrev Word := I → ZMod 2

def Profile (x : V) (n : ℕ) (u v : ℤ) : Prop :=
  ∃ S : Finset I, #S = n ∧ ∀ i, (x i)^2 = if i ∈ S then u else v

def supp (c : Word) : Finset I := univ.filter fun i => c i ≠ 0

lemma supp_inj : Function.Injective supp := by
  intro c d h
  funext i
  have he : c i ≠ 0 ↔ d i ≠ 0 := by
    simpa [supp] using (show i ∈ supp c ↔ i ∈ supp d from h ▸ Iff.rfl)
  rcases zmod2_cases (c i) with h₁ | h₁ <;> rcases zmod2_cases (d i) with h₂ | h₂ <;>
    simp_all

def pairs : Finset (Finset I) := powersetCard 2 univ
def octads : Finset (Finset I) := (golayFinset.filter (fun c => wt c = 8)).image supp

lemma pairs_size : #pairs = 276 := by
  rw [pairs, card_powersetCard, card_univ, Fintype.card_fin]; decide
lemma octads_size : #octads = 759 := by
  rw [octads, card_image_of_injective _ supp_inj, golay_octad_card]

def signs (s : Finset I) := s.powerset.filter fun t => #s = 2 ∨ #t % 2 = 0

lemma signs_two {s : Finset I} (h : #s = 2) : #(signs s) = 4 := by
  simp [signs, h, card_powerset]

lemma signs_eight {s : Finset I} (h : #s = 8) : #(signs s) = 128 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #s by omega)
  have he : #((s.erase p).powerset) = 128 := by
    rw [card_powerset, card_erase_of_mem hp, h]; decide
  rw [← he]
  refine card_bij' (fun t _ => t.erase p)
    (fun u _ => if #u % 2 = 0 then u else insert p u) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_powerset.mpr (erase_subset_erase p (mem_powerset.mp (mem_filter.mp ht).1))
  · intro u hu
    have hs := mem_powerset.mp hu
    have hn : p ∉ u := fun hmem => notMem_erase p s (hs hmem)
    have hsub := hs.trans (erase_subset p s)
    by_cases hz : #u % 2 = 0
    · simp [signs, hz, hsub]
    · simp only [signs, hz, if_false, mem_filter, mem_powerset, card_insert_of_notMem hn]
      exact ⟨insert_subset hp hsub, Or.inr (by omega)⟩
  · intro t ht
    have hpar := (mem_filter.mp ht).2
    by_cases hpt : p ∈ t
    · have hsize := card_erase_of_mem hpt
      have hpos := card_pos.mpr (show t.Nonempty from ⟨p, hpt⟩)
      rw [if_neg (by omega : #(t.erase p) % 2 ≠ 0), insert_erase hpt]
    · rw [erase_eq_of_notMem hpt, if_pos (by omega : #t % 2 = 0)]
  · intro u hu
    have hn : p ∉ u := fun hmem => notMem_erase p s (mem_powerset.mp hu hmem)
    split <;> simp [hn]

def signed (m : ℤ) (s t : Finset I) : V :=
  fun i => (if i ∈ s then m else 0) - (if i ∈ t then 2*m else 0)

def variants (m : ℤ) (s : Finset I) := (signs s).image (signed m s)
def sparse (m : ℤ) (ss : Finset (Finset I)) := ss.biUnion (variants m)

lemma sq_signed {s t : Finset I} (ht : t ∈ signs s) (m : ℤ) (i : I) :
    (signed m s t i)^2 = if i ∈ s then m^2 else 0 := by
  have hsub := mem_powerset.mp (mem_filter.mp ht).1
  by_cases h : i ∈ t
  · simp [signed, h, hsub h]; ring
  · by_cases hi : i ∈ s <;> simp [signed, h, hi]

lemma sparse_size {m : ℤ} (hm : 0 < m) (ss : Finset (Finset I)) (k : ℕ)
    (hc : ∀ s ∈ ss, #(signs s) = k) : #(sparse m ss) = #ss * k := by
  unfold sparse
  have hd : (↑ss : Set (Finset I)).PairwiseDisjoint (variants m) := by
    intro s _ t _ hne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, eq⟩ := mem_image.mp hy
    apply hne
    ext i
    have he := congrArg (fun z : V => (z i)^2) eq
    rw [sq_signed hv, sq_signed hu] at he
    have hne' := pow_ne_zero 2 hm.ne'
    split at he <;> split at he <;> simp_all
  rw [card_biUnion hd]
  apply sum_const_nat
  intro s hs
  rw [variants, ← hc s hs, card_image_iff]
  intro t _ u _ he
  ext i
  have hi := congrFun he i
  simp only [signed] at hi
  split_ifs at hi <;> first | tauto | omega

lemma sum_signed (m : ℤ) (s t : Finset I) :
    ∑ i, signed m s t i = (#s : ℤ)*m - (#t : ℤ)*(2*m) := by
  simp [signed, sum_sub_distrib]

/-! ### The 1,104 vectors of type 4² and 97,152 of type 2⁸ -/

abbrev A : Finset V := sparse 4 pairs
abbrev B : Finset V := sparse 2 octads

lemma pair_good {s : Finset I} (hs : s ∈ pairs) : #s = 2 := (mem_powersetCard.mp hs).2
lemma oct_good {s : Finset I} (hs : s ∈ octads) :
    #s = 8 ∧ ∃ c ∈ golayCode, s = supp c := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
  obtain ⟨h,h'⟩ := mem_filter.mp hc
  exact ⟨h',c,mem_golayFinset.mp h,rfl⟩

lemma sizeA : #A = 1104 := by
  rw [A, sparse_size (by decide : (0 : ℤ) < 4) pairs 4
    (fun _ hs => signs_two (pair_good hs)), pairs_size]
lemma sizeB : #B = 97152 := by
  rw [B, sparse_size (by decide : (0 : ℤ) < 2) octads 128
    (fun _ hs => signs_eight (oct_good hs).1), octads_size]

lemma goodA_aux (ss : Finset (Finset I)) (hsc : ∀ s ∈ ss, #s = 2)
    (x : V) (hx : x ∈ sparse 4 ss) : InLeechInt x ∧ Profile x 2 16 0 := by
  rw [sparse, mem_biUnion] at hx
  obtain ⟨s,hs,h⟩ := hx
  rw [variants, mem_image] at h
  obtain ⟨t,ht,rfl⟩ := h
  have hc := hsc s hs
  refine ⟨⟨0,Or.inl rfl,?_,?_,?_⟩,s,hc,fun i => sq_signed ht 4 i⟩
  · intro i
    unfold signed
    split_ifs <;> decide
  · convert golayCode_zero using 1
    funext i
    simp only [signed, Pi.zero_apply]
    split_ifs <;> decide
  · rw [sum_signed,hc]; omega

lemma goodB_aux (ss : Finset (Finset I))
    (hsc : ∀ s ∈ ss, #s = 8 ∧ ∃ c ∈ golayCode, s = supp c)
    (x : V) (hx : x ∈ sparse 2 ss) : InLeechInt x ∧ Profile x 8 4 0 := by
  rw [sparse, mem_biUnion] at hx
  obtain ⟨s,hs,h⟩ := hx
  rw [variants, mem_image] at h
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨hc,c,hc',rfl⟩ := hsc s hs
  refine ⟨⟨0,Or.inl rfl,?_,?_,?_⟩,supp c,hc,fun i => sq_signed ht 2 i⟩
  · intro i
    unfold signed
    split_ifs <;> decide
  · convert hc' using 1
    funext i
    rcases zmod2_cases (c i) with e | e <;> simp [signed, supp, e] <;> split <;> decide
  · have hpar := (mem_filter.mp ht).2
    rw [sum_signed, hc]; omega

lemma goodA : ∀ x ∈ A, InLeechInt x ∧ Profile x 2 16 0 :=
  goodA_aux pairs (fun _ hs => pair_good hs)
lemma goodB : ∀ x ∈ B, InLeechInt x ∧ Profile x 8 4 0 :=
  goodB_aux octads (fun _ hs => oct_good hs)

/-! ### The 98,304 odd vectors from a distinguished position and a codeword -/

def oddVec (p : I) (c : Word) : V :=
  fun i => (1 - (if i ∈ supp c then 2 else 0)) +
    (if i = p then (if p ∈ supp c then 4 else -4) else 0)

def oddShell := ((univ : Finset I) ×ˢ golayFinset).image (fun t => oddVec t.1 t.2)

lemma odd_sq (p : I) (c : Word) (i : I) :
    oddVec p c i ^ 2 = if i = p then 9 else 1 := by
  by_cases h : i = p
  · subst i; by_cases e : p ∈ supp c <;> norm_num [oddVec, e]
  · by_cases e : i ∈ supp c <;> norm_num [oddVec, h, e]

lemma odd_res (p : I) (c : Word) :
    (fun i => (((oddVec p c i - 1) / 2 : ℤ) : ZMod 2)) = c := by
  funext i
  by_cases h : i = p
  · subst i; rcases zmod2_cases (c p) with e | e <;> simp [oddVec,supp,e]; decide
  · rcases zmod2_cases (c i) with e | e <;> simp [oddVec,h,supp,e]

lemma odd_leech (p : I) (c : Word) (hc : c ∈ golayCode) : InLeechInt (oddVec p c) := by
  refine ⟨1, Or.inr rfl, ?_, ?_, ?_⟩
  · intro i
    unfold oddVec
    split_ifs <;> norm_num
  · rwa [odd_res]
  · have hh : (∑ i, oddVec p c i) =
        24 - (#(supp c) : ℤ)*2 + (if p ∈ supp c then 4 else -4) := by
      simp [oddVec, sum_add_distrib, sum_sub_distrib, I]
    obtain ⟨k,hk⟩ := golayCode_four_dvd_wt hc
    change #(supp c) = 4*k at hk
    rw [hh, hk]
    split <;> omega

lemma odd_size : #oddShell = 98304 := by
  unfold oddShell
  rw [card_image_of_injective, card_product, card_univ, golayFinset_card, Fintype.card_fin]
  rintro ⟨p,c⟩ ⟨q,d⟩ he
  change oddVec p c = oddVec q d at he
  have hh := odd_sq p c p
  rw [he, odd_sq] at hh
  have hpq : p = q := by by_contra hn; simp [hn] at hh
  have hc := odd_res p c
  rw [he, odd_res] at hc
  exact Prod.ext hpq hc.symm

lemma odd_good (x : V) (hx : x ∈ oddShell) : InLeechInt x ∧ Profile x 1 9 1 := by
  obtain ⟨⟨p,c⟩, h, rfl⟩ := mem_image.mp hx
  refine ⟨odd_leech p c (mem_golayFinset.mp (mem_product.mp h).2), {p}, by simp, ?_⟩
  intro i
  simpa only [mem_singleton] using odd_sq p c i

/-! ### Count the ordered signed coordinate half-spaces containing a vector -/

def pos (a : ℤ) : ℕ := if 0 ≤ a then 1 else 0
def four (a b : ℤ) : ℕ :=
  pos (a+b) + pos (a + -b) + pos (-a + b) + pos (-a + -b)

lemma four_count (a b : ℤ) :
    four a b = 2 + (if a^2 = b^2 then 1 else 0) + (if a = 0 ∧ b = 0 then 1 else 0) := by
  simp only [four, pos, sq_eq_sq_iff_eq_or_eq_neg]
  split_ifs <;> omega

def votes (x : V) (i j : I) := if i = j then 0 else four (x i) (x j)
def score (x : V) := ∑ i, ∑ j, votes x i j

lemma counted {x : V} {n : ℕ} {u v : ℤ} (h : Profile x n u v)
    (hu : u ≠ 0) (hne : u ≠ v) :
    score x + (48 + n + (if v = 0 then 2 else 1)*(24-n)) =
      1152 + n*n + (if v = 0 then 2 else 1)*(24-n)*(24-n) := by
  obtain ⟨S,hs,hx⟩ := h
  let f : I → ℕ := fun i => if i ∈ S then 1 else 0
  let g : I → ℕ := fun i => if i ∈ Sᶜ then 1 else 0
  let k : ℕ := if v = 0 then 2 else 1
  have hf : ∑ i, f i = n := by simp [f, hs]
  have hg : ∑ i, g i = 24-n := by
    unfold g
    rw [← card_filter, filter_mem_eq_inter, univ_inter, card_compl, hs, Fintype.card_fin]
  have base (i j : I) :
      four (x i) (x j) = 2 + f i * f j + k * g i * g j := by
    have hz (t : I) : x t = 0 ↔ (if t ∈ S then u else v) = 0 := by
      rw [← hx]; simp
    simp only [four_count, hx, hz]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hv : v = 0 <;>
      simp [f,g,k,hi,hj,hu,Ne.symm hu,hne,Ne.symm hne,hv]
  have pair (i j : I) :
      votes x i j + (if i = j then (2 + f i + k*g i) else 0) =
        2 + f i * f j + k * g i * g j := by
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [votes, f, g, hi]
    · simp [votes,h,base]
  have big := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ =>
    sum_congr (s₁ := (univ : Finset I)) rfl (fun j _ => pair i j))
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul,
    hf, hg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at big
  simpa only [score, I, k, Nat.reduceMul] using big

/-! ### Combine the families by their distinct incidence counts -/

lemma norm_profile {x : V} {n : ℕ} {u v : ℤ} (h : Profile x n u v) :
    (∑ i, (x i)^2) = n*u + ((24 - n : ℕ) : ℤ)*v := by
  obtain ⟨S,hs,h⟩ := h
  have hc : (univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
  simp_rw [h]
  rw [sum_ite, filter_mem_eq_inter, univ_inter, hc, sum_const, sum_const,
    card_compl, hs, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]

def Full : Prop := ∃ S : Finset V, (∑ x ∈ S, score x) = 319839840 ∧
  ∀ x ∈ S, InLeechInt x ∧ ∑ i, (x i)^2 = 32

lemma combine (a b c : Finset V)
    (ca : #a = 1104) (cb : #b = 97152) (cc : #c = 98304)
    (ga : ∀ x ∈ a, InLeechInt x ∧ Profile x 2 16 0)
    (gb : ∀ x ∈ b, InLeechInt x ∧ Profile x 8 4 0)
    (gc : ∀ x ∈ c, InLeechInt x ∧ Profile x 1 9 1) : Full := by
  refine ⟨(a ∪ b) ∪ c, ?_, ?_⟩
  · have scoreA (x : V) (hx : x ∈ a) : score x = 2030 := by
      have h := counted (ga x hx).2 (by decide) (by decide)
      norm_num at h
      omega
    have scoreB (x : V) (hx : x ∈ b) : score x = 1640 := by
      have h := counted (gb x hx).2 (by decide) (by decide)
      norm_num at h
      omega
    have scoreC (x : V) (hx : x ∈ c) : score x = 1610 := by
      have h := counted (gc x hx).2 (by decide) (by decide)
      norm_num at h
      omega
    have h₁ : Disjoint a b := by
      refine disjoint_left.mpr ?_
      intro x ha hb
      have h := scoreA x ha
      have h' := scoreB x hb
      omega
    have h₂ : Disjoint (a ∪ b) c := by
      refine disjoint_left.mpr ?_
      intro x hab hc
      have h := scoreC x hc
      rcases mem_union.mp hab with h' | h'
      · have := scoreA x h'; omega
      · have := scoreB x h'; omega
    rw [sum_union h₂, sum_union h₁, sum_const_nat scoreA, sum_const_nat scoreB,
      sum_const_nat scoreC, ca, cb, cc]
  · intro x h
    rw [mem_union,mem_union] at h
    rcases h with (ha | hb) | hc
    · have g := ga x ha
      exact ⟨g.1, by rw [norm_profile g.2]; norm_num⟩
    · have g := gb x hb
      exact ⟨g.1, by rw [norm_profile g.2]; norm_num⟩
    · have g := gc x hc
      exact ⟨g.1, by rw [norm_profile g.2]; norm_num⟩

lemma all_shell : Full := combine A B oddShell sizeA sizeB odd_size goodA goodB odd_good

/-! ### An average of 144,855 over the 2,208 choices, counting repetitions -/
def flip (b : Bool) (x : ℤ) := if b then -x else x

def cut (S : Finset V) (i j : I) (a b : Bool) :=
  S.filter (fun x => 0 ≤ flip a (x i) + flip b (x j))

lemma large_cut (S : Finset V) (hs : ∑ x ∈ S, score x = 319839840) :
    ∃ i j : I, ∃ a b : Bool, i ≠ j ∧ 144855 ≤ #(cut S i j a b) := by
  by_contra! h
  have bound (i j : I) : ∑ x ∈ S, votes x i j ≤ if i = j then 0 else 579416 := by
    by_cases hij : i = j
    · simp [votes,hij]
    have h₁ := h i j false false hij
    have h₂ := h i j false true hij
    have h₃ := h i j true false hij
    have h₄ := h i j true true hij
    simp only [cut, flip, Bool.false_eq_true, if_false, if_true, card_filter] at h₁ h₂ h₃ h₄
    simp only [votes, hij, if_false, four, pos, sum_add_distrib]
    omega
  have row (i : I) : ∑ j : I, (if i = j then 0 else 579416 : ℕ) = 13326568 := by
    have eq : (univ.filter fun j => i ≠ j) = univ.erase i := by
      ext k; simp [ne_comm]
    simp only [sum_ite, sum_const_zero, zero_add]
    rw [eq, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    decide
  have total : ∑ x ∈ S, score x ≤ 319837632 := by
    calc
      _ = ∑ i : I, ∑ j : I, ∑ x ∈ S, votes x i j := by
        unfold score
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ i : I, ∑ j : I, (if i = j then 0 else 579416 : ℕ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
      _ = _ := by simp [row,I]
  omega

/-! ### Transport a large cut to the required half-space -/

lemma perm_two (i j : I) (h : i ≠ j) :
    ∃ e : Equiv.Perm I, e 0 = i ∧ e 1 = j := by
  let f := Equiv.swap (0 : I) i
  have h₀ : f 0 = i := Equiv.swap_apply_left _ _
  have hn : f.symm j ≠ 0 := by
    intro he
    apply h
    rw [← h₀, ← he, Equiv.apply_symm_apply]
  refine ⟨(Equiv.swap (1 : I) (f.symm j)).trans f, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hn), h₀]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

lemma produce (h : Full) : OMA.R_oeis_a127081_R1_H2_R1.H1 := by
  obtain ⟨S,hs,hgood⟩ := h
  obtain ⟨i,j,a,b,hij,hcard⟩ := large_cut S hs
  obtain ⟨p,hp,hq⟩ := perm_two i j hij
  let T := cut S i j a b
  have hle : Fintype.card (Fin 144855) ≤ Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let y (t : Fin 144855) : V := (e t).val
  have mem (t : Fin 144855) : y t ∈ S ∧ 0 ≤ flip a (y t i) + flip b (y t j) :=
    mem_filter.mp (e t).property
  let r (k : I) := if k = 0 then a else b
  refine ⟨fun t k => flip (r k) (y t (p k)), ?_, ?_⟩
  · intro t
    constructor
    · simpa only [r, hp, hq, if_true, if_false, one_ne_zero] using (mem t).2
    · calc
        _ = ∑ k : I, (y t (p k))^2 := by
          apply sum_congr rfl
          intro k _
          cases hr : r k <;> simp [flip]
        _ = ∑ k : I, (y t k)^2 := Equiv.sum_comp p (fun k => (y t k)^2)
        _ = 32 := (hgood (y t) (mem t).1).2
  · intro t u htu
    have hn : y t - y u ≠ 0 := by
      intro hz
      exact htu (e.injective (Subtype.ext (sub_eq_zero.mp hz)))
    have hd := inLeechInt_min_norm (inLeechInt_sub (hgood (y t) (mem t).1).1
      (hgood (y u) (mem u).1).1) hn
    calc
      32 ≤ ∑ k : I, ((y t - y u) k)^2 := hd
      _ = ∑ k : I, ((y t - y u) (p k))^2 := (Equiv.sum_comp p (fun k => ((y t - y u) k)^2)).symm
      _ = _ := by
        apply sum_congr rfl
        intro k _
        simp only [Pi.sub_apply]
        cases hr : r k <;> simp [flip]; ring

end OMA.LeechHalf

theorem OMA.solution : OMA.R_oeis_a127081_R1_H2_R1.H1 :=
  OMA.LeechHalf.produce OMA.LeechHalf.all_shell
