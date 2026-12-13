import OMAReductions.R_ScholzConjecture_scholz_conjecture_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `ScholzConjecture.scholz_conjecture.R3.H1`

Constructs an explicit finite set `S : Finset ℕ` closed under addition-chain steps:
1. Block-doubling spine `blockSpine e`: builds `M_j = 2^(2^j) - 1` for all `0 ≤ j ≤ e` with
   cardinality `≤ 2^e + e` via `2^j` doublings followed by adding `M_j`.
2. Bit-assembly extension: given any valid chain set `S` containing `2^s - 1` and `M_b = 2^(2^b) - 1`,
   appending `2^t * (2^s - 1)` for `1 ≤ t ≤ 2^b` and `2^(s + 2^b) - 1` adds at most `2^b + 1`
   elements while keeping the set closed under addition-chain steps.
3. Sorting `S` yields an `IsAdditionChain` for `2^n - 1` of length at most
   `n - 1 + Nat.log 2 n + (n.bits.count true - 1)`.
-/

namespace OMA.Whitepaper_ScholzR3H1

open ScholzConjecture

/-- A finite set `S ⊆ ℕ` is a valid addition-chain set for `m` if `1 ∈ S`, `m ∈ S`, all
elements lie in `[1, m]`, and every `x ∈ S \ {1}` is a sum `a + b` with `a, b ∈ S` (`a, b < x`). -/
private structure ChainSet (m : ℕ) where
  S : Finset ℕ
  hpos : ∀ x ∈ S, 0 < x
  hone : 1 ∈ S
  htop_mem : m ∈ S
  htop : ∀ x ∈ S, x ≤ m
  hstep : ∀ x ∈ S, x ≠ 1 → ∃ a ∈ S, ∃ b ∈ S, x = a + b

private lemma additionChainLength_le_of_chainSet {m : ℕ} (C : ChainSet m) :
    additionChainLength m ≤ C.S.card - 1 := by
  let c := C.S.sort
  have memc : ∀ {x : ℕ}, x ∈ c ↔ x ∈ C.S := fun {x} => Finset.mem_sort _
  have hone' : 1 ∈ c := memc.mpr C.hone
  have hne : c ≠ [] := List.ne_nil_of_mem hone'
  have hp : c.Pairwise (· < ·) := (Finset.sortedLT_sort C.S).pairwise
  have hle : c.Pairwise (· ≤ ·) := hp.imp le_of_lt
  have hhead : c.head? = some 1 := by
    rw [List.head?_eq_some_head hne]
    congr 1
    exact le_antisymm (hle.rel_head hone') (C.hpos _ (memc.mp (List.head_mem hne)))
  have hlast : c.getLast? = some m := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    exact le_antisymm (C.htop _ (memc.mp (List.getLast_mem hne))) (hle.rel_getLast (memc.mpr C.htop_mem))
  have hlen : c.length = C.S.card := Finset.length_sort _
  have hpos_card : 1 ≤ C.S.card := Finset.one_le_card.mpr ⟨1, C.hone⟩
  refine additionChainLength_le c ⟨hhead, hp, ?_⟩ hlast (by omega)
  intro x hx hx1
  obtain ⟨a, ha, b, hb, rfl⟩ := C.hstep x (memc.mp hx) hx1
  exact ⟨a, memc.mpr ha, b, memc.mpr hb, rfl⟩

/-- Extend a `ChainSet (2 ^ s - 1)` containing `2 ^ k - 1` (`s ≥ 1`, `k ≥ 1`) to a
`ChainSet (2 ^ (s + k) - 1)` by adding `2^t * (2^s - 1)` (`1 ≤ t ≤ k`) and `2^(s + k) - 1`,
increasing cardinality by at most `k + 1`. -/
private def extendMersenne {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (C : ChainSet (2 ^ s - 1)) (hmk : 2 ^ k - 1 ∈ C.S) :
    { C' : ChainSet (2 ^ (s + k) - 1) // C.S ⊆ C'.S ∧ C'.S.card ≤ C.S.card + k + 1 } := by
  classical
  let doublings : Finset ℕ := (Finset.Icc 1 k).image (fun t => 2 ^ t * (2 ^ s - 1))
  let S' : Finset ℕ := insert (2 ^ (s + k) - 1) (C.S ∪ doublings)
  have h2s_ge : 1 ≤ 2 ^ s - 1 := by
    have : 2 ≤ 2 ^ s := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hs)
    omega
  have h2sk_ge : 2 ^ s - 1 ≤ 2 ^ (s + k) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right s k)) 1
  have h2sk_pos : 0 < 2 ^ (s + k) - 1 := lt_of_lt_of_le (by omega) h2sk_ge
  have htop_eq : 2 ^ (s + k) - 1 = 2 ^ k * (2 ^ s - 1) + (2 ^ k - 1) := by
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    zify [h1, h2, Nat.one_le_pow (s + k) 2 (by norm_num)]
    rw [pow_add]
    ring
  have hsub : C.S ⊆ S' := Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  refine ⟨{
    S := S'
    hpos := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h2sk_pos
      · rcases Finset.mem_union.mp hx1 with hxC | hxD
        · exact C.hpos x hxC
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxD
          exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    hone := hsub C.hone
    htop_mem := Finset.mem_insert_self _ _
    htop := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact le_rfl
      · rcases Finset.mem_union.mp hx1 with hxC | hxD
        · exact (C.htop x hxC).trans h2sk_ge
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxD
          have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
          have hpow : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) htk
          have hmul : 2 ^ t * (2 ^ s - 1) ≤ 2 ^ k * (2 ^ s - 1) := Nat.mul_le_mul_right _ hpow
          omega
    hstep := by
      intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · refine ⟨2 ^ k * (2 ^ s - 1), ?_, 2 ^ k - 1, hsub hmk, htop_eq⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, rfl⟩))
      · rcases Finset.mem_union.mp hx2 with hxC | hxD
        · obtain ⟨a, ha, b, hb, rfl⟩ := C.hstep x hxC hx1
          exact ⟨a, hsub ha, b, hsub hb, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxD
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
          have hprev_mem : 2 ^ (t - 1) * (2 ^ s - 1) ∈ S' := by
            by_cases hteq : t = 1
            · subst hteq; simp only [Nat.sub_self, pow_zero, one_mul]; exact hsub C.htop_mem
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩))
          refine ⟨2 ^ (t - 1) * (2 ^ s - 1), hprev_mem, 2 ^ (t - 1) * (2 ^ s - 1), hprev_mem, ?_⟩
          have ht_eq : t = (t - 1) + 1 := by omega
          conv_lhs => rw [ht_eq, pow_succ]
          ring
  }, hsub, ?_⟩
  have hcard_ins : S'.card ≤ (C.S ∪ doublings).card + 1 := Finset.card_insert_le _ _
  have hcard_un : (C.S ∪ doublings).card ≤ C.S.card + doublings.card := Finset.card_union_le _ _
  have hcard_d : doublings.card ≤ k := by
    refine (Finset.card_image_le).trans ?_
    rw [Nat.card_Icc]
    omega
  change S'.card ≤ C.S.card + k + 1
  omega

/-- Block-doubling spine for `2 ^ (2 ^ e) - 1`: contains every `2 ^ (2 ^ j) - 1` (`j ≤ e`)
with at most `2 ^ e + e` elements. -/
private lemma blockSpine (e : ℕ) :
    ∃ C : ChainSet (2 ^ (2 ^ e) - 1),
      (∀ j ≤ e, 2 ^ (2 ^ j) - 1 ∈ C.S) ∧ C.S.card ≤ 2 ^ e + e := by
  induction e with
  | zero =>
    refine ⟨{
      S := {1}
      hpos := by intro x hx; rw [Finset.mem_singleton.mp hx]; norm_num
      hone := Finset.mem_singleton_self 1
      htop_mem := by simp
      htop := by intro x hx; rw [Finset.mem_singleton.mp hx]; norm_num
      hstep := by intro x hx hx1; exact (hx1 (Finset.mem_singleton.mp hx)).elim
    }, ?_, by simp⟩
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp
  | succ e ih =>
    obtain ⟨C, hmem, hcard⟩ := ih
    have hpow_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
    obtain ⟨C', hsub, hcard'⟩ := extendMersenne hpow_pos hpow_pos C (hmem e le_rfl)
    have heq : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ]; ring
    have hex : ∃ D : ChainSet (2 ^ (2 ^ e + 2 ^ e) - 1),
        (∀ j ≤ e + 1, 2 ^ (2 ^ j) - 1 ∈ D.S) ∧ D.S.card ≤ 2 ^ (e + 1) + (e + 1) := by
      refine ⟨C', ?_, ?_⟩
      · intro j hj
        by_cases hje : j ≤ e
        · exact hsub (hmem j hje)
        · have hjeq : j = e + 1 := by omega
          subst hjeq
          rw [← heq]
          exact C'.htop_mem
      · rw [pow_succ]; omega
    rwa [heq] at hex

/-- Binary-block addition chain for ANY subset `B` of bit positions below `e` added to `2 ^ e`. -/
private lemma assembleBits (e : ℕ) (B : Finset ℕ) (hB : ∀ b ∈ B, b < e) :
    ∃ C : ChainSet (2 ^ (2 ^ e + ∑ b ∈ B, 2 ^ b) - 1),
      (∀ j ≤ e, 2 ^ (2 ^ j) - 1 ∈ C.S) ∧
      C.S.card ≤ (2 ^ e + ∑ b ∈ B, 2 ^ b) + e + B.card := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    obtain ⟨C, hmem, hcard⟩ := blockSpine e
    have hsum0 : 2 ^ e + ∑ b ∈ (∅ : Finset ℕ), 2 ^ b = 2 ^ e := by simp
    rw [hsum0]
    exact ⟨C, hmem, by simpa using hcard⟩
  | @insert a B ha ih =>
    have hB' : ∀ b ∈ B, b < e := fun b hb => hB b (Finset.mem_insert_of_mem hb)
    have ha_lt : a < e := hB a (Finset.mem_insert_self a B)
    obtain ⟨C, hmem, hcard⟩ := ih hB'
    have hs_pos : 1 ≤ 2 ^ e + ∑ b ∈ B, 2 ^ b := by
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
      omega
    have hk_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    obtain ⟨C', hsub, hcard'⟩ := extendMersenne hs_pos hk_pos C (hmem a (le_of_lt ha_lt))
    have hsum_eq : (2 ^ e + ∑ b ∈ B, 2 ^ b) + 2 ^ a = 2 ^ e + ∑ b ∈ insert a B, 2 ^ b := by
      rw [Finset.sum_insert ha]; ring
    have hex : ∃ D : ChainSet (2 ^ ((2 ^ e + ∑ b ∈ B, 2 ^ b) + 2 ^ a) - 1),
        (∀ j ≤ e, 2 ^ (2 ^ j) - 1 ∈ D.S) ∧
        D.S.card ≤ (2 ^ e + ∑ b ∈ insert a B, 2 ^ b) + e + (insert a B).card := by
      refine ⟨C', fun j hj => hsub (hmem j hj), ?_⟩
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      omega
    rwa [hsum_eq] at hex

/-- Exact binary decomposition of `n ≥ 1` into its top bit `e = Nat.log 2 n` and remaining
set bits `B ⊆ Finset.range e`, with `B.card = n.bits.count true - 1`. -/
private lemma binary_bit_decomp {n : ℕ} (hn : 0 < n) :
    ∃ B : Finset ℕ, (∀ b ∈ B, b < Nat.log 2 n) ∧
      n = 2 ^ Nat.log 2 n + ∑ b ∈ B, 2 ^ b ∧
      B.card = n.bits.count true - 1 := by
  let e := Nat.log 2 n
  let allB : Finset ℕ := (Finset.range (e + 1)).filter (fun j => n.testBit j = true)
  have hsum_all : ∑ j ∈ allB, 2 ^ j = n := by
    have hlt : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    -- Prove by induction on k that for m < 2^k, ∑_{j < k, testBit m j} 2^j = m
    have hgen : ∀ k m : ℕ, m < 2 ^ k →
        ∑ j ∈ (Finset.range k).filter (fun j => m.testBit j = true), 2 ^ j = m := by
      intro k
      induction k with
      | zero =>
        intro m hm
        simp only [pow_zero] at hm
        have hm0 : m = 0 := by omega
        subst hm0; simp
      | succ k ih =>
        intro m hm
        have hdiv_lt : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
        have hih := ih (m / 2) hdiv_lt
        rw [Finset.sum_filter, Finset.sum_range_succ']
        have hshift : ∀ x ∈ Finset.range k,
            (if m.testBit (x + 1) = true then 2 ^ (x + 1) else 0) =
            2 * (if (m / 2).testBit x = true then 2 ^ x else 0) := by
          intro x _
          rw [Nat.testBit_succ]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, ← Finset.sum_filter, hih]
        rw [Nat.testBit_zero]
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
        rcases hmod with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
    exact hgen (e + 1) n hlt
  have hcount_all : allB.card = n.bits.count true := by
    have hlt : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hgen : ∀ k m : ℕ, m < 2 ^ k →
        ((Finset.range k).filter (fun j => m.testBit j = true)).card = m.bits.count true := by
      intro k
      induction k with
      | zero =>
        intro m hm
        simp only [pow_zero] at hm
        have hm0 : m = 0 := by omega
        subst hm0; simp
      | succ k ih =>
        intro m hm
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hdiv_lt : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
          have hih := ih (m / 2) hdiv_lt
          have hcard_eq :
              ((Finset.range (k + 1)).filter (fun j => m.testBit j = true)).card =
              ∑ j ∈ Finset.range (k + 1), if m.testBit j = true then 1 else 0 := by
            rw [Finset.card_filter]
          rw [hcard_eq, Finset.sum_range_succ']
          have hshift : ∀ x ∈ Finset.range k,
              (if m.testBit (x + 1) = true then 1 else 0) =
              (if (m / 2).testBit x = true then 1 else 0) := by
            intro x _; rw [Nat.testBit_succ]
          rw [Finset.sum_congr rfl hshift, ← Finset.card_filter, hih]
          have hm_bits : m.bits = decide (m % 2 = 1) :: (m / 2).bits := by
            have hbit_eq : Nat.bit (decide (m % 2 = 1)) (m / 2) = m := by
              rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
              · simp [Nat.bit, h0]; omega
              · simp [Nat.bit, h1]; omega
            conv_lhs => rw [← hbit_eq]
            exact Nat.bits_append_bit (m / 2) (decide (m % 2 = 1)) (fun h0 => by
              rcases Nat.mod_two_eq_zero_or_one m with h | h
              · simp [h]; omega
              · simp [h])
          rw [hm_bits, List.count_cons, Nat.testBit_zero]
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · simp [h0]
          · simp [h1]
    exact hgen (e + 1) n hlt
  have he_mem : e ∈ allB := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_self e, ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hge : 2 ^ e ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hlt : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hdiv : n / 2 ^ e = 1 := by
      rw [pow_succ] at hlt
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hdiv]
  refine ⟨allB.erase e, ?_, ?_, ?_⟩
  · intro b hb
    have hne : b ≠ e := (Finset.mem_erase.mp hb).1
    have hlt : b < e + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).1
    omega
  · have hsplit := Finset.add_sum_erase allB (fun j => 2 ^ j) he_mem
    linarith
  · rw [Finset.card_erase_of_mem he_mem, hcount_all]

/-- Universal binary-block upper bound: `ℓ(2^n - 1) ≤ n - 1 + Nat.log 2 n + (n.bits.count true - 1)`. -/
private lemma scholz_binary_block_bound {n : ℕ} (hn : 0 < n) :
    additionChainLength (2 ^ n - 1) ≤ n - 1 + Nat.log 2 n + (n.bits.count true - 1) := by
  obtain ⟨B, hB, hdecomp, hcardB⟩ := binary_bit_decomp hn
  obtain ⟨C, _, hcard⟩ := assembleBits (Nat.log 2 n) B hB
  have hle : additionChainLength (2 ^ n - 1) ≤ C.S.card - 1 := by
    calc
      additionChainLength (2 ^ n - 1)
          = additionChainLength (2 ^ (2 ^ Nat.log 2 n + ∑ b ∈ B, 2 ^ b) - 1) := by rw [← hdecomp]
      _ ≤ C.S.card - 1 := additionChainLength_le_of_chainSet C
  have hbound : C.S.card ≤ n + Nat.log 2 n + (n.bits.count true - 1) := by omega
  omega

private lemma main_proof : OMA.R_ScholzConjecture_scholz_conjecture_R3.H1 :=
  fun _ hn => scholz_binary_block_bound hn

end OMA.Whitepaper_ScholzR3H1

theorem OMA.solution : OMA.R_ScholzConjecture_scholz_conjecture_R3.H1 :=
  OMA.Whitepaper_ScholzR3H1.main_proof
