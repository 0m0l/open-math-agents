import OMAReductions.R_oeis_a178253_R1_H2_R1
import Mathlib

/-!
Reduction oeis-a178253.R1.H2.R1.H2.R1 of step oeis-a178253.R1.H2.R1.H2
Credit: @doncan-orozco
Block packing lemmas adapted from @QYshen-0521 (R1.H1.R1.H2.R1); digit positions from @mythintios (R1.H1.R3).

Write a base of even binary weight w, at least 8, as the sum of 2^i over a finite set S of size w.
1. If w = 2 mod 4 and the exponents 2i, i+j+1 are distinct, the square has w(w+1)/2 ones, an odd number.
2. If 4 divides w and 32 does not, take n = 24 for w = 4 mod 8 (28 when w = 20 mod 32),
   n = 48 for w = 8 mod 16 (88 when w = 8 mod 64) and n = 80 for w = 16 mod 32. When the monomials of
   degree n lie at least 6n apart, the n-th power has an odd number of ones: modulo 2 the sum over
   multinomial coefficients keeps only the terms fixed by swapping equal blocks, so it depends on
   w modulo a power of two above n alone.
The hypotheses keep the weights divisible by 32, the bases of weight 2 mod 4 with a coincidence in the
square, and the bases of the other weights with a near-coincidence in degree n.
-/

namespace OMA.R_oeis_a178253_R1_H2_R1_H2_R1

lemma wt_step (m : ℕ) : (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma splitWeight (h : ℕ) : ∀ c n : ℕ, c < 2 ^ h →
    (Nat.digits 2 (c + 2 ^ h * n)).sum = (Nat.digits 2 c).sum + (Nat.digits 2 n).sum := by
  induction h with
  | zero =>
    intro c n hc
    have : c = 0 := by simpa using hc
    subst this
    simp
  | succ h ih =>
    intro c n hc
    have e : 2 ^ (h + 1) * n = 2 * (2 ^ h * n) := by ring
    have hc' : c / 2 < 2 ^ h := by rw [pow_succ] at hc; omega
    rw [wt_step (c + 2 ^ (h + 1) * n), wt_step c, e,
      show (c + 2 * (2 ^ h * n)) / 2 = c / 2 + 2 ^ h * n by omega,
      show (c + 2 * (2 ^ h * n)) % 2 = c % 2 by omega, ih _ _ hc']
    omega

-- Source: reductions/oeis-a178253.R1.H1.R1.H2.R1.lean (@QYshen-0521)
lemma shiftWeight (h n : ℕ) : (Nat.digits 2 (2 ^ h * n)).sum = (Nat.digits 2 n).sum := by
  simpa using splitWeight h 0 n (by positivity)

-- Source: reductions/oeis-a178253.R1.H1.R1.H2.R1.lean (@QYshen-0521)
lemma sumWeight {α : Type} [DecidableEq α] (v e : α → ℕ) (w : ℕ)
    (s : Finset α) (hv : ∀ i ∈ s, v i < 2 ^ w)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i + w ≤ e j ∨ e j + w ≤ e i)
    (hw : 0 < w) (t : ℕ) (ht : ∀ i ∈ s, t ≤ e i) :
    (Nat.digits 2 (∑ i ∈ s, v i * 2 ^ (e i - t))).sum =
      ∑ i ∈ s, (Nat.digits 2 (v i)).sum := by
  induction s using Finset.strongInduction generalizing t with
  | H s ih =>
    by_cases hem : s.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image s e hem
    let f := s.erase i
    have hf : f ⊆ s := Finset.erase_subset _ _
    have hn : ∀ j ∈ f, e i + w ≤ e j := by
      intro j hj
      have a := hm j (hf hj)
      have b := he i hi j (hf hj) (Finset.mem_erase.mp hj).1.symm
      omega
    let n := ∑ j ∈ f, v j * 2 ^ (e j - (e i + w))
    have eq : ∑ j ∈ s, v j * 2 ^ (e j - t) = 2 ^ (e i - t) * (v i + 2 ^ w * n) := by
      rw [← Finset.sum_erase_add s _ hi, add_comm, mul_add, mul_comm (v i)]
      apply congrArg _
      unfold n
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have a := hn j hj
      have b := ht i hi
      rw [show e j - t = (e i - t) + (w + (e j - (e i + w))) by omega, pow_add, pow_add]
      ring
    have hx : (Nat.digits 2 n).sum = ∑ j ∈ f, (Nat.digits 2 (v j)).sum :=
      ih f (Finset.erase_ssubset hi) (fun j hj => hv j (hf hj))
        (fun j hj k hk => he j (hf hj) k (hf hk)) (e i + w) hn
    rw [eq, shiftWeight, splitWeight _ _ _ (hv i hi), hx, add_comm]
    exact Finset.sum_erase_add _ _ hi

lemma pack {ι : Type} [DecidableEq ι] (s : Finset ι) (v p : ι → ℕ) (w : ℕ)
    (hv : ∀ i ∈ s, v i < 2 ^ w)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i + w ≤ p j ∨ p j + w ≤ p i) :
    (Nat.digits 2 (∑ i ∈ s, v i * 2 ^ p i)).sum = ∑ i ∈ s, (Nat.digits 2 (v i)).sum := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h0 : ∀ i ∈ s, v i = 0 := fun i hi => by simpa using hv i hi
    rw [Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul]),
      Finset.sum_eq_zero (fun i hi => by rw [h0 i hi]; simp)]
    simp
  · simpa using sumWeight v p w s hv hp hw 0 (fun _ _ => Nat.zero_le _)

-- Source: reductions/oeis-a178253.R1.H1.R3.lean (wt_indices, adapted)
lemma wt_indices (x : ℕ) : (Nat.digits 2 x).sum = x.bitIndices.length := by
  induction x using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, ← ih]
      simpa using shiftWeight 1 n
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ← ih,
        wt_step, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, add_comm]

lemma list_fn (l : List ℕ) (n : ℕ) (h : l.length = n) : ∃ e : Fin n → ℕ, l = List.ofFn e := by
  subst h
  exact ⟨l.get, (List.ofFn_get l).symm⟩

lemma decomp (y : ℕ) (h : (Nat.digits 2 y).sum = 6) :
    ∃ e : Fin 6 → ℕ, Function.Injective e ∧ y = ∑ i, 2 ^ e i := by
  obtain ⟨e, he⟩ := list_fn y.bitIndices 6 ((wt_indices y).symm.trans h)
  refine ⟨e, ?_, ?_⟩
  · rw [← List.nodup_ofFn, ← he]
    exact (Nat.bitIndices_sorted (n := y)).pairwise.imp (fun h => ne_of_lt h)
  · have hs := Nat.sum_map_two_pow_bitIndices y
    rw [he, List.map_ofFn, List.sum_ofFn] at hs
    exact hs.symm

lemma decompS (y : ℕ) : ∃ S : Finset ℕ, y = ∑ i ∈ S, 2 ^ i ∧ S.card = (Nat.digits 2 y).sum := by
  refine ⟨y.bitIndices.toFinset, (Finset.sum_toFinset_bitIndices_two_pow y).symm, ?_⟩
  rw [wt_indices, List.toFinset_card_of_nodup]
  exact (Nat.bitIndices_sorted (n := y)).pairwise.imp (fun h => ne_of_lt h)

lemma double_le_sum (S : Finset ℕ) (g h : ℕ → ℕ → ℕ)
    (hg : ∀ i j, (if i ≤ j then g i j else 0) + (if j ≤ i then g j i else 0) = h i j) :
    2 * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≤ p.2), g p.1 p.2 = ∑ i ∈ S, ∑ j ∈ S, h i j := by
  rw [Finset.sum_filter, Finset.sum_product, two_mul]
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hg i j

lemma squareS (S : Finset ℕ) (hw : S.card % 4 = 2)
    (hA : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, j ≠ k → 2 * i ≠ j + k + 1)
    (hB : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, i < j → k < l → i + j = k + l → i = k ∧ j = l) :
    Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ 2)).sum := by
  have h1 := double_le_sum S (fun i j => 2 ^ (if i = j then 2 * i else i + j + 1))
    (fun i j => 2 * (2 ^ i * 2 ^ j)) (by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h.le, if_neg (not_le.mpr h), if_neg h.ne]; ring
      · subst h; simp; ring
      · rw [if_neg (by omega), if_pos h.le, if_neg h.ne]; ring)
  have h2 := double_le_sum S (fun _ _ => 1) (fun i j => 1 + if i = j then 1 else 0) (by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h.le, if_neg (by omega), if_neg h.ne]
      · subst h; simp
      · rw [if_neg (by omega), if_pos h.le, if_neg h.ne'])
  have e1 : (∑ i ∈ S, 2 ^ i) ^ 2 = ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≤ p.2),
      1 * 2 ^ (if p.1 = p.2 then 2 * p.1 else p.1 + p.2 + 1) := by
    have h3 : ∑ i ∈ S, ∑ j ∈ S, 2 * (2 ^ i * 2 ^ j) = 2 * (∑ i ∈ S, 2 ^ i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp only [one_mul]
    omega
  have e2 : 2 * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≤ p.2), 1 = S.card * (S.card + 1) := by
    rw [h2]
    have h4 : ∀ i ∈ S, ∑ j ∈ S, (1 + if i = j then 1 else 0) = S.card + 1 := by
      intro i hi
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi]
      simp
    rw [Finset.sum_congr rfl h4]
    simp
  rw [e1, pack _ (fun _ => 1) (fun p : ℕ × ℕ => if p.1 = p.2 then 2 * p.1 else p.1 + p.2 + 1) 1
    (fun _ _ => by norm_num)]
  · have h5 : (Nat.digits 2 1).sum = 1 := by simp
    rw [h5]
    obtain ⟨q, hq⟩ : ∃ q, S.card = 4 * q + 2 := ⟨S.card / 4, by omega⟩
    rw [hq] at e2
    refine ⟨4 * q ^ 2 + 5 * q + 1, ?_⟩
    nlinarith [e2]
  · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq hne
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨hi, hj⟩, hij⟩ := hp
    obtain ⟨⟨hk, hl⟩, hkl⟩ := hq
    suffices h : (if i = j then 2 * i else i + j + 1) ≠ (if k = l then 2 * k else k + l + 1) by
      dsimp only
      omega
    intro h
    apply hne
    split_ifs at h with h6 h7 h7
    · subst h6 h7
      have : i = k := by omega
      rw [this]
    · exact absurd h (hA i hi k hk l hl h7)
    · exact absurd h.symm (hA k hk i hi j hj h6)
    · obtain ⟨r, s⟩ := hB i hi j hj k hk l hl (by omega) (by omega) (by omega)
      rw [r, s]

lemma separatedS (S : Finset ℕ) (n w : ℕ) (hn : n.factorial < 2 ^ w)
    (sep : ∀ u ∈ S.piAntidiag n, ∀ v ∈ S.piAntidiag n, u ≠ v →
      ∑ i ∈ S, u i * i + w ≤ ∑ i ∈ S, v i * i ∨ ∑ i ∈ S, v i * i + w ≤ ∑ i ∈ S, u i * i) :
    (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ n)).sum =
      ∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum := by
  classical
  have e : (∑ i ∈ S, 2 ^ i) ^ n =
      ∑ k ∈ S.piAntidiag n, Nat.multinomial S k * 2 ^ (∑ i ∈ S, k i * i) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_id, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  rw [e]
  refine pack _ (fun k => Nat.multinomial S k) (fun k => ∑ i ∈ S, k i * i) w ?_ sep
  intro k hk
  refine lt_of_le_of_lt ?_ hn
  rw [← (Finset.mem_piAntidiag.mp hk).1]
  exact Nat.div_le_self _ _

open Finset in
/-- signed count mod 2 over block sizes, each block carrying a value below `K` -/
private def blk (K : ℕ) (phi : ℕ → ZMod 2) : List ℕ → ℕ → ℕ → ZMod 2
  | [], m, d => if m = 0 then phi d else 0
  | b :: bs, m, d =>
    ∑ v ∈ range K, if b * v ≤ m then blk K phi bs (m - b * v) (d * v.factorial ^ b) else 0

private def blocks : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, w, b => if w % 2 = 1 then b :: blocks f (w / 2) (2 * b) else blocks f (w / 2) (2 * b)

private def sm : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, g => sm k g + g k

private def cblk (K : ℕ) (phi : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], m, d => if m = 0 then phi d else 0
  | b :: bs, m, d =>
    sm K fun v => if b * v ≤ m then cblk K phi bs (m - b * v) (d * v.factorial ^ b) else 0

private def bitc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 2 + bitc f (n / 2)

lemma bitc_eq (f n : ℕ) (h : n < 2 ^ f) : bitc f n = (Nat.digits 2 n).sum := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this; simp [bitc]
  | succ f ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [bitc, ih _ (by positivity)]; simp
    · rw [bitc, ih _ (by rw [pow_succ] at h; omega), Nat.digits_def' (by norm_num) hn,
        List.sum_cons]

lemma sm_eq (k : ℕ) (g : ℕ → ℕ) : sm k g = ∑ v ∈ Finset.range k, g v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sm, ih, Finset.sum_range_succ]

lemma cblk_cast (K : ℕ) (phi : ℕ → ℕ) (L : List ℕ) (m d : ℕ) :
    (cblk K phi L m d : ZMod 2) = blk K (fun x => (phi x : ZMod 2)) L m d := by
  induction L generalizing m d with
  | nil => simp only [cblk, blk]; split_ifs <;> simp
  | cons b L ih =>
    simp only [cblk, blk, sm_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · exact ih _ _
    · simp

lemma sum_diag (K : ℕ) (G : ℕ → ℕ → ZMod 2) (hG : ∀ v u, G v u = G u v) :
    ∑ v ∈ Finset.range K, ∑ u ∈ Finset.range K, G v u = ∑ v ∈ Finset.range K, G v v := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih]
    rw [Finset.sum_congr rfl fun v _ => hG v K]
    have := CharTwo.add_self_eq_zero (∑ v ∈ Finset.range K, G K v)
    linear_combination this

lemma blk_merge (K : ℕ) (phi : ℕ → ZMod 2) (b : ℕ) (L : List ℕ) (m d : ℕ) :
    blk K phi (b :: b :: L) m d = blk K phi (2 * b :: L) m d := by
  have h := sum_diag K (fun v u => if b * v + b * u ≤ m then
    blk K phi L (m - (b * v + b * u)) (d * (v.factorial * u.factorial) ^ b) else 0)
    (fun v u => by simp only [add_comm (b * v), mul_comm v.factorial])
  simp only [blk]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : b * v ≤ m
    · rw [if_pos hv]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : b * v + b * u ≤ m
      · rw [if_pos hu, if_pos (by omega), Nat.sub_sub, mul_pow, mul_assoc]
      · rw [if_neg hu, if_neg (by omega)]
    · rw [if_neg hv]
      refine (Finset.sum_eq_zero fun u _ => if_neg (by omega)).symm
  · refine Finset.sum_congr rfl fun v _ => ?_
    have e : b * v + b * v = 2 * b * v := by ring
    have e' : (v.factorial * v.factorial) ^ b = v.factorial ^ (2 * b) := by
      rw [← pow_two, ← pow_mul]
    simp only [e, e']

lemma blk_cons_congr (K : ℕ) (phi : ℕ → ZMod 2) (b : ℕ) (L L' : List ℕ) (m d : ℕ)
    (h : ∀ m' ≤ m, ∀ d', blk K phi L m' d' = blk K phi L' m' d') :
    blk K phi (b :: L) m d = blk K phi (b :: L') m d := by
  simp only [blk]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h _ (Nat.sub_le _ _)]

lemma blk_double (K : ℕ) (phi : ℕ → ZMod 2) (b q m d : ℕ) :
    blk K phi (List.replicate (2 * q) b) m d = blk K phi (List.replicate q (2 * b)) m d := by
  induction q generalizing m d with
  | zero => rfl
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
      blk_merge, List.replicate_succ]
    exact blk_cons_congr _ _ _ _ _ _ _ fun m' _ d' => ih m' d'

lemma blk_large (K : ℕ) (hK : 0 < K) (phi : ℕ → ZMod 2) (b w m d : ℕ) (h : m < b) :
    blk K phi (List.replicate w b) m d = if m = 0 then phi d else 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_succ, blk, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hK)]
    · simpa using ih
    · intro v _ hv
      refine if_neg ?_
      have := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hv)
      omega

lemma blk_blocks (K : ℕ) (hK : 0 < K) (phi : ℕ → ZMod 2) (f w b m d : ℕ) (h : m < b * 2 ^ f) :
    blk K phi (List.replicate w b) m d = blk K phi (blocks f w b) m d := by
  induction f generalizing w b m d with
  | zero => exact blk_large K hK phi b w m d (by simpa using h)
  | succ f ih =>
    have h' : m < 2 * b * 2 ^ f := by rw [pow_succ] at h; linarith
    rw [blocks]
    split_ifs with hw
    · obtain ⟨q, hq⟩ : ∃ q, w = 2 * q + 1 := ⟨w / 2, by omega⟩
      have hq' : w / 2 = q := by omega
      rw [hq', hq, List.replicate_succ]
      refine blk_cons_congr _ _ _ _ _ _ _ fun m' hm d' => ?_
      rw [blk_double, ih _ _ _ _ (lt_of_le_of_lt hm h')]
    · obtain ⟨q, hq⟩ : ∃ q, w = 2 * q := ⟨w / 2, by omega⟩
      have hq' : w / 2 = q := by omega
      rw [hq', hq, blk_double, ih _ _ _ _ h']

lemma blocks_mod (f w b : ℕ) : blocks f w b = blocks f (w % 2 ^ f) b := by
  induction f generalizing w b with
  | zero => rfl
  | succ f ih =>
    have h1 : w % 2 ^ (f + 1) % 2 = w % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    have h2 : w % 2 ^ (f + 1) / 2 = w / 2 % 2 ^ f := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [blocks, blocks, h1, h2, ← ih]

lemma sum_blk (K : ℕ) (phi : ℕ → ZMod 2) (S : Finset ℕ) (m d : ℕ) (hm : m < K) :
    ∑ k ∈ S.piAntidiag m, phi (d * ∏ i ∈ S, (k i).factorial) =
      blk K phi (List.replicate S.card 1) m d := by
  induction S using Finset.cons_induction generalizing m d with
  | empty =>
    rw [Finset.piAntidiag_empty]
    by_cases h : m = 0 <;> simp [h, blk]
  | cons i S hi ih =>
    rw [Finset.piAntidiag_cons hi, Finset.sum_disjiUnion, Finset.card_cons, List.replicate_succ,
      blk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub : Finset.range m.succ ⊆ Finset.range K := Finset.range_subset_range.2 hm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hv : v ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)
      rw [if_pos (by omega), one_mul, ← ih _ _ (by omega), Finset.sum_map]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k i = 0 := by
        by_contra h0
        exact hi ((Finset.mem_piAntidiag.1 hk).2 i h0)
      have hp : ∏ j ∈ S, (k j + if j = i then v else 0).factorial = ∏ j ∈ S, (k j).factorial :=
        Finset.prod_congr rfl fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [if_neg hji, add_zero]
      simp only [addRightEmbedding_apply, Pi.add_apply, Finset.prod_cons, hki, hp, if_true,
        zero_add, pow_one, mul_assoc]
    · intro v _ hv
      refine if_neg ?_
      rw [Finset.mem_range] at hv
      omega

lemma odd_of_check (S : Finset ℕ) (n f F r : ℕ) (hr : S.card % 2 ^ f = r) (hn : n < 2 ^ f)
    (hF : n.factorial < 2 ^ F)
    (hc : cblk (n + 1) (fun d => bitc F (n.factorial / d)) (blocks f r 1) n 1 % 2 = 1) :
    Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) := by
  rw [← ZMod.natCast_eq_one_iff_odd, Nat.cast_sum]
  have h1 : ∀ k ∈ S.piAntidiag n, (((Nat.digits 2 (Nat.multinomial S k)).sum : ℕ) : ZMod 2) =
      (fun d => ((bitc F (n.factorial / d) : ℕ) : ZMod 2)) (1 * ∏ i ∈ S, (k i).factorial) := by
    intro k hk
    have hs : ∑ i ∈ S, k i = n := (Finset.mem_piAntidiag.1 hk).1
    simp only [one_mul]
    rw [bitc_eq _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hF), Nat.multinomial, hs]
  rw [Finset.sum_congr rfl h1,
    sum_blk (n + 1) (fun d => ((bitc F (n.factorial / d) : ℕ) : ZMod 2)) S n 1 (by omega),
    blk_blocks (n + 1) (by omega) _ f _ 1 n 1 (by omega), blocks_mod, hr,
    ← cblk_cast (n + 1) (fun d => bitc F (n.factorial / d)), ZMod.natCast_eq_one_iff_odd,
    Nat.odd_iff]
  exact hc

lemma genericOdd (S : Finset ℕ) (n : ℕ)
    (h : (S.card % 8 = 4 ∧ S.card % 32 ≠ 20 ∧ n = 24) ∨ (S.card % 32 = 20 ∧ n = 28) ∨
      (S.card % 16 = 8 ∧ S.card % 64 ≠ 8 ∧ n = 48) ∨ (S.card % 64 = 8 ∧ n = 88) ∨
      (S.card % 32 = 16 ∧ n = 80)) :
    Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · have : S.card % 2 ^ 5 = 4 ∨ S.card % 2 ^ 5 = 12 ∨ S.card % 2 ^ 5 = 28 := by omega
    rcases this with h | h | h <;>
      exact odd_of_check S _ 5 500 _ h (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact odd_of_check S _ 5 500 _ h1 (by norm_num) (by decide +kernel) (by decide +kernel)
  · have : S.card % 2 ^ 6 = 24 ∨ S.card % 2 ^ 6 = 40 ∨ S.card % 2 ^ 6 = 56 := by omega
    rcases this with h | h | h <;>
      exact odd_of_check S _ 6 500 _ h (by norm_num) (by decide +kernel) (by decide +kernel)
  · have : S.card % 2 ^ 7 = 8 ∨ S.card % 2 ^ 7 = 72 := by omega
    rcases this with h | h <;>
      exact odd_of_check S _ 7 500 _ h (by norm_num) (by decide +kernel) (by decide +kernel)
  · have : S.card % 2 ^ 7 = 16 ∨ S.card % 2 ^ 7 = 48 ∨ S.card % 2 ^ 7 = 80 ∨
        S.card % 2 ^ 7 = 112 := by omega
    rcases this with h | h | h | h <;>
      exact odd_of_check S _ 7 500 _ h (by norm_num) (by decide +kernel) (by decide +kernel)

def H1 : Prop :=
  ∀ y : ℕ, Odd y → 32 ≤ (Nat.digits 2 y).sum → (Nat.digits 2 y).sum % 32 = 0 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ y = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      y = (2 ^ a - 1) * (2 ^ b - 1)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum

def H2 : Prop :=
  ∀ S : Finset ℕ, 0 ∈ S → 10 ≤ S.card → S.card % 4 = 2 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i ∈ S, 2 ^ i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i ∈ S, 2 ^ i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    ((∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, j ≠ k ∧ 2 * i = j + k + 1) ∨
      (∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S, i < j ∧ k < l ∧ i < k ∧ i + j = k + l)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum

def H3 : Prop :=
  ∀ (S : Finset ℕ) (n : ℕ), 0 ∈ S → 8 ≤ S.card →
    ((S.card % 8 = 4 ∧ S.card % 32 ≠ 20 ∧ n = 24) ∨ (S.card % 32 = 20 ∧ n = 28) ∨
      (S.card % 16 = 8 ∧ S.card % 64 ≠ 8 ∧ n = 48) ∨ (S.card % 64 = 8 ∧ n = 88) ∨
      (S.card % 32 = 16 ∧ n = 80)) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i ∈ S, 2 ^ i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i ∈ S, 2 ^ i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    (∃ u ∈ S.piAntidiag n, ∃ v ∈ S.piAntidiag n, u ≠ v ∧
      ∑ i ∈ S, u i * i ≤ ∑ i ∈ S, v i * i ∧ ∑ i ∈ S, v i * i < ∑ i ∈ S, u i * i + 6 * n) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum

theorem main : H1 → H2 → H3 → OMA.R_oeis_a178253_R1_H2_R1.H2 := by
  intro h1 h2 h3 y hodd hw8 hev hM hP
  obtain ⟨S, rfl, hc⟩ := decompS y
  by_cases h32 : (Nat.digits 2 (∑ i ∈ S, 2 ^ i)).sum % 32 = 0
  · exact h1 _ hodd (by omega) h32 hM hP
  rw [← hc] at hw8 hev h32
  have hz : 0 ∈ S := by
    by_contra h0
    have hd : 2 ∣ ∑ i ∈ S, 2 ^ i :=
      Finset.dvd_sum fun i hi => dvd_pow_self 2 (fun h => h0 (h ▸ hi))
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hev' := Nat.even_iff.mp hev
  by_cases h4 : S.card % 4 = 2
  · by_cases hco : (∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, j ≠ k ∧ 2 * i = j + k + 1) ∨
      (∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S, i < j ∧ k < l ∧ i < k ∧ i + j = k + l)
    · exact h2 S hz (by omega) h4 hM hP hco
    · rw [not_or] at hco
      refine ⟨2, by norm_num, squareS S h4 ?_ ?_⟩
      · intro i hi j hj k hk hjk h
        exact hco.1 ⟨i, hi, j, hj, k, hk, hjk, h⟩
      · intro i hi j hj k hk l hl hij hkl h
        rcases lt_trichotomy i k with hik | hik | hik
        · exact absurd ⟨i, hi, j, hj, k, hk, l, hl, hij, hkl, hik, h⟩ hco.2
        · exact ⟨hik, by omega⟩
        · exact absurd ⟨k, hk, l, hl, i, hi, j, hj, hkl, hij, hik, h.symm⟩ hco.2
  obtain ⟨n, hn⟩ : ∃ n, (S.card % 8 = 4 ∧ S.card % 32 ≠ 20 ∧ n = 24) ∨
      (S.card % 32 = 20 ∧ n = 28) ∨
      (S.card % 16 = 8 ∧ S.card % 64 ≠ 8 ∧ n = 48) ∨ (S.card % 64 = 8 ∧ n = 88) ∨
      (S.card % 32 = 16 ∧ n = 80) := by
    by_cases a : S.card % 8 = 4
    · by_cases b : S.card % 32 = 20
      · exact ⟨28, by omega⟩
      · exact ⟨24, by omega⟩
    by_cases a : S.card % 16 = 8
    · by_cases b : S.card % 64 = 8
      · exact ⟨88, by omega⟩
      · exact ⟨48, by omega⟩
    exact ⟨80, by omega⟩
  have hfac : 0 < n ∧ n.factorial < 2 ^ (6 * n) := by
    have : n = 24 ∨ n = 28 ∨ n = 48 ∨ n = 88 ∨ n = 80 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide +kernel⟩
  by_cases hs : ∃ u ∈ S.piAntidiag n, ∃ v ∈ S.piAntidiag n, u ≠ v ∧
      ∑ i ∈ S, u i * i ≤ ∑ i ∈ S, v i * i ∧ ∑ i ∈ S, v i * i < ∑ i ∈ S, u i * i + 6 * n
  · exact h3 S n hz hw8 hn hM hP hs
  refine ⟨n, hfac.1, ?_⟩
  rw [separatedS S n (6 * n) hfac.2 ?_]
  · exact genericOdd S n hn
  · intro u hu v hv huv
    by_contra hc
    rcases Nat.le_total (∑ i ∈ S, u i * i) (∑ i ∈ S, v i * i) with hle | hle
    · exact hs ⟨u, hu, v, hv, huv, hle, by omega⟩
    · exact hs ⟨v, hv, u, hu, huv.symm, hle, by omega⟩

end OMA.R_oeis_a178253_R1_H2_R1_H2_R1
