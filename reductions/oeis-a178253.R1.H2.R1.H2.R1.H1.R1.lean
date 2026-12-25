import OMAReductions.R_oeis_a178253_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction oeis-a178253.R1.H2.R1.H2.R1.H1.R1 of step oeis-a178253.R1.H2.R1.H2.R1.H1
Credit: @doncan-orozco

Bases of binary weight w divisible by 32, written as the sum of 2^i over a finite set S of size w.
Call n good for w when the multinomial coefficients of degree n in w letters have an odd total number of ones.
1. Whether n is good depends on w only, and on w modulo 2^f alone when n is below 2^f.
2. Every w divisible by 32 and not by 2048 has a good n; the table runs from n = 96 to n = 7168.
3. If n is good and the degree-n monomials do not come within the bit length of n! of each other,
   the n-th power of the base has an odd number of ones.
H1 is the arithmetic rest, with no base in it: a good n for each w divisible by 2048.
H2 keeps the bases for which every good n has a near-collision.
-/

namespace OMA.R_oeis_a178253_R1_H2_R1_H2_R1_H1_R1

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

private def ds (x : ℕ) : ℕ := (Nat.digits 2 x).sum

lemma ds_step (x : ℕ) : ds x = x % 2 + ds (x / 2) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [ds]
  · rw [ds, Nat.digits_def' (by norm_num) hx, List.sum_cons, ds]

lemma ds_split (k x : ℕ) : ds x = ds (x % 2 ^ k) + ds (x / 2 ^ k) := by
  induction k generalizing x with
  | zero => simp [ds, Nat.mod_one]
  | succ k ih =>
    have h1 : x % 2 ^ (k + 1) % 2 = x % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    have h2 : x % 2 ^ (k + 1) / 2 = x / 2 % 2 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : x / 2 ^ (k + 1) = x / 2 / 2 ^ k := by rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [ds_step x, ds_step (x % 2 ^ (k + 1)), h1, h2, h3, ih (x / 2), add_assoc]

lemma ds_xor (a b : ℕ) : (ds (a ^^^ b) : ZMod 2) = ds a + ds b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [ds]
    · have h1 : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := Nat.xor_div_two
      have h2 : (a ^^^ b) % 2 = (a + b) % 2 := Nat.xor_mod_two_eq
      rw [ds_step (a ^^^ b), ds_step a, ds_step b, h1, h2]
      push_cast [ih (a / 2) (by omega) (b / 2), ZMod.natCast_mod]
      ring

/-- parity of the binary digit sum, by folding with xor -/
private def fold2 : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | j + 1, x => fold2 j ((x % 2 ^ 2 ^ j) ^^^ (x / 2 ^ 2 ^ j))

lemma fold2_eq (j x : ℕ) (h : x < 2 ^ 2 ^ j) : (fold2 j x : ZMod 2) = ds x := by
  induction j generalizing x with
  | zero =>
    have h0 : x / 2 = 0 := by simp at h; omega
    rw [fold2, ds_step x, h0]
    simp [ds]
  | succ j ih =>
    have hd : x / 2 ^ 2 ^ j < 2 ^ 2 ^ j := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul, ← pow_succ']
      exact h
    rw [fold2, ih _ (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hd), ds_xor,
      ds_split (2 ^ j) x, Nat.cast_add]

/-- product of `a + 1, ..., a + k` by binary splitting -/
private def bprod : ℕ → ℕ → ℕ → ℕ
  | 0, a, k => if k = 0 then 1 else a + 1
  | j + 1, a, k => bprod j a (k / 2) * bprod j (a + k / 2) (k - k / 2)

lemma bprod_eq (j a k : ℕ) (h : k ≤ 2 ^ j) : a.factorial * bprod j a k = (a + k).factorial := by
  induction j generalizing a k with
  | zero =>
    have : k = 0 ∨ k = 1 := by simp at h; omega
    rcases this with rfl | rfl
    · simp [bprod]
    · simp [bprod, Nat.factorial_succ, mul_comm]
  | succ j ih =>
    rw [pow_succ] at h
    rw [bprod, ← mul_assoc, ih a (k / 2) (by omega), ih _ _ (by omega)]
    congr 1
    omega

lemma blk_shrink (K K' : ℕ) (hK : K' ≤ K) (phi : ℕ → ZMod 2) (L : List ℕ) (m d : ℕ)
    (h : ∀ b ∈ L, m < b * K') : blk K phi L m d = blk K' phi L m d := by
  induction L generalizing m d with
  | nil => rfl
  | cons b L ih =>
    have hb := h b (by simp)
    rw [blk, blk, ← Finset.sum_subset (Finset.range_subset_range.2 hK)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [ih _ _ fun c hc => lt_of_le_of_lt (Nat.sub_le _ _) (h c (by simp [hc]))]
    · intro v _ hv
      refine if_neg ?_
      rw [Finset.mem_range, not_lt] at hv
      exact not_le.2 (lt_of_lt_of_le hb (Nat.mul_le_mul_left b hv))

lemma sum_eq_blk (S : Finset ℕ) (n : ℕ) :
    ((∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum : ℕ) : ZMod 2) =
      blk (n + 1) (fun d => (ds (n.factorial / d) : ZMod 2)) (List.replicate S.card 1) n 1 := by
  rw [← sum_blk (n + 1) _ S n 1 (by omega), Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [one_mul, Nat.multinomial, (Finset.mem_piAntidiag.1 hk).1, ds]

private def good (f r n K : ℕ) : Prop :=
  n < 2 ^ f ∧ K ≤ n + 1 ∧ (∀ b ∈ blocks f r 1, n < b * K) ∧ bprod 13 0 n < 2 ^ 2 ^ 17 ∧
    cblk K (fun d => fold2 17 (bprod 13 0 n / d)) (blocks f r 1) n 1 % 2 = 1

private instance (f r n K : ℕ) : Decidable (good f r n K) := by
  unfold good; infer_instance

lemma odd_of_good (S : Finset ℕ) (f r n K : ℕ) (hr : S.card % 2 ^ f = r) (h13 : n ≤ 2 ^ 13)
    (h : good f r n K) :
    Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) := by
  obtain ⟨hn, hK, hL, hF, hc⟩ := h
  have hN : bprod 13 0 n = n.factorial := by simpa using bprod_eq 13 0 n h13
  rw [hN] at hF hc
  have hphi : (fun d => (ds (n.factorial / d) : ZMod 2)) =
      fun d => ((fold2 17 (n.factorial / d) : ℕ) : ZMod 2) := by
    funext d
    exact (fold2_eq 17 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hF)).symm
  rw [← ZMod.natCast_eq_one_iff_odd, sum_eq_blk, hphi,
    blk_blocks (n + 1) (by omega) _ f _ 1 n 1 (by omega), blocks_mod, hr,
    blk_shrink _ K hK _ _ _ _ hL, ← cblk_cast K (fun d => fold2 17 (n.factorial / d)),
    ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]
  exact hc

lemma cardOnly (S : Finset ℕ) (n : ℕ) :
    Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) ↔
      Odd (∑ k ∈ (Finset.range S.card).piAntidiag n,
        (Nat.digits 2 (Nat.multinomial (Finset.range S.card) k)).sum) := by
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd, sum_eq_blk, sum_eq_blk,
    Finset.card_range]

lemma table (S : Finset ℕ) (h32 : S.card % 32 = 0) (h : S.card % 2048 ≠ 0) :
    ∃ n : ℕ, 0 < n ∧
      Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) := by
  have h0 : S.card % 64 = 32 ∨
      S.card % 128 = 64 ∨
      S.card % 256 = 128 ∨
      S.card % 512 = 256 ∨
      S.card % 1024 = 512 ∨
      S.card % 2048 = 1024 := by omega
  rcases h0 with h0 | h0 | h0 | h0 | h0 | h0
  · have h1 : S.card % 2 ^ 7 = 32 ∨
        S.card % 2 ^ 8 = 96 ∨
        S.card % 2 ^ 8 = 224 := by
      norm_num; omega
    rcases h1 with h1 | h1 | h1
    · exact ⟨96, by norm_num, odd_of_good S 7 32 96 4 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨160, by norm_num, odd_of_good S 8 96 160 6 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨128, by norm_num, odd_of_good S 8 224 128 5 h1 (by norm_num) (by decide +kernel)⟩
  · have h1 : S.card % 2 ^ 8 = 64 ∨
        S.card % 2 ^ 9 = 448 ∨
        S.card % 2 ^ 10 = 192 ∨
        S.card % 2 ^ 10 = 704 := by
      norm_num; omega
    rcases h1 with h1 | h1 | h1 | h1
    · exact ⟨128, by norm_num, odd_of_good S 8 64 128 3 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨320, by norm_num, odd_of_good S 9 448 320 6 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨512, by norm_num, odd_of_good S 10 192 512 9 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨512, by norm_num, odd_of_good S 10 704 512 9 h1 (by norm_num) (by decide +kernel)⟩
  · have h1 : S.card % 2 ^ 8 = 128 := by
      norm_num; omega
    exact ⟨128, by norm_num, odd_of_good S 8 128 128 2 h1 (by norm_num) (by decide +kernel)⟩
  · have h1 : S.card % 2 ^ 11 = 256 ∨
        S.card % 2 ^ 11 = 768 ∨
        S.card % 2 ^ 11 = 1280 ∨
        S.card % 2 ^ 11 = 1792 := by
      norm_num; omega
    rcases h1 with h1 | h1 | h1 | h1
    · exact ⟨1280, by norm_num, odd_of_good S 11 256 1280 6 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨1280, by norm_num, odd_of_good S 11 768 1280 6 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨1280, by norm_num, odd_of_good S 11 1280 1280 6 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨1280, by norm_num, odd_of_good S 11 1792 1280 6 h1 (by norm_num) (by decide +kernel)⟩
  · have h1 : S.card % 2 ^ 12 = 512 ∨
        S.card % 2 ^ 12 = 1536 ∨
        S.card % 2 ^ 12 = 2560 ∨
        S.card % 2 ^ 12 = 3584 := by
      norm_num; omega
    rcases h1 with h1 | h1 | h1 | h1
    · exact ⟨2048, by norm_num, odd_of_good S 12 512 2048 5 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨2048, by norm_num, odd_of_good S 12 1536 2048 5 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨2048, by norm_num, odd_of_good S 12 2560 2048 5 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨2048, by norm_num, odd_of_good S 12 3584 2048 5 h1 (by norm_num) (by decide +kernel)⟩
  · have h1 : S.card % 2 ^ 13 = 1024 ∨
        S.card % 2 ^ 13 = 3072 ∨
        S.card % 2 ^ 13 = 5120 ∨
        S.card % 2 ^ 13 = 7168 := by
      norm_num; omega
    rcases h1 with h1 | h1 | h1 | h1
    · exact ⟨4096, by norm_num, odd_of_good S 13 1024 4096 5 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨4096, by norm_num, odd_of_good S 13 3072 4096 5 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨6144, by norm_num, odd_of_good S 13 5120 6144 7 h1 (by norm_num) (by decide +kernel)⟩
    · exact ⟨7168, by norm_num, odd_of_good S 13 7168 7168 8 h1 (by norm_num) (by decide +kernel)⟩

def H1 : Prop :=
  ∀ w : ℕ, 0 < w → w % 2048 = 0 → ∃ n : ℕ, 0 < n ∧
    Odd (∑ k ∈ (Finset.range w).piAntidiag n,
      (Nat.digits 2 (Nat.multinomial (Finset.range w) k)).sum)

def H2 : Prop :=
  ∀ S : Finset ℕ, 0 ∈ S → 32 ≤ S.card → S.card % 32 = 0 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i ∈ S, 2 ^ i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i ∈ S, 2 ^ i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    (∃ n : ℕ, 0 < n ∧
      Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum)) →
    (∀ n : ℕ, 0 < n →
      Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) →
      ∃ u ∈ S.piAntidiag n, ∃ v ∈ S.piAntidiag n, u ≠ v ∧
        ∑ i ∈ S, u i * i ≤ ∑ i ∈ S, v i * i ∧
        ∑ i ∈ S, v i * i < ∑ i ∈ S, u i * i + Nat.size n.factorial) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 y hodd hw hw0 hM hP
  obtain ⟨S, rfl, hc⟩ := OMA.R_oeis_a178253_R1_H2_R1_H2_R1.decompS y
  rw [← hc] at hw hw0
  have hz : 0 ∈ S := by
    by_contra h0
    have hd : 2 ∣ ∑ i ∈ S, 2 ^ i :=
      Finset.dvd_sum fun i hi => dvd_pow_self 2 (fun h => h0 (h ▸ hi))
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hg : ∃ n : ℕ, 0 < n ∧
      Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) := by
    by_cases h : S.card % 2048 = 0
    · obtain ⟨n, hn, ho⟩ := h1 S.card (by omega) h
      exact ⟨n, hn, (cardOnly S n).mpr ho⟩
    · exact table S hw0 h
  by_cases hall : ∀ n : ℕ, 0 < n →
      Odd (∑ k ∈ S.piAntidiag n, (Nat.digits 2 (Nat.multinomial S k)).sum) →
      ∃ u ∈ S.piAntidiag n, ∃ v ∈ S.piAntidiag n, u ≠ v ∧
        ∑ i ∈ S, u i * i ≤ ∑ i ∈ S, v i * i ∧
        ∑ i ∈ S, v i * i < ∑ i ∈ S, u i * i + Nat.size n.factorial
  · exact h2 S hz hw hw0 hM hP hg hall
  push Not at hall
  obtain ⟨n, hn, ho, hs⟩ := hall
  refine ⟨n, hn, ?_⟩
  rw [OMA.R_oeis_a178253_R1_H2_R1_H2_R1.separatedS S n (Nat.size n.factorial)
    (Nat.lt_size_self _) ?_]
  · exact ho
  · intro u hu v hv huv
    rcases Nat.le_total (∑ i ∈ S, u i * i) (∑ i ∈ S, v i * i) with hle | hle
    · exact Or.inl (hs u hu v hv huv hle)
    · exact Or.inr (hs v hv u hu huv.symm hle)

end OMA.R_oeis_a178253_R1_H2_R1_H2_R1_H1_R1
