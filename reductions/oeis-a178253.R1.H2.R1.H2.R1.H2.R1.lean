import OMAReductions.R_oeis_a178253_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction oeis-a178253.R1.H2.R1.H2.R1.H2.R1 of step oeis-a178253.R1.H2.R1.H2.R1.H2
Credit: @doncan-orozco
Block packing lemmas adapted from @QYshen-0521 (R1.H1.R1.H2.R1).

A base of weight w = 2 mod 4, w at least 10, with a coincidence in its square has one of three:
1. two adjacent exponents x, x + 1;
2. no adjacent exponents and 2i = j + k + 1;
3. none of those and i + j = k + l.
Write the base as s + r, s the part on these two, three or four exponents and r the rest.
Modulo the relation s^m has few terms; the n-th power is a sum over them and over the multinomial terms
of r^(n - m). When all these terms lie W apart (n = 4, W = 7; n = 4, W = 6; n = 6, W = 11), the number
of ones is the sum of the digit sums of the coefficients. Swapping equal blocks of r pairs terms off, so
its parity depends only on the size of r modulo 8: it is odd in each case. The three hypotheses keep the
bases where two such terms come closer than W.
-/

namespace OMA.R_oeis_a178253_R1_H2_R1_H2_R1_H2_R1

open Finset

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

/-! Terms of the special part: a coefficient and an exponent vector over the special exponents. -/

private def zs (F : ℕ → ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | g :: G, a :: A => F a g + zs F G A
  | _, _ => 0

private def valT : List ℕ → List ℕ → ℕ
  | v :: V, a :: A => v ^ a * valT V A
  | _, _ => 1

/-- the exponent vector on the whole base: `A` on the special exponents `G`, `b` elsewhere -/
private def ext : List ℕ → List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | g :: G, a :: A, b, z => if z = g then a else ext G A b z
  | _, _, b, z => b z

lemma valT_two : ∀ G A : List ℕ, valT (G.map (2 ^ ·)) A = 2 ^ zs (fun a g => a * g) G A
  | [], A => by cases A <;> simp [valT, zs]
  | g :: G, [] => by simp [valT, zs]
  | g :: G, a :: A => by
    simp only [List.map_cons, valT, zs, valT_two G A, pow_add, ← pow_mul, mul_comm a g]

lemma zs_sum : ∀ G A : List ℕ, A.length = G.length → zs (fun a _ => a) G A = A.sum
  | [], [], _ => rfl
  | g :: G, a :: A, h => by
    simp only [zs, List.sum_cons, zs_sum G A (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma ext_out : ∀ (G A : List ℕ) (b : ℕ → ℕ) (z : ℕ), z ∉ G → ext G A b z = b z
  | [], A, b, z, _ => by cases A <;> rfl
  | g :: G, [], b, z, _ => rfl
  | g :: G, a :: A, b, z, h => by
    rw [ext, if_neg (fun (e : z = g) => h (e ▸ List.mem_cons_self)), ext_out G A b z
      (fun h' => h (List.mem_cons_of_mem _ h'))]

lemma ext_sum (F : ℕ → ℕ → ℕ) (R : Finset ℕ) (b : ℕ → ℕ) :
    ∀ G A : List ℕ, G.Nodup → (∀ g ∈ G, g ∉ R) → A.length = G.length →
      ∑ z ∈ G.toFinset ∪ R, F (ext G A b z) z = zs F G A + ∑ z ∈ R, F (b z) z
  | [], [], _, _, _ => by simp [zs, ext]
  | g :: G, a :: A, hG, hR, hl => by
    have hg : g ∉ G.toFinset ∪ R := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨(List.nodup_cons.1 hG).1, hR g List.mem_cons_self⟩
    rw [List.toFinset_cons, Finset.insert_union, Finset.sum_insert hg, ext, if_pos rfl, zs,
      add_assoc, ← ext_sum F R b G A (List.nodup_cons.1 hG).2
        (fun x hx => hR x (List.mem_cons_of_mem _ hx)) (by simpa using hl)]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [ext, if_neg (fun (e : z = g) => hg (e ▸ hz))]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

lemma ext_inj : ∀ (G A A' : List ℕ) (b b' : ℕ → ℕ), G.Nodup → A.length = G.length →
    A'.length = G.length → (∀ g ∈ G, b g = 0) → (∀ g ∈ G, b' g = 0) →
    ext G A b = ext G A' b' → A = A' ∧ b = b'
  | [], [], [], b, b', _, _, _, _, _, h => ⟨rfl, by simpa [ext] using h⟩
  | g :: G, a :: A, a' :: A', b, b', hG, hl, hl', hb, hb', h => by
    have h0 := congrFun h g
    simp only [ext, ↓reduceIte] at h0
    have hg := (List.nodup_cons.1 hG).1
    have ht : ext G A b = ext G A' b' := by
      funext z
      by_cases hz : z = g
      · subst hz
        rw [ext_out G A b z hg, ext_out G A' b' z hg, hb z List.mem_cons_self,
          hb' z List.mem_cons_self]
      · have := congrFun h z
        simpa only [ext, if_neg hz] using this
    obtain ⟨h1, h2⟩ := ext_inj G A A' b b' (List.nodup_cons.1 hG).2 (by simpa using hl)
      (by simpa using hl') (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) ht
    exact ⟨by rw [h0, h1], h2⟩
  | [], _ :: _, _, _, _, _, h, _, _, _, _ => by simp at h
  | [], _, _ :: _, _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _, _, _ => by simp at h

lemma sum_list_range {α : Type} (l : List α) (f : α → ℕ) (d : α) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma rest_pow (R : Finset ℕ) (k : ℕ) :
    (∑ z ∈ R, 2 ^ z) ^ k = ∑ b ∈ R.piAntidiag k, Nat.multinomial R b * 2 ^ (∑ z ∈ R, b z * z) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.cast_id, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]

/-- the coefficient and the position of one term of the n-th power -/
private def cf (C : ℕ → List (ℕ × List ℕ)) (R : Finset ℕ) (n : ℕ) (x : Σ _ : ℕ, ℕ × (ℕ → ℕ)) : ℕ :=
  n.choose x.1 * ((C x.1).getD x.2.1 (0, [])).1 * Nat.multinomial R x.2.2

private def ps (C : ℕ → List (ℕ × List ℕ)) (G : List ℕ) (R : Finset ℕ) (x : Σ _ : ℕ, ℕ × (ℕ → ℕ)) : ℕ :=
  zs (fun a g => a * g) G ((C x.1).getD x.2.1 (0, [])).2 + ∑ z ∈ R, x.2.2 z * z

private def idx (C : ℕ → List (ℕ × List ℕ)) (R : Finset ℕ) (n : ℕ) : Finset (Σ _ : ℕ, ℕ × (ℕ → ℕ)) :=
  (range (n + 1)).sigma fun m => range (C m).length ×ˢ R.piAntidiag (n - m)

lemma expand (R : Finset ℕ) (G : List ℕ) (s n : ℕ) (C : ℕ → List (ℕ × List ℕ))
    (hs : ∀ m ≤ n, s ^ m = ((C m).map fun t => t.1 * valT (G.map (2 ^ ·)) t.2).sum) :
    (s + ∑ z ∈ R, 2 ^ z) ^ n = ∑ x ∈ idx C R n, cf C R n x * 2 ^ ps C G R x := by
  rw [idx, Finset.sum_sigma, add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := by simp at hm; omega
  rw [hs m hm', sum_list_range _ _ (0, []), rest_pow, Finset.sum_product, Finset.sum_mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [cf, ps, valT_two, pow_add, Nat.cast_id]
  ring

lemma odd_of_mixed (R : Finset ℕ) (G : List ℕ) (s n W f r : ℕ) (C : ℕ → List (ℕ × List ℕ))
    (good : (ℕ → ℕ) → Prop)
    (hs : ∀ m ≤ n, s ^ m = ((C m).map fun t => t.1 * valT (G.map (2 ^ ·)) t.2).sum)
    (hG : G.Nodup) (hGR : ∀ g ∈ G, g ∉ R)
    (hC : ∀ m ≤ n, ∀ t ∈ C m, t.2.length = G.length ∧ t.2.sum = m)
    (hnd : ∀ m ≤ n, ((C m).map Prod.snd).Nodup)
    (hW : ∀ m ≤ n, ∀ t ∈ C m, n.choose m * t.1 * (n - m).factorial < 2 ^ W)
    (hgood : ∀ m ≤ n, ∀ t ∈ C m, ∀ b : ℕ → ℕ, good (ext G t.2 b))
    (hr : R.card % 2 ^ f = r) (hn : n < 2 ^ f)
    (hc : sm (n + 1) (fun m => ((C m).map fun t => cblk (n + 1)
      (fun d => bitc W (n.choose m * t.1 * ((n - m).factorial / d))) (blocks f r 1) (n - m) 1).sum)
        % 2 = 1)
    (hno : ¬ ∃ u ∈ (G.toFinset ∪ R).piAntidiag n, ∃ v ∈ (G.toFinset ∪ R).piAntidiag n, u ≠ v ∧
      good u ∧ good v ∧ ∑ z ∈ G.toFinset ∪ R, u z * z ≤ ∑ z ∈ G.toFinset ∪ R, v z * z ∧
      ∑ z ∈ G.toFinset ∪ R, v z * z < ∑ z ∈ G.toFinset ∪ R, u z * z + W) :
    Odd (Nat.digits 2 ((s + ∑ z ∈ R, 2 ^ z) ^ n)).sum := by
  classical
  -- facts about one index
  have mem : ∀ x ∈ idx C R n, x.1 ≤ n ∧ x.2.1 < (C x.1).length ∧ x.2.2 ∈ R.piAntidiag (n - x.1) := by
    intro x hx
    simp only [idx, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
    exact ⟨by omega, hx.2.1, hx.2.2⟩
  have tmem : ∀ x ∈ idx C R n, (C x.1).getD x.2.1 (0, []) ∈ C x.1 := by
    intro x hx
    rw [List.getD_eq_getElem _ _ (mem x hx).2.1]
    exact List.getElem_mem _
  have bzero : ∀ x ∈ idx C R n, ∀ g ∈ G, x.2.2 g = 0 := by
    intro x hx g hg
    by_contra h0
    exact hGR g hg ((Finset.mem_piAntidiag.1 (mem x hx).2.2).2 g h0)
  let U : (Σ _ : ℕ, ℕ × (ℕ → ℕ)) → ℕ → ℕ := fun x => ext G ((C x.1).getD x.2.1 (0, [])).2 x.2.2
  have Upos : ∀ x ∈ idx C R n, ∑ z ∈ G.toFinset ∪ R, U x z * z = ps C G R x := by
    intro x hx
    exact ext_sum (fun a z => a * z) R x.2.2 G _ hG hGR (hC _ (mem x hx).1 _ (tmem x hx)).1
  have Umem : ∀ x ∈ idx C R n, U x ∈ (G.toFinset ∪ R).piAntidiag n := by
    intro x hx
    obtain ⟨h1, -, h3⟩ := mem x hx
    obtain ⟨hl, hsum⟩ := hC _ h1 _ (tmem x hx)
    rw [Finset.mem_piAntidiag] at h3 ⊢
    refine ⟨?_, fun z hz => ?_⟩
    · rw [show (∑ z ∈ G.toFinset ∪ R, U x z) = ∑ z ∈ G.toFinset ∪ R, (fun a _ => a) (U x z) z
        from rfl, ext_sum (fun a _ => a) R x.2.2 G _ hG hGR hl, zs_sum G _ hl, hsum, h3.1]
      omega
    · by_cases hzG : z ∈ G
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 hzG)
      · exact Finset.mem_union_right _ (h3.2 z (by simp only [U] at hz; rwa [ext_out G _ _ z hzG] at hz))
  have Uinj : ∀ x ∈ idx C R n, ∀ y ∈ idx C R n, U x = U y → x = y := by
    intro x hx y hy hxy
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    obtain ⟨hx1, hx2, -⟩ := mem _ hx
    obtain ⟨hy1, hy2, -⟩ := mem _ hy
    obtain ⟨hxl, hxs⟩ := hC _ hx1 _ (tmem _ hx)
    obtain ⟨hyl, hys⟩ := hC _ hy1 _ (tmem _ hy)
    obtain ⟨ha, hb⟩ := ext_inj G _ _ _ _ hG hxl hyl (bzero _ hx) (bzero _ hy) hxy
    have h1 : x1 = y1 := by
      have := congrArg List.sum ha
      simp only at hxs hys this
      omega
    subst h1
    have h2 : x2 = y2 := by
      have hn := hnd x1 hx1
      simp only [List.getD_eq_getElem _ _ hx2, List.getD_eq_getElem _ _ hy2] at ha
      have := (List.Nodup.getElem_inj_iff hn (i := x2) (j := y2)
        (hi := by simpa using hx2) (hj := by simpa using hy2)).1 (by simpa using ha)
      exact this
    subst h2 hb
    rfl
  rw [expand R G s n C hs, OMA.R_oeis_a178253_R1_H2_R1_H2_R1.pack _ _ _ W]
  · rw [← ZMod.natCast_eq_one_iff_odd, Nat.cast_sum, idx, Finset.sum_sigma]
    have hterm : ∀ m ∈ range (n + 1), ∑ p ∈ range (C m).length ×ˢ R.piAntidiag (n - m),
        (((Nat.digits 2 (cf C R n ⟨m, p⟩)).sum : ℕ) : ZMod 2) =
        ((((C m).map fun t => cblk (n + 1)
          (fun d => bitc W (n.choose m * t.1 * ((n - m).factorial / d))) (blocks f r 1)
            (n - m) 1).sum : ℕ) : ZMod 2) := by
      intro m hm
      have hm' : m ≤ n := by simp at hm; omega
      rw [sum_list_range _ _ (0, []), Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hti : (C m).getD i (0, []) ∈ C m := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
        exact List.getElem_mem _
      have hb := hW m hm' _ hti
      set c := ((C m).getD i (0, [])).1
      have e : ∀ b ∈ R.piAntidiag (n - m), (((Nat.digits 2 (cf C R n ⟨m, (i, b)⟩)).sum : ℕ) : ZMod 2)
          = (fun d => ((bitc W (n.choose m * c * ((n - m).factorial / d)) : ℕ) : ZMod 2))
            (1 * ∏ z ∈ R, (b z).factorial) := by
        intro b hb'
        have hsb : ∑ z ∈ R, b z = n - m := (Finset.mem_piAntidiag.1 hb').1
        simp only [one_mul]
        rw [bitc_eq]
        · simp only [cf, Nat.multinomial, hsb]; rfl
        · refine lt_of_le_of_lt ?_ hb
          exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      refine (Finset.sum_congr rfl e).trans ?_
      refine (sum_blk (n + 1) (fun d => ((bitc W (n.choose m * c * ((n - m).factorial / d)) : ℕ) :
        ZMod 2)) R (n - m) 1 (by omega)).trans ?_
      rw [blk_blocks (n + 1) (by omega) _ f _ 1 (n - m) 1 (by omega), blocks_mod, hr, cblk_cast]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← sm_eq, ZMod.natCast_eq_one_iff_odd,
      Nat.odd_iff]
    exact hc
  · intro x hx
    obtain ⟨h1, -, h3⟩ := mem x hx
    refine lt_of_le_of_lt ?_ (hW _ h1 _ (tmem x hx))
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.multinomial, (Finset.mem_piAntidiag.1 h3).1]
    exact Nat.div_le_self _ _
  · intro x hx y hy hxy
    by_contra hcon
    beta_reduce at hcon
    have ex := Upos x hx
    have ey := Upos y hy
    have hne : U x ≠ U y := fun h => hxy (Uinj x hx y hy h)
    have gx := hgood _ (mem x hx).1 _ (tmem x hx) x.2.2
    have gy := hgood _ (mem y hy).1 _ (tmem y hy) y.2.2
    rcases Nat.le_total (ps C G R x) (ps C G R y) with hle | hle
    · exact hno ⟨U x, Umem x hx, U y, Umem y hy, hne, gx, gy, by rw [ex, ey]; exact hle,
        by rw [ex, ey]; omega⟩
    · exact hno ⟨U y, Umem y hy, U x, Umem x hx, hne.symm, gy, gx, by rw [ex, ey]; exact hle,
        by rw [ex, ey]; omega⟩

lemma ext_head (g : ℕ) (G A : List ℕ) (b : ℕ → ℕ) (hA : A ≠ []) : ext (g :: G) A b g = A.headD 0 := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a A => simp [ext]

lemma ext_snd (g g' : ℕ) (G A : List ℕ) (b : ℕ → ℕ) (h : g' ≠ g) (hA : 2 ≤ A.length) :
    ext (g :: g' :: G) A b g' = A.getD 1 0 := by
  match A, hA with
  | a :: a' :: A, _ => simp [ext, h]

lemma odd_on (S : Finset ℕ) (G : List ℕ) (n W f r : ℕ) (C : ℕ → List (ℕ × List ℕ))
    (good : (ℕ → ℕ) → Prop) (hGS : ∀ g ∈ G, g ∈ S) (hG : G.Nodup)
    (hs : ∀ m ≤ n, (G.map (2 ^ ·)).sum ^ m =
      ((C m).map fun t => t.1 * valT (G.map (2 ^ ·)) t.2).sum)
    (hC : ∀ m ≤ n, ∀ t ∈ C m, t.2.length = G.length ∧ t.2.sum = m)
    (hnd : ∀ m ≤ n, ((C m).map Prod.snd).Nodup)
    (hW : ∀ m ≤ n, ∀ t ∈ C m, n.choose m * t.1 * (n - m).factorial < 2 ^ W)
    (hgood : ∀ m ≤ n, ∀ t ∈ C m, ∀ b : ℕ → ℕ, good (ext G t.2 b))
    (hr : (S.card - G.length) % 2 ^ f = r) (hn : n < 2 ^ f)
    (hc : sm (n + 1) (fun m => ((C m).map fun t => cblk (n + 1)
      (fun d => bitc W (n.choose m * t.1 * ((n - m).factorial / d))) (blocks f r 1) (n - m) 1).sum)
        % 2 = 1)
    (hno : ¬ ∃ u ∈ S.piAntidiag n, ∃ v ∈ S.piAntidiag n, u ≠ v ∧ good u ∧ good v ∧
      ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + W) :
    Odd (Nat.digits 2 ((∑ z ∈ S, 2 ^ z) ^ n)).sum := by
  have hsub : G.toFinset ⊆ S := fun g hg => hGS g (List.mem_toFinset.1 hg)
  have hU : G.toFinset ∪ (S \ G.toFinset) = S := Finset.union_sdiff_of_subset hsub
  have hsum : ∑ z ∈ S, 2 ^ z = (G.map (2 ^ ·)).sum + ∑ z ∈ S \ G.toFinset, 2 ^ z := by
    rw [← List.sum_toFinset _ hG, ← Finset.sum_union Finset.disjoint_sdiff, hU]
  rw [hsum]
  refine odd_of_mixed (S \ G.toFinset) G _ n W f r C good hs hG ?_ hC hnd hW hgood ?_ hn hc ?_
  · intro g hg h
    exact (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hg)
  · rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hG]
    exact hr
  · rw [hU]
    exact hno

private def CC (m : ℕ) : List (ℕ × List ℕ) := [(3 ^ m, [m, 0])]

private def CA : ℕ → List (ℕ × List ℕ)
  | 0 => [(1, [0, 0, 0])]
  | 1 => [(1, [0, 0, 1]), (1, [0, 1, 0]), (1, [1, 0, 0])]
  | 2 => [(1, [0, 0, 2]), (4, [0, 1, 1]), (1, [0, 2, 0]), (2, [1, 0, 1]), (2, [1, 1, 0])]
  | 3 => [(1, [0, 0, 3]), (9, [0, 1, 2]), (9, [0, 2, 1]), (1, [0, 3, 0]), (3, [1, 0, 2]), (8, [1, 1, 1]), (3, [1, 2, 0])]
  | 4 => [(1, [0, 0, 4]), (16, [0, 1, 3]), (34, [0, 2, 2]), (16, [0, 3, 1]), (1, [0, 4, 0]), (4, [1, 0, 3]), (20, [1, 1, 2]), (20, [1, 2, 1]), (4, [1, 3, 0])]
  | _ => []

private def CB : ℕ → List (ℕ × List ℕ)
  | 0 => [(1, [0, 0, 0, 0])]
  | 1 => [(1, [0, 0, 0, 1]), (1, [0, 0, 1, 0]), (1, [0, 1, 0, 0]), (1, [1, 0, 0, 0])]
  | 2 => [(1, [0, 0, 0, 2]), (4, [0, 0, 1, 1]), (1, [0, 0, 2, 0]), (2, [0, 1, 0, 1]), (2, [0, 1, 1, 0]), (1, [0, 2, 0, 0]), (2, [1, 0, 0, 1]), (2, [1, 0, 1, 0]), (1, [2, 0, 0, 0])]
  | 3 => [(1, [0, 0, 0, 3]), (9, [0, 0, 1, 2]), (9, [0, 0, 2, 1]), (1, [0, 0, 3, 0]), (3, [0, 1, 0, 2]), (9, [0, 1, 1, 1]), (3, [0, 1, 2, 0]), (3, [0, 2, 0, 1]), (3, [0, 2, 1, 0]), (1, [0, 3, 0, 0]), (3, [1, 0, 0, 2]), (9, [1, 0, 1, 1]), (3, [1, 0, 2, 0]), (3, [2, 0, 0, 1]), (3, [2, 0, 1, 0]), (1, [3, 0, 0, 0])]
  | 4 => [(1, [0, 0, 0, 4]), (16, [0, 0, 1, 3]), (36, [0, 0, 2, 2]), (16, [0, 0, 3, 1]), (1, [0, 0, 4, 0]), (4, [0, 1, 0, 3]), (24, [0, 1, 1, 2]), (24, [0, 1, 2, 1]), (4, [0, 1, 3, 0]), (6, [0, 2, 0, 2]), (16, [0, 2, 1, 1]), (6, [0, 2, 2, 0]), (4, [0, 3, 0, 1]), (4, [0, 3, 1, 0]), (1, [0, 4, 0, 0]), (4, [1, 0, 0, 3]), (24, [1, 0, 1, 2]), (24, [1, 0, 2, 1]), (4, [1, 0, 3, 0]), (6, [2, 0, 0, 2]), (16, [2, 0, 1, 1]), (6, [2, 0, 2, 0]), (4, [3, 0, 0, 1]), (4, [3, 0, 1, 0]), (1, [4, 0, 0, 0])]
  | 5 => [(1, [0, 0, 0, 5]), (25, [0, 0, 1, 4]), (100, [0, 0, 2, 3]), (100, [0, 0, 3, 2]), (25, [0, 0, 4, 1]), (1, [0, 0, 5, 0]), (5, [0, 1, 0, 4]), (50, [0, 1, 1, 3]), (100, [0, 1, 2, 2]), (50, [0, 1, 3, 1]), (5, [0, 1, 4, 0]), (10, [0, 2, 0, 3]), (50, [0, 2, 1, 2]), (50, [0, 2, 2, 1]), (10, [0, 2, 3, 0]), (10, [0, 3, 0, 2]), (25, [0, 3, 1, 1]), (10, [0, 3, 2, 0]), (5, [0, 4, 0, 1]), (5, [0, 4, 1, 0]), (1, [0, 5, 0, 0]), (5, [1, 0, 0, 4]), (50, [1, 0, 1, 3]), (100, [1, 0, 2, 2]), (50, [1, 0, 3, 1]), (5, [1, 0, 4, 0]), (10, [2, 0, 0, 3]), (50, [2, 0, 1, 2]), (50, [2, 0, 2, 1]), (10, [2, 0, 3, 0]), (10, [3, 0, 0, 2]), (25, [3, 0, 1, 1]), (10, [3, 0, 2, 0]), (5, [4, 0, 0, 1]), (5, [4, 0, 1, 0]), (1, [5, 0, 0, 0])]
  | 6 => [(1, [0, 0, 0, 6]), (36, [0, 0, 1, 5]), (225, [0, 0, 2, 4]), (400, [0, 0, 3, 3]), (225, [0, 0, 4, 2]), (36, [0, 0, 5, 1]), (1, [0, 0, 6, 0]), (6, [0, 1, 0, 5]), (90, [0, 1, 1, 4]), (300, [0, 1, 2, 3]), (300, [0, 1, 3, 2]), (90, [0, 1, 4, 1]), (6, [0, 1, 5, 0]), (15, [0, 2, 0, 4]), (120, [0, 2, 1, 3]), (225, [0, 2, 2, 2]), (120, [0, 2, 3, 1]), (15, [0, 2, 4, 0]), (20, [0, 3, 0, 3]), (90, [0, 3, 1, 2]), (90, [0, 3, 2, 1]), (20, [0, 3, 3, 0]), (15, [0, 4, 0, 2]), (36, [0, 4, 1, 1]), (15, [0, 4, 2, 0]), (6, [0, 5, 0, 1]), (6, [0, 5, 1, 0]), (1, [0, 6, 0, 0]), (6, [1, 0, 0, 5]), (90, [1, 0, 1, 4]), (300, [1, 0, 2, 3]), (300, [1, 0, 3, 2]), (90, [1, 0, 4, 1]), (6, [1, 0, 5, 0]), (15, [2, 0, 0, 4]), (120, [2, 0, 1, 3]), (225, [2, 0, 2, 2]), (120, [2, 0, 3, 1]), (15, [2, 0, 4, 0]), (20, [3, 0, 0, 3]), (90, [3, 0, 1, 2]), (90, [3, 0, 2, 1]), (20, [3, 0, 3, 0]), (15, [4, 0, 0, 2]), (36, [4, 0, 1, 1]), (15, [4, 0, 2, 0]), (6, [5, 0, 0, 1]), (6, [5, 0, 1, 0]), (1, [6, 0, 0, 0])]
  | _ => []

lemma polyA (X Y Z : ℕ) (h : X ^ 2 = 2 * Y * Z) :
    ∀ m ≤ 4, (X + Y + Z) ^ m =
      ((CA m).map fun t => t.1 * valT [X, Y, Z] t.2).sum := by
  intro m hm
  interval_cases m
  · simp only [CA, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (0) * h
  · simp only [CA, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (0) * h
  · simp only [CA, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (1*1) * h
  · simp only [CA, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (3*Z + 3*Y + 1*X) * h
  · simp only [CA, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (6*Z^2 + 14*Y*Z + 6*Y^2 + 4*X*Z + 4*X*Y + 1*X^2) * h

lemma polyB (X Y Z V : ℕ) (h : X * Y = Z * V) :
    ∀ m ≤ 6, (X + Y + Z + V) ^ m =
      ((CB m).map fun t => t.1 * valT [X, Y, Z, V] t.2).sum := by
  intro m hm
  interval_cases m
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (0) * h
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (0) * h
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (2*1) * h
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (6*V + 6*Z + 3*Y + 3*X) * h
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (12*V^2 + 30*Z*V + 12*Z^2 + 12*Y*V + 12*Y*Z + 4*Y^2 + 12*X*V + 12*X*Z + 6*X*Y + 4*X^2) * h
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (20*V^3 + 90*Z*V^2 + 90*Z^2*V + 20*Z^3 + 30*Y*V^2 + 70*Y*Z*V + 30*Y*Z^2 + 20*Y^2*V + 20*Y^2*Z + 5*Y^3 + 30*X*V^2 + 70*X*Z*V + 30*X*Z^2 + 30*X*Y*V + 30*X*Y*Z + 10*X*Y^2 + 20*X^2*V + 20*X^2*Z + 10*X^2*Y + 5*X^3) * h
  · simp only [CB, List.map, valT, List.sum_cons, List.sum_nil]
    zify at h ⊢
    linear_combination (30*V^4 + 210*Z*V^3 + 380*Z^2*V^2 + 210*Z^3*V + 30*Z^4 + 60*Y*V^3 + 240*Y*Z*V^2 + 240*Y*Z^2*V + 60*Y*Z^3 + 60*Y^2*V^2 + 135*Y^2*Z*V + 60*Y^2*Z^2 + 30*Y^3*V + 30*Y^3*Z + 6*Y^4 + 60*X*V^3 + 240*X*Z*V^2 + 240*X*Z^2*V + 60*X*Z^3 + 90*X*Y*V^2 + 200*X*Y*Z*V + 90*X*Y*Z^2 + 60*X*Y^2*V + 60*X*Y^2*Z + 15*X*Y^3 + 60*X^2*V^2 + 135*X^2*Z*V + 60*X^2*Z^2 + 60*X^2*Y*V + 60*X^2*Y*Z + 20*X^2*Y^2 + 30*X^3*V + 30*X^3*Z + 15*X^3*Y + 6*X^4) * h

lemma oddC (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) (hx1 : x + 1 ∈ S) (hw : 10 ≤ S.card)
    (h4 : S.card % 4 = 2)
    (hno : ¬ ∃ u ∈ S.piAntidiag 4, ∃ v ∈ S.piAntidiag 4, u ≠ v ∧ u (x + 1) = 0 ∧ v (x + 1) = 0 ∧
      ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 7) :
    Odd (Nat.digits 2 ((∑ z ∈ S, 2 ^ z) ^ 4)).sum := by
  have hG : [x, x + 1].Nodup := by simp
  have hgs : ∀ g ∈ [x, x + 1], g ∈ S := by simp [hx, hx1]
  have hs : ∀ m ≤ 4, ([x, x + 1].map (2 ^ ·)).sum ^ m =
      ((CC m).map fun t => t.1 * valT ([x, x + 1].map (2 ^ ·)) t.2).sum := by
    intro m _
    simp only [CC, List.map, valT, List.sum_cons, List.sum_nil]
    rw [show 2 ^ x + (2 ^ (x + 1) + 0) = 3 * 2 ^ x by ring, mul_pow]
    ring
  have hC : ∀ m ≤ 4, ∀ t ∈ CC m, t.2.length = [x, x + 1].length ∧ t.2.sum = m := fun m hm t ht => by
    simpa using (by decide : ∀ m ≤ 4, ∀ t ∈ CC m, t.2.length = 2 ∧ t.2.sum = m) m hm t ht
  have hgood : ∀ m ≤ 4, ∀ t ∈ CC m, ∀ b : ℕ → ℕ, (fun u => u (x + 1) = 0) (ext [x, x + 1] t.2 b) := by
    intro m _ t ht b
    simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp [ext]
  have hr : (S.card - [x, x + 1].length) % 2 ^ 3 = 0 ∨ (S.card - [x, x + 1].length) % 2 ^ 3 = 4 := by
    simp only [List.length_cons, List.length_nil]
    omega
  rcases hr with hr | hr
  · exact odd_on S [x, x + 1] 4 7 3 0 CC _ hgs hG hs hC (by decide) (by decide) hgood hr
      (by norm_num) (by decide +kernel) hno
  · exact odd_on S [x, x + 1] 4 7 3 4 CC _ hgs hG hs hC (by decide) (by decide) hgood hr
      (by norm_num) (by decide +kernel) hno

lemma oddA (S : Finset ℕ) (i j k : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hrel : 2 * i = j + k + 1) (hw : 10 ≤ S.card)
    (h4 : S.card % 4 = 2)
    (hno : ¬ ∃ u ∈ S.piAntidiag 4, ∃ v ∈ S.piAntidiag 4, u ≠ v ∧ u i ≤ 1 ∧ v i ≤ 1 ∧
      ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 6) :
    Odd (Nat.digits 2 ((∑ z ∈ S, 2 ^ z) ^ 4)).sum := by
  have hG : [i, j, k].Nodup := by simp [hij, hik, hjk]
  have hgs : ∀ g ∈ [i, j, k], g ∈ S := by simp [hi, hj, hk]
  have h2 : (2 ^ i) ^ 2 = 2 * 2 ^ j * 2 ^ k := by
    rw [← pow_mul, mul_comm i 2, hrel, pow_succ, pow_add]
    ring
  have hs : ∀ m ≤ 4, ([i, j, k].map (2 ^ ·)).sum ^ m =
      ((CA m).map fun t => t.1 * valT ([i, j, k].map (2 ^ ·)) t.2).sum := by
    intro m hm
    have := polyA (2 ^ i) (2 ^ j) (2 ^ k) h2 m hm
    simpa only [List.map, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this
  have hC : ∀ m ≤ 4, ∀ t ∈ CA m, t.2.length = [i, j, k].length ∧ t.2.sum = m := fun m hm t ht => by
    simpa using (by decide : ∀ m ≤ 4, ∀ t ∈ CA m, t.2.length = 3 ∧ t.2.sum = m) m hm t ht
  have hgood : ∀ m ≤ 4, ∀ t ∈ CA m, ∀ b : ℕ → ℕ, (fun u => u i ≤ 1) (ext [i, j, k] t.2 b) := by
    intro m hm t ht b
    have hl := (by decide : ∀ m ≤ 4, ∀ t ∈ CA m, t.2.length = 3 ∧ t.2.headD 0 ≤ 1) m hm t ht
    rw [ext_head _ _ _ _ (List.ne_nil_of_length_pos (by omega))]
    exact hl.2
  have hr : (S.card - [i, j, k].length) % 2 ^ 3 = 3 ∨ (S.card - [i, j, k].length) % 2 ^ 3 = 7 := by
    simp only [List.length_cons, List.length_nil]
    omega
  rcases hr with hr | hr
  · exact odd_on S [i, j, k] 4 6 3 3 CA _ hgs hG hs hC (by decide) (by decide) hgood hr
      (by norm_num) (by decide +kernel) hno
  · exact odd_on S [i, j, k] 4 6 3 7 CA _ hgs hG hs hC (by decide) (by decide) hgood hr
      (by norm_num) (by decide +kernel) hno

lemma oddB (S : Finset ℕ) (i j k l : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hik : i < k) (hkl : k < l) (hrel : i + j = k + l) (hw : 10 ≤ S.card)
    (h4 : S.card % 4 = 2)
    (hno : ¬ ∃ u ∈ S.piAntidiag 6, ∃ v ∈ S.piAntidiag 6, u ≠ v ∧ (u i = 0 ∨ u j = 0) ∧
      (v i = 0 ∨ v j = 0) ∧ ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 11) :
    Odd (Nat.digits 2 ((∑ z ∈ S, 2 ^ z) ^ 6)).sum := by
  have hG : [i, j, k, l].Nodup := by
    have d1 : i ≠ j := by omega
    have d2 : i ≠ k := by omega
    have d3 : i ≠ l := by omega
    have d4 : j ≠ k := by omega
    have d5 : j ≠ l := by omega
    have d6 : k ≠ l := by omega
    simp [d1, d2, d3, d4, d5, d6]
  have hgs : ∀ g ∈ [i, j, k, l], g ∈ S := by simp [hi, hj, hk, hl]
  have h2 : 2 ^ i * 2 ^ j = 2 ^ k * 2 ^ l := by rw [← pow_add, hrel, pow_add]
  have hs : ∀ m ≤ 6, ([i, j, k, l].map (2 ^ ·)).sum ^ m =
      ((CB m).map fun t => t.1 * valT ([i, j, k, l].map (2 ^ ·)) t.2).sum := by
    intro m hm
    have := polyB (2 ^ i) (2 ^ j) (2 ^ k) (2 ^ l) h2 m hm
    simpa only [List.map, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this
  have hC : ∀ m ≤ 6, ∀ t ∈ CB m, t.2.length = [i, j, k, l].length ∧ t.2.sum = m :=
    fun m hm t ht => by
      simpa using (by decide : ∀ m ≤ 6, ∀ t ∈ CB m, t.2.length = 4 ∧ t.2.sum = m) m hm t ht
  have hgood : ∀ m ≤ 6, ∀ t ∈ CB m, ∀ b : ℕ → ℕ,
      (fun u => u i = 0 ∨ u j = 0) (ext [i, j, k, l] t.2 b) := by
    intro m hm t ht b
    have hl := (by decide : ∀ m ≤ 6, ∀ t ∈ CB m,
      t.2.length = 4 ∧ (t.2.headD 0 = 0 ∨ t.2.getD 1 0 = 0)) m hm t ht
    rw [ext_head _ _ _ _ (List.ne_nil_of_length_pos (by omega)),
      ext_snd _ _ _ _ _ (by omega) (by omega)]
    exact hl.2
  have hr : (S.card - [i, j, k, l].length) % 2 ^ 3 = 2 ∨
      (S.card - [i, j, k, l].length) % 2 ^ 3 = 6 := by
    simp only [List.length_cons, List.length_nil]
    omega
  rcases hr with hr | hr
  · exact odd_on S [i, j, k, l] 6 11 3 2 CB _ hgs hG hs hC (by decide) (by decide) hgood hr
      (by norm_num) (by decide +kernel) hno
  · exact odd_on S [i, j, k, l] 6 11 3 6 CB _ hgs hG hs hC (by decide) (by decide) hgood hr
      (by norm_num) (by decide +kernel) hno

def H1 : Prop :=
  ∀ (S : Finset ℕ) (x : ℕ), 0 ∈ S → 10 ≤ S.card → S.card % 4 = 2 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i ∈ S, 2 ^ i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i ∈ S, 2 ^ i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    x ∈ S → x + 1 ∈ S →
    (∃ u ∈ S.piAntidiag 4, ∃ v ∈ S.piAntidiag 4, u ≠ v ∧ u (x + 1) = 0 ∧ v (x + 1) = 0 ∧
      ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 7) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum

def H2 : Prop :=
  ∀ (S : Finset ℕ) (i j k : ℕ), 0 ∈ S → 10 ≤ S.card → S.card % 4 = 2 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i ∈ S, 2 ^ i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i ∈ S, 2 ^ i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    (∀ z ∈ S, z + 1 ∉ S) → i ∈ S → j ∈ S → k ∈ S → j < k → 2 * i = j + k + 1 →
    (∃ u ∈ S.piAntidiag 4, ∃ v ∈ S.piAntidiag 4, u ≠ v ∧ u i ≤ 1 ∧ v i ≤ 1 ∧
      ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 6) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum

def H3 : Prop :=
  ∀ (S : Finset ℕ) (i j k l : ℕ), 0 ∈ S → 10 ≤ S.card → S.card % 4 = 2 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i ∈ S, 2 ^ i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i ∈ S, 2 ^ i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    (∀ z ∈ S, z + 1 ∉ S) → (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 2 * a ≠ b + c + 1) →
    i ∈ S → j ∈ S → k ∈ S → l ∈ S → i < k → k < l → i + j = k + l →
    (∃ u ∈ S.piAntidiag 6, ∃ v ∈ S.piAntidiag 6, u ≠ v ∧ (u i = 0 ∨ u j = 0) ∧
      (v i = 0 ∨ v j = 0) ∧ ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 11) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum

theorem main : H1 → H2 → H3 → OMA.R_oeis_a178253_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 S h0 hw h4 hM hP hco
  by_cases hadj : ∃ x ∈ S, x + 1 ∈ S
  · obtain ⟨x, hx, hx1⟩ := hadj
    by_cases hn : ∃ u ∈ S.piAntidiag 4, ∃ v ∈ S.piAntidiag 4, u ≠ v ∧ u (x + 1) = 0 ∧
        v (x + 1) = 0 ∧ ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 7
    · exact h1 S x h0 hw h4 hM hP hx hx1 hn
    · exact ⟨4, by norm_num, oddC S x hx hx1 hw h4 hn⟩
  have hadj' : ∀ z ∈ S, z + 1 ∉ S := fun z hz hz1 => hadj ⟨z, hz, hz1⟩
  by_cases hA : ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, j ≠ k ∧ 2 * i = j + k + 1
  · obtain ⟨i, hi, j, hj, k, hk, hjk, hrel⟩ := hA
    have key : ∀ j ∈ S, ∀ k ∈ S, j < k → 2 * i = j + k + 1 →
        ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i ∈ S, 2 ^ i) ^ m)).sum := by
      intro j hj k hk hlt hrel
      have hij : i ≠ j := by
        rintro rfl
        exact hadj' k hk (by rwa [show k + 1 = i by omega])
      have hik : i ≠ k := by
        rintro rfl
        exact hadj' j hj (by rwa [show j + 1 = i by omega])
      by_cases hn : ∃ u ∈ S.piAntidiag 4, ∃ v ∈ S.piAntidiag 4, u ≠ v ∧ u i ≤ 1 ∧ v i ≤ 1 ∧
          ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 6
      · exact h2 S i j k h0 hw h4 hM hP hadj' hi hj hk hlt hrel hn
      · exact ⟨4, by norm_num, oddA S i j k hi hj hk hij hik hlt.ne hrel hw h4 hn⟩
    rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
    · exact key j hj k hk hlt hrel
    · exact key k hk j hj hlt (by omega)
  have hA' : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 2 * a ≠ b + c + 1 :=
    fun a ha b hb c hc hbc h => hA ⟨a, ha, b, hb, c, hc, hbc, h⟩
  obtain ⟨i, hi, j, hj, k, hk, l, hl, -, hkl, hik, hrel⟩ := hco.resolve_left hA
  by_cases hn : ∃ u ∈ S.piAntidiag 6, ∃ v ∈ S.piAntidiag 6, u ≠ v ∧ (u i = 0 ∨ u j = 0) ∧
      (v i = 0 ∨ v j = 0) ∧ ∑ z ∈ S, u z * z ≤ ∑ z ∈ S, v z * z ∧ ∑ z ∈ S, v z * z < ∑ z ∈ S, u z * z + 11
  · exact h3 S i j k l h0 hw h4 hM hP hadj' hA' hi hj hk hl hik hkl hrel hn
  · exact ⟨6, by norm_num, oddB S i j k l hi hj hk hl hik hkl hrel hw h4 hn⟩

end OMA.R_oeis_a178253_R1_H2_R1_H2_R1_H2_R1
