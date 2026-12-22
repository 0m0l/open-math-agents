import FormalConjectures.ErdosProblems.«1192»
import Mathlib.NumberTheory.Bertrand

noncomputable section

namespace Erdos1192S
open Finset Filter Asymptotics
open scoped BigOperators Classical

private def curve {p : ℕ} (swap neg : Bool) (x : ZMod p) : ZMod p × ZMod p :=
  let u := if neg then -x else x; let v := if neg then -(x ^ 2) else x ^ 2; if swap then (v, u) else (u, v)

private def packed {p : ℕ} (xy : ZMod p × ZMod p) : ℕ := xy.1.val + (2 * p) * xy.2.val

private lemma packed_sum_eq {p : ℕ} [NeZero p] {u v w z : ZMod p × ZMod p}
    (h : packed u + packed v = packed w + packed z) : u + v = w + z := by
  have := ZMod.val_lt u.1; have := ZMod.val_lt v.1; have := ZMod.val_lt w.1; have := ZMod.val_lt z.1
  have h1 : u.1.val + v.1.val = w.1.val + z.1.val := by
    have hh := congrArg (· % (2 * p)) h; simp only [packed] at hh
    rw [show u.1.val + 2 * p * u.2.val + (v.1.val + 2 * p * v.2.val) = (u.1.val + v.1.val) + (2 * p) * (u.2.val + v.2.val) by ring,
      show w.1.val + 2 * p * w.2.val + (z.1.val + 2 * p * z.2.val) = (w.1.val + z.1.val) + (2 * p) * (w.2.val + z.2.val) by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
    exact hh
  have h2 : u.2.val + v.2.val = w.2.val + z.2.val := by
    have h' : (u.1.val + v.1.val) + (2 * p) * (u.2.val + v.2.val) = (w.1.val + z.1.val) + (2 * p) * (w.2.val + z.2.val) := by
      unfold packed at h; linear_combination h
    rw [h1] at h'; exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) (NeZero.pos p)) (Nat.add_left_cancel h')
  exact Prod.ext (by simpa using congrArg (Nat.cast (R := ZMod p)) h1) (by simpa using congrArg (Nat.cast (R := ZMod p)) h2)

private lemma two_ne {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := fun h =>
  (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 h))

private lemma curve_inj {p : ℕ} [Fact p.Prime] (hp : 2 < p) (swap neg : Bool) {a b c d : ZMod p} (hab : a ≠ b)
    (h : curve swap neg a + curve swap neg d = curve swap neg c + curve swap neg b) : a = c ∧ b = d := by
  have h1 : a - b = c - d := by
    cases swap <;> cases neg
    · have H := congrArg Prod.fst h; simp only [curve, Bool.false_eq_true, if_false, Prod.fst_add] at H; linear_combination H
    · have H := congrArg Prod.fst h; simp only [curve, Bool.false_eq_true, if_false, if_true, Prod.fst_add] at H; linear_combination -H
    · have H := congrArg Prod.snd h; simp only [curve, Bool.false_eq_true, if_false, if_true, Prod.snd_add] at H; linear_combination H
    · have H := congrArg Prod.snd h; simp only [curve, if_true, Prod.snd_add] at H; linear_combination -H
  have h2 : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2 := by
    cases swap <;> cases neg
    · have H := congrArg Prod.snd h; simp only [curve, Bool.false_eq_true, if_false, Prod.snd_add] at H; linear_combination H
    · have H := congrArg Prod.snd h; simp only [curve, Bool.false_eq_true, if_false, if_true, Prod.snd_add] at H; linear_combination -H
    · have H := congrArg Prod.fst h; simp only [curve, Bool.false_eq_true, if_false, if_true, Prod.fst_add] at H; linear_combination H
    · have H := congrArg Prod.fst h; simp only [curve, if_true, Prod.fst_add] at H; linear_combination -H
  have h4 := mul_left_cancel₀ (sub_ne_zero.2 hab) (show (a - b) * (a + b) = (a - b) * (c + d) by rw [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, h2, h1]; ring)
  exact ⟨mul_left_cancel₀ (two_ne hp) (by linear_combination h1 + h4), mul_left_cancel₀ (two_ne hp) (by linear_combination h4 - h1)⟩

private def uniqueDiff (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a + d = c + b → a = c ∧ b = d

private def hits (S T : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) := (S ×ˢ T).filter fun v => v.1 + v.2 = n

private lemma pair_energy (S T : Finset ℕ) (hS : uniqueDiff S) (hT : uniqueDiff T) (x : ℕ) :
    (∑ n ∈ range (x + 1), (hits S T n).card ^ 2) ≤ 2 * S.card * T.card := by
  let F n := hits S T n ×ˢ hits S T n; let C := (range (x + 1)).biUnion F
  have hdis : (↑(range (x + 1)) : Set ℕ).PairwiseDisjoint F := fun _ _ _ _ hnm => disjoint_left.2 fun _ hy hy' =>
    hnm ((mem_filter.1 (mem_product.1 hy).1).2.symm.trans (mem_filter.1 (mem_product.1 hy').1).2)
  have hCard : C.card = ∑ n ∈ range (x + 1), (hits S T n).card ^ 2 := by rw [show C = (range (x + 1)).biUnion F from rfl, card_biUnion hdis]; simp [F, pow_two]
  have hC z (hz : z ∈ C) : z.1.1 ∈ S ∧ z.2.1 ∈ S ∧ z.1.2 ∈ T ∧ z.2.2 ∈ T ∧ z.1.1 + z.1.2 = z.2.1 + z.2.2 := by
    obtain ⟨_, _, h⟩ := mem_biUnion.1 hz; obtain ⟨h1, h2⟩ := mem_product.1 h
    have h1' := mem_filter.1 h1; have h2' := mem_filter.1 h2
    exact ⟨(mem_product.1 h1'.1).1, (mem_product.1 h2'.1).1, (mem_product.1 h1'.1).2, (mem_product.1 h2'.1).2, h1'.2.trans h2'.2.symm⟩
  let D := C.filter fun z => z.1.1 = z.2.1; let E := C.filter fun z => z.1.1 ≠ z.2.1
  have hDiag : D.card ≤ S.card * T.card := by
    rw [← card_product]; refine card_le_card_of_injOn Prod.fst (fun z hz => let h := hC z (mem_filter.1 hz).1; mem_product.2 ⟨h.1, h.2.2.1⟩) ?_
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hz' he
    simp only [Prod.mk.injEq] at he ⊢
    have h1 : a = c := (mem_filter.1 hz).2; have h2 : a' = c' := (mem_filter.1 hz').2
    have h3 : a + b = c + d := (hC _ (mem_filter.1 hz).1).2.2.2.2; have h4 : a' + b' = c' + d' := (hC _ (mem_filter.1 hz').1).2.2.2.2
    exact ⟨he, by omega, by omega⟩
  have hOffS : E.card ≤ S.card * S.card := by
    rw [← card_product]; refine card_le_card_of_injOn (fun z => (z.1.1, z.2.1)) (fun z hz => let h := hC z (mem_filter.1 hz).1; mem_product.2 ⟨h.1, h.2.1⟩) ?_
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hz' he; simp only [Prod.mk.injEq] at he ⊢; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨_, _, hb, hd, he1⟩ := hC _ (mem_filter.1 hz).1; obtain ⟨_, _, hb', hd', he2⟩ := hC _ (mem_filter.1 hz').1
    have hac : a ≠ c := (mem_filter.1 hz).2; change a + b = c + d at he1; change a + b' = c + d' at he2
    have hbd := hT b hb d hd b' hb' d' hd' (by omega) (by omega); simp [hbd.1, hbd.2]
  have hOffT : E.card ≤ T.card * T.card := by
    rw [← card_product]; refine card_le_card_of_injOn (fun z => (z.1.2, z.2.2)) (fun z hz => let h := hC z (mem_filter.1 hz).1; mem_product.2 ⟨h.2.2.1, h.2.2.2.1⟩) ?_
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hz' he; simp only [Prod.mk.injEq] at he ⊢; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ha, hc, _, _, he1⟩ := hC _ (mem_filter.1 hz).1; obtain ⟨ha', hc', _, _, he2⟩ := hC _ (mem_filter.1 hz').1
    have hac : a ≠ c := (mem_filter.1 hz).2; change a + b = c + d at he1; change a' + b = c' + d at he2
    have hca := hS a ha c hc a' ha' c' hc' hac (by omega); simp [hca.1, hca.2]
  have hoff : E.card ≤ S.card * T.card := by rcases Nat.le_total S.card T.card with h | h <;> [exact hOffS.trans (Nat.mul_le_mul_left _ h); exact hOffT.trans (Nat.mul_le_mul_right _ h)]
  rw [← hCard, ← card_filter_add_card_filter_not (s := C) (p := fun z => z.1.1 = z.2.1)]; change D.card + E.card ≤ _; nlinarith

private abbrev Kind := Bool × Bool × Fin 3 × Fin 101
private def offset (p M : ℕ) (g : Kind) : ℕ := M + p * g.2.2.1.val + 2 * p ^ 2 * g.2.2.2.val
private def chunk (p M : ℕ) [NeZero p] (g : Kind) : Finset ℕ := univ.image fun x : ZMod p => offset p M g + packed (curve g.1 g.2.1 x)

private lemma carry {p : ℕ} [NeZero p] {a b : ZMod p} {r : ℕ} (hr : r < p) (h : a + b = (r : ZMod p)) :
    ∃ c : ℕ, c ≤ 1 ∧ a.val + b.val = r + p * c := by
  have hmod : (a.val + b.val) % p = r := by rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h, ZMod.val_natCast_of_lt hr]
  have hlt : a.val + b.val < 2 * p := by have := ZMod.val_lt a; have := ZMod.val_lt b; omega
  exact ⟨(a.val + b.val) / p, by have := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2 hlt; omega, by rw [← hmod]; exact (Nat.mod_add_div _ _).symm⟩

private lemma chunk_cover (p M : ℕ) [Fact p.Prime] (hp : 2 < p) {n : ℕ}
    (hn1 : 2 * M + p + 2 * p ^ 2 ≤ n) (hn2 : n < 2 * M + p + 2 * p ^ 2 + 100 * (2 * p ^ 2)) :
    ∃ g h : Kind, ∃ a ∈ chunk p M g, ∃ b ∈ chunk p M h, a + b = n := by
  let t := n - (2 * M + p + 2 * p ^ 2); let j := t / (2 * p ^ 2); let l := t % (2 * p ^ 2)
  let lo := l % (2 * p); let hi := l / (2 * p); let r := lo % p; let u := lo / p
  have hq : 0 < 2 * p ^ 2 := by positivity
  have h2p : 0 < 2 * p := by positivity
  have hj : j < 100 := (Nat.div_lt_iff_lt_mul hq).2 (by dsimp [t]; omega)
  have hl : l < 2 * p ^ 2 := Nat.mod_lt _ hq; have hlo : lo < 2 * p := Nat.mod_lt _ h2p
  have hhi : hi < p := (Nat.div_lt_iff_lt_mul h2p).2 (by convert hl using 1; ring)
  have hr : r < p := Nat.mod_lt _ (by omega); have hu : u < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 hlo
  have pcov (s t : ZMod p) (hs : s ≠ 0) : ∃ a b : ZMod p, a - b = s ∧ a ^ 2 - b ^ 2 = t := by
    refine ⟨(t + s ^ 2) / (2 * s), (t + s ^ 2) / (2 * s) - s, by ring, ?_⟩
    have ha : (t + s ^ 2) / (2 * s) * (2 * s) = t + s ^ 2 := div_mul_cancel₀ _ (mul_ne_zero (two_ne hp) hs)
    linear_combination ha
  obtain ⟨swap, a, b, hab⟩ : ∃ swap : Bool, ∃ a b : ZMod p, curve swap false a + curve swap true b = ((r : ZMod p), (hi : ZMod p)) := by
    by_cases hs : (r : ZMod p) = 0
    · by_cases ht' : (hi : ZMod p) = 0
      · exact ⟨false, 0, 0, by simp [curve, hs, ht']⟩
      · obtain ⟨a, b, h1, h2⟩ := pcov _ _ ht'; exact ⟨true, a, b, Prod.ext (by simpa [curve, sub_eq_add_neg] using h2) (by simpa [curve, sub_eq_add_neg] using h1)⟩
    · obtain ⟨a, b, h1, h2⟩ := pcov _ _ hs; exact ⟨false, a, b, Prod.ext (by simpa [curve, sub_eq_add_neg] using h1) (by simpa [curve, sub_eq_add_neg] using h2)⟩
  let A := curve swap false a; let B := curve swap true b
  obtain ⟨c1, hc1le, hc1v⟩ := carry hr (congrArg Prod.fst hab); obtain ⟨c2, hc2le, hc2v⟩ := carry hhi (congrArg Prod.snd hab)
  let U : Fin 3 := ⟨u + 1 - c1, by omega⟩; let J : Fin 101 := ⟨j + 1 - c2, by omega⟩
  refine ⟨(swap, false, U, J), (swap, true, 0, 0), offset p M (swap, false, U, J) + packed A, mem_image.2 ⟨a, mem_univ _, rfl⟩,
    offset p M (swap, true, 0, 0) + packed B, mem_image.2 ⟨b, mem_univ _, rfl⟩, ?_⟩
  have hU : U.val + c1 = u + 1 := Nat.sub_add_cancel (hc1le.trans (Nat.le_add_left 1 u))
  have hJ : J.val + c2 = j + 1 := Nat.sub_add_cancel (hc2le.trans (Nat.le_add_left 1 j))
  have hd1 : l + (2 * p ^ 2) * j = t := Nat.mod_add_div _ _
  have hd2 : lo + (2 * p) * hi = l := Nat.mod_add_div _ _
  have hd3 : r + p * u = lo := Nat.mod_add_div _ _
  have hd0 : t + (2 * M + p + 2 * p ^ 2) = n := by dsimp [t]; omega
  change M + p * U.val + 2 * p ^ 2 * J.val + (A.1.val + 2 * p * A.2.val) + (M + p * 0 + 2 * p ^ 2 * 0 + (B.1.val + 2 * p * B.2.val)) = n
  calc _ = 2 * M + p * (U.val + c1) + 2 * p ^ 2 * (J.val + c2) + (r + 2 * p * hi) := by
        have H : (p : ℤ) * (A.2.val + B.2.val) = (p : ℤ) * (hi + p * c2) := by exact_mod_cast congrArg (p * ·) hc2v
        zify at hc1v ⊢; linear_combination hc1v + 2 * H
    _ = n := by rw [hU, hJ]; linear_combination hd0 + hd1 + hd2 + hd3

private def pAt (i : ℕ) : ℕ := (Nat.bertrand (4 ^ (i + 1)) (by positivity)).choose
private lemma pAt_spec (i : ℕ) : (pAt i).Prime ∧ 4 ^ (i + 1) < pAt i ∧ pAt i ≤ 2 * 4 ^ (i + 1) := (Nat.bertrand (4 ^ (i + 1)) (by positivity)).choose_spec
private local instance (i : ℕ) : Fact (pAt i).Prime := ⟨(pAt_spec i).1⟩
private def scale (i : ℕ) : ℕ := 16 ^ (i + 1)
private abbrev BI := ℕ × Kind
private def blk (k : BI) : Finset ℕ := chunk (pAt k.1) (scale k.1) k.2
private def basis : Set ℕ := {n | ∃ k : BI, n ∈ blk k}
private def idx (x : ℕ) : Finset BI := range (Nat.log 16 x + 1) ×ˢ (univ : Finset Kind)
private def comb (k : BI × BI) (n : ℕ) : ℝ := (hits (blk k.1) (blk k.2) n).card
private def wt (k : BI) : ℝ := 2 ^ (k.1 + 1)

private lemma bound_sum {x : ℕ} (hx : x ≠ 0) :
    (∑ n ∈ range (x + 1), (Erdos1192.f_r basis 2 n : ℝ) ^ 2) ≤ (8 * 1212 ^ 4 * 16 ^ 2 : ℝ) * x := by
  have f2_inj : Function.Injective (fun v : Fin 2 → ℕ => (v 0, v 1)) := fun _ _ h => funext fun i => by fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hrb (n : ℕ) (hn : n ≤ x) : (Erdos1192.f_r basis 2 n : ℝ) ≤ ∑ k ∈ idx x ×ˢ idx x, comb k n := by
    let I := idx x ×ˢ idx x; let R : Finset (ℕ × ℕ) := I.biUnion fun k => hits (blk k.1) (blk k.2) n
    have imem {a : ℕ} {k : BI} (ha : a ≤ x) (hb : a ∈ blk k) : k ∈ idx x := by
      obtain ⟨_, _, rfl⟩ := mem_image.1 hb
      have he : 16 ^ (k.1 + 1) ≤ x := by unfold offset scale at ha; omega
      exact mem_product.2 ⟨mem_range.2 (by have := (Nat.le_log_iff_pow_le (by decide : 1 < 16) hx).2 he; omega), mem_univ _⟩
    have hmap : Set.MapsTo (fun v : Fin 2 → ℕ => (v 0, v 1)) {v : Fin 2 → ℕ | (∀ i, v i ∈ basis) ∧ v 0 + v 1 = n} (R : Set (ℕ × ℕ)) := fun v ⟨hin, hs⟩ => by
      obtain ⟨k1, h1⟩ := hin 0; obtain ⟨k2, h2⟩ := hin 1
      exact mem_biUnion.2 ⟨(k1, k2), mem_product.2 ⟨imem (by omega) h1, imem (by omega) h2⟩, mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, hs⟩⟩
    have h := Set.ncard_le_ncard_of_injOn _ hmap f2_inj.injOn R.finite_toSet
    rw [Set.ncard_coe_finset] at h; unfold Erdos1192.f_r comb; simp only [Fin.sum_univ_two]
    exact_mod_cast h.trans (card_biUnion_le (s := I) (t := fun k => hits (blk k.1) (blk k.2) n))
  have hbc (k : BI) : ((blk k).card : ℝ) ≤ 2 * (wt k) ^ 2 := by
    have h := (card_image_le.trans_eq (by simp [ZMod.card]) : (blk k).card ≤ pAt k.1).trans (pAt_spec k.1).2.2
    have h' : ((blk k).card : ℝ) ≤ 2 * (4 : ℝ) ^ (k.1 + 1) := by exact_mod_cast h
    rwa [show (wt k) ^ 2 = (4 : ℝ) ^ (k.1 + 1) by unfold wt; rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have hsid (k : BI) : uniqueDiff (blk k) := fun a ha b hb c hc d hd hab hsum => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 ha; obtain ⟨b, -, rfl⟩ := mem_image.1 hb; obtain ⟨c, -, rfl⟩ := mem_image.1 hc; obtain ⟨d, -, rfl⟩ := mem_image.1 hd
    have h4 : (4 : ℕ) ≤ 4 ^ (k.1 + 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ k.1 + 1 by omega)
    have h2p : 2 < pAt k.1 := by have := (pAt_spec k.1).2.1; omega
    obtain ⟨rfl, rfl⟩ := curve_inj h2p k.2.1 k.2.2.1 (by rintro rfl; exact hab rfl)
      (packed_sum_eq (show packed (curve k.2.1 k.2.2.1 a) + packed (curve k.2.1 k.2.2.1 d) =
        packed (curve k.2.1 k.2.2.1 c) + packed (curve k.2.1 k.2.2.1 b) by omega))
    exact ⟨rfl, rfl⟩
  have hce (k : BI × BI) : (∑ n ∈ range (x + 1), comb k n ^ 2) ≤ 8 * (wt k.1 * wt k.2) ^ 2 := by
    have h' : (∑ n ∈ range (x + 1), comb k n ^ 2) ≤ 2 * ((blk k.1).card : ℝ) * ((blk k.2).card : ℝ) := by
      unfold comb; exact_mod_cast pair_energy (blk k.1) (blk k.2) (hsid _) (hsid _) x
    exact h'.trans (calc _ ≤ (2 : ℝ) * (2 * (wt k.1) ^ 2) * (2 * (wt k.2) ^ 2) := by gcongr <;> apply hbc
      _ = _ := by ring)
  have hsbe (I : Finset (BI × BI)) : (∑ n ∈ range (x + 1), (∑ k ∈ I, comb k n) ^ 2) ≤ 8 * (∑ k ∈ I, wt k.1 * wt k.2) ^ 2 := by
    let w (k : BI × BI) := wt k.1 * wt k.2
    have hw (k : BI × BI) : 0 ≤ w k := by unfold w wt; positivity
    have hp (k l : BI × BI) : (∑ n ∈ range (x + 1), comb k n * comb l n) ≤ 8 * w k * w l :=
      le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (mul_nonneg (by norm_num) (hw k)) (hw l)) <| calc
        _ ≤ (∑ n ∈ range (x + 1), comb k n ^ 2) * (∑ n ∈ range (x + 1), comb l n ^ 2) := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (8 * (w k) ^ 2) * (8 * (w l) ^ 2) := by gcongr <;> apply hce
        _ = _ := by ring
    calc _ = ∑ k ∈ I, ∑ l ∈ I, ∑ n ∈ range (x + 1), comb k n * comb l n := by
          simp_rw [pow_two, sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ k ∈ I, ∑ l ∈ I, 8 * w k * w l := sum_le_sum fun k _ => sum_le_sum fun l _ => hp k l
      _ = _ := by simp_rw [mul_assoc, ← mul_sum, ← sum_mul, pow_two]; rfl
  have hgeo (m : ℕ) : (∑ i ∈ range m, (2 : ℝ) ^ (i + 1)) ≤ 2 ^ (m + 1) := by
    induction m with | zero => norm_num | succ m ih => rw [sum_range_succ, pow_succ' _ (m + 1)]; linarith
  have hiw : (∑ k ∈ idx x, wt k) ≤ 1212 * (2 : ℝ) ^ (Nat.log 16 x + 2) := by
    unfold idx; rw [sum_product]; simp_rw [wt]
    have hk : Fintype.card Kind = 1212 := by norm_num [Kind, Fintype.card_prod]
    simp only [sum_const, card_univ, hk, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgeo _) (by positivity)
  have hpow : ((16 : ℝ) ^ Nat.log 16 x) ≤ x := by exact_mod_cast Nat.pow_log_le_self 16 hx
  calc _ ≤ ∑ n ∈ range (x + 1), (∑ k ∈ idx x ×ˢ idx x, comb k n) ^ 2 :=
        sum_le_sum fun n hn => by gcongr; exact hrb n (by have := mem_range.1 hn; omega)
    _ ≤ 8 * (∑ k ∈ idx x ×ˢ idx x, wt k.1 * wt k.2) ^ 2 := hsbe _
    _ = 8 * (∑ k ∈ idx x, wt k) ^ 4 := by rw [sum_product]; simp [← mul_sum, ← sum_mul]; ring
    _ ≤ 8 * (1212 * (2 : ℝ) ^ (Nat.log 16 x + 2)) ^ 4 := by gcongr; exact sum_nonneg fun _ _ => by unfold wt; positivity
    _ = (8 * 1212 ^ 4 * 16 ^ 2 : ℝ) * 16 ^ Nat.log 16 x := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, pow_add]; ring
    _ ≤ _ := by gcongr

end Erdos1192S

theorem OMA.solution : type_of% @Erdos1192.erdos_1192.variants.ruzsa := by
  open Erdos1192S Finset Filter in
  refine ⟨basis, ?_, Asymptotics.IsBigO.of_bound (8 * 1212 ^ 4 * 16 ^ 2) ?_⟩
  · filter_upwards [eventually_ge_atTop 192] with n hn
    let j := Nat.log 16 (n / 12)
    have hj : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega : n / 12 ≠ 0)).2 (by simpa using (show 16 ≤ n / 12 by omega))
    have hs : scale (j - 1) = 16 ^ j := by rw [scale, Nat.sub_add_cancel hj]
    have ha : 16 ^ j ≤ n / 12 := Nat.pow_log_le_self _ (by omega)
    have hb : n / 12 < 16 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (n / 12)
    have h4sq : (4 ^ (j - 1 + 1) : ℕ) ^ 2 = scale (j - 1) := by rw [scale, ← pow_mul, mul_comm, pow_mul]; rfl
    have hp := pAt_spec (j - 1)
    have h4 : (4 : ℕ) ≤ 4 ^ (j - 1 + 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ j - 1 + 1 by omega)
    have hp1 : scale (j - 1) ≤ (pAt (j - 1)) ^ 2 := h4sq ▸ Nat.pow_le_pow_left hp.2.1.le 2
    have hp2 : (pAt (j - 1)) ^ 2 ≤ 4 * scale (j - 1) := by have := Nat.pow_le_pow_left hp.2.2 2; rwa [mul_pow, h4sq] at this
    have hp3 : pAt (j - 1) ≤ scale (j - 1) := by nlinarith [hp.2.2]
    have hn2 : n < 12 * (16 * scale (j - 1)) := by
      have : n < 16 ^ (j + 1) * 12 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 12)).1 hb
      rw [pow_succ] at this; rw [hs]; linarith
    haveI : Fact (pAt (j - 1)).Prime := ⟨hp.1⟩
    obtain ⟨g, h, a, ha', b, hb', hab⟩ := chunk_cover (pAt (j - 1)) (scale (j - 1)) (by omega) (n := n) (by omega) (by omega)
    unfold Erdos1192.f_r; simp only [Fin.sum_univ_two]
    have hfin : {v : Fin 2 → ℕ | (∀ i, v i ∈ basis) ∧ v 0 + v 1 = n}.Finite :=
      Set.Finite.of_injOn (f := fun v : Fin 2 → ℕ => (v 0, v 1)) (t := Set.Iic n ×ˢ Set.Iic n)
        (fun v ⟨_, hv⟩ => ⟨by change v 0 ≤ n; omega, by change v 1 ≤ n; omega⟩)
        (fun _ _ _ _ h => funext fun i => by fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
        ((Set.finite_Iic n).prod (Set.finite_Iic n))
    exact (Set.ncard_pos hfin).2 ⟨![a, b], fun i => by fin_cases i <;> [exact ⟨(j - 1, g), ha'⟩; exact ⟨(j - 1, h), hb'⟩], hab⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hs : (0 : ℝ) ≤ ∑ n ∈ range (x + 1), (Erdos1192.f_r basis 2 n : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x)] using bound_sum (show x ≠ 0 by omega)
