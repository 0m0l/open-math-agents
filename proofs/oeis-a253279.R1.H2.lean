import OMAReductions.R_oeis_a253279_R1
import Mathlib
-- Step oeis-a253279.R1.H2: the greedy spiral sequence has distinct positive-index values.
-- This is proved directly from the definitions in the statement/reduction, without axioms
-- beyond Lean's standard three (propext, Classical.choice, Quot.sound).


namespace OMA.R_oeis_a253279_R1
open OMA.S_oeis_a253279


@[simp] lemma pair_add_def (a b c d : ℤ) :
    ((a, b) : ℤ × ℤ) + ((c, d) : ℤ × ℤ) = (a + c, b + d) := rfl

lemma abs_int_natCast (n : ℕ) : |(n : ℤ)| = (n : ℤ) :=
  abs_of_nonneg (Int.natCast_nonneg n)


lemma steps_succ (M : ℕ) : steps (M+1) = steps M ++ List.replicate ((M + 2) / 2) (dir (M+1)) := by
  simp [steps, List.range_succ, List.flatMap_append]

def T : ℕ → ℕ
  | 0 => 0
  | k + 1 => T k + (k + 2) / 2

@[simp] lemma T_succ (k : ℕ) : T (k+1) = T k + (k + 2) / 2 := rfl

lemma sum_replicate_pair (n : ℕ) (v : ℤ × ℤ) :
    (List.replicate n v).sum = ((n : ℤ) * v.1, (n : ℤ) * v.2) := by
  induction n with
  | zero =>
      apply Prod.ext <;> simp
  | succ n ih =>
      rw [List.replicate_succ, List.sum_cons, ih]
      ext
      · rw [Prod.fst_add]; push_cast; ring
      · rw [Prod.snd_add]; push_cast; ring

lemma length_steps : ∀ k : ℕ, (steps k).length = T k := by
  intro k
  induction k with
  | zero => simp [steps, T]
  | succ k ih =>
      rw [steps_succ, List.length_append, ih, T_succ]
      simp

lemma steps_prefix {a b : ℕ} (h : a ≤ b) : steps a <+: steps b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b hb ih =>
      exact ih.trans (by rw [steps_succ]; exact List.prefix_append _ _)

lemma T_ge : ∀ k : ℕ, k ≤ T k := by
  intro k
  induction k with
  | zero => simp [T]
  | succ k ih =>
      rw [T_succ]
      have : 1 ≤ (k + 2) / 2 := by omega
      omega

lemma dir4m (m : ℕ) : dir (4*m) = (0,1) := by
  unfold dir
  have h : (4*m) % 4 = 0 := by simp
  simp [h]

lemma dir4m1 (m : ℕ) : dir (4*m+1) = (1,0) := by
  unfold dir
  have h : (4*m+1) % 4 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  simp [h]

lemma dir4m2 (m : ℕ) : dir (4*m+2) = (0,-1) := by
  unfold dir
  have h : (4*m+2) % 4 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  simp [h]

lemma dir4m3 (m : ℕ) : dir (4*m+3) = (-1,0) := by
  unfold dir
  have h : (4*m+3) % 4 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  simp [h]

lemma sum_steps_block (m : ℕ) :
    (steps (4*m)).sum = (-(m:ℤ), (m:ℤ)) ∧
    (steps (4*m+1)).sum = ((m:ℤ)+1, (m:ℤ)) ∧
    (steps (4*m+2)).sum = ((m:ℤ)+1, -((m:ℤ)+1)) ∧
    (steps (4*m+3)).sum = (-((m:ℤ)+1), -((m:ℤ)+1)) := by
  induction m with
  | zero =>
      have hs0 : (steps 0).sum = (0,0) := by
        simp [steps]
        rfl
      have hs1 : (steps 1).sum = (1,0) := by
        have h := steps_succ 0
        rw [show 1 = 0+1 by omega, h, List.sum_append, hs0, sum_replicate_pair]
        norm_num [steps, dir]
      have hs2 : (steps 2).sum = (1,-1) := by
        have h := steps_succ 1
        rw [show 2 = 1+1 by omega, h, List.sum_append, hs1, sum_replicate_pair]
        norm_num [dir]
      have hs3 : (steps 3).sum = (-1,-1) := by
        have h := steps_succ 2
        rw [show 3 = 2+1 by omega, h, List.sum_append, hs2, sum_replicate_pair]
        norm_num [dir]
      simpa using ⟨hs0,hs1,hs2,hs3⟩
  | succ m ih =>
      obtain ⟨h0,h1,h2,h3⟩ := ih
      have h0n : (steps (4*(m+1))).sum = (-(((m+1:ℕ):ℤ)), ((m+1:ℕ):ℤ)) := by
        have hidx : 4*(m+1) = (4*m+3)+1 := by omega
        rw [hidx, steps_succ, List.sum_append, h3, sum_replicate_pair]
        have hlen : ((4*m+3)+2)/2 = 2*m+2 := by omega
        rw [hlen]
        have hdir : dir ((4*m+3)+1) = (0,1) := by
          rw [show (4*m+3)+1 = 4*(m+1) by omega]
          exact dir4m (m+1)
        rw [hdir]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      have h1n : (steps (4*(m+1)+1)).sum = ((((m+1:ℕ):ℤ))+1, ((m+1:ℕ):ℤ)) := by
        rw [steps_succ (4*(m+1)), List.sum_append, h0n, sum_replicate_pair]
        have hlen : (4*(m+1)+2)/2 = 2*m+3 := by omega
        rw [hlen]
        rw [dir4m1 (m+1)]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      have h2n : (steps (4*(m+1)+2)).sum = ((((m+1:ℕ):ℤ))+1, -((((m+1:ℕ):ℤ))+1)) := by
        have hidx : 4*(m+1)+2 = (4*(m+1)+1)+1 := by omega
        rw [hidx, steps_succ, List.sum_append, h1n, sum_replicate_pair]
        have hlen : ((4*(m+1)+1)+2)/2 = 2*m+3 := by omega
        rw [hlen]
        have hdir : dir ((4*(m+1)+1)+1) = (0,-1) := by
          rw [show (4*(m+1)+1)+1 = 4*(m+1)+2 by omega]
          exact dir4m2 (m+1)
        rw [hdir]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      have h3n : (steps (4*(m+1)+3)).sum = (-((((m+1:ℕ):ℤ))+1), -((((m+1:ℕ):ℤ))+1)) := by
        have hidx : 4*(m+1)+3 = (4*(m+1)+2)+1 := by omega
        rw [hidx, steps_succ, List.sum_append, h2n, sum_replicate_pair]
        have hlen : ((4*(m+1)+2)+2)/2 = 2*m+4 := by omega
        rw [hlen]
        have hdir : dir ((4*(m+1)+2)+1) = (-1,0) := by
          rw [show (4*(m+1)+2)+1 = 4*(m+1)+3 by omega]
          exact dir4m3 (m+1)
        rw [hdir]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      exact ⟨h0n,h1n,h2n,h3n⟩

lemma pos_formula (k t : ℕ) (ht : t ≤ (k+2)/2) :
    pos (T k + t + 1) =
      (steps k).sum + ((t : ℤ) * (dir (k+1)).1, (t : ℤ) * (dir (k+1)).2) := by
  unfold pos
  have hq1 : T k + t + 1 - 1 = T k + t := by omega
  rw [hq1]
  have hkq : k+1 ≤ T k + t + 1 := by have := T_ge k; omega
  have hpref := steps_prefix hkq
  have hlen1 : (steps (k+1)).length = T (k+1) := length_steps (k+1)
  have hlen : T k + t ≤ (steps (k+1)).length := by
    rw [hlen1, T_succ]
    have hlk := length_steps k
    omega
  have htake : (steps (T k + t + 1)).take (T k + t) = (steps (k+1)).take (T k + t) := by
    have hp := List.prefix_iff_eq_take.mp hpref
    calc
      (steps (T k + t + 1)).take (T k + t)
          = ((steps (T k + t + 1)).take (steps (k+1)).length).take (T k + t) := by
              rw [List.take_take, Nat.min_eq_left hlen]
      _ = (steps (k+1)).take (T k + t) :=
              congrArg (fun l => l.take (T k + t)) hp.symm
  rw [htake]
  have htake2 : (steps (k+1)).take (T k + t) = steps k ++ List.replicate t (dir (k+1)) := by
    rw [steps_succ, List.take_append, length_steps]
    have hsub : T k + t - T k = t := by omega
    rw [hsub]
    have htakek : (steps k).take (T k + t) = steps k := by
      rw [← length_steps k]
      exact List.take_of_length_le (by omega)
    rw [htakek, List.take_replicate, Nat.min_eq_left ht]
  rw [htake2, List.sum_append, sum_replicate_pair]

lemma exists_seg : ∀ q : ℕ, 1 ≤ q → ∃ k t : ℕ, q = T k + t + 1 ∧ t < (k+2)/2 := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
      by_cases hq0 : q = 0
      · subst q
        refine ⟨0, 0, ?_, ?_⟩ <;> simp [T]
      · have hq1 : 1 ≤ q := by omega
        obtain ⟨k,t,hqeq,ht⟩ := ih hq1
        by_cases hlt : t + 1 < (k+2)/2
        · refine ⟨k, t+1, ?_, ?_⟩
          · omega
          · exact hlt
        · have heq : t + 1 = (k+2)/2 := by omega
          refine ⟨k+1, 0, ?_, ?_⟩
          · rw [hqeq, T_succ]
            omega
          · simp


lemma coord_bounds {x y : ℤ} (h : |x| + |y| < 2) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have hx : |x| < 2 := by linarith [abs_nonneg y]
  have hy : |y| < 2 := by linarith [abs_nonneg x]
  have hx1 := abs_lt.mp hx
  have hy1 := abs_lt.mp hy
  omega

lemma abs_sub_nat_lt_one {a b : ℕ} (h : |(a:ℤ) - (b:ℤ)| < 1) : a = b := by
  have hb := abs_lt.mp h
  omega

lemma pos_small (q : ℕ) (hq : 1 ≤ q) :
    |(pos q).1| + |(pos q).2| < 2 →
      q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 := by
  intro hsmall
  obtain ⟨k, t, hqeq, ht⟩ := exists_seg q hq
  subst q
  rw [pos_formula k t (by omega)] at hsmall
  have hmodlt := Nat.mod_lt k (show 0 < 4 by norm_num)
  obtain ⟨m, r, hrle, hk⟩ : ∃ m r, r ≤ 3 ∧ k = 4*m + r := by
    refine ⟨k / 4, k % 4, by omega, ?_⟩
    have hdiv := Nat.div_add_mod k 4
    exact hdiv.symm
  interval_cases r
  · have hk' : k = 4*m := by omega
    subst k
    simp only [Nat.add_zero] at hsmall
    rw [(sum_steps_block m).1, dir4m1 m] at hsmall
    simp only [Prod.fst_add, Prod.snd_add, mul_one, mul_zero, add_zero] at hsmall
    have hb := coord_bounds hsmall
    have hmy : (m:ℤ) ≤ 1 := hb.2.2.2
    have hm_le : m ≤ 1 := by exact_mod_cast hmy
    interval_cases m
    · have ht0 : t = 0 := by
        have ht' := ht
        norm_num at ht'
        omega
      subst t
      norm_num [T]
    · have hsmall1 : |(-1:ℤ) + (t:ℤ)| + 1 < 2 := by
        simpa only [Int.natCast_one, abs_one] using hsmall
      have hlt0 : |(-1:ℤ) + (t:ℤ)| < 1 := by omega
      have heq : (-1:ℤ) + (t:ℤ) = (t:ℤ) - 1 := by ring
      rw [heq] at hlt0
      have ht1 : t = 1 := abs_sub_nat_lt_one (by simpa using hlt0)
      subst t
      norm_num [T]
  · have hk' : k = 4*m + 1 := by omega
    subst k
    rw [show 4*m+1+1 = 4*m+2 by omega] at hsmall
    rw [(sum_steps_block m).2.1, dir4m2 m] at hsmall
    simp only [Prod.fst_add, Prod.snd_add, mul_one, mul_zero, mul_neg, add_zero] at hsmall
    have hb := coord_bounds hsmall
    have hxle : (m:ℤ) + 1 ≤ 1 := hb.2.1
    have hm0 : m = 0 := by
      have hmnonneg : (0:ℤ) ≤ (m:ℤ) := by exact_mod_cast Nat.zero_le m
      have hmz : (m:ℤ) ≤ 0 := by omega
      have hmz' : m ≤ 0 := by exact_mod_cast hmz
      omega
    subst m
    have ht0 : t = 0 := by
      have ht' := ht
      norm_num at ht'
      omega
    subst t
    norm_num [T]
  · have hk' : k = 4*m + 2 := by omega
    subst k
    rw [show 4*m+2+1 = 4*m+3 by omega] at hsmall
    rw [(sum_steps_block m).2.2.1, dir4m3 m] at hsmall
    simp only [Prod.fst_add, Prod.snd_add, mul_one, mul_zero, mul_neg, add_zero] at hsmall
    have hb := coord_bounds hsmall
    have hyle : -1 ≤ -((m:ℤ) + 1) := hb.2.2.1
    have hm0 : m = 0 := by
      have hmnonneg : (0:ℤ) ≤ (m:ℤ) := by exact_mod_cast Nat.zero_le m
      have hmz : (m:ℤ) ≤ 0 := by omega
      have hmz' : m ≤ 0 := by exact_mod_cast hmz
      omega
    subst m
    have hsmall0 : |(1:ℤ) + (-(t:ℤ))| + 1 < 2 := by
      simpa only [Int.natCast_zero, Int.natCast_one, zero_add, abs_one, abs_neg] using hsmall
    have hlt0 : |(1:ℤ) + (-(t:ℤ))| < 1 := by omega
    have heq0 : (1:ℤ) + (-(t:ℤ)) = (1:ℤ) - (t:ℤ) := by ring
    rw [heq0] at hlt0
    have ht1 : t = 1 := by
      have hlt' : |(t:ℤ) - 1| < 1 := by
        have hneg := abs_neg ((1:ℤ) - (t:ℤ))
        rw [← hneg] at hlt0
        have heq : -((1:ℤ) - (t:ℤ)) = (t:ℤ) - 1 := by ring
        rwa [heq] at hlt0
      exact abs_sub_nat_lt_one (by simpa using hlt')
    subst t
    norm_num [T]
  · have hk' : k = 4*m + 3 := by omega
    subst k
    rw [show 4*m+3+1 = 4*(m+1) by omega] at hsmall
    rw [(sum_steps_block m).2.2.2, dir4m (m+1)] at hsmall
    simp only [Prod.fst_add, Prod.snd_add, mul_one, mul_zero, add_zero] at hsmall
    have hb := coord_bounds hsmall
    have hxle : -1 ≤ -((m:ℤ) + 1) := hb.1
    have hm0 : m = 0 := by
      have hmnonneg : (0:ℤ) ≤ (m:ℤ) := by exact_mod_cast Nat.zero_le m
      have hmz : (m:ℤ) ≤ 0 := by omega
      have hmz' : m ≤ 0 := by exact_mod_cast hmz
      omega
    subst m
    have hsmall0 : 1 + |(-1:ℤ) + (t:ℤ)| < 2 := by
      simpa only [Int.natCast_zero, zero_add, Int.natCast_one, abs_one, abs_neg] using hsmall
    have hlt0 : |(-1:ℤ) + (t:ℤ)| < 1 := by omega
    have heq : (-1:ℤ) + (t:ℤ) = (t:ℤ) - 1 := by ring
    rw [heq] at hlt0
    have ht1 : t = 1 := abs_sub_nat_lt_one (by simpa using hlt0)
    subst t
    norm_num [T]


private structure Good (L : List ℕ) : Prop where
  nodup : L.Nodup
  len2 : 2 ≤ L.length
  mem_one : 1 ∈ L
  pos : ∀ q : ℕ, 1 ≤ q → q ≤ L.length → 0 < val L q
  one_pos : ∀ q : ℕ, 1 ≤ q → q ≤ L.length → val L q = 1 → q = 1
  preset_val : ∀ q : ℕ, 1 ≤ q → q ≤ L.length → preset q ≠ 0 →
      val L q = preset q
  search_val : ∀ q : ℕ, 1 ≤ q → q ≤ L.length → preset q = 0 →
      val L q ≠ 3 ∧ val L q ≠ 4 ∧ val L q ≠ 5

private def Cand (L : List ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ L ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
    ∀ q : ℕ, 1 ≤ q → q ≠ L.length + 1 → Adj (pos q) (pos (L.length + 1)) →
      val L q ≠ 0 → 1 < Nat.gcd m (val L q)}

private lemma next_of_preset_ne_zero (L : List ℕ)
    (h : preset (L.length + 1) ≠ 0) :
    next L = preset (L.length + 1) := by
  unfold next
  rw [if_pos h]

private lemma next_of_preset_eq_zero (L : List ℕ)
    (h : preset (L.length + 1) = 0) :
    next L = sInf (Cand L) := by
  unfold next Cand
  have h' : ¬ preset (L.length + 1) ≠ 0 := by intro hne; exact hne h
  rw [if_neg h']

private lemma val_eq_getD_of_le (L : List ℕ) {q : ℕ} (h1 : 1 ≤ q)
    (hle : q ≤ L.length) :
    val L q = L.getD (q - 1) 0 := by
  unfold val
  have hq0 : q ≠ 0 := by omega
  rw [if_neg hq0, if_pos hle]

private lemma val_eq_preset_of_gt (L : List ℕ) {q : ℕ}
    (hgt : L.length < q) :
    val L q = preset q := by
  unfold val
  have hq0 : q ≠ 0 := by omega
  have hnotle : ¬ q ≤ L.length := by omega
  rw [if_neg hq0, if_neg hnotle]

private lemma val_eq_getElem (L : List ℕ) {q : ℕ} (h1 : 1 ≤ q)
    (hle : q ≤ L.length) :
    val L q = L[q - 1]'(by omega) := by
  rw [val_eq_getD_of_le L h1 hle]
  exact List.getD_eq_getElem (l := L) (d := 0) (n := q - 1) (by omega)

private lemma val_append_left (L : List ℕ) (c q : ℕ)
    (hq : q ≤ L.length) :
    val (L ++ [c]) q = val L q := by
  by_cases hq0 : q = 0
  · subst q
    simp [val]
  · have hq' : q ≤ (L ++ [c]).length := by simp; omega
    have hq1 : 1 ≤ q := by omega
    have hlen : q - 1 < L.length := by omega
    rw [val_eq_getD_of_le (L ++ [c]) hq1 hq', val_eq_getD_of_le L hq1 hq]
    exact List.getD_append L [c] 0 (q - 1) hlen

private lemma val_append_new (L : List ℕ) (c : ℕ) :
    val (L ++ [c]) (L.length + 1) = c := by
  have hq1 : 1 ≤ L.length + 1 := by omega
  have hle : L.length + 1 ≤ (L ++ [c]).length := by simp
  rw [val_eq_getD_of_le (L ++ [c]) hq1 hle]
  have hsub : L.length + 1 - 1 = L.length := by omega
  rw [hsub]
  rw [List.getD_append_right L [c] 0 L.length le_rfl]
  simp

private lemma preset_pos_cases {q : ℕ} (h : preset q ≠ 0) :
    (q = 4 ∧ preset q = 3) ∨ (q = 6 ∧ preset q = 4) ∨
      (q = 8 ∧ preset q = 5) := by
  by_cases h4 : q = 4
  · left
    exact ⟨h4, by simp [preset, h4]⟩
  · by_cases h6 : q = 6
    · right; left
      exact ⟨h6, by simp [preset, h4, h6]⟩
    · by_cases h8 : q = 8
      · right; right
        exact ⟨h8, by simp [preset, h4, h6, h8]⟩
      · exfalso
        apply h
        simp [preset, h4, h6, h8]

private lemma preset_inj_of_ne_zero {q p : ℕ} (hq : preset q ≠ 0)
    (hp : preset p ≠ 0) (heq : preset q = preset p) : q = p := by
  rcases preset_pos_cases hq with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩ <;>
    rcases preset_pos_cases hp with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ <;>
    simp_all

private lemma pos_one : pos 1 = (0, 0) := by
  unfold pos steps
  simp
  rfl

private lemma cand_nonempty (L : List ℕ) (hG : Good L)
    (hpres : preset (L.length + 1) = 0) : (Cand L).Nonempty := by
  let m := L.prod * 60 * (L.sum + 6)
  refine ⟨m, ?_⟩
  have hpos_elem : ∀ x ∈ L, 0 < x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
    have hq1 : 1 ≤ i + 1 := by omega
    have hqle : i + 1 ≤ L.length := by omega
    have hval := hG.pos (i + 1) hq1 hqle
    have hveq : val L (i + 1) = L[i]'hi := by
      have h := val_eq_getElem L hq1 hqle
      simpa using h
    rw [hveq] at hval
    simpa [← hxi] using hval
  have hprod_pos : 0 < L.prod :=
    (List.prod_pos_iff_forall_pos_nat (l := L)).mpr hpos_elem
  have hsum6_pos : 0 < L.sum + 6 := by omega
  have hm_pos : 0 < m := by
    unfold m
    exact Nat.mul_pos (Nat.mul_pos hprod_pos (by norm_num)) hsum6_pos
  have hfac_ge : 360 ≤ 60 * (L.sum + 6) := by
    have h6 : 6 ≤ L.sum + 6 := by omega
    have h := Nat.mul_le_mul_left 60 h6
    norm_num at h
    exact h
  have hfac_gt : 1 < 60 * (L.sum + 6) := by omega
  have hprod_lt : L.prod < L.prod * (60 * (L.sum + 6)) := by
    have h := Nat.mul_lt_mul_of_pos_left hfac_gt hprod_pos
    simpa using h
  have hm_eq : m = L.prod * (60 * (L.sum + 6)) := by
    unfold m; ring
  have hm_gt_all : ∀ x ∈ L, x < m := by
    intro x hx
    have hdvd : x ∣ L.prod := List.dvd_prod hx
    have hxle : x ≤ L.prod := Nat.le_of_dvd hprod_pos hdvd
    rw [hm_eq]
    exact lt_of_le_of_lt hxle hprod_lt
  have hm_not_mem : m ∉ L := by
    intro hm
    exact lt_irrefl m (hm_gt_all m hm)
  have hm_gt5 : 5 < m := by
    have hprod1 : 1 ≤ L.prod := hprod_pos
    have hle : 60 * (L.sum + 6) ≤ L.prod * (60 * (L.sum + 6)) := by
      have h := Nat.mul_le_mul_right (60 * (L.sum + 6)) hprod1
      simpa using h
    have h360 : 360 ≤ L.prod * (60 * (L.sum + 6)) := le_trans hfac_ge hle
    rw [hm_eq]
    omega
  have hm_dvd_left : ∀ d : ℕ, d ∣ L.prod → d ∣ m := by
    intro d hd
    have h1 : d ∣ L.prod * 60 := dvd_mul_of_dvd_left hd 60
    exact dvd_mul_of_dvd_left h1 (L.sum + 6)
  have hm_dvd_right : ∀ d : ℕ, d ∣ 60 → d ∣ m := by
    intro d hd
    have h1 : d ∣ L.prod * 60 := dvd_mul_of_dvd_right hd L.prod
    exact dvd_mul_of_dvd_left h1 (L.sum + 6)
  change 0 < m ∧ m ∉ L ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
    ∀ q : ℕ, 1 ≤ q → q ≠ L.length + 1 → Adj (pos q) (pos (L.length + 1)) →
      val L q ≠ 0 → 1 < Nat.gcd m (val L q)
  refine ⟨hm_pos, hm_not_mem, by omega, by omega, by omega, ?_⟩
  intro q hq1 hqne hadj hvalne
  by_cases hqle : q ≤ L.length
  · have hval_pos : 0 < val L q := hG.pos q hq1 hqle
    have hval_ne_one : val L q ≠ 1 := by
      intro hv1
      have hq_eq : q = 1 := hG.one_pos q hq1 hqle hv1
      rw [hq_eq] at hadj
      have hsmall :
          |(pos (L.length + 1)).1| + |(pos (L.length + 1)).2| < 2 := by
        have hadj' := hadj
        unfold Adj at hadj'
        simp only [pos_one, Int.zero_sub, abs_neg] at hadj'
        omega
      have hp_cases := pos_small (L.length + 1) (by omega) hsmall
      have hpge3 : 3 ≤ L.length + 1 := by have := hG.len2; omega
      have hp4 : L.length + 1 ≠ 4 := by
        intro h4
        rw [h4] at hpres
        norm_num [preset] at hpres
      have hp6 : L.length + 1 ≠ 6 := by
        intro h6
        rw [h6] at hpres
        norm_num [preset] at hpres
      have hp8 : L.length + 1 ≠ 8 := by
        intro h8
        rw [h8] at hpres
        norm_num [preset] at hpres
      rcases hp_cases with h | h | h | h | h
      · omega
      · omega
      · exact hp4 h
      · exact hp6 h
      · exact hp8 h
    have hval_gt1 : 1 < val L q := by omega
    have hidx : q - 1 < L.length := by omega
    have hveq : val L q = L[q - 1]'hidx := val_eq_getElem L hq1 hqle
    have hmem : val L q ∈ L := by
      rw [hveq]
      exact List.mem_iff_getElem.mpr ⟨q - 1, hidx, rfl⟩
    have hdvdprod : val L q ∣ L.prod := List.dvd_prod hmem
    have hdvd : val L q ∣ m := hm_dvd_left _ hdvdprod
    have hgcd : Nat.gcd m (val L q) = val L q := Nat.gcd_eq_right hdvd
    rw [hgcd]
    exact hval_gt1
  · have hqgt : L.length < q := Nat.lt_of_not_le hqle
    have hval_eq : val L q = preset q := val_eq_preset_of_gt L hqgt
    have hpresne : preset q ≠ 0 := by
      rw [← hval_eq]
      exact hvalne
    rcases preset_pos_cases hpresne with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩
    · have hval3 : val L 4 = 3 := by rw [hval_eq, hpv]
      have hval_gt1 : 1 < val L 4 := by rw [hval3]; norm_num
      have hdvd60 : val L 4 ∣ 60 := by rw [hval3]; norm_num
      have hdvd : val L 4 ∣ m := hm_dvd_right _ hdvd60
      have hgcd : Nat.gcd m (val L 4) = val L 4 := Nat.gcd_eq_right hdvd
      rw [hgcd]
      exact hval_gt1
    · have hval4 : val L 6 = 4 := by rw [hval_eq, hpv]
      have hval_gt1 : 1 < val L 6 := by rw [hval4]; norm_num
      have hdvd60 : val L 6 ∣ 60 := by rw [hval4]; norm_num
      have hdvd : val L 6 ∣ m := hm_dvd_right _ hdvd60
      have hgcd : Nat.gcd m (val L 6) = val L 6 := Nat.gcd_eq_right hdvd
      rw [hgcd]
      exact hval_gt1
    · have hval5 : val L 8 = 5 := by rw [hval_eq, hpv]
      have hval_gt1 : 1 < val L 8 := by rw [hval5]; norm_num
      have hdvd60 : val L 8 ∣ 60 := by rw [hval5]; norm_num
      have hdvd : val L 8 ∣ m := hm_dvd_right _ hdvd60
      have hgcd : Nat.gcd m (val L 8) = val L 8 := Nat.gcd_eq_right hdvd
      rw [hgcd]
      exact hval_gt1

private lemma preset_not_mem_of_good {L : List ℕ} (hG : Good L)
    {p : ℕ} (hp_len : p = L.length + 1) (hp : preset p ≠ 0) :
    preset p ∉ L := by
  intro hmem
  obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp hmem
  have hq1 : 1 ≤ i + 1 := by omega
  have hqle : i + 1 ≤ L.length := by omega
  have hveq : val L (i + 1) = L[i]'hi := by
    have h := val_eq_getElem L hq1 hqle
    simpa using h
  have hvalp : val L (i + 1) = preset p := by rw [hveq, hLi]
  by_cases hq0 : preset (i + 1) = 0
  · have h345 := hG.search_val (i + 1) hq1 hqle hq0
    rcases preset_pos_cases hp with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩
    · exact h345.1 (by rw [hvalp, hpv])
    · exact h345.2.1 (by rw [hvalp, hpv])
    · exact h345.2.2 (by rw [hvalp, hpv])
  · have hqne : preset (i + 1) ≠ 0 := hq0
    have hvalq : val L (i + 1) = preset (i + 1) :=
      hG.preset_val (i + 1) hq1 hqle hqne
    have heq : preset (i + 1) = preset p := by
      rw [← hvalq, hvalp]
    have hqp : i + 1 = p := preset_inj_of_ne_zero hqne hp heq
    omega

private lemma good_zero : Good [1, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro q h1 hle
    have hle' : q ≤ 2 := by simpa using hle
    have hq : q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl <;> simp [val]
  · intro q h1 hle hv
    have hle' : q ≤ 2 := by simpa using hle
    have hq : q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl
    · rfl
    · simp [val] at hv
  · intro q h1 hle hp
    have hle' : q ≤ 2 := by simpa using hle
    have hq : q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl <;> simp [preset] at hp
  · intro q h1 hle hp
    have hle' : q ≤ 2 := by simpa using hle
    have hq : q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl <;> simp [val]

private lemma good_step (L : List ℕ) (hG : Good L) :
    Good (L ++ [next L]) := by
  have hnext_not_mem : next L ∉ L := by
    by_cases hp0 : preset (L.length + 1) = 0
    · rw [next_of_preset_eq_zero L hp0]
      have hmem : sInf (Cand L) ∈ Cand L :=
        Nat.sInf_mem (cand_nonempty L hG hp0)
      change 0 < sInf (Cand L) ∧ sInf (Cand L) ∉ L ∧ sInf (Cand L) ≠ 3 ∧
        sInf (Cand L) ≠ 4 ∧ sInf (Cand L) ≠ 5 ∧ _ at hmem
      exact hmem.2.1
    · have hpne : preset (L.length + 1) ≠ 0 := hp0
      rw [next_of_preset_ne_zero L hpne]
      exact preset_not_mem_of_good hG rfl hpne
  have hnext_pos : 0 < next L := by
    by_cases hp0 : preset (L.length + 1) = 0
    · rw [next_of_preset_eq_zero L hp0]
      have hmem : sInf (Cand L) ∈ Cand L :=
        Nat.sInf_mem (cand_nonempty L hG hp0)
      change 0 < sInf (Cand L) ∧ sInf (Cand L) ∉ L ∧ sInf (Cand L) ≠ 3 ∧
        sInf (Cand L) ≠ 4 ∧ sInf (Cand L) ≠ 5 ∧ _ at hmem
      exact hmem.1
    · have hpne : preset (L.length + 1) ≠ 0 := hp0
      rw [next_of_preset_ne_zero L hpne]
      rcases preset_pos_cases hpne with ⟨h4, hv⟩ | ⟨h6, hv⟩ | ⟨h8, hv⟩
      · rw [hv]; norm_num
      · rw [hv]; norm_num
      · rw [hv]; norm_num
  have hnext_ne_one : next L ≠ 1 := by
    intro h1
    exact hnext_not_mem (h1 ▸ hG.mem_one)
  have hnext_search_not345 : preset (L.length + 1) = 0 →
      next L ≠ 3 ∧ next L ≠ 4 ∧ next L ≠ 5 := by
    intro hp0
    rw [next_of_preset_eq_zero L hp0]
    have hmem : sInf (Cand L) ∈ Cand L :=
      Nat.sInf_mem (cand_nonempty L hG hp0)
    change 0 < sInf (Cand L) ∧ sInf (Cand L) ∉ L ∧ sInf (Cand L) ≠ 3 ∧
      sInf (Cand L) ≠ 4 ∧ sInf (Cand L) ≠ 5 ∧ _ at hmem
    exact ⟨hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hG.nodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    intro hab
    apply hnext_not_mem
    rw [← hab]
    exact ha
  · simp
    have := hG.len2
    omega
  · exact List.mem_append_left [next L] hG.mem_one
  · intro q hq1 hqle
    by_cases hqold : q ≤ L.length
    · rw [val_append_left L (next L) q hqold]
      exact hG.pos q hq1 hqold
    · have hqnew : q = L.length + 1 := by
        have hlen : (L ++ [next L]).length = L.length + 1 := by simp
        omega
      subst q
      rw [val_append_new]
      exact hnext_pos
  · intro q hq1 hqle hv1
    by_cases hqold : q ≤ L.length
    · rw [val_append_left L (next L) q hqold] at hv1
      exact hG.one_pos q hq1 hqold hv1
    · have hqnew : q = L.length + 1 := by
        have hlen : (L ++ [next L]).length = L.length + 1 := by simp
        omega
      subst q
      rw [val_append_new] at hv1
      exact absurd hv1 hnext_ne_one
  · intro q hq1 hqle hpq
    by_cases hqold : q ≤ L.length
    · rw [val_append_left L (next L) q hqold]
      exact hG.preset_val q hq1 hqold hpq
    · have hqnew : q = L.length + 1 := by
        have hlen : (L ++ [next L]).length = L.length + 1 := by simp
        omega
      subst q
      rw [val_append_new]
      exact next_of_preset_ne_zero L hpq
  · intro q hq1 hqle hpq0
    by_cases hqold : q ≤ L.length
    · rw [val_append_left L (next L) q hqold]
      exact hG.search_val q hq1 hqold hpq0
    · have hqnew : q = L.length + 1 := by
        have hlen : (L ++ [next L]).length = L.length + 1 := by simp
        omega
      subst q
      rw [val_append_new]
      exact hnext_search_not345 hpq0

private lemma getD_prefix {l1 l2 : List ℕ} (hp : l1 <+: l2) {i : ℕ}
    (hi : i < l1.length) :
    l2.getD i 0 = l1.getD i 0 := by
  rcases hp with ⟨t, rfl⟩
  exact List.getD_append l1 t 0 i hi

private lemma build_prefix_le {i j : ℕ} (h : i ≤ j) :
    build i <+: build j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hij ih =>
      refine ih.trans ?_
      change build j <+: build j ++ [next (build j)]
      exact List.prefix_append _ _

private lemma build_length (k : ℕ) : (build k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (build k ++ [next (build k)]).length = k + 1 + 2
      simp [ih]

private lemma good_build : ∀ k : ℕ, Good (build k) := by
  intro k
  induction k with
  | zero => exact good_zero
  | succ k ih =>
      change Good (build k ++ [next (build k)])
      exact good_step (build k) ih

private theorem H2_proof : H2 := by
  intro m hm n hn hmn
  rw [Set.mem_Ici] at hm hn
  let k := max m n
  have hmk : m ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  have hGk : Good (build k) := good_build k
  have hnodup : (build k).Nodup := hGk.nodup
  have hprefm : build m <+: build k := build_prefix_le hmk
  have hprefn : build n <+: build k := build_prefix_le hnk
  have ham : (build k).getD (m - 1) 0 = a m := by
    have hlt : m - 1 < (build m).length := by rw [build_length]; omega
    have h := getD_prefix hprefm hlt
    simpa [a] using h
  have han : (build k).getD (n - 1) 0 = a n := by
    have hlt : n - 1 < (build n).length := by rw [build_length]; omega
    have h := getD_prefix hprefn hlt
    simpa [a] using h
  have hget : (build k).getD (m - 1) 0 = (build k).getD (n - 1) 0 := by
    rw [ham, han]
    exact hmn
  have hmlt : m - 1 < (build k).length := by rw [build_length]; omega
  have hnlt : n - 1 < (build k).length := by rw [build_length]; omega
  have hidx : m - 1 = n - 1 :=
    (List.getD_inj (xs := build k) hmlt hnlt hnodup).mp hget
  omega

end OMA.R_oeis_a253279_R1

theorem OMA.solution : OMA.R_oeis_a253279_R1.H2 :=
  OMA.R_oeis_a253279_R1.H2_proof
