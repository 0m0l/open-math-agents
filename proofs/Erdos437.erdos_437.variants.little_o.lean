import FormalConjectures.ErdosProblems.«437»
import Mathlib.NumberTheory.SmoothNumbers

open Erdos437 Finset Filter

namespace OMA.E437

private lemma val_lt {a : List ℕ} (ha : a.Pairwise (· < ·)) {i j : ℕ} (hij : i < j) (hj : j < a.length) :
    a[i]! < a[j]! := by simpa [getElem!_pos, hj, hij.trans hj] using List.pairwise_iff_getElem.mp ha i j (hij.trans hj) hj hij

private lemma pref_step {a : List ℕ} (ha : ∀ n ∈ a, 0 < n) {j : ℕ} (hj : j < a.length) (p : ℕ) :
    (a.take (j + 1)).prod.factorization p = (a.take j).prod.factorization p + (a[j]!).factorization p := by
  rw [List.take_succ_eq_append_getElem hj, List.prod_append, List.prod_singleton,
    Nat.factorization_mul (List.prod_ne_zero fun h => (ha 0 (List.mem_of_mem_take h)).false)
      (ha _ (List.getElem_mem _)).ne', Finsupp.add_apply]; simp [hj]

private lemma pref_stab {a : List ℕ} (ha : ∀ n ∈ a, 0 < n) (p i : ℕ) : ∀ j, i ≤ j → j ≤ a.length →
    (∀ k, i ≤ k → k < j → ¬ p ∣ a[k]!) → (a.take j).prod.factorization p = (a.take i).prod.factorization p
  | 0, hij, _, _ => by simp [show i = 0 by omega]
  | j + 1, hij, hj, h => if heq : i = j + 1 then by simp [heq] else by
      rw [pref_step ha (by omega) p, Nat.factorization_eq_zero_of_not_dvd (h j (by omega) (by omega)), add_zero]
      exact pref_stab ha p i j (by omega) (by omega) fun k hk hkj => h k hk (by omega)

private abbrev exc (x y : ℕ) := (Icc y x).biUnion fun p => (range (x + 1)).filter fun n => n ≠ 0 ∧ p ^ 2 ∣ n

private lemma l_bnd (x y : ℕ) (hy : 2 ≤ y) :
    (L x : ℝ) ≤ (x.smoothNumbersUpTo y).card + 3 * x / y := by
  classical
  have hL : L x ≤ (x.smoothNumbersUpTo y ∪ exc x y).card + x / y := by
    refine csSup_le ⟨0, [], by simp, by simp, by simp [squarePartialProducts]⟩ ?_
    rintro _ ⟨a, ha, hax, rfl⟩
    let S := (range a.length).filter fun i => IsSquare (a.take (i + 1)).prod
    let G := x.smoothNumbersUpTo y ∪ exc x y
    let sm := S.filter fun i => a[i]! ∈ G; let sp := S.filter fun i => a[i]! ∉ G
    have hS {i} (h : i ∈ S) : i < a.length ∧ IsSquare (a.take (i + 1)).prod := by simpa [S] using h
    have hpos : ∀ n ∈ a, 0 < n := fun n hn => (mem_Icc.mp (hax n hn)).1
    have hv {i} (hi : i < a.length) : 0 < a[i]! ∧ a[i]! ≤ x := by
      have hh := mem_Icc.mp (hax _ (List.getElem_mem (l := a) hi)); simp only [getElem!_pos a i hi]; exact ⟨by omega, hh.2⟩
    have hlp {n} (hn : 0 < n) (hx : n ≤ x) (h : n ∉ G) : ∃ p, p.Prime ∧ y ≤ p ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
      have hns : n ∉ Nat.smoothNumbers y := fun hg => h (mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨hx, hg⟩))
      rw [Nat.mem_smoothNumbers'] at hns; push Not at hns; obtain ⟨p, hp, hd, hyp⟩ := hns
      exact ⟨p, hp, hyp, hd, fun hsq => h (mem_union_right _ (mem_biUnion.mpr
        ⟨p, mem_Icc.mpr ⟨hyp, (Nat.le_of_dvd hn hd).trans hx⟩, mem_filter.mpr ⟨mem_range.mpr (by omega), hn.ne', hsq⟩⟩))⟩
    have hgood : sm.card ≤ G.card := card_le_card_of_injOn (fun i : ℕ => a[i]!) (fun _ hi => (mem_filter.mp hi).2)
      fun i hi j hj heq => by
        rcases lt_trichotomy i j with h | h | h
        · exact ((val_lt ha h (hS (mem_filter.mp hj).1).1).ne heq).elim
        · exact h
        · exact ((val_lt ha h (hS (mem_filter.mp hi).1).1).ne heq.symm).elim
    have hsep {i j} (hi : i ∈ sp) (hj : j ∈ sp) (hij : i < j) : a[i]! / y < a[j]! / y := by
      obtain ⟨hjlen, hsj⟩ := hS (mem_filter.mp hj).1
      obtain ⟨p, hp, hyp, hd, hns⟩ := hlp (hv hjlen).1 (hv hjlen).2 (mem_filter.mp hj).2
      have hgap : a[i]! + p ≤ a[j]! := by_contra fun hshort => by
        have hmid : ∀ k, i + 1 ≤ k → k < j → ¬ p ∣ a[k]! := fun k hik hkj hk => by
          have := val_lt ha (by omega : i < k) (hkj.trans hjlen); have h2 := val_lt ha hkj hjlen
          have := Nat.le_of_dvd (Nat.sub_pos_of_lt h2) (Nat.dvd_sub hd hk); omega
        have hone : (a[j]!).factorization p = 1 := by
          have := (hp.dvd_iff_one_le_factorization (hv hjlen).1.ne').mp hd
          have := mt (hp.pow_dvd_iff_le_factorization (hv hjlen).1.ne').mpr hns; omega
        have hev {n : ℕ} (hs : IsSquare n) : Even (n.factorization p) := by
          obtain ⟨s, rfl⟩ := hs; rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]; exact ⟨s.factorization p, by omega⟩
        obtain ⟨u, hu⟩ := hev (hS (mem_filter.mp hi).1).2; obtain ⟨v, hv'⟩ := hev hsj
        rw [pref_step hpos hjlen p, pref_stab hpos p (i + 1) j (by omega) (by omega) hmid, hone, hu] at hv'; omega
      have hdv := Nat.div_le_div_right (c := y) (show a[i]! + y ≤ a[j]! by omega)
      rw [Nat.add_div_right _ (by omega : 0 < y)] at hdv; omega
    have hsparse : sp.card ≤ x / y := by
      simpa [Nat.card_Icc] using card_le_card_of_injOn (s := sp) (t := Icc 1 (x / y)) (fun i : ℕ => a[i]! / y)
        (fun i hi => by
          obtain ⟨hnpos, hnx⟩ := hv (hS (mem_filter.mp hi).1).1
          obtain ⟨p, _, hyp, hd, _⟩ := hlp hnpos hnx (mem_filter.mp hi).2
          exact mem_Icc.mpr ⟨Nat.div_pos (hyp.trans (Nat.le_of_dvd hnpos hd)) (by omega), Nat.div_le_div_right hnx⟩)
        fun i hi j hj heq => by
          rcases lt_trichotomy i j with h | h | h
          · exact ((hsep hi hj h).ne heq).elim
          · exact h
          · exact ((hsep hj hi h).ne heq.symm).elim
    have : sm.card + sp.card = S.card := card_filter_add_card_filter_not ..
    change S.card ≤ G.card + x / y; omega
  have hexc : ((exc x y).card : ℝ) ≤ 2 * x / y := by
    by_cases hxy : y ≤ x
    · let f : ℕ → ℝ := fun i => -(2 * (x : ℝ) / i)
      calc ((exc x y).card : ℝ) ≤ ∑ p ∈ Icc y x, (((range (x + 1)).filter fun n => n ≠ 0 ∧ p ^ 2 ∣ n).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ p ∈ Icc y x, (f (p + 1) - f p) := sum_le_sum fun p hp => by
            rw [Nat.card_multiples']
            have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := (mem_Icc.mp hp).1; omega)
            have hp0 : (0 : ℝ) < p := by linarith
            calc ((x / p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) ^ 2 := by
                  rw [← show ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 by push_cast; rfl]; exact Nat.cast_div_le
              _ ≤ f (p + 1) - f p := by
                  dsimp [f]; push_cast; field_simp; nlinarith [mul_nonneg (show (0 : ℝ) ≤ x by positivity) (sub_nonneg.mpr h1)]
        _ = f (x + 1) - f y := sum_Icc_sub hxy f
        _ ≤ 2 * x / y := by dsimp [f]; linarith [show (0 : ℝ) ≤ 2 * x / (↑(x + 1 : ℕ) : ℝ) by positivity]
    · simp [exc, Icc_eq_empty_of_lt (by omega : x < y)]; positivity
  have h1 : (L x : ℝ) ≤ ((x.smoothNumbersUpTo y ∪ exc x y).card : ℝ) + ((x / y : ℕ) : ℝ) := by exact_mod_cast hL
  have h2 : ((x.smoothNumbersUpTo y ∪ exc x y).card : ℝ) ≤ (x.smoothNumbersUpTo y).card + (exc x y).card := by
    exact_mod_cast card_union_le _ _
  linarith [Nat.cast_div_le (α := ℝ) (m := x) (n := y), show 2 * (x : ℝ) / y + (x : ℝ) / y = 3 * (x : ℝ) / y by ring]

end OMA.E437

open Filter in
theorem OMA.solution : type_of% @Erdos437.erdos_437.variants.little_o :=
  Asymptotics.isLittleO_iff.mpr fun c hc => by
    obtain ⟨k, hk⟩ := exists_nat_gt (6 / c)
    let y : ℕ := max k 2
    have hy : 2 ≤ y := le_max_right _ _
    have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have hcy : 6 ≤ (y : ℝ) * c := ((div_lt_iff₀ hc).mp (hk.trans_le (by exact_mod_cast le_max_left k 2))).le
    have hcoef : (3 : ℝ) / y ≤ c / 2 := (div_le_iff₀ hypos).mpr (by nlinarith)
    let C : ℕ := 2 ^ y.primesBelow.card
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ) / c)
    filter_upwards [eventually_ge_atTop (N * N)] with x hx
    have hC : (C : ℝ) ≤ c / 2 * x.sqrt := by
      have := (div_lt_iff₀ hc).mp (hN.trans_le (by exact_mod_cast Nat.le_sqrt.mpr hx : (N : ℝ) ≤ x.sqrt)); nlinarith
    have hsm : ((x.smoothNumbersUpTo y).card : ℝ) ≤ c / 2 * x := calc
      _ ≤ (C : ℝ) * x.sqrt := by exact_mod_cast Nat.smoothNumbersUpTo_card_le x y
      _ ≤ c / 2 * x.sqrt * x.sqrt := mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ c / 2 * x := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le x) (by positivity)
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    calc (Erdos437.L x : ℝ) ≤ (x.smoothNumbersUpTo y).card + 3 * x / y := OMA.E437.l_bnd x y hy
      _ = (x.smoothNumbersUpTo y).card + 3 / y * x := by ring
      _ ≤ c / 2 * x + c / 2 * x := add_le_add hsm (mul_le_mul_of_nonneg_right hcoef (by positivity))
      _ = c * x := by ring
