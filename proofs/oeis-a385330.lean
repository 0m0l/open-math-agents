import OMAStatements.S_oeis_a385330
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace RotatingStars
open OMA.S_oeis_a385330

private lemma order_at : ∀ n : ℕ, (stage n).current.order = n + 1
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (order_at n)

private lemma on_last (s : Star) : onGrid s (lastPoint s) :=
  ⟨-1, by simp [lastPoint, sub_eq_add_neg, div_eq_mul_inv]⟩

private lemma next_on (s : Star) (t : ℚ) : onGrid s (nextOn s t) :=
  ⟨⌊(t - s.phase) * s.order⌋ + 1, by simp [nextOn]⟩

private lemma next_gt (s : Star) (t : ℚ) (h : 0 < s.order) : t < nextOn s t :=
  (sub_lt_iff_lt_add').mp ((lt_div_iff₀ (Nat.cast_pos.mpr h)).mpr (Int.lt_floor_add_one _))

private lemma next_min (s : Star) {t q : ℚ} (h : 0 < s.order) (ht : t < q) (hq : onGrid s q) :
    nextOn s t ≤ q := by
  obtain ⟨j, rfl⟩ := hq
  have hp : (0 : ℚ) < s.order := Nat.cast_pos.mpr h
  have hf : ⌊(t - s.phase) * s.order⌋ + 1 ≤ j := by
    have := Int.floor_lt.mpr ((lt_div_iff₀ hp).mp (sub_lt_iff_lt_add'.mpr ht)); omega
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hf) hp.le)

private lemma nextPoint_spec (c : Star) (xs : List Star) (t : ℚ) :
    (∀ z ∈ c :: xs, nextPoint c xs t ≤ nextOn z t) ∧
    ∃ z ∈ c :: xs, nextPoint c xs t = nextOn z t := by
  induction xs with
  | nil => exact ⟨fun z hz => by rcases List.mem_singleton.mp hz with rfl; rfl, c, by simp, rfl⟩
  | cons x xs ih =>
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact (min_le_right _ _).trans (ih.1 _ List.mem_cons_self)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih.1 _ (List.mem_cons_of_mem _ hz))
    · rcases le_total (nextOn x t) (nextPoint c xs t) with h | h
      · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self, min_eq_left h⟩
      · obtain ⟨z, hz, e⟩ := ih.2
        refine ⟨z, ?_, (min_eq_right h).trans e⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)

private lemma pos_orders : ∀ n, ∀ z ∈ (stage n).current :: (stage n).older, 0 < z.order
  | 0, z, hz => by simp [stage] at hz; subst z; decide
  | n + 1, z, hz => by
    rcases List.mem_cons.mp hz with rfl | h
    · rw [order_at]; omega
    · exact pos_orders n _ h

private lemma advance (n : ℕ) :
    let c := (stage n).current
    let u := nextPoint c (stage n).older (lastPoint c)
    lastPoint c < u ∧ u ≤ c.phase := by
  dsimp only
  let c := (stage n).current
  have pos : 0 < c.order := by dsimp [c]; rw [order_at]; omega
  have hp : (0 : ℚ) < c.order := Nat.cast_pos.mpr pos
  refine ⟨?_, ((nextPoint_spec c _ _).1 c List.mem_cons_self).trans
    (next_min _ pos (by change c.phase - 1 / c.order < c.phase; linarith [one_div_pos.mpr hp]) ⟨0, by simp [c]⟩)⟩
  obtain ⟨z, hz, e⟩ := (nextPoint_spec c (stage n).older (lastPoint c)).2
  rw [e]; exact next_gt _ _ (pos_orders _ _ hz)

private lemma prev_between (n : ℕ) (hn : 1 ≤ n) :
    lastPoint (stage (n + 1)).current < lastPoint (stage n).current ∧
    lastPoint (stage n).current < (stage (n + 1)).current.phase := by
  let c := (stage n).current
  let l := lastPoint c
  let u := nextPoint c (stage n).older l
  have h : l < u ∧ u ≤ c.phase := advance n
  have hn' : (1 : ℚ) < c.order := by dsimp [c]; rw [order_at]; exact Nat.one_lt_cast.mpr (by omega)
  have gap : u - l ≤ 1 / c.order := by dsimp [l, lastPoint]; linarith [h.2]
  have sep : 1 / (c.order : ℚ) < 2 / (c.order + 1) :=
    (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  change (l + u) / 2 - 1 / ((c.order + 1 : ℕ) : ℚ) < l ∧ l < (l + u) / 2
  push_cast
  constructor <;> linarith [h.1, show 2 / (c.order + 1) = 2 * (1 / (c.order + 1 : ℚ)) by ring]

private lemma frac_norm (j : ℤ) (m : ℕ) (hm : 0 < m) : padicNorm 2 ((j : ℚ) / m) ≤ m := by
  have h : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have nrm : (padicNorm 2 (m : ℚ))⁻¹ = (2 : ℚ) ^ padicValNat 2 m := by
    rw [padicNorm.eq_zpow_of_nonzero h, ← padicValRat_of_nat]; simp
  rw [padicNorm.div, div_eq_mul_inv, nrm]
  have bd : (2 : ℚ) ^ padicValNat 2 m ≤ m := by exact_mod_cast Nat.le_of_dvd hm pow_padicValNat_dvd
  exact (mul_le_mul_of_nonneg_right (padicNorm.of_int j) (pow_nonneg (by norm_num) _)).trans
    (by simpa using bd)

private lemma grid_level {s : Star} {e : ℕ} (pos : 0 < s.order) (ord : s.order < 2 ^ e)
    (ph : padicNorm 2 s.phase = (2 : ℚ) ^ e) {q : ℚ} (hq : onGrid s q) : padicNorm 2 q = (2 : ℚ) ^ e := by
  obtain ⟨j, rfl⟩ := hq
  have lt : padicNorm 2 ((j : ℚ) / s.order) < (2 : ℚ) ^ e :=
    (frac_norm j _ pos).trans_lt (by exact_mod_cast ord)
  rw [padicNorm.add_eq_max_of_ne (by rw [ph]; exact lt.ne'), ph, max_eq_left lt.le]

private lemma ord_lt_pow : ∀ t : ℕ, 2 ≤ t → t + 1 < 2 ^ t
  | 0, h | 1, h => by omega
  | 2, _ => by decide
  | t + 3, _ => by rw [pow_succ]; have := ord_lt_pow (t + 2) (by omega); omega

private lemma neighbor_old (t : ℕ) (ht : 1 ≤ t) :
    let s := stage (t + 1)
    let u := nextPoint s.current s.older (lastPoint s.current)
    ∃ z ∈ s.older, onGrid z u := by
  let s := stage (t + 1); let l := lastPoint s.current; let u := nextPoint s.current s.older l
  let p := (stage t).current
  have btw := prev_between t ht
  have posp : 0 < p.order := by dsimp [p]; rw [order_at]; omega
  have pos : (0 : ℚ) < s.current.order := Nat.cast_pos.mpr (by dsimp [s]; rw [order_at]; omega)
  have less : u < s.current.phase := lt_of_le_of_lt
    (((nextPoint_spec s.current s.older l).1 p (List.mem_cons_of_mem _ List.mem_cons_self)).trans
      (next_min _ posp btw.1 (on_last _))) btw.2
  have gt : l < u := (advance (t + 1)).1
  obtain ⟨z, hz, e⟩ := (nextPoint_spec s.current s.older l).2
  rcases List.mem_cons.mp hz with rfl | mem
  · obtain ⟨j, hj⟩ : onGrid s.current u := by
      change onGrid _ (nextPoint _ _ _); rw [e]; exact next_on _ _
    have ha : (-1 : ℤ) < j := Int.cast_lt.mp <| (div_lt_div_iff_of_pos_right pos).mp <| by
      unfold l lastPoint at gt; rw [hj] at gt; push_cast; rw [neg_div]; linarith
    have hb : j < 0 := Int.cast_lt.mp <|
      ((div_neg_iff.mp (by rw [hj] at less; linarith : (j : ℚ) / s.current.order < 0)).resolve_left
        (fun h => by linarith [h.2])).1
    omega
  · exact ⟨z, mem, by rw [e]; exact next_on _ _⟩

private lemma norm_two : padicNorm 2 (2 : ℚ) = 1 / 2 := by
  simpa using padicNorm.padicNorm_p (p := 2) (by decide)

private lemma levels (t : ℕ) :
    (∀ q, onGrid (stage t).current q → padicNorm 2 q ≤ (2 : ℚ) ^ t) ∧
    (∀ z ∈ (stage t).older, ∀ q, onGrid z q → padicNorm 2 q < (2 : ℚ) ^ t) ∧
    (2 ≤ t → ∀ q, onGrid (stage t).current q → padicNorm 2 q = (2 : ℚ) ^ t) := by
  induction t with
  | zero => exact ⟨fun q ⟨j, hj⟩ => by simpa [stage, hj] using padicNorm.of_int (p := 2) j,
      by simp [stage], by omega⟩
  | succ t ih =>
    obtain ⟨weak, old, strong⟩ := ih
    have old' : ∀ z ∈ (stage (t + 1)).older, ∀ q, onGrid z q → padicNorm 2 q < (2 : ℚ) ^ (t + 1) := by
      intro z hz q hq
      have up : (2 : ℚ) ^ t < (2 : ℚ) ^ (t + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℚ) < 2) t]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (weak _ hq).trans_lt up
      · exact (old _ hz _ hq).trans up
    rcases t with _ | t
    · refine ⟨fun q ⟨j, hj⟩ => ?_, old', by omega⟩
      have ph : (stage 1).current.phase = -1 / 2 := by norm_num [stage, step, lastPoint, nextPoint, nextOn]
      have sz : (stage 1).current.order = 2 := rfl
      rw [hj, ph, sz, show (-1 / 2 : ℚ) + j / (2 : ℕ) = ((j - 1 : ℤ) : ℚ) / (2 : ℕ) by push_cast; ring]
      simpa using frac_norm (j - 1) 2 (by decide)
    · have ex : ∀ q, onGrid (stage (t + 2)).current q → padicNorm 2 q = (2 : ℚ) ^ (t + 2) := by
        refine fun q h => grid_level (by rw [order_at]; omega)
          (by rw [order_at]; exact ord_lt_pow _ (by omega)) ?_ h
        cases t with
        | zero =>
          have ph : (stage 2).current.phase = -3 / 4 := by norm_num [stage, step, lastPoint, nextPoint, nextOn, min_def]
          have n3 : padicNorm 2 (3 : ℚ) = 1 := (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by decide)
          rw [ph, show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.div, padicNorm.neg, padicNorm.mul, n3, norm_two]
          norm_num
        | succ t =>
          let s := stage (t + 2); let l := lastPoint s.current; let u := nextPoint s.current s.older l
          have hl : padicNorm 2 l = (2 : ℚ) ^ (t + 2) := strong (by omega) _ (on_last _)
          obtain ⟨z, hz, hit⟩ := neighbor_old (t + 1) (by omega)
          have hu : padicNorm 2 u < (2 : ℚ) ^ (t + 2) := old z hz _ hit
          change padicNorm 2 ((l + u) / 2) = _
          rw [padicNorm.div, padicNorm.add_eq_max_of_ne (by rw [hl]; exact hu.ne'), hl,
            max_eq_left hu.le, norm_two, pow_succ _ (t + 2)]
          ring
      exact ⟨fun q h => (ex q h).le, old', fun _ => ex⟩

private lemma prior_mem (i j : ℕ) (lt : i < j) : (stage i).current ∈ (stage j).older := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self

theorem no_replacement (i j : ℕ) (lt : i < j) (q : ℚ) :
    (onGrid (stage i).current q ∧ onGrid (stage j).current q) ↔ i = 0 ∧ j = 1 ∧ ∃ k : ℤ, q = k := by
  constructor
  · rintro ⟨old, new⟩
    by_cases h : 2 ≤ j
    · linarith [(levels j).2.1 _ (prior_mem i j lt) _ old, (levels j).2.2 h _ new]
    · have : i = 0 ∧ j = 1 := by omega
      rcases this with ⟨rfl, rfl⟩
      obtain ⟨k, hk⟩ := old
      exact ⟨rfl, rfl, k, by simpa [stage] using hk⟩
  · rintro ⟨rfl, rfl, k, rfl⟩
    refine ⟨⟨k, by simp [stage]⟩, ⟨2 * k + 1, ?_⟩⟩
    have ph : (stage 1).current.phase = -1 / 2 := by norm_num [stage, step, lastPoint, nextPoint, nextOn]
    rw [ph, order_at]; push_cast; ring

end RotatingStars

theorem OMA.solution : type_of% @OMA.S_oeis_a385330.main := RotatingStars.no_replacement
