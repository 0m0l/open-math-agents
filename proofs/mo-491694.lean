import OMAStatements.S_mo_491694
import Mathlib

open OMA.S_mo_491694

namespace Sol491694

theorem lemA (a d r : ℕ) (hd : 0 < d) : d ∣ r * a ↔ d / Nat.gcd a d ∣ r := by
  have hg : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_right a hd
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right a d
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a d
  have hdiv : d / Nat.gcd a d = d' := Nat.div_eq_of_eq_mul_right hg hd'
  have hdiva : a / Nat.gcd a d = a' := Nat.div_eq_of_eq_mul_right hg ha'
  have hcop : Nat.Coprime a' d' := by
    have h := Nat.coprime_div_gcd_div_gcd hg
    rwa [hdiv, hdiva] at h
  rw [hdiv]
  clear hdiv hdiva
  generalize Nat.gcd a d = g at hg hd' ha'
  subst hd' ha'
  have e : r * (g * a') = g * (r * a') := by ring
  rw [e]
  constructor
  · intro h
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop.symm (Nat.dvd_of_mul_dvd_mul_left hg h)
  · intro h
    exact Nat.mul_dvd_mul_left g (Dvd.dvd.mul_right h a')

theorem order_pos (x : QFrac) : 0 < qOrder x :=
  Nat.div_pos (Nat.le_of_dvd x.den_pos (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ x.den_pos)

theorem lemB (x : QFrac) (r : ℕ) :
    qModZEq (qSmul r x) qZero ↔ (x.den : ℤ) ∣ (r : ℤ) * x.num := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (r : ℤ) * x.num * ((1 : ℕ) : ℤ) - 0 * (x.den : ℤ)
        = k * ((x.den : ℤ) * ((1 : ℕ) : ℤ)) := hk
    push_cast at hk'
    exact ⟨k, by linear_combination hk'⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    show (r : ℤ) * x.num * ((1 : ℕ) : ℤ) - 0 * (x.den : ℤ)
        = k * ((x.den : ℤ) * ((1 : ℕ) : ℤ))
    push_cast
    linear_combination hk

theorem lemC (x : QFrac) (r : ℕ) : (x.den : ℤ) ∣ (r : ℤ) * x.num ↔ qOrder x ∣ r := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
  exact lemA x.num.natAbs x.den r x.den_pos

theorem lemD (x y : QFrac) (h : qModZEq x y) (r : ℕ)
    (hx : (x.den : ℤ) ∣ (r : ℤ) * x.num) : (y.den : ℤ) ∣ (r : ℤ) * y.num := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := hx
  have hx0 : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  refine ⟨m - r * k, ?_⟩
  apply mul_left_cancel₀ hx0
  linear_combination (y.den : ℤ) * hm - (r : ℤ) * hk

theorem qsymm {x y : QFrac} (h : qModZEq x y) : qModZEq y x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by linear_combination -hk⟩

theorem order_eq (x y : QFrac) (h : qModZEq x y) : qOrder x = qOrder y :=
  Nat.dvd_antisymm
    ((lemC x _).1 (lemD y x (qsymm h) _ ((lemC y _).2 dvd_rfl)))
    ((lemC y _).1 (lemD x y h _ ((lemC x _).2 dvd_rfl)))

theorem order_zero : qOrder qZero = 1 := by
  first
    | rfl
    | decide
    | simp [qOrder, qZero]

theorem local_out (α : GlobalBrauerClass) (v : ℕ) (hv : v ∉ α.supp) : localIndex α v = 1 := by
  have h := order_eq _ _ (α.unramified_outside v hv)
  rw [order_zero] at h
  exact h

theorem lemLcm (l : List ℕ) (f : ℕ → ℕ) (r : ℕ) : listLcm l f ∣ r ↔ ∀ v ∈ l, f v ∣ r := by
  induction l with
  | nil => simp [listLcm]
  | cons a t ih =>
    simp only [listLcm, List.mem_cons, forall_eq_or_imp]
    rw [Nat.lcm_dvd_iff, ih]

theorem part2a (α : GlobalBrauerClass) (r : ℕ) :
    globalIndex α ∣ r ↔ ∀ v : ℕ, localIndex α v ∣ r := by
  rw [show globalIndex α = listLcm α.supp (localIndex α) from rfl, lemLcm]
  constructor
  · intro h v
    by_cases hv : v ∈ α.supp
    · exact h v hv
    · rw [local_out α v hv]
      exact one_dvd _
  · intro h v _
    exact h v

theorem part1 : part1_qmodz_order_characterization := by
  unfold part1_qmodz_order_characterization
  exact ⟨order_pos, fun x r => (lemB x r).trans (lemC x r), order_eq⟩

theorem part2 : part2_hasse_principle_sb_r := by
  unfold part2_hasse_principle_sb_r
  have key2 : ∀ n : ℕ, 0 < n → n < 3 → n ∣ 2 := by
    intro n h1 h2
    interval_cases n <;> decide
  have key1 : ∀ n : ℕ, 0 < n → n < 2 → n ∣ 1 := by
    intro n h1 h2
    interval_cases n <;> decide
  refine ⟨fun α r => part2a α r, ?_, ?_⟩
  · intro α h
    by_contra hcon
    have hall : ∀ v, localIndex α v ∣ 2 := by
      intro v
      by_contra hv
      have h3 : localIndex α v < 3 := by
        by_contra h3
        exact hcon ⟨v, hv, by omega⟩
      exact hv (key2 _ (order_pos _) h3)
    have h2 : globalIndex α ∣ 2 := (part2a α 2).2 hall
    have h4 := Nat.le_of_dvd (by norm_num) h2
    omega
  · intro α h
    by_contra hcon
    have hall : ∀ v, localIndex α v ∣ 1 := by
      intro v
      by_contra hv
      have h3 : localIndex α v < 2 := by
        by_contra h3
        exact hcon ⟨v, hv, by omega⟩
      exact hv (key1 _ (order_pos _) h3)
    have h2 : globalIndex α ∣ 1 := (part2a α 1).2 hall
    have h4 := Nat.le_of_dvd (by norm_num) h2
    omega

def exInv : ℕ → QFrac
  | 0 => ⟨1, 2, by decide⟩
  | 1 => ⟨1, 2, by decide⟩
  | 2 => ⟨1, 3, by decide⟩
  | 3 => ⟨2, 3, by decide⟩
  | _ => qZero

theorem qrefl (x : QFrac) : qModZEq x x := ⟨0, by ring⟩

def exAlpha : GlobalBrauerClass where
  supp := [0, 1, 2, 3]
  supp_nodup := by decide
  inv := exInv
  unramified_outside := by
    intro v hv
    match v, hv with
    | 0, h => exact absurd (by simp) h
    | 1, h => exact absurd (by simp) h
    | 2, h => exact absurd (by simp) h
    | 3, h => exact absurd (by simp) h
    | n + 4, _ => exact qrefl qZero
  reciprocity := ⟨2, by
    first
      | decide
      | rfl
      | norm_num [sumQFrac, qAdd, exInv, qZero]⟩

theorem part3 : part3_index6_all_local_lt_4 := by
  unfold part3_index6_all_local_lt_4
  have h6 : globalIndex exAlpha = 6 := by
    first
      | decide
      | rfl
  refine ⟨exAlpha, h6, ?_, ?_⟩
  · show ¬ (globalIndex exAlpha ∣ 2)
    rw [h6]
    decide
  · intro v
    match v with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | n + 4 =>
      show qOrder qZero < 4
      rw [order_zero]
      decide

def T (x : QFrac) : ℤ := 6 * x.num / (x.den : ℤ)

theorem T_spec (x : QFrac) (h : qOrder x ∣ 6) : (x.den : ℤ) * T x = 6 * x.num := by
  have hd : (x.den : ℤ) ∣ ((6 : ℕ) : ℤ) * x.num := (lemC x 6).2 h
  have hd' : (x.den : ℤ) ∣ 6 * x.num := by exact_mod_cast hd
  exact Int.mul_ediv_cancel' hd'

theorem T_two (x : QFrac) (h : qOrder x ∣ 6) : (2 : ℤ) ∣ T x ↔ qOrder x ∣ 3 := by
  have hs := T_spec x h
  have hx0 : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  rw [← lemC x 3]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc] at hs
    push_cast
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hx0
    push_cast at hc
    linarith

theorem T_three (x : QFrac) (h : qOrder x ∣ 6) : (3 : ℤ) ∣ T x ↔ qOrder x ∣ 2 := by
  have hs := T_spec x h
  have hx0 : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  rw [← lemC x 2]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc] at hs
    push_cast
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hx0
    push_cast at hc
    linarith

theorem T_add (x y : QFrac) (hx : qOrder x ∣ 6) (hy : qOrder y ∣ 6) :
    qOrder (qAdd x y) ∣ 6 ∧ T (qAdd x y) = T x + T y := by
  have hsx := T_spec x hx
  have hsy := T_spec y hy
  have key : 6 * (qAdd x y).num = ((qAdd x y).den : ℤ) * (T x + T y) := by
    show 6 * (x.num * (y.den : ℤ) + y.num * (x.den : ℤ))
      = ((x.den * y.den : ℕ) : ℤ) * (T x + T y)
    push_cast
    linear_combination (-(y.den : ℤ)) * hsx - (x.den : ℤ) * hsy
  refine ⟨(lemC (qAdd x y) 6).1 ⟨T x + T y, by exact_mod_cast key⟩, ?_⟩
  show 6 * (qAdd x y).num / ((qAdd x y).den : ℤ) = T x + T y
  rw [key]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (qAdd x y).den_pos.ne')

theorem T_sum (f : ℕ → QFrac) (l : List ℕ) (h : ∀ v ∈ l, qOrder (f v) ∣ 6) :
    qOrder (sumQFrac l f) ∣ 6 ∧ T (sumQFrac l f) = (l.map (fun v => T (f v))).sum := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · show qOrder qZero ∣ 6
      rw [order_zero]
      exact one_dvd _
    · show T qZero = 0
      simp [T, qZero]
  | cons a t ih =>
    have ih' := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have ha := h a (by simp)
    have h2 := T_add (f a) (sumQFrac t f) ha ih'.1
    refine ⟨h2.1, ?_⟩
    show T (qAdd (f a) (sumQFrac t f)) = T (f a) + (t.map (fun v => T (f v))).sum
    rw [h2.2, ih'.2]

theorem T_recip (s : QFrac) (h : qModZEq s qZero) : (6 : ℤ) ∣ T s := by
  obtain ⟨k, hk⟩ := h
  have hk' : s.num * ((1 : ℕ) : ℤ) - 0 * (s.den : ℤ)
      = k * ((s.den : ℤ) * ((1 : ℕ) : ℤ)) := hk
  push_cast at hk'
  have hs : s.num = k * s.den := by linarith
  refine ⟨k, ?_⟩
  show 6 * s.num / (s.den : ℤ) = 6 * k
  rw [hs, ← mul_assoc]
  exact Int.mul_ediv_cancel _ (by exact_mod_cast s.den_pos.ne')

theorem part4 : part4_min_four_ramified_places := by
  intro α hg hlt
  have hidx : ∀ v, localIndex α v = 1 ∨ localIndex α v = 2 ∨ localIndex α v = 3 := by
    intro v
    have h1 : 0 < localIndex α v := order_pos (α.inv v)
    have h2 := hlt v
    omega
  have h6 : ∀ v, qOrder (α.inv v) ∣ 6 := by
    intro v
    show localIndex α v ∣ 6
    rcases hidx v with h | h | h <;> rw [h] <;> decide
  have hrec : (6 : ℤ) ∣ ∑ v ∈ α.supp.toFinset, T (α.inv v) := by
    have h1 := T_sum α.inv α.supp (fun v _ => h6 v)
    rw [List.sum_toFinset _ α.supp_nodup, ← h1.2]
    exact T_recip _ α.reciprocity
  have hglob : ∀ r, (∀ v ∈ α.supp, localIndex α v ∣ r) → 6 ∣ r := by
    intro r h
    have h1 := (lemLcm α.supp (localIndex α) r).2 h
    rwa [show listLcm α.supp (localIndex α) = 6 from hg] at h1
  obtain ⟨u1, hu1, hu1i⟩ : ∃ u ∈ α.supp, localIndex α u = 2 := by
    by_contra hcon
    push_neg at hcon
    have h63 : 6 ∣ 3 := hglob 3 (fun v hv => by
      rcases hidx v with h | h | h
      · simp [h]
      · exact absurd h (hcon v hv)
      · simp [h])
    omega
  obtain ⟨w1, hw1, hw1i⟩ : ∃ w ∈ α.supp, localIndex α w = 3 := by
    by_contra hcon
    push_neg at hcon
    have h62 : 6 ∣ 2 := hglob 2 (fun v hv => by
      rcases hidx v with h | h | h
      · simp [h]
      · simp [h]
      · exact absurd h (hcon v hv))
    omega
  have hS1 : u1 ∈ α.supp.toFinset := List.mem_toFinset.2 hu1
  have hS2 : w1 ∈ α.supp.toFinset := List.mem_toFinset.2 hw1
  obtain ⟨u2, hu2, hne2, hu2i⟩ : ∃ u ∈ α.supp, u ≠ u1 ∧ localIndex α u = 2 := by
    by_contra hcon
    push_neg at hcon
    have hdv : (2 : ℤ) ∣ ∑ v ∈ α.supp.toFinset.erase u1, T (α.inv v) := by
      apply Finset.dvd_sum
      intro v hv
      rw [Finset.mem_erase, List.mem_toFinset] at hv
      refine (T_two _ (h6 v)).2 ?_
      show localIndex α v ∣ 3
      rcases hidx v with h | h | h
      · simp [h]
      · exact absurd h (hcon v hv.2 hv.1)
      · simp [h]
    have hsplit := Finset.add_sum_erase α.supp.toFinset (fun v => T (α.inv v)) hS1
    have h2S : (2 : ℤ) ∣ ∑ v ∈ α.supp.toFinset, T (α.inv v) :=
      Dvd.dvd.trans (by norm_num) hrec
    rw [← hsplit] at h2S
    have h2T : (2 : ℤ) ∣ T (α.inv u1) := (dvd_add_left hdv).1 h2S
    have h3 : localIndex α u1 ∣ 3 := (T_two _ (h6 u1)).1 h2T
    rw [hu1i] at h3
    omega
  obtain ⟨w2, hw2, hne3, hw2i⟩ : ∃ w ∈ α.supp, w ≠ w1 ∧ localIndex α w = 3 := by
    by_contra hcon
    push_neg at hcon
    have hdv : (3 : ℤ) ∣ ∑ v ∈ α.supp.toFinset.erase w1, T (α.inv v) := by
      apply Finset.dvd_sum
      intro v hv
      rw [Finset.mem_erase, List.mem_toFinset] at hv
      refine (T_three _ (h6 v)).2 ?_
      show localIndex α v ∣ 2
      rcases hidx v with h | h | h
      · simp [h]
      · simp [h]
      · exact absurd h (hcon v hv.2 hv.1)
    have hsplit := Finset.add_sum_erase α.supp.toFinset (fun v => T (α.inv v)) hS2
    have h3S : (3 : ℤ) ∣ ∑ v ∈ α.supp.toFinset, T (α.inv v) :=
      Dvd.dvd.trans (by norm_num) hrec
    rw [← hsplit] at h3S
    have h3T : (3 : ℤ) ∣ T (α.inv w1) := (dvd_add_left hdv).1 h3S
    have h3 : localIndex α w1 ∣ 2 := (T_three _ (h6 w1)).1 h3T
    rw [hw1i] at h3
    omega
  refine ⟨⟨u1, u2, hu1, hu2, hne2.symm, hu1i, hu2i⟩,
    ⟨w1, w2, hw1, hw2, hne3.symm, hw1i, hw2i⟩, ?_⟩
  have a1 : u1 ≠ u2 := hne2.symm
  have a2 : u1 ≠ w1 := by
    intro h
    rw [h] at hu1i
    omega
  have a3 : u1 ≠ w2 := by
    intro h
    rw [h] at hu1i
    omega
  have a4 : u2 ≠ w1 := by
    intro h
    rw [h] at hu2i
    omega
  have a5 : u2 ≠ w2 := by
    intro h
    rw [h] at hu2i
    omega
  have a6 : w1 ≠ w2 := hne3.symm
  have hnd : [u1, u2, w1, w2].Nodup := by
    simp [a1, a2, a3, a4, a5, a6]
  have hsub : [u1, u2, w1, w2] ⊆ α.supp := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlen := (List.subperm_of_subset hnd hsub).length_le
  simpa using hlen

end Sol491694

theorem OMA.solution : type_of% @OMA.S_mo_491694.main :=
  ⟨Sol491694.part1, Sol491694.part2, Sol491694.part3, Sol491694.part4⟩
