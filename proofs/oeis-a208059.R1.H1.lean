import OMAReductions.R_oeis_a208059_R1
import Mathlib.Data.Nat.Digits.Lemmas

-- Step oeis-a208059.R1.H1: hypothesis H1 of reduction oeis-a208059.R1
-- Credit: @para1lel

open OMA.S_oeis_a208059

private lemma nat_digits_len_le (m : ℕ) : (Nat.digits 10 m).length ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      rw [Nat.digits_def' (by decide : 1 < 10) hpos]
      simp only [List.length_cons]
      have hlt : (k + 1) / 10 < k + 1 := Nat.div_lt_self hpos (by decide)
      have h1 := ih ((k + 1) / 10) hlt
      omega

private lemma sdigits_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    sdigits x = (Nat.digits 10 x.natAbs).reverse.map (fun d : ℕ => (d : ℤ) * Int.sign x) := by
  unfold sdigits
  rw [if_neg hx]
  have hcoe : ∀ l : List ℕ,
      ((do let a ← l; pure (a : ℤ)) : List ℤ).map (fun d => d * Int.sign x) =
        l.map (fun d : ℕ => (d : ℤ) * Int.sign x) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      change (a : ℤ) * Int.sign x :: ((do let b ← t; pure (b : ℤ)) : List ℤ).map (fun d => d * Int.sign x) =
        (a : ℤ) * Int.sign x :: t.map (fun d : ℕ => (d : ℤ) * Int.sign x)
      rw [ih]
  exact hcoe (Nat.digits 10 x.natAbs).reverse

private lemma sdigits_ne_nil (x : ℤ) : sdigits x ≠ [] := by
  by_cases hx : x = 0
  · subst hx; simp [sdigits]
  · rw [sdigits_of_ne_zero hx]
    have hnat : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
    have hd : Nat.digits 10 x.natAbs ≠ [] :=
      (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hnat
    simp [hd]

private lemma sdigits_len_pos (x : ℤ) : 0 < (sdigits x).length :=
  List.length_pos_iff.mpr (sdigits_ne_nil x)

private lemma sdigits_len_le (x : ℤ) : (sdigits x).length ≤ x.natAbs + 1 := by
  by_cases hx : x = 0
  · subst hx; simp [sdigits]
  · rw [sdigits_of_ne_zero hx]
    simp only [List.length_map, List.length_reverse]
    have := nat_digits_len_le x.natAbs
    omega

private lemma sdigits_mem_bound (x : ℤ) {d : ℤ} (hd : d ∈ sdigits x) : -9 ≤ d ∧ d ≤ 9 := by
  by_cases hx : x = 0
  · subst hx
    simp only [sdigits, ↓reduceIte, List.mem_singleton] at hd
    omega
  · rw [sdigits_of_ne_zero hx] at hd
    simp only [List.mem_map, List.mem_reverse] at hd
    rcases hd with ⟨a, ha, rfl⟩
    have ha10 : a < 10 := Nat.digits_lt_base (by decide : 1 < 10) ha
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]; omega
    · exact absurd rfl hx
    · rw [Int.sign_eq_one_of_pos hpos]; omega

private lemma sdigits_nonneg_of_pos {x : ℤ} (hx : 0 < x) {d : ℤ} (hd : d ∈ sdigits x) :
    0 ≤ d := by
  rw [sdigits_of_ne_zero (ne_of_gt hx)] at hd
  simp only [List.mem_map, List.mem_reverse] at hd
  rcases hd with ⟨a, _, rfl⟩
  rw [Int.sign_eq_one_of_pos hx]
  omega

private lemma sdigits_nonpos_of_neg {x : ℤ} (hx : x < 0) {d : ℤ} (hd : d ∈ sdigits x) :
    d ≤ 0 := by
  rw [sdigits_of_ne_zero (ne_of_lt hx)] at hd
  simp only [List.mem_map, List.mem_reverse] at hd
  rcases hd with ⟨a, _, rfl⟩
  rw [Int.sign_eq_neg_one_of_neg hx]
  omega

private lemma list_nat_le_sum_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons h t ih =>
    simp only [List.mem_cons] at ha
    simp only [List.sum_cons]
    rcases ha with rfl | ht
    · omega
    · have := ih ht; omega

private lemma sdigits_sum_natAbs_pos {x : ℤ} (hx : x ≠ 0) :
    1 ≤ ((sdigits x).map Int.natAbs).sum := by
  have hnat : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hd_ne : Nat.digits 10 x.natAbs ≠ [] :=
    (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hnat
  let a := (Nat.digits 10 x.natAbs).getLast hd_ne
  have ha_mem : a ∈ Nat.digits 10 x.natAbs := List.getLast_mem hd_ne
  have ha_ne : a ≠ 0 := Nat.getLast_digit_ne_zero 10 hnat
  have hmem : ((a : ℤ) * Int.sign x) ∈ sdigits x := by
    rw [sdigits_of_ne_zero hx]
    simp only [List.mem_map, List.mem_reverse]
    exact ⟨a, ha_mem, rfl⟩
  have habs_mem : ((a : ℤ) * Int.sign x).natAbs ∈ (sdigits x).map Int.natAbs :=
    List.mem_map_of_mem hmem
  have habs_eq : ((a : ℤ) * Int.sign x).natAbs = a := by
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]; simp
    · exact absurd rfl hx
    · rw [Int.sign_eq_one_of_pos hpos]; simp
  have hle := list_nat_le_sum_of_mem habs_mem
  omega

private lemma sdigits_eq_singleton {x : ℤ} (hx : x ≠ 0) (hle : x.natAbs ≤ 9) :
    sdigits x = [x] := by
  rw [sdigits_of_ne_zero hx]
  have hnat : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hd : Nat.digits 10 x.natAbs = [x.natAbs] :=
    Nat.digits_of_lt 10 x.natAbs hnat (by omega)
  rw [hd]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg]; congr 1; omega
  · exact absurd rfl hx
  · rw [Int.sign_eq_one_of_pos hpos]; congr 1; omega

private lemma sdigits_len_ge_two {x : ℤ} (hge : 10 ≤ x.natAbs) :
    2 ≤ (sdigits x).length := by
  have hx : x ≠ 0 := by omega
  rw [sdigits_of_ne_zero hx]
  simp only [List.length_map, List.length_reverse]
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x.natAbs)]
  simp only [List.length_cons]
  have hdiv : x.natAbs / 10 ≠ 0 := by omega
  have hne : Nat.digits 10 (x.natAbs / 10) ≠ [] :=
    (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hdiv
  have hpos : 0 < (Nat.digits 10 (x.natAbs / 10)).length := List.length_pos_iff.mpr hne
  omega

private lemma sdigits_len_two_eq {x : ℤ} (hge : 10 ≤ x.natAbs) (hlen : (sdigits x).length = 2) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 9 ∧ v ≤ 9 ∧ x.natAbs = 10 * u + v ∧
      sdigits x = [(u : ℤ) * Int.sign x, (v : ℤ) * Int.sign x] := by
  have hx : x ≠ 0 := by omega
  rw [sdigits_of_ne_zero hx] at hlen ⊢
  simp only [List.length_map, List.length_reverse] at hlen
  have hdef := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x.natAbs)
  rw [hdef] at hlen ⊢
  simp only [List.length_cons] at hlen
  have hlen1 : (Nat.digits 10 (x.natAbs / 10)).length = 1 := by omega
  have hlt10 : x.natAbs / 10 < 10 := by
    by_contra hbig
    have hge10 : 10 ≤ x.natAbs / 10 := by omega
    have hdef2 := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x.natAbs / 10)
    rw [hdef2] at hlen1
    simp only [List.length_cons] at hlen1
    have hne : Nat.digits 10 (x.natAbs / 10 / 10) ≠ [] :=
      (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr (by omega)
    have hpos := List.length_pos_iff.mpr hne
    omega
  have hd1 : Nat.digits 10 (x.natAbs / 10) = [x.natAbs / 10] :=
    Nat.digits_of_lt 10 (x.natAbs / 10) (by omega) hlt10
  rw [hd1]
  refine ⟨x.natAbs / 10, x.natAbs % 10, by omega, by omega, by omega, by omega, ?_⟩
  simp

private lemma state_zero (n : ℕ) : state n 0 = ((n : ℤ), sdigits n) := rfl

private lemma state_succ (n k : ℕ) : state n (k + 1) = step (state n k) :=
  Function.iterate_succ_apply' step k ((n : ℤ), sdigits n)

private lemma queue_ne_nil (n k : ℕ) : (state n k).2 ≠ [] := by
  induction k with
  | zero => exact sdigits_ne_nil n
  | succ k ih =>
    rw [state_succ]
    rcases hst : state n k with ⟨x, q⟩
    rw [hst] at ih
    cases q with
    | nil => exact absurd rfl ih
    | cons d q' =>
      simp only [step]
      intro hemp
      exact sdigits_ne_nil (x - d) (List.append_eq_nil_iff.mp hemp).2

private lemma queue_len_pos (n k : ℕ) : 0 < (state n k).2.length :=
  List.length_pos_iff.mpr (queue_ne_nil n k)

private lemma queue_len_step (n k : ℕ) :
    (state n (k + 1)).2.length + 1 =
      (state n k).2.length + (sdigits (state n (k + 1)).1).length := by
  have hne := queue_ne_nil n k
  rw [state_succ]
  rcases hst : state n k with ⟨x, q⟩
  rw [hst] at hne
  cases q with
  | nil => exact absurd rfl hne
  | cons d q' =>
    simp only [step, List.length_append, List.length_cons]
    omega

private lemma queue_len_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (state n a).2.length ≤ (state n b).2.length := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hs := queue_len_step n m
    have hp := sdigits_len_pos (state n (m + 1)).1
    change (state n a).2.length ≤ (state n (m + 1)).2.length
    omega

private lemma queue_mem_bound (n k : ℕ) {d : ℤ} (hd : d ∈ (state n k).2) :
    -9 ≤ d ∧ d ≤ 9 := by
  induction k generalizing d with
  | zero => exact sdigits_mem_bound n hd
  | succ k ih =>
    have hne := queue_ne_nil n k
    rw [state_succ] at hd
    rcases hst : state n k with ⟨x, q⟩
    rw [hst] at hd hne
    cases q with
    | nil => exact absurd rfl hne
    | cons a q' =>
      simp only [step, List.mem_append] at hd
      rcases hd with hq' | hsd
      · exact ih (by rw [hst]; exact List.mem_cons_of_mem a hq')
      · exact sdigits_mem_bound (x - a) hsd

private lemma state_step_diff (n k : ℕ) :
    -9 ≤ (state n (k + 1)).1 - (state n k).1 ∧ (state n (k + 1)).1 - (state n k).1 ≤ 9 := by
  have hne := queue_ne_nil n k
  rw [state_succ]
  rcases hst : state n k with ⟨x, q⟩
  rw [hst] at hne
  cases q with
  | nil => exact absurd rfl hne
  | cons d q' =>
    simp only [step]
    have hb := queue_mem_bound n k (d := d) (by rw [hst]; exact List.mem_cons_self)
    omega

private lemma state_diff_bound (n a b : ℕ) (hab : a ≤ b) :
    (state n a).1.natAbs ≤ (state n b).1.natAbs + 9 * (b - a) := by
  have aux : ∀ k : ℕ, (state n a).1.natAbs ≤ (state n (a + k)).1.natAbs + 9 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := state_step_diff n (a + k)
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      omega
  have h := aux (b - a)
  rw [Nat.add_sub_of_le hab] at h
  exact h

private lemma queue_ends_with_sdigits (n k : ℕ) :
    ∃ pref : List ℤ, (state n k).2 = pref ++ sdigits (state n k).1 := by
  cases k with
  | zero => exact ⟨[], by simp [state_zero]⟩
  | succ k =>
    have hne := queue_ne_nil n k
    rw [state_succ]
    rcases hst : state n k with ⟨x, q⟩
    rw [hst] at hne
    cases q with
    | nil => exact absurd rfl hne
    | cons d q' => exact ⟨q', rfl⟩

private lemma state_pop_prefix (n : ℕ) :
    ∀ (p : List ℤ) (t : ℕ) (r : List ℤ),
      (state n t).2 = p ++ r →
      ∃ tail : List ℤ,
        (state n (t + p.length)).1 = (state n t).1 - p.sum ∧
        (state n (t + p.length)).2 = r ++ tail := by
  intro p
  induction p with
  | nil =>
    intro t r hq
    exact ⟨[], by simpa using hq⟩
  | cons d p' ih =>
    intro t r hq
    have hstep1 : state n (t + 1) = ((state n t).1 - d, p' ++ (r ++ sdigits ((state n t).1 - d))) := by
      rw [state_succ]
      rcases hst : state n t with ⟨x, q⟩
      rw [hst] at hq
      simp only [List.cons_append] at hq
      subst hq
      simp [step, List.append_assoc]
    have hq1 : (state n (t + 1)).2 = p' ++ (r ++ sdigits ((state n t).1 - d)) := by
      rw [hstep1]
    obtain ⟨tail, h1, h2⟩ := ih (t + 1) (r ++ sdigits ((state n t).1 - d)) hq1
    have hidx : t + (d :: p').length = t + 1 + p'.length := by simp; omega
    rw [hidx]
    refine ⟨sdigits ((state n t).1 - d) ++ tail, ?_, ?_⟩
    · rw [h1, hstep1]
      simp only [List.sum_cons]
      omega
    · rw [h2, List.append_assoc]

/-! ## Lyapunov invariant: at most one sign change in the queue -/

private def GoodState (x : ℤ) (q : List ℤ) : Prop :=
  ∃ q₁ q₂ : List ℤ, q = q₁ ++ q₂ ∧
    ((0 < x ∧ (∀ d ∈ q₁, d ≤ 0) ∧ (∀ d ∈ q₂, 0 ≤ d)) ∨
     (x < 0 ∧ (∀ d ∈ q₁, 0 ≤ d) ∧ (∀ d ∈ q₂, d ≤ 0)))

private lemma goodState_step {x d : ℤ} {q : List ℤ}
    (hg : GoodState x (d :: q)) (hnz : x - d ≠ 0) :
    GoodState (x - d) (q ++ sdigits (x - d)) := by
  rcases hg with ⟨q₁, q₂, hq, ⟨hxpos, hq₁, hq₂⟩ | ⟨hxneg, hq₁, hq₂⟩⟩
  · cases q₁ with
    | nil =>
      simp only [List.nil_append] at hq
      have hq_nonneg : ∀ u ∈ q, 0 ≤ u := fun u hu => hq₂ u (by rw [← hq]; exact List.mem_cons_of_mem d hu)
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · refine ⟨q, sdigits (x - d), rfl, Or.inr ⟨hneg, hq_nonneg, fun u hu => sdigits_nonpos_of_neg hneg hu⟩⟩
      · refine ⟨[], q ++ sdigits (x - d), rfl, Or.inl ⟨hpos, by simp, fun u hu => ?_⟩⟩
        rcases List.mem_append.mp hu with hu | hu
        · exact hq_nonneg u hu
        · exact sdigits_nonneg_of_pos hpos hu
    | cons a q₁' =>
      simp only [List.cons_append, List.cons.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      have hd_le : d ≤ 0 := hq₁ d List.mem_cons_self
      have hxd_pos : 0 < x - d := by omega
      refine ⟨q₁', q₂ ++ sdigits (x - d), by simp [List.append_assoc],
        Or.inl ⟨hxd_pos, fun u hu => hq₁ u (List.mem_cons_of_mem d hu), fun u hu => ?_⟩⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact hq₂ u hu
      · exact sdigits_nonneg_of_pos hxd_pos hu
  · cases q₁ with
    | nil =>
      simp only [List.nil_append] at hq
      have hq_nonpos : ∀ u ∈ q, u ≤ 0 := fun u hu => hq₂ u (by rw [← hq]; exact List.mem_cons_of_mem d hu)
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · refine ⟨[], q ++ sdigits (x - d), rfl, Or.inr ⟨hneg, by simp, fun u hu => ?_⟩⟩
        rcases List.mem_append.mp hu with hu | hu
        · exact hq_nonpos u hu
        · exact sdigits_nonpos_of_neg hneg hu
      · refine ⟨q, sdigits (x - d), rfl, Or.inl ⟨hpos, hq_nonpos, fun u hu => sdigits_nonneg_of_pos hpos hu⟩⟩
    | cons a q₁' =>
      simp only [List.cons_append, List.cons.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      have hd_ge : 0 ≤ d := hq₁ d List.mem_cons_self
      have hxd_neg : x - d < 0 := by omega
      refine ⟨q₁', q₂ ++ sdigits (x - d), by simp [List.append_assoc],
        Or.inr ⟨hxd_neg, fun u hu => hq₁ u (List.mem_cons_of_mem d hu), fun u hu => ?_⟩⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact hq₂ u hu
      · exact sdigits_nonpos_of_neg hxd_neg hu

private lemma goodState_state (n : ℕ) (hnz : ∀ j, (state n j).1 ≠ 0) (k : ℕ) :
    GoodState (state n k).1 (state n k).2 := by
  induction k with
  | zero =>
    have h0 : (n : ℤ) ≠ 0 := hnz 0
    have hpos : (0 : ℤ) < (n : ℤ) := by omega
    exact ⟨[], sdigits n, rfl, Or.inl ⟨hpos, by simp, fun d hd => sdigits_nonneg_of_pos hpos hd⟩⟩
  | succ k ih =>
    have hne := queue_ne_nil n k
    have hnz1 := hnz (k + 1)
    rw [state_succ] at hnz1 ⊢
    rcases hst : state n k with ⟨x, q⟩
    rw [hst] at ih hne hnz1
    cases q with
    | nil => exact absurd rfl hne
    | cons d q' =>
      exact goodState_step ih hnz1

/-! ## Queue origin invariant -/

private def QueueFrom (n t : ℕ) : Prop :=
  ∃ a ≤ t, ∃ suf : List ℤ, suf.length ≤ (sdigits (state n a).1).length ∧
    (state n t).2 =
      suf ++ ((List.range (t - a)).map (fun j => sdigits (state n (a + 1 + j)).1)).flatten

private lemma queueFrom_state (n t : ℕ) : QueueFrom n t := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, sdigits n, le_rfl, ?_⟩
    simp [state_zero]
  | succ t ih =>
    rcases ih with ⟨a, hat, suf, hslen, hq⟩
    have hne := queue_ne_nil n t
    have hstep : (state n (t + 1)).2 = (state n t).2.tail ++ sdigits (state n (t + 1)).1 := by
      rw [state_succ]
      rcases hst : state n t with ⟨x, q⟩
      rw [hst] at hne
      cases q with
      | nil => exact absurd rfl hne
      | cons d q' => rfl
    cases suf with
    | cons d suf' =>
      refine ⟨a, by omega, suf', by simp at hslen; omega, ?_⟩
      rw [hstep, hq]
      simp only [List.cons_append, List.tail_cons]
      have hsub : t + 1 - a = (t - a) + 1 := by omega
      rw [hsub, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, List.append_assoc]
      have hidx : a + 1 + (t - a) = t + 1 := by omega
      rw [hidx]
    | nil =>
      simp only [List.nil_append] at hq
      have hta_pos : 0 < t - a := by
        by_contra h0
        have heq : t - a = 0 := by omega
        rw [heq] at hq
        simp at hq
        exact hne hq
      have hta_eq : t - a = (t - (a + 1)) + 1 := by omega
      have hsd_ne := sdigits_ne_nil (state n (a + 1)).1
      rcases hsd : sdigits (state n (a + 1)).1 with _ | ⟨d, suf'⟩
      · exact absurd hsd hsd_ne
      · refine ⟨a + 1, by omega, suf', by rw [hsd]; simp, ?_⟩
        rw [hstep, hq, hta_eq, List.range_succ_eq_map, List.map_cons, List.flatten_cons]
        rw [show a + 1 + 0 = a + 1 by omega, hsd]
        simp only [List.cons_append, List.tail_cons, List.map_map]
        have hsub : t + 1 - (a + 1) = (t - (a + 1)) + 1 := by omega
        rw [hsub, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, List.append_assoc]
        congr 1
        congr 1
        · congr 1
          apply List.map_congr_left
          intro j _
          have hidx : a + 1 + (j + 1) = a + 1 + 1 + j := by omega
          simp [hidx]
        · have hidx : a + 1 + 1 + (t - (a + 1)) = t + 1 := by omega
          rw [hidx]

/-! ## Conjunct 1: queue length is unbounded -/

private lemma exists_least_max (f : ℕ → ℕ) (hmono : ∀ a b, a ≤ b → f a ≤ f b) :
    ∀ B : ℕ, (∀ t, f t ≤ B) →
      ∃ L T₀, f T₀ = L ∧ (∀ t ≥ T₀, f t = L) ∧ (∀ t < T₀, f t < L) := by
  intro B
  induction B with
  | zero =>
    intro hle
    exact ⟨0, 0, Nat.eq_zero_of_le_zero (hle 0), fun t _ => Nat.eq_zero_of_le_zero (hle t),
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ B ih =>
    intro hle
    classical
    by_cases hhit : ∃ t, f t = B + 1
    · let T₀ := Nat.find hhit
      have hT₀ : f T₀ = B + 1 := Nat.find_spec hhit
      refine ⟨B + 1, T₀, hT₀, ?_, ?_⟩
      · intro t ht
        exact le_antisymm (hle t) (hT₀ ▸ hmono T₀ t ht)
      · intro t ht
        have hne : f t ≠ B + 1 := Nat.find_min hhit ht
        have hlt := hle t
        omega
    · apply ih
      intro t
      have h1 := hle t
      have h2 : f t ≠ B + 1 := fun h => hhit ⟨t, h⟩
      omega

private lemma step3_ten (n T₀ : ℕ) (h1 : (state n T₀).1 = 10) (h2 : (state n T₀).2 = [1, 0]) :
    (state n (T₀ + 3)).1 = 0 := by
  have hst : state n T₀ = (10, [1, 0]) := Prod.ext h1 h2
  have s1 : state n (T₀ + 1) = (9, [0, 9]) := by
    rw [state_succ, hst]; simp [step, sdigits]
  have s2 : state n (T₀ + 2) = (9, [9, 9]) := by
    rw [state_succ, s1]; simp [step, sdigits]
  have s3 : state n (T₀ + 3) = (0, [9, 0]) := by
    rw [state_succ, s2]; simp [step, sdigits]
  rw [s3]

private lemma step3_neg_ten (n T₀ : ℕ) (h1 : (state n T₀).1 = -10) (h2 : (state n T₀).2 = [-1, 0]) :
    (state n (T₀ + 3)).1 = 0 := by
  have hst : state n T₀ = (-10, [-1, 0]) := Prod.ext h1 h2
  have s1 : state n (T₀ + 1) = (-9, [0, -9]) := by
    rw [state_succ, hst]; simp [step, sdigits]
  have s2 : state n (T₀ + 2) = (-9, [-9, -9]) := by
    rw [state_succ, s1]; simp [step, sdigits]
  have s3 : state n (T₀ + 3) = (0, [-9, 0]) := by
    rw [state_succ, s2]; simp [step, sdigits]
  rw [s3]

private lemma queue_eq_window_drop (n T₀ L : ℕ) (hL : (state n T₀).2.length = L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9) :
    ∀ m ≤ L, (state n (T₀ + m)).2 =
      (state n T₀).2.drop m ++ (List.range m).map (fun r => (state n (T₀ + 1 + r)).1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hq := ih (by omega)
    have hlen_drop : ((state n T₀).2.drop m).length = L - m := by
      rw [List.length_drop, hL]
    have hdrop_ne : (state n T₀).2.drop m ≠ [] := by
      intro hemp
      rw [hemp] at hlen_drop
      simp at hlen_drop
      omega
    rcases hdrop : (state n T₀).2.drop m with _ | ⟨d, rest⟩
    · exact absurd hdrop hdrop_ne
    · have htail : (state n T₀).2.drop (m + 1) = rest := by
        rw [← List.tail_drop, hdrop]; rfl
      have hsd : sdigits (state n (T₀ + (m + 1))).1 = [(state n (T₀ + (m + 1))).1] := by
        have hs := hsmall (T₀ + (m + 1)) (by omega)
        exact sdigits_eq_singleton hs.1 hs.2
      have hstep : (state n (T₀ + (m + 1))).2 =
          (state n (T₀ + m)).2.tail ++ sdigits (state n (T₀ + (m + 1))).1 := by
        have hne := queue_ne_nil n (T₀ + m)
        rw [show T₀ + (m + 1) = (T₀ + m) + 1 by omega, state_succ]
        rcases hst : state n (T₀ + m) with ⟨x, q⟩
        rw [hst] at hne
        cases q with
        | nil => exact absurd rfl hne
        | cons a q' => rfl
      rw [hstep, hq, hdrop, List.cons_append, List.tail_cons, htail, hsd]
      rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
      have hidx : T₀ + 1 + m = T₀ + (m + 1) := by omega
      rw [hidx]

private lemma queue_eq_window (n T₀ L : ℕ) (hL : (state n T₀).2.length = L) (hLpos : 0 < L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9) :
    ∀ k : ℕ, (state n (T₀ + L + k)).2 =
      (List.range L).map (fun r => (state n (T₀ + 1 + k + r)).1) := by
  intro k
  induction k with
  | zero =>
    have h := queue_eq_window_drop n T₀ L hL hsmall L le_rfl
    have hdrop : (state n T₀).2.drop L = [] := List.drop_eq_nil_of_le (by omega)
    simpa [hdrop] using h
  | succ k ih =>
    have hstep : (state n (T₀ + L + (k + 1))).2 =
        (state n (T₀ + L + k)).2.tail ++ sdigits (state n (T₀ + L + (k + 1))).1 := by
      have hne := queue_ne_nil n (T₀ + L + k)
      rw [show T₀ + L + (k + 1) = (T₀ + L + k) + 1 by omega, state_succ]
      rcases hst : state n (T₀ + L + k) with ⟨x, q⟩
      rw [hst] at hne
      cases q with
      | nil => exact absurd rfl hne
      | cons a q' => rfl
    have hsd : sdigits (state n (T₀ + L + (k + 1))).1 = [(state n (T₀ + L + (k + 1))).1] := by
      have hs := hsmall (T₀ + L + (k + 1)) (by omega)
      exact sdigits_eq_singleton hs.1 hs.2
    rw [hstep, ih, hsd]
    have hrange1 : List.range L = 0 :: (List.range (L - 1)).map Nat.succ := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ_eq_map]
    have hrange2 : List.range L = List.range (L - 1) ++ [L - 1] := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ]
    conv_lhs => rw [hrange1]
    simp only [List.map_cons, List.tail_cons, List.map_map]
    conv_rhs => rw [hrange2, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro r _
      have hidx : T₀ + 1 + k + (r + 1) = T₀ + 1 + (k + 1) + r := by omega
      simp [hidx]
    · have hidx : T₀ + 1 + (k + 1) + (L - 1) = T₀ + L + (k + 1) := by omega
      simp [hidx]

private lemma linear_recurrence (n T₀ L : ℕ) (hL : (state n T₀).2.length = L) (hLpos : 0 < L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9)
    {t : ℕ} (ht : T₀ + L ≤ t) :
    (state n (t + 1)).1 = (state n t).1 - (state n (t + 1 - L)).1 := by
  have hq := queue_eq_window n T₀ L hL hLpos hsmall (t - (T₀ + L))
  have ht_eq : T₀ + L + (t - (T₀ + L)) = t := by omega
  rw [ht_eq] at hq
  have hrange1 : List.range L = 0 :: (List.range (L - 1)).map Nat.succ := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ_eq_map]
  rw [hrange1, List.map_cons] at hq
  have hidx : T₀ + 1 + (t - (T₀ + L)) + 0 = t + 1 - L := by omega
  rw [hidx] at hq
  rw [state_succ]
  rcases hst : state n t with ⟨x, q⟩
  rw [hst] at hq
  simp only at hq
  rw [hq]
  rfl

private lemma recurrence_sum_range (n T₀ L : ℕ) (hL : (state n T₀).2.length = L) (hLpos : 0 < L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9)
    (s : ℕ) (hs : T₀ + L + 1 ≤ s) :
    ∀ m : ℕ, (state n (s + m)).1 =
      (state n (s - 1)).1 - ((List.range (m + 1)).map (fun r => (state n (s - L + r)).1)).sum := by
  intro m
  induction m with
  | zero =>
    have hrec := linear_recurrence n T₀ L hL hLpos hsmall (t := s - 1) (by omega)
    have h1 : s - 1 + 1 = s := by omega
    rw [h1] at hrec
    simpa using hrec
  | succ m ih =>
    have hrec := linear_recurrence n T₀ L hL hLpos hsmall (t := s + m) (by omega)
    have h1 : s + m + 1 - L = s - L + (m + 1) := by omega
    rw [h1] at hrec
    rw [show s + (m + 1) = s + m + 1 by omega, hrec, ih]
    conv_rhs =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

private lemma flip_step_pos_to_neg (n T₀ L : ℕ) (hnz : ∀ j, (state n j).1 ≠ 0)
    (hL : (state n T₀).2.length = L) (hL3 : 3 ≤ L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9)
    (s : ℕ) (hs : T₀ + 2 * L ≤ s)
    (hprev : 0 < (state n (s - 1)).1) (hcurr : (state n s).1 < 0) :
    ∃ s', T₀ + 2 * L ≤ s' ∧ (state n (s' - 1)).1 < 0 ∧ 0 < (state n s').1 ∧
      ∃ r' < L, ∀ r < L, (state n (s - L + r)).1.natAbs < (state n (s' - L + r')).1.natAbs := by
  have hLpos : 0 < L := by omega
  have hrec0 := linear_recurrence n T₀ L hL hLpos hsmall (t := s - 1) (by omega)
  have h1 : s - 1 + 1 = s := by omega
  rw [h1] at hrec0
  have hfirst_gt : (state n (s - 1)).1 < (state n (s - L)).1 := by omega
  -- All L terms in window s - L .. s - 1 are strictly positive via GoodState
  have hwin_pos : ∀ r < L, 0 < (state n (s - L + r)).1 := by
    have hgood := goodState_state n hnz (s - 1)
    have hqw := queue_eq_window n T₀ L hL hLpos hsmall (s - 1 - (T₀ + L))
    have heq1 : T₀ + L + (s - 1 - (T₀ + L)) = s - 1 := by omega
    rw [heq1] at hqw
    have hqw' : (state n (s - 1)).2 = (List.range L).map (fun r => (state n (s - L + r)).1) := by
      rw [hqw]
      apply List.map_congr_left
      intro r _
      have hidx : T₀ + 1 + (s - 1 - (T₀ + L)) + r = s - L + r := by omega
      rw [hidx]
    rw [hqw'] at hgood
    rcases hgood with ⟨q₁, q₂, hsplit, ⟨_, hq₁, hq₂⟩ | ⟨hneg, _, _⟩⟩
    · have hq₁_nil : q₁ = [] := by
        cases q₁ with
        | nil => rfl
        | cons a q₁' =>
          have hrange1 : List.range L = 0 :: (List.range (L - 1)).map Nat.succ := by
            conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ_eq_map]
          rw [hrange1, List.map_cons, List.cons_append] at hsplit
          have ha : a = (state n (s - L)).1 := by
            simpa using (List.cons.inj hsplit).1.symm
          have hale : a ≤ 0 := hq₁ a List.mem_cons_self
          omega
      subst hq₁_nil
      simp only [List.nil_append] at hsplit
      intro r hr
      have hmem : (state n (s - L + r)).1 ∈ q₂ := by
        rw [← hsplit]
        exact List.mem_map_of_mem (List.mem_range.mpr hr)
      have hge := hq₂ _ hmem
      have hne := hnz (s - L + r)
      omega
    · omega
  -- Compute x_{s + j} < 0 for all 0 ≤ j < L
  have hneg_run : ∀ j < L, (state n (s + j)).1 < 0 := by
    intro j hj
    induction j with
    | zero => simpa using hcurr
    | succ j ih =>
      have hrec := linear_recurrence n T₀ L hL hLpos hsmall (t := s + j) (by omega)
      have hidx : s + j + 1 - L = s - L + (j + 1) := by omega
      rw [hidx] at hrec
      have hposj := hwin_pos (j + 1) hj
      have hnegj := ih (by omega)
      rw [show s + (j + 1) = s + j + 1 by omega, hrec]
      omega
  -- Formula for x_{s + L - 1} = - sum_{r=0}^{L-2} x_{s - L + r}
  have hpeak : (state n (s + (L - 1))).1 =
      -((List.range (L - 1)).map (fun r => (state n (s - L + r)).1)).sum := by
    have hsum := recurrence_sum_range n T₀ L hL hLpos hsmall s (by omega) (L - 1)
    rw [show L - 1 + 1 = L by omega] at hsum
    have hrange2 : List.range L = List.range (L - 1) ++ [L - 1] := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ]
    rw [hrange2, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton] at hsum
    have hlast : s - L + (L - 1) = s - 1 := by omega
    rw [hlast] at hsum
    omega
  -- Show |x_{s + L - 1}| strictly exceeds every |x_{s - L + r}| for r < L
  have hstrict : ∀ r < L, (state n (s - L + r)).1.natAbs < (state n (s + (L - 1))).1.natAbs := by
    -- Helper: sum of positive list elements >= element at i + element at j for distinct i, j
    have hsum_ge_two : ∀ (i j : ℕ), i < L - 1 → j < L - 1 → i ≠ j →
        (state n (s - L + i)).1 + (state n (s - L + j)).1 ≤
          ((List.range (L - 1)).map (fun r => (state n (s - L + r)).1)).sum := by
      have aux : ∀ (m i j : ℕ), m ≤ L - 1 → i < m → j < m → i ≠ j →
          (state n (s - L + i)).1 + (state n (s - L + j)).1 ≤
            ((List.range m).map (fun r => (state n (s - L + r)).1)).sum := by
        intro m
        induction m with
        | zero => intro i _ _ hi; omega
        | succ m ih =>
          intro i j hm hi hj hij
          rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          have hpos_m := hwin_pos m (by omega)
          have hmem_le : ∀ k < m, (state n (s - L + k)).1 ≤
              ((List.range m).map (fun r => (state n (s - L + r)).1)).sum := by
            intro k hk
            clear ih hij hi hj
            induction m with
            | zero => omega
            | succ m' ih' =>
              rw [List.range_succ, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton]
              have hpm' := hwin_pos m' (by omega)
              have hnn : 0 ≤ ((List.range m').map (fun r => (state n (s - L + r)).1)).sum := by
                clear ih' hk
                induction m' with
                | zero => simp
                | succ m'' ih'' =>
                  rw [List.range_succ, List.map_append, List.sum_append,
                    List.map_singleton, List.sum_singleton]
                  have := hwin_pos m'' (by omega)
                  have := ih'' (by omega)
                  omega
              by_cases hkm : k = m'
              · subst hkm; omega
              · have := ih' (by omega) (by omega); omega
          by_cases him : i = m
          · subst him
            have := hmem_le j (by omega); omega
          · by_cases hjm : j = m
            · subst hjm
              have := hmem_le i (by omega); omega
            · have := ih i j (by omega) (by omega) (by omega) hij; omega
      intro i j hi hj hij
      exact aux (L - 1) i j le_rfl hi hj hij
    intro r hr
    by_cases hrlast : r = L - 1
    · subst hrlast
      have hidx : s - L + (L - 1) = s - 1 := by omega
      rw [hidx]
      have hge := hsum_ge_two 0 1 (by omega) (by omega) (by omega)
      have hp0 := hwin_pos 0 (by omega)
      have hp1 := hwin_pos 1 (by omega)
      simp only [Nat.add_zero] at hge hp0
      rw [hpeak]
      omega
    · have hother : ∃ j < L - 1, j ≠ r := by
        by_cases hr0 : r = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, by omega⟩
      rcases hother with ⟨j, hj, hne⟩
      have hge := hsum_ge_two r j (by omega) hj hne.symm
      have hpr := hwin_pos r hr
      have hpj := hwin_pos j (by omega)
      rw [hpeak]
      omega
  -- Show x_{s + 2L - 1} > 0
  have hpos_end : 0 < (state n (s + (L - 1) + L)).1 := by
    have hsum := recurrence_sum_range n T₀ L hL hLpos hsmall (s + L) (by omega) (L - 1)
    have heq1 : s + L + (L - 1) = s + (L - 1) + L := by omega
    have heq2 : s + L - 1 = s + (L - 1) := by omega
    have heq3 : s + L - L = s := by omega
    rw [heq1, heq2, heq3] at hsum
    rw [show L - 1 + 1 = L by omega] at hsum
    have hrange2 : List.range L = List.range (L - 1) ++ [L - 1] := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ]
    rw [hrange2, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton] at hsum
    have hneg_sum : ((List.range (L - 1)).map (fun r => (state n (s + r)).1)).sum < 0 := by
      have aux : ∀ m, 1 ≤ m → m ≤ L - 1 →
          ((List.range m).map (fun r => (state n (s + r)).1)).sum < 0 := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          have hnm := hneg_run m (by omega)
          cases m with
          | zero => simp; exact hnm
          | succ m' =>
            have := ih (by omega) (by omega)
            omega
      exact aux (L - 1) (by omega) le_rfl
    omega
  -- Find least k ≥ 1 with x_{s + (L - 1) + k} > 0; necessarily k ≤ L
  have hex_pos : ∃ k, 0 < (state n (s + (L - 1) + k)).1 := ⟨L, hpos_end⟩
  classical
  let k := Nat.find hex_pos
  have hk_pos_val : 0 < (state n (s + (L - 1) + k)).1 := Nat.find_spec hex_pos
  have hk_le : k ≤ L := Nat.find_min' hex_pos hpos_end
  have hk_gt0 : 0 < k := by
    by_contra hk0
    have heq : k = 0 := by omega
    rw [heq, Nat.add_zero] at hk_pos_val
    have hneg0 := hneg_run (L - 1) (by omega)
    omega
  have hk_prev_neg : (state n (s + (L - 1) + k - 1)).1 < 0 := by
    have hnot : ¬ 0 < (state n (s + (L - 1) + (k - 1))).1 := Nat.find_min hex_pos (by omega)
    have hidx : s + (L - 1) + k - 1 = s + (L - 1) + (k - 1) := by omega
    rw [hidx]
    have hne := hnz (s + (L - 1) + (k - 1))
    omega
  refine ⟨s + (L - 1) + k, by omega, hk_prev_neg, hk_pos_val, L - k, by omega, ?_⟩
  have hidx : s + (L - 1) + k - L + (L - k) = s + (L - 1) := by omega
  rw [hidx]
  exact hstrict

private lemma flip_step_neg_to_pos (n T₀ L : ℕ) (hnz : ∀ j, (state n j).1 ≠ 0)
    (hL : (state n T₀).2.length = L) (hL3 : 3 ≤ L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9)
    (s : ℕ) (hs : T₀ + 2 * L ≤ s)
    (hprev : (state n (s - 1)).1 < 0) (hcurr : 0 < (state n s).1) :
    ∃ s', T₀ + 2 * L ≤ s' ∧ 0 < (state n (s' - 1)).1 ∧ (state n s').1 < 0 ∧
      ∃ r' < L, ∀ r < L, (state n (s - L + r)).1.natAbs < (state n (s' - L + r')).1.natAbs := by
  have hLpos : 0 < L := by omega
  have hrec0 := linear_recurrence n T₀ L hL hLpos hsmall (t := s - 1) (by omega)
  have h1 : s - 1 + 1 = s := by omega
  rw [h1] at hrec0
  have hfirst_lt : (state n (s - L)).1 < (state n (s - 1)).1 := by omega
  have hwin_neg : ∀ r < L, (state n (s - L + r)).1 < 0 := by
    have hgood := goodState_state n hnz (s - 1)
    have hqw := queue_eq_window n T₀ L hL hLpos hsmall (s - 1 - (T₀ + L))
    have heq1 : T₀ + L + (s - 1 - (T₀ + L)) = s - 1 := by omega
    rw [heq1] at hqw
    have hqw' : (state n (s - 1)).2 = (List.range L).map (fun r => (state n (s - L + r)).1) := by
      rw [hqw]
      apply List.map_congr_left
      intro r _
      have hidx : T₀ + 1 + (s - 1 - (T₀ + L)) + r = s - L + r := by omega
      rw [hidx]
    rw [hqw'] at hgood
    rcases hgood with ⟨q₁, q₂, hsplit, ⟨hpos, _, _⟩ | ⟨_, hq₁, hq₂⟩⟩
    · omega
    · have hq₁_nil : q₁ = [] := by
        cases q₁ with
        | nil => rfl
        | cons a q₁' =>
          have hrange1 : List.range L = 0 :: (List.range (L - 1)).map Nat.succ := by
            conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ_eq_map]
          rw [hrange1, List.map_cons, List.cons_append] at hsplit
          have ha : a = (state n (s - L)).1 := by
            simpa using (List.cons.inj hsplit).1.symm
          have hage : 0 ≤ a := hq₁ a List.mem_cons_self
          omega
      subst hq₁_nil
      simp only [List.nil_append] at hsplit
      intro r hr
      have hmem : (state n (s - L + r)).1 ∈ q₂ := by
        rw [← hsplit]
        exact List.mem_map_of_mem (List.mem_range.mpr hr)
      have hle := hq₂ _ hmem
      have hne := hnz (s - L + r)
      omega
  have hpos_run : ∀ j < L, 0 < (state n (s + j)).1 := by
    intro j hj
    induction j with
    | zero => simpa using hcurr
    | succ j ih =>
      have hrec := linear_recurrence n T₀ L hL hLpos hsmall (t := s + j) (by omega)
      have hidx : s + j + 1 - L = s - L + (j + 1) := by omega
      rw [hidx] at hrec
      have hnegj := hwin_neg (j + 1) hj
      have hposj := ih (by omega)
      rw [show s + (j + 1) = s + j + 1 by omega, hrec]
      omega
  have hpeak : (state n (s + (L - 1))).1 =
      -((List.range (L - 1)).map (fun r => (state n (s - L + r)).1)).sum := by
    have hsum := recurrence_sum_range n T₀ L hL hLpos hsmall s (by omega) (L - 1)
    rw [show L - 1 + 1 = L by omega] at hsum
    have hrange2 : List.range L = List.range (L - 1) ++ [L - 1] := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ]
    rw [hrange2, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton] at hsum
    have hlast : s - L + (L - 1) = s - 1 := by omega
    rw [hlast] at hsum
    omega
  have hstrict : ∀ r < L, (state n (s - L + r)).1.natAbs < (state n (s + (L - 1))).1.natAbs := by
    have hsum_le_two : ∀ (i j : ℕ), i < L - 1 → j < L - 1 → i ≠ j →
        ((List.range (L - 1)).map (fun r => (state n (s - L + r)).1)).sum ≤
          (state n (s - L + i)).1 + (state n (s - L + j)).1 := by
      have aux : ∀ (m i j : ℕ), m ≤ L - 1 → i < m → j < m → i ≠ j →
          ((List.range m).map (fun r => (state n (s - L + r)).1)).sum ≤
            (state n (s - L + i)).1 + (state n (s - L + j)).1 := by
        intro m
        induction m with
        | zero => intro i _ _ hi; omega
        | succ m ih =>
          intro i j hm hi hj hij
          rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          have hneg_m := hwin_neg m (by omega)
          have hmem_ge : ∀ k < m,
              ((List.range m).map (fun r => (state n (s - L + r)).1)).sum ≤
                (state n (s - L + k)).1 := by
            intro k hk
            clear ih hij hi hj
            induction m with
            | zero => omega
            | succ m' ih' =>
              rw [List.range_succ, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton]
              have hnm' := hwin_neg m' (by omega)
              have hnp : ((List.range m').map (fun r => (state n (s - L + r)).1)).sum ≤ 0 := by
                clear ih' hk
                induction m' with
                | zero => simp
                | succ m'' ih'' =>
                  rw [List.range_succ, List.map_append, List.sum_append,
                    List.map_singleton, List.sum_singleton]
                  have := hwin_neg m'' (by omega)
                  have := ih'' (by omega)
                  omega
              by_cases hkm : k = m'
              · subst hkm; omega
              · have := ih' (by omega) (by omega); omega
          by_cases him : i = m
          · subst him
            have := hmem_ge j (by omega); omega
          · by_cases hjm : j = m
            · subst hjm
              have := hmem_ge i (by omega); omega
            · have := ih i j (by omega) (by omega) (by omega) hij; omega
      intro i j hi hj hij
      exact aux (L - 1) i j le_rfl hi hj hij
    intro r hr
    by_cases hrlast : r = L - 1
    · subst hrlast
      have hidx : s - L + (L - 1) = s - 1 := by omega
      rw [hidx]
      have hle := hsum_le_two 0 1 (by omega) (by omega) (by omega)
      have hn0 := hwin_neg 0 (by omega)
      have hn1 := hwin_neg 1 (by omega)
      simp only [Nat.add_zero] at hle hn0
      rw [hpeak]
      omega
    · have hother : ∃ j < L - 1, j ≠ r := by
        by_cases hr0 : r = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, by omega⟩
      rcases hother with ⟨j, hj, hne⟩
      have hle := hsum_le_two r j (by omega) hj hne.symm
      have hnr := hwin_neg r hr
      have hnj := hwin_neg j (by omega)
      rw [hpeak]
      omega
  have hneg_end : (state n (s + (L - 1) + L)).1 < 0 := by
    have hsum := recurrence_sum_range n T₀ L hL hLpos hsmall (s + L) (by omega) (L - 1)
    have heq1 : s + L + (L - 1) = s + (L - 1) + L := by omega
    have heq2 : s + L - 1 = s + (L - 1) := by omega
    have heq3 : s + L - L = s := by omega
    rw [heq1, heq2, heq3] at hsum
    rw [show L - 1 + 1 = L by omega] at hsum
    have hrange2 : List.range L = List.range (L - 1) ++ [L - 1] := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range_succ]
    rw [hrange2, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton] at hsum
    have hpos_sum : 0 < ((List.range (L - 1)).map (fun r => (state n (s + r)).1)).sum := by
      have aux : ∀ m, 1 ≤ m → m ≤ L - 1 →
          0 < ((List.range m).map (fun r => (state n (s + r)).1)).sum := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          have hpm := hpos_run m (by omega)
          cases m with
          | zero => simp; exact hpm
          | succ m' =>
            have := ih (by omega) (by omega)
            omega
      exact aux (L - 1) (by omega) le_rfl
    omega
  have hex_neg : ∃ k, (state n (s + (L - 1) + k)).1 < 0 := ⟨L, hneg_end⟩
  classical
  let k := Nat.find hex_neg
  have hk_neg_val : (state n (s + (L - 1) + k)).1 < 0 := Nat.find_spec hex_neg
  have hk_le : k ≤ L := Nat.find_min' hex_neg hneg_end
  have hk_gt0 : 0 < k := by
    by_contra hk0
    have heq : k = 0 := by omega
    rw [heq, Nat.add_zero] at hk_neg_val
    have hpos0 := hpos_run (L - 1) (by omega)
    omega
  have hk_prev_pos : 0 < (state n (s + (L - 1) + k - 1)).1 := by
    have hnot : ¬ (state n (s + (L - 1) + (k - 1))).1 < 0 := Nat.find_min hex_neg (by omega)
    have hidx : s + (L - 1) + k - 1 = s + (L - 1) + (k - 1) := by omega
    rw [hidx]
    have hne := hnz (s + (L - 1) + (k - 1))
    omega
  refine ⟨s + (L - 1) + k, by omega, hk_prev_pos, hk_neg_val, L - k, by omega, ?_⟩
  have hidx : s + (L - 1) + k - L + (L - k) = s + (L - 1) := by omega
  rw [hidx]
  exact hstrict

private lemma exists_initial_flip (n T₀ L : ℕ) (hnz : ∀ j, (state n j).1 ≠ 0)
    (hL : (state n T₀).2.length = L) (hLpos : 0 < L)
    (hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9) :
    ∃ s, T₀ + 2 * L ≤ s ∧
      ((0 < (state n (s - 1)).1 ∧ (state n s).1 < 0) ∨
       ((state n (s - 1)).1 < 0 ∧ 0 < (state n s).1)) := by
  by_contra hno
  push Not at hno
  -- All terms from T₀ + 2 * L - 1 onward have the same sign
  have hsame : ∀ k : ℕ,
      (0 < (state n (T₀ + 2 * L - 1)).1 → 0 < (state n (T₀ + 2 * L - 1 + k)).1) ∧
      ((state n (T₀ + 2 * L - 1)).1 < 0 → (state n (T₀ + 2 * L - 1 + k)).1 < 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hno (T₀ + 2 * L - 1 + (k + 1)) (by omega)
      have hidx : T₀ + 2 * L - 1 + (k + 1) - 1 = T₀ + 2 * L - 1 + k := by omega
      rw [hidx] at hs
      have hne := hnz (T₀ + 2 * L - 1 + (k + 1))
      constructor
      · intro hp
        have hpk := ih.1 hp
        have hge := hs.1 hpk
        omega
      · intro hn
        have hnk := ih.2 hn
        have hle := hs.2 hnk
        omega
  rcases lt_or_gt_of_ne (hnz (T₀ + 2 * L - 1)) with hneg0 | hpos0
  · -- All terms ≥ T₀ + 2*L - 1 are negative; so from T₀ + 3*L onward x increases by ≥ 1 each step
    have hinc : ∀ m : ℕ, (state n (T₀ + 3 * L)).1 + (m : ℤ) ≤ (state n (T₀ + 3 * L + m)).1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hrec := linear_recurrence n T₀ L hL hLpos hsmall (t := T₀ + 3 * L + m) (by omega)
        have hneg_prev : (state n (T₀ + 3 * L + m + 1 - L)).1 < 0 := by
          have h := (hsame (m + 2)).2 hneg0
          have hidx : T₀ + 2 * L - 1 + (m + 2) = T₀ + 3 * L + m + 1 - L := by omega
          rwa [hidx] at h
        rw [show T₀ + 3 * L + (m + 1) = T₀ + 3 * L + m + 1 by omega, hrec]
        omega
    have h20 := hinc 20
    have hb0 := (hsmall (T₀ + 3 * L) (by omega)).2
    have hb20 := (hsmall (T₀ + 3 * L + 20) (by omega)).2
    omega
  · -- All terms ≥ T₀ + 2*L - 1 are positive; so from T₀ + 3*L onward x decreases by ≥ 1 each step
    have hdec : ∀ m : ℕ, (state n (T₀ + 3 * L + m)).1 + (m : ℤ) ≤ (state n (T₀ + 3 * L)).1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hrec := linear_recurrence n T₀ L hL hLpos hsmall (t := T₀ + 3 * L + m) (by omega)
        have hpos_prev : 0 < (state n (T₀ + 3 * L + m + 1 - L)).1 := by
          have h := (hsame (m + 2)).1 hpos0
          have hidx : T₀ + 2 * L - 1 + (m + 2) = T₀ + 3 * L + m + 1 - L := by omega
          rwa [hidx] at h
        rw [show T₀ + 3 * L + (m + 1) = T₀ + 3 * L + m + 1 by omega, hrec]
        omega
    have h20 := hdec 20
    have hb0 := (hsmall (T₀ + 3 * L) (by omega)).2
    have hb20 := (hsmall (T₀ + 3 * L + 20) (by omega)).2
    omega

private lemma queue_len_unbounded (n : ℕ) (hnz : ∀ j, (state n j).1 ≠ 0) :
    ∀ B : ℕ, ∃ T : ℕ, ∀ t ≥ T, B < (state n t).2.length := by
  intro B
  by_contra hnot
  have hbound : ∀ t, (state n t).2.length ≤ B := by
    intro t
    by_contra hgt
    apply hnot
    refine ⟨t, fun s hs => ?_⟩
    have hm := queue_len_mono n hs
    omega
  obtain ⟨L, T₀, hLT₀, hconst, hlt_prev⟩ :=
    exists_least_max (fun k => (state n k).2.length) (fun a b hab => queue_len_mono n hab) B hbound
  have hsmall : ∀ t ≥ T₀ + 1, (state n t).1 ≠ 0 ∧ (state n t).1.natAbs ≤ 9 := by
    intro t ht
    refine ⟨hnz t, ?_⟩
    by_contra hge
    have h10 : 10 ≤ (state n t).1.natAbs := by omega
    have hsd2 := sdigits_len_ge_two h10
    have hstep := queue_len_step n (t - 1)
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1] at hstep
    have hc1 := hconst (t - 1) (by omega)
    have hc2 := hconst t (by omega)
    omega
  have hT₀_ge10 : 10 ≤ (state n T₀).1.natAbs := by
    cases T₀ with
    | zero =>
      by_contra hlt
      have hle9 : (state n 0).1.natAbs ≤ 9 := by omega
      have hsd1 := sdigits_eq_singleton (hnz 0) hle9
      have h1 : (state n 1).1 = 0 := by
        rw [state_succ, state_zero]
        change (step ((n : ℤ), sdigits (state n 0).1)).1 = 0
        rw [hsd1]
        simp [step, state_zero]
      exact hnz 1 h1
    | succ T' =>
      by_contra hlt
      have hle9 : (state n (T' + 1)).1.natAbs ≤ 9 := by omega
      have hsd1 := sdigits_eq_singleton (hnz (T' + 1)) hle9
      have hstep := queue_len_step n T'
      rw [hsd1] at hstep
      simp only [List.length_singleton] at hstep
      have hlt' := hlt_prev T' (by omega)
      omega
  obtain ⟨pref, hpref⟩ := queue_ends_with_sdigits n T₀
  have hsd_T₀_ge2 : 2 ≤ (sdigits (state n T₀).1).length := sdigits_len_ge_two hT₀_ge10
  have hL_ge2 : 2 ≤ L := by
    have : (state n T₀).2.length = pref.length + (sdigits (state n T₀).1).length := by
      rw [hpref, List.length_append]
    omega
  by_cases hL2 : L = 2
  · have hpref_nil : pref = [] := by
      have : (state n T₀).2.length = pref.length + (sdigits (state n T₀).1).length := by
        rw [hpref, List.length_append]
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hpref_nil
    simp only [List.nil_append] at hpref
    have hsd_len2 : (sdigits (state n T₀).1).length = 2 := by
      rw [← hpref]; omega
    obtain ⟨u, v, hu1, hu9, hv9, hnat, hsd_eq⟩ := sdigits_len_two_eq hT₀_ge10 hsd_len2
    have hq_T₀ : (state n T₀).2 = [(u : ℤ) * Int.sign (state n T₀).1, (v : ℤ) * Int.sign (state n T₀).1] := by
      rw [hpref, hsd_eq]
    have hx1 : (state n (T₀ + 1)).1 = (state n T₀).1 - (u : ℤ) * Int.sign (state n T₀).1 := by
      rw [state_succ]
      rcases hst : state n T₀ with ⟨x, q⟩
      rw [hst] at hq_T₀
      simp only at hq_T₀
      rw [hq_T₀]
      rfl
    have hle9_1 := (hsmall (T₀ + 1) le_rfl).2
    rcases lt_or_gt_of_ne (hnz T₀) with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg] at hq_T₀ hx1
      have hxval : (state n T₀).1 = -(10 * (u : ℤ) + (v : ℤ)) := by omega
      have huv : u = 1 ∧ v = 0 := by omega
      rcases huv with ⟨rfl, rfl⟩
      exact hnz (T₀ + 3) (step3_neg_ten n T₀ (by omega) (by simpa using hq_T₀))
    · rw [Int.sign_eq_one_of_pos hpos] at hq_T₀ hx1
      have hxval : (state n T₀).1 = 10 * (u : ℤ) + (v : ℤ) := by omega
      have huv : u = 1 ∧ v = 0 := by omega
      rcases huv with ⟨rfl, rfl⟩
      exact hnz (T₀ + 3) (step3_ten n T₀ (by omega) (by simpa using hq_T₀))
  · have hL3 : 3 ≤ L := by omega
    have hgrow : ∀ k : ℕ, ∃ s, T₀ + 2 * L ≤ s ∧
        ((0 < (state n (s - 1)).1 ∧ (state n s).1 < 0) ∨
         ((state n (s - 1)).1 < 0 ∧ 0 < (state n s).1)) ∧
        ∃ r < L, k ≤ (state n (s - L + r)).1.natAbs := by
      intro k
      induction k with
      | zero =>
        obtain ⟨s, hs, hflip⟩ := exists_initial_flip n T₀ L hnz hLT₀ (by omega) hsmall
        exact ⟨s, hs, hflip, 0, by omega, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨s, hs, hflip, r, hr, hkr⟩ := ih
        rcases hflip with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨s', hs', h1', h2', r', hr', hstr⟩ :=
            flip_step_pos_to_neg n T₀ L hnz hLT₀ hL3 hsmall s hs h1 h2
          exact ⟨s', hs', Or.inr ⟨h1', h2'⟩, r', hr', by have := hstr r hr; omega⟩
        · obtain ⟨s', hs', h1', h2', r', hr', hstr⟩ :=
            flip_step_neg_to_pos n T₀ L hnz hLT₀ hL3 hsmall s hs h1 h2
          exact ⟨s', hs', Or.inl ⟨h1', h2'⟩, r', hr', by have := hstr r hr; omega⟩
    obtain ⟨s, hs, _, r, hr, h10⟩ := hgrow 10
    have hle9 := (hsmall (s - L + r) (by omega)).2
    omega

/-! ## Conjunct 2: peak magnitude in every late block exceeds M -/

private lemma sum_natAbs_eq_of_nonneg (l : List ℤ) (h : ∀ d ∈ l, 0 ≤ d) :
    ((l.map Int.natAbs).sum : ℤ) = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ha := h a List.mem_cons_self
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem a hd))
    omega

private lemma sum_natAbs_eq_of_nonpos (l : List ℤ) (h : ∀ d ∈ l, d ≤ 0) :
    ((l.map Int.natAbs).sum : ℤ) = -l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ha := h a List.mem_cons_self
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem a hd))
    omega

private lemma flatten_map_natAbs_sum_ge (f : ℕ → List ℤ) (k : ℕ)
    (hf : ∀ j < k, 1 ≤ ((f j).map Int.natAbs).sum) :
    k ≤ ((((List.range k).map f).flatten).map Int.natAbs).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.map_append, List.sum_append]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf k (by omega)
    omega

private lemma flatten_length_le (f : ℕ → List ℤ) (k D : ℕ)
    (hf : ∀ j < k, (f j).length ≤ D) :
    (((List.range k).map f).flatten).length ≤ k * D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.length_append]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf k (by omega)
    rw [Nat.succ_mul]
    omega

theorem OMA.solution : OMA.R_oeis_a208059_R1.H1 := by
  intro n hnz M
  let B := max M ((4 * M + 1) * (37 * M + 1))
  obtain ⟨T, hT⟩ := queue_len_unbounded n hnz B
  refine ⟨T, fun t ht => ?_⟩
  have hlen_big : B < (state n t).2.length := hT t ht
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hlen_big, ?_⟩
  by_contra hquiet
  push Not at hquiet
  -- GoodState gives q_t = q₁ ++ q₂ of constant signs
  obtain ⟨q₁, q₂, hq_split, hsigns⟩ := goodState_state n hnz t
  have hq₁_len : q₁.length ≤ (state n t).2.length := by
    rw [hq_split, List.length_append]; omega
  obtain ⟨_, hpop1, _⟩ := state_pop_prefix n q₁ t q₂ hq_split
  obtain ⟨_, hpop2, _⟩ := state_pop_prefix n (q₁ ++ q₂) t [] (by simpa using hq_split)
  have hqt0 : (state n t).1.natAbs ≤ M := by simpa using hquiet 0 (Nat.zero_le _)
  have hqt1 : (state n (t + q₁.length)).1.natAbs ≤ M := hquiet q₁.length hq₁_len
  have hqt2 : (state n (t + (q₁ ++ q₂).length)).1.natAbs ≤ M := by
    apply hquiet
    rw [hq_split]
  have hsum1 : q₁.sum.natAbs ≤ 2 * M := by omega
  have hsum2 : q₂.sum.natAbs ≤ 2 * M := by
    rw [List.sum_append] at hpop2
    omega
  have hnat_sum_q₁ : (q₁.map Int.natAbs).sum ≤ 2 * M := by
    rcases hsigns with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · have := sum_natAbs_eq_of_nonpos q₁ h1; omega
    · have := sum_natAbs_eq_of_nonneg q₁ h1; omega
  have hnat_sum_q₂ : (q₂.map Int.natAbs).sum ≤ 2 * M := by
    rcases hsigns with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
    · have := sum_natAbs_eq_of_nonneg q₂ h2; omega
    · have := sum_natAbs_eq_of_nonpos q₂ h2; omega
  have hnat_sum_qt : ((state n t).2.map Int.natAbs).sum ≤ 4 * M := by
    rw [hq_split, List.map_append, List.sum_append]
    omega
  -- QueueFrom bounds t - a ≤ 4 * M
  obtain ⟨a, hat, suf, hslen, hq_from⟩ := queueFrom_state n t
  have hta_le : t - a ≤ 4 * M := by
    have hfl := flatten_map_natAbs_sum_ge
      (fun j => sdigits (state n (a + 1 + j)).1) (t - a)
      (fun j _ => sdigits_sum_natAbs_pos (hnz (a + 1 + j)))
    rw [hq_from, List.map_append, List.sum_append] at hnat_sum_qt
    omega
  -- Bound |x_r| ≤ 37 * M for all a ≤ r ≤ t
  have hterm_bound : ∀ r, a ≤ r → r ≤ t → (state n r).1.natAbs ≤ 37 * M := by
    intro r har hrt
    have hd := state_diff_bound n r t hrt
    omega
  have hsuf_le : suf.length ≤ 37 * M + 1 := by
    have := sdigits_len_le (state n a).1
    have := hterm_bound a le_rfl hat
    omega
  have hfl_len :
      (((List.range (t - a)).map (fun j => sdigits (state n (a + 1 + j)).1)).flatten).length ≤
        (t - a) * (37 * M + 1) := by
    apply flatten_length_le
    intro j hj
    have := sdigits_len_le (state n (a + 1 + j)).1
    have := hterm_bound (a + 1 + j) (by omega) (by omega)
    omega
  have htotal_le : (state n t).2.length ≤ (4 * M + 1) * (37 * M + 1) := by
    rw [hq_from, List.length_append]
    have hmul : (t - a) * (37 * M + 1) ≤ (4 * M) * (37 * M + 1) :=
      Nat.mul_le_mul_right _ hta_le
    nlinarith
  have hB_ge : (4 * M + 1) * (37 * M + 1) ≤ B := le_max_right _ _
  omega
