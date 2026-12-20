import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H2.R2.H2.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H2.R2.H2.R1.H2
-- Credit: @li-guohao

/-!
Split the primitive-cycle exclusion into three smaller obligations.

H1 is the finite minimum-height bound 24576.
H2 excludes primitive cycles with 1 to 305 odd vertices.
H3 excludes primitive cycles with at least 306 odd vertices.
The affine-converse and minimal-cycle lemmas are copied from the merged
R2.H2.R1 module, with their original authors credited there.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1_H2_R1

open Finset Function
open OMA.R_Erdos1135_erdos_1135_R2 (small_descent)

variable {T : ℕ → ℕ}

private lemma affine_insert_last {k : ℕ} {A : Finset ℕ} (hA : A ⊆ range k) (n : ℕ) :
    3 ^ (insert k A).card * n +
        ∑ i ∈ insert k A, 2 ^ i * 3 ^ ((insert k A).filter fun j => i < j).card =
      3 * (3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card) + 2 ^ k := by
  have hlt {i : ℕ} (hi : i ∈ A) : i < k := mem_range.mp (hA hi)
  have hk : k ∉ A := fun hi => (lt_irrefl k) (hlt hi)
  have hlast : ((insert k A).filter fun j => k < j) = ∅ := by
    ext i
    simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
    rintro (rfl | hi) hki
    · omega
    · exact (not_lt_of_ge (hlt hi).le) hki
  have hterm (i : ℕ) (hi : i ∈ A) :
      2 ^ i * 3 ^ ((insert k A).filter fun j => i < j).card =
        3 * (2 ^ i * 3 ^ (A.filter fun j => i < j).card) := by
    rw [filter_insert, if_pos (hlt hi), card_insert_of_notMem (fun h => hk (mem_filter.mp h).1),
      pow_succ]
    ring
  rw [card_insert_of_notMem hk, sum_insert hk, hlast, card_empty, pow_zero, mul_one,
    sum_congr rfl hterm, ← mul_sum, pow_succ]
  ring

private lemma affine_converse (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (k n m : ℕ) (S : Finset ℕ) (hS : S ⊆ range k)
    (he : 2 ^ k * m = 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card) :
    T^[k] n = m ∧ S = (range k).filter (fun i => T^[i] n % 2 = 1) := by
  induction k generalizing m S with
  | zero =>
    have h : S = ∅ := by simpa using hS
    subst S
    simp_all
  | succ k ih =>
    rw [range_add_one] at hS
    by_cases hk : k ∈ S
    · set A := S.erase k with hAeq
      have hS' : S = insert k A := (insert_erase hk).symm
      have hA : A ⊆ range k := by
        intro i hi
        have hmem := mem_erase.mp hi
        exact (mem_insert.mp (hS hmem.2)).resolve_left hmem.1
      rw [hS', affine_insert_last hA, pow_succ, mul_assoc] at he
      set B := 3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card with hB
      have hd : 2 ^ k ∣ 3 * B := by
        refine ⟨2 * m - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hc : (2 ^ k).Coprime 3 := (by decide : (2 : ℕ).Coprime 3).pow_left k
      obtain ⟨v, hv⟩ := hc.dvd_of_dvd_mul_left hd
      obtain ⟨hv', hA'⟩ := ih v A hA hv.symm
      have hstep : 2 * m = 3 * v + 1 := by
        rw [hv, show 3 * (2 ^ k * v) + 2 ^ k = 2 ^ k * (3 * v + 1) by ring] at he
        exact Nat.eq_of_mul_eq_mul_left (by positivity) he
      have hodd : v % 2 = 1 := by omega
      constructor
      · rw [iterate_succ_apply', hv', hT]
        simp only [if_neg (by omega : v % 2 ≠ 0)]
        omega
      · rw [hS', hA', range_add_one, filter_insert, hv', if_pos hodd]
    · have hS' : S ⊆ range k := by
        intro i hi
        exact (mem_insert.mp (hS hi)).resolve_left (fun e => hk (e ▸ hi))
      rw [pow_succ, mul_assoc] at he
      obtain ⟨hv, hword⟩ := ih (2 * m) S hS' he
      constructor
      · rw [iterate_succ_apply', hv, hT]
        simp
      · rw [range_add_one, filter_insert, hv, if_neg (by omega : 2 * m % 2 ≠ 1)]
        exact hword

private lemma iterate_le_two (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n : ℕ} (hn : n ≤ 2) (i : ℕ) : T^[i] n ≤ 2 := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [iterate_succ_apply', hT]
    generalize T^[i] n = x at ih ⊢
    interval_cases x <;> decide

private lemma minimal_cycle (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n k : ℕ} (hn : 2 < n) (hk : 0 < k) (hfix : T^[k] n = n) :
    ∃ m d : ℕ, 2048 < m ∧ 0 < d ∧ T^[d] m = m ∧
      (∀ i, m ≤ T^[i] m) ∧ Set.InjOn (fun i => T^[i] m) (Set.Iio d) := by
  classical
  let hex : ∃ x : ℕ, ∃ i : ℕ, T^[i] n = x := ⟨n, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i : ℕ, T^[i] n = m := Nat.find_spec hex
  have hmin (j : ℕ) : m ≤ T^[j] m := by
    refine Nat.find_min' hex ⟨j + i, ?_⟩
    rw [iterate_add_apply, hi]
  have hmfix : T^[k] m = m := by
    rw [← hi, ← iterate_add_apply, add_comm k i, iterate_add_apply, hfix]
  have hm2 : 2 < m := by
    by_contra! hsmall
    have hperiod : IsPeriodicPt T k n := hfix
    have hc : T^[k - i % k] m = n := by
      rw [← hi, ← hperiod.iterate_mod_apply i, ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.mod_lt i hk).le, hfix]
    have hh := iterate_le_two hT hsmall (k - i % k)
    rw [hc] at hh
    omega
  have hm : 2048 < m := by
    by_contra! hsmall
    let r : Fin 2047 := ⟨m - 2, by omega⟩
    obtain ⟨j, hj⟩ := small_descent T (funext hT) r
    have hr : r.val + 2 = m := by dsimp [r]; omega
    rw [hr] at hj
    exact (not_lt_of_ge (hmin j.val)) hj
  let hper : ∃ d : ℕ, 0 < d ∧ T^[d] m = m := ⟨k, hk, hmfix⟩
  let d := Nat.find hper
  have ⟨hd, hdfix⟩ := Nat.find_spec hper
  refine ⟨m, d, hm, hd, hdfix, hmin, ?_⟩
  have no_repeat (a b : ℕ) (hb : b < d) (hab : a < b) (he : T^[a] m = T^[b] m) : False := by
    have ht := congrArg (T^[d - a]) he
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ d),
      show d - a + b = (b - a) + d by omega, iterate_add_apply, hdfix] at ht
    have hbd : d ≤ b - a := Nat.find_min' hper ⟨by omega, ht.symm⟩
    omega
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (no_repeat a b hb hab he).elim
  · exact hab
  · exact (no_repeat b a ha hab he.symm).elim

private lemma cycle_min_residues (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {m d : ℕ} (hm : 2 < m) (hd : 0 < d) (hfix : T^[d] m = m)
    (hmin : ∀ i, m ≤ T^[i] m) : m % 4 = 3 ∧ m % 3 ≠ 0 := by
  have h1 := hmin 1
  have h2 := hmin 2
  change m ≤ T m at h1
  change m ≤ T (T m) at h2
  have ho : m % 2 ≠ 0 := by
    intro he
    rw [hT, if_pos he] at h1
    omega
  have hm4 : m % 4 = 3 := by
    by_contra hbad
    have he' : ((3 * m + 1) / 2) % 2 = 0 := by omega
    simp only [hT, if_neg ho, if_pos he'] at h2
    omega
  have step3 (x : ℕ) (hx : x % 3 ≠ 0) : T x % 3 ≠ 0 := by
    rw [hT]
    split <;> omega
  have stay3 (i : ℕ) : T^[i] (T m) % 3 ≠ 0 := by
    induction i with
    | zero =>
      change T m % 3 ≠ 0
      rw [hT, if_neg ho]
      omega
    | succ i ih => rw [iterate_succ_apply']; exact step3 _ ih
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [iterate_succ_apply] at hfix
  exact ⟨hm4, hfix ▸ stay3 e⟩

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (m v : ℕ), m % 4 = 3 → m % 3 ≠ 0 → 0 < v → T^[v] m = m →
    (∀ i, m ≤ T^[i] m) → 24576 ≤ m

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (m v : ℕ), 24576 ≤ m → 0 < v → T^[v] m = m → (∀ i, m ≤ T^[i] m) →
    Set.InjOn (fun i => T^[i] m) (Set.Iio v) →
    let u := ((range v).filter fun i => T^[i] m % 2 = 1).card
    1 ≤ u → u ≤ 305 → False

def H3 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (m v : ℕ), 24576 ≤ m → 0 < v → T^[v] m = m → (∀ i, m ≤ T^[i] m) →
    Set.InjOn (fun i => T^[i] m) (Set.Iio v) →
    let u := ((range v).filter fun i => T^[i] m % 2 = 1).card
    306 ≤ u → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 k S hS _hcard hlt _hle
  dsimp only
  rintro ⟨hdiv, hlarge⟩
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  let d := 2 ^ k - 3 ^ S.card
  let C := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
  have hdpos : 0 < d := Nat.sub_pos_of_lt hlt
  obtain ⟨n, hn⟩ := hdiv
  have hnlarge : 2048 < n := by
    have hlarge' := hlarge
    rw [hn, Nat.mul_comm 2048 (2 ^ k - 3 ^ S.card)] at hlarge'
    exact Nat.lt_of_mul_lt_mul_left hlarge'
  have heq : 2 ^ k * n = 3 ^ S.card * n + C := by
    dsimp [C]
    rw [hn]
    rw [Nat.sub_mul]
    have hmul : 3 ^ S.card * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hlt.le
    omega
  obtain ⟨hfix, _hword⟩ := affine_converse (T := T) hT k n n S hS heq
  have hk : 0 < k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    subst k
    have hpos : 0 < 3 ^ S.card := by positivity
    rw [pow_zero] at hlt
    omega
  obtain ⟨m, v, hm2048, hvpos, hfixv, hmin, hinj⟩ :=
    minimal_cycle (T := T) hT (n := n) (k := k) (by omega) hk hfix
  obtain ⟨hm4, hm3⟩ := cycle_min_residues (T := T) hT (by omega : 2 < m) hvpos hfixv hmin
  have hm24576 : 24576 ≤ m := h1 m v hm4 hm3 hvpos hfixv hmin
  let u := ((range v).filter fun i => T^[i] m % 2 = 1).card
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hstep := hmin 1
      change m ≤ T m at hstep
      rw [hT m, if_pos hm0] at hstep
      omega
    · exact hm1
  have hmem0 : 0 ∈ (range v).filter fun i => T^[i] m % 2 = 1 := by
    rw [mem_filter]
    exact ⟨mem_range.mpr hvpos, by simpa using hm_odd⟩
  have hu_pos : 1 ≤ u := by
    dsimp [u]
    exact card_pos.mpr ⟨0, hmem0⟩
  by_cases husmall : u ≤ 305
  · exact h2 m v hm24576 hvpos hfixv hmin hinj hu_pos husmall
  · exact h3 m v hm24576 hvpos hfixv hmin hinj
      (Nat.succ_le_of_lt (Nat.lt_of_not_le husmall))

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1_H2_R1
