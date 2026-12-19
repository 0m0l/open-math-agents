import OMAStatements.S_arxiv_1802_08796
import Mathlib

namespace OMA.S_arxiv_1802_08796_Proof

open OMA.S_arxiv_1802_08796

lemma path_ext {n : ℕ} {p q : Path n} (h : ∀ k, p.valueAt k = q.valueAt k) : p = q := by
  cases p; cases q
  congr 1
  funext k
  exact h k

lemma path_ext_le {n : ℕ} {p q : Path n} (h : ∀ k ≤ n, p.valueAt k = q.valueAt k) : p = q := by
  apply path_ext
  intro k
  by_cases hk : k ≤ n
  · exact h k hk
  · rw [p.tail k (by omega), q.tail k (by omega)]
    exact h n le_rfl

lemma path_nonneg {n : ℕ} (p : Path n) : ∀ k, 0 ≤ p.valueAt k := by
  intro k
  induction k with
  | zero => rw [p.start]
  | succ k ih =>
    by_cases hk : k < n
    · have := (p.step k hk).1; omega
    · rw [p.tail (k + 1) (by omega), ← p.tail k (by omega)]; exact ih

lemma path_le_k {n : ℕ} (p : Path n) : ∀ k, p.valueAt k ≤ k := by
  intro k
  induction k with
  | zero => rw [p.start]; norm_num
  | succ k ih =>
    by_cases hk : k < n
    · have := (p.step k hk).2; omega
    · rw [p.tail (k + 1) (by omega), ← p.tail k (by omega)]; omega

lemma path_le_n {n : ℕ} (p : Path n) (k : ℕ) : p.valueAt k ≤ n := by
  by_cases hk : k ≤ n
  · exact le_trans (path_le_k p k) (by exact_mod_cast hk)
  · rw [p.tail k (by omega)]; exact path_le_k p n

lemma edgeBit_eq_sub {n : ℕ} (p : Path n) (i : Fin n) :
    (edgeBit p i : ℤ) = p.valueAt (i.val + 1) - p.valueAt i.val := by
  have h := (p.step i.val i.isLt).1
  unfold edgeBit
  omega

lemma edgeBit_le_one {n : ℕ} (p : Path n) (i : Fin n) : edgeBit p i ≤ 1 := by
  have h := p.step i.val i.isLt
  unfold edgeBit
  omega

lemma valueAt_eq_sum_edgeBit {n : ℕ} (p : Path n) :
    ∀ k ≤ n, p.valueAt k = ∑ i ∈ Finset.range k,
      if h : i < n then (edgeBit p ⟨i, h⟩ : ℤ) else 0 := by
  intro k hk
  induction k with
  | zero => simp [p.start]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hlt : k < n := by omega
    simp only [hlt, dite_true]
    rw [edgeBit_eq_sub]
    ring

def pLe {n : ℕ} (p q : Path n) : Prop := ∀ k, p.valueAt k ≤ q.valueAt k

lemma pLe_refl {n : ℕ} (p : Path n) : pLe p p := fun _ => le_rfl

lemma pLe_trans {n : ℕ} {p q r : Path n} (h1 : pLe p q) (h2 : pLe q r) : pLe p r :=
  fun k => le_trans (h1 k) (h2 k)

def w1 {n : ℕ} (p : Path n) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (p.valueAt k).toNat ^ 2

def s1 {n : ℕ} (p : Path n) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (p.valueAt k).toNat

lemma s1_le {n : ℕ} (p : Path n) : s1 p ≤ (n + 1) * n := by
  unfold s1
  calc ∑ k ∈ Finset.range (n + 1), (p.valueAt k).toNat
      ≤ ∑ _k ∈ Finset.range (n + 1), n := by
        apply Finset.sum_le_sum
        intro k _
        have h1 := path_nonneg p k
        have h2 := path_le_n p k
        omega
    _ = (n + 1) * n := by simp

def w2 {n : ℕ} (p : Path n) : ℕ := ((n + 1) * n) ^ 2 - (s1 p) ^ 2

def W {n : ℕ} (p : Path n) : ℕ := (2 * ((n + 1) * n) ^ 2 + 1) * w1 p + w2 p

lemma w2_le {n : ℕ} (p : Path n) : w2 p ≤ ((n + 1) * n) ^ 2 := Nat.sub_le _ _

lemma W_pair_lt_of_w1_lt {n : ℕ} {p q p' q' : Path n}
    (h : w1 p' + w1 q' < w1 p + w1 q) : W p' + W q' < W p + W q := by
  unfold W
  have h1 := w2_le p'
  have h2 := w2_le q'
  have h3 : w1 p' + w1 q' + 1 ≤ w1 p + w1 q := h
  nlinarith

lemma W_pair_lt_of_w1_eq {n : ℕ} {p q p' q' : Path n}
    (h1 : w1 p' + w1 q' = w1 p + w1 q)
    (h2 : s1 p ^ 2 + s1 q ^ 2 < s1 p' ^ 2 + s1 q' ^ 2) :
    W p' + W q' < W p + W q := by
  unfold W w2
  have hm : (2 * ((n + 1) * n) ^ 2 + 1) * w1 p' + (2 * ((n + 1) * n) ^ 2 + 1) * w1 q' =
      (2 * ((n + 1) * n) ^ 2 + 1) * w1 p + (2 * ((n + 1) * n) ^ 2 + 1) * w1 q := by
    rw [← mul_add, ← mul_add, h1]
  have hp := Nat.pow_le_pow_left (s1_le p) 2
  have hq := Nat.pow_le_pow_left (s1_le q) 2
  have hp' := Nat.pow_le_pow_left (s1_le p') 2
  have hq' := Nat.pow_le_pow_left (s1_le q') 2
  omega

def pathMin {n : ℕ} (p q : Path n) : Path n where
  valueAt k := min (p.valueAt k) (q.valueAt k)
  start := by simp [p.start, q.start]
  step k hk := by
    have hp := p.step k hk
    have hq := q.step k hk
    omega
  tail k hk := by simp [p.tail k hk, q.tail k hk]
  evenEnd := by
    by_cases h : p.valueAt n ≤ q.valueAt n
    · simp [min_eq_left h, p.evenEnd]
    · simp [min_eq_right (le_of_not_ge h), q.evenEnd]

def pathMax {n : ℕ} (p q : Path n) : Path n where
  valueAt k := max (p.valueAt k) (q.valueAt k)
  start := by simp [p.start, q.start]
  step k hk := by
    have hp := p.step k hk
    have hq := q.step k hk
    omega
  tail k hk := by simp [p.tail k hk, q.tail k hk]
  evenEnd := by
    by_cases h : p.valueAt n ≤ q.valueAt n
    · simp [max_eq_right h, q.evenEnd]
    · simp [max_eq_left (le_of_not_ge h), p.evenEnd]

lemma cutDegree_pair_eq {n : ℕ} {p q p' q' : Path n}
    (h : ∀ i : Fin n, edgeBit p' i + edgeBit q' i = edgeBit p i + edgeBit q i) :
    cutDegree n ({p', q'} : Multiset (Path n)) = cutDegree n ({p, q} : Multiset (Path n)) := by
  funext ⟨i, b⟩
  simp only [cutDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have hi := h i
  have h1 := edgeBit_le_one p i
  have h2 := edgeBit_le_one q i
  have h3 := edgeBit_le_one p' i
  have h4 := edgeBit_le_one q' i
  cases b <;> simp <;> omega

lemma cutDegree_min_max {n : ℕ} (p q : Path n) :
    cutDegree n ({pathMin p q, pathMax p q} : Multiset (Path n)) =
    cutDegree n ({p, q} : Multiset (Path n)) := by
  apply cutDegree_pair_eq
  intro i
  zify
  rw [edgeBit_eq_sub, edgeBit_eq_sub, edgeBit_eq_sub, edgeBit_eq_sub]
  simp only [pathMin, pathMax]
  omega

lemma w1_min_max {n : ℕ} (p q : Path n) :
    w1 (pathMin p q) + w1 (pathMax p q) = w1 p + w1 q := by
  unfold w1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pathMin, pathMax]
  have hp := path_nonneg p k
  have hq := path_nonneg q k
  by_cases h : p.valueAt k ≤ q.valueAt k
  · simp [min_eq_left h, max_eq_right h]
  · have h' : q.valueAt k ≤ p.valueAt k := le_of_not_ge h
    simp [min_eq_right h', max_eq_left h', add_comm]

lemma W_min_max_lt {n : ℕ} {p q : Path n} (h1 : ¬ pLe p q) (h2 : ¬ pLe q p) :
    W (pathMin p q) + W (pathMax p q) < W p + W q := by
  apply W_pair_lt_of_w1_eq (w1_min_max p q)
  simp only [pLe, not_forall, not_le] at h1 h2
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  have hk1' : ∃ j ∈ Finset.range (n + 1), q.valueAt j < p.valueAt j := by
    by_cases h : k1 ≤ n
    · exact ⟨k1, Finset.mem_range.mpr (by omega), hk1⟩
    · exact ⟨n, Finset.mem_range.mpr (by omega), by
        rw [← p.tail k1 (by omega), ← q.tail k1 (by omega)]; exact hk1⟩
  have hk2' : ∃ j ∈ Finset.range (n + 1), p.valueAt j < q.valueAt j := by
    by_cases h : k2 ≤ n
    · exact ⟨k2, Finset.mem_range.mpr (by omega), hk2⟩
    · exact ⟨n, Finset.mem_range.mpr (by omega), by
        rw [← p.tail k2 (by omega), ← q.tail k2 (by omega)]; exact hk2⟩
  rcases hk1' with ⟨j1, hj1, hlt1⟩
  rcases hk2' with ⟨j2, hj2, hlt2⟩
  have hsum : s1 (pathMin p q) + s1 (pathMax p q) = s1 p + s1 q := by
    unfold s1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [pathMin, pathMax]
    have hp := path_nonneg p k
    have hq := path_nonneg q k
    omega
  have hlt_p : s1 (pathMin p q) < s1 p := by
    unfold s1
    apply Finset.sum_lt_sum
    · intro k _; simp only [pathMin]; have hp := path_nonneg p k; have hq := path_nonneg q k; omega
    · refine ⟨j1, hj1, ?_⟩
      simp only [pathMin]
      have hp := path_nonneg p j1; have hq := path_nonneg q j1; omega
  have hlt_q : s1 (pathMin p q) < s1 q := by
    unfold s1
    apply Finset.sum_lt_sum
    · intro k _; simp only [pathMin]; have hp := path_nonneg p k; have hq := path_nonneg q k; omega
    · refine ⟨j2, hj2, ?_⟩
      simp only [pathMin]
      have hp := path_nonneg p j2; have hq := path_nonneg q j2; omega
  nlinarith

def Irred {n : ℕ} (m : Multiset (Path n)) : Prop :=
  ∀ q q' : Multiset (Path n), q.card = 2 → q'.card = 2 → q ≤ m →
    cutDegree n q = cutDegree n q' → MonomialWeight W q ≤ MonomialWeight W q'

lemma irred_pair_le {n : ℕ} {m : Multiset (Path n)} (hm : Irred m) {p q : Path n}
    (hpq : ({p, q} : Multiset (Path n)) ≤ m) : pLe p q ∨ pLe q p := by
  by_contra h
  push Not at h
  have hlt := W_min_max_lt h.1 h.2
  have hle := hm {p, q} {pathMin p q, pathMax p q} (by simp) (by simp) hpq
    (cutDegree_min_max p q).symm
  simp only [MonomialWeight, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hle
  omega

def swapStep (p q : Path n) (a b : ℕ) (k : ℕ) : ℤ :=
  let da := (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a)
  let db := (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b)
  (if a < k then da else 0) + (if b < k then db else 0)

def swapP {n : ℕ} (p q : Path n) (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hda : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 ∨
           (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = -1)
    (hdb : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 ∨
           (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1) :
    Path n where
  valueAt k := p.valueAt k + swapStep p q a b k
  start := by simp [swapStep, p.start]
  step k hk := by
    simp only [swapStep]
    have hp := p.step k hk
    have hq := q.step k hk
    by_cases hka : k = a
    · subst hka
      have hkb : k ≠ b := hab
      have h1 : ¬ (b < k ↔ b < k + 1) → False := by omega
      by_cases hbk : b < k
      · have hbk1 : b < k + 1 := by omega
        simp [hbk, hbk1]; omega
      · have hbk1 : ¬ b < k + 1 := by omega
        simp [hbk, hbk1]; omega
    · by_cases hkb : k = b
      · subst hkb
        by_cases hak : a < k
        · have hak1 : a < k + 1 := by omega
          simp [hak, hak1]; omega
        · have hak1 : ¬ a < k + 1 := by omega
          simp [hak, hak1]; omega
      · have h1 : (a < k + 1) ↔ (a < k) := by omega
        have h2 : (b < k + 1) ↔ (b < k) := by omega
        simp [h1, h2]; omega
  tail k hk := by
    simp only [swapStep]
    have h1 : a < k := by omega
    have h2 : b < k := by omega
    have h3 : a < n := ha
    have h4 : b < n := hb
    simp [h1, h2, h3, h4, p.tail k hk]
  evenEnd := by
    simp only [swapStep, ha, hb, ite_true]
    have hp := p.evenEnd
    omega

def swapQ {n : ℕ} (p q : Path n) (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hda : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 ∨
           (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = -1)
    (hdb : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 ∨
           (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1) :
    Path n where
  valueAt k := q.valueAt k - swapStep p q a b k
  start := by simp [swapStep, q.start]
  step k hk := by
    simp only [swapStep]
    have hp := p.step k hk
    have hq := q.step k hk
    by_cases hka : k = a
    · subst hka
      by_cases hbk : b < k
      · have hbk1 : b < k + 1 := by omega
        simp [hbk, hbk1]; omega
      · have hbk1 : ¬ b < k + 1 := by omega
        simp [hbk, hbk1]; omega
    · by_cases hkb : k = b
      · subst hkb
        by_cases hak : a < k
        · have hak1 : a < k + 1 := by omega
          simp [hak, hak1]; omega
        · have hak1 : ¬ a < k + 1 := by omega
          simp [hak, hak1]; omega
      · have h1 : (a < k + 1) ↔ (a < k) := by omega
        have h2 : (b < k + 1) ↔ (b < k) := by omega
        simp [h1, h2]; omega
  tail k hk := by
    simp only [swapStep]
    have h1 : a < k := by omega
    have h2 : b < k := by omega
    simp [h1, h2, ha, hb, q.tail k hk]
  evenEnd := by
    simp only [swapStep, ha, hb, ite_true]
    have hq := q.evenEnd
    omega

lemma cutDegree_swap {n : ℕ} (p q : Path n) (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hda : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 ∨
           (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = -1)
    (hdb : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 ∨
           (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1) :
    cutDegree n ({swapP p q a b ha hb hab hda hdb, swapQ p q a b ha hb hab hda hdb} : Multiset (Path n)) =
    cutDegree n ({p, q} : Multiset (Path n)) := by
  apply cutDegree_pair_eq
  intro i
  zify
  rw [edgeBit_eq_sub, edgeBit_eq_sub, edgeBit_eq_sub, edgeBit_eq_sub]
  simp only [swapP, swapQ]
  ring

lemma w1_pair_lt_of_diff_sq_lt {n : ℕ} {p q p' q' : Path n}
    (hsum : ∀ k ≤ n, p'.valueAt k + q'.valueAt k = p.valueAt k + q.valueAt k)
    (hle : ∀ k ≤ n, (q'.valueAt k - p'.valueAt k) ^ 2 ≤ (q.valueAt k - p.valueAt k) ^ 2)
    (hlt : ∃ k ≤ n, (q'.valueAt k - p'.valueAt k) ^ 2 < (q.valueAt k - p.valueAt k) ^ 2) :
    w1 p' + w1 q' < w1 p + w1 q := by
  have hcast : ∀ r : Path n, (w1 r : ℤ) = ∑ k ∈ Finset.range (n + 1), (r.valueAt k) ^ 2 := by
    intro r
    unfold w1
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    have hnn := path_nonneg r k
    have : ((r.valueAt k).toNat : ℤ) = r.valueAt k := Int.toNat_of_nonneg hnn
    rw [this]
  zify
  rw [hcast p', hcast q', hcast p, hcast q]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hid : ∀ x y : ℤ, 2 * (x ^ 2 + y ^ 2) = (x + y) ^ 2 + (y - x) ^ 2 := fun x y => by ring
  apply Finset.sum_lt_sum
  · intro k hk
    have hk' : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    have hs := hsum k hk'
    have hd := hle k hk'
    have h1 := hid (p'.valueAt k) (q'.valueAt k)
    have h2 := hid (p.valueAt k) (q.valueAt k)
    rw [hs] at h1
    linarith
  · rcases hlt with ⟨k, hk, hdk⟩
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    have hs := hsum k hk
    have h1 := hid (p'.valueAt k) (q'.valueAt k)
    have h2 := hid (p.valueAt k) (q.valueAt k)
    rw [hs] at h1
    linarith

lemma last_le_exists {f : ℕ → ℤ} {k₀ k₁ : ℕ} {c : ℤ}
    (hk : k₀ < k₁) (hstep : ∀ k < k₁, f (k + 1) - f k ≤ 1)
    (h0 : f k₀ ≤ c) (h1 : c < f k₁) :
    ∃ a, k₀ ≤ a ∧ a < k₁ ∧ f a = c ∧ f (a + 1) = c + 1 ∧ ∀ j, a < j → j ≤ k₁ → c + 1 ≤ f j := by
  have hex : ∃ S : Finset ℕ, S = (Finset.range k₁).filter (fun j => k₀ ≤ j ∧ f j ≤ c) := ⟨_, rfl⟩
  let S := (Finset.range k₁).filter (fun j => k₀ ≤ j ∧ f j ≤ c)
  have hne : S.Nonempty := ⟨k₀, by simp [S, hk, h0]⟩
  let a := S.max' hne
  have ha_mem : a ∈ S := S.max'_mem hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at ha_mem
  have hall : ∀ j, a < j → j ≤ k₁ → c < f j := by
    intro j hj1 hj2
    by_cases hjeq : j = k₁
    · subst hjeq; exact h1
    · by_contra hle
      push Not at hle
      have hj_mem : j ∈ S := by simp [S, show j < k₁ by omega, show k₀ ≤ j by omega, hle]
      have := S.le_max' j hj_mem
      omega
  have ha1 : c < f (a + 1) := hall (a + 1) (by omega) (by omega)
  have hst := hstep a ha_mem.1
  refine ⟨a, ha_mem.2.1, ha_mem.1, by omega, by omega, ?_⟩
  intro j hj1 hj2
  have := hall j hj1 hj2
  omega

lemma first_lt_exists {f : ℕ → ℤ} {k₀ k₁ : ℕ} {c : ℤ}
    (hk : k₀ < k₁) (hstep : ∀ k < k₁, -1 ≤ f (k + 1) - f k)
    (h0 : c ≤ f k₀) (h1 : f k₁ < c) :
    ∃ b, k₀ ≤ b ∧ b < k₁ ∧ f b = c ∧ f (b + 1) = c - 1 ∧ ∀ j, k₀ ≤ j → j ≤ b → c ≤ f j := by
  let S := (Finset.range (k₁ + 1)).filter (fun j => k₀ ≤ j ∧ f j < c)
  have hne : S.Nonempty := ⟨k₁, by simp [S, le_of_lt hk, h1]⟩
  let m := S.min' hne
  have hm_mem : m ∈ S := S.min'_mem hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
  have hm_gt : k₀ < m := by
    by_contra hle
    have hmk : m = k₀ := by omega
    rw [hmk] at hm_mem
    omega
  let b := m - 1
  have hb_lt : b < k₁ := by omega
  have hall : ∀ j, k₀ ≤ j → j ≤ b → c ≤ f j := by
    intro j hj1 hj2
    by_contra hlt
    push Not at hlt
    have hj_mem : j ∈ S := by simp [S, show j < k₁ + 1 by omega, hj1, hlt]
    have := S.min'_le j hj_mem
    omega
  have hb_ge : c ≤ f b := hall b (by omega) le_rfl
  have hst := hstep b hb_lt
  have hbm : b + 1 = m := by omega
  rw [hbm] at hst
  refine ⟨b, by omega, hb_lt, by omega, by rw [hbm]; omega, hall⟩

lemma irred_no_drop {n : ℕ} {m : Multiset (Path n)} (hm : Irred m) {p q : Path n}
    (hpq : ({p, q} : Multiset (Path n)) ≤ m) (_hle : pLe p q) :
    ∀ k l, k ≤ l → l ≤ n → 2 ≤ q.valueAt k - p.valueAt k →
      q.valueAt k - p.valueAt k ≤ q.valueAt l - p.valueAt l := by
  intro k l hkl hln hge2
  by_contra hlt
  push Not at hlt
  have hkl_lt : k < l := lt_of_le_of_ne hkl (fun heq => by subst heq; omega)
  let d : ℕ → ℤ := fun j => q.valueAt j - p.valueAt j
  have hd_step : ∀ j < n, -1 ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ 1 := by
    intro j hj
    have hp := p.step j hj
    have hq := q.step j hj
    simp only [d]; omega
  have h0 : d 0 ≤ d k - 1 := by simp only [d, p.start, q.start]; omega
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun heq => by
    subst heq; simp only [p.start, q.start] at hge2; omega)
  obtain ⟨a, _, ha_lt, hda_eq, hda1_eq, ha_all⟩ :=
    last_le_exists (f := d) (k₀ := 0) (k₁ := k) (c := d k - 1) hk_pos
      (fun j hj => (hd_step j (by omega)).2) h0 (by omega)
  obtain ⟨b, hb_ge, hb_lt, hdb_eq, hdb1_eq, hb_all⟩ :=
    first_lt_exists (f := d) (k₀ := k) (k₁ := l) (c := d k) hkl_lt
      (fun j hj => (hd_step j (by omega)).1) le_rfl hlt
  have ha_n : a < n := by omega
  have hb_n : b < n := by omega
  have hab : a ≠ b := by omega
  have hda : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 ∨
             (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = -1 := by
    left; simp only [d] at hda_eq hda1_eq; omega
  have hdb : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 ∨
             (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1 := by
    right; simp only [d] at hdb_eq hdb1_eq; omega
  let p' := swapP p q a b ha_n hb_n hab hda hdb
  let q' := swapQ p q a b ha_n hb_n hab hda hdb
  have hw1_lt : w1 p' + w1 q' < w1 p + w1 q := by
    apply w1_pair_lt_of_diff_sq_lt
    · intro j _; simp only [p', q', swapP, swapQ]; ring
    · intro j hj
      simp only [p', q', swapP, swapQ, swapStep]
      have hda1 : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 := by
        simp only [d] at hda_eq hda1_eq; omega
      have hdb1 : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1 := by
        simp only [d] at hdb_eq hdb1_eq; omega
      rw [hda1, hdb1]
      by_cases hja : a < j
      · by_cases hjb : b < j
        · simp [hja, hjb]
        · simp only [hja, hjb, ite_true, ite_false]
          have hdj : d k ≤ d j := by
            by_cases hjk : j ≤ k
            · have := ha_all j hja hjk; omega
            · exact hb_all j (by omega) (by omega)
          simp only [d] at hdj hge2
          nlinarith
      · have hjb : ¬ b < j := by omega
        simp [hja, hjb]
    · refine ⟨b, by omega, ?_⟩
      simp only [p', q', swapP, swapQ, swapStep]
      have hda1 : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 := by
        simp only [d] at hda_eq hda1_eq; omega
      have hdb1 : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1 := by
        simp only [d] at hdb_eq hdb1_eq; omega
      rw [hda1, hdb1]
      have hab_lt : a < b := by omega
      simp only [hab_lt, lt_irrefl, ite_true, ite_false]
      simp only [d] at hdb_eq hge2
      nlinarith
  have hW_lt := W_pair_lt_of_w1_lt hw1_lt
  have hW_le := hm {p, q} {p', q'} (by simp) (by simp) hpq
    (cutDegree_swap p q a b ha_n hb_n hab hda hdb).symm
  simp only [MonomialWeight, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hW_le
  omega

lemma irred_end_le_two {n : ℕ} {m : Multiset (Path n)} (hm : Irred m) {p q : Path n}
    (hpq : ({p, q} : Multiset (Path n)) ≤ m) (hle : pLe p q) :
    q.valueAt n - p.valueAt n ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hev : (q.valueAt n - p.valueAt n) % 2 = 0 := by
    have hp := p.evenEnd; have hq := q.evenEnd; omega
  have hge4 : 4 ≤ q.valueAt n - p.valueAt n := by omega
  let d : ℕ → ℤ := fun j => q.valueAt j - p.valueAt j
  have hd_step : ∀ j < n, -1 ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ 1 := by
    intro j hj
    have hp := p.step j hj; have hq := q.step j hj
    simp only [d]; omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun heq => by
    subst heq; simp only [p.start, q.start] at hge4; omega)
  obtain ⟨a, _, ha_lt, hda_eq, hda1_eq, ha_all⟩ :=
    last_le_exists (f := d) (k₀ := 0) (k₁ := n) (c := 0) hn_pos
      (fun j hj => (hd_step j hj).2) (by simp [d, p.start, q.start]) (by simp [d]; omega)
  have ha1_lt_n : a + 1 < n := lt_of_le_of_ne (by omega) (fun heq => by
    rw [heq] at hda1_eq; simp only [d] at hda1_eq; omega)
  obtain ⟨b, hb_ge, hb_lt, hdb_eq, hdb1_eq, hb_all⟩ :=
    last_le_exists (f := d) (k₀ := a + 1) (k₁ := n) (c := 1) ha1_lt_n
      (fun j hj => (hd_step j hj).2) (by omega) (by simp [d]; omega)
  have hab : a ≠ b := by omega
  have hda : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 ∨
             (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = -1 := by
    left; simp only [d] at hda_eq hda1_eq; omega
  have hdb : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 ∨
             (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = -1 := by
    left; simp only [d] at hdb_eq hdb1_eq; omega
  let p' := swapP p q a b ha_lt hb_lt hab hda hdb
  let q' := swapQ p q a b ha_lt hb_lt hab hda hdb
  have hw1_lt : w1 p' + w1 q' < w1 p + w1 q := by
    apply w1_pair_lt_of_diff_sq_lt
    · intro j _; simp only [p', q', swapP, swapQ]; ring
    · intro j hj
      simp only [p', q', swapP, swapQ, swapStep]
      have hda1 : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 := by
        simp only [d] at hda_eq hda1_eq; omega
      have hdb1 : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 := by
        simp only [d] at hdb_eq hdb1_eq; omega
      rw [hda1, hdb1]
      by_cases hja : a < j
      · by_cases hjb : b < j
        · simp only [hja, hjb, ite_true]
          have hdj := hb_all j hjb hj
          simp only [d] at hdj
          nlinarith
        · simp only [hja, hjb, ite_true, ite_false]
          have hdj := ha_all j hja hj
          simp only [d] at hdj
          nlinarith
      · have hjb : ¬ b < j := by omega
        simp [hja, hjb]
    · refine ⟨n, le_rfl, ?_⟩
      simp only [p', q', swapP, swapQ, swapStep]
      have hda1 : (q.valueAt (a + 1) - q.valueAt a) - (p.valueAt (a + 1) - p.valueAt a) = 1 := by
        simp only [d] at hda_eq hda1_eq; omega
      have hdb1 : (q.valueAt (b + 1) - q.valueAt b) - (p.valueAt (b + 1) - p.valueAt b) = 1 := by
        simp only [d] at hdb_eq hdb1_eq; omega
      rw [hda1, hdb1]
      simp only [ha_lt, hb_lt, ite_true]
      nlinarith
  have hW_lt := W_pair_lt_of_w1_lt hw1_lt
  have hW_le := hm {p, q} {p', q'} (by simp) (by simp) hpq
    (cutDegree_swap p q a b ha_lt hb_lt hab hda hdb).symm
  simp only [MonomialWeight, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hW_le
  omega

lemma irred_diff_le_two {n : ℕ} {m : Multiset (Path n)} (hm : Irred m) {p q : Path n}
    (hpq : ({p, q} : Multiset (Path n)) ≤ m) (hle : pLe p q) :
    ∀ k ≤ n, q.valueAt k - p.valueAt k ≤ 2 := by
  intro k hk
  by_contra hgt
  push Not at hgt
  have h1 := irred_no_drop hm hpq hle k n hk le_rfl (by omega)
  have h2 := irred_end_le_two hm hpq hle
  omega

lemma irred_diff_two_stays {n : ℕ} {m : Multiset (Path n)} (hm : Irred m) {p q : Path n}
    (hpq : ({p, q} : Multiset (Path n)) ≤ m) (hle : pLe p q) :
    ∀ t < n, q.valueAt t - p.valueAt t = 2 → q.valueAt (t + 1) - p.valueAt (t + 1) = 2 := by
  intro t ht heq
  have h1 := irred_no_drop hm hpq hle t (t + 1) (by omega) (by omega) (by omega)
  have h2 := irred_diff_le_two hm hpq hle (t + 1) (by omega)
  omega

lemma insert_sorted {n : ℕ} (x : Path n) :
    ∀ L : List (Path n), L.Pairwise pLe → (∀ y ∈ L, pLe x y ∨ pLe y x) →
      ∃ L' : List (Path n), (L' : Multiset (Path n)) = x ::ₘ (L : Multiset (Path n)) ∧ L'.Pairwise pLe := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨[x], rfl, List.pairwise_singleton _ _⟩
  | cons y ys ih =>
    intro hpw hcmp
    rcases List.pairwise_cons.mp hpw with ⟨hy_ys, hpw_ys⟩
    rcases hcmp y (by simp) with hxy | hyx
    · refine ⟨x :: y :: ys, rfl, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzs
      · exact hxy
      · exact pLe_trans hxy (hy_ys z hzs)
    · obtain ⟨L', hL'm, hL'pw⟩ := ih hpw_ys (fun z hz => hcmp z (by simp [hz]))
      refine ⟨y :: L', ?_, List.pairwise_cons.mpr ⟨?_, hL'pw⟩⟩
      · change y ::ₘ (L' : Multiset (Path n)) = x ::ₘ y ::ₘ (ys : Multiset (Path n))
        rw [hL'm]
        exact Multiset.cons_swap y x _
      · intro z hz
        have hzm : z ∈ (L' : Multiset (Path n)) := Multiset.mem_coe.mpr hz
        rw [hL'm, Multiset.mem_cons] at hzm
        rcases hzm with rfl | hzs
        · exact hyx
        · exact hy_ys z (Multiset.mem_coe.mp hzs)

lemma exists_sorted_list {n : ℕ} (m : Multiset (Path n)) (hm : Irred m) :
    ∃ L : List (Path n), (L : Multiset (Path n)) = m ∧ L.Pairwise pLe := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨[], rfl, List.Pairwise.nil⟩
  | cons x s ih =>
    have hs : Irred s := fun q q' hq hq' hle hdeg =>
      hm q q' hq hq' (le_trans hle (Multiset.le_cons_self s x)) hdeg
    obtain ⟨L, hLm, hLpw⟩ := ih hs
    rw [← hLm]
    apply insert_sorted x L hLpw
    intro y hy
    have hys : y ∈ s := by rw [← hLm]; exact Multiset.mem_coe.mpr hy
    have hpq : ({x, y} : Multiset (Path n)) ≤ x ::ₘ s := by
      rw [Multiset.insert_eq_cons]
      exact Multiset.cons_le_cons x (Multiset.singleton_le.mpr hys)
    exact irred_pair_le hm hpq

lemma pair_le_of_lt_idx {n : ℕ} {L : List (Path n)} {i j : Fin L.length} (hij : i < j) :
    ({L.get i, L.get j} : Multiset (Path n)) ≤ (L : Multiset (Path n)) := by
  have hsub : [L.get i, L.get j].Sublist L := by
    induction L with
    | nil => exact Fin.elim0 i
    | cons a as ih =>
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      cases i with
      | zero =>
        cases j with
        | zero => simp at hij
        | succ j' =>
          simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
          apply List.Sublist.cons_cons
          exact List.singleton_sublist.mpr (List.getElem_mem (by simp at hj; omega))
      | succ i' =>
        cases j with
        | zero => simp at hij
        | succ j' =>
          simp only [List.get_eq_getElem, List.getElem_cons_succ]
          apply List.Sublist.cons
          exact ih (i := ⟨i', by simp at hi; omega⟩) (j := ⟨j', by simp at hj; omega⟩) (by simpa using hij)
  exact Multiset.coe_le.mpr hsub.subperm

lemma card_filter_fin_Ico (r a b : ℕ) (hbr : b ≤ r) :
    (Finset.univ.filter (fun j : Fin r => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have heq : (Finset.univ.filter (fun j : Fin r => a ≤ j.val ∧ j.val < b)).image Fin.val = Finset.Ico a b := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

lemma card_filter_fin_gt (r : ℕ) (i : Fin r) :
    (Finset.univ.filter (fun j : Fin r => i < j)).card = r - 1 - i.val := by
  have heq : Finset.univ.filter (fun j : Fin r => i < j) =
      Finset.univ.filter (fun j : Fin r => i.val + 1 ≤ j.val ∧ j.val < r) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  rw [heq, card_filter_fin_Ico r (i.val + 1) r le_rfl]; omega

lemma card_filter_fin_ge (r : ℕ) (i : Fin r) :
    (Finset.univ.filter (fun j : Fin r => i ≤ j)).card = r - i.val := by
  have heq : Finset.univ.filter (fun j : Fin r => i ≤ j) =
      Finset.univ.filter (fun j : Fin r => i.val ≤ j.val ∧ j.val < r) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [heq, card_filter_fin_Ico r i.val r le_rfl]

lemma card_filter_fin_le (r : ℕ) (i : Fin r) :
    (Finset.univ.filter (fun j : Fin r => j ≤ i)).card = i.val + 1 := by
  have heq : Finset.univ.filter (fun j : Fin r => j ≤ i) =
      Finset.univ.filter (fun j : Fin r => 0 ≤ j.val ∧ j.val < i.val + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [heq, card_filter_fin_Ico r 0 (i.val + 1) (by omega)]; omega

lemma card_filter_fin_lt (r : ℕ) (i : Fin r) :
    (Finset.univ.filter (fun j : Fin r => j < i)).card = i.val := by
  have heq : Finset.univ.filter (fun j : Fin r => j < i) =
      Finset.univ.filter (fun j : Fin r => 0 ≤ j.val ∧ j.val < i.val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  rw [heq, card_filter_fin_Ico r 0 i.val (by omega)]; omega

lemma balanced_vec_unique {r : ℕ} {u v : Fin r → ℤ}
    (hu : ∀ i j : Fin r, i ≤ j → u i ≤ u j)
    (hv : ∀ i j : Fin r, i ≤ j → v i ≤ v j)
    (hsu : ∀ i j : Fin r, u j - u i ≤ 1)
    (hsv : ∀ i j : Fin r, v j - v i ≤ 1)
    (hsum : ∑ i : Fin r, u i = ∑ i : Fin r, v i) :
    u = v := by
  by_cases hr : r = 0
  · subst hr; funext i; exact Fin.elim0 i
  · have hr0 : 0 < r := Nat.pos_of_ne_zero hr
    have hconst : ∀ (w : Fin r → ℤ),
        (∀ i j : Fin r, i ≤ j → w i ≤ w j) →
        (∀ i j : Fin r, w j - w i ≤ 1) →
        ∀ i : Fin r, w i = w ⟨0, hr0⟩ +
          if ∑ j : Fin r, (w j - w ⟨0, hr0⟩) ≤ r - 1 - i.val then 0 else 1 := by
      intro w hw hsw i
      let z := w ⟨0, hr0⟩
      let S := ∑ j : Fin r, (w j - z)
      have h01 : ∀ j : Fin r, w j - z = 0 ∨ w j - z = 1 := by
        intro j
        have h1 := hw ⟨0, hr0⟩ j (Nat.zero_le _)
        have h2 := hsw ⟨0, hr0⟩ j
        omega
      by_cases hwi : w i = z
      · have hle : ∀ j : Fin r, j ≤ i → w j - z = 0 := by
          intro j hji
          have h1 := hw ⟨0, hr0⟩ j (Nat.zero_le _)
          have h2 := hw j i hji
          omega
        have hS : S ≤ r - 1 - i.val := by
          have hpart : S = ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j), (w j - z) := by
            simp only [S]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => i < j)]
            have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ i < j), (w j - z) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              simp only [Finset.mem_filter, not_lt] at hj
              exact hle j hj.2
            omega
          rw [hpart]
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j), (w j - z)
              ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin r => i < j), (1 : ℤ) := by
                apply Finset.sum_le_sum; intro j _; rcases h01 j with h | h <;> omega
            _ = ((Finset.univ.filter (fun j : Fin r => i < j)).card : ℤ) := by simp
            _ ≤ r - 1 - i.val := by
                rw [card_filter_fin_gt]; omega
        rw [if_pos hS, add_zero, hwi]
      · have hwi1 : w i = z + 1 := by rcases h01 i with h | h <;> omega
        have hge : ∀ j : Fin r, i ≤ j → w j - z = 1 := by
          intro j hij
          have h1 := hw i j hij
          have h2 := hsw ⟨0, hr0⟩ j
          omega
        have hS : r - 1 - i.val < S := by
          have hge_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin r => i ≤ j), (w j - z) ≤ S := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro j _ _; rcases h01 j with h | h <;> omega
          have hval : ∑ j ∈ Finset.univ.filter (fun j : Fin r => i ≤ j), (w j - z) =
              ((Finset.univ.filter (fun j : Fin r => i ≤ j)).card : ℤ) := by
            trans ∑ _j ∈ Finset.univ.filter (fun j : Fin r => i ≤ j), (1 : ℤ)
            · apply Finset.sum_congr rfl; intro j hj; simp at hj; exact hge j hj
            · simp
          rw [card_filter_fin_ge] at hval
          omega
        have hnot : ¬ S ≤ r - 1 - i.val := by omega
        rw [if_neg hnot, hwi1]
    have h0eq : u ⟨0, hr0⟩ = v ⟨0, hr0⟩ := by
      let z0 : Fin r := ⟨0, hr0⟩
      have hu_bnd : (r : ℤ) * u z0 ≤ ∑ i : Fin r, u i ∧
          ∑ i : Fin r, u i ≤ (r : ℤ) * u z0 + (r - 1) := by
        constructor
        · calc (r : ℤ) * u z0 = ∑ _i : Fin r, u z0 := by simp
            _ ≤ ∑ i : Fin r, u i := Finset.sum_le_sum fun i _ => hu z0 i (Nat.zero_le _)
        · have hsub : ∑ i : Fin r, (u i - u z0) ≤ (r : ℤ) - 1 := by
            have h0 : u z0 - u z0 = 0 := sub_self _
            have h1 : ∑ i : Fin r, (u i - u z0) =
                ∑ i ∈ Finset.univ.erase z0, (u i - u z0) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), h0, zero_add]
            rw [h1]
            calc ∑ i ∈ Finset.univ.erase z0, (u i - u z0)
                ≤ ∑ _i ∈ Finset.univ.erase z0, (1 : ℤ) :=
                  Finset.sum_le_sum fun i _ => hsu z0 i
              _ = ((Finset.univ.erase z0).card : ℤ) := by simp
              _ = (r : ℤ) - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]
                  omega
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsub
          omega
      have hv_bnd : (r : ℤ) * v z0 ≤ ∑ i : Fin r, v i ∧
          ∑ i : Fin r, v i ≤ (r : ℤ) * v z0 + (r - 1) := by
        constructor
        · calc (r : ℤ) * v z0 = ∑ _i : Fin r, v z0 := by simp
            _ ≤ ∑ i : Fin r, v i := Finset.sum_le_sum fun i _ => hv z0 i (Nat.zero_le _)
        · have hsub : ∑ i : Fin r, (v i - v z0) ≤ (r : ℤ) - 1 := by
            have h0 : v z0 - v z0 = 0 := sub_self _
            have h1 : ∑ i : Fin r, (v i - v z0) =
                ∑ i ∈ Finset.univ.erase z0, (v i - v z0) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), h0, zero_add]
            rw [h1]
            calc ∑ i ∈ Finset.univ.erase z0, (v i - v z0)
                ≤ ∑ _i ∈ Finset.univ.erase z0, (1 : ℤ) :=
                  Finset.sum_le_sum fun i _ => hsv z0 i
              _ = ((Finset.univ.erase z0).card : ℤ) := by simp
              _ = (r : ℤ) - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]
                  omega
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsub
          omega
      nlinarith
    funext i
    rw [hconst u hu hsu i, hconst v hv hsv i, h0eq]
    have hS : ∑ j : Fin r, (u j - v ⟨0, hr0⟩) = ∑ j : Fin r, (v j - v ⟨0, hr0⟩) := by
      simp only [Finset.sum_sub_distrib, hsum]
    rw [hS]

lemma card_eq_of_cutDegree_eq {n : ℕ} (hn : 0 < n) {m₁ m₂ : Multiset (Path n)}
    (h : cutDegree n m₁ = cutDegree n m₂) : m₁.card = m₂.card := by
  have h1 := congrFun h (⟨0, hn⟩, true)
  have h2 := congrFun h (⟨0, hn⟩, false)
  have hsum : ∀ m : Multiset (Path n),
      cutDegree n m (⟨0, hn⟩, true) + cutDegree n m (⟨0, hn⟩, false) = m.card := by
    intro m
    simp only [cutDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_true, ite_false, Bool.false_eq_true]
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      have hle := edgeBit_le_one p ⟨0, hn⟩
      omega
  have := hsum m₁
  have := hsum m₂
  omega

lemma list_sum_map_eq_fin {α : Type*} (L : List α) (g : α → ℕ) :
    (L.map g).sum = ∑ i : Fin L.length, g (L.get i) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (as.length + 1) => g ((a :: as).get i))).symm

lemma sum_valueAt_eq_of_cutDegree_eq {n : ℕ} {L₁ L₂ : List (Path n)}
    (h : cutDegree n (L₁ : Multiset (Path n)) = cutDegree n (L₂ : Multiset (Path n))) :
    ∀ t ≤ n, (∑ i : Fin L₁.length, (L₁.get i).valueAt t) =
             (∑ i : Fin L₂.length, (L₂.get i).valueAt t) := by
  intro t ht
  have hL : ∀ L : List (Path n),
      (∑ i : Fin L.length, (L.get i).valueAt t) =
      ∑ k ∈ Finset.range t, if hk : k < n then (cutDegree n (L : Multiset (Path n)) (⟨k, hk⟩, true) : ℤ) else 0 := by
    intro L
    have h1 : ∀ i : Fin L.length, (L.get i).valueAt t =
        ∑ k ∈ Finset.range t, if hk : k < n then (edgeBit (L.get i) ⟨k, hk⟩ : ℤ) else 0 :=
      fun i => valueAt_eq_sum_edgeBit (L.get i) t ht
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k < n
    · simp only [hk, dite_true, cutDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_true]
      have : (Multiset.map (fun p => edgeBit p ⟨k, hk⟩) (L : Multiset (Path n))).sum =
          ∑ i : Fin L.length, edgeBit (L.get i) ⟨k, hk⟩ := by
        rw [Multiset.map_coe, Multiset.sum_coe, list_sum_map_eq_fin]
      rw [this]
      push_cast
      rfl
    · simp [hk]
  rw [hL L₁, hL L₂, h]

lemma unique_irred {n : ℕ} (hn : 0 < n) {m₁ m₂ : Multiset (Path n)}
    (h1 : Irred m₁) (h2 : Irred m₂) (hdeg : cutDegree n m₁ = cutDegree n m₂) :
    m₁ = m₂ := by
  obtain ⟨L₁, hL₁m, hL₁pw⟩ := exists_sorted_list m₁ h1
  obtain ⟨L₂, hL₂m, hL₂pw⟩ := exists_sorted_list m₂ h2
  have hcard : L₁.length = L₂.length := by
    have := card_eq_of_cutDegree_eq hn hdeg
    rw [← hL₁m, ← hL₂m, Multiset.coe_card, Multiset.coe_card] at this
    exact this
  let r := L₁.length
  let P : Fin r → Path n := fun i => L₁.get i
  let Q : Fin r → Path n := fun i => L₂.get (i.cast hcard)
  have hP_mono : ∀ i j : Fin r, i ≤ j → pLe (P i) (P j) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact pLe_refl _
    · exact List.pairwise_iff_get.mp hL₁pw i j hlt
  have hQ_mono : ∀ i j : Fin r, i ≤ j → pLe (Q i) (Q j) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact pLe_refl _
    · exact List.pairwise_iff_get.mp hL₂pw (i.cast hcard) (j.cast hcard) hlt
  have hP_diff2 : ∀ i j : Fin r, i ≤ j → ∀ k ≤ n, (P j).valueAt k - (P i).valueAt k ≤ 2 := by
    intro i j hij k hk
    rcases eq_or_lt_of_le hij with rfl | hlt
    · omega
    · have hpq : ({P i, P j} : Multiset (Path n)) ≤ m₁ := by
        rw [← hL₁m]; exact pair_le_of_lt_idx hlt
      exact irred_diff_le_two h1 hpq (hP_mono i j hij) k hk
  have hQ_diff2 : ∀ i j : Fin r, i ≤ j → ∀ k ≤ n, (Q j).valueAt k - (Q i).valueAt k ≤ 2 := by
    intro i j hij k hk
    rcases eq_or_lt_of_le hij with rfl | hlt
    · omega
    · have hpq : ({Q i, Q j} : Multiset (Path n)) ≤ m₂ := by
        rw [← hL₂m]; exact pair_le_of_lt_idx (show i.cast hcard < j.cast hcard from hlt)
      exact irred_diff_le_two h2 hpq (hQ_mono i j hij) k hk
  have hP_stay : ∀ i j : Fin r, i ≤ j → ∀ t < n,
      (P j).valueAt t - (P i).valueAt t = 2 → (P j).valueAt (t + 1) - (P i).valueAt (t + 1) = 2 := by
    intro i j hij t ht heq
    rcases eq_or_lt_of_le hij with rfl | hlt
    · omega
    · have hpq : ({P i, P j} : Multiset (Path n)) ≤ m₁ := by
        rw [← hL₁m]; exact pair_le_of_lt_idx hlt
      exact irred_diff_two_stays h1 hpq (hP_mono i j hij) t ht heq
  have hQ_stay : ∀ i j : Fin r, i ≤ j → ∀ t < n,
      (Q j).valueAt t - (Q i).valueAt t = 2 → (Q j).valueAt (t + 1) - (Q i).valueAt (t + 1) = 2 := by
    intro i j hij t ht heq
    rcases eq_or_lt_of_le hij with rfl | hlt
    · omega
    · have hpq : ({Q i, Q j} : Multiset (Path n)) ≤ m₂ := by
        rw [← hL₂m]; exact pair_le_of_lt_idx (show i.cast hcard < j.cast hcard from hlt)
      exact irred_diff_two_stays h2 hpq (hQ_mono i j hij) t ht heq
  have hsum_eq : ∀ t ≤ n, ∑ i : Fin r, (P i).valueAt t = ∑ i : Fin r, (Q i).valueAt t := by
    intro t ht
    have hdeg' : cutDegree n (L₁ : Multiset (Path n)) = cutDegree n (L₂ : Multiset (Path n)) := by
      rw [hL₁m, hL₂m]; exact hdeg
    have h := sum_valueAt_eq_of_cutDegree_eq hdeg' t ht
    rw [h]
    exact (Finset.sum_equiv (finCongr hcard) (by simp) (by intro i _; rfl)).symm
  -- Backward induction from t = n down to 0
  have hback : ∀ d ≤ n, ∀ i : Fin r, (P i).valueAt (n - d) = (Q i).valueAt (n - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hdiv : (fun i : Fin r => (P i).valueAt n / 2) = (fun i : Fin r => (Q i).valueAt n / 2) := by
        apply balanced_vec_unique
        · intro i j hij; exact Int.ediv_le_ediv (by norm_num) (hP_mono i j hij n)
        · intro i j hij; exact Int.ediv_le_ediv (by norm_num) (hQ_mono i j hij n)
        · intro i j
          by_cases hij : i ≤ j
          · have h2 := hP_diff2 i j hij n le_rfl
            have hp := (P i).evenEnd; have hq := (P j).evenEnd; omega
          · have h1 := hP_mono j i (le_of_not_ge hij) n
            have hp := (P i).evenEnd; have hq := (P j).evenEnd; omega
        · intro i j
          by_cases hij : i ≤ j
          · have h2 := hQ_diff2 i j hij n le_rfl
            have hp := (Q i).evenEnd; have hq := (Q j).evenEnd; omega
          · have h1 := hQ_mono j i (le_of_not_ge hij) n
            have hp := (Q i).evenEnd; have hq := (Q j).evenEnd; omega
        · have hs := hsum_eq n le_rfl
          have h2P : 2 * ∑ i : Fin r, (P i).valueAt n / 2 = ∑ i : Fin r, (P i).valueAt n := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; have := (P i).evenEnd; omega
          have h2Q : 2 * ∑ i : Fin r, (Q i).valueAt n / 2 = ∑ i : Fin r, (Q i).valueAt n := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; have := (Q i).evenEnd; omega
          omega
      intro i
      have hi := congrFun hdiv i
      have hp := (P i).evenEnd; have hq := (Q i).evenEnd; omega
    | succ d ih =>
      intro hd
      let t := n - (d + 1)
      have ht_lt : t < n := by omega
      have ht1 : t + 1 = n - d := by omega
      have hv_eq : ∀ i : Fin r, (P i).valueAt (t + 1) = (Q i).valueAt (t + 1) := by
        intro i; rw [ht1]; exact ih (by omega) i
      by_cases hr0 : r = 0
      · intro i; exact Fin.elim0 (hr0 ▸ i)
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        let i0 : Fin r := ⟨0, hr_pos⟩
        let ir : Fin r := ⟨r - 1, by omega⟩
        have hi0_le : ∀ i : Fin r, i0 ≤ i := fun i => Nat.zero_le _
        have hle_ir : ∀ i : Fin r, i ≤ ir := fun i => by simp [ir, Fin.le_def]; omega
        let v : Fin r → ℤ := fun i => (P i).valueAt (t + 1)
        have hv_mono : ∀ i j : Fin r, i ≤ j → v i ≤ v j := fun i j hij => hP_mono i j hij (t + 1)
        have hv_diff : v ir - v i0 ≤ 2 := hP_diff2 i0 ir (hi0_le ir) (t + 1) (by omega)
        by_cases hspread : v ir - v i0 ≤ 1
        · -- Case 1: spread ≤ 1 at t + 1, so spread ≤ 1 at t for both P and Q
          have hPu : ∀ i j : Fin r, (P j).valueAt t - (P i).valueAt t ≤ 1 := by
            intro i j
            by_cases hij : i ≤ j
            · have h2 := hP_diff2 i j hij t (by omega)
              by_contra hgt
              have heq : (P j).valueAt t - (P i).valueAt t = 2 := by omega
              have hst := hP_stay i j hij t ht_lt heq
              have h1 := hv_mono i0 i (hi0_le i)
              have h2' := hv_mono j ir (hle_ir j)
              simp only [v] at hspread h1 h2'
              omega
            · have := hP_mono j i (le_of_not_ge hij) t; omega
          have hQu : ∀ i j : Fin r, (Q j).valueAt t - (Q i).valueAt t ≤ 1 := by
            intro i j
            by_cases hij : i ≤ j
            · have h2 := hQ_diff2 i j hij t (by omega)
              by_contra hgt
              have heq : (Q j).valueAt t - (Q i).valueAt t = 2 := by omega
              have hst := hQ_stay i j hij t ht_lt heq
              have h1 := hv_mono i0 i (hi0_le i)
              have h2' := hv_mono j ir (hle_ir j)
              simp only [v, hv_eq] at hspread h1 h2'
              omega
            · have := hQ_mono j i (le_of_not_ge hij) t; omega
          have heq_fun := balanced_vec_unique
            (fun i j hij => hP_mono i j hij t)
            (fun i j hij => hQ_mono i j hij t)
            hPu hQu (hsum_eq t (by omega))
          intro i; exact congrFun heq_fun i
        · -- Case 2: v ir - v i0 = 2
          have hv2 : v ir - v i0 = 2 := by omega
          let a := v i0
          let S0 := Finset.univ.filter (fun i : Fin r => v i = a)
          let S2 := Finset.univ.filter (fun i : Fin r => v i = a + 2)
          have hS0_ne : i0 ∈ S0 := by simp [S0, a]
          have hS2_ne : ir ∈ S2 := by simp [S2, a]; omega
          have hS0_disj : Disjoint S0 S2 := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            omega
          let dt : ℤ := ∑ i : Fin r, (v i - (P i).valueAt t)
          have hdt_Q : ∑ i : Fin r, (v i - (Q i).valueAt t) = dt := by
            simp only [dt, Finset.sum_sub_distrib, hsum_eq t (by omega)]
          -- General analysis of a step backwards from v with step-sum dt
          have hstep_unique : ∀ (R : Fin r → Path n),
              (∀ i, (R i).valueAt (t + 1) = v i) →
              (∀ i j, i ≤ j → pLe (R i) (R j)) →
              (∀ i j, i ≤ j → ∀ k ≤ n, (R j).valueAt k - (R i).valueAt k ≤ 2) →
              (∀ i j, i ≤ j → ∀ s < n, (R j).valueAt s - (R i).valueAt s = 2 →
                (R j).valueAt (s + 1) - (R i).valueAt (s + 1) = 2) →
              ∑ i : Fin r, (v i - (R i).valueAt t) = dt →
              ((dt < (S2.card : ℤ) ∧
                ∀ i : Fin r, (R i).valueAt t =
                  if v i = a + 2 ∧ (i.val : ℤ) < (r - S2.card : ℤ) + dt then a + 1 else v i) ∨
               ((S2.card : ℤ) ≤ dt ∧ dt ≤ (r : ℤ) - (S0.card : ℤ) ∧
                ∀ i j : Fin r, (R j).valueAt t - (R i).valueAt t ≤ 1) ∨
               ((r : ℤ) - (S0.card : ℤ) < dt ∧
                ∀ i : Fin r, (R i).valueAt t =
                  if v i = a ∧ (S0.card : ℤ) - ((r : ℤ) - dt) ≤ (i.val : ℤ) then a else v i - 1)) := by
            intro R hRv hRm hRd hRs hRsum
            let Δ : Fin r → ℤ := fun i => v i - (R i).valueAt t
            have hΔ01 : ∀ i, Δ i = 0 ∨ Δ i = 1 := by
              intro i
              have := (R i).step t ht_lt
              have hi := hRv i
              simp only [Δ]; omega
            have hS0_iff : ∀ i : Fin r, i ∈ S0 ↔ i.val < S0.card := by
              intro i
              have hS0_down : ∀ j k : Fin r, j ≤ k → k ∈ S0 → j ∈ S0 := by
                intro j k hjk hk
                simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                have h1 := hv_mono i0 j (hi0_le j)
                have h2 := hv_mono j k hjk
                omega
              constructor
              · intro hi
                have hsub : (Finset.univ.filter (fun j : Fin r => j ≤ i)) ⊆ S0 := by
                  intro j hj; simp only [Finset.mem_filter] at hj; exact hS0_down j i hj.2 hi
                have := Finset.card_le_card hsub
                rw [card_filter_fin_le] at this; omega
              · intro hi_lt
                by_contra hi_not
                have hsub : S0 ⊆ Finset.univ.filter (fun j : Fin r => j < i) := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_contra hge; push Not at hge
                  exact hi_not (hS0_down i j hge hj)
                have := Finset.card_le_card hsub
                rw [card_filter_fin_lt] at this; omega
            have hS2_iff : ∀ i : Fin r, i ∈ S2 ↔ r - S2.card ≤ i.val := by
              intro i
              have hS2_up : ∀ j k : Fin r, j ≤ k → j ∈ S2 → k ∈ S2 := by
                intro j k hjk hj
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have h1 := hv_mono j k hjk
                have h2 := hv_mono k ir (hle_ir k)
                omega
              constructor
              · intro hi
                have hsub : Finset.univ.filter (fun j : Fin r => i ≤ j) ⊆ S2 := by
                  intro j hj; simp only [Finset.mem_filter] at hj; exact hS2_up i j hj.2 hi
                have := Finset.card_le_card hsub
                rw [card_filter_fin_ge] at this; omega
              · intro hi_ge
                by_contra hi_not
                have hsub : S2 ⊆ Finset.univ.filter (fun j : Fin r => i < j) := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_contra hle; push Not at hle
                  exact hi_not (hS2_up j i hle hj)
                have := Finset.card_le_card hsub
                rw [card_filter_fin_gt] at this; omega
            rcases hΔ01 i0 with hΔ0 | hΔ0 <;> rcases hΔ01 ir with hΔr | hΔr
            · -- Subcase 2A: Δ i0 = 0, Δ ir = 0
              left
              have hnotS2 : ∀ i : Fin r, i ∉ S2 → Δ i = 0 := by
                intro i hi
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have h1 := hv_mono i0 i (hi0_le i)
                have h2 := hv_mono i ir (hle_ir i)
                by_cases hva : v i = a
                · have hri := hRm i0 i (hi0_le i) t
                  have hdi := hΔ01 i
                  simp only [Δ] at hΔ0 hdi ⊢; omega
                · have hva1 : v i = a + 1 := by omega
                  rcases hΔ01 i with h | h
                  · exact h
                  · have hdiff2 : (R ir).valueAt t - (R i).valueAt t = 2 := by
                      simp only [Δ] at hΔr h ⊢; omega
                    have hst := hRs i ir (hle_ir i) t ht_lt hdiff2
                    rw [hRv i, hRv ir] at hst; omega
              have hdt_eq : dt = ∑ i ∈ S2, Δ i := by
                rw [← hRsum]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i ∈ S2)]
                have h1 : Finset.univ.filter (fun i : Fin r => i ∈ S2) = S2 := by ext; simp
                have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∉ S2), Δ i = 0 := by
                  apply Finset.sum_eq_zero; intro i hi; simp at hi; exact hnotS2 i hi
                rw [h1, h2, add_zero]
              have hdt_lt : dt < (S2.card : ℤ) := by
                rw [hdt_eq, ← Finset.add_sum_erase _ _ hS2_ne, hΔr, zero_add]
                calc ∑ i ∈ S2.erase ir, Δ i ≤ ∑ _i ∈ S2.erase ir, (1 : ℤ) :=
                      Finset.sum_le_sum fun i _ => by rcases hΔ01 i with h | h <;> omega
                  _ = ((S2.erase ir).card : ℤ) := by simp
                  _ < (S2.card : ℤ) := by
                      rw [Finset.card_erase_of_mem hS2_ne]
                      have := Finset.card_pos.mpr ⟨ir, hS2_ne⟩; omega
              refine ⟨hdt_lt, ?_⟩
              -- Within S2, Δ is nonincreasing (since R i t = a + 2 - Δ i is nondecreasing)
              have hΔ_anti : ∀ i j : Fin r, i ∈ S2 → j ∈ S2 → i ≤ j → Δ j ≤ Δ i := by
                intro i j hi hj hij
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
                have := hRm i j hij t
                simp only [Δ, hi, hj]; omega
              intro i
              by_cases hiS2 : i ∈ S2
              · have hvi : v i = a + 2 := by simpa [S2] using hiS2
                have hi_ge : r - S2.card ≤ i.val := (hS2_iff i).mp hiS2
                rcases hΔ01 i with hΔi | hΔi
                · have hge_dt : (r - S2.card : ℤ) + dt ≤ (i.val : ℤ) := by
                    have hsub : S2.filter (fun j => Δ j = 1) ⊆ Finset.univ.filter (fun j : Fin r => r - S2.card ≤ j.val ∧ j.val < i.val) := by
                      intro j hj
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                      refine ⟨(hS2_iff j).mp hj.1, ?_⟩
                      by_contra hge; push Not at hge
                      have := hΔ_anti i j hiS2 hj.1 (Fin.le_def.mpr hge); omega
                    have hdt_card : dt = ((S2.filter (fun j => Δ j = 1)).card : ℤ) := by
                      rw [hdt_eq, ← Finset.sum_filter_add_sum_filter_not S2 (fun j => Δ j = 1)]
                      have h1 : ∑ j ∈ S2.filter (fun j => Δ j = 1), Δ j = ((S2.filter (fun j => Δ j = 1)).card : ℤ) := by
                        trans ∑ _j ∈ S2.filter (fun j => Δ j = 1), (1 : ℤ)
                        · apply Finset.sum_congr rfl; intro j hj; simp at hj; exact hj.2
                        · simp
                      have h2 : ∑ j ∈ S2.filter (fun j => ¬ Δ j = 1), Δ j = 0 := by
                        apply Finset.sum_eq_zero; intro j hj; simp at hj; rcases hΔ01 j with h | h <;> omega
                      omega
                    have hcard_le : (Finset.univ.filter (fun j : Fin r => r - S2.card ≤ j.val ∧ j.val < i.val)).card = i.val - (r - S2.card) :=
                      card_filter_fin_Ico r (r - S2.card) i.val (by omega)
                    have := Finset.card_le_card hsub
                    have hS2_le : S2.card ≤ r := by simpa using Finset.card_le_univ S2
                    omega
                  have hnot : ¬ (v i = a + 2 ∧ (i.val : ℤ) < (r - S2.card : ℤ) + dt) := by omega
                  rw [if_neg hnot]
                  simp only [Δ, hvi] at hΔi; omega
                · have hlt_dt : (i.val : ℤ) < (r - S2.card : ℤ) + dt := by
                    have hsub : Finset.univ.filter (fun j : Fin r => r - S2.card ≤ j.val ∧ j.val < i.val + 1) ⊆
                        S2.filter (fun j => Δ j = 1) := by
                      intro j hj
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                      have hjS2 : j ∈ S2 := (hS2_iff j).mpr hj.1
                      refine ⟨hjS2, ?_⟩
                      have := hΔ_anti j i hjS2 hiS2 (Fin.le_def.mpr (by omega))
                      rcases hΔ01 j with h | h <;> omega
                    have hdt_card : dt = ((S2.filter (fun j => Δ j = 1)).card : ℤ) := by
                      rw [hdt_eq, ← Finset.sum_filter_add_sum_filter_not S2 (fun j => Δ j = 1)]
                      have h1 : ∑ j ∈ S2.filter (fun j => Δ j = 1), Δ j = ((S2.filter (fun j => Δ j = 1)).card : ℤ) := by
                        trans ∑ _j ∈ S2.filter (fun j => Δ j = 1), (1 : ℤ)
                        · apply Finset.sum_congr rfl; intro j hj; simp at hj; exact hj.2
                        · simp
                      have h2 : ∑ j ∈ S2.filter (fun j => ¬ Δ j = 1), Δ j = 0 := by
                        apply Finset.sum_eq_zero; intro j hj; simp at hj; rcases hΔ01 j with h | h <;> omega
                      omega
                    have hcard_ge : (Finset.univ.filter (fun j : Fin r => r - S2.card ≤ j.val ∧ j.val < i.val + 1)).card = i.val + 1 - (r - S2.card) :=
                      card_filter_fin_Ico r (r - S2.card) (i.val + 1) (by omega)
                    have := Finset.card_le_card hsub
                    have hS2_le : S2.card ≤ r := by simpa using Finset.card_le_univ S2
                    omega
                  rw [if_pos ⟨hvi, hlt_dt⟩]
                  simp only [Δ, hvi] at hΔi; omega
              · have hvi : v i ≠ a + 2 := by simpa [S2] using hiS2
                rw [if_neg (fun h => hvi h.1)]
                have hΔi := hnotS2 i hiS2
                simp only [Δ] at hΔi; omega
            · -- Subcase 2C: Δ i0 = 0, Δ ir = 1
              right; left
              have hS0_zero : ∀ i ∈ S0, Δ i = 0 := by
                intro i hi
                simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hri := hRm i0 i (hi0_le i) t
                have hdi := hΔ01 i
                simp only [Δ, hi, a] at hΔ0 hdi ⊢; omega
              have hS2_one : ∀ i ∈ S2, Δ i = 1 := by
                intro i hi
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hri := hRm i ir (hle_ir i) t
                have hdi := hΔ01 i
                simp only [Δ, hi, a] at hΔr hdi ⊢; omega
              have hdt_ge : (S2.card : ℤ) ≤ dt := by
                rw [← hRsum]
                calc (S2.card : ℤ) = ∑ _i ∈ S2, (1 : ℤ) := by simp
                  _ = ∑ i ∈ S2, Δ i := Finset.sum_congr rfl fun i hi => (hS2_one i hi).symm
                  _ ≤ ∑ i : Fin r, Δ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun i _ _ => by rcases hΔ01 i with h | h <;> omega)
              have hdt_le : dt ≤ (r : ℤ) - (S0.card : ℤ) := by
                rw [← hRsum]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i ∈ S0)]
                have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∈ S0), Δ i = 0 := by
                  apply Finset.sum_eq_zero; intro i hi; simp at hi; exact hS0_zero i hi
                rw [h1, zero_add]
                calc ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∉ S0), Δ i
                    ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r => i ∉ S0), (1 : ℤ) :=
                      Finset.sum_le_sum fun i _ => by rcases hΔ01 i with h | h <;> omega
                  _ = ((Finset.univ.filter (fun i : Fin r => i ∉ S0)).card : ℤ) := by simp
                  _ = (r : ℤ) - (S0.card : ℤ) := by
                      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S0)
                      have hs : Finset.univ \ S0 = Finset.univ.filter (fun i : Fin r => i ∉ S0) := by ext; simp
                      rw [hs, Finset.card_fin] at hc
                      omega
              refine ⟨hdt_ge, hdt_le, ?_⟩
              intro i j
              have h1 := hRm i0 i (hi0_le i) t
              have h2 := hRm j ir (hle_ir j) t
              simp only [Δ] at hΔ0 hΔr; omega
            · -- Impossible: Δ i0 = 1, Δ ir = 0 gives diff = 3
              exfalso
              have h2 := hRd i0 ir (hi0_le ir) t (by omega)
              simp only [Δ] at hΔ0 hΔr; omega
            · -- Subcase 2B: Δ i0 = 1, Δ ir = 1
              right; right
              have hnotS0 : ∀ i : Fin r, i ∉ S0 → Δ i = 1 := by
                intro i hi
                simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have h1 := hv_mono i0 i (hi0_le i)
                have h2 := hv_mono i ir (hle_ir i)
                by_cases hva2 : v i = a + 2
                · have hri := hRm i ir (hle_ir i) t
                  have hdi := hΔ01 i
                  simp only [Δ, hva2, a] at hΔr hdi ⊢; omega
                · have hva1 : v i = a + 1 := by omega
                  rcases hΔ01 i with h | h
                  · have hdiff2 : (R i).valueAt t - (R i0).valueAt t = 2 := by
                      simp only [Δ] at hΔ0 h ⊢; omega
                    have hst := hRs i0 i (hi0_le i) t ht_lt hdiff2
                    rw [hRv i0, hRv i] at hst; omega
                  · exact h
              have hrdt_eq : (r : ℤ) - dt = ∑ i ∈ S0, (1 - Δ i) := by
                have h1 : (r : ℤ) - dt = ∑ i : Fin r, (1 - Δ i) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hRsum]
                rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i ∈ S0)]
                have hf : Finset.univ.filter (fun i : Fin r => i ∈ S0) = S0 := by ext; simp
                have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∉ S0), (1 - Δ i) = 0 := by
                  apply Finset.sum_eq_zero; intro i hi; simp at hi; rw [hnotS0 i hi]; ring
                rw [hf, h2, add_zero]
              have hdt_gt : (r : ℤ) - (S0.card : ℤ) < dt := by
                have hlt : (r : ℤ) - dt < (S0.card : ℤ) := by
                  rw [hrdt_eq, ← Finset.add_sum_erase _ _ hS0_ne, hΔ0, sub_self, zero_add]
                  calc ∑ i ∈ S0.erase i0, (1 - Δ i) ≤ ∑ _i ∈ S0.erase i0, (1 : ℤ) :=
                        Finset.sum_le_sum fun i _ => by rcases hΔ01 i with h | h <;> omega
                    _ = ((S0.erase i0).card : ℤ) := by simp
                    _ < (S0.card : ℤ) := by
                        rw [Finset.card_erase_of_mem hS0_ne]
                        have := Finset.card_pos.mpr ⟨i0, hS0_ne⟩; omega
                omega
              refine ⟨hdt_gt, ?_⟩
              have hΔ_anti : ∀ i j : Fin r, i ∈ S0 → j ∈ S0 → i ≤ j → Δ j ≤ Δ i := by
                intro i j hi hj hij
                simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
                have := hRm i j hij t
                simp only [Δ, hi, hj]; omega
              intro i
              by_cases hiS0 : i ∈ S0
              · have hvi : v i = a := by simpa [S0] using hiS0
                have hi_lt : i.val < S0.card := (hS0_iff i).mp hiS0
                have hrdt_card : (r : ℤ) - dt = ((S0.filter (fun j => Δ j = 0)).card : ℤ) := by
                  rw [hrdt_eq, ← Finset.sum_filter_add_sum_filter_not S0 (fun j => Δ j = 0)]
                  have h1 : ∑ j ∈ S0.filter (fun j => Δ j = 0), (1 - Δ j) = ((S0.filter (fun j => Δ j = 0)).card : ℤ) := by
                    trans ∑ _j ∈ S0.filter (fun j => Δ j = 0), (1 : ℤ)
                    · apply Finset.sum_congr rfl; intro j hj; simp at hj; rw [hj.2]; ring
                    · simp
                  have h2 : ∑ j ∈ S0.filter (fun j => ¬ Δ j = 0), (1 - Δ j) = 0 := by
                    apply Finset.sum_eq_zero; intro j hj; simp at hj; rcases hΔ01 j with h | h <;> omega
                  omega
                rcases hΔ01 i with hΔi | hΔi
                · have hge_idx : (S0.card : ℤ) - ((r : ℤ) - dt) ≤ (i.val : ℤ) := by
                    have hsub : Finset.univ.filter (fun j : Fin r => i.val ≤ j.val ∧ j.val < S0.card) ⊆
                        S0.filter (fun j => Δ j = 0) := by
                      intro j hj
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                      have hjS0 : j ∈ S0 := (hS0_iff j).mpr hj.2
                      refine ⟨hjS0, ?_⟩
                      have := hΔ_anti i j hiS0 hjS0 (Fin.le_def.mpr hj.1)
                      rcases hΔ01 j with h | h <;> omega
                    have hS0_le : S0.card ≤ r := by simpa using Finset.card_le_univ S0
                    have hcard_ge : (Finset.univ.filter (fun j : Fin r => i.val ≤ j.val ∧ j.val < S0.card)).card = S0.card - i.val :=
                      card_filter_fin_Ico r i.val S0.card hS0_le
                    have := Finset.card_le_card hsub; omega
                  rw [if_pos ⟨hvi, hge_idx⟩]
                  simp only [Δ, hvi] at hΔi; omega
                · have hlt_idx : (i.val : ℤ) < (S0.card : ℤ) - ((r : ℤ) - dt) := by
                    have hsub : S0.filter (fun j => Δ j = 0) ⊆
                        Finset.univ.filter (fun j : Fin r => i.val + 1 ≤ j.val ∧ j.val < S0.card) := by
                      intro j hj
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                      refine ⟨?_, (hS0_iff j).mp hj.1⟩
                      by_contra hle; push Not at hle
                      have := hΔ_anti j i hj.1 hiS0 (Fin.le_def.mpr (by omega)); omega
                    have hS0_le : S0.card ≤ r := by simpa using Finset.card_le_univ S0
                    have hcard_le : (Finset.univ.filter (fun j : Fin r => i.val + 1 ≤ j.val ∧ j.val < S0.card)).card =
                        S0.card - (i.val + 1) :=
                      card_filter_fin_Ico r (i.val + 1) S0.card hS0_le
                    have := Finset.card_le_card hsub; omega
                  have hnot : ¬ (v i = a ∧ (S0.card : ℤ) - ((r : ℤ) - dt) ≤ (i.val : ℤ)) := by omega
                  rw [if_neg hnot]
                  simp only [Δ, hvi] at hΔi; omega
              · have hvi : v i ≠ a := by simpa [S0] using hiS0
                rw [if_neg (fun h => hvi h.1)]
                have hΔi := hnotS0 i hiS0
                simp only [Δ] at hΔi; omega
          have hPcase := hstep_unique P (fun _ => rfl) hP_mono hP_diff2 hP_stay rfl
          have hQcase := hstep_unique Q (fun i => (hv_eq i).symm) hQ_mono hQ_diff2 hQ_stay hdt_Q
          rcases hPcase with ⟨hP1, hPeq⟩ | ⟨hP1, hP2, hPsp⟩ | ⟨hP1, hPeq⟩ <;>
          rcases hQcase with ⟨hQ1, hQeq⟩ | ⟨hQ1, hQ2, hQsp⟩ | ⟨hQ1, hQeq⟩
          · intro i; rw [hPeq i, hQeq i]
          · omega
          · have hsum_card : S0.card + S2.card ≤ r := by
              rw [← Finset.card_union_of_disjoint hS0_disj]
              simpa using Finset.card_le_univ (S0 ∪ S2)
            omega
          · omega
          · have heq_fun := balanced_vec_unique
              (fun i j hij => hP_mono i j hij t)
              (fun i j hij => hQ_mono i j hij t)
              hPsp hQsp (hsum_eq t (by omega))
            intro i; exact congrFun heq_fun i
          · omega
          · have hsum_card : S0.card + S2.card ≤ r := by
              rw [← Finset.card_union_of_disjoint hS0_disj]
              simpa using Finset.card_le_univ (S0 ∪ S2)
            omega
          · omega
          · intro i; rw [hPeq i, hQeq i]
  have hPQ : ∀ i : Fin r, P i = Q i := by
    intro i
    apply path_ext_le
    intro k hk
    have := hback (n - k) (by omega) i
    simpa [Nat.sub_sub_self hk] using this
  have hL_eq : L₁ = L₂ := by
    apply List.ext_get hcard
    intro i hi1 hi2
    exact hPQ ⟨i, hi1⟩
  rw [← hL₁m, ← hL₂m, hL_eq]

lemma irred_min_weight {n : ℕ} (hn : 0 < n) {m : Multiset (Path n)} (hm : Irred m) :
    ∀ m' : Multiset (Path n), cutDegree n m' = cutDegree n m → m' ≠ m →
      MonomialWeight W m < MonomialWeight W m' := by
  intro m'
  induction hwt : MonomialWeight W m' using Nat.strong_induction_on generalizing m' with
  | h k ih =>
    intro hdeg hne
    by_cases hm' : Irred m'
    · exfalso; exact hne (unique_irred hn hm' hm hdeg)
    · simp only [Irred, not_forall, not_le] at hm'
      rcases hm' with ⟨q, q', hq, hq', hqm', hqdeg, hqlt⟩
      obtain ⟨r, hm'_eq⟩ := Multiset.le_iff_exists_add.mp hqm'
      let m'' := q' + r
      have hdeg'' : cutDegree n m'' = cutDegree n m := by
        rw [← hdeg, hm'_eq]
        simp only [m'', map_add, hqdeg]
      have hwt_lt : MonomialWeight W m'' < MonomialWeight W m' := by
        have hadd : ∀ a b : Multiset (Path n),
            MonomialWeight W (a + b) = MonomialWeight W a + MonomialWeight W b := by
          intro a b; simp [MonomialWeight, Multiset.map_add, Multiset.sum_add]
        conv_rhs => rw [hm'_eq]
        rw [hadd, hadd]
        omega
      have hwt_lt' : MonomialWeight W m'' < k := hwt ▸ hwt_lt
      by_cases heq : m'' = m
      · rw [← heq]; exact hwt_lt'
      · exact lt_trans (ih (MonomialWeight W m'') hwt_lt' m'' rfl hdeg'' heq) hwt_lt'

lemma exists_other_in_fiber {K : Type} [Field K] {n : ℕ}
    (f : CutPolynomial K n) (hf : cutMap K n f = 0)
    (m : Multiset (Path n)) (hm : m ∈ f.coeff.support) :
    ∃ m' ∈ f.coeff.support, m' ≠ m ∧ cutDegree n m' = cutDegree n m := by
  by_contra hnone
  push Not at hnone
  have hzero : (cutMap K n f).coeff (cutDegree n m) = 0 := by rw [hf]; simp
  have hval : (cutMap K n f).coeff (cutDegree n m) =
      ∑ m' ∈ f.coeff.support, if cutDegree n m' = cutDegree n m then f.coeff m' else 0 := by
    simp only [cutMap, AddMonoidAlgebra.mapDomainRingHom_apply]
    change (Finsupp.mapDomain (cutDegree n) f.coeff) (cutDegree n m) = _
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp only [Finsupp.sum, Finsupp.single_apply]
  have hsingle : (∑ m' ∈ f.coeff.support, if cutDegree n m' = cutDegree n m then f.coeff m' else 0) =
      f.coeff m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' hm' hne
      simp [hnone m' hm' hne]
    · intro h; exact absurd hm h
  rw [hval, hsingle] at hzero
  exact (Finsupp.mem_support_iff.mp hm) hzero

end OMA.S_arxiv_1802_08796_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08796.main := by
  intro K _ n hn
  refine ⟨OMA.S_arxiv_1802_08796_Proof.W, ?_⟩
  intro f hf m hm hmax
  by_contra hred
  have hirred : OMA.S_arxiv_1802_08796_Proof.Irred m := by
    intro q q' hq hq' hqm hqdeg
    by_contra hlt
    push Not at hlt
    exact hred ⟨q, q', hq, hq', hqm, hqdeg, hlt⟩
  obtain ⟨m', hm', hne, hdeg⟩ :=
    OMA.S_arxiv_1802_08796_Proof.exists_other_in_fiber f hf m hm
  have hlt := OMA.S_arxiv_1802_08796_Proof.irred_min_weight (by omega) hirred m' hdeg hne
  have hle := hmax m' hm'
  omega
