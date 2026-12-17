import OMAStatements.S_mo_450427

-- Reduction mo-450427.R1 of mo-450427
-- Credit: @jagraj28

/-!
Hamiltonian Paths in the Prime Sum Graph on `[1..n]`:
Complete Necessity Theorem, Reversal Symmetry, Small-Order Equivalence, and Parity Split

Credit: @jagraj28

This reduction proves the entire forward implication `HasPrimeSumPath n a b → Admissible n a b`
unconditionally for all `n ≥ 2`, establishes path-reversal symmetry and the complete equivalence
for all `2 ≤ n ≤ 6`, and reduces `OMA.S_mo_450427.main` to sufficiency alone on symmetry-broken
endpoint pairs for `7 ≤ n`:

1. **Path-reversal symmetry (`hasPrimeSumPath_symm`, `admissible_symm`)**:
   reversing a permutation `l` of `List.range' 1 n` swaps `head?` and `getLast?` while preserving
   `List.IsChain (fun x y => (x + y).Prime)` by commutativity of addition.
2. **Complete unconditional necessity proof (`admissible_of_hasPrimeSumPath`) for all `2 ≤ n`**:
   - adjacent entries in a nodup permutation of `[1..n]` sum to at least `3`, so every prime sum
     is odd and parities strictly alternate (`l[i] % 2 = (a + i) % 2`);
   - comparing `(l.map (· % 2)).sum` with `((List.range' 1 n).map (· % 2)).sum` forces both
     endpoints to be odd when `Odd n`, and opposite-parity when `Even n`;
   - for `n = 5` and `{a, b} = {1, 3}`, internal vertex `5` would need two distinct prime-sum
     neighbors in `[1..5]`, whereas only `2` satisfies `(5 + x).Prime`;
   - for `n = 6` and `{a, b} = {1, 2}`, internal vertices `6` (neighbors `{1, 5}`) and `4`
     (neighbors `{1, 3}`) both force adjacency to `1`, impossible since endpoint `1 ∈ {a, b}` has
     only one neighbor in `l`.
3. **Complete bidirectional proof for all `2 ≤ n ≤ 6` (`iff_of_le_six`)** via explicit prime-sum
   Hamiltonian paths on the 16 canonical ordered admissible pairs `(n, a, b)` with `a < b`.
4. **Sufficiency-only, symmetry-broken 2-way parity split for `7 ≤ n`**:
   - `H1`: odd orders `7 ≤ n` with odd endpoints `a < b`.
   - `H2`: even orders `8 ≤ n` with `Odd a` and `Even b`.
-/

namespace OMA.R_mo_450427_R1

open OMA.S_mo_450427

private lemma odd_iff_even_comm {a b : ℕ} : (Odd a ↔ Even b) ↔ (Odd b ↔ Even a) := by
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

private lemma admissible_symm {n a b : ℕ} : Admissible n a b ↔ Admissible n b a := by
  unfold Admissible
  rw [Finset.pair_comm a b, odd_iff_even_comm]
  tauto

private lemma getElem_congr_idx {xs : List ℕ} {i j : ℕ} (hij : i = j) (hi : i < xs.length) :
    xs[i]'hi = xs[j]'(hij ▸ hi) := by
  subst hij
  rfl

private lemma getElem_zero_of_head {xs : List ℕ} {x : ℕ} (h0 : 0 < xs.length)
    (hh : xs.head? = some x) : xs[0]'h0 = x := by
  cases xs with
  | nil => simp at h0
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact hh

private lemma hasPrimeSumPath_symm {n a b : ℕ} (h : HasPrimeSumPath n a b) :
    HasPrimeSumPath n b a := by
  rcases h with ⟨l, hperm, hhead, hlast, hchain⟩
  refine ⟨l.reverse, (List.reverse_perm l).trans hperm, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]
    exact hlast
  · rw [List.getLast?_reverse]
    exact hhead
  · rw [List.isChain_iff_getElem] at hchain ⊢
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hk : l.length - 1 - (i + 1) + 1 < l.length := by omega
    have hstep := hchain (l.length - 1 - (i + 1)) hk
    have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
    rw [getElem_congr_idx hidx hk, Nat.add_comm] at hstep
    exact hstep

private lemma nodup_range_one (n : ℕ) : (List.range' 1 n).Nodup :=
  ((List.isChain_lt_range' 1 n (by decide : 0 < 1)).pairwise).imp ne_of_lt

private lemma path_list_props {n a b : ℕ} (hn : 2 ≤ n) {l : List ℕ}
    (hperm : l.Perm (List.range' 1 n)) (hhead : l.head? = some a)
    (hlast : l.getLast? = some b) :
    l.length = n ∧ l.Nodup ∧ (∀ x : ℕ, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) ∧
      (∃ h0 : 0 < l.length, l[0]'h0 = a) ∧
      (∃ hn1 : n - 1 < l.length, l[n - 1]'hn1 = b) := by
  have hlen : l.length = n := hperm.length_eq.trans (by simp)
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (nodup_range_one n)
  have hmem : ∀ x : ℕ, x ∈ l ↔ 1 ≤ x ∧ x ≤ n := by
    intro x
    rw [hperm.mem_iff, List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
  have h0 : 0 < l.length := by omega
  have hfirst : l[0]'h0 = a := getElem_zero_of_head h0 hhead
  have hn1 : n - 1 < l.length := by omega
  have hlast_eq : l[n - 1]'hn1 = b := by
    have hrev_len : 0 < l.reverse.length := by simp [hlen]; omega
    have hrev_head : l.reverse.head? = some b := by
      rw [List.head?_reverse]
      exact hlast
    have hrev0 : l.reverse[0]'hrev_len = b := getElem_zero_of_head hrev_len hrev_head
    rw [List.getElem_reverse] at hrev0
    have hidx : l.length - 1 - 0 = n - 1 := by omega
    rw [getElem_congr_idx hidx] at hrev0
    exact hrev0
  exact ⟨hlen, hnodup, hmem, ⟨h0, hfirst⟩, ⟨hn1, hlast_eq⟩⟩

private lemma list_sum_add_eq_length :
    ∀ (xs ys : List ℕ) (hlen : xs.length = ys.length),
      (∀ (i : ℕ) (hi : i < xs.length), xs[i]'hi + ys[i]'(hi.trans_eq hlen) = 1) →
      xs.sum + ys.sum = xs.length
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hsum => by
    simp only [List.length_cons] at hlen ⊢
    have h0 : x + y = 1 := hsum 0 (Nat.zero_lt_succ _)
    have htail : xs.sum + ys.sum = xs.length :=
      list_sum_add_eq_length xs ys (Nat.succ.inj hlen) fun i hi =>
        hsum (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.sum_cons]
    omega

private lemma parity_alternates_of_chain {n a b : ℕ} (hn : 2 ≤ n) {l : List ℕ}
    (hperm : l.Perm (List.range' 1 n)) (hhead : l.head? = some a)
    (hlast : l.getLast? = some b) (hchain : l.IsChain (fun x y => (x + y).Prime)) :
    ∀ (i : ℕ) (hi : i < l.length), (l[i]'hi) % 2 = (a + i) % 2 := by
  obtain ⟨hlen, hnodup, hmem, ⟨_, hfirst⟩, _⟩ := path_list_props hn hperm hhead hlast
  rw [List.isChain_iff_getElem] at hchain
  intro i
  induction i with
  | zero =>
    intro hi
    rw [hfirst, Nat.add_zero]
  | succ i ih =>
    intro hi
    have hi_prev : i < l.length := by omega
    have hprime : (l[i]'hi_prev + l[i + 1]'hi).Prime := hchain i hi
    have hne : l[i]'hi_prev ≠ l[i + 1]'hi := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hli_ge : 1 ≤ l[i]'hi_prev := (hmem _).mp (List.getElem_mem hi_prev) |>.1
    have hli1_ge : 1 ≤ l[i + 1]'hi := (hmem _).mp (List.getElem_mem hi) |>.1
    have hsum_ne_two : l[i]'hi_prev + l[i + 1]'hi ≠ 2 := by omega
    have hsum_odd : (l[i]'hi_prev + l[i + 1]'hi) % 2 = 1 :=
      hprime.eq_two_or_odd.resolve_left hsum_ne_two
    have hprev := ih hi_prev
    omega

private lemma parity_cond_of_hasPrimeSumPath {n a b : ℕ} (hn : 2 ≤ n)
    (hpath : HasPrimeSumPath n a b) :
    (Odd n ∧ Odd a ∧ Odd b) ∨ (Even n ∧ (Odd a ↔ Even b)) := by
  rcases hpath with ⟨l, hperm, hhead, hlast, hchain⟩
  obtain ⟨hlen, _, _, _, ⟨hn1, hlast_eq⟩⟩ := path_list_props hn hperm hhead hlast
  have halt := parity_alternates_of_chain hn hperm hhead hlast hchain
  have hb_par : b % 2 = (a + (n - 1)) % 2 := by
    have h := halt (n - 1) hn1
    rwa [hlast_eq] at h
  rcases Nat.even_or_odd n with hEven_n | hOdd_n
  · right
    refine ⟨hEven_n, ?_⟩
    have hn_mod : n % 2 = 0 := Nat.even_iff.mp hEven_n
    simp only [Nat.odd_iff, Nat.even_iff]
    omega
  · left
    have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hOdd_n
    have ha_odd : a % 2 = 1 := by
      by_contra ha_not
      have ha_even : a % 2 = 0 := by omega
      let xs : List ℕ := l.map (· % 2)
      let ys : List ℕ := (List.range' 1 n).map (· % 2)
      have hxs_len : xs.length = n := by simp [xs, hlen]
      have hys_len : ys.length = n := by simp [ys]
      have hlen_eq : xs.length = ys.length := hxs_len.trans hys_len.symm
      have hsum_eq : xs.sum = ys.sum := (hperm.map (· % 2)).sum_eq
      have hpair : ∀ (i : ℕ) (hi : i < xs.length),
          xs[i]'hi + ys[i]'(hi.trans_eq hlen_eq) = 1 := by
        intro i hi
        have hi_n : i < n := by simpa [hxs_len] using hi
        have hi_l : i < l.length := by omega
        have hxi : xs[i]'hi = (a + i) % 2 := by
          simp only [xs, List.getElem_map]
          exact halt i hi_l
        have hyi : ys[i]'(hi.trans_eq hlen_eq) = (1 + i) % 2 := by
          simp [ys]
        rw [hxi, hyi]
        omega
      have htot := list_sum_add_eq_length xs ys hlen_eq hpair
      rw [← hsum_eq, hxs_len] at htot
      omega
    have hb_odd : b % 2 = 1 := by omega
    exact ⟨hOdd_n, Nat.odd_iff.mpr ha_odd, Nat.odd_iff.mpr hb_odd⟩

private lemma five_neighbor_unique {x : ℕ} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) (hne : x ≠ 5)
    (hp : (5 + x).Prime) : x = 2 := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private lemma not_five_one_three_of_hasPrimeSumPath {n a b : ℕ}
    (hpath : HasPrimeSumPath n a b) :
    ¬ (n = 5 ∧ ({a, b} : Finset ℕ) = {1, 3}) := by
  rintro ⟨rfl, hpair⟩
  have ha_mem : a ∈ ({1, 3} : Finset ℕ) := hpair ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({1, 3} : Finset ℕ) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  rcases hpath with ⟨l, hperm, hhead, hlast, hchain⟩
  obtain ⟨hlen, hnodup, hmem, ⟨h0, hfirst⟩, ⟨hn1, hlast_eq⟩⟩ :=
    path_list_props (by decide : 2 ≤ 5) hperm hhead hlast
  rw [List.isChain_iff_getElem] at hchain
  have h5_in : 5 ∈ l := (hmem 5).mpr ⟨by decide, by decide⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp h5_in
  have hk_ne_0 : k ≠ 0 := by
    intro hk0
    subst hk0
    rw [hfirst] at hk_eq
    omega
  have hk_ne_4 : k ≠ 4 := by
    intro hk4
    subst hk4
    rw [hlast_eq] at hk_eq
    omega
  have hk1_lt : k - 1 + 1 < l.length := by omega
  have hk2_lt : k + 1 < l.length := by omega
  have hk_pred_lt : k - 1 < l.length := by omega
  let u : ℕ := l[k - 1]'hk_pred_lt
  let v : ℕ := l[k + 1]'hk2_lt
  have huv_ne : u ≠ v := by
    intro huv
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp huv
    omega
  have hu_prime : (5 + u).Prime := by
    have hp := hchain (k - 1) hk1_lt
    have hidx : k - 1 + 1 = k := by omega
    simpa only [u, hidx, hk_eq, Nat.add_comm] using hp
  have hv_prime : (5 + v).Prime := by
    have hp := hchain k hk2_lt
    simpa only [v, hk_eq] using hp
  have hu_b := (hmem u).mp (List.getElem_mem hk_pred_lt)
  have hv_b := (hmem v).mp (List.getElem_mem hk2_lt)
  have hu_ne5 : u ≠ 5 := by
    intro hu5
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hu5.trans hk_eq.symm)
    omega
  have hv_ne5 : v ≠ 5 := by
    intro hv5
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hv5.trans hk_eq.symm)
    omega
  have hu2 : u = 2 := five_neighbor_unique hu_b.1 hu_b.2 hu_ne5 hu_prime
  have hv2 : v = 2 := five_neighbor_unique hv_b.1 hv_b.2 hv_ne5 hv_prime
  exact huv_ne (hu2.trans hv2.symm)

private lemma six_neighbor_cases {x : ℕ} (hx1 : 1 ≤ x) (hx6 : x ≤ 6) (hne : x ≠ 6)
    (hp : (6 + x).Prime) : x = 1 ∨ x = 5 := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr rfl

private lemma four_neighbor_cases_six {x : ℕ} (hx1 : 1 ≤ x) (hx6 : x ≤ 6) (hne : x ≠ 4)
    (hp : (4 + x).Prime) : x = 1 ∨ x = 3 := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6) with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by decide)
  · exact Or.inr rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private lemma not_six_one_two_of_hasPrimeSumPath {n a b : ℕ}
    (hpath : HasPrimeSumPath n a b) :
    ¬ (n = 6 ∧ ({a, b} : Finset ℕ) = {1, 2}) := by
  rintro ⟨rfl, hpair⟩
  have ha_mem : a ∈ ({1, 2} : Finset ℕ) := hpair ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({1, 2} : Finset ℕ) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have h1_mem : 1 ∈ ({a, b} : Finset ℕ) := hpair.symm ▸ Finset.mem_insert_self 1 {2}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem h1_mem
  rcases hpath with ⟨l, hperm, hhead, hlast, hchain⟩
  obtain ⟨hlen, hnodup, hmem, ⟨h0, hfirst⟩, ⟨hn1, hlast_eq⟩⟩ :=
    path_list_props (by decide : 2 ≤ 6) hperm hhead hlast
  rw [List.isChain_iff_getElem] at hchain
  obtain ⟨k₆, hk₆_lt, hk₆_eq⟩ := List.mem_iff_getElem.mp ((hmem 6).mpr ⟨by decide, by decide⟩)
  obtain ⟨k₄, hk₄_lt, hk₄_eq⟩ := List.mem_iff_getElem.mp ((hmem 4).mpr ⟨by decide, by decide⟩)
  have hk₆_ne0 : k₆ ≠ 0 := by intro h; subst h; rw [hfirst] at hk₆_eq; omega
  have hk₆_ne5 : k₆ ≠ 5 := by intro h; subst h; rw [hlast_eq] at hk₆_eq; omega
  have hk₄_ne0 : k₄ ≠ 0 := by intro h; subst h; rw [hfirst] at hk₄_eq; omega
  have hk₄_ne5 : k₄ ≠ 5 := by intro h; subst h; rw [hlast_eq] at hk₄_eq; omega
  have hk₆_adj1 : l[k₆ - 1]'(by omega) = 1 ∨ l[k₆ + 1]'(by omega) = 1 := by
    let u := l[k₆ - 1]'(by omega)
    let v := l[k₆ + 1]'(by omega)
    have huv : u ≠ v := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h
      omega
    have hu_b := (hmem u).mp (List.getElem_mem (by omega))
    have hv_b := (hmem v).mp (List.getElem_mem (by omega))
    have hu_ne : u ≠ 6 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₆_eq.symm)
      omega
    have hv_ne : v ≠ 6 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₆_eq.symm)
      omega
    have hu_p : (6 + u).Prime := by
      have hp := hchain (k₆ - 1) (by omega)
      have hidx : k₆ - 1 + 1 = k₆ := by omega
      simpa only [u, hidx, hk₆_eq, Nat.add_comm] using hp
    have hv_p : (6 + v).Prime := by
      have hp := hchain k₆ (by omega)
      simpa only [v, hk₆_eq] using hp
    have hu_c := six_neighbor_cases hu_b.1 hu_b.2 hu_ne hu_p
    have hv_c := six_neighbor_cases hv_b.1 hv_b.2 hv_ne hv_p
    change u = 1 ∨ v = 1
    omega
  have hk₄_adj1 : l[k₄ - 1]'(by omega) = 1 ∨ l[k₄ + 1]'(by omega) = 1 := by
    let u := l[k₄ - 1]'(by omega)
    let v := l[k₄ + 1]'(by omega)
    have huv : u ≠ v := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h
      omega
    have hu_b := (hmem u).mp (List.getElem_mem (by omega))
    have hv_b := (hmem v).mp (List.getElem_mem (by omega))
    have hu_ne : u ≠ 4 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₄_eq.symm)
      omega
    have hv_ne : v ≠ 4 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₄_eq.symm)
      omega
    have hu_p : (4 + u).Prime := by
      have hp := hchain (k₄ - 1) (by omega)
      have hidx : k₄ - 1 + 1 = k₄ := by omega
      simpa only [u, hidx, hk₄_eq, Nat.add_comm] using hp
    have hv_p : (4 + v).Prime := by
      have hp := hchain k₄ (by omega)
      simpa only [v, hk₄_eq] using hp
    have hu_c := four_neighbor_cases_six hu_b.1 hu_b.2 hu_ne hu_p
    have hv_c := four_neighbor_cases_six hv_b.1 hv_b.2 hv_ne hv_p
    change u = 1 ∨ v = 1
    omega
  have hk₆_ne_k₄ : k₆ ≠ k₄ := fun h => by
    subst h
    omega
  rcases h1_mem with h1a | h1b
  · have hl0 : l[0]'h0 = 1 := hfirst.trans h1a.symm
    have hk₆_eq1 : k₆ = 1 := by
      rcases hk₆_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
    have hk₄_eq1 : k₄ = 1 := by
      rcases hk₄_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
    exact hk₆_ne_k₄ (hk₆_eq1.trans hk₄_eq1.symm)
  · have hl5 : l[5]'hn1 = 1 := hlast_eq.trans h1b.symm
    have hk₆_eq4 : k₆ = 4 := by
      rcases hk₆_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
    have hk₄_eq4 : k₄ = 4 := by
      rcases hk₄_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
    exact hk₆_ne_k₄ (hk₆_eq4.trans hk₄_eq4.symm)

private lemma admissible_of_hasPrimeSumPath {n a b : ℕ} (hn : 2 ≤ n)
    (hpath : HasPrimeSumPath n a b) : Admissible n a b :=
  ⟨parity_cond_of_hasPrimeSumPath hn hpath,
    not_five_one_three_of_hasPrimeSumPath hpath,
    not_six_one_two_of_hasPrimeSumPath hpath⟩

private lemma hasPrimeSumPath_of_admissible_lt_le_six {n a b : ℕ}
    (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hab : a < b) (hAdm : Admissible n a b) :
    HasPrimeSumPath n a b := by
  have ha_b := Finset.mem_Icc.mp ha
  have hb_b := Finset.mem_Icc.mp hb
  rcases hAdm with ⟨hpar, hnot5, hnot6⟩
  simp only [Nat.odd_iff, Nat.even_iff] at hpar
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl | rfl
  · have hab_eq : a = 1 ∧ b = 2 := by omega
    rcases hab_eq with ⟨rfl, rfl⟩
    exact ⟨[1, 2], by decide⟩
  · have hab_eq : a = 1 ∧ b = 3 := by omega
    rcases hab_eq with ⟨rfl, rfl⟩
    exact ⟨[1, 2, 3], by decide⟩
  · rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨
        (a = 3 ∧ b = 4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[1, 4, 3, 2], by decide⟩
    · exact ⟨[1, 2, 3, 4], by decide⟩
    · exact ⟨[2, 1, 4, 3], by decide⟩
    · exact ⟨[3, 2, 1, 4], by decide⟩
  · rcases (by omega : (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 5) ∨ (a = 3 ∧ b = 5)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hnot5
    · exact ⟨[1, 4, 3, 2, 5], by decide⟩
    · exact ⟨[3, 4, 1, 2, 5], by decide⟩
  · rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 6) ∨
        (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 6) ∨
        (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hnot6
    · exact ⟨[1, 6, 5, 2, 3, 4], by decide⟩
    · exact ⟨[1, 4, 3, 2, 5, 6], by decide⟩
    · exact ⟨[2, 5, 6, 1, 4, 3], by decide⟩
    · exact ⟨[2, 3, 4, 1, 6, 5], by decide⟩
    · exact ⟨[3, 2, 5, 6, 1, 4], by decide⟩
    · exact ⟨[3, 4, 1, 2, 5, 6], by decide⟩
    · exact ⟨[4, 3, 2, 1, 6, 5], by decide⟩
    · exact ⟨[5, 2, 3, 4, 1, 6], by decide⟩

private lemma iff_of_le_six {n a b : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hab : a ≠ b) :
    HasPrimeSumPath n a b ↔ Admissible n a b := by
  refine ⟨admissible_of_hasPrimeSumPath hn2, fun hAdm => ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hasPrimeSumPath_of_admissible_lt_le_six hn2 hn6 ha hb hlt hAdm
  · exact hasPrimeSumPath_symm
      (hasPrimeSumPath_of_admissible_lt_le_six hn2 hn6 hb ha hgt (admissible_symm.mp hAdm))

/-- Sufficiency of the prime-sum Hamiltonian path conditions for odd orders `7 ≤ n` on
canonical ordered odd endpoint pairs `a < b`. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 7 ≤ n → Odd n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → Odd a → Odd b → HasPrimeSumPath n a b

/-- Sufficiency of the prime-sum Hamiltonian path conditions for even orders `8 ≤ n` on
canonical opposite-parity endpoint pairs (`Odd a`, `Even b`). -/
def H2 : Prop :=
  ∀ n a b : ℕ, 8 ≤ n → Even n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    Odd a → Even b → HasPrimeSumPath n a b

theorem main : H1 → H2 → type_of% @OMA.S_mo_450427.main := by
  intro h1 h2 n a b hn ha hb hab
  by_cases hn6 : n ≤ 6
  · exact iff_of_le_six hn hn6 ha hb hab
  · have hn7 : 7 ≤ n := by omega
    refine ⟨admissible_of_hasPrimeSumPath hn, fun hAdm => ?_⟩
    rcases hAdm.1 with ⟨hOdd_n, hOdd_a, hOdd_b⟩ | ⟨hEven_n, hpar_ab⟩
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact h1 n a b hn7 hOdd_n ha hb hlt hOdd_a hOdd_b
      · exact hasPrimeSumPath_symm (h1 n b a hn7 hOdd_n hb ha hgt hOdd_b hOdd_a)
    · have hn_ne7 : n ≠ 7 := by
        intro h7
        subst h7
        exact absurd (Nat.even_iff.mp hEven_n) (by decide)
      have hn8 : 8 ≤ n := by omega
      rcases Nat.even_or_odd a with hEven_a | hOdd_a
      · have hOdd_b : Odd b := by
          have ha_mod : a % 2 = 0 := Nat.even_iff.mp hEven_a
          simp only [Nat.odd_iff, Nat.even_iff] at hpar_ab
          exact Nat.odd_iff.mpr (by omega)
        exact hasPrimeSumPath_symm (h2 n b a hn8 hEven_n hb ha hOdd_b hEven_a)
      · have hEven_b : Even b := hpar_ab.mp hOdd_a
        exact h2 n a b hn8 hEven_n ha hb hOdd_a hEven_b

end OMA.R_mo_450427_R1
