import OMAStatements.S_oeis_a382054
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

-- Reduction oeis-a382054.R1 of A382054: strict subpandigital oblong numbers in base n
-- Credit: @Dick393
-- Proves all finite admissible bases 4 < n <= 37 (advancing H1, H2 to r >= 10 and H3 to r >= 9),
-- the mod-4 == 3 impossibility, exact square-discriminant ofDigits equivalence,
-- relaxed (n-2)-digit distinctness recovery, Archimedean root bounds and reversible
-- half-prefix root-window width < n/2, universal odd-base arbitrary-denominator rational quotient obstructions (odd D(1) and 2u D(1)),
-- pronic negative-root involution and amplitude-1 alternating +-1 degree-collapse dichotomy,
-- universal k=16 full-span mod-32 progression obstruction, and exact congruence/degree
-- properties of the 2-missing-digit b=8r+6 near-solution and Dual-Radix Step-1 quadratic family.

namespace OMA.R_oeis_a382054_R1

def H1 : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    ∃ L : List ℕ,
      L.Perm (List.range (4 * r - 1)) ∧
      L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits (4 * r) L + 1)

def H2 : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    ∃ L : List ℕ,
      L.Perm (List.range (4 * r)) ∧
      L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits (4 * r + 1) L + 1)

def H3 : Prop :=
  ∀ r : ℕ, 9 ≤ r →
    ∃ L : List ℕ,
      L.Perm (List.range (4 * r + 1)) ∧
      L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits (4 * r + 2) L + 1)

lemma two_mul_sum_range : ∀ k : ℕ, 2 * (List.range k).sum = k * (k - 1)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.sum_append, List.sum_singleton, Nat.mul_add, two_mul_sum_range k]
    cases k with
    | zero => rfl
    | succ m => simp; ring

lemma mul_succ_mod_two (m : ℕ) : (m * (m + 1)) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [Nat.mul_mod, h, Nat.zero_mul]
  · have h1 : (m + 1) % 2 = 0 := by omega
    rw [Nat.mul_mod, h1, Nat.mul_zero]

lemma digit_sum_mod_pred {n m : ℕ} (hn : 2 ≤ n)
    (hperm : (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1))) :
    m * (m + 1) ≡ (List.range (n - 1)).sum [MOD (n - 1)] := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [Nat.ModEq, Nat.mod_one, Nat.mod_one]
  · have hmod : n % (n - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub]
      exact Nat.mod_eq_of_lt (by omega)
    have hcong : m * (m + 1) ≡ (Nat.digits n (m * (m + 1))).sum [MOD (n - 1)] :=
      Nat.modEq_digits_sum (n - 1) n hmod (m * (m + 1))
    rwa [hperm.sum_eq] at hcong

lemma no_subpandigital_of_mod_four_eq_three {n m : ℕ} (hmod : n % 4 = 3) :
    ¬ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  intro hperm
  have hn2 : n % 2 = 1 := by omega
  have hcong : m * (m + 1) ≡ (Nat.digits n (m * (m + 1))).sum [MOD 2] :=
    Nat.modEq_digits_sum 2 n hn2 (m * (m + 1))
  have hsum_eq : (Nat.digits n (m * (m + 1))).sum = (List.range (n - 1)).sum :=
    hperm.sum_eq
  have h2sum := two_mul_sum_range (n - 1)
  have hodd : (List.range (n - 1)).sum % 2 = 1 := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    subst hq
    have h1 : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    have h2 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [h1, h2] at h2sum
    have hmul : (4 * q + 2) * (4 * q + 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by ring
    have hval : (List.range (4 * q + 2)).sum = (2 * q + 1) * (4 * q + 1) := by omega
    have hq1 : (2 * q + 1) % 2 = 1 := by omega
    have hq2 : (4 * q + 1) % 2 = 1 := by omega
    rw [h1, hval, Nat.mul_mod, hq1, hq2]
  have heven := mul_succ_mod_two m
  rw [Nat.ModEq, hsum_eq, heven, hodd] at hcong
  omega

lemma subpandigital_of_ofDigits {n m : ℕ} {L : List ℕ}
    (hn : 2 ≤ n) (hperm : L.Perm (List.range (n - 1)))
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (heq : Nat.ofDigits n L = m * (m + 1)) :
    (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  have hlt : ∀ d ∈ L, d < n := by
    intro d hd
    have hmem : d ∈ List.range (n - 1) := hperm.subset hd
    rw [List.mem_range] at hmem
    omega
  rw [← heq, Nat.digits_ofDigits n hn L hlt hlast]
  exact hperm

lemma getLast_ne_zero_of_getLast?_ne_some_zero :
    ∀ {L : List ℕ}, L.getLast? ≠ some 0 → ∀ h : L ≠ [], L.getLast h ≠ 0
  | [], _, h => False.elim (h rfl)
  | [a], h0, _ => by
    simp at h0 ⊢
    exact h0
  | a :: b :: tl, h0, _ => by
    have htl : b :: tl ≠ [] := List.cons_ne_nil b tl
    change (b :: tl).getLast htl ≠ 0
    apply getLast_ne_zero_of_getLast?_ne_some_zero _ htl
    simpa using h0

lemma digits_getLast?_ne_some_zero {b : ℕ} (hb : 1 < b) :
    ∀ {x : ℕ}, x ≠ 0 → (Nat.digits b x).getLast? ≠ some 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    rw [Nat.digits_eq_cons_digits_div hb hx]
    by_cases hdiv : x / b = 0
    · have hnil : Nat.digits b (x / b) = [] := Nat.digits_eq_nil_iff_eq_zero.mpr hdiv
      rw [hnil]
      have hdm := Nat.mod_add_div x b
      rw [hdiv, Nat.mul_zero, Nat.add_zero] at hdm
      have hmod : x % b ≠ 0 := by omega
      simpa using hmod
    · have hne : Nat.digits b (x / b) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hdiv
      have ih_step := ih (x / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) hb) hdiv
      cases hcs : Nat.digits b (x / b) with
      | nil => exact False.elim (hne hcs)
      | cons c cs =>
        rw [hcs] at ih_step
        exact ih_step

lemma ofDigits_pos_of_mem_pos {n : ℕ} (hn : 0 < n) :
    ∀ {L : List ℕ} {d : ℕ}, d ∈ L → 0 < d → 0 < Nat.ofDigits n L
  | [], _, hd, _ => by simp at hd
  | a :: tl, d, hd, hpos => by
    rw [Nat.ofDigits_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · omega
    · have ih := ofDigits_pos_of_mem_pos hn hmem hpos
      have hmul : 0 < n * Nat.ofDigits n tl := Nat.mul_pos hn ih
      omega

lemma witness_of_square_ofDigits {n : ℕ} (hn : 4 < n) {L : List ℕ}
    (hperm : L.Perm (List.range (n - 1))) (hlast : L.getLast? ≠ some 0)
    (hsq : IsSquare (4 * Nat.ofDigits n L + 1)) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  rcases hsq with ⟨s, hs⟩
  have hs_odd : s % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · have hsq_mod : (s * s) % 2 = 0 := by rw [Nat.mul_mod, h0]
      omega
    · exact h1
  let m : ℕ := s / 2
  have hs_eq : s = 2 * m + 1 := by omega
  rw [hs_eq] at hs
  have hmul : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by ring
  have heq : Nat.ofDigits n L = m * (m + 1) := by omega
  have h1mem : 1 ∈ L := hperm.mem_iff.mpr (by rw [List.mem_range]; omega)
  have hpos_val : 0 < Nat.ofDigits n L := ofDigits_pos_of_mem_pos (by omega) h1mem (by omega)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · rw [hm0] at heq
      omega
    · exact hmp
  exact ⟨m, hm_pos, subpandigital_of_ofDigits (by omega) hperm
    (getLast_ne_zero_of_getLast?_ne_some_zero hlast) heq⟩

lemma subpandigital_iff_square_ofDigits {n : ℕ} (hn : 4 < n) :
    (∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1))) ↔
    (∃ L : List ℕ, L.Perm (List.range (n - 1)) ∧ L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits n L + 1)) := by
  constructor
  · rintro ⟨m, hm, hperm⟩
    refine ⟨Nat.digits n (m * (m + 1)), hperm, ?_, ⟨2 * m + 1, ?_⟩⟩
    · have hne : m * (m + 1) ≠ 0 := by positivity
      exact digits_getLast?_ne_some_zero (by omega) hne
    · rw [Nat.ofDigits_digits n (m * (m + 1))]
      ring
  · rintro ⟨L, hperm, hlast, hsq⟩
    exact witness_of_square_ofDigits hn hperm hlast hsq

lemma perm_range_of_nodup_erase {k x : ℕ} {A B : List ℕ}
    (hlen : (A ++ B).length + 1 = k)
    (hnodup : (A ++ B).Nodup)
    (hlt : ∀ d ∈ A ++ B, d < k)
    (hx : x < k)
    (hsum : (A ++ x :: B).sum % k = (List.range k).sum % k) :
    (A ++ x :: B).Perm (List.range k) := by
  have hsub : (A ++ B).toFinset ⊆ Finset.range k := by
    intro d hd
    rw [List.mem_toFinset] at hd
    rw [Finset.mem_range]
    exact hlt d hd
  have hcard : (A ++ B).toFinset.card = k - 1 := by
    rw [List.toFinset_card_of_nodup hnodup]
    omega
  have hsdiff : (Finset.range k \ (A ++ B).toFinset).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]
    omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hy_mem : y ∈ Finset.range k \ (A ++ B).toFinset := by
    rw [hy_eq]
    exact Finset.mem_singleton_self y
  rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hy_mem
  have hy_lt : y < k := hy_mem.1
  have hy_not_mem : y ∉ A ++ B := hy_mem.2
  have hnodup_y : (y :: (A ++ B)).Nodup := List.nodup_cons.mpr ⟨hy_not_mem, hnodup⟩
  have hfin_eq : (y :: (A ++ B)).toFinset = (List.range k).toFinset := by
    ext d
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_range]
    constructor
    · rintro (rfl | hd)
      · exact hy_lt
      · exact hlt d hd
    · intro hdk
      by_cases hd : d ∈ A ++ B
      · exact Or.inr hd
      · have hds : d ∈ Finset.range k \ (A ++ B).toFinset := by
          rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
          exact ⟨hdk, hd⟩
        rw [hy_eq, Finset.mem_singleton] at hds
        exact Or.inl hds
  have hperm_y : (y :: (A ++ B)).Perm (List.range k) :=
    List.perm_of_nodup_nodup_toFinset_eq hnodup_y List.nodup_range hfin_eq
  have hsum_y : (y :: (A ++ B)).sum = (List.range k).sum := hperm_y.sum_eq
  have hsum_x_eq : (A ++ x :: B).sum = x + (A.sum + B.sum) := by
    simp [List.sum_append, List.sum_cons, Nat.add_left_comm]
  have hsum_y_eq : (y :: (A ++ B)).sum = y + (A.sum + B.sum) := by
    simp [List.sum_append, List.sum_cons]
  rw [← hsum_y, hsum_x_eq, hsum_y_eq] at hsum
  have hmod_xy : x ≡ y [MOD k] := Nat.ModEq.add_right_cancel' (A.sum + B.sum) hsum
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy_lt] at hmod_xy
  subst hmod_xy
  exact List.perm_middle.trans hperm_y

lemma exists_perm_append_of_nodup_subset :
    ∀ {R L : List ℕ}, R.Nodup → (∀ d ∈ R, d ∈ L) → ∃ T : List ℕ, L.Perm (R ++ T)
  | [], L, _, _ => ⟨L, by simp⟩
  | a :: R, L, hnodup, hsub => by
    have ha_mem : a ∈ L := hsub a List.mem_cons_self
    have hperm_a : L.Perm (a :: L.erase a) := List.perm_cons_erase ha_mem
    obtain ⟨ha_not, hR_nodup⟩ := List.nodup_cons.mp hnodup
    have hsub_erase : ∀ d ∈ R, d ∈ L.erase a := by
      intro d hd
      have hda : d ≠ a := fun h => ha_not (h ▸ hd)
      exact (List.mem_erase_of_ne hda).mpr (hsub d (List.mem_cons_of_mem a hd))
    obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset hR_nodup hsub_erase
    exact ⟨T, hperm_a.trans (List.Perm.cons a hT)⟩

theorem quantization_gap_no_one_miss {k x : ℕ} {L : List ℕ}
    (hk : 2 ≤ k)
    (hlen : L.length = k)
    (hle : ∀ d ∈ L, d ≤ k)
    (hzero : 0 ∈ L)
    (hx : x < k)
    (hcover : ∀ d < k, d ≠ x → d ∈ L)
    (hsum : L.sum % k = (List.range k).sum % k) :
    L.Perm (List.range k) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hall : ∀ d ∈ List.range k, d ∈ L := by
      intro d hd
      rw [List.mem_range] at hd
      by_cases hd0 : d = 0
      · exact hd0 ▸ hzero
      · exact hcover d hd hd0
    obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset List.nodup_range hall
    have hT_len : T.length = 0 := by
      have hl := hT.length_eq
      rw [hlen, List.length_append, List.length_range] at hl
      omega
    have hT_nil : T = [] := List.eq_nil_of_length_eq_zero hT_len
    rw [hT_nil, List.append_nil] at hT
    exact hT
  · set R := (List.range k).erase x
    have hx_mem : x ∈ List.range k := List.mem_range.mpr hx
    have hR_perm : (List.range k).Perm (x :: R) := List.perm_cons_erase hx_mem
    have hxR_nodup : (x :: R).Nodup := hR_perm.nodup_iff.mp List.nodup_range
    have hR_nodup : R.Nodup := (List.nodup_cons.mp hxR_nodup).2
    have hx_not_R : x ∉ R := (List.nodup_cons.mp hxR_nodup).1
    have hR_sub : ∀ d ∈ R, d ∈ L := by
      intro d hd
      have hne : d ≠ x := fun hdx => hx_not_R (hdx ▸ hd)
      have hd_range : d ∈ List.range k := hR_perm.symm.subset (List.mem_cons_of_mem x hd)
      exact hcover d (List.mem_range.mp hd_range) hne
    obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset hR_nodup hR_sub
    have hR_len : R.length = k - 1 := by
      have hl := hR_perm.length_eq
      rw [List.length_range, List.length_cons] at hl
      omega
    have hT_len : T.length = 1 := by
      have hl := hT.length_eq
      rw [hlen, List.length_append, hR_len] at hl
      omega
    obtain ⟨y, rfl⟩ : ∃ y, T = [y] := by
      cases T with
      | nil => simp at hT_len
      | cons y tl =>
        simp at hT_len
        exact ⟨y, by rw [hT_len]⟩
    have hy_mem_L : y ∈ L := hT.symm.subset (List.mem_append_right R List.mem_cons_self)
    have hy_le : y ≤ k := hle y hy_mem_L
    have hL_sum : L.sum = y + R.sum := by
      rw [hT.sum_eq, List.sum_append, List.sum_singleton, Nat.add_comm]
    have hrange_sum : (List.range k).sum = x + R.sum := by
      rw [hR_perm.sum_eq, List.sum_cons]
    rw [hL_sum, hrange_sum] at hsum
    have hmod_yx : y ≡ x [MOD k] := Nat.ModEq.add_right_cancel' R.sum hsum
    have hy_eq_x : y = x := by
      rcases eq_or_lt_of_le hy_le with rfl | hy_lt
      · rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt hx] at hmod_yx
        omega
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx] at hmod_yx
        exact hmod_yx
    subst hy_eq_x
    have hmid : (R ++ y :: []).Perm (y :: (R ++ [])) := List.perm_middle
    rw [List.append_nil] at hmid
    exact hT.trans (hmid.trans hR_perm.symm)

-- Suite A: Archimedean product/root bounds and reversible half-prefix root-window theorem

lemma ofDigits_ge_pow_pred {b : ℕ} (hb : 0 < b) :
    ∀ {L : List ℕ}, L ≠ [] → L.getLast? ≠ some 0 → b ^ (L.length - 1) ≤ Nat.ofDigits b L
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, h0 => by
    simp at h0 ⊢
    omega
  | a :: c :: tl, _, h0 => by
    have htl_ne : c :: tl ≠ [] := List.cons_ne_nil c tl
    have hlast_tl : (c :: tl).getLast? ≠ some 0 := by simpa using h0
    have ih := ofDigits_ge_pow_pred hb htl_ne hlast_tl
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [Nat.ofDigits_cons, pow_succ']
    have hmul : b * b ^ tl.length ≤ b * Nat.ofDigits b (c :: tl) := Nat.mul_le_mul_left b ih
    omega

theorem subpandigital_product_bounds {n m : ℕ} (hn : 4 < n)
    (hperm : (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1))) :
    n ^ (n - 2) ≤ m * (m + 1) ∧ m * (m + 1) < n ^ (n - 1) := by
  have hlen : (Nat.digits n (m * (m + 1))).length = n - 1 := by
    rw [hperm.length_eq, List.length_range]
  have hne_zero : m * (m + 1) ≠ 0 := by
    intro hz
    rw [hz, Nat.digits_zero, List.length_nil] at hlen
    omega
  constructor
  · have hlist_ne : Nat.digits n (m * (m + 1)) ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr hne_zero
    have hlast := digits_getLast?_ne_some_zero (b := n) (by omega) hne_zero
    have hge := ofDigits_ge_pow_pred (b := n) (by omega) hlist_ne hlast
    rw [Nat.ofDigits_digits, hlen, show n - 1 - 1 = n - 2 by omega] at hge
    exact hge
  · have hlt := Nat.lt_base_pow_length_digits (b := n) (m := m * (m + 1)) (by omega)
    rwa [hlen] at hlt

theorem even_base_root_bounds {h m : ℕ} (hh : 3 ≤ h)
    (hperm : (Nat.digits (2 * h) (m * (m + 1))).Perm (List.range (2 * h - 1))) :
    (2 * h) ^ (h - 1) ≤ m ∧ m < (2 * h) ^ h := by
  obtain ⟨hlo, hhi⟩ := subpandigital_product_bounds (n := 2 * h) (by omega) hperm
  have he1 : 2 * h - 2 = (h - 1) + (h - 1) := by omega
  rw [he1, pow_add] at hlo
  constructor
  · by_contra hnot
    have hm1 : m + 1 ≤ (2 * h) ^ (h - 1) := by omega
    have h1 : m * (m + 1) ≤ m * (2 * h) ^ (h - 1) := Nat.mul_le_mul_left m hm1
    have h2 : m * (2 * h) ^ (h - 1) < (2 * h) ^ (h - 1) * (2 * h) ^ (h - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    omega
  · by_contra hnot
    have hge : (2 * h) ^ h ≤ m := by omega
    have hpow_le : (2 * h) ^ (2 * h - 1) ≤ (2 * h) ^ h * (2 * h) ^ h := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (2 * h) ^ h * (2 * h) ^ h ≤ m * (m + 1) :=
      Nat.mul_le_mul hge (by omega)
    omega

theorem half_prefix_root_window {h p m₁ m₂ : ℕ} (hh : 2 ≤ h)
    (hp : (2 * h) ^ (h - 2) ≤ p)
    (h1_lo : p * (2 * h) ^ h ≤ m₁ * (m₁ + 1))
    (h2_hi : m₂ * (m₂ + 1) < (p + 1) * (2 * h) ^ h)
    (hle : m₁ ≤ m₂) :
    m₂ - m₁ < h := by
  have h_p_lo : (2 * h) ^ (h - 1) * (2 * h) ^ (h - 1) ≤ p * (2 * h) ^ h := by
    have hpow : (2 * h) ^ (h - 1) * (2 * h) ^ (h - 1) = (2 * h) ^ (h - 2) * (2 * h) ^ h := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow]
    exact Nat.mul_le_mul_right _ hp
  have hm1_bound : (2 * h) ^ (h - 1) ≤ m₁ + 1 := by
    by_contra hnot
    have hm1_lt : m₁ + 1 < (2 * h) ^ (h - 1) := by omega
    have h1 : m₁ * (m₁ + 1) ≤ m₁ * (2 * h) ^ (h - 1) := Nat.mul_le_mul_left m₁ (by omega)
    have h2 : m₁ * (2 * h) ^ (h - 1) < (2 * h) ^ (h - 1) * (2 * h) ^ (h - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    omega
  by_contra hnot
  have hm2_ge : m₁ + h ≤ m₂ := by omega
  have hbh : 2 * h * (2 * h) ^ (h - 1) = (2 * h) ^ h := by
    calc
      2 * h * (2 * h) ^ (h - 1) = (2 * h) ^ ((h - 1) + 1) := (pow_succ' (2 * h) (h - 1)).symm
      _ = (2 * h) ^ h := by congr 1; omega
  have hmono : (m₁ + h) * (m₁ + h + 1) ≤ m₂ * (m₂ + 1) :=
    Nat.mul_le_mul hm2_ge (by omega)
  have hexp : m₁ * (m₁ + 1) + 2 * h * (m₁ + 1) ≤ (m₁ + h) * (m₁ + h + 1) := by
    have hring : (m₁ + h) * (m₁ + h + 1) = m₁ * (m₁ + 1) + 2 * h * m₁ + h * h + h := by ring
    have h2 : 2 * h * (m₁ + 1) = 2 * h * m₁ + 2 * h := by ring
    have hh2 : 2 * h ≤ h * h + h := by nlinarith
    omega
  have hstep : 2 * h * (2 * h) ^ (h - 1) ≤ 2 * h * (m₁ + 1) :=
    Nat.mul_le_mul_left (2 * h) hm1_bound
  have hp1_eq : (p + 1) * (2 * h) ^ h = p * (2 * h) ^ h + (2 * h) ^ h := by ring
  omega

lemma hensel_root_le_eq_of_dvd {b k m₁ m₂ : ℕ}
    (hm_le : m₂ ≤ m₁) (hm₁ : m₁ < b ^ k)
    (hdvd₁ : b ∣ m₁) (hdvd₂ : b ∣ m₂)
    (hcong : m₁ * (m₁ + 1) ≡ m₂ * (m₂ + 1) [MOD (b ^ k)]) :
    m₁ = m₂ := by
  set d : ℕ := m₁ - m₂
  have hm₁_eq : m₁ = m₂ + d := by omega
  have hprod_diff : m₁ * (m₁ + 1) = m₂ * (m₂ + 1) + d * (m₁ + m₂ + 1) := by
    rw [hm₁_eq]; ring
  have hzero_cong : m₂ * (m₂ + 1) + d * (m₁ + m₂ + 1) ≡ m₂ * (m₂ + 1) + 0 [MOD (b ^ k)] := by
    rw [← hprod_diff, Nat.add_zero]
    exact hcong
  have hmul_mod : d * (m₁ + m₂ + 1) ≡ 0 [MOD (b ^ k)] :=
    Nat.ModEq.add_left_cancel' (m₂ * (m₂ + 1)) hzero_cong
  rw [Nat.ModEq, Nat.zero_mod] at hmul_mod
  have hdvd_prod : b ^ k ∣ d * (m₁ + m₂ + 1) := Nat.dvd_of_mod_eq_zero hmul_mod
  obtain ⟨q₁, rfl⟩ := hdvd₁
  obtain ⟨q₂, rfl⟩ := hdvd₂
  have hcop_b : Nat.Coprime b (b * q₁ + b * q₂ + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g : ℕ := Nat.gcd b (b * q₁ + b * q₂ + 1)
    have hgb : g ∣ b := Nat.gcd_dvd_left _ _
    have hgs : g ∣ b * q₁ + b * q₂ + 1 := Nat.gcd_dvd_right _ _
    obtain ⟨c, hc⟩ := hgb
    obtain ⟨u, hu⟩ := hgs
    have h1 : g * (u - c * (q₁ + q₂)) = 1 := by
      rw [Nat.mul_sub_left_distrib]
      have hmul_c : g * (c * (q₁ + q₂)) = b * q₁ + b * q₂ := by
        nth_rw 1 [hc]; nth_rw 1 [hc]; ring
      omega
    exact Nat.eq_one_of_dvd_one ⟨u - c * (q₁ + q₂), h1.symm⟩
  have hcop : Nat.Coprime (b ^ k) (b * q₁ + b * q₂ + 1) := hcop_b.pow_left k
  rw [mul_comm] at hdvd_prod
  have hdvd_d : b ^ k ∣ d := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hd_lt : d < b ^ k := by omega
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_d hd_lt
  omega

theorem hensel_root_uniqueness_of_dvd {b k m₁ m₂ : ℕ}
    (hm₁ : m₁ < b ^ k) (hm₂ : m₂ < b ^ k)
    (hdvd₁ : b ∣ m₁) (hdvd₂ : b ∣ m₂)
    (hcong : m₁ * (m₁ + 1) ≡ m₂ * (m₂ + 1) [MOD (b ^ k)]) :
    m₁ = m₂ := by
  rcases le_total m₂ m₁ with hle | hle
  · exact hensel_root_le_eq_of_dvd hle hm₁ hdvd₁ hdvd₂ hcong
  · exact (hensel_root_le_eq_of_dvd hle hm₂ hdvd₂ hdvd₁ hcong.symm).symm

-- Suite B: Universal odd-base (b + 1)-quotient parity obstruction theorem

lemma neg_one_pow_eq_or : ∀ d : ℕ, (-1 : ℤ) ^ d = 1 ∨ (-1 : ℤ) ^ d = -1
  | 0 => Or.inl rfl
  | d + 1 => by
    rcases neg_one_pow_eq_or d with h1 | hm1
    · right; rw [pow_succ, h1]; ring
    · left; rw [pow_succ, hm1]; ring

lemma odd_base_pow_mod_eight_mul (k : ℕ) :
    ∀ e : ℕ, (8 * (k : ℤ)) ∣ ((4 * (k : ℤ) + 1) ^ e - 1 - 2 * (k : ℤ) * (1 - (-1 : ℤ) ^ e))
  | 0 => ⟨0, by simp⟩
  | d + 1 => by
    obtain ⟨q, hq⟩ := odd_base_pow_mod_eight_mul k d
    rcases neg_one_pow_eq_or d with h1 | hm1
    · refine ⟨(4 * (k : ℤ) + 1) * q, ?_⟩
      have h1_next : (-1 : ℤ) ^ (d + 1) = -1 := by rw [pow_succ, h1]; ring
      rw [h1] at hq
      rw [pow_succ, h1_next]
      linear_combination (4 * (k : ℤ) + 1) * hq
    · refine ⟨(4 * (k : ℤ) + 1) * q + 2 * (k : ℤ) + 1, ?_⟩
      have hm1_next : (-1 : ℤ) ^ (d + 1) = 1 := by rw [pow_succ, hm1]; ring
      rw [hm1] at hq
      rw [pow_succ, hm1_next]
      linear_combination (4 * (k : ℤ) + 1) * hq

lemma odd_base_sum_mod_eight_mul (k : ℕ) :
    ∀ terms : List (ℤ × ℕ),
      (8 * (k : ℤ)) ∣
        ((terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum -
          (terms.map (fun p => p.1)).sum -
          2 * (k : ℤ) * ((terms.map (fun p => p.1)).sum -
            (terms.map (fun p => p.1 * (-1 : ℤ) ^ p.2)).sum))
  | [] => ⟨0, by simp⟩
  | hd :: tl => by
    obtain ⟨q1, hq1⟩ := odd_base_pow_mod_eight_mul k hd.2
    obtain ⟨q2, hq2⟩ := odd_base_sum_mod_eight_mul k tl
    refine ⟨hd.1 * q1 + q2, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    linear_combination hd.1 * hq1 + hq2

theorem odd_base_b_plus_one_quotient_obstruction
    (k m : ℕ) (hk : 1 ≤ k) (terms : List (ℤ × ℕ))
    (hdiv_neg1 : (terms.map (fun p => p.1 * (-1 : ℤ) ^ p.2)).sum = 0)
    (hval1 : (terms.map (fun p => p.1)).sum = 0 ∨ (terms.map (fun p => p.1)).sum = -2)
    (hquot : (4 * (k : ℤ) + 2) * (m : ℤ) =
      (terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum) :
    ¬ (Nat.digits (4 * k + 1) (m * (m + 1))).Perm (List.range (4 * k)) := by
  intro hperm
  have hcong := digit_sum_mod_pred (n := 4 * k + 1) (m := m) (by omega) hperm
  have hsub : 4 * k + 1 - 1 = 4 * k := by omega
  rw [hsub] at hcong
  have h2sum := two_mul_sum_range (4 * k)
  have hmul2 : 4 * k * (4 * k - 1) = 2 * (2 * k * (4 * k - 1)) := by ring
  rw [hmul2] at h2sum
  have hsum_val : (List.range (4 * k)).sum = 2 * k * (4 * k - 1) := by omega
  have hsum_rem : (List.range (4 * k)).sum % (4 * k) = 2 * k := by
    have hsplit : 2 * k * (4 * k - 1) = 4 * k * (2 * k - 1) + 2 * k := by
      cases k with
      | zero => omega
      | succ u =>
        have h1 : 4 * (u + 1) - 1 = 4 * u + 3 := by omega
        have h2 : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
        rw [h1, h2]
        ring
    rw [hsum_val, hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.ModEq, hsum_rem] at hcong
  obtain ⟨q, hq⟩ := odd_base_sum_mod_eight_mul k terms
  rw [← hquot, hdiv_neg1] at hq
  rcases hval1 with h0 | hm2
  · rw [h0] at hq
    have hm_div : (4 * (k : ℤ)) ∣ (m : ℤ) := by
      refine ⟨(1 - 2 * (k : ℤ)) * q + (k : ℤ) * (m : ℤ), ?_⟩
      have hhalf : (2 * (k : ℤ) + 1) * (m : ℤ) = 4 * (k : ℤ) * q := by linarith
      linear_combination (1 - 2 * (k : ℤ)) * hhalf
    have hnat_dvd : (4 * k) ∣ m := Int.ofNat_dvd.mp hm_div
    have hprod_dvd : (4 * k) ∣ m * (m + 1) := dvd_mul_of_dvd_left hnat_dvd (m + 1)
    have hzero : (m * (m + 1)) % (4 * k) = 0 := Nat.mod_eq_zero_of_dvd hprod_dvd
    omega
  · rw [hm2] at hq
    have hm1_div : (4 * (k : ℤ)) ∣ ((m : ℤ) + 1) := by
      refine ⟨(1 - 2 * (k : ℤ)) * q + (k : ℤ) * ((m : ℤ) + 1), ?_⟩
      have hhalf : (2 * (k : ℤ) + 1) * ((m : ℤ) + 1) = 4 * (k : ℤ) * q := by linarith
      linear_combination (1 - 2 * (k : ℤ)) * hhalf
    have hnat_dvd : (4 * k) ∣ (m + 1) := by
      exact Int.ofNat_dvd.mp (by simpa using hm1_div)
    have hprod_dvd : (4 * k) ∣ m * (m + 1) := dvd_mul_of_dvd_right hnat_dvd m
    have hzero : (m * (m + 1)) % (4 * k) = 0 := Nat.mod_eq_zero_of_dvd hprod_dvd
    omega

lemma odd_base_subpandigital_mod_four_mul {k m : ℕ} (hk : 1 ≤ k)
    (hperm : (Nat.digits (4 * k + 1) (m * (m + 1))).Perm (List.range (4 * k))) :
    (4 * (k : ℤ)) ∣ ((m : ℤ) * ((m : ℤ) + 1) - 2 * (k : ℤ)) := by
  have hcong := digit_sum_mod_pred (n := 4 * k + 1) (m := m) (by omega) hperm
  have hsub : 4 * k + 1 - 1 = 4 * k := by omega
  rw [hsub] at hcong
  have h2sum := two_mul_sum_range (4 * k)
  have hmul2 : 4 * k * (4 * k - 1) = 2 * (2 * k * (4 * k - 1)) := by ring
  rw [hmul2] at h2sum
  have hsum_val : (List.range (4 * k)).sum = 2 * k * (4 * k - 1) := by omega
  have hsum_rem : (List.range (4 * k)).sum % (4 * k) = 2 * k := by
    have hsplit : 2 * k * (4 * k - 1) = 4 * k * (2 * k - 1) + 2 * k := by
      cases k with
      | zero => omega
      | succ u =>
        have h1 : 4 * (u + 1) - 1 = 4 * u + 3 := by omega
        have h2 : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
        rw [h1, h2]
        ring
    rw [hsum_val, hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.ModEq, hsum_rem] at hcong
  set q_nat : ℕ := (m * (m + 1)) / (4 * k)
  have hdiv_nat : m * (m + 1) = 4 * k * q_nat + 2 * k := by
    have hdm := (Nat.div_add_mod (m * (m + 1)) (4 * k)).symm
    dsimp [q_nat]
    omega
  refine ⟨(q_nat : ℤ), ?_⟩
  have hz : ((m * (m + 1) : ℕ) : ℤ) = ((4 * k * q_nat + 2 * k : ℕ) : ℤ) :=
    congrArg Nat.cast hdiv_nat
  push_cast at hz
  linarith

lemma odd_base_pow_mod_four_mul (k : ℕ) :
    ∀ e : ℕ, (4 * (k : ℤ)) ∣ ((4 * (k : ℤ) + 1) ^ e - 1)
  | 0 => ⟨0, by simp⟩
  | e + 1 => by
    obtain ⟨q, hq⟩ := odd_base_pow_mod_four_mul k e
    refine ⟨(4 * (k : ℤ) + 1) * q + 1, ?_⟩
    rw [pow_succ']
    linear_combination (4 * (k : ℤ) + 1) * hq

lemma odd_base_sum_mod_four_mul (k : ℕ) :
    ∀ terms : List (ℤ × ℕ),
      (4 * (k : ℤ)) ∣
        ((terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum -
          (terms.map (fun p => p.1)).sum)
  | [] => ⟨0, by simp⟩
  | hd :: tl => by
    obtain ⟨q1, hq1⟩ := odd_base_pow_mod_four_mul k hd.2
    obtain ⟨q2, hq2⟩ := odd_base_sum_mod_four_mul k tl
    refine ⟨hd.1 * q1 + q2, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    linear_combination hd.1 * hq1 + hq2

lemma no_odd_mul_in_open_band {k : ℕ} (hk : 1 ≤ k) {X Q : ℤ}
    (hlo : -2 * (k : ℤ) < X) (hhi : X < 2 * (k : ℤ))
    (heq : X = 2 * (k : ℤ) * (2 * Q + 1)) : False := by
  by_cases hQ : 0 ≤ Q
  · have h1 : (1 : ℤ) ≤ 2 * Q + 1 := by omega
    have h2 : 2 * (k : ℤ) * 1 ≤ 2 * (k : ℤ) * (2 * Q + 1) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    omega
  · have h1 : 2 * Q + 1 ≤ -1 := by omega
    have h2 : 2 * (k : ℤ) * (2 * Q + 1) ≤ 2 * (k : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    omega

theorem odd_base_odd_denom_quotient_obstruction
    (k m : ℕ) (hk : 1 ≤ k) (d_terms p_terms : List (ℤ × ℕ))
    (hd_odd : (d_terms.map (fun p => p.1)).sum % 2 ≠ 0)
    (hbound_lo : -2 * (k : ℤ) <
      (p_terms.map (fun p => p.1)).sum *
        ((p_terms.map (fun p => p.1)).sum + (d_terms.map (fun p => p.1)).sum))
    (hbound_hi :
      (p_terms.map (fun p => p.1)).sum *
        ((p_terms.map (fun p => p.1)).sum + (d_terms.map (fun p => p.1)).sum) < 2 * (k : ℤ))
    (hquot : (d_terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum * (m : ℤ) =
      (p_terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum) :
    ¬ (Nat.digits (4 * k + 1) (m * (m + 1))).Perm (List.range (4 * k)) := by
  intro hperm
  obtain ⟨qp, hqp⟩ := odd_base_subpandigital_mod_four_mul hk hperm
  obtain ⟨sD, hsD⟩ := odd_base_sum_mod_four_mul k d_terms
  obtain ⟨sP, hsP⟩ := odd_base_sum_mod_four_mul k p_terms
  set d1 : ℤ := (d_terms.map (fun p => p.1)).sum
  set p1 : ℤ := (p_terms.map (fun p => p.1)).sum
  set u1 : ℤ := sP - sD * (m : ℤ)
  have hd1_m : d1 * (m : ℤ) = p1 + 4 * (k : ℤ) * u1 := by
    linear_combination hsP - (m : ℤ) * hsD + hquot
  set half_d : ℤ := d1 / 2
  have hd1_odd_eq : d1 = 2 * half_d + 1 := by omega
  set Q : ℤ := d1 ^ 2 * qp + 2 * half_d * (half_d + 1) - u1 * (2 * p1 + d1 + 4 * (k : ℤ) * u1)
  have hgap : p1 * (p1 + d1) = 2 * (k : ℤ) * (2 * Q + 1) := by
    have hsq : d1 ^ 2 - 1 = 4 * half_d * (half_d + 1) := by
      calc
        d1 ^ 2 - 1 = (2 * half_d + 1) ^ 2 - 1 := by rw [hd1_odd_eq]
        _ = 4 * half_d * (half_d + 1) := by ring
    dsimp [Q]
    linear_combination
      d1 ^ 2 * hqp + 2 * (k : ℤ) * hsq - (d1 * (m : ℤ) + p1 + d1 + 4 * (k : ℤ) * u1) * hd1_m
  exact no_odd_mul_in_open_band hk hbound_lo hbound_hi hgap

theorem odd_base_two_odd_denom_quotient_obstruction
    (k m : ℕ) (hk : 1 ≤ k) (d_terms p_terms : List (ℤ × ℕ))
    (u w v z : ℤ)
    (hu_odd : u % 2 ≠ 0)
    (hd1 : (d_terms.map (fun p => p.1)).sum = 2 * u)
    (hdm1 : (d_terms.map (fun p => p.1 * (-1 : ℤ) ^ p.2)).sum = 2 * w)
    (hp1 : (p_terms.map (fun p => p.1)).sum = 2 * v)
    (hpm1 : (p_terms.map (fun p => p.1 * (-1 : ℤ) ^ p.2)).sum = 2 * z)
    (hpar : ((v - z) + v * (u - w)) % 2 = 0)
    (hbound_lo : -2 * (k : ℤ) < u ^ 2 * v * (v + u))
    (hbound_hi : u ^ 2 * v * (v + u) < 2 * (k : ℤ))
    (hquot : (d_terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum * (m : ℤ) =
      (p_terms.map (fun p => p.1 * (4 * (k : ℤ) + 1) ^ p.2)).sum) :
    ¬ (Nat.digits (4 * k + 1) (m * (m + 1))).Perm (List.range (4 * k)) := by
  intro hperm
  obtain ⟨qp, hqp⟩ := odd_base_subpandigital_mod_four_mul hk hperm
  obtain ⟨qD, hqD⟩ := odd_base_sum_mod_eight_mul k d_terms
  obtain ⟨qP, hqP⟩ := odd_base_sum_mod_eight_mul k p_terms
  rw [hd1, hdm1] at hqD
  rw [hp1, hpm1] at hqP
  have h2_lin :
      2 * ((u + 2 * (k : ℤ) * (u - w)) * (m : ℤ) -
        (v + 2 * (k : ℤ) * (v - z) + 4 * (k : ℤ) * (qP - qD * (m : ℤ)))) = 0 := by
    linear_combination hqP - (m : ℤ) * hqD + hquot
  have hhalf :
      (u + 2 * (k : ℤ) * (u - w)) * (m : ℤ) =
        v + 2 * (k : ℤ) * (v - z) + 4 * (k : ℤ) * (qP - qD * (m : ℤ)) := by
    linarith
  set half_u : ℤ := u / 2
  have hu_eq : u = 2 * half_u + 1 := by omega
  set s0 : ℤ := ((v - z) + v * (u - w)) / 2
  have hs0_eq : (v - z) + v * (u - w) = 2 * s0 := by omega
  have hS_even : u * (v - z) + v * (u - w) = 2 * (s0 + half_u * (v - z)) := by
    calc
      u * (v - z) + v * (u - w) = (2 * half_u + 1) * (v - z) + v * (u - w) := by rw [hu_eq]
      _ = ((v - z) + v * (u - w)) + 2 * half_u * (v - z) := by ring
      _ = 2 * (s0 + half_u * (v - z)) := by rw [hs0_eq]; ring
  set r0 : ℤ := qP - qD * (m : ℤ)
  set u2 : ℤ :=
    (s0 + half_u * (v - z)) + (k : ℤ) * (u - w) * (v - z) +
      (u + 2 * (k : ℤ) * (u - w)) * r0 - (u * (u - w) + (k : ℤ) * (u - w) ^ 2) * (m : ℤ)
  have hu2_m : u ^ 2 * (m : ℤ) = u * v + 4 * (k : ℤ) * u2 := by
    dsimp [u2, r0]
    linear_combination
      (u + 2 * (k : ℤ) * (u - w)) * hhalf + 2 * (k : ℤ) * hS_even
  have hu4 : u ^ 4 - 1 = 4 * (u ^ 2 + 1) * half_u * (half_u + 1) := by
    have hu2_sq : u ^ 2 - 1 = 4 * half_u * (half_u + 1) := by
      calc
        u ^ 2 - 1 = (2 * half_u + 1) ^ 2 - 1 := by rw [hu_eq]
        _ = 4 * half_u * (half_u + 1) := by ring
    calc
      u ^ 4 - 1 = (u ^ 2 + 1) * (u ^ 2 - 1) := by ring
      _ = 4 * (u ^ 2 + 1) * half_u * (half_u + 1) := by rw [hu2_sq]; ring
  set Q : ℤ :=
    u ^ 4 * qp + 2 * (u ^ 2 + 1) * half_u * (half_u + 1) -
      u2 * (2 * u * v + u ^ 2 + 4 * (k : ℤ) * u2)
  have hgap : u ^ 2 * v * (v + u) = 2 * (k : ℤ) * (2 * Q + 1) := by
    dsimp [Q]
    linear_combination
      u ^ 4 * hqp + 2 * (k : ℤ) * hu4 -
        (u ^ 2 * (m : ℤ) + u * v + u ^ 2 + 4 * (k : ℤ) * u2) * hu2_m
  exact no_odd_mul_in_open_band hk hbound_lo hbound_hi hgap

-- Suite F: Pronic negative-root involution and Amplitude-1 alternating +-1 dichotomy

lemma pronic_neg_involution (m : ℤ) : (-m - 1) * (-m) = m * (m + 1) := by
  ring

theorem alternating_amp1_endpoint_dichotomy
    (eps U V H q1 q_odd_rest q_even : ℤ)
    (heps : eps ^ 2 = 1)
    (hUV : U + V = 0)
    (hH : H = -eps)
    (hU_mono : -1 ≤ U)
    (hV_mono : 0 ≤ V)
    (hodd_sum : eps * H + V = 2 * (eps * q1 + q_odd_rest))
    (heven_sum : eps * H - V = 2 * q_even) :
    U = -1 ∧ V = 1 ∧ q_even = -1 ∧
      ((q1 = 0 ∧ q_odd_rest = 0) ∨ eps * q1 ≤ -1 ∨ (1 ≤ eps * q1 ∧ q_odd_rest ≤ -1)) := by
  have hepsH : eps * H = -1 := by
    rw [hH]
    linear_combination -heps
  have hV_le : V ≤ 1 := by omega
  have hV_odd : -1 + V = 2 * (eps * q1 + q_odd_rest) := by linarith
  have hV_eq : V = 1 := by omega
  have hU_eq : U = -1 := by omega
  have hqe_eq : q_even = -1 := by linarith
  have hq_odd_zero : eps * q1 + q_odd_rest = 0 := by omega
  refine ⟨hU_eq, hV_eq, hqe_eq, ?_⟩
  by_cases hlt : eps * q1 ≤ -1
  · exact Or.inr (Or.inl hlt)
  · by_cases hgt : 1 ≤ eps * q1
    · exact Or.inr (Or.inr ⟨hgt, by omega⟩)
    · have heq0 : eps * q1 = 0 := by omega
      have hq1_zero : q1 = 0 := by
        have h1 : eps ^ 2 * q1 = 0 := by linear_combination eps * heq0
        rw [heps, one_mul] at h1
        exact h1
      exact Or.inl ⟨hq1_zero, by omega⟩

theorem alternating_amp1_q1_zero_degree_collapse
    (h : ℕ) (hh : 3 ≤ h) (eps R m : ℤ)
    (heps : eps = 1 ∨ eps = -1)
    (hR_lo : -((2 * (h : ℤ)) ^ (h - 2)) < R)
    (hR_hi : R < (2 * (h : ℤ)) ^ (h - 2))
    (hm : m = eps * ((2 * (h : ℤ)) ^ (h - 1) - 2 * (2 * (h : ℤ)) ^ (h - 2)) + R) :
    m * (m + 1) < (2 * (h : ℤ)) ^ (2 * h - 2) := by
  set b : ℤ := 2 * (h : ℤ)
  set X : ℤ := b ^ (h - 2)
  have hb_ge : 6 ≤ b := by dsimp [b]; omega
  have hX_pos : 1 ≤ X := by
    dsimp [X]
    exact one_le_pow₀ (by omega)
  have hbh1 : b ^ (h - 1) = b * X := by
    have he : h - 1 = (h - 2) + 1 := by omega
    rw [he, pow_succ']
  have hb2h2 : b ^ (2 * h - 2) = (b * X) * (b * X) := by
    have he : 2 * h - 2 = (h - 1) + (h - 1) := by omega
    rw [he, pow_add, hbh1]
  rw [hbh1] at hm
  rw [hb2h2]
  rcases heps with rfl | rfl
  · have hm_pos : 0 < m := by nlinarith
    have hm1_lt : m + 1 < b * X := by nlinarith
    have hbx_pos : 0 < b * X := by nlinarith
    nlinarith
  · have hneg := pronic_neg_involution m
    rw [← hneg]
    have hnm_pos : 0 < -m - 1 := by nlinarith
    have hnm_lt : -m < b * X := by nlinarith
    have hbx_pos : 0 < b * X := by nlinarith
    nlinarith

-- Suite C: Universal k = 16 (a_0 = 4, step S = 32) full-span mod-32 progression obstruction

lemma k16_pair_filter_indep :
    ∀ (c2 : Fin 16) (tau_pos : Bool) (M : Fin 4) (t : Fin 8) (x : Fin 4),
      let c : ℤ := 2 * (c2.val : ℤ)
      let tau : ℤ := if tau_pos then 1 else -1
      let p : ℕ → Bool := fun v =>
        if c2.val % 2 == 0 then decide (1 ≤ v % 8 ∧ v % 8 ≤ 4) else decide (v % 8 < 4)
      let mk4 : Fin 4 → List ℕ := fun xv =>
        let xi : ℤ := xv.val
        let yi : ℤ := (M.val : ℤ) - xi
        let wl : ℤ := t.val
        let wh : ℤ := 7 - (t.val : ℤ)
        [ ((16 + 8 * tau * xi + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
          ((-8 * tau * xi - 4 * tau + wl + (wl + 1) * c).emod 32).toNat,
          ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
          ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ]
      ((mk4 x).filter p).sum % 32 = ((mk4 0).filter p).sum % 32 := by
  decide

lemma k16_total_filter_mismatch :
    ∀ (c2 : Fin 16) (tau_pos : Bool) (M : Fin 4),
      let c : ℤ := 2 * (c2.val : ℤ)
      let tau : ℤ := if tau_pos then 1 else -1
      let p : ℕ → Bool := fun v =>
        if c2.val % 2 == 0 then decide (1 ≤ v % 8 ∧ v % 8 ≤ 4) else decide (v % 8 < 4)
      let L0 : List ℕ := (List.finRange 8).flatMap (fun t =>
        let yi : ℤ := M.val
        let wl : ℤ := t.val
        let wh : ℤ := 7 - (t.val : ℤ)
        [ ((16 + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
          ((-4 * tau + wl + (wl + 1) * c).emod 32).toNat,
          ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
          ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ])
      (L0.filter p).sum % 32 ≠ ((List.range 32).filter p).sum % 32 := by
  decide

lemma flatMap_filter_sum_mod32 {α : Type} (p : ℕ → Bool) (f g : α → List ℕ) :
    ∀ (xs : List α),
      (∀ a ∈ xs, ((f a).filter p).sum % 32 = ((g a).filter p).sum % 32) →
      (((xs.flatMap f).filter p).sum) % 32 = (((xs.flatMap g).filter p).sum) % 32
  | [], _ => rfl
  | a :: tl, h => by
    simp only [List.flatMap_cons, List.filter_append, List.sum_append]
    have ha := h a List.mem_cons_self
    have htl := flatMap_filter_sum_mod32 p f g tl (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

theorem k16_full_span_mod32_obstruction
    (c2 : Fin 16) (tau_pos : Bool) (M : Fin 4) (x : Fin 8 → Fin 4) :
    let c : ℤ := 2 * (c2.val : ℤ)
    let tau : ℤ := if tau_pos then 1 else -1
    let L : List ℕ := (List.finRange 8).flatMap (fun t =>
      let xi : ℤ := (x t).val
      let yi : ℤ := (M.val : ℤ) - xi
      let wl : ℤ := t.val
      let wh : ℤ := 7 - (t.val : ℤ)
      [ ((16 + 8 * tau * xi + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
        ((-8 * tau * xi - 4 * tau + wl + (wl + 1) * c).emod 32).toNat,
        ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
        ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ])
    ¬ L.Perm (List.range 32) := by
  dsimp only
  intro hperm
  let p : ℕ → Bool := fun v =>
    if c2.val % 2 == 0 then decide (1 ≤ v % 8 ∧ v % 8 ≤ 4) else decide (v % 8 < 4)
  have hfilter_perm := hperm.filter p
  have hsum_eq :
      (((List.finRange 8).flatMap (fun t =>
        let c : ℤ := 2 * (c2.val : ℤ)
        let tau : ℤ := if tau_pos then 1 else -1
        let xi : ℤ := (x t).val
        let yi : ℤ := (M.val : ℤ) - xi
        let wl : ℤ := t.val
        let wh : ℤ := 7 - (t.val : ℤ)
        [ ((16 + 8 * tau * xi + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
          ((-8 * tau * xi - 4 * tau + wl + (wl + 1) * c).emod 32).toNat,
          ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
          ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ])).filter p).sum =
      ((List.range 32).filter p).sum := hfilter_perm.sum_eq
  have hindep := flatMap_filter_sum_mod32 p
    (fun t : Fin 8 =>
      let c : ℤ := 2 * (c2.val : ℤ)
      let tau : ℤ := if tau_pos then 1 else -1
      let xi : ℤ := (x t).val
      let yi : ℤ := (M.val : ℤ) - xi
      let wl : ℤ := t.val
      let wh : ℤ := 7 - (t.val : ℤ)
      [ ((16 + 8 * tau * xi + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
        ((-8 * tau * xi - 4 * tau + wl + (wl + 1) * c).emod 32).toNat,
        ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
        ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ])
    (fun t : Fin 8 =>
      let c : ℤ := 2 * (c2.val : ℤ)
      let tau : ℤ := if tau_pos then 1 else -1
      let xi : ℤ := ((0 : Fin 4).val : ℤ)
      let yi : ℤ := (M.val : ℤ) - xi
      let wl : ℤ := t.val
      let wh : ℤ := 7 - (t.val : ℤ)
      [ ((16 + 8 * tau * xi + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
        ((-8 * tau * xi - 4 * tau + wl + (wl + 1) * c).emod 32).toNat,
        ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
        ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ])
    (List.finRange 8)
    (fun t _ => k16_pair_filter_indep c2 tau_pos M t (x t))
  have hmis := k16_total_filter_mismatch c2 tau_pos M
  have hg_eq :
      (List.finRange 8).flatMap (fun t : Fin 8 =>
        let c : ℤ := 2 * (c2.val : ℤ)
        let tau : ℤ := if tau_pos then 1 else -1
        let xi : ℤ := ((0 : Fin 4).val : ℤ)
        let yi : ℤ := (M.val : ℤ) - xi
        let wl : ℤ := t.val
        let wh : ℤ := 7 - (t.val : ℤ)
        [ ((16 + 8 * tau * xi + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
          ((-8 * tau * xi - 4 * tau + wl + (wl + 1) * c).emod 32).toNat,
          ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
          ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ]) =
      (List.finRange 8).flatMap (fun t : Fin 8 =>
        let c : ℤ := 2 * (c2.val : ℤ)
        let tau : ℤ := if tau_pos then 1 else -1
        let yi : ℤ := M.val
        let wl : ℤ := t.val
        let wh : ℤ := 7 - (t.val : ℤ)
        [ ((16 + 4 * tau - wl - 1 - wl * c).emod 32).toNat,
          ((-4 * tau + wl + (wl + 1) * c).emod 32).toNat,
          ((16 + 8 * tau * yi - wh - 1 - wh * c).emod 32).toNat,
          ((-8 * tau * yi + wh + (wh + 1) * c).emod 32).toNat ]) := by
    congr 1; funext t; cases tau_pos <;> simp
  dsimp only at hmis
  rw [hsum_eq, hg_eq] at hindep
  exact hmis hindep.symm

-- Suite D: Exact divisibility, units-zero, digit-sum congruence, and length properties
-- of the 2-missing-digit b=8r+6 near-solution and Dual-Radix Step-1 quadratic family

lemma sub_one_dvd_pow_sub_one (b : ℕ) (hb : 1 ≤ b) :
    ∀ k : ℕ, (b - 1) ∣ (b ^ k - 1)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one b hb k
    refine ⟨b * q + 1, ?_⟩
    have hpow : 1 ≤ b ^ k := Nat.one_le_pow k b hb
    have hpow1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b hb
    zify [hb, hpow, hpow1] at hq ⊢
    rw [pow_succ']
    linear_combination (b : ℤ) * hq

lemma add_one_dvd_even_pow_sub_one (b : ℕ) :
    ∀ k : ℕ, (b + 1) ∣ (b ^ (2 * k) - 1)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := add_one_dvd_even_pow_sub_one b k
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [show 2 * (k + 1) ≠ 0 by omega]
    · refine ⟨b ^ 2 * q + (b - 1), ?_⟩
      have hb1 : 1 ≤ b := hb
      have hp1 : 1 ≤ b ^ (2 * k) := Nat.one_le_pow _ b hb1
      have hp2 : 1 ≤ b ^ (2 * (k + 1)) := Nat.one_le_pow _ b hb1
      zify [hb1, hp1, hp2] at hq ⊢
      have he : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [he, pow_add]
      linear_combination (b : ℤ) ^ 2 * hq

lemma pow_sub_one_geom_mod_sq (b : ℕ) (hb : 1 ≤ b) :
    ∀ k : ℕ, ∃ q : ℕ, b ^ k - 1 = (b - 1) * ((b - 1) * q + k)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := pow_sub_one_geom_mod_sq b hb k
    refine ⟨b * q + k, ?_⟩
    set d : ℕ := b - 1
    have hd : b = d + 1 := by omega
    have hp : 1 ≤ b ^ k := Nat.one_le_pow k b hb
    have hle : b ≤ b * b ^ k := Nat.le_mul_of_pos_right b hp
    have h1 : b ^ (k + 1) - 1 = b * (b ^ k - 1) + d := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [h1, hq, hd]
    ring

theorem near_miss_8r_add_6_properties (r : ℕ) (hr : 1 ≤ r) :
    let b := 8 * r + 6
    let m := 2 * b * ((b ^ (4 * r + 2) - 1) / (b + 1)) - b ^ (2 * r + 1)
    (b + 1) ∣ (b ^ (4 * r + 2) - 1) ∧
    b ∣ m * (m + 1) ∧
    (b - 1) ∣ m * (m + 1) ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set b : ℕ := 8 * r + 6
  have hb_ge : 14 ≤ b := by omega
  have hdvd_b2 : (b ^ 2 - 1) ∣ ((b ^ 2) ^ (2 * r + 1) - 1) :=
    sub_one_dvd_pow_sub_one (b ^ 2) (Nat.one_le_pow 2 b (by omega)) (2 * r + 1)
  have hpow_b2 : (b ^ 2) ^ (2 * r + 1) = b ^ (4 * r + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hb2_fac : b ^ 2 - 1 = (b + 1) * (b - 1) := by
    set d : ℕ := b - 1
    have hd : b = d + 1 := by omega
    rw [hd]
    have hsq : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
    have hrhs : (d + 1 + 1) * d = d * d + 2 * d := by ring
    omega
  rw [hpow_b2, hb2_fac] at hdvd_b2
  obtain ⟨kQ, hkQ_tot⟩ := hdvd_b2
  have hdvd_bp1 : (b + 1) ∣ (b ^ (4 * r + 2) - 1) := ⟨(b - 1) * kQ, by rw [hkQ_tot, mul_assoc]⟩
  set Q : ℕ := (b ^ (4 * r + 2) - 1) / (b + 1)
  have hQ : (b + 1) * Q = b ^ (4 * r + 2) - 1 := Nat.mul_div_cancel' hdvd_bp1
  have hQ_eq : Q = (b - 1) * kQ := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b + 1 by omega)
    rw [hQ, hkQ_tot, mul_assoc]
  set X : ℕ := b ^ (2 * r + 1)
  have hX_sq : b ^ (4 * r + 2) = X * X := by
    dsimp [X]
    rw [← pow_add]
    congr 1
    omega
  have hX_ge_b : b ≤ X := by
    dsimp [X]
    calc
      b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (2 * r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2bQ_id : (b + 1) * (2 * b * Q) + 2 * b = 2 * b * (X * X) := by
    have h1 : (b + 1) * (2 * b * Q) = 2 * b * ((b + 1) * Q) := by ring
    rw [h1, hQ, hX_sq]
    have hpos_XX : 1 ≤ X * X := by nlinarith
    rw [Nat.mul_sub_left_distrib, mul_one]
    have h2b_le : 2 * b ≤ 2 * b * (X * X) := by nlinarith
    omega
  have hle_sum : X * X + X ≤ 2 * b * Q := by
    have hmul : (b + 1) * (X * X + X) ≤ (b + 1) * (2 * b * Q) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq_le : X ≤ 2 * b * Q := by nlinarith
  set m : ℕ := 2 * b * Q - X
  refine ⟨hdvd_bp1, ?_, ?_, ?_, ?_⟩
  · have hX_b : b ∣ X := by
      dsimp [X]
      rw [pow_succ']
      exact ⟨b ^ (2 * r), rfl⟩
    obtain ⟨uX, huX⟩ := hX_b
    have hm_b : b ∣ m := by
      refine ⟨2 * Q - uX, ?_⟩
      dsimp [m]
      rw [Nat.mul_sub_left_distrib, ← huX]
      have h1 : b * (2 * Q) = 2 * b * Q := by ring
      rw [h1]
    exact dvd_mul_of_dvd_left hm_b (m + 1)
  · obtain ⟨kq, hkq⟩ := sub_one_dvd_pow_sub_one b (by omega) (2 * r + 1)
    have hX_eq : X = (b - 1) * kq + 1 := by
      dsimp [X]
      have hp : 1 ≤ b ^ (2 * r + 1) := Nat.one_le_pow _ b (by omega)
      omega
    have hk_le : kq ≤ 2 * b * kQ := by
      by_contra hnot
      have hgt : 2 * b * kQ + 1 ≤ kq := by omega
      have hmul : (b - 1) * (2 * b * kQ + 1) ≤ (b - 1) * kq :=
        Nat.mul_le_mul_left (b - 1) hgt
      have h2bQ_val : (b - 1) * (2 * b * kQ) = 2 * b * Q := by rw [hQ_eq]; ring
      rw [Nat.mul_add, mul_one, h2bQ_val] at hmul
      omega
    have hm1_div : (b - 1) ∣ (m + 1) := by
      refine ⟨2 * b * kQ - kq, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have h2bQ_val : (b - 1) * (2 * b * kQ) = 2 * b * Q := by rw [hQ_eq]; ring
      rw [h2bQ_val]
      dsimp [m]
      omega
    exact dvd_mul_of_dvd_right hm1_div m
  · have hm_ge : X * X ≤ m := by dsimp [m]; omega
    have hdeg : b - 2 = (4 * r + 2) + (4 * r + 2) := by omega
    rw [hdeg, pow_add, hX_sq]
    have h1 : (X * X) * (X * X) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
    have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  · have h2bQ_lt : 2 * b * Q < 2 * (X * X) := by nlinarith
    have hm1_le : m + 1 ≤ 2 * (X * X) := by dsimp [m]; omega
    have hm_le : m ≤ 2 * (X * X) := by omega
    have hdeg1 : b - 1 = (4 * r + 2) + (4 * r + 2) + 1 := by omega
    rw [hdeg1, pow_succ, pow_add, hX_sq]
    have h1 : m * (m + 1) ≤ (2 * (X * X)) * (2 * (X * X)) := Nat.mul_le_mul hm_le hm1_le
    have h2 : (2 * (X * X)) * (2 * (X * X)) < (X * X) * (X * X) * b := by
      have hpos : 0 < (X * X) * (X * X) := by nlinarith
      nlinarith
    omega

theorem dual_radix_quadratic_properties (t : ℕ) (ht : 1 ≤ t) :
    let s := 4 * t + 2
    let b := 2 * s ^ 2
    let h := s ^ 2
    let d0 := t / 2
    let m := (t + 1 + d0) * b ^ (h - 1) + s * ((b ^ (h - 1) - 1) / (b - 1)) + d0
    (b - 1) ∣ (b ^ (h - 1) - 1) ∧
    (b - 1) ∣ m * (m + 1) ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set s : ℕ := 4 * t + 2
  set b : ℕ := 2 * s ^ 2
  set h : ℕ := s ^ 2
  set d0 : ℕ := t / 2
  have hs_ge : 6 ≤ s := by omega
  have hh_eq : h = s * s := by dsimp [h]; ring
  have hb_eq : b = 2 * (s * s) := by dsimp [b]; ring
  have hh_ge : 36 ≤ h := by rw [hh_eq]; nlinarith
  have hb_ge : 72 ≤ b := by rw [hb_eq]; nlinarith
  obtain ⟨q, hq_geom⟩ := pow_sub_one_geom_mod_sq b (by omega) (h - 1)
  have hdvd_R : (b - 1) ∣ (b ^ (h - 1) - 1) := ⟨(b - 1) * q + (h - 1), hq_geom⟩
  set R : ℕ := (b ^ (h - 1) - 1) / (b - 1)
  have hR : (b - 1) * R = b ^ (h - 1) - 1 := Nat.mul_div_cancel' hdvd_R
  have hR_val : R = (b - 1) * q + (h - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega)
    rw [hR, hq_geom]
  have hbh_val : b ^ (h - 1) = (b - 1) * R + 1 := by
    have hp : 1 ≤ b ^ (h - 1) := Nat.one_le_pow _ b (by omega)
    omega
  set m : ℕ := (t + 1 + d0) * b ^ (h - 1) + s * R + d0
  refine ⟨hdvd_R, ?_, ?_, ?_⟩
  · have h2h_eq : 2 * (h - 1) + 1 = b - 1 := by omega
    have hcop : Nat.Coprime (b - 1) 2 := by
      rw [Nat.coprime_comm]
      apply Nat.coprime_two_left.mpr
      rw [Nat.odd_iff]
      omega
    rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
    · have ht_eq : t = 2 * d0 := by dsimp [d0]; omega
      have hs_eq : s = 8 * d0 + 2 := by dsimp [s]; omega
      have h2m_dvd : (b - 1) ∣ 2 * m := by
        refine ⟨2 * (3 * d0 + 1) * R + 2 * (8 * d0 + 2) * q + (8 * d0 + 2), ?_⟩
        calc
          2 * m = 2 * (t + 1 + d0) * ((b - 1) * R + 1) + s * (2 * ((b - 1) * q + (h - 1))) + 2 * d0 := by
            dsimp [m]; rw [hbh_val, hR_val]; ring
          _ = (b - 1) * (2 * (3 * d0 + 1) * R + 2 * (8 * d0 + 2) * q) + (8 * d0 + 2) * (2 * (h - 1) + 1) := by
            rw [hs_eq, ht_eq]; ring
          _ = (b - 1) * (2 * (3 * d0 + 1) * R + 2 * (8 * d0 + 2) * q + (8 * d0 + 2)) := by
            rw [h2h_eq]; ring
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_left h2m_dvd) (m + 1)
    · have ht_eq : t = 2 * d0 + 1 := by dsimp [d0]; omega
      have hs_eq : s = 8 * d0 + 6 := by dsimp [s]; omega
      have h2mp1_dvd : (b - 1) ∣ 2 * (m + 1) := by
        refine ⟨2 * (3 * d0 + 2) * R + 2 * (8 * d0 + 6) * q + (8 * d0 + 6), ?_⟩
        calc
          2 * (m + 1) = 2 * (t + 1 + d0) * ((b - 1) * R + 1) + s * (2 * ((b - 1) * q + (h - 1))) + 2 * d0 + 2 := by
            dsimp [m]; rw [hbh_val, hR_val]; ring
          _ = (b - 1) * (2 * (3 * d0 + 2) * R + 2 * (8 * d0 + 6) * q) + (8 * d0 + 6) * (2 * (h - 1) + 1) := by
            rw [hs_eq, ht_eq]; ring
          _ = (b - 1) * (2 * (3 * d0 + 2) * R + 2 * (8 * d0 + 6) * q + (8 * d0 + 6)) := by
            rw [h2h_eq]; ring
      exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left h2mp1_dvd) m
  · have hm_ge : b ^ (h - 1) ≤ m := by
      have hcoeff : 1 ≤ t + 1 + d0 := by omega
      have h1 : 1 * b ^ (h - 1) ≤ (t + 1 + d0) * b ^ (h - 1) :=
        Nat.mul_le_mul_right _ hcoeff
      dsimp [m]
      omega
    have hdeg : b - 2 = (h - 1) + (h - 1) := by omega
    rw [hdeg, pow_add]
    have h1 : b ^ (h - 1) * b ^ (h - 1) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
    have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  · have hR_lt : s * R + d0 + 1 < b ^ (h - 1) := by
      have h1 : (b - 1) * (s * R + d0 + 1) < (b - 1) * b ^ (h - 1) := by
        have lhs_eq : (b - 1) * (s * R + d0 + 1) = s * ((b - 1) * R) + (b - 1) * (d0 + 1) := by
          ring
        rw [lhs_eq]
        have hd0_le : d0 + 1 ≤ s := by dsimp [d0, s]; omega
        have hmul_d0 : (b - 1) * (d0 + 1) ≤ (b - 1) * s := Nat.mul_le_mul_left (b - 1) hd0_le
        have hs_lt_b : s + 3 ≤ b := by rw [hb_eq]; nlinarith
        have hs_lt : s + 2 ≤ b - 1 := by omega
        have hs_le_h : s + 1 ≤ h := by rw [hh_eq]; nlinarith
        have hR_pos : s ≤ R := by rw [hR_val]; omega
        have h2 : (b - 1) * s + s * ((b - 1) * R) < (b - 1) * b ^ (h - 1) := by
          rw [hbh_val]
          nlinarith
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hm1_le : m + 1 ≤ (t + 2 + d0) * b ^ (h - 1) := by
      dsimp [m]
      have hsplit : (t + 2 + d0) * b ^ (h - 1) = (t + 1 + d0) * b ^ (h - 1) + b ^ (h - 1) := by
        ring
      omega
    have hm_le : m ≤ (t + 2 + d0) * b ^ (h - 1) := by omega
    have hcoeff_sq : (t + 2 + d0) * (t + 2 + d0) < b := by
      rw [hb_eq]
      dsimp [s]
      have hd0_le : 2 * d0 ≤ t := by dsimp [d0]; omega
      nlinarith
    have hdeg1 : b - 1 = (h - 1) + (h - 1) + 1 := by omega
    rw [hdeg1, pow_succ, pow_add]
    have hprod_le : m * (m + 1) ≤ ((t + 2 + d0) * b ^ (h - 1)) * ((t + 2 + d0) * b ^ (h - 1)) :=
      Nat.mul_le_mul hm_le hm1_le
    have hrew : ((t + 2 + d0) * b ^ (h - 1)) * ((t + 2 + d0) * b ^ (h - 1)) =
        (b ^ (h - 1) * b ^ (h - 1)) * ((t + 2 + d0) * (t + 2 + d0)) := by ring
    rw [hrew] at hprod_le
    have hpos : 0 < b ^ (h - 1) * b ^ (h - 1) :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hstrict : (b ^ (h - 1) * b ^ (h - 1)) * ((t + 2 + d0) * (t + 2 + d0)) <
        (b ^ (h - 1) * b ^ (h - 1)) * b :=
      Nat.mul_lt_mul_of_pos_left hcoeff_sq hpos
    omega

theorem sharp_ceiling_h1_4r_properties (r : ℕ) (hr : 2 ≤ r) :
    let b := 4 * r
    let R := (b ^ (2 * r - 2) - 1) / (b - 1)
    let m := b ^ (2 * r - 1) + 2 * b * R + b ^ (r - 1)
    (b - 1) ∣ (b ^ (2 * r - 2) - 1) ∧
    b ∣ m ∧
    (b - 1) ∣ (m + 1) ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set b : ℕ := 4 * r
  have hb_ge : 8 ≤ b := by omega
  obtain ⟨q, hq_geom⟩ := pow_sub_one_geom_mod_sq b (by omega) (2 * r - 2)
  have hdvd_R : (b - 1) ∣ (b ^ (2 * r - 2) - 1) := ⟨(b - 1) * q + (2 * r - 2), hq_geom⟩
  set R : ℕ := (b ^ (2 * r - 2) - 1) / (b - 1)
  have hR : (b - 1) * R = b ^ (2 * r - 2) - 1 := Nat.mul_div_cancel' hdvd_R
  have hR_val : R = (b - 1) * q + (2 * r - 2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega)
    rw [hR, hq_geom]
  set m : ℕ := b ^ (2 * r - 1) + 2 * b * R + b ^ (r - 1)
  refine ⟨hdvd_R, ?_, ?_, ?_, ?_⟩
  · refine ⟨b ^ (2 * r - 2) + 2 * R + b ^ (r - 2), ?_⟩
    have he1 : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    have he2 : r - 1 = (r - 2) + 1 := by omega
    dsimp [m]
    rw [he1, he2, pow_succ, pow_succ]
    ring
  · obtain ⟨q2, hq2⟩ := sub_one_dvd_pow_sub_one b (by omega) (2 * r - 1)
    obtain ⟨q3, hq3⟩ := sub_one_dvd_pow_sub_one b (by omega) (r - 1)
    have hp2 : b ^ (2 * r - 1) = (b - 1) * q2 + 1 := by
      have h1 : 1 ≤ b ^ (2 * r - 1) := Nat.one_le_pow _ b (by omega)
      omega
    have hp3 : b ^ (r - 1) = (b - 1) * q3 + 1 := by
      have h1 : 1 ≤ b ^ (r - 1) := Nat.one_le_pow _ b (by omega)
      omega
    have hb_split : b = (b - 1) + 1 := by omega
    have hlin : 2 * (2 * r - 2) + 3 = b - 1 := by omega
    have h2b : 2 * b * (2 * r - 2) = (b - 1) * (2 * (2 * r - 2)) + (2 * (2 * r - 2)) := by
      nth_rw 1 [hb_split]; ring
    refine ⟨q2 + q3 + 2 * b * q + 2 * (2 * r - 2) + 1, ?_⟩
    calc
      m + 1 = ((b - 1) * q2 + 1) + 2 * b * ((b - 1) * q + (2 * r - 2)) + ((b - 1) * q3 + 1) + 1 := by
        dsimp [m]; rw [hp2, hR_val, hp3]
      _ = (b - 1) * (q2 + q3 + 2 * b * q) + 2 * b * (2 * r - 2) + 3 := by ring
      _ = (b - 1) * (q2 + q3 + 2 * b * q + 2 * (2 * r - 2)) + (2 * (2 * r - 2) + 3) := by
        rw [h2b]; ring
      _ = (b - 1) * (q2 + q3 + 2 * b * q + 2 * (2 * r - 2) + 1) := by rw [hlin]; ring
  · have hm_ge : b ^ (2 * r - 1) ≤ m := by dsimp [m]; omega
    have hdeg : b - 2 = (2 * r - 1) + (2 * r - 1) := by omega
    rw [hdeg, pow_add]
    have h1 : b ^ (2 * r - 1) * b ^ (2 * r - 1) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
    have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  · have h2bR_lt : 2 * b * R + b ^ (r - 1) + 1 ≤ b ^ (2 * r - 1) := by
      set bm1 : ℕ := b - 1
      have hb_eq_bm1 : b = bm1 + 1 := by omega
      have hbm1_ge : 7 ≤ bm1 := by omega
      have hp1 : 1 ≤ b ^ (2 * r - 2) := Nat.one_le_pow _ b (by omega)
      have hX_val : b ^ (2 * r - 2) = bm1 * R + 1 := by omega
      have hY_le : b ^ (r - 1) ≤ b ^ (2 * r - 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [hX_val] at hY_le
      have hstep : b ^ (2 * r - 1) = (b * bm1) * R + b := by
        have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
        rw [he, pow_succ, hX_val]; ring
      have hcoeff : 2 * b + bm1 ≤ b * bm1 := by nlinarith
      have hR_mul : (2 * b + bm1) * R ≤ (b * bm1) * R := Nat.mul_le_mul_right R hcoeff
      have h1 : 2 * b * R + b ^ (r - 1) + 1 ≤ 2 * b * R + (bm1 * R + 1) + 1 := by omega
      have hcomb : 2 * b * R + (bm1 * R + 1) + 1 = (2 * b + bm1) * R + 2 := by ring
      rw [hcomb] at h1
      rw [hstep]
      omega
    have hm1_le : m + 1 ≤ 2 * b ^ (2 * r - 1) := by dsimp [m]; omega
    have hm_le : m ≤ 2 * b ^ (2 * r - 1) := by omega
    have hprod_le : m * (m + 1) ≤ (2 * b ^ (2 * r - 1)) * (2 * b ^ (2 * r - 1)) :=
      Nat.mul_le_mul hm_le hm1_le
    have hrew : (2 * b ^ (2 * r - 1)) * (2 * b ^ (2 * r - 1)) =
        (b ^ (2 * r - 1) * b ^ (2 * r - 1)) * 4 := by ring
    rw [hrew] at hprod_le
    have hdeg1 : b - 1 = (2 * r - 1) + (2 * r - 1) + 1 := by omega
    rw [hdeg1, pow_succ, pow_add]
    have hpos : 0 < b ^ (2 * r - 1) * b ^ (2 * r - 1) :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have h4_lt : (b ^ (2 * r - 1) * b ^ (2 * r - 1)) * 4 <
        (b ^ (2 * r - 1) * b ^ (2 * r - 1)) * b :=
      Nat.mul_lt_mul_of_pos_left (show 4 < b by omega) hpos
    omega

theorem pure_square_h1_step1_properties (t : ℕ) (ht : 1 ≤ t) :
    let s := 4 * t + 2
    let b := s ^ 2
    let h := 2 * (2 * t + 1) ^ 2
    let A := (t + 1) / 2
    let d0 := t + A
    let m := A * b ^ (h - 1) + s * ((b ^ (h - 1) - 1) / (b - 1)) + d0
    (b - 1) ∣ (b ^ (h - 1) - 1) ∧
    (b - 1) ∣ m * (m + 1) ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set s : ℕ := 4 * t + 2
  set b : ℕ := s ^ 2
  set h : ℕ := 2 * (2 * t + 1) ^ 2
  set A : ℕ := (t + 1) / 2
  set d0 : ℕ := t + A
  have hb_2h : b = 2 * h := by dsimp [b, s, h]; ring
  have hh_ge : 18 ≤ h := by dsimp [h]; nlinarith
  have hb_ge : 36 ≤ b := by omega
  have hA_pos : 1 ≤ A := by dsimp [A]; omega
  obtain ⟨q, hq_geom⟩ := pow_sub_one_geom_mod_sq b (by omega) (h - 1)
  have hdvd_R : (b - 1) ∣ (b ^ (h - 1) - 1) := ⟨(b - 1) * q + (h - 1), hq_geom⟩
  set R : ℕ := (b ^ (h - 1) - 1) / (b - 1)
  have hR : (b - 1) * R = b ^ (h - 1) - 1 := Nat.mul_div_cancel' hdvd_R
  have hR_val : R = (b - 1) * q + (h - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega)
    rw [hR, hq_geom]
  have hbh_val : b ^ (h - 1) = (b - 1) * R + 1 := by
    have hp : 1 ≤ b ^ (h - 1) := Nat.one_le_pow _ b (by omega)
    omega
  set m : ℕ := A * b ^ (h - 1) + s * R + d0
  refine ⟨hdvd_R, ?_, ?_, ?_⟩
  · have h2h_eq : 2 * (h - 1) + 1 = b - 1 := by omega
    have hcop : Nat.Coprime (b - 1) 2 := by
      rw [Nat.coprime_comm]
      apply Nat.coprime_two_left.mpr
      rw [Nat.odd_iff]
      omega
    rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
    · have ht_eq : t = 2 * A := by dsimp [A]; omega
      have hd0_eq : d0 = 3 * A := by dsimp [d0]; omega
      have hs_eq : s = 8 * A + 2 := by dsimp [s]; omega
      have h2mp1_dvd : (b - 1) ∣ 2 * (m + 1) := by
        refine ⟨2 * A * R + 2 * (8 * A + 2) * q + (8 * A + 2), ?_⟩
        calc
          2 * (m + 1) = 2 * A * ((b - 1) * R + 1) + s * (2 * ((b - 1) * q + (h - 1))) + 2 * d0 + 2 := by
            dsimp [m]; rw [hbh_val, hR_val]; ring
          _ = (b - 1) * (2 * A * R + 2 * (8 * A + 2) * q) + (8 * A + 2) * (2 * (h - 1) + 1) := by
            rw [hs_eq, hd0_eq]; ring
          _ = (b - 1) * (2 * A * R + 2 * (8 * A + 2) * q + (8 * A + 2)) := by
            rw [h2h_eq]; ring
      exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left h2mp1_dvd) m
    · have ht_eq : t + 1 = 2 * A := by dsimp [A]; omega
      have hd0_eq : d0 + 1 = 3 * A := by dsimp [d0]; omega
      have hs_eq : s = 8 * A - 2 := by dsimp [s]; omega
      have h2m_dvd : (b - 1) ∣ 2 * m := by
        refine ⟨2 * A * R + 2 * s * q + s, ?_⟩
        have hrem : 2 * A + 2 * d0 = s := by omega
        calc
          2 * m = 2 * A * ((b - 1) * R + 1) + s * (2 * ((b - 1) * q + (h - 1))) + 2 * d0 := by
            dsimp [m]; rw [hbh_val, hR_val]; ring
          _ = (b - 1) * (2 * A * R + 2 * s * q) + s * (2 * (h - 1)) + (2 * A + 2 * d0) := by ring
          _ = (b - 1) * (2 * A * R + 2 * s * q) + s * (2 * (h - 1) + 1) := by rw [hrem]; ring
          _ = (b - 1) * (2 * A * R + 2 * s * q + s) := by rw [h2h_eq]; ring
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_left h2m_dvd) (m + 1)
  · have hm_ge : b ^ (h - 1) ≤ m := by
      have h1 : 1 * b ^ (h - 1) ≤ A * b ^ (h - 1) := Nat.mul_le_mul_right _ hA_pos
      dsimp [m]; omega
    have hdeg : b - 2 = (h - 1) + (h - 1) := by omega
    rw [hdeg, pow_add]
    have h1 : b ^ (h - 1) * b ^ (h - 1) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
    have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  · have hR_lt : s * R + d0 + 1 < b ^ (h - 1) := by
      have h1 : (b - 1) * (s * R + d0 + 1) < (b - 1) * b ^ (h - 1) := by
        have lhs_eq : (b - 1) * (s * R + d0 + 1) = s * ((b - 1) * R) + (b - 1) * (d0 + 1) := by ring
        rw [lhs_eq]
        have hd0_le : d0 + 1 ≤ s := by dsimp [d0, A, s]; omega
        have hmul_d0 : (b - 1) * (d0 + 1) ≤ (b - 1) * s := Nat.mul_le_mul_left (b - 1) hd0_le
        have hs_lt_b : s + 3 ≤ b := by
          have hb_eq : b = (4 * t + 2) * (4 * t + 2) := by dsimp [b, s]; ring
          rw [hb_eq]; dsimp [s]; nlinarith
        have hs_lt : s + 2 ≤ b - 1 := by omega
        have hR_pos : s ≤ R := by
          have hs_le_h : s + 1 ≤ h := by dsimp [s, h]; nlinarith
          rw [hR_val]; omega
        have h2 : (b - 1) * s + s * ((b - 1) * R) < (b - 1) * b ^ (h - 1) := by
          rw [hbh_val]; nlinarith
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hm1_le : m + 1 ≤ (A + 1) * b ^ (h - 1) := by
      dsimp [m]
      have hsplit : (A + 1) * b ^ (h - 1) = A * b ^ (h - 1) + b ^ (h - 1) := by ring
      omega
    have hm_le : m ≤ (A + 1) * b ^ (h - 1) := by omega
    have hcoeff_sq : (A + 1) * (A + 1) < b := by
      have hA_le : A ≤ t := by dsimp [A]; omega
      have hb_eq : b = (4 * t + 2) * (4 * t + 2) := by dsimp [b, s]; ring
      nlinarith
    have hdeg1 : b - 1 = (h - 1) + (h - 1) + 1 := by omega
    rw [hdeg1, pow_succ, pow_add]
    have hprod_le : m * (m + 1) ≤ ((A + 1) * b ^ (h - 1)) * ((A + 1) * b ^ (h - 1)) :=
      Nat.mul_le_mul hm_le hm1_le
    have hrew : ((A + 1) * b ^ (h - 1)) * ((A + 1) * b ^ (h - 1)) =
        (b ^ (h - 1) * b ^ (h - 1)) * ((A + 1) * (A + 1)) := by ring
    rw [hrew] at hprod_le
    have hpos : 0 < b ^ (h - 1) * b ^ (h - 1) :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hstrict : (b ^ (h - 1) * b ^ (h - 1)) * ((A + 1) * (A + 1)) <
        (b ^ (h - 1) * b ^ (h - 1)) * b :=
      Nat.mul_lt_mul_of_pos_left hcoeff_sq hpos
    omega

theorem step2_parity_transmutation_properties (t : ℕ) (ht : 1 ≤ t) :
    let k := 2 * t + 1
    let s := 4 * t + 2
    let h := k ^ 2
    let b := 2 * h
    let d0 := t / 2
    let m := (t + 1 + d0) * b ^ (h - 1) + s * ((b ^ (h - 1) - 1) / (b - 1)) + d0
    (b - 1) ∣ (b ^ (h - 1) - 1) ∧
    (b - 1) ∣ m * (m + 1) ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set k : ℕ := 2 * t + 1
  set s : ℕ := 4 * t + 2
  set h : ℕ := k ^ 2
  set b : ℕ := 2 * h
  set d0 : ℕ := t / 2
  have hh_eq : h = (2 * t + 1) * (2 * t + 1) := by dsimp [h, k]; ring
  have hh_ge : 9 ≤ h := by rw [hh_eq]; nlinarith
  have hb_ge : 18 ≤ b := by omega
  obtain ⟨q, hq_geom⟩ := pow_sub_one_geom_mod_sq b (by omega) (h - 1)
  have hdvd_R : (b - 1) ∣ (b ^ (h - 1) - 1) := ⟨(b - 1) * q + (h - 1), hq_geom⟩
  set R : ℕ := (b ^ (h - 1) - 1) / (b - 1)
  have hR : (b - 1) * R = b ^ (h - 1) - 1 := Nat.mul_div_cancel' hdvd_R
  have hR_val : R = (b - 1) * q + (h - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega)
    rw [hR, hq_geom]
  have hbh_val : b ^ (h - 1) = (b - 1) * R + 1 := by
    have hp : 1 ≤ b ^ (h - 1) := Nat.one_le_pow _ b (by omega)
    omega
  set m : ℕ := (t + 1 + d0) * b ^ (h - 1) + s * R + d0
  refine ⟨hdvd_R, ?_, ?_, ?_⟩
  · have h2h_eq : 2 * (h - 1) + 1 = b - 1 := by omega
    have hcop : Nat.Coprime (b - 1) 2 := by
      rw [Nat.coprime_comm]
      apply Nat.coprime_two_left.mpr
      rw [Nat.odd_iff]
      omega
    rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
    · have ht_eq : t = 2 * d0 := by dsimp [d0]; omega
      have hs_eq : s = 8 * d0 + 2 := by dsimp [s]; omega
      have h2m_dvd : (b - 1) ∣ 2 * m := by
        refine ⟨2 * (3 * d0 + 1) * R + 2 * (8 * d0 + 2) * q + (8 * d0 + 2), ?_⟩
        calc
          2 * m = 2 * (t + 1 + d0) * ((b - 1) * R + 1) + s * (2 * ((b - 1) * q + (h - 1))) + 2 * d0 := by
            dsimp [m]; rw [hbh_val, hR_val]; ring
          _ = (b - 1) * (2 * (3 * d0 + 1) * R + 2 * (8 * d0 + 2) * q) + (8 * d0 + 2) * (2 * (h - 1) + 1) := by
            rw [hs_eq, ht_eq]; ring
          _ = (b - 1) * (2 * (3 * d0 + 1) * R + 2 * (8 * d0 + 2) * q + (8 * d0 + 2)) := by
            rw [h2h_eq]; ring
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_left h2m_dvd) (m + 1)
    · have ht_eq : t = 2 * d0 + 1 := by dsimp [d0]; omega
      have hs_eq : s = 8 * d0 + 6 := by dsimp [s]; omega
      have h2mp1_dvd : (b - 1) ∣ 2 * (m + 1) := by
        refine ⟨2 * (3 * d0 + 2) * R + 2 * (8 * d0 + 6) * q + (8 * d0 + 6), ?_⟩
        calc
          2 * (m + 1) = 2 * (t + 1 + d0) * ((b - 1) * R + 1) + s * (2 * ((b - 1) * q + (h - 1))) + 2 * d0 + 2 := by
            dsimp [m]; rw [hbh_val, hR_val]; ring
          _ = (b - 1) * (2 * (3 * d0 + 2) * R + 2 * (8 * d0 + 6) * q) + (8 * d0 + 6) * (2 * (h - 1) + 1) := by
            rw [hs_eq, ht_eq]; ring
          _ = (b - 1) * (2 * (3 * d0 + 2) * R + 2 * (8 * d0 + 6) * q + (8 * d0 + 6)) := by
            rw [h2h_eq]; ring
      exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left h2mp1_dvd) m
  · have hm_ge : b ^ (h - 1) ≤ m := by
      have hcoeff : 1 ≤ t + 1 + d0 := by omega
      have h1 : 1 * b ^ (h - 1) ≤ (t + 1 + d0) * b ^ (h - 1) := Nat.mul_le_mul_right _ hcoeff
      dsimp [m]; omega
    have hdeg : b - 2 = (h - 1) + (h - 1) := by omega
    rw [hdeg, pow_add]
    have h1 : b ^ (h - 1) * b ^ (h - 1) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
    have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  · have hR_lt : s * R + d0 + 1 < b ^ (h - 1) := by
      have h1 : (b - 1) * (s * R + d0 + 1) < (b - 1) * b ^ (h - 1) := by
        have lhs_eq : (b - 1) * (s * R + d0 + 1) = s * ((b - 1) * R) + (b - 1) * (d0 + 1) := by ring
        rw [lhs_eq]
        have hd0_le : d0 + 1 ≤ s := by dsimp [d0, s]; omega
        have hmul_d0 : (b - 1) * (d0 + 1) ≤ (b - 1) * s := Nat.mul_le_mul_left (b - 1) hd0_le
        have hs_lt_b : s + 3 ≤ b := by
          dsimp [b, s]; rw [hh_eq]; nlinarith
        have hs_lt : s + 2 ≤ b - 1 := by omega
        have hR_pos : s ≤ R := by
          have hs_le_h : s + 1 ≤ h := by dsimp [s]; rw [hh_eq]; nlinarith
          rw [hR_val]; omega
        have h2 : (b - 1) * s + s * ((b - 1) * R) < (b - 1) * b ^ (h - 1) := by
          rw [hbh_val]; nlinarith
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hm1_le : m + 1 ≤ (t + 2 + d0) * b ^ (h - 1) := by
      dsimp [m]
      have hsplit : (t + 2 + d0) * b ^ (h - 1) = (t + 1 + d0) * b ^ (h - 1) + b ^ (h - 1) := by ring
      omega
    have hm_le : m ≤ (t + 2 + d0) * b ^ (h - 1) := by omega
    have hcoeff_sq : (t + 2 + d0) * (t + 2 + d0) < b := by
      dsimp [b]; rw [hh_eq]
      have hd0_le : 2 * d0 ≤ t := by dsimp [d0]; omega
      nlinarith
    have hdeg1 : b - 1 = (h - 1) + (h - 1) + 1 := by omega
    rw [hdeg1, pow_succ, pow_add]
    have hprod_le : m * (m + 1) ≤ ((t + 2 + d0) * b ^ (h - 1)) * ((t + 2 + d0) * b ^ (h - 1)) :=
      Nat.mul_le_mul hm_le hm1_le
    have hrew : ((t + 2 + d0) * b ^ (h - 1)) * ((t + 2 + d0) * b ^ (h - 1)) =
        (b ^ (h - 1) * b ^ (h - 1)) * ((t + 2 + d0) * (t + 2 + d0)) := by ring
    rw [hrew] at hprod_le
    have hpos : 0 < b ^ (h - 1) * b ^ (h - 1) :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hstrict : (b ^ (h - 1) * b ^ (h - 1)) * ((t + 2 + d0) * (t + 2 + d0)) <
        (b ^ (h - 1) * b ^ (h - 1)) * b :=
      Nat.mul_lt_mul_of_pos_left hcoeff_sq hpos
    omega

theorem sharp_ceiling_h3_8r_add_2_properties (r : ℕ) (hr : 2 ≤ r) :
    let b := 8 * r + 2
    let R := (b ^ (4 * r - 1) - 1) / (b - 1)
    let m := b ^ (4 * r) + 2 * b * R + b ^ (2 * r + 1)
    (b - 1) ∣ (b ^ (4 * r - 1) - 1) ∧
    b ∣ m ∧
    (b - 1) ∣ (m + 1) ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set b : ℕ := 8 * r + 2
  have hb_ge : 18 ≤ b := by omega
  obtain ⟨q, hq_geom⟩ := pow_sub_one_geom_mod_sq b (by omega) (4 * r - 1)
  have hdvd_R : (b - 1) ∣ (b ^ (4 * r - 1) - 1) := ⟨(b - 1) * q + (4 * r - 1), hq_geom⟩
  set R : ℕ := (b ^ (4 * r - 1) - 1) / (b - 1)
  have hR : (b - 1) * R = b ^ (4 * r - 1) - 1 := Nat.mul_div_cancel' hdvd_R
  have hR_val : R = (b - 1) * q + (4 * r - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega)
    rw [hR, hq_geom]
  set m : ℕ := b ^ (4 * r) + 2 * b * R + b ^ (2 * r + 1)
  refine ⟨hdvd_R, ?_, ?_, ?_, ?_⟩
  · refine ⟨b ^ (4 * r - 1) + 2 * R + b ^ (2 * r), ?_⟩
    have hp_top : b ^ (4 * r) = b ^ (4 * r - 1) * b := by
      have he1 : 4 * r = (4 * r - 1) + 1 := by omega
      nth_rw 1 [he1]
      rw [pow_succ]
    have hp_mid : b ^ (2 * r + 1) = b ^ (2 * r) * b := pow_succ b (2 * r)
    dsimp [m]
    rw [hp_top, hp_mid]
    ring
  · obtain ⟨q2, hq2⟩ := sub_one_dvd_pow_sub_one b (by omega) (4 * r)
    obtain ⟨q3, hq3⟩ := sub_one_dvd_pow_sub_one b (by omega) (2 * r + 1)
    have hp2 : b ^ (4 * r) = (b - 1) * q2 + 1 := by
      have h1 : 1 ≤ b ^ (4 * r) := Nat.one_le_pow _ b (by omega)
      omega
    have hp3 : b ^ (2 * r + 1) = (b - 1) * q3 + 1 := by
      have h1 : 1 ≤ b ^ (2 * r + 1) := Nat.one_le_pow _ b (by omega)
      omega
    have hb_split : b = (b - 1) + 1 := by omega
    have hlin : 2 * (4 * r - 1) + 3 = b - 1 := by omega
    have h2b : 2 * b * (4 * r - 1) = (b - 1) * (2 * (4 * r - 1)) + (2 * (4 * r - 1)) := by
      nth_rw 1 [hb_split]; ring
    refine ⟨q2 + q3 + 2 * b * q + 2 * (4 * r - 1) + 1, ?_⟩
    calc
      m + 1 = ((b - 1) * q2 + 1) + 2 * b * ((b - 1) * q + (4 * r - 1)) + ((b - 1) * q3 + 1) + 1 := by
        dsimp [m]; rw [hp2, hR_val, hp3]
      _ = (b - 1) * (q2 + q3 + 2 * b * q) + 2 * b * (4 * r - 1) + 3 := by ring
      _ = (b - 1) * (q2 + q3 + 2 * b * q + 2 * (4 * r - 1)) + (2 * (4 * r - 1) + 3) := by
        rw [h2b]; ring
      _ = (b - 1) * (q2 + q3 + 2 * b * q + 2 * (4 * r - 1) + 1) := by rw [hlin]; ring
  · have hm_ge : b ^ (4 * r) ≤ m := by dsimp [m]; omega
    have hdeg : b - 2 = (4 * r) + (4 * r) := by omega
    rw [hdeg, pow_add]
    have h1 : b ^ (4 * r) * b ^ (4 * r) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
    have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  · have h2bR_lt : 2 * b * R + b ^ (2 * r + 1) + 1 ≤ b ^ (4 * r) := by
      set bm1 : ℕ := b - 1
      have hb_eq_bm1 : b = bm1 + 1 := by omega
      have hbm1_ge : 17 ≤ bm1 := by omega
      have hp1 : 1 ≤ b ^ (4 * r - 1) := Nat.one_le_pow _ b (by omega)
      have hX_val : b ^ (4 * r - 1) = bm1 * R + 1 := by omega
      have hY_le : b ^ (2 * r + 1) ≤ b ^ (4 * r - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [hX_val] at hY_le
      have hstep : b ^ (4 * r) = (b * bm1) * R + b := by
        have he : 4 * r = (4 * r - 1) + 1 := by omega
        rw [he, pow_succ, hX_val]; ring
      have hcoeff : 2 * b + bm1 ≤ b * bm1 := by nlinarith
      have hR_mul : (2 * b + bm1) * R ≤ (b * bm1) * R := Nat.mul_le_mul_right R hcoeff
      have h1 : 2 * b * R + b ^ (2 * r + 1) + 1 ≤ 2 * b * R + (bm1 * R + 1) + 1 := by omega
      have hcomb : 2 * b * R + (bm1 * R + 1) + 1 = (2 * b + bm1) * R + 2 := by ring
      rw [hcomb] at h1
      rw [hstep]
      omega
    have hm1_le : m + 1 ≤ 2 * b ^ (4 * r) := by dsimp [m]; omega
    have hm_le : m ≤ 2 * b ^ (4 * r) := by omega
    have hprod_le : m * (m + 1) ≤ (2 * b ^ (4 * r)) * (2 * b ^ (4 * r)) :=
      Nat.mul_le_mul hm_le hm1_le
    have hrew : (2 * b ^ (4 * r)) * (2 * b ^ (4 * r)) =
        (b ^ (4 * r) * b ^ (4 * r)) * 4 := by ring
    rw [hrew] at hprod_le
    have hdeg1 : b - 1 = (4 * r) + (4 * r) + 1 := by omega
    rw [hdeg1, pow_succ, pow_add]
    have hpos : 0 < b ^ (4 * r) * b ^ (4 * r) :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have h4_lt : (b ^ (4 * r) * b ^ (4 * r)) * 4 <
        (b ^ (4 * r) * b ^ (4 * r)) * b :=
      Nat.mul_lt_mul_of_pos_left (show 4 < b by omega) hpos
    omega

lemma odd_square_h2_rem_sq (k : ℕ) (hk : 2 ≤ k) :
    ∃ rm W : ℕ,
      rm + (k + 1) = (1 + 2 * ((k / 2) % 2) + 2) * (k * (k + 1)) ∧
      rm * (rm + 1) = 4 * (k * (k + 1)) * W + 2 * (k * (k + 1)) := by
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4 with h0 | h1 | h2 | h3
  · obtain ⟨v, rfl⟩ : ∃ v : ℕ, k = 4 * v + 4 := ⟨k / 4 - 1, by omega⟩
    have hc : (4 * v + 4) / 2 % 2 = 0 := by omega
    rw [hc]
    refine ⟨(12 * v + 11) * (4 * v + 5), 36 * v ^ 2 + 75 * v + 38, ?_, ?_⟩
    · ring
    · ring
  · obtain ⟨v, rfl⟩ : ∃ v : ℕ, k = 4 * v + 5 := ⟨k / 4 - 1, by omega⟩
    have hc : (4 * v + 5) / 2 % 2 = 0 := by omega
    rw [hc]
    refine ⟨(12 * v + 14) * (4 * v + 6), 36 * v ^ 2 + 93 * v + 59, ?_, ?_⟩
    · ring
    · ring
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, k = 4 * u + 2 := ⟨k / 4, by omega⟩
    have hc : (4 * u + 2) / 2 % 2 = 1 := by omega
    rw [hc]
    refine ⟨(20 * u + 9) * (4 * u + 3), 100 * u ^ 2 + 115 * u + 31, ?_, ?_⟩
    · ring
    · ring
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, k = 4 * u + 3 := ⟨k / 4, by omega⟩
    have hc : (4 * u + 3) / 2 % 2 = 1 := by omega
    rw [hc]
    refine ⟨(20 * u + 14) * (4 * u + 4), 100 * u ^ 2 + 165 * u + 66, ?_, ?_⟩
    · ring
    · ring

theorem odd_square_h2_step1_properties (k : ℕ) (hk : 2 ≤ k) :
    let s := 2 * k + 1
    let b := s ^ 2
    let M := k * (k + 1)
    let h := 2 * M
    let c := 1 + 2 * ((k / 2) % 2)
    let A := c * M + s
    let R := (b ^ (h - 2) - 1) / (b - 1)
    let m := A * b ^ (h - 1) + s * b * R + k
    (b - 1) ∣ (b ^ (h - 2) - 1) ∧
    (m * (m + 1)) % (b - 1) = (b - 1) / 2 ∧
    b ^ (b - 2) ≤ m * (m + 1) ∧
    m * (m + 1) < b ^ (b - 1) := by
  dsimp only
  set s : ℕ := 2 * k + 1
  set b : ℕ := s ^ 2
  set M : ℕ := k * (k + 1)
  set h : ℕ := 2 * M
  set c : ℕ := 1 + 2 * ((k / 2) % 2)
  set A : ℕ := c * M + s
  have hM_ge : 6 ≤ M := by dsimp [M]; nlinarith
  have hh_ge : 12 ≤ h := by omega
  have hb_eq : b = 4 * M + 1 := by dsimp [b, s, M]; ring
  have hbm1_eq : b - 1 = 4 * M := by omega
  obtain ⟨q, hq_geom⟩ := pow_sub_one_geom_mod_sq b (by omega) (h - 2)
  have hdvd_R : (b - 1) ∣ (b ^ (h - 2) - 1) := ⟨(b - 1) * q + (h - 2), hq_geom⟩
  set R : ℕ := (b ^ (h - 2) - 1) / (b - 1)
  have hR : (b - 1) * R = b ^ (h - 2) - 1 := Nat.mul_div_cancel' hdvd_R
  have hR_val : R = (b - 1) * q + (h - 2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega)
    rw [hR, hq_geom]
  set m : ℕ := A * b ^ (h - 1) + s * b * R + k
  refine ⟨hdvd_R, ?_, ?_, ?_⟩
  · obtain ⟨q_top, hq_top⟩ := sub_one_dvd_pow_sub_one b (by omega) (h - 1)
    have hptop : b ^ (h - 1) = (b - 1) * q_top + 1 := by
      have hp : 1 ≤ b ^ (h - 1) := Nat.one_le_pow _ b (by omega)
      omega
    obtain ⟨rm, W, hrm_sum, hW⟩ := odd_square_h2_rem_sq k hk
    have hrm_cM : rm + (k + 1) = (c + 2) * M := hrm_sum
    have hW_M : rm * (rm + 1) = 4 * M * W + 2 * M := hW
    have hbR : b * R = (b - 1) * (b * q + (h - 2)) + (h - 2) := by
      have hb1 : b = (b - 1) + 1 := by omega
      calc
        b * R = b * ((b - 1) * q + (h - 2)) := by rw [hR_val]
        _ = (b - 1) * (b * q) + b * (h - 2) := by ring
        _ = (b - 1) * (b * q) + ((b - 1) + 1) * (h - 2) := by nth_rw 3 [hb1]
        _ = (b - 1) * (b * q + (h - 2)) + (h - 2) := by ring
    have hsb_split : s * b * R = (b - 1) * (s * (b * q + (h - 2))) + s * (h - 2) := by
      calc
        s * b * R = s * (b * R) := by ring
        _ = s * ((b - 1) * (b * q + (h - 2)) + (h - 2)) := by rw [hbR]
        _ = (b - 1) * (s * (b * q + (h - 2))) + s * (h - 2) := by ring
    have htail : A + s * (h - 2) + k = (b - 1) * k + rm := by
      have hh_add : (h - 2) + 2 = 2 * M := by omega
      have hs_2M : s * (h - 2) + 2 * s = 4 * M * k + 2 * M := by
        calc
          s * (h - 2) + 2 * s = s * ((h - 2) + 2) := by ring
          _ = s * (2 * M) := by rw [hh_add]
          _ = 4 * M * k + 2 * M := by dsimp [s]; ring
      have h2s_val : 2 * s = s + k + (k + 1) := by dsimp [s]; ring
      have hA_def : A = c * M + s := rfl
      have hcm_add : (c + 2) * M = c * M + 2 * M := by ring
      have hbm1_k : (b - 1) * k = 4 * M * k := by rw [hbm1_eq]
      omega
    set U : ℕ := A * q_top + s * (b * q + (h - 2)) + k
    have hm_U : m = (b - 1) * U + rm := by
      calc
        m = A * ((b - 1) * q_top + 1) + ((b - 1) * (s * (b * q + (h - 2))) + s * (h - 2)) + k := by
          dsimp [m]; rw [hptop, hsb_split]
        _ = (b - 1) * (A * q_top + s * (b * q + (h - 2))) + (A + s * (h - 2) + k) := by ring
        _ = (b - 1) * (A * q_top + s * (b * q + (h - 2))) + ((b - 1) * k + rm) := by rw [htail]
        _ = (b - 1) * U + rm := by dsimp [U]; ring
    have hprod_full : m * (m + 1) = 2 * M + (b - 1) * ((b - 1) * U * U + 2 * U * rm + U + W) := by
      rw [hm_U]
      calc
        ((b - 1) * U + rm) * ((b - 1) * U + rm + 1) =
            (b - 1) * ((b - 1) * U * U + 2 * U * rm + U) + rm * (rm + 1) := by ring
        _ = (b - 1) * ((b - 1) * U * U + 2 * U * rm + U) + (4 * M * W + 2 * M) := by rw [hW_M]
        _ = 2 * M + (b - 1) * ((b - 1) * U * U + 2 * U * rm + U + W) := by rw [hbm1_eq]; ring
    rw [hprod_full, Nat.add_mul_mod_self_left, hbm1_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hA_gt_s : s ≤ A := by dsimp [A]; omega
    have hA_sq : b ≤ A * A := by
      have hb_s : b = s * s := by dsimp [b]; ring
      rw [hb_s]
      exact Nat.mul_le_mul hA_gt_s hA_gt_s
    have hm_ge : A * b ^ (h - 1) ≤ m := by dsimp [m]; omega
    have hprod_ge : (A * b ^ (h - 1)) * (A * b ^ (h - 1)) ≤ m * (m + 1) := by
      have h1 := Nat.mul_le_mul hm_ge hm_ge
      have h2 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
      omega
    have hrew : (A * b ^ (h - 1)) * (A * b ^ (h - 1)) =
        (b ^ (h - 1) * b ^ (h - 1)) * (A * A) := by ring
    rw [hrew] at hprod_ge
    have hdeg : b - 2 = (h - 1) + (h - 1) + 1 := by omega
    rw [hdeg, pow_succ, pow_add]
    have hb_mul : (b ^ (h - 1) * b ^ (h - 1)) * b ≤ (b ^ (h - 1) * b ^ (h - 1)) * (A * A) :=
      Nat.mul_le_mul_left _ hA_sq
    omega
  · have hc_le : c ≤ 3 := by dsimp [c]; omega
    have hA_lt_b : A + 1 ≤ b := by
      have hcM : c * M ≤ 3 * M := Nat.mul_le_mul_right M hc_le
      have hA_le : A ≤ 3 * M + s := by dsimp [A]; omega
      have h3M_lt : 3 * M + s + 1 ≤ 4 * M + 1 := by dsimp [M, s]; nlinarith
      omega
    have htail_lt : s * b * R + k + 1 ≤ b ^ (h - 1) := by
      set bm1 : ℕ := b - 1
      have hbm1_pos : 0 < bm1 := by omega
      have hmul : bm1 * (s * b * R + k + 1) ≤ bm1 * b ^ (h - 1) := by
        have hlhs : bm1 * (s * b * R + k + 1) = (s * b) * (bm1 * R) + bm1 * (k + 1) := by ring
        have hp1 : 1 ≤ b ^ (h - 2) := Nat.one_le_pow _ b (by omega)
        have hX : b ^ (h - 2) = bm1 * R + 1 := by omega
        have hstep : b ^ (h - 1) = b * (bm1 * R + 1) := by
          have he : h - 1 = (h - 2) + 1 := by omega
          rw [he, pow_succ, hX]; ring
        have hs_lt_bm1 : s + 3 ≤ bm1 := by
          have h1 : bm1 = 4 * (k * (k + 1)) := hbm1_eq
          rw [h1]; dsimp [s]; nlinarith
        have hk_le_b : k + 1 ≤ b := by rw [hb_eq]; dsimp [M]; nlinarith
        rw [hlhs, hstep]
        have hR_term : (s * b) * (bm1 * R) ≤ (bm1 * b) * (bm1 * R) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (by omega))
        have hC_term : bm1 * (k + 1) ≤ bm1 * b := Nat.mul_le_mul_left bm1 hk_le_b
        have hrhs : bm1 * (b * (bm1 * R + 1)) = (bm1 * b) * (bm1 * R) + bm1 * b := by ring
        rw [hrhs]
        omega
      exact Nat.le_of_mul_le_mul_left hmul hbm1_pos
    have hm1_le : m + 1 ≤ b ^ h := by
      have h1 : m + 1 ≤ (A + 1) * b ^ (h - 1) := by
        dsimp [m]
        have hsp : (A + 1) * b ^ (h - 1) = A * b ^ (h - 1) + b ^ (h - 1) := by ring
        omega
      have h2 : (A + 1) * b ^ (h - 1) ≤ b * b ^ (h - 1) := Nat.mul_le_mul_right _ hA_lt_b
      have h3 : b * b ^ (h - 1) = b ^ h := by
        have he : h = (h - 1) + 1 := by omega
        nth_rw 2 [he]
        rw [pow_succ]; ring
      omega
    have hm_lt : m < b ^ h := by omega
    have hdeg1 : b - 1 = h + h := by omega
    rw [hdeg1, pow_add]
    have h1 : m * (m + 1) ≤ m * b ^ h := Nat.mul_le_mul_left m hm1_le
    have h2 : m * b ^ h < b ^ h * b ^ h :=
      Nat.mul_lt_mul_of_pos_right hm_lt (pow_pos (by omega) h)
    omega

-- Suite E: Kernel-verified finite witnesses for all admissible bases 4 < n <= 37

lemma witness_5_to_37 (n : ℕ) (hlo : 4 < n) (hhi : n ≤ 37) (hmod : n % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  interval_cases n
  · exact ⟨14, by decide, subpandigital_of_ofDigits (L := [0, 2, 3, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨54, by decide, subpandigital_of_ofDigits (L := [0, 3, 4, 1, 2]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨616, by decide, subpandigital_of_ofDigits (L := [0, 5, 2, 6, 4, 3, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨2251, by decide, subpandigital_of_ofDigits (L := [2, 3, 6, 5, 7, 4, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨12069, by decide, subpandigital_of_ofDigits (L := [0, 3, 8, 2, 7, 6, 5, 4, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨251085, by decide, subpandigital_of_ofDigits (L := [6, 8, 9, 10, 4, 3, 5, 7, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1348305, by decide, subpandigital_of_ofDigits (L := [6, 3, 10, 9, 11, 4, 8, 7, 5, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨7619403, by decide, subpandigital_of_ofDigits (L := [2, 7, 10, 3, 5, 8, 11, 6, 12, 9, 4, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨269717049, by decide, subpandigital_of_ofDigits (L := [10, 14, 6, 13, 12, 8, 11, 9, 5, 4, 3, 7, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1698727527, by decide, subpandigital_of_ofDigits (L := [13, 12, 11, 4, 10, 9, 8, 3, 6, 14, 7, 15, 5, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨11061795398, by decide, subpandigital_of_ofDigits (L := [12, 3, 4, 7, 16, 11, 5, 10, 13, 14, 15, 9, 6, 8, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨513383208454, by decide, subpandigital_of_ofDigits (L := [10, 8, 16, 14, 11, 17, 6, 12, 18, 15, 7, 4, 9, 13, 5, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨3648738866370, by decide, subpandigital_of_ofDigits (L := [12, 7, 5, 19, 17, 15, 10, 13, 14, 9, 11, 16, 18, 8, 4, 6, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨26618719297968, by decide, subpandigital_of_ofDigits (L := [20, 8, 17, 7, 12, 11, 19, 18, 9, 13, 10, 14, 5, 15, 16, 6, 4, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨1524495582671125, by decide, subpandigital_of_ofDigits (L := [14, 16, 21, 18, 20, 13, 6, 11, 12, 17, 19, 15, 8, 5, 10, 7, 22, 9, 4, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨11941193897016731, by decide, subpandigital_of_ofDigits (L := [17, 23, 8, 20, 12, 10, 18, 16, 21, 9, 19, 15, 6, 11, 22, 14, 13, 7, 5, 4, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨95646328137582724, by decide, subpandigital_of_ofDigits (L := [20, 22, 19, 15, 16, 8, 9, 24, 12, 18, 10, 14, 23, 17, 6, 11, 21, 13, 7, 5, 4, 2, 3, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨6510865478836888683, by decide, subpandigital_of_ofDigits (L := [12, 14, 13, 9, 24, 19, 25, 8, 15, 10, 23, 22, 17, 7, 18, 21, 20, 26, 16, 11, 6, 5, 4, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨58045193287363415497, by decide, subpandigital_of_ofDigits (L := [16, 11, 14, 20, 27, 12, 10, 15, 19, 26, 22, 18, 23, 21, 13, 25, 24, 8, 17, 9, 7, 6, 5, 4, 2, 0, 3, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨494009834859484622033, by decide, subpandigital_of_ofDigits (L := [12, 27, 7, 14, 19, 23, 11, 18, 21, 26, 17, 24, 13, 28, 15, 16, 25, 20, 9, 22, 10, 8, 6, 5, 4, 3, 0, 2, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨37817609915967014967822, by decide, subpandigital_of_ofDigits (L := [18, 22, 28, 29, 24, 25, 27, 26, 21, 10, 19, 12, 13, 20, 16, 11, 30, 15, 23, 14, 9, 17, 8, 7, 6, 5, 4, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨359643424069587324564559, by decide, subpandigital_of_ofDigits (L := [17, 26, 11, 12, 23, 21, 19, 31, 14, 27, 9, 25, 10, 29, 28, 24, 22, 15, 16, 13, 18, 30, 20, 8, 7, 6, 5, 4, 2, 0, 3, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨4672910399608242357519954, by decide, subpandigital_of_ofDigits (L := [30, 18, 19, 9, 24, 14, 23, 17, 25, 16, 13, 22, 12, 28, 26, 32, 11, 29, 10, 20, 31, 27, 21, 15, 8, 7, 6, 4, 3, 1, 0, 5, 2]) (by decide) (by decide) (by decide) (by decide)⟩
  · omega
  · exact ⟨294685825128218838374880609, by decide, subpandigital_of_ofDigits (L := [18, 24, 27, 12, 29, 32, 21, 20, 30, 33, 19, 22, 17, 16, 31, 11, 34, 23, 25, 13, 15, 14, 28, 26, 10, 9, 8, 7, 6, 5, 4, 0, 3, 2, 1]) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨2778821485814050750391114070, by decide, subpandigital_of_ofDigits (L := [13, 15, 12, 14, 34, 20, 31, 29, 11, 27, 32, 26, 19, 9, 30, 28, 23, 24, 25, 21, 22, 33, 16, 18, 35, 10, 8, 7, 6, 4, 17, 5, 3, 2, 0, 1]) (by decide) (by decide) (by decide) (by decide)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a382054.main := by
  intro h1 h2 h3 n hlo hmod
  by_cases hle : n ≤ 37
  · exact witness_5_to_37 n hlo hle hmod
  · have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 4 * r := ⟨n / 4, by omega⟩
      obtain ⟨L, hperm, hlast, hsq⟩ := h1 r (by omega)
      exact witness_of_square_ofDigits hlo hperm hlast hsq
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 4 * r + 1 := ⟨n / 4, by omega⟩
      obtain ⟨L, hperm, hlast, hsq⟩ := h2 r (by omega)
      exact witness_of_square_ofDigits hlo hperm hlast hsq
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 4 * r + 2 := ⟨n / 4, by omega⟩
      have hsub : 4 * r + 2 - 1 = 4 * r + 1 := rfl
      obtain ⟨L, hperm, hlast, hsq⟩ := h3 r (by omega)
      rw [← hsub] at hperm
      exact witness_of_square_ofDigits hlo hperm hlast hsq

end OMA.R_oeis_a382054_R1
