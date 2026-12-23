import OMAStatements.S_mo_33811
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof of mo-33811: Normal sequences avoiding or hitting their own index prefixes

For every base `b ≥ 2`, we prove both parts constructively from first principles:
1. We construct an explicit base-`b` Borel normal sequence `baseNormal` by concatenating
   `(L + 1)^2 * b` copies of the concatenation `W L` of all `b^L` base-`b` words of length `L`
   for `L = 1, 2, ...`, and prove normality directly by finite word counting.
2. We prove `isNormal_of_zero_density`: modifying a normal sequence on a zero-density set of
   indices preserves normality.
3. For Part 2 (infinitely many self-prefixes), we overwrite `baseNormal` on the pairwise disjoint
   intervals `[b^(2^m), b^(2^m) + 2^m + 1)` (`m ≥ 1`) with `1, 0, ..., 0 = baseDigits b (b^(2^m))`.
   The modified set has density `O(log N / N) → 0`.
4. For Part 1 (no self-prefixes), we overwrite `baseNormal` at `0` with `1`, on `[1, b^31)` with
   `0`, and at every scale `L ≥ 32` we place pairwise disjoint barrier blocks of length
   `rLen b L = Nat.log b (2 * L) + 2` at spacing `stepL L = L / 4` (plus an end-of-scale barrier
   at `b^L`). By pigeonhole (`b^(rLen b L) > 2 * L`), each barrier word avoids every length-`rLen`
   substring occurring in the top `L - rLen` digits of the integers in the preceding block. The
   modified set has density `O(log L / L) → 0`.
-/

namespace MO33811Proof

open OMA.S_mo_33811

/-! ### Section 1: Explicit normal sequence `baseNormal` -/

private def digitAt (b : ℕ) (hb : 2 ≤ b) (m j : ℕ) : Fin b :=
  ⟨(m / b ^ j) % b, Nat.mod_lt _ (by omega)⟩

private def wLen (b L : ℕ) : ℕ := L * b ^ L

private def W (b : ℕ) (hb : 2 ≤ b) (L idx : ℕ) : Fin b :=
  digitAt b hb (idx / L) (idx % L)

private def encodeWord (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : ℕ :=
  ∑ j : Fin k, (w j).val * b ^ j.val

private lemma encodeWord_lt (b : ℕ) (hb : 2 ≤ b) :
    ∀ (k : ℕ) (w : Fin k → Fin b), encodeWord b w < b ^ k
  | 0, _ => by simp [encodeWord]
  | k + 1, w => by
    unfold encodeWord
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ j : Fin k, (w j.castSucc).val * b ^ j.val < b ^ k :=
      encodeWord_lt b hb k (fun j => w j.castSucc)
    have hlast : (w (Fin.last k)).val + 1 ≤ b := (w (Fin.last k)).isLt
    have hmul : (w (Fin.last k)).val * b ^ k + b ^ k ≤ b ^ (k + 1) := by
      calc (w (Fin.last k)).val * b ^ k + b ^ k
          = ((w (Fin.last k)).val + 1) * b ^ k := by ring
        _ ≤ b * b ^ k := Nat.mul_le_mul_right _ hlast
        _ = b ^ (k + 1) := by rw [pow_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma encodeWord_digit (b : ℕ) (hb : 2 ≤ b) :
    ∀ (k : ℕ) (w : Fin k → Fin b) (j : Fin k),
      (encodeWord b w / b ^ j.val) % b = (w j).val
  | 0, _, j => Fin.elim0 j
  | k + 1, w, j => by
    unfold encodeWord
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : ∑ x : Fin k, (w x.succ).val * b ^ (x.val + 1) =
        b * encodeWord b (fun x : Fin k => w x.succ) := by
      unfold encodeWord
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ']
      ring
    rw [htail]
    have h0lt : (w 0).val < b := (w 0).isLt
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0lt]
    | succ j' =>
      simp only [Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : ((w 0).val + b * encodeWord b (fun x => w x.succ)) / b =
          encodeWord b (fun x => w x.succ) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0lt, zero_add]
      rw [hdiv]
      exact encodeWord_digit b hb k (fun x => w x.succ) j'

private lemma eq_of_digits_eq (b : ℕ) (hb : 2 ≤ b) :
    ∀ (k : ℕ) (a c : ℕ), a < b ^ k → c < b ^ k →
      (∀ j : Fin k, (a / b ^ j.val) % b = (c / b ^ j.val) % b) → a = c
  | 0, a, c, ha, hc, _ => by simp only [pow_zero] at ha hc; omega
  | k + 1, a, c, ha, hc, h => by
    have h0 : a % b = c % b := by simpa using h 0
    have ha' : a / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact ha
    have hc' : c / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hc
    have hdiv : a / b = c / b := by
      apply eq_of_digits_eq b hb k (a / b) (c / b) ha' hc'
      intro j
      have hj := h j.succ
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hj
      exact hj
    rw [← Nat.div_add_mod a b, ← Nat.div_add_mod c b, hdiv, h0]

private lemma mod_div_pow_mod (b q k j : ℕ) (hb : 2 ≤ b) (hj : j < k) :
    ((q % b ^ k) / b ^ j) % b = (q / b ^ j) % b := by
  have hbpos : 0 < b := by omega
  have hdecomp : b ^ k = b ^ j * (b * b ^ (k - 1 - j)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have h1 : q = q % b ^ k + b ^ j * (b * (b ^ (k - 1 - j) * (q / b ^ k))) := by
    have h0 := (Nat.mod_add_div q (b ^ k)).symm
    have h2 : b ^ k * (q / b ^ k) = b ^ j * (b * (b ^ (k - 1 - j) * (q / b ^ k))) := by
      rw [hdecomp]; ring
    linarith
  conv_rhs => rw [h1]
  rw [Nat.add_mul_div_left _ _ (pow_pos hbpos j), Nat.add_mul_mod_self_left]

private lemma match_iff_mod (b : ℕ) (hb : 2 ≤ b) {k : ℕ} (w : Fin k → Fin b) (m r : ℕ) :
    (∀ j : Fin k, digitAt b hb m (r + j.val) = w j) ↔
      (m / b ^ r) % b ^ k = encodeWord b w := by
  have hbpos : 0 < b := by omega
  have hbkpos : 0 < b ^ k := pow_pos hbpos k
  constructor
  · intro h
    apply eq_of_digits_eq b hb k ((m / b ^ r) % b ^ k) (encodeWord b w)
      (Nat.mod_lt _ hbkpos) (encodeWord_lt b hb k w)
    intro j
    rw [encodeWord_digit b hb k w j, mod_div_pow_mod b (m / b ^ r) k j.val hb j.isLt]
    have hj := congrArg Fin.val (h j)
    dsimp [digitAt] at hj
    rw [← hj, pow_add, ← Nat.div_div_eq_div_mul]
  · intro h j
    ext
    dsimp [digitAt]
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← mod_div_pow_mod b (m / b ^ r) k j.val hb j.isLt,
        h, encodeWord_digit b hb k w j]

private lemma card_words_matching_at (b : ℕ) (hb : 2 ≤ b) {k L r : ℕ}
    (hr : r + k ≤ L) (w : Fin k → Fin b) :
    ((Finset.range (b ^ L)).filter
      (fun m => ∀ j : Fin k, digitAt b hb m (r + j.val) = w j)).card = b ^ (L - k) := by
  have hbpos : 0 < b := by omega
  set mid := encodeWord b w with hmid_def
  have hmid : mid < b ^ k := encodeWord_lt b hb k w
  have hfilt : (Finset.range (b ^ L)).filter
      (fun m => ∀ j : Fin k, digitAt b hb m (r + j.val) = w j) =
      (Finset.range (b ^ L)).filter (fun m => (m / b ^ r) % b ^ k = mid) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, match_iff_mod b hb w m r, hmid_def]
  rw [hfilt]
  have hcard : b ^ (L - k) = (Finset.univ : Finset (Fin (b ^ r) × Fin (b ^ (L - r - k)))).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    congr 1; omega
  rw [hcard]
  symm
  refine Finset.card_bij
    (fun (p : Fin (b ^ r) × Fin (b ^ (L - r - k))) _ =>
      p.1.val + mid * b ^ r + p.2.val * b ^ (r + k)) ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_range]
    have h1 : p.1.val < b ^ r := p.1.isLt
    have h2 : p.2.val < b ^ (L - r - k) := p.2.isLt
    constructor
    · have hlt1 : p.1.val + mid * b ^ r < b ^ (r + k) := by
        calc p.1.val + mid * b ^ r
            < b ^ r + mid * b ^ r := Nat.add_lt_add_right h1 _
          _ = (mid + 1) * b ^ r := by ring
          _ ≤ b ^ k * b ^ r := Nat.mul_le_mul_right _ hmid
          _ = b ^ (r + k) := by rw [mul_comm, ← pow_add]
      calc p.1.val + mid * b ^ r + p.2.val * b ^ (r + k)
          < b ^ (r + k) + p.2.val * b ^ (r + k) := Nat.add_lt_add_right hlt1 _
        _ = (p.2.val + 1) * b ^ (r + k) := by ring
        _ ≤ b ^ (L - r - k) * b ^ (r + k) := Nat.mul_le_mul_right _ h2
        _ = b ^ L := by rw [← pow_add]; congr 1; omega
    · have hbr : 0 < b ^ r := pow_pos hbpos r
      have hdiv : (p.1.val + mid * b ^ r + p.2.val * b ^ (r + k)) / b ^ r =
          mid + p.2.val * b ^ k := by
        have hrew : p.1.val + mid * b ^ r + p.2.val * b ^ (r + k) =
            p.1.val + (mid + p.2.val * b ^ k) * b ^ r := by
          rw [pow_add]; ring
        rw [hrew, Nat.add_mul_div_right _ _ hbr, Nat.div_eq_of_lt h1, zero_add]
      rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]
  · intro p₁ _ p₂ _ heq
    have hbr : 0 < b ^ r := pow_pos hbpos r
    have hbrk : 0 < b ^ (r + k) := pow_pos hbpos (r + k)
    have hlo : p₁.1.val = p₂.1.val := by
      have h1 : (p₁.1.val + mid * b ^ r + p₁.2.val * b ^ (r + k)) % b ^ r = p₁.1.val := by
        have hrew : p₁.1.val + mid * b ^ r + p₁.2.val * b ^ (r + k) =
            p₁.1.val + (mid + p₁.2.val * b ^ k) * b ^ r := by rw [pow_add]; ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p₁.1.isLt]
      have h2 : (p₂.1.val + mid * b ^ r + p₂.2.val * b ^ (r + k)) % b ^ r = p₂.1.val := by
        have hrew : p₂.1.val + mid * b ^ r + p₂.2.val * b ^ (r + k) =
            p₂.1.val + (mid + p₂.2.val * b ^ k) * b ^ r := by rw [pow_add]; ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p₂.1.isLt]
      rw [← h1, ← h2, heq]
    have hhi : p₁.2.val = p₂.2.val := by
      have hlt1 : p₁.1.val + mid * b ^ r < b ^ (r + k) := by
        calc p₁.1.val + mid * b ^ r < b ^ r + mid * b ^ r := Nat.add_lt_add_right p₁.1.isLt _
          _ = (mid + 1) * b ^ r := by ring
          _ ≤ b ^ k * b ^ r := Nat.mul_le_mul_right _ hmid
          _ = b ^ (r + k) := by rw [mul_comm, ← pow_add]
      have hlt2 : p₂.1.val + mid * b ^ r < b ^ (r + k) := by
        calc p₂.1.val + mid * b ^ r < b ^ r + mid * b ^ r := Nat.add_lt_add_right p₂.1.isLt _
          _ = (mid + 1) * b ^ r := by ring
          _ ≤ b ^ k * b ^ r := Nat.mul_le_mul_right _ hmid
          _ = b ^ (r + k) := by rw [mul_comm, ← pow_add]
      have h1 : (p₁.1.val + mid * b ^ r + p₁.2.val * b ^ (r + k)) / b ^ (r + k) = p₁.2.val := by
        rw [Nat.add_mul_div_right _ _ hbrk, Nat.div_eq_of_lt hlt1, zero_add]
      have h2 : (p₂.1.val + mid * b ^ r + p₂.2.val * b ^ (r + k)) / b ^ (r + k) = p₂.2.val := by
        rw [Nat.add_mul_div_right _ _ hbrk, Nat.div_eq_of_lt hlt2, zero_add]
      rw [← h1, ← h2, heq]
    exact Prod.ext (Fin.ext hlo) (Fin.ext hhi)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with ⟨hmlt, hmod⟩
    have hlo_lt : m % b ^ r < b ^ r := Nat.mod_lt _ (pow_pos hbpos r)
    have hhi_lt : m / b ^ (r + k) < b ^ (L - r - k) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hbpos (r + k)), ← pow_add]
      have : L - r - k + (r + k) = L := by omega
      rw [this]; exact hmlt
    refine ⟨(⟨m % b ^ r, hlo_lt⟩, ⟨m / b ^ (r + k), hhi_lt⟩), Finset.mem_univ _, ?_⟩
    dsimp only
    have h1 := Nat.mod_add_div m (b ^ r)
    have h2 := Nat.mod_add_div (m / b ^ r) (b ^ k)
    rw [hmod, Nat.div_div_eq_div_mul, ← pow_add] at h2
    have h3 : m = m % b ^ r + (mid + b ^ k * (m / b ^ (r + k))) * b ^ r := by
      calc m = m % b ^ r + b ^ r * (m / b ^ r) := h1.symm
        _ = m % b ^ r + (m / b ^ r) * b ^ r := by ring
        _ = m % b ^ r + (mid + b ^ k * (m / b ^ (r + k))) * b ^ r := by rw [← h2]
    conv_rhs => rw [h3]
    rw [pow_add]; ring

private lemma block_match_bounds (b : ℕ) (hb : 2 ≤ b) {k L : ℕ} (hk : 1 ≤ k) (hL : k ≤ L)
    (w : Fin k → Fin b) (s : ℕ → Fin b) (base : ℕ)
    (hblock : ∀ idx < wLen b L, s (base + idx) = W b hb L idx) :
    (L + 1 - k) * b ^ (L - k) ≤
      ((Finset.Ico base (base + wLen b L)).filter
        (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card ∧
    ((Finset.Ico base (base + wLen b L)).filter
        (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card ≤
      (L + 1 - k) * b ^ (L - k) + (k - 1) * b ^ L := by
  have hLpos : 0 < L := by omega
  set P : ℕ → Prop := fun idx => ∀ j : Fin k, s (base + idx + j.val) = w j
  have hcard_eq : ((Finset.Ico base (base + wLen b L)).filter
      (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card =
      ((Finset.range (wLen b L)).filter P).card := by
    symm
    refine Finset.card_bij (fun idx _ => base + idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hidx ⊢
      exact ⟨⟨by omega, by omega⟩, hidx.2⟩
    · intro a _ c _ h; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      refine ⟨i - base, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      intro j
      have : base + (i - base) = i := Nat.add_sub_cancel' hi.1.1
      rw [this]
      exact hi.2 j
  rw [hcard_eq]
  set S_int := (Finset.range (wLen b L)).filter (fun idx => idx % L + k ≤ L ∧ P idx)
  set S_bnd := (Finset.range (wLen b L)).filter (fun idx => ¬(idx % L + k ≤ L) ∧ P idx)
  have hsplit : ((Finset.range (wLen b L)).filter P).card = S_int.card + S_bnd.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext idx
      simp only [S_int, S_bnd, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro idx h1 h2
      simp only [S_int, S_bnd, Finset.mem_filter] at h1 h2
      exact h2.2.1 h1.2.1
  have hS_int : S_int.card = (L + 1 - k) * b ^ (L - k) := by
    have hbij : S_int.card =
        ((Finset.range (L + 1 - k)).biUnion (fun r =>
          ((Finset.range (b ^ L)).filter
            (fun m => ∀ j : Fin k, digitAt b hb m (r + j.val) = w j)).image
            (fun m => m * L + r))).card := by
      congr 1; ext idx
      simp only [S_int, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hidx, hr, hP⟩
        refine ⟨idx % L, by omega, idx / L, ⟨?_, ?_⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hLpos]
          simpa [wLen, mul_comm] using hidx
        · intro j
          have hlt : idx + j.val < wLen b L := by
            have h1 : idx / L < b ^ L := by
              rw [Nat.div_lt_iff_lt_mul hLpos]; simpa [wLen, mul_comm] using hidx
            have h2 : idx = L * (idx / L) + idx % L := (Nat.div_add_mod idx L).symm
            have h3 : L * (idx / L) + L ≤ L * b ^ L := by
              calc L * (idx / L) + L = L * (idx / L + 1) := by ring
                _ ≤ L * b ^ L := Nat.mul_le_mul_left L h1
            unfold wLen; omega
          have hj := hP j
          rw [add_assoc, hblock (idx + j.val) hlt] at hj
          unfold W at hj
          have hdiv : (idx + j.val) / L = idx / L := by
            have h2 : idx = idx % L + L * (idx / L) := (Nat.mod_add_div idx L).symm
            have hrew : idx + j.val = (idx % L + j.val) + L * (idx / L) := by omega
            rw [hrew, Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : (idx + j.val) % L = idx % L + j.val := by
            have h2 : idx = idx % L + L * (idx / L) := (Nat.mod_add_div idx L).symm
            have hrew : idx + j.val = (idx % L + j.val) + L * (idx / L) := by omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hdiv, hmod] at hj
          exact hj
        · have := Nat.div_add_mod idx L; ring_nf at *; omega
      · rintro ⟨r, hr, m, ⟨hm, hdig⟩, rfl⟩
        have hidx_lt : m * L + r < wLen b L := by
          unfold wLen
          calc m * L + r < m * L + L := by omega
            _ = L * (m + 1) := by ring
            _ ≤ L * b ^ L := Nat.mul_le_mul_left L hm
        have hmod_r : (m * L + r) % L = r := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        refine ⟨hidx_lt, by omega, ?_⟩
        intro j
        have hlt : m * L + r + j.val < wLen b L := by
          unfold wLen
          calc m * L + r + j.val < m * L + L := by omega
            _ = L * (m + 1) := by ring
            _ ≤ L * b ^ L := Nat.mul_le_mul_left L hm
        rw [add_assoc, hblock _ hlt]
        unfold W
        have hdiv : (m * L + r + j.val) / L = m := by
          have hrew : m * L + r + j.val = (r + j.val) + m * L := by omega
          rw [hrew, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (m * L + r + j.val) % L = r + j.val := by
          have hrew : m * L + r + j.val = (r + j.val) + m * L := by omega
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv, hmod]
        exact hdig j
    rw [hbij, Finset.card_biUnion]
    · have hsum : ∑ r ∈ Finset.range (L + 1 - k),
          (((Finset.range (b ^ L)).filter
            (fun m => ∀ j : Fin k, digitAt b hb m (r + j.val) = w j)).image
            (fun m => m * L + r)).card =
          ∑ r ∈ Finset.range (L + 1 - k), b ^ (L - k) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.card_image_of_injective _ (fun a c h => by
          have h1 : a * L = c * L := by omega
          exact Nat.eq_of_mul_eq_mul_right hLpos h1)]
        simp only [Finset.mem_range] at hr
        exact card_words_matching_at b hb (by omega) w
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro idx h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨m₁, _, rfl⟩
      rcases h2 with ⟨m₂, _, heq⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hm1 : (m₁ * L + r₁) % L = r₁ := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (m₂ * L + r₂) % L = r₂ := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [← hm1, ← heq, hm2] at hne
      exact hne rfl
  have hS_bnd : S_bnd.card ≤ (k - 1) * b ^ L := by
    have hsub : S_bnd ⊆ (Finset.range (b ^ L)).biUnion (fun m =>
        (Finset.Ico (L + 1 - k) L).image (fun r => m * L + r)) := by
      intro idx hidx
      simp only [S_bnd, Finset.mem_filter, Finset.mem_range] at hidx
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
      refine ⟨idx / L, ?_, idx % L, ⟨by omega, Nat.mod_lt _ hLpos⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hLpos]; simpa [wLen, mul_comm] using hidx.1
      · have := Nat.div_add_mod idx L; ring_nf at *; omega
    calc S_bnd.card
        ≤ ((Finset.range (b ^ L)).biUnion (fun m =>
            (Finset.Ico (L + 1 - k) L).image (fun r => m * L + r))).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Finset.range (b ^ L), ((Finset.Ico (L + 1 - k) L).image (fun r => m * L + r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range (b ^ L), (Finset.Ico (L + 1 - k) L).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = b ^ L * (L - (L + 1 - k)) := by
          rw [Finset.sum_const, Finset.card_range, Nat.card_Ico, smul_eq_mul]
      _ = (k - 1) * b ^ L := by
          have : L - (L + 1 - k) = k - 1 := by omega
          rw [this, mul_comm]
  omega

private lemma block_match_bounds_real (b : ℕ) (hb : 2 ≤ b) {k L : ℕ} (hk : 1 ≤ k) (hL : k ≤ L)
    (w : Fin k → Fin b) (s : ℕ → Fin b) (base : ℕ)
    (hblock : ∀ idx < wLen b L, s (base + idx) = W b hb L idx) :
    (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / (L : ℝ)) * (wLen b L : ℝ) ≤
      (((Finset.Ico base (base + wLen b L)).filter
        (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card : ℝ) ∧
    (((Finset.Ico base (base + wLen b L)).filter
        (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card : ℝ) ≤
      (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / (L : ℝ)) * (wLen b L : ℝ) := by
  have ⟨hlo, hhi⟩ := block_match_bounds b hb hk hL w s base hblock
  set cnt := ((Finset.Ico base (base + wLen b L)).filter
    (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card
  have hloR : ((L + 1 - k : ℕ) : ℝ) * (b : ℝ) ^ (L - k) ≤ (cnt : ℝ) := by exact_mod_cast hlo
  have hhiR : (cnt : ℝ) ≤ ((L + 1 - k : ℕ) : ℝ) * (b : ℝ) ^ (L - k) + ((k - 1 : ℕ) : ℝ) * (b : ℝ) ^ L := by
    exact_mod_cast hhi
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hbkpos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hbpos k
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hpow : (b : ℝ) ^ (L - k) = (b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (ne_of_gt hbkpos), ← pow_add, Nat.sub_add_cancel hL]
  have hwLenR : (wLen b L : ℝ) = (L : ℝ) * (b : ℝ) ^ L := by simp [wLen]
  have hsub1 : ((L + 1 - k : ℕ) : ℝ) = (L : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hsub2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have h1bk : ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hbkpos]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  constructor
  · calc (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / (L : ℝ)) * (wLen b L : ℝ)
        = (L : ℝ) * ((b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹) - (k : ℝ) * (b : ℝ) ^ L := by
          rw [hwLenR]; field_simp
      _ ≤ ((L : ℝ) + 1 - (k : ℝ)) * ((b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹) := by
          have hkb : (k : ℝ) * ((b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹) ≤ (k : ℝ) * (b : ℝ) ^ L := by
            have : (b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹ ≤ (b : ℝ) ^ L * 1 :=
              mul_le_mul_of_nonneg_left h1bk (by positivity)
            nlinarith
          have hpos : 0 ≤ (b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹ := by positivity
          linarith
      _ = ((L + 1 - k : ℕ) : ℝ) * (b : ℝ) ^ (L - k) := by rw [hsub1, hpow]
      _ ≤ (cnt : ℝ) := hloR
  · calc (cnt : ℝ) ≤ ((L + 1 - k : ℕ) : ℝ) * (b : ℝ) ^ (L - k) + ((k - 1 : ℕ) : ℝ) * (b : ℝ) ^ L := hhiR
      _ = ((L : ℝ) + 1 - (k : ℝ)) * ((b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹) + ((k : ℝ) - 1) * (b : ℝ) ^ L := by
          rw [hsub1, hsub2, hpow]
      _ ≤ (L : ℝ) * ((b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹) + (k : ℝ) * (b : ℝ) ^ L := by
          have hpos : 0 ≤ (b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹ := by positivity
          have hle : (b : ℝ) ^ L * ((b : ℝ) ^ k)⁻¹ ≤ (b : ℝ) ^ L := by
            have := mul_le_mul_of_nonneg_left h1bk (show (0 : ℝ) ≤ (b : ℝ) ^ L by positivity)
            linarith
          have hkpos : (0 : ℝ) ≤ (k : ℝ) := by positivity
          nlinarith
      _ = (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / (L : ℝ)) * (wLen b L : ℝ) := by
          rw [hwLenR]; field_simp

private def rep (b L : ℕ) : ℕ := (L + 1) * (L + 1) * b

private def phaseLen (b L : ℕ) : ℕ := rep b L * wLen b L

private def phaseStart (b j : ℕ) : ℕ := ∑ m ∈ Finset.range j, phaseLen b (m + 1)

private lemma phaseLen_pos (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (hL : 1 ≤ L) : 0 < phaseLen b L := by
  unfold phaseLen rep wLen
  have : 0 < b ^ L := pow_pos (by omega) L
  positivity

private lemma phaseStart_succ (b j : ℕ) :
    phaseStart b (j + 1) = phaseStart b j + phaseLen b (j + 1) := by
  unfold phaseStart
  rw [Finset.sum_range_succ]

private lemma phaseStart_strictMono (b : ℕ) (hb : 2 ≤ b) : StrictMono (phaseStart b) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [phaseStart_succ]
  have := phaseLen_pos b hb (j + 1) (by omega)
  omega

private lemma phaseStart_ge (b : ℕ) (hb : 2 ≤ b) (j : ℕ) : j ≤ phaseStart b j := by
  induction j with
  | zero => simp [phaseStart]
  | succ j ih =>
    rw [phaseStart_succ]
    have := phaseLen_pos b hb (j + 1) (by omega)
    omega

private lemma phaseLen_ge_next_wLen (b L : ℕ) (hL : 1 ≤ L) :
    L * wLen b (L + 1) ≤ phaseLen b L := by
  unfold phaseLen rep wLen
  rw [pow_succ']
  have : L * ((L + 1) * (b * b ^ L)) * 1 ≤ L * ((L + 1) * (b * b ^ L)) * (L + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith

private lemma phaseIdx_exists (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : ∃ j, i < phaseStart b (j + 1) :=
  ⟨i, by have := phaseStart_ge b hb (i + 1); omega⟩

private noncomputable def phaseIdx (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : ℕ :=
  Nat.find (phaseIdx_exists b hb i)

private lemma phaseIdx_spec (b : ℕ) (hb : 2 ≤ b) (i : ℕ) :
    phaseStart b (phaseIdx b hb i) ≤ i ∧ i < phaseStart b (phaseIdx b hb i + 1) := by
  have hlt : i < phaseStart b (phaseIdx b hb i + 1) := Nat.find_spec (phaseIdx_exists b hb i)
  refine ⟨?_, hlt⟩
  cases h : phaseIdx b hb i with
  | zero => simp [phaseStart]
  | succ j =>
    have hmin := Nat.find_min (phaseIdx_exists b hb i) (show j < phaseIdx b hb i by omega)
    omega

private lemma phaseIdx_eq (b : ℕ) (hb : 2 ≤ b) {i j : ℕ}
    (h1 : phaseStart b j ≤ i) (h2 : i < phaseStart b (j + 1)) :
    phaseIdx b hb i = j := by
  have ⟨a1, a2⟩ := phaseIdx_spec b hb i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : phaseStart b (phaseIdx b hb i + 1) ≤ phaseStart b j :=
      (phaseStart_strictMono b hb).monotone (by omega)
    omega
  · have hle : phaseStart b (j + 1) ≤ phaseStart b (phaseIdx b hb i) :=
      (phaseStart_strictMono b hb).monotone (by omega)
    omega

private noncomputable def baseNormal (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : Fin b :=
  let j := phaseIdx b hb i
  W b hb (j + 1) ((i - phaseStart b j) % wLen b (j + 1))

private lemma baseNormal_on_copy (b : ℕ) (hb : 2 ≤ b) (j c : ℕ) (hc : c < rep b (j + 1)) :
    ∀ idx < wLen b (j + 1),
      baseNormal b hb (phaseStart b j + c * wLen b (j + 1) + idx) = W b hb (j + 1) idx := by
  intro idx hidx
  have hge : phaseStart b j ≤ phaseStart b j + c * wLen b (j + 1) + idx := by omega
  have hlt : phaseStart b j + c * wLen b (j + 1) + idx < phaseStart b (j + 1) := by
    rw [phaseStart_succ]
    unfold phaseLen
    have : c * wLen b (j + 1) + wLen b (j + 1) ≤ rep b (j + 1) * wLen b (j + 1) := by
      calc c * wLen b (j + 1) + wLen b (j + 1)
          = (c + 1) * wLen b (j + 1) := by ring
        _ ≤ rep b (j + 1) * wLen b (j + 1) := Nat.mul_le_mul_right _ hc
    omega
  unfold baseNormal
  dsimp only
  rw [phaseIdx_eq b hb hge hlt]
  have hsub : phaseStart b j + c * wLen b (j + 1) + idx - phaseStart b j =
      idx + c * wLen b (j + 1) := by omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx]

/-- Helper: splitting a filtered `Ico` at an intermediate point. -/
private lemma card_filter_Ico_add (P : ℕ → Prop) [DecidablePred P] {a m c : ℕ}
    (h1 : a ≤ m) (h2 : m ≤ c) :
    ((Finset.Ico a c).filter P).card =
      ((Finset.Ico a m).filter P).card + ((Finset.Ico m c).filter P).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hax, hxc⟩, hP⟩
      by_cases hxm : x < m
      · exact Or.inl ⟨⟨hax, hxm⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, hxc⟩, hP⟩
    · rintro (⟨⟨hax, hxm⟩, hP⟩ | ⟨⟨hmx, hxc⟩, hP⟩)
      · exact ⟨⟨hax, by omega⟩, hP⟩
      · exact ⟨⟨by omega, hxc⟩, hP⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    omega

/-- Bounds on a sum of `q` consecutive copies of `W b hb (j + 1)` starting at `phaseStart b j`. -/
private lemma copies_match_bounds (b : ℕ) (hb : 2 ≤ b) {k j q : ℕ} (hk : 1 ≤ k) (hjk : k ≤ j + 1)
    (hq : q ≤ rep b (j + 1)) (w : Fin k → Fin b) :
    (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) ≤
      (((Finset.Ico (phaseStart b j) (phaseStart b j + q * wLen b (j + 1))).filter
        (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) ∧
    (((Finset.Ico (phaseStart b j) (phaseStart b j + q * wLen b (j + 1))).filter
        (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) ≤
      (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : q ≤ rep b (j + 1) := by omega
    have ⟨ih1, ih2⟩ := ih hq'
    have hsplit := card_filter_Ico_add
      (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)
      (a := phaseStart b j)
      (m := phaseStart b j + q * wLen b (j + 1))
      (c := phaseStart b j + (q + 1) * wLen b (j + 1))
      (by omega)
      (by have : q * wLen b (j + 1) ≤ (q + 1) * wLen b (j + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega)
    have hrew : phaseStart b j + (q + 1) * wLen b (j + 1) =
        phaseStart b j + q * wLen b (j + 1) + wLen b (j + 1) := by ring
    have ⟨hb1, hb2⟩ := block_match_bounds_real b hb hk hjk w (baseNormal b hb)
      (phaseStart b j + q * wLen b (j + 1)) (baseNormal_on_copy b hb j q (by omega))
    have hsplitR : (((Finset.Ico (phaseStart b j) (phaseStart b j + (q + 1) * wLen b (j + 1))).filter
        (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) =
        (((Finset.Ico (phaseStart b j) (phaseStart b j + q * wLen b (j + 1))).filter
          (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) +
        (((Finset.Ico (phaseStart b j + q * wLen b (j + 1))
          (phaseStart b j + q * wLen b (j + 1) + wLen b (j + 1))).filter
          (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) := by
      have hsplit' : ((Finset.Ico (phaseStart b j) (phaseStart b j + (q + 1) * wLen b (j + 1))).filter
          (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card =
          ((Finset.Ico (phaseStart b j) (phaseStart b j + q * wLen b (j + 1))).filter
            (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card +
          ((Finset.Ico (phaseStart b j + q * wLen b (j + 1))
            (phaseStart b j + q * wLen b (j + 1) + wLen b (j + 1))).filter
            (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card := by
        simpa [hrew] using hsplit
      exact_mod_cast hsplit'
    have hlen : (((q + 1) * wLen b (j + 1) : ℕ) : ℝ) =
        ((q * wLen b (j + 1) : ℕ) : ℝ) + (wLen b (j + 1) : ℝ) := by
      push_cast; ring
    rw [hsplitR, hlen]
    constructor <;> linarith

/-- Bounds on a range of phases `Ico (phaseStart b L₀) (phaseStart b j)` for `k ≤ L₀ + 1`. -/
private lemma phases_match_bounds (b : ℕ) (hb : 2 ≤ b) {k L₀ j : ℕ} (hk : 1 ≤ k)
    (hL0k : k ≤ L₀ + 1) (hL0j : L₀ ≤ j) (w : Fin k → Fin b) :
    (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
        ((phaseStart b j - phaseStart b L₀ : ℕ) : ℝ) ≤
      (((Finset.Ico (phaseStart b L₀) (phaseStart b j)).filter
        (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) ∧
    (((Finset.Ico (phaseStart b L₀) (phaseStart b j)).filter
        (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) ≤
      (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
        ((phaseStart b j - phaseStart b L₀ : ℕ) : ℝ) := by
  induction j with
  | zero =>
    have : L₀ = 0 := by omega
    subst this; simp
  | succ j ih =>
    by_cases hEq : L₀ = j + 1
    · subst hEq; simp
    · have hle : L₀ ≤ j := by omega
      have ⟨ih1, ih2⟩ := ih hle
      have hmono1 : phaseStart b L₀ ≤ phaseStart b j := (phaseStart_strictMono b hb).monotone hle
      have hmono2 : phaseStart b j ≤ phaseStart b (j + 1) :=
        (phaseStart_strictMono b hb).monotone (by omega)
      have hsplit := card_filter_Ico_add
        (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t) hmono1 hmono2
      have ⟨hc1, hc2⟩ := copies_match_bounds b hb hk (by omega) (le_refl (rep b (j + 1))) w
      have hps : phaseStart b j + rep b (j + 1) * wLen b (j + 1) = phaseStart b (j + 1) := by
        rw [phaseStart_succ]; rfl
      rw [hps] at hc1 hc2
      have hfrac : (k : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity)
        · exact_mod_cast (show 0 < L₀ + 1 by omega)
        · exact_mod_cast (show L₀ + 1 ≤ j + 1 by omega)
      have hplpos : (0 : ℝ) ≤ ((rep b (j + 1) * wLen b (j + 1) : ℕ) : ℝ) := by positivity
      have hsub : ((phaseStart b (j + 1) - phaseStart b L₀ : ℕ) : ℝ) =
          ((phaseStart b j - phaseStart b L₀ : ℕ) : ℝ) +
            ((rep b (j + 1) * wLen b (j + 1) : ℕ) : ℝ) := by
        have hnat : phaseStart b (j + 1) - phaseStart b L₀ =
            (phaseStart b j - phaseStart b L₀) + rep b (j + 1) * wLen b (j + 1) := by
          rw [phaseStart_succ]; unfold phaseLen; omega
        rw [hnat, Nat.cast_add]
      have hsplitR : (((Finset.Ico (phaseStart b L₀) (phaseStart b (j + 1))).filter
          (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) =
          (((Finset.Ico (phaseStart b L₀) (phaseStart b j)).filter
            (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) +
          (((Finset.Ico (phaseStart b j) (phaseStart b (j + 1))).filter
            (fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t)).card : ℝ) := by
        exact_mod_cast hsplit
      rw [hsplitR, hsub]
      constructor <;> nlinarith

private lemma isNormal_baseNormal (b : ℕ) (hb : 2 ≤ b) : IsNormal b (baseNormal b hb) := by
  intro k hk w
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick L₀ ≥ k with (k + 1) / (L₀ + 1) < ε / 2
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((2 * ((k : ℝ) + 1)) / ε + (k : ℝ))
  have hL0k : k ≤ L₀ + 1 := by
    have : (k : ℝ) < (L₀ : ℝ) := by
      have : (0 : ℝ) < (2 * ((k : ℝ) + 1)) / ε := by positivity
      linarith
    have : k < L₀ := by exact_mod_cast this
    omega
  have hL0_err : ((k : ℝ) + 1) / ((L₀ + 1 : ℕ) : ℝ) < ε / 2 := by
    have hpos : (0 : ℝ) < ((L₀ + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have : (2 * ((k : ℝ) + 1)) / ε < (L₀ : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have h1 : 2 * ((k : ℝ) + 1) < ε * (L₀ : ℝ) := by
      rw [div_lt_iff₀ hε] at this; linarith
    push_cast
    nlinarith
  -- Pick N₀ ≥ phaseStart b (L₀ + 1) + 1 with phaseStart b L₀ / N₀ < ε / 2
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (phaseStart b L₀ : ℝ) / ε)
  refine ⟨max (phaseStart b (L₀ + 1) + 1) (M + 1), fun N hN => ?_⟩
  have hN1 : phaseStart b (L₀ + 1) + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : M + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hA_err : (phaseStart b L₀ : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have hMN : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
    have h1 : 2 * (phaseStart b L₀ : ℝ) < ε * (M : ℝ) := by
      rw [div_lt_iff₀ hε] at hM; linarith
    nlinarith
  -- Decompose [0, N) using phase j = phaseIdx b hb N
  set j := phaseIdx b hb N with hj_def
  have ⟨hj_le, hj_lt⟩ := phaseIdx_spec b hb N
  rw [← hj_def] at hj_le hj_lt
  have hj_ge : L₀ + 1 ≤ j := by
    by_contra hlt
    have hle : phaseStart b (j + 1) ≤ phaseStart b (L₀ + 1) :=
      (phaseStart_strictMono b hb).monotone (by omega)
    omega
  set q := (N - phaseStart b j) / wLen b (j + 1) with hq_def
  have hwpos : 0 < wLen b (j + 1) := by
    unfold wLen; have := pow_pos (show 0 < b by omega) (j + 1); positivity
  have hq_le : q ≤ rep b (j + 1) := by
    have h1 : N - phaseStart b j < phaseLen b (j + 1) := by
      rw [phaseStart_succ] at hj_lt; omega
    unfold phaseLen at h1
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hwpos).mpr h1)
  set m1 := phaseStart b L₀
  set m2 := phaseStart b j
  set m3 := phaseStart b j + q * wLen b (j + 1)
  have hm12 : m1 ≤ m2 := (phaseStart_strictMono b hb).monotone (by omega)
  have hm23 : m2 ≤ m3 := by omega
  have hm3N : m3 ≤ N := by
    have hdivle : q * wLen b (j + 1) ≤ N - phaseStart b j := by
      rw [hq_def]; exact Nat.div_mul_le_self _ _
    omega
  -- Tail bound: N - m3 < wLen b (j + 1) ≤ N / (L₀ + 1)
  have htail_lt : N - m3 < wLen b (j + 1) := by
    have hrem : (N - phaseStart b j) % wLen b (j + 1) < wLen b (j + 1) := Nat.mod_lt _ hwpos
    have hdiv : wLen b (j + 1) * q + (N - phaseStart b j) % wLen b (j + 1) = N - phaseStart b j := by
      rw [hq_def]; exact Nat.div_add_mod _ _
    have : q * wLen b (j + 1) + (N - phaseStart b j) % wLen b (j + 1) = N - phaseStart b j := by
      linarith [mul_comm q (wLen b (j + 1))]
    omega
  have htail_bound : ((N - m3 : ℕ) : ℝ) ≤ (N : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by
    have h1 : j * wLen b (j + 1) ≤ phaseLen b j := by
      have := phaseLen_ge_next_wLen b j (by omega)
      simpa using this
    have h2 : phaseLen b j ≤ phaseStart b j := by
      cases hj0 : j with
      | zero => omega
      | succ j' =>
        rw [phaseStart_succ]
        omega
    have h3 : (L₀ + 1) * (N - m3) ≤ N := by
      calc (L₀ + 1) * (N - m3) ≤ j * wLen b (j + 1) :=
            Nat.mul_le_mul hj_ge (le_of_lt htail_lt)
        _ ≤ phaseLen b j := h1
        _ ≤ phaseStart b j := h2
        _ ≤ N := hj_le
    rw [le_div_iff₀ (show (0 : ℝ) < ((L₀ + 1 : ℕ) : ℝ) by positivity)]
    have h3R : ((L₀ + 1 : ℕ) : ℝ) * ((N - m3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
    linarith
  -- Split the count over [0, m1), [m1, m2), [m2, m3), [m3, N)
  set P : ℕ → Prop := fun i => ∀ t : Fin k, baseNormal b hb (i + t.val) = w t
  have hrange : Finset.range N = Finset.Ico 0 N := by ext x; simp
  rw [hrange]
  have hs1 := card_filter_Ico_add P (Nat.zero_le m1) (le_trans hm12 (le_trans hm23 hm3N))
  have hs2 := card_filter_Ico_add P hm12 (le_trans hm23 hm3N)
  have hs3 := card_filter_Ico_add P hm23 hm3N
  have htotal : ((Finset.Ico 0 N).filter P).card =
      ((Finset.Ico 0 m1).filter P).card +
      ((Finset.Ico m1 m2).filter P).card +
      ((Finset.Ico m2 m3).filter P).card +
      ((Finset.Ico m3 N).filter P).card := by omega
  have hc0_le : ((Finset.Ico 0 m1).filter P).card ≤ m1 := by
    calc ((Finset.Ico 0 m1).filter P).card ≤ (Finset.Ico 0 m1).card := Finset.card_filter_le _ _
      _ = m1 := by simp
  have hc3_le : ((Finset.Ico m3 N).filter P).card ≤ N - m3 := by
    calc ((Finset.Ico m3 N).filter P).card ≤ (Finset.Ico m3 N).card := Finset.card_filter_le _ _
      _ = N - m3 := Nat.card_Ico m3 N
  have ⟨hp1, hp2⟩ := phases_match_bounds b hb hk hL0k (j := j) (by omega) w
  have ⟨hq1, hq2⟩ := copies_match_bounds b hb hk (j := j) (by omega) hq_le w
  have hfrac_j : (k : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast (show 0 < L₀ + 1 by omega)
    · exact_mod_cast (show L₀ + 1 ≤ j + 1 by omega)
  have hqlen_nn : (0 : ℝ) ≤ ((q * wLen b (j + 1) : ℕ) : ℝ) := by positivity
  have hq1' : (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) ≤
      (((Finset.Ico m2 m3).filter P).card : ℝ) := by
    have hmul : (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) ≤
        (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hfrac_j]) hqlen_nn
    exact le_trans hmul hq1
  have hq2' : (((Finset.Ico m2 m3).filter P).card : ℝ) ≤
      (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) := by
    have hmul : (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) ≤
        (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hfrac_j]) hqlen_nn
    exact le_trans hq2 hmul
  have hsum_len : (m1 : ℝ) + ((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ) + ((N - m3 : ℕ) : ℝ) = (N : ℝ) := by
    have hnat : m1 + (m2 - m1) + q * wLen b (j + 1) + (N - m3) = N := by omega
    exact_mod_cast hnat
  have hbk_le1 : ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (pow_pos (by positivity) k)]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hbk_nn : (0 : ℝ) ≤ ((b : ℝ) ^ k)⁻¹ := by positivity
  have hmid_leN : ((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
    have h1 : (0 : ℝ) ≤ (m1 : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((N - m3 : ℕ) : ℝ) := by positivity
    linarith only [hsum_len, h1, h2]
  have hc0R : (((Finset.Ico 0 m1).filter P).card : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hc0_le
  have hc3R : (((Finset.Ico m3 N).filter P).card : ℝ) ≤ ((N - m3 : ℕ) : ℝ) := by exact_mod_cast hc3_le
  have hc0_nn : (0 : ℝ) ≤ (((Finset.Ico 0 m1).filter P).card : ℝ) := by positivity
  have hc3_nn : (0 : ℝ) ≤ (((Finset.Ico m3 N).filter P).card : ℝ) := by positivity
  have htotR : (((Finset.Ico 0 N).filter P).card : ℝ) =
      (((Finset.Ico 0 m1).filter P).card : ℝ) +
      (((Finset.Ico m1 m2).filter P).card : ℝ) +
      (((Finset.Ico m2 m3).filter P).card : ℝ) +
      (((Finset.Ico m3 N).filter P).card : ℝ) := by exact_mod_cast htotal
  rw [Real.dist_eq, abs_lt]
  have herr_sum : (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) + (1 : ℝ) / ((L₀ + 1 : ℕ) : ℝ) + (m1 : ℝ) / (N : ℝ) < ε := by
    have h1 : (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) + (1 : ℝ) / ((L₀ + 1 : ℕ) : ℝ) =
        ((k : ℝ) + 1) / ((L₀ + 1 : ℕ) : ℝ) := by ring
    linarith only [h1, hL0_err, hA_err]
  have hKL_nn : (0 : ℝ) ≤ (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by positivity
  constructor
  · -- Lower bound: cnt / N - b^{-k} > -ε
    have hlow : (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
        (((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ)) ≤
        (((Finset.Ico 0 N).filter P).card : ℝ) := by
      have hexp : (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
          (((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ)) =
          (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((m2 - m1 : ℕ) : ℝ) +
          (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) := by ring
      linarith only [htotR, hc0_nn, hc3_nn, hp1, hq1', hexp]
    have hlow2 : ((b : ℝ) ^ k)⁻¹ * (N : ℝ) -
        ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) - (m1 : ℝ) - ((N - m3 : ℕ) : ℝ) ≤
        (((Finset.Ico 0 N).filter P).card : ℝ) := by
      have hsub_eq : (((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ)) =
          (N : ℝ) - (m1 : ℝ) - ((N - m3 : ℕ) : ℝ) := by linarith only [hsum_len]
      rw [hsub_eq] at hlow
      have h1 : ((b : ℝ) ^ k)⁻¹ * ((m1 : ℝ) + ((N - m3 : ℕ) : ℝ)) ≤ (m1 : ℝ) + ((N - m3 : ℕ) : ℝ) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hbk_le1
          (show (0 : ℝ) ≤ (m1 : ℝ) + ((N - m3 : ℕ) : ℝ) by positivity)
      have h2 : ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((N : ℝ) - (m1 : ℝ) - ((N - m3 : ℕ) : ℝ)) ≤
          ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hKL_nn
        have hm1_nn : (0 : ℝ) ≤ (m1 : ℝ) := by positivity
        have hm3_nn : (0 : ℝ) ≤ ((N - m3 : ℕ) : ℝ) := by positivity
        linarith only [hm1_nn, hm3_nn]
      have hexp : (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
          ((N : ℝ) - (m1 : ℝ) - ((N - m3 : ℕ) : ℝ)) =
          ((b : ℝ) ^ k)⁻¹ * (N : ℝ) - ((b : ℝ) ^ k)⁻¹ * ((m1 : ℝ) + ((N - m3 : ℕ) : ℝ)) -
          ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((N : ℝ) - (m1 : ℝ) - ((N - m3 : ℕ) : ℝ)) := by ring
      linarith only [hlow, h1, h2, hexp]
    have hdiv : ((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) - (m1 : ℝ) / (N : ℝ) -
        ((N - m3 : ℕ) : ℝ) / (N : ℝ) ≤ (((Finset.Ico 0 N).filter P).card : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have hmul : (((b : ℝ) ^ k)⁻¹ - (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) - (m1 : ℝ) / (N : ℝ) -
          ((N - m3 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
          ((b : ℝ) ^ k)⁻¹ * (N : ℝ) - ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) -
            (m1 : ℝ) - ((N - m3 : ℕ) : ℝ) := by field_simp
      rw [hmul]; exact hlow2
    have htail_div : ((N - m3 : ℕ) : ℝ) / (N : ℝ) ≤ (1 : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have : (1 : ℝ) / ((L₀ + 1 : ℕ) : ℝ) * (N : ℝ) = (N : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by ring
      rw [this]; exact htail_bound
    linarith only [hdiv, htail_div, herr_sum]
  · -- Upper bound: cnt / N - b^{-k} < ε
    have hup : (((Finset.Ico 0 N).filter P).card : ℝ) ≤
        (m1 : ℝ) + ((N - m3 : ℕ) : ℝ) +
        (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
          (((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ)) := by
      have hexp : (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
          (((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ)) =
          (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((m2 - m1 : ℕ) : ℝ) +
          (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * ((q * wLen b (j + 1) : ℕ) : ℝ) := by ring
      linarith only [htotR, hc0R, hc3R, hp2, hq2', hexp]
    have hup2 : (((Finset.Ico 0 N).filter P).card : ℝ) ≤
        ((b : ℝ) ^ k)⁻¹ * (N : ℝ) + ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) +
        (m1 : ℝ) + ((N - m3 : ℕ) : ℝ) := by
      have hmul_le : (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) *
          (((m2 - m1 : ℕ) : ℝ) + ((q * wLen b (j + 1) : ℕ) : ℝ)) ≤
          (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hmid_leN (by positivity)
      have hexp : (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) =
          ((b : ℝ) ^ k)⁻¹ * (N : ℝ) + ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) := by ring
      linarith only [hup, hmul_le, hexp]
    have hdiv : (((Finset.Ico 0 N).filter P).card : ℝ) / (N : ℝ) ≤
        ((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) + (m1 : ℝ) / (N : ℝ) +
        ((N - m3 : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have hmul : (((b : ℝ) ^ k)⁻¹ + (k : ℝ) / ((L₀ + 1 : ℕ) : ℝ) + (m1 : ℝ) / (N : ℝ) +
          ((N - m3 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
          ((b : ℝ) ^ k)⁻¹ * (N : ℝ) + ((k : ℝ) / ((L₀ + 1 : ℕ) : ℝ)) * (N : ℝ) +
            (m1 : ℝ) + ((N - m3 : ℕ) : ℝ) := by field_simp
      rw [hmul]; exact hup2
    have htail_div : ((N - m3 : ℕ) : ℝ) / (N : ℝ) ≤ (1 : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have : (1 : ℝ) / ((L₀ + 1 : ℕ) : ℝ) * (N : ℝ) = (N : ℝ) / ((L₀ + 1 : ℕ) : ℝ) := by ring
      rw [this]; exact htail_bound
    linarith only [hdiv, htail_div, herr_sum]

/-! ### Section 2: Zero-density modification preserves normality -/

private lemma isNormal_of_zero_density (b : ℕ) (s s' : ℕ → Fin b) (isMod : ℕ → Bool)
    (hs : IsNormal b s)
    (heq : ∀ i, isMod i = false → s' i = s i)
    (hzd : Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => isMod i = true)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0)) :
    IsNormal b s' := by
  intro k hk w
  have hbase := hs k hk w
  rw [Metric.tendsto_atTop] at hbase hzd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hbase (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hzd (ε / (4 * (k : ℝ))) (by positivity)
  refine ⟨max (max N₁ N₂) k, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N + k := by
    have : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    omega
  have hNk : k ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 := hN₁ N hN1
  have h2 := hN₂ (N + k) hN2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  -- Bound difference in counts by k * modCount(N + k)
  set A := (Finset.range N).filter (fun i => ∀ j : Fin k, s (i + j.val) = w j)
  set B := (Finset.range N).filter (fun i => ∀ j : Fin k, s' (i + j.val) = w j)
  set Z := (Finset.range (N + k)).filter (fun t => isMod t = true)
  set Bad := (Finset.range N).filter (fun i => ∃ j : Fin k, isMod (i + j.val) = true)
  have hBad_card : Bad.card ≤ k * Z.card := by
    have hsub : Bad ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun j =>
        Z.image (fun t => t - j.val)) := by
      intro i hi
      simp only [Bad, Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hiN, j, hj⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Z,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨j, i + j.val, ⟨by omega, hj⟩, by omega⟩
    calc Bad.card
        ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun j => Z.image (fun t => t - j.val))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin k, (Z.image (fun t => t - j.val)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, Z.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = k * Z.card := by simp
  have hAB : A.card ≤ B.card + Bad.card := by
    have hsub : A ⊆ B ∪ Bad := by
      intro i hi
      simp only [A, B, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hi ⊢
      by_cases hbad : ∃ j : Fin k, isMod (i + j.val) = true
      · exact Or.inr ⟨hi.1, hbad⟩
      · left
        refine ⟨hi.1, fun j => ?_⟩
        have hfalse : isMod (i + j.val) = false := by
          cases hm : isMod (i + j.val)
          · rfl
          · exfalso; exact hbad ⟨j, hm⟩
        rw [heq _ hfalse]
        exact hi.2 j
    calc A.card ≤ (B ∪ Bad).card := Finset.card_le_card hsub
      _ ≤ B.card + Bad.card := Finset.card_union_le _ _
  have hBA : B.card ≤ A.card + Bad.card := by
    have hsub : B ⊆ A ∪ Bad := by
      intro i hi
      simp only [A, B, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hi ⊢
      by_cases hbad : ∃ j : Fin k, isMod (i + j.val) = true
      · exact Or.inr ⟨hi.1, hbad⟩
      · left
        refine ⟨hi.1, fun j => ?_⟩
        have hfalse : isMod (i + j.val) = false := by
          cases hm : isMod (i + j.val)
          · rfl
          · exfalso; exact hbad ⟨j, hm⟩
        rw [← heq _ hfalse]
        exact hi.2 j
    calc B.card ≤ (A ∪ Bad).card := Finset.card_le_card hsub
      _ ≤ A.card + Bad.card := Finset.card_union_le _ _
  have hdiff : |(B.card : ℝ) / (N : ℝ) - (A.card : ℝ) / (N : ℝ)| < ε / 2 := by
    have h1' : (A.card : ℝ) ≤ (B.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hAB
    have h2' : (B.card : ℝ) ≤ (A.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hBA
    have h3' : (Bad.card : ℝ) ≤ (k : ℝ) * (Z.card : ℝ) := by exact_mod_cast hBad_card
    have hNkR : ((N + k : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + k ≤ 2 * N by omega)
    have hZ_lt : (Z.card : ℝ) < ε / (4 * (k : ℝ)) * ((N + k : ℕ) : ℝ) := by
      rwa [div_lt_iff₀ (show (0 : ℝ) < ((N + k : ℕ) : ℝ) by positivity)] at h2
    have hBad_lt : (Bad.card : ℝ) < (ε / 2) * (N : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      calc (Bad.card : ℝ) ≤ (k : ℝ) * (Z.card : ℝ) := h3'
        _ < (k : ℝ) * (ε / (4 * (k : ℝ)) * ((N + k : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hZ_lt hkpos
        _ = (ε / 4) * ((N + k : ℕ) : ℝ) := by field_simp
        _ ≤ (ε / 4) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hNkR (by positivity)
        _ = (ε / 2) * (N : ℝ) := by ring
    rw [← sub_div, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos, abs_lt]
    constructor <;> linarith
  rw [Real.dist_eq] at h1 ⊢
  calc |(B.card : ℝ) / (N : ℝ) - ((b : ℝ) ^ k)⁻¹|
      = |((B.card : ℝ) / (N : ℝ) - (A.card : ℝ) / (N : ℝ)) +
          ((A.card : ℝ) / (N : ℝ) - ((b : ℝ) ^ k)⁻¹)| := by ring_nf
    _ ≤ |(B.card : ℝ) / (N : ℝ) - (A.card : ℝ) / (N : ℝ)| +
          |(A.card : ℝ) / (N : ℝ) - ((b : ℝ) ^ k)⁻¹| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff h1
    _ = ε := by ring

/-! ### Section 3: Helper lemmas for `baseDigits` and `m ^ 2 ≤ 2 ^ m` -/

private lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | m + 5, _ => by
    have ih := sq_le_two_pow (m + 4) (by omega)
    have hlin : (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := by nlinarith
    calc (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := hlin
      _ ≤ 2 * 2 ^ (m + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 5) := by rw [← pow_succ']

private lemma baseDigits_len {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (baseDigits b n).length = Nat.log b n + 1 := by
  unfold baseDigits
  rw [if_neg (by omega), List.length_reverse]
  exact Nat.length_digits b n (by omega) (by omega)

private lemma baseDigits_getElem {b n j : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hj : j < (baseDigits b n).length) :
    (baseDigits b n)[j] = (n / b ^ (Nat.log b n - j)) % b := by
  have hlen : (Nat.digits b n).length = Nat.log b n + 1 :=
    Nat.length_digits b n (by omega) (by omega)
  have hj' : j < (Nat.digits b n).reverse.length := by
    simpa [baseDigits, show n ≠ 0 by omega] using hj
  have hidx : (Nat.digits b n).length - 1 - j < (Nat.digits b n).length := by
    rw [List.length_reverse] at hj'; omega
  have h1 : (baseDigits b n)[j] = (Nat.digits b n)[(Nat.digits b n).length - 1 - j] := by
    simp only [baseDigits, show n ≠ 0 by omega, ↓reduceIte, List.getElem_reverse]
  rw [h1]
  have h2 : (Nat.digits b n)[(Nat.digits b n).length - 1 - j] =
      (Nat.digits b n).getD ((Nat.digits b n).length - 1 - j) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  rw [h2, Nat.getD_digits n _ hb, hlen]
  simp only [Nat.add_sub_cancel]

private lemma baseDigits_head_ne_zero {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (h0 : 0 < (baseDigits b n).length) :
    (baseDigits b n)[0] ≠ 0 := by
  rw [baseDigits_getElem hb hn h0, Nat.sub_zero]
  have hle : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b (by omega)
  have hlt : n < b ^ (Nat.log b n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hq1 : 1 ≤ n / b ^ Nat.log b n := (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr (by simpa using hle)
  have hq2 : n / b ^ Nat.log b n < b := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ']
    simpa [pow_succ, mul_comm] using hlt
  rw [Nat.mod_eq_of_lt hq2]
  omega

/-! ### Section 4: Part 2 — Normal sequence with infinitely many self-prefixes -/

private def pos2 (b m : ℕ) : ℕ := b ^ (2 ^ m)

private lemma pos2_step_lt {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    pos2 b m + 2 ^ m + 1 < pos2 b (m + 1) := by
  unfold pos2
  have hpow : b ^ (2 ^ (m + 1)) = b ^ (2 ^ m) * b ^ (2 ^ m) := by
    rw [← pow_add, pow_succ]; ring_nf
  rw [hpow]
  have hx : 4 ≤ b ^ (2 ^ m) := by
    have h1 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) h1
  have hlt : 2 ^ m < b ^ (2 ^ m) := Nat.lt_pow_self (by omega)
  nlinarith

private lemma pos2_strictMono {b : ℕ} (hb : 2 ≤ b) : StrictMono (fun m => pos2 b (m + 1)) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h1 := pos2_step_lt hb (show 1 ≤ m + 1 by omega)
  have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  omega

private lemma pos2_disjoint {b m₁ m₂ i : ℕ} (hb : 2 ≤ b) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h1 : pos2 b m₁ ≤ i ∧ i < pos2 b m₁ + 2 ^ m₁ + 1)
    (h2 : pos2 b m₂ ≤ i ∧ i < pos2 b m₂ + 2 ^ m₂ + 1) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := pos2_step_lt hb hm₁
    have hmono : pos2 b (m₁ + 1) ≤ pos2 b m₂ := by
      unfold pos2
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hlt)
    omega
  · have hstep := pos2_step_lt hb hm₂
    have hmono : pos2 b (m₂ + 1) ≤ pos2 b m₁ := by
      unfold pos2
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hgt)
    omega

private def isMod2 (b i : ℕ) : Bool :=
  (List.range (i + 1)).any (fun m => decide (1 ≤ m ∧ pos2 b m ≤ i ∧ i < pos2 b m + 2 ^ m + 1))

private def isStart2 (b i : ℕ) : Bool :=
  (List.range (i + 1)).any (fun m => decide (1 ≤ m ∧ i = pos2 b m))

private noncomputable def seq2 (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : Fin b :=
  if isStart2 b i then ⟨1, by omega⟩
  else if isMod2 b i then ⟨0, by omega⟩
  else baseNormal b hb i

private lemma seq2_hasSelfPrefix {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    HasSelfPrefix b (seq2 b hb) (pos2 b m) := by
  have hpos_ge1 : 1 ≤ pos2 b m := Nat.one_le_pow _ _ (by omega)
  have hlog : Nat.log b (pos2 b m) = 2 ^ m := Nat.log_pow (by omega) (2 ^ m)
  have hlen : (baseDigits b (pos2 b m)).length = 2 ^ m + 1 := by
    rw [baseDigits_len hb hpos_ge1, hlog]
  intro j hj
  rw [baseDigits_getElem hb hpos_ge1 hj, hlog]
  rw [hlen] at hj
  have hm_le : m < pos2 b m + j + 1 := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m < b ^ (2 ^ m) := Nat.lt_pow_self (by omega)
    unfold pos2; omega
  by_cases hj0 : j = 0
  · subst hj0
    rw [add_zero, Nat.sub_zero]
    have hdiv1 : pos2 b m / b ^ (2 ^ m) = 1 := Nat.div_self hpos_ge1
    rw [hdiv1, Nat.mod_eq_of_lt (by omega)]
    have hst : isStart2 b (pos2 b m) = true := by
      unfold isStart2
      rw [List.any_eq_true]
      exact ⟨m, List.mem_range.mpr (by omega), decide_eq_true ⟨hm, rfl⟩⟩
    unfold seq2
    rw [hst]
    rfl
  · have hjpos : 1 ≤ j := by omega
    have hdiv : pos2 b m / b ^ (2 ^ m - j) = b ^ j := by
      unfold pos2
      have hpow : b ^ (2 ^ m) = b ^ j * b ^ (2 ^ m - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_cancel _ (pow_pos (by omega) _)]
    have hmod : b ^ j % b = 0 := by
      rw [← Nat.sub_add_cancel hjpos, pow_succ, Nat.mul_mod_left]
    rw [hdiv, hmod]
    have hno_eq : isStart2 b (pos2 b m + j) = false := by
      unfold isStart2
      rw [List.any_eq_false]
      intro m' hm'
      rw [decide_eq_true_eq]
      rintro ⟨hm'1, heq⟩
      have h2m' : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by omega)
      have hm_eq : m = m' := pos2_disjoint (i := pos2 b m + j) hb hm hm'1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      subst hm_eq; omega
    have hmod2 : isMod2 b (pos2 b m + j) = true := by
      unfold isMod2
      rw [List.any_eq_true]
      exact ⟨m, List.mem_range.mpr hm_le, decide_eq_true ⟨hm, by omega, by omega⟩⟩
    unfold seq2
    rw [hno_eq, hmod2]
    rfl

private lemma isMod2_zero_density {b : ℕ} (hb : 2 ≤ b) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => isMod2 b i = true)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := exists_nat_gt (6 / ε)
  have hCpos : 1 ≤ C := by
    have : (0 : ℝ) < 6 / ε := by positivity
    have : (0 : ℝ) < (C : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨max 16 (C * C), fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hNCC : C * C ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set L := Nat.log 2 N
  have hL4 : 4 ≤ L := by
    have : 2 ^ 4 ≤ N := by norm_num; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hLsq : L ^ 2 ≤ N := by
    calc L ^ 2 ≤ 2 ^ L := sq_le_two_pow L hL4
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hCL : C * L ≤ N := by
    by_contra hlt
    have h1 : (C * L) ^ 2 ≤ N ^ 2 := by
      calc (C * L) ^ 2 = C * C * L ^ 2 := by ring
        _ ≤ N * N := Nat.mul_le_mul hNCC hLsq
        _ = N ^ 2 := by ring
    nlinarith
  set K := Nat.log 2 L + 1
  have hsub : (Finset.range N).filter (fun i => isMod2 b i = true) ⊆
      (Finset.Ico 1 K).biUnion (fun m => Finset.Ico (pos2 b m) (pos2 b m + 2 ^ m + 1)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, isMod2, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at hi
    rcases hi with ⟨hiN, m, _, hm1, hlo, hhi⟩
    have h2m_le : 2 ^ m ≤ L := by
      have hpow : 2 ^ (2 ^ m) ≤ N := by
        calc 2 ^ (2 ^ m) ≤ b ^ (2 ^ m) := Nat.pow_le_pow_left hb _
          _ = pos2 b m := rfl
          _ ≤ i := hlo
          _ ≤ N := le_of_lt hiN
      exact Nat.le_log_of_pow_le (by norm_num) hpow
    have hm_lt : m < K := by
      have : m ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by norm_num) h2m_le
      omega
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    exact ⟨m, ⟨hm1, hm_lt⟩, hlo, hhi⟩
  have hcard : ((Finset.range N).filter (fun i => isMod2 b i = true)).card ≤ 6 * L := by
    have hsum_pow : ∀ t : ℕ, ∑ m ∈ Finset.range t, (2 ^ m + 1) ≤ 3 * 2 ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
        omega
    have h2K : 2 ^ K ≤ 2 * L := by
      have : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
      change 2 ^ (Nat.log 2 L + 1) ≤ 2 * L
      rw [pow_succ']
      omega
    calc ((Finset.range N).filter (fun i => isMod2 b i = true)).card
        ≤ ((Finset.Ico 1 K).biUnion (fun m => Finset.Ico (pos2 b m) (pos2 b m + 2 ^ m + 1))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Finset.Ico 1 K, (Finset.Ico (pos2 b m) (pos2 b m + 2 ^ m + 1)).card :=
          Finset.card_biUnion_le
      _ = ∑ m ∈ Finset.Ico 1 K, (2 ^ m + 1) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Nat.card_Ico, add_assoc, Nat.add_sub_cancel_left]
      _ ≤ ∑ m ∈ Finset.range K, (2 ^ m + 1) := by
          apply Finset.sum_le_sum_of_subset
          intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; exact hx.2
      _ ≤ 3 * 2 ^ K := hsum_pow K
      _ ≤ 6 * L := by omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have hcardR : (((Finset.range N).filter (fun i => isMod2 b i = true)).card : ℝ) ≤ 6 * (L : ℝ) := by
    exact_mod_cast hcard
  have hCLR : (C : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hCL
  have hC_gt : 6 < ε * (C : ℝ) := by rw [div_lt_iff₀ hε] at hC; linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  nlinarith

/-! ### Section 5: Part 1 — Normal sequence with NO self-prefixes -/

private def stepL (L : ℕ) : ℕ := L / 4

private def rLen (b L : ℕ) : ℕ := Nat.log b (2 * L) + 2

private lemma eight_mul_add_lt_pow : ∀ q : ℕ, 8 ≤ q → 8 * q + 6 < 2 ^ (q - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, h => by omega
  | 8, _ => by decide
  | q + 9, _ => by
    have ih := eight_mul_add_lt_pow (q + 8) (by omega)
    have hsub : q + 9 - 1 = (q + 8 - 1) + 1 := by omega
    rw [hsub, pow_succ']
    omega

private lemma rLen_le_stepL {b L : ℕ} (hb : 2 ≤ b) (hL : 32 ≤ L) : rLen b L ≤ stepL L := by
  unfold rLen stepL
  have hlog_le : Nat.log b (2 * L) ≤ Nat.log 2 (2 * L) := Nat.log_anti_left (by norm_num) hb
  have hq : 8 ≤ L / 4 := by omega
  have hpow := eight_mul_add_lt_pow (L / 4) hq
  have hlt : 2 * L < 2 ^ (L / 4 - 1) := by omega
  have hlog2 : Nat.log 2 (2 * L) < L / 4 - 1 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
  omega

private lemma two_mul_lt_pow_rLen {b L : ℕ} (hb : 2 ≤ b) :
    2 * L < b ^ rLen b L := by
  unfold rLen
  have h1 : 2 * L < b ^ (Nat.log b (2 * L) + 1) := Nat.lt_pow_succ_log_self (by omega) (2 * L)
  have h2 : b ^ (Nat.log b (2 * L) + 1) ≤ b ^ (Nat.log b (2 * L) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma exists_avoiding_word (b : ℕ) (hb : 2 ≤ b) (L M P : ℕ)
    (hL : 32 ≤ L) (hM : b ^ (L - 1) ≤ M) (hMP : M < P) (hPb : P ≤ b ^ L)
    (hlen : P - M ≤ stepL L + rLen b L) :
    ∃ w : Fin (rLen b L) → Fin b,
      ∀ n, M ≤ n → n < P →
        ∃ u : Fin (rLen b L),
          ∃ hlt : (P - n) + u.val < (baseDigits b n).length,
            (baseDigits b n)[(P - n) + u.val] ≠ (w u).val := by
  set r := rLen b L with hr_def
  have hr_le : r ≤ stepL L := rLen_le_stepL hb hL
  have h2L : 2 * L < b ^ r := two_mul_lt_pow_rLen hb
  have hbrpos : 0 < b ^ r := pow_pos (by omega) r
  set q₀ := M / b ^ r
  let wordOf : ℕ → ℕ → (Fin r → Fin b) := fun q off u =>
    ⟨(q / b ^ (L - 1 - r - (off + u.val))) % b, Nat.mod_lt _ (by omega)⟩
  set Offs := Finset.Ico 1 (stepL L + r + 1)
  set Forb : Finset (Fin r → Fin b) := Offs.image (wordOf q₀) ∪ Offs.image (wordOf (q₀ + 1))
  have hForb_card : Forb.card < (Finset.univ : Finset (Fin r → Fin b)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin r → Fin b)).card = b ^ r := by
      simp [Fintype.card_fin]
    have hcard_forb : Forb.card ≤ 2 * (stepL L + r) := by
      calc Forb.card
          ≤ (Offs.image (wordOf q₀)).card + (Offs.image (wordOf (q₀ + 1))).card :=
            Finset.card_union_le _ _
        _ ≤ Offs.card + Offs.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * (stepL L + r) := by
            have : Offs.card = stepL L + r := by unfold Offs; rw [Nat.card_Ico]; omega
            omega
    have hstep : stepL L = L / 4 := rfl
    rw [hcard_univ]
    omega
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_card
  refine ⟨w, fun n hMn hnP => ?_⟩
  have hn1 : 1 ≤ n := by
    have : 1 ≤ b ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hlogn : Nat.log b n = L - 1 := by
    apply le_antisymm
    · have : Nat.log b n < L := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by omega)
      omega
    · exact Nat.le_log_of_pow_le (by omega) (by omega)
  have hdiglen : (baseDigits b n).length = L := by
    rw [baseDigits_len hb hn1, hlogn]; omega
  -- Show n / b^r ∈ {q₀, q₀ + 1}
  have hqn : n / b ^ r = q₀ ∨ n / b ^ r = q₀ + 1 := by
    have h1 : q₀ ≤ n / b ^ r := Nat.div_le_div_right hMn
    have hstep : stepL L = L / 4 := rfl
    have h2 : n < M + b ^ r := by omega
    have h3 : n / b ^ r ≤ q₀ + 1 := by
      have : (M + b ^ r) / b ^ r = q₀ + 1 := by
        rw [Nat.add_div_right _ hbrpos]
      have : n / b ^ r ≤ (M + b ^ r) / b ^ r := Nat.div_le_div_right (le_of_lt h2)
      omega
    omega
  -- Hence wordOf (n / b^r) (P - n) ∈ Forb, so ≠ w
  have hoff_mem : P - n ∈ Offs := by
    unfold Offs; simp only [Finset.mem_Ico]; omega
  have hmem_forb : wordOf (n / b ^ r) (P - n) ∈ Forb := by
    unfold Forb
    rcases hqn with hq | hq <;> rw [hq]
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hoff_mem)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hoff_mem)
  have hne : wordOf (n / b ^ r) (P - n) ≠ w := fun heq => hw_not (heq ▸ hmem_forb)
  have hex : ∃ u : Fin r, wordOf (n / b ^ r) (P - n) u ≠ w u := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨u, hu⟩
  have hstep : stepL L = L / 4 := rfl
  have hlt : (P - n) + u.val < (baseDigits b n).length := by
    rw [hdiglen]; have := u.isLt; omega
  refine ⟨u, hlt, ?_⟩
  rw [baseDigits_getElem hb hn1 hlt, hlogn]
  have hge_r : r ≤ L - 1 - ((P - n) + u.val) := by have := u.isLt; omega
  have hpow : b ^ (L - 1 - ((P - n) + u.val)) =
      b ^ r * b ^ (L - 1 - r - ((P - n) + u.val)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul]
  intro heq
  apply hu
  ext
  exact heq

private def numOrd (b L : ℕ) : ℕ := (b ^ L - b ^ (L - 1) - rLen b L) / stepL L

private def mLast (b L : ℕ) : ℕ := b ^ (L - 1) + numOrd b L * stepL L

private lemma mLast_bounds {b L : ℕ} (hb : 2 ≤ b) (hL : 32 ≤ L) :
    b ^ (L - 1) ≤ mLast b L ∧
    mLast b L + rLen b L ≤ b ^ L ∧
    b ^ L < mLast b L + stepL L + rLen b L := by
  have hstep_pos : 0 < stepL L := by unfold stepL; omega
  have hpow_ge : b ^ (L - 1) + rLen b L ≤ b ^ L := by
    have h1 : b ^ L = b * b ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
    have h2 : L ≤ 2 ^ (L - 1) := by
      have h3 := eight_mul_add_lt_pow (L / 4) (by omega)
      have h4 : 2 ^ (L / 4 - 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h3 : 2 ^ (L - 1) ≤ b ^ (L - 1) := Nat.pow_le_pow_left hb _
    have h4 : rLen b L ≤ stepL L := rLen_le_stepL hb hL
    have h5 : stepL L ≤ L := by unfold stepL; omega
    nlinarith
  have hdiv_le : numOrd b L * stepL L ≤ b ^ L - b ^ (L - 1) - rLen b L :=
    Nat.div_mul_le_self _ _
  have hdiv_gt : b ^ L - b ^ (L - 1) - rLen b L < (numOrd b L + 1) * stepL L := by
    have := Nat.lt_mul_div_succ (b ^ L - b ^ (L - 1) - rLen b L) hstep_pos
    unfold numOrd; nlinarith
  have hsub_add : b ^ L - b ^ (L - 1) - rLen b L + b ^ (L - 1) + rLen b L = b ^ L := by omega
  unfold mLast
  refine ⟨by omega, by omega, ?_⟩
  nlinarith

private noncomputable def ordWord (b : ℕ) (hb : 2 ≤ b) (L t : ℕ) : Fin (rLen b L) → Fin b :=
  if h : 32 ≤ L ∧ t < numOrd b L then
    Classical.choose (exists_avoiding_word b hb L
      (b ^ (L - 1) + t * stepL L)
      (b ^ (L - 1) + (t + 1) * stepL L)
      h.1
      (by omega)
      (by
        have hstep : 1 ≤ stepL L := by unfold stepL; omega
        have hmul : (t + 1) * stepL L = t * stepL L + stepL L := by ring
        omega)
      (by
        have ⟨_, h2, _⟩ := mLast_bounds hb h.1
        unfold mLast at h2
        have hle : (t + 1) * stepL L ≤ numOrd b L * stepL L :=
          Nat.mul_le_mul_right _ h.2
        omega)
      (by
        have : b ^ (L - 1) + (t + 1) * stepL L - (b ^ (L - 1) + t * stepL L) = stepL L := by
          have : (t + 1) * stepL L = t * stepL L + stepL L := by ring
          omega
        omega))
  else fun _ => ⟨0, by omega⟩

private noncomputable def endWord (b : ℕ) (hb : 2 ≤ b) (L : ℕ) : Fin (rLen b L) → Fin b :=
  if h : 32 ≤ L then
    Classical.choose (exists_avoiding_word b hb L (mLast b L) (b ^ L)
      h
      (mLast_bounds hb h).1
      (by
        have ⟨_, h2, _⟩ := mLast_bounds hb h
        have hrpos : 1 ≤ rLen b L := by unfold rLen; omega
        omega)
      (le_refl _)
      (by have ⟨_, _, h3⟩ := mLast_bounds hb h; omega))
  else fun _ => ⟨0, by omega⟩

private noncomputable def seq1At (b : ℕ) (hb : 2 ≤ b) (L i : ℕ) (hge : b ^ (L - 1) ≤ i) : Fin b :=
  if h1 : 33 ≤ L ∧ i < b ^ (L - 1) + rLen b (L - 1) then
    endWord b hb (L - 1) ⟨i - b ^ (L - 1), by omega⟩
  else if h2 : 1 ≤ (i - b ^ (L - 1)) / stepL L ∧
      (i - b ^ (L - 1)) / stepL L ≤ numOrd b L ∧
      (i - b ^ (L - 1)) % stepL L < rLen b L then
    ordWord b hb L ((i - b ^ (L - 1)) / stepL L - 1) ⟨(i - b ^ (L - 1)) % stepL L, h2.2.2⟩
  else
    baseNormal b hb i

private lemma seq1At_congr {b L₁ L₂ i : ℕ} {hb : 2 ≤ b}
    {h1 : b ^ (L₁ - 1) ≤ i} {h2 : b ^ (L₂ - 1) ≤ i} (hL : L₁ = L₂) :
    seq1At b hb L₁ i h1 = seq1At b hb L₂ i h2 := by
  subst hL; rfl

private noncomputable def seq1 (b : ℕ) (hb : 2 ≤ b) (i : ℕ) : Fin b :=
  if hi0 : i = 0 then ⟨1, by omega⟩
  else if i < b ^ 31 then ⟨0, by omega⟩
  else
    seq1At b hb (Nat.log b i + 1) i (by
      rw [Nat.add_sub_cancel]
      exact Nat.pow_log_le_self b hi0)

private def isMod1 (b i : ℕ) : Bool :=
  if i < b ^ 31 then true
  else
    let L := Nat.log b i + 1
    decide (i < b ^ (L - 1) + rLen b (L - 1) ∨ (i - b ^ (L - 1)) % stepL L < rLen b L)

private lemma seq1_eq_baseNormal_of_not_mod {b i : ℕ} (hb : 2 ≤ b) (h : isMod1 b i = false) :
    seq1 b hb i = baseNormal b hb i := by
  unfold isMod1 at h
  by_cases hlt : i < b ^ 31
  · rw [if_pos hlt] at h; exact absurd h (by decide)
  · rw [if_neg hlt] at h
    simp only [decide_eq_false_iff_not, not_or] at h
    have hi0 : i ≠ 0 := by
      have : 1 ≤ b ^ 31 := Nat.one_le_pow _ _ (by omega)
      omega
    unfold seq1 seq1At
    rw [dif_neg hi0, if_neg hlt]
    rw [dif_neg (fun hc => h.1 hc.2), dif_neg (fun hc => h.2 hc.2.2)]

private lemma seq1_no_selfPrefix {b : ℕ} (hb : 2 ≤ b) : ∀ n : ℕ, ¬ HasSelfPrefix b (seq1 b hb) n := by
  intro n hsp
  by_cases hn0 : n = 0
  · subst hn0
    have h0 := hsp 0 (by simp [baseDigits])
    simp only [add_zero, baseDigits, ↓reduceIte, List.getElem_cons_zero] at h0
    unfold seq1 at h0
    simp only [↓reduceDIte] at h0
    omega
  · by_cases hn31 : n < b ^ 31
    · have h0 := hsp 0 (by rw [baseDigits_len hb (by omega)]; omega)
      rw [add_zero] at h0
      have hne := baseDigits_head_ne_zero (n := n) hb (by omega) (by rw [baseDigits_len hb (by omega)]; omega)
      unfold seq1 at h0
      rw [dif_neg hn0, if_pos hn31] at h0
      exact hne h0.symm
    · -- Scale L = Nat.log b n + 1 ≥ 32
      set L := Nat.log b n + 1 with hL_def
      have hL32 : 32 ≤ L := by
        have : 31 ≤ Nat.log b n := Nat.le_log_of_pow_le (by omega) (by omega)
        omega
      have hn_lo : b ^ (L - 1) ≤ n := by
        have : L - 1 = Nat.log b n := by omega
        rw [this]; exact Nat.pow_log_le_self b hn0
      have hn_hi : n < b ^ L := Nat.lt_pow_succ_log_self (by omega) n
      have hstep_pos : 0 < stepL L := by unfold stepL; omega
      have hr_le : rLen b L ≤ stepL L := rLen_le_stepL hb hL32
      by_cases hord : n < mLast b L
      · -- Covered by ordinary barrier t = (n - b^(L-1)) / stepL L < numOrd b L
        set t := (n - b ^ (L - 1)) / stepL L
        have ht_lt : t < numOrd b L := by
          rw [Nat.div_lt_iff_lt_mul hstep_pos]
          unfold mLast at hord; omega
        set M := b ^ (L - 1) + t * stepL L
        set P := b ^ (L - 1) + (t + 1) * stepL L
        have hMn : M ≤ n := by
          have := Nat.div_mul_le_self (n - b ^ (L - 1)) (stepL L)
          unfold M t; omega
        have hnP : n < P := by
          have h1 := Nat.lt_mul_div_succ (n - b ^ (L - 1)) hstep_pos
          have h2 : b ^ (L - 1) + (n - b ^ (L - 1)) = n := by omega
          unfold P t; nlinarith
        have hspec := Classical.choose_spec (exists_avoiding_word b hb L M P hL32
          (by unfold M; omega)
          (by unfold M P; nlinarith)
          (by
            have ⟨_, h2, _⟩ := mLast_bounds hb hL32
            unfold mLast at h2
            have hle : (t + 1) * stepL L ≤ numOrd b L * stepL L :=
              Nat.mul_le_mul_right _ ht_lt
            unfold P; omega)
          (by
            have : P - M = stepL L := by
              unfold M P
              have : (t + 1) * stepL L = t * stepL L + stepL L := by ring
              omega
            omega))
        obtain ⟨u, hlt, hne⟩ := hspec n hMn hnP
        have hmatch := hsp ((P - n) + u.val) hlt
        have hpos_eq : n + ((P - n) + u.val) = P + u.val := by omega
        rw [hpos_eq] at hmatch
        have hPu_lo : b ^ (L - 1) ≤ P + u.val := by unfold P; omega
        have hPu_hi : P + u.val < b ^ L := by
          have ⟨_, h2, _⟩ := mLast_bounds hb hL32
          unfold mLast at h2
          have hle : (t + 1) * stepL L ≤ numOrd b L * stepL L := Nat.mul_le_mul_right _ ht_lt
          have := u.isLt
          unfold P; omega
        have hPu_ge31 : ¬ (P + u.val < b ^ 31) := by
          have : b ^ 31 ≤ b ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hPu_ne0 : P + u.val ≠ 0 := by
          have : 1 ≤ b ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
          omega
        have hlogPu : Nat.log b (P + u.val) + 1 = L := by
          have h1 : L - 1 ≤ Nat.log b (P + u.val) := Nat.le_log_of_pow_le (by omega) hPu_lo
          have h2 : Nat.log b (P + u.val) < L :=
            (Nat.log_lt_iff_lt_pow (by omega) hPu_ne0).mpr hPu_hi
          omega
        have hnot_end : ¬ (33 ≤ L ∧ P + u.val < b ^ (L - 1) + rLen b (L - 1)) := by
          rintro ⟨hL33, hlt_end⟩
          have hr_prev : rLen b (L - 1) ≤ stepL L := by
            have h1 : rLen b (L - 1) ≤ stepL (L - 1) := rLen_le_stepL hb (by omega)
            have h2 : stepL (L - 1) ≤ stepL L := Nat.div_le_div_right (by omega)
            omega
          have hge_step : b ^ (L - 1) + stepL L ≤ P := by
            unfold P
            have h1 : stepL L = 1 * stepL L := (one_mul _).symm
            have h2 : 1 * stepL L ≤ (t + 1) * stepL L :=
              Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le t))
            omega
          omega
        have hsubPu : P + u.val - b ^ (L - 1) = u.val + (t + 1) * stepL L := by
          unfold P; omega
        have hdivPu : (P + u.val - b ^ (L - 1)) / stepL L = t + 1 := by
          rw [hsubPu, Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt (by have := u.isLt; omega),
              zero_add]
        have hmodPu : (P + u.val - b ^ (L - 1)) % stepL L = u.val := by
          rw [hsubPu, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
        have hseq : seq1 b hb (P + u.val) = ordWord b hb L t u := by
          unfold seq1
          rw [dif_neg hPu_ne0, if_neg hPu_ge31]
          rw [seq1At_congr (h2 := hPu_lo) hlogPu]
          unfold seq1At
          have hcond2 : 1 ≤ (P + u.val - b ^ (L - 1)) / stepL L ∧
              (P + u.val - b ^ (L - 1)) / stepL L ≤ numOrd b L ∧
              (P + u.val - b ^ (L - 1)) % stepL L < rLen b L := by
            rw [hdivPu, hmodPu]; exact ⟨Nat.succ_pos t, ht_lt, u.isLt⟩
          rw [dif_neg hnot_end, dif_pos hcond2]
          have hteq : (P + u.val - b ^ (L - 1)) / stepL L - 1 = t := by rw [hdivPu]; omega
          have hueq : (⟨(P + u.val - b ^ (L - 1)) % stepL L, hcond2.2.2⟩ : Fin (rLen b L)) = u :=
            Fin.ext hmodPu
          rw [hteq, hueq]
        have hord_eq : ordWord b hb L t = Classical.choose (exists_avoiding_word b hb L M P hL32
          (by unfold M; omega)
          (by unfold M P; nlinarith)
          (by
            have ⟨_, h2, _⟩ := mLast_bounds hb hL32
            unfold mLast at h2
            have hle : (t + 1) * stepL L ≤ numOrd b L * stepL L :=
              Nat.mul_le_mul_right _ ht_lt
            unfold P; omega)
          (by
            have : P - M = stepL L := by
              unfold M P
              have : (t + 1) * stepL L = t * stepL L + stepL L := by ring
              omega
            omega)) := by
          unfold ordWord
          rw [dif_pos ⟨hL32, ht_lt⟩]
        rw [hseq, hord_eq] at hmatch
        exact hne hmatch.symm
      · -- Covered by end barrier at b^L
        have hMn : mLast b L ≤ n := by omega
        have hspec := Classical.choose_spec (exists_avoiding_word b hb L (mLast b L) (b ^ L)
          hL32
          (mLast_bounds hb hL32).1
          (by
            have ⟨_, h2, _⟩ := mLast_bounds hb hL32
            have hrpos : 1 ≤ rLen b L := by unfold rLen; omega
            omega)
          (le_refl _)
          (by have ⟨_, _, h3⟩ := mLast_bounds hb hL32; omega))
        obtain ⟨u, hlt, hne⟩ := hspec n hMn hn_hi
        have hmatch := hsp ((b ^ L - n) + u.val) hlt
        have hpos_eq : n + ((b ^ L - n) + u.val) = b ^ L + u.val := by omega
        rw [hpos_eq] at hmatch
        have hbu_lo : b ^ L ≤ b ^ L + u.val := by omega
        have hbu_hi : b ^ L + u.val < b ^ (L + 1) := by
          have h1 : b ^ (L + 1) = b * b ^ L := pow_succ' b L
          have h2 : L < b ^ L := Nat.lt_pow_self (by omega)
          have h3 : rLen b L ≤ L := by have := rLen_le_stepL hb hL32; unfold stepL at this; omega
          have := u.isLt
          nlinarith
        have hbu_ge31 : ¬ (b ^ L + u.val < b ^ 31) := by
          have : b ^ 31 ≤ b ^ L := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hbu_ne0 : b ^ L + u.val ≠ 0 := by
          have : 1 ≤ b ^ L := Nat.one_le_pow _ _ (by omega)
          omega
        have hlogbu : Nat.log b (b ^ L + u.val) + 1 = L + 1 := by
          have h1 : L ≤ Nat.log b (b ^ L + u.val) := Nat.le_log_of_pow_le (by omega) hbu_lo
          have h2 : Nat.log b (b ^ L + u.val) < L + 1 :=
            (Nat.log_lt_iff_lt_pow (by omega) hbu_ne0).mpr hbu_hi
          omega
        have hseq : seq1 b hb (b ^ L + u.val) = endWord b hb L u := by
          unfold seq1
          rw [dif_neg hbu_ne0, if_neg hbu_ge31]
          rw [seq1At_congr (h2 := by rw [Nat.add_sub_cancel]; exact hbu_lo) hlogbu]
          unfold seq1At
          rw [dif_pos ⟨by omega, by have := u.isLt; simp only [Nat.add_sub_cancel]; omega⟩]
          congr 1
          exact Fin.ext (Nat.add_sub_cancel_left (b ^ L) u.val)
        have hend_eq : endWord b hb L = Classical.choose (exists_avoiding_word b hb L (mLast b L) (b ^ L)
          hL32
          (mLast_bounds hb hL32).1
          (by
            have ⟨_, h2, _⟩ := mLast_bounds hb hL32
            have hrpos : 1 ≤ rLen b L := by unfold rLen; omega
            omega)
          (le_refl _)
          (by have ⟨_, _, h3⟩ := mLast_bounds hb hL32; omega)) := by
          unfold endWord
          rw [dif_pos hL32]
        rw [hseq, hend_eq] at hmatch
        exact hne hmatch.symm

/-- Counting elements `x < D` with `x % s < r`. -/
private lemma card_mod_lt (D s r : ℕ) :
    ((Finset.range D).filter (fun x => x % s < r)).card ≤ (D / s + 1) * r := by
  have hsub : (Finset.range D).filter (fun x => x % s < r) ⊆
      (Finset.range (D / s + 1)).biUnion (fun q => (Finset.range r).image (fun u => q * s + u)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨x / s, ?_, x % s, hx.2, ?_⟩
    · have : x / s ≤ D / s := Nat.div_le_div_right (le_of_lt hx.1)
      omega
    · have := Nat.div_add_mod x s; nlinarith
  calc ((Finset.range D).filter (fun x => x % s < r)).card
      ≤ ((Finset.range (D / s + 1)).biUnion (fun q => (Finset.range r).image (fun u => q * s + u))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.range (D / s + 1), ((Finset.range r).image (fun u => q * s + u)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (D / s + 1), (Finset.range r).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (D / s + 1) * r := by simp

private lemma isMod1_zero_density {b : ℕ} (hb : 2 ≤ b) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => isMod1 b i = true)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / ε)
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < 16 / ε := by positivity
    have : (0 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  -- Choose scale threshold L₀ ≥ 32 so that for all L ≥ L₀, 4 * M * rLen b L ≤ stepL L
  let L₀ : ℕ := max 32 ((64 * M) ^ 2 + 16)
  have hL₀32 : 32 ≤ L₀ := le_max_left _ _
  have hr_small : ∀ L, L₀ ≤ L → 4 * M * rLen b L ≤ stepL L := by
    intro L hL
    have hLbig : (64 * M) ^ 2 + 16 ≤ L := le_trans (le_max_right _ _) hL
    set m := Nat.log 2 (2 * L)
    have hm4 : 4 ≤ m := by
      have : 2 ^ 4 ≤ 2 * L := by norm_num; omega
      exact Nat.le_log_of_pow_le (by norm_num) this
    have hmsq : m ^ 2 ≤ 2 * L := by
      calc m ^ 2 ≤ 2 ^ m := sq_le_two_pow m hm4
        _ ≤ 2 * L := Nat.pow_log_le_self 2 (by omega)
    have h64 : 64 * M * m ≤ 2 * L := by
      by_contra hlt
      have hsq : (64 * M * m) ^ 2 ≤ (2 * L) ^ 2 := by
        calc (64 * M * m) ^ 2 = (64 * M) ^ 2 * m ^ 2 := by ring
          _ ≤ L * (2 * L) := Nat.mul_le_mul (by omega) hmsq
          _ ≤ (2 * L) ^ 2 := by nlinarith
      nlinarith
    have hlog_le : Nat.log b (2 * L) ≤ m := Nat.log_anti_left (by norm_num) hb
    have hM_le : 64 * M ≤ L := by nlinarith
    have hmul_le : 4 * M * (Nat.log b (2 * L) + 2) ≤ 4 * M * (m + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold rLen stepL
    have h1 : 16 * (4 * M * (m + 2)) ≤ 4 * L := by nlinarith
    omega
  set B₀ : ℕ := b ^ L₀ with hB₀_def
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (B₀ : ℝ) / ε)
  refine ⟨max (B₀ + 1) (N₁ + 1), fun N hN => ?_⟩
  have hN_pow : B₀ + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : N₁ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrange : Finset.range N = Finset.Ico 0 N := by ext x; simp
  rw [hrange]
  have hsplit0 := card_filter_Ico_add (fun i => isMod1 b i = true) (Nat.zero_le B₀) (by omega : B₀ ≤ N)
  have hhead_le : ((Finset.Ico 0 B₀).filter (fun i => isMod1 b i = true)).card ≤ B₀ := by
    calc ((Finset.Ico 0 B₀).filter (fun i => isMod1 b i = true)).card
        ≤ (Finset.Ico 0 B₀).card := Finset.card_filter_le _ _
      _ = B₀ := by simp
  set K := Nat.log b N + 2
  have hL0_lt_K : L₀ + 2 ≤ K := by
    have : L₀ ≤ Nat.log b N := Nat.le_log_of_pow_le (by omega) (by rw [← hB₀_def]; omega)
    omega
  have hscale_bound : ∀ L, L₀ + 1 ≤ L →
      4 * M * ((Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)).card ≤
        3 * (min N (b ^ L) - b ^ (L - 1)) + 8 * M * rLen b L := by
    intro L hL
    by_cases hle : min N (b ^ L) ≤ b ^ (L - 1)
    · have hemp : Finset.Ico (b ^ (L - 1)) (min N (b ^ L)) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp]; simp
    · set D := min N (b ^ L) - b ^ (L - 1)
      have hcard_D : ((Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter
          (fun i => isMod1 b i = true)).card ≤
          rLen b (L - 1) + (D / stepL L + 1) * rLen b L := by
        set S := (Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)
        set S1 := Finset.Ico (b ^ (L - 1)) (b ^ (L - 1) + rLen b (L - 1))
        set S2 := ((Finset.range D).filter (fun x => x % stepL L < rLen b L)).image
          (fun x => b ^ (L - 1) + x)
        have hsub : S ⊆ S1 ∪ S2 := by
          intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi
          rcases hi with ⟨⟨hilo, hihi⟩, hmod⟩
          have hi_ge31 : ¬ (i < b ^ 31) := by
            have : b ^ 31 ≤ b ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hlogi : Nat.log b i + 1 = L := by
            have h1 : L - 1 ≤ Nat.log b i := Nat.le_log_of_pow_le (by omega) hilo
            have h2 : Nat.log b i < L :=
              (Nat.log_lt_iff_lt_pow (by omega) (by
                have : 1 ≤ b ^ (L - 1) := Nat.one_le_pow _ _ (by omega); omega)).mpr (by omega)
            omega
          unfold isMod1 at hmod
          rw [if_neg hi_ge31] at hmod
          dsimp only at hmod
          rw [hlogi] at hmod
          simp only [decide_eq_true_eq] at hmod
          rcases hmod with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hilo, h1⟩)
          · apply Finset.mem_union_right
            simp only [S2, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            exact ⟨i - b ^ (L - 1), ⟨by omega, h2⟩, by omega⟩
        calc S.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
          _ ≤ S1.card + S2.card := Finset.card_union_le _ _
          _ ≤ rLen b (L - 1) + ((Finset.range D).filter (fun x => x % stepL L < rLen b L)).card := by
              have hS1 : S1.card = rLen b (L - 1) := by unfold S1; rw [Nat.card_Ico]; omega
              rw [hS1]
              exact Nat.add_le_add_left Finset.card_image_le _
          _ ≤ rLen b (L - 1) + (D / stepL L + 1) * rLen b L :=
              Nat.add_le_add_left (card_mod_lt D (stepL L) (rLen b L)) _
      have hr_mono : rLen b (L - 1) ≤ rLen b L := by
        unfold rLen
        have : Nat.log b (2 * (L - 1)) ≤ Nat.log b (2 * L) := Nat.log_mono_right (by omega)
        omega
      have hrM : 4 * M * rLen b L ≤ stepL L := hr_small L (by omega)
      have hdiv_mul : (D / stepL L) * stepL L ≤ D := Nat.div_mul_le_self D (stepL L)
      calc 4 * M * ((Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)).card
          ≤ 4 * M * (rLen b (L - 1) + (D / stepL L + 1) * rLen b L) :=
            Nat.mul_le_mul_left _ hcard_D
        _ = 4 * M * rLen b (L - 1) + (D / stepL L) * (4 * M * rLen b L) + 4 * M * rLen b L := by ring
        _ ≤ 4 * M * rLen b L + (D / stepL L) * stepL L + 4 * M * rLen b L := by
            have h1 : 4 * M * rLen b (L - 1) ≤ 4 * M * rLen b L := Nat.mul_le_mul_left _ hr_mono
            have h2 : (D / stepL L) * (4 * M * rLen b L) ≤ (D / stepL L) * stepL L :=
              Nat.mul_le_mul_left _ hrM
            omega
        _ ≤ D + 8 * M * rLen b L := by
            have h8 : 4 * M * rLen b L + 4 * M * rLen b L = 8 * M * rLen b L := by ring
            omega
        _ ≤ 3 * D + 8 * M * rLen b L := by omega
  have htail_sub : (Finset.Ico B₀ N).filter (fun i => isMod1 b i = true) ⊆
      (Finset.Ico (L₀ + 1) K).biUnion (fun L =>
        (Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    rcases hi with ⟨⟨hilo, hihi⟩, hmod⟩
    set L := Nat.log b i + 1
    have hL_ge : L₀ + 1 ≤ L := by
      have : L₀ ≤ Nat.log b i := Nat.le_log_of_pow_le (by omega) (by rw [← hB₀_def]; exact hilo)
      omega
    have hL_lt : L < K := by
      have : Nat.log b i ≤ Nat.log b N := Nat.log_mono_right (le_of_lt hihi)
      omega
    have hi_lo : b ^ (L - 1) ≤ i := by
      have : L - 1 = Nat.log b i := by omega
      rw [this]; exact Nat.pow_log_le_self b (by
        have : 1 ≤ B₀ := by rw [hB₀_def]; exact Nat.one_le_pow _ _ (by omega)
        omega)
    have hi_hi : i < b ^ L := Nat.lt_pow_succ_log_self (by omega) i
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    exact ⟨L, ⟨hL_ge, hL_lt⟩, ⟨hi_lo, lt_min hihi hi_hi⟩, hmod⟩
  have hsum_D : ∑ L ∈ Finset.Ico (L₀ + 1) K, (min N (b ^ L) - b ^ (L - 1)) ≤ N := by
    have hdisj : ((Finset.Ico (L₀ + 1) K).biUnion (fun L =>
        Finset.Ico (b ^ (L - 1)) (min N (b ^ L)))).card =
        ∑ L ∈ Finset.Ico (L₀ + 1) K, (min N (b ^ L) - b ^ (L - 1)) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun L _ => Nat.card_Ico _ _
      · intro L₁ _ L₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : b ^ L₁ ≤ b ^ (L₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have : b ^ L₂ ≤ b ^ (L₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
    rw [← hdisj]
    calc ((Finset.Ico (L₀ + 1) K).biUnion (fun L => Finset.Ico (b ^ (L - 1)) (min N (b ^ L)))).card
        ≤ (Finset.range N).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range] at hx ⊢
          rcases hx with ⟨_, _, _, hxlt⟩
          exact lt_of_lt_of_le hxlt (min_le_left _ _)
      _ = N := Finset.card_range N
  have hsum_err : ∑ L ∈ Finset.Ico (L₀ + 1) K, (8 * M * rLen b L) ≤ N := by
    have hK_le : K - 2 = Nat.log b N := by omega
    have hK_ge34 : 34 ≤ K := by omega
    have hterm : ∀ L ∈ Finset.Ico (L₀ + 1) K, 8 * M * rLen b L ≤ L := by
      intro L hL
      simp only [Finset.mem_Ico] at hL
      have h1 := hr_small L (by omega)
      unfold stepL at h1
      have h8 : 8 * M * rLen b L = 2 * (4 * M * rLen b L) := by ring
      omega
    have hsq_K : K ^ 2 ≤ 2 ^ (K - 2) := by
      have h3 : (K - 3) ^ 2 ≤ 2 ^ (K - 3) := sq_le_two_pow (K - 3) (by omega)
      have h4 : 2 ^ (K - 2) = 2 * 2 ^ (K - 3) := by
        have : K - 2 = (K - 3) + 1 := by omega
        rw [this, pow_succ']
      have h5 : K ^ 2 ≤ 2 * (K - 3) ^ 2 := by
        have : K = (K - 3) + 3 := by omega
        nlinarith
      nlinarith
    have h2pow : 2 ^ (K - 2) ≤ N := by
      calc 2 ^ (K - 2) ≤ b ^ (K - 2) := Nat.pow_le_pow_left hb _
        _ = b ^ Nat.log b N := by rw [hK_le]
        _ ≤ N := Nat.pow_log_le_self b (by omega)
    calc ∑ L ∈ Finset.Ico (L₀ + 1) K, (8 * M * rLen b L)
        ≤ ∑ L ∈ Finset.Ico (L₀ + 1) K, L := Finset.sum_le_sum hterm
      _ ≤ ∑ _L ∈ Finset.Ico (L₀ + 1) K, K := Finset.sum_le_sum fun L hL => by
          simp only [Finset.mem_Ico] at hL; omega
      _ ≤ K * K := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          exact Nat.mul_le_mul_right K (by omega)
      _ = K ^ 2 := by ring
      _ ≤ 2 ^ (K - 2) := hsq_K
      _ ≤ N := h2pow
  have htail_bound : 4 * M * ((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card ≤ 4 * N := by
    have hcard_le : ((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card ≤
        ∑ L ∈ Finset.Ico (L₀ + 1) K,
          ((Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)).card := by
      calc _ ≤ _ := Finset.card_le_card htail_sub
        _ ≤ _ := Finset.card_biUnion_le
    calc 4 * M * ((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card
        ≤ 4 * M * ∑ L ∈ Finset.Ico (L₀ + 1) K,
            ((Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)).card :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∑ L ∈ Finset.Ico (L₀ + 1) K,
            4 * M * ((Finset.Ico (b ^ (L - 1)) (min N (b ^ L))).filter (fun i => isMod1 b i = true)).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ L ∈ Finset.Ico (L₀ + 1) K, (3 * (min N (b ^ L) - b ^ (L - 1)) + 8 * M * rLen b L) :=
          Finset.sum_le_sum fun L hL => hscale_bound L (Finset.mem_Ico.mp hL).1
      _ = 3 * (∑ L ∈ Finset.Ico (L₀ + 1) K, (min N (b ^ L) - b ^ (L - 1))) +
            ∑ L ∈ Finset.Ico (L₀ + 1) K, (8 * M * rLen b L) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * N + N := add_le_add (Nat.mul_le_mul_left 3 hsum_D) hsum_err
      _ = 4 * N := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have hsplitR : (((Finset.Ico 0 N).filter (fun i => isMod1 b i = true)).card : ℝ) =
      (((Finset.Ico 0 B₀).filter (fun i => isMod1 b i = true)).card : ℝ) +
      (((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card : ℝ) := by
    exact_mod_cast hsplit0
  have hheadR : (((Finset.Ico 0 B₀).filter (fun i => isMod1 b i = true)).card : ℝ) ≤ (B₀ : ℝ) := by
    exact_mod_cast hhead_le
  have htailR : (4 : ℝ) * (M : ℝ) * (((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card : ℝ) ≤
      (4 : ℝ) * (N : ℝ) := by exact_mod_cast htail_bound
  have hhead_lt : (B₀ : ℝ) < (ε / 2) * (N : ℝ) := by
    have h1 : 2 * (B₀ : ℝ) < ε * (N₁ : ℝ) := by rw [div_lt_iff₀ hε] at hN₁; linarith only [hN₁]
    have h2 : (N₁ : ℝ) < (N : ℝ) := by exact_mod_cast (show N₁ < N by omega)
    have h3 : ε * (N₁ : ℝ) < ε * (N : ℝ) := mul_lt_mul_of_pos_left h2 hε
    linarith only [h1, h3]
  have htail_lt : (((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card : ℝ) < (ε / 2) * (N : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have h1 : 16 < ε * (M : ℝ) := by rw [div_lt_iff₀ hε] at hM; linarith only [hM]
    have h3 : (4 : ℝ) * (N : ℝ) < (4 : ℝ) * (M : ℝ) * ((ε / 2) * (N : ℝ)) := by
      have h4 : (4 : ℝ) * (M : ℝ) * ((ε / 2) * (N : ℝ)) = 2 * (ε * (M : ℝ) * (N : ℝ)) := by ring
      have h5 : (4 : ℝ) * (N : ℝ) < 16 * (N : ℝ) := by linarith only [hNpos]
      have h6 : 16 * (N : ℝ) < ε * (M : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_right h1 hNpos
      linarith only [h4, h5, h6, hNpos]
    have h4 : (4 : ℝ) * (M : ℝ) * (((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card : ℝ) <
        (4 : ℝ) * (M : ℝ) * ((ε / 2) * (N : ℝ)) := lt_of_le_of_lt htailR h3
    exact lt_of_mul_lt_mul_left h4 (by positivity)
  rw [hsplitR]
  have hsum_lt : (((Finset.Ico 0 B₀).filter (fun i => isMod1 b i = true)).card : ℝ) +
      (((Finset.Ico B₀ N).filter (fun i => isMod1 b i = true)).card : ℝ) <
      (ε / 2) * (N : ℝ) + (ε / 2) * (N : ℝ) :=
    add_lt_add (lt_of_le_of_lt hheadR hhead_lt) htail_lt
  linarith only [hsum_lt]

end MO33811Proof

open MO33811Proof in
theorem OMA.solution : type_of% @OMA.S_mo_33811.main := by
  intro b hb
  constructor
  · refine ⟨seq1 b hb, ?_, seq1_no_selfPrefix hb⟩
    exact isNormal_of_zero_density b (baseNormal b hb) (seq1 b hb) (isMod1 b)
      (isNormal_baseNormal b hb)
      (fun _ h => seq1_eq_baseNormal_of_not_mod hb h)
      (isMod1_zero_density hb)
  · refine ⟨seq2 b hb, ?_, ?_⟩
    · refine isNormal_of_zero_density b (baseNormal b hb) (seq2 b hb) (isMod2 b)
        (isNormal_baseNormal b hb) (fun i hi => ?_) (isMod2_zero_density hb)
      have hno : isStart2 b i = false := by
        unfold isStart2
        rw [List.any_eq_false]
        intro m hm
        rw [decide_eq_true_eq]
        rintro ⟨hm1, heq⟩
        have ht : isMod2 b i = true := by
          unfold isMod2
          rw [List.any_eq_true]
          exact ⟨m, hm, decide_eq_true ⟨hm1, by rw [heq], by
            rw [heq]; have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega); omega⟩⟩
        rw [ht] at hi; exact absurd hi (by decide)
      unfold seq2
      rw [hno, hi]
      rfl
    · refine Set.infinite_of_injective_forall_mem (pos2_strictMono hb).injective (fun m => ?_)
      exact seq2_hasSelfPrefix hb (by omega)

