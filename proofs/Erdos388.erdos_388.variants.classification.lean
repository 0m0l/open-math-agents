import FormalConjectures.ErdosProblems.«388»
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors

/-!
A divisor parametrization of the disjoint equal-product blocks. The only
unbounded input is the last term of the lower block. For each lower length,
a complementary divisor pair gives at most one output: two exact square
roots recover the upper start, and successive exact divisions recover its
length. Neither upper endpoint is searched. This is a parametrization,
not a bound on the last term of the lower block.
-/

namespace OMA

-- The product of the first four terms, plus one, is a square.
-- Its root determines the starting point by a second square root.
def decode4 (d : ℕ) : Option ℕ :=
  let s := Nat.sqrt (d + 1)
  let z := Nat.sqrt (4 * s + 5)
  let m := (z - 5) / 2
  if s * s = d + 1 ∧ z * z = 4 * s + 5 ∧ z = 2 * m + 5 then some m else none

-- Remove successive factors from the complementary divisor.
def grow (a q : ℕ) : ℕ → Option ℕ
  | 0 => if q = 1 then some 0 else none
  | f + 1 => if q = 1 then some 0 else
      if a ∣ q then (grow (a + 1) (q / a) f).map Nat.succ else none

def candidate (n k : ℕ) (dq : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := do
  let m ← decode4 dq.1
  if n ≤ m then
    let t ← grow (m + 5) dq.2 (k - 5)
    some (n - k, k, m, 4 + t)
  else none

end OMA

def OMA.answer : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | ∃ n : ℕ, ∃ k ∈ Finset.Icc 5 n, ∃ dq ∈ (n.descFactorial k).divisorsAntidiagonal,
    OMA.candidate n k dq = some x}

namespace OMA

lemma prod_asc (m k : ℕ) : (∏ i ∈ Finset.Icc 1 k, (m + i)) = (m + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [h, Finset.prod_insert hn, ih, Nat.ascFactorial_succ]
    congr 1
    omega

lemma split_first (a t : ℕ) : a * (a + 1).ascFactorial t = a.ascFactorial (t + 1) := by
  simpa [Nat.ascFactorial_succ, Nat.add_comm 1 t] using Nat.ascFactorial_mul_ascFactorial a 1 t

lemma split_four (m t : ℕ) : (m + 1).ascFactorial 4 * (m + 5).ascFactorial t =
    (m + 1).ascFactorial (4 + t) := by
  exact Nat.ascFactorial_mul_ascFactorial (m + 1) 4 t

lemma four_square (m : ℕ) : (m + 1).ascFactorial 4 + 1 =
    (m * m + 5 * m + 5) * (m * m + 5 * m + 5) := by
  norm_num [Nat.ascFactorial_succ]
  ring

lemma decode4_spec (d m : ℕ) : decode4 d = some m ↔ d = (m + 1).ascFactorial 4 := by
  constructor
  · intro h
    let s := Nat.sqrt (d + 1)
    let z := Nat.sqrt (4 * s + 5)
    let b := (z - 5) / 2
    change (if s * s = d + 1 ∧ z * z = 4 * s + 5 ∧ z = 2 * b + 5 then some b else none) = some m at h
    split at h
    · rename_i hh
      obtain ⟨hs, hz, hb⟩ := hh
      have hb' : b = m := Option.some.inj h
      have hc : s = m * m + 5 * m + 5 := by
        rw [hb, hb'] at hz
        nlinarith
      rw [hc] at hs
      exact Nat.add_right_cancel (hs.symm.trans (four_square m).symm)
    · contradiction
  · rintro rfl
    have h : 4 * (m * m + 5 * m + 5) + 5 = (2 * m + 5) * (2 * m + 5) := by ring
    rw [decode4, four_square, Nat.sqrt_eq, h, Nat.sqrt_eq]
    have hb : (2 * m + 5 - 5) / 2 = m := by omega
    rw [hb]
    simp

lemma shorter {m k u l : ℕ} (hk : 0 < k) (hd : m + k ≤ u)
    (he : (m + 1).ascFactorial k = (u + 1).ascFactorial l) : l < k := by
  by_contra! h
  have h₁ := Nat.ascFactorial_le_pow_add m k
  have h₂ : (m + k)^k < (u + 1)^k := pow_lt_pow_left₀ (by omega) (by omega) hk.ne'
  have h₃ : (u + 1)^k ≤ (u + 1)^l := pow_le_pow_right₀ (by omega) h
  have h₄ := Nat.pow_succ_le_ascFactorial (u + 1) l
  omega

lemma tail_pos {a : ℕ} (ha : 0 < a) (t : ℕ) : 0 < a.ascFactorial t := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact Nat.ascFactorial_pos b t

lemma tail_gt {a : ℕ} (ha : 2 ≤ a) (v : ℕ) : 1 < a.ascFactorial (v + 1) := by
  rw [← split_first]
  have hp : 1 ≤ (a + 1).ascFactorial v := tail_pos (by omega) v
  have hh := Nat.mul_le_mul_left a hp
  simp only [Nat.mul_one] at hh
  omega

lemma grow_spec {a q f t : ℕ} (ha : 2 ≤ a) :
    grow a q f = some t ↔ t ≤ f ∧ q = a.ascFactorial t := by
  induction f generalizing a q t with
  | zero =>
    cases t <;> by_cases hq : q = 1 <;> simp [grow, hq]
  | succ f ih =>
    cases t with
    | zero =>
      by_cases hq : q = 1
      · simp [grow, hq]
      · by_cases hd : a ∣ q
        · cases he : grow (a + 1) (q / a) f <;> simp [grow, hq, hd, he]
        · simp [grow, hq, hd]
    | succ t =>
      by_cases hq : q = 1
      · have ht := tail_gt ha t
        simp [grow, hq, show 1 ≠ a.ascFactorial (t + 1) by omega]
      · by_cases hd : a ∣ q
        · have hh := ih (a := a + 1) (q := q / a) (t := t) (by omega)
          have hmap : (grow (a + 1) (q / a) f).map Nat.succ = some (t + 1) ↔
              grow (a + 1) (q / a) f = some t := by
            cases grow (a + 1) (q / a) f <;> simp
          rw [grow, if_neg hq, if_pos hd, hmap, hh, ← split_first]
          constructor
          · rintro ⟨ht, h⟩
            exact ⟨by omega, (Nat.mul_div_cancel' hd).symm.trans (congrArg (a * ·) h)⟩
          · rintro ⟨ht, h⟩
            refine ⟨by omega, ?_⟩
            rw [h, Nat.mul_comm a, Nat.mul_div_cancel _ (by omega)]
        · have he : q ≠ a.ascFactorial (t + 1) := by
            intro h
            exact hd ⟨_, h.trans (split_first a t).symm⟩
          simp [grow, hq, hd, he]

lemma candidate_spec (n k : ℕ) (dq : ℕ × ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    candidate n k dq = some x ↔ ∃ m t : ℕ, decode4 dq.1 = some m ∧ n ≤ m ∧
      grow (m + 5) dq.2 (k - 5) = some t ∧ x = (n - k, k, m, 4 + t) := by
  cases hd : decode4 dq.1 with
  | none => simp [candidate, hd]
  | some m =>
    by_cases hm : n ≤ m
    · cases hg : grow (m + 5) dq.2 (k - 5) <;> simp [candidate, hd, hm, hg, eq_comm]
    · simp [candidate, hd, hm]

end OMA

open OMA

theorem OMA.solution : Erdos388.erdos_388.variants.classification.answer = OMA.answer → type_of% @Erdos388.erdos_388.variants.classification := by
  intro h
  rw [h]
  ext ⟨a,k,b,l⟩
  change (3 < k ∧ 3 < l ∧ a + k ≤ b ∧
    (∏ i ∈ Finset.Icc 1 k, (a + i)) = (∏ j ∈ Finset.Icc 1 l, (b + j))) ↔
    ∃ n : ℕ, ∃ j ∈ Finset.Icc 5 n, ∃ dq ∈ (n.descFactorial j).divisorsAntidiagonal,
      OMA.candidate n j dq = some (a,k,b,l)
  rw [prod_asc, prod_asc]
  constructor
  · rintro ⟨hk, hl, hab, he⟩
    have hlt := shorter (by omega) hab he
    let t := l - 4
    have ht : 4 + t = l := by dsimp [t]; omega
    let d := (b + 1).ascFactorial 4
    let q := (b + 5).ascFactorial t
    refine ⟨a + k, k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (d, q), ?_, ?_⟩
    · apply Nat.mem_divisorsAntidiagonal.mpr
      rw [Nat.add_descFactorial_eq_ascFactorial]
      refine ⟨?_, (Nat.ascFactorial_pos a k).ne'⟩
      exact (split_four b t).trans ((congrArg ((b + 1).ascFactorial) ht).trans he.symm)
    · apply (candidate_spec _ _ _ _).mpr
      refine ⟨b, t, (decode4_spec _ _).mpr rfl, hab, (grow_spec (by omega)).mpr ⟨?_, rfl⟩, ?_⟩
      · dsimp [t]; omega
      · rw [ht, Nat.add_sub_cancel]
  · rintro ⟨n, j, hj, dq, hdq, hc⟩
    obtain ⟨m, t, hm, hnm, hg, he⟩ := (candidate_spec _ _ _ _).mp hc
    have ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hdq).1
    rw [(decode4_spec _ _).mp hm, ((grow_spec (by omega)).mp hg).2, split_four] at hmul
    have hn : n - j + j = n := Nat.sub_add_cancel hj₂
    rw [← hn, Nat.add_descFactorial_eq_ascFactorial] at hmul
    cases he
    exact ⟨by omega, by omega, by omega, hmul.symm⟩