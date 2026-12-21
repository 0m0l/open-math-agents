import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R1.H3.R1
-- Credit: @ProofLark
-- Binary blocks in difference triangles are studied in Chase, Hunter and Tao,
-- arXiv:2607.08712, Section 3. Here a dyadic test specifies the height at
-- each sampled row. Different initial offsets force distinct witness rows.

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1

open Gilbreath

/-- The prime gap estimate. The index of the first prime is zero. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

/-- A choice of offset for the dyadic tests. In each sampled row only
one positive value is tested, and only blocks with unequal ends matter. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    let K := (2 ^ n - 1) / (2 * n)
    let L := 2 ^ n.log2
    ∃ h : ℕ, 1 ≤ h ∧ h + K * L ≤ 2 ^ n ∧
      ∀ k b j : ℕ, k + b + 1 = K → 2 ≤ j →
        h + k * L + j + L ≤ 2 ^ (n + 1) + 1 →
        (∀ i ≤ L, Gilbreath.d (h + k * L) (j + i) = 0 ∨ Gilbreath.d (h + k * L) (j + i) = 6 + 2 * b) →
        Gilbreath.d (h + k * L) j = Gilbreath.d (h + k * L) (j + L)

lemma step (s j : ℕ) : d (s + 1) j = Int.natAbs ((d s (j + 1) : ℤ) - d s j) := rfl

-- Parity argument adapted from @Alewawa
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Gilbreath.gilbreath_conjecture.R1.H2.R1.lean#L23-L47 (via LTS Wiki)
lemma odd_prime (j : ℕ) (hj : 0 < j) : Odd (Nat.nth Nat.Prime j) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  apply hp.odd_of_ne_two
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hj
  rw [Nat.nth_prime_zero_eq_two] at hlt
  omega

lemma parity (s j : ℕ) (hs : 0 < s) (hj : 0 < j) : d s j % 2 = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    clear hs
    induction s generalizing j with
    | zero =>
      rw [step]
      change Int.natAbs ((Nat.nth Nat.Prime (j + 1) : ℤ) - Nat.nth Nat.Prime j) % 2 = 0
      have h := Nat.odd_iff.mp (odd_prime j hj)
      have h' := Nat.odd_iff.mp (odd_prime (j + 1) (by omega))
      omega
    | succ s ih =>
      have h := ih j hj
      have h' := ih (j + 1) (by omega)
      rw [step]
      omega

lemma stable {s j M : ℕ} (h : d s j ≤ M) (h' : d s (j + 1) ≤ M) :
    d (s + 1) j ≤ M := by
  rw [step]
  omega

/-- Propagate a bound in the triangle s + j ≤ R, j ≥ 2. -/
lemma later {s t R M : ℕ} (hst : s ≤ t)
    (bound : ∀ j, 2 ≤ j → s + j ≤ R → d s j ≤ M) :
    ∀ j, 2 ≤ j → t + j ≤ R → d t j ≤ M := by
  induction t, hst using Nat.le_induction with
  | base => exact bound
  | succ t _ ih =>
    intro j hj hj'
    exact stable (ih j hj (by omega)) (ih (j+1) (by omega) (by omega))

/-- On a block using only zero and M the next row has the same restriction. -/
lemma binary_down {s j w M : ℕ}
    (hb : ∀ i ≤ w + 1, d s (j + i) = 0 ∨ d s (j + i) = M) :
    ∀ i ≤ w, d (s + 1) (j + i) = 0 ∨ d (s + 1) (j + i) = M := by
  intro i hi
  have a := hb i (by omega)
  have b := hb (i + 1) (by omega)
  rw [← Nat.add_assoc] at b
  rw [step]
  omega

lemma binary_later {s j M : ℕ} (a w : ℕ)
    (hb : ∀ i ≤ a + w, d s (j + i) = 0 ∨ d s (j + i) = M) :
    ∀ i ≤ w, d (s + a) (j + i) = 0 ∨ d (s + a) (j + i) = M := by
  induction a generalizing w with
  | zero =>
    rw [Nat.zero_add] at hb
    exact hb
  | succ a ih =>
    rw [Nat.succ_add, ← Nat.add_succ] at hb
    exact binary_down (ih (w + 1) hb)

/-- If a maximum survives, the entire ancestor interval is binary. -/
lemma ancestors {s j M : ℕ} (w : ℕ)
    (bound : ∀ i ≤ w, d s (j + i) ≤ M) (top : d (s + w) j = M) :
    (∀ i ≤ w, d s (j + i) = 0 ∨ d s (j + i) = M) ∧
    (∃ i ≤ w, d s (j + i) = M) := by
  induction w generalizing s with
  | zero =>
    constructor
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact Or.inr top
    · exact ⟨0, le_rfl, top⟩
  | succ w ih =>
    have sub : ∀ i ≤ w, d (s + 1) (j + i) ≤ M := by
      intro i hi
      exact stable (bound i (by omega)) (bound (i + 1) (by omega))
    rw [show s + (w + 1) = s + 1 + w by omega] at top
    obtain ⟨hb, a, ha, hm⟩ := ih sub top
    let P := fun i => d s (j + i) = 0 ∨ d s (j + i) = M
    have adj (i : ℕ) (hi : i ≤ w) : P i ↔ P (i + 1) := by
      have h := hb i hi
      rw [step] at h
      have u := bound i (by omega)
      have v := bound (i + 1) (by omega)
      unfold P
      rw [← Nat.add_assoc] at v ⊢
      omega
    have same (i : ℕ) (hi : i ≤ w + 1) : P i ↔ P 0 := by
      induction i with
      | zero => exact Iff.rfl
      | succ i hi' => exact (adj i (by omega)).symm.trans (hi' (by omega))
    rw [step] at hm
    have u := bound a (by omega)
    have v := bound (a + 1) (by omega)
    rw [← Nat.add_assoc] at v
    have pa : P a := by unfold P; omega
    refine ⟨fun i hi => (same i hi).mpr ((same a (by omega)).mp pa), ?_⟩
    by_cases h : d s (j + a) = M
    · exact ⟨a, by omega, h⟩
    · refine ⟨a + 1, by omega, ?_⟩
      rw [← Nat.add_assoc]
      omega

/-- In a binary triangle the middle value cancels after two differences. -/
lemma cancel {x y z M : ℕ} (hx : x = 0 ∨ x = M) (hy : y = 0 ∨ y = M)
    (hz : z = 0 ∨ z = M) :
    Int.natAbs ((Int.natAbs ((z : ℤ) - y) : ℤ) - Int.natAbs ((y : ℤ) - x)) =
      Int.natAbs ((z : ℤ) - x) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> omega

/-- At dyadic distance only the two endpoints contribute. -/
lemma dyadic {s j M : ℕ} (e : ℕ)
    (hb : ∀ i ≤ 2 ^ e, d s (j + i) = 0 ∨ d s (j + i) = M) :
    d (s + 2 ^ e) j = Int.natAbs ((d s (j + 2 ^ e) : ℤ) - d s j) := by
  induction e generalizing s j with
  | zero => exact step s j
  | succ e ih =>
    let L := 2 ^ e
    have dbl : 2 ^ (e + 1) = L + L := by rw [Nat.pow_succ, Nat.mul_two]
    rw [dbl] at hb ⊢
    have mid := binary_later L L hb
    have left : ∀ i ≤ L, d s (j + i) = 0 ∨ d s (j + i) = M :=
      fun i hi => hb i (by omega)
    have right : ∀ i ≤ L, d s (j + L + i) = 0 ∨ d s (j + L + i) = M := by
      intro i hi
      rw [Nat.add_assoc]
      exact hb (L + i) (by omega)
    rw [← Nat.add_assoc s, ih mid, ih right, ih left, Nat.add_assoc j]
    exact cancel (hb 0 (Nat.zero_le _)) (hb L (Nat.le_add_right _ _)) (hb (L + L) le_rfl)

/-- A value greater than four forces an obstruction for every offset h.
The bound at the witness row pins the obstructing value to the row maximum. -/
theorem witness {R r h e K : ℕ} (pos : 0 < h) (room : h + K * 2 ^ e ≤ r)
    (last : r + 2 ≤ R) (bad : 4 < d r 2)
    (init : ∀ j, 2 ≤ j → h + j ≤ R → d h j ≤ 4 + 2 * K) :
    ∃ k b j : ℕ, k + b + 1 = K ∧ 2 ≤ j ∧
      h + k * 2 ^ e + j + 2 ^ e ≤ R ∧
      (∀ i, 2 ≤ i → h + k * 2 ^ e + i ≤ R → d (h + k * 2 ^ e) i ≤ 6 + 2 * b) ∧
      (∀ i ≤ 2 ^ e, d (h + k * 2 ^ e) (j + i) = 0 ∨ d (h + k * 2 ^ e) (j + i) = 6 + 2 * b) ∧
      d (h + k * 2 ^ e) j ≠ d (h + k * 2 ^ e) (j + 2 ^ e) := by
  induction K generalizing h with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero] at room
    have := later room init 2 le_rfl last
    omega
  | succ K ih =>
    rw [Nat.succ_mul] at room
    by_cases cut : ∀ j, 2 ≤ j → h + 2 ^ e + j ≤ R → d (h + 2 ^ e) j ≤ 4 + 2 * K
    · obtain ⟨k, b, j, hsum, hj, hR, hmax, hb, hne⟩ :=
        ih (h := h + 2 ^ e) (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) (by omega) cut
      refine ⟨k + 1, b, j, by omega, hj, ?_⟩
      rw [Nat.succ_mul, show h + (k * 2 ^ e + 2 ^ e) = h + 2 ^ e + k * 2 ^ e by omega]
      exact ⟨hR, hmax, hb, hne⟩
    · obtain ⟨j, hj, hR, hbig⟩ : ∃ j, 2 ≤ j ∧ h + 2 ^ e + j ≤ R ∧
          ¬ d (h + 2 ^ e) j ≤ 4 + 2 * K := by
        by_contra hn
        exact cut (fun i hi hir => by
          by_contra hn'
          exact hn ⟨i, hi, hir, hn'⟩)
      have hmax : ∀ i, 2 ≤ i → h + i ≤ R → d h i ≤ 6 + 2 * K := by
        intro i hi hir
        have := init i hi hir
        omega
      have hle := later (Nat.le_add_right h (2 ^ e)) hmax j hj hR
      have hev := parity (h + 2 ^ e) j (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) (by omega)
      have heq : d (h + 2 ^ e) j = 6 + 2 * K := by omega
      have hb := (ancestors (2 ^ e)
        (fun i hi => hmax (j + i) (by omega) (by omega)) heq).1
      refine ⟨0, K, j, by omega, hj, ?_⟩
      rw [Nat.zero_mul, Nat.add_zero]
      refine ⟨by omega, hmax, hb, ?_⟩
      intro he
      rw [dyadic e hb, he] at heq
      omega

/-- A bad row forces at least r - K * 2^e different earlier rows with a
binary interval of width 2^e at the actual row maximum and unequal ends. -/
theorem many {r e K : ℕ} (bad : 4 < d r 2)
    (gaps : ∀ j, 2 ≤ j → j ≤ r + 1 → d 1 j ≤ 4 + 2 * K) :
    ∃ f : Fin (r - K * 2 ^ e) → ℕ, Function.Injective f ∧
      ∀ a, 1 ≤ f a ∧ ∃ j M, 2 ≤ j ∧ f a + j + 2 ^ e ≤ r + 2 ∧ 6 ≤ M ∧
        (∀ i, 2 ≤ i → f a + i ≤ r + 2 → d (f a) i ≤ M) ∧
        (∀ i ≤ 2 ^ e, d (f a) (j + i) = 0 ∨ d (f a) (j + i) = M) ∧
        d (f a) j ≠ d (f a) (j + 2 ^ e) := by
  have get (a : Fin (r - K * 2 ^ e)) :=
    witness (h := a.val + 1) (K := K) (e := e) (R := r + 2)
      (Nat.succ_pos _) (by have := a.isLt; omega) le_rfl bad
      (later (s := 1) (by omega) (fun j hj hj' => gaps j hj (by omega)))
  choose k b j hs hj hr hu hb hd using get
  let f := fun a => (a : Fin (r - K * 2 ^ e)).val + 1 + k a * 2 ^ e
  have cmp (a c : Fin (r - K * 2 ^ e)) (eq : f a = f c) : b a ≤ b c := by
    have h₀ := hb a 0 (Nat.zero_le _)
    have h₁ := hb a (2 ^ e) le_rfl
    have hne := hd a
    have hpos : 0 ≤ 2 ^ e := Nat.zero_le _
    unfold f at eq
    have v := hu c (j a) (hj a) (by have := hr a; omega)
    have v' := hu c (j a + 2 ^ e) (by have := hj a; omega) (by have := hr a; omega)
    rw [← eq] at v v'
    simp only [Nat.add_zero] at h₀
    rcases h₀ with h₀ | h₀
    · rcases h₁ with h₁ | h₁
      · exact False.elim (hne (h₀.trans h₁.symm))
      · rw [h₁] at v'
        omega
    · rw [h₀] at v
      omega
  refine ⟨f, ?_, ?_⟩
  · intro a c eq
    have h := cmp a c eq
    have h' := cmp c a eq.symm
    have keq : k a = k c := by have := hs a; have := hs c; omega
    unfold f at eq
    rw [keq] at eq
    exact Fin.ext (by omega)
  · intro a
    exact ⟨Nat.le_trans (Nat.succ_pos _) (Nat.le_add_right _ _),
      j a, 6 + 2 * b a, hj a, hr a, by omega, hu a, hb a, hd a⟩

/-- More than half the rows must exhibit the obstruction at the chosen scale.
This needs only the prime-gap input, without the offset hypothesis. -/
theorem half (hg : H1) {r : ℕ} (hr : 256 ≤ r) (bad : 4 < d r 2) :
    let L := 2 ^ r.log2.log2
    ∃ f : Fin (r / 2 + 1) → ℕ, Function.Injective f ∧
      ∀ a, 1 ≤ f a ∧ ∃ j M, 2 ≤ j ∧ f a + j + L ≤ r + 2 ∧ 6 ≤ M ∧
        (∀ i, 2 ≤ i → f a + i ≤ r + 2 → d (f a) i ≤ M) ∧
        (∀ i ≤ L, d (f a) (j + i) = 0 ∨ d (f a) (j + i) = M) ∧
        d (f a) j ≠ d (f a) (j + L) := by
  let n := r.log2
  let K := (2 ^ n - 1) / (2 * n)
  let L := 2 ^ n.log2
  have hn : 8 ≤ n := (Nat.le_log2 (by omega : r ≠ 0)).mpr hr
  have lo : 2 ^ n ≤ r := Nat.log2_self_le (by omega)
  have hi : r < 2 ^ (n + 1) := Nat.lt_log2_self
  have ll : L ≤ n := Nat.log2_self_le (by omega : n ≠ 0)
  have kd : K * (2 * n) ≤ 2 ^ n - 1 := Nat.div_mul_le_self _ _
  rw [Nat.two_mul, Nat.mul_add] at kd
  have aux := Nat.mul_le_mul_left K ll
  have card : r / 2 + 1 ≤ r - K * L := by omega
  obtain ⟨f, hinj, hf⟩ := many (e := n.log2) (K := K) bad
    (fun j hj hj' => hg n hn j hj (by omega))
  let g : Fin (r / 2 + 1) → Fin (r - K * L) := fun a =>
    ⟨a.val, Nat.lt_of_lt_of_le a.isLt card⟩
  exact ⟨fun a => f (g a), fun _ _ h => Fin.ext (congrArg (@Fin.val (r - K * L)) (hinj h)), fun a => hf (g a)⟩

/-- A constraint specific to a first failure of the requested implication.
If the maximum at row s in the triangle including column one equals the
terminal value M, there is at most one earlier nonzero entry in column two
from s through r - 1. -/
theorem terminal {s r M : ℕ}
    (first : ∀ i, s ≤ i → i < r → d i 1 = 2 → d i 2 ≤ 4)
    (left : d r 1 = 2) (right : d r 2 = M) (big : 6 ≤ M)
    (cap : ∀ j, 1 ≤ j → s + j ≤ r + 2 → d s j ≤ M) :
    ∀ i k, s ≤ i → i < k → k < r → d i 2 ≠ 0 → d k 2 = 0 := by
  have bound (t : ℕ) (ht : s ≤ t) : ∀ j, 1 ≤ j → t + j ≤ r + 2 → d t j ≤ M := by
    induction t, ht using Nat.le_induction with
    | base => exact cap
    | succ t _ ih =>
      intro j hj hj'
      exact stable (ih j hj (by omega)) (ih (j+1) (by omega) (by omega))
  have bin (t : ℕ) (ht : s ≤ t) (ht' : t ≤ r) : d t 2 = 0 ∨ d t 2 = M := by
    have top : d (t + (r - t)) 2 = M := by rw [Nat.add_sub_of_le ht', right]
    exact (ancestors (r - t) (fun i hi => bound t ht (2 + i) (by omega) (by omega))
      top).1 0 (Nat.zero_le _)
  have rev (w t : ℕ) (ht : s ≤ t) (he : t + w = r) : d t 1 = 2 ∨ d t 1 + 2 = M := by
    induction w generalizing t with
    | zero => rw [Nat.add_zero] at he; subst t; exact Or.inl left
    | succ w ih =>
      have hv := ih (t + 1) (by omega) (by omega)
      have hb := bin t ht (by omega)
      have hle := bound t ht 1 le_rfl (by omega)
      rw [step, show (1 : ℕ) + 1 = 2 by rfl] at hv
      omega
  intro i k hi hik hk hne
  have reflect := rev (r - i) i hi (by omega)
  have hit := bin i hi (by omega)
  have prior := first i hi (by omega)
  have start : d (i + 1) 1 = 2 := by
    rw [step, show (1 : ℕ) + 1 = 2 by rfl]
    by_cases h : d i 1 = 2
    · have := prior h
      omega
    · omega
  have stay (t : ℕ) (ht : i + 1 ≤ t) (ht' : t ≤ r) : d t 1 = 2 := by
    induction t, ht using Nat.le_induction with
    | base => exact start
    | succ t ht ih =>
      have a := ih (by omega)
      have b := first t (by omega) (by omega) a
      have c := bin t (by omega) (by omega)
      rw [step, show (1 : ℕ) + 1 = 2 by rfl]
      omega
  have b := first k (by omega) hk (stay k hik hk.le)
  have c := bin k (by omega) hk.le
  omega

/-- The dyadic tests imply a uniform bound across an entire range of rows. -/
theorem uniform (hg : H1) (ht : H2) (r : ℕ) (hr : 256 ≤ r) : d r 2 ≤ 4 := by
  let n := r.log2
  have hn : 8 ≤ n := (Nat.le_log2 (by omega : r ≠ 0)).mpr hr
  have lo : 2 ^ n ≤ r := Nat.log2_self_le (by omega)
  have hi : r < 2 ^ (n + 1) := Nat.lt_log2_self
  obtain ⟨h, hp, hs, test⟩ := ht n hn
  by_contra hh
  have init : ∀ j, 2 ≤ j → 1 + j ≤ 2 ^ (n + 1) + 1 →
      d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n)) :=
    fun j hj hj' => hg n hn j hj (by omega)
  obtain ⟨k, b, j, he, hj, hj', _, hb, hne⟩ :=
    witness (r := r) (e := n.log2) hp (Nat.le_trans hs lo) (by omega : r + 2 ≤ 2 ^ (n + 1) + 1)
      (Nat.lt_of_not_ge hh) (later hp init)
  exact hne (test k b j he hj hj' hb)

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H3 := by
  intro hg ht r hr _
  exact uniform hg ht r (by omega)

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1
