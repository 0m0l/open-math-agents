import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1
import Mathlib

/-!
A reduction to finding advice with no short refutation.

Pack a tuple of seeds into a single word. A refutation consists of an input
and a common XOR mask that changes the majority vote. The test needs no
access to the language. At least three quarters of the tuples have no
refutation, by a product bound summed over masks. Conversely, for every
tuple, averaging over masks gives a correct majority for some mask.
Thus any tuple with no refutation works, even one outside the set counted
by the product bound.

H1 is a dense search assumption. H2 and H3 concern the implementation
of the vote and substitution of the advice, respectively.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1

open ComplexityTheory Finset

private abbrev Word (m : ℕ) := Fin m → Bool

private def shift {m : ℕ} (z : Word m) : Equiv.Perm (Word m) where
  toFun r i := xor (r i) (z i)
  invFun r i := xor (r i) (z i)
  left_inv r := by funext i; simp
  right_inv r := by funext i; simp

private lemma word_card (m : ℕ) : Fintype.card (Word m) = 2 ^ m := by
  simp [Word]

private lemma shift_count {m : ℕ} (G : Finset (Word m)) (z : Word m) :
    (univ.filter fun r => shift z r ∈ G).card = G.card := by
  rw [Finset.card_filter]
  refine (Equiv.sum_comp (shift z) (fun r => if r ∈ G then 1 else (0 : ℕ))).trans ?_
  rw [← Finset.card_filter]
  congr 1
  ext r
  simp

private def hits {m k : ℕ} (G : Finset (Word m)) (s : Fin k → Word m) (z : Word m) :=
  (univ.filter fun i => shift z (s i) ∈ G).card

private lemma some_mask {m k : ℕ} (G : Finset (Word m)) (hg : 3 * 2^m ≤ 4 * G.card)
    (hk : 0 < k) (s : Fin k → Word m) : ∃ z, k < 2 * hits G s z := by
  have hsum : (∑ z, hits G s z) = k * G.card := by
    unfold hits
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    have h (i : Fin k) : (∑ z, if shift z (s i) ∈ G then 1 else 0) = G.card := by
      have he (z : Word m) : shift z (s i) = shift (s i) z := by
        funext j
        exact Bool.xor_comm _ _
      simp_rw [he]
      exact (Finset.card_filter _ _).symm.trans (shift_count G (s i))
    simp [h]
  by_contra! h
  have hb := Finset.sum_le_sum (s := univ) (fun z _ => h z)
  rw [← Finset.mul_sum, hsum, sum_const, card_univ, word_card, smul_eq_mul] at hb
  have hgt : 2^m < 2 * G.card := by
    have hp : 0 < 2^m := by positivity
    omega
  apply (Nat.not_lt_of_ge hb)
  simpa [mul_left_comm, mul_comm, mul_assoc] using Nat.mul_lt_mul_of_pos_left hgt hk

/-- Good seeds have weight two and bad seeds have weight six. A tuple
without a strict good majority has weight at least twelve per pair. -/
private lemma dense_masks (m : ℕ) (G : Finset (Word m)) (hg : 3 * 2^m ≤ 4 * G.card) :
    let k := 6 * (m + 2)
    3 * Fintype.card (Fin k → Word m) ≤
      4 * (univ.filter fun s : Fin k → Word m => ∀ z, k < 2 * hits G s z).card := by
  let k := 6 * (m + 2)
  let w (z r : Word m) : ℕ := if shift z r ∈ G then 2 else 6
  let W (s : Fin k → Word m) (z : Word m) := ∏ i, w z (s i)
  let B := univ.filter fun s : Fin k → Word m => ¬ ∀ z, k < 2 * hits G s z
  have hrow (z : Word m) : (∑ r, w z r) ≤ 3 * 2^m := by
    have h (r : Word m) : w z r + 4 * (if shift z r ∈ G then 1 else 0) = 6 := by
      unfold w
      split <;> decide
    have he := Finset.sum_congr (s₁ := univ) rfl (fun r _ => h r)
    rw [sum_add_distrib, ← mul_sum, ← card_filter, shift_count, sum_const, card_univ,
      word_card, smul_eq_mul] at he
    omega
  have hcol (z : Word m) : (∑ s, W s z) ≤ (3 * 2^m)^k := by
    calc
      _ = (∑ r, w z r)^k :=
        (Fintype.prod_sum (fun (_ : Fin k) r => w z r)).symm.trans (by simp)
      _ ≤ _ := Nat.pow_le_pow_left (hrow z) k
  have hbad (s : Fin k → Word m) (hs : s ∈ B) :
      12^(3 * (m+2)) ≤ ∑ z, W s z := by
    have hex : ¬ ∀ z, k < 2 * hits G s z := (mem_filter.mp hs).2
    push Not at hex
    obtain ⟨z,hz⟩ := hex
    refine le_trans ?_ (single_le_sum (f := W s) (fun _ _ => Nat.zero_le _) (mem_univ z))
    let A := univ.filter fun i => shift z (s i) ∉ G
    have ha : 3 * (m+2) ≤ A.card := by
      have hc := card_filter_add_card_filter_not (s := univ) (p := fun i => shift z (s i) ∈ G)
      rw [card_univ, Fintype.card_fin] at hc
      change hits G s z + A.card = k at hc
      unfold k at hc hz
      omega
    have hw (i : Fin k) : w z (s i) = 2 * (if shift z (s i) ∉ G then 3 else 1) := by
      by_cases h : shift z (s i) ∈ G <;> simp [w, h]
    have hprod : W s z = 2^k * 3^A.card := by
      unfold W
      simp_rw [hw]
      rw [prod_mul_distrib, ← Finset.prod_filter]
      simp [A]
    rw [hprod, show (12 : ℕ) = 2^2 * 3 by decide, mul_pow, ← pow_mul,
      show 2 * (3 * (m+2)) = k by unfold k; omega]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)
  have hbound : B.card * 12^(3*(m+2)) ≤ 2^m * (3 * 2^m)^k := by
    calc
      _ = ∑ _s ∈ B, 12^(3*(m+2)) := by simp
      _ ≤ ∑ s ∈ B, ∑ z, W s z := sum_le_sum hbad
      _ ≤ ∑ s, ∑ z, W s z := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ z, ∑ s, W s z := sum_comm
      _ ≤ ∑ _z : Word m, (3 * 2^m)^k := sum_le_sum fun z _ => hcol z
      _ = _ := by simp
  have hpower : 4 * 2^m * 3^k ≤ 12^(3*(m+2)) := by
    rw [show 4 * 2^m = 2^(m+2) by rw [pow_add]; ring, show k = 6 * (m+2) from rfl,
      pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hsmall : 4 * B.card ≤ Fintype.card (Fin k → Word m) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (12:ℕ)^(3*(m+2)))
    rw [Fintype.card_fun, Fintype.card_fin, word_card]
    calc
      _ = 4 * (B.card * 12^(3*(m+2))) := by ring
      _ ≤ 4 * (2^m * (3 * 2^m)^k) := Nat.mul_le_mul_left _ hbound
      _ = (2^m)^k * (4 * 2^m * 3^k) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpower
  have hc := card_filter_add_card_filter_not (s := univ)
    (p := fun s : Fin k → Word m => ∀ z, k < 2 * hits G s z)
  rw [card_univ] at hc
  change _ + B.card = _ at hc
  change 3 * Fintype.card (Fin k → Word m) ≤
    4 * (univ.filter fun s : Fin k → Word m => ∀ z, k < 2 * hits G s z).card
  omega

/-- Search for advice whose output never changes under a challenge. Each
failed candidate has a short refutation consisting of two bit strings.
The only input to the search algorithm is the length in unary. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool), IsPolyTime V →
    (∀ n : ℕ,
      let m := p.eval n
      let S := Fin (6 * (m+2)) → Fin m → Bool
      3 * Fintype.card S ≤ 4 * (Finset.univ.filter fun s : S =>
        ∀ (y : Fin n → Bool) (z : Fin m → Bool),
          let a := (List.ofFn fun i => List.ofFn (s i)).flatten
          V (List.ofFn y, a, List.ofFn z) =
            V (List.ofFn y, a, List.replicate m false)).card) →
    ∃ A : List Bool → List Bool, IsPolyTime A ∧ ∀ n : ℕ,
      let m := p.eval n
      ∃ s : Fin (6 * (m+2)) → Fin m → Bool,
        A (List.replicate n false) = (List.ofFn fun i => List.ofFn (s i)).flatten ∧
        ∀ (y : Fin n → Bool) (z : Fin m → Bool),
          let a := (List.ofFn fun i => List.ofFn (s i)).flatten
          V (List.ofFn y, a, List.ofFn z) =
            V (List.ofFn y, a, List.replicate m false)

/-- Implement the vote on a packed sequence of equal-width blocks.
No specification is imposed on inputs of the wrong length. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    ∃ V : List Bool × List Bool × List Bool → Bool, IsPolyTime V ∧
      ∀ n : ℕ, ∀ y : Fin n → Bool,
        let m := p.eval n
        let k := 6 * (m+2)
        ∀ (s : Fin k → Fin m → Bool) (z : Fin m → Bool),
          V (List.ofFn y, (List.ofFn fun i => List.ofFn (s i)).flatten, List.ofFn z) =
            decide (k < 2 * (Finset.univ.filter fun i =>
              R (List.ofFn y, List.ofFn fun j => xor (s i j) (z j)) = true).card)

/-- Compose the advice algorithm and the test at the all-zero challenge. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (A : List Bool → List Bool)
    (V : List Bool × List Bool × List Bool → Bool), IsPolyTime A → IsPolyTime V →
    IsPolyTime (fun x : List Bool =>
      V (x, A (List.replicate x.length false), List.replicate (p.eval x.length) false))

private def pack {m k : ℕ} (s : Fin k → Word m) :=
  (List.ofFn fun i => List.ofFn (s i)).flatten

private lemma vote_eq {k : ℕ} (f : Fin k → Bool) (b : Bool) (I : Finset (Fin k))
    (hi : k < 2 * I.card) (h : ∀ i ∈ I, f i = b) :
    decide (k < 2 * (univ.filter fun i => f i = true).card) = b := by
  cases b with
  | true =>
    have hs : I ⊆ univ.filter fun i => f i = true :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩
    exact decide_eq_true (hi.trans_le (Nat.mul_le_mul_left _ (card_le_card hs)))
  | false =>
    have hs : I ⊆ univ.filter fun i => ¬ f i = true := by
      intro i hmem
      exact mem_filter.mpr ⟨mem_univ _, by simp [h i hmem]⟩
    have hc := card_filter_add_card_filter_not (s := univ) (p := fun i => f i = true)
    rw [card_univ, Fintype.card_fin] at hc
    have := card_le_card hs
    exact decide_eq_false (by omega)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1.H2 := by
  rintro search compile compose L ⟨p, R, hR, hgood⟩
  obtain ⟨V, hV, hrun⟩ := compile p R hR
  let G (n : ℕ) := univ.filter fun r : Word (p.eval n) =>
    ∀ y : Word n, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)
  let K (n : ℕ) := 6 * (p.eval n + 2)
  have correct (n : ℕ) (s : Fin (K n) → Word (p.eval n)) (z : Word (p.eval n))
      (hz : K n < 2 * hits (G n) s z) (y : Word n) :
      V (List.ofFn y, pack s, List.ofFn z) = L (List.ofFn y) := by
    rw [pack, hrun n y s z]
    exact vote_eq (fun i => R (List.ofFn y, List.ofFn (shift z (s i)))) _
      (univ.filter fun i => shift z (s i) ∈ G n) hz
      (fun i hi => (mem_filter.mp (mem_filter.mp hi).2).2 y)
  have zero_mask (m : ℕ) :
      List.ofFn (fun _ : Fin m => false) = List.replicate m false := by
    simp
  obtain ⟨A, hA, hstable⟩ := search p V hV (by
    intro n
    refine le_trans (dense_masks (p.eval n) (G n) (hgood n))
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro s hs
    have hall := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro y z
    have hzero := correct n s (fun _ => false) (hall _) y
    rw [zero_mask] at hzero
    exact (correct n s z (hall z) y).trans hzero.symm)
  have heq : (fun x : List Bool =>
      V (x, A (List.replicate x.length false), List.replicate (p.eval x.length) false)) = L := by
    funext x
    obtain ⟨n, y, rfl⟩ : ∃ n, ∃ y : Word n, List.ofFn y = x :=
      ⟨x.length, x.get, List.ofFn_get x⟩
    obtain ⟨s, hs, htest⟩ := hstable n
    obtain ⟨z, hz⟩ := some_mask (G n) (hgood n) (by unfold K; omega : 0 < K n) s
    simp only [List.length_ofFn, hs]
    exact (htest y z).symm.trans (correct n s z hz y)
  rw [← heq]
  exact compose p A V hA hV

end OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1

