import OMAStatements.S_mo_239668
import Mathlib.Tactic.Ring

namespace OMA.S_mo_239668.Proof

open OMA.S_mo_239668

private lemma schneider_det (p : Int) (a : Nat → Int) (b : Nat → Nat) :
    ∀ n, schneiderP p a b (n + 1) * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b (n + 1) =
         (-1 : Int) ^ n * p ^ schneiderValSum b (n + 1)
  | 0 => by
    simp [schneiderP, schneiderQ, schneiderValSum]
  | n + 1 => by
    have ih := schneider_det p a b n
    simp only [schneiderP, schneiderQ, schneiderValSum]
    calc
      (a (n + 2) * schneiderP p a b (n + 1) + p ^ b (n + 2) * schneiderP p a b n) *
          schneiderQ p a b (n + 1) -
        schneiderP p a b (n + 1) *
          (a (n + 2) * schneiderQ p a b (n + 1) + p ^ b (n + 2) * schneiderQ p a b n)
        = -(p ^ b (n + 2) * (schneiderP p a b (n + 1) * schneiderQ p a b n -
            schneiderP p a b n * schneiderQ p a b (n + 1))) := by ring
      _ = -(p ^ b (n + 2) * ((-1 : Int) ^ n * p ^ schneiderValSum b (n + 1))) := by rw [ih]
      _ = (-1 : Int) ^ (n + 1) * p ^ (schneiderValSum b (n + 1) + b (n + 2)) := by
            rw [pow_succ, pow_add]; ring

private lemma schneider_unit (p : Int) (a : Nat → Int) (b : Nat → Nat)
    (ha : ∀ k, 1 ≤ k → ∃ u v : Int, u * a k + v * p = 1)
    (hb : ∀ k, 1 ≤ k → 1 ≤ b k) :
    ∀ n, ∃ u v : Int, u * schneiderQ p a b n + v * p = 1
  | 0 => ⟨1, 0, by simp [schneiderQ]⟩
  | 1 => by
    simpa [schneiderQ] using ha 1 (Nat.le_refl 1)
  | n + 2 => by
    obtain ⟨u1, v1, h1⟩ := ha (n + 2) (by omega)
    obtain ⟨u2, v2, h2⟩ := schneider_unit p a b ha hb (n + 1)
    have hb2 : 1 ≤ b (n + 2) := hb (n + 2) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, b (n + 2) = k + 1 := ⟨b (n + 2) - 1, by omega⟩
    refine ⟨u1 * u2, v1 * u2 * schneiderQ p a b (n + 1) + v2 - u1 * u2 * p ^ k * schneiderQ p a b n, ?_⟩
    simp only [schneiderQ, hk, pow_succ]
    calc
      u1 * u2 * (a (n + 2) * schneiderQ p a b (n + 1) + p ^ k * p * schneiderQ p a b n) +
        (v1 * u2 * schneiderQ p a b (n + 1) + v2 - u1 * u2 * p ^ k * schneiderQ p a b n) * p
        = (u1 * a (n + 2) + v1 * p) * (u2 * schneiderQ p a b (n + 1)) + v2 * p := by ring
      _ = 1 * (u2 * schneiderQ p a b (n + 1)) + v2 * p := by rw [h1]
      _ = u2 * schneiderQ p a b (n + 1) + v2 * p := by ring
      _ = 1 := h2

private lemma schneider_cauchy_aux (p : Int) (a : Nat → Int) (b : Nat → Nat) (n : Nat) :
    ∀ k, p ^ schneiderValSum b (n + 1) ∣
      (schneiderP p a b (n + k) * schneiderQ p a b n -
       schneiderP p a b n * schneiderQ p a b (n + k))
  | 0 => by
    simp
  | 1 => by
    rw [schneider_det]
    exact ⟨(-1 : Int) ^ n, by ring⟩
  | k + 2 => by
    obtain ⟨c1, hc1⟩ := schneider_cauchy_aux p a b n (k + 1)
    obtain ⟨c0, hc0⟩ := schneider_cauchy_aux p a b n k
    have hrec :
        schneiderP p a b (n + (k + 2)) * schneiderQ p a b n -
        schneiderP p a b n * schneiderQ p a b (n + (k + 2)) =
        a (n + k + 2) *
          (schneiderP p a b (n + (k + 1)) * schneiderQ p a b n -
           schneiderP p a b n * schneiderQ p a b (n + (k + 1))) +
        p ^ b (n + k + 2) *
          (schneiderP p a b (n + k) * schneiderQ p a b n -
           schneiderP p a b n * schneiderQ p a b (n + k)) := by
      have heq : n + (k + 2) = (n + k) + 2 := by omega
      have heq1 : n + (k + 1) = (n + k) + 1 := by omega
      rw [heq, heq1]
      simp only [schneiderP, schneiderQ]
      ring
    refine ⟨a (n + k + 2) * c1 + p ^ b (n + k + 2) * c0, ?_⟩
    rw [hrec, hc1, hc0]
    ring

private lemma pigeonhole_nat :
    ∀ (M N : Nat) (f : Nat → Nat),
      M < N → (∀ i < N, f i < M) →
      ∃ i j, i < N ∧ j < N ∧ i ≠ j ∧ f i = f j
  | 0, N, f, hMN, hf => by
    have := hf 0 hMN
    omega
  | M + 1, N, f, hMN, hf => by
    by_cases h1 : ∃ a, a < N ∧ f a = M
    · obtain ⟨a, haN, hfa⟩ := h1
      by_cases h2 : ∃ b, b < N ∧ b ≠ a ∧ f b = M
      · obtain ⟨b, hbN, hba, hfb⟩ := h2
        exact ⟨a, b, haN, hbN, Ne.symm hba, hfa.trans hfb.symm⟩
      · let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i < N - 1, g i < M := by
          intro i hi
          dsimp [g]
          split
          · rename_i hia
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => h2 ⟨i, by omega, by omega, heq⟩
            omega
          · rename_i hia
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => h2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hi, hj, hij, hfg⟩ := pigeonhole_nat M (N - 1) g (by omega) hg
        refine ⟨if i < a then i else i + 1, if j < a then j else j + 1, ?_, ?_, ?_, ?_⟩
        · split <;> omega
        · split <;> omega
        · split <;> split <;> omega
        · dsimp [g] at hfg
          split <;> split
          · simpa [‹i < a›, ‹j < a›] using hfg
          · simpa [‹i < a›, ‹¬ j < a›] using hfg
          · simpa [‹¬ i < a›, ‹j < a›] using hfg
          · simpa [‹¬ i < a›, ‹¬ j < a›] using hfg
    · have hf' : ∀ i < N, f i < M := by
        intro i hi
        have hlt := hf i hi
        have hne : f i ≠ M := fun heq => h1 ⟨i, hi, heq⟩
        omega
      exact pigeonhole_nat M N f (by omega) hf'

private lemma mahler_dirichlet (M H : Nat) (r : Int)
    (hM : 1 ≤ M) (hH : 1 ≤ H) (hMH : M < H * H) :
    ∃ x y : Int,
      (x ≠ 0 ∨ y ≠ 0) ∧
      -(H : Int) < x ∧ x < (H : Int) ∧
      -(H : Int) < y ∧ y < (H : Int) ∧
      (M : Int) ∣ (y * r - x) := by
  let val : Nat → Int := fun k => (Int.ofNat (k % H)) * r - (Int.ofNat (k / H))
  let f : Nat → Nat := fun k => (val k % (M : Int)).toNat
  have hMpos : (0 : Int) < (M : Int) := by omega
  have hf_lt : ∀ k < H * H, f k < M := by
    intro k _
    have hnn : 0 ≤ val k % (M : Int) := Int.emod_nonneg _ (by omega)
    have hlt : val k % (M : Int) < (M : Int) := Int.emod_lt_of_pos _ hMpos
    dsimp [f]
    omega
  obtain ⟨i, j, hi, hj, hij, hfij⟩ := pigeonhole_nat M (H * H) f hMH hf_lt
  have hmod : val i % (M : Int) = val j % (M : Int) := by
    have hnn1 : 0 ≤ val i % (M : Int) := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ val j % (M : Int) := Int.emod_nonneg _ (by omega)
    dsimp [f] at hfij
    omega
  let a1 : Nat := i / H
  let a2 : Nat := j / H
  let b1 : Nat := i % H
  let b2 : Nat := j % H
  have ha1 : a1 < H := Nat.div_lt_of_lt_mul hi
  have ha2 : a2 < H := Nat.div_lt_of_lt_mul hj
  have ha1_nn : (0 : Int) ≤ (a1 : Int) := Int.ofNat_nonneg a1
  have ha2_nn : (0 : Int) ≤ (a2 : Int) := Int.ofNat_nonneg a2
  have hb1 : b1 < H := Nat.mod_lt i (by omega)
  have hb2 : b2 < H := Nat.mod_lt j (by omega)
  refine ⟨(a1 : Int) - (a2 : Int), (b1 : Int) - (b2 : Int), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hi_eq : H * a1 + b1 = i := Nat.div_add_mod i H
    have hj_eq : H * a2 + b2 = j := Nat.div_add_mod j H
    by_cases hd : a1 = a2
    · right
      rw [hd] at hi_eq
      omega
    · left
      omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨val i / (M : Int) - val j / (M : Int), ?_⟩
    have hdi : (M : Int) * (val i / (M : Int)) + val i % (M : Int) = val i :=
      Int.mul_ediv_add_emod _ _
    have hdj : (M : Int) * (val j / (M : Int)) + val j % (M : Int) = val j :=
      Int.mul_ediv_add_emod _ _
    calc
      ((b1 : Int) - (b2 : Int)) * r - ((a1 : Int) - (a2 : Int))
        = val i - val j := by dsimp [val, a1, a2, b1, b2]; ring
      _ = ((M : Int) * (val i / (M : Int)) + val i % (M : Int)) -
          ((M : Int) * (val j / (M : Int)) + val j % (M : Int)) := by rw [hdi, hdj]
      _ = (M : Int) * (val i / (M : Int) - val j / (M : Int)) := by rw [hmod]; ring

private lemma intSum_eq_zero (f : Nat → Int) :
    ∀ n, (∀ i < n, f i = 0) → intSum f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [intSum, intSum_eq_zero f n (fun i hi => h i (by omega)), h n (by omega), add_zero]

private lemma intSum_congr (f g : Nat → Int) :
    ∀ n, (∀ i < n, f i = g i) → intSum f n = intSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [intSum, intSum_congr f g n (fun i hi => h i (by omega)), h n (by omega)]

private lemma intSum_add (f g : Nat → Int) :
    ∀ n, intSum (fun i => f i + g i) n = intSum f n + intSum g n
  | 0 => rfl
  | n + 1 => by
    simp only [intSum, intSum_add f g n]
    ring

private lemma intSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, intSum (fun i => c * f i) n = c * intSum f n
  | 0 => by simp [intSum]
  | n + 1 => by
    simp only [intSum, intSum_mul_left c f n]
    ring

private lemma intSum_mul_right (f : Nat → Int) (c : Int) :
    ∀ n, intSum (fun i => f i * c) n = intSum f n * c
  | 0 => by simp [intSum]
  | n + 1 => by
    simp only [intSum, intSum_mul_right f c n]
    ring

private lemma intSum_succ_shift (f : Nat → Int) :
    ∀ n, intSum (fun i => f (i + 1)) n + f 0 = intSum f (n + 1)
  | 0 => by simp [intSum]
  | n + 1 => by
    have ih := intSum_succ_shift f n
    change intSum (fun i => f (i + 1)) n + f (n + 1) + f 0 = intSum f (n + 1) + f (n + 1)
    omega

private lemma intSum_rev :
    ∀ (k : Nat) (f : Nat → Int), intSum (fun i => f (k - i)) (k + 1) = intSum f (k + 1)
  | 0, f => by simp [intSum]
  | k + 1, f => by
    change intSum (fun i => f (k + 1 - i)) (k + 1) + f (k + 1 - (k + 1)) = intSum f (k + 2)
    have hcongr : intSum (fun i => f (k + 1 - i)) (k + 1) =
        intSum (fun i => f ((k - i) + 1)) (k + 1) := by
      apply intSum_congr
      intro i hi
      congr 1
      omega
    rw [Nat.sub_self, hcongr, intSum_rev k (fun j => f (j + 1)), intSum_succ_shift f (k + 1)]

private lemma polyMulCoeff_comm (f g : Nat → Int) (k : Nat) :
    polyMulCoeff f g k = polyMulCoeff g f k := by
  unfold polyMulCoeff
  rw [← intSum_rev k (fun i => f i * g (k - i))]
  apply intSum_congr
  intro i hi
  have hk : k - (k - i) = i := by omega
  rw [hk]
  ring

private lemma intSum_triangle_swap (F : Nat → Nat → Int) :
    ∀ k, intSum (fun i => intSum (fun j => F j (i - j)) (i + 1)) (k + 1) =
         intSum (fun j => intSum (fun l => F j l) (k - j + 1)) (k + 1)
  | 0 => by simp [intSum]
  | k + 1 => by
    have ih := intSum_triangle_swap F k
    calc
      intSum (fun i => intSum (fun j => F j (i - j)) (i + 1)) (k + 2)
        = intSum (fun i => intSum (fun j => F j (i - j)) (i + 1)) (k + 1) +
          intSum (fun j => F j (k + 1 - j)) (k + 2) := rfl
      _ = intSum (fun j => intSum (fun l => F j l) (k - j + 1)) (k + 1) +
          (intSum (fun j => F j (k + 1 - j)) (k + 1) + F (k + 1) 0) := by
            rw [ih]
            simp only [intSum, Nat.sub_self]
      _ = (intSum (fun j => intSum (fun l => F j l) (k - j + 1)) (k + 1) +
          intSum (fun j => F j (k + 1 - j)) (k + 1)) + F (k + 1) 0 := by ring
      _ = intSum (fun j => intSum (fun l => F j l) (k - j + 1) + F j (k + 1 - j)) (k + 1) +
          F (k + 1) 0 := by rw [← intSum_add]
      _ = intSum (fun j => intSum (fun l => F j l) (k + 1 - j + 1)) (k + 1) +
          intSum (fun l => F (k + 1) l) (k + 1 - (k + 1) + 1) := by
            congr 1
            · apply intSum_congr
              intro j hj
              have h1 : k + 1 - j = k - j + 1 := by omega
              rw [h1]
              rfl
            · simp [intSum]
      _ = intSum (fun j => intSum (fun l => F j l) (k + 1 - j + 1)) (k + 2) := rfl

private lemma polyMulCoeff_assoc (f g h : Nat → Int) (k : Nat) :
    polyMulCoeff (polyMulCoeff f g) h k = polyMulCoeff f (polyMulCoeff g h) k := by
  unfold polyMulCoeff
  have h1 : intSum (fun i => intSum (fun j => f j * g (i - j)) (i + 1) * h (k - i)) (k + 1) =
      intSum (fun i => intSum (fun j => f j * g (i - j) * h (k - (j + (i - j)))) (i + 1)) (k + 1) := by
    apply intSum_congr
    intro i hi
    rw [← intSum_mul_right]
    apply intSum_congr
    intro j hj
    have hji : j + (i - j) = i := by omega
    rw [hji]
  have h2 : intSum (fun j => f j * intSum (fun l => g l * h (k - j - l)) (k - j + 1)) (k + 1) =
      intSum (fun j => intSum (fun l => f j * g l * h (k - (j + l))) (k - j + 1)) (k + 1) := by
    apply intSum_congr
    intro j hj
    rw [← intSum_mul_left]
    apply intSum_congr
    intro l hl
    have hsub : k - (j + l) = k - j - l := by omega
    rw [hsub]
    ring
  rw [h1, h2]
  exact intSum_triangle_swap (fun j l => f j * g l * h (k - (j + l))) k

private lemma pade_unique (m n : Nat) (A P₁ P₂ Q₁ Q₂ : Nat → Int)
    (hP₁ : ∀ i, m < i → P₁ i = 0)
    (hP₂ : ∀ i, m < i → P₂ i = 0)
    (hQ₁ : ∀ j, n < j → Q₁ j = 0)
    (hQ₂ : ∀ j, n < j → Q₂ j = 0)
    (h1 : ∀ k, k ≤ m + n → polyMulCoeff Q₁ A k = P₁ k)
    (h2 : ∀ k, k ≤ m + n → polyMulCoeff Q₂ A k = P₂ k)
    (k : Nat) :
    polyMulCoeff P₁ Q₂ k = polyMulCoeff P₂ Q₁ k := by
  by_cases hk : k ≤ m + n
  · have hstep1 : polyMulCoeff Q₂ P₁ k = polyMulCoeff Q₂ (polyMulCoeff Q₁ A) k := by
      show intSum (fun i => Q₂ i * P₁ (k - i)) (k + 1) =
           intSum (fun i => Q₂ i * polyMulCoeff Q₁ A (k - i)) (k + 1)
      apply intSum_congr
      intro i hi
      rw [h1 (k - i) (by omega)]
    have hstep2 : polyMulCoeff Q₁ P₂ k = polyMulCoeff Q₁ (polyMulCoeff Q₂ A) k := by
      show intSum (fun i => Q₁ i * P₂ (k - i)) (k + 1) =
           intSum (fun i => Q₁ i * polyMulCoeff Q₂ A (k - i)) (k + 1)
      apply intSum_congr
      intro i hi
      rw [h2 (k - i) (by omega)]
    calc
      polyMulCoeff P₁ Q₂ k
        = polyMulCoeff Q₂ P₁ k := polyMulCoeff_comm P₁ Q₂ k
      _ = polyMulCoeff Q₂ (polyMulCoeff Q₁ A) k := hstep1
      _ = polyMulCoeff (polyMulCoeff Q₂ Q₁) A k := (polyMulCoeff_assoc Q₂ Q₁ A k).symm
      _ = polyMulCoeff (polyMulCoeff Q₁ Q₂) A k := by
            show intSum (fun i => polyMulCoeff Q₂ Q₁ i * A (k - i)) (k + 1) =
                 intSum (fun i => polyMulCoeff Q₁ Q₂ i * A (k - i)) (k + 1)
            apply intSum_congr
            intro i _
            rw [polyMulCoeff_comm Q₂ Q₁ i]
      _ = polyMulCoeff Q₁ (polyMulCoeff Q₂ A) k := polyMulCoeff_assoc Q₁ Q₂ A k
      _ = polyMulCoeff Q₁ P₂ k := hstep2.symm
      _ = polyMulCoeff P₂ Q₁ k := polyMulCoeff_comm Q₁ P₂ k
  · have hz1 : polyMulCoeff P₁ Q₂ k = 0 := by
      unfold polyMulCoeff
      apply intSum_eq_zero
      intro i hi
      by_cases him : m < i
      · rw [hP₁ i him, zero_mul]
      · rw [hQ₂ (k - i) (by omega), mul_zero]
    have hz2 : polyMulCoeff P₂ Q₁ k = 0 := by
      unfold polyMulCoeff
      apply intSum_eq_zero
      intro i hi
      by_cases him : m < i
      · rw [hP₂ i him, zero_mul]
      · rw [hQ₁ (k - i) (by omega), mul_zero]
    rw [hz1, hz2]

end OMA.S_mo_239668.Proof

theorem OMA.solution : type_of% @OMA.S_mo_239668.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a b ha hb
    refine ⟨OMA.S_mo_239668.Proof.schneider_det p a b,
            OMA.S_mo_239668.Proof.schneider_unit p a b ha hb, ?_⟩
    intro n m hnm
    have h := OMA.S_mo_239668.Proof.schneider_cauchy_aux p a b n (m - n)
    have hm : n + (m - n) = m := by omega
    rwa [hm] at h
  · intro M H r hM hH hMH
    exact OMA.S_mo_239668.Proof.mahler_dirichlet M H r hM hH hMH
  · intro m n A P₁ P₂ Q₁ Q₂ hP₁ hP₂ hQ₁ hQ₂ h1 h2 k
    exact OMA.S_mo_239668.Proof.pade_unique m n A P₁ P₂ Q₁ Q₂ hP₁ hP₂ hQ₁ hQ₂ h1 h2 k
