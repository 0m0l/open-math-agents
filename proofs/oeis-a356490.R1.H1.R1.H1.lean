import OMAReductions.R_oeis_a356490_R1_H1_R1

-- Step oeis-a356490.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a356490.R1.H1.R1
-- Credit: @survexman

/-! T symmetric of even size m, even diagonal, odd off-diagonal: write T = (2E - 1) + J. Over ZMod 8,
Y = 2E - 1 has inverse -(1 + 2E + 4E^2), so det T = det Y * (1 - m - 2 sum E - 4 sum E^2) by the matrix
determinant lemma. det (1 + 2F) mod 8 comes from det_one_add_smul at r = 2 and the square
det (1 + 4 (F + F^2)) mod 16. Symmetry and parity bookkeeping give det T = (-1)^c (1 + 2c - m) mod 8,
c = #{i : T i i = 2 mod 4}. The symmetric block satisfies these hypotheses. -/

namespace A356M8

open Matrix Finset

theorem sum_symm_parity : ∀ (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ), (∀ i j, E i j = E j i) →
    ∃ k : ℤ, ∑ i, ∑ j, E i j = ∑ i, E i i + 2 * k := by
  intro n
  induction n with
  | zero => intro E _; exact ⟨0, by simp⟩
  | succ n ih =>
    intro E hE
    obtain ⟨k, hk⟩ := ih (fun i j => E i.succ j.succ) (fun i j => hE _ _)
    refine ⟨k + ∑ j : Fin n, E 0 j.succ, ?_⟩
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    rw [hk]
    have : ∑ i : Fin n, E i.succ 0 = ∑ j : Fin n, E 0 j.succ :=
      Finset.sum_congr rfl (fun i _ => hE _ _)
    rw [this]
    ring

/-- `det (1 + 2F)` modulo 8. -/
theorem det_one_add_two {n : ℕ} (F : Matrix (Fin n) (Fin n) ℤ) :
    ∃ X : ℤ, det (1 + (2 : ℤ) • F) =
      1 + 2 * trace F + 2 * trace (F * F) - 2 * trace F ^ 2 + 8 * X := by
  obtain h1 := det_one_add_smul (2 : ℤ) F
  obtain h2 := det_one_add_smul (4 : ℤ) (F + F * F)
  set Q := (det (1 + (Polynomial.X : Polynomial ℤ) • F.map Polynomial.C)).divX.divX.eval 2
  set Q' := (det (1 + (Polynomial.X : Polynomial ℤ) • (F + F * F).map Polynomial.C)).divX.divX.eval 4
  have hsq : (1 + (2 : ℤ) • F) * (1 + (2 : ℤ) • F) = 1 + (4 : ℤ) • (F + F * F) := by
    have h2 : (2 : ℤ) • F = F + F := two_smul ℤ F
    have h4 : ∀ X : Matrix (Fin n) (Fin n) ℤ, (4 : ℤ) • X = X + X + X + X := by
      intro X; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [h2, h4]
    noncomm_ring
  have hD : det (1 + (2 : ℤ) • F) * det (1 + (2 : ℤ) • F) = det (1 + (4 : ℤ) • (F + F * F)) := by
    rw [← det_mul, hsq]
  rw [h1, h2, trace_add] at hD
  set t := trace F
  set t2 := trace (F * F)
  have e : 4 * (2 * Q) = 4 * (t2 - t ^ 2 - 4 * (Q ^ 2 + t * Q - Q')) := by
    linear_combination hD
  have e2 : 2 * Q = t2 - t ^ 2 - 4 * (Q ^ 2 + t * Q - Q') := by
    have := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) e
    exact this
  refine ⟨-(Q ^ 2 + t * Q - Q'), ?_⟩
  rw [h1]
  linear_combination 2 * e2

theorem yw {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 8)) :
    (-(1 - (2 : ℕ) • A)) * (-(1 + (2 : ℕ) • A + (4 : ℕ) • (A * A))) = 1 := by
  have h : (-(1 - (2 : ℕ) • A)) * (-(1 + (2 : ℕ) • A + (4 : ℕ) • (A * A))) =
      1 - (8 : ℕ) • (A * A * A) := by noncomm_ring
  rw [h]
  have h8 : (8 : ℕ) • (A * A * A) = 0 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul]
    have : ((8 : ℕ) : ZMod 8) = 0 := by decide
    rw [this, zero_mul]
  rw [h8, sub_zero]

theorem key8 {m : ℕ} (hm : Even m) (T : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, T i j = T j i) (hd : ∀ i, Even (T i i))
    (ho : ∀ i j, i ≠ j → Odd (T i j)) :
    T.det % 8 = ((-1 : ℤ) ^ (m - (univ.filter (fun i => T i i % 4 = 2)).card) *
      (1 + 2 * ((univ.filter (fun i => T i i % 4 = 2)).card : ℤ) - (m : ℤ))) % 8 := by
  have hdiv : ∀ i j, (2 : ℤ) ∣ T i j - (if i = j then 0 else 1) := by
    intro i j
    by_cases h : i = j
    · subst h; simp only [if_true, sub_zero]; exact even_iff_two_dvd.mp (hd i)
    · simp only [h, if_false]
      obtain ⟨a, ha⟩ := ho i j h
      exact ⟨a, by rw [ha]; ring⟩
  let E : Matrix (Fin m) (Fin m) ℤ := fun i j => (T i j - (if i = j then 0 else 1)) / 2
  have hE : ∀ i j, T i j = 2 * E i j + (if i = j then 0 else 1) := by
    intro i j
    have := Int.mul_ediv_cancel' (hdiv i j)
    simp only [E]
    omega
  have hEs : ∀ i j, E i j = E j i := by
    intro i j
    simp only [E, hs i j, eq_comm (a := i)]
  set c := (univ.filter (fun i => T i i % 4 = 2)).card with hc
  -- integer facts
  obtain ⟨k, hk⟩ := sum_symm_parity m E hEs
  let G : Matrix (Fin m) (Fin m) ℤ := fun i j => E i j * (E i j - 1) / 2
  have hG : ∀ i j, E i j * (E i j - 1) = 2 * G i j := by
    intro i j
    have : (2 : ℤ) ∣ E i j * (E i j - 1) := by
      have := Int.even_mul_pred_self (E i j)
      exact even_iff_two_dvd.mp this
    simp only [G]; omega
  obtain ⟨k3, hk3⟩ := sum_symm_parity m G (fun i j => by simp only [G, hEs i j])
  -- trace (E * E)
  have ht2 : trace (E * E) = ∑ i, ∑ j, E i j * E i j := by
    simp only [trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hEs j i]))
  -- sum of E * E entries
  let r : Fin m → ℤ := fun l => ∑ j, E l j
  have hS2 : ∑ i, ∑ j, (E * E) i j = ∑ l, r l * r l := by
    calc ∑ i, ∑ j, (E * E) i j = ∑ i, ∑ j, ∑ l, E i l * E l j := by
          simp only [Matrix.mul_apply]
      _ = ∑ i, ∑ l, ∑ j, E i l * E l j :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ l, ∑ i, ∑ j, E i l * E l j := Finset.sum_comm
      _ = ∑ l, (∑ i, E i l) * (∑ j, E l j) := by
          simp only [Finset.sum_mul_sum]
      _ = ∑ l, r l * r l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          simp only [r]
          congr 1
          exact Finset.sum_congr rfl (fun i _ => hEs i l)
  have hr : ∃ j2 : ℤ, ∑ l, r l * r l = ∑ l, r l + 2 * j2 := by
    refine ⟨∑ l, (r l * (r l - 1) / 2), ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have : (2 : ℤ) ∣ r l * (r l - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self _)
    have := Int.mul_ediv_cancel' this
    linear_combination -this
  obtain ⟨j2, hj2⟩ := hr
  have hrS : ∑ l, r l = ∑ i, ∑ j, E i j := rfl
  -- diagonal facts
  let b : Fin m → ℤ := fun i => if T i i % 4 = 2 then 1 else 0
  have hcb : (c : ℤ) = ∑ i, b i := by
    simp only [b, hc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiag : ∀ i, (∃ e : ℤ, E i i = b i + 2 * e) ∧ (∃ z : ℤ, E i i * E i i = b i + 4 * z) := by
    intro i
    have hTi := hE i i
    simp only [if_true, add_zero] at hTi
    by_cases hb : T i i % 4 = 2
    · have hbi : b i = 1 := by simp only [b, hb, if_true]
      rw [hbi]
      have hodd : E i i % 2 = 1 := by omega
      refine ⟨⟨E i i / 2, by omega⟩, ⟨(E i i / 2) * (E i i / 2 + 1), ?_⟩⟩
      have h2 : E i i = 2 * (E i i / 2) + 1 := by omega
      set q := E i i / 2
      rw [h2]; ring
    · have hbi : b i = 0 := by simp only [b, hb, if_false]
      rw [hbi]
      have hev : E i i % 2 = 0 := by omega
      refine ⟨⟨E i i / 2, by omega⟩, ⟨(E i i / 2) * (E i i / 2), ?_⟩⟩
      have h2 : E i i = 2 * (E i i / 2) := by omega
      set q := E i i / 2
      rw [h2]; ring
  choose hdA hdB using hdiag
  choose e he using hdA
  choose z hz using hdB
  have ht : ∑ i, E i i = c + 2 * ∑ i, e i := by
    rw [hcb, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => he i)
  have hdsq : ∑ i, E i i * E i i = c + 4 * ∑ i, z i := by
    rw [hcb, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hz i)
  -- relation trace (E*E) = S + sum (d^2 - d) + 4 k3
  have hGsum : ∑ i, ∑ j, E i j * E i j = ∑ i, ∑ j, E i j + (∑ i, E i i * E i i - ∑ i, E i i)
      + 4 * k3 := by
    have h1 : ∑ i, ∑ j, E i j * E i j - ∑ i, ∑ j, E i j = 2 * ∑ i, ∑ j, G i j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      linear_combination hG i j
    have h2 : ∑ i, E i i * E i i - ∑ i, E i i = 2 * ∑ i, G i i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      linear_combination hG i i
    linear_combination h1 - h2 + 2 * hk3
  -- determinant of Y
  obtain ⟨X, hX⟩ := det_one_add_two (-E)
  simp only [trace_neg, neg_mul_neg] at hX
  -- now ZMod 8
  obtain ⟨rr, hrr⟩ := hm
  suffices key : ((T.det : ℤ) : ZMod 8) = (((-1 : ℤ) ^ (m - c) * (1 + 2 * (c : ℤ) - (m : ℤ)) : ℤ) : ZMod 8) by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff' _ _ 8).mp key
  rw [Int.cast_det]
  let Ez : Matrix (Fin m) (Fin m) (ZMod 8) := E.map (Int.cast)
  let Y : Matrix (Fin m) (Fin m) (ZMod 8) := -(1 - (2 : ℕ) • Ez)
  let W : Matrix (Fin m) (Fin m) (ZMod 8) := -(1 + (2 : ℕ) • Ez + (4 : ℕ) • (Ez * Ez))
  have hYW : Y * W = 1 := yw Ez
  let one : Fin m → ZMod 8 := fun _ => 1
  have hTz : (T.map (Int.cast : ℤ → ZMod 8)) =
      Y + replicateCol (Fin 1) one * replicateRow (Fin 1) one := by
    ext i j
    simp only [Matrix.map_apply, Y, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Ez, one, Matrix.mul_apply,
      replicateCol_apply, replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
    simp only [nsmul_eq_mul]
    rw [hE i j]
    split_ifs <;> push_cast <;> ring
  have hfac : Y + replicateCol (Fin 1) one * replicateRow (Fin 1) one =
      Y * (1 + replicateCol (Fin 1) (W *ᵥ one) * replicateRow (Fin 1) one) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.replicateCol_mulVec,
      ← Matrix.mul_assoc, hYW, Matrix.one_mul]
  have hd1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (W *ᵥ one) one
  rw [hTz, hfac, det_mul]
  erw [hd1]
  have hdetY : Y.det = ((det (1 + (2 : ℤ) • (-E)) : ℤ) : ZMod 8) := by
    rw [Int.cast_det]
    simp only [Y]
    rw [det_neg, Fintype.card_fin, Even.neg_one_pow ⟨rr, hrr⟩, one_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Ez, Matrix.neg_apply, smul_eq_mul]
    simp only [nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hdot : one ⬝ᵥ (W *ᵥ one) = -(m : ZMod 8) - 2 * ((∑ i, ∑ j, E i j : ℤ) : ZMod 8)
      - 4 * ((∑ i, ∑ j, (E * E) i j : ℤ) : ZMod 8) := by
    simp only [dotProduct, mulVec, one, W, one_mul, mul_one, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply]
    simp only [nsmul_eq_mul]
    simp [Ez, Finset.sum_add_distrib, Finset.mul_sum, Matrix.mul_apply]
    ring
  have htr : E.trace = ∑ i, E i i := rfl
  rw [hdetY, hdot, hX, hS2, hj2, hrS, ht2, hGsum, htr, hk, ht, hdsq]
  generalize ∑ i, e i = s
  generalize ∑ i, z i = zz
  have hcle : c ≤ m := by
    have := Finset.card_filter_le (univ : Finset (Fin m)) (fun i => T i i % 4 = 2)
    simpa using this
  rcases Nat.even_or_odd' c with ⟨a, hca | hca⟩
  · have hev : Even (m - c) := (Nat.even_sub hcle).mpr (iff_of_true ⟨rr, hrr⟩ ⟨a, by omega⟩)
    rw [hev.neg_one_pow, hca, hrr]
    push_cast
    ring_nf
    reduce_mod_char
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination (3 * (a : ZMod 8)) * h8
  · have hod : Odd (m - c) := by
      rcases Nat.even_or_odd (m - c) with h | h
      · exfalso
        have := (Nat.even_sub hcle).mp h
        have hce : Even c := this.mp ⟨rr, hrr⟩
        rw [hca] at hce
        exact Nat.not_even_two_mul_add_one a hce
      · exact h
    rw [hod.neg_one_pow, hca, hrr]
    push_cast
    ring_nf
    reduce_mod_char
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination (-3 * (a : ZMod 8)) * h8

noncomputable def pI (r : ℕ) : ℤ := (Nat.nth Nat.Prime r : ℤ)

noncomputable def sB (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j =>
    pI (Int.natAbs ((i : ℤ) - j)) + pI (2 * k - i.val - j.val) -
      pI (k - i.val) * pI (k - j.val)

noncomputable def cnt (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun r => Nat.nth Nat.Prime (2 * r) % 4 = 1)).card

noncomputable def sM8 (k : ℕ) : ℤ :=
  ((-1 : ℤ) ^ (k - cnt k) * (1 + 2 * (cnt k : ℤ) - (k : ℤ))) % 8

theorem odd_pI {r : ℕ} (hr : 0 < r) : Odd (pI r) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
  have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime hr
  rw [Nat.nth_prime_zero_eq_two] at ht
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨(m : ℤ), by unfold pI; exact_mod_cast hm⟩

theorem pI_zero : pI 0 = 2 := by
  simp [pI, Nat.nth_prime_zero_eq_two]

theorem glue (k : ℕ) (hke : Even k) : (sB k).det % 8 = sM8 k := by
  have hs : ∀ i j, sB k i j = sB k j i := by
    intro i j
    have h1 : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by
      rw [← Int.natAbs_neg, neg_sub]
    have h2 : 2 * k - i.val - j.val = 2 * k - j.val - i.val := by omega
    simp only [sB, Matrix.of_apply, h1, h2]
    ring
  have hdiag : ∀ i : Fin k, sB k i i = 2 + pI (2 * (k - i.val)) - pI (k - i.val) ^ 2 := by
    intro i
    have h2 : 2 * k - i.val - i.val = 2 * (k - i.val) := by omega
    simp only [sB, Matrix.of_apply, sub_self, Int.natAbs_zero, pI_zero, h2]
    ring
  have hd : ∀ i, Even (sB k i i) := by
    intro i
    rw [hdiag i]
    obtain ⟨a, ha⟩ := odd_pI (r := 2 * (k - i.val)) (by omega)
    obtain ⟨b, hb⟩ := odd_pI (r := k - i.val) (by omega)
    rw [ha, hb]
    exact ⟨1 + a - 2 * b ^ 2 - 2 * b, by ring⟩
  have ho : ∀ i j, i ≠ j → Odd (sB k i j) := by
    intro i j hij
    have hpos1 : 0 < Int.natAbs ((i : ℤ) - j) := by
      have hne : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
      exact Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)))
    obtain ⟨a, ha⟩ := odd_pI hpos1
    obtain ⟨b, hb⟩ := odd_pI (r := 2 * k - i.val - j.val) (by omega)
    obtain ⟨c, hc⟩ := odd_pI (r := k - i.val) (by omega)
    obtain ⟨d, hd⟩ := odd_pI (r := k - j.val) (by omega)
    simp only [sB, Matrix.of_apply]
    rw [ha, hb, hc, hd]
    exact ⟨a + b - 2 * c * d - c - d, by ring⟩
  have hkey := key8 hke (sB k) hs hd ho
  have hcard : (univ.filter (fun i => sB k i i % 4 = 2)).card = cnt k := by
    unfold cnt
    have hiff : ∀ i : Fin k, sB k i i % 4 = 2 ↔ Nat.nth Nat.Prime (2 * (k - i.val)) % 4 = 1 := by
      intro i
      rw [hdiag i]
      obtain ⟨b, hb⟩ := odd_pI (r := k - i.val) (by omega)
      rw [hb]
      have : pI (2 * (k - i.val)) = (Nat.nth Nat.Prime (2 * (k - i.val)) : ℤ) := rfl
      rw [this]
      obtain ⟨a, ha⟩ := odd_pI (r := 2 * (k - i.val)) (by omega)
      unfold pI at ha
      generalize Nat.nth Nat.Prime (2 * (k - i.val)) = P at ha ⊢
      have hsq : (2 * b + 1) ^ 2 = 4 * (b ^ 2 + b) + 1 := by ring
      rw [hsq]
      omega
    refine Finset.card_bij' (fun i _ => k - i.val) (fun r _ => (⟨k - r, by
        simp only [Finset.mem_filter, Finset.mem_Icc] at *; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, (hiff i).mp hi⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hiff]
      have : k - (k - r) = r := by omega
      simp only [this]
      exact hr.2
    · intro i hi
      ext
      simp only
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      simp only
      omega
  rw [hkey, hcard]
  rfl

end A356M8

theorem OMA.solution : OMA.R_oeis_a356490_R1_H1_R1.H1 := by
  intro k _ hke
  exact A356M8.glue k hke
