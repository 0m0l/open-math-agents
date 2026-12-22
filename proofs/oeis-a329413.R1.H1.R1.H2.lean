import OMAReductions.R_oeis_a329413_R1_H1_R1
import Mathlib

-- Step oeis-a329413.R1.H1.R1.H2: Prefix extension by induction: each step adds one or two large terms chosen with Dirichlet primes whose other shifted sums share a fixed factor
-- Credit: @jacobtop-tcg

namespace OMA.XgExt

def e (a b : ℕ) : ℕ := if (a + b).Prime then 1 else 0

lemma e_prime {a b : ℕ} (h : (a + b).Prime) : e a b = 1 := if_pos h

lemma e_not {a b : ℕ} (h : ¬ (a + b).Prime) : e a b = 0 := if_neg h

def W5 (a b c d f : ℕ) : ℕ :=
  e a b + e a c + e a d + e a f + e b c + e b d + e b f + e c d + e c f + e d f

def C4 (a b c d : ℕ) : ℕ := e a b + e a c + e a d + e b c + e b d + e c d

lemma ps_eq (s : ℕ → ℕ) (i : ℕ) :
    OMA.S_oeis_a329413.primeSums s i =
      W5 (s i) (s (i + 1)) (s (i + 2)) (s (i + 3)) (s (i + 4)) := by
  unfold OMA.S_oeis_a329413.primeSums W5 e
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  ring

lemma toolA (K : ℕ) (L : List (ℕ × ℕ)) (hne : ∀ p ∈ L, p.1 ≠ p.2)
    (hK : ∀ p ∈ L, p.1 ≤ K ∧ p.2 ≤ K) :
    ∃ P : ℕ, P.Prime ∧ K < P ∧ ∀ p ∈ L, ¬ (P + p.1 - p.2).Prime := by
  obtain ⟨a, haK, ha⟩ := Nat.exists_infinite_primes (K + 2)
  have hcop : ∀ p ∈ L, Nat.Coprime a (a + p.1 - p.2) := by
    intro p hp
    rw [Nat.Prime.coprime_iff_not_dvd ha]
    rintro ⟨c, hc⟩
    have h1 := hne p hp
    have h2 := hK p hp
    have hc0 : c ≠ 0 := by
      rintro rfl
      omega
    have hc1 : c ≠ 1 := by
      rintro rfl
      omega
    have hc2 : a * 2 ≤ a * c := Nat.mul_le_mul_left a (by omega)
    omega
  obtain ⟨M, hM⟩ : ∃ M, M = (L.map (fun p => a + p.1 - p.2)).prod := ⟨_, rfl⟩
  have hcM : Nat.Coprime a M := by
    rw [hM, Nat.coprime_list_prod_right_iff]
    intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hcop p hp
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_right] at hcM
    exact ha.ne_one hcM
  obtain ⟨P, hPgt, hP, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (a + K) hM0 (Nat.isCoprime_iff_coprime.mpr hcM)
  refine ⟨P, hP, by omega, ?_⟩
  intro p hp
  have h2 := hK p hp
  have hmod' : a ≡ P [MOD M] := (Int.natCast_modEq_iff.mp hmod).symm
  have hd : M ∣ P - a := (Nat.modEq_iff_dvd' (by omega)).mp hmod'
  have hm : (a + p.1 - p.2) ∣ M := by
    rw [hM]
    exact List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hd2 : (a + p.1 - p.2) ∣ P + p.1 - p.2 := by
    have h3 : P + p.1 - p.2 = (P - a) + (a + p.1 - p.2) := by omega
    rw [h3]
    exact dvd_add (dvd_trans hm hd) (dvd_refl _)
  exact Nat.not_prime_of_dvd_of_lt hd2 (by omega) (by omega)

def PreGood (t : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k + 4, 0 < t i) ∧ Set.InjOn t {i | i ≤ k + 4} ∧
    ∀ i ≤ k, OMA.S_oeis_a329413.primeSums t i = 2

def Good (t : ℕ → ℕ) (k : ℕ) : Prop :=
  PreGood t k ∧ 1 ≤ C4 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4))

lemma ext1 (t : ℕ → ℕ) (k y : ℕ) (h : PreGood t k) (hy : 0 < y) (hne : ∀ i ≤ k + 4, t i ≠ y)
    (hw : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) y = 2) :
    PreGood (Function.update t (k + 5) y) (k + 1) := by
  obtain ⟨hpos, hinj, hwin⟩ := h
  have hag : ∀ i ≤ k + 4, Function.update t (k + 5) y i = t i := by
    intro i hi
    exact Function.update_of_ne (by omega) _ _
  have hself : Function.update t (k + 5) y (k + 5) = y := Function.update_self ..
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases h5 : i = k + 5
    · rw [h5, hself]
      exact hy
    · rw [hag i (by omega)]
      exact hpos i (by omega)
  · intro a ha b hb hab
    have ha' : a ≤ k + 1 + 4 := ha
    have hb' : b ≤ k + 1 + 4 := hb
    by_cases ha5 : a = k + 5
    · by_cases hb5 : b = k + 5
      · rw [ha5, hb5]
      · exfalso
        rw [ha5, hself, hag b (by omega)] at hab
        exact hne b (by omega) hab.symm
    · by_cases hb5 : b = k + 5
      · exfalso
        rw [hb5, hself, hag a (by omega)] at hab
        exact hne a (by omega) hab
      · rw [hag a (by omega), hag b (by omega)] at hab
        exact hinj (show a ≤ k + 4 by omega) (show b ≤ k + 4 by omega) hab
  · intro i hi
    rw [ps_eq]
    by_cases hik : i ≤ k
    · rw [hag i (by omega), hag (i + 1) (by omega), hag (i + 2) (by omega),
        hag (i + 3) (by omega), hag (i + 4) (by omega), ← ps_eq t i]
      exact hwin i hik
    · have h1 : i = k + 1 := by omega
      subst h1
      change W5 (Function.update t (k + 5) y (k + 1)) (Function.update t (k + 5) y (k + 2))
        (Function.update t (k + 5) y (k + 3)) (Function.update t (k + 5) y (k + 4))
        (Function.update t (k + 5) y (k + 5)) = 2
      rw [hag (k + 1) (by omega), hag (k + 2) (by omega), hag (k + 3) (by omega),
        hag (k + 4) (by omega), hself]
      exact hw

lemma fin1 (t : ℕ → ℕ) (k y : ℕ) (hpre : PreGood t k) (hy : 0 < y)
    (hne : ∀ i ≤ k + 4, t i ≠ y)
    (hw : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) y = 2)
    (hinv : 1 ≤ C4 (t (k + 2)) (t (k + 3)) (t (k + 4)) y) :
    ∃ (t' : ℕ → ℕ) (k' : ℕ), k < k' ∧ Good t' k' ∧ ∀ i ≤ k + 4, t' i = t i := by
  have hag : ∀ i ≤ k + 4, Function.update t (k + 5) y i = t i := by
    intro i hi
    exact Function.update_of_ne (by omega) _ _
  have hself : Function.update t (k + 5) y (k + 5) = y := Function.update_self ..
  refine ⟨Function.update t (k + 5) y, k + 1, by omega, ⟨ext1 t k y hpre hy hne hw, ?_⟩, hag⟩
  change 1 ≤ C4 (Function.update t (k + 5) y (k + 2)) (Function.update t (k + 5) y (k + 3))
    (Function.update t (k + 5) y (k + 4)) (Function.update t (k + 5) y (k + 5))
  rw [hag (k + 2) (by omega), hag (k + 3) (by omega), hag (k + 4) (by omega), hself]
  exact hinv

lemma fin2 (t : ℕ → ℕ) (k y z : ℕ) (hpre : PreGood t k) (hy : 0 < y) (hz : 0 < z)
    (hney : ∀ i ≤ k + 4, t i ≠ y) (hnez : ∀ i ≤ k + 4, t i ≠ z) (hyz : y ≠ z)
    (hw1 : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) y = 2)
    (hw2 : W5 (t (k + 2)) (t (k + 3)) (t (k + 4)) y z = 2)
    (hinv : 1 ≤ C4 (t (k + 3)) (t (k + 4)) y z) :
    ∃ (t' : ℕ → ℕ) (k' : ℕ), k < k' ∧ Good t' k' ∧ ∀ i ≤ k + 4, t' i = t i := by
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℕ → ℕ, t1 = Function.update t (k + 5) y := ⟨_, rfl⟩
  have hag1 : ∀ i ≤ k + 4, t1 i = t i := by
    intro i hi
    rw [ht1]
    exact Function.update_of_ne (by omega) _ _
  have hs1 : t1 (k + 5) = y := by
    rw [ht1]
    exact Function.update_self ..
  have h1 : PreGood t1 (k + 1) := by
    rw [ht1]
    exact ext1 t k y hpre hy hney hw1
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℕ → ℕ, t2 = Function.update t1 (k + 6) z := ⟨_, rfl⟩
  have hag2 : ∀ i ≤ k + 5, t2 i = t1 i := by
    intro i hi
    rw [ht2]
    exact Function.update_of_ne (by omega) _ _
  have hs2 : t2 (k + 6) = z := by
    rw [ht2]
    exact Function.update_self ..
  have hne' : ∀ i ≤ k + 1 + 4, t1 i ≠ z := by
    intro i hi
    by_cases h5 : i = k + 5
    · rw [h5, hs1]
      exact hyz
    · rw [hag1 i (by omega)]
      exact hnez i (by omega)
  have hw' : W5 (t1 (k + 1 + 1)) (t1 (k + 1 + 2)) (t1 (k + 1 + 3)) (t1 (k + 1 + 4)) z = 2 := by
    change W5 (t1 (k + 2)) (t1 (k + 3)) (t1 (k + 4)) (t1 (k + 5)) z = 2
    rw [hag1 (k + 2) (by omega), hag1 (k + 3) (by omega), hag1 (k + 4) (by omega), hs1]
    exact hw2
  have h2 : PreGood t2 (k + 2) := by
    rw [ht2]
    exact ext1 t1 (k + 1) z h1 hz hne' hw'
  refine ⟨t2, k + 2, by omega, ⟨h2, ?_⟩, ?_⟩
  · change 1 ≤ C4 (t2 (k + 3)) (t2 (k + 4)) (t2 (k + 5)) (t2 (k + 6))
    rw [hag2 (k + 3) (by omega), hag2 (k + 4) (by omega), hag2 (k + 5) (by omega), hs2,
      hag1 (k + 3) (by omega), hag1 (k + 4) (by omega), hs1]
    exact hinv
  · intro i hi
    rw [hag2 i (by omega), hag1 i hi]

lemma step (t : ℕ → ℕ) (k : ℕ) (h : Good t k) :
    ∃ (t' : ℕ → ℕ) (k' : ℕ), k < k' ∧ Good t' k' ∧ ∀ i ≤ k + 4, t' i = t i := by
  obtain ⟨hpre, hinv⟩ := h
  have hpre' := hpre
  obtain ⟨hpos, hinj, hwin⟩ := hpre'
  obtain ⟨Mx, hMx⟩ : ∃ Mx, ∀ i ≤ k + 4, t i ≤ Mx :=
    ⟨∑ i ∈ Finset.range (k + 5), t i, fun i hi =>
      Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))⟩
  have hw0 := hwin k le_rfl
  rw [ps_eq] at hw0
  unfold W5 at hw0
  unfold C4 at hinv
  have hd : ∀ i j, i ≤ k + 4 → j ≤ k + 4 → i ≠ j → t i ≠ t j :=
    fun i j hi hj hij heq => hij (hinj hi hj heq)
  have p1 := hpos (k + 1) (by omega)
  have p2 := hpos (k + 2) (by omega)
  have p3 := hpos (k + 3) (by omega)
  have p4 := hpos (k + 4) (by omega)
  have m1 := hMx (k + 1) (by omega)
  have m2 := hMx (k + 2) (by omega)
  have m3 := hMx (k + 3) (by omega)
  have m4 := hMx (k + 4) (by omega)
  have d14 := hd (k + 1) (k + 4) (by omega) (by omega) (by omega)
  have d24 := hd (k + 2) (k + 4) (by omega) (by omega) (by omega)
  have d34 := hd (k + 3) (k + 4) (by omega) (by omega) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = e (t (k + 1)) (t (k + 2)) + e (t (k + 1)) (t (k + 3)) +
      e (t (k + 1)) (t (k + 4)) + e (t (k + 2)) (t (k + 3)) + e (t (k + 2)) (t (k + 4)) +
      e (t (k + 3)) (t (k + 4)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = e (t (k + 2)) (t (k + 3)) + e (t (k + 2)) (t (k + 4)) +
      e (t (k + 3)) (t (k + 4)) := ⟨_, rfl⟩
  have hcases : c = 1 ∨ (c = 2 ∧ 1 ≤ D) ∨ (c = 2 ∧ D = 0) := by omega
  rcases hcases with hc1 | ⟨hc2, hD1⟩ | ⟨hc2, hD0⟩
  · obtain ⟨P, hP, hPK, hPn⟩ := toolA (2 * Mx)
      [(t (k + 1), t (k + 4)), (t (k + 2), t (k + 4)), (t (k + 3), t (k + 4))]
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl
        · exact d14
        · exact d24
        · exact d34)
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> dsimp only <;> omega)
    have n1 := hPn (t (k + 1), t (k + 4)) (by simp)
    have n2 := hPn (t (k + 2), t (k + 4)) (by simp)
    have n3 := hPn (t (k + 3), t (k + 4)) (by simp)
    dsimp only at n1 n2 n3
    have e1 : e (t (k + 1)) (P - t (k + 4)) = 0 :=
      e_not (by rw [show t (k + 1) + (P - t (k + 4)) = P + t (k + 1) - t (k + 4) by omega]; exact n1)
    have e2 : e (t (k + 2)) (P - t (k + 4)) = 0 :=
      e_not (by rw [show t (k + 2) + (P - t (k + 4)) = P + t (k + 2) - t (k + 4) by omega]; exact n2)
    have e3 : e (t (k + 3)) (P - t (k + 4)) = 0 :=
      e_not (by rw [show t (k + 3) + (P - t (k + 4)) = P + t (k + 3) - t (k + 4) by omega]; exact n3)
    have e4 : e (t (k + 4)) (P - t (k + 4)) = 1 :=
      e_prime (by rw [show t (k + 4) + (P - t (k + 4)) = P by omega]; exact hP)
    exact fin1 t k (P - t (k + 4)) hpre (by omega)
      (fun i hi => by have := hMx i hi; omega)
      (by unfold W5; omega) (by unfold C4; omega)
  · obtain ⟨P, hP, hPK, hPn⟩ := toolA Mx
      [(t (k + 1), 0), (t (k + 2), 0), (t (k + 3), 0), (t (k + 4), 0)]
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> dsimp only <;> omega)
    have n1 := hPn (t (k + 1), 0) (by simp)
    have n2 := hPn (t (k + 2), 0) (by simp)
    have n3 := hPn (t (k + 3), 0) (by simp)
    have n4 := hPn (t (k + 4), 0) (by simp)
    dsimp only at n1 n2 n3 n4
    have e1 : e (t (k + 1)) P = 0 :=
      e_not (by rw [show t (k + 1) + P = P + t (k + 1) - 0 by omega]; exact n1)
    have e2 : e (t (k + 2)) P = 0 :=
      e_not (by rw [show t (k + 2) + P = P + t (k + 2) - 0 by omega]; exact n2)
    have e3 : e (t (k + 3)) P = 0 :=
      e_not (by rw [show t (k + 3) + P = P + t (k + 3) - 0 by omega]; exact n3)
    have e4 : e (t (k + 4)) P = 0 :=
      e_not (by rw [show t (k + 4) + P = P + t (k + 4) - 0 by omega]; exact n4)
    exact fin1 t k P hpre (by omega)
      (fun i hi => by have := hMx i hi; omega)
      (by unfold W5; omega) (by unfold C4; omega)
  · obtain ⟨P1, hP1, hP1K, hP1n⟩ := toolA (2 * Mx)
      [(t (k + 2), t (k + 4)), (t (k + 3), t (k + 4))]
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact d24
        · exact d34)
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> dsimp only <;> omega)
    obtain ⟨P2, hP2, hP2K, hP2n⟩ := toolA (2 * P1 + 2 * Mx)
      [(t (k + 4) + t (k + 1), P1), (t (k + 4) + t (k + 2), P1), (t (k + 4) + t (k + 3), P1),
        (t (k + 4) + t (k + 4), P1)]
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> dsimp only <;> omega)
    have z2 := hP1n (t (k + 2), t (k + 4)) (by simp)
    have z3 := hP1n (t (k + 3), t (k + 4)) (by simp)
    have n1 := hP2n (t (k + 4) + t (k + 1), P1) (by simp)
    have n2 := hP2n (t (k + 4) + t (k + 2), P1) (by simp)
    have n3 := hP2n (t (k + 4) + t (k + 3), P1) (by simp)
    have n4 := hP2n (t (k + 4) + t (k + 4), P1) (by simp)
    dsimp only at z2 z3 n1 n2 n3 n4
    obtain ⟨y, hy⟩ : ∃ y, y = P2 + t (k + 4) - P1 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = P1 - t (k + 4) := ⟨_, rfl⟩
    have e1 : e (t (k + 1)) y = 0 :=
      e_not (by rw [show t (k + 1) + y = P2 + (t (k + 4) + t (k + 1)) - P1 by omega]; exact n1)
    have e2 : e (t (k + 2)) y = 0 :=
      e_not (by rw [show t (k + 2) + y = P2 + (t (k + 4) + t (k + 2)) - P1 by omega]; exact n2)
    have e3 : e (t (k + 3)) y = 0 :=
      e_not (by rw [show t (k + 3) + y = P2 + (t (k + 4) + t (k + 3)) - P1 by omega]; exact n3)
    have e4 : e (t (k + 4)) y = 0 :=
      e_not (by rw [show t (k + 4) + y = P2 + (t (k + 4) + t (k + 4)) - P1 by omega]; exact n4)
    have f2 : e (t (k + 2)) z = 0 :=
      e_not (by rw [show t (k + 2) + z = P1 + t (k + 2) - t (k + 4) by omega]; exact z2)
    have f3 : e (t (k + 3)) z = 0 :=
      e_not (by rw [show t (k + 3) + z = P1 + t (k + 3) - t (k + 4) by omega]; exact z3)
    have f4 : e (t (k + 4)) z = 1 :=
      e_prime (by rw [show t (k + 4) + z = P1 by omega]; exact hP1)
    have f5 : e y z = 1 :=
      e_prime (by rw [show y + z = P2 by omega]; exact hP2)
    exact fin2 t k y z hpre (by omega) (by omega)
      (fun i hi => by have := hMx i hi; omega)
      (fun i hi => by have := hMx i hi; omega)
      (by omega) (by unfold W5; omega) (by unfold W5; omega) (by unfold C4; omega)

lemma main (t : ℕ → ℕ) (n : ℕ) (hn : 4 ≤ n) (hpos : ∀ i ≤ n, 0 < t i)
    (hinj : Set.InjOn t {i | i ≤ n})
    (hwin : ∀ i : ℕ, i + 4 ≤ n → OMA.S_oeis_a329413.primeSums t i = 2)
    (hex : ∃ i j : ℕ, n - 3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime) :
    ∃ u : ℕ → ℕ, OMA.S_oeis_a329413.IsValid u ∧ ∀ i ≤ n, u i = t i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hG : Good t k := by
    refine ⟨⟨hpos, hinj, fun i hi => hwin i (by omega)⟩, ?_⟩
    obtain ⟨i, j, hi, hij, hj, hp⟩ := hex
    have hi' : i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by omega
    have hj' : j = k + 2 ∨ j = k + 3 ∨ j = k + 4 := by omega
    have h1 := e_prime hp
    unfold C4
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> omega
  have hstep : ∀ p : {p : (ℕ → ℕ) × ℕ // Good p.1 p.2},
      ∃ q : {p : (ℕ → ℕ) × ℕ // Good p.1 p.2},
        p.1.2 < q.1.2 ∧ ∀ i ≤ p.1.2 + 4, q.1.1 i = p.1.1 i := by
    rintro ⟨⟨t0, k0⟩, h0⟩
    obtain ⟨t', k', hk, hG', hag⟩ := step t0 k0 h0
    exact ⟨⟨(t', k'), hG'⟩, hk, hag⟩
  choose F hF1 hF2 using hstep
  obtain ⟨seq, hseq0, hseq⟩ : ∃ seq : ℕ → {p : (ℕ → ℕ) × ℕ // Good p.1 p.2},
      seq 0 = ⟨(t, k), hG⟩ ∧ ∀ j, seq (j + 1) = F (seq j) :=
    ⟨fun j => Nat.rec ⟨(t, k), hG⟩ (fun _ q => F q) j, rfl, fun _ => rfl⟩
  have hmono : ∀ j m, (seq j).1.2 ≤ (seq (j + m)).1.2 := by
    intro j m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [← add_assoc, hseq]
      have h1 := hF1 (seq (j + m))
      omega
  have hN : ∀ j, k + j ≤ (seq j).1.2 := by
    intro j
    induction j with
    | zero =>
      rw [hseq0]
      exact Nat.le_refl k
    | succ j ih =>
      rw [hseq]
      have h1 := hF1 (seq j)
      omega
  have hT : ∀ j m i, i ≤ (seq j).1.2 + 4 → (seq (j + m)).1.1 i = (seq j).1.1 i := by
    intro j m
    induction m with
    | zero =>
      intro i _
      rfl
    | succ m ih =>
      intro i hi
      rw [← add_assoc, hseq, hF2 (seq (j + m)) i (by have h1 := hmono j m; omega)]
      exact ih i hi
  have hu : ∀ i j, i ≤ j → (seq j).1.1 i = (seq i).1.1 i := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hT i m i (by have h1 := hN i; omega)
  obtain ⟨u, hu0⟩ : ∃ u : ℕ → ℕ, ∀ i, u i = (seq i).1.1 i := ⟨fun i => (seq i).1.1 i, fun _ => rfl⟩
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hu0]
    exact (seq i).2.1.1 i (by have h1 := hN i; omega)
  · intro a b hab
    rw [hu0 a, hu0 b] at hab
    have ha := hu a (max a b) (le_max_left _ _)
    have hb := hu b (max a b) (le_max_right _ _)
    have h1 := hN (max a b)
    have h2 := le_max_left a b
    have h3 := le_max_right a b
    apply (seq (max a b)).2.1.2.1 (show a ≤ (seq (max a b)).1.2 + 4 by omega)
      (show b ≤ (seq (max a b)).1.2 + 4 by omega)
    rw [ha, hb]
    exact hab
  · intro i
    rw [ps_eq, hu0 i, hu0 (i + 1), hu0 (i + 2), hu0 (i + 3), hu0 (i + 4),
      ← hu i (i + 4) (by omega), ← hu (i + 1) (i + 4) (by omega),
      ← hu (i + 2) (i + 4) (by omega), ← hu (i + 3) (i + 4) (by omega),
      ← ps_eq (seq (i + 4)).1.1 i]
    exact (seq (i + 4)).2.1.2.2 i (by have h1 := hN (i + 4); omega)
  · intro i hi
    rw [hu0 i]
    have h1 := hT 0 i i (by rw [hseq0]; exact hi)
    rw [zero_add, hseq0] at h1
    exact h1

end OMA.XgExt

theorem OMA.solution : OMA.R_oeis_a329413_R1_H1_R1.H2 := by
  show ∀ (t : ℕ → ℕ) (n : ℕ), 4 ≤ n → (∀ i ≤ n, 0 < t i) → Set.InjOn t {i | i ≤ n} → (∀ i : ℕ, i + 4 ≤ n → OMA.S_oeis_a329413.primeSums t i = 2) → (∃ i j : ℕ, n - 3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime) → ∃ u : ℕ → ℕ, OMA.S_oeis_a329413.IsValid u ∧ ∀ i ≤ n, u i = t i
  exact OMA.XgExt.main
