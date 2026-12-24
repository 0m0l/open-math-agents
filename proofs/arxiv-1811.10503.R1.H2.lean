import OMAReductions.R_arxiv_1811_10503_R1
import Mathlib

-- Step arxiv-1811.10503.R1.H2: hypothesis H2 of reduction arxiv-1811.10503.R1
-- Credit: @poyih
-- Combines two merged upstream files (no external proof imports):
--   1. reductions/arxiv-1811.10503.R2.lean (@ethduke): reduces arbitrary groups in Type
--      to fully blocked subsets of finite abelian groups of size n >= 4 (H1, H2).
--   2. proofs/mo-316921.lean (@Valdemar1703): SunFinite.full_ordering proves the conjecture
--      for every subset A of a finite group G with A.card + 1 < (Fintype.card G).minFac.
-- A Cauchy-theorem bridge derives A.card + 1 < (Fintype.card G).minFac from the order gap,
-- proving both R2.H1 (4 <= n <= 7) and R2.H2 (8 <= n) simultaneously.

namespace Arxiv1811R2

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 7 → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

namespace SunLeThree

theorem eq_one_of_prime_pow {G : Type*} [Group G] {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n + 1)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (g : G) (hg : g ^ p = 1) : g = 1 := by
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hg) with h | h
  · exact orderOf_eq_one_iff.mp h
  · exfalso
    apply hG g
    rw [h, Finset.mem_Icc]
    exact ⟨hp.two_le, hpn⟩

theorem cancel_pow {G : Type*} [Group G] {v : G} {m n : ℕ} (b : ℕ) (hb : n = m + b)
    (h : v ^ n = v ^ m) : v ^ b = 1 := by
  subst hb
  apply mul_left_cancel (a := v ^ m)
  rw [← pow_add, h, mul_one]

/-! Incompatible pairs of relations on one pair of distinct elements. -/

theorem inc1 {G : Type*} [Group G] {u v : G} (huv : u ≠ v) (h1 : u = v ^ 2) (h2 : u = v ^ 3) :
    False := by
  have e : v ^ 3 = v ^ 2 := h2.symm.trans h1
  have hv : v = 1 := by
    have := cancel_pow 1 rfl e
    rwa [pow_one] at this
  exact huv (by rw [h1, hv, one_pow])

theorem inc2 {G : Type*} [Group G] {u v : G} (huv : u ≠ v) (h1 : u = v ^ 2)
    (h2 : u ^ 2 = v ^ 3) : False := by
  have e : v ^ 4 = v ^ 3 := by
    have e1 : v ^ 4 = (v ^ 2) ^ 2 := pow_mul v 2 2
    rw [e1, ← h1]
    exact h2
  have hv : v = 1 := by
    have := cancel_pow 1 rfl e
    rwa [pow_one] at this
  exact huv (by rw [h1, hv, one_pow])

theorem inc3 {G : Type*} [Group G] (t3 : ∀ g : G, g ^ 3 = 1 → g = 1) {u v : G} (huv : u ≠ v)
    (h1 : u = v ^ 2) (h2 : v = u ^ 2) : False := by
  have e : v ^ 4 = v ^ 1 := by
    have e1 : v ^ 4 = (v ^ 2) ^ 2 := pow_mul v 2 2
    rw [e1, ← h1, ← h2, pow_one]
  have hv : v = 1 := t3 v (cancel_pow 3 rfl e)
  exact huv (by rw [h1, hv, one_pow])

theorem inc4 {G : Type*} [Group G] (t2 : ∀ g : G, g ^ 2 = 1 → g = 1) {u v : G} (huv : u ≠ v)
    (h1 : u = v ^ 2) (h2 : v ^ 2 = u ^ 3) : False := by
  have e : u ^ 3 = u ^ 1 := by rw [← h2, ← h1, pow_one]
  have hu : u = 1 := t2 u (cancel_pow 2 rfl e)
  have hv : v = 1 := t2 v (by rw [← h1, hu])
  exact huv (by rw [hu, hv])

theorem inc5 {G : Type*} [Group G] (t3 : ∀ g : G, g ^ 3 = 1 → g = 1) {u v : G} (huv : u ≠ v)
    (h1 : u = v ^ 3) (h2 : u ^ 2 = v ^ 3) : False := by
  have e : u ^ 2 = u ^ 1 := by rw [h2, ← h1, pow_one]
  have hu : u = 1 := by
    have := cancel_pow 1 rfl e
    rwa [pow_one] at this
  have hv : v = 1 := t3 v (by rw [← h1, hu])
  exact huv (by rw [hu, hv])

theorem inc6 {G : Type*} [Group G] (t2 : ∀ g : G, g ^ 2 = 1 → g = 1) {u v : G} (huv : u ≠ v)
    (h1 : u = v ^ 3) (h2 : v = u ^ 3) : False := by
  have e : v ^ 9 = v ^ 1 := by
    have e1 : v ^ 9 = (v ^ 3) ^ 3 := pow_mul v 3 3
    rw [e1, ← h1, ← h2, pow_one]
  have e8 : v ^ 8 = 1 := cancel_pow 8 rfl e
  have e4 : v ^ 4 = 1 := t2 (v ^ 4) (by rw [← pow_mul]; exact e8)
  have e2 : v ^ 2 = 1 := t2 (v ^ 2) (by rw [← pow_mul]; exact e4)
  have hv : v = 1 := t2 v e2
  exact huv (by rw [h1, hv, one_pow])

/-! The patterns that survive the pairwise test. -/

theorem five {G : Type*} [Group G] {u v : G} (h1 : u ^ 2 = v ^ 3) (h2 : v ^ 2 = u ^ 3) :
    u ^ 5 = 1 := by
  have e : u ^ 9 = u ^ 4 := by
    have e1 : u ^ 9 = (u ^ 3) ^ 3 := pow_mul u 3 3
    have e2 : u ^ 4 = (u ^ 2) ^ 2 := pow_mul u 2 2
    have e3 : (v ^ 2) ^ 3 = (v ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
    rw [e1, e2, ← h2, h1]
    exact e3
  exact cancel_pow 5 rfl e

theorem seven {G : Type*} [Group G] {u w : G} (h1 : u = w ^ 3) (h2 : w ^ 2 = u ^ 3) :
    u ^ 7 = 1 := by
  have e : w ^ 9 = w ^ 2 := by
    have e1 : w ^ 9 = (w ^ 3) ^ 3 := pow_mul w 3 3
    rw [e1, ← h1, h2]
  have hw : w ^ 7 = 1 := cancel_pow 7 rfl e
  rw [h1, ← pow_mul, mul_comm, pow_mul, hw, one_pow]

theorem mix57 {G : Type*} [Group G] (t2 : ∀ g : G, g ^ 2 = 1 → g = 1)
    (t3 : ∀ g : G, g ^ 3 = 1 → g = 1) {u v w : G} (huv : u ≠ v)
    (h1 : u ^ 2 = v ^ 3) (h2 : v ^ 2 = u ^ 3) (h3 : u = w ^ 3) (h4 : w ^ 2 = u ^ 3) : False := by
  have e5 : u ^ 5 = 1 := five h1 h2
  have e7 : u ^ 7 = 1 := seven h3 h4
  have e : u ^ 7 = u ^ 5 := by rw [e5, e7]
  have hu : u = 1 := t2 u (cancel_pow 2 rfl e)
  have hv : v = 1 := t3 v (by rw [← h1, hu, one_pow])
  exact huv (by rw [hu, hv])

theorem mix55 {G : Type*} [Group G] {u v w : G} (hvw : v ≠ w)
    (h1 : u ^ 2 = v ^ 3) (h2 : v ^ 2 = u ^ 3) (h3 : u ^ 2 = w ^ 3) (h4 : w ^ 2 = u ^ 3) :
    False := by
  have e2 : v ^ 2 = w ^ 2 := h2.trans h4.symm
  have e3 : v ^ 3 = w ^ 3 := h1.symm.trans h3
  apply hvw
  apply mul_left_cancel (a := v ^ 2)
  rw [← pow_succ, e3, e2, ← pow_succ]

/-! A numbering (p, q, r) that does not fail gives the required map. -/

theorem fails {G : Type*} [Group G] (A : Finset G) (p q r : G) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hS : (A : Set G) = {p, q, r})
    (H : ¬ ∃ a : Fin 3 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 3 => a i ^ (i.val + 1))) :
    p = q ^ 2 ∨ p = r ^ 3 ∨ q ^ 2 = r ^ 3 := by
  by_contra hc
  obtain ⟨c1, hc'⟩ := not_or.mp hc
  obtain ⟨c2, c3⟩ := not_or.mp hc'
  apply H
  refine ⟨![p, q, r], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact hpq hij | exact hpq hij.symm | exact hpr hij | exact hpr hij.symm
      | exact hqr hij | exact hqr hij.symm
  · rw [hS]
    ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
      Fin.exists_fin_zero]
    simp
    tauto
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact c1 hij | exact c1 hij.symm | exact c2 hij | exact c2 hij.symm
      | exact c3 hij | exact c3 hij.symm

/-! The cases n = 0, 1, 2. -/

theorem zero {G : Type*} [Group G] (A : Finset G) (hA : A.card = 0) :
    ∃ a : Fin 0 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 0 => a i ^ (i.val + 1)) := by
  refine ⟨![], fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
  rw [Finset.card_eq_zero.mp hA]
  ext g
  simp

theorem one {G : Type*} [Group G] (A : Finset G) (hA : A.card = 1) :
    ∃ a : Fin 1 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 1 => a i ^ (i.val + 1)) := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hA
  refine ⟨![x], Function.injective_of_subsingleton _, ?_, Function.injective_of_subsingleton _⟩
  rw [hx]
  ext g
  simp

theorem fails2 {G : Type*} [Group G] (A : Finset G) (p q : G) (hpq : p ≠ q)
    (hS : (A : Set G) = {p, q})
    (H : ¬ ∃ a : Fin 2 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 2 => a i ^ (i.val + 1))) :
    p = q ^ 2 := by
  by_contra c1
  apply H
  refine ⟨![p, q], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first | exact hpq hij | exact hpq hij.symm
  · rw [hS]
    ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
      Fin.exists_fin_zero]
    simp
    tauto
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first | exact c1 hij | exact c1 hij.symm

theorem two {G : Type*} [Group G] (t3 : ∀ g : G, g ^ 3 = 1 → g = 1) (A : Finset G)
    (hA : A.card = 2) :
    ∃ a : Fin 2 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 2 => a i ^ (i.val + 1)) := by
  classical
  obtain ⟨x, y, hxy, hAeq⟩ := Finset.card_eq_two.mp hA
  have hS : (A : Set G) = {x, y} := by rw [hAeq]; simp
  by_contra H
  have f1 : x = y ^ 2 := fails2 A x y hxy hS H
  have f2 : y = x ^ 2 := fails2 A y x hxy.symm (hS.trans (Set.pair_comm x y)) H
  exact inc3 t3 hxy f1 f2

/-! The case n = 3. -/

theorem set_perms {G : Type*} (x y z : G) :
    ({x, z, y} : Set G) = {x, y, z} ∧ ({y, x, z} : Set G) = {x, y, z} ∧
      ({y, z, x} : Set G) = {x, y, z} ∧ ({z, x, y} : Set G) = {x, y, z} ∧
      ({z, y, x} : Set G) = {x, y, z} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext g <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

theorem three {G : Type*} [Group G] (t2 : ∀ g : G, g ^ 2 = 1 → g = 1)
    (t3 : ∀ g : G, g ^ 3 = 1 → g = 1) (A : Finset G) (hA : A.card = 3) :
    ∃ a : Fin 3 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 3 => a i ^ (i.val + 1)) := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, hAeq⟩ := Finset.card_eq_three.mp hA
  have hS : (A : Set G) = {x, y, z} := by rw [hAeq]; simp
  have hyx : y ≠ x := hxy.symm
  have hzx : z ≠ x := hxz.symm
  have hzy : z ≠ y := hyz.symm
  by_contra H
  have f1 : x = y ^ 2 ∨ x = z ^ 3 ∨ y ^ 2 = z ^ 3 := fails A x y z hxy hxz hyz hS H
  have f2 : x = z ^ 2 ∨ x = y ^ 3 ∨ z ^ 2 = y ^ 3 := fails A x z y hxz hxy hzy
    (hS.trans (set_perms x y z).1.symm) H
  have f3 : y = x ^ 2 ∨ y = z ^ 3 ∨ x ^ 2 = z ^ 3 := fails A y x z hyx hyz hxz
    (hS.trans (set_perms x y z).2.1.symm) H
  have f4 : y = z ^ 2 ∨ y = x ^ 3 ∨ z ^ 2 = x ^ 3 := fails A y z x hyz hyx hzx
    (hS.trans (set_perms x y z).2.2.1.symm) H
  have f5 : z = x ^ 2 ∨ z = y ^ 3 ∨ x ^ 2 = y ^ 3 := fails A z x y hzx hzy hxy
    (hS.trans (set_perms x y z).2.2.2.1.symm) H
  have f6 : z = y ^ 2 ∨ z = x ^ 3 ∨ y ^ 2 = x ^ 3 := fails A z y x hzy hzx hyx
    (hS.trans (set_perms x y z).2.2.2.2.symm) H
  rcases f1 with e1 | e1 | e1
  · rcases f3 with e3 | e3 | e3
    · exact inc3 t3 hyx e3 e1
    · rcases f5 with e5 | e5 | e5
      · rcases f6 with e6 | e6 | e6
        · rcases f2 with e2 | e2 | e2
          · exact inc3 t3 hxz e2 e5
          · exact inc1 hxy e1 e2
          · exact inc2 hzy e6 e2
        · exact inc1 hzx e5 e6
        · exact inc4 t2 hxy e1 e6
      · exact inc6 t2 hzy e5 e3
      · exact inc2 hxy e1 e5
    · rcases f5 with e5 | e5 | e5
      · exact inc4 t2 hzx e5 e3
      · rcases f6 with e6 | e6 | e6
        · exact inc1 hzy e6 e5
        · rcases f2 with e2 | e2 | e2
          · exact inc2 hxz e2 e3
          · exact inc1 hxy e1 e2
          · exact inc5 t3 hzy e5 e2
        · exact inc4 t2 hxy e1 e6
      · exact inc2 hxy e1 e5
  · rcases f3 with e3 | e3 | e3
    · rcases f5 with e5 | e5 | e5
      · rcases f6 with e6 | e6 | e6
        · rcases f2 with e2 | e2 | e2
          · exact inc1 hxz e2 e1
          · rcases f4 with e4 | e4 | e4
            · exact inc3 t3 hyz e4 e6
            · exact inc1 hyx e3 e4
            · exact inc2 hzx e5 e4
          · exact inc2 hzy e6 e2
        · exact inc6 t2 hzx e6 e1
        · exact inc2 hyx e3 e6
      · rcases f6 with e6 | e6 | e6
        · exact inc1 hzy e6 e5
        · exact inc6 t2 hzx e6 e1
        · exact inc2 hyx e3 e6
      · exact inc4 t2 hyx e3 e5
    · rcases f5 with e5 | e5 | e5
      · rcases f6 with e6 | e6 | e6
        · rcases f2 with e2 | e2 | e2
          · exact inc1 hxz e2 e1
          · rcases f4 with e4 | e4 | e4
            · exact inc1 hyz e4 e3
            · exact inc6 t2 hyx e4 e2
            · exact inc2 hzx e5 e4
          · exact inc2 hzy e6 e2
        · exact inc6 t2 hzx e6 e1
        · rcases f2 with e2 | e2 | e2
          · exact inc1 hxz e2 e1
          · rcases f4 with e4 | e4 | e4
            · exact inc1 hyz e4 e3
            · exact inc5 t3 hyx e4 e6
            · exact inc2 hzx e5 e4
          · rcases f4 with e4 | e4 | e4
            · exact inc1 hyz e4 e3
            · exact inc5 t3 hyx e4 e6
            · exact inc2 hzx e5 e4
      · exact inc6 t2 hzy e5 e3
      · rcases f6 with e6 | e6 | e6
        · rcases f2 with e2 | e2 | e2
          · exact inc1 hxz e2 e1
          · exact inc5 t3 hxy e2 e5
          · exact inc2 hzy e6 e2
        · exact inc6 t2 hzx e6 e1
        · rcases f2 with e2 | e2 | e2
          · exact inc1 hxz e2 e1
          · exact inc5 t3 hxy e2 e5
          · rcases f4 with e4 | e4 | e4
            · exact inc1 hyz e4 e3
            · exact inc5 t3 hyx e4 e6
            · exact mix57 t2 t3 hxy e5 e6 e1 e4
    · exact inc5 t3 hxz e1 e3
  · rcases f3 with e3 | e3 | e3
    · rcases f5 with e5 | e5 | e5
      · rcases f6 with e6 | e6 | e6
        · exact inc4 t2 hzy e6 e1
        · exact inc1 hzx e5 e6
        · exact inc2 hyx e3 e6
      · rcases f6 with e6 | e6 | e6
        · exact inc4 t2 hzy e6 e1
        · rcases f2 with e2 | e2 | e2
          · rcases f4 with e4 | e4 | e4
            · exact inc2 hyz e4 e1
            · exact inc1 hyx e3 e4
            · exact inc5 t3 hzx e6 e4
          · rcases f4 with e4 | e4 | e4
            · exact inc2 hyz e4 e1
            · exact inc1 hyx e3 e4
            · exact inc5 t3 hzx e6 e4
          · exact inc5 t3 hzy e5 e2
        · exact inc2 hyx e3 e6
      · exact inc4 t2 hyx e3 e5
    · exact inc5 t3 hyz e3 e1
    · rcases f5 with e5 | e5 | e5
      · exact inc4 t2 hzx e5 e3
      · rcases f6 with e6 | e6 | e6
        · exact inc4 t2 hzy e6 e1
        · rcases f2 with e2 | e2 | e2
          · exact inc2 hxz e2 e3
          · rcases f4 with e4 | e4 | e4
            · exact inc2 hyz e4 e1
            · exact inc6 t2 hyx e4 e2
            · exact inc5 t3 hzx e6 e4
          · exact inc5 t3 hzy e5 e2
        · rcases f2 with e2 | e2 | e2
          · exact inc2 hxz e2 e3
          · rcases f4 with e4 | e4 | e4
            · exact inc2 hyz e4 e1
            · exact inc5 t3 hyx e4 e6
            · exact mix57 t2 t3 hxz e3 e4 e2 e6
          · exact inc5 t3 hzy e5 e2
      · rcases f6 with e6 | e6 | e6
        · exact inc4 t2 hzy e6 e1
        · rcases f2 with e2 | e2 | e2
          · exact inc2 hxz e2 e3
          · exact inc5 t3 hxy e2 e5
          · rcases f4 with e4 | e4 | e4
            · exact inc2 hyz e4 e1
            · exact mix57 t2 t3 hyz e1 e2 e4 e5
            · exact inc5 t3 hzx e6 e4
        · rcases f2 with e2 | e2 | e2
          · exact inc2 hxz e2 e3
          · exact inc5 t3 hxy e2 e5
          · rcases f4 with e4 | e4 | e4
            · exact inc2 hyz e4 e1
            · exact inc5 t3 hyx e4 e6
            · exact mix55 hyz e5 e6 e3 e4

end SunLeThree

theorem sun_le_three (n : ℕ) (hn : n ≤ 3) (G : Type*) [Group G]
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A : Finset G) (hA : A.card = n) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  interval_cases n
  · exact SunLeThree.zero A hA
  · exact SunLeThree.one A hA
  · exact SunLeThree.two
      (SunLeThree.eq_one_of_prime_pow Nat.prime_three (by norm_num) hG) A hA
  · exact SunLeThree.three
      (SunLeThree.eq_one_of_prime_pow Nat.prime_two (by norm_num) hG)
      (SunLeThree.eq_one_of_prime_pow Nat.prime_three (by norm_num) hG) A hA

section Torsion

variable {G : Type} [Group G]

/-- An exponent `1 ≤ r ≤ n` is prime to the order of every element. -/
lemma coprime_of_noSmall {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1))
    (x : G) (hx : orderOf x ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    r.Coprime (orderOf x) := by
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hpr : p ∣ r := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpo : p ∣ orderOf x := hpd.trans (Nat.gcd_dvd_right _ _)
  apply hG (x ^ (orderOf x / p))
  rw [orderOf_pow_orderOf_div hx hpo, Finset.mem_Icc]
  exact ⟨hp.two_le, (Nat.le_of_dvd (by omega) hpr).trans (by omega)⟩

lemma zpowers_pow_eq {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1))
    (x : G) (hx : orderOf x ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Subgroup.zpowers (x ^ r) = Subgroup.zpowers x := by
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) r
  · rw [Subgroup.zpowers_le]
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (coprime_of_noSmall hG x hx hr hrn)
    have hmem : (x ^ r) ^ m ∈ Subgroup.zpowers (x ^ r) :=
      Subgroup.pow_mem _ (Subgroup.mem_zpowers (x ^ r)) m
    rwa [hm] at hmem

/-- Two elements of finite order collide only inside one cyclic subgroup. -/
lemma collide {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {x y : G}
    (hx : orderOf x ≠ 0) (hy : orderOf y ≠ 0) {r s : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hs : 1 ≤ s) (hsn : s ≤ n) (h : x ^ r = y ^ s) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  rw [← zpowers_pow_eq hG x hx hr hrn, ← zpowers_pow_eq hG y hy hs hsn, h]

/-- The abelian model of a set of elements of finite order. -/
lemma model {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A : Finset G)
    (hA : ∀ x ∈ A, orderOf x ≠ 0) :
    ∃ (H : Type) (_ : CommGroup H) (_ : Finite H) (f : G → H), Set.InjOn f A ∧
      (∀ h : H, orderOf h ∉ Finset.Icc 2 (n + 1)) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ r s : ℕ, 1 ≤ r → r ≤ n → 1 ≤ s → s ≤ n →
        x ^ r = y ^ s → f x ^ r = f y ^ s := by
  classical
  have hfin : ∀ c : A, Finite (Subgroup.zpowers (c : G)) := fun c =>
    (finite_zpowers.mpr (orderOf_pos_iff.mp (Nat.pos_of_ne_zero (hA c c.2)))).to_subtype
  let f : G → ((c : A) → Subgroup.zpowers (c : G)) := fun y c =>
    if h : Subgroup.zpowers y = Subgroup.zpowers (c : G) then
      ⟨y, h ▸ Subgroup.mem_zpowers y⟩ else 1
  have hf : ∀ (y x : G) (hx : x ∈ A), ((f y ⟨x, hx⟩ : Subgroup.zpowers x) : G) =
      if Subgroup.zpowers y = Subgroup.zpowers x then y else 1 := by
    intro y x hx
    simp only [f]
    split_ifs <;> rfl
  have hf' : ∀ (y : G) (c : A), ((f y c : Subgroup.zpowers (c : G)) : G) =
      if Subgroup.zpowers y = Subgroup.zpowers (c : G) then y else 1 := fun y c => hf y c c.2
  let hcomm : ∀ c : A, CommGroup (Subgroup.zpowers (c : G)) := fun c =>
    { (inferInstance : Group (Subgroup.zpowers (c : G))) with
      mul_comm := fun a b => (IsMulCommutative.is_comm (M := Subgroup.zpowers (c : G))).comm a b }
  refine ⟨(c : A) → Subgroup.zpowers (c : G), inferInstance, Pi.finite, f, ?_, ?_, ?_⟩
  · intro y hy z hz hyz
    by_contra hne
    have key : ∀ (x : G) (hx : x ∈ A),
        ((f y ⟨x, hx⟩ : Subgroup.zpowers x) : G) = (f z ⟨x, hx⟩ : Subgroup.zpowers x) := by
      intro x hx
      rw [hyz]
    by_cases hy1 : y = 1
    · have h := key z hz
      rw [hf, hf, if_pos (Eq.refl (Subgroup.zpowers z))] at h
      split_ifs at h with h''
      · exact hne h
      · exact hne (by rw [hy1, h])
    · have h := key y hy
      rw [hf, hf, if_pos (Eq.refl (Subgroup.zpowers y))] at h
      split_ifs at h with h''
      · exact hne h
      · exact hy1 h
  · intro h hmem
    rw [Finset.mem_Icc] at hmem
    have hne : h ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hmem
      omega
    obtain ⟨c, hc⟩ : ∃ c, h c ≠ 1 := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    have hdvd : orderOf (h c) ∣ orderOf h := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← Pi.pow_apply, pow_orderOf_eq_one]
      rfl
    have hpos : 0 < orderOf (h c) := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have h1 : orderOf (h c) ≠ 1 := by
      rwa [Ne, orderOf_eq_one_iff]
    apply hG (h c : G)
    rw [Subgroup.orderOf_coe, Finset.mem_Icc]
    exact ⟨by omega, (Nat.le_of_dvd (by omega) hdvd).trans hmem.2⟩
  · intro x hx y hy r s hr hrn hs hsn hxy
    have hz := collide hG (hA x hx) (hA y hy) hr hrn hs hsn hxy
    funext c
    rw [Pi.pow_apply, Pi.pow_apply]
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_pow, hf', hf']
    by_cases hc : Subgroup.zpowers x = Subgroup.zpowers (c : G)
    · rw [if_pos hc, if_pos (hz ▸ hc), hxy]
    · rw [if_neg hc, if_neg (hz ▸ hc), one_pow, one_pow]

/-- Every element of a fully blocked set has finite order. -/
lemma fb_torsion {n : ℕ} (A : Finset G)
    (hfb : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) :
    ∀ x ∈ A, orderOf x ≠ 0 := by
  classical
  intro x hxA hx0
  -- an element of infinite order is blocked by an element of infinite order
  have hstep : ∀ y : G, y ∈ A ∧ orderOf y = 0 →
      ∃ a : G, ∃ k : ℕ, (a ∈ A ∧ orderOf a = 0) ∧ k < n ∧ y ^ n = a ^ k := by
    rintro y ⟨hyA, hy0⟩
    obtain ⟨a, haA, -, k, -, hkn, hyk⟩ := hfb y hyA
    refine ⟨a, k, ⟨haA, ?_⟩, hkn, hyk⟩
    by_contra ha0
    apply (orderOf_eq_zero_iff'.mp hy0) (n * orderOf a)
      (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero ha0))
    rw [pow_mul, hyk, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  choose! σ κ hσ using hstep
  let c : ℕ → G := fun m => σ^[m] x
  have hcs : ∀ m, c (m + 1) = σ (c m) := fun m => Function.iterate_succ_apply' σ m x
  have hc : ∀ m, c m ∈ A ∧ orderOf (c m) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨hxA, hx0⟩
    | succ m ihm =>
      rw [hcs]
      exact (hσ _ ihm).1
  have hn1 : 1 ≤ n := by
    have := (hσ _ (hc 0)).2.1
    omega
  -- c i ^ (n ^ m) = c (i + m) ^ K with K ≤ (n - 1) ^ m
  have hpow : ∀ i m : ℕ, ∃ K : ℕ, K ≤ (n - 1) ^ m ∧ c i ^ (n ^ m) = c (i + m) ^ K := by
    intro i m
    induction m with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ m ihm =>
      obtain ⟨K, hK, hKe⟩ := ihm
      obtain ⟨-, hkn, hyk⟩ := hσ _ (hc (i + m))
      refine ⟨κ (c (i + m)) * K, ?_, ?_⟩
      · rw [pow_succ']
        exact Nat.mul_le_mul (by omega) hK
      · rw [pow_succ, pow_mul, hKe, ← pow_mul, mul_comm K n, pow_mul, hyk, ← pow_mul,
          show i + (m + 1) = i + m + 1 by omega, hcs]
  have key : ∀ i j : ℕ, i < j → c i = c j → False := by
    intro i j hlt heq
    obtain ⟨K, hK, hKe⟩ := hpow i (j - i)
    rw [show i + (j - i) = j by omega, ← heq] at hKe
    have hlt' : K < n ^ (j - i) :=
      lt_of_le_of_lt hK (Nat.pow_lt_pow_left (by omega) (by omega))
    apply (orderOf_eq_zero_iff'.mp (hc i).2) (n ^ (j - i) - K) (by omega)
    rw [pow_sub _ hlt'.le, hKe, mul_inv_cancel]
  obtain ⟨i, -, j, -, hij, hcij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (A.card + 1)) (t := A) (f := c) (by simp) (fun m _ => (hc m).1)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hcij
  · exact key j i h hcij.symm

/-- A numbering of the image of `A` in a model pulls back to `A`. -/
lemma pullback {H : Type} [Group H] [DecidableEq H] {N : ℕ} (A : Finset G) (f : G → H)
    (hinj : Set.InjOn f A)
    (hcol : ∀ x ∈ A, ∀ y ∈ A, ∀ r s : ℕ, 1 ≤ r → r ≤ N → 1 ≤ s → s ≤ N →
      x ^ r = y ^ s → f x ^ r = f y ^ s)
    (b : Fin N → H) (hb : Function.Injective b)
    (hbr : Set.range b = ((A.image f : Finset H) : Set H))
    (hbp : Function.Injective (fun i : Fin N => b i ^ (i.val + 1))) :
    ∃ a : Fin N → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin N => a i ^ (i.val + 1)) := by
  have hpre : ∀ i, ∃ x ∈ A, f x = b i := by
    intro i
    have hi : b i ∈ ((A.image f : Finset H) : Set H) := hbr ▸ Set.mem_range_self i
    simpa using hi
  choose a ha hfa using hpre
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    apply hb
    rw [← hfa i, ← hfa j, hij]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ha i
    · intro hx
      have hx' : f x ∈ Set.range b := by
        rw [hbr]
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hx'
      exact ⟨i, hinj (ha i) hx (by rw [hfa i, hi])⟩
  · intro i j hij
    apply hbp
    simp only at hij ⊢
    rw [← hfa i, ← hfa j]
    exact hcol _ (ha i) _ (ha j) _ _ (by omega) (by omega) (by omega) (by omega) hij

/-- Peeling: an element that is not blocked takes the top exponent. -/
lemma peel [DecidableEq G] {n : ℕ} (A : Finset G) (b : G) (hbA : b ∈ A)
    (hb : ∀ a ∈ A, a ≠ b → ∀ k : ℕ, 1 ≤ k → k < n + 1 → b ^ (n + 1) ≠ a ^ k)
    (a' : Fin n → G) (ha'inj : Function.Injective a')
    (ha'r : Set.range a' = ((A.erase b : Finset G) : Set G))
    (ha'p : Function.Injective (fun i : Fin n => a' i ^ (i.val + 1))) :
    ∃ a : Fin (n + 1) → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin (n + 1) => a i ^ (i.val + 1)) := by
  have hmem : ∀ i, a' i ∈ A.erase b := fun i => by
    have h : a' i ∈ Set.range a' := Set.mem_range_self i
    rw [ha'r] at h
    exact h
  have hne : ∀ i, a' i ≠ b := fun i => Finset.ne_of_mem_erase (hmem i)
  have hA : ∀ i, a' i ∈ A := fun i => Finset.mem_of_mem_erase (hmem i)
  have hpb : ∀ i : Fin n, b ^ (n + 1) ≠ a' i ^ (i.val + 1) := fun i =>
    hb (a' i) (hA i) (hne i) (i.val + 1) (by omega) (by omega)
  let a : Fin (n + 1) → G := Fin.snoc a' b
  have hlast : a (Fin.last n) = b := Fin.snoc_last (α := fun _ => G) _ _
  have hcast : ∀ i : Fin n, a i.castSucc = a' i := fun i => Fin.snoc_castSucc (α := fun _ => G) _ _ _
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [hlast, hcast] at hij
        exact absurd hij.symm (hne j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, hcast] at hij
        exact absurd hij (hne i)
      | cast j =>
        rw [hcast, hcast] at hij
        rw [ha'inj hij]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => rw [hlast]; exact hbA
      | cast i => rw [hcast]; exact hA i
    · intro hx
      by_cases hxb : x = b
      · exact ⟨Fin.last n, by rw [hlast, hxb]⟩
      · have hx' : x ∈ Set.range a' := by
          rw [ha'r]
          exact Finset.mem_erase.mpr ⟨hxb, hx⟩
        obtain ⟨i, hi⟩ := hx'
        exact ⟨i.castSucc, by rw [hcast, hi]⟩
  · intro i j hij
    simp only at hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [hlast, hcast, Fin.val_last, Fin.val_castSucc] at hij
        exact absurd hij (hpb j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, hcast, Fin.val_last, Fin.val_castSucc] at hij
        exact absurd hij.symm (hpb i)
      | cast j =>
        rw [hcast, hcast, Fin.val_castSucc, Fin.val_castSucc] at hij
        rw [ha'p hij]

end Torsion


/-- The statement for groups in `Type`, from `H1` and `H2`, by induction on `n`. -/
lemma typeVersion (h1 : H1) (h2 : H2) : ∀ (n : ℕ) (G : Type) [Group G],
    (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  intro n
  induction n with
  | zero =>
    intro G _ hG A hA
    exact sun_le_three 0 (by norm_num) G hG A hA
  | succ n ih =>
    intro G _ hG A hA
    classical
    by_cases hsmall : n + 1 ≤ 3
    · exact sun_le_three (n + 1) hsmall G hG A hA
    by_cases hfb : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n + 1 ∧ b ^ (n + 1) = a ^ k
    · -- fully blocked: realize it in a finite abelian group
      have htor := fb_torsion A hfb
      obtain ⟨H, _, _, f, hinj, hH, hcol⟩ := model hG A htor
      have hcard : (A.image f).card = n + 1 := by rw [Finset.card_image_of_injOn hinj, hA]
      have hfbB : ∀ y ∈ A.image f, ∃ z ∈ A.image f, z ≠ y ∧
          ∃ k : ℕ, 1 ≤ k ∧ k < n + 1 ∧ y ^ (n + 1) = z ^ k := by
        intro y hy
        obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨a, haA, hab, k, hk1, hkn, hbk⟩ := hfb b hbA
        refine ⟨f a, Finset.mem_image_of_mem f haA, fun h => hab (hinj haA hbA h), k, hk1, hkn, ?_⟩
        exact hcol b hbA a haA (n + 1) k (by omega) le_rfl hk1 (by omega) hbk
      obtain ⟨b, hb, hbr, hbp⟩ : ∃ b : Fin (n + 1) → H, Function.Injective b ∧
          Set.range b = ((A.image f : Finset H) : Set H) ∧
          Function.Injective (fun i : Fin (n + 1) => b i ^ (i.val + 1)) := by
        by_cases h7 : n + 1 ≤ 7
        · exact h1 (n + 1) (by omega) h7 H hH (A.image f) hcard hfbB
        · exact h2 (n + 1) (by omega) H hH (A.image f) hcard hfbB
      exact pullback A f hinj hcol b hb hbr hbp
    · -- some element is not blocked: peel it
      obtain ⟨b, hbA, hb⟩ : ∃ b ∈ A, ∀ a ∈ A, a ≠ b → ∀ k : ℕ, 1 ≤ k → k < n + 1 →
          b ^ (n + 1) ≠ a ^ k := by
        by_contra hc
        apply hfb
        intro b hbA
        by_contra hc'
        apply hc
        refine ⟨b, hbA, ?_⟩
        intro a haA hab k hk1 hkn hbk
        exact hc' ⟨a, haA, hab, k, hk1, hkn, hbk⟩
      have hG' : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1) := by
        intro g hg
        apply hG g
        rw [Finset.mem_Icc] at hg ⊢
        omega
      obtain ⟨a', ha'inj, ha'r, ha'p⟩ :=
        ih G hG' (A.erase b) (by rw [Finset.card_erase_of_mem hbA, hA]; rfl)
      exact peel A b hbA hb a' ha'inj ha'r ha'p

end Arxiv1811R2

-- Problem: A new combinatorial problem for finite groups
-- Credit: @Valdemar1703
-- Source: https://mathoverflow.net/questions/316921
-- Zhi-Wei Sun, 2018. Formal statement by Sudharsan Rajendiran.

/-!
# Distinct position powers in a finite group

This is the finite-group question in Sun's MathOverflow post. The same
matching theorem is used in our proof of the large blocked branch of
the general conjecture, https://github.com/lefttosolve2/open-math-agents/pull/315106.
The mathematical overlap is intentional. The two project statements are
separate. No proof file or unverified result is imported.

Here the group is finite from the start. We work directly in that group,
without passing to an abelian model. Two elements with a common power at
the same allowed exponent commute since both are powers of that value.
Their quotient then gives cancellation. Assign the identity the final
position when present, and partition the other elements by the cyclic
subgroups they generate, as also suggested by M. Farrokhi D. G. on MO.
The least prime divisor condition excludes every small element order.

The key new lemma is TailDense.matching for two k-element subsets of the
Nth roots of unity with k < N, N + 10 ≤ 2*k and one sum nonzero. A marked
determinant identity leads to a signed recurrence and a growing interval of
zero coefficients, impossible at an endpoint. PowerBridge applies it after
exchanging an even position if necessary. For small surplus use the
projection by signs and explicit middle coefficient certificates. The
final section supplies all small sizes, including five label maps covering
the four-element subsets of nonzero residues modulo seven.

All dependencies are proved below. Credits for the parity, lifting and
determinant methods are in the section on flexible even exponents.
-/

/-!
# Coordinates of powers in a Vandermonde basis

By @Valdemar1703. Part of the proof for distinct products in a dense
pair of subsets of a cyclic group. Coordinates are extended by zero
outside the basis, and the top coordinate records the forced zeros.
-/

namespace TailCoord

open Matrix Finset
open scoped ComplexConjugate Classical

variable {k N q m eps : ℕ} {A : Fin k → ℂ}

/-- The coefficient of the power j in the expansion of the power v on A. -/
noncomputable def C (A : Fin k → ℂ) (j v : ℕ) : ℂ :=
  if hj : j < k then
    ∑ i : Fin k, (vandermonde A)⁻¹ ⟨j,hj⟩ i * A i ^ v
  else 0

/-- Coefficients of the monic relation of degree k on A. -/
noncomputable def c (A : Fin k → ℂ) (j : ℕ) : ℂ :=
  if j = k then 1 else -C A j k

/-- Top coordinate of the power k - 1 + i. -/
noncomputable def H (A : Fin k → ℂ) (i : ℕ) : ℂ :=
  C A (k-1) (k-1+i)

private theorem vd_unit (hA : Function.Injective A) : IsUnit (vandermonde A).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hA)

theorem C_of_ge (A : Fin k → ℂ) {j : ℕ} (hj : k ≤ j) (v : ℕ) : C A j v = 0 := by
  simp [C, Nat.not_lt_of_le hj]

theorem c_of_lt (A : Fin k → ℂ) {j : ℕ} (hj : j < k) : c A j = -C A j k := by
  simp [c, hj.ne]

theorem c_top (A : Fin k → ℂ) : c A k = 1 := by
  simp [c]

theorem C_spec (hA : Function.Injective A) (v : ℕ) (i : Fin k) :
    A i ^ v = ∑ j : Fin k, C A j.val v * A i ^ j.val := by
  have h := congrFun (mulVec_mulVec (fun b => A b ^ v)
    (vandermonde A) (vandermonde A)⁻¹) i
  rw [mul_nonsing_inv _ (vd_unit hA), one_mulVec] at h
  simpa [C, Matrix.mulVec, dotProduct, vandermonde_apply, mul_comm] using h.symm

theorem C_unique (hA : Function.Injective A) {v : ℕ} {b : ℕ → ℂ}
    (hb : ∀ i : Fin k, A i ^ v = ∑ j : Fin k, b j.val * A i ^ j.val)
    {j : ℕ} (hj : j < k) : C A j v = b j := by
  have hinj : Function.Injective (vandermonde A).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (vd_unit hA))
  have he : (fun i : Fin k => C A i.val v) = (fun i : Fin k => b i.val) := by
    apply hinj
    funext i
    simpa only [Matrix.mulVec, dotProduct, vandermonde_apply, mul_comm] using
      (C_spec hA v i).symm.trans (hb i)
  exact congrFun he ⟨j,hj⟩

theorem C_small (hA : Function.Injective A) {v : ℕ} (hv : v < k) (j : ℕ) :
    C A j v = if j = v then 1 else 0 := by
  by_cases hj : j < k
  · have h := congrFun (congrFun (nonsing_inv_mul _ (vd_unit hA)) ⟨j,hj⟩) ⟨v,hv⟩
    simpa only [C, dif_pos hj, Matrix.mul_apply, vandermonde_apply, one_apply,
      Fin.mk.injEq] using h
  · rw [C_of_ge A (by omega : k ≤ j), if_neg (by omega : j ≠ v)]

theorem C_add (hA : Function.Injective A) (j v r : ℕ) :
    C A j (v+r) = ∑ i : Fin k, C A i.val v * C A j (i.val+r) := by
  by_cases hj : j < k
  · apply C_unique hA (b := fun a => ∑ i : Fin k, C A i.val v * C A a (i.val+r)) _ hj
    intro b
    rw [pow_add, C_spec hA v, sum_mul]
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, ← C_spec hA, pow_add]
  · simp [C_of_ge A (le_of_not_gt hj)]

theorem C_step (hA : Function.Injective A) {j : ℕ} (hj : j < k) (v : ℕ) :
    C A j (v+1) = (if j=0 then 0 else C A (j-1) v) - c A j * C A (k-1) v := by
  rw [C_add hA, Fin.sum_univ_eq_sum_range
    (fun i => C A i v * C A j (i+1)) k]
  have hk : k - 1 + 1 = k := by omega
  have hs : (∑ i ∈ range k, C A i v * C A j (i+1)) =
      (∑ i ∈ range (k-1), C A i v * C A j (i+1)) + C A (k-1) v * C A j k := by
    simpa only [hk] using sum_range_succ (fun i => C A i v * C A j (i+1)) (k-1)
  rw [hs, c_of_lt A hj]
  have he : (∑ i ∈ range (k-1), C A i v * C A j (i+1)) =
      (if j=0 then 0 else C A (j-1) v) := by
    by_cases hz : j = 0
    · rw [if_pos hz]
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [C_small hA (by omega : i+1 < k), if_neg (by omega : j ≠ i+1), mul_zero]
    · rw [if_neg hz, sum_eq_single_of_mem (j-1) (mem_range.mpr (by omega))]
      · rw [show j-1+1 = j by omega, C_small hA hj, if_pos rfl, mul_one]
      · intro i hi hne
        have := mem_range.mp hi
        rw [C_small hA (by omega : i+1 < k), if_neg (by omega : j ≠ i+1), mul_zero]
  rw [he]
  ring

theorem c_zero_ne (hA : Function.Injective A) (hne : ∀ i, A i ≠ 0) : c A 0 ≠ 0 := by
  by_cases hk : k = 0
  · simp [c, hk]
  have hpos : 0 < k := by omega
  rw [c_of_lt A hpos, neg_ne_zero]
  intro hz
  have he (i : Fin k) :
      A i ^ (k-1) = ∑ j : Fin k, C A (j.val+1) k * A i ^ j.val := by
    apply mul_right_cancel₀ (hne i)
    rw [← pow_succ, Nat.sub_add_cancel hpos, C_spec hA k, sum_mul]
    simp only [mul_assoc, ← pow_succ]
    rw [Fin.sum_univ_eq_sum_range (fun j => C A j k * A i ^ j) k,
      Fin.sum_univ_eq_sum_range (fun j => C A (j+1) k * A i ^ (j+1)) k]
    have h := (sum_range_succ (fun j => C A j k * A i ^ j) k).symm.trans
      (sum_range_succ' (fun j => C A j k * A i ^ j) k)
    simpa [C_of_ge A le_rfl, hz] using h
  have h := C_unique hA (b := fun j => C A (j+1) k) he (by omega : k-1 < k)
  rw [C_small hA (by omega : k-1 < k), if_pos rfl, Nat.sub_add_cancel hpos,
    C_of_ge A le_rfl] at h
  exact one_ne_zero h

theorem c_last (hA : Function.Injective A) (hk : 0 < k) : c A (k-1) = -(∑ i, A i) := by
  let V := vandermonde A
  let M := V⁻¹ * diagonal A * V
  have hm (i j : Fin k) : M i j = C A i.val (j.val+1) := by
    dsimp only [M]
    rw [Matrix.mul_apply]
    simp only [V, mul_diagonal, vandermonde_apply, C, dif_pos i.isLt, pow_succ]
    exact sum_congr rfl fun _ _ => by ring
  have ht : M.trace = ∑ i, A i := by
    dsimp only [M]
    rw [trace_mul_cycle, mul_nonsing_inv V (vd_unit hA), Matrix.one_mul, trace_diagonal]
  rw [c_of_lt A (by omega : k-1 < k), ← ht, Matrix.trace]
  congr 1
  let last : Fin k := ⟨k-1, by omega⟩
  rw [sum_eq_single_of_mem last (mem_univ _)]
  · change C A (k-1) k = M last last
    rw [hm, show last.val = k-1 from rfl, Nat.sub_add_cancel hk]
  · intro j _ hj
    have hjk : j.val ≠ k-1 := fun e => hj (Fin.ext e)
    change M j j = 0
    rw [hm, C_small hA (by omega : j.val + 1 < k), if_neg (by omega : j.val ≠ j.val+1)]

theorem C_period (hr : ∀ i, A i ^ N = 1) (j v : ℕ) :
    C A j (v+N) = C A j v := by
  simp [C, pow_add, hr]

private theorem root_conj_mul (hN : 0 < N) (hr : ∀ i, A i ^ N = 1) (i : Fin k) (v : ℕ) :
    conj (A i) ^ v * A i ^ v = 1 := by
  rw [← mul_pow, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one (hr i) hN.ne']
  simp

theorem C_reverse (hA : Function.Injective A) (hN : 0 < N) (hr : ∀ i, A i ^ N = 1)
    {j v w : ℕ} (hj : j < k) (hvw : v+w = k-1+N) :
    conj (C A j v) = C A (k-1-j) w := by
  have he (i : Fin k) :
      A i ^ w = ∑ b : Fin k, conj (C A (k-1-b.val) v) * A i ^ b.val := by
    have hpow : A i ^ w = conj (A i ^ v) * A i ^ (k-1) := by
      calc
        A i ^ w = conj (A i) ^ v * A i ^ v * A i ^ w := by
          rw [root_conj_mul hN hr, one_mul]
        _ = _ := by rw [map_pow, mul_assoc, ← pow_add, hvw, pow_add, hr, mul_one]
    rw [hpow, C_spec hA v, map_sum, sum_mul]
    apply Fintype.sum_equiv Fin.revPerm
    intro b
    rw [Fin.revPerm_apply, Fin.val_rev, show k-1-(k-(b.val+1)) = b.val by omega,
      map_mul, map_pow, mul_assoc]
    have hh : A i ^ (k-1) = A i ^ b.val * A i ^ (k-(b.val+1)) := by
      rw [← pow_add, show b.val + (k-(b.val+1)) = k-1 by omega]
    rw [hh, ← mul_assoc (conj (A i) ^ b.val), root_conj_mul hN hr, one_mul]
  have h := C_unique hA (b := fun j => conj (C A (k-1-j) v)) he (by omega : k-1-j < k)
  rw [h, show k-1-(k-1-j)=j by omega]

theorem c_reverse (hA : Function.Injective A) (hN : 0 < N) (hr : ∀ i, A i ^ N = 1)
    {j : ℕ} (hj : j ≤ k) : c A (k-j) = c A 0 * conj (c A j) := by
  rcases hj.eq_or_lt with rfl | hj
  · simp [c_top]
  have hk : 0 < k := by omega
  have hn : ∀ i : ℕ, C A i N = if i = 0 then 1 else 0 := by
    intro i
    simpa only [zero_add, C_small hA hk] using C_period hr i 0
  have hz : -c A 0 * C A (k-1) (N-1) = 1 := by
    have h := C_step hA hk (N-1)
    rw [Nat.sub_add_cancel hN, hn, if_pos rfl, if_pos rfl, zero_sub, ← neg_mul] at h
    exact h.symm
  rw [c_of_lt A hj, map_neg, C_reverse hA hN hr hj (by omega : k+(N-1) = k-1+N)]
  by_cases hj0 : j = 0
  · rw [hj0, Nat.sub_zero, Nat.sub_zero, c_top, mul_neg, ← neg_mul, hz]
  · have h := C_step hA (by omega : k-j < k) (N-1)
    rw [Nat.sub_add_cancel hN, hn, if_neg (by omega : k-j ≠ 0),
      if_neg (by omega : k-j ≠ 0), show k-j-1 = k-1-j by omega] at h
    rw [eq_of_sub_eq_zero h.symm]
    calc
      c A (k-j) = c A (k-j) * (-c A 0 * C A (k-1) (N-1)) := by rw [hz, mul_one]
      _ = _ := by ring

theorem H_zero (hA : Function.Injective A) (hk : 0 < k) : H A 0 = 1 := by
  unfold H
  rw [Nat.add_zero, C_small hA (by omega : k-1 < k), if_pos rfl]

theorem H_reverse (hA : Function.Injective A) (hk : 0 < k) (hNm : N = k+m)
    (hr : ∀ i, A i ^ N = 1) {i : ℕ} (hi : i ≤ m) :
    conj (H A i) = -c A 0 * H A (m-i) := by
  have hN : 0 < N := by omega
  unfold H
  rw [C_reverse hA hN hr (by omega : k-1 < k)
    (by omega : k-1+i + (N-i) = k-1+N), Nat.sub_self]
  rw [show N-i = k-1+(m-i)+1 by omega, C_step hA hk, if_pos rfl, zero_sub, neg_mul]

theorem H_end (hA : Function.Injective A) (hk : 0 < k) (hNm : N = k+m)
    (hr : ∀ i, A i ^ N = 1) : H A m ≠ 0 := by
  intro hz
  have h := H_reverse hA hk hNm hr (Nat.zero_le m)
  rw [Nat.sub_zero, hz, mul_zero, H_zero hA hk, map_one] at h
  exact one_ne_zero h

private theorem frequency_exists (hA : Function.Injective A) (hne : ∀ i, A i ≠ 0)
    (hq : q < k) : ∃ t : ℕ, 0 < t ∧ t ≤ k ∧ C A q (t+q) ≠ 0 := by
  by_contra! hu
  have hk : 0 < k := by omega
  let z : Fin k := ⟨0,hk⟩
  have h := C_add hA q k q
  rw [hu k hk le_rfl, sum_eq_single_of_mem z (mem_univ _)] at h
  · change 0 = C A 0 k * C A q (0+q) at h
    rw [zero_add, C_small hA hq, if_pos rfl, mul_one] at h
    exact c_zero_ne hA hne (by rw [c_of_lt A hk, ← h, neg_zero])
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [hu j.val (by omega) j.isLt.le, mul_zero]

private theorem frequency_same (hA : Function.Injective A) (hk : 10 ≤ k)
    (hkq : k = 2*q+eps) (he : eps ≤ 1)
    (hc : ∀ s : ℕ, k ≤ 2*s+2 → 2*s ≤ k+2 → c A s = 0)
    (v s : ℕ) (hl : k ≤ 2*s+2) (hu : 2*s ≤ k+2) :
    C A (s-1) (v+s-1) = C A q (v+q) := by
  have eq (b : ℕ) (hb : 0 < b) (hb' : b < k) (hz : c A b = 0) :
      C A (b-1) (v+b-1) = C A b (v+b) := by
    have h := C_step hA hb' (v+b-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v+b), if_neg hb.ne', hz, zero_mul,
      sub_zero] at h
    exact h.symm
  rcases (show s=q+1 ∨ s=q ∨ s=q-1 by omega) with hs | hs | hs
  · rw [hs, show q+1-1=q by omega, show v+(q+1)-1=v+q by omega]
  · rw [hs]
    exact eq q (by omega) (by omega) (hc q (by omega) (by omega))
  · rw [eq s (by omega) (by omega) (hc s hl hu), hs, show v+(q-1)=v+q-1 by omega]
    exact eq q (by omega) (by omega) (hc q (by omega) (by omega))

theorem frequency (hA : Function.Injective A) (hk : 10 ≤ k)
    (hkq : k = 2*q+eps) (he : eps ≤ 1) (hNm : N = k+m) (hm : 0 < m)
    (hr : ∀ i, A i ^ N = 1)
    (hc : ∀ s : ℕ, k ≤ 2*s+2 → 2*s ≤ k+2 → c A s = 0) :
    ∃ t u : ℕ, t = q+eps+u ∧ 2 ≤ u+eps ∧ u+2 ≤ m ∧
      ∀ s : ℕ, k ≤ 2*s+2 → 2*s ≤ k+2 →
        C A (s-1) (t+s-1) ≠ 0 ∧ C A (s-1) (N-t+s-1) ≠ 0 := by
  have hN : 0 < N := by omega
  have hne (i : Fin k) : A i ≠ 0 := by
    intro hz
    have h := hr i
    rw [hz, zero_pow hN.ne'] at h
    exact zero_ne_one h
  have hq : q < k := by omega
  obtain ⟨t,ht,htk,hnz⟩ := frequency_exists hA hne hq
  have hs := frequency_same hA hk hkq he hc
  have hrnz : C A q (N-t+q) ≠ 0 := by
    have hrev := C_reverse hA hN hr hq
      (by omega : t+q+(N-t+(k-q)-1) = k-1+N)
    rw [show k-1-q=k-q-1 by omega, hs (N-t) (k-q) (by omega) (by omega)] at hrev
    rw [← hrev]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hnz
  have bound (v : ℕ) (hv : 0 < v) (hn : C A q (v+q) ≠ 0) : q+2 ≤ v := by
    by_contra! h
    let s := q-1+eps
    have hsl : k ≤ 2*s+2 := by dsimp [s]; omega
    have hsu : 2*s ≤ k+2 := by dsimp [s]; omega
    apply hn
    rw [← hs v s hsl hsu, C_small hA (by dsimp [s]; omega : v+s-1 < k),
      if_neg (by omega : s-1 ≠ v+s-1)]
  have ht1 := bound t ht hnz
  have ht2 := bound (N-t) (by omega) hrnz
  refine ⟨t,t-(q+eps),by omega,by omega,by omega,?_⟩
  intro s hl hu
  rw [hs t s hl hu, hs (N-t) s hl hu]
  exact ⟨hnz,hrnz⟩

theorem C_zero (hA : Function.Injective A) (hk : 0 < k) (x : ℕ) :
    C A 0 (k+x) = -c A 0 * H A x := by
  unfold H
  rw [show k+x = k-1+x+1 by omega, C_step hA hk, if_pos rfl, zero_sub, neg_mul]

theorem C_one (hA : Function.Injective A) (hk : 1 < k) {x : ℕ} (hx : 0 < x) :
    C A 1 (k+x) = -c A 0 * H A (x-1) - c A 1 * H A x := by
  have h := C_step hA hk (k+(x-1))
  rw [show k+(x-1)+1 = k+x by omega, if_neg one_ne_zero, Nat.sub_self,
    C_zero hA (by omega), show k+(x-1) = k-1+x by omega] at h
  exact h

theorem C_high (hA : Function.Injective A) {x l : ℕ} (hl : 0 < l) (hlk : l ≤ k)
    (hz : ∀ i, x < i → i < x+l → H A i = 0) :
    C A (k-l) (k+x) = H A (x+l) := by
  induction l generalizing x with
  | zero => omega
  | succ l ih =>
    by_cases h : l = 0
    · subst l
      unfold H
      rw [show k-1+(x+1)=k+x by omega]
    have hs := C_step hA (by omega : k-l < k) (k+x)
    have hm : C A (k-1) (k+x) = 0 := by
      rw [show k+x = k-1+(x+1) by omega]
      exact hz (x+1) (by omega) (by omega)
    rw [if_neg (by omega : k-l ≠ 0), hm, mul_zero, sub_zero, Nat.sub_sub,
      Nat.add_assoc] at hs
    rw [← hs, ih (x := x+1) (by omega) (by omega)
      (fun i h1 h2 => hz i (by omega) (by omega)), show x+1+l=x+l.succ by omega]

theorem C_k (A : Fin k → ℂ) {j : ℕ} (hj : j < k) : C A j k = -c A j := by
  rw [c_of_lt A hj, neg_neg]

/-- At most one ordinary power exceeds the basis. Reducing the marked row
and this extra power leaves only the two endpoints of the gap. -/
theorem C_minor (hA : Function.Injective A) (hk : 1 < k) {z L j l : ℕ}
    (hL : 0 < L) (hLk : L < k) (hj : j ≤ 1) (hl : l ≤ L)
    (hz : ∀ i, z < i → i < z+L+1 → H A i = 0) :
    (if l=0 then C A j (k+(z+L+j-l)) else
      C A j (k+(z+L+j-l)) * C A (k-l) k - C A (k-l) (k+(z+L+j-l)) * C A j k) =
    (if l=L then c A 0 * c A (k-L) * H A z else 0) +
    (if j=1 then (if l=0 then -(c A 1 * H A (z+L+1)) else c A 1 * H A (z+L+1))
      else 0) := by
  have hk0 : 0 < k := by omega
  by_cases h0 : l=0
  · subst l
    rw [if_pos rfl, if_neg hL.ne, zero_add, Nat.sub_zero]
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · rw [Nat.add_zero, C_zero hA hk0, hz _ (by omega) (by omega), mul_zero,
        if_neg zero_ne_one]
    · rw [if_pos rfl, if_pos rfl, C_one hA hk (by omega),
        hz _ (by omega) (by omega), mul_zero, zero_sub]
  have hu : C A (k-l) (k+(z+L+j-l)) = if j=1 then H A (z+L+1) else 0 := by
    rw [C_high hA (by omega : 0 < l) (by omega) (fun i a b => hz i (by omega) (by omega)),
      show z+L+j-l+l=z+L+j by omega]
    split_ifs with he
    · rw [he]
    · exact hz _ (by omega) (by omega)
  have hlo : C A j (k+(z+L+j-l)) = if l=L then -c A 0 * H A z else 0 := by
    have hh : H A (z+L-l) = if l=L then H A z else 0 := by
      split_ifs with he
      · rw [he, Nat.add_sub_cancel]
      · exact hz _ (by omega) (by omega)
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · rw [Nat.add_zero, C_zero hA hk0, hh, mul_ite, mul_zero]
    · rw [C_one hA hk (by omega), hz (z+L+1-l) (by omega) (by omega),
        show z+L+1-l-1 = z+L-l by omega, hh, mul_zero, sub_zero, mul_ite, mul_zero]
  rw [if_neg h0, hu, hlo, C_k A (by omega : k-l < k), C_k A (by omega : j < k),
    if_neg h0]
  by_cases he : l=L
  · subst l
    rw [if_pos rfl, if_pos rfl]
    split_ifs with h
    · rw [h]
      ring
    · ring
  · rw [if_neg he, if_neg he]
    split_ifs with h
    · rw [h]
      ring
    · ring

/-- Extending a gap at the selected and the reverse frequency would force
a zero endpoint, contradicting invertibility of the coordinate at either end. -/
theorem no_gap (hA : Function.Injective A) (hk : 10 ≤ k)
    (hkq : k = 2*q+eps) (he : eps ≤ 1) (hNm : N = k+m) (hdense : m+9 ≤ k)
    (hr : ∀ i, A i ^ N = 1) {u : ℕ} (hu : 0 < u) (hmu : u+eps < m)
    (h0 : H A u = 0) (h1 : H A (u+eps) = 0)
    (advance : ∀ v, v = u ∨ v = m-eps-u → ∀ d, 0 < d → d ≤ v → v+d+eps ≤ m → 5 ≤ q-d →
      (∀ i, v-d < i → i < v+d+eps → H A i = 0) → H A (v+d+eps)=0) : False := by
  have hk0 : 0 < k := by omega
  have rev (i : ℕ) (hi : i ≤ m) (hz : H A i = 0) : H A (m-i) = 0 := by
    have h := H_reverse hA hk0 hNm hr (by omega : m-i ≤ m)
    rw [show m-(m-i)=i by omega, hz, mul_zero] at h
    exact (starRingEnd ℂ).injective (h.trans (map_zero _).symm)
  have gap (d : ℕ) (hd : d ≤ u) (hm : u+d+eps ≤ m) :
      ∀ i, u-d ≤ i → i ≤ u+d+eps → H A i = 0 := by
    induction d with
    | zero =>
      intro i hl hu'
      rcases (show i=u ∨ i=u+eps by omega) with rfl | rfl
      · exact h0
      · exact h1
    | succ d ih =>
      have inner : ∀ i, u-d.succ < i → i < u+d.succ+eps → H A i = 0 :=
        fun i a b => ih (by omega) (by omega) i (by omega) (by omega)
      have right := advance u (.inl rfl) d.succ (by omega) hd hm (by omega) inner
      have left := advance (m-eps-u) (.inr rfl) d.succ (by omega) (by omega)
        (by omega) (by omega)
      have left' := left fun i a b => by
        have h := rev (m-i) (by omega) (inner _ (by omega) (by omega))
        rwa [show m-(m-i)=i by omega] at h
      have h := rev _ (by omega : m-eps-u+d.succ+eps ≤ m) left'
      rw [show m-(m-eps-u+d.succ+eps)=u-d.succ by omega] at h
      intro i a b
      rcases (show i=u-d.succ ∨ i=u+d.succ+eps ∨
          (u-d.succ < i ∧ i < u+d.succ+eps) by omega) with rfl | rfl | hmid
      · exact h
      · exact right
      · exact inner i hmid.1 hmid.2
  by_cases h : u+u+eps ≤ m
  · have hz := gap u le_rfl h 0 (by omega) (by omega)
    rw [H_zero hA hk0] at hz
    exact one_ne_zero hz
  · exact H_end hA hk0 hNm hr (gap (m-eps-u) (by omega) (by omega) m (by omega) (by omega))

end TailCoord

/-
Distinct products in dense cyclic sets.
The determinant identity is a two-sided variant of equation (3) in
Dasgupta, Károlyi, Serra and Szegedy, Transversals of additive Latin squares.
-/

namespace TailDet

open Finset Equiv Matrix
open scoped Classical

variable {k : ℕ}

noncomputable def sg (σ : Perm (Fin k)) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

theorem sg_trans (σ τ : Perm (Fin k)) : sg (σ.trans τ) = sg τ * sg σ := by
  simp [sg,Perm.sign_trans]

theorem sg_sq (σ : Perm (Fin k)) : sg σ * sg σ = 1 := by
  rw [← show sg σ.symm = sg σ by simp [sg],← sg_trans]
  simp [sg]

theorem sg_ne (σ : Perm (Fin k)) : sg σ ≠ 0 :=
  fun h => by have hh := sg_sq σ; rw [h,zero_mul] at hh; exact zero_ne_one hh

noncomputable def mat (A : Fin k → ℂ) (w : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => A i ^ w j

noncomputable def D (A : Fin k → ℂ) (w : Fin k → ℕ) := (mat A w).det

def fails (A B : Fin k → ℂ) : Prop :=
  ¬ ∃ σ : Perm (Fin k), Function.Injective (fun i => A i * B (σ i))

theorem reverse {A B : Fin k → ℂ} (no : fails A B) : fails B A := by
  rintro ⟨σ,h⟩
  apply no
  refine ⟨σ.symm,fun i j e => σ.symm.injective (h ?_)⟩
  simpa only [Equiv.apply_symm_apply,mul_comm (B _)] using e

theorem D_exp (A : Fin k → ℂ) (w : Fin k → ℕ) :
    D A w = ∑ σ : Perm (Fin k), sg σ * ∏ i, A (σ i) ^ w i :=
  det_apply' _

theorem D_comp (A : Fin k → ℂ) (w : Fin k → ℕ) (σ : Perm (Fin k)) :
    D A (fun i => w (σ i)) = sg σ * D A w :=
  det_permute' σ (mat A w)

theorem D_dup {w : Fin k → ℕ} (A : Fin k → ℂ) {i j : Fin k}
    (ne : i ≠ j) (eq : w i = w j) : D A w = 0 := by
  apply det_zero_of_column_eq ne
  intro t
  change A t ^ w i = A t ^ w j
  rw [eq]

theorem D_base {A : Fin k → ℂ} (ia : Function.Injective A) : D A Fin.val ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr ia

theorem D_add (A : Fin k → ℂ) (w : Fin k → ℕ) (c : ℕ) :
    D A (fun i => w i + c) = (∏ i, A i ^ c) * D A w := by
  rw [D_exp,D_exp,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [pow_add,prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => A i ^ c)]
  ring

theorem zero_on_products {A B : Fin k → ℂ} (no : fails A B)
    (p : Fin k → ℕ) (σ τ : Perm (Fin k)) :
    (∑ π : Perm (Fin k), sg π * ∏ i, (A (σ i) * B (τ i)) ^ p (π i)) = 0 := by
  let Z (i) := A (σ i) * B (τ i)
  have ni : ¬ Function.Injective Z := by
    intro hi
    apply no
    refine ⟨σ.symm.trans τ, fun i j e => σ.symm.injective (hi ?_)⟩
    simpa only [Z,Equiv.apply_symm_apply,Equiv.trans_apply] using e
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp ni
  have eq : (mat Z p).det = 0 := det_zero_of_row_eq ne (by
    ext a
    change Z i ^ p a = Z j ^ p a
    rw [e])
  rw [← det_transpose,det_apply'] at eq
  exact eq

theorem double {A B : Fin k → ℂ} (no : fails A B) (p x y : Fin k → ℕ) :
    (∑ π : Perm (Fin k), sg π * D A (fun i => p (π i) + x i) *
      D B (fun i => p (π i) + y i)) = 0 := by
  simp only [D_exp,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro τ _
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  let c := (sg σ * ∏ i, A (σ i) ^ x i) * (sg τ * ∏ i, B (τ i) ^ y i)
  refine Eq.trans ?_ (show c * (∑ π : Perm (Fin k), sg π *
    ∏ i, (A (σ i) * B (τ i)) ^ p (π i)) = 0 by rw [zero_on_products no, mul_zero])
  rw [mul_sum]
  apply sum_congr rfl
  intro π _
  simp only [c,pow_add,mul_pow,prod_mul_distrib]
  ring

noncomputable def assign (Y : Finset (Fin k)) (s : ℕ) :=
  univ.filter (fun σ : Perm (Fin k) => ∀ i, i ∈ Y ↔ (σ i).val < s)

theorem mem_assign {Y : Finset (Fin k)} {s : ℕ} {σ : Perm (Fin k)} :
    σ ∈ assign Y s ↔ ∀ i, i ∈ Y ↔ (σ i).val < s := by
  simp [assign]

def col (s j : ℕ) := if j < s then j else j-s

def W (s : ℕ) (u : Fin k → ℕ) (σ : Perm (Fin k)) (i : Fin k) :=
  u i + col s (σ i).val

def marked (s : ℕ) (u : Fin k → ℕ) (t b : ℕ) (σ : Perm (Fin k)) (i : Fin k) :=
  W s u σ i + if (σ i).val = b then t else 0

def rise (Y : Finset (Fin k)) (i : Fin k) := if i ∈ Y then 0 else 1

def dec (Y : Finset (Fin k)) (c : ℕ) (u : Fin k → ℕ) (i : Fin k) :=
  u i + if i ∈ Y then c else 0

def high (v : ℕ) (j : Fin k) := if j.val+1 = k then v else j.val

def rep (j v : ℕ) (i : Fin k) := if i.val = j then v else i.val

def roll (b : Fin k) (j : Fin k) : Fin k :=
  ⟨if j = b then k-1 else if j < b then j.val else j.val-1, by split_ifs <;> omega⟩

noncomputable def rot (b : Fin k) : Perm (Fin k) :=
  Equiv.ofBijective (roll b) (Finite.injective_iff_bijective.mp <| by
    intro i j h
    have := congrArg Fin.val h
    simp only [roll] at this
    split_ifs at this <;> omega)

theorem rot_val (b j : Fin k) : (rot b j).val =
    if j = b then k-1 else if j < b then j.val else j.val-1 := rfl

theorem rot_last (b j : Fin k) : (rot b j).val+1 = k ↔ j = b := by
  rw [rot_val]
  split_ifs <;> omega

theorem sg_consec {b c : Fin k} (h : b.val+1 = c.val) : sg (rot b) = -sg (rot c) := by
  have ne : b ≠ c := by omega
  have e : rot b = (swap b c).trans (rot c) := by
    ext i
    rw [trans_apply,swap_apply_def,rot_val,rot_val]
    split_ifs <;> omega
  rw [e,sg_trans]
  simp [sg,Perm.sign_swap ne]

theorem lower_segment {A : Fin k → ℂ} {Y : Finset (Fin k)} {π : Perm (Fin k)}
    {p : Fin k → ℕ} {l : ℕ} (hp : ∀ i : Fin k, i.val < l → p i = i.val)
    (hn : D A (fun i => p (π i) + rise Y i) ≠ 0)
    {i j : Fin k} (hij : i ≤ j) (hj : j.val < l) (hy : j ∈ Y.image π) :
    i ∈ Y.image π := by
  have mem (r : Fin k) : r ∈ Y.image π ↔ π.symm r ∈ Y := by
    rw [mem_image]
    exact ⟨by rintro ⟨a,ha,rfl⟩; simpa, fun h => ⟨_,h,apply_symm_apply _ _⟩⟩
  have down (m : ℕ) (hm : m ≤ j.val) : (⟨m,by omega⟩ : Fin k) ∈ Y.image π := by
    induction hm using Nat.decreasingInduction with
    | self => exact hy
    | of_succ n h ih =>
      let a : Fin k := ⟨n,by omega⟩
      let b : Fin k := ⟨n+1,by omega⟩
      have hb : π.symm b ∈ Y := (mem b).mp ih
      apply (mem a).mpr
      by_contra ha
      apply hn
      apply D_dup A (i := π.symm a) (j := π.symm b) (π.symm.injective.ne (by
        simp [a,b,Fin.ext_iff]))
      simp [rise,ha,hb,hp a (by unfold a; dsimp; omega),hp b (by unfold b; dsimp; omega),a,b]
  exact down _ hij

theorem ordered {A : Fin k → ℂ} {Y : Finset (Fin k)} {π : Perm (Fin k)}
    {p : Fin k → ℕ} {l : ℕ} (hp : ∀ i : Fin k, i.val < l → p i = i.val)
    (hn : D A (fun i => p (π i) + rise Y i) ≠ 0) {b : Fin k}
    (hc : ((Y.image π).filter (fun i => i.val < l)).card = b.val) (i : Fin k) :
    (i ∈ Y ∧ (π i).val < l) ↔ (π i).val < b.val := by
  let T := (Y.image π).filter (fun i => i.val < l)
  have he : T = Iio b := by
    refine eq_of_subset_of_card_le ?_ (by rw [Fin.card_Iio]; exact hc.ge)
    intro j hj
    obtain ⟨hy,hjl⟩ := mem_filter.mp hj
    have sub : Iic j ⊆ T := by
      intro r hr
      have e := mem_Iic.mp hr
      exact mem_filter.mpr ⟨lower_segment hp hn e hjl hy,lt_of_le_of_lt e hjl⟩
    have := card_le_card sub
    rw [Fin.card_Iic, show T.card = b.val from hc] at this
    exact mem_Iio.mpr this
  have e := Finset.ext_iff.mp he (π i)
  simpa only [T,mem_filter,mem_image,π.injective.eq_iff,exists_eq_right,
    mem_Iio,Fin.lt_def] using e

theorem ordered_all {A : Fin k → ℂ} {Y : Finset (Fin k)} {π : Perm (Fin k)}
    {s : ℕ} (hY : Y.card = s) (hsk : s < k)
    (hn : D A (fun i => (π i).val + rise Y i) ≠ 0) : π ∈ assign Y s := by
  have hp (i : Fin k) (_ : i.val < k) : Fin.val i = i.val := rfl
  have hc : ((Y.image π).filter (fun i => i.val < k)).card = s := by
    rw [filter_true_of_mem (by intro i _; exact i.isLt),card_image_of_injective _ π.injective,hY]
  apply mem_assign.mpr
  intro i
  simpa only [(π i).isLt, and_true] using ordered hp hn (b := ⟨s,hsk⟩) hc i

theorem ordered_rot {A : Fin k → ℂ} {Y : Finset (Fin k)} {σ : Perm (Fin k)}
    {s v : ℕ} (hY : Y.card = s) (hs : 0 < s) {b : Fin k}
    (hb : b.val=s-1 ∨ b.val=s)
    (hmem : σ.symm b ∈ Y ↔ b.val=s-1)
    (hn : D A (fun i => high v (rot b (σ i)) + rise Y i) ≠ 0) :
    σ ∈ assign Y s := by
  let π := σ.trans (rot b)
  let last : Fin k := ⟨k-1,by omega⟩
  have last_iff (i : Fin k) : π i = last ↔ i = σ.symm b := by
    rw [Equiv.eq_symm_apply]
    have := rot_last b (σ i)
    change rot b (σ i) = ⟨k-1,_⟩ ↔ _
    rw [Fin.ext_iff]
    dsimp
    omega
  have eq : ((Y.image π).filter (fun i => i.val < k-1)) = (Y.image π).erase last := by
    ext j
    rw [mem_filter,mem_erase,and_comm]
    unfold last
    rw [ne_eq,Fin.ext_iff,and_congr_left_iff]
    intro _
    dsimp
    omega
  have hc : ((Y.image π).filter (fun i => i.val < k-1)).card = b.val := by
    have e : last ∈ Y.image π ↔ b.val=s-1 := by
      rw [mem_image,← hmem]
      simp only [last_iff,exists_eq_right]
    rw [eq]
    by_cases h : b.val=s-1
    · rw [card_erase_of_mem (e.mpr h),card_image_of_injective _ π.injective,hY,h]
    · rw [erase_eq_of_notMem (mt e.mp h),card_image_of_injective _ π.injective,hY]
      omega
  have hp (i : Fin k) (h : i.val < k-1) : high v i = i.val := if_neg (by omega)
  apply mem_assign.mpr
  intro i
  by_cases e : σ i = b
  · rw [← σ.eq_symm_apply.mpr e] at hmem
    rw [hmem]
    omega
  have eu := ordered hp hn (π := π) (b := b) hc i
  simp only [π,trans_apply,rot_val,if_neg e] at eu
  split_ifs at eu <;> rw [and_iff_left (by omega)] at eu <;> rw [eu] <;> omega


theorem cancel_A (A : Fin k → ℂ) (w : Fin k → ℕ) (σ : Perm (Fin k)) :
    sg σ * D A (fun i => w (σ i)) = D A w := by
  rw [D_comp,← mul_assoc,sg_sq,one_mul]

theorem central_raw {A B : Fin k → ℂ} (no : fails A B) (nb : ∀ i, B i ≠ 0)
    {Y : Finset (Fin k)} {s : ℕ} (hY : Y.card = s) (hsk : s < k) (u : Fin k → ℕ) :
    D A (rep s k) * (∑ σ ∈ assign Y s, D B (W s u σ)) = 0 := by
  let w (j : Fin k) := if j.val < s then j.val else j.val+1
  let b : Fin k := ⟨s,hsk⟩
  have he : rep s k = fun i => w (rot b i) := by
    funext j
    simp only [rep,w,rot_val]
    have hb : b.val = s := rfl
    split_ifs <;> omega
  rw [he,D_comp,mul_assoc]
  apply mul_eq_zero_of_right
  apply (mul_eq_zero.mp (show (∏ i, B i ^ s) *
    (D A w * ∑ σ ∈ assign Y s, D B (W s u σ)) = 0 from ?_)).resolve_left
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nb i)))
  refine Eq.trans ?_ (double no Fin.val (rise Y) (dec Y s u))
  rw [mul_sum,mul_sum]
  refine Eq.trans ?_ (sum_subset (subset_univ (assign Y s)) ?_)
  · apply sum_congr rfl
    intro σ h
    have e := mem_assign.mp h
    have ea : (fun i => (σ i).val + rise Y i) = fun i => w (σ i) := by
      funext i
      unfold rise w
      simp only [e]
      split_ifs <;> omega
    have eb : (fun i => (σ i).val + dec Y s u i) = fun i => W s u σ i + s := by
      funext i
      unfold dec W col
      simp only [e]
      split_ifs <;> omega
    rw [ea,eb,cancel_A,D_add]
    ring
  · intro π _ hπ
    have e := not_not.mp (mt (ordered_all (A := A) hY hsk (π := π)) hπ)
    rw [e,mul_zero,zero_mul]

theorem rotate_powers {Y : Finset (Fin k)} {s : ℕ} (hs : 0 < s) {b : Fin k}
    (hb : b.val=s-1 ∨ b.val=s) {σ : Perm (Fin k)} (hσ : σ ∈ assign Y s)
    (u : Fin k → ℕ) (t : ℕ) :
    (fun i => high (t+s-1) (rot b (σ i)) + rise Y i) =
      (fun i => rep b.val (t+b.val) (σ i)) ∧
    (fun i => high (t+s-1) (rot b (σ i)) + dec Y (s-1) u i) =
      (fun i => marked s u t b.val σ i + (s-1)) := by
  have he (i : Fin k) : high (t+s-1) (rot b (σ i)) =
      if (σ i).val = b.val then t+s-1 else
        if (σ i).val < b.val then (σ i).val else (σ i).val-1 := by
    simp only [high,rot_val,Fin.ext_iff,Fin.lt_def]
    split_ifs <;> omega
  constructor
  · funext i
    simp only [he,rise,mem_assign.mp hσ i,rep]
    split_ifs <;> omega
  · funext i
    simp only [he,dec,mem_assign.mp hσ i,marked,W,col]
    split_ifs <;> omega

noncomputable def term (A B : Fin k → ℂ) (Y : Finset (Fin k))
    (s : ℕ) (u : Fin k → ℕ) (t : ℕ) (π : Perm (Fin k)) :=
    sg π * D A (fun i => high (t+s-1) (π i) + rise Y i) *
      D B (fun i => high (t+s-1) (π i) + dec Y (s-1) u i)

theorem part (A B : Fin k → ℂ) {Y : Finset (Fin k)} {s : ℕ}
    (hY : Y.card = s) (hs : 0 < s) {b last : Fin k} (hl : last.val + 1 = k)
    (hb : b.val=s-1 ∨ b.val=s) (u : Fin k → ℕ) (t : ℕ) :
    (∑ π : Perm (Fin k), if (π.symm last ∈ Y ↔ b.val=s-1) then term A B Y s u t π else 0)
     = sg (rot b) * D A (rep b.val (t+b.val)) * (∏ i, B i ^ (s-1)) *
       ∑ σ ∈ assign Y s, D B (marked s u t b.val σ) := by
  let f (π : Perm (Fin k)) :=
    if (π.symm last ∈ Y ↔ b.val=s-1) then term A B Y s u t π else 0
  have hr : (rot b).symm last = b := by
    apply (rot b).injective
    rw [apply_symm_apply,Fin.ext_iff,rot_val,if_pos rfl]
    omega
  rw [← Equiv.sum_comp (Equiv.mulLeft (rot b)) f]
  have e (σ : Perm (Fin k)) : f ((Equiv.mulLeft (rot b)) σ) =
      if (σ.symm b ∈ Y ↔ b.val=s-1) then term A B Y s u t (σ.trans (rot b)) else 0 := by
    change (if (σ.symm ((rot b).symm last) ∈ Y ↔ b.val=s-1) then
      term A B Y s u t (σ.trans (rot b)) else 0) = _
    rw [hr]
  rw [mul_sum]
  refine Eq.trans (sum_subset (subset_univ (assign Y s)) ?_).symm ?_
  · intro σ _ hn
    rw [e]
    split_ifs with h
    · have h0 := not_not.mp (mt (ordered_rot (A := A) (v := t+s-1) hY hs hb h) hn)
      simp only [term,trans_apply,h0,mul_zero,zero_mul]
    · rfl
  · apply sum_congr rfl
    intro σ h
    have hh : σ.symm b ∈ Y ↔ b.val=s-1 := by
      rw [mem_assign.mp h,apply_symm_apply]
      omega
    rw [e,if_pos hh,term,sg_trans]
    obtain ⟨ea,eb⟩ := rotate_powers hs hb h u t
    simp only [trans_apply,ea,eb]
    rw [mul_assoc (sg (rot b)), cancel_A,D_add]
    ring

theorem marked_raw {A B : Fin k → ℂ} (no : fails A B) (nb : ∀ i, B i ≠ 0)
    {Y : Finset (Fin k)} {s : ℕ} (hY : Y.card = s) (hs : 0 < s) (hsk : s < k)
    (u : Fin k → ℕ) (t : ℕ) :
    D A (rep (s-1) (t+(s-1))) * (∑ σ ∈ assign Y s, D B (marked s u t (s-1) σ)) =
    D A (rep s (t+s)) * (∑ σ ∈ assign Y s, D B (marked s u t s σ)) := by
  let last : Fin k := ⟨k-1,by omega⟩
  let b : Fin k := ⟨s-1,by omega⟩
  let c : Fin k := ⟨s,hsk⟩
  have hl : last.val+1 = k := by dsimp [last]; omega
  have he : b.val+1 = c.val := by dsimp [b,c]; omega
  have ne : s ≠ s-1 := by omega
  have h := part A B hY hs hl (b := b) (.inl rfl) u t
  have g := part A B hY hs hl (b := c) (.inr rfl) u t
  rw [sg_consec he] at h
  have hh := congrArg₂ (· + ·) h g
  rw [← sum_add_distrib] at hh
  have h0 : (∑ π, term A B Y s u t π) = 0 :=
    double no (high (t+s-1)) (rise Y) (dec Y (s-1) u)
  have heq (π : Perm (Fin k)) : (if (π.symm last ∈ Y ↔ b.val=s-1) then term A B Y s u t π else 0)
      + (if (π.symm last ∈ Y ↔ c.val=s-1) then term A B Y s u t π else 0) =
      term A B Y s u t π := by
    by_cases hπ : π.symm last ∈ Y <;> simp [hπ,b,c,ne]
  simp only [heq,h0] at hh
  simp only [show b.val = s-1 from rfl,show c.val = s from rfl] at hh
  apply mul_left_cancel₀ (mul_ne_zero (sg_ne (rot c))
    (show (∏ i, B i ^ (s-1)) ≠ 0 from prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nb i))))
  linear_combination hh

end TailDet

/-
One- and two-column evaluations of the shifted determinants.
-/
namespace TailRank

open TailDet TailCoord Equiv Finset Matrix
open scoped Classical

variable {k : ℕ} {A B : Fin k → ℂ}

theorem single (ia : Function.Injective A) {j : ℕ} (hj : j < k) (v : ℕ) :
    D A (rep j v) = C A j v * D A Fin.val := by
  let b : Fin k := ⟨j,hj⟩
  have he : mat A (rep j v) =
      (mat A Fin.val).updateCol b (fun r => ∑ i : Fin k,
        C A i.val v • mat A Fin.val r i) := by
    ext r i
    rw [updateCol_apply]
    by_cases h : i = b
    · subst i
      simpa only [mat,of_apply,rep,b,if_true,smul_eq_mul] using C_spec ia v r
    · have h' : i.val ≠ j := by exact fun e => h (Fin.ext e)
      simp [mat,rep,h,h']
  rw [D,he,det_updateCol_sum,smul_eq_mul]
  rfl

theorem one (ia : Function.Injective A) (σ : Perm (Fin k)) {j : ℕ} (hj : j < k) (v : ℕ) :
    D A (fun i => if (σ i).val = j then v else (σ i).val) =
      sg σ * C A j v * D A Fin.val := by
  change D A (fun i => rep j v (σ i)) = _
  rw [D_comp,single ia hj,mul_assoc]

theorem central (no : fails A B) (ia : Function.Injective A) (nb : ∀ i, B i ≠ 0)
    {Y : Finset (Fin k)} {s : ℕ} (hY : Y.card = s) (_hs : 0 < s) (hsk : s < k)
    (u : Fin k → ℕ) : c A s * (∑ σ ∈ assign Y s, D B (W s u σ)) = 0 := by
  have hh := central_raw no nb hY hsk u
  rw [single ia hsk,C_k A hsk,neg_mul,neg_mul,neg_eq_zero,mul_comm _ (D A Fin.val),
    mul_assoc] at hh
  exact (mul_eq_zero.mp hh).resolve_left (D_base ia)

theorem marking (no : fails A B) (ia : Function.Injective A) (nb : ∀ i, B i ≠ 0)
    {Y : Finset (Fin k)} {s : ℕ} (hY : Y.card = s) (hs : 0 < s) (hsk : s < k)
    {t : ℕ} (hc : c A s = 0) (ht : C A (s-1) (t+s-1) ≠ 0) (u : Fin k → ℕ) :
    (∑ σ ∈ assign Y s, D B (marked s u t (s-1) σ)) =
    ∑ σ ∈ assign Y s, D B (marked s u t s σ) := by
  have hh := marked_raw no nb hY hs hsk u t
  have e : C A s (t+s) = C A (s-1) (t+s-1) := by
    have := C_step ia hsk (t+s-1)
    rw [show t+s-1+1=t+s by omega,if_neg hs.ne',hc,zero_mul,sub_zero] at this
    exact this
  rw [single ia (by omega : s-1 < k),single ia hsk,e,show t+(s-1)=t+s-1 by omega] at hh
  exact mul_left_cancel₀ (mul_ne_zero ht (D_base ia)) hh

noncomputable def detAt (M : Matrix (Fin k) (Fin k) ℂ) (j : Fin k) :
    (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun x := (M.updateCol j x).det
  map_add' x y := det_updateCol_add M j x y
  map_smul' c x := det_updateCol_smul M j c x

theorem det_expand (ia : Function.Injective A) (M : Matrix (Fin k) (Fin k) ℂ)
    (j : Fin k) (v : ℕ) :
    (M.updateCol j (fun i => A i ^ v)).det =
      ∑ i : Fin k, C A i.val v * (M.updateCol j (fun r => A r ^ i.val)).det := by
  have e : (fun r => A r ^ v) =
      ∑ i : Fin k, C A i.val v • (fun r => A r ^ i.val) := by
    ext r
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using C_spec ia v r
  change detAt M j _ = _
  rw [e,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem pair_base (ia : Function.Injective A) (b d : Fin k) (hbd : b ≠ d) (v w : ℕ) :
    D A (fun i => if i = b then v else if i = d then w else i.val) =
    (C A b.val v * C A d.val w - C A d.val v * C A b.val w) * D A Fin.val := by
  let M := mat A (rep d.val w)
  have he (z : ℕ) : (M.updateCol b (fun r => A r ^ z)).det =
      D A (fun i => if i = b then z else if i = d then w else i.val) := by
    unfold D
    congr 1
    ext r i
    simp only [M,updateCol_apply,mat,of_apply,rep,Fin.ext_iff]
    split_ifs <;> rfl
  rw [← he,det_expand ia]
  have e : ({b,d} : Finset (Fin k)) ⊆ univ := subset_univ _
  rw [← sum_subset e (by
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [he,D_dup A (i := i) (j := b) hi.1 (by simp [hi.1,hi.2]),mul_zero])]
  rw [sum_pair hbd,he,he]
  have ha : (fun i : Fin k => if i = b then b.val else if i = d then w else i.val) =
      rep d.val w := by
    funext i
    by_cases h : i = b
    · subst i
      simp [rep,← Fin.ext_iff,hbd]
    · simp [rep,h,← Fin.ext_iff]
  have hb : (fun i : Fin k => if i = b then d.val else if i = d then w else i.val) =
      (fun i => rep b.val w (swap b d i)) := by
    funext i
    by_cases h : i = b
    · subst i
      simp [rep,← Fin.ext_iff,hbd.symm]
    by_cases g : i = d
    · subst i
      simp [rep,h]
    simp [swap_apply_def,rep,h,g,← Fin.ext_iff]
  rw [ha,hb,D_comp,single ia d.isLt,single ia b.isLt]
  simp only [sg,Perm.sign_swap hbd,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
  ring

theorem two (ia : Function.Injective A) (σ : Perm (Fin k)) {j r : ℕ}
    (hj : j < k) (hr : r < k) (hne : j ≠ r) (v w : ℕ) :
    D A (fun i => if (σ i).val = j then v else if (σ i).val = r then w else (σ i).val) =
    sg σ * (C A j v * C A r w - C A r v * C A j w) * D A Fin.val := by
  let b : Fin k := ⟨j,hj⟩
  let d : Fin k := ⟨r,hr⟩
  have he : b ≠ d := by exact fun e => hne (congrArg Fin.val e)
  have h := D_comp A (fun i => if i = b then v else if i = d then w else i.val) σ
  rw [pair_base ia b d he] at h
  simpa only [Fin.ext_iff,b,d,mul_assoc] using h

end TailRank

/-!
# Central and initial vanishing from the two-sided determinant

By @Valdemar1703. For each of the tests the surviving permutation is
forced by its power range and a midpoint identity.
-/
namespace TailDense

open Equiv Finset TailCoord TailDet
open scoped Classical ComplexConjugate

variable {k N q m s eps : ℕ} {A B : Fin k → ℂ}

private def low (s : ℕ) : Finset (Fin k) := univ.filter (fun i => i.val < s)

private theorem card_low (hs : s < k) : (low s : Finset (Fin k)).card = s := by
  have he : (low s : Finset (Fin k)) = Iio (⟨s,hs⟩ : Fin k) := by
    ext i
    simp [low, Fin.lt_def]
  rw [he, Fin.card_Iio]

private theorem good {σ : Perm (Fin k)} :
    σ ∈ assign (low s) s ↔ ∀ i, i.val < s ↔ (σ i).val < s := by
  simp [mem_assign, low]

private theorem inj_of_D {w : Fin k → ℕ} (h : D B w ≠ 0) : Function.Injective w := by
  intro i j e
  by_contra hn
  exact h (D_dup B hn e)

private theorem perm_of_inj {f : Fin k → ℕ} (hf : Function.Injective f)
    (hb : ∀ i, f i < k) : ∃ π : Perm (Fin k), ∀ i, (π i).val = f i := by
  let g (i : Fin k) : Fin k := ⟨f i, hb i⟩
  have hg : Function.Injective g := fun i j h => hf (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun _ => rfl⟩

private theorem eq_of_midpoint {f g : Fin k → ℕ} (π : Perm (Fin k)) (hf : Function.Injective f)
    (cover : ∀ i, ∃ j, g j = f i) (mid : ∀ j, 2*g j = f j + f (π j)) :
    ∀ i, π i = i := by
  have aux (n : ℕ) (i : Fin k) (hi : f i = n) : π i = i := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      obtain ⟨j,hj⟩ := cover i
      have hm := mid j
      have h₁ : n ≤ f j := by
        by_contra! h
        rw [ih _ h j rfl] at hm
        omega
      have h₂ : n ≤ f (π j) := by
        by_contra! h
        rw [π.injective (ih _ h (π j) rfl)] at h
        omega
      exact (hf (show f (π i) = f i by
        rw [show i=j from hf (by omega : f i=f j)]
        omega))
  exact fun i => aux _ i rfl

private theorem missing {f : Fin k → ℕ} (hf : Function.Injective f) (hb : ∀ i, f i ≤ k) :
    ∃ a : ℕ, a ∉ univ.image f ∧ insert a (univ.image f) = range (k+1) := by
  have hc : #(univ.image f) = k := by rw [card_image_of_injective _ hf,card_fin]
  obtain ⟨a,ha,an⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.image f) < #(range (k+1)) by rw [hc,card_range]; omega)
  refine ⟨a,an,eq_of_subset_of_card_le (insert_subset ha ?_) ?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (hb _))
  · rw [card_insert_of_notMem an, hc, card_range]

private theorem cover_of_sum {f g : Fin k → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hf' : ∀ i, f i ≤ k) (hg' : ∀ i, g i ≤ k)
    (hs : ∑ i, f i = ∑ i, g i) : ∀ i, ∃ j, g j = f i := by
  obtain ⟨a,ha,ea⟩ := missing hf hf'
  obtain ⟨b,hb,eb⟩ := missing hg hg'
  have he := congrArg (fun s : Finset ℕ => ∑ i ∈ s, i) (ea.trans eb.symm)
  rw [sum_insert ha, sum_insert hb, sum_image hf.injOn, sum_image hg.injOn, hs] at he
  have hab : a=b := by omega
  subst b
  intro i
  have h : f i ∈ insert a (univ.image g) := by
    rw [eb,← ea]
    exact mem_insert_of_mem (mem_image_of_mem f (mem_univ i))
  have hne : f i ≠ a := fun e => ha (e ▸ mem_image_of_mem f (mem_univ i))
  obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_insert.mp h).resolve_left hne)
  exact ⟨j,hj⟩

private theorem sum_W (s : ℕ) (u : Fin k → ℕ) (σ τ : Perm (Fin k)) :
    ∑ i, W s u σ i = ∑ i, W s u τ i := by
  simp only [W, sum_add_distrib]
  rw [Equiv.sum_comp σ (fun i => col s i.val),
    Equiv.sum_comp τ (fun i => col s i.val)]

private def centre (s : ℕ) (i : Fin k) : ℕ :=
  if i.val < s then i.val else i.val-s+1

private theorem bounds {σ : Perm (Fin k)} (hk : k ≤ 2*s) (hu : 2*s ≤ k+2)
    (hσ : σ ∈ assign (low s) s) (i : Fin k) : W s (centre s) σ i ≤ k := by
  have hi := good.mp hσ i
  unfold W centre col
  split_ifs <;> omega

private theorem center_formula (s : ℕ) (i : Fin k) :
    W s (centre s) (Equiv.refl _) i =
      if i.val < s then 2*i.val else 2*(i.val-s)+1 := by
  by_cases hi : i.val < s <;> simp [W, centre, col, hi] <;> omega

private theorem center_inj (s : ℕ) :
    Function.Injective (W s (centre s) (Equiv.refl (Fin k))) := by
  intro i j h
  rw [center_formula,center_formula] at h
  apply Fin.ext
  split_ifs at h <;> omega

private theorem central_sum (B : Fin k → ℂ) (hk : k ≤ 2*s) (hu : 2*s ≤ k+2) :
    (∑ σ ∈ assign (low s) s, D B (W s (centre s) σ)) =
      D B (W s (centre s) (Equiv.refl _)) := by
  have hr : Equiv.refl (Fin k) ∈ assign (low s) s := good.mpr fun _ => Iff.rfl
  apply sum_eq_single_of_mem _ hr
  intro σ hσ hn
  by_contra hz
  have cv := cover_of_sum (center_inj s) (inj_of_D hz)
    (bounds hk hu hr) (bounds hk hu hσ) (sum_W s (centre s) _ _)
  apply hn
  ext i
  have eq := eq_of_midpoint σ (center_inj s) cv (by
    intro j
    have hs := good.mp hσ j
    by_cases hj : j.val < s
    · simp [W, centre, col, hj, hs.mp hj]
      omega
    · simp [W, centre, col, hj, mt hs.mpr hj]
      omega) i
  exact congrArg Fin.val eq

private theorem central_base (hk : k ≤ 2*s) (hu : 2*s ≤ k+1) :
    ∃ π : Perm (Fin k), ∀ i, (π i).val = W s (centre s) (Equiv.refl _) i := by
  apply perm_of_inj (center_inj s)
  intro i
  rw [center_formula]
  split_ifs <;> omega

private theorem central_raise (hu : 2*s=k+2) :
    ∃ π : Perm (Fin k), W s (centre s) (Equiv.refl (Fin k)) =
        fun i => if (π i).val=k-1 then k else (π i).val := by
  let f := W s (centre s) (Equiv.refl (Fin k))
  have hb (i : Fin k) : f i ≤ k ∧ f i ≠ k-1 := by
    unfold f
    rw [center_formula]
    split_ifs <;> omega
  have hi : Function.Injective (fun i => min (k-1) (f i)) := by
    intro i j h
    apply center_inj s
    change f i = f j
    have := hb i
    have := hb j
    dsimp only at h
    omega
  obtain ⟨π,hπ⟩ := perm_of_inj hi (fun i => by have := i.isLt; omega)
  refine ⟨π,?_⟩
  funext i
  change f i = _
  rw [hπ]
  have := hb i
  split_ifs <;> omega

private def turn (q b : ℕ) (i : Fin k) : ℕ :=
  if b=q then
    if i.val+1=k then q else if i.val<q then i.val else i.val+1
  else
    if i.val=0 then q-1 else if i.val<q then i.val-1 else i.val

private theorem turn_perm (hq : 0 < q) (hqk : q < k) (b : ℕ) :
    ∃ τ : Perm (Fin k), ∀ i, (τ i).val = turn q b i := by
  apply perm_of_inj
  · intro i j e
    unfold turn at e
    apply Fin.ext
    by_cases h : b=q
    · simp only [if_pos h] at e
      split_ifs at e <;> omega
    · simp only [if_neg h] at e
      split_ifs at e <;> omega
  · intro i
    unfold turn
    split_ifs <;> omega

private def init (q eps : ℕ) (i : Fin k) : ℕ :=
  if i.val < q then i.val+1+eps else i.val-q+1-eps

private def adjust (q b j : ℕ) (u : Fin k → ℕ) (σ : Perm (Fin k)) (i : Fin k) : ℕ :=
  if (σ i).val=b then j else W q u σ i

private def target (q eps b : ℕ) (i : Fin k) : ℕ :=
  if b=q then
    if i.val+1=k then 0 else if i.val<q then 2*i.val+1+eps else 2*(i.val-q)+2-eps
  else
    if i.val=0 then eps else if i.val<q then 2*i.val+eps else 2*(i.val-q)+1-eps

private theorem target_perm (hq : 0 < q) (hkq : k=2*q+eps) (he : eps ≤ 1) (b : ℕ) :
    ∃ π : Perm (Fin k), ∀ i, (π i).val = target q eps b i := by
  apply perm_of_inj
  · intro i j h
    unfold target at h
    apply Fin.ext
    by_cases hb : b=q
    · simp only [if_pos hb] at h
      split_ifs at h <;> omega
    · simp only [if_neg hb] at h
      split_ifs at h <;> omega
  · intro i
    unfold target
    split_ifs <;> omega

private theorem turn_good (hq : 0 < q) (hqk : q < k) {b : ℕ} {τ : Perm (Fin k)}
    (ht : ∀ i, (τ i).val = turn q b i) : τ ∈ assign (low q) q := by
  apply good.mpr
  intro i
  rw [ht]
  unfold turn
  split_ifs <;> omega

private theorem turn_adjust (hq : 0 < q) (hkq : k=2*q+eps) (he : eps ≤ 1)
    {b : ℕ} (hb : b=q ∨ b=q-1) {τ : Perm (Fin k)} (ht : ∀ i, (τ i).val = turn q b i) :
    adjust q b (if b=q then 0 else eps) (init q eps) τ = target q eps b := by
  funext i
  unfold adjust W init target col
  rw [ht]
  unfold turn
  rcases hb with h | h <;> subst b
  · by_cases hi : i.val<q
    · simp [hi,hi.ne,show i.val+1 ≠ k by omega]
      omega
    · by_cases hj : i.val+1=k
      · simp [hj]
      · simp [hi,hj,show ¬i.val+1<q by omega,show i.val+1≠q by omega]
        omega
  · have hq' : q-1 ≠ q := by omega
    by_cases hi : i.val=0
    · simp [hq',hi]
    · by_cases hj : i.val<q
      · simp [hq',hi,hj,show i.val-1<q by omega,show i.val-1≠q-1 by omega]
        omega
      · simp [hq',hi,hj,show i.val≠q-1 by omega]
        omega

private theorem chosen_missing (hk : 0 < k) {b t : ℕ} (hb : b<k) (u : Fin k → ℕ)
    (σ : Perm (Fin k)) (hn : D B (marked q u t b σ) ≠ 0)
    (hbd : ∀ i, W q u σ i < k) :
    ∃ j : ℕ, j<k ∧ Function.Injective (adjust q b j u σ) ∧
      (∀ i, adjust q b j u σ i < k) := by
  let p := σ.symm ⟨b,hb⟩
  have hp (i : Fin k) : (σ i).val = b ↔ i=p := by
    exact (show (σ i).val = b ↔ σ i = ⟨b,hb⟩ from by rw [Fin.ext_iff]).trans
      σ.eq_symm_apply.symm
  have hc : #((univ.erase p).image (W q u σ)) < #(range k) := by
    apply lt_of_le_of_lt card_image_le
    rw [card_range, card_erase_of_mem (mem_univ _), card_fin]
    omega
  obtain ⟨j,hj,hmiss⟩ := exists_mem_notMem_of_card_lt_card hc
  have hn' (i : Fin k) (hi : i ≠ p) : W q u σ i ≠ j := by
    intro e
    exact hmiss (mem_image.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,e⟩)
  have hjk := mem_range.mp hj
  refine ⟨j,hjk,?_,?_⟩
  · intro i l h
    simp only [adjust,hp] at h
    split_ifs at h with hi hl hl
    · exact hi.trans hl.symm
    · exact False.elim (hn' _ hl h.symm)
    · exact False.elim (hn' _ hi h)
    · apply inj_of_D hn
      simp only [marked,hp,if_neg hi,if_neg hl,h]
  · intro i
    unfold adjust
    split_ifs
    · exact hjk
    · exact hbd _

private theorem adjusted_sum {b j : ℕ} {u : Fin k → ℕ} {σ : Perm (Fin k)}
    {p : Fin k} (hp : (σ p).val=b) (hin : Function.Injective (adjust q b j u σ))
    (hbd : ∀ i, adjust q b j u σ i < k) :
    (∑ i, W q u σ i) + j = (∑ i : Fin k, i.val) + W q u σ p := by
  obtain ⟨π,hπ⟩ := perm_of_inj hin hbd
  have h (i : Fin k) :
      W q u σ i + (if i=p then j else 0) =
      (π i).val + (if i=p then W q u σ p else 0) := by
    rw [hπ,adjust]
    by_cases hi : i=p
    · subst i
      simp [hp,add_comm]
    · have hne : (σ i).val≠b := fun h => hi (σ.injective (Fin.ext (h.trans hp.symm)))
      simp only [if_neg hi,if_neg hne]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  simpa only [sum_add_distrib, Fintype.sum_ite_eq', Equiv.sum_comp π Fin.val] using hs

private theorem init_bound (hkq : k=2*q+eps) (he : eps ≤ 1) {σ : Perm (Fin k)}
    (hσ : σ ∈ assign (low q) q) (i : Fin k) : W q (init q eps) σ i < k := by
  have := good.mp hσ i
  unfold W init col
  split_ifs <;> omega

private theorem hole_le (he : eps ≤ 1) {b j : ℕ} {σ : Perm (Fin k)}
    (hσ : σ ∈ assign (low q) q) (hin : Function.Injective (adjust q b j (init q eps) σ))
    (hbd : ∀ i, adjust q b j (init q eps) σ i < k) (hjk : j < k) : j ≤ eps := by
  by_contra! h
  obtain ⟨π,hπ⟩ := perm_of_inj hin hbd
  have hits (y : ℕ) (hy : y≤eps) : ∃ i, W q (init q eps) σ i = y := by
    let i := π.symm ⟨y,by omega⟩
    have e : (π i).val = y := by simp [i]
    rw [hπ,adjust] at e
    split_ifs at e
    · omega
    · exact ⟨i,e⟩
  obtain ⟨i,hi⟩ := hits 0 (Nat.zero_le _)
  have heq : i.val=q ∧ (σ i).val=q ∧ eps=1 := by
    have := good.mp hσ i
    unfold W init col at hi
    split_ifs at hi <;> omega
  obtain ⟨l,hl⟩ := hits 1 (by omega)
  have hn : i ≠ l := by
    intro e
    rw [e] at hi
    omega
  have hne := σ.injective.ne hn
  have := good.mp hσ l
  unfold W init col at hl
  split_ifs at hl <;> omega

private theorem ref_position (hq : 0 < q) (hkq : k=2*q+eps) (he : eps ≤ 1)
    {b : ℕ} (hb : b=q ∨ b=q-1) {τ : Perm (Fin k)} (ht : ∀ i, (τ i).val = turn q b i)
    (p : Fin k) (hp : (τ p).val=b) :
    p.val = (if b=q then k-1 else 0) ∧
    W q (init q eps) τ p = q + (if b=q then 0 else eps) := by
  unfold W init col
  rw [hp]
  rw [ht] at hp
  unfold turn at hp
  by_cases h : b=q
  · rw [if_pos h] at hp
    split_ifs at hp ⊢ <;> omega
  · rw [if_neg h] at hp
    split_ifs at hp ⊢ <;> omega

private theorem forced_position (hq : 0 < q) (hkq : k=2*q+eps) (he : eps ≤ 1)
    {b j : ℕ} (hb : b=q ∨ b=q-1) {σ : Perm (Fin k)} (hσ : σ ∈ assign (low q) q)
    (p : Fin k) (hp : (σ p).val=b) (hin : Function.Injective (adjust q b j (init q eps) σ))
    (hbd : ∀ i, adjust q b j (init q eps) σ i < k) (hjk : j < k) :
    p.val = (if b=q then k-1 else 0) ∧ j = (if b=q then 0 else eps) := by
  obtain ⟨τ,hτ⟩ := turn_perm hq (by omega : q < k) b
  obtain ⟨π,hπ⟩ := target_perm hq hkq he b
  let r := τ.symm ⟨b,by omega⟩
  have hr : (τ r).val = b := by simp [r]
  have hw := (ref_position hq hkq he hb hτ r hr).2
  have ha := adjusted_sum hp hin hbd
  have hb' : adjust q b (if b=q then 0 else eps) (init q eps) τ =
      (fun i => (π i).val) := (turn_adjust hq hkq he hb hτ).trans (funext hπ).symm
  have ha' := adjusted_sum (q := q) (j := if b=q then 0 else eps) (u := init q eps) hr
    (by rw [hb']; exact fun _ _ e => π.injective (Fin.ext e))
    (by rw [hb']; exact fun i => (π i).isLt)
  rw [sum_W _ _ σ τ] at ha
  have hj := hole_le he hσ hin hbd hjk
  have hs : p.val < q ↔ b < q := by rw [good.mp hσ p,hp]
  have hw' : W q (init q eps) σ p = q+j := by omega
  unfold W init col at hw'
  rw [hp] at hw'
  split_ifs at hw' ⊢ <;> omega

private theorem centre_vanish (no : fails A B) (ia : Function.Injective A)
    (ib : Function.Injective B) (nb : ∀ i, B i ≠ 0) (hs : 0 < s) (hsk : s < k)
    (hs' : k ≤ 2*s) (hu : 2*s ≤ k+2) (hB : 2*s=k+2 → c B (k-1) ≠ 0) :
    c A s = 0 := by
  have hh := TailRank.central no ia nb (card_low hsk) hs hsk (centre s)
  rw [central_sum B hs' hu] at hh
  apply (mul_eq_zero.mp hh).resolve_right
  by_cases he : 2*s=k+2
  · obtain ⟨π,hπ⟩ := central_raise he
    rw [hπ,TailRank.one ib π (by omega : k-1 < k), C_k B (by omega)]
    exact mul_ne_zero (mul_ne_zero (sg_ne π) (neg_ne_zero.mpr (hB he))) (D_base ib)
  · obtain ⟨π,hπ⟩ := central_base hs' (by omega)
    rw [← funext hπ]
    exact mul_ne_zero (sg_ne π) (D_base ib) ∘
      (D_comp B Fin.val π).symm.trans

private theorem roots_ne (hN : 0 < N) (hr : ∀ i, A i ^ N = 1) (i : Fin k) :
    A i ≠ 0 := by
  intro hz
  have h := hr i
  rw [hz, zero_pow hN.ne'] at h
  exact zero_ne_one h

theorem central_zeros (no : fails A B) (ia : Function.Injective A)
    (ib : Function.Injective B) (hk : 10 ≤ k) (hN : 0 < N)
    (ra : ∀ i, A i ^ N = 1) (rb : ∀ i, B i ^ N = 1) (cs : c B (k-1) ≠ 0) :
    ∀ s : ℕ, k ≤ 2*s+2 → 2*s ≤ k+2 → c A s = 0 := by
  intro s h₁ h₂
  by_cases h : k ≤ 2*s
  · exact centre_vanish no ia ib (roots_ne hN rb) (by omega) (by omega) h h₂ (fun _ => cs)
  · have hh := centre_vanish no ia ib (roots_ne hN rb) (by omega : 0 < k-s)
      (by omega) (by omega) (by omega) (fun _ => cs)
    rw [← show k-(k-s)=s by omega,c_reverse ia hN ra (by omega),hh,map_zero,mul_zero]

theorem central {k N : ℕ} (hk : k < N) (hk2 : 2 ≤ k) {A B : Fin k → ℂ}
    (ia : Function.Injective A) (ib : Function.Injective B)
    (ra : ∀ i, A i ^ N = 1) (rb : ∀ i, B i ^ N = 1)
    (hc : c B (k/2) ≠ 0 ∨ c B ((k+1)/2) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i)) := by
  by_contra no
  have hN : 0 < N := by omega
  have hv := centre_vanish (TailDet.reverse no) ib ia (roots_ne hN ra)
    (by omega : 0 < (k+1)/2) (by omega) (by omega) (by omega) (fun _ => by omega)
  rcases hc with h | h
  · apply h
    rw [show k/2=k-((k+1)/2) by omega,c_reverse ib hN rb (by omega),hv,map_zero,mul_zero]
  · exact h hv

private theorem init_offset (hq : 0 < q) (he : eps ≤ 1)
    {b : ℕ} (hb : b=q ∨ b=q-1) {τ : Perm (Fin k)} (ht : ∀ i, (τ i).val = turn q b i)
    (i : Fin k) (hm : (τ i).val ≠ b) :
    init q eps i + eps = col q (τ i).val +
      (if i.val<q then (if b=q then 1 else 2)+2*eps else if b=q then 0 else 1) := by
  rw [ht] at hm ⊢
  unfold turn at hm
  unfold init col turn
  rcases hb with h | h <;> subst b
  · have hh : i.val+1 ≠ k := fun hi => hm (by simp [hi])
    by_cases hi : i.val < q
    · simp [hh,hi]
      omega
    · simp [hh,hi,show ¬i.val+1<q by omega]
      omega
  · have hq' : q-1 ≠ q := by omega
    have hh : i.val ≠ 0 := fun hi => hm (by simp [hq',hi])
    by_cases hi : i.val < q
    · simp [hh,hi,hq',show i.val-1<q by omega]
      omega
    · simp [hh,hi,hq']
      omega

private theorem fixed_mark (hq : 0 < q) (hkq : k=2*q+eps) (he : eps ≤ 1)
    {b t : ℕ} (hb : b=q ∨ b=q-1) {τ : Perm (Fin k)} (ht : ∀ i, (τ i).val = turn q b i)
    {σ : Perm (Fin k)} (hσ : σ ∈ assign (low q) q)
    (hn : D B (marked q (init q eps) t b σ) ≠ 0) : σ = τ := by
  have hqk : q < k := by omega
  have hbk : b < k := by omega
  obtain ⟨j,hjk,hi,hd⟩ := chosen_missing (by omega) hbk _ _ hn (init_bound hkq he hσ)
  let p := σ.symm ⟨b,hbk⟩
  let r := τ.symm ⟨b,hbk⟩
  have hp : (σ p).val = b := by simp [p]
  have hr : (τ r).val = b := by simp [r]
  obtain ⟨hp',hj⟩ := forced_position hq hkq he hb hσ p hp hi hd hjk
  have epr : p=r := Fin.ext (hp'.trans (ref_position hq hkq he hb ht r hr).1.symm)
  rw [← epr] at hr
  let f := adjust q b j (init q eps) τ
  let g := adjust q b j (init q eps) σ
  have ht' : f = target q eps b := by
    unfold f
    rw [hj, turn_adjust hq hkq he hb ht]
  obtain ⟨π,hπ⟩ := target_perm hq hkq he b
  obtain ⟨ρ,hρ⟩ := perm_of_inj hi hd
  have hf : Function.Injective f := by
    rw [ht',← funext hπ]
    exact fun _ _ e => π.injective (Fin.ext e)
  have hc : ∀ i, ∃ l, g l = f i := by
    intro i
    refine ⟨ρ.symm (π i),?_⟩
    rw [ht',← hπ]
    unfold g
    rw [← hρ,apply_symm_apply]
  let γ := σ.trans τ.symm
  have hγ (i) : τ (γ i) = σ i := by simp [γ]
  have ha (i : Fin k) : 2*g i = f i + f (γ i) := by
    by_cases hym : (σ i).val=b
    · have hpi : i=p := σ.injective (Fin.ext (hym.trans hp.symm))
      subst i
      have hh : γ p=p := τ.injective ((hγ p).trans (Fin.ext (hp.trans hr.symm)))
      rw [hh]
      simp only [f,g,adjust,if_pos hp,if_pos hr,two_mul]
    have hτ : (τ i).val≠b := by
      intro hi
      have hpi : i=p := τ.injective (Fin.ext (hi.trans hr.symm))
      exact hym (hpi ▸ hp)
    have hτγ : (τ (γ i)).val≠b := by rwa [hγ]
    have hmem : (γ i).val < q ↔ i.val < q := by
      rw [good.mp (turn_good hq hqk ht) (γ i),hγ,← good.mp hσ i]
    have hx := init_offset hq he hb ht i hτ
    have hy := init_offset hq he hb ht (γ i) hτγ
    simp only [hmem,hγ] at hy
    simp only [f,g,adjust,if_neg hym,if_neg hτ,W,hγ]
    omega
  ext i
  exact congrArg Fin.val ((hγ i).symm.trans (congrArg τ (eq_of_midpoint γ hf hc ha i)))

private theorem initial_side (ib : Function.Injective B) (hq : 0 < q)
    (hkq : k=2*q+eps) (he : eps ≤ 1) {b : ℕ} (hb : b=q ∨ b=q-1)
    {π : Perm (Fin k)} (hπ : ∀ i, (π i).val = target q eps b i) (t : ℕ) :
    (∑ σ ∈ assign (low q) q, D B (marked q (init q eps) t b σ)) =
      sg π * C B (if b=q then 0 else eps) (q+(if b=q then 0 else eps)+t) * D B Fin.val := by
  obtain ⟨τ,hτ⟩ := turn_perm hq (by omega : q < k) b
  rw [sum_eq_single_of_mem τ (turn_good hq (by omega) hτ)]
  · let j := if b=q then 0 else eps
    have hj : j < k := by unfold j; split_ifs <;> omega
    have hcor : adjust q b j (init q eps) τ = fun i => (π i).val :=
      (turn_adjust hq hkq he hb hτ).trans (funext hπ).symm
    have hrep : marked q (init q eps) t b τ =
        fun i => if (π i).val=j then q+j+t else (π i).val := by
      funext i
      have hh := congrFun hcor i
      change adjust q b j (init q eps) τ i = (π i).val at hh
      unfold marked
      by_cases h : (τ i).val=b
      · have hv : (π i).val=j := hh.symm.trans (if_pos h)
        rw [if_pos h, if_pos hv, (ref_position hq hkq he hb hτ i h).2]
      · let p := τ.symm ⟨b,by omega⟩
        have hp : (τ p).val=b := by simp [p]
        have hv : (π p).val=j := (congrFun hcor p).symm.trans (if_pos hp)
        have hne : (π i).val≠j := by
          intro e
          have hip : i=p := π.injective (Fin.ext (e.trans hv.symm))
          exact h (hip ▸ hp)
        rw [if_neg h, add_zero, if_neg hne, ← hh, adjust, if_neg h]
    rw [hrep, TailRank.one ib π hj]
  · intro σ hσ hn
    by_contra hz
    exact hn (fixed_mark hq hkq he hb hτ hσ hz)

private theorem rotation_sign (hk : 0 < k) (hkq : k=2*q+eps) (he : eps ≤ 1) :
    sg (rot (⟨0,hk⟩ : Fin k)) = if eps=0 then -1 else 1 := by
  let z : Fin k := ⟨0,hk⟩
  let l : Fin k := ⟨k-1,by omega⟩
  have hr (m : ℕ) (hm : m < k) :
      sg (rot z) = (-1:ℂ)^m * sg (rot (⟨m,hm⟩ : Fin k)) := by
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih =>
      have h := sg_consec (b := (⟨m,by omega⟩ : Fin k)) (c := ⟨m+1,hm⟩) rfl
      rw [ih (by omega), h, pow_succ]
      ring
  have hl : rot l = Equiv.refl _ := by
    ext i
    rw [rot_val]
    have := show l.val=k-1 from rfl
    simp only [Equiv.refl_apply]
    split_ifs <;> omega
  have hl' : sg (rot l) = 1 := by rw [hl]; simp [sg]
  change sg (rot z) = _
  rw [hr (k-1) l.isLt, show (⟨k-1,l.isLt⟩ : Fin k) = l from rfl, hl', mul_one]
  by_cases h : eps=0
  · rw [if_pos h, show k-1=2*(q-1)+1 by omega, pow_succ, pow_mul]
    simp
  · rw [if_neg h, show k-1=2*q by omega, pow_mul]
    simp

private theorem target_rot (hk : 0 < k) (hq : 0 < q) (hkq : k=2*q+eps) (he : eps ≤ 1)
    {π : Perm (Fin k)} (hπ : ∀ i, (π i).val = target q eps q i) (i : Fin k) :
    ((π.trans (rot ⟨0,hk⟩)) i).val = target q eps (q-1) i := by
  rw [Equiv.trans_apply,rot_val]
  have h := hπ i
  simp only [target,if_true,if_neg (by omega : q-1≠q),Fin.ext_iff,Fin.lt_def] at h ⊢
  split_ifs at h ⊢ <;> omega

private theorem initial_step (no : fails A B) (ia : Function.Injective A)
    (ib : Function.Injective B) (hk : 10 ≤ k) (hkq : k=2*q+eps) (he : eps ≤ 1)
    (hN : 0 < N) (rb : ∀ i, B i ^ N = 1) (cs : c B (k-1) ≠ 0)
    {t u : ℕ} (ht : t=q+eps+u) (hc : c A q=0) (h₁ : C A (q-1) (t+q-1) ≠ 0) :
    H B (u+eps) = 0 := by
  have hq : 0 < q := by omega
  have hqk : q < k := by omega
  have hk0 : 0 < k := by omega
  obtain ⟨π,hπ⟩ := target_perm hq hkq he q
  have hh := TailRank.marking no ia (roots_ne hN rb) (card_low hqk) hq hqk hc h₁ (init q eps)
  rw [initial_side ib hq hkq he (.inr rfl) (target_rot hk0 hq hkq he hπ),
    initial_side ib hq hkq he (.inl rfl) hπ, if_neg (by omega : q-1 ≠ q),
    if_pos rfl, sg_trans, rotation_sign hk0 hkq he] at hh
  have hv := mul_right_cancel₀ (D_base ib) hh
  rw [mul_comm _ (sg π), mul_assoc, Nat.add_zero, show q+eps+t=k+(u+eps) by omega,
    show q+t=k+u by omega] at hv
  have hp := mul_left_cancel₀ (sg_ne π) hv
  have cn := c_zero_ne ib (roots_ne hN rb)
  by_cases h : eps=0
  · subst eps
    rw [if_pos rfl, Nat.add_zero, neg_one_mul, C_zero ib hk0] at hp
    rw [Nat.add_zero]
    apply (mul_eq_zero.mp (show -c B 0 * H B u = 0 from ?_)).resolve_left (neg_ne_zero.mpr cn)
    linear_combination -hp / 2
  · have h' : eps=1 := by omega
    subst eps
    rw [if_neg one_ne_zero, one_mul, C_one ib (by omega) (by omega), Nat.add_sub_cancel,
      C_zero ib hk0] at hp
    have hne : c B 1 ≠ 0 := by
      rw [show (1:ℕ)=k-(k-1) by omega, c_reverse ib hN rb (by omega)]
      exact mul_ne_zero cn ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr cs)
    exact (mul_eq_zero.mp (sub_eq_self.mp hp)).resolve_left hne

theorem initial (no : fails A B) (ia : Function.Injective A) (ib : Function.Injective B)
    (hk : 10 ≤ k) (hkq : k=2*q+eps) (he : eps ≤ 1) (hNm : N=k+m)
    (rb : ∀ i, B i ^ N = 1) (cs : c B (k-1) ≠ 0)
    {t u : ℕ} (ht : t=q+eps+u) (hu : u+2 ≤ m)
    (hc : c A q=0) (h₁ : C A (q-1) (t+q-1) ≠ 0) (h₂ : C A (q-1) (N-t+q-1) ≠ 0) :
    H B u = 0 ∧ H B (u+eps) = 0 := by
  have hN : 0 < N := by omega
  refine ⟨?_,initial_step no ia ib hk hkq he hN rb cs ht hc h₁⟩
  have hh := initial_step no ia ib hk hkq he hN rb cs
    (by omega : N-t=q+eps+(m-eps-u)) hc h₂
  rw [show m-eps-u+eps=m-u by omega] at hh
  have h := H_reverse ib (by omega) hNm rb (by omega : u ≤ m)
  rw [hh,mul_zero] at h
  exact (starRingEnd ℂ).injective (h.trans (map_zero _).symm)

end TailDense

/-
Two-colour assignments and their missing powers.
-/
namespace TailTerms

open TailDet TailCoord TailRank Equiv Finset
open scoped Classical

variable {k a L s b j l : ℕ} {u : Fin k → ℕ} {Y : Finset (Fin k)}
    {σ ν ρ τ : Perm (Fin k)}

def blank (s : ℕ) (u : Fin k → ℕ) (b : ℕ) (σ : Perm (Fin k)) (x : ℕ) : Prop :=
  ∀ i, (σ i).val ≠ b → W s u σ i ≠ x

def covers (s : ℕ) (u : Fin k → ℕ) (b : ℕ) (σ : Perm (Fin k)) (h : ℕ) : Prop :=
  ∀ x : ℕ, h < x → x ≤ k → ∃ i, (σ i).val ≠ b ∧ W s u σ i = x

structure Shape (a L : ℕ) (Y : Finset (Fin k)) (s : ℕ) (u : Fin k → ℕ)
    (ρ : Perm (Fin k)) : Prop where
  ha : 5 ≤ a
  hL : 0 < L
  size : k = 2*a+1+L
  base : ρ ∈ assign Y s
  mx : ∀ i, W s u ρ i ≤ k ∧ W s u ρ i ≠ 2*a+1
  unique : ∀ i r, 2*a+1 < W s u ρ i → W s u ρ r = W s u ρ i → r = i
  strict : ∀ i j, (i ∈ Y ↔ j ∈ Y) → i ≠ j →
    (u i < u j ∧ col s (ρ i).val < col s (ρ j).val) ∨
    (u j < u i ∧ col s (ρ j).val < col s (ρ i).val)
  low : ∀ τ ∈ assign Y s, ∀ i j, W s u τ i = 0 → W s u τ j ≠ 1

structure Entry (Y : Finset (Fin k)) (s : ℕ) (u : Fin k → ℕ) (b j l : ℕ)
    (σ ν : Perm (Fin k)) : Prop where
  mem : σ ∈ assign Y s
  mark : ∀ i, (σ i).val = b → (ν i).val = j
  rest : ∀ i, (σ i).val ≠ b → W s u σ i = if (ν i).val = k-l then k else (ν i).val

theorem same {i r : Fin k} (hσ : σ ∈ assign Y s) (hρ : ρ ∈ assign Y s)
    (h : σ i = ρ r) : (i ∈ Y ↔ r ∈ Y) := by
  rw [mem_assign.mp hσ,mem_assign.mp hρ,h]

theorem Shape.bound (F : Shape a L Y s u ρ) (hσ : σ ∈ assign Y s) (i : Fin k) :
    W s u σ i ≤ k := by
  obtain ⟨r,hr⟩ := ρ.surjective (σ i)
  have hi := (F.mx i).1
  have hj := (F.mx r).1
  unfold W at *
  rw [← hr]
  by_cases e : i = r
  · rw [e]; exact hj
  rcases F.strict i r (same hσ F.base hr.symm) e with h|h <;> omega

theorem Shape.top (F : Shape a L Y s u ρ) (hσ : σ ∈ assign Y s)
    {h : ℕ} (hh : 2*a+1 ≤ h) (hc : covers s u b σ h) (i : Fin k) (hi : h < W s u ρ i) :
    σ i = ρ i ∧ (σ i).val ≠ b := by
  have step (d : ℕ) : ∀ r, h < W s u ρ r → k ≤ W s u ρ r + d →
      σ r = ρ r ∧ (σ r).val ≠ b := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr hd
      obtain ⟨z,hz,hp⟩ := hc _ hr (F.mx r).1
      obtain ⟨v,hv⟩ := ρ.surjective (σ z)
      have higher (t : Fin k) (ht : W s u ρ r < W s u ρ t) : σ t = ρ t :=
        (ih (k-W s u ρ t) (by have := (F.mx t).1; omega) t (hr.trans ht) (by omega)).1
      have ez : z = v := by
        by_contra ne
        have cmp : W s u ρ r < W s u ρ z ∨ W s u ρ r < W s u ρ v := by
          unfold W at hp ⊢
          rw [← hv] at hp
          rcases F.strict z v (same hσ F.base hv.symm) ne with H|H <;> omega
        rcases cmp with hz'|hv'
        · exact ne (ρ.injective ((higher z hz').symm.trans hv.symm))
        · exact ne (σ.injective (hv.symm.trans (higher v hv').symm))
      subst v
      have hw : W s u ρ z = W s u ρ r := by simpa only [W,hv] using hp
      rw [← F.unique r z (hh.trans_lt hr) hw]
      exact ⟨hv.symm,hz⟩
  exact step k i hi (by omega)

theorem Shape.omits (F : Shape a L Y s u ρ) (hσ : σ ∈ assign Y s) (b : ℕ) :
    ∃ j l, j ≤ 1 ∧ l ≤ L ∧ blank s u b σ j ∧ blank s u b σ (k-l) := by
  have front : ∃ j, j ≤ 1 ∧ blank s u b σ j := by
    by_cases h : blank s u b σ 0
    · exact ⟨0,by decide,h⟩
    unfold blank at h
    push Not at h
    obtain ⟨i,_,hi⟩ := h
    exact ⟨1,le_rfl,fun r _ => F.low _ hσ i r hi⟩
  obtain ⟨j,hj,hf⟩ := front
  have size := F.size
  by_contra! h
  have fill (x : ℕ) (hx : 2*a+1 ≤ x) (hxx : x ≤ k) :
      ∃ i, (σ i).val ≠ b ∧ W s u σ i = x := by
    have hh := h j (k-x) hj (by omega) hf
    rw [show k-(k-x)=x by omega] at hh
    unfold blank at hh
    push Not at hh
    exact hh
  have ht := F.top hσ le_rfl (b := b) (fun x hx hxk => fill x hx.le hxk)
  obtain ⟨i,_,hi⟩ := fill (2*a+1) le_rfl (by omega)
  obtain ⟨r,hr⟩ := ρ.surjective (σ i)
  have ih : ¬ 2*a+1 < W s u ρ i := by
    intro ht'
    exact (F.mx i).2 (by simpa only [W,← (ht i ht').1] using hi)
  have rh : ¬ 2*a+1 < W s u ρ r := by
    intro ht'
    have e := σ.injective ((ht r ht').1.trans hr)
    subst r
    exact ih ht'
  have ig := (F.mx i).2
  have rg := (F.mx r).2
  by_cases e : i = r
  · subst r
    exact ig (by simpa only [W,hr] using hi)
  unfold W at ih rh ig rg hi
  rw [← hr] at hi
  rcases F.strict i r (same hσ F.base hr.symm) e with H|H <;> omega


noncomputable def pairs (Y : Finset (Fin k)) (s : ℕ) (u : Fin k → ℕ) (b j l : ℕ) :=
  univ.filter (fun p : Perm (Fin k) × Perm (Fin k) => Entry Y s u b j l p.1 p.2)

theorem mem_pairs : (σ,ν) ∈ pairs Y s u b j l ↔ Entry Y s u b j l σ ν := by
  simp [pairs]

noncomputable def weight (Y : Finset (Fin k)) (s : ℕ) (u : Fin k → ℕ) (b j l : ℕ) : ℤ :=
  ∑ p ∈ pairs Y s u b j l, (Perm.sign p.2 : ℤ)

theorem weight_cast :
    (weight Y s u b j l : ℂ) = ∑ p ∈ pairs Y s u b j l, sg p.2 := by
  simp [weight,sg]

theorem Entry.mark_iff (E : Entry Y s u b j l σ ν) (hb : b < k) (i : Fin k) :
    (σ i).val = b ↔ (ν i).val = j := by
  refine ⟨E.mark i,fun hj => ?_⟩
  obtain ⟨r,hr⟩ := σ.surjective ⟨b,hb⟩
  have he : (σ r).val = b := by rw [hr]
  rw [ν.injective (Fin.ext (hj.trans (E.mark r he).symm))]
  exact he

theorem Entry.covers (E : Entry Y s u b j l σ ν)
    (hj : j < k-l) : TailTerms.covers s u b σ (k-l) := by
  intro x h hx
  by_cases e : x=k
  · obtain ⟨i,hi⟩ := ν.surjective ⟨k-l,by omega⟩
    have hu : (ν i).val=k-l := by rw [hi]
    have hn : (σ i).val ≠ b := mt (E.mark i) (by omega)
    exact ⟨i,hn,by rw [E.rest i hn,if_pos hu,e]⟩
  obtain ⟨i,hi⟩ := ν.surjective ⟨x,by omega⟩
  have hu : (ν i).val=x := by rw [hi]
  have hn : (σ i).val ≠ b := mt (E.mark i) (by omega)
  exact ⟨i,hn,by rw [E.rest i hn,hu,if_neg (by omega)]⟩

theorem Entry.top (E : Entry Y s u b j l σ ν) (F : Shape a L Y s u ρ)
    (hj : j ≤ 1) (hl : l ≤ L)
    (i : Fin k) (hi : k-l < W s u ρ i) : σ i = ρ i ∧ (σ i).val ≠ b :=
  F.top E.mem (by have := F.size; omega)
    (E.covers (by have := F.size; have := F.ha; omega)) i hi

end TailTerms

namespace TailTerms

open TailDet TailCoord TailRank Equiv Finset
open scoped Classical

variable {k a L s b j l j' l' : ℕ} {u : Fin k → ℕ} {Y : Finset (Fin k)}
    {σ ν ρ τ : Perm (Fin k)}

def good (s : ℕ) (u : Fin k → ℕ) (b : ℕ) (σ : Perm (Fin k)) : Prop :=
  ∀ i r, (σ i).val ≠ b → (σ r).val ≠ b → W s u σ i = W s u σ r → i = r

theorem bad_zero {B : Fin k → ℂ} {t : ℕ} (hg : ¬good s u b σ) :
    D B (marked s u t b σ) = 0 := by
  unfold good at hg
  push Not at hg
  obtain ⟨i,r,hi,hr,he,hne⟩ := hg
  apply D_dup B hne
  simp only [marked,if_neg hi,if_neg hr,he]

theorem Shape.find (F : Shape a L Y s u ρ) (hσ : σ ∈ assign Y s) (hg : good s u b σ) :
    ∃ j l ν, j ≤ 1 ∧ l ≤ L ∧ Entry Y s u b j l σ ν := by
  obtain ⟨j,l,hj,hl,hf,hh⟩ := F.omits hσ b
  have ha := F.ha
  have size := F.size
  let f (i : Fin k) := if (σ i).val=b then j else if W s u σ i=k then k-l else W s u σ i
  have hlt (i : Fin k) : f i < k := by
    have := F.bound hσ i
    unfold f
    split_ifs with h1 h2
    · omega
    · have h3 := hh i h1; omega
    · omega
  have hfij : Function.Injective (fun i : Fin k => (⟨f i,hlt i⟩ : Fin k)) := by
    intro i r e
    have he : f i = f r := congrArg Fin.val e
    unfold f at he
    by_cases h : (σ i).val = b
    · by_cases g : (σ r).val = b
      · exact σ.injective (Fin.ext (h.trans g.symm))
      have ht := hf r g
      split_ifs at he <;> omega
    by_cases g : (σ r).val = b
    · have ht := hf i h
      split_ifs at he <;> omega
    have hi := hh i h
    have hr := hh r g
    apply hg i r h g
    split_ifs at he <;> omega
  refine ⟨j,l,Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfij),hj,hl,hσ,?_,?_⟩
  · intro i hi
    change f i = j
    simp [f,hi]
  · intro i hi
    change W s u σ i = if f i = k-l then k else f i
    have := hh i hi
    unfold f
    split_ifs <;> omega

theorem Entry.low_gap (E : Entry Y s u b j l σ ν) (hb : b < k)
    (hj : j < k-l) : blank s u b σ j := by
  intro i hi
  have := mt (E.mark_iff hb i).mpr hi
  rw [E.rest i hi]
  split_ifs <;> omega

theorem Entry.high_gap (E : Entry Y s u b j l σ ν) : blank s u b σ (k-l) := by
  intro i hi
  rw [E.rest i hi]
  split_ifs <;> omega

theorem Entry.forced (E : Entry Y s u b j l σ ν) (hj : j < k-l)
    {x : ℕ} (hx : x ≤ k) (h : blank s u b σ x) : x = j ∨ x = k-l := by
  by_contra! hne
  let y : Fin k := ⟨if x=k then k-l else x,by split_ifs <;> omega⟩
  obtain ⟨i,hi⟩ := ν.surjective y
  have hy : (ν i).val = if x=k then k-l else x := by rw [hi]
  have hnj : (ν i).val ≠ j := by split_ifs at hy <;> omega
  have hn := mt (E.mark i) hnj
  apply h i hn
  rw [E.rest i hn,hy]
  split_ifs <;> omega

theorem Entry.unique (E : Entry Y s u b j l σ ν) (D : Entry Y s u b j' l' σ τ)
    (F : Shape a L Y s u ρ) (hb : b < k)
    (hj : j ≤ 1) (hl : l ≤ L) (hj' : j' ≤ 1) (hl' : l' ≤ L) :
    j' = j ∧ l' = l ∧ τ = ν := by
  have ha := F.ha
  have sz := F.size
  have q := E.forced (by omega) (by omega : j' ≤ k) (D.low_gap hb (by omega))
  have p := E.forced (by omega) (by omega : k-l' ≤ k) D.high_gap
  have ej : j'=j := by omega
  have el : l'=l := by omega
  subst j' l'
  refine ⟨rfl,rfl,?_⟩
  ext i
  by_cases e : (σ i).val=b
  · rw [D.mark i e,E.mark i e]
  have hw := (D.rest i e).symm.trans (E.rest i e)
  split_ifs at hw <;> omega

theorem sum_W (s : ℕ) (u : Fin k → ℕ) (σ τ : Perm (Fin k)) :
    ∑ i, W s u σ i = ∑ i, W s u τ i := by
  simp only [W,sum_add_distrib]
  rw [Equiv.sum_comp σ (fun i => col s i.val),Equiv.sum_comp τ (fun i => col s i.val)]

theorem Entry.total (E : Entry Y s u b j l σ ν) {r : Fin k} (hr : (σ r).val = b)
    (hj : j < k-l) :
    (∑ i, W s u σ i) + j = (∑ i : Fin k, i.val) + W s u σ r + l := by
  have hp (i : Fin k) : W s u σ i + (if i=r then j else 0) =
      (ν i).val + (if i=r then W s u σ r else 0) +
      (if (ν i).val=k-l then l else 0) := by
    by_cases h : i=r
    · subst i
      rw [E.mark r hr,if_neg hj.ne]
      simp [add_comm]
    have hn : (σ i).val ≠ b := by
      exact fun he => h (σ.injective (Fin.ext (he.trans hr.symm)))
    rw [E.rest i hn,if_neg h,if_neg h]
    split_ifs <;> omega
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hp i)
  have he : (∑ i, if (ν i).val=k-l then l else 0) = l := by
    by_cases h : l=0
    · simp [h]
    let q : Fin k := ⟨k-l,by omega⟩
    have eq (i : Fin k) : (ν i).val=k-l ↔ i = ν.symm q :=
      (Fin.ext_iff (a := ν i) (b := q)).symm.trans ν.eq_symm_apply.symm
    simp [eq]
  simp only [sum_add_distrib,he,sum_ite_eq',mem_univ,if_true] at e
  rw [Equiv.sum_comp ν Fin.val] at e
  exact e

def Total (a L s : ℕ) (u : Fin k → ℕ) : Prop :=
  ∀ σ, (∑ i, W s u σ i) = (∑ i : Fin k, i.val) + (a+L)

theorem Entry.prove_total (E : Entry Y s u b j L σ ν) {r : Fin k} (hr : (σ r).val = b)
    (hj : j < k-L) (hw : W s u σ r = a+j) : Total a L s u := by
  intro τ
  rw [sum_W s u τ σ]
  have := E.total hr hj
  omega

theorem Entry.mark_val (E : Entry Y s u b j l σ ν) (ht : Total a L s u)
    (hj : j < k-l) {i : Fin k} (hi : (σ i).val=b) :
    W s u σ i + l = a+L+j := by
  have := E.total hi hj
  rw [ht] at this
  omega

theorem Entry.eval {B : Fin k → ℂ} (E : Entry Y s u b j l σ ν)
    (F : Shape a L Y s u ρ) (ht : Total a L s u) (ib : Function.Injective B)
    (hb : b < k) (hj : j ≤ 1) (hl : l ≤ L)
    {t z : ℕ} (htz : t=a+1+z+L)
    (hz : ∀ i, z < i → i < z+L+1 → H B i = 0) :
    D B (marked s u t b σ) = sg ν *
      ((if l=L then c B 0 * c B (k-L) * H B z else 0) +
       (if j=1 then (if l=0 then -(c B 1 * H B (z+L+1)) else c B 1 * H B (z+L+1))
        else 0)) * D B Fin.val := by
  have ha := F.ha
  have hL := F.hL
  have hk := F.size
  have hji : j < k-l := by omega
  let v := k+(z+L+j-l)
  have he : marked s u t b σ = fun i => if (ν i).val=j then v else
      if (ν i).val = k-l then k else (ν i).val := by
    funext i
    unfold marked
    by_cases h : (σ i).val=b
    · have hq := E.mark_val ht hji h
      rw [if_pos h,if_pos (E.mark i h)]
      dsimp [v]
      omega
    · rw [if_neg h,if_neg (mt (E.mark_iff hb i).mpr h),add_zero,E.rest i h]
  rw [← C_minor ib (by omega) hL (by omega) hj hl hz,he]
  by_cases e : l = 0
  · subst l
    simp only [Nat.sub_zero,show ∀ i : Fin k, i.val ≠ k from fun i => i.isLt.ne,if_false,if_true]
    simpa [v] using one ib ν (by omega : j<k) v
  · rw [if_neg e,two ib ν (by omega) (by omega) hji.ne]

noncomputable def coeff (L j l : ℕ) (U V : ℂ) : ℂ :=
  (if l=L then U else 0) + (if j=1 then (if l=0 then -V else V) else 0)

theorem by_row {B : Fin k → ℂ} (F : Shape a L Y s u ρ) (ht : Total a L s u)
    (ib : Function.Injective B) (hb : b < k)
    {t z : ℕ} (htz : t=a+1+z+L)
    (hz : ∀ i, z < i → i < z+L+1 → H B i = 0) (hσ : σ ∈ assign Y s) :
    D B (marked s u t b σ) =
    ∑ j ∈ range 2, ∑ l ∈ range (L+1), ∑ ν : Perm (Fin k),
      if Entry Y s u b j l σ ν then sg ν *
        coeff L j l (c B 0 * c B (k-L) * H B z) (c B 1 * H B (z+L+1)) *
        D B Fin.val else 0 := by
  by_cases h : ∃ j l ν, j ≤ 1 ∧ l ≤ L ∧ Entry Y s u b j l σ ν
  · obtain ⟨j,l,ν,hj,hl,E⟩ := h
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem l (mem_range.mpr (by omega))]
      · rw [sum_eq_single_of_mem ν (mem_univ _)]
        · rw [if_pos E]
          exact E.eval F ht ib hb hj hl htz hz
        · intro τ _ hne
          exact if_neg (fun H => hne (E.unique H F hb hj hl hj hl).2.2)
      · intro p hp hne
        have hp' := mem_range.mp hp
        exact sum_eq_zero fun τ _ => if_neg
          (fun H => hne (E.unique H F hb hj hl hj (by omega)).2.1)
    · intro r hr hne
      have hr' := mem_range.mp hr
      apply sum_eq_zero
      intro p hp
      have hp' := mem_range.mp hp
      exact sum_eq_zero fun τ _ => if_neg
        (fun H => hne (E.unique H F hb hj hl (by omega) (by omega)).1)
  · rw [bad_zero (mt (F.find hσ) h)]
    symm
    apply sum_eq_zero
    intro r hr
    have hr' := mem_range.mp hr
    apply sum_eq_zero
    intro p hp
    have hp' := mem_range.mp hp
    exact sum_eq_zero fun τ _ => if_neg (fun E => h ⟨r,p,τ,by omega,by omega,E⟩)

theorem sum_weight (U V Δ : ℂ) :
    (∑ σ ∈ assign Y s, ∑ ν : Perm (Fin k),
      if Entry Y s u b j l σ ν then sg ν * coeff L j l U V * Δ else 0) =
    (weight Y s u b j l : ℂ) * coeff L j l U V * Δ := by
  have he : pairs Y s u b j l =
      ((assign Y s) ×ˢ (univ : Finset (Perm (Fin k)))).filter
        (fun p => Entry Y s u b j l p.1 p.2) := by
    ext ⟨σ,ν⟩
    simp only [mem_pairs,mem_filter,mem_product,mem_univ,and_true]
    exact ⟨fun h => ⟨h.mem,h⟩,And.right⟩
  rw [weight_cast,he,sum_mul,sum_mul,sum_filter,sum_product]

noncomputable def signed (L : ℕ) (f : ℕ → ℤ) := ∑ l ∈ range (L+1), if l=0 then -f l else f l

theorem collect (w : ℕ → ℕ → ℤ) (L : ℕ) (U V Δ : ℂ) :
    (∑ j ∈ range 2, ∑ l ∈ range (L+1), (w j l : ℂ) * coeff L j l U V * Δ) =
    (((w 0 L + w 1 L : ℤ) : ℂ) * U + (signed L (w 1) : ℂ) * V) * Δ := by
  simp only [← sum_mul]
  congr 1
  have he (j : ℕ) :
      (∑ l ∈ range (L+1), (w j l : ℂ) * coeff L j l U V) =
        (w j L : ℂ) * U + if j=1 then (signed L (w j) : ℂ) * V else 0 := by
    simp only [coeff,mul_add,sum_add_distrib]
    congr 1
    · simp [mul_ite]
    · by_cases hj : j=1
      · simp only [hj,if_true,signed,Int.cast_sum,sum_mul]
        apply sum_congr rfl
        intro l _
        split_ifs <;> simp
      simp [hj]
  simp [he,sum_range_succ]
  ring

theorem summed {B : Fin k → ℂ} (F : Shape a L Y s u ρ) (ht : Total a L s u)
    (ib : Function.Injective B) (hb : b < k)
    {t z : ℕ} (htz : t=a+1+z+L)
    (hz : ∀ i, z < i → i < z+L+1 → H B i = 0) :
    (∑ σ ∈ assign Y s, D B (marked s u t b σ)) =
    ((((weight Y s u b 0 L + weight Y s u b 1 L : ℤ) : ℂ) *
        (c B 0 * c B (k-L) * H B z) +
      (signed L (weight Y s u b 1) : ℂ) * (c B 1 * H B (z+L+1)))) * D B Fin.val := by
  rw [← collect]
  refine Eq.trans (sum_congr rfl (fun σ hσ => by_row F ht ib hb htz hz hσ)) ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact sum_weight _ _ _

/-- If the strictly ordered assignment has the required multiset of powers, it is
the only one. Take the least power among positions whose columns changed. -/
theorem rigidity (hσ : σ ∈ assign Y s) (hρ : ρ ∈ assign Y s) (locked : Fin k → Prop)
    (hf : ∀ i, locked i → σ i = ρ i ∧ ν i = τ i)
    (hv : ∀ i, ¬ locked i → (ν i).val = W s u σ i)
    (hw : ∀ i, ¬ locked i → (τ i).val = W s u ρ i)
    (hg : ∀ i j, ¬ locked i → ¬ locked j → (i ∈ Y ↔ j ∈ Y) → i ≠ j →
      (u i < u j ∧ col s (ρ i).val < col s (ρ j).val) ∨
      (u j < u i ∧ col s (ρ j).val < col s (ρ i).val)) :
    σ = ρ ∧ ν = τ := by
  have stable (i : Fin k) (h : σ i = ρ i) : ν i = τ i := by
    by_cases g : locked i
    · exact (hf i g).2
    exact Fin.ext ((hv i g).trans ((by rw [W,W,h] : W s u σ i = W s u ρ i).trans (hw i g).symm))
  suffices he : σ = ρ from ⟨he,Equiv.ext (fun i => stable i (by rw [he]))⟩
  let Z := univ.filter (fun i => σ i ≠ ρ i)
  by_contra hn
  have hZ : Z.Nonempty := by
    by_contra! hz
    exact hn (Equiv.ext (fun i => by
      by_contra h
      have hm : i ∈ Z := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [hz] at hm))
  obtain ⟨i,hi,hmin⟩ := Z.exists_min_image (W s u ρ) hZ
  have ine := (mem_filter.mp hi).2
  obtain ⟨r,hr⟩ := ν.surjective (τ i)
  have rn : σ r ≠ ρ r := by
    intro he
    have := τ.injective ((stable r he).symm.trans hr)
    subst r
    exact ine he
  obtain ⟨v,hv'⟩ := ρ.surjective (σ r)
  have vn : σ v ≠ ρ v := by
    intro he
    have := σ.injective (he.trans hv')
    subst v
    exact rn he
  have rv : r ≠ v := by rintro rfl; exact rn hv'.symm
  have hr' : ¬locked r := fun f => rn (hf r f).1
  have hv'' : ¬locked v := fun f => vn (hf v f).1
  have hi' : ¬locked i := fun f => ine (hf i f).1
  have hm := hmin r (mem_filter.mpr ⟨mem_univ _,rn⟩)
  have hm' := hmin v (mem_filter.mpr ⟨mem_univ _,vn⟩)
  have eq := hv r hr'
  rw [hr,hw i hi'] at eq
  unfold W at hm hm' eq
  rw [← hv'] at eq
  rcases hg r v hr' hv'' (same hσ hρ hv'.symm) rv with H|H <;> omega

end TailTerms

/-! The two arrays used in the induction on the missing coefficients.
Rows are indexed by the corrected powers of the first test at the lower endpoint.
The last appended row has index 2a+1, the omission in the aligned tail. -/

namespace TailRows

open Finset Equiv TailDet

variable {a L e k : ℕ}

def s (a L e : ℕ) := a+e+(if L=1 then 1 else L/2)

def slot (a L : ℕ) (r : Fin k) := if r.val = 2*a+1 then L else r.val-(2*a+1)

def Y (a L e : ℕ) : Finset (Fin k) := univ.filter fun r =>
  if r.val ≤ 2*a then (r.val = 1 ∧ e = 1) ∨ (0 < r.val ∧ r.val%2 = 0)
  else L = 1 ∨ slot a L r % 2 = 0

theorem mem_Y {r : Fin k} : r ∈ Y a L e ↔
    if r.val ≤ 2*a then (r.val = 1 ∧ e = 1) ∨ (0 < r.val ∧ r.val%2 = 0)
    else L = 1 ∨ slot a L r % 2 = 0 := by
  simp [Y]

def index (a L e : ℕ) (r : Fin k) :=
  if r.val ≤ 2*a then
    (if r ∈ Y a L e then r.val/2+e-1 else (if r.val = 0 then a else r.val/2)-e)
  else (if r ∈ Y a L e then a+e+(slot a L r-1)/2 else a+1-e+(slot a L r-1)/2)

def u (a L e : ℕ) (r : Fin k) :=
  if r.val ≤ 2*a then index a L e r + (if r ∈ Y a L e then 2*(1-e) else 2*e)
  else 2*a+1+slot a L r-index a L e r


variable (ha : 5 ≤ a) (hL : 0 < L) (he : e ≤ 1) (hk : k=2*a+1+L)

include ha hL he hk

theorem balanced : k ≤ 2*s a L e + 2 ∧ 2*s a L e ≤ k+2 := by
  have lo : 11 < k := by omega
  unfold s
  split_ifs <;> omega

theorem bounds (r : Fin k) :
    (r ∈ Y a L e → index a L e r < s a L e) ∧
    (r ∉ Y a L e → s a L e + index a L e r < k) := by
  unfold index s
  simp only [mem_Y,slot]
  split_ifs <;> omega

theorem aligned (i : Fin k) :
    u a L e i + index a L e i ≤ k ∧ u a L e i + index a L e i ≠ 2*a+1 := by
  unfold u index
  simp only [mem_Y,slot]
  split_ifs <;> omega

theorem geometry (i : Fin k) :
    (i ∈ Y a L e →
      (u a L e i = index a L e i + 2*(1-e) +
        (if a+e ≤ index a L e i ∧ 1 < L then 1 else 0)) ∧
      (index a L e i < a+e →
        (i.val = 1 ∧ e = 1 ∧ index a L e i = 0) ∨
        (i.val > 0 ∧ i.val+2*e = 2*index a L e i + 2)) ∧
      (a+e ≤ index a L e i → 2*a < i.val ∧
        slot a L i + 2*a + 2*e = 2*index a L e i + (if L=1 then 1 else 2))) ∧
    (i ∉ Y a L e →
      u a L e i = index a L e i + 2*e ∧
      (index a L e i + e ≤ a →
        (i.val = 0 ∧ index a L e i + e = a) ∨
        (i.val = 2*index a L e i + 2*e + 1 ∧ index a L e i + e < a)) ∧
      (a < index a L e i + e → 2*a < i.val ∧
        slot a L i + 2*a+1 = 2*index a L e i + 2*e)) := by
  unfold u index
  simp only [mem_Y,slot]
  split_ifs <;> omega

theorem strict (i j : Fin k) (hm : i ∈ Y a L e ↔ j ∈ Y a L e) (hne : i ≠ j) :
    (u a L e i < u a L e j ∧ index a L e i < index a L e j) ∨
    (u a L e j < u a L e i ∧ index a L e j < index a L e i) := by
  have si (h : 2*a < i.val) (g : 2*a < j.val) : slot a L i ≠ slot a L j := by
    unfold slot
    split_ifs <;> omega
  by_cases yi : i ∈ Y a L e
  · obtain ⟨ui,hi,ti⟩ := (geometry ha hL he hk i).1 yi
    obtain ⟨uj,hj,tj⟩ := (geometry ha hL he hk j).1 (hm.mp yi)
    have ne : index a L e i ≠ index a L e j := by
      intro eq
      by_cases lt : index a L e i < a+e
      · have := hi lt
        have := hj (by omega)
        omega
      obtain ⟨gi,fi⟩ := ti (by omega)
      obtain ⟨gj,fj⟩ := tj (by omega)
      exact si gi gj (by omega)
    split_ifs at ui uj <;> omega
  obtain ⟨ui,hi,ti⟩ := (geometry ha hL he hk i).2 yi
  obtain ⟨uj,hj,tj⟩ := (geometry ha hL he hk j).2 (mt hm.mpr yi)
  have ne : index a L e i ≠ index a L e j := by
    intro eq
    by_cases lt : index a L e i + e ≤ a
    · have := hi lt
      have := hj (by omega)
      omega
    obtain ⟨gi,fi⟩ := ti (by omega)
    obtain ⟨gj,fj⟩ := tj (by omega)
    exact si gi gj (by omega)
  omega

noncomputable def ρ : Perm (Fin k) :=
  let f (r : Fin k) : Fin k :=
    ⟨if r ∈ Y a L e then index a L e r else s a L e + index a L e r, by
      have bd := bounds ha hL he hk r
      have := balanced ha hL he hk
      split
      next h => have := bd.1 h; omega
      next h => exact bd.2 h⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp <| by
    intro i j h
    have eq := congrArg Fin.val h
    have side (r : Fin k) : r ∈ Y a L e ↔ (f r).val < s a L e := by
      dsimp only [f]
      split
      next h => exact iff_of_true h ((bounds ha hL he hk r).1 h)
      next h => exact iff_of_false h (by omega)
    have hm : i ∈ Y a L e ↔ j ∈ Y a L e := by rw [side,side,eq]
    by_contra ne
    have := strict ha hL he hk i j hm ne
    dsimp only [f] at eq
    by_cases h : i ∈ Y a L e
    · rw [if_pos h, if_pos (hm.mp h)] at eq
      omega
    rw [if_neg h, if_neg (mt hm.mpr h)] at eq
    omega)

theorem ρ_val (r : Fin k) : (ρ ha hL he hk r).val =
    if r ∈ Y a L e then index a L e r else s a L e + index a L e r := rfl

theorem mem_ρ : ρ ha hL he hk ∈ assign (Y a L e) (s a L e) := by
  apply mem_assign.mpr
  intro i
  rw [ρ_val]
  split
  next h => exact iff_of_true h ((bounds ha hL he hk i).1 h)
  next h => exact iff_of_false h (by omega)

theorem col_ρ (r : Fin k) : col (s a L e) (ρ ha hL he hk r).val = index a L e r := by
  rw [ρ_val]
  unfold col
  by_cases hy : r ∈ Y a L e
  · rw [if_pos hy, if_pos ((bounds ha hL he hk r).1 hy)]
  rw [if_neg hy, if_neg (by omega), Nat.add_sub_cancel_left]

theorem card_Y : (Y (k:=k) a L e).card = s a L e := by
  let f (r : Fin k) := (ρ ha hL he hk r).val
  have fi : Function.Injective f :=
    fun _ _ h => (ρ ha hL he hk).injective (Fin.ext h)
  have eq : (Y (k:=k) a L e).image f = range (s a L e) := by
    ext x
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_assign.mp (mem_ρ ha hL he hk) i).mp hi
    intro hx
    have := balanced ha hL he hk
    let j : Fin k := ⟨x,by omega⟩
    obtain ⟨i,eij⟩ := (ρ ha hL he hk).surjective j
    refine ⟨i,(mem_assign.mp (mem_ρ ha hL he hk) i).mpr ?_,?_⟩
    · rw [eij]; exact hx
    unfold f
    rw [eij]
  rw [← card_image_of_injective _ fi,eq,card_range]

theorem low (i : Fin k) (h : u a L e i ≤ 1) :
    (i ∈ Y a L e ↔ e = 1) ∧ (u a L e i = 0 → i.val = 1) := by
  by_cases yi : i ∈ Y a L e
  · obtain ⟨ui,hi,_⟩ := (geometry ha hL he hk i).1 yi
    have := hi (by omega)
    exact ⟨iff_of_true yi (by omega),by omega⟩
  obtain ⟨ui,hi,_⟩ := (geometry ha hL he hk i).2 yi
  have := hi (by omega)
  exact ⟨iff_of_false yi (by omega),by omega⟩

theorem zero_one {σ : Perm (Fin k)} (hσ : σ ∈ assign (Y a L e) (s a L e))
    (i j : Fin k) (h0 : W (s a L e) (u a L e) σ i = 0) :
    i.val = 1 ∧ W (s a L e) (u a L e) σ j ≠ 1 := by
  unfold W at *
  obtain ⟨yi,vi⟩ := low ha hL he hk i (by omega)
  refine ⟨vi (by omega),?_⟩
  intro h1
  obtain ⟨yj,vj⟩ := low ha hL he hk j (by omega)
  have hy : (σ i).val < s a L e ↔ (σ j).val < s a L e :=
    ((mem_assign.mp hσ i).symm.trans yi).trans (yj.symm.trans (mem_assign.mp hσ j))
  have ne : i ≠ j := by rintro rfl; omega
  have hij := σ.injective.ne ne
  have h : u a L e j ≠ 0 := fun h => ne (Fin.ext ((vi (by omega)).trans (vj h).symm))
  unfold col at h0 h1
  split_ifs at h0 h1 <;> omega

theorem power_formula (i : Fin k) :
    W (s a L e) (u a L e) (ρ ha hL he hk) i =
      if i.val = 0 then 2*a else if i.val = 2*a+1 then k
      else if i.val ≤ 2*a then i.val - i.val%2 else i.val := by
  rw [W,col_ρ]
  have hm := mem_Y (a:=a) (L:=L) (e:=e) (r:=i)
  by_cases h : i.val ≤ 2*a
  · have ne : i.val ≠ 2*a+1 := by omega
    rw [if_pos h] at hm
    simp only [u,index,if_pos h,if_neg ne]
    by_cases yi : i ∈ Y a L e
    · have := hm.mp yi
      simp only [if_pos yi]
      split_ifs <;> omega
    have := mt hm.mpr yi
    simp only [if_neg yi]
    split_ifs <;> omega
  rw [u,if_neg h]
  have le : index a L e i ≤ 2*a+1+slot a L i := by
    unfold index
    simp only [if_neg h,slot]
    split_ifs <;> omega
  rw [Nat.sub_add_cancel le]
  unfold slot
  split_ifs <;> omega

theorem shape : TailTerms.Shape a L (Y a L e) (s a L e) (u a L e) (ρ ha hL he hk) := by
  refine ⟨ha,hL,hk,mem_ρ ha hL he hk,?_,?_,?_,?_⟩
  · intro i
    simp only [W,col_ρ]
    exact aligned ha hL he hk i
  · intro i r hi hr
    rw [power_formula] at hi
    rw [power_formula,power_formula] at hr
    split_ifs at * <;> omega
  · intro i j hm ne
    simp only [col_ρ]
    exact strict ha hL he hk i j hm ne
  exact fun τ hτ i j h0 => (zero_one ha hL he hk hτ i j h0).2
end TailRows

/-!
# Transporting a marked column between the two row lists

By @Valdemar1703. When power one is omitted the unmarked zero fixes row one.
Cycling an initial segment of the column labels transports all Y marks
between the lists without changing the corrected permutation.
-/

namespace TailTransfer

open Finset Equiv TailDet TailRows TailTerms
open scoped Classical

variable {a k L l e b : ℕ} {σ ν : Perm (Fin k)}

private def cycleVal {d : ℕ} (hd : d < k) (i : Fin k) : Fin k :=
  ⟨if i.val = d then 0 else if i.val < d then i.val+1 else i.val,
    by split_ifs <;> omega⟩

private noncomputable def cycle {d : ℕ} (hd : d < k) : Perm (Fin k) :=
  Equiv.ofBijective (cycleVal hd) (Finite.injective_iff_bijective.mp <| by
    intro i j h
    have := congrArg Fin.val h
    simp only [cycleVal] at this
    apply Fin.ext
    split_ifs at this <;> omega)

private theorem cycle_val {d : ℕ} (hd : d < k) (i : Fin k) :
    (cycle hd i).val = if i.val=d then 0 else if i.val<d then i.val+1 else i.val := rfl

private theorem next_s (a L : ℕ) : s a L 1 = s a L 0 + 1 := by
  unfold s
  omega

private theorem sizes (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L) :
    0 < s a L 0 ∧ s a L 0 < k := by
  unfold s
  split_ifs <;> omega

private theorem first_row (ha : 5 ≤ a) (L : ℕ) (i : Fin k) (h : i.val=1) :
    i ∉ Y a L 0 ∧ i ∈ Y a L 1 ∧ u a L 0 i = 0 ∧ u a L 1 i = 0 := by
  simp [u,index,mem_Y,h,show 1 ≤ 2*a by omega]

private theorem shared (a L : ℕ) (i : Fin k) (hi : i.val ≠ 1) :
    i ∈ Y a L 0 ↔ i ∈ Y a L 1 := by
  simp [mem_Y,hi]

private theorem levels (ha : 5 ≤ a) (i : Fin k) (hi : i.val≠1) :
    (i ∈ Y a L 0 → u a L 0 i = u a L 1 i + 1) ∧
    (i ∉ Y a L 0 → u a L 1 i = u a L 0 i + 1) := by
  have hh := shared a L i hi
  by_cases hy : i ∈ Y a L 0
  · have hy' := hh.mp hy
    have ht : 1 < i.val := by
      rw [mem_Y] at hy
      split_ifs at hy <;> omega
    refine ⟨fun _ => ?_,fun hn => False.elim (hn hy)⟩
    simp only [u,index,if_pos hy,if_pos hy']
    split_ifs <;> omega
  · have hy' := mt hh.mpr hy
    refine ⟨fun h => False.elim (hy h),fun _ => ?_⟩
    simp only [u,index,if_neg hy,if_neg hy']
    split_ifs <;> omega

private theorem zero_row (ha : 5 ≤ a) (hL : 0 < L) (he : e ≤ 1) (i : Fin k)
    (hz : u a L e i = 0) : i.val = 1 := by
  unfold u index at hz
  simp only [mem_Y,slot] at hz
  split_ifs at hz <;> omega

private theorem forced (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L) (hl : l ≤ L)
    (he : e ≤ 1) (E : Entry (Y a L e) (s a L e) (u a L e) b 1 l σ ν) :
    ∃ i, i.val = 1 ∧ (σ i).val ≠ b ∧
      (σ i).val = (if e=0 then s a L 0 else 0) := by
  obtain ⟨i,hi⟩ := ν.surjective (⟨0,by omega⟩ : Fin k)
  have hz : (ν i).val = 0 := by rw [hi]
  have hne : (σ i).val ≠ b := mt (E.mark i) (by omega)
  have hpow := E.rest i hne
  rw [if_neg (by omega : (ν i).val ≠ k-l),hz] at hpow
  unfold W at hpow
  have hu : u a L e i = 0 := by omega
  have hv := zero_row ha hL he i hu
  refine ⟨i,hv,hne,?_⟩
  have hm := mem_assign.mp E.mem i
  obtain ⟨hn₀,hn₁,_⟩ := first_row ha L i hv
  unfold col at hpow
  rcases (show e=0 ∨ e=1 by omega) with h | h <;> subst e
  · rw [if_pos rfl]
    have hn := mt hm.mpr hn₀
    rw [if_neg hn] at hpow
    omega
  · rw [if_neg one_ne_zero]
    rw [if_pos (hm.mp hn₁)] at hpow
    omega

private theorem transported_mem (ha : 5 ≤ a) (hd : s a L 0 < k)
    (hp : ∀ i, (σ i).val = s a L 0 ↔ i.val = 1) :
    σ ∈ assign (Y a L 0) (s a L 0) ↔
      σ.trans (cycle hd) ∈ assign (Y a L 1) (s a L 1) := by
  rw [mem_assign,mem_assign]
  apply forall_congr'
  intro i
  rw [trans_apply,cycle_val,next_s]
  by_cases hi : i.val=1
  · obtain ⟨hy,hy',_⟩ := first_row ha L i hi
    simp [hy,hy',(hp i).mpr hi]
  · have hn := mt (hp i).mp hi
    rw [← shared a L i hi,if_neg hn]
    have he : (σ i).val < s a L 0 ↔
        (if (σ i).val < s a L 0 then (σ i).val+1 else (σ i).val) < s a L 0 + 1 := by
      split_ifs <;> omega
    exact iff_congr Iff.rfl he

private theorem transported_power (ha : 5 ≤ a) (hd : s a L 0 < k)
    (hp : ∀ i, (σ i).val = s a L 0 ↔ i.val = 1)
    (hm : σ ∈ assign (Y a L 0) (s a L 0)) (i : Fin k) :
    W (s a L 0) (u a L 0) σ i =
      W (s a L 1) (u a L 1) (σ.trans (cycle hd)) i := by
  rw [W,W,trans_apply,cycle_val,next_s]
  by_cases hi : i.val=1
  · obtain ⟨_,_,h₀,h₁⟩ := first_row ha L i hi
    simp [h₀,h₁,(hp i).mpr hi,col]
  have hn := mt (hp i).mp hi
  rw [if_neg hn]
  have hh := levels (L:=L) ha i hi
  by_cases h : i ∈ Y a L 0
  · have ht := (mem_assign.mp hm i).mp h
    rw [if_pos ht, hh.1 h]
    unfold col
    split_ifs <;> omega
  · have ht := mt (mem_assign.mp hm i).mpr h
    rw [if_neg ht, hh.2 h]
    unfold col
    split_ifs <;> omega

private theorem transport (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L) (hl : l ≤ L)
    (hd : s a L 0 < k) (σ ν : Perm (Fin k)) :
    Entry (Y a L 0) (s a L 0) (u a L 0) (s a L 0-1) 1 l σ ν ↔
      Entry (Y a L 1) (s a L 1) (u a L 1) (s a L 1-1) 1 l (σ.trans (cycle hd)) ν := by
  have ds := (sizes ha hL hk).1
  have hmark (i : Fin k) : (σ i).val = s a L 0-1 ↔
      ((σ.trans (cycle hd)) i).val = s a L 1-1 := by
    rw [trans_apply,cycle_val,next_s]
    split_ifs <;> omega
  have pin (i : Fin k) (hi : i.val=1) (hc : (σ i).val = s a L 0) :
      ∀ j, (σ j).val = s a L 0 ↔ j.val=1 := by
    intro j
    rw [← hc, ← hi, ← Fin.ext_iff, ← Fin.ext_iff, σ.injective.eq_iff]
  constructor
  · intro E
    obtain ⟨i,hi,_,hcol⟩ := forced ha hL hk hl (by decide : 0 ≤ 1) E
    rw [if_pos rfl] at hcol
    have hp := pin i hi hcol
    refine ⟨(transported_mem ha hd hp).mp E.mem,
      fun j hj => E.mark j ((hmark j).mpr hj),?_⟩
    intro j hj
    rw [← transported_power ha hd hp E.mem j]
    exact E.rest j (mt (hmark j).mp hj)
  · intro E
    obtain ⟨i,hi,_,hcol⟩ := forced ha hL hk hl (le_refl 1) E
    rw [if_neg one_ne_zero,trans_apply,cycle_val] at hcol
    have hp := pin i hi (by split_ifs at hcol <;> omega)
    have hm := (transported_mem ha hd hp).mpr E.mem
    refine ⟨hm,fun j hj => E.mark j ((hmark j).mp hj),?_⟩
    intro j hj
    rw [transported_power ha hd hp hm j]
    exact E.rest j (mt (hmark j).mpr hj)

theorem transfer (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L) (hl : l ≤ L) :
    weight (Y (k:=k) a L 0) (s a L 0) (u a L 0) (s a L 0 - 1) 1 l =
    weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1 - 1) 1 l := by
  let hd := (sizes ha hL hk).2
  unfold weight
  apply Finset.sum_equiv (Equiv.prodCongr (Equiv.mulLeft (cycle hd)) (Equiv.refl _))
  · rintro ⟨σ,ν⟩
    change (σ,ν) ∈ _ ↔ (σ.trans (cycle hd),ν) ∈ _
    rw [mem_pairs,mem_pairs]
    exact transport ha hL hk hl hd σ ν
  · exact fun _ _ => rfl

theorem no_x (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L) (hl : l ≤ L) :
    weight (Y (k:=k) a L 0) (s a L 0) (u a L 0) (s a L 0) 1 l = 0 := by
  unfold weight
  apply sum_eq_zero
  rintro ⟨σ,ν⟩ h
  obtain ⟨_,_,hn,hc⟩ := forced ha hL hk hl (by decide : 0 ≤ 1) (mem_pairs.mp h)
  exact False.elim (hn (by simpa using hc))

theorem y_zero {j : ℕ} (ha : 5 ≤ a) (hL : 0 < L) (he : e ≤ 1) (hk : k=2*a+1+L)
    (hj : j ≤ 1) :
    weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e - 1) j L = 0 := by
  unfold weight
  apply sum_eq_zero
  rintro ⟨σ,ν⟩ h
  have E := mem_pairs.mp h
  have F := shape ha hL he hk
  have hs : a+e+1 ≤ s a L e := by unfold s; split_ifs <;> omega
  have hb := balanced ha hL he hk
  obtain ⟨i,hi⟩ := (ρ ha hL he hk).surjective (⟨s a L e - 1,by omega⟩ : Fin k)
  have hc : (ρ ha hL he hk i).val = s a L e - 1 := by rw [hi]
  have hl : (ρ ha hL he hk i).val < s a L e := by omega
  have hy := (mem_assign.mp F.base i).mpr hl
  have hx := col_ρ ha hL he hk i
  rw [col,if_pos hl,hc] at hx
  have hu := ((geometry ha hL he hk i).1 hy).1
  have ht : k-L < W (s a L e) (u a L e) (ρ ha hL he hk) i := by
    rw [W,col_ρ]
    omega
  obtain ⟨eq,ne⟩ := E.top F hj le_rfl i ht
  exact False.elim (ne (by rw [eq,hc]))

end TailTransfer

/- Arithmetic of the signed counts for distinct products in a cyclic group.
   Developed by Codex for Valdemar1703. -/

namespace TailRec

structure State where
  E : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ

def evenToOdd (s : State) : State :=
  ⟨-s.C + s.D, -s.B, s.A, s.E + s.C, s.E + s.D⟩

def oddToEven (s : State) : State :=
  ⟨-s.A - s.B, s.E + s.A, -s.E + s.B, s.D, -s.C⟩

/-- The extra initial value gives the stated starting counts at index one. -/
def state : ℕ → State
  | 0 => ⟨0, 0, 0, 1, 1⟩
  | n+1 => oddToEven (evenToOdd (state n))

theorem state_one : state 1 = ⟨0, 0, 0, 1, -1⟩ := by rfl

theorem state_succ (n : ℕ) : state (n+1) = oddToEven (evenToOdd (state n)) := rfl

def R (a : ℕ) : ℤ := 1 - (state a).A

def F (a : ℕ) : ℤ := 1 + (state a).A

theorem R_eq (n : ℕ) : R n = 2 - F n := by unfold R F; ring

private theorem invariants (n : ℕ) :
    (state n).E + (state n).A + (state n).B = 0 ∧ (state n).C - (state n).A = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [state_succ, oddToEven, evenToOdd]
    omega

theorem F_rec (i : ℕ) : F (i+3) = F i - 3 * F (i+1) - F (i+2) := by
  have hi := invariants i
  change F (i+1+1+1) = F i - 3 * F (i+1) - F (i+1+1)
  simp only [F, state_succ, oddToEven, evenToOdd]
  omega

private theorem triple (P : ℕ → Prop) (h₀ : P 0) (h₁ : P 1) (h₂ : P 2)
    (step : ∀ i, P i → P (i+1) → P (i+2) → P (i+3)) (n : ℕ) : P n := by
  have aux : ∀ j, P j ∧ P (j+1) ∧ P (j+2) := by
    intro j
    induction j with
    | zero => exact ⟨h₀, h₁, h₂⟩
    | succ j ih => exact ⟨ih.2.1, ih.2.2, step j ih.1 ih.2.1 ih.2.2⟩
  exact (aux n).1

private def diff (h i : ℕ) : ℤ := F (i+h) - F i

private theorem diff_rec (h i : ℕ) :
    diff h (i+3) = diff h i - 3 * diff h (i+1) - diff h (i+2) := by
  unfold diff
  rw [show i+3+h = i+h+3 by omega, show i+2+h = i+h+2 by omega,
      show i+1+h = i+h+1 by omega, F_rec (i+h), F_rec i]
  ring

private def Sharp (h : ℕ) : Prop :=
  ∀ i, ∃ t : ℤ, diff h i = (h : ℤ) * (2*t+1)

private theorem sharp_four : Sharp 4 := by
  intro n
  refine triple (fun i => ∃ t : ℤ, diff 4 i = (4 : ℤ) * (2*t+1))
    ⟨0, by decide⟩ ⟨-1, by decide⟩ ⟨-2, by decide⟩ ?_ n
  rintro i ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  exact ⟨x - 3*y - z - 2, by rw [diff_rec, hx, hy, hz]; ring⟩

private theorem four_step (h : ℕ) (hh : Sharp h) (i : ℕ) :
    ∃ t : ℤ, diff h (i+4) - diff h i = 4 * (h : ℤ) * t := by
  obtain ⟨x, hx⟩ := hh i
  obtain ⟨y, hy⟩ := hh (i+1)
  obtain ⟨z, hz⟩ := hh (i+2)
  have he : diff h (i+4) - diff h i =
      2 * (-diff h i + 2 * diff h (i+1) - diff h (i+2)) := by
    have h₃ := diff_rec h i
    have h₄ : diff h (i+4) = diff h (i+1) - 3 * diff h (i+2) - diff h (i+3) :=
      diff_rec h (i+1)
    omega
  exact ⟨-x + 2*y - z, by rw [he, hx, hy, hz]; ring⟩

private theorem many_steps (h : ℕ) (hh : Sharp h) (i m : ℕ) :
    ∃ t : ℤ, diff h (i+4*m) - diff h i = 4 * (h : ℤ) * t := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := four_step h hh (i+4*m)
    refine ⟨x+y, ?_⟩
    rw [show i+4*(m+1) = i+4*m+4 by omega]
    linear_combination hx + hy

private theorem sharp_double (h : ℕ) (hh : Sharp h) (hd : 4 ∣ h) : Sharp (h+h) := by
  intro i
  obtain ⟨m, hm⟩ := hd
  obtain ⟨x, hx⟩ := hh i
  obtain ⟨y, hy⟩ := many_steps h hh i m
  rw [← hm] at hy
  have he : diff (h+h) i = 2 * diff h i + (diff h (i+h) - diff h i) := by
    unfold diff
    rw [← Nat.add_assoc]
    ring
  exact ⟨x+y, by rw [he, hy, hx, Nat.cast_add]; ring⟩

private theorem sharp_pow (b : ℕ) : Sharp (4 * 2^b) := by
  induction b with
  | zero => exact sharp_four
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact sharp_double _ ih (dvd_mul_right _ _)

private theorem telescoping (h : ℕ) (hh : Sharp h) (i m : ℕ) :
    ∃ t : ℤ, F (i+h*m) - F i = (h : ℤ) * ((m : ℤ)+2*t) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := hh (i+h*m)
    unfold diff at hy
    refine ⟨x+y, ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
    linear_combination hx + hy

/-- Two distinct indices in one class modulo four have different values. -/
theorem F_shift_ne (i m : ℕ) (hm : m ≠ 0) : F (i+4*m) ≠ F i := by
  obtain ⟨b, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  obtain ⟨t, ht⟩ := telescoping _ (sharp_pow b) i q
  rw [← Nat.mul_assoc]
  intro he
  rw [he, sub_self] at ht
  have hn : (↑(4 * 2^b : ℕ) : ℤ) ≠ 0 := by positivity
  have hf := (mul_eq_zero.mp ht.symm).resolve_left hn
  obtain ⟨a, ha⟩ := hq
  omega

private theorem residue_four (i m : ℕ) : F (i+4*m) % 4 = F i % 4 := by
  obtain ⟨t, ht⟩ := telescoping 4 sharp_four i m
  norm_num at ht
  omega

private theorem mod_seven_step (n : ℕ) : (F (n+8) - 2*F n) % 7 = 0 := by
  refine triple (fun i => (F (i+8) - 2*F i) % 7 = 0)
    (by decide) (by decide) (by decide) ?_ n
  intro i h₀ h₁ h₂
  rw [show i+3+8 = i+8+3 by omega, F_rec (i+8), F_rec i]
  rw [show i+1+8 = i+8+1 by omega] at h₁
  rw [show i+2+8 = i+8+2 by omega] at h₂
  omega

private theorem residue_seven (m : ℕ) :
    F (1+4*m) % 7 = 1 ∨ F (1+4*m) % 7 = 2 ∨ F (1+4*m) % 7 = 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₀ : m = 0
    · subst m
      decide
    by_cases h₁ : m = 1
    · subst m
      decide
    have old := ih (m-2) (by omega)
    have step := mod_seven_step (1+4*(m-2))
    rw [show 1+4*(m-2)+8 = 1+4*m by omega] at step
    omega

private theorem odd_F (n : ℕ) : F n % 2 = 1 := by
  refine triple (fun i => F i % 2 = 1) (by decide) (by decide) (by decide) ?_ n
  intro i h₀ h₁ h₂
  rw [F_rec]
  omega

theorem F_ne (a : ℕ) (ha : 5 ≤ a) : F a ≠ 1 ∧ F a ≠ 5 := by
  let m := a / 4
  have hm : 0 < m := by dsimp [m]; omega
  have cases : a = 0+4*m ∨ a = 1+4*m ∨ a = 2+4*m ∨ a = 3+4*m := by
    dsimp [m]
    omega
  rcases cases with h | h | h | h
  · have h₀ := F_shift_ne 0 m (by omega)
    have h₄ := F_shift_ne 4 (m-1) (by omega)
    rw [← h, show F 0 = 1 by decide] at h₀
    rw [show 4+4*(m-1) = a by omega, show F 4 = 5 by decide] at h₄
    exact ⟨h₀, h₄⟩
  · have h₁ := F_shift_ne 1 m (by omega)
    have h₇ := residue_seven m
    rw [show F 1 = 1 by decide] at h₁
    rw [h]
    exact ⟨h₁, by omega⟩
  · have h₂ := residue_four 2 m
    rw [← h, show F 2 = -1 by decide] at h₂
    omega
  · have h₃ := residue_four 3 m
    rw [← h, show F 3 = -1 by decide] at h₃
    omega

theorem R_properties (a : ℕ) (ha : 5 ≤ a) :
    Odd (R a) ∧ R a ≠ 1 ∧ R a ≠ -3 := by
  have ho := odd_F a
  have hn := F_ne a ha
  rw [R_eq]
  exact ⟨⟨-(F a / 2), by omega⟩, by omega, by omega⟩

theorem det_one_ne (a : ℕ) (ha : 5 ≤ a) (T : ℤ) : 1 - (1 + R a) * T ≠ 0 := by
  obtain ⟨⟨x, hx⟩, -, -⟩ := R_properties a ha
  rw [hx, show (1+(2*x+1))*T = 2*((1+x)*T) by ring]
  omega

theorem det_two_ne (a : ℕ) (ha : 5 ≤ a) (T : ℤ) : 2 - (1 + R a) * T ≠ 0 := by
  obtain ⟨⟨x, hx⟩, hp, hn⟩ := R_properties a ha
  have hR : 1 + R a = 0 ∨ 4 ≤ 1 + R a ∨ 1 + R a ≤ -4 := by omega
  intro he
  rcases hR with h | h | h
  · rw [h] at he
    norm_num at he
  · rcases (show T ≤ 0 ∨ 1 ≤ T by omega) with ht | ht <;> nlinarith only [h, ht, he]
  · rcases (show T ≤ -1 ∨ 0 ≤ T by omega) with ht | ht <;> nlinarith only [h, ht, he]

end TailRec

/- Signed counts of assignments, using the arithmetic recurrence in TailRec.
   Developed by Codex for Valdemar1703. -/

namespace TailCounts

open Finset

/-- An edge on the even labels represents the first block. The odd labels
    represent the second block. Both indices start at zero. -/
def pow (x : ℕ × ℕ) : ℕ := x.1 / 2 + x.2 / 2 + if x.1 % 2 = 0 then 3 else 0

def sg (M : Finset (ℕ × ℕ)) : ℤ :=
  ∏ x ∈ M, ∏ y ∈ M with x.1 < y.1, if pow x < pow y then 1 else -1

def matchings (R C : Finset ℕ) (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (R ×ˢ C).powerset.filter fun M =>
    M.card = n ∧ M.image Prod.fst = R ∧ M.image Prod.snd = C ∧
    M.image pow = Icc 1 n ∧ ∀ x ∈ M, x.1 % 2 = x.2 % 2

theorem mem_matchings {R C : Finset ℕ} {n : ℕ} {M : Finset (ℕ × ℕ)} :
    M ∈ matchings R C n ↔
    M.card = n ∧ M.image Prod.fst = R ∧ M.image Prod.snd = C ∧
    M.image pow = Icc 1 n ∧ ∀ x ∈ M, x.1 % 2 = x.2 % 2 := by
  rw [matchings, mem_filter, mem_powerset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro x hx
  rw [mem_product, ← h.2.1, ← h.2.2.1]
  exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩

def count (R C : Finset ℕ) (n : ℕ) : ℤ := ∑ M ∈ matchings R C n, sg M

private def phase (R : Finset ℕ) (r : ℕ) : ℤ := ∏ _i ∈ R with r < _i, (-1 : ℤ)

private def ends (R C : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (R ×ˢ C).filter fun z => z.1 % 2 = z.2 % 2 ∧ pow z = n

private theorem mem_ends {R C : Finset ℕ} {n : ℕ} {z : ℕ × ℕ} :
    z ∈ ends R C n ↔ (z.1 ∈ R ∧ z.2 ∈ C) ∧ z.1 % 2 = z.2 % 2 ∧ pow z = n := by
  rw [ends, mem_filter, mem_product]

private theorem sg_insert {M : Finset (ℕ × ℕ)} {z : ℕ × ℕ} (hm : z ∉ M)
    (hp : ∀ y ∈ M, pow y < pow z) (hi : Set.InjOn Prod.fst (M : Set (ℕ × ℕ))) :
    sg (insert z M) = phase (M.image Prod.fst) z.1 * sg M := by
  simp_rw [sg, phase, prod_filter]
  rw [prod_insert hm, prod_image hi]
  apply congrArg₂ (· * ·)
  · rw [prod_insert hm, if_neg (lt_irrefl _), one_mul]
    refine prod_congr rfl ?_
    intro y hy
    simp [not_lt.mpr (le_of_lt (hp y hy))]
  · refine prod_congr rfl ?_
    intro y hy
    rw [prod_insert hm]
    simp [hp y hy]

private theorem image_removed {M : Finset (ℕ × ℕ)} {z : ℕ × ℕ} {f : ℕ × ℕ → ℕ}
    (hi : Set.InjOn f ↑M) (hz : z ∈ M) :
    (M.erase z).image f = (M.image f).erase (f z) := by
  ext i
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨x, ⟨hx, hxM⟩, rfl⟩
    exact ⟨fun h => hx (hi hxM hz h), x, hxM, rfl⟩
  · rintro ⟨hne, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hne (congrArg f h), hx⟩, rfl⟩

private theorem unique_pow {R C : Finset ℕ} {n : ℕ} {M : Finset (ℕ × ℕ)}
    (hm : M ∈ matchings R C n) : Set.InjOn pow ↑M := by
  obtain ⟨h, -, -, hp, -⟩ := mem_matchings.mp hm
  exact card_image_iff.mp (by rw [hp, h, Nat.card_Icc]; omega)

private theorem shrink {R C : Finset ℕ} {n : ℕ} {M : Finset (ℕ × ℕ)} {z : ℕ × ℕ}
    (hr : R.card = n+1) (hc : C.card = n+1)
    (he : z ∈ ends R C (n+1)) (hm : M ∈ matchings R C (n+1)) (hz : z ∈ M) :
    M.erase z ∈ matchings (R.erase z.1) (C.erase z.2) n := by
  have hp := unique_pow hm
  obtain ⟨hs, hrow, hcol, hpow, heven⟩ := mem_matchings.mp hm
  have hi : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := card_image_iff.mp (by rw [hrow, hr, hs])
  have hj : Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) := card_image_iff.mp (by rw [hcol, hc, hs])
  apply mem_matchings.mpr
  rw [card_erase_of_mem hz, hs, image_removed hi hz, hrow, image_removed hj hz, hcol,
    image_removed hp hz, hpow, (mem_ends.mp he).2.2]
  refine ⟨by omega, rfl, rfl, ?_, fun x hx => heven x (mem_erase.mp hx).2⟩
  ext i
  simp only [mem_erase, mem_Icc]
  omega

private theorem raise_pow {R C : Finset ℕ} {n : ℕ} {M : Finset (ℕ × ℕ)} {z : ℕ × ℕ}
    (he : z ∈ ends R C (n+1)) (hm : M ∈ matchings (R.erase z.1) (C.erase z.2) n) :
    ∀ x ∈ M, pow x < pow z := by
  intro x hx
  have hp : pow x ∈ Icc 1 n := (mem_matchings.mp hm).2.2.2.1 ▸ mem_image_of_mem pow hx
  rw [(mem_ends.mp he).2.2]
  exact Nat.lt_succ_of_le (mem_Icc.mp hp).2

private theorem grow {R C : Finset ℕ} {n : ℕ} {M : Finset (ℕ × ℕ)} {z : ℕ × ℕ}
    (he : z ∈ ends R C (n+1)) (hm : M ∈ matchings (R.erase z.1) (C.erase z.2) n) :
    insert z M ∈ matchings R C (n+1) := by
  have hz : z ∉ M := fun hz => (lt_irrefl _ (raise_pow he hm z hz))
  obtain ⟨hs, hrow, hcol, hpow, heven⟩ := mem_matchings.mp hm
  obtain ⟨⟨hr, hc⟩, hpar, hp⟩ := mem_ends.mp he
  apply mem_matchings.mpr
  rw [card_insert_of_notMem hz, hs, image_insert, hrow, insert_erase hr,
      image_insert, hcol, insert_erase hc, image_insert, hpow, hp]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · ext i
    simp only [mem_insert, mem_Icc]
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hpar
    · exact heven _ hx

private theorem sum_branch {R C : Finset ℕ} {n : ℕ} {z : ℕ × ℕ}
    (hr : R.card = n+1) (hc : C.card = n+1) (he : z ∈ ends R C (n+1)) :
    (∑ M ∈ matchings R C (n+1) with z ∈ M, sg M) =
    phase (R.erase z.1) z.1 * count (R.erase z.1) (C.erase z.2) n := by
  rw [count, mul_sum]
  symm
  refine sum_nbij' (insert z) (fun M => M.erase z) ?_ ?_ ?_ ?_ ?_
  · intro M hm
    exact mem_filter.mpr ⟨grow he hm, mem_insert_self _ _⟩
  · intro M hm
    exact shrink hr hc he (mem_filter.mp hm).1 (mem_filter.mp hm).2
  · intro M hm
    exact erase_insert (fun hz => lt_irrefl _ (raise_pow he hm z hz))
  · intro M hm
    exact insert_erase (mem_filter.mp hm).2
  · intro M hm
    have hz : z ∉ M := fun hz => lt_irrefl _ (raise_pow he hm z hz)
    have hrow := (mem_matchings.mp hm).2.1
    have hi : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := card_image_iff.mp (by
      rw [hrow, card_erase_of_mem (mem_ends.mp he).1.1, hr, (mem_matchings.mp hm).1]
      omega)
    rw [sg_insert hz (raise_pow he hm) hi, hrow]

private theorem one_end {R C : Finset ℕ} {n : ℕ} {M : Finset (ℕ × ℕ)}
    (hm : M ∈ matchings R C (n+1)) :
    (∑ z ∈ ends R C (n+1), if z ∈ M then sg M else 0) = sg M := by
  obtain ⟨-, hrow, hcol, hpow, hpar⟩ := mem_matchings.mp hm
  have hp : n+1 ∈ M.image pow := by rw [hpow]; simp
  obtain ⟨z, hz, he⟩ := mem_image.mp hp
  have hsingle : (ends R C (n+1)).filter (· ∈ M) = {z} := by
    ext x
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxM⟩
      exact unique_pow hm hxM hz ((mem_ends.mp hx).2.2.trans he.symm)
    · rintro rfl
      refine ⟨mem_ends.mpr ⟨?_, hpar x hz, he⟩, hz⟩
      rw [← hrow, ← hcol]
      exact ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  rw [← sum_filter, hsingle, sum_singleton]

private theorem peel {R C : Finset ℕ} {n : ℕ} (hr : R.card = n+1) (hc : C.card = n+1) :
    count R C (n+1) =
    ∑ z ∈ ends R C (n+1), phase (R.erase z.1) z.1 * count (R.erase z.1) (C.erase z.2) n := by
  calc
    count R C (n+1) =
        ∑ M ∈ matchings R C (n+1), ∑ z ∈ ends R C (n+1), if z ∈ M then sg M else 0 :=
      sum_congr rfl (fun _ hm => (one_end hm).symm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro z hz
      rw [← sum_filter]
      exact sum_branch hr hc hz

private def shifted (x : ℕ) : Finset ℕ :=
  if x = 0 then ∅ else insert x (range (x-1))

private def labels (X Y : Finset ℕ) : Finset ℕ :=
  X.image (fun i => 2*i) ∪ Y.image (fun i => 2*i+1)

def normal (x y : ℕ) : Finset ℕ := labels (range x) (range y)

def bumpX (x y : ℕ) : Finset ℕ := labels (shifted x) (range y)

def bumpY (x y : ℕ) : Finset ℕ := labels (range x) (shifted y)

private theorem mem_shifted {x i : ℕ} :
    i ∈ shifted x ↔ 0 < x ∧ (i+1 < x ∨ i = x) := by
  by_cases hx : x = 0
  · simp [hx, shifted]
  · simp only [shifted, if_neg hx, mem_insert, mem_range]
    omega

private theorem mem_labels {X Y : Finset ℕ} {i : ℕ} :
    i ∈ labels X Y ↔ (i%2 = 0 ∧ i/2 ∈ X) ∨ (i%2 = 1 ∧ i/2 ∈ Y) := by
  rw [labels, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact .inl ⟨by omega, by rwa [show 2*j/2 = j by omega]⟩
    · exact .inr ⟨by omega, by rwa [show (2*j+1)/2 = j by omega]⟩
  · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩)
    · exact .inl ⟨i/2,hj,by omega⟩
    · exact .inr ⟨i/2,hj,by omega⟩

theorem mem_normal {x y i : ℕ} :
    i ∈ normal x y ↔ (i%2 = 0 ∧ i/2 < x) ∨ (i%2 = 1 ∧ i/2 < y) := by
  rw [normal, mem_labels, mem_range, mem_range]

theorem mem_bumpX {x y i : ℕ} :
    i ∈ bumpX x y ↔ (i%2 = 0 ∧ 0 < x ∧ (i/2+1 < x ∨ i/2 = x)) ∨
    (i%2 = 1 ∧ i/2 < y) := by
  rw [bumpX, mem_labels, mem_shifted, mem_range]

theorem mem_bumpY {x y i : ℕ} :
    i ∈ bumpY x y ↔ (i%2 = 0 ∧ i/2 < x) ∨
    (i%2 = 1 ∧ 0 < y ∧ (i/2+1 < y ∨ i/2 = y)) := by
  rw [bumpY, mem_labels, mem_range, mem_shifted]

private theorem card_shifted (x : ℕ) : (shifted x).card = x := by
  by_cases hx : x = 0
  · simp [hx, shifted]
  · rw [shifted, if_neg hx, card_insert_of_notMem (by simp only [mem_range]; omega), card_range]
    omega

private theorem card_labels (X Y : Finset ℕ) : (labels X Y).card = X.card + Y.card := by
  have hd : Disjoint (X.image (fun i => 2*i)) (Y.image (fun i => 2*i+1)) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, -, hx⟩ := mem_image.mp hz
    obtain ⟨y, -, hy⟩ := mem_image.mp hz'
    omega
  rw [labels, card_union_of_disjoint hd]
  apply congrArg₂ (· + ·)
  · exact card_image_iff.mpr (by intro a _ b _ hab; dsimp at hab; omega)
  · exact card_image_iff.mpr (by intro a _ b _ hab; dsimp at hab; omega)

theorem card_normal (x y : ℕ) : (normal x y).card = x+y := by
  rw [normal, card_labels, card_range, card_range]

theorem card_bumpX (x y : ℕ) : (bumpX x y).card = x+y := by
  rw [bumpX, card_labels, card_shifted, card_range]

theorem card_bumpY (x y : ℕ) : (bumpY x y).card = x+y := by
  rw [bumpY, card_labels, card_range, card_shifted]

private theorem peel_one {R C R₁ C₁ : Finset ℕ} {n i j : ℕ} {s₁ : ℤ}
    (hr : R.card = n+1) (hc : C.card = n+1) (he : ends R C (n+1) = {(i,j)})
    (er : R.erase i = R₁) (ec : C.erase j = C₁) (ph : phase R₁ i = s₁) :
    count R C (n+1) = s₁ * count R₁ C₁ n := by
  rw [peel hr hc, he, sum_singleton]
  simp only [er, ec, ph]

private theorem peel_two {R C R₁ C₁ R₂ C₂ : Finset ℕ} {n i j k l : ℕ} {s₁ s₂ : ℤ}
    (hr : R.card = n+1) (hc : C.card = n+1) (hne : i ≠ k)
    (he : ends R C (n+1) = {(i,j), (k,l)})
    (er : R.erase i = R₁) (ec : C.erase j = C₁) (ph : phase R₁ i = s₁)
    (fr : R.erase k = R₂) (fc : C.erase l = C₂) (qh : phase R₂ k = s₂) :
    count R C (n+1) = s₁ * count R₁ C₁ n + s₂ * count R₂ C₂ n := by
  rw [peel hr hc, he, sum_insert (by simp [hne]), sum_singleton]
  simp only [er, ec, ph, fr, fc, qh]

private theorem phase_of {R : Finset ℕ} {i : ℕ} {s : ℤ} (T : Finset ℕ)
    (ht : R.filter (i < ·) = T) (hs : (-1 : ℤ)^T.card = s) : phase R i = s := by
  rw [phase, ht, prod_const, hs]

private def even (p : ℕ) : TailRec.State :=
  ⟨count (normal p p) (normal p p) (2*p),
   count (bumpX (p-1) (p+1)) (normal (p-1) (p+1)) (2*p),
   count (normal (p-1) (p+1)) (bumpX (p-1) (p+1)) (2*p),
   count (bumpY (p-1) (p+1)) (normal (p-1) (p+1)) (2*p),
   count (normal (p-1) (p+1)) (bumpY (p-1) (p+1)) (2*p)⟩

private def odd (p : ℕ) : TailRec.State :=
  ⟨count (normal (p-1) (p+2)) (normal (p-1) (p+2)) (2*p+1),
   count (bumpX p (p+1)) (normal p (p+1)) (2*p+1),
   count (normal p (p+1)) (bumpX p (p+1)) (2*p+1),
   count (bumpY p (p+1)) (normal p (p+1)) (2*p+1),
   count (normal p (p+1)) (bumpY p (p+1)) (2*p+1)⟩

private theorem state_ext {x y : TailRec.State}
    (hE : x.E = y.E) (hA : x.A = y.A) (hB : x.B = y.B)
    (hC : x.C = y.C) (hD : x.D = y.D) : x = y := by
  cases x
  cases y
  simp_all

private theorem initial : even 1 = TailRec.state 1 := by
  rw [TailRec.state_one]
  apply state_ext <;> decide

private theorem oE_step (p : ℕ) (hp : 1 ≤ p) :
    (odd p).E = (-1) * (even p).C + 1 * (even p).D := by
  dsimp only [even, odd]
  refine peel_two (i := 2*p+1) (j := 2*p+3) (k := 2*p+3) (l := 2*p+1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_normal]; omega
  · rw [card_normal]; omega
  · omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_normal, mem_insert, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpY]; omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · refine phase_of {2*p+3} ?_ ?_
    · ext t; simp only [mem_filter, mem_bumpY, mem_singleton]; omega
    · rw [card_singleton]; decide
  · ext t; simp only [mem_erase, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpY]; omega
  · refine phase_of ∅ ?_ ?_
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [mem_filter, mem_normal] at ht
      omega
    · simp

private theorem oA_step (p : ℕ) (hp : 1 ≤ p) :
    (odd p).A = (-1) * (even p).B := by
  by_cases h : p = 1
  · subst p
    rw [initial, TailRec.state_one]
    dsimp only [odd]
    have he : ends (bumpX 1 (1+1)) (normal 1 (1+1)) (2*1+1) = ∅ := by decide
    rw [peel (R := bumpX 1 (1+1)) (C := normal 1 (1+1)) (n := 2*1)
      (by rw [card_bumpX]) (by rw [card_normal]), he, sum_empty]
    norm_num
  dsimp only [even, odd]
  refine peel_one (i := 2*p) (j := 2*p-4)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_bumpX]; omega
  · rw [card_normal]; omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_bumpX, mem_normal, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_bumpX, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpX]; omega
  · refine phase_of {2*p+1} ?_ ?_
    · ext t; simp only [mem_filter, mem_normal, mem_singleton]; omega
    · rw [card_singleton]; decide

private theorem oB_step (p : ℕ) (hp : 1 ≤ p) :
    (odd p).B = 1 * (even p).A := by
  by_cases h : p = 1
  · subst p
    rw [initial, TailRec.state_one]
    dsimp only [odd]
    have he : ends (normal 1 (1+1)) (bumpX 1 (1+1)) (2*1+1) = ∅ := by decide
    rw [peel (R := normal 1 (1+1)) (C := bumpX 1 (1+1)) (n := 2*1)
      (by rw [card_normal]) (by rw [card_bumpX]), he, sum_empty]
    norm_num
  dsimp only [even, odd]
  refine peel_one (i := 2*p-4) (j := 2*p)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_normal]; omega
  · rw [card_bumpX]; omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_normal, mem_bumpX, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpX]; omega
  · ext t; simp only [mem_erase, mem_bumpX, mem_normal]; omega
  · refine phase_of {2*p-3, 2*p-2, 2*p-1, 2*p+1} ?_ ?_
    · ext t; simp only [mem_filter, mem_bumpX, mem_insert, mem_singleton]; omega
    · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      decide

private theorem oC_step (p : ℕ) (hp : 1 ≤ p) :
    (odd p).C = 1 * (even p).C + 1 * (even p).E := by
  dsimp only [even, odd]
  refine peel_two (i := 2*p-2) (j := 2*p-2) (k := 2*p+3) (l := 2*p+1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_bumpY]; omega
  · rw [card_normal]; omega
  · omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_bumpY, mem_normal, mem_insert, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_bumpY]; omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · refine phase_of {2*p-1, 2*p+3} ?_ ?_
    · ext t; simp only [mem_filter, mem_bumpY, mem_insert, mem_singleton]; omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      decide
  · ext t; simp only [mem_erase, mem_bumpY, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · refine phase_of ∅ ?_ ?_
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [mem_filter, mem_normal] at ht
      omega
    · simp

private theorem oD_step (p : ℕ) (hp : 1 ≤ p) :
    (odd p).D = 1 * (even p).D + 1 * (even p).E := by
  dsimp only [even, odd]
  refine peel_two (i := 2*p-2) (j := 2*p-2) (k := 2*p+1) (l := 2*p+3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_normal]; omega
  · rw [card_bumpY]; omega
  · omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_normal, mem_bumpY, mem_insert, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_bumpY]; omega
  · refine phase_of {2*p-1, 2*p+1} ?_ ?_
    · ext t; simp only [mem_filter, mem_normal, mem_insert, mem_singleton]; omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      decide
  · ext t; simp only [mem_erase, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_bumpY, mem_normal]; omega
  · refine phase_of ∅ ?_ ?_
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [mem_filter, mem_normal] at ht
      omega
    · simp

private theorem eE_step (p : ℕ) (hp : 1 ≤ p) :
    (even (p+1)).E = (-1) * (odd p).A + (-1) * (odd p).B := by
  dsimp only [even, odd]
  rw [show 2*(p+1) = 2*p+1+1 by omega]
  refine peel_two (i := 2*p-2) (j := 2*p) (k := 2*p) (l := 2*p-2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_normal]; omega
  · rw [card_normal]; omega
  · omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_normal, mem_insert, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpX]; omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · refine phase_of {2*p-1, 2*p, 2*p+1} ?_ ?_
    · ext t; simp only [mem_filter, mem_bumpX, mem_insert, mem_singleton]; omega
    · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      decide
  · ext t; simp only [mem_erase, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpX]; omega
  · refine phase_of {2*p+1} ?_ ?_
    · ext t; simp only [mem_filter, mem_normal, mem_singleton]; omega
    · rw [card_singleton]; decide

private theorem eA_step (p : ℕ) (hp : 1 ≤ p) :
    (even (p+1)).A = 1 * (odd p).E + 1 * (odd p).A := by
  dsimp only [even, odd]
  rw [show 2*(p+1) = 2*p+1+1 by omega]
  refine peel_two (i := 2*p) (j := 2*p-2) (k := 2*p+3) (l := 2*p+3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_bumpX]; omega
  · rw [card_normal]; omega
  · omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_bumpX, mem_normal, mem_insert, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_bumpX, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · refine phase_of {2*p+1, 2*p+3} ?_ ?_
    · ext t; simp only [mem_filter, mem_normal, mem_insert, mem_singleton]; omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      decide
  · ext t; simp only [mem_erase, mem_bumpX]; omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · refine phase_of ∅ ?_ ?_
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [mem_filter, mem_bumpX] at ht
      omega
    · simp

private theorem eB_step (p : ℕ) (hp : 1 ≤ p) :
    (even (p+1)).B = (-1) * (odd p).E + 1 * (odd p).B := by
  dsimp only [even, odd]
  rw [show 2*(p+1) = 2*p+1+1 by omega]
  refine peel_two (i := 2*p-2) (j := 2*p) (k := 2*p+3) (l := 2*p+3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_normal]; omega
  · rw [card_bumpX]; omega
  · omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_normal, mem_bumpX, mem_insert, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_bumpX, mem_normal]; omega
  · refine phase_of {2*p-1, 2*p+1, 2*p+3} ?_ ?_
    · ext t; simp only [mem_filter, mem_normal, mem_insert, mem_singleton]; omega
    · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      decide
  · ext t; simp only [mem_erase, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_bumpX]; omega
  · refine phase_of ∅ ?_ ?_
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [mem_filter, mem_normal] at ht
      omega
    · simp

private theorem eC_step (p : ℕ) (hp : 1 ≤ p) :
    (even (p+1)).C = 1 * (odd p).D := by
  dsimp only [even, odd]
  rw [show 2*(p+1) = 2*p+1+1 by omega]
  refine peel_one (i := 2*p+5) (j := 2*p+1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_bumpY]; omega
  · rw [card_normal]; omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_bumpY, mem_normal, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_bumpY, mem_normal]; omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpY]; omega
  · refine phase_of ∅ ?_ ?_
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [mem_filter, mem_normal] at ht
      omega
    · simp

private theorem eD_step (p : ℕ) (hp : 1 ≤ p) :
    (even (p+1)).D = (-1) * (odd p).C := by
  dsimp only [even, odd]
  rw [show 2*(p+1) = 2*p+1+1 by omega]
  refine peel_one (i := 2*p+1) (j := 2*p+5)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_normal]; omega
  · rw [card_bumpY]; omega
  · ext ⟨i,j⟩
    simp only [mem_ends, pow, mem_normal, mem_bumpY, mem_singleton, Prod.mk.injEq]
    split <;> omega
  · ext t; simp only [mem_erase, mem_normal, mem_bumpY]; omega
  · ext t; simp only [mem_erase, mem_bumpY, mem_normal]; omega
  · refine phase_of {2*p+3} ?_ ?_
    · ext t; simp only [mem_filter, mem_bumpY, mem_singleton]; omega
    · rw [card_singleton]; decide

private theorem first_transition (p : ℕ) (hp : 1 ≤ p) :
    odd p = TailRec.evenToOdd (even p) := by
  apply state_ext <;>
    simp only [TailRec.evenToOdd, oE_step p hp, oA_step p hp, oB_step p hp,
      oC_step p hp, oD_step p hp, neg_one_mul, one_mul] <;> ring

private theorem second_transition (p : ℕ) (hp : 1 ≤ p) :
    even (p+1) = TailRec.oddToEven (odd p) := by
  apply state_ext <;>
    simp only [TailRec.oddToEven, eE_step p hp, eA_step p hp, eB_step p hp,
      eC_step p hp, eD_step p hp, neg_one_mul, one_mul, sub_eq_add_neg]

private theorem eval_even (p : ℕ) (hp : 1 ≤ p) : even p = TailRec.state p := by
  induction p, hp using Nat.le_induction with
  | base => exact initial
  | succ p hp ih =>
    rw [second_transition p hp, first_transition p hp, ih, TailRec.state_succ]

theorem A_eq_of_pos (a : ℕ) (ha : 1 ≤ a) :
    (∑ M ∈ matchings (bumpX (a-1) (a+1)) (normal (a-1) (a+1)) (2*a), sg M) =
      (TailRec.state a).A :=
  congrArg TailRec.State.A (eval_even a ha)

theorem A_eq (a : ℕ) (ha : 5 ≤ a) :
    (∑ M ∈ matchings (bumpX (a-1) (a+1)) (normal (a-1) (a+1)) (2*a), sg M) =
      (TailRec.state a).A :=
  A_eq_of_pos a (by omega)

end TailCounts

/- The signed count in the second determinant test.
   Developed by Codex for Valdemar1703. -/

namespace TailBridge

open Finset Equiv

def row (a b : ℕ) : ℕ :=
  if b%2 = 0 then (if b/2 = a-1 then 0 else b+3) else (if b = 1 then 1 else b-1)

def column (s b : ℕ) : ℕ := if b%2 = 0 then s+1+b/2 else b/2

variable {a k : ℕ}

private def factor (σ : Perm (Fin k)) (i j : Fin k) : ℤ :=
  if i < j then (if σ i < σ j then 1 else -1) else 1

private theorem product_sign (σ : Perm (Fin k)) :
    (Perm.sign σ : ℤ) = ∏ i, ∏ j, factor σ i j := by
  rw [Perm.sign_eq_prod_prod_Ioi, Units.coe_prod]
  refine prod_congr rfl ?_
  intro i _
  have hi : Ioi i = univ.filter (i < ·) := by ext j; simp
  rw [hi, Units.coe_prod, prod_filter]
  refine prod_congr rfl ?_
  intro j _
  by_cases h : i < j
  · by_cases h' : σ i < σ j <;> simp [h, h', factor]
  · simp [factor, h]

private theorem restricted_sign (σ : Perm (Fin k)) (n : ℕ) (U : Finset (Fin k))
    (hf : ∀ i : Fin k, i.val = 0 ∨ n < i.val → σ i = i)
    (hu : ∀ i : Fin k, i ∉ U → i.val = 0 ∨ n < i.val) :
    (Perm.sign σ : ℤ) = ∏ i ∈ U, ∏ j ∈ U, factor σ i j := by
  have bounds (t : Fin k) :
      (σ t).val = t.val ∨ (0 < t.val ∧ t.val ≤ n ∧ 0 < (σ t).val ∧ (σ t).val ≤ n) := by
    by_cases h : σ t = t
    · exact .inl (congrArg Fin.val h)
    have ho := mt (hf t) h
    have hi := mt (hf (σ t)) (fun e => h (σ.injective e))
    omega
  have hfac (i j : Fin k) (h : i ∉ U ∨ j ∉ U) : factor σ i j = 1 := by
    unfold factor
    by_cases hij : i < j
    · have hlt : σ i < σ j := by
        have bi := bounds i
        have bj := bounds j
        rcases h with hi | hj
        · have ho := hu i hi
          omega
        · have ho := hu j hj
          omega
      rw [if_pos hij, if_pos hlt]
    · rw [if_neg hij]
  calc
    (Perm.sign σ : ℤ) = ∏ i, ∏ j, factor σ i j := product_sign σ
    _ = ∏ i ∈ U, ∏ j, factor σ i j :=
      (prod_subset (subset_univ U) (fun i _ hi =>
        prod_eq_one (fun j _ => hfac i j (.inl hi)))).symm
    _ = _ := by
      refine prod_congr rfl ?_
      intro i _
      exact (prod_subset (subset_univ U) (fun j _ hj => hfac i j (.inr hj))).symm

/-- Compress the unmarked alternating row labels to the interval from 1 to 2a. -/
private def rank (a b : ℕ) : ℕ :=
  if b < 2*a-4 then b+1 else if b < 2*a then b else 2*a

private theorem rank_lt {b c : ℕ} (hb : b ∈ TailCounts.bumpX (a-1) (a+1))
    (hc : c ∈ TailCounts.bumpX (a-1) (a+1)) :
    rank a b < rank a c ↔ b < c := by
  rw [TailCounts.mem_bumpX] at hb hc
  unfold rank
  split_ifs <;> omega

/-- Its square sends the compressed indices to the corrected row positions,
    sending 0 to the marked row. The square has positive sign automatically. -/
private def root (a i : ℕ) : ℕ :=
  if i = 0 then 2*a-2
  else if i ≤ 2*a-4 then (if i%2 = 0 then 2*a-1-i else 2*a-3-i)
  else if i = 2*a-3 then 1
  else if i = 2*a-2 then 2*a-1
  else if i = 2*a-1 then 0 else i

private theorem root_recover (ha : 5 ≤ a) (i : ℕ) :
    (root a i = 0 → i = 2*a-1) ∧
    (root a i = 1 → i = 2*a-3) ∧
    (root a i = 2*a-2 → i = 0) ∧
    (root a i = 2*a-1 → i = 2*a-2) ∧
    (2*a ≤ root a i → i = root a i) ∧
    (2 ≤ root a i → root a i ≤ 2*a-3 → i + root a i = 2*a-3 + 2*(root a i%2)) := by
  unfold root
  split
  · omega
  · split
    · split <;> omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

private theorem root_inj (ha : 5 ≤ a) : ∀ {i j : ℕ}, root a i = root a j → i = j := by
  intro i j h
  have x := root_recover ha i
  have y := root_recover ha j
  rw [← h] at y
  obtain ⟨xz, xo, xb, xc, xt, xm⟩ := x
  obtain ⟨yz, yo, yb, yc, yt, ym⟩ := y
  by_cases z : root a i = 0
  · exact (xz z).trans (yz z).symm
  by_cases o : root a i = 1
  · exact (xo o).trans (yo o).symm
  by_cases b : root a i = 2*a-2
  · exact (xb b).trans (yb b).symm
  by_cases c : root a i = 2*a-1
  · exact (xc c).trans (yc c).symm
  by_cases t : 2*a ≤ root a i
  · exact (xt t).trans (yt t).symm
  have lo : 2 ≤ root a i := by omega
  have up : root a i ≤ 2*a-3 := by omega
  exact Nat.add_right_cancel ((xm lo up).trans (ym lo up).symm)

private theorem root_bound (ha : 5 ≤ a) (hk : 2*a < k) {i : ℕ} (hi : i < k) :
    root a i < k := by
  have h := (root_recover ha i).2.2.2.2.1
  omega

private theorem root_0 (a : ℕ) : root a 0 = 2*a-2 := by rw [root, if_pos rfl]

private theorem root_1 (ha : 5 ≤ a) : root a (2*a-1) = 0 := by
  rw [root, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]

private theorem root_2 (ha : 5 ≤ a) : root a (2*a-2) = 2*a-1 := by
  rw [root, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem root_3 (ha : 5 ≤ a) : root a (2*a-3) = 1 := by
  rw [root, if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem root_tail (ha : 5 ≤ a) {i : ℕ} (hi : 2*a ≤ i) : root a i = i := by
  rw [root, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

private theorem root_even {i : ℕ} (hi : 0 < i) (ht : i ≤ 2*a-4) (he : i%2 = 0) :
    root a i = 2*a-1-i := by
  rw [root, if_neg (by omega), if_pos ht, if_pos he]

private theorem root_odd {i : ℕ} (_hi : 0 < i) (ht : i ≤ 2*a-4) (ho : i%2 = 1) :
    root a i = 2*a-3-i := by
  rw [root, if_neg (by omega), if_pos ht, if_neg (by omega)]

private noncomputable def spin (ha : 5 ≤ a) (hk : 2*a < k) : Perm (Fin k) :=
  Equiv.ofBijective (fun i => ⟨root a i.val, root_bound ha hk i.isLt⟩)
    (Finite.injective_iff_bijective.mp <| by
       intro i j h
       exact Fin.ext (root_inj ha (congrArg Fin.val h)))

private theorem spin_val (ha : 5 ≤ a) (hk : 2*a < k) (i : Fin k) :
    (spin ha hk i).val = root a i.val := rfl

private theorem root_row (ha : 5 ≤ a) {b : ℕ} (hb : b ∈ TailCounts.bumpX (a-1) (a+1)) :
    root a (root a (rank a b)) = row a b := by
  rw [TailCounts.mem_bumpX] at hb
  rcases hb with ⟨he, -, hb⟩ | ⟨ho, hb⟩
  · rw [row, if_pos he]
    rcases hb with hb | hb
    · rw [if_neg (by omega), rank, if_pos (by omega),
        root_odd (i := b+1) (by omega) (by omega) (by omega),
        root_even (by omega) (by omega) (by omega)]
      omega
    · rw [if_pos hb, rank, if_neg (by omega), if_pos (by omega),
        show b = 2*a-2 by omega, root_2 ha, root_1 ha]
  · rw [row, if_neg (by omega)]
    by_cases h : b = 1
    · rw [if_pos h, rank, if_pos (by omega), root_even (i := b+1) (by omega) (by omega) (by omega),
        show 2*a-1-(b+1) = 2*a-3 by omega, root_3 ha]
    rw [if_neg h]
    by_cases h' : b < 2*a-4
    · rw [rank, if_pos h', root_even (i := b+1) (by omega) (by omega) (by omega),
        root_odd (by omega) (by omega) (by omega)]
      omega
    rw [rank, if_neg h']
    rcases (show b = 2*a-3 ∨ b = 2*a-1 ∨ b = 2*a+1 by omega) with hb' | hb' | hb'
    · rw [if_pos (by omega), hb', root_3 ha, root_odd (by omega) (by omega) (by omega)]
    · rw [if_pos (by omega), hb', root_1 ha, root_0]
      omega
    · rw [if_neg (by omega), root_tail ha (i := 2*a) (by omega), root_tail ha (by omega)]
      omega

private def place (hk : 2*a < k) (x : ℕ × ℕ) : Fin k :=
  ⟨rank a x.1, by unfold rank; split_ifs <;> omega⟩

private theorem place_val (hk : 2*a < k) (x : ℕ × ℕ) :
    (place hk x).val = rank a x.1 := rfl

theorem sign_eq (ha : 5 ≤ a) (hk : 2*a < k) {M : Finset (ℕ × ℕ)}
    (hm : M ∈ TailCounts.matchings (TailCounts.bumpX (a-1) (a+1))
      (TailCounts.normal (a-1) (a+1)) (2*a))
    (ν : Perm (Fin k))
    (hmark : ∀ i : Fin k, i.val = 2*a-1 → (ν i).val = 0)
    (htail : ∀ i : Fin k, 2*a < i.val → ν i = i)
    (hp : ∀ x ∈ M, ∀ i : Fin k, i.val = row a x.1 → (ν i).val = TailCounts.pow x) :
    TailDet.sg ν = (TailCounts.sg M : ℂ) := by
  let μ := spin ha hk
  let σ := (μ.trans μ).trans ν
  obtain ⟨hmcard, hrows, -, hpows, -⟩ := TailCounts.mem_matchings.mp hm
  have lab (x : ℕ × ℕ) (hx : x ∈ M) : x.1 ∈ TailCounts.bumpX (a-1) (a+1) := by
    rw [← hrows]
    exact mem_image_of_mem _ hx
  have at_edge (x : ℕ × ℕ) (hx : x ∈ M) : (σ (place hk x)).val = TailCounts.pow x := by
    apply hp x hx
    simp only [Equiv.trans_apply, μ, spin_val, place_val, root_row ha (lab x hx)]
  have fixed (i : Fin k) (hi : i.val = 0 ∨ 2*a < i.val) : σ i = i := by
    rcases hi with hi | hi
    · apply Fin.ext
      rw [hi]
      apply hmark
      simp only [Equiv.trans_apply, μ, spin_val, hi, root_0, root_2 ha]
    · have hμ : μ i = i := by
        apply Fin.ext
        rw [show μ = spin ha hk by rfl, spin_val]
        exact root_tail ha (le_of_lt hi)
      simp only [σ, Equiv.trans_apply, hμ, htail i hi]
  have outside (i : Fin k) (hi : i ∉ M.image (place hk)) : i.val = 0 ∨ 2*a < i.val := by
    by_contra hn
    have hni : ¬ ((σ i).val = 0 ∨ 2*a < (σ i).val) := by
      intro ho
      have he : σ i = i := σ.injective (fixed (σ i) ho)
      exact hn (by rwa [he] at ho)
    have hpw : (σ i).val ∈ M.image TailCounts.pow := by
      rw [hpows, mem_Icc]
      omega
    obtain ⟨x, hx, he⟩ := mem_image.mp hpw
    exact hi (mem_image.mpr ⟨x, hx, σ.injective (Fin.ext ((at_edge x hx).trans he))⟩)
  have ih : Set.InjOn TailCounts.pow ↑M := card_image_iff.mp (by
    rw [hpows, hmcard, Nat.card_Icc]
    omega)
  have ip : Set.InjOn (place hk) ↑M := by
    intro x hx y hy he
    apply ih hx hy
    rw [← at_edge x hx, ← at_edge y hy, he]
  have eq : (Perm.sign σ : ℤ) = TailCounts.sg M := by
    rw [restricted_sign σ (2*a) (M.image (place hk)) fixed outside, prod_image ip]
    unfold TailCounts.sg
    refine prod_congr rfl ?_
    intro x hx
    rw [prod_image ip, prod_filter]
    refine prod_congr rfl ?_
    intro y hy
    unfold factor
    simp only [Fin.lt_def, place_val, rank_lt (lab x hx) (lab y hy), at_edge x hx, at_edge y hy]
  have se : TailDet.sg σ = TailDet.sg ν := by
    rw [show σ = (μ.trans μ).trans ν by rfl, TailDet.sg_trans, TailDet.sg_trans,
      TailDet.sg_sq, mul_one]
  rw [← se, TailDet.sg, eq]

end TailBridge

/- Correspondence between corrected assignments and the finite signed count.
   Developed by Codex for Valdemar1703. -/

namespace TailBridge

open Finset Equiv

open TailDet

variable {a k s : ℕ}

private def core (a i : ℕ) : Prop := i ≤ 2*a ∧ i ≠ 2*a-1

private def small (a s j : ℕ) : Prop := j ≤ a ∨ (s < j ∧ j < s+a)

private def unrow (a i : ℕ) : ℕ :=
  if i = 0 then 2*a-2 else if i = 1 then 1 else if i%2 = 0 then i+1 else i-3

private def uncol (s j : ℕ) : ℕ := if j < s then 2*j+1 else 2*(j-s-1)

private theorem row_spec (ha : 5 ≤ a) {b : ℕ} (hb : b ∈ TailCounts.bumpX (a-1) (a+1)) :
    core a (row a b) ∧ unrow a (row a b) = b ∧
    ((row a b = 1 ∨ (row a b%2 = 0 ∧ row a b ≠ 0)) ↔ b%2 = 1) := by
  rw [TailCounts.mem_bumpX] at hb
  unfold core unrow row
  split_ifs <;> first | contradiction | omega | (simp_all; omega)

private theorem row_full (ha : 5 ≤ a) {i : ℕ} (hi : core a i) :
    unrow a i ∈ TailCounts.bumpX (a-1) (a+1) ∧ row a (unrow a i) = i := by
  rw [TailCounts.mem_bumpX]
  unfold core at hi
  unfold row unrow
  split_ifs <;> first | contradiction | omega

private theorem col_spec (hs : a+1 ≤ s) {b : ℕ} (hb : b ∈ TailCounts.normal (a-1) (a+1)) :
    small a s (column s b) ∧ uncol s (column s b) = b ∧ (column s b < s ↔ b%2 = 1) := by
  rw [TailCounts.mem_normal] at hb
  unfold small uncol column
  split_ifs <;> first | contradiction | omega

private theorem col_full (hs : a+1 ≤ s) {j : ℕ} (hj : small a s j) :
    uncol s j ∈ TailCounts.normal (a-1) (a+1) ∧ column s (uncol s j) = j ∧
    (uncol s j%2 = 1 ↔ j < s) := by
  rw [TailCounts.mem_normal]
  unfold small at hj
  unfold column uncol
  split_ifs <;> first | contradiction | omega

private def pt (hk : 2*a < k) (b : ℕ) : Fin k :=
  ⟨min (row a b) (2*a), lt_of_le_of_lt (min_le_right _ _) hk⟩

private theorem pt_val (ha : 5 ≤ a) (hk : 2*a < k) {b : ℕ}
    (hb : b ∈ TailCounts.bumpX (a-1) (a+1)) : (pt hk b).val = row a b :=
  min_eq_left (row_spec ha hb).1.1

private theorem pt_inj (ha : 5 ≤ a) (hk : 2*a < k) :
    Set.InjOn (pt hk) ↑(TailCounts.bumpX (a-1) (a+1)) := by
  intro b hb c hc he
  have hh := congrArg Fin.val he
  rw [pt_val ha hk hb, pt_val ha hk hc] at hh
  rw [← (row_spec ha hb).2.1, hh, (row_spec ha hc).2.1]

private theorem power_edge (hs : a+1 ≤ s) {u : Fin k → ℕ}
    (hu : ∀ b ∈ TailCounts.bumpX (a-1) (a+1), ∀ i : Fin k, i.val = row a b →
      u i = b/2 + if b%2 = 0 then 2 else 0)
    {σ : Perm (Fin k)} {z : ℕ × ℕ} {i : Fin k}
    (hr : z.1 ∈ TailCounts.bumpX (a-1) (a+1)) (hc : z.2 ∈ TailCounts.normal (a-1) (a+1))
    (hpar : z.1%2 = z.2%2) (hrow : i.val = row a z.1)
    (hcol : (σ i).val = column s z.2) : W s u σ i = TailCounts.pow z := by
  rw [W, hu z.1 hr i hrow, hcol]
  rw [TailCounts.mem_normal] at hc
  unfold TailDet.col column TailCounts.pow
  split_ifs <;> first | contradiction | omega

private structure Data (a k s : ℕ) where
  S : Finset (Perm (Fin k) × Perm (Fin k))
  ha : 5 ≤ a
  hk : 2*a < k
  hs : a+1 ≤ s
  hsk : s+a ≤ k
  Y : Finset (Fin k)
  hY : ∀ i : Fin k, i.val ≤ 2*a → (i ∈ Y ↔ i.val = 1 ∨ (i.val%2 = 0 ∧ i.val ≠ 0))
  ρ : Perm (Fin k)
  hρ : ρ ∈ assign Y s
  hR : ∀ i : Fin k, 2*a < i.val →
    (a < (ρ i).val ∧ ((ρ i).val < s ∨ s+a ≤ (ρ i).val))
  hρsmall : ∀ i : Fin k, i.val ≤ 2*a →
    (ρ i).val ≤ a ∨ (s ≤ (ρ i).val ∧ (ρ i).val < s+a)
  u : Fin k → ℕ
  hu : ∀ b ∈ TailCounts.bumpX (a-1) (a+1), ∀ i : Fin k, i.val = row a b →
    u i = b/2 + if b%2 = 0 then 2 else 0
  hS : ∀ σ ν, (σ,ν) ∈ S ↔ σ ∈ assign Y s ∧
    (∀ i : Fin k, i.val = 2*a-1 → (σ i).val = s ∧ (ν i).val = 0) ∧
    (∀ i : Fin k, 2*a < i.val → σ i = ρ i ∧ ν i = i) ∧
    ∀ i : Fin k, i.val ≤ 2*a → i.val ≠ 2*a-1 → (ν i).val = W s u σ i

private def Data.edge (d : Data a k s) (σ : Perm (Fin k)) (b : ℕ) : ℕ × ℕ :=
  (b, uncol s (σ (pt d.hk b)).val)

private def Data.extract (d : Data a k s) (σ : Perm (Fin k)) :=
  (TailCounts.bumpX (a-1) (a+1)).image (d.edge σ)

private theorem chosen (d : Data a k s) {σ ν : Perm (Fin k)} (hp : (σ,ν) ∈ d.S)
    {b : ℕ} (hb : b ∈ TailCounts.bumpX (a-1) (a+1)) :
    (d.edge σ b).2 ∈ TailCounts.normal (a-1) (a+1) ∧
    (σ (pt d.hk b)).val = column s (d.edge σ b).2 ∧
    b%2 = (d.edge σ b).2%2 ∧ (ν (pt d.hk b)).val = TailCounts.pow (d.edge σ b) ∧
    TailCounts.pow (d.edge σ b) ∈ Icc 1 (2*a) := by
  obtain ⟨hσ, hm, ht, hw⟩ := (d.hS σ ν).mp hp
  let i := pt d.hk b
  have hi : i.val = row a b := pt_val d.ha d.hk hb
  have hci : core a i.val := hi.symm ▸ (row_spec d.ha hb).1
  obtain ⟨hbound, hne⟩ := hci
  let mark : Fin k := ⟨2*a-1, by have := d.hk; omega⟩
  have hmark : mark.val = 2*a-1 := rfl
  have hσne : (σ i).val ≠ s :=
    fun e => hne ((congrArg Fin.val (σ.injective
      (Fin.ext (e.trans (hm mark hmark).1.symm)))).trans hmark)
  have hνne : (ν i).val ≠ 0 :=
    fun e => hne ((congrArg Fin.val (ν.injective
      (Fin.ext (e.trans (hm mark hmark).2.symm)))).trans hmark)
  have hνle : (ν i).val ≤ 2*a := by
    by_contra! h
    have e := ν.injective (ht (ν i) h).2
    exact h.not_ge (by rwa [e])
  have hσsmall : small a s (σ i).val := by
    let j := d.ρ.symm (σ i)
    have hρj : d.ρ j = σ i := d.ρ.apply_symm_apply _
    have hj : j.val ≤ 2*a := by
      by_contra! h
      have e := σ.injective ((ht j h).1.trans hρj)
      exact h.not_ge (by rwa [e])
    have hv := d.hρsmall j hj
    rw [hρj] at hv
    unfold small
    omega
  obtain ⟨hc, hcol, hpar⟩ := col_full d.hs hσsmall
  have hodd : b%2 = 1 ↔ (σ i).val < s := by
    rw [← TailDet.mem_assign.mp hσ i, d.hY i hbound, hi]
    exact (row_spec d.ha hb).2.2.symm
  have hp' : b%2 = uncol s (σ i).val % 2 := by omega
  have he : (ν i).val = TailCounts.pow (d.edge σ b) :=
    (hw i hbound hne).trans
      (power_edge (z := d.edge σ b) d.hs d.hu hb hc hp' hi hcol.symm)
  refine ⟨hc, hcol.symm, hp', he, ?_⟩
  rw [← he, mem_Icc]
  omega

private theorem extract_ok (d : Data a k s) {σ ν : Perm (Fin k)} (hp : (σ,ν) ∈ d.S) :
    d.extract σ ∈ TailCounts.matchings (TailCounts.bumpX (a-1) (a+1))
      (TailCounts.normal (a-1) (a+1)) (2*a) := by
  have ha := d.ha
  rw [TailCounts.mem_matchings, Data.extract, image_image, image_image, image_image]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hin : Set.InjOn (d.edge σ) ↑(TailCounts.bumpX (a-1) (a+1)) :=
      fun x _ y _ h => congrArg Prod.fst h
    rw [card_image_of_injOn hin, TailCounts.card_bumpX]
    omega
  · simp [Function.comp_def, Data.edge]
  · apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact (chosen d hp hx).1
    · have hcol : Set.InjOn (Prod.snd ∘ d.edge σ) ↑(TailCounts.bumpX (a-1) (a+1)) := by
        intro x hx y hy he
        change (d.edge σ x).2 = (d.edge σ y).2 at he
        apply pt_inj d.ha d.hk hx hy
        apply σ.injective
        apply Fin.ext
        rw [(chosen d hp hx).2.1, (chosen d hp hy).2.1, he]
      rw [card_image_of_injOn hcol, TailCounts.card_normal, TailCounts.card_bumpX]
  · apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact (chosen d hp hx).2.2.2.2
    · have hpow : Set.InjOn (TailCounts.pow ∘ d.edge σ) ↑(TailCounts.bumpX (a-1) (a+1)) := by
        intro x hx y hy he
        change TailCounts.pow (d.edge σ x) = TailCounts.pow (d.edge σ y) at he
        apply pt_inj d.ha d.hk hx hy
        apply ν.injective
        apply Fin.ext
        rw [(chosen d hp hx).2.2.2.1, (chosen d hp hy).2.2.2.1, he]
      rw [card_image_of_injOn hpow, TailCounts.card_bumpX, Nat.card_Icc]
      omega
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact (chosen d hp hb).2.2.1

private theorem edge_at (d : Data a k s) {σ ν : Perm (Fin k)} (hp : (σ,ν) ∈ d.S)
    {z : ℕ × ℕ} (hz : z ∈ d.extract σ) {i : Fin k} (hi : i.val = row a z.1) :
    (σ i).val = column s z.2 ∧ (ν i).val = TailCounts.pow z := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  have he : i = pt d.hk b := Fin.ext (hi.trans (pt_val d.ha d.hk hb).symm)
  rw [he]
  exact ⟨(chosen d hp hb).2.1, (chosen d hp hb).2.2.2.1⟩

private theorem extract_sign (d : Data a k s) {σ ν : Perm (Fin k)} (hp : (σ,ν) ∈ d.S) :
    TailDet.sg ν = (TailCounts.sg (d.extract σ) : ℂ) := by
  obtain ⟨-, hm, ht, -⟩ := (d.hS σ ν).mp hp
  exact sign_eq d.ha d.hk (extract_ok d hp) ν (fun i hi => (hm i hi).2)
    (fun i hi => (ht i hi).2) (fun _ hz _ hi => (edge_at d hp hz hi).2)

private theorem extract_inj (d : Data a k s) {σ ν σ' ν' : Perm (Fin k)}
    (hp : (σ,ν) ∈ d.S) (hq : (σ',ν') ∈ d.S) (he : d.extract σ = d.extract σ') :
    (σ,ν) = (σ',ν') := by
  obtain ⟨-, hm, ht, -⟩ := (d.hS σ ν).mp hp
  obtain ⟨-, hm', ht', -⟩ := (d.hS σ' ν').mp hq
  have hpt (i : Fin k) : σ i = σ' i ∧ ν i = ν' i := by
    by_cases h : 2*a < i.val
    · exact ⟨(ht i h).1.trans (ht' i h).1.symm, (ht i h).2.trans (ht' i h).2.symm⟩
    by_cases hj : i.val = 2*a-1
    · exact ⟨Fin.ext ((hm i hj).1.trans (hm' i hj).1.symm),
             Fin.ext ((hm i hj).2.trans (hm' i hj).2.symm)⟩
    obtain ⟨hb, hr⟩ := row_full d.ha (show core a i.val from ⟨le_of_not_gt h, hj⟩)
    have hz : d.edge σ (unrow a i.val) ∈ d.extract σ := mem_image_of_mem _ hb
    have hz' : d.edge σ (unrow a i.val) ∈ d.extract σ' := he ▸ hz
    obtain ⟨hx, hy⟩ := edge_at d hp hz (i := i) hr.symm
    obtain ⟨hx', hy'⟩ := edge_at d hq hz' (i := i) hr.symm
    exact ⟨Fin.ext (hx.trans hx'.symm), Fin.ext (hy.trans hy'.symm)⟩
  exact Prod.ext (Equiv.ext (fun i => (hpt i).1)) (Equiv.ext (fun i => (hpt i).2))

private theorem row_covered (ha : 5 ≤ a) {M : Finset (ℕ × ℕ)}
    (hm : M ∈ TailCounts.matchings (TailCounts.bumpX (a-1) (a+1))
      (TailCounts.normal (a-1) (a+1)) (2*a))
    (i : Fin k) (hi : core a i.val) : ∃ z ∈ M, i.val = row a z.1 := by
  obtain ⟨hb, hr⟩ := row_full ha hi
  rw [← (TailCounts.mem_matchings.mp hm).2.1] at hb
  obtain ⟨z, hz, he⟩ := mem_image.mp hb
  exact ⟨z, hz, by rw [he, hr]⟩

/-- Fill the unmarked positions by the values of an injection on the matching.
    The marked position and the tail have prescribed values disjoint from these. -/
private theorem complete (ha : 5 ≤ a) {M : Finset (ℕ × ℕ)}
    (hm : M ∈ TailCounts.matchings (TailCounts.bumpX (a-1) (a+1))
      (TailCounts.normal (a-1) (a+1)) (2*a))
    (ρ : Perm (Fin k)) (v : ℕ) (hv : v < k) (f : ℕ × ℕ → ℕ)
    (hb : ∀ z ∈ M, f z < k ∧ f z ≠ v) (hu : Set.InjOn f ↑M)
    (ht : ∀ i : Fin k, 2*a < i.val → (ρ i).val ≠ v ∧ ∀ z ∈ M, f z ≠ (ρ i).val) :
    ∃ τ : Perm (Fin k), (∀ i : Fin k, i.val = 2*a-1 → (τ i).val = v) ∧
      (∀ i : Fin k, 2*a < i.val → τ i = ρ i) ∧
      ∀ z ∈ M, ∀ i : Fin k, i.val = row a z.1 → (τ i).val = f z := by
  classical
  choose edge hedge hpos using (row_covered (k := k) ha hm)
  let F (i : Fin k) : Fin k :=
    if h : core a i.val then ⟨f (edge i h), (hb _ (hedge i h)).1⟩
    else if i.val = 2*a-1 then ⟨v,hv⟩ else ρ i
  have mark (i : Fin k) (hi : i.val = 2*a-1) : (F i).val = v := by
    have h : ¬ core a i.val := fun h => h.2 hi
    simp only [F, dif_neg h, if_pos hi]
  have tail (i : Fin k) (hi : 2*a < i.val) : F i = ρ i := by
    have h : ¬ core a i.val := fun h => hi.not_ge h.1
    have g : i.val ≠ 2*a-1 := by omega
    simp only [F, dif_neg h, if_neg g]
  have spec (z : ℕ × ℕ) (hz : z ∈ M) (i : Fin k) (hi : i.val = row a z.1) :
      (F i).val = f z := by
    obtain ⟨hcard, hrow, -, -, -⟩ := TailCounts.mem_matchings.mp hm
    have inj : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := card_image_iff.mp (by
      rw [hrow, TailCounts.card_bumpX, hcard]
      omega)
    have hlabel {x : ℕ × ℕ} (hx : x ∈ M) : x.1 ∈ TailCounts.bumpX (a-1) (a+1) := by
      rw [← hrow]
      exact mem_image_of_mem _ hx
    have h : core a i.val := hi.symm ▸ (row_spec ha (hlabel hz)).1
    have hit : edge i h = z := by
      apply inj (hedge i h) hz
      rw [← (row_spec ha (hlabel (hedge i h))).2.1, ← hpos i h, hi,
        (row_spec ha (hlabel hz)).2.1]
    simp only [F, dif_pos h]
    exact congrArg f hit
  have cases (i : Fin k) :
      (i.val = 2*a-1 ∧ (F i).val = v) ∨ (2*a < i.val ∧ F i = ρ i) ∨
      ∃ z ∈ M, i.val = row a z.1 ∧ (F i).val = f z := by
    by_cases h : i.val = 2*a-1
    · exact .inl ⟨h, mark i h⟩
    by_cases t : 2*a < i.val
    · exact .inr (.inl ⟨t, tail i t⟩)
    have g : core a i.val := ⟨le_of_not_gt t, h⟩
    exact .inr (.inr ⟨edge i g, hedge i g, hpos i g, spec _ (hedge i g) i (hpos i g)⟩)
  have hinj : Function.Injective F := by
    intro i j h
    have e := congrArg Fin.val h
    rcases cases i with ⟨im, iv⟩ | ⟨it, ir⟩ | ⟨x, hx, ix, fx⟩ <;>
      rcases cases j with ⟨jm, jv⟩ | ⟨jt, jr⟩ | ⟨y, hy, jy, fy⟩
    · exact Fin.ext (im.trans jm.symm)
    · exact False.elim ((ht j jt).1 (by rw [← jr, ← e, iv]))
    · exact False.elim ((hb y hy).2 (by rw [← fy, ← e, iv]))
    · exact False.elim ((ht i it).1 (by rw [← ir, e, jv]))
    · exact ρ.injective (ir.symm.trans (h.trans jr))
    · exact False.elim ((ht i it).2 y hy (by rw [← fy, ← e, ir]))
    · exact False.elim ((hb x hx).2 (by rw [← fx, e, jv]))
    · exact False.elim ((ht j jt).2 x hx (by rw [← fx, e, jr]))
    · have hxy := hu hx hy (fx.symm.trans (e.trans fy))
      exact Fin.ext (by rw [ix, hxy, jy])
  exact ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hinj), mark, tail, spec⟩

private theorem extract_surj (d : Data a k s) {M : Finset (ℕ × ℕ)}
    (hm : M ∈ TailCounts.matchings (TailCounts.bumpX (a-1) (a+1))
      (TailCounts.normal (a-1) (a+1)) (2*a)) :
    ∃ σ ν : Perm (Fin k), (σ,ν) ∈ d.S ∧ d.extract σ = M := by
  obtain ⟨hcard, hrow, hcol, hpow, hpar⟩ := TailCounts.mem_matchings.mp hm
  have ha := d.ha
  have hs := d.hs
  have hk := d.hk
  have hsk := d.hsk
  have hr {z : ℕ × ℕ} (hz : z ∈ M) : z.1 ∈ TailCounts.bumpX (a-1) (a+1) := by
    rw [← hrow]
    exact mem_image_of_mem _ hz
  have hc {z : ℕ × ℕ} (hz : z ∈ M) : z.2 ∈ TailCounts.normal (a-1) (a+1) := by
    rw [← hcol]
    exact mem_image_of_mem _ hz
  have hp {z : ℕ × ℕ} (hz : z ∈ M) : 1 ≤ TailCounts.pow z ∧ TailCounts.pow z ≤ 2*a := by
    rw [← mem_Icc, ← hpow]
    exact mem_image_of_mem _ hz
  have hsml {z : ℕ × ℕ} (hz : z ∈ M) : small a s (column s z.2) :=
    (col_spec hs (hc hz)).1
  have hi : Set.InjOn (fun z : ℕ × ℕ => column s z.2) ↑M := by
    have hu : Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) := card_image_iff.mp (by
      rw [hcol, TailCounts.card_normal, hcard]
      omega)
    intro x hx y hy he
    change column s x.2 = column s y.2 at he
    apply hu hx hy
    rw [← (col_spec hs (hc hx)).2.1, he, (col_spec hs (hc hy)).2.1]
  have hw : Set.InjOn TailCounts.pow ↑M := card_image_iff.mp (by
    rw [hpow, Nat.card_Icc, hcard]
    omega)
  obtain ⟨σ, σmark, σtail, σedge⟩ :=
    complete ha hm d.ρ s (by omega) (fun z => column s z.2)
      (by
        intro z hz
        have h := hsml hz
        unfold small at h
        omega) hi
      (by
        intro i hit
        have ht := d.hR i hit
        refine ⟨by omega, ?_⟩
        intro z hz
        have h := hsml hz
        unfold small at h
        omega)
  obtain ⟨ν, νmark, νtail, νedge⟩ :=
    complete ha hm (Equiv.refl (Fin k)) 0 (by omega) TailCounts.pow
      (by intro z hz; have := hp hz; omega) hw
      (by
        intro i hit
        change i.val ≠ 0 ∧ ∀ z ∈ M, TailCounts.pow z ≠ i.val
        exact ⟨by omega, fun z hz => by have := hp hz; omega⟩)
  have hσ : σ ∈ assign d.Y s := by
    apply mem_assign.mpr
    intro i
    by_cases hit : 2*a < i.val
    · rw [σtail i hit]
      exact mem_assign.mp d.hρ i
    have hle := le_of_not_gt hit
    rw [d.hY i hle]
    by_cases hj : i.val = 2*a-1
    · rw [σmark i hj]
      omega
    obtain ⟨z, hz, he⟩ := row_covered ha hm i ⟨hle, hj⟩
    rw [σedge z hz i he, he, (row_spec ha (hr hz)).2.2, (col_spec hs (hc hz)).2.2,
        hpar z hz]
  have hpair : (σ,ν) ∈ d.S := by
    apply (d.hS σ ν).mpr
    refine ⟨hσ, fun i h => ⟨σmark i h, νmark i h⟩, fun i h => ⟨σtail i h, νtail i h⟩, ?_⟩
    intro i hle hj
    obtain ⟨z, hz, he⟩ := row_covered ha hm i ⟨hle, hj⟩
    rw [νedge z hz i he]
    exact (power_edge hs d.hu (hr hz) (hc hz) (hpar z hz) he (σedge z hz i he)).symm
  refine ⟨σ, ν, hpair, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro z hz
    refine mem_image.mpr ⟨z.1, hr hz, Prod.ext rfl ?_⟩
    change uncol s (σ (pt d.hk z.1)).val = z.2
    rw [σedge z hz _ (pt_val ha hk (hr hz)), (col_spec hs (hc hz)).2.1]
  · rw [(TailCounts.mem_matchings.mp (extract_ok d hpair)).1, hcard]

/-- The signed weight of the corrected assignments with the whole tail aligned
    and zero missing in the second test. -/
theorem weight (S : Finset (Perm (Fin k) × Perm (Fin k)))
    (ha : 5 ≤ a) (hk : 2*a < k) (hs : a+1 ≤ s) (hsk : s+a ≤ k)
    (Y : Finset (Fin k))
    (hY : ∀ i : Fin k, i.val ≤ 2*a → (i ∈ Y ↔ i.val = 1 ∨ (i.val%2 = 0 ∧ i.val ≠ 0)))
    (ρ : Perm (Fin k)) (hρ : ρ ∈ assign Y s)
    (hR : ∀ i : Fin k, 2*a < i.val → (a < (ρ i).val ∧ ((ρ i).val < s ∨ s+a ≤ (ρ i).val)))
    (hρsmall : ∀ i : Fin k, i.val ≤ 2*a →
      (ρ i).val ≤ a ∨ (s ≤ (ρ i).val ∧ (ρ i).val < s+a))
    (u : Fin k → ℕ)
    (hu : ∀ b ∈ TailCounts.bumpX (a-1) (a+1), ∀ i : Fin k, i.val = row a b →
      u i = b/2 + if b%2 = 0 then 2 else 0)
    (hS : ∀ σ ν, (σ,ν) ∈ S ↔ σ ∈ assign Y s ∧
      (∀ i : Fin k, i.val = 2*a-1 → (σ i).val = s ∧ (ν i).val = 0) ∧
      (∀ i : Fin k, 2*a < i.val → σ i = ρ i ∧ ν i = i) ∧
      ∀ i : Fin k, i.val ≤ 2*a → i.val ≠ 2*a-1 → (ν i).val = W s u σ i) :
    (∑ p ∈ S, TailDet.sg p.2) = ((TailRec.state a).A : ℂ) := by
  let d : Data a k s := ⟨S,ha,hk,hs,hsk,Y,hY,ρ,hρ,hR,hρsmall,u,hu,hS⟩
  rw [← TailCounts.A_eq a ha, Int.cast_sum]
  refine sum_bij (fun p _ => d.extract p.1) ?_ ?_ ?_ ?_
  · rintro ⟨σ,ν⟩ hp
    exact extract_ok d (σ := σ) (ν := ν) hp
  · rintro ⟨σ,ν⟩ hp ⟨σ',ν'⟩ hq he
    exact extract_inj d hp hq he
  · intro M hm
    obtain ⟨σ, ν, hp, he⟩ := extract_surj d hm
    exact ⟨(σ,ν), hp, he⟩
  · rintro ⟨σ,ν⟩ hp
    exact extract_sign d hp

end TailBridge

/-!
# Closing the gap between the two endpoints

By @Valdemar1703. The two marking identities share a signed coefficient.
The recurrence excludes a zero determinant for every value of that integer.
-/

namespace TailDense

open Finset TailCoord TailDet TailRows TailTerms TailTransfer
open scoped Classical

def XData : Prop :=
  ∀ (a L k : ℕ), 5 ≤ a → 0 < L → k=2*a+1+L →
    Total a L (s a L 0) (u (k:=k) a L 0) ∧
    Total a L (s a L 1) (u (k:=k) a L 1) ∧
    weight (Y (k:=k) a L 0) (s a L 0) (u a L 0) (s a L 0) 0 L = 1 ∧
    weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1) 0 L = (TailRec.state a).A ∧
    weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1) 1 L = -1 ∧
    signed L (weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1) 1) =
      -((min L 2 : ℕ) : ℤ)

variable {a L k t z : ℕ} {A B : Fin k → ℂ}

private theorem eliminate (ha : 5 ≤ a) (hL : 0 < L)
    (T : ℤ) (U V : ℂ) (h₀ : (T : ℂ) * V = U)
    (h₁ : (T : ℂ) * V = (((TailRec.state a).A + -1 : ℤ) : ℂ) * U +
      ((-((min L 2 : ℕ) : ℤ) : ℤ) : ℂ) * V) : V = 0 := by
  have hd : ((min L 2 : ℕ) : ℤ) - (1 + TailRec.R a) * (-T) ≠ 0 := by
    rcases (show L=1 ∨ 2 ≤ L by omega) with h | h
    · simpa [h] using TailRec.det_one_ne a ha (-T)
    · simpa [min_eq_right h] using TailRec.det_two_ne a ha (-T)
  have hc : (((((min L 2 : ℕ) : ℤ) - (1 + TailRec.R a) * (-T) : ℤ) : ℂ)) ≠ 0 :=
    Int.cast_ne_zero.mpr hd
  refine (mul_eq_zero.mp ?_).resolve_left hc
  rw [← h₀] at h₁
  unfold TailRec.R
  push_cast at h₁ ⊢
  linear_combination h₁

private theorem advance (x : XData) (no : fails A B) (ia : Function.Injective A)
    (ib : Function.Injective B) (nb : ∀ i, B i ≠ 0) (c1 : c B 1 ≠ 0)
    (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L)
    (hc : ∀ s, k ≤ 2*s+2 → 2*s ≤ k+2 → c A s = 0)
    (ht : ∀ s, k ≤ 2*s+2 → 2*s ≤ k+2 → C A (s-1) (t+s-1) ≠ 0)
    (htz : t=a+1+z+L)
    (hz : ∀ i, z < i → i < z+L+1 → H B i = 0) : H B (z+L+1) = 0 := by
  let U := c B 0 * c B (k-L) * H B z
  let V := c B 1 * H B (z+L+1)
  let T (e : ℕ) :=
    signed L (weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e - 1) 1)
  have row (e : ℕ) (he : e ≤ 1) (total : Total a L (s a L e) (u (k:=k) a L e)) :
      (T e : ℂ) * V =
      (((weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e) 0 L +
        weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e) 1 L : ℤ) : ℂ) * U +
      (signed L (weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e) 1) : ℂ) * V) := by
    obtain ⟨hl,hu⟩ := balanced ha hL he hk
    have H := TailRank.marking no ia nb (card_Y ha hL he hk) (by omega) (by omega)
      (hc _ hl hu) (ht _ hl hu) (u a L e)
    have F := shape ha hL he hk
    rw [summed F total ib (by omega : s a L e - 1 < k) htz hz,
      summed F total ib (by omega : s a L e < k) htz hz,
      y_zero ha hL he hk (by decide : 0 ≤ 1), y_zero ha hL he hk (le_refl 1),
      add_zero,Int.cast_zero,zero_mul,zero_add] at H
    exact mul_right_cancel₀ (D_base ib) H
  have ye : T 0 = T 1 := by
    unfold T signed
    apply sum_congr rfl
    intro l hl
    have := mem_range.mp hl
    rw [transfer ha hL hk (by omega : l ≤ L)]
  have xe : signed L (weight (Y (k:=k) a L 0) (s a L 0) (u a L 0) (s a L 0) 1) = 0 := by
    unfold signed
    apply sum_eq_zero
    intro l hl
    have := mem_range.mp hl
    simp [no_x ha hL hk (by omega : l ≤ L)]
  obtain ⟨t₀,t₁,b₀,b₁,b₂,b₃⟩ := x a L k ha hL hk
  have h₀ := row 0 (by decide) t₀
  have h₁ := row 1 (le_refl 1) t₁
  rw [ye,b₀,no_x ha hL hk le_rfl,xe,add_zero,Int.cast_one,one_mul,
    Int.cast_zero,zero_mul,add_zero] at h₀
  rw [b₁,b₂,b₃] at h₁
  exact (mul_eq_zero.mp (eliminate ha hL (T 1) U V h₀ h₁)).resolve_left c1

theorem matching_of_X (x : XData) {k N : ℕ} (hk : k < N) (hs : N + 10 ≤ 2*k)
    {A B : Fin k → ℂ} (ia : Function.Injective A) (ib : Function.Injective B)
    (ra : ∀ i, A i ^ N = 1) (rb : ∀ i, B i ^ N = 1) (nonzero : ∑ i, B i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i)) := by
  by_contra no
  let m := N-k
  let q := k/2
  let eps := k%2
  have hk' : 10 ≤ k := by omega
  have he : eps ≤ 1 := by unfold eps; omega
  have hkq : k=2*q+eps := by unfold q eps; omega
  have hNm : N=k+m := by unfold m; omega
  have hN : 0 < N := by omega
  have nb (i : Fin k) : B i ≠ 0 := by
    intro h
    have := rb i
    rw [h,zero_pow hN.ne'] at this
    exact zero_ne_one this
  have cs : c B (k-1) ≠ 0 := by rw [c_last ib (by omega)]; exact neg_ne_zero.mpr nonzero
  have c1 : c B 1 ≠ 0 := by
    intro h
    apply cs
    rw [c_reverse ib hN rb (by omega),h,map_zero,mul_zero]
  have hc := central_zeros no ia ib hk' hN ra rb cs
  obtain ⟨t,v,ht,hv,hmv,hf⟩ := frequency ia hk' hkq he hNm (by omega) ra hc
  obtain ⟨h₁,h₂⟩ := hf q (by omega) (by omega)
  obtain ⟨h0,h1⟩ := initial no ia ib hk' hkq he hNm rb cs ht hmv
    (hc q (by omega) (by omega)) h₁ h₂
  apply no_gap ib hk' hkq he hNm (by omega) rb (u:=v) (by omega) (by omega) h0 h1
  intro r hr d hd hdr hdm hqd hz
  obtain ⟨w,hw,hwf⟩ : ∃ w, w=q+eps+r ∧ ∀ s, k ≤ 2*s+2 → 2*s ≤ k+2 →
      C A (s-1) (w+s-1) ≠ 0 := by
    rcases hr with h | h
    · exact ⟨t,by omega,fun s hl hu => (hf s hl hu).1⟩
    · exact ⟨N-t,by omega,fun s hl hu => (hf s hl hu).2⟩
  let L := 2*d+eps-1
  have hL : 0 < L := by unfold L; omega
  have heq : r-d+L+1=r+d+eps := by unfold L; omega
  rw [← heq]
  exact advance (z:=r-d) x no ia ib nb c1 hqd hL (by omega) hc hwf (by omega) (by rw [heq]; exact hz)

end TailDense

/-
Three reference assignments determine all nonempty X-mark cases except
for the initial signed count.  Test numbers are e=0,1. The parameter f
is how far the exceptional missing power advances into the tail.
-/

namespace TailX

open TailRows TailTerms TailDet Equiv Finset
open scoped Classical

variable {a L e f k : ℕ}

def shift (a e f x : ℕ) :=
  if x+e=a+f then 0 else if x+e<a+f then x+1 else x

theorem shift_inj (a e f : ℕ) (h : e ≤ a+f) :
    Function.Injective (shift a e f) := by
  intro x y g
  unfold shift at g
  split_ifs at g <;> omega

theorem shift_zero (a e f x : ℕ) (h : e ≤ a+f) :
    shift a e f x = 0 ↔ x+e=a+f := by
  unfold shift
  by_cases hx : x+e=a+f
  · simp [hx]
  rw [if_neg hx]
  split_ifs <;> simp [hx]
  omega

def raw (a L e f : ℕ) (r : Fin k) :=
  if r ∈ Y a L e then index a L e r else s a L e + shift a e f (index a L e r)

variable (ha : 5 ≤ a) (hL : 0 < L) (he : e ≤ 1) (hk : k=2*a+1+L)
    (hf : f ≤ e) (hfL : f < L)

include ha hL he hk hf hfL

omit hL in
theorem maxX : s a L e + a+f-e < k := by
  unfold s
  split_ifs <;> omega

theorem raw_bound (i : Fin k) : raw a L e f i < k := by
  unfold raw
  split
  next h =>
    have := (bounds ha hL he hk i).1 h
    have := balanced ha hL he hk
    omega
  next h =>
    have := (bounds ha hL he hk i).2 h
    have := maxX ha he hk hf hfL
    unfold shift
    split_ifs <;> omega

omit hf hfL in
theorem raw_side (i : Fin k) : i ∈ Y a L e ↔ raw a L e f i < s a L e := by
  unfold raw
  split
  next h => exact iff_of_true h ((bounds ha hL he hk i).1 h)
  next h => exact iff_of_false h (by omega)

noncomputable def test : Perm (Fin k) :=
  Equiv.ofBijective (fun i => (⟨raw a L e f i,raw_bound ha hL he hk hf hfL i⟩ : Fin k))
    (Finite.injective_iff_bijective.mp <| by
      intro i j h
      have eq : raw a L e f i = raw a L e f j := congrArg Fin.val h
      have hm : i ∈ Y a L e ↔ j ∈ Y a L e := by
        rw [raw_side (f := f) ha hL he hk i,raw_side (f := f) ha hL he hk j,eq]
      apply (ρ ha hL he hk).injective
      apply Fin.ext
      rw [ρ_val,ρ_val]
      unfold raw at eq
      by_cases h : i ∈ Y a L e
      · simpa only [if_pos h, if_pos (hm.mp h)] using eq
      · have hj := mt hm.mpr h
        rw [if_neg h,if_neg hj]
        rw [if_neg h,if_neg hj] at eq
        exact congrArg (s a L e + ·) (shift_inj a e f (by omega) (Nat.add_left_cancel eq)))

theorem test_mem : test ha hL he hk hf hfL ∈ assign (Y a L e) (s a L e) :=
  mem_assign.mpr (raw_side (f := f) ha hL he hk)

theorem test_val (i : Fin k) : (test ha hL he hk hf hfL i).val = raw a L e f i := rfl

theorem col_test (i : Fin k) :
    col (s a L e) (test ha hL he hk hf hfL i).val =
    if i ∈ Y a L e then index a L e i else shift a e f (index a L e i) := by
  rw [col,test_val]
  by_cases h : i ∈ Y a L e
  · rw [if_pos ((raw_side (f := f) ha hL he hk i).mp h),raw,if_pos h,if_pos h]
  rw [if_neg (mt (raw_side (f := f) ha hL he hk i).mpr h),raw,if_neg h,if_neg h,
    Nat.add_sub_cancel_left]

theorem test_mark (i : Fin k) :
    (test ha hL he hk hf hfL i).val = s a L e ↔
      (i.val = 0 ∧ f=0) ∨ (i.val=2*a+2 ∧ f=1) := by
  have hm := mem_Y (a:=a) (L:=L) (e:=e) (r:=i)
  rw [test_val,raw]
  by_cases h : i ∈ Y a L e
  · rw [if_pos h]
    have := (bounds ha hL he hk i).1 h
    have hy := hm.mp h
    unfold slot at hy
    split_ifs at hy <;> omega
  rw [if_neg h,Nat.add_eq_left,shift_zero _ _ _ _ (by omega)]
  have hn := mt hm.mpr h
  simp only [index,if_neg h,slot] at *
  split_ifs at hn ⊢ <;> omega

noncomputable def corrected : Perm (Fin k) :=
  if e=0 then Equiv.refl _ else
    let x : Fin k := ⟨0,by omega⟩
    let y : Fin k := ⟨1,by omega⟩
    if hf0 : f=0 then swap x y else
      let z : Fin k := ⟨2*a+1,by omega⟩
      let w : Fin k := ⟨2*a+2,by omega⟩
      ((swap x y).trans (swap y w)).trans (swap z w)

theorem corrected_val (i : Fin k) :
    (corrected (e := e) ha hL hk hfL i).val =
      if i.val=0 then (if f=0 then e else 2*a+1)
      else if i.val=1 then 1-e
      else if i.val=2*a+1 then 2*a+1+f
      else if i.val=2*a+2 ∧ f=1 then 1 else i.val := by
  by_cases h : e=0
  · simp only [corrected,if_pos h,refl_apply]
    split_ifs <;> omega
  by_cases g : f=0
  · simp only [corrected,if_neg h,dif_pos g,swap_apply_def,Fin.ext_iff]
    split_ifs <;> (try dsimp only) <;> omega
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  let z : Fin k := ⟨2*a+1,by omega⟩
  let w : Fin k := ⟨2*a+2,by omega⟩
  have hxy : x ≠ y := by simp [x,y]
  have hxz : x ≠ z := by simp [x,z]
  have hxw : x ≠ w := by simp [x,w]
  have hyz : y ≠ z := by simp [y,z,Fin.ext_iff]; omega
  have hyw : y ≠ w := by simp [y,w,Fin.ext_iff]
  have hx : x.val=0 := rfl
  have hy : y.val=1 := rfl
  have hz : z.val=2*a+1 := rfl
  have hw : w.val=2*a+2 := rfl
  have e1 : e=1 := by omega
  have f1 : f=1 := by omega
  rw [corrected,if_neg h]
  simp only [dif_neg g,trans_apply]
  change (swap z w (swap y w (swap x y i))).val = _
  by_cases hi : i=x
  · subst i
    rw [swap_apply_left,swap_apply_left,swap_apply_right,hz,hx,if_pos rfl,if_neg g]
  by_cases hj : i=y
  · subst i
    rw [swap_apply_right,swap_apply_of_ne_of_ne hxy hxw,swap_apply_of_ne_of_ne hxz hxw,hx,hy]
    simp [e1]
  rw [swap_apply_of_ne_of_ne hi hj]
  by_cases hl : i=w
  · subst i
    rw [swap_apply_right,swap_apply_of_ne_of_ne hyz hyw,hy,hw]
    simp [f1]
  rw [swap_apply_of_ne_of_ne hj hl]
  by_cases hm : i=z
  · subst i
    rw [swap_apply_left,hw,hz]
    rw [if_neg (by omega),if_neg (by omega),if_pos rfl,f1]
  rw [swap_apply_of_ne_of_ne hm hl]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

omit he hf in
theorem sg_corrected :
    sg (corrected (e := e) ha hL hk hfL) = (if e=0 then (1:ℂ) else -1) := by
  by_cases h : e=0
  · simp [corrected,h,sg]
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  have hxy : x ≠ y := by simp [x,y]
  have sxy : sg (swap x y) = -1 := by simp [sg,Perm.sign_swap hxy]
  rw [corrected,if_neg h,if_neg h]
  by_cases g : f=0
  · simp only [dif_pos g]; exact sxy
  let z : Fin k := ⟨2*a+1,by omega⟩
  let w : Fin k := ⟨2*a+2,by omega⟩
  have hyw : y ≠ w := by simp [y,w,Fin.ext_iff]
  have hzw : z ≠ w := by simp [z,w,Fin.ext_iff]
  simp only [dif_neg g]
  change sg (((swap x y).trans (swap y w)).trans (swap z w)) = _
  rw [sg_trans,sg_trans,sxy]
  simp [sg,Perm.sign_swap hyw,Perm.sign_swap hzw]

theorem test_entry :
    Entry (Y a L e) (s a L e) (u a L e) (s a L e) e (L-f)
      (test ha hL he hk hf hfL) (corrected (e := e) ha hL hk hfL) := by
  refine ⟨test_mem ha hL he hk hf hfL,?_,?_⟩
  · intro i hi
    have hm := (test_mark ha hL he hk hf hfL i).mp hi
    rw [corrected_val ha hL he hk hf hfL]
    rcases hm with ⟨h,g⟩|⟨h,g⟩
    · rw [if_pos h,if_pos g]
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos ⟨h,g⟩]
      omega
  · intro i hi
    have hc := mt (test_mark ha hL he hk hf hfL i).mpr hi
    have hw := power_formula ha hL he hk i
    rw [W,col_ρ] at hw
    rw [W,col_test,corrected_val ha hL he hk hf hfL]
    by_cases q : i.val = 2*a+1
    · rw [if_neg (by omega),if_pos q] at hw
      rw [if_neg (by omega : i.val ≠ 0),if_neg (by omega : i.val ≠ 1),if_pos q,
        if_pos (by omega : 2*a+1+f=k-(L-f))]
      by_cases h : i ∈ Y a L e
      · rw [if_pos h]; exact hw
      rw [if_neg h]
      have r : a+f < index a L e i + e := by
        have hi' := mt (mem_Y (a:=a) (L:=L) (e:=e) (r:=i)).mpr h
        rw [if_neg (by omega),slot,if_pos q] at hi'
        simp only [index,slot,if_neg (by omega : ¬ i.val ≤ 2*a),if_neg h,if_pos q]
        omega
      rw [shift,if_neg (by omega),if_neg (by omega)]
      exact hw
    by_cases t : i.val ≤ 2*a
    · rw [if_neg q,if_neg (by omega : ¬(i.val=2*a+2 ∧ f=1))]
      have hy := mem_Y (a:=a) (L:=L) (e:=e) (r:=i)
      rw [if_pos t] at hy
      rw [if_neg q,if_pos t] at hw
      by_cases h : i ∈ Y a L e
      · rw [if_pos h]
        have := hy.mp h
        split_ifs at hw ⊢ <;> omega
      rw [if_neg h]
      have hn := mt hy.mpr h
      have r : index a L e i + e < a+f := by
        simp only [index,if_pos t,if_neg h]
        split_ifs <;> omega
      rw [shift,if_neg r.ne,if_pos r]
      split_ifs at hw ⊢ <;> omega
    rw [if_neg (by omega),if_neg q,if_neg t] at hw
    have hm : ¬ (i.val = 2*a+2 ∧ f=1) := fun h => hc (.inr h)
    rw [if_neg (by omega : i.val ≠ 0),if_neg (by omega : i.val ≠ 1),if_neg q,if_neg hm,
      if_neg (by omega : i.val ≠ k-(L-f))]
    by_cases h : i ∈ Y a L e
    · rw [if_pos h]; exact hw
    rw [if_neg h]
    have r : a+f < index a L e i + e := by
      have hi' := mt (mem_Y (a:=a) (L:=L) (e:=e) (r:=i)).mpr h
      rw [if_neg t,slot,if_neg q] at hi'
      simp only [index,slot,if_neg t,if_neg h,if_neg q]
      omega
    rw [shift,if_neg (by omega),if_neg (by omega)]
    exact hw

omit hf hfL in
theorem total : Total a L (s a L e) (u (k:=k) a L e) := by
  let i : Fin k := ⟨0,by omega⟩
  have iv : i.val=0 := rfl
  have E := test_entry ha hL he hk (Nat.zero_le e) hL
  rw [Nat.sub_zero] at E
  have hm := (test_mark ha hL he hk (Nat.zero_le e) hL i).mpr (.inl ⟨iv,rfl⟩)
  apply E.prove_total hm (by omega)
  rw [W,hm,col,if_neg (by omega),Nat.sub_self,add_zero]
  have hi : i ∉ Y a L e := by simp [mem_Y,iv]
  simp only [u,index,if_pos (show i.val ≤ 2*a by omega),if_neg hi,if_pos iv]
  omega

variable {σ ν : Perm (Fin k)}

omit hf hfL in
theorem at_mark {j l : ℕ} (hj : j ≤ 1) (hl : l ≤ L)
    (E : Entry (Y a L e) (s a L e) (u a L e) (s a L e) j l σ ν)
    (i : Fin k) (hm : (σ i).val = s a L e) :
    i ∉ Y a L e ∧ index a L e i + 2*e + l = a+L+j := by
  have hn : i ∉ Y a L e := fun h =>
    (ne_of_lt ((mem_assign.mp E.mem i).mp h)) hm
  have h := E.mark_val (total ha hL he hk) (by omega) hm
  rw [W,hm,col,if_neg (by omega),Nat.sub_self,add_zero,
    ((geometry ha hL he hk i).2 hn).1] at h
  exact ⟨hn,h⟩

theorem same_mark (E : Entry (Y a L e) (s a L e) (u a L e) (s a L e) e (L-f) σ ν)
    (i : Fin k) :
    (σ i).val=s a L e ↔ (test ha hL he hk hf hfL i).val=s a L e := by
  have key (r : Fin k) (hr : (σ r).val=s a L e) :
      (test ha hL he hk hf hfL r).val=s a L e := by
    obtain ⟨hn,hs⟩ := at_mark ha hL he hk he (Nat.sub_le L f) E r hr
    rw [test_val,raw,if_neg hn,shift,if_pos (by omega),add_zero]
  refine ⟨key i,fun h => ?_⟩
  have hs := balanced ha hL he hk
  obtain ⟨r,hr⟩ := σ.surjective (⟨s a L e,by omega⟩ : Fin k)
  have heq : (σ r).val=s a L e := by rw [hr]
  rw [(test ha hL he hk hf hfL).injective (Fin.ext (h.trans (key r heq).symm))]
  exact heq

def locked (a f : ℕ) (i : Fin k) := (i.val=0 ∧ f=0) ∨ 2*a < i.val

theorem is_locked (E : Entry (Y a L e) (s a L e) (u a L e) (s a L e) e (L-f) σ ν)
    (i : Fin k) (hi : locked a f i) :
    σ i = test ha hL he hk hf hfL i ∧ ν i = corrected (e := e) ha hL hk hfL i := by
  have D := test_entry ha hL he hk hf hfL
  have hm := same_mark ha hL he hk hf hfL E i
  by_cases h : (σ i).val=s a L e
  · exact ⟨Fin.ext (h.trans (hm.mp h).symm),
      Fin.ext ((E.mark i h).trans (D.mark i (hm.mp h)).symm)⟩
  have hn := mt hm.mpr h
  have ht := mt (test_mark ha hL he hk hf hfL i).mpr hn
  have hx : k-(L-f) < W (s a L e) (u a L e) (ρ ha hL he hk) i := by
    unfold locked at hi
    rw [power_formula]
    split_ifs <;> omega
  have hσ := (E.top (shape ha hL he hk) he (Nat.sub_le L f) i hx).1
  have hd := (D.top (shape ha hL he hk) he (Nat.sub_le L f) i hx).1
  have hr := hσ.trans hd.symm
  refine ⟨hr,Fin.ext ?_⟩
  have eq := E.rest i h
  have eq' := D.rest i hn
  rw [W,hr] at eq
  rw [W] at eq'
  have := eq.symm.trans eq'
  split_ifs at this <;> omega

theorem ordinary (E : Entry (Y a L e) (s a L e) (u a L e) (s a L e) e (L-f) σ ν)
    (i : Fin k) (hi : ¬locked a f i) :
    (ν i).val = W (s a L e) (u a L e) σ i := by
  have hn : (σ i).val ≠ s a L e := by
    rw [Ne,same_mark ha hL he hk hf hfL E,test_mark]
    unfold locked at hi
    omega
  let r : Fin k := ⟨2*a+1,by omega⟩
  have hr : r.val = 2*a+1 := rfl
  have hrl : locked a f r := .inr (by omega)
  have hr' : (ν r).val = k-(L-f) := by
    rw [(is_locked ha hL he hk hf hfL E r hrl).2,corrected_val ha hL he hk hf hfL,
       if_neg (by omega),if_neg (by omega),if_pos hr]
    omega
  have ne : (ν i).val ≠ k-(L-f) := by
    intro heq
    have := ν.injective (Fin.ext (heq.trans hr'.symm))
    exact hi (this.symm ▸ hrl)
  rw [E.rest i hn,if_neg ne]

theorem unique (E : Entry (Y a L e) (s a L e) (u a L e) (s a L e) e (L-f) σ ν) :
    σ = test ha hL he hk hf hfL ∧ ν = corrected (e := e) ha hL hk hfL := by
  let D := test_entry ha hL he hk hf hfL
  apply rigidity E.mem D.mem (locked a f) (is_locked ha hL he hk hf hfL E)
    (ordinary ha hL he hk hf hfL E) (ordinary ha hL he hk hf hfL D)
  intro i j hi hj hm hne
  have eq (r : Fin k) (h : ¬locked a f r) :
      col (s a L e) (test ha hL he hk hf hfL r).val =
        index a L e r + if r ∈ Y a L e then 0 else 1 := by
    rw [col_test]
    by_cases hr : r ∈ Y a L e
    · simp [hr]
    have lt : index a L e r + e < a+f := by
      unfold locked at h
      have hy := mt (mem_Y (a:=a) (L:=L) (e:=e) (r:=r)).mpr hr
      have hl : r.val ≤ 2*a := by omega
      rw [if_pos hl] at hy
      simp only [index,if_pos hl,if_neg hr]
      split_ifs <;> omega
    rw [if_neg hr,if_neg hr,shift,if_neg lt.ne,if_pos lt]
  rw [eq i hi,eq j hj]
  simp only [hm]
  rcases strict ha hL he hk i j hm hne with g|g <;> omega

theorem single :
    weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e) e (L-f) =
      if e=0 then (1:ℤ) else -1 := by
  let σ := test ha hL he hk hf hfL
  let ν := corrected (e:=e) ha hL hk hfL
  apply Int.cast_injective (α:=ℂ)
  rw [weight_cast,sum_eq_single_of_mem (σ,ν) (mem_pairs.mpr (test_entry ha hL he hk hf hfL))]
  · rw [Int.cast_ite]
    simp only [ν,sg_corrected,Int.cast_one,Int.cast_neg]
  · rintro ⟨σ',ν'⟩ h ne
    obtain ⟨p,q⟩ := unique ha hL he hk hf hfL (mem_pairs.mp h)
    exact (ne (Prod.ext p q)).elim

omit hf hfL in
theorem front :
    weight (Y (k:=k) a L e) (s a L e) (u a L e) (s a L e) e L =
      if e=0 then (1:ℤ) else -1 :=
  single ha hL he hk (Nat.zero_le e) hL

omit he hf hfL in
theorem possible {l : ℕ} (hl : l ≤ L)
    (E : Entry (Y a L 1) (s a L 1) (u a L 1) (s a L 1) 1 l σ ν) :
    l=L ∨ (1 < L ∧ l=L-1) := by
  have h1 : 1 ≤ 1 := le_rfl
  have hs := balanced ha hL h1 hk
  obtain ⟨r,hr⟩ := σ.surjective (⟨s a L 1,by omega⟩ : Fin k)
  have heq : (σ r).val=s a L 1 := by rw [hr]
  obtain ⟨hn,hsum⟩ := at_mark ha hL h1 hk h1 hl E r heq
  by_cases h : index a L 1 r + 1 ≤ a
  · omega
  obtain ⟨ht,hv⟩ := ((geometry ha hL h1 hk r).2 hn).2.2 (by omega)
  have nh := mt (mem_Y (a:=a) (L:=L) (e:=1) (r:=r)).mpr hn
  rw [if_neg (by omega)] at nh
  have hw : ¬ k-l < W (s a L 1) (u a L 1) (ρ ha hL h1 hk) r :=
    fun h => (E.top (shape ha hL h1 hk) h1 hl r h).2 heq
  rw [power_formula] at hw
  unfold slot at hv
  split_ifs at hv hw <;> omega

omit he hf hfL in
theorem signed_high :
    signed L (weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1) 1) =
      -((min L 2 : ℕ) : ℤ) := by
  let W := weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1) 1
  have high : W L = -1 := front ha hL le_rfl hk
  have pos (l : ℕ) (hl : l ≤ L) (hn : l ≠ L) (hn' : ¬ (1<L ∧ l=L-1)) : W l = 0 := by
    apply sum_eq_zero
    rintro ⟨σ,ν⟩ h
    exact (hn' ((possible ha hL hk hl (mem_pairs.mp h)).resolve_left hn)).elim
  change signed L W = _
  rw [signed,sum_range_succ,if_neg (by omega : L ≠ 0),high]
  by_cases h : 1<L
  · have eq : W (L-1) = -1 := single ha hL le_rfl hk le_rfl h
    rw [sum_eq_single_of_mem (L-1) (mem_range.mpr (by omega : L-1<L))]
    · rw [if_neg (by omega : L-1 ≠ 0),eq,show min L 2=2 by omega]
      norm_num
    intro l hl hn
    have := mem_range.mp hl
    simp [pos l (by omega) (by omega) (by omega)]
  · rw [sum_eq_zero,zero_add,show min L 2=1 by omega,Int.natCast_one]
    intro l hl
    have := mem_range.mp hl
    simp [pos l (by omega) (by omega) (by omega)]

end TailX

/-
Connecting the exceptional signed count to the two arrays and closing
the dense matching theorem.
-/
namespace TailX

open TailRows TailTerms TailDet Equiv Finset
open scoped Classical

variable {a L k : ℕ} (ha : 5 ≤ a) (hL : 0 < L) (hk : k=2*a+1+L)

include ha hL hk

theorem special (σ ν : Perm (Fin k)) :
    (σ,ν) ∈ pairs (Y a L 1) (s a L 1) (u a L 1) (s a L 1) 0 L ↔
    σ ∈ assign (Y a L 1) (s a L 1) ∧
    (∀ i : Fin k, i.val = 2*a-1 → (σ i).val = s a L 1 ∧ (ν i).val = 0) ∧
    (∀ i : Fin k, 2*a < i.val → σ i = ρ ha hL le_rfl hk i ∧ ν i = i) ∧
    ∀ i : Fin k, i.val ≤ 2*a → i.val ≠ 2*a-1 → (ν i).val = W (s a L 1) (u a L 1) σ i := by
  let r : Fin k := ⟨2*a-1,by omega⟩
  let z : Fin k := ⟨2*a+1,by omega⟩
  have hr : r.val = 2*a-1 := rfl
  have hz : z.val = 2*a+1 := rfl
  have H := balanced ha hL le_rfl hk
  have Hs : s a L 1 < k := by omega
  have plain (i : Fin k) (h : 2*a < i.val) :
      W (s a L 1) (u a L 1) (ρ ha hL le_rfl hk) i =
        if i.val=2*a+1 then k else i.val := by
    rw [power_formula,if_neg (by omega),if_neg (by omega : ¬ i.val ≤ 2*a)]
  rw [mem_pairs]
  constructor
  · intro E
    have hm (i : Fin k) : (σ i).val = s a L 1 ↔ i.val = 2*a-1 := by
      have forced (t : Fin k) (he : (σ t).val=s a L 1) : t.val=2*a-1 := by
        obtain ⟨hn,hb⟩ := at_mark ha hL le_rfl hk (by decide : 0≤1) le_rfl E t he
        have := ((geometry ha hL le_rfl hk t).2 hn).2.1 (by omega)
        omega
      refine ⟨forced i,fun e => ?_⟩
      obtain ⟨t,ht⟩ := σ.surjective ⟨s a L 1,Hs⟩
      have hg : (σ t).val=s a L 1 := by rw [ht]
      rw [show i=t from Fin.ext (e.trans (forced t hg).symm)]
      exact hg
    have tail (i : Fin k) (h : 2*a < i.val) :
        σ i = ρ ha hL le_rfl hk i ∧ ν i = i := by
      have hx : k-L < W (s a L 1) (u a L 1) (ρ ha hL le_rfl hk) i := by
        rw [plain i h]
        split_ifs <;> omega
      obtain ⟨hg,hn⟩ := E.top (shape ha hL le_rfl hk) (by decide) le_rfl i hx
      have hw := E.rest i hn
      have hw' : W (s a L 1) (u a L 1) σ i =
          W (s a L 1) (u a L 1) (ρ ha hL le_rfl hk) i := by rw [W,W,hg]
      rw [hw',plain i h] at hw
      exact ⟨hg,Fin.ext (by split_ifs at hw <;> omega)⟩
    refine ⟨E.mem,fun i hi => ⟨(hm i).mpr hi,E.mark i ((hm i).mpr hi)⟩,tail,?_⟩
    intro i hi hne
    have he : (ν i).val ≠ k-L := by
      intro q
      have hv : (ν z).val = k-L := by rw [(tail z (by omega)).2]; omega
      have := ν.injective (Fin.ext (q.trans hv.symm))
      omega
    rw [E.rest i (mt (hm i).mp hne),if_neg he]
  · rintro ⟨hσ,hm,ht,hu⟩
    refine ⟨hσ,?_,?_⟩
    · intro i hi
      have he := hm r hr
      rw [σ.injective (Fin.ext (hi.trans he.1.symm))]
      exact he.2
    · intro i hi
      by_cases h : 2*a < i.val
      · obtain ⟨hs,hv⟩ := ht i h
        rw [hv,show k-L=2*a+1 by omega,← plain i h,W,W,hs]
      have he : (ν i).val ≠ k-L := by
        intro q
        have hv : (ν z).val = k-L := by rw [(ht z (by omega)).2]; omega
        have := ν.injective (Fin.ext (q.trans hv.symm))
        omega
      rw [if_neg he,hu i (by omega) (fun h => hi (hm i h).1)]

theorem count :
    weight (Y (k:=k) a L 1) (s a L 1) (u a L 1) (s a L 1) 0 L = (TailRec.state a).A := by
  apply Int.cast_injective (α:=ℂ)
  rw [weight_cast]
  have hs : a+1 ≤ s a L 1 := by unfold s; omega
  have hsk : s a L 1+a ≤ k := by unfold s; split_ifs <;> omega
  refine TailBridge.weight _ ha (by omega) hs hsk _ ?_ _ (mem_ρ ha hL le_rfl hk)
    ?_ ?_ _ ?_ (special ha hL hk)
  · intro i hi
    rw [mem_Y,if_pos hi]
    omega
  · intro i hi
    rw [ρ_val]
    have h := bounds ha hL (le_refl 1) hk i
    by_cases q : i ∈ Y a L 1
    · rw [if_pos q]
      have := h.1 q
      refine ⟨?_,.inl this⟩
      simp only [index,if_neg (by omega : ¬ i.val ≤ 2*a),if_pos q]
      omega
    rw [if_neg q]
    have lt : a ≤ index a L 1 i := by
      simp only [index,if_neg (by omega : ¬ i.val ≤ 2*a),if_neg q]
      omega
    omega
  · intro i hi
    rw [ρ_val]
    simp only [index,if_pos hi]
    split_ifs <;> omega
  · intro b hb i hi
    rw [TailCounts.mem_bumpX] at hb
    unfold TailBridge.row at hi
    have hh : i.val ≤ 2*a := by split_ifs at hi <;> omega
    have hm := mem_Y (a:=a) (L:=L) (e:=1) (r:=i)
    rw [if_pos hh] at hm
    simp only [u,index,if_pos hh]
    by_cases hy : i ∈ Y a L 1
    · have h := hm.mp hy
      simp only [if_pos hy]
      split_ifs at hi ⊢ <;> omega
    have h := mt hm.mpr hy
    simp only [if_neg hy]
    split_ifs at hi ⊢ <;> omega

end TailX

namespace TailDense

theorem x_data : XData := by
  intro a L k ha hL hk
  exact ⟨TailX.total ha hL (Nat.zero_le 1) hk,TailX.total ha hL le_rfl hk,
    TailX.front ha hL (Nat.zero_le 1) hk,TailX.count ha hL hk,
    TailX.front ha hL le_rfl hk,TailX.signed_high ha hL hk⟩

theorem matching {k N : ℕ} (hk : k < N) (hs : N + 10 ≤ 2*k)
    {A B : Fin k → ℂ} (ia : Function.Injective A) (ib : Function.Injective B)
    (ra : ∀ i, A i ^ N = 1) (rb : ∀ i, B i ^ N = 1) (nonzero : ∑ i, B i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i)) :=
  matching_of_X x_data hk hs ia ib ra rb nonzero

end TailDense

/-!
# Distinct powers via matchings with flexible even exponents

Credit: @Valdemar1703. This file adapts our parity partition
(https://github.com/lefttosolve2/open-math-agents/pull/287792) and the
small-surplus case of our projection proof
(https://github.com/lefttosolve2/open-math-agents/pull/314779).
The finite abelian reduction is due to @ethduke. The square test,
two-permutation cancellation, lifting graph, two layers and common-triple
averaging are due to @mariebks, LeftToSolve notes 2525883, 2526319,
2526516, 2793851, 2793852 and 2793854 on arxiv-1811.10503.
Reflection follows Di and Peng, arXiv:2612.26628, Lemmas 1 and 2.
The determinant method builds on Dasgupta, Károlyi, Serra and Szegedy,
Transversals of Additive Latin Squares, §5, equation (3).

In the unique dense cyclic class all odd labels are retained.
The other classes can take any unused even labels, so one even label
can be exchanged to certify a nonzero sum in the prime field.
-/

namespace PowerBridge

namespace PairedLift

open Finset
open scoped Classical

variable {F I : Type} [Field F] {A : Finset F}

theorem flip_one (x : I → F) (X : I → F) (hx : ∀ i, x i ∈ A)
    (hi : Function.Injective x) (he : ∀ i, (x i)^2 = X i)
    {i j : I} (hne : i ≠ j) (hs : X i = X j) :
    ∃ x' : I → F, (∀ a, x' a ∈ A) ∧ Function.Injective x' ∧
      (∀ a, (x' a)^2 = X a) ∧ x' i = -x i ∧
      ∀ a, a ≠ i → a ≠ j → x' a = x a := by
  let e := Equiv.swap i j
  have eq : x j = -x i := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left (fun h => hne (hi h.symm))
    rw [he, he, hs]
  refine ⟨x ∘ e, fun a => hx _, hi.comp e.injective, ?_, ?_, ?_⟩
  · intro a
    simp only [Function.comp_apply, he]
    by_cases h : a = i
    · simpa only [h, e, Equiv.swap_apply_left] using hs.symm
    by_cases g : a = j
    · simpa only [g, e, Equiv.swap_apply_right] using hs
    rw [show e a = a from Equiv.swap_apply_of_ne_of_ne h g]
  · simpa only [Function.comp_apply, e, Equiv.swap_apply_left] using eq
  · intro a ha hb
    simp only [Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem extend_sign (X Y x y : I → F) {S : Finset I} {i : I}
    (hx : ∀ a, x a ^ 2 = X a) (hy : ∀ a, y a ^ 2 = Y a)
    (hsmall : ∀ i j k, j ≠ i → k ≠ i →
      X i * Y i = X j * Y j → X i * Y i = X k * Y k → j = k)
    (hn : ∀ z : F, z ≠ 0 → -z ≠ z)
    (hz : x i*y i ≠ 0)
    (hi : Set.InjOn (fun a => x a * y a) ↑(S.erase i))
    (hbad : ¬ Set.InjOn (fun a => x a * y a) ↑S) :
    (∃ j ∈ S, j ≠ i ∧ X i * Y i = X j * Y j) ∧
    ∀ z : I → F, (∀ a ∈ S.erase i, z a = x a*y a) → z i = -(x i*y i) → Set.InjOn z ↑S := by
  have he : ∃ j ∈ S.erase i, x i * y i = x j * y j := by
    by_contra! hne
    apply hbad
    intro a ha b hb eq
    by_cases h1 : a = i
    · subst a
      by_contra h2
      exact hne b (mem_erase.mpr ⟨Ne.symm h2,hb⟩) eq
    by_cases h2 : b = i
    · subst b
      exact (hne a (mem_erase.mpr ⟨h1,ha⟩) eq.symm).elim
    exact hi (mem_erase.mpr ⟨h1,ha⟩) (mem_erase.mpr ⟨h2,hb⟩) eq
  obtain ⟨j,hj,ej⟩ := he
  have pr (a) : (x a*y a)^2 = X a*Y a := by rw [mul_pow,hx,hy]
  have proj : X i*Y i = X j*Y j := by rw [← pr, ← pr j, ej]
  obtain ⟨hnj,hjs⟩ := mem_erase.mp hj
  refine ⟨⟨j,hjs,hnj,proj⟩,?_⟩
  intro z heq zi
  have avoid (a) (ha : a ∈ S.erase i) : z i ≠ z a := by
    rw [zi,heq a ha]
    intro e
    have ep : X i*Y i = X a*Y a := by
      rw [← pr, ← pr a, ← e, neg_sq]
    have := hsmall i j a hnj (mem_erase.mp ha).1 proj ep
    subst a
    exact hn _ hz (e.trans ej.symm)
  intro a ha b hb eq
  by_cases h1 : a = i
  · subst a
    by_contra h2
    exact avoid b (mem_erase.mpr ⟨Ne.symm h2,hb⟩) eq
  have aa := mem_erase.mpr ⟨h1,ha⟩
  by_cases h2 : b = i
  · subst b
    exact (avoid a aa eq.symm).elim
  have bb := mem_erase.mpr ⟨h2,hb⟩
  exact hi aa bb ((heq _ aa).symm.trans (eq.trans (heq _ bb)))

/-- Eliminate sign collisions by induction on the rows whose products must be distinct.
The free edge may come from any of the three coordinates. -/
theorem lift_subset {B : Finset F} (X Y : I → F)
    (x₀ y₀ : I → F) (hx₀ : ∀ a, x₀ a ∈ A) (hy₀ : ∀ a, y₀ a ∈ B)
    (xi₀ : Function.Injective x₀) (yi₀ : Function.Injective y₀)
    (xe₀ : ∀ a, x₀ a ^ 2 = X a) (ye₀ : ∀ a, y₀ a ^ 2 = Y a)
    (ha : 0 ∉ A) (hb : 0 ∉ B) (hn : ∀ z : F, z ≠ 0 → -z ≠ z)
    (hsmall : ∀ i j k, j ≠ i → k ≠ i →
      X i * Y i = X j * Y j → X i * Y i = X k * Y k → j = k)
    (hop : ∀ S : Finset I, S.Nonempty → ∃ i ∈ S,
      (∃ j ∉ S, X i = X j) ∨ (∃ j ∉ S, Y i = Y j) ∨
      ∀ j ∈ S, j ≠ i → X i * Y i ≠ X j * Y j)
    (S : Finset I) :
    ∃ x y : I → F, (∀ a, x a ∈ A) ∧ (∀ a, y a ∈ B) ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ a, x a ^ 2 = X a) ∧ (∀ a, y a ^ 2 = Y a) ∧
      Set.InjOn (fun a => x a * y a) ↑S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨x₀,y₀,hx₀,hy₀,xi₀,yi₀,xe₀,ye₀,by simp [h]⟩
    obtain ⟨i,hi,hu⟩ := hop S h
    obtain ⟨x,y,hx,hy,xi,yi,xe,ye,hinj⟩ := ih (S.erase i) (erase_ssubset hi)
    by_cases ok : Set.InjOn (fun a => x a * y a) ↑S
    · exact ⟨x,y,hx,hy,xi,yi,xe,ye,ok⟩
    have nz : x i*y i ≠ 0 := mul_ne_zero (fun e => ha (e ▸ hx i)) (fun e => hb (e ▸ hy i))
    obtain ⟨⟨k,hk,hki,hkz⟩,free⟩ := extend_sign X Y x y xe ye hsmall hn nz hinj ok
    rcases hu with ⟨j,hj,hij⟩|⟨j,hj,hij⟩|hu
    · obtain ⟨u,um,ui,ue,uv,us⟩ := flip_one x X hx xi xe (show i ≠ j from fun e => hj (e ▸ hi)) hij
      refine ⟨u,y,um,hy,ui,yi,ue,ye,free _ ?_ ?_⟩
      · intro a ha'
        obtain ⟨ai,am⟩ := mem_erase.mp ha'
        rw [us a ai (fun e => hj (e ▸ am))]
      · rw [uv, neg_mul]
    · obtain ⟨v,vm,vi,ve,vv,vs⟩ := flip_one y Y hy yi ye (show i ≠ j from fun e => hj (e ▸ hi)) hij
      refine ⟨x,v,hx,vm,xi,vi,xe,ve,free _ ?_ ?_⟩
      · intro a ha'
        obtain ⟨ai,am⟩ := mem_erase.mp ha'
        rw [vs a ai (fun e => hj (e ▸ am))]
      · rw [vv, mul_neg]
    exact (hu k hk hki hkz).elim

theorem lift_matching [Fintype I] {B : Finset F} (X Y : I → F) (hc : Fintype.card I = A.card)
    (hX : ∃ x : I → F, (∀ a, x a ∈ A) ∧ Function.Injective x ∧ ∀ a, x a ^ 2 = X a)
    (hY : ∃ y : I → F, (∀ a, y a ∈ B) ∧ Function.Injective y ∧ ∀ a, y a ^ 2 = Y a)
    (ha : 0 ∉ A) (hb : 0 ∉ B) (hn : ∀ z : F, z ≠ 0 → -z ≠ z)
    (hsmall : ∀ i j k, j ≠ i → k ≠ i →
      X i * Y i = X j * Y j → X i * Y i = X k * Y k → j = k)
    (hop : ∀ S : Finset I, S.Nonempty → ∃ i ∈ S,
      (∃ j ∉ S, X i = X j) ∨ (∃ j ∉ S, Y i = Y j) ∨
      ∀ j ∈ S, j ≠ i → X i * Y i ≠ X j * Y j) :
    ∃ f : F → F, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧ Set.InjOn (fun a => a * f a) A := by
  obtain ⟨x₀,hx₀,xi₀,xe₀⟩ := hX
  obtain ⟨y₀,hy₀,yi₀,ye₀⟩ := hY
  obtain ⟨x,y,hx,hy,xi,yi,_,_,hp⟩ :=
    lift_subset X Y x₀ y₀ hx₀ hy₀ xi₀ yi₀ xe₀ ye₀ ha hb hn hsmall hop univ
  have he : univ.image x = A := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hx i)) ?_
    rw [card_image_of_injective _ xi,card_univ,hc]
  have pre (a : F) (h : a ∈ A) : ∃ i, x i = a := by
    obtain ⟨i,_,e⟩ := mem_image.mp (he.symm ▸ h : a ∈ univ.image x)
    exact ⟨i,e⟩
  choose t ht using fun a h => pre a h
  let f (a : F) := if h : a ∈ A then y (t a h) else 0
  have fy (i : I) : f (x i) = y i := by
    simp only [f,dif_pos (hx i),xi (ht (x i) (hx i))]
  refine ⟨f,?_,?_,?_⟩
  · intro a ha'
    obtain ⟨i,rfl⟩ := pre a ha'
    rw [fy]; apply hy
  · intro a ha' b hb' eq
    obtain ⟨i,rfl⟩ := pre a ha'
    obtain ⟨j,rfl⟩ := pre b hb'
    rw [fy,fy] at eq
    exact congrArg x (yi eq)
  · intro a ha' b hb' eq
    obtain ⟨i,rfl⟩ := pre a ha'
    obtain ⟨j,rfl⟩ := pre b hb'
    dsimp only at eq
    rw [fy,fy] at eq
    exact congrArg x (hp (mem_univ i) (mem_univ j) eq)

end PairedLift

namespace CommonRows

open Finset
open scoped Classical

variable {W J G : Type} [DecidableEq G]

theorem pairs (C : Finset W) (V : Finset G) (f : W → G)
    (hf : ∀ w ∈ C, f w ∈ V) :
    C.card ^ 2 ≤ V.card * ∑ w ∈ C ×ˢ C, if f w.1 = f w.2 then 1 else 0 := by
  let n (x : G) := (C.filter (fun w => f w = x)).card
  have hn : ∑ x ∈ V, n x = C.card := by
    unfold n
    rw [sum_card_fiberwise_eq_card_filter C V f, filter_true_of_mem hf]
  have hs : ∑ w ∈ C ×ˢ C, (if f w.1 = f w.2 then 1 else 0 : ℕ) =
      ∑ x ∈ V, n x ^ 2 := by
    rw [sum_product]
    calc
      _ = ∑ w ∈ C, n (f w) := by
        apply sum_congr rfl
        intro w _
        simp only [n, sum_boole, Nat.cast_id]
        congr 1
        ext v
        simp [eq_comm]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hf (fun w => n (f w))]
        apply sum_congr rfl
        intro x _
        rw [sum_const_nat (m := n x) (fun w hw => congrArg n (mem_filter.mp hw).2),
          sq]
  have h := sum_mul_sq_le_sq_mul_sq V (fun _ => 1) n
  rw [hs]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, Nat.cast_id, mul_one, hn] using h

/-- Exchange across two choices to convert pairs with matching primary entries
into common entries within a single choice. -/
theorem exchanges (C : Finset W) (T : Finset J) (V : Finset G)
    (f g : W → J → G) (hc : C.Nonempty) (ht : T.Nonempty)
    (hv : V.card ≤ T.card) (hf : ∀ w ∈ C, ∀ j ∈ T, f w j ∈ V)
    (flip : W × W → W × W)
    (he : ∀ w ∈ C ×ˢ C, flip w ∈ C ×ˢ C ∧ flip (flip w) = w ∧
      ∀ j ∈ T, f (flip w).1 j = f w.1 j ∧ g (flip w).1 j = f w.2 j) :
    C.card ≤ ∑ w ∈ C, ∑ j ∈ T, if f w j = g w j then 1 else 0 := by
  let z (w : W) (j : J) : ℕ := if f w j = g w j then 1 else 0
  have one (j : J) (hj : j ∈ T) :
      C.card ≤ T.card * ∑ w ∈ C, z w j := by
    have e : (∑ w ∈ C ×ˢ C, (if f w.1 j = f w.2 j then 1 else 0 : ℕ)) =
        ∑ w ∈ C ×ˢ C, z w.1 j := by
      refine sum_bij' (fun w _ => flip w) (fun w _ => flip w) (fun w h => (he w h).1)
        (fun w h => (he w h).1) (fun w h => (he w h).2.1) (fun w h => (he w h).2.1) ?_
      intro w hw
      obtain ⟨hl,hr⟩ := (he w hw).2.2 j hj
      simp only [z, hl, hr]
    have h := pairs C V (fun w => f w j) (fun w hw => hf w hw j hj)
    rw [sq,e,sum_product] at h
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hc)
    refine h.trans ?_
    simp only [sum_const, smul_eq_mul, ← mul_sum]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)
  have h := sum_le_sum one
  rw [← mul_sum, sum_comm] at h
  simp only [sum_const, smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left h (card_pos.mpr ht)

theorem partition {K : Type} [DecidableEq K] (Q : Finset W) (key : W → K) (N : W → ℕ)
    (bound : ∀ t ∈ Q.image key, let C := Q.filter (fun w => key w = t)
      C.card ≤ ∑ w ∈ C, N w) :
    Q.card ≤ ∑ w ∈ Q, N w := by
  have hm (w) (h : w ∈ Q) := mem_image_of_mem key h
  have h := sum_le_sum (s := Q.image key)
    (f := fun t => (Q.filter (fun w => key w = t)).card)
    (g := fun t => ∑ w ∈ Q with key w = t, N w) bound
  rw [sum_fiberwise_of_maps_to hm N, sum_card_fiberwise_eq_card_filter Q (Q.image key) key,
    filter_true_of_mem hm] at h
  exact h

theorem maximal (P : Finset G) (R : Finset G → Prop)
    (he : R ∅) (hu : ∀ x y, R x → R y → R (x ∪ y)) :
    ∃ T ⊆ P, R T ∧ ∀ S ⊆ P, R S → S ⊆ T := by
  let L := P.powerset.filter R
  have hl : L.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), he⟩⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image L card hl
  obtain ⟨tm,hr⟩ := mem_filter.mp ht
  have tp := mem_powerset.mp tm
  refine ⟨T,tp,hr,?_⟩
  intro S hs rs
  have hu' := hmax (T ∪ S) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset tp hs),hu T S hr rs⟩)
  have heq : T = T ∪ S := eq_of_subset_of_card_le subset_union_left hu'
  exact heq.symm ▸ (subset_union_right : S ⊆ T ∪ S)

theorem union_outside (T S : Finset G) (f g : G → G)
    (ht : T.image f = T.image g) (ho : ∀ x ∉ T, f x = g x) :
    (T ∪ S).image f = (T ∪ S).image g := by
  have he : T ∪ S = T ∪ (S \ T) := by ext a; simp
  rw [he,image_union,image_union,ht,
    image_congr (s := S \ T) (f := f) (g := g)
      (fun x hx => ho x (mem_sdiff.mp hx).2)]

theorem keep_largest (P : Finset G) (K : (G → G) → Finset G → W)
    (hu : ∀ f g : G → G, ∀ T S, K f T = K g T → K f S = K g S →
      K f (T ∪ S) = K g (T ∪ S))
    (ho : ∀ f g : G → G, ∀ T S, K f T = K g T → (∀ x ∉ T, f x = g x) →
      K f (T ∪ S) = K g (T ∪ S))
    (L : ((G → G) × (G → G)) → Finset G)
    (hl : ∀ w, L w ⊆ P ∧ K w.1 (L w) = K w.2 (L w) ∧
      ∀ S ⊆ P, K w.1 S = K w.2 S → S ⊆ L w)
    (w v : (G → G) × (G → G)) (T : Finset G) (ht : L w = T)
    (hf : K w.1 T = K v.1 T) (hg : K w.2 T = K v.2 T)
    (hfg : ∀ x ∉ T, w.1 x = v.1 x ∧ w.2 x = v.2 x) :
    L v = T := by
  obtain ⟨tp,te,tm⟩ := ht ▸ hl w
  obtain ⟨sp,se,sm⟩ := hl v
  have vt := hf.symm.trans (te.trans hg)
  have he := (ho w.1 v.1 T (L v) hf (fun x hx => (hfg x hx).1)).trans
    ((hu v.1 v.2 T (L v) vt se).trans
      (ho w.2 v.2 T (L v) hg (fun x hx => (hfg x hx).2)).symm)
  exact Subset.antisymm (subset_trans subset_union_right
    (tm _ (union_subset tp sp) he)) (sm T tp vt)

set_option maxHeartbeats 900000 in
/-- If every choice has a nonempty region where the label and output sets
coincide, and such regions admit local replacements, the average number of
common rows is at least one. -/
theorem average [Add G] (P : Finset G) (Q : Finset ((G → G) × (G → G)))
    (K : (G → G) → Finset G → Finset G × Finset G)
    (hk : ∀ f T, K f T = (T.image f, T.image fun x => x + f x))
    (hbad : ∀ w ∈ Q, ∃ T ⊆ P, T.Nonempty ∧ K w.1 T = K w.2 T)
    (stable : ∀ w ∈ Q, ∀ T ⊆ P, K w.1 T = K w.2 T →
      ∀ v : (G → G) × (G → G), K w.1 T = K v.1 T → K w.2 T = K v.2 T →
        (∀ x ∉ T, w.1 x = v.1 x ∧ w.2 x = v.2 x) → v ∈ Q) :
    Q.card ≤ ∑ w ∈ Q, ∑ j ∈ P, if w.1 j = w.2 j then 1 else 0 := by
  have hu (f g : G → G) T S (ht : K f T = K g T) (hs : K f S = K g S) :
      K f (T ∪ S) = K g (T ∪ S) := by
    simp only [hk,Prod.mk.injEq] at ht hs
    simp only [hk, image_union, ht.1,ht.2,hs.1,hs.2]
  have ho (f g : G → G) T S (ht : K f T = K g T) (hs : ∀ x ∉ T, f x = g x) :
      K f (T ∪ S) = K g (T ∪ S) := by
    simp only [hk,Prod.mk.injEq] at ht ⊢
    exact ⟨union_outside T S f g ht.1 hs,
      union_outside T S _ _ ht.2 (fun x hx => congrArg (x+·) (hs x hx))⟩
  have maxes (w : (G → G) × (G → G)) :=
    maximal P (fun T => K w.1 T = K w.2 T) (by simp [hk]) (hu w.1 w.2)
  choose L hl using maxes
  let key (w : (G → G) × (G → G)) := (L w, K w.1 (L w))
  apply partition Q key
  rintro ⟨T,k⟩ ht
  let C := Q.filter (fun w => key w = (T,k))
  obtain ⟨a,ha,he⟩ := mem_image.mp ht
  have ma : a ∈ C := mem_filter.mpr ⟨ha,he⟩
  have facts (w) (hw : w ∈ C) : w ∈ Q ∧ L w = T ∧ K w.1 T = k ∧ K w.2 T = k := by
    obtain ⟨hw',e⟩ := mem_filter.mp hw
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have e₃ := (hl w).2.1
    rw [e₁] at e₂ e₃
    exact ⟨hw',e₁,e₂,e₃.symm.trans e₂⟩
  obtain ⟨S,hs,ns,es⟩ := hbad a ha
  have la := (facts a ma).2.1
  have nt : T.Nonempty := la ▸ ns.mono ((hl a).2.2 S hs es)
  have tp : T ⊆ P := la ▸ (hl a).1
  have rep (w) (hw : w ∈ C) (v : (G → G) × (G → G))
      (fv : K v.1 T = k) (gv : K v.2 T = k)
      (ov : ∀ x ∉ T, w.1 x = v.1 x ∧ w.2 x = v.2 x) : v ∈ C := by
    obtain ⟨qw,lw,fw,gw⟩ := facts w hw
    have e := fw.trans fv.symm
    have h := gw.trans gv.symm
    have lv := keep_largest P K hu ho L hl w v T lw e h ov
    exact mem_filter.mpr ⟨stable w qw T tp (fw.trans gw.symm) v e h ov, by simp [key,lv,fv]⟩
  let cut (f g : G → G) (x : G) := if x ∈ T then g x else f x
  have cutK (f g : G → G) : K (cut f g) T = K g T := by
    simp only [hk, Prod.mk.injEq]
    exact ⟨image_congr (fun x hx => if_pos hx),
      image_congr (fun x hx => congrArg (x+·) (if_pos hx))⟩
  let flip := fun w : ((G → G) × (G → G)) × ((G → G) × (G → G)) =>
    ((w.1.1,cut w.1.2 w.2.1),(cut w.2.1 w.1.2,w.2.2))
  have vk (w) (hw : w ∈ C) : T.image w.1 = k.1 := by
    rw [← (facts w hw).2.2.1, hk]
  have hv : k.1.card ≤ T.card := by rw [← vk a ma]; exact card_image_le
  refine le_trans (exchanges C T k.1 Prod.fst Prod.snd ⟨a,ma⟩ nt hv
    (fun w hw j hj => vk w hw ▸ mem_image_of_mem w.1 hj) flip ?_) ?_
  · rintro ⟨w,v⟩ h
    obtain ⟨hw,hv'⟩ := mem_product.mp h
    obtain ⟨_,_,fw,gw⟩ := facts w hw
    obtain ⟨_,_,fv,gv⟩ := facts v hv'
    refine ⟨mem_product.mpr ⟨rep w hw _ fw ((cutK _ _).trans fv) ?_,
      rep v hv' _ ((cutK _ _).trans gw) gv ?_⟩, ?_, ?_⟩
    · intro x hx; simp [flip,cut,hx]
    · intro x hx; simp [flip,cut,hx]
    · have hcut (f g : G → G) : cut (cut f g) (cut g f) = f := by
        funext x; by_cases h : x ∈ T <;> simp [cut,h]
      simp only [flip,hcut]
    · intro j hj; exact ⟨rfl, if_pos hj⟩
  · exact sum_le_sum (fun w _ => sum_le_sum_of_subset tp)

theorem shifted_average [AddCommGroup G] [Fintype G]
    (P : Finset G) (U Q : Finset ((G → G) × (G → G))) (nu : U.Nonempty) (sub : Q ⊆ U)
    (tr : ∀ w ∈ U, ∀ c : G, ((fun x => w.1 (x+c)),w.2) ∈ U)
    (many : ∀ w ∈ U, P.card <
      (univ.filter fun c : G => ((fun x => w.1 (x+c)),w.2) ∈ Q).card)
    (uniq : ∀ w ∈ U, ∀ x ∈ P, ∀ a b,
      w.1 a = w.2 x → w.1 b = w.2 x → a = b) :
    (∑ w ∈ Q, ∑ j ∈ P, if w.1 j = w.2 j then 1 else 0 : ℕ) < Q.card := by
  let move (c : G) (w : (G → G) × (G → G)) := ((fun x => w.1 (x+c)),w.2)
  let common (w : (G → G) × (G → G)) := ∑ j ∈ P, (if w.1 j = w.2 j then 1 else 0 : ℕ)
  let ok (w : (G → G) × (G → G)) : ℕ := if w ∈ Q then 1 else 0
  have inv (c : G) (w : (G → G) × (G → G)) : move (-c) (move c w) = w := by
    simp [move]
  have totals (N : (G → G) × (G → G) → ℕ) :
      ∑ w ∈ U, ∑ c : G, N (move c w) = Fintype.card G * ∑ w ∈ U, N w := by
    rw [sum_comm]
    have h (c : G) (_hc : c ∈ univ) : ∑ w ∈ U, N (move c w) = ∑ w ∈ U, N w := by
      exact sum_bij' (fun w _ => move c w) (fun w _ => move (-c) w)
        (fun w hw => tr w hw c) (fun w hw => tr w hw (-c)) (fun w _ => inv c w)
        (fun w _ => by simpa only [neg_neg] using inv (-c) w) (fun _ _ => rfl)
    rw [sum_const_nat h, card_univ]
  have each (w) (hw : w ∈ U) :
      ∑ c : G, common (move c w) < ∑ c : G, ok (move c w) := by
    refine lt_of_le_of_lt ?_ (show P.card < ∑ c : G, ok (move c w) by
      simpa only [ok,move,sum_boole,Nat.cast_id] using many w hw)
    unfold common
    rw [sum_comm]
    refine le_trans (sum_le_card_nsmul P _ 1 ?_) (by simp)
    intro x hx
    simp only [move,sum_boole,Nat.cast_id]
    refine card_le_one.mpr ?_
    intro c hc d hd
    exact add_left_cancel (uniq w hw x hx (x+c) (x+d) (mem_filter.mp hc).2 (mem_filter.mp hd).2)
  have h := sum_lt_sum_of_nonempty nu each
  rw [totals common,totals ok] at h
  have eq : U.filter (fun w => w ∈ Q) = Q := by
    ext w
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  have okc : ∑ w ∈ U, ok w = Q.card := by simp only [ok,sum_boole,Nat.cast_id,eq]
  rw [okc] at h
  exact lt_of_le_of_lt (sum_le_sum_of_subset (f := common) sub) (Nat.lt_of_mul_lt_mul_left h)

end CommonRows

namespace TwoLayers

open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem many_shifts (P E : Finset G) (a b : G → G)
    (small : (E.card + 1) * P.card < Fintype.card G) :
    P.card < (univ.filter fun c : G => ∀ x ∈ E, a x - c ∉ P.image b).card := by
  let D := (E ×ˢ P).image (fun t => a t.1 - b t.2)
  have size : D.card ≤ E.card * P.card := card_image_le.trans (card_product E P).le
  have sub : Dᶜ ⊆ univ.filter (fun c : G => ∀ x ∈ E, a x - c ∉ P.image b) := by
    intro c hc
    refine mem_filter.mpr ⟨mem_univ c,?_⟩
    intro x hx h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    refine (mem_compl.mp hc) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩)
    simp only [he,sub_sub_cancel]
  apply lt_of_lt_of_le _ (card_le_card sub)
  rw [card_compl]
  rw [add_mul,one_mul] at small
  omega

omit [AddCommGroup G] in
theorem same_counts (T : Finset G) (f g : G → G)
    (sf : (T.image f).card = T.card)
    (eq : T.image f = T.image g) (ho : ∀ x ∉ T, f x = g x) (t : G) :
    (∑ x, if f x = t then 1 else 0 : ℕ) = ∑ x, if g x = t then 1 else 0 := by
  have sg := eq ▸ sf
  let z (x : G) : ℕ := if x = t then 1 else 0
  change (∑ x, z (f x)) = ∑ x, z (g x)
  rw [← sum_add_sum_compl T, ← sum_add_sum_compl T (fun x => z (g x)),
    ← sum_image (f := z) (card_image_iff.mp sf), eq, sum_image (card_image_iff.mp sg)]
  congr 1
  exact sum_congr rfl fun x hx => congrArg z (ho x (mem_compl.mp hx))

omit [AddCommGroup G] [Fintype G] in
theorem image_on (T S : Finset G) (sub : T ⊆ S) (f g : G → G)
    (ht : T.image f = T.image g) (ho : ∀ x ∉ T, f x = g x) :
    S.image f = S.image g := by
  simpa only [union_eq_right.mpr sub] using CommonRows.union_outside T S f g ht ho

variable (P R : Finset G) (L : G → ℕ)
  (z : (G → G) → G → G) (hz : ∀ f x, z f x = x + f x)
  (A : (G → G) → (G → G) → Finset G → Prop)
  (ha : ∀ f g E, A f g E ↔
    (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
    P.image g = R ∧ Set.InjOn (z g) ↑P ∧
    (E.card + 1) * P.card < Fintype.card G ∧
    (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
    Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
    (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f)))

include ha hz in
theorem translate (f g : G → G) (E : Finset G) (h : A f g E) (c : G) :
    ∃ B, A (fun x => f (x+c)) g B ∧
      ((∀ x ∈ E, z f x - c ∉ P.image (z g)) →
      ∀ x ∈ B, z (fun x => f (x+c)) x ∉ P.image (z g)) := by
  let B := E.image (fun x => x-c)
  let F (x : G) := f (x+c)
  have he (x : G) : x ∈ B ↔ x+c ∈ E := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
    · intro hx
      exact mem_image.mpr ⟨x+c,hx,add_sub_cancel_right _ _⟩
  have zo (x : G) : z F x = z f (x+c) - c := by rw [hz,hz]; unfold F; abel
  have hc : B.card = E.card := card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)
  obtain ⟨cf,ig,og,sm,ex,ce,ij,op⟩ := (ha f g E).mp h
  refine ⟨B,(ha F g B).mpr ⟨?_,ig,og,?_,?_,?_,?_,?_⟩,?_⟩
  · intro t
    exact (Equiv.sum_comp (Equiv.addRight c) (fun u => (if f u = t then 1 else 0 : ℕ))).trans (cf t)
  · rwa [hc]
  · exact fun x hx => ex _ ((he x).mp hx)
  · exact fun x hx y hy => ce _ ((he x).mp hx) _ ((he y).mp hy)
  · intro x hx y hy eq
    rw [zo,zo] at eq
    exact add_right_cancel (ij (mem_compl.mpr (mt (he x).mpr (mem_compl.mp hx)))
      (mem_compl.mpr (mt (he y).mpr (mem_compl.mp hy))) (sub_left_inj.mp eq))
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,fy⟩ := op ⟨x+c,(he x).mp hx⟩
    refine ⟨y-c,mem_image_of_mem _ hy,?_⟩
    intro hm
    obtain ⟨a,ma,eq⟩ := mem_image.mp hm
    rw [zo,zo,sub_add_cancel] at eq
    exact fy (mem_image.mpr ⟨a+c,mem_compl.mpr (mt (he a).mpr (mem_compl.mp ma)),sub_left_inj.mp eq⟩)
  · intro ok x hx
    rw [zo]
    exact ok _ ((he x).mp hx)

include ha hz in
theorem replace_rows (hr : R.card = P.card)
    (f g : G → G) (E : Finset G) (h : A f g E)
    (ad : ∀ x ∈ E, z f x ∉ P.image (z g))
    (T : Finset G) (tp : T ⊆ P) (te : T.image f = T.image g)
    (u v : G → G) (fu : T.image f = T.image u) (gv : T.image g = T.image v)
    (fzu : T.image (z f) = T.image (z u)) (gzv : T.image (z g) = T.image (z v))
    (ov : ∀ x ∉ T, f x = u x ∧ g x = v x) :
    A u v E ∧ ∀ x ∈ E, z u x ∉ P.image (z v) := by
  obtain ⟨cf,ig,og,sm,ex,ce,ij,op⟩ := (ha f g E).mp h
  have gt : Set.InjOn g ↑T := (card_image_iff.mp
    (ig ▸ hr : (P.image g).card = P.card)).mono (coe_subset.mpr tp)
  have et (x) (hx : x ∈ E) : x ∉ T := by
    intro ht
    have mem : f x ∈ T.image g := te ▸ mem_image_of_mem f ht
    exact ex x hx (ig ▸ image_mono g tp mem)
  have tc : T ⊆ Eᶜ := fun x hx => mem_compl.mpr (fun he => et x he hx)
  have zo (x) (hx : x ∉ T) : z f x = z u x ∧ z g x = z v x := by
    simp only [hz,(ov x hx).1,(ov x hx).2,and_self]
  have eg := image_on T P tp (z g) (z v) gzv (fun x hx => (zo x hx).2)
  have ef := image_on T Eᶜ tc (z f) (z u) fzu (fun x hx => (zo x hx).1)
  have eq (x) (hx : x ∈ E) : z f x = z u x := (zo x (et x hx)).1
  refine ⟨(ha u v E).mpr ⟨?_,?_,?_,sm,?_,?_,?_,?_⟩,?_⟩
  · intro t
    rw [← same_counts T f u (by rw [te,card_image_of_injOn gt]) fu
      (fun x hx => (ov x hx).1) t, cf]
  · exact (image_on T P tp g v gv (fun x hx => (ov x hx).2)).symm.trans ig
  · rw [← card_image_iff, ← eg, card_image_of_injOn og]
  · intro x hx
    rw [← (ov x (et x hx)).1]; exact ex x hx
  · intro x hx y hy
    rw [← (ov x (et x hx)).1, ← (ov y (et y hy)).1]; exact ce x hx y hy
  · rw [← card_image_iff, ← ef, card_image_of_injOn ij]
  · intro ne
    obtain ⟨y,hy,fy⟩ := op ne
    exact ⟨y,hy,by rw [← ef, ← eq y hy]; exact fy⟩
  · intro x hx
    rw [← eg, ← eq x hx]
    exact ad x hx

include ha hz in
theorem no_region (hr : R.card = P.card)
    (hl : ∀ t ∈ R, L t ≤ 1) (f₀ g₀ : G → G) (E₀ : Finset G) (h₀ : A f₀ g₀ E₀) :
    ∃ f g E, A f g E ∧ (∀ x ∈ E, z f x ∉ P.image (z g)) ∧
      ∀ T ⊆ P, T.Nonempty → T.image f = T.image g → T.image (z f) ≠ T.image (z g) := by
  let U := univ.filter (fun w : (G → G) × (G → G) => ∃ E, A w.1 w.2 E)
  let Q := univ.filter (fun w : (G → G) × (G → G) =>
    ∃ E, A w.1 w.2 E ∧ ∀ x ∈ E, z w.1 x ∉ P.image (z w.2))
  have nu : U.Nonempty := ⟨(f₀,g₀), mem_filter.mpr ⟨mem_univ _, E₀,h₀⟩⟩
  have sub : Q ⊆ U := by
    intro w hw
    obtain ⟨E,h,_⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, E,h⟩
  have bound : (∑ w ∈ Q, ∑ j ∈ P, if w.1 j = w.2 j then 1 else 0 : ℕ) < Q.card := by
    apply CommonRows.shifted_average P U Q nu sub
    · intro w hw c
      obtain ⟨E,h⟩ := (mem_filter.mp hw).2
      obtain ⟨B,hb,_⟩ := translate P R L z hz A ha w.1 w.2 E h c
      exact mem_filter.mpr ⟨mem_univ _,B,hb⟩
    · intro w hw
      obtain ⟨E,h⟩ := (mem_filter.mp hw).2
      have sm := ((ha _ _ _).mp h).2.2.2.1
      refine lt_of_lt_of_le (many_shifts P E (z w.1) (z w.2) sm) (card_le_card ?_)
      intro c hc
      obtain ⟨B,hb,ab⟩ := translate P R L z hz A ha w.1 w.2 E h c
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,B,hb,ab (mem_filter.mp hc).2⟩⟩
    · intro w hw x hx a b h₁ h₂
      obtain ⟨E,h⟩ := (mem_filter.mp hw).2
      obtain ⟨cf,ig,_⟩ := (ha _ _ _).mp h
      have k := hl (w.2 x) (ig ▸ mem_image_of_mem w.2 hx)
      rw [← cf, sum_boole,Nat.cast_id] at k
      exact card_le_one.mp k a (mem_filter.mpr ⟨mem_univ _,h₁⟩)
        b (mem_filter.mpr ⟨mem_univ _,h₂⟩)
  by_contra! contra
  apply (not_le_of_gt bound)
  let K (f : G → G) (T : Finset G) := (T.image f, T.image (z f))
  apply CommonRows.average P Q K
  · intro f T
    exact congrArg (fun u => (T.image f,T.image u)) (funext (hz f))
  · intro w hw
    obtain ⟨E,h,ad⟩ := (mem_filter.mp hw).2
    obtain ⟨T,ht,nt,e₁,e₂⟩ := contra w.1 w.2 E h ad
    exact ⟨T,ht,nt,Prod.ext e₁ e₂⟩
  · intro w hw T tp te v fu gv ov
    obtain ⟨E,h,ad⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,E,replace_rows P R L z hz A ha hr w.1 w.2 E h ad
      T tp (Prod.mk.inj te).1 v.1 v.2 (Prod.mk.inj fu).1 (Prod.mk.inj gv).1
      (Prod.mk.inj fu).2 (Prod.mk.inj gv).2 ov⟩

omit [Fintype G] in
theorem saturation (T : Finset G) (f g : G → G)
    (ig : Set.InjOn g ↑T) (sum : ∑ x ∈ T, f x = ∑ x ∈ T, g x)
    (v : G) (hit : ∀ x ∈ T, g x ≠ v → ∃ y ∈ T, f y = g x) :
    T.image f = T.image g := by
  refine (eq_of_subset_of_card_le (s := T.image g) (t := T.image f) ?_
    (by rw [card_image_of_injOn ig]; exact card_image_le)).symm
  apply image_subset_iff.mpr
  intro i hi
  by_cases he : g i = v
  · have pick (x) : ∃ y, x ∈ T.erase i → y ∈ T ∧ f y = g x := by
      by_cases h : x ∈ T.erase i
      · obtain ⟨ne,mem⟩ := mem_erase.mp h
        obtain ⟨y,hy⟩ := hit x mem (fun e => ne (ig mem hi (e.trans he.symm)))
        exact ⟨y, fun _ => hy⟩
      exact ⟨i,fun hx => (h hx).elim⟩
    choose p hp using pick
    let B := (T.erase i).image p
    have pb : B ⊆ T := image_subset_iff.mpr (fun x hx => (hp x hx).1)
    have ip : Set.InjOn p ↑(T.erase i) := by
      intro x hx y hy e
      exact ig (mem_erase.mp hx).2 (mem_erase.mp hy).2
        ((hp x hx).2.symm.trans ((congrArg f e).trans (hp y hy).2))
    have co : (T \ B).card = 1 := by
      rw [card_sdiff_of_subset pb]
      unfold B
      rw [card_image_of_injOn ip, card_erase_of_mem hi]
      have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
      omega
    obtain ⟨j,hj⟩ := card_eq_one.mp co
    have sumB : ∑ x ∈ B, f x = ∑ x ∈ T.erase i, g x := by
      unfold B
      rw [sum_image ip]
      exact sum_congr rfl fun x hx => (hp x hx).2
    have eq := sum_sdiff (f := f) pb
    rw [hj, sum_singleton, sumB, sum, ← sum_erase_add T g hi, add_comm] at eq
    exact mem_image.mpr ⟨j,(mem_sdiff.mp (show j ∈ T \ B by simp [hj])).1,add_left_cancel eq⟩
  exact mem_image.mpr (hit i hi he)

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem two_colors {I : Type} (Z : I → G) (D : I → Prop)
    (left : ∀ i j, D i → D j → Z i = Z j → i = j)
    (right : ∀ i j, ¬D i → ¬D j → Z i = Z j → i = j) :
    ∀ i j k, j ≠ i → k ≠ i → Z i = Z j → Z i = Z k → j = k := by
  intro i j k ji ki e h
  have aux {a} (ne : a ≠ i) (eq : Z i = Z a) : D a ↔ ¬D i := by
    refine ⟨fun da di => ne (left a i da di eq.symm),?_⟩
    exact fun di => by_contra (fun da => ne (right a i da di eq.symm))
  by_cases hi : D i
  · exact right j k (fun h => (aux ji e).mp h hi) (fun d => (aux ki h).mp d hi)
      (e.symm.trans h)
  exact left j k ((aux ji e).mpr hi) ((aux ki h).mpr hi) (e.symm.trans h)

include ha hz in
theorem small_output (f g : G → G) (E : Finset G) (h : A f g E)
    (ad : ∀ x ∈ E, z f x ∉ P.image (z g)) (Z : G ⊕ ↥P → G)
    (zl : ∀ x, Z (.inl x) = z f x) (zr : ∀ x, Z (.inr x) = z g x) :
    ∀ i j k, j ≠ i → k ≠ i → Z i = Z j → Z i = Z k → j = k := by
  obtain ⟨_,_,og,_,_,ce,ij,_⟩ := (ha f g E).mp h
  let D : G ⊕ ↥P → Prop := Sum.elim (fun x => x ∈ E) (fun _ => True)
  apply two_colors Z D
  · rintro (x|x) (y|y) hx hy he
    · rw [zl,zl,hz,hz,ce x hx y hy] at he
      exact congrArg Sum.inl (add_right_cancel he)
    · rw [zl,zr] at he
      exact (ad x hx (mem_image.mpr ⟨y,y.2,he.symm⟩)).elim
    · rw [zr,zl] at he
      exact (ad y hy (mem_image.mpr ⟨x,x.2,he⟩)).elim
    · rw [zr,zr] at he
      exact congrArg Sum.inr (Subtype.ext (og x.2 y.2 he))
  · rintro (x|x) (y|y) hx hy he
    · rw [zl,zl] at he
      exact congrArg Sum.inl (ij (mem_compl.mpr hx) (mem_compl.mpr hy) he)
    · exact (hy trivial).elim
    · exact (hx trivial).elim
    · exact (hx trivial).elim

include ha hz in
theorem open_edge (hr : R.card = P.card) (v : G) (ht : ∀ t ∈ R, t ≠ v → L t ≠ 0)
    (f g : G → G) (E : Finset G) (h : A f g E)
    (ad : ∀ x ∈ E, z f x ∉ P.image (z g))
    (no : ∀ T ⊆ P, T.Nonempty → T.image f = T.image g → T.image (z f) ≠ T.image (z g))
    (X Y Z : G ⊕ ↥P → G)
    (xl : ∀ x, X (.inl x) = x) (xr : ∀ x, X (.inr x) = x)
    (yl : ∀ x, Y (.inl x) = f x) (yr : ∀ x, Y (.inr x) = g x)
    (zl : ∀ x, Z (.inl x) = z f x) (zr : ∀ x, Z (.inr x) = z g x)
    (S : Finset (G ⊕ ↥P)) (ns : S.Nonempty) :
    ∃ i ∈ S, (∃ j ∉ S, X i = X j) ∨ (∃ j ∉ S, Y i = Y j) ∨
      ∀ j ∈ S, j ≠ i → Z i ≠ Z j := by
  obtain ⟨cf,ig,og,_,_,ce,ij,op⟩ := (ha f g E).mp h
  by_contra fail
  have xclosed (i) (hi : i ∈ S) (j) (eq : X i = X j) : j ∈ S := by
    by_contra hj; exact fail ⟨i,hi,.inl ⟨j,hj,eq⟩⟩
  have yclosed (i) (hi : i ∈ S) (j) (eq : Y i = Y j) : j ∈ S := by
    by_contra hj; exact fail ⟨i,hi,.inr (.inl ⟨j,hj,eq⟩)⟩
  have twin (i) (hi : i ∈ S) : ∃ j ∈ S, j ≠ i ∧ Z i = Z j := by
    by_contra! hn
    exact fail ⟨i,hi,.inr (.inr hn)⟩
  let U := univ.filter (fun x : G => Sum.inl x ∈ S)
  let T := P.filter (fun x => ∃ hx : x ∈ P, Sum.inr (⟨x,hx⟩ : ↥P) ∈ S)
  have ul (x) : x ∈ U ↔ Sum.inl x ∈ S := by simp [U]
  have tr (x : ↥P) : x.val ∈ T ↔ Sum.inr x ∈ S := by simp [T,x.2]
  have tp : T ⊆ P := filter_subset _ _
  have sub : T ⊆ U := by
    intro x hx
    apply (ul x).mpr
    exact xclosed _ ((tr ⟨x,tp hx⟩).mp hx) _ (by rw [xr,xl])
  have reg : U ⊆ Eᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro xe
    obtain ⟨y,ye,uy⟩ := op ⟨x,xe⟩
    have ylS : Sum.inl y ∈ S := yclosed _ ((ul x).mp hx) _ (by rw [yl,yl,ce x xe y ye])
    obtain ⟨j,hj,ne,eq⟩ := twin _ ylS
    cases j with
    | inr b =>
      rw [zl,zr] at eq
      exact ad y ye (mem_image.mpr ⟨b,b.2,eq.symm⟩)
    | inl a =>
      rw [zl,zl] at eq
      by_cases he : a ∈ E
      · rw [hz,hz,ce y ye a he] at eq
        exact ne (congrArg Sum.inl (add_right_cancel eq).symm)
      exact uy (mem_image.mpr ⟨a,mem_compl.mpr he,eq.symm⟩)
  have iu : Set.InjOn (z f) ↑U := ij.mono (coe_subset.mpr reg)
  have jt : Set.InjOn (z g) ↑T := og.mono (coe_subset.mpr tp)
  have oz : U.image (z f) = T.image (z g) := by
    refine Subset.antisymm (image_subset_iff.mpr ?_) (image_subset_iff.mpr ?_)
    · intro x hx
      obtain ⟨j,hj,ne,eq⟩ := twin _ ((ul x).mp hx)
      cases j with
      | inr b =>
        rw [zl,zr] at eq
        exact mem_image.mpr ⟨b,(tr b).mpr hj,eq.symm⟩
      | inl a =>
        rw [zl,zl] at eq
        exact (ne (congrArg Sum.inl (iu hx ((ul a).mpr hj) eq).symm)).elim
    · intro x hx
      let i : ↥P := ⟨x,tp hx⟩
      obtain ⟨j,hj,ne,eq⟩ := twin _ ((tr i).mp hx)
      cases j with
      | inl a =>
        rw [zr,zl] at eq
        exact mem_image.mpr ⟨a,(ul a).mpr hj,eq.symm⟩
      | inr b =>
        rw [zr,zr] at eq
        exact (ne (congrArg Sum.inr (Subtype.ext (og b.2 i.2 eq.symm)))).elim
  have tu : T = U := eq_of_subset_of_card_le sub (by
    rw [← card_image_of_injOn iu,oz,card_image_of_injOn jt])
  have nt : T.Nonempty := by
    obtain ⟨i,hi⟩ := ns
    cases i with
    | inl a => exact ⟨a,tu.symm ▸ (ul a).mpr hi⟩
    | inr b => exact ⟨b,(tr b).mpr hi⟩
  have e : T.image (z f) = T.image (z g) := (congrArg (image (z f)) tu).trans oz
  refine no T tp nt (saturation T f g ?_ ?_ v ?_) e
  · exact (card_image_iff.mp (ig ▸ hr : (P.image g).card = P.card)).mono (coe_subset.mpr tp)
  · have eq := congrArg (fun B : Finset G => ∑ x ∈ B, x) e
    rw [sum_image (iu.mono (coe_subset.mpr sub)), sum_image jt] at eq
    simp only [hz,sum_add_distrib] at eq
    exact add_left_cancel eq
  · intro x hx ne
    have ne' := ht (g x) (ig ▸ mem_image_of_mem g (tp hx)) ne
    rw [← cf,sum_boole,Nat.cast_id] at ne'
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero ne')
    have fy := (mem_filter.mp hy).2
    have ys : Sum.inl y ∈ S :=
      yclosed _ ((tr ⟨x,tp hx⟩).mp hx) _ (by rw [yr,yl,fy])
    exact ⟨y,tu.symm ▸ (ul y).mpr ys,fy⟩

end TwoLayers

namespace PairedLayers

open Finset
open scoped Classical

variable {F G : Type} [Field F] [DecidableEq F] [DecidableEq G]

theorem realize {I : Type} [Fintype I] (v : G → F) (iv : Function.Injective v)
    (X : I → G) (A : Finset F)
    (h : ∀ t, (∑ i, if X i = t then 1 else 0 : ℕ) = (A.filter fun a => a^2 = v t).card) :
    ∃ x : I → F, (∀ a, x a ∈ A) ∧ Function.Injective x ∧ ∀ a, x a ^ 2 = v (X a) := by
  let B (t) := A.filter fun a => a^2 = v t
  have eq (t) : Fintype.card {i // X i = t} = Fintype.card ↥(B t) := by
    rw [Fintype.card_subtype, Fintype.card_coe]
    simpa only [B,sum_boole,Nat.cast_id] using h t
  let e (t) := Fintype.equivOfCardEq (eq t)
  let x (i : I) := (e (X i) ⟨i,rfl⟩).val
  have xm (i) : x i ∈ A ∧ x i ^ 2 = v (X i) := mem_filter.mp (e (X i) ⟨i,rfl⟩).2
  have xe (i t) (h : X i = t) : (e t ⟨i,h⟩).val = x i := by subst t; rfl
  refine ⟨x,fun a => (xm a).1,?_,fun a => (xm a).2⟩
  intro i j h
  have hji := iv ((xm j).2.symm.trans ((congrArg (· ^ 2) h.symm).trans (xm i).2))
  have he : e (X i) ⟨i,rfl⟩ = e (X i) ⟨j,hji⟩ := Subtype.ext (h.trans (xe j _ hji).symm)
  exact congrArg Subtype.val ((e (X i)).injective he)

variable [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem sum_tag (P : Finset G) (a b : G → G)
    (f : G ⊕ ↥P → G) (fl : ∀ x, f (.inl x) = a x)
    (fr : ∀ x, f (.inr x) = b x)
    (ib : Set.InjOn b ↑P) (t : G) :
    (∑ i, if f i = t then 1 else 0 : ℕ) = (∑ x, if a x = t then 1 else 0) +
      (if t ∈ P.image b then 1 else 0) := by
  let d (x : G) : ℕ := if x = t then 1 else 0
  have h : (∑ x : ↥P, d (b x)) = if t ∈ P.image b then 1 else 0 := by
    rw [univ_eq_attach P, sum_attach P (fun x => d (b x)), ← sum_image (f := d) ib]
    exact sum_ite_eq' (P.image b) t (fun _ => 1)
  rw [Fintype.sum_sum_type]
  simp only [fl,fr]
  exact congrArg ((∑ x, d (a x)) + ·) h

set_option maxHeartbeats 900000 in
/-- The two layers can be chosen independently. The larger one may have one
collision if a pair of rows with the same unused label accounts for it,
with one of their outputs unique. -/
theorem combine (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (P R : Finset G) (L : G → ℕ) (d : G)
    (hc : Fintype.card G + P.card = A.card)
    (cx : ∀ t, (A.filter fun a => a^2 = v t).card = 1 + (if t ∈ P then 1 else 0))
    (cy : ∀ t, (B.filter fun a => a^2 = v t).card = L t + (if t ∈ R then 1 else 0))
    (hr : R.card = P.card)
    (hl : ∀ t ∈ R, L t ≤ 1) (ht : ∀ t ∈ R, t ≠ d → L t ≠ 0)
    (f₀ g₀ : G → G) (E₀ : Finset G)
    (h₀ : let f := f₀
          let g := g₀
          let E := E₀
          let z (u : G → G) (x : G) := x + u x
          (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
          P.image g = R ∧ Set.InjOn (z g) ↑P ∧
          (E.card + 1) * P.card < Fintype.card G ∧
          (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
          Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
          (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f))) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  let z (u : G → G) (x : G) := x + u x
  let ok (f g : G → G) (E : Finset G) :=
    (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
    P.image g = R ∧ Set.InjOn (z g) ↑P ∧
    (E.card + 1) * P.card < Fintype.card G ∧
    (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
    Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
    (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f))
  have hz (u : G → G) (x : G) : z u x = x + u x := rfl
  have ha (f g : G → G) (E : Finset G) : ok f g E ↔
      (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
      P.image g = R ∧ Set.InjOn (z g) ↑P ∧
      (E.card + 1) * P.card < Fintype.card G ∧
      (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
      Set.InjOn (z f) ↑(Eᶜ : Finset G) ∧
      (E.Nonempty → ∃ y ∈ E, z f y ∉ Eᶜ.image (z f)) := Iff.rfl
  obtain ⟨f,g,E,h,ad,no⟩ :=
    TwoLayers.no_region P R L z hz ok ha hr hl f₀ g₀ E₀ h₀
  let X : G ⊕ ↥P → G := Sum.elim id Subtype.val
  let Y : G ⊕ ↥P → G := Sum.elim f (fun x => g x)
  let Z (i) := X i + Y i
  have ez (i) : v (X i) * v (Y i) = v (Z i) := (mv _ _).symm
  have sm := TwoLayers.small_output P R L z hz ok ha f g E h ad Z
    (fun _ => rfl) (fun _ => rfl)
  have op := TwoLayers.open_edge P R L z hz ok ha hr d ht f g E h ad no X Y Z
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  refine PairedLift.lift_matching (fun i => v (X i)) (fun i => v (Y i))
    (by rw [Fintype.card_sum,Fintype.card_coe,hc]) ?_ ?_ a0 b0 hn ?_ ?_
  · apply realize v iv X
    intro t
    rw [sum_tag P id id X (fun _ => rfl) (fun _ => rfl) (Set.injOn_id _),cx]
    simp
  · apply realize v iv Y
    intro t
    have ig : Set.InjOn g ↑P := card_image_iff.mp
      (by rw [((ha _ _ _).mp h).2.1,hr])
    rw [sum_tag P f g Y (fun _ => rfl) (fun _ => rfl) ig,cy,
      ((ha _ _ _).mp h).1,((ha _ _ _).mp h).2.1]
  · intro i j k ji ki he₁ he₂
    rw [ez,ez] at he₁ he₂
    exact sm i j k ji ki (iv he₁) (iv he₂)
  · intro S hs
    obtain ⟨i,hi,hu⟩ := op S hs
    refine ⟨i,hi,?_⟩
    rcases hu with ⟨j,hj,e⟩|⟨j,hj,e⟩|hu
    · exact .inl ⟨j,hj,congrArg v e⟩
    · exact .inr (.inl ⟨j,hj,congrArg v e⟩)
    exact .inr (.inr (fun j hj ji e => hu j hj ji (iv ((ez i).symm.trans (e.trans (ez j))))))

end PairedLayers

namespace ReflectedAssignment

open Finset
open scoped Classical

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

/-- Reverse the arrows pointing into the spare position. Cycles disjoint
from that position may be included in the reversal too. -/
theorem reflect_rows (D : Finset I) (P : Finset G) (l x : I → G)
    (hx : ∀ i ∈ D, x i ∈ P) (ix : Set.InjOn x ↑D)
    (iz : Set.InjOn (fun i => x i + l i) ↑D) (s : G) (hs : s ∈ P)
    (un : s ∉ D.image x) (h : G) :
    ∃ y : I → G, (∀ i ∈ D, y i ∈ P) ∧ Set.InjOn y ↑D ∧
      Set.InjOn (fun i => y i + l i) ↑D ∧ ∀ i ∈ D, y i + l i ≠ h-s := by
  let a (i) := h - (x i + l i)
  have ia : Set.InjOn a ↑D := by
    intro i hi j hj eq
    exact iz hi hj (sub_right_inj.mp eq)
  let R (S : Finset I) := ∀ i ∈ S, a i = s ∨ ∃ j ∈ S, a i = x j
  have hu (U V) (ru : R U) (rv : R V) : R (U ∪ V) := by
    intro i hi
    rcases mem_union.mp hi with ui|vi
    · exact (ru i ui).imp_right fun ⟨j,hj,e⟩ => ⟨j,mem_union_left _ hj,e⟩
    exact (rv i vi).imp_right fun ⟨j,hj,e⟩ => ⟨j,mem_union_right _ hj,e⟩
  obtain ⟨W,wd,wr,wm⟩ := CommonRows.maximal D R (by simp [R]) hu
  have out (i) (hi : i ∈ D) (wi : i ∉ W) : a i ≠ s ∧ ∀ j ∈ W, a i ≠ x j := by
    have test (u : a i = s ∨ ∃ j ∈ W, a i = x j) : False := by
      have r : R (insert i W) := by
        intro j hj
        have v := (mem_insert.mp hj).elim (fun h => h.symm ▸ u) (wr j)
        exact v.imp_right fun ⟨k,hk,e⟩ => ⟨k,mem_insert_of_mem hk,e⟩
      exact wi (wm _ (insert_subset hi wd) r (mem_insert_self _ _))
    exact ⟨fun e => test (.inl e), fun j hj e => test (.inr ⟨j,hj,e⟩)⟩
  have cross (i) (wi : i ∈ W) (j) (hj : j ∈ D) (wj : j ∉ W) : a i ≠ x j := by
    intro e
    rcases wr i wi with v|⟨k,hk,v⟩
    · exact un (mem_image.mpr ⟨j,hj,e.symm.trans v⟩)
    exact wj ((ix (wd hk) hj (v.symm.trans e)) ▸ hk)
  let y (i) := if i ∈ W then a i else x i
  have zy (i) : h - (y i + l i) = if i ∈ W then x i else a i := by
    by_cases hi : i ∈ W
    · rw [if_pos hi]
      simp only [y, if_pos hi, a]; abel
    simp [y,hi,a]
  refine ⟨y,?_,?_,?_,?_⟩
  · intro i hi
    by_cases wi : i ∈ W
    · simp only [y,if_pos wi]
      rcases wr i wi with e|⟨j,hj,e⟩
      · exact e.symm ▸ hs
      exact e.symm ▸ hx j (wd hj)
    simpa only [y, if_neg wi] using hx i hi
  · intro i hi j hj e
    by_cases wi : i ∈ W <;> by_cases wj : j ∈ W <;> simp only [y,wi,wj,↓reduceIte] at e
    · exact ia hi hj e
    · exact (cross i wi j hj wj e).elim
    · exact (cross j wj i hi wi e.symm).elim
    exact ix hi hj e
  · intro i hi j hj e
    have eq := congrArg (h - ·) e
    change h - (y i + l i) = h - (y j + l j) at eq
    rw [zy,zy] at eq
    by_cases wi : i ∈ W <;> by_cases wj : j ∈ W <;> simp only [wi,wj,↓reduceIte] at eq
    · exact ix hi hj eq
    · exact ((out j hj wj).2 i wi eq.symm).elim
    · exact ((out i hi wi).2 j wj eq).elim
    exact ia hi hj eq
  · intro i hi e
    have eq := zy i
    rw [e,sub_sub_cancel] at eq
    by_cases wi : i ∈ W
    · rw [if_pos wi] at eq
      exact un (mem_image.mpr ⟨i,hi,eq.symm⟩)
    rw [if_neg wi] at eq
    exact (out i hi wi).1 eq.symm

/-- A list can be assigned injectively with distinct sums when one
position is spare. A specified position can be used for a nonempty list. -/
theorem one_spare (D : Finset I) (l : I → G) (P : Finset G)
    (size : P.card = D.card + 1) (t : G) (ht : t ∈ P) :
    ∃ x : I → G, (∀ i ∈ D, x i ∈ P) ∧ Set.InjOn x ↑D ∧
      Set.InjOn (fun i => x i + l i) ↑D ∧ (D.Nonempty → t ∈ D.image x) := by
  induction D using Finset.induction_on generalizing t P with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a D ha ih =>
    rw [card_insert_of_notMem ha] at size
    have sz : (P.erase t).card = D.card + 1 := by rw [card_erase_of_mem ht]; omega
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (P.erase t).card by omega)
    obtain ⟨x,hx,ix,iz,_⟩ := ih _ sz b hb
    obtain ⟨s,hs,us⟩ := exists_mem_notMem_of_card_lt_card
      (show (D.image x).card < (P.erase t).card by rw [card_image_of_injOn ix,sz]; omega)
    obtain ⟨y,hy,iy,io,un⟩ := reflect_rows D _ l x hx ix iz s hs us (t + l a + s)
    let w (i) := if i = a then t else y i
    have wa : w a = t := if_pos rfl
    have wy (i) (hi : i ∈ D) : w i = y i :=
      if_neg (fun e : i = a => ha (e ▸ hi))
    have ea : a ∉ (↑D : Set I) := ha
    refine ⟨w,?_,?_,?_,fun _ => mem_image.mpr ⟨a,mem_insert_self _ _,wa⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hm
      · rwa [wa]
      rw [wy i hm]
      exact (mem_erase.mp (hy i hm)).2
    · rw [coe_insert,Set.injOn_insert ea]
      refine ⟨iy.congr (fun i hi => (wy i hi).symm),?_⟩
      rintro ⟨i,hi,he⟩
      rw [wa,wy i hi] at he
      exact (mem_erase.mp (hy i hi)).1 he
    · rw [coe_insert,Set.injOn_insert ea]
      refine ⟨io.congr (fun i hi => congrArg (· + l i) (wy i hi).symm),?_⟩
      rintro ⟨i,hi,he⟩
      apply un i hi
      simpa only [wa, wy i hi, add_sub_cancel_right] using he

variable [Fintype G]

theorem fill [Fintype I] (l : I → G) (a : I)
    (size : Fintype.card I = Fintype.card G) :
    ∃ e : I ≃ G, Set.InjOn (fun i => e i + l i) ↑(univ.erase a) := by
  let D := univ.erase a
  have sz : (univ : Finset G).card = D.card + 1 := by
    unfold D
    rw [card_erase_of_mem (mem_univ _),card_univ,card_univ,size]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨x,_,ix,iz,_⟩ := one_spare D l univ sz 0 (mem_univ _)
  obtain ⟨s,_,us⟩ := exists_mem_notMem_of_card_lt_card
    (show (D.image x).card < (univ : Finset G).card by rw [card_image_of_injOn ix,sz]; omega)
  let w (i) := if i = a then s else x i
  have wi : Function.Injective w := by
    intro i j h
    by_cases ia : i = a <;> by_cases ja : j = a <;> simp only [w,ia,ja,↓reduceIte] at h
    · exact ia.trans ja.symm
    · exact (us (mem_image.mpr ⟨j,mem_erase.mpr ⟨ja,mem_univ _⟩,h.symm⟩)).elim
    · exact (us (mem_image.mpr ⟨i,mem_erase.mpr ⟨ia,mem_univ _⟩,h⟩)).elim
    exact ix (mem_erase.mpr ⟨ia,mem_univ _⟩) (mem_erase.mpr ⟨ja,mem_univ _⟩) h
  let e := Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨wi,size⟩)
  refine ⟨e,iz.congr ?_⟩
  intro i hi
  change x i + l i = w i + l i
  simp [w,(mem_erase.mp hi).1]

theorem near_full (L : G → ℕ) (size : ∑ t, L t = Fintype.card G)
    (e : G) (he : 0 < L e) :
    ∃ (f : G → G) (s : G), f s = e ∧
      (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
      (∑ x, f x = ∑ t, L t • t) ∧
      Set.InjOn (fun x => x + f x) ↑(univ.erase s) := by
  let J := (t : G) × Fin (L t)
  let a : J := ⟨e,⟨0,he⟩⟩
  have sz : Fintype.card J = Fintype.card G := by
    simp [J,Fintype.card_sigma,size]
  let l (i : J) := i.1
  obtain ⟨w,hw⟩ := fill l a sz
  let f (x) := l (w.symm x)
  refine ⟨f,w a,by simp [f,l,a],?_,?_,?_⟩
  · intro t
    rw [← w.sum_comp (fun x => (if f x = t then 1 else 0 : ℕ)), Fintype.sum_sigma]
    simp [f,l]
  · rw [← w.sum_comp f,Fintype.sum_sigma]
    simp [f,l]
  · intro x hx y hy eq
    obtain ⟨i,rfl⟩ := w.surjective x
    obtain ⟨j,rfl⟩ := w.surjective y
    simp only [f,w.symm_apply_apply] at eq
    exact congrArg w (hw
      (mem_erase.mpr ⟨fun h => (mem_erase.mp hx).1 (congrArg w h),mem_univ _⟩)
      (mem_erase.mpr ⟨fun h => (mem_erase.mp hy).1 (congrArg w h),mem_univ _⟩) eq)

theorem last_unique (z : G → G) (s : G)
    (ij : Set.InjOn z ↑(univ.erase s)) (hs : ∑ x, z x = ∑ x : G, x) :
    Function.Injective z := by
  let D := univ.erase s
  have sz : (D.image z).card + 1 = Fintype.card G := by
    rw [card_image_of_injOn ij,card_erase_of_mem (mem_univ _),card_univ]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨t,ht⟩ := card_eq_one.mp
    (show (D.image z)ᶜ.card = 1 by rw [card_compl]; omega)
  have he := sum_add_sum_compl (D.image z) id
  rw [ht,sum_singleton,sum_image ij] at he
  simp only [id_eq] at he
  have te : z s = t := add_left_cancel
    ((sum_erase_add univ z (mem_univ s)).trans (hs.trans he.symm))
  rw [← Set.injOn_univ, ← coe_univ, ← insert_erase (mem_univ s),coe_insert,
    Set.injOn_insert (by simp)]
  refine ⟨ij,?_⟩
  rintro ⟨x,hx,eq⟩
  have h : t ∈ (D.image z)ᶜ := by simp [ht]
  exact mem_compl.mp h (mem_image.mpr ⟨x,hx,eq.trans te⟩)

/-- The zero-sum case gives the full displacement theorem. In the small
case we can instead put one occurrence of the exceptional label last. -/
theorem primary (P R : Finset G) (L : G → ℕ)
    (size : ∑ t, L t = Fintype.card G) (lt : P.card < Fintype.card G)
    (cases : (∑ t, L t • t) = 0 ∨
      3 * P.card < Fintype.card G ∧ ∃ e ∉ R, 1 < L e) :
    ∃ (f : G → G) (E : Finset G),
      (∀ t, (∑ x, if f x = t then 1 else 0 : ℕ) = L t) ∧
      (E.card + 1) * P.card < Fintype.card G ∧
      (∀ x ∈ E, f x ∉ R) ∧ (∀ x ∈ E, ∀ y ∈ E, f x = f y) ∧
      Set.InjOn (fun x => x + f x) ↑(Eᶜ : Finset G) ∧
      (E.Nonempty → ∃ y ∈ E, y + f y ∉ Eᶜ.image (fun x => x + f x)) := by
  rcases cases with h|⟨sm,e,he,le⟩
  · obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ t, L t ≠ 0 by rw [size];omega)
    obtain ⟨f,s,_,cf,sf,ij⟩ := near_full L size e (Nat.pos_of_ne_zero ne)
    have i := last_unique (fun x => x + f x) s ij
      (by rw [sum_add_distrib, sf, h, add_zero])
    exact ⟨f,∅,cf,by simpa using lt,by simp,by simp,i.injOn,by simp⟩
  obtain ⟨f,s,fs,cf,_,ij⟩ := near_full L size e (by omega)
  have ex : ∃ t, t ≠ s ∧ f t = e := by
    by_contra! h
    have le' : (univ.filter fun t => f t = e).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      exact (by_contra fun ne => h a ne (mem_filter.mp ha).2 : a = s).trans
        (by_contra fun ne => h b ne (mem_filter.mp hb).2 : b = s).symm
    rw [← cf, sum_boole,Nat.cast_id] at le
    omega
  obtain ⟨t,ne,ft⟩ := ex
  let E : Finset G := {s,t}
  have me (x) (hx : x ∈ E) : f x = e := by
    simp only [E,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have sub : Eᶜ ⊆ univ.erase s := by
    intro x hx
    exact mem_erase.mpr ⟨fun eq => mem_compl.mp hx (by simp [E,eq]),mem_univ _⟩
  refine ⟨f,E,cf,?_,fun x hx => (me x hx).symm ▸ he,
    fun x hx y hy => (me x hx).trans (me y hy).symm,ij.mono (coe_subset.mpr sub),?_⟩
  · simpa [E,ne.symm] using sm
  · intro _
    refine ⟨t,by simp [E],?_⟩
    intro h
    obtain ⟨a,ma,eq⟩ := mem_image.mp h
    have at' := ij (sub ma) (mem_erase.mpr ⟨ne,mem_univ _⟩) eq
    exact mem_compl.mp ma (by simp [E,at'])

end ReflectedAssignment

namespace PairedLayers

open Finset
open scoped Classical

variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem totals (D H R : Finset G) (L : G → ℕ)
    (bal : ∀ t, L t + (if t ∈ R then 1 else 0) + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0)) :
    (∑ t, L t) + R.card + H.card = Fintype.card G + D.card ∧
    (∑ t, L t • t) + (∑ x ∈ R, x) + (∑ x ∈ H, x) = (∑ t : G, t) + ∑ x ∈ D, x := by
  have n (S : Finset G) : (∑ t, if t ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [← sum_filter]; simp
  have z (S : Finset G) : ∑ t, (if t ∈ S then 1 else 0 : ℕ) • t = ∑ t ∈ S, t := by
    simp only [ite_smul, one_smul, zero_smul, ← sum_filter]
    simp
  constructor
  · have h := sum_congr (s₁ := univ) rfl (fun t _ => bal t)
    simpa only [sum_add_distrib,n,sum_const,card_univ,smul_eq_mul,mul_one] using h
  have h := sum_congr (s₁ := univ) rfl (fun t _ => congrArg (fun m : ℕ => m • t) (bal t))
  simpa only [add_smul, one_smul,sum_add_distrib,z] using h

theorem from_secondary
    (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (P D H : Finset G) (lt : P.card < Fintype.card G)
    (hc : Fintype.card G + P.card = A.card)
    (cx : ∀ t, (A.filter fun a => a^2 = v t).card = 1 + (if t ∈ P then 1 else 0))
    (cy : ∀ t, (B.filter fun a => a^2 = v t).card + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0))
    (dh : Disjoint D H) (cd : D.card = P.card + H.card)
    (R : Finset G) (d : G) (hr : R.card = P.card) (rh : Disjoint R H)
    (sh : ∀ t ∈ R, t ≠ d → t ∈ D)
    (bal : (∑ t ∈ R, t) + (∑ t ∈ H, t) = (∑ t : G, t) + ∑ t ∈ D, t ∨
      3 * P.card < Fintype.card G ∧ ∃ e ∈ D, e ∉ R)
    (g : G → G) (ig : P.image g = R) (og : Set.InjOn (fun x => x + g x) ↑P) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  let L (t) := (B.filter fun a => a^2 = v t).card - (if t ∈ R then 1 else 0)
  have ex (t) : (B.filter fun a => a^2 = v t).card = L t + (if t ∈ R then 1 else 0) := by
    unfold L
    have := cy t
    by_cases h : t ∈ R
    · rw [if_neg (disjoint_left.mp rh h)] at this
      rw [if_pos h]; omega
    rw [if_neg h]; omega
  have idn (t) : L t + (if t ∈ R then 1 else 0) + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0) := by rw [← ex,cy]
  obtain ⟨len,sz⟩ := totals D H R L idn
  have ln : ∑ t, L t = Fintype.card G := by omega
  have hl (t) (h : t ∈ R) : L t ≤ 1 := by
    have := idn t
    rw [if_pos h] at this
    split_ifs at this <;> omega
  have ht (t) (h : t ∈ R) (ne : t ≠ d) : L t ≠ 0 := by
    have := idn t
    rw [if_pos h,if_neg (disjoint_left.mp rh h),if_pos (sh t h ne)] at this
    omega
  have hc' : (∑ t, L t • t) = 0 ∨
      3 * P.card < Fintype.card G ∧ ∃ e ∉ R, 1 < L e := by
    rcases bal with h|⟨sm,e,ed,er⟩
    · rw [add_assoc, ← h] at sz
      exact .inl (add_right_cancel (sz.trans (zero_add _).symm))
    have := idn e
    rw [if_neg er, if_neg (disjoint_left.mp dh ed),if_pos ed] at this
    exact .inr ⟨sm,e,er,by omega⟩
  obtain ⟨f,E,cf,ff⟩ := ReflectedAssignment.primary P R L ln lt hc'
  exact combine v iv mv hn A B a0 b0 P R L d hc cx ex hr hl ht f g E ⟨cf,ig,og,ff⟩

theorem small_layer (P D H : Finset G) (pos : P.Nonempty)
    (lt : P.card < Fintype.card G) (dh : Disjoint D H) (cd : D.card = P.card + H.card) :
    ∃ (R : Finset G) (d : G), R.card = P.card ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ d → t ∈ D) ∧ (∃ e ∈ D, e ∉ R) ∧
      ∃ g : G → G, P.image g = R ∧ Set.InjOn (fun x => x + g x) ↑P := by
  rcases H.eq_empty_or_nonempty with h|h
  · subst H
    simp only [card_empty,add_zero] at cd
    obtain ⟨v,_,vd⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset G).card by rw [card_univ,cd]; exact lt)
    obtain ⟨g,gg,gi,go,hv⟩ := ReflectedAssignment.one_spare P id (insert v D)
      (by rw [card_insert_of_notMem vd,cd]) v (mem_insert_self _ _)
    have cr := card_image_of_injOn gi
    refine ⟨P.image g,v,cr,by simp,?_,?_,g,rfl,?_⟩
    · intro t ht ne
      exact (mem_insert.mp ((image_subset_iff.mpr gg) ht)).resolve_left ne
    · by_contra! h
      have eq := eq_of_subset_of_card_le (show D ⊆ P.image g from fun _ hm => h _ hm)
        (by rw [cd,cr])
      exact vd (eq.symm ▸ hv pos)
    simpa only [id_eq, add_comm] using go
  have hc : P.card + 1 ≤ D.card := by have := card_pos.mpr h; omega
  obtain ⟨V,vd,cv⟩ := exists_subset_card_eq hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨g,gg,gi,go,_⟩ := ReflectedAssignment.one_spare P id V cv a ha
  have rd := Subset.trans (image_subset_iff.mpr gg) vd
  have cr := card_image_of_injOn gi
  refine ⟨P.image g,0,cr,Disjoint.mono_left rd dh,fun _ hm _ => rd hm,?_,g,rfl,?_⟩
  · exact exists_mem_notMem_of_card_lt_card (by omega)
  simpa only [id_eq, add_comm] using go

end PairedLayers

namespace SquareProjection

open Finset
open scoped Classical

variable {p M : ℕ} [Fact p.Prime] [NeZero M]

theorem parametrization (hp : p - 1 = 2*M) :
    ∃ v : ZMod M → ZMod p, Function.Injective v ∧ (∀ a b, v (a+b) = v a * v b) ∧
      v 0 = 1 ∧ (∀ x : ZMod p, x ≠ 0 → ∃ t, v t = x^2) ∧
      (∀ t, ∃ x : ZMod p, x ≠ 0 ∧ x^2 = v t) := by
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hu
  have hp' : IsPrimitiveRoot (u : ZMod p) (p-1) := by
    rw [← hu, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have hm : 0 < M := NeZero.pos M
  let r := (u : ZMod p) ^ 2
  have hr : IsPrimitiveRoot r M := hp'.pow (by omega) hp
  let v (t : ZMod M) := r ^ t.val
  refine ⟨v,?_,?_,by simp [v],?_,?_⟩
  · intro a b h
    exact ZMod.val_injective M (hr.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
  · intro a b
    unfold v
    rw [ZMod.val_add, ← pow_add]
    simpa only [← hr.eq_orderOf] using pow_mod_orderOf r (a.val+b.val)
  · intro x hx
    have e : (x^2)^M = 1 := by rw [← pow_mul, ← hp]; exact ZMod.pow_card_sub_one_eq_one hx
    obtain ⟨i,hi,he⟩ := hr.eq_pow_of_pow_eq_one e
    exact ⟨i,by rw [show v i = r^i by simp [v,ZMod.val_natCast_of_lt hi], he]⟩
  · intro t
    refine ⟨(u : ZMod p) ^ t.val,pow_ne_zero _ u.ne_zero,?_⟩
    unfold v r
    rw [← pow_mul,← pow_mul, Nat.mul_comm]

variable {G F : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Field F] [DecidableEq F]

theorem profiles (v : G → F) (iv : Function.Injective v)
    (cov : ∀ x : F, x ≠ 0 → ∃ t, v t = x^2)
    (roots : ∀ t, ∃ x : F, x ≠ 0 ∧ x^2 = v t)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A : Finset F) (a0 : 0 ∉ A) :
    ∃ D H : Finset G, Disjoint D H ∧ Fintype.card G + D.card = A.card + H.card ∧
      (∀ t, (A.filter fun a => a^2 = v t).card + (if t ∈ H then 1 else 0) =
        1 + (if t ∈ D then 1 else 0)) ∧
      (∀ t, t ∈ D ↔ ∃ x ∈ A, -x ∈ A ∧ x^2 = v t) ∧
      ((∀ x : F, x ≠ 0 → x ∈ A ∨ -x ∈ A) → H = ∅) := by
  let Q (t) := A.filter fun a => a^2 = v t
  let H := univ.filter (fun t => (Q t).card = 0)
  let D := univ.filter (fun t => (Q t).card = 2)
  have he (t) : t ∈ H ↔ (Q t).card = 0 := by simp [H]
  have de (t) : t ∈ D ↔ (Q t).card = 2 := by simp [D]
  have hm (x t) : x ∈ Q t ↔ x ∈ A ∧ x^2 = v t := mem_filter
  have sub (x t) (hx : x^2 = v t) : Q t ⊆ {x,-x} := by
    intro a ha
    have e := (hm a t).mp ha
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp (e.2.trans hx.symm)
  have upper (t) : (Q t).card ≤ 2 := by
    obtain ⟨x,nx,hx⟩ := roots t
    exact (card_le_card (sub x t hx)).trans (by simp [Ne.symm (hn x nx)])
  have bal (t) : (Q t).card + (if t ∈ H then 1 else 0) =
      1 + (if t ∈ D then 1 else 0) := by
    have := upper t
    simp only [he,de]
    split_ifs <;> omega
  have sum : ∑ t, (Q t).card = A.card := by
    have c (t) : (Q t).card = ∑ x ∈ A, if x^2 = v t then 1 else 0 := by
      simp only [Q,sum_boole,Nat.cast_id]
    simp_rw [c]
    rw [sum_comm]
    have one (x) (hx : x ∈ A) : (∑ t, if x^2 = v t then 1 else 0 : ℕ) = 1 := by
      obtain ⟨u,eu⟩ := cov x (fun e => a0 (e ▸ hx))
      simp [← eu,iv.eq_iff]
    rw [sum_const_nat one, Nat.mul_one]
  have size := (PairedLayers.totals D H ∅ (fun t => (Q t).card)
    (by simpa only [notMem_empty,↓reduceIte,add_zero] using bal)).1
  rw [card_empty, add_zero, sum] at size
  refine ⟨D,H,?_,size.symm,bal,?_,?_⟩
  · intro S sd sh t ht
    have := (de t).mp (sd ht)
    have := (he t).mp (sh ht)
    omega
  · intro t
    rw [de]
    constructor
    · intro ct
      obtain ⟨x,nx,hx⟩ := roots t
      have eq : Q t = {x,-x} :=
        eq_of_subset_of_card_le (sub x t hx) (by simp [ct,Ne.symm (hn x nx)])
      exact ⟨x,((hm x t).mp (by simp [eq])).1,((hm (-x) t).mp (by simp [eq])).1,hx⟩
    rintro ⟨x,ma,mb,hx⟩
    have eq : Q t = {x,-x} := by
      refine Subset.antisymm (sub x t hx) ?_
      intro y hy
      rcases mem_insert.mp hy with rfl|e
      · exact (hm _ _).mpr ⟨ma,hx⟩
      rw [mem_singleton] at e
      exact (hm _ _).mpr ⟨e.symm ▸ mb,by rw [e,neg_sq,hx]⟩
    have nx : x ≠ 0 := fun h => a0 (h ▸ ma)
    simp [eq,Ne.symm (hn x nx)]
  · intro full
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨x,nx,hx⟩ := roots t
    have pos : (Q t).Nonempty := by
      rcases full x nx with h|h
      · exact ⟨x,(hm x t).mpr ⟨h,hx⟩⟩
      exact ⟨-x,(hm (-x) t).mpr ⟨h,by rw [neg_sq,hx]⟩⟩
    exact (card_pos.mpr pos).ne' ((he t).mp ht)
theorem reverse_match {A B : Finset F} (hc : A.card = B.card)
    (h : ∃ f : F → F, (∀ a ∈ B, f a ∈ A) ∧ Set.InjOn f B ∧ Set.InjOn (fun a => a * f a) B) :
    ∃ f : F → F, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧ Set.InjOn (fun a => a * f a) A := by
  obtain ⟨b,hb,bi,bp⟩ := h
  have he : B.image b = A := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hb) ?_
    rw [hc, card_image_of_injOn bi]
  have hm (x : F) (hx : x ∈ A) : ∃ t ∈ B, b t = x := by
    apply mem_image.mp
    rwa [he]
  choose t ht hv using hm
  let f (x) := if h : x ∈ A then t x h else 0
  have ft (x) (hx : x ∈ A) : f x ∈ B := by rw [show f x = _ from dif_pos hx]; apply ht
  have bf (x) (hx : x ∈ A) : b (f x) = x := by simp [f,hx,hv]
  have fi : Set.InjOn f A :=
    fun x hx y hy h => (bf x hx).symm.trans ((congrArg b h).trans (bf y hy))
  refine ⟨f,ft,fi,?_⟩
  intro x hx y hy he
  apply fi hx hy
  apply bp (ft x hx) (ft y hy)
  dsimp only
  rw [bf x hx,bf y hy,mul_comm (f x),mul_comm (f y)]
  exact he


theorem dense (v : G → F) (iv : Function.Injective v) (mv : ∀ a b, v (a+b) = v a * v b)
    (cov : ∀ x : F, x ≠ 0 → ∃ t, v t = x^2)
    (roots : ∀ t, ∃ x : F, x ≠ 0 ∧ x^2 = v t)
    (hn : ∀ x : F, x ≠ 0 → -x ≠ x) (A B : Finset F) (a0 : 0 ∉ A) (b0 : 0 ∉ B)
    (d : ℕ) (ca : A.card = Fintype.card G + d) (cb : B.card = A.card)
    (pos : 0 < d) (lt : d < Fintype.card G)
    (full : ∀ x : F, x ≠ 0 → x ∈ B ∨ -x ∈ B)
    (sm : 3*d < Fintype.card G) :
    ∃ e : F → F, (∀ a ∈ A, e a ∈ B) ∧ Set.InjOn e A ∧ Set.InjOn (fun a => a * e a) A := by
  obtain ⟨D,H,dh,cd,cy,_,_⟩ := profiles v iv cov roots hn A a0
  obtain ⟨P,J,_,cp,cx,_,emp⟩ := profiles v iv cov roots hn B b0
  have js := emp full
  subst J
  simp only [notMem_empty,↓reduceIte,card_empty,add_zero] at cx cp
  have pd : P.card = d := by omega
  apply reverse_match cb.symm
  obtain ⟨R,a,hr,rh,sh,extra,g,ig,og⟩ := PairedLayers.small_layer P D H
    (card_pos.mp (by omega)) (by omega) dh (by omega)
  exact PairedLayers.from_secondary v iv mv hn B A b0 a0 P D H (by omega)
    cp cx cy dh (by omega) R a hr rh sh (.inr ⟨by omega,extra⟩) g ig og

end SquareProjection

namespace PowerMatching

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- A non-optimal two-row exchange would increase the sum of the weights. -/
theorem exchange (w : ι → ι → ℕ) (σ : Equiv.Perm ι)
    (h : ∀ τ : Equiv.Perm ι, ∑ i, w i (τ i) ≤ ∑ i, w i (σ i))
    {i j : ι} (hij : i ≠ j) :
    w i (σ j) ≤ w i (σ i) + w j (σ j) := by
  let τ := (Equiv.swap i j).trans σ
  have e : ∑ k ∈ (univ.erase i).erase j, w k (τ k) =
      ∑ k ∈ (univ.erase i).erase j, w k (σ k) := by
    refine sum_congr rfl fun k hk => ?_
    have hj := (mem_erase.mp hk).1
    have hi := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have z := h τ
  have decomp (π : Equiv.Perm ι) :
      ∑ k, w k (π k) =
        (∑ k ∈ (univ.erase i).erase j, w k (π k)) + w j (π j) + w i (π i) := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      sum_erase_add _ _ (mem_univ i)]
  rw [decomp τ, decomp σ, e, show τ i = σ j by simp [τ]] at z
  omega

/-- If two optimal matchings differ, both value lists on the rows where
they differ would have to have the larger maximum. -/
theorem unique_best (c : ι → ι → ℕ)
    (hr : ∀ i, Function.Injective (c i))
    (hc : ∀ j, Function.Injective (fun i => c i j)) :
    ∃ σ : Equiv.Perm ι, ∀ τ : Equiv.Perm ι,
      (∑ i, (3:ℕ) ^ c i (τ i)) = (∑ i, (3:ℕ) ^ c i (σ i)) ↔ τ = σ := by
  let w := fun i j => (3:ℕ) ^ c i j
  let val (π : Equiv.Perm ι) := ∑ i, w i (π i)
  obtain ⟨σ, _, hσ⟩ := exists_max_image univ val univ_nonempty
  have up (π ρ : Equiv.Perm ι) (hπ : ∀ ν, val ν ≤ val π)
      (i : ι) (hi : π i ≠ ρ i) :
      ∃ j, π j ≠ ρ j ∧ c i (ρ i) < c j (π j) := by
    obtain ⟨j, hj⟩ := π.surjective (ρ i)
    have hij : i ≠ j := by rintro rfl; exact hi hj
    have ne : π j ≠ ρ j := fun h => hij (ρ.injective (hj.symm.trans h))
    have L := exchange w π hπ hij
    rcases lt_or_ge (c i (ρ i)) (c i (π i)) with u | u
    · exact ⟨i, hi, u⟩
    rcases lt_or_ge (c i (ρ i)) (c j (π j)) with v | v
    · exact ⟨j, ne, v⟩
    have u' : c i (π i) < c i (ρ i) := lt_of_le_of_ne u (fun e => hi (hr i e))
    have v' : c j (π j) < c i (ρ i) := lt_of_le_of_ne v (by
      rw [hj]; exact fun e => hij.symm (hc _ e))
    have tri (a b : ℕ) (h : a < b) : 3^a * 3 ≤ (3:ℕ)^b := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    have l1 := tri _ _ u'
    have l2 := tri _ _ v'
    have hpos : 0 < (3:ℕ)^c i (ρ i) := by positivity
    change 3 ^ c i (π j) ≤ 3 ^ c i (π i) + 3 ^ c j (π j) at L
    rw [hj] at L l2
    omega
  refine ⟨σ, fun τ => ⟨fun h => ?_, by rintro rfl; rfl⟩⟩
  change val τ = val σ at h
  by_contra ht
  let D := univ.filter (fun i => σ i ≠ τ i)
  have dn : D.Nonempty := by
    by_contra hd
    apply ht
    ext i
    exact Eq.symm (of_not_not fun h' => hd ⟨i, mem_filter.mpr ⟨mem_univ _, h'⟩⟩)
  obtain ⟨i, hi, hm⟩ := exists_max_image D (fun k => c k (σ k)) dn
  obtain ⟨j, hj, hj'⟩ := up τ σ (fun ν => (hσ ν (mem_univ ν)).trans h.ge)
    i (mem_filter.mp hi).2.symm
  obtain ⟨k, hk, hk'⟩ := up σ τ (fun ν => hσ ν (mem_univ ν)) j hj.symm
  exact (hm k (mem_filter.mpr ⟨mem_univ _, hk⟩)).not_gt (hj'.trans hk')


/-- Off-diagonal orbits of an involution contribute zero in characteristic two. -/
theorem sum_fixed {α : Type} [Fintype α] [DecidableEq α] (c : α → ZMod 2)
    (u : α → α) (hi : Function.Involutive u) (hs : ∀ i, c (u i) = c i) :
    ∑ i, c i = ∑ i ∈ univ.filter (fun i => u i = i), c i := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => u i = i)]
  suffices hh : ∑ i ∈ univ.filter (fun i => ¬u i = i), c i = 0 by rw [hh, add_zero]
  apply sum_involution (fun i _ => u i)
  · intro i _
    rw [hs, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro i hi _
    exact (mem_filter.mp hi).2
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _, fun he =>
      (mem_filter.mp h).2 (hi.injective he)⟩
  · intro i _
    exact hi i

/-- The diagonal Latin condition suffices. For each permutation without
a rainbow transversal, swap the second permutation at a duplicated output. -/
theorem rainbow {β : Type} (a : ι → ι → β) (act : β → ι → ℕ)
    (sym : ∀ i j k, act (a i j) k = act (a i k) j)
    (hr : ∀ i, Function.Injective fun j => act (a i j) j)
    (hc : ∀ j, Function.Injective fun i => act (a i j) j) :
    ∃ σ : Equiv.Perm ι, Function.Injective (fun i => a i (σ i)) := by
  obtain ⟨π, hπ⟩ := unique_best (fun i j => act (a i j) j) hr hc
  let value (σ τ : Equiv.Perm ι) := ∑ i, (3:ℕ) ^ act (a i (σ i)) (τ i)
  let score (σ τ : Equiv.Perm ι) : ZMod 2 := if value σ τ = value π π then 1 else 0
  have one : ∑ σ, ∑ τ, score σ τ = 1 := by
    let sw : Equiv.Perm ι × Equiv.Perm ι → Equiv.Perm ι × Equiv.Perm ι := Prod.swap
    let F (z : Equiv.Perm ι × Equiv.Perm ι) := score z.1 z.2
    have H := sum_fixed F sw (by rintro ⟨x,y⟩; rfl) (by
      rintro ⟨x,y⟩
      have hv : value y x = value x y := sum_congr rfl fun i _ =>
        congrArg (fun e => (3:ℕ)^e) (sym i _ _)
      change score y x = score x y
      simp only [score, hv])
    rw [← Fintype.sum_prod_type']
    change ∑ z, F z = _
    rw [H]
    rw [sum_eq_single (π,π)]
    · simp [F, score]
    · rintro ⟨x,y⟩ hxy hne
      have he : y = x := congrArg Prod.fst (mem_filter.mp hxy).2
      subst y
      change score x x = 0
      apply if_neg
      intro hx
      exact hne (by rw [(hπ x).mp hx])
    · simp [sw]
  by_contra! h
  have zero (σ : Equiv.Perm ι) : ∑ τ, score σ τ = 0 := by
    have hn := h σ
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hc',hij⟩ := hn
    let z := Equiv.swap i j
    let T (τ : Equiv.Perm ι) := z.trans τ
    have hh := sum_fixed (score σ) T (by
      intro τ
      ext k
      simp [T, z]) (by
      intro τ
      have hv : value σ (T τ) = value σ τ := by
        refine Fintype.sum_equiv z _ _ fun k => ?_
        change (3:ℕ) ^ act (a k (σ k)) (τ (z k)) =
          3 ^ act (a (z k) (σ (z k))) (τ (z k))
        have he : a k (σ k) = a (z k) (σ (z k)) := by
          by_cases hki : k = i
          · subst k; simpa [z] using hc'
          by_cases hkj : k = j
          · subst k; simpa [z] using hc'.symm
          simp [z, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [he]
      simp only [score,hv])
    rw [hh]
    have em : (univ.filter fun τ => T τ = τ) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun τ ht => hij ?_
      apply τ.injective
      simpa [T,z] using (DFunLike.congr_fun (mem_filter.mp ht).2 i).symm
    rw [em, sum_empty]
  simp [zero] at one


-- Three lemmas by @ethduke, from reductions/arxiv-1811.10503.R2.lean
-- https://github.com/lefttosolve2/open-math-agents/pull/21739
section Torsion

variable {G : Type} [Group G]

/-- An exponent `1 ≤ r ≤ n` is prime to the order of every element. -/
lemma coprime_of_noSmall {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1))
    (x : G) (hx : orderOf x ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    r.Coprime (orderOf x) := by
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hpr : p ∣ r := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpo : p ∣ orderOf x := hpd.trans (Nat.gcd_dvd_right _ _)
  apply hG (x ^ (orderOf x / p))
  rw [orderOf_pow_orderOf_div hx hpo, Finset.mem_Icc]
  exact ⟨hp.two_le, (Nat.le_of_dvd (by omega) hpr).trans (by omega)⟩

lemma zpowers_pow_eq {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1))
    (x : G) (hx : orderOf x ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Subgroup.zpowers (x ^ r) = Subgroup.zpowers x := by
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) r
  · rw [Subgroup.zpowers_le]
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (coprime_of_noSmall hG x hx hr hrn)
    have hmem : (x ^ r) ^ m ∈ Subgroup.zpowers (x ^ r) :=
      Subgroup.pow_mem _ (Subgroup.mem_zpowers (x ^ r)) m
    rwa [hm] at hmem

/-- Two elements of finite order collide only inside one cyclic subgroup. -/
lemma collide {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {x y : G}
    (hx : orderOf x ≠ 0) (hy : orderOf y ≠ 0) {r s : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hs : 1 ≤ s) (hsn : s ≤ n) (h : x ^ r = y ^ s) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  rw [← zpowers_pow_eq hG x hx hr hrn, ← zpowers_pow_eq hG y hy hs hsn, h]
end Torsion

variable {G : Type} [Group G] [Finite G] {n : ℕ}

theorem cancel_power (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {k : ℕ}
    (hk : 1 ≤ k) (hle : k ≤ n) {x y : G} (h : x^k = y^k) : x = y := by
  obtain ⟨d,hd⟩ := exists_pow_eq_self_of_coprime
    (coprime_of_noSmall hG y (orderOf_pos y).ne' hk hle)
  have hc : Commute x y := by
    conv_rhs => rw [← hd, ← h]
    exact ((Commute.refl x).pow_right k).pow_right d
  have he : (x / y)^k = 1 := by
    rw [div_eq_mul_inv, hc.inv_right.mul_pow, inv_pow, h, mul_inv_cancel]
  have zd := Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one he)
  have no := hG (x/y)
  rw [mem_Icc] at no
  have pos := orderOf_pos (x/y)
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (by omega))

theorem square_collision (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {x : G}
    (hx : x ≠ 1) {i j : ℕ} (hi : i < j) (hj : j ≤ n)
    (he : (x^i)^i = (x^j)^j) : orderOf x = i+j := by
  have diff : (x^(i+j))^(j-i) = (1:G)^(j-i) := by
    rw [← pow_mul,one_pow]
    rw [← pow_mul, ← pow_mul] at he
    apply mul_left_cancel (a := x^(i*i))
    have hj' := Nat.sub_add_cancel hi.le
    rw [← pow_add, mul_one, show i*i+(i+j)*(j-i) = j*j by
      have q := congrArg (fun u => (i+j)*u) hj'
      nlinarith only [q], he]
  have hd := orderOf_dvd_of_pow_eq_one (cancel_power hG (by omega) (by omega) diff)
  have nos := hG x
  rw [mem_Icc] at nos
  have pos := orderOf_pos x
  have ne : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  obtain ⟨k, hk⟩ := hd
  rcases k with _ | _ | k
  · simp at hk; omega
  · simpa using hk.symm
  · have h2 : orderOf x * 2 ≤ i+j := by
      rw [hk]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Assign powers in one block. It is enough to exclude pairs of exponents
whose sum equals the order of a row. -/
theorem square_assign (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1))
    (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1) (E : Finset ℕ) (hes : E ⊆ Icc 1 n)
    (hc : A.card = E.card) (hfree : ∀ x ∈ A, ∀ i ∈ E, ∀ j ∈ E, orderOf x ≠ i+j) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  let _ := Fintype.ofFinite G
  let u := equivOfCardEq hc
  let b (i : A) := (u i).val
  let d (x : G) := ((Fintype.equivFin G) x).val
  have dn : Function.Injective d := fun _ _ h => (Fintype.equivFin G).injective (Fin.ext h)
  have hb (i : A) : b i ∈ E := (u i).property
  have bl (i : A) := mem_Icc.mp (hes (hb i))
  have bn : Function.Injective b := fun _ _ h => u.injective (Subtype.ext h)
  have hr (x : A) : Function.Injective (fun j => d ((x.val^b j)^b j)) := by
    intro i j h
    have eq := dn h
    apply bn
    rcases lt_trichotomy (b i) (b j) with lt | t | gt
    · exact (hfree _ x.property _ (hb i) _ (hb j)
        (square_collision hG (ha _ x.property) lt (bl j).2 eq)).elim
    · exact t
    · exact (hfree _ x.property _ (hb j) _ (hb i)
        (square_collision hG (ha _ x.property) gt (bl i).2 eq.symm)).elim
  have hcol (j : A) : Function.Injective (fun i : A => d ((i.val^b j)^b j)) := by
    intro x y he
    have ht {x y : G} (e : x^b j = y^b j) := cancel_power hG (bl j).1 (bl j).2 e
    exact Subtype.ext (ht (ht (dn he)))
  obtain ⟨σ, hσ⟩ := rainbow (fun i j : A => i.val^b j) (fun x k => d (x^b k))
    (by intro i j k; rw [← pow_mul, ← pow_mul, mul_comm]) hr hcol
  let e (x : G) : ℕ := if h : x ∈ A then b (σ ⟨x,h⟩) else 0
  have ev (x : G) (h : x ∈ A) : e x = b (σ ⟨x,h⟩) := dif_pos h
  refine ⟨e, fun x hx => by rw [ev x hx]; apply hb, ?_, ?_⟩
  · intro x hx y hy he
    rw [ev x hx, ev y hy] at he
    exact congrArg Subtype.val (σ.injective (bn he))
  · intro x hx y hy he
    change x ^ e x = y ^ e y at he
    rw [ev x hx, ev y hy] at he
    exact congrArg Subtype.val (hσ (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)


theorem order_large (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {x : G}
    (hx : x ≠ 1) : n+2 ≤ orderOf x := by
  have h := hG x
  rw [mem_Icc] at h
  have he : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have hpos := orderOf_pos x
  omega

theorem order_odd (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (x : G) : orderOf x % 2 = 1 := by
  by_contra ht
  have hd : 2 ∣ orderOf x := by omega
  apply hG (x^(orderOf x / 2))
  rw [orderOf_pow_orderOf_div (orderOf_pos x).ne' hd, mem_Icc]
  omega

theorem small_prime (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {x : G}
    (hx : x ≠ 1) (hs : orderOf x ≤ 2*n) : (orderOf x).Prime := by
  have hl := order_large hG hx
  refine Nat.prime_def_lt.mpr ⟨by omega, fun m hm hd => ?_⟩
  have hp := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
  have h := hG (x^(orderOf x / m))
  rw [hp, mem_Icc] at h
  obtain ⟨j,hj⟩ := hd
  have hj' : 2 ≤ j := by
    rcases j with _ | _ | j
    · rw [Nat.mul_zero] at hj; omega
    · rw [Nat.mul_one] at hj; omega
    · omega
  have hm' := Nat.mul_le_mul_left m hj'
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ⟨j,hj⟩ (orderOf_pos x))
  omega

omit [Finite G] in
/-- Transfer to the additive coordinates of a single cyclic class. -/
theorem cyclic_assign (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1) (g : G)
    (hz : ∀ x ∈ A, Subgroup.zpowers x = Subgroup.zpowers g)
    (E : Finset ℕ) (h : ∀ S : Finset (ZMod (orderOf g)), S.card = A.card → 0 ∉ S →
      ∃ e : ZMod (orderOf g) → ℕ, (∀ x ∈ S, e x ∈ E) ∧ Set.InjOn e S ∧
        Set.InjOn (fun x => x * (e x : ZMod (orderOf g))) S) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  have hh (x : G) : ∃ z : ℤ, x ∈ A → g ^ z = x := by
    by_cases hx : x ∈ A
    · have hmem : x ∈ Subgroup.zpowers g := hz x hx ▸ Subgroup.mem_zpowers x
      obtain ⟨z,hz'⟩ := Subgroup.mem_zpowers_iff.mp hmem
      exact ⟨z, fun _ => hz'⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose z hz' using hh
  let L (x : G) := (z x : ZMod (orderOf g))
  have eq (s t : ℤ) : (s : ZMod (orderOf g)) = t ↔ g^s = g^t := by
    rw [ZMod.intCast_eq_intCast_iff, zpow_eq_zpow_iff_modEq]
  have hi : Set.InjOn L A := by
    intro x hx y hy he
    simpa only [hz' x hx, hz' y hy] using (eq _ _).mp he
  have hn : 0 ∉ A.image L := by
    intro h0
    obtain ⟨x,hx,he⟩ := mem_image.mp h0
    apply ha x hx
    rw [← hz' x hx, ← zpow_zero g, ← eq]
    simpa [L] using he
  obtain ⟨e,he,hinj,hm⟩ := h (A.image L) (card_image_of_injOn hi) hn
  have hL (x) (hx : x ∈ A) := mem_image_of_mem L hx
  refine ⟨fun x => e (L x), fun x hx => he _ (hL x hx), ?_, ?_⟩
  · exact fun x hx y hy h => hi hx hy (hinj (hL x hx) (hL y hy) h)
  intro x hx y hy heq
  apply hi hx hy
  apply hm (hL x hx) (hL y hy)
  have he' : g^(z x * (e (L x) : ℤ)) = g^(z y * (e (L y) : ℤ)) := by
    simpa only [zpow_mul, zpow_natCast, hz' x hx, hz' y hy] using heq
  simpa only [L, Int.cast_mul, Int.cast_natCast] using (eq _ _).mpr he'

/-- Blocks from distinct cyclic classes can be matched independently. -/
theorem glue (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {A B : Finset G}
    (hne : ∀ x ∈ A, ∀ y ∈ B, Subgroup.zpowers x ≠ Subgroup.zpowers y)
    {E F : Finset ℕ} (hE : E ⊆ Icc 1 n) (hF : F ⊆ Icc 1 n) (hd : Disjoint E F)
    (hu : ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A)
    (hv : ∃ e : G → ℕ, (∀ x ∈ B, e x ∈ F) ∧ Set.InjOn e B ∧ Set.InjOn (fun x => x ^ e x) B) :
    ∃ e : G → ℕ, (∀ x ∈ A ∪ B, e x ∈ E ∪ F) ∧ Set.InjOn e ↑(A ∪ B) ∧
      Set.InjOn (fun x => x ^ e x) ↑(A ∪ B) := by
  obtain ⟨f,hf,fi,fp⟩ := hu
  obtain ⟨g,hg,gi,gp⟩ := hv
  let e (x : G) := if x ∈ A then f x else g x
  have ea (x) (hx : x ∈ A) : e x = f x := if_pos hx
  have eb (x) (hx : x ∈ B) : e x = g x :=
    if_neg fun ht => hne x ht x hx rfl
  have neq (x) (hx : x ∈ A) (y) (hy : y ∈ B) : f x ≠ g y :=
    fun h => disjoint_left.mp hd (hf _ hx) (h.symm ▸ hg _ hy)
  have np (x) (hx : x ∈ A) (y) (hy : y ∈ B) : x ^ f x ≠ y ^ g y := by
    obtain ⟨a,b⟩ := mem_Icc.mp (hE (hf x hx))
    obtain ⟨c,d⟩ := mem_Icc.mp (hF (hg y hy))
    exact fun h => hne x hx y hy
      (collide hG (orderOf_pos x).ne' (orderOf_pos y).ne' a b c d h)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ha | hb
    · rw [ea x ha]; exact mem_union_left _ (hf x ha)
    · rw [eb x hb]; exact mem_union_right _ (hg x hb)
  · intro x hx y hy h
    change e x = e y at h
    rcases mem_union.mp hx with a | b <;> rcases mem_union.mp hy with c | d
    · rw [ea x a, ea y c] at h; exact fi a c h
    · rw [ea x a, eb y d] at h; exact (neq x a y d h).elim
    · rw [eb x b, ea y c] at h; exact (neq y c x b h.symm).elim
    · rw [eb x b, eb y d] at h; exact gi b d h
  · intro x hx y hy h
    change x ^ e x = y ^ e y at h
    rcases mem_union.mp hx with a | b <;> rcases mem_union.mp hy with c | d
    · rw [ea x a, ea y c] at h; exact fp a c h
    · rw [ea x a, eb y d] at h; exact (np x a y d h).elim
    · rw [eb x b, ea y c] at h; exact (np y c x b h.symm).elim
    · rw [eb x b, eb y d] at h; exact gp b d h

/-- The first r even and the first s odd positive exponents. -/
theorem mem_low {r s i : ℕ} : i ∈ (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)) ↔
    1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2*r) ∨ (i % 2 = 1 ∧ i ≤ 2*s)) := by
  simp only [mem_union,mem_image,mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
  · rintro ⟨h,hh | hh⟩
    · exact .inl ⟨i/2-1, by omega, by omega⟩
    · exact .inr ⟨i/2, by omega, by omega⟩

theorem card_low (r s : ℕ) : (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)).card = r+s := by
  have hd : Disjoint ((range r).image fun i => 2*i+2)
      ((range s).image fun i => 2*i+1) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨x, _, he⟩ := mem_image.mp hi
    obtain ⟨y, _, hf⟩ := mem_image.mp hj
    omega
  rw [card_union_of_disjoint hd, card_image_of_injective, card_image_of_injective,
    card_range, card_range] <;> intro i j h <;> dsimp only at h <;> omega

theorem card_high (a b : ℕ) :
    ((range a).image (fun i => 2*i+b)).card = a := by
  rw [card_image_of_injective, card_range]
  intro i j h
  dsimp only at h
  omega

theorem parity_assign (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1) (E : Finset ℕ) (hes : E ⊆ Icc 1 n)
    (hc : A.card = E.card) (v : ℕ) (hp : ∀ i ∈ E, i%2 = v) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  refine square_assign hG A ha E hes hc fun x _ i hi j hj => ?_
  have h := order_odd hG hn x
  have h1 := hp i hi
  have h2 := hp j hj
  omega

/-- Choose a boundary in a list of cyclic classes. The small side contains
at most half the elements. If one class is dense in its cyclic group,
put all other classes on the small side. -/
theorem boundary (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (hc : A.card = n) (ha : ∀ x ∈ A, x ≠ 1) :
    ∃ (X : Finset G) (g : G), X ⊆ A ∧ g ∈ A ∧ g ∉ X ∧
      (∀ x ∈ X, ∀ y ∈ A, Subgroup.zpowers x = Subgroup.zpowers y → y ∈ X) ∧
      X.card ≤ n / 2 ∧
      let U := A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g
      n / 2 < X.card + U.card ∧
        ((∀ x ∈ U, 2 * U.card < orderOf x) ∨ X.card + U.card = n) := by
  let C (g : G) := A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g
  have Csub (g : G) : C g ⊆ A := filter_subset _ _
  by_cases hd : ∃ g ∈ A, orderOf g ≤ 2 * (C g).card
  · obtain ⟨g,hg,hlt⟩ := hd
    have hc' : (A \ C g).card = n - (C g).card := by
      rw [card_sdiff_of_subset (Csub g),hc]
    have hle := card_le_card (Csub g)
    have hlg := order_large hG (ha g hg)
    refine ⟨A \ C g, g, sdiff_subset, hg, ?_, ?_, by omega, ?_⟩
    · exact fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hg,rfl⟩)
    · intro x hx y hy he
      refine mem_sdiff.mpr ⟨hy, fun h => (mem_sdiff.mp hx).2 ?_⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he.trans (mem_filter.mp h).2⟩
    change n/2 < (A \ C g).card + (C g).card ∧ (_ ∨ (A \ C g).card + (C g).card = n)
    exact ⟨by omega, .inr (by omega)⟩
  let T := A.powerset.filter fun X => X.card ≤ n/2 ∧
    ∀ x ∈ X, ∀ y ∈ A, Subgroup.zpowers x = Subgroup.zpowers y → y ∈ X
  have hne : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image T card hne
  obtain ⟨hx0,hl,hcl⟩ := mem_filter.mp hX
  have hx := mem_powerset.mp hx0
  have hg : ¬A ⊆ X := fun h => by have := card_le_card h; omega
  obtain ⟨g, hg, ng⟩ := not_subset.mp hg
  refine ⟨X,g,hx,hg,ng,hcl,hl,?_⟩
  have hdj : Disjoint X (C g) := disjoint_left.mpr fun x hx' h =>
    ng (hcl x hx' g hg (mem_filter.mp h).2)
  have hc' := card_union_of_disjoint hdj
  have hpg : 0 < (C g).card := card_pos.mpr ⟨g, mem_filter.mpr ⟨hg,rfl⟩⟩
  constructor
  · change n/2 < X.card + (C g).card
    by_contra! h
    have hm : X ∪ C g ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hx (Csub g)),
        hc'.trans_le h, ?_⟩
      intro x hx' y hy he
      rcases mem_union.mp hx' with h | h
      · exact mem_union_left _ (hcl x h y hy he)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, he.symm.trans (mem_filter.mp h).2⟩)
    have := hmax _ hm
    omega
  · left
    intro x hx'
    obtain ⟨hxa,he⟩ := mem_filter.mp hx'
    have hlt : 2 * (C x).card < orderOf x :=
      lt_of_not_ge fun h => hd ⟨x,hxa,h⟩
    simpa only [C,he] using hlt


/-- The only possible obstruction is a strict majority of one cyclic class,
of prime order less than twice the size of that class. -/
theorem match_blocks (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (hc : A.card = n) (ha : ∀ x ∈ A, x ≠ 1)
    (table : ∀ k p : ℕ, k ≤ n → p.Prime → n+2 ≤ p → p < 2*k →
      ∃ E : Finset ℕ, E.card = k ∧ E ⊆ Icc 1 n ∧
        (∀ i ∈ Icc 1 n, i%2 = 1 → i ∈ E) ∧
        ∀ S : Finset (ZMod p), S.card = k → 0 ∉ S →
          ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈ E) ∧ Set.InjOn e S ∧
            Set.InjOn (fun x => x * (e x : ZMod p)) S) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ Icc 1 n) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  obtain ⟨X,g,hX,hg,ng,cl,hx,hh⟩ := boundary hG hn A hc ha
  let U := A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g
  let Y := A \ (X ∪ U)
  have hu : U ⊆ A := filter_subset _ _
  have hy : Y ⊆ A := sdiff_subset
  have xu : ∀ x ∈ X, ∀ y ∈ U, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h y k he
    exact ng (cl x h g hg (he.trans (mem_filter.mp k).2))
  have xy : ∀ x ∈ X, ∀ y ∈ Y, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h y k he
    exact (mem_sdiff.mp k).2 (mem_union_left _ (cl x h y (hy k) he))
  have yu : ∀ x ∈ Y, ∀ y ∈ U, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h y k he
    exact (mem_sdiff.mp h).2 (mem_union_right _
      (mem_filter.mpr ⟨hy h,he.trans (mem_filter.mp k).2⟩))
  have hdis : Disjoint X U := disjoint_left.mpr fun x h k => xu x h x k rfl
  have hxuc := card_union_of_disjoint hdis
  have hxu : X ∪ U ⊆ A := union_subset hX hu
  have le := card_le_card hxu
  have hs : X.card + U.card + Y.card = n := by
    have := card_sdiff_of_subset hxu
    change X.card + U.card + (A \ (X ∪ U)).card = n
    omega
  have hbud : n/2 < X.card + U.card := hh.1
  let r := n/2 - X.card
  let s := (n+1)/2 - Y.card
  have kr : r+s = U.card := by unfold r s; omega
  have er : r+X.card = n/2 := by unfold r; omega
  have os : s+Y.card = (n+1)/2 := by unfold s; omega
  let E := (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1))
  have low (i : ℕ) (hi : i ∈ E) := mem_low.mp hi
  have ein : E ⊆ Icc 1 n := by
    intro i hi
    have hi' := low i hi
    rw [mem_Icc]
    omega
  have un (x) (hx : x ∈ U) := ha _ (hu hx)
  by_cases hlt : ∀ x ∈ U, 2 * U.card < orderOf x
  · have central := square_assign hG U un E ein (kr.symm.trans (card_low r s).symm)
      (by
        intro x hx i hi j hj
        have ho := order_odd hG hn x
        have hi' := low i hi
        have hj' := low j hj
        have := hlt x hx
        omega)
    let V := (range X.card).image fun i => 2*i+(2*r+2)
    let W := (range Y.card).image fun i => 2*i+(2*s+1)
    have ve (i) (hi : i ∈ V) : i%2 = 0 ∧ 2*r < i ∧ i ∈ Icc 1 n := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [mem_range] at hj
      rw [mem_Icc]
      omega
    have we (i) (hi : i ∈ W) : i%2 = 1 ∧ 2*s < i ∧ i ∈ Icc 1 n := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [mem_range] at hj
      rw [mem_Icc]
      omega
    have vin : V ⊆ Icc 1 n := fun i hi => (ve i hi).2.2
    have win : W ⊆ Icc 1 n := fun i hi => (we i hi).2.2
    have d1 : Disjoint V W := by
      refine disjoint_left.mpr fun i a b => ?_
      have := (ve i a).1
      have := (we i b).1
      omega
    have d2 : Disjoint (V ∪ W) E := by
      refine disjoint_left.mpr fun i a b => ?_
      have hb := low i b
      rcases mem_union.mp a with c | c
      · have := ve i c; omega
      · have := we i c; omega
    have left := parity_assign hG hn X (fun x h => ha x (hX h)) V vin
      (card_high X.card _).symm 0 (fun i h => (ve i h).1)
    have right := parity_assign hG hn Y (fun y h => ha y (hy h)) W win
      (card_high Y.card _).symm 1 (fun i h => (we i h).1)
    have sep : ∀ x ∈ X ∪ Y, ∀ y ∈ U, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
      intro x h
      exact (mem_union.mp h).elim (xu x) (yu x)
    have vw := union_subset vin win
    have res := glue hG sep vw ein d2 (glue hG xy vin win d1 left right) central
    have full : X ∪ Y ∪ U = A := by
      apply Subset.antisymm (union_subset (union_subset hX hy) hu)
      intro x hx'
      by_cases h : x ∈ X ∪ U
      · exact (mem_union.mp h).elim
          (fun a => mem_union_left _ (mem_union_left _ a)) (mem_union_right _)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx',h⟩))
    rw [full] at res
    obtain ⟨e,he,ei,ep⟩ := res
    exact ⟨e,fun x h => union_subset vw ein (he x h),ei,ep⟩
  have full : X.card + U.card = n := hh.2.resolve_left hlt
  push Not at hlt
  obtain ⟨x,hx,le'⟩ := hlt
  have hxg : Subgroup.zpowers x = Subgroup.zpowers g := (mem_filter.mp hx).2
  have hn' := order_odd hG hn x
  have lo := order_large hG (un x hx)
  have pr := small_prime hG (un x hx) (by omega)
  obtain ⟨T,ct,ts,to',tb⟩ := table U.card (orderOf x) (by omega) pr lo (by omega)
  have central := cyclic_assign U un x (fun y hy => (mem_filter.mp hy).2.trans hxg.symm) T tb
  let V := Icc 1 n \ T
  have cv : X.card = V.card := by
    unfold V
    rw [card_sdiff_of_subset ts,ct,Nat.card_Icc]
    omega
  have vs : V ⊆ Icc 1 n := sdiff_subset
  have left := parity_assign hG hn X (fun x h => ha x (hX h)) V vs cv 0 (by
    intro i hi
    have := (mem_sdiff.mp hi).2
    have := mt (to' i (vs hi)) this
    omega)
  have res := glue hG xu vs ts sdiff_disjoint left central
  have eq := eq_of_subset_of_card_le hxu (by omega)
  rw [eq] at res
  obtain ⟨e,he,ei,ep⟩ := res
  exact ⟨e,fun x h => union_subset vs ts (he x h),ei,ep⟩

omit [Finite G] [Group G] in
theorem order_rows {G : Type} [Group G] (A : Finset G) (hc : A.card = n)
    (h : ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ Icc 1 n) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  obtain ⟨e,he,ei,ep⟩ := h
  have eq : A.image e = Icc 1 n := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr he) ?_
    rw [card_image_of_injOn ei,hc,Nat.card_Icc]
    omega
  have get (i : Fin n) : ∃ x ∈ A, e x = i.val+1 := by
    apply mem_image.mp
    rw [eq, mem_Icc]
    omega
  choose a ha heq using get
  have hi : Function.Injective a := by
    intro i j h
    apply Fin.ext
    apply Nat.add_right_cancel (m := 1)
    rw [← heq,← heq,h]
  refine ⟨a,hi,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ha i
    · intro hx
      obtain ⟨h1,h2⟩ := mem_Icc.mp (he x hx)
      let i : Fin n := ⟨e x - 1,by omega⟩
      exact ⟨i,ei (ha i) hx (by rw [heq]; dsimp [i]; omega)⟩
  · intro i j h
    exact hi (ep (ha i) (ha j) (by simpa only [heq] using h))

end PowerMatching

namespace Lift

open Polynomial Finset
open scoped Classical

variable {N k p : ℕ}

/-- Precisely the two determinant consequences used below. -/
def Criterion {R : Type} [CommRing R] (N : ℕ) {k : ℕ} (B : Fin k → R) : Prop :=
  (N + 10 ≤ 2*k ∧ (∑ i, B i) ≠ 0) ∨
    (∏ i, (X - C (B i))).coeff (k/2) ≠ 0 ∨
    (∏ i, (X - C (B i))).coeff ((k+1)/2) ≠ 0

def Matching : Prop :=
  ∀ {k N : ℕ}, k < N → 2 ≤ k → ∀ {A B : Fin k → ℂ},
    Function.Injective A → Function.Injective B →
    (∀ i, A i ^ N = 1) → (∀ i, B i ^ N = 1) → Criterion N B →
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i))

/-- The order-N roots in the two fields specialize through the cyclotomic polynomial. -/
theorem specialize {ζ : ℂ} {g : ZMod p} [Fact p.Prime] (hn : 0 < N)
    (hz : IsPrimitiveRoot ζ N) (hg : IsPrimitiveRoot g N)
    (P : ℤ[X]) (h : aeval ζ P = 0) : aeval g P = 0 := by
  obtain ⟨Q,hq⟩ := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h
  have he : aeval g (cyclotomic N ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hg.isRoot_cyclotomic hn
  rw [hq, ← cyclotomic_eq_minpoly hz hn, map_mul, he, zero_mul]

theorem coeff_aeval {R : Type} [CommRing R] (a : R) (u : Fin k → ℕ) (j : ℕ) :
    aeval a ((∏ i, (X - C ((X : ℤ[X]) ^ u i))).coeff j) =
      (∏ i, (X - C (a ^ u i))).coeff j := by
  let f : ℤ[X] →+* R := (aeval a).toRingHom
  change f _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp [f]

theorem criterion_transfer {ζ : ℂ} {g : ZMod p} [Fact p.Prime] (hn : 0 < N)
    (hz : IsPrimitiveRoot ζ N) (hg : IsPrimitiveRoot g N)
    (u : Fin k → ℕ) (c : Criterion N (fun i => g ^ u i)) :
    Criterion N (fun i => ζ ^ u i) := by
  have cn (j : ℕ) (h : (∏ i, (X - C (g ^ u i))).coeff j ≠ 0) :
      (∏ i, (X - C (ζ ^ u i))).coeff j ≠ 0 := by
    rw [← coeff_aeval] at h ⊢
    exact mt (specialize hn hz hg _) h
  rcases c with ⟨le,sm⟩|h|h
  · refine .inl ⟨le,?_⟩
    intro h
    have := specialize hn hz hg (∑ i, (X : ℤ[X]) ^ u i) (by simpa using h)
    exact sm (by simpa using this)
  · exact .inr (.inl (cn _ h))
  · exact .inr (.inr (cn _ h))

variable [Fact p.Prime]

theorem logs {ζ : ℂ} {g : ZMod p} (hz : IsPrimitiveRoot ζ (p-1))
    (hg : IsPrimitiveRoot g (p-1)) (A : Fin k → ZMod p)
    (az : ∀ i, A i ≠ 0) (ia : Function.Injective A) :
    ∃ u : Fin k → ℕ, (∀ i, g ^ u i = A i) ∧ Function.Injective (fun i => ζ ^ u i) ∧
        ∀ i, (ζ ^ u i) ^ (p-1) = 1 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  let : NeZero (p-1) := ⟨by omega⟩
  choose u hu hv using fun i => hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (az i))
  refine ⟨u,hv,?_,?_⟩
  · intro i j h
    have e := hz.pow_inj (hu i) (hu j) h
    exact ia (by rw [← hv, ← hv, e])
  intro i
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

theorem large_or_central (m : Matching) (hk : k < p-1) (hk2 : 2 ≤ k)
    (A B : Fin k → ZMod p) (ia : Function.Injective A) (ib : Function.Injective B)
    (az : ∀ i, A i ≠ 0) (bz : ∀ i, B i ≠ 0) (hc : Criterion (p-1) B) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i)) := by
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hu
  let g : ZMod p := u
  have hg : IsPrimitiveRoot g (p-1) := by
    rw [← hu, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ↑(p-1 : ℕ))
  have hz : IsPrimitiveRoot ζ (p-1) := Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨a,va,ja,ra⟩ := logs hz hg A az ia
  obtain ⟨b,vb,jb,rb⟩ := logs hz hg B bz ib
  have cb := criterion_transfer (by omega) hz hg b (by simpa only [vb] using hc)
  obtain ⟨σ,inj⟩ := m hk hk2 ja jb ra rb cb
  refine ⟨σ,fun i j he => inj ?_⟩
  change A i * B (σ i) = A j * B (σ j) at he
  rw [← va,← vb,← va,← vb,← pow_add,← pow_add] at he
  have ep : 0 < p-1 := by omega
  have red {R : Type} [CommMonoid R] {v : R} (h : IsPrimitiveRoot v (p-1)) (l : ℕ) :
      v ^ (l % (p-1)) = v ^ l := by
    simpa only [← h.eq_orderOf] using pow_mod_orderOf v l
  have e := hg.pow_inj (Nat.mod_lt (a i + b (σ i)) ep) (Nat.mod_lt (a j + b (σ j)) ep)
    (by rw [red hg, red hg, he])
  dsimp only
  rw [← pow_add, ← pow_add, ← red hz (a i + b (σ i)), e, red hz]


def Covers (n k : ℕ) (E : Finset ℕ) : Prop :=
  E.card = k ∧ E ⊆ Icc 1 n ∧ ∀ i ∈ Icc 1 n, i%2 = 1 → i ∈ E

def Works (p k : ℕ) (E : Finset ℕ) : Prop :=
  ∀ S : Finset (ZMod p), S.card = k → 0 ∉ S →
    ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈ E) ∧ Set.InjOn e S ∧
      Set.InjOn (fun x => x * (e x : ZMod p)) S

def Test (p k : ℕ) (E : Finset ℕ) : Prop :=
  (p-1 + 10 ≤ 2*k ∧ (∑ i ∈ E, (i : ZMod p)) ≠ 0) ∨
    (∏ i ∈ E, (X - C (i : ZMod p))).coeff (k/2) ≠ 0 ∨
    (∏ i ∈ E, (X - C (i : ZMod p))).coeff ((k+1)/2) ≠ 0

variable {n : ℕ}

theorem tested (m : Matching) (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k)
    {E : Finset ℕ} (co : Covers n k E) (test : Test p k E) : Works p k E := by
  intro S hs sz
  let a := (equivFinOfCardEq hs).symm
  let b := (equivFinOfCardEq co.1).symm
  let A (i : Fin k) := (a i).val
  let B (i : Fin k) : ZMod p := ((b i).val : ZMod p)
  have va (i : Fin k) : (B i).val = (b i).val := by
    have := mem_Icc.mp (co.2.1 (b i).property)
    exact ZMod.val_natCast_of_lt (by omega)
  have ia : Function.Injective A := fun _ _ he => a.injective (Subtype.ext he)
  have ib : Function.Injective B := by
    intro i j he
    exact b.injective (Subtype.ext (by rw [← va, ← va, he]))
  have az (i : Fin k) : A i ≠ 0 := fun h => sz (h ▸ show A i ∈ S from (a i).property)
  have bz (i : Fin k) : B i ≠ 0 := by
    apply ZMod.val_pos.mp
    rw [va]
    exact (mem_Icc.mp (co.2.1 (b i).property)).1
  have sm : (∑ i, B i) = ∑ x ∈ E, (x : ZMod p) :=
    (b.sum_comp (fun i => (i.val : ZMod p))).trans (sum_attach E _)
  have pr : (∏ i, (X - C (B i))) = ∏ x ∈ E, (X - C (x : ZMod p)) :=
    (b.prod_comp (fun i => X - C (i.val : ZMod p))).trans
      (prod_attach E (fun x => X - C (x : ZMod p)))
  have cb : Criterion (p-1) B := by
    unfold Criterion
    rw [sm,pr]
    exact test
  obtain ⟨σ,inj⟩ := large_or_central m (by omega) (by omega) A B ia ib az bz cb
  let e (x : ZMod p) := if h : x ∈ S then (b (σ (a.symm ⟨x,h⟩))).val else 0
  have he (x) (hx : x ∈ S) : e x = (b (σ (a.symm ⟨x,hx⟩))).val := dif_pos hx
  have ae (x) (hx : x ∈ S) : A (a.symm ⟨x,hx⟩) = x := by simp [A]
  refine ⟨e,fun x hx => by rw [he x hx]; exact Subtype.property _,?_,?_⟩
  · intro x hx y hy h
    rw [he x hx, he y hy] at h
    have eq := a.symm.injective (σ.injective (b.injective (Subtype.ext h)))
    exact congrArg Subtype.val eq
  intro x hx y hy h
  change x * ↑(e x) = y * ↑(e y) at h
  rw [he x hx,he y hy] at h
  have eq := inj (a₁ := a.symm ⟨x,hx⟩) (a₂ := a.symm ⟨y,hy⟩) (by
    simp only [ae]
    exact h)
  exact congrArg Subtype.val (a.symm.injective eq)

open PowerMatching

def basic (n k : ℕ) :=
  (((range (k-(n+1)/2)).image fun i => 2*i+2) ∪
    ((range ((n+1)/2)).image fun i => 2*i+1))

omit [Fact p.Prime] in
theorem good_basic (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k) :
    Covers n k (basic n k) := by
  refine ⟨by unfold basic; rw [card_low]; omega,?_,?_⟩
  · intro i hi
    have := mem_low.mp hi
    exact mem_Icc.mpr (by omega)
  intro i hi hi'
  have := mem_Icc.mp hi
  exact mem_low.mpr (by omega)

theorem sparse (hn : 8 ≤ n) (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k)
    (sm : 3*(k-p/2) < p/2) : Works p k (basic n k) := by
  intro A ha a0
  have ho : p%2 = 1 := Nat.Prime.eq_two_or_odd (Fact.out : Nat.Prime p) |>.resolve_left (by omega)
  have ep : p-1 = 2*(p/2) := by omega
  let : NeZero (p/2) := ⟨by omega⟩
  have hnz (x : ZMod p) (h : x ≠ 0) : -x ≠ x := by
    intro e
    have hh : (2 : ZMod p)*x = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hval := ZMod.val_natCast_of_lt (by omega : 2 < p)
      intro he
      simp only [Nat.cast_ofNat, he, ZMod.val_zero] at hval
      omega
    exact (mul_ne_zero h2 h) hh
  let E := basic n k
  let B := E.image (fun i : ℕ => (i : ZMod p))
  have va (i) (hi : i ∈ E) : (i : ZMod p).val = i := by
    have := mem_low.mp hi
    exact ZMod.val_natCast_of_lt (by omega)
  have cb : B.card = k := by
    unfold B
    rw [card_image_of_injOn]
    · exact (good_basic hk hp hpk).1
    intro i hi j hj eq
    exact (va i hi).symm.trans ((congrArg ZMod.val eq).trans (va j hj))
  have hb (x : ZMod p) : x ∈ B ↔ x.val ∈ E := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rwa [va i hi]
    · exact fun h => mem_image.mpr ⟨x.val,h,ZMod.natCast_zmod_val x⟩
  have b0 : 0 ∉ B := by
    rw [hb,ZMod.val_zero]
    exact fun h => by have := mem_low.mp h; omega
  have full (x : ZMod p) (hx : x ≠ 0) : x ∈ B ∨ -x ∈ B := by
    let _ : NeZero x := ⟨hx⟩
    rw [hb,hb,ZMod.val_neg_of_ne_zero]
    unfold E basic
    rw [mem_low,mem_low]
    have := ZMod.val_lt x
    have := ZMod.val_pos.mpr hx
    omega
  obtain ⟨v,iv,mv,_,cov,roots⟩ := SquareProjection.parametrization ep
  obtain ⟨f,hf,fi,fp⟩ := SquareProjection.dense v iv mv cov roots hnz A B a0 b0 (k-p/2)
    (by rw [ZMod.card,ha]; omega) (cb.trans ha.symm) (by omega)
    (by rw [ZMod.card]; omega) full (by rw [ZMod.card]; exact sm)
  refine ⟨fun x => (f x).val, fun x hx => (hb _).mp (hf x hx),?_,?_⟩
  · intro x hx y hy he
    exact fi hx hy (ZMod.val_injective p he)
  · intro x hx y hy he
    apply fp hx hy
    simpa only [ZMod.natCast_zmod_val] using he


theorem large (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k) (d : 5 ≤ k-p/2) :
    ∃ E, Covers n k E ∧ Test p k E := by
  let E := basic n k
  have co : Covers n k E := good_basic hk hp hpk
  have king : p-1 + 10 ≤ 2*k := by omega
  by_cases sm : (∑ i ∈ E, (i : ZMod p)) ≠ 0
  · exact ⟨E,co,.inl ⟨king,sm⟩⟩
  push Not at sm
  have ne (i : ℕ) (lo : 0 < i) (hi : i < p) : (i : ZMod p) ≠ 0 :=
    ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt hi]; exact lo)
  have lt : k < n := by
    by_contra! h
    have eq : insert 0 E = range (n+1) := by
      ext i
      unfold E basic
      rw [mem_insert,mem_range,mem_low]
      omega
    have hi := sum_range_id_mul_two (n+1)
    rw [← eq, sum_insert (by intro h'; have := mem_Icc.mp (co.2.1 h'); omega)] at hi
    have e := congrArg (fun x : ℕ => (x : ZMod p)) hi
    simp only [zero_add,Nat.cast_mul,Nat.cast_sum,sm,zero_mul,Nat.add_sub_cancel] at e
    exact (mul_ne_zero (ne (n+1) (by omega) (by omega)) (ne n (by omega) (by omega))) e.symm
  let a := 2*(k-(n+1)/2)
  have ea : a ∈ E := mem_low.mpr (by unfold a; omega)
  have eb : a+2 ∉ E := by
    intro h
    have := mem_low.mp h
    unfold a at *
    omega
  have eb' : a+2 ∉ E.erase a := fun h => eb (mem_erase.mp h).2
  refine ⟨insert (a+2) (E.erase a),⟨?_,?_,?_⟩,.inl ⟨king,?_⟩⟩
  · rw [card_insert_of_notMem eb',card_erase_of_mem ea,co.1]; omega
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact mem_Icc.mpr (by unfold a; omega)
    exact co.2.1 (mem_erase.mp h).2
  · intro i hi h
    exact mem_insert_of_mem (mem_erase.mpr ⟨by unfold a; omega,co.2.2 i hi h⟩)
  · rw [sum_insert eb',Nat.cast_add,add_right_comm]
    rw [← add_sum_erase E (fun i => (i : ZMod p)) ea] at sm
    rw [sm,zero_add]
    exact ne 2 (by omega) (by omega)


/-- Coefficients computed before reducing modulo the prime. -/
def entry : List ℕ → ℕ → ℤ
  | [], j => if j = 0 then 1 else 0
  | x :: L, 0 => -(entry L 0 * x)
  | x :: L, j+1 => entry L j - entry L (j+1) * x

theorem entry_eq {p : ℕ} (L : List ℕ) (nd : L.Nodup) (j : ℕ) :
    (∏ x ∈ L.toFinset, (X - C (x : ZMod p))).coeff j = ↑(entry L j) := by
  induction L generalizing j with
  | nil => simp [entry,coeff_one]
  | cons x L ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,prod_insert (by simpa using nm),mul_comm]
    cases j with
    | zero =>
      rw [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C,← coeff_zero_eq_eval_zero]
      rw [ih nd]
      simp [entry]
    | succ j =>
      rw [coeff_mul_X_sub_C,ih nd,ih nd,entry]
      push_cast
      rfl

theorem certify (n k p : ℕ) (L : List ℕ)
    (ck : L.Nodup ∧ L.length = k ∧ (∀ i ∈ L, 1 ≤ i ∧ i ≤ n) ∧
      (∀ i ∈ Icc 1 n, i%2 = 1 → i ∈ L) ∧
      ((entry L (k/2) : ZMod p) ≠ 0 ∨ (entry L ((k+1)/2) : ZMod p) ≠ 0)) :
    ∃ E, Covers n k E ∧ Test p k E := by
  obtain ⟨nd,len,bound,odd,cf⟩ := ck
  refine ⟨L.toFinset,⟨by rw [List.toFinset_card_of_nodup nd,len],?_,?_⟩,.inr ?_⟩
  · intro i hi
    exact mem_Icc.mpr (bound i (List.mem_toFinset.mp hi))
  · exact fun i hi ho => List.mem_toFinset.mpr (odd i hi ho)
  rw [entry_eq L nd,entry_eq L nd]
  exact cf

def smallList (n k p : ℕ) : List ℕ :=
  let r := k-(n+1)/2
  let s := (n+1)/2
  let omitEven := if p = 11 ∧ s = 5 ∧ (k = 7 ∨ k = 8) then 4
    else if p = 13 ∧ s = 6 ∧ k = 10 then 2 else 0
  ((List.range n).map (fun i => i+1)).filter (fun j =>
    decide (j%2 = 1 ∨ (j ≤ 2*r ∧ j ≠ omitEven) ∨ (0 < omitEven ∧ j = 2*r+2)))

theorem certify_list (n k p : ℕ)
    (ck : (smallList n k p).Nodup ∧ (smallList n k p).length = k ∧
      (∀ i ∈ smallList n k p, 1 ≤ i ∧ i ≤ n) ∧
      (∀ i ∈ Icc 1 n, i%2 = 1 → i ∈ smallList n k p) ∧
      ((entry (smallList n k p) (k/2) : ZMod p) ≠ 0 ∨
       (entry (smallList n k p) ((k+1)/2) : ZMod p) ≠ 0)) :
    ∃ E, Covers n k E ∧ Test p k E := certify n k p _ ck

set_option maxHeartbeats 1600000 in
theorem finite_test (hn : 8 ≤ n) (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k)
    (big : p/2 ≤ 3*(k-p/2)) (small : k-p/2 < 5) : ∃ E, Covers n k E ∧ Test p k E := by
  have equ : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    have low : 10 ≤ p := by omega
    have high : p ≤ 25 := by omega
    have pm := (Fact.out : Nat.Prime p)
    interval_cases p <;> first | omega | exact absurd pm (by decide)
  rcases equ with rfl|rfl|rfl|rfl|rfl
  all_goals
    have kl : 1 ≤ k := by omega
    have kh : k ≤ 21 := by omega
    have nh : n ≤ 21 := by omega
    interval_cases k
    all_goals
      first | omega | interval_cases n
    all_goals
      first | omega | exact certify_list _ _ _ (by decide +kernel)



theorem choices (m : Matching) (hn : 8 ≤ n) (hk : k ≤ n) (hp : n+2 ≤ p) (hpk : p < 2*k) :
    ∃ E, Covers n k E ∧ Works p k E := by
  rcases lt_or_ge (3*(k-p/2)) (p/2) with sm|bg
  · exact ⟨_,good_basic hk hp hpk,sparse hn hk hp hpk sm⟩
  have test : ∃ E, Covers n k E ∧ Test p k E := by
    rcases lt_or_ge (k-p/2) 5 with small|large'
    · exact finite_test hn hk hp hpk bg small
    exact large hk hp hpk large'
  obtain ⟨E,co,t⟩ := test
  exact ⟨E,co,tested m hk hp hpk co t⟩

/-- Remainder relation needed to identify the central coefficients after specialization. -/
theorem product_relation (B : Fin k → ℂ) (i : Fin k) :
    B i ^ k = ∑ j : Fin k, -((∏ t, (X - C (B t))).coeff j.val) * B i ^ j.val := by
  let P := ∏ t, (X - C (B t))
  have hd : P.natDegree = k := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C (B t))]
    simp
  have hc : P.coeff k = 1 := by
    have hm : P.Monic := monic_prod_X_sub_C B univ
    rw [← hd,hm.coeff_natDegree]
  have hv : eval (B i) P = 0 := by
    unfold P
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [eval_eq_sum_range,hd,sum_range_succ,hc,one_mul] at hv
  change B i ^ k = ∑ j : Fin k, -(P.coeff j.val) * B i ^ j.val
  rw [Fin.sum_univ_eq_sum_range (fun j => -(P.coeff j) * B i ^ j)]
  simp only [neg_mul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right hv

end Lift

end PowerBridge

/-! The two determinant inputs in the coordinates of the cyclic matching proof. -/

namespace PowerBridge

open Polynomial Finset

theorem c_eq_coeff {k : ℕ} (B : Fin k → ℂ) (ib : Function.Injective B) (j : ℕ) (hj : j < k) :
    TailCoord.c B j = (∏ t, (X - C (B t))).coeff j := by
  rw [TailCoord.c_of_lt B hj, TailCoord.C_unique ib
    (b := fun j => -((∏ t, (X - C (B t))).coeff j)) (Lift.product_relation B) hj, neg_neg]

theorem combine
    (dense : ∀ {k N : ℕ}, k < N → N + 10 ≤ 2*k → ∀ {A B : Fin k → ℂ},
      Function.Injective A → Function.Injective B →
      (∀ i, A i ^ N = 1) → (∀ i, B i ^ N = 1) → (∑ i, B i) ≠ 0 →
      ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i)))
    (central : ∀ {k N : ℕ}, k < N → 2 ≤ k → ∀ {A B : Fin k → ℂ},
      Function.Injective A → Function.Injective B →
      (∀ i, A i ^ N = 1) → (∀ i, B i ^ N = 1) →
      TailCoord.c B (k/2) ≠ 0 ∨ TailCoord.c B ((k+1)/2) ≠ 0 →
      ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => A i * B (σ i))) :
    Lift.Matching := by
  intro k N hk hk2 A B ia ib ra rb test
  rcases test with ⟨le,sm⟩|coeff
  · exact dense hk le ia ib ra rb sm
  apply central hk hk2 ia ib ra rb
  rw [c_eq_coeff B ib _ (by omega),c_eq_coeff B ib _ (by omega)]
  exact coeff

end PowerBridge

/-
A small-case supplement to the direct proof, for the finite-group question.
It applies the same central-coefficient test, with a five-map certificate
for four elements modulo seven. All finite checks run in Lean's kernel.
-/

namespace SunFinite

open Finset PowerBridge PowerBridge.Lift

def maps7 : List (List ℕ) :=
  [[0,4,4,3,1,4,2],
   [0,2,2,1,3,4,3],
   [0,1,3,2,4,2,3],
   [0,3,2,4,4,3,1],
   [0,4,1,2,3,3,2]]

def label7 (L : List ℕ) (x : ZMod 7) := L.getD x.val 0

theorem seven :
    ∀ S ∈ ((univ : Finset (ZMod 7)).erase 0).powersetCard 4,
      ∃ L ∈ maps7, (∀ x ∈ S, label7 L x ∈ Icc 1 4) ∧
        (∀ x ∈ S, ∀ y ∈ S, label7 L x = label7 L y → x = y) ∧
        (∀ x ∈ S, ∀ y ∈ S, x * (label7 L x : ZMod 7) = y * (label7 L y : ZMod 7) → x = y) := by
  decide +kernel

theorem seven_works : Works 7 4 (Icc 1 4) := by
  intro S hs sz
  have he : S ⊆ univ.erase (0 : ZMod 7) :=
    fun x hx => mem_erase.mpr ⟨fun h => sz (h ▸ hx),mem_univ _⟩
  obtain ⟨L,_,hm,hi,hp⟩ := seven S (mem_powersetCard.mpr ⟨he,hs⟩)
  exact ⟨label7 L,hm,fun x hx y hy => hi x hx y hy,fun x hx y hy => hp x hx y hy⟩

theorem small_test {n k p : ℕ} (hn : n < 8) (hk : k ≤ n) (hp : n+2 ≤ p)
    (pm : p.Prime) (hpk : p < 2*k) (ex : ¬(n=4 ∧ k=4 ∧ p=7)) :
    ∃ E, Covers n k E ∧ Test p k E := by
  have equ : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have low : 5 ≤ p := by omega
    have high : p ≤ 13 := by omega
    interval_cases p <;> first | omega | exact absurd pm (by decide)
  rcases equ with rfl|rfl|rfl|rfl
  all_goals
    have kl : 3 ≤ k := by omega
    have kh : k ≤ 7 := by omega
    interval_cases k
    all_goals
      first | omega | interval_cases n
    all_goals
      first | omega | exact certify_list _ _ _ (by decide +kernel)

theorem any_size {n k p : ℕ} (hk : k ≤ n) (pm : p.Prime)
    (hp : n+2 ≤ p) (hpk : p < 2*k) :
    ∃ E, Covers n k E ∧ Works p k E := by
  have m : PowerBridge.Lift.Matching := combine (@TailDense.matching) (@TailDense.central)
  let : Fact p.Prime := ⟨pm⟩
  by_cases hn : 8 ≤ n
  · exact choices m hn hk hp hpk
  by_cases ex : n=4 ∧ k=4 ∧ p=7
  · obtain ⟨rfl,rfl,rfl⟩ := ex
    exact ⟨Icc 1 4,⟨by decide,Subset.rfl,fun _ h _ => h⟩,seven_works⟩
  obtain ⟨E,co,t⟩ := small_test (by omega) hk hp pm hpk ex
  exact ⟨E,co,tested m hk hp hpk co t⟩

variable {G : Type} [Group G] [Fintype G]

theorem order_bound {n : ℕ} (h : n + 1 < (Fintype.card G).minFac) (x : G) :
    orderOf x ∉ Icc 2 (n+1) := by
  intro hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have hm := Nat.minFac_le_of_dvd lo (orderOf_dvd_card (x := x))
  omega

theorem assign (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1)
    (h : A.card + 1 < (Fintype.card G).minFac) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ Icc 1 A.card) ∧ Set.InjOn e A ∧
      Set.InjOn (fun x => x ^ e x) A := by
  rcases Nat.eq_zero_or_pos A.card with hc|hc
  · rw [card_eq_zero.mp hc]
    exact ⟨fun _ => 0, by simp⟩
  apply PowerMatching.match_blocks (order_bound h) hc A rfl ha
  intro k p hkn pm hlo hhi
  obtain ⟨E,⟨ce,es,ev⟩,works⟩ := any_size hkn pm hlo hhi
  exact ⟨E,ce,es,ev,works⟩

/-- Place the identity last, if present. All other elements receive the
first labels. None of their assigned powers can be the identity. -/
theorem full_ordering (A : Finset G) (h : A.card + 1 < (Fintype.card G).minFac) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val + 1)) := by
  classical
  apply PowerMatching.order_rows A rfl
  by_cases ho : (1 : G) ∈ A
  · have hc := card_erase_of_mem ho
    have hp := card_pos.mpr ⟨1,ho⟩
    obtain ⟨e,he,ei,ep⟩ := assign (A.erase 1)
      (fun x hx => ne_of_mem_erase hx) (by omega)
    let f (x : G) := if x = 1 then A.card else e x
    have f1 : f 1 = A.card := if_pos rfl
    have aux (x) (hx : x ∈ A) (hn : x ≠ 1) :
        f x = e x ∧ 1 ≤ e x ∧ e x < A.card ∧ x ^ e x ≠ 1 := by
      obtain ⟨l,u⟩ := mem_Icc.mp (he x (mem_erase.mpr ⟨hn,hx⟩))
      refine ⟨if_neg hn, l, by omega, fun hh => hn ?_⟩
      exact PowerMatching.cancel_power (order_bound h) l (by omega)
        (hh.trans (one_pow _).symm)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hn : x = 1
      · rw [hn,f1,mem_Icc]; omega
      obtain ⟨he',hl,hu,_⟩ := aux x hx hn
      rw [he',mem_Icc]
      omega
    · intro x hx y hy eq
      by_cases hn : x = 1
      · by_cases hm : y = 1
        · exact hn.trans hm.symm
        obtain ⟨e',_,lt,_⟩ := aux y hy hm
        rw [hn,f1,e'] at eq
        omega
      obtain ⟨e',_,lt,_⟩ := aux x hx hn
      by_cases hm : y = 1
      · rw [hm,f1,e'] at eq
        omega
      rw [e',(aux y hy hm).1] at eq
      exact ei (mem_erase.mpr ⟨hn,hx⟩) (mem_erase.mpr ⟨hm,hy⟩) eq
    · intro x hx y hy eq
      change x ^ f x = y ^ f y at eq
      by_cases hn : x = 1
      · by_cases hm : y = 1
        · exact hn.trans hm.symm
        obtain ⟨e',_,_,ne⟩ := aux y hy hm
        rw [hn,one_pow,e'] at eq
        exact (ne eq.symm).elim
      obtain ⟨e',_,_,ne⟩ := aux x hx hn
      by_cases hm : y = 1
      · rw [hm,one_pow,e'] at eq
        exact (ne eq).elim
      rw [e',(aux y hy hm).1] at eq
      exact ep (mem_erase.mpr ⟨hn,hx⟩) (mem_erase.mpr ⟨hm,hy⟩) eq
  · exact assign A (fun x hx he => ho (he ▸ hx)) h

end SunFinite

namespace Arxiv1811Bridge

lemma sun_finite_ge_four (n : ℕ) (hn : 4 ≤ n) (G : Type) [CommGroup G] [Finite G]
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A : Finset G) (hA : A.card = n) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  letI : Fintype G := Fintype.ofFinite G
  have hcard_gt_one : 1 < Fintype.card G := by
    by_contra hle
    have hAle : A.card ≤ Fintype.card G := Finset.card_le_univ A
    omega
  have hp_prime : (Fintype.card G).minFac.Prime := Nat.minFac_prime (by omega)
  haveI : Fact (Fintype.card G).minFac.Prime := ⟨hp_prime⟩
  have hp_dvd : (Fintype.card G).minFac ∣ Fintype.card G := Nat.minFac_dvd (Fintype.card G)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (Fintype.card G).minFac hp_dvd
  have hlt : A.card + 1 < (Fintype.card G).minFac := by
    by_contra hnot
    exact hG g (by rw [hg, Finset.mem_Icc]; exact ⟨hp_prime.two_le, by omega⟩)
  subst hA
  exact SunFinite.full_ordering A hlt

lemma h1_pf : Arxiv1811R2.H1 :=
  fun n hn _ G _ _ hG A hA _ => sun_finite_ge_four n hn G hG A hA

lemma h2_pf : Arxiv1811R2.H2 :=
  fun n hn G _ _ hG A hA _ => sun_finite_ge_four n (by omega) G hG A hA

end Arxiv1811Bridge

theorem OMA.solution : OMA.R_arxiv_1811_10503_R1.H2 :=
  fun n _ G _ _ hord A hA =>
    Arxiv1811R2.typeVersion Arxiv1811Bridge.h1_pf Arxiv1811Bridge.h2_pf n G hord A hA
