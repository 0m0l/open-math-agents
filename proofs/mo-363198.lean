import OMAStatements.S_mo_363198
import Mathlib

namespace OMA.Aux363198

open Finset OMA.S_mo_363198.QuadColoring

def cls {n m : ℕ} (c : Block n → Fin m) (j : Fin m) : Finset (Block n) :=
  univ.filter (fun A => c A = j)

theorem mem_cls {n m : ℕ} {c : Block n → Fin m} {j : Fin m} {A : Block n} :
    A ∈ cls c j ↔ c A = j := by
  simp [cls]

theorem two_le_inter {n : ℕ} {A B : Finset (Fin n)} {x y : Fin n} (hxy : x ≠ y)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) : 2 ≤ (A ∩ B).card := by
  have : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp_all
  calc 2 = ({x, y} : Finset (Fin n)).card := (card_pair hxy).symm
    _ ≤ _ := card_le_card this

theorem deg_le {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (j : Fin m) (x : Fin n) :
    3 * ((cls c j).filter (fun A => x ∈ A.val)).card ≤ n - 1 := by
  set F := (cls c j).filter (fun A => x ∈ A.val) with hF
  have hdisj : (F : Set (Block n)).PairwiseDisjoint (fun A => A.val.erase x) := by
    intro A hA B hB hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyA hyB
    apply hAB
    have hA' := mem_filter.1 (mem_coe.1 hA)
    have hB' := mem_filter.1 (mem_coe.1 hB)
    rw [mem_cls] at hA' hB'
    have hyx : y ≠ x := (mem_erase.1 hyA).1
    exact hc A B (hA'.1.trans hB'.1.symm)
      (two_le_inter (Ne.symm hyx) hA'.2 (mem_erase.1 hyA).2 hB'.2 (mem_erase.1 hyB).2)
  have hcard : (F.biUnion (fun A => A.val.erase x)).card = 3 * F.card := by
    rw [card_biUnion hdisj]
    rw [Finset.sum_congr rfl (g := fun _ => 3)]
    · simp [mul_comm]
    · intro A hA
      have hA' := mem_filter.1 hA
      rw [card_erase_of_mem hA'.2, A.prop]
  have hsub : F.biUnion (fun A => A.val.erase x) ⊆ univ.erase x := by
    intro y hy
    obtain ⟨A, -, hyA⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨(mem_erase.1 hyA).1, mem_univ _⟩
  calc 3 * F.card = _ := hcard.symm
    _ ≤ (univ.erase x).card := card_le_card hsub
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem sum_deg {n : ℕ} (S : Finset (Block n)) :
    ∑ x : Fin n, (S.filter (fun A => x ∈ A.val)).card = 4 * S.card := by
  have h1 : ∀ x : Fin n, (S.filter (fun A => x ∈ A.val)).card
      = ∑ A ∈ S, if x ∈ A.val then 1 else 0 := by
    intro x; rw [card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ A : Block n, (∑ x : Fin n, if x ∈ A.val then 1 else 0) = 4 := by
    intro A
    rw [Finset.sum_boole]
    simp [A.prop]
  simp_rw [h2]
  simp [mul_comm]

theorem cls_card_le {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (j : Fin m) :
    4 * (cls c j).card ≤ n * ((n - 1) / 3) := by
  rw [← sum_deg]
  calc ∑ x : Fin n, ((cls c j).filter (fun A => x ∈ A.val)).card
      ≤ ∑ _x : Fin n, (n - 1) / 3 := by
        apply sum_le_sum
        intro x _
        rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
        exact deg_le hc j x
    _ = n * ((n - 1) / 3) := by simp

theorem sum_cls {n m : ℕ} (c : Block n → Fin m) : ∑ j : Fin m, (cls c j).card = n.choose 4 := by
  have h : Fintype.card (Block n) = n.choose 4 := by
    simp [Block, Fintype.card_finset_len]
  rw [← h, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := univ) (by simp)]
  rfl

theorem conj2 {n m : ℕ} (c : Block n → Fin m) (hc : Good c) :
    n.choose 4 ≤ m * (n * ((n - 1) / 3) / 4) := by
  rw [← sum_cls c]
  calc ∑ j, (cls c j).card ≤ ∑ _j : Fin m, (n * ((n - 1) / 3) / 4) := by
        apply sum_le_sum
        intro j _
        rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
        exact cls_card_le hc j
    _ = _ := by simp

theorem pair_count {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (j : Fin m) :
    6 * (cls c j).card ≤ n.choose 2 ∧
      (6 * (cls c j).card = n.choose 2 → ∀ T : Pair n, ∃ A ∈ cls c j, T.val ⊆ A.val) := by
  have hdisj : ((cls c j : Finset (Block n)) : Set (Block n)).PairwiseDisjoint
      (fun A => A.val.powersetCard 2) := by
    intro A hA B hB hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTA hTB
    apply hAB
    rw [mem_coe, mem_cls] at hA hB
    rw [mem_powersetCard] at hTA hTB
    apply hc A B (hA.trans hB.symm)
    calc 2 = T.card := hTA.2.symm
      _ ≤ _ := card_le_card (subset_inter hTA.1 hTB.1)
  have hcard : ((cls c j).biUnion (fun A => A.val.powersetCard 2)).card = 6 * (cls c j).card := by
    rw [card_biUnion hdisj, Finset.sum_congr rfl (g := fun _ => 6)]
    · simp [mul_comm]
    · intro A _
      rw [card_powersetCard, A.prop]
      rfl
  have hsub : (cls c j).biUnion (fun A => A.val.powersetCard 2)
      ⊆ (univ : Finset (Fin n)).powersetCard 2 := by
    intro T hT
    obtain ⟨A, -, hTA⟩ := mem_biUnion.1 hT
    rw [mem_powersetCard] at hTA ⊢
    exact ⟨subset_univ _, hTA.2⟩
  have huniv : ((univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · rw [← hcard, ← huniv]
    exact card_le_card hsub
  · intro heq T
    have hEq := eq_of_subset_of_card_le hsub (by rw [hcard, huniv, heq])
    have hT : T.val ∈ (univ : Finset (Fin n)).powersetCard 2 :=
      mem_powersetCard.2 ⟨subset_univ _, T.prop⟩
    rw [← hEq] at hT
    obtain ⟨A, hA, hTA⟩ := mem_biUnion.1 hT
    exact ⟨A, hA, (mem_powersetCard.1 hTA).1⟩

theorem choose_id (n : ℕ) : 6 * n.choose 4 = n.choose 2 * (n - 2).choose 2 := by
  have := Nat.choose_mul (n := n) (k := 4) (s := 2) (by norm_num)
  rw [show (4 : ℕ).choose 2 = 6 by rfl, show (4 : ℕ) - 2 = 2 by rfl] at this
  linarith

theorem choose4_formula (n : ℕ) : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  rw [show (4 : ℕ).factorial = 24 by rfl] at h
  rw [← h]
  simp [Nat.descFactorial_succ]
  ring

theorem choose2_formula (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [show (2 : ℕ).factorial = 2 by rfl] at h
  rw [← h]
  simp [Nat.descFactorial_succ]
  ring

theorem pair_bound {n m : ℕ} {c : Block n → Fin m} (hc : Good c) : (n - 2).choose 2 ≤ m := by
  have h : n.choose 2 * (n - 2).choose 2 ≤ n.choose 2 * m := by
    rw [← choose_id, ← sum_cls c, Finset.mul_sum]
    calc ∑ j, 6 * (cls c j).card ≤ ∑ _j : Fin m, n.choose 2 :=
          sum_le_sum (fun j _ => (pair_count hc j).1)
      _ = _ := by simp [mul_comm]
  rcases Nat.eq_zero_or_pos (n.choose 2) with h0 | h0
  · have hn : n < 2 := by
      by_contra hn
      have := Nat.choose_pos (show 2 ≤ n by omega)
      omega
    have : n - 2 = 0 := by omega
    simp [this]
  · exact Nat.le_of_mul_le_mul_left h h0

theorem conj3 {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (hc : Good c) :
    (n % 3 = 0 → (n - 1) * (n - 2) ≤ 2 * m) ∧ (n % 3 = 2 → (n - 1) * (n - 3) ≤ 2 * m) := by
  have h := conj2 c hc
  have h24 := choose4_formula n
  have hdiv : 4 * (n * ((n - 1) / 3) / 4) ≤ n * ((n - 1) / 3) := Nat.mul_div_le _ _
  have key : 24 * n.choose 4 ≤ 6 * m * (n * ((n - 1) / 3)) := by
    calc 24 * n.choose 4 ≤ 24 * (m * (n * ((n - 1) / 3) / 4)) := Nat.mul_le_mul_left _ h
      _ = 6 * m * (4 * (n * ((n - 1) / 3) / 4)) := by ring
      _ ≤ 6 * m * (n * ((n - 1) / 3)) := Nat.mul_le_mul_left _ hdiv
  rw [h24] at key
  constructor
  · intro h3
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 6 := ⟨(n - 6) / 3, by omega⟩
    have e1 : (3 * k + 6 - 1) / 3 = k + 1 := by omega
    have e2 : 3 * k + 6 - 1 = 3 * k + 5 := by omega
    have e3 : 3 * k + 6 - 2 = 3 * k + 4 := by omega
    have e4 : 3 * k + 6 - 3 = 3 * k + 3 := by omega
    rw [e1, e2, e3, e4] at key
    rw [e2, e3]
    have hpos : 0 < (3 * k + 6) * (3 * k + 3) := by positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    nlinarith [key]
  · intro h3
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 5 := ⟨(n - 5) / 3, by omega⟩
    have e1 : (3 * k + 5 - 1) / 3 = k + 1 := by omega
    have e2 : 3 * k + 5 - 1 = 3 * k + 4 := by omega
    have e3 : 3 * k + 5 - 2 = 3 * k + 3 := by omega
    have e4 : 3 * k + 5 - 3 = 3 * k + 2 := by omega
    rw [e1, e2, e3, e4] at key
    rw [e2, e4]
    have hpos : 0 < (3 * k + 5) * (3 * k + 3) := by positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    nlinarith [key]

theorem large_good {n m : ℕ} {c : Block n → Fin m} (h : Large c) : Good c := by
  intro A B hAB h2
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨X, -, hX⟩ := h (c A) ⟨T, hTc⟩
  have hA := hX A ⟨rfl, hT.trans inter_subset_left⟩
  have hB := hX B ⟨hAB.symm, hT.trans inter_subset_right⟩
  rw [hA, hB]

theorem mod12_aux (n : ℕ) (h1 : (n * (n - 1)) % 12 = 0) (h3 : n % 3 = 1) :
    n % 12 = 1 ∨ n % 12 = 4 := by
  have hn : 1 ≤ n := by omega
  rw [Nat.mul_mod] at h1
  have h2 : (n - 1) % 12 = (n % 12 + 11) % 12 := by omega
  rw [h2] at h1
  have h4 : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have h5 : n % 12 % 3 = 1 := by omega
  generalize n % 12 = r at *
  interval_cases r <;> simp_all

theorem conj4 {n : ℕ} (hn : 4 ≤ n) (c : Block n → Fin ((n - 2).choose 2)) :
    (Good c ↔ Large c) ∧ (Good c → n % 12 = 1 ∨ n % 12 = 4) := by
  have hfull : Good c → ∀ j, 6 * (cls c j).card = n.choose 2 := by
    intro hc
    have hsum : ∑ j, 6 * (cls c j).card = ∑ _j : Fin ((n - 2).choose 2), n.choose 2 := by
      rw [← Finset.mul_sum, sum_cls, choose_id]
      simp [mul_comm]
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => (pair_count hc j).1)).1 hsum j (mem_univ _)
  refine ⟨⟨fun hc => ?_, large_good⟩, fun hc => ?_⟩
  · intro j T
    obtain ⟨A, hA, hTA⟩ := (pair_count hc j).2 (hfull hc j) T
    refine ⟨A, ⟨mem_cls.1 hA, hTA⟩, ?_⟩
    rintro B ⟨hB, hTB⟩
    apply hc B A (hB.trans (mem_cls.1 hA).symm)
    calc 2 = T.val.card := T.prop.symm
      _ ≤ _ := card_le_card (subset_inter hTB hTA)
  · have hpos : 0 < (n - 2).choose 2 := Nat.choose_pos (by omega)
    have h6 := hfull hc ⟨0, hpos⟩
    have h4 := cls_card_le hc ⟨0, hpos⟩
    have h2 := choose2_formula n
    generalize (cls c ⟨0, hpos⟩).card = s at h6 h4
    have hmod3 : (n - 1) % 3 = 0 := by
      have hle : n * (n - 1) ≤ n * (3 * ((n - 1) / 3)) := by nlinarith
      have := Nat.le_of_mul_le_mul_left hle (by omega)
      omega
    apply mod12_aux n _ (by omega)
    generalize n * (n - 1) = P at *
    omega


theorem inter_le_one {n m : ℕ} {c : Block n → Fin m} (hc : Good c) {j : Fin m} {A B : Block n}
    (hA : A ∈ cls c j) (hB : B ∈ cls c j) (hAB : A ≠ B) : (A.val ∩ B.val).card ≤ 1 := by
  by_contra h
  exact hAB (hc A B ((mem_cls.1 hA).trans (mem_cls.1 hB).symm) (by omega))

theorem sq_sum {n : ℕ} (S : Finset (Block n)) :
    ∑ x : Fin n, (S.filter (fun A => x ∈ A.val)).card * (S.filter (fun A => x ∈ A.val)).card
      = ∑ A ∈ S, ∑ B ∈ S, (A.val ∩ B.val).card := by
  have h1 : ∀ x : Fin n, (S.filter (fun A => x ∈ A.val)).card
      = ∑ A ∈ S, if x ∈ A.val then 1 else 0 := by
    intro x; rw [card_filter]
  simp_rw [h1, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro B _
  have : ∀ x : Fin n, ((if x ∈ A.val then 1 else 0) * (if x ∈ B.val then 1 else 0) : ℕ)
      = if x ∈ A.val ∩ B.val then 1 else 0 := by
    intro x
    by_cases hA : x ∈ A.val <;> by_cases hB : x ∈ B.val <;> simp [hA, hB]
  simp_rw [this]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext x
  simp

theorem second_moment {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (j : Fin m)
    (S : Finset (Block n)) (hS : S ⊆ cls c j) :
    20 * S.card ≤ S.card * S.card + 3 * S.card + 6 * n := by
  have hrow : ∀ A ∈ S, ∑ B ∈ S, (A.val ∩ B.val).card ≤ S.card + 3 := by
    intro A hA
    rw [← Finset.add_sum_erase S _ hA]
    have h1 : ∑ B ∈ S.erase A, (A.val ∩ B.val).card ≤ ∑ _B ∈ S.erase A, 1 := by
      apply sum_le_sum
      intro B hB
      exact inter_le_one hc (hS hA) (hS (mem_of_mem_erase hB)) (Ne.symm (ne_of_mem_erase hB))
    have h2 : (S.erase A).card = S.card - 1 := card_erase_of_mem hA
    have h3 : 1 ≤ S.card := card_pos.2 ⟨A, hA⟩
    simp only [inter_self, A.prop, sum_const, smul_eq_mul, mul_one] at h1 ⊢
    omega
  have htot : ∑ A ∈ S, ∑ B ∈ S, (A.val ∩ B.val).card ≤ S.card * (S.card + 3) := by
    calc ∑ A ∈ S, ∑ B ∈ S, (A.val ∩ B.val).card ≤ ∑ _A ∈ S, (S.card + 3) := sum_le_sum hrow
      _ = _ := by simp
  rw [← sq_sum] at htot
  have hlin : ∀ k : ℕ, 5 * k ≤ k * k + 6 := by
    intro k
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
      nlinarith
  have hsum := sum_deg S
  have h5 : 5 * ∑ x : Fin n, (S.filter (fun A => x ∈ A.val)).card
      ≤ ∑ x : Fin n, ((S.filter (fun A => x ∈ A.val)).card
          * (S.filter (fun A => x ∈ A.val)).card + 6) := by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun x _ => hlin _)
  rw [Finset.sum_add_distrib] at h5
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h5
  rw [hsum] at h5
  nlinarith

theorem cls_le_of {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (k : ℕ)
    (hk : 20 * (k + 1) > (k + 1) * (k + 1) + 3 * (k + 1) + 6 * n) (j : Fin m) :
    (cls c j).card ≤ k := by
  by_contra h
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ (cls c j).card by omega)
  have := second_moment hc j S hS
  rw [hcard] at this
  omega

theorem lower_of_cls {n m k : ℕ} {c : Block n → Fin m} (h : ∀ j, (cls c j).card ≤ k) :
    n.choose 4 ≤ m * k := by
  rw [← sum_cls c]
  calc ∑ j, (cls c j).card ≤ ∑ _j : Fin m, k := sum_le_sum (fun j _ => h j)
    _ = m * k := by simp

def restr {n N m : ℕ} (h : n ≤ N) (c : Block N → Fin m) : Block n → Fin m :=
  fun A => c ⟨A.val.map (Fin.castLEEmb h), by rw [card_map]; exact A.prop⟩

theorem restr_good {n N m : ℕ} (h : n ≤ N) {c : Block N → Fin m} (hc : Good c) :
    Good (restr h c) := by
  intro A B hAB h2
  have := hc _ _ hAB (by rw [← map_inter, card_map]; exact h2)
  apply Subtype.ext
  exact map_injective _ (congrArg Subtype.val this)

theorem feas_mono {n N m : ℕ} (h : n ≤ N) : Feasible N m → Feasible n m :=
  fun ⟨c, hc⟩ => ⟨restr h c, restr_good h hc⟩

theorem large_feas {n : ℕ} (h : LargeAt n) : Feasible n ((n - 2).choose 2) :=
  let ⟨c, hc⟩ := h
  ⟨c, large_good hc⟩

theorem min_of_large {n : ℕ} (h : LargeAt n) : Minimum n ((n - 2).choose 2) :=
  ⟨large_feas h, fun _ ⟨_, hc⟩ => pair_bound hc⟩

theorem min_of_large_succ {n : ℕ} (hn : 4 ≤ n) (h3 : n % 3 = 0) (h : LargeAt (n + 1)) :
    Minimum n ((n - 1).choose 2) := by
  refine ⟨?_, ?_⟩
  · have := feas_mono (Nat.le_succ n) (large_feas h)
    rwa [show n + 1 - 2 = n - 1 by omega] at this
  · rintro r ⟨c, hc⟩
    have h1 := (conj3 hn c hc).1 h3
    have h2 := choose2_formula (n - 1)
    rw [show n - 1 - 1 = n - 2 by omega] at h2
    generalize (n - 1) * (n - 2) = P at *
    omega

theorem conj5 {N₀ : ℕ} (hL : ∀ N, N₀ ≤ N → (N % 12 = 1 ∨ N % 12 = 4) → LargeAt N)
    (n : ℕ) (hn : 4 ≤ n) (hN : N₀ ≤ n) :
    (∃ m, Minimum n m ∧ (n - 2).choose 2 ≤ m ∧ m ≤ (n + 6).choose 2) ∧
    ((n % 12 = 1 ∨ n % 12 = 4) → Minimum n ((n - 2).choose 2)) ∧
    ((n % 12 = 0 ∨ n % 12 = 3) → Minimum n ((n - 1).choose 2)) := by
  classical
  refine ⟨?_, fun h => min_of_large (hL n hN h), fun h => ?_⟩
  · have hex : ∃ N, n ≤ N ∧ N ≤ n + 8 ∧ (N % 12 = 1 ∨ N % 12 = 4) := by
      rcases Nat.lt_or_ge (n % 12) 2 with h | h
      · exact ⟨n + (1 - n % 12), by omega, by omega, by omega⟩
      rcases Nat.lt_or_ge (n % 12) 5 with h' | h'
      · exact ⟨n + (4 - n % 12), by omega, by omega, by omega⟩
      · exact ⟨n + (13 - n % 12), by omega, by omega, by omega⟩
    obtain ⟨N, hnN, hN8, hNmod⟩ := hex
    have hfe : Feasible n ((N - 2).choose 2) := feas_mono hnN (large_feas (hL N (le_trans hN hnN) hNmod))
    have hP : ∃ r, Feasible n r := ⟨_, hfe⟩
    refine ⟨Nat.find hP, ⟨Nat.find_spec hP, fun r hr => Nat.find_min' hP hr⟩, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := Nat.find_spec hP
      exact pair_bound hc
    · calc Nat.find hP ≤ (N - 2).choose 2 := Nat.find_min' hP hfe
        _ ≤ (n + 6).choose 2 := Nat.choose_le_choose 2 (by omega)
  · exact min_of_large_succ hn (by omega) (hL (n + 1) (by omega) (by omega))

theorem conj6 (h : LargeAt 16) : Minimum 15 91 ∧ Minimum 16 91 :=
  ⟨min_of_large_succ (n := 15) (by norm_num) (by norm_num) h, min_of_large (n := 16) h⟩



def code {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

theorem testBit_code {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    (code S).testBit x = true ↔ x ∈ S := by
  have h : code S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by
    simp [code, Finset.sum_map]
  rw [h, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp [Fin.val_inj]

theorem code_inj {n : ℕ} {S T : Finset (Fin n)} (h : code S = code T) : S = T := by
  ext x
  rw [← testBit_code, h, testBit_code]

theorem code4 {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    code ({a, b, c, d} : Finset (Fin n)) = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) + 2 ^ (d : ℕ) := by
  unfold code
  rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
    sum_insert (by simp [hcd]), sum_singleton]
  ring

theorem sort4 {n : ℕ} (A : Finset (Fin n)) (h : A.card = 4) :
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ A = {a, b, c, d} := by
  set f := A.orderEmbOfFin h
  refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide), f.strictMono (by decide),
    f.strictMono (by decide), ?_⟩
  ext x
  constructor
  · intro hx
    have : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact A.orderEmbOfFin_mem h _

theorem good_of_cert {n m : ℕ} (c : Block n → Fin m) (sig : Fin m → Fin n → Fin n)
    (hinj : ∀ j, Function.Injective (sig j)) (base : List ℕ)
    (hbase : ∀ m1 ∈ base, ∀ m2 ∈ base, ∀ u v : Fin n, u ≠ v → m1.testBit u = true →
      m1.testBit v = true → m2.testBit u = true → m2.testBit v = true → m1 = m2)
    (hkey : ∀ A : Block n, code (A.val.image (sig (c A))) ∈ base) : Good c := by
  intro A B hc h2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
  have hA := hkey A
  have hB := hkey B
  rw [hc] at hA
  have hx' := mem_inter.1 hx
  have hy' := mem_inter.1 hy
  have e : code (A.val.image (sig (c B))) = code (B.val.image (sig (c B))) :=
    hbase _ hA _ hB (sig (c B) x) (sig (c B) y) ((hinj _).ne hxy)
      ((testBit_code _ _).2 (mem_image_of_mem _ hx'.1))
      ((testBit_code _ _).2 (mem_image_of_mem _ hy'.1))
      ((testBit_code _ _).2 (mem_image_of_mem _ hx'.2))
      ((testBit_code _ _).2 (mem_image_of_mem _ hy'.2))
  exact Subtype.ext (Finset.image_injective (hinj _) (code_inj e))

def tab (T w i : ℕ) : ℕ := (T >>> (w * i)) % 2 ^ w

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

theorem allBelow_spec : ∀ (k : ℕ) (f : ℕ → Bool), allBelow k f = true → ∀ i < k, f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, f, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact allBelow_spec k f h.2 i hi
    · exact h.1

def memL : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: l, v => Nat.beq a v || memL l v

theorem memL_spec : ∀ (l : List ℕ) (v : ℕ), memL l v = true → v ∈ l
  | [], _, h => by simp [memL] at h
  | a :: l, v, h => by
    simp only [memL, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memL_spec l v h)

def jOf (m COL msk : ℕ) : ℕ := tab COL 6 msk % m

def sOf (n PERM j x : ℕ) : ℕ := tab PERM 4 (n * j + x) % n

def blockOK (n m COL PERM : ℕ) (BASE : List ℕ) (a b c d : ℕ) : Bool :=
  memL BASE (2 ^ sOf n PERM (jOf m COL (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d)) a
    + 2 ^ sOf n PERM (jOf m COL (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d)) b
    + 2 ^ sOf n PERM (jOf m COL (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d)) c
    + 2 ^ sOf n PERM (jOf m COL (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d)) d)

def checkAll (n m COL PERM : ℕ) (BASE : List ℕ) : Bool :=
  allBelow n fun d => allBelow d fun c => allBelow c fun b => allBelow b fun a =>
    blockOK n m COL PERM BASE a b c d

def injAll (n m PERM : ℕ) : Bool :=
  allBelow m fun j => allBelow n fun x => allBelow n fun y =>
    Nat.beq x y || !(Nat.beq (sOf n PERM j x) (sOf n PERM j y))

def baseAll (n : ℕ) (BASE : List ℕ) : Bool :=
  BASE.all fun m1 => BASE.all fun m2 => Nat.beq m1 m2 || allBelow n fun u => allBelow n fun v =>
    Nat.beq u v || !(m1.testBit u && m1.testBit v && m2.testBit u && m2.testBit v)

def colOf (n m COL : ℕ) (hm : 0 < m) : Block n → Fin m :=
  fun A => ⟨jOf m COL (code A.val), Nat.mod_lt _ hm⟩

def sigOf (n m PERM : ℕ) (hn : 0 < n) : Fin m → Fin n → Fin n :=
  fun j x => ⟨sOf n PERM j x, Nat.mod_lt _ hn⟩

theorem good_colOf (n m COL PERM : ℕ) (BASE : List ℕ) (hm : 0 < m) (hn : 0 < n)
    (h1 : checkAll n m COL PERM BASE = true) (h2 : injAll n m PERM = true)
    (h3 : baseAll n BASE = true) : Good (colOf n m COL hm) := by
  have hinj : ∀ j, Function.Injective (sigOf n m PERM hn j) := by
    intro j x y hxy
    have := allBelow_spec _ _ (allBelow_spec _ _ (allBelow_spec _ _ h2 j j.isLt) x x.isLt) y y.isLt
    have e : sOf n PERM j x = sOf n PERM j y := congrArg Fin.val hxy
    rw [e, Nat.beq_refl] at this
    simp only [Bool.not_true, Bool.or_false] at this
    exact Fin.ext (Nat.eq_of_beq_eq_true this)
  refine good_of_cert _ (sigOf n m PERM hn) hinj BASE ?_ ?_
  · intro m1 hm1 m2 hm2 u v huv hu1 hv1 hu2 hv2
    rw [baseAll, List.all_eq_true] at h3
    have h3' := List.all_eq_true.1 (h3 m1 hm1) m2 hm2
    simp only [Bool.or_eq_true] at h3'
    rcases h3' with h | h
    · exact Nat.eq_of_beq_eq_true h
    · have := allBelow_spec _ _ (allBelow_spec _ _ h u u.isLt) v v.isLt
      have hne : Nat.beq u v = false := by
        cases hb : Nat.beq u v
        · rfl
        · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) huv
      rw [hne, hu1, hv1, hu2, hv2] at this
      simp at this
  · intro A
    obtain ⟨a, b, c, d, hab, hbc, hcd, hA⟩ := sort4 A.val A.prop
    have hok := allBelow_spec _ _ (allBelow_spec _ _ (allBelow_spec _ _
      (allBelow_spec _ _ h1 d d.isLt) c hcd) b hbc) a hab
    have hcode : code A.val = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) + 2 ^ (d : ℕ) := by
      rw [hA]
      exact code4 (ne_of_lt hab) (ne_of_lt (hab.trans hbc)) (ne_of_lt ((hab.trans hbc).trans hcd))
        (ne_of_lt hbc) (ne_of_lt (hbc.trans hcd)) (ne_of_lt hcd)
    set σ := sigOf n m PERM hn (colOf n m COL hm A)
    have hσ : Function.Injective σ := hinj _
    have himg : A.val.image σ = {σ a, σ b, σ c, σ d} := by
      rw [hA]; simp [Finset.image_insert]
    rw [himg, code4 (hσ.ne (ne_of_lt hab)) (hσ.ne (ne_of_lt (hab.trans hbc)))
      (hσ.ne (ne_of_lt ((hab.trans hbc).trans hcd))) (hσ.ne (ne_of_lt hbc))
      (hσ.ne (ne_of_lt (hbc.trans hcd))) (hσ.ne (ne_of_lt hcd))]
    apply memL_spec
    have hj : (colOf n m COL hm A : ℕ) = jOf m COL (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) + 2 ^ (d : ℕ)) := by
      simp only [colOf]; rw [hcode]
    simp only [σ, sigOf, hj]
    exact hok

def COL13 : ℕ := 0x2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000003600000000000000000000001600000000001000000300d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000600000000000000000000002e00000000000200000802fcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001c00000000000000000000003400000000002800002902054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000002100000000000000000000000900000000001a0000050004c000000000000000000000000000000000000000000000002b00000000000000000000000b00000000002700000a02da8000000000000000000000003100000000002200000f0195c000000000001e00000701d44000002c00c10001b38094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000000000002b00000000001700002800a64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000001a00000000000000000000002c00000000002500001101fc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000e00000000000000000000002200000000002a00001801c80000000000000000000000000000000000000000000000002900000000000000000000000c00000000001b00003502e1c0000000000000000000000004000000000005000015027bc0000000000026000006013080000001021240033c00d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000002600000000000000000000000f00000000000700000c004d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002500000000000000000000000000000000000000000000001b00000000000000000000001500000000003200001200304000000000000000000000000000000000000000000000000900000000000000000000001c00000000003100003402440000000000000000000000002000000000001400002a02cd4000000000000e00002701aa4000001301174002284058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000200000000000000000000002400000000001600002301e9c000000000000000000000000000000000000000000000001300000000000000000000002100000000003300001700e88000000000000000000000000300000000002e00002d01028000000000001200002f02a6c000002b03018000900050000000000000000000000000000000000000000000000000001100000000000000000000003600000000002f000004006b0000000000000000000000003300000000003400001d00730000000000000a000010017a0000001f0292c0031b80ac000000000000000000000000003000000000000d000016028c800000000000000000140088c00000200150c00026806000000000000000180000250017c000002402320000b780480000000019035b400323401400000367003c000098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300000000000000000000000000000000000000000000001100000000000000000000003500000000001500001c00f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00000000000000000000000000000000000000000000001e00000000000000000000000500000000002d000002007b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000100000000000000000000001b0000000000330000270287c000000000000000000000000000000000000000000000002500000000000000000000002000000000000800001900400000000000000000000000002a00000000000a000026009b0000000000003000002100e60000001d006a4002b2c068000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000000000000000000000000000000000000001d00000000000000000000000000000000002a00001602724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000002900000000000000000000001900000000002b00002401078000000000000000000000000000000000000000000000000e00000000000000000000000d0000000000210000360176c000000000000000000000002800000000000b00001a034b40000000000003000004014980000025005480001800c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000400000000000000000000002500000000000e00000600b0c000000000000000000000000000000000000000000000002400000000000000000000001a0000000000140000310113c000000000000000000000000800000000001b0000300338c000000000001f000013036ac000000d02664001240084000000000000000000000000000000000000000000000000001800000000000000000000000200000000002300001502274000000000000000000000001200000000002000003201634000000000000f00002d02c70000001102ed8002abc020000000000000000000000000001000000000003500002e00314000000000003200003302918000000901c58001ea00c0000000000000002f00000c0159c00000000131c001f500080000000017024040023880280000018d00c40000d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000001200000000000000000000001000000000003400001401b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600000000000000000000000000000000000000000000002e00000000000000000000001d00000000000400002c00218000000000000000000000000000000000000000000000003300000000000000000000000100000000001a0000320269c000000000000000000000002400000000001f0000070180c000000000003600000902520000002f020340029140a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000002b00000000000000000000002900000000000000003601598000000000000000000000000000000000000000000000000600000000000000000000002800000000001800002a02370000000000000000000000000d00000000000c00002003558000000000002700000a019cc000000f0034c002410004000000000000000000000000000000000000000000000000000b00000000000000000000000300000000002400000d00528000000000000000000000002300000000001900001303040000000000000700001a02fc8000001e012d4000c94044000000000000000000000000001700000000000200002201484000000000001100001f03154000000e02cac0010b40d8000000000000001c00003402d3c0000031032a000086c074000000002e00b5000004807800000168c08800005c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000002f00000000000000000000001100000000001c00003301368000000000000000000000000000000000000000000000001500000000000000000000002d00000000002900000302b08000000000000000000000003200000000000100001903194000000000002300001e0065c000003500890002e7c0a0000000000000000000000000000000000000000000000000000800000000000000000000002a00000000002800000003550000000000000000000000000500000000002700001703688000000000000c00000b01fd0000002600960000e3c08c000000000000000000000000000a00000000000f00002300c100000000000022000018012bc0000006019b8001d4402c00000000000000160000020214c000001001ec0000dac070000000001b033b00030c401c000002d28000000054000000000000000000000000000000000000000000000000000000001f00000000000000000000002e00000000001000001b03248000000000000000000000001400000000002c00002800fa80000000000031000001018c0000002201d1400341c0b40000000000000000000000000007000000000036000027000d00000000000004000026016d4000000b00a78002520034000000000000000900000e0222c0000021017440005600a4000000001500280001c74030000001ac80bc0000b0000000000000000000000000000000001e00000000002d00001c01ac4000000000001300002b0273800000300015c0021a40cc000000000000000600003502600000000302554000a24090000000000800d8400205801000000140806c000064000000000000000000001d00002c01b64000001202a98002f04080000000000503494000f9002400000073007c00004c000000000000002902b680011d80b80000004cc0380000180000000000028a804000000c00000000009c0000000000000000000000

def PERM13 : ℕ := 0x36c19a847b52049c5b867a2310923a7b5468c109321cba485760685217ba493c0cb842931765a083276a94b5c10341627a9b85c04c2687a93b510985c6a42317b06c259ba8743103a256987bc4107439ba56c821036a1c5789b420a3428695b71c0ca312896b574063218c4597ba0a623187954cb06ba829537c410352b7a941c860b58169a3427c05c6729ba31480584c17ba9326062891c7ba4350843765ac9b210653ac7498b21096852bc7a31402371ca94865b0293ab68547c109231ca5748b60a47218b95c360b67c293a81540815c7a9463b20456879a3b1c20c7168ba493520743615cba9280783c6ba4921505738b9ca462106c4b87a5932109658bca74321093547a6cb8120523168ac497b0a931267b854c0a7421b89365c0c6172938a54b087c45a9b3261032456ca971b8025896ac437b1095ba167c4382052916b8c7a340758bc96a342106c4528b79a3104356b8a97c210b43a968c752108549c67ba3210

def BASE13 : List ℕ := [523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357]

def COL10 : ℕ := 0x2300000000000000000000000000000000000000000000002900000000000000000000002800000000002700002602590000000000000000000000000000000000000000000000001c00000000000000000000001500000000000900000c01774000000000000000000000002200000000001b00000800b58000000000002100001a00728000002001934001f60078000000000000000000000000000000000000000000000000001e0000000000000000000000160000000000060000020187c000000000000000000000001d0000000000150000050015c000000000001c00001b00400000002201a0c002164080000000000000000000000000002400000000000e00000d0009400000000000050000100123c000000a0141c001104098000000000000002300001400c18000000400f4400094c04000000000290132c00033802000000284800800009c000000000000000000000000000000000000000000000000000000002000000000000000000000000e00000000000400000001084000000000000000000000001f0000000000140000030063c000000000001e00001300214000001d01204001c44088000000000000000000000000000100000000002800000701308000000000001100001901ba4000000b0162000245000c000000000000000000002700d48000001001868000a5408c000000000602630000f5c024000000594038000010000000000000000000000000000000000a0000000000190000120082c000000000000d00002502768000000f0294c00152403000000000000000090000180111c000000c02498000ea006c000000000801740000b8c050000000758028000034000000000000000000000300002602110000001701d9c001a88014000000001f022600020780a000000236c070000018000000000000000202580001670064000001e8407c0000a40000000000001900540000740000000000000000000000000000000000

def PERM10 : ℕ := 0x718342956089352671404783291560683527194041756932806458932170936825741075432981607546392180486932175048653927106593827140659483721098736524107943582160715634289047693285106493721580416753928065394821709678532410914375826019563742805189324670156739248058394217601563428970538976241054397862107532846910176543298054398627107532869140367482591018536429706783459210945326871076832195401635972840348657291016438952704957863210

def BASE10 : List ℕ := [15, 113, 402, 676, 840]

theorem good13 : Good (colOf 13 55 COL13 (by norm_num)) :=
  good_colOf 13 55 COL13 PERM13 BASE13 (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem good10 : Good (colOf 10 42 COL10 (by norm_num)) :=
  good_colOf 10 42 COL10 PERM10 BASE10 (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem min13 : Minimum 13 55 := by
  refine ⟨⟨_, good13⟩, fun r ⟨c, hc⟩ => ?_⟩
  have h1 := pair_bound hc
  have h2 : (13 - 2).choose 2 = 55 := by decide
  omega

theorem min12 : Minimum 12 55 := by
  refine ⟨feas_mono (by norm_num) ⟨_, good13⟩, fun r ⟨c, hc⟩ => ?_⟩
  have h1 := (conj3 (by norm_num) c hc).1 (by norm_num)
  norm_num at h1
  omega

theorem min11 : Minimum 11 55 := by
  refine ⟨feas_mono (by norm_num) ⟨_, good13⟩, fun r ⟨c, hc⟩ => ?_⟩
  have h1 := lower_of_cls (fun j => cls_le_of hc 6 (by norm_num) j)
  have h2 : (11 : ℕ).choose 4 = 330 := by decide
  omega

theorem min10 : Minimum 10 42 := by
  refine ⟨⟨_, good10⟩, fun r ⟨c, hc⟩ => ?_⟩
  have h1 := lower_of_cls (fun j => cls_le_of hc 5 (by norm_num) j)
  have h2 : (10 : ℕ).choose 4 = 210 := by decide
  omega

end OMA.Aux363198

theorem OMA.solution : type_of% @OMA.S_mo_363198.main := by
  refine ⟨⟨OMA.Aux363198.min10, OMA.Aux363198.min11, OMA.Aux363198.min12, OMA.Aux363198.min13⟩,
    fun c hc => OMA.Aux363198.conj2 c hc, fun hn c hc => OMA.Aux363198.conj3 hn c hc,
    fun hn c => OMA.Aux363198.conj4 hn c, fun hL n hn hN => OMA.Aux363198.conj5 hL n hn hN,
    OMA.Aux363198.conj6⟩
