import OMAStatements.S_oeis_a081515
import Mathlib

open Finset OMA.S_oeis_a081515

namespace OMA.R_oeis_a081515_R2

/-- A prime after each triangular number, with slack from the multiples of any
prime p satisfying p^3 ≤ q. For large n the narrowest of these windows has
length of order n^(4/3). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧
  ∀ p : ℕ, p.Prime → p^3 ≤ q →
    q ≤ n*(n+1)/2 + (n/2/p)*(n+1-n/2)

/-- A prime before a potentially admissible semiprime p*r, restricted to
p ≤ r < p^2. The last condition accounts for omitting p from the summands. -/
def H2 : Prop := ∀ n p r : ℕ, 2 ≤ n → p.Prime → r.Prime → p ≤ r → p*r < p^3 →
  n*(n+1)/2 ≤ p*r → (p ≤ n → n*(n+1)/2+n+1 ≤ p*r+p) →
  ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q < p*r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c12063fb1f00ab4f9127de8bc6e1f93c19cf18b/reductions/oeis-a081515.R1.lean#L17
lemma triangle (n : ℕ) : 2*(∑ x ∈ Icc 1 n, x) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.mul_add,ih]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c12063fb1f00ab4f9127de8bc6e1f93c19cf18b/reductions/oeis-a081515.R1.lean#L77
lemma prime_sum {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (ht : n*(n+1)/2 ≤ q) :
    IsCoprimeSum n q := by
  let I := Icc 1 n
  let T := n*(n+1)/2
  let b := n+(q-T)
  have sq := triangle n
  have tsum : ∑ x ∈ I, x = T := by dsimp [I,T]; omega
  have nt : n < T := by dsimp [T]; nlinarith [Nat.div_add_mod (n*(n+1)) 2, Nat.mod_lt (n*(n+1)) (by decide : 0<2), Nat.mul_le_mul_left n hn]
  have bge : n ≤ b := by simp [b]
  have blt : b < q := by dsimp [b]; change T ≤ q at ht; omega
  have nin : n ∈ I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have bnot : b ∉ I.erase n := by
    intro h
    obtain ⟨ne,hi⟩ := mem_erase.mp h
    exact ne (le_antisymm (mem_Icc.mp hi).2 bge)
  refine ⟨insert b (I.erase n),?_,?_,?_⟩
  · rw [card_insert_of_notMem bnot,card_erase_add_one nin]
    simp [I]
  · intro x hx
    have bounds : 0 < x ∧ x < q := by
      rcases mem_insert.mp hx with rfl|mem
      · omega
      · obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_erase.mp mem).2
        omega
    exact ⟨bounds.1,(hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bounds.1 bounds.2)).symm⟩
  · rw [sum_insert bnot]
    have := sum_erase_add I (fun x : ℕ => x) nin
    change T ≤ q at ht
    dsimp only [b]
    omega

/-- The cost of all missing elements, measured against the first n positive integers. -/
theorem missing_cost (S F : Finset ℕ) (n : ℕ) (size : S.card = n)
    (pos : ∀ x ∈ S, 0 < x) (inside : F ⊆ Icc 1 n) (away : Disjoint F S) :
    (∑ x ∈ Icc 1 n, x) + (∑ u ∈ F, (n + 1 - u)) ≤ ∑ x ∈ S, x := by
  let I : Finset ℕ := Icc 1 n
  let C := I ∩ S
  let A := I \ C
  let D := S \ C
  have ci : C ⊆ I := inter_subset_left
  have cs : C ⊆ S := inter_subset_right
  have sizes : A.card = D.card := by
    dsimp [A, D]
    rw [card_sdiff_of_subset ci, card_sdiff_of_subset cs, size]
    simp [I]
  have sub : F ⊆ A := by
    intro u hu
    exact mem_sdiff.mpr ⟨inside hu, fun hc => disjoint_left.mp away hu (mem_inter.mp hc).2⟩
  have loss : (∑ u ∈ F, (n+1-u)) ≤ ∑ u ∈ A, (n+1-u) := sum_le_sum_of_subset sub
  have balance : (∑ x ∈ A, x) + (∑ u ∈ A, (n+1-u)) = A.card * (n+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _u ∈ A, (n + 1) := by
        apply sum_congr rfl
        intro u hu
        have huI : u ∈ Icc 1 n := (mem_sdiff.mp hu).1
        have := (mem_Icc.mp huI).2
        omega
      _ = _ := by simp
  have high : D.card * (n+1) ≤ ∑ x ∈ D, x := by
    calc
      _ = ∑ _u ∈ D, (n+1) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        obtain ⟨hs, hc⟩ := mem_sdiff.mp hu
        have hp := pos u hs
        by_contra! small
        exact hc (mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hs⟩)
  have splitI : (∑ u ∈ A, u) + (∑ u ∈ C, u) = ∑ u ∈ I, u := sum_sdiff ci
  have splitS : (∑ u ∈ D, u) + (∑ u ∈ C, u) = ∑ u ∈ S, u := sum_sdiff cs
  change (∑ u ∈ I, u) + _ ≤ _
  rw [← sizes] at high
  omega

/-- Any prime divisor p excludes all its multiples, including the first k below n/2. -/
theorem small_factor_bound (S : Finset ℕ) (n m p k : ℕ) (size : S.card = n)
    (pos : ∀ x ∈ S, 0 < x ∧ Nat.Coprime x m) (total : ∑ x ∈ S, x = m)
    (prime : p.Prime) (divides : p ∣ m) (range_bound : p*k ≤ n/2) :
    (∑ x ∈ Icc 1 n, x) + k*(n+1-n/2) ≤ m := by
  let F := (Icc 1 k).image (fun j => p*j)
  have bounds {u} (hu : u ∈ F) : 0 < u ∧ u ≤ n/2 ∧ p ∣ u := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    exact ⟨Nat.mul_pos prime.pos lo, (Nat.mul_le_mul_left _ hi).trans range_bound, Nat.dvd_mul_right _ _⟩
  have inside : F ⊆ Icc 1 n := by
    intro u hu
    obtain ⟨lo, hi, _⟩ := bounds hu
    exact mem_Icc.mpr ⟨lo, by omega⟩
  have away : Disjoint F S := by
    apply disjoint_left.mpr
    intro u hu hS
    exact prime.ne_one (Nat.eq_one_of_dvd_coprimes (pos u hS).2 (bounds hu).2.2 divides)
  have count : F.card = k := by
    dsimp [F]
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left prime.pos h)]
    simp
  have cost : k*(n+1-n/2) ≤ ∑ u ∈ F, (n+1-u) := by
    calc
      _ = ∑ _u ∈ F, (n+1-n/2) := by simp [count]
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        have := (bounds hu).2.1
        omega
  have h := missing_cost S F n size (fun x hx => (pos x hx).1) inside away
  omega

private theorem prime_cofactor {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (upper : m < m.minFac ^ 3) :
    ∃ r : ℕ, r.Prime ∧ m.minFac ≤ r ∧ m.minFac*r = m := by
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, prod⟩ := Nat.minFac_dvd m
  change m = p*r at prod
  have rd : r ∣ m := prod.symm ▸ Nat.dvd_mul_left r p
  have rpos : 0 < r := by
    by_contra! h
    have eq : r = 0 := by omega
    simp [eq] at prod
    omega
  have rn : r ≠ 1 := by
    intro h
    have eq : m = p := by simpa only [h, Nat.mul_one] using prod
    exact hc (eq.symm ▸ pp)
  have rp : r.Prime := by
    by_contra nonprime
    have sp := Nat.minFac_prime rn
    have le : p ≤ r.minFac := Nat.minFac_le_of_dvd sp.two_le ((Nat.minFac_dvd r).trans rd)
    have sq := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self rpos nonprime)
    apply upper.not_ge
    calc p^3 = p*p^2 := by ring
         _ ≤ p*r := Nat.mul_le_mul_left _ sq
         _ = m := prod.symm
  exact ⟨r, rp, Nat.minFac_le_of_dvd rp.two_le rd, prod.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081515.main := by
  intro wide semiprime n hn ⟨gt, composite⟩
  by_cases one : n = 1
  · subst n
    have w : IsCoprimeSum 1 1 := ⟨{1}, by simp, by simp, by simp⟩
    exact (Nat.not_lt_of_ge (Nat.sInf_le (s := {m | IsCoprimeSum 1 m}) w)) gt
  have hn2 : 2 ≤ n := by omega
  let m := a n
  let p := m.minFac
  change 1 < m at gt
  change ¬ m.Prime at composite
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨q, hq, ge, window⟩ := wide n hn2
  have w := prime_sum hn2 hq ge
  have ub : m ≤ q := Nat.sInf_le (s := {u | IsCoprimeSum n u}) w
  have lt : m < q := lt_of_le_of_ne ub (fun eq => composite (eq.symm ▸ hq))
  have repr : IsCoprimeSum n m := Nat.sInf_mem (s := {u | IsCoprimeSum n u}) ⟨q, w⟩
  obtain ⟨S, size, pos, total⟩ := repr
  have tsum : (∑ x ∈ Icc 1 n, x) = n*(n+1)/2 := by have := triangle n; omega
  by_cases cube : p^3 ≤ m
  · have pk : p*(n/2/p) ≤ n/2 := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self (n/2) p
    have low := small_factor_bound S n m p (n/2/p) size pos total pp pd pk
    rw [tsum] at low
    have high := window p pp (cube.trans ub)
    omega
  have low : n*(n+1)/2 ≤ m := by
    have h := missing_cost S ∅ n size (fun x hx => (pos x hx).1)
      (empty_subset _) (disjoint_empty_left _)
    simpa only [sum_empty, Nat.add_zero, tsum, total] using h
  have one_cost (hp : p ≤ n) : n*(n+1)/2+n+1 ≤ m+p := by
    have out : p ∉ S := fun hs => (pp.coprime_iff_not_dvd.mp (pos p hs).2) pd
    have inside : ({p} : Finset ℕ) ⊆ Icc 1 n :=
      singleton_subset_iff.mpr (mem_Icc.mpr ⟨pp.one_le, hp⟩)
    have h := missing_cost S {p} n size (fun x hx => (pos x hx).1)
      inside (disjoint_singleton_left.mpr out)
    simp only [sum_singleton, tsum, total] at h
    omega
  have small : m < p^3 := Nat.lt_of_not_ge cube
  obtain ⟨r, rp, order, prod⟩ := prime_cofactor gt composite small
  change p*r = m at prod
  obtain ⟨q', prime, start, before⟩ := semiprime n p r hn2 pp rp order
    (by simpa only [prod] using small) (by simpa only [prod] using low)
    (by simpa only [prod] using one_cost)
  rw [prod] at before
  exact before.not_ge (Nat.sInf_le (s := {u | IsCoprimeSum n u}) (prime_sum hn2 prime start))

end OMA.R_oeis_a081515_R2
