import OMAReductions.R_Erdos82_erdos_82_R3
import Mathlib

-- Erdos-Szemeredi (1972) sparse-graph Ramsey bound: maximum independent set among low-degree
-- vertices, pigeonhole on neighbourhood patterns, then Erdos-Szekeres (argument as in
-- arXiv 2602.03865, Case 3). Proof by proverF2.

namespace OMA.P_E82R3H2

open Finset
open scoped Classical

section
variable {V : Type} (H : SimpleGraph V)

/-- clique -/
def IsCl (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v
/-- independent set -/
def IsIn (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

theorem single_cl (v : V) : IsCl H {v} := by
  intro u hu w hw huw
  rw [mem_singleton] at hu hw
  exact absurd (hu.trans hw.symm) huw

theorem single_in (v : V) : IsIn H {v} := by
  intro u hu w hw
  rw [mem_singleton] at hu hw
  rw [hu, hw]
  exact H.irrefl

/-- Erdos-Szekeres. -/
theorem es : ∀ n a b : ℕ, a + b = n → ∀ W : Finset V, (a + b).choose a ≤ W.card →
    (∃ S ⊆ W, a + 1 ≤ S.card ∧ IsCl H S) ∨ (∃ S ⊆ W, b + 1 ≤ S.card ∧ IsIn H S) := by
  intro n
  induction n with
  | zero =>
    intro a b hab W hW
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    have hWne : W.Nonempty := by
      rw [← Finset.card_pos]; simpa using hW
    obtain ⟨v, hv⟩ := hWne
    left
    exact ⟨{v}, by simpa using hv, by simp, single_cl H v⟩
  | succ n ih =>
    intro a b hab W hW
    have hWne : W.Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le (Nat.choose_pos (by omega)) hW
    obtain ⟨v, hv⟩ := hWne
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      left
      exact ⟨{v}, by simpa using hv, by simp, single_cl H v⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      right
      exact ⟨{v}, by simpa using hv, by simp, single_in H v⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hsum : ((W.erase v).filter (fun w => H.Adj v w)).card +
        ((W.erase v).filter (fun w => ¬ H.Adj v w)).card = W.card - 1 := by
      rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
    have hpas : (a' + 1 + (b' + 1)).choose (a' + 1) =
        (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
      rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by ring, Nat.choose_succ_succ,
        show a' + b' + 1 = a' + (b' + 1) by ring, show a' + (b' + 1) = a' + 1 + b' by ring]
    rw [hpas] at hW
    by_cases h1 : (a' + (b' + 1)).choose a' ≤ ((W.erase v).filter (fun w => H.Adj v w)).card
    · rcases ih a' (b' + 1) (by omega) _ h1 with ⟨S, hS, hcard, hcl⟩ | ⟨S, hS, hcard, hin⟩
      · left
        have hvS : v ∉ S := fun h => by
          have := hS h
          simp at this
        refine ⟨insert v S, ?_, ?_, ?_⟩
        · intro x hx
          rw [mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact (mem_erase.mp (mem_filter.mp (hS hx)).1).2
        · rw [card_insert_of_notMem hvS]; omega
        · intro x hx y hy hxy
          rw [mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact (mem_filter.mp (hS hy)).2
          · exact ((mem_filter.mp (hS hx)).2).symm
          · exact hcl x hx y hy hxy
      · right
        exact ⟨S, fun x hx => (mem_erase.mp (mem_filter.mp (hS hx)).1).2, hcard, hin⟩
    · have h2 : (a' + 1 + b').choose (a' + 1) ≤
          ((W.erase v).filter (fun w => ¬ H.Adj v w)).card := by omega
      rcases ih (a' + 1) b' (by omega) _ h2 with ⟨S, hS, hcard, hcl⟩ | ⟨S, hS, hcard, hin⟩
      · left
        exact ⟨S, fun x hx => (mem_erase.mp (mem_filter.mp (hS hx)).1).2, hcard, hcl⟩
      · right
        have hvS : v ∉ S := fun h => by
          have := hS h
          simp at this
        refine ⟨insert v S, ?_, ?_, ?_⟩
        · intro x hx
          rw [mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact (mem_erase.mp (mem_filter.mp (hS hx)).1).2
        · rw [card_insert_of_notMem hvS]; omega
        · intro x hx y hy
          rw [mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact H.irrefl
          · exact (mem_filter.mp (hS hy)).2
          · exact fun h => (mem_filter.mp (hS hx)).2 h.symm
          · exact hin x hx y hy

end

theorem kk_le (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h1 : ((k : ℝ) ^ k / k.factorial) ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have h2 : Real.exp (k : ℝ) ≤ 3 ^ k := by
    have e : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h3 : (k : ℝ) ^ k ≤ 3 ^ k * k.factorial := by
    rw [div_le_iff₀ hf] at h1
    calc (k : ℝ) ^ k ≤ Real.exp k * k.factorial := h1
      _ ≤ 3 ^ k * k.factorial := mul_le_mul_of_nonneg_right h2 hf.le
  exact_mod_cast h3

theorem choose_mul_pow_le (n k : ℕ) : n.choose k * k ^ k ≤ (3 * n) ^ k := by
  have h1 : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
  have h2 := kk_le k
  calc n.choose k * k ^ k ≤ n.choose k * (3 ^ k * k.factorial) := Nat.mul_le_mul_left _ h2
    _ = 3 ^ k * (k.factorial * n.choose k) := by ring
    _ ≤ 3 ^ k * n ^ k := Nat.mul_le_mul_left _ h1
    _ = (3 * n) ^ k := by rw [mul_pow]

theorem choose_le_of (n k c : ℕ) (hk : 1 ≤ k) (h : n ≤ c * k) : n.choose k ≤ (3 * c) ^ k := by
  have h1 := choose_mul_pow_le n k
  have h2 : (3 * n) ^ k ≤ (3 * c * k) ^ k := Nat.pow_le_pow_left (by nlinarith) k
  have h3 : 0 < k ^ k := pow_pos (by omega) k
  rw [mul_pow (3 * c) k k] at h2
  exact Nat.le_of_mul_le_mul_right (h1.trans h2) h3

theorem sum_choose_le (n : ℕ) : ∀ s : ℕ, ∑ j ∈ range (s + 1), n.choose j ≤ (n + s).choose s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    have h1 : n.choose (s + 1) ≤ (n + s).choose (s + 1) := Nat.choose_le_choose _ (by omega)
    have h2 : (n + (s + 1)).choose (s + 1) = (n + s).choose s + (n + s).choose (s + 1) := by
      rw [show n + (s + 1) = (n + s) + 1 by ring, Nat.choose_succ_succ]
    omega

theorem aux_pow (M : ℕ) (hM : 1 ≤ M) : 8 * (12 * M + 4) * M ≤ 2 ^ (12 * M) := by
  have h1 : M < 2 ^ M := M.lt_two_pow_self
  have h2 : M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul h1.le h1.le
  have h3 : 2 ^ (12 * M) = 2 ^ (10 * M) * (2 ^ M * 2 ^ M) := by
    rw [← pow_add, ← pow_add]; ring_nf
  have h4 : 128 ≤ 2 ^ (10 * M) := by
    calc 128 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (10 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h3]
  calc 8 * (12 * M + 4) * M ≤ 128 * (M * M) := by nlinarith
    _ ≤ 2 ^ (10 * M) * (2 ^ M * 2 ^ M) := Nat.mul_le_mul h4 h2


theorem not_adj_of {m : ℕ} (H : SimpleGraph (Fin m)) (A A' : Finset (Fin m)) (q a : Fin m)
    (hfq : A.filter (fun x => H.Adj q x) = A') (ha : a ∈ A) (ha' : a ∉ A') : ¬ H.Adj q a := by
  intro hadj
  apply ha'
  rw [← hfq]
  exact mem_filter.mpr ⟨ha, hadj⟩

theorem main (M p r : ℕ) (hM : 1 ≤ M) (hp : p = 12 * M) (hr : r = 2 ^ p) (m : ℕ)
    (hm : 2 ^ (2 ^ (p + 1)) + 21 ≤ m) (H : SimpleGraph (Fin m))
    (hsp : 16 * r * (∑ u : Fin m, (univ.filter (fun v => H.Adj u v)).card) ≤ m * m) :
    ∃ S : Finset (Fin m), M * (Nat.log 2 m + 1) ≤ S.card ∧ (IsCl H S ∨ IsIn H S) := by
  have hpow : 8 * (p + 4) * M ≤ r := by rw [hr, hp]; exact aux_pow M hM
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_two_pow
  have hm21 : 21 ≤ m := le_trans (Nat.le_add_left 21 _) hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.log 2 m := ⟨_, rfl⟩
  rw [← ht]
  have htm : 2 ^ t ≤ m := by rw [ht]; exact Nat.pow_log_le_self 2 hm0
  have ht2 : 2 ^ (p + 1) ≤ t := by
    rw [ht]; exact Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.le_add_right _ _) hm)
  obtain ⟨L, hL⟩ : ∃ L, L = M * (t + 1) := ⟨_, rfl⟩
  rw [← hL]
  have hp2 : p < r := by rw [hr]; exact p.lt_two_pow_self
  have hr2 : 2 ^ (p + 1) = 2 * r := by rw [pow_succ, hr]; ring
  have ht2' : 2 * r ≤ t := hr2 ▸ ht2
  have htp : 2 * p ≤ t := by omega
  obtain ⟨u, hu⟩ : ∃ u, t = p + u := ⟨t - p, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 ^ u := ⟨_, rfl⟩
  have hu2 : u < w := by rw [hw]; exact u.lt_two_pow_self
  have h16 : 16 * M ≤ r := by nlinarith
  have h8L : 8 * L ≤ m := by
    have e1 : 2 ^ t = r * w := by rw [hu, pow_add, hr, hw]
    have e2 : t + 1 ≤ 2 * w := by omega
    calc 8 * L = 8 * M * (t + 1) := by rw [hL]; ring
      _ ≤ 8 * M * (2 * w) := Nat.mul_le_mul_left _ e2
      _ = (16 * M) * w := by ring
      _ ≤ r * w := Nat.mul_le_mul_right _ h16
      _ = 2 ^ t := e1.symm
      _ ≤ m := htm
  have hLt : t + 1 ≤ L := by rw [hL]; nlinarith
  have hrL : 2 * r < L := by omega
  -- degrees
  obtain ⟨d, hd⟩ : ∃ d : Fin m → ℕ, d = fun u => (univ.filter (fun v => H.Adj u v)).card :=
    ⟨_, rfl⟩
  have hsp' : 16 * r * ∑ u, d u ≤ m * m := by rw [hd]; exact hsp
  obtain ⟨V', hV'⟩ : ∃ V' : Finset (Fin m), V' = univ.filter (fun u => 16 * r * d u ≤ 2 * m) :=
    ⟨_, rfl⟩
  have hVh : V'.card + (univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m))).card = m := by
    rw [hV', card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hhigh : 2 * (univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m))).card ≤ m := by
    have e1 : ∑ _u ∈ univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m)), (2 * m + 1) ≤
        ∑ u ∈ univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m)), 16 * r * d u := by
      apply sum_le_sum
      intro u hu
      have := (mem_filter.mp hu).2
      omega
    have e2 : ∑ u ∈ univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m)), 16 * r * d u ≤
        ∑ u, 16 * r * d u := sum_le_sum_of_subset (filter_subset _ _)
    obtain ⟨c, hc⟩ : ∃ c, c = (univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m))).card :=
      ⟨_, rfl⟩
    rw [← hc]
    have e3 : c * (2 * m + 1) ≤ m * m := by
      calc c * (2 * m + 1)
          = ∑ _u ∈ univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m)), (2 * m + 1) := by
            rw [sum_const, smul_eq_mul, hc]
        _ ≤ ∑ u ∈ univ.filter (fun u => ¬ (16 * r * d u ≤ 2 * m)), 16 * r * d u := e1
        _ ≤ ∑ u, 16 * r * d u := e2
        _ = 16 * r * ∑ u, d u := by rw [mul_sum]
        _ ≤ m * m := hsp'
    by_contra hc2
    have hc3 : m < 2 * c := by omega
    nlinarith
  -- maximum independent set inside V'
  obtain ⟨A, hAmem, hAmax⟩ := exists_max_image (V'.powerset.filter (fun S => IsIn H S)) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun u hu => absurd hu (notMem_empty u)⟩⟩
  rw [mem_filter, mem_powerset] at hAmem
  obtain ⟨hAV, hAind⟩ := hAmem
  by_cases hAL : L ≤ A.card
  · exact ⟨A, hAL, Or.inr hAind⟩
  push_neg at hAL
  obtain ⟨s, hs⟩ : ∃ s, s = L / r := ⟨_, rfl⟩
  have hLr : L < r * (s + 1) := by rw [hs]; exact Nat.lt_mul_div_succ L (by omega)
  have hrs : r * s ≤ L := by rw [hs, mul_comm]; exact Nat.div_mul_le_self L r
  have hs1 : 1 ≤ s := by
    by_contra hc
    have : s = 0 := by omega
    rw [this] at hLr
    omega
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = V' \ A := ⟨_, rfl⟩
  have hBcard : B.card = V'.card - A.card := by rw [hB, card_sdiff_of_subset hAV]
  have hGB : (B.filter (fun b => (A.filter (fun a => H.Adj b a)).card ≤ s)).card +
      (B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s)).card = B.card :=
    card_filter_add_card_filter_not _
  -- edges between B and A
  have hedge : ∑ b ∈ B, (A.filter (fun a => H.Adj b a)).card ≤ ∑ a ∈ A, d a := by
    have e1 : ∑ b ∈ B, (A.filter (fun a => H.Adj b a)).card =
        ∑ a ∈ A, (B.filter (fun b => H.Adj b a)).card := by
      simp only [card_filter]
      exact sum_comm
    rw [e1]
    apply sum_le_sum
    intro a _
    rw [hd]
    apply card_le_card
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact hb.2.symm
  have hAdeg : 16 * r * ∑ a ∈ A, d a ≤ A.card * (2 * m) := by
    rw [mul_sum]
    calc ∑ a ∈ A, 16 * r * d a ≤ ∑ _a ∈ A, 2 * m := by
          apply sum_le_sum
          intro a ha
          have := hAV ha
          rw [hV'] at this
          exact (mem_filter.mp this).2
      _ = A.card * (2 * m) := by rw [sum_const, smul_eq_mul]
  have hbad : 8 * (B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s)).card < m := by
    have k1 : (B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s)).card * (s + 1) ≤
        ∑ b ∈ B, (A.filter (fun a => H.Adj b a)).card := by
      calc (B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s)).card * (s + 1)
          = ∑ _b ∈ B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s), (s + 1) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s),
            (A.filter (fun a => H.Adj b a)).card := by
            apply sum_le_sum
            intro b hb
            have := (mem_filter.mp hb).2
            omega
        _ ≤ ∑ b ∈ B, (A.filter (fun a => H.Adj b a)).card :=
            sum_le_sum_of_subset (filter_subset _ _)
    obtain ⟨c, hc⟩ : ∃ c, c = (B.filter (fun b => ¬ (A.filter (fun a => H.Adj b a)).card ≤ s)).card :=
      ⟨_, rfl⟩
    rw [← hc] at k1 ⊢
    have k2 : 16 * r * (c * (s + 1)) ≤ A.card * (2 * m) :=
      le_trans (Nat.mul_le_mul_left _ (k1.trans hedge)) hAdeg
    have k3 : L * (16 * c) ≤ (r * (s + 1)) * (16 * c) := Nat.mul_le_mul_right _ hLr.le
    have k4 : A.card * (2 * m) < L * (2 * m) := Nat.mul_lt_mul_of_pos_right hAL (by omega)
    have k5 : L * (16 * c) < L * (2 * m) := by
      calc L * (16 * c) ≤ (r * (s + 1)) * (16 * c) := k3
        _ = 16 * r * (c * (s + 1)) := by ring
        _ ≤ A.card * (2 * m) := k2
        _ < L * (2 * m) := k4
    have := Nat.lt_of_mul_lt_mul_left k5
    omega
  -- binomial bounds
  obtain ⟨X, hX⟩ : ∃ X, X = (16 * r) ^ s := ⟨_, rfl⟩
  have hC : (L + s).choose s ≤ X := by
    have e1 : L + s ≤ (4 * r) * s := by
      obtain ⟨q, hq⟩ : ∃ q, q = r * s := ⟨_, rfl⟩
      have a1 : s ≤ q := hq ▸ Nat.le_mul_of_pos_left s (by omega)
      have a2 : r ≤ q := hq ▸ Nat.le_mul_of_pos_right r (by omega)
      have a3 : r * (s + 1) = q + r := by rw [hq]; ring
      have a4 : 4 * r * s = 4 * q := by rw [hq]; ring
      have hLr' := hLr
      rw [a3] at hLr'
      rw [a4]
      omega
    calc (L + s).choose s ≤ (3 * (4 * r)) ^ s := choose_le_of _ _ _ hs1 e1
      _ ≤ (16 * r) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = X := hX.symm
  have hX8 : X ^ 8 ≤ 2 * m := by
    have e1 : 16 * r = 2 ^ (p + 4) := by rw [hr, pow_add]; ring
    have e2 : 8 * (p + 4) * s ≤ t + 1 := by
      have : M * (8 * (p + 4) * s) ≤ M * (t + 1) := by
        calc M * (8 * (p + 4) * s) = (8 * (p + 4) * M) * s := by ring
          _ ≤ r * s := Nat.mul_le_mul_right _ hpow
          _ ≤ L := hrs
          _ = M * (t + 1) := hL
      exact Nat.le_of_mul_le_mul_left this (by omega)
    calc X ^ 8 = 2 ^ (8 * (p + 4) * s) := by rw [hX, e1, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) e2
      _ = 2 * 2 ^ t := by rw [pow_succ]; ring
      _ ≤ 2 * m := by omega
  have h8x : 8 * (X * X) ≤ m := by
    by_contra hc
    push_neg at hc
    have e1 : m ^ 4 < (8 * (X * X)) ^ 4 := Nat.pow_lt_pow_left hc (by norm_num)
    have e2 : (8 * (X * X)) ^ 4 = 4096 * X ^ 8 := by ring
    have e3 : 9261 * m ≤ m ^ 3 * m := by
      calc 9261 * m = 21 ^ 3 * m := by norm_num
        _ ≤ m ^ 3 * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm21 3)
    have e4 : m ^ 4 = m ^ 3 * m := by ring
    rw [e2] at e1
    linarith
  -- good vertices
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X * X := ⟨_, rfl⟩
  have h8Y : 8 * Y ≤ m := hY ▸ h8x
  have hgood : X * X < (B.filter (fun b => (A.filter (fun a => H.Adj b a)).card ≤ s)).card := by
    rw [← hY]
    omega
  -- pigeonhole over neighbourhood patterns
  have hmaps : ∀ b ∈ B.filter (fun b => (A.filter (fun a => H.Adj b a)).card ≤ s),
      A.filter (fun a => H.Adj b a) ∈ (range (s + 1)).biUnion (fun j => A.powersetCard j) := by
    intro b hb
    rw [mem_biUnion]
    refine ⟨(A.filter (fun a => H.Adj b a)).card, ?_, ?_⟩
    · rw [mem_range]
      have := (mem_filter.mp hb).2
      omega
    · rw [mem_powersetCard]
      exact ⟨filter_subset _ _, rfl⟩
  have hT : ((range (s + 1)).biUnion (fun j => A.powersetCard j)).card ≤ X := by
    calc ((range (s + 1)).biUnion (fun j => A.powersetCard j)).card
        ≤ ∑ j ∈ range (s + 1), (A.powersetCard j).card := card_biUnion_le
      _ = ∑ j ∈ range (s + 1), A.card.choose j := by
          apply sum_congr rfl
          intro j _
          rw [card_powersetCard]
      _ ≤ (A.card + s).choose s := sum_choose_le _ _
      _ ≤ (L + s).choose s := Nat.choose_le_choose _ (by omega)
      _ ≤ X := hC
  have hR : (L - 1 + s).choose (L - 1) ≤ X := by
    rw [Nat.choose_symm_add]
    exact (Nat.choose_le_choose _ (by omega)).trans hC
  have hpig : ((range (s + 1)).biUnion (fun j => A.powersetCard j)).card *
      ((L - 1 + s).choose (L - 1) - 1) <
      (B.filter (fun b => (A.filter (fun a => H.Adj b a)).card ≤ s)).card := by
    calc ((range (s + 1)).biUnion (fun j => A.powersetCard j)).card *
        ((L - 1 + s).choose (L - 1) - 1) ≤ X * X := Nat.mul_le_mul hT (by omega)
      _ < _ := hgood
  obtain ⟨A', hA'T, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpig
  have hA'A : A' ⊆ A ∧ A'.card ≤ s := by
    rw [mem_biUnion] at hA'T
    obtain ⟨j, hj, hj'⟩ := hA'T
    rw [mem_powersetCard] at hj'
    rw [mem_range] at hj
    exact ⟨hj'.1, by omega⟩
  -- Erdos-Szekeres inside the fiber
  rcases es H _ (L - 1) s rfl ((B.filter (fun b => (A.filter (fun a => H.Adj b a)).card ≤ s)).filter
      (fun b => A.filter (fun a => H.Adj b a) = A')) (by omega) with ⟨S, hS, hcard, hcl⟩ | ⟨Q, hQ, hcard, hin⟩
  · exact ⟨S, by omega, Or.inl hcl⟩
  · exfalso
    have hQmem : ∀ q ∈ Q, q ∈ V' ∧ q ∉ A ∧ A.filter (fun a => H.Adj q a) = A' := by
      intro q hq
      have h1 := mem_filter.mp (hQ hq)
      have h2 := mem_filter.mp h1.1
      rw [hB, mem_sdiff] at h2
      exact ⟨h2.1.1, h2.1.2, h1.2⟩
    have hdisj : Disjoint (A \ A') Q := by
      rw [disjoint_left]
      intro x hx hxQ
      exact (hQmem x hxQ).2.1 (mem_sdiff.mp hx).1
    have hnew : (A \ A') ∪ Q ∈ V'.powerset.filter (fun S => IsIn H S) := by
      rw [mem_filter, mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_union] at hx
        rcases hx with hx | hx
        · exact hAV (mem_sdiff.mp hx).1
        · exact (hQmem x hx).1
      · intro x hx y hy
        rw [mem_union] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hAind x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
        · intro hxy
          exact not_adj_of H A A' y x (hQmem y hy).2.2 (mem_sdiff.mp hx).1
            (mem_sdiff.mp hx).2 hxy.symm
        · exact not_adj_of H A A' x y (hQmem x hx).2.2 (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
        · exact hin x hx y hy
    have hle := hAmax _ hnew
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hA'A.1] at hle
    have : A'.card ≤ A.card := card_le_card hA'A.1
    omega

end OMA.P_E82R3H2

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R3.H2 := by
  intro M hM
  refine ⟨16 * 2 ^ (12 * M), by
    have : 1 ≤ 2 ^ (12 * M) := Nat.one_le_two_pow
    omega, 2 ^ (2 ^ (12 * M + 1)) + 21, ?_⟩
  intro m hm H hsp
  exact OMA.P_E82R3H2.main M (12 * M) (2 ^ (12 * M)) hM rfl rfl m hm H hsp
