import OMAReductions.R_oeis_a230299_R1_H1_R1

/-!
Zero-sorry proof of `OMA.R_oeis_a230299_R1_H1_R1.H1`:
For every `k ≥ 1`, if the 5 base anchors `10^k + d` (`d ∈ {1, 3, 4, 6, 7}`)
meet `10^k` under `digitAdd`, and every same-residue adjacent pair `(x, x + 9)`
with `¬ 3 ∣ x` in `Finset.Ico (10^k) (10^k + 9*k)` meets under `digitAdd`, then
all `¬ 3 ∣ x` elements in that window reach a single common target `y`.
-/

namespace OMA.Proof_oeis_a230299_R1_H1_R1_H1
open OMA.S_oeis_a230299

lemma ten_pow_mod_nine (k : ℕ) : 10^k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

lemma meets_trans {x y z : ℕ}
    (h₁ : ∃ i j : ℕ, digitAdd^[i] x = digitAdd^[j] y)
    (h₂ : ∃ p q : ℕ, digitAdd^[p] y = digitAdd^[q] z) :
    ∃ a b : ℕ, digitAdd^[a] x = digitAdd^[b] z := by
  obtain ⟨i, j, hij⟩ := h₁
  obtain ⟨p, q, hpq⟩ := h₂
  refine ⟨p + i, j + q, ?_⟩
  rw [Function.iterate_add_apply, hij,
      ← Function.iterate_add_apply, Nat.add_comm p j,
      Function.iterate_add_apply, hpq, ← Function.iterate_add_apply]

lemma meets_anchor_of_base_and_adj (k : ℕ) (_hk : 1 ≤ k)
    (hbase : ∀ d ∈ ({1, 3, 4, 6, 7} : Finset ℕ),
      ∃ i j : ℕ, digitAdd^[i] (10^k) = digitAdd^[j] (10^k + d))
    (hadj : ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (¬ 3 ∣ x) → (x + 9 < 10^k + 9*k) →
      ∃ i j : ℕ, digitAdd^[i] x = digitAdd^[j] (x + 9))
    (d : ℕ) (hd : d ∈ ({0, 1, 3, 4, 6, 7} : Finset ℕ)) :
    ∀ m : ℕ, m < k →
      ∃ i j : ℕ, digitAdd^[i] (10^k) = digitAdd^[j] (10^k + d + 9*m) := by
  have hmod := ten_pow_mod_nine k
  have hd_cases : d = 0 ∨ d ∈ ({1, 3, 4, 6, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    omega
  have hd_lt : d < 9 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  have hd_nd3 : ¬ 3 ∣ (10^k + d) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  intro m hm
  induction m with
  | zero =>
    rcases hd_cases with rfl | hd'
    · exact ⟨0, 0, by simp⟩
    · simpa using hbase d hd'
  | succ m ih =>
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hx_mem : 10^k + d + 9*m ∈ Finset.Ico (10^k) (10^k + 9*k) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hx_nd3 : ¬ 3 ∣ (10^k + d + 9*m) := by omega
    have hx_lt : 10^k + d + 9*m + 9 < 10^k + 9*k := by omega
    have hstep := hadj (10^k + d + 9*m) hx_mem hx_nd3 hx_lt
    have heq : 10^k + d + 9*(m + 1) = 10^k + d + 9*m + 9 := by omega
    rw [heq]
    exact meets_trans hprev hstep

lemma common_target_of_meets_anchor (a : ℕ) (T : Finset ℕ)
    (h : ∀ x ∈ T, ∃ i j : ℕ, digitAdd^[i] a = digitAdd^[j] x) :
    ∃ y : ℕ, (∃ m : ℕ, digitAdd^[m] a = y) ∧ ∀ x ∈ T, ∃ j : ℕ, digitAdd^[j] x = y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨a, ⟨0, rfl⟩, fun _ hx => by simp at hx⟩
  | @insert b T _ ih =>
    have hT : ∀ x ∈ T, ∃ i j : ℕ, digitAdd^[i] a = digitAdd^[j] x :=
      fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨y, ⟨m, hm⟩, hy⟩ := ih hT
    obtain ⟨i, j, hij⟩ := h b (Finset.mem_insert_self b T)
    refine ⟨digitAdd^[i] y, ⟨i + m, by rw [Function.iterate_add_apply, hm]⟩, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · refine ⟨m + j, ?_⟩
      rw [Function.iterate_add_apply, ← hij,
          ← Function.iterate_add_apply, Nat.add_comm m i,
          Function.iterate_add_apply, hm]
    · obtain ⟨t, ht⟩ := hy x hxT
      exact ⟨i + t, by rw [Function.iterate_add_apply, ht]⟩

end OMA.Proof_oeis_a230299_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a230299_R1_H1_R1.H1 := by
  intro k hk hbase hadj
  have hmod := OMA.Proof_oeis_a230299_R1_H1_R1_H1.ten_pow_mod_nine k
  let T : Finset ℕ := (Finset.Ico (10^k) (10^k + 9*k)).filter (fun x => ¬ 3 ∣ x)
  have hmeet : ∀ x ∈ T, ∃ i j : ℕ,
      OMA.S_oeis_a230299.digitAdd^[i] (10^k) = OMA.S_oeis_a230299.digitAdd^[j] x := by
    intro x hx
    obtain ⟨hxIco, hnd3⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hxIco
    let r := x - 10^k
    let d := r % 9
    let m := r / 9
    have hd_mem : d ∈ ({0, 1, 3, 4, 6, 7} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hm_lt : m < k := by omega
    have hx_eq : x = 10^k + d + 9*m := by omega
    rw [hx_eq]
    exact OMA.Proof_oeis_a230299_R1_H1_R1_H1.meets_anchor_of_base_and_adj
      k hk hbase hadj d hd_mem m hm_lt
  obtain ⟨y, _, hy⟩ :=
    OMA.Proof_oeis_a230299_R1_H1_R1_H1.common_target_of_meets_anchor (10^k) T hmeet
  exact ⟨y, fun x hx hnd3 => hy x (Finset.mem_filter.mpr ⟨hx, hnd3⟩)⟩
