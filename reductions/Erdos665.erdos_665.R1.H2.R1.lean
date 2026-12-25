import OMAReductions.R_Erdos665_erdos_665_R1

namespace OMA.R_Erdos665_erdos_665_R1_H2_R1

-- Bounded gaps between orders of affine planes with a partition into q arcs.
-- In a field plane the classes can be the graphs y = x² + c.
def H1 : Prop :=
  ∃ D M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ q : ℕ, m ≤ q ∧ q ≤ m + D ∧
      ∃ L : Finset (Finset (Fin q × Fin q)),
        (∀ l ∈ L, l.card = q ∧
          ∀ i : Fin q, (l.filter (fun p => p.1 = i)).card ≤ 2) ∧
        ∀ x y : Fin q × Fin q, x ≠ y → ∃! l, l ∈ L ∧ x ∈ l ∧ y ∈ l

-- Keep all but k rows, then fill to size n. Each thin set loses at most 2k points.
def H2 : Prop :=
  ∀ q k n : ℕ, n ≤ q ^ 2 → q ^ 2 ≤ n + k * q →
    ∃ f : Fin n ↪ (Fin q × Fin q),
      ∀ l : Finset (Fin q × Fin q),
        (∀ i : Fin q, (l.filter (fun p => p.1 = i)).card ≤ 2) →
        let s := Finset.univ.filter (fun x : Fin n => f x ∈ l)
        s.card ≤ l.card ∧ l.card ≤ s.card + 2 * k

theorem main : H1 → H2 → OMA.R_Erdos665_erdos_665_R1.H2 := by
  rintro ⟨D, M, planes⟩ trim
  let k := 2 * (D + 1)
  refine ⟨2 * k + 1, (M + 2 * k + 3) ^ 2, by omega, ?_⟩
  intro n hn
  let r := n.sqrt
  have hr : M + 2 * k + 3 ≤ r := Nat.le_sqrt.mpr (by simpa only [pow_two] using hn)
  have lo : r ^ 2 ≤ n := by simpa only [pow_two] using Nat.sqrt_le n
  have hi : n < (r + 1) ^ 2 := Nat.lt_succ_sqrt' n
  obtain ⟨q, hq, hu, L, sizes, pairs⟩ := planes (r + 1) (by omega)
  have nq : n < q ^ 2 := hi.trans_le (Nat.pow_le_pow_left hq 2)
  have gap : q ^ 2 ≤ n + k * q := by
    have a : q ≤ r + (D + 1) := by omega
    dsimp [k]
    nlinarith [Nat.mul_le_mul_right (q + r) a,
      Nat.mul_le_mul_left (D + 1) (show q + r ≤ 2 * q by omega)]
  have small : q < n := by
    have a : D + 2 < r := by unfold k at hr; omega
    nlinarith
  obtain ⟨f, bound⟩ := trim q k n nq.le gap
  let cut := fun l : Finset (Fin q × Fin q) =>
    Finset.univ.filter (fun x : Fin n => f x ∈ l)
  have mem (x : Fin n) (l : Finset (Fin q × Fin q)) : x ∈ cut l ↔ f x ∈ l := by
    simp [cut]
  refine ⟨L.image cut, ?_, ?_⟩
  · intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨eq, thin⟩ := sizes l hl
    have b : (cut l).card ≤ l.card ∧ l.card ≤ (cut l).card + 2 * k := bound l thin
    refine ⟨by omega, by omega, nq.trans_le (Nat.pow_le_pow_left ?_ 2)⟩
    omega
  · intro x y hxy
    obtain ⟨l, ⟨hl, hx, hy⟩, unique⟩ := pairs (f x) (f y) (f.injective.ne hxy)
    refine ⟨cut l, ⟨Finset.mem_image_of_mem cut hl, (mem x l).mpr hx,
      (mem y l).mpr hy⟩, ?_⟩
    rintro e ⟨he, ex, ey⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact congrArg cut (unique t ⟨ht, (mem x t).mp ex, (mem y t).mp ey⟩)

end OMA.R_Erdos665_erdos_665_R1_H2_R1
