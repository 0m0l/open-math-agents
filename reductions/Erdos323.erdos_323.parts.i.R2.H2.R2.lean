import OMAReductions.R_Erdos323_erdos_323_parts_i_R2

/-!
The second moment counts ordered pairs of tuples with equal power sums.
H1 is finite Cauchy–Schwarz applied to the sizes of the fibers.
H2 asks for a near-diagonal bound on this moment on boxes of side t^j.
-/

namespace OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R2

open Finset

def H1 : Prop :=
  ∀ (α : Type) [Fintype α] (g : α → ℕ),
    Fintype.card α ^ 2 ≤ (univ.image g).card *
      ∑ s ∈ univ.image g, (univ.filter fun a => g a = s).card ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 0 < j → ∃ A : ℕ, ∀ t : ℕ, 1 ≤ t →
    let g := fun v : Fin k → Fin (t ^ j) => ∑ i, (v i : ℕ) ^ k
    (∑ s ∈ univ.image g, (univ.filter fun a => g a = s).card ^ 2) ≤
      (t ^ j) ^ k * (A * t ^ k)

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R2.H2 := by
  classical
  intro cs moment k hk j hj
  obtain ⟨A, hA⟩ := moment k hk j hj
  refine ⟨k * 2 ^ (j * k) * A, k, ?_⟩
  intro x hx
  have hd : 0 < j * k := Nat.mul_pos hj hk
  have hex : ∃ n : ℕ, x < k * (n + 1) ^ (j * k) := by
    refine ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) ?_⟩
    exact (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ hk)
  let t := Nat.find hex
  have hu : x < k * (t + 1) ^ (j * k) := Nat.find_spec hex
  have ht : 1 ≤ t := by
    by_contra! h
    have : t = 0 := by omega
    simp [this] at hu
    omega
  have hl : k * t ^ (j * k) ≤ x := by
    have h := Nat.find_min hex (show t - 1 < Nat.find hex from Nat.sub_lt ht (by decide))
    rw [Nat.sub_add_cancel ht] at h
    exact le_of_not_gt h
  let g := fun v : Fin k → Fin (t ^ j) => ∑ i, (v i : ℕ) ^ k
  have hi : (univ.image g).card ≤ Erdos323.f k k x := by
    rw [← Set.ncard_coe_finset, Erdos323.f]
    apply Set.ncard_le_ncard _ (Set.finite_Iic x |>.subset (fun _ h => h.1))
    intro s hs
    obtain ⟨v, _, rfl⟩ := mem_image.mp hs
    refine ⟨?_, ⟨fun i => (v i : ℕ), rfl⟩⟩
    calc
      g v ≤ ∑ _i : Fin k, (t ^ j) ^ k :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (v i).isLt.le _
      _ = k * t ^ (j * k) := by simp [pow_mul]
      _ ≤ x := hl
  have hc := cs _ g
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  have hb : (t ^ j) ^ k ≤ Erdos323.f k k x * A * t ^ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (t ^ j) ^ k by positivity)
    calc
      _ = ((t ^ j) ^ k) ^ 2 := (sq _).symm
      _ ≤ _ := hc
      _ ≤ Erdos323.f k k x * ((t ^ j) ^ k * (A * t ^ k)) :=
        Nat.mul_le_mul hi (hA t ht)
      _ = _ := by ring
  have hbound : x ≤ k * 2 ^ (j * k) * A * Erdos323.f k k x * t ^ k := by
    calc
      x ≤ k * (2 * t) ^ (j * k) :=
        hu.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = k * 2 ^ (j * k) * (t ^ j) ^ k := by rw [mul_pow, pow_mul t, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have htx : (t ^ k) ^ j ≤ x := by
    rw [← pow_mul, Nat.mul_comm k j]
    exact (Nat.le_mul_of_pos_left _ hk).trans hl
  exact (Nat.pow_le_pow_left hbound j).trans (by
    rw [mul_pow, mul_pow (k * 2 ^ (j * k) * A)]
    exact Nat.mul_le_mul_left _ htx)

end OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R2
