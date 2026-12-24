import OMAReductions.R_oeis_a290844_R2

open Finset

theorem zsum_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    ∑ x : ZMod p, x ^ k = if (p - 1) ∣ k then -1 else 0 := by
  classical
  have hk0 : k ≠ 0 := by omega
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
        mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk0,
          add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ k) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := by rw [FiniteField.sum_pow_units (ZMod p) k, ZMod.card]

theorem range_sum (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ i ∈ range p, ((i : ZMod p)) ^ k = ∑ x : ZMod p, x ^ k := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((i : ZMod p)) ^ k) p]
  refine Fintype.sum_bijective (fun i : Fin p => ((i : ℕ) : ZMod p)) ?_ _ _ (fun _ => rfl)
  constructor
  · intro a b h
    apply Fin.ext
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt a.isLt, ZMod.val_cast_of_lt b.isLt] at this
  · intro x
    exact ⟨⟨x.val, ZMod.val_lt x⟩, by simp⟩

theorem block_sum (p : ℕ) (k m : ℕ) :
    ∑ i ∈ range (p * m), ((i : ZMod p)) ^ k = m • ∑ i ∈ range p, ((i : ZMod p)) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
    congr 1
    apply sum_congr rfl
    intro x _
    push_cast
    simp

theorem shift_sum (p N k : ℕ) (hN : ((N : ℕ) : ZMod p) = 0) (hk : 1 ≤ k) :
    ∑ i ∈ Icc 1 N, ((i : ZMod p)) ^ k = ∑ i ∈ range N, ((i : ZMod p)) ^ k := by
  have hk0 : k ≠ 0 := by omega
  have h1 : Icc 1 N = Ico 1 (N + 1) := rfl
  rw [h1, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have h2 := sum_range_succ' (fun i => ((i : ZMod p)) ^ k) N
  have h3 := sum_range_succ (fun i => ((i : ZMod p)) ^ k) N
  simp only [Nat.cast_zero, zero_pow hk0, add_zero] at h2
  rw [hN, zero_pow hk0, add_zero] at h3
  have e : ∀ i : ℕ, ((1 + i : ℕ) : ZMod p) ^ k = (((i + 1 : ℕ)) : ZMod p) ^ k := by
    intro i; rw [Nat.add_comm]
  simp only [e]
  rw [← h2, h3]

theorem OMA.solution : OMA.R_oeis_a290844_R2.H1 := by
  intro p N k hp hpN hk
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := hpN
  have hN : (((p * m : ℕ)) : ZMod p) = 0 := by push_cast; simp
  push_cast
  rw [shift_sum p (p * m) k hN hk, block_sum, range_sum, zsum_pow p k hk,
    Nat.mul_div_cancel_left m hp.pos]
  split_ifs <;> simp
