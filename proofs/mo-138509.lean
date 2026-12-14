import OMAStatements.S_mo_138509
import Mathlib

open Equiv Finset

theorem OMA.solution : type_of% @OMA.S_mo_138509.main := by
  classical
  intro V _ G h
  by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
  have us (ε : ℤˣ) (x : ZMod 2) : ε • x = x := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Units.smul_def]
  let A : Matrix V V (ZMod 2) := fun i j => if G.Adj i j then 1 else 0
  have hd0 : A.det = 0 := by
    rw [Matrix.det_apply]
    refine sum_involution (fun σ _ => σ⁻¹) (fun σ _ => ?_) (fun σ _ hne heq => hne ?_)
      (fun _ _ => mem_univ _) fun σ _ => inv_inv σ
    · rw [us, us, show (∏ i, A (σ⁻¹ i) i) = ∏ i, A (σ i) i by
        rw [← Equiv.prod_comp σ]; exact prod_congr rfl fun i _ => by simp [A, G.adj_comm]]
      exact CharTwo.add_self_eq_zero _
    · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨a, ha⟩ := Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
        (fun h2 => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2))
        (by simpa [pow_two] using congrArg (· * σ) heq.symm |>.trans (inv_mul_cancel σ))
      rw [us]; exact prod_eq_zero (mem_univ a) (by simp [A, ha])
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd0
  have hv1 (i) : v i = 0 ∨ v i = 1 := by generalize v i = x; revert x; decide
  obtain ⟨ω, hω⟩ := h {i | v i = 1} (by
    by_contra he; exact hv (funext fun i => (hv1 i).resolve_right fun h1 => he ⟨i, h1⟩))
  have h0 := congrFun hAv ω
  simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply] at h0
  have hc : (∑ i, (if G.Adj ω i then (1 : ZMod 2) else 0) * v i) = ((Set.ncard {i | v i = 1 ∧ G.Adj ω i} : ℕ) : ZMod 2) := by
    rw [show {i | v i = 1 ∧ G.Adj ω i} = ↑(univ.filter fun i => v i = 1 ∧ G.Adj ω i) by ext; simp,
      Set.ncard_coe_finset, cast_card, sum_filter]
    exact sum_congr rfl fun i _ => by rcases hv1 i with hi | hi <;> simp [hi]
  rw [hc, ZMod.natCast_eq_zero_iff_even] at h0
  exact (Nat.not_even_iff_odd.2 hω) h0
