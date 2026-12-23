import OMAStatements.S_arxiv_2209_12103
import Mathlib

open OMA.S_arxiv_2209_12103 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12103.main := by
  intro p _ hp
  have three : (3 : ZMod p) ≠ 0 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out
    Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h)))
  refine ⟨fun s hs => ?_, fun u v huv => ?_, fun u => ?_⟩
  · rw [SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, ⟨x, hx, hab⟩, ⟨y, hy, hac⟩, ⟨z, hz, hbc⟩, -⟩ := hs
    have e : (y, y ^ 3) = (x, x ^ 3) + (z, z ^ 3) := by rw [← hac, ← hab, ← hbc]; abel
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
    obtain ⟨rfl, e2⟩ := e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero three hx) hz) hy (by linear_combination e2)
  · obtain ⟨d, hd⟩ : ∃ d, d = v.1 - u.1 := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = v.2 - u.2 := ⟨_, rfl⟩
    let P : (ZMod p)[X] := C (3 * d) * X ^ 2 + C (-(3 * d ^ 2)) * X + C (d ^ 3 - e)
    have hP : P ≠ 0 := fun h0 => huv (by
      have h2 := congrArg (coeff · 2) h0
      have h0' := congrArg (coeff · 0) h0
      simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h2 h0'
      norm_num at h2 h0'
      obtain rfl := h2.resolve_left three
      exact Prod.ext (by linear_combination hd) (by linear_combination he + h0'))
    calc _ ≤ ((fun x : ZMod p => u + (x, x ^ 3)) '' (P.roots.toFinset : Set (ZMod p))).ncard :=
          Set.ncard_le_ncard (fun w hw => by
            obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := hw
            refine ⟨x, ?_, by simp [← hx]⟩
            simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hx hy
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot]
            simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
            obtain rfl : d = x - y := by linear_combination hd + hx.1 - hy.1
            obtain rfl : e = x ^ 3 - y ^ 3 := by linear_combination he + hx.2 - hy.2
            ring) (Set.toFinite _)
      _ ≤ P.roots.toFinset.card := (Set.ncard_image_le (Set.toFinite _)).trans_eq
          (Set.ncard_coe_finset _)
      _ ≤ 2 := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_quadratic_le)
  · rw [show {w | (cubicCayley p).Adj u w} = (fun x : ZMod p => u + (x, x ^ 3)) '' {0}ᶜ by
      ext w; exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simp [← h]⟩,
        fun ⟨x, hx, h⟩ => ⟨x, hx, by simp [← h]⟩⟩,
      Set.ncard_image_of_injective _ fun a b h => congrArg Prod.fst (add_left_cancel h),
      Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod]
