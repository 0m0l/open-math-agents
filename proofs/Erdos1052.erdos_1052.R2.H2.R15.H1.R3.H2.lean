import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R3
import Mathlib

private lemma fixed_size (c D k : ℕ) (hc : 0 < c) (hd : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}.Finite := by
  by_contra h
  have ha := Nat.nth_strictMono h
  choose S card pos eqn using Nat.nth_mem_of_infinite h
  generalize Nat.nth _ = a at *
  let e (n : ℕ) := (Finset.equivFinOfCardEq (card n)).symm
  let v (n : ℕ) (t : Fin k) : ℕ := (e n t).val
  obtain ⟨i,j,hij,hv⟩ := wellQuasiOrdered_le v
  let r (p : ℕ) : ℚ := (1+p)/p
  have identity (n : ℕ) : ∏ t, r (v n t) = 2*2^a n*c/((2^a n+1)*D) := by
    have h := eqn n
    qify at h
    rw [(e n).prod_comp fun x => r x.1, Finset.prod_coe_sort]
    simp only [r, Finset.prod_div_distrib]
    rw [div_eq_div_iff (Finset.prod_pos fun p h => Nat.cast_pos.2 (pos n p h)).ne' (by positivity)]
    linarith
  have cmp : ∏ t, r (v j t) ≤ ∏ t, r (v i t) := by
    refine Finset.prod_le_prod (fun t _ => by positivity) fun t _ => ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (pos j _ (e j t).2)) (Nat.cast_pos.2 (pos i _ (e i t).2))]
    have : (v i t : ℚ) ≤ v j t := by exact_mod_cast hv t
    linarith
  rw [identity, identity, div_le_div_iff₀ (by positivity) (by positivity)] at cmp
  have : (2:ℚ)^a i < 2^a j := pow_lt_pow_right₀ (by norm_num) (ha hij)
  have : 0 < ((2:ℚ)^a j - 2^a i)*c*D := by positivity
  linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R3.H2 := by
  exact fun c D K hc hd => ((Set.finite_Iic K).biUnion fun k _ => fixed_size c D k hc hd).subset
    fun a ⟨S, hK, hp, he⟩ => Set.mem_biUnion hK ⟨S, rfl, hp, he⟩
