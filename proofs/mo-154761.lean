import OMAStatements.S_mo_154761
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
  let g : GL (Fin 2) (ZMod 2) := ⟨M, !![1, 1; 1, 0], by decide, by decide⟩
  have hg3 : g ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; decide)
  have hg1 : g ≠ 1 := by
    intro e
    have := congrArg (fun u : GL (Fin 2) (ZMod 2) => (u : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) e
    revert this; decide
  have hord : orderOf g = 3 := orderOf_eq_prime hg3 hg1
  have hcard : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hord]
  have hchar : ¬ ringChar (ZMod 2) ∣ Nat.card (Subgroup.zpowers g) := by
    rw [hcard, ZMod.ringChar_zmod_n]; decide
  have hirr : OMA.S_mo_154761.IsIrreducible (Subgroup.zpowers g) := by
    refine ⟨by decide, fun W hW => ?_⟩
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hgv : M *ᵥ v ∈ W := hW g (Subgroup.mem_zpowers g) v hv
    have key : ∀ v w : Fin 2 → ZMod 2, v ≠ 0 → w = 0 ∨ w = v ∨ w = M *ᵥ v ∨ w = v + M *ᵥ v := by
      decide +kernel
    rw [eq_top_iff]
    intro w _
    rcases key v w hv0 with e | e | e | e <;> rw [e]
    · exact W.zero_mem
    · exact hv
    · exact hgv
    · exact W.add_mem hv hgv
  obtain ⟨_, habs⟩ := h (ZMod 2) 2 (Subgroup.zpowers g) hchar hirr
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hpd : p.natDegree = 2 := by
    simp only [p]; compute_degree!
  have hp : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hpd]; decide
    · intro x
      simp only [Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      fin_cases x <;> decide
  haveI : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  let ω : K := AdjoinRoot.root p
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have := AdjoinRoot.eval₂_root p
    simpa [p] using this
  have h2 : (2 : K) = 0 := by
    have : (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
    rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hω2 : ω ^ 2 = ω + 1 := by linear_combination hω + (-(ω + 1)) * h2
  let v : Fin 2 → K := ![1, ω]
  let W : Submodule K (Fin 2 → K) := K ∙ v
  have hMv : (M.map (algebraMap (ZMod 2) K)) *ᵥ v = ω • v := by
    ext i; fin_cases i
    · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hω2
  have hpow : ∀ n : ℕ, ((M.map (algebraMap (ZMod 2) K)) ^ n) *ᵥ v = ω ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hinv : ∀ x ∈ Subgroup.zpowers g, ∀ w ∈ W,
      ((x : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K)) *ᵥ w ∈ W := by
    intro x hx w hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have e : g ^ k = g ^ ((k % 3).toNat) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      have := zpow_mod_orderOf g k
      rw [hord] at this
      exact this.symm
    rw [e, Units.val_pow_eq_pow_val, Matrix.map_pow, Matrix.mulVec_smul, hpow]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  rcases habs K W hinv with hb | ht
  · have hvW : v ∈ W := Submodule.mem_span_singleton_self v
    rw [hb, Submodule.mem_bot] at hvW
    have := congrFun hvW 0
    simp [v] at this
  · have hm : (![0, 1] : Fin 2 → K) ∈ W := by rw [ht]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [v] at h0 h1
    rw [h0] at h1; simp at h1
