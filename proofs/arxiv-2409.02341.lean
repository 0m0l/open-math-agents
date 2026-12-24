import OMAStatements.S_arxiv_2409_02341

-- Problem: arxiv-2409.02341
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Scaling by coordinate sum follows the idea of Lee, arXiv:2409.02341, Section 3.

open OMA.S_arxiv_2409_02341 Polynomial

namespace LeeKL
variable {n : ℕ}

theorem ht_basis (i : Fin n) :
    rootWt n (basisVec n i) = 2 * ((n : ℤ) - i.val) + 1 := by
  simp [rootWt, basisVec]

theorem wt_basis (i : Fin n) : weightSum n (basisVec n i) = 1 := by
  simp [weightSum, basisVec]

theorem a_props (a : Fin n → ℤ) (h : a ∈ posRootsA n) :
    1 ≤ rootWt n a ∧ weightSum n a = 0 := by
  simp [posRootsA] at h
  obtain ⟨i, j, hij, rfl⟩ := h
  rw [map_sub, map_sub, ht_basis, ht_basis, wt_basis, wt_basis]
  omega

theorem d_props (a : Fin n → ℤ) (h : a ∈ posRootsDNonA n) :
    1 ≤ rootWt n a ∧ weightSum n a = 2 := by
  simp [posRootsDNonA] at h
  obtain ⟨i, j, hij, rfl⟩ := h
  rw [map_add, map_add, ht_basis, ht_basis, wt_basis, wt_basis]
  omega

theorem c_props (a : Fin n → ℤ) (h : a ∈ posRootsCNonA n) :
    1 ≤ rootWt n a ∧ weightSum n a = 2 := by
  rcases List.mem_append.mp h with h | h
  · exact d_props _ h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  simp only [two_smul, map_add, ht_basis, wt_basis]
  omega

theorem b_pos (a : Fin n → ℤ) (h : a ∈ posRootsBNonA n) : 1 ≤ rootWt n a := by
  rcases List.mem_append.mp h with h | h
  · exact (d_props _ h).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  rw [ht_basis]
  omega

theorem phi_single (v : Fin n → ℤ) :
    phiAut n (AddMonoidAlgebra.single v 1) =
    AddMonoidAlgebra.single v (LaurentPolynomial.T (weightSum n v)) := by
  simp [phiAut, AddMonoidAlgebra.lift_single]

theorem wt_perm (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    weightSum n (fun i => v (w i)) = weightSum n v :=
  Equiv.sum_comp w v

theorem perm_single (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ) (c : LaurentPolynomial ℤ) :
    permAct n w (AddMonoidAlgebra.single v c) =
      AddMonoidAlgebra.single (fun i => v (w i)) c :=
  AddMonoidAlgebra.domCongr_single (permAddEquiv n w) v c

theorem aux_neg (L : (Fin n → ℤ) → ℕ) (f : ℕ) (rs : List (Fin n → ℤ))
    (h : ∀ r ∈ rs, 1 ≤ rootWt n r) (b : Fin n → ℤ) (hb : rootWt n b < 0) :
    kostantAux n L f rs b = 0 := by
  induction f generalizing rs b with
  | zero =>
    cases rs with
    | nil => simp [kostantAux, show b ≠ 0 by intro e; simp [e] at hb]
    | cons => simp [kostantAux]
  | succ f ih =>
    cases rs with
    | nil => simp [kostantAux, show b ≠ 0 by intro e; simp [e] at hb]
    | cons a rs =>
      have ha := h a (by simp)
      rw [kostantAux, ih rs (fun r hr => h r (by simp [hr])) b hb,
        ih _ h (b - a) (by rw [map_sub]; omega), mul_zero, add_zero]

-- With an integer bound, a negative residual height requires no extra fuel.
theorem aux_eq (L : (Fin n → ℤ) → ℕ) (f g : ℕ) (rs : List (Fin n → ℤ))
    (h : ∀ r ∈ rs, 1 ≤ rootWt n r) (b : Fin n → ℤ)
    (hf : rootWt n b + rs.length ≤ (f : ℤ))
    (hg : rootWt n b + rs.length ≤ (g : ℤ)) :
    kostantAux n L f rs b = kostantAux n L g rs b := by
  induction f generalizing g rs b with
  | zero =>
    cases rs with
    | nil => simp [kostantAux]
    | cons a rs =>
      rw [kostantAux, aux_neg _ _ _ h _ (by rw [List.length_cons] at hf; omega)]
  | succ f ih =>
    cases rs with
    | nil => simp [kostantAux]
    | cons a rs =>
      simp only [List.length_cons] at hf hg
      cases g with
      | zero => rw [aux_neg _ _ _ h _ (by omega), kostantAux]
      | succ g =>
        have ha := h a (by simp)
        rw [kostantAux, kostantAux,
          ih g rs (fun r hr => h r (by simp [hr])) b (by omega) (by omega),
          ih g _ h (b-a) (by rw [map_sub, List.length_cons]; omega)
            (by rw [map_sub, List.length_cons]; omega)]

theorem step (L : (Fin n → ℤ) → ℕ) (a : Fin n → ℤ) (rs : List (Fin n → ℤ))
    (b : Fin n → ℤ) (h : ∀ r ∈ a :: rs, 1 ≤ rootWt n r) :
    kostant n L (a :: rs) b =
      kostant n L rs b + X ^ L a * kostant n L (a :: rs) (b-a) := by
  have ha := h a (by simp)
  unfold kostant
  rw [kostantAux]
  congr 1
  · congr 1
    apply aux_eq _ _ _ _ h <;> rw [map_sub] <;> omega

-- Keep scaling and the two vanishing assertions together along the recursion.
def Related (d : ℤ) (p q : ℤ[X]) : Prop :=
  if 2 ∣ d ∧ 0 ≤ d then p = X ^ (d / 2).toNat * q else p = 0 ∧ q = 0

theorem rel_add {d : ℤ} {p q r s : ℤ[X]} (h : Related d p q) (g : Related d r s) :
    Related d (p + r) (q + s) := by
  unfold Related at *
  split at * <;> simp_all [mul_add]

theorem rel_step {d : ℤ} {p q : ℤ[X]} {a : Fin n → ℤ}
    (ha : a ∈ posRootsA n ∨ weightSum n a = 2)
    (h : Related (d - weightSum n a) p q) :
    Related d (X ^ weightConst n a * p) (X ^ weightLA n a * q) := by
  unfold Related at *
  rcases ha with ha | ha
  · simp only [(a_props _ ha).2, sub_zero] at h
    simp only [weightLA, if_pos ha, weightConst, pow_one]
    split at * <;> simp_all [mul_left_comm]
  · have hn : a ∉ posRootsA n := by
      intro hm
      have := (a_props _ hm).2
      omega
    rw [ha] at h
    simp only [weightLA, if_neg hn, weightConst, pow_one, pow_zero, one_mul]
    split at h
    · rw [if_pos (by omega), h, ← mul_assoc, ← pow_succ']
      rw [show ((d - 2) / 2).toNat + 1 = (d / 2).toNat by omega]
    · rw [h.1, h.2]
      simp

theorem aux_rel (f : ℕ) (rs : List (Fin n → ℤ))
    (hr : ∀ a ∈ rs, a ∈ posRootsA n ∨ weightSum n a = 2) (b : Fin n → ℤ) :
    Related (weightSum n b) (kostantAux n (weightConst n) f rs b)
      (kostantAux n (weightLA n) f rs b) := by
  induction f generalizing rs b with
  | zero =>
    cases rs with
    | nil => by_cases h : b = 0 <;> simp [h, Related, kostantAux]
    | cons => simp [Related, kostantAux]
  | succ f ih =>
    cases rs with
    | nil => by_cases h : b = 0 <;> simp [h, Related, kostantAux]
    | cons a rs =>
      rw [kostantAux, kostantAux]
      apply rel_add (ih rs (fun r h => hr r (by simp [h])) b)
      apply rel_step (hr a (by simp))
      simpa only [map_sub] using ih _ hr (b - a)

theorem shift (rs : List (Fin n → ℤ)) (ρ : Fin n → ℤ)
    (L : (Fin n → ℤ) → ℕ) (lam mu : Fin n → ℤ) (k : ℤ) :
    stableKL n rs ρ L (fun i => lam i + k) (fun i => mu i + k) =
      stableKL n rs ρ L lam mu := by
  unfold stableKL
  apply Finset.sum_congr rfl
  intro w _
  have e : (fun i => lam (w i) + k + ρ (w i) - (mu i + k) - ρ i) =
      (fun i => lam (w i) + ρ (w i) - mu i - ρ i) := by
    funext i
    ring
  rw [e]

theorem stable_rel (rs : List (Fin n → ℤ)) (ρ lam mu : Fin n → ℤ)
    (hr : ∀ a ∈ rs, a ∈ posRootsA n ∨ weightSum n a = 2) :
    Related (weightSum n lam - weightSum n mu)
      (stableKL n rs ρ (weightConst n) lam mu)
      (stableKL n rs ρ (weightLA n) lam mu) := by
  have h (w : Equiv.Perm (Fin n)) :
      Related (weightSum n lam - weightSum n mu)
        (kostant n (weightConst n) rs (fun i => lam (w i) + ρ (w i) - mu i - ρ i))
        (kostant n (weightLA n) rs (fun i => lam (w i) + ρ (w i) - mu i - ρ i)) := by
    have e : weightSum n (fun i => lam (w i) + ρ (w i) - mu i - ρ i) =
        weightSum n lam - weightSum n mu := by
      simp [weightSum, Finset.sum_sub_distrib, Finset.sum_add_distrib, w.sum_comp]
      ring
    rw [← e]
    exact aux_rel _ _ hr _
  unfold Related stableKL
  unfold Related at h
  split
  · rename_i hd
    simp only [if_pos hd] at h
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [h w, mul_smul_comm]
  · rename_i hd
    simp only [if_neg hd] at h
    constructor
    · exact Finset.sum_eq_zero fun w _ => by rw [(h w).1, smul_zero]
    · exact Finset.sum_eq_zero fun w _ => by rw [(h w).2, smul_zero]

theorem perms2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  have h : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp at this
  symm
  apply Finset.eq_univ_of_card
  simp [h, Fintype.card_perm, Nat.factorial]

theorem rank_two (rs : List (Fin 2 → ℤ)) (ρ : Fin 2 → ℤ) (L : (Fin 2 → ℤ) → ℕ)
    (h : ρ 0 = ρ 1 + 1) :
    stableKL 2 rs ρ L ![2, 0] ![0, 0] =
      kostant 2 L rs ![2, 0] - kostant 2 L rs ![-1, 3] := by
  have ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp at this
  rw [stableKL, perms2, Finset.sum_insert (by simpa using ne), Finset.sum_singleton,
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Units.val_one, Units.val_neg, one_smul, neg_smul, sub_eq_add_neg]
  congr 2
  · funext i
    fin_cases i <;> simp
  · congr 1
    funext i
    fin_cases i <;> simp [h] <;> ring

-- These guarded rules expand only at nonnegative height during the two finite checks.
theorem stop (L : (Fin n → ℤ) → ℕ) (rs : List (Fin n → ℤ)) (b : Fin n → ℤ)
    (hb : rootWt n b < 0) (h : ∀ a ∈ rs, 1 ≤ rootWt n a) :
    kostant n L rs b = 0 := aux_neg L _ rs h b hb

theorem more (L : (Fin n → ℤ) → ℕ) (a : Fin n → ℤ) (rs : List (Fin n → ℤ))
    (b : Fin n → ℤ) (_hb : 0 ≤ rootWt n b) (h : ∀ r ∈ a :: rs, 1 ≤ rootWt n r) :
    kostant n L (a :: rs) b =
      kostant n L rs b + X ^ L a * kostant n L (a :: rs) (b-a) := step L a rs b h

theorem doneK (L : (Fin n → ℤ) → ℕ) (b : Fin n → ℤ) :
    kostant n L [] b = if b = 0 then 1 else 0 := by simp [kostant, kostantAux]

set_option maxHeartbeats 2000000 in
theorem calcB (L : (Fin 2 → ℤ) → ℕ) :
    stableKL 2 (posRootsB 2) (rhoD 2) L ![2,0] ![0,0] =
      (X ^ L ![1,0]) ^ 2 + X ^ L ![1,-1] *
        (X ^ L ![1,0] * X ^ L ![0,1] + X ^ L ![1,1] +
          X ^ L ![1,-1] * (X ^ L ![0,1]) ^ 2) := by
  rw [rank_two _ _ _ (by decide),
    show posRootsB 2 = [![1,-1], ![1,1], ![1,0], ![0,1]] by decide]
  simp (disch := decide) only [more, stop, doneK, if_pos, if_neg, mul_zero, add_zero, zero_add]
  ring

set_option maxHeartbeats 2000000 in
theorem calcC (L : (Fin 2 → ℤ) → ℕ) :
    stableKL 2 (posRootsC 2) (rhoC 2) L ![2,0] ![0,0] =
      X ^ L ![2,0] + X ^ L ![1,-1] *
        (X ^ L ![1,1] + X ^ L ![1,-1] * X ^ L ![0,2]) := by
  rw [rank_two _ _ _ (by decide),
    show posRootsC 2 = [![1,-1], ![1,1], ![2,0], ![0,2]] by decide]
  simp (disch := decide) only [more, stop, doneK, if_pos, if_neg, mul_zero, add_zero, zero_add]
  ring

theorem no_shift (k : ℕ) :
    (X : ℤ[X]) ^ k * (1 + 2 * X + X ^ 2) ≠ 2 * X ^ 2 + X ^ 3 + X ^ 4 := by
  intro h
  have e := congrArg (Polynomial.eval (-1 : ℤ)) h
  norm_num at e

end LeeKL

open LeeKL

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02341.main := by
  unfold MainClaim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n rs hrs
    constructor
    · intro a ha
      rcases hrs with rfl | rfl | rfl
      · rcases List.mem_append.mp ha with h | h
        · exact (a_props _ h).1
        · exact (c_props _ h).1
      · rcases List.mem_append.mp ha with h | h
        · exact (a_props _ h).1
        · exact (d_props _ h).1
      · rcases List.mem_append.mp ha with h | h
        · exact (a_props _ h).1
        · exact b_pos _ h
    · intro L a rs b h
      rw [step L a rs b h, add_sub_cancel_right]
  · intro n w v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [perm_single, phi_single, phi_single, perm_single, wt_perm]
    · rw [phi_single, wt_perm]
    · intro a h
      rw [phi_single, (a_props _ h).2, LaurentPolynomial.T_zero]
    · intro a h
      rw [phi_single, (c_props _ h).2]
    · intro a h
      rw [phi_single, (d_props _ h).2]
  · intro n rs ρ hrs lam mu
    refine ⟨fun k => ⟨shift _ _ _ _ _ k, shift _ _ _ _ _ k⟩, stable_rel rs ρ lam mu ?_⟩
    intro a ha
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (List.mem_append.mp ha).imp_right fun h => (c_props _ h).2
    · exact (List.mem_append.mp ha).imp_right fun h => (d_props _ h).2
  · rw [calcC, calcC, calcB, calcB]
    simp (disch := decide) only [weightLA, weightConst, if_pos, if_neg, pow_one, pow_zero,
      one_mul, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · ring
    · intro k
      convert no_shift k using 1 <;> ring
