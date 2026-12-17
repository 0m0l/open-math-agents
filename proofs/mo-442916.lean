import OMAStatements.S_mo_442916

namespace OMA.P_mo_442916

open OMA.S_mo_442916

section ZModHelpers

variable {V : Type} (M : ZModData V)

private theorem zm_add_zero (x : V) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem zm_neg_add (x : V) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem zm_add_left_cancel {x y z : V} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, zm_neg_add, M.zero_add, M.zero_add] at h1
  exact h1

private theorem zm_neg_unique {x y : V} (h : M.add x y = M.zero) : y = M.neg x := by
  apply zm_add_left_cancel M (x := x)
  rw [h, M.add_neg]

private theorem zm_neg_add_distrib (x y : V) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply zm_neg_unique M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
      M.add_assoc (M.neg x) y (M.neg y), M.add_neg, zm_add_zero, M.add_neg]

private theorem zm_add_map_zero (f : V → V)
    (hf : ∀ x y, f (M.add x y) = M.add (f x) (f y)) : f M.zero = M.zero := by
  have h1 : f M.zero = M.add (f M.zero) (f M.zero) := by
    conv => lhs; rw [← M.zero_add M.zero]
    exact hf M.zero M.zero
  have h2 : M.add (f M.zero) M.zero = M.add (f M.zero) (f M.zero) := by
    rw [zm_add_zero, ← h1]
  exact (zm_add_left_cancel M h2).symm

private theorem zm_add_map_neg (f : V → V)
    (hf : ∀ x y, f (M.add x y) = M.add (f x) (f y)) (x : V) :
    f (M.neg x) = M.neg (f x) := by
  apply zm_neg_unique M
  rw [← hf, M.add_neg, zm_add_map_zero M f hf]

end ZModHelpers

section Part1

private theorem cartanShift_E {V : Type} {M : ZModData V} (R : SL2Rep M)
    (lam : Int) (v : V) :
    cartanShift R (lam + 2) (R.E v) = R.E (cartanShift R lam v) := by
  unfold cartanShift
  have hHE : R.H (R.E v) = M.add (R.E (R.H v)) (M.smul 2 (R.E v)) := by
    have h1 := congrArg (fun t => M.add t (R.E (R.H v))) (R.bracket_HE v)
    rw [M.add_assoc, zm_neg_add, zm_add_zero, M.add_comm (M.smul 2 (R.E v))] at h1
    exact h1
  rw [hHE, M.add_smul, zm_neg_add_distrib, R.E_add, zm_add_map_neg M R.E R.E_add, R.E_smul]
  rw [M.add_assoc, ← M.add_assoc (M.smul 2 (R.E v)),
      M.add_comm (M.smul 2 (R.E v)) (M.neg (M.smul lam (R.E v))),
      M.add_assoc, M.add_neg, zm_add_zero]

private theorem cartanShift_F {V : Type} {M : ZModData V} (R : SL2Rep M)
    (lam : Int) (v : V) :
    cartanShift R (lam - 2) (R.F v) = R.F (cartanShift R lam v) := by
  unfold cartanShift
  have hHF : R.H (R.F v) = M.add (R.F (R.H v)) (M.smul (-2) (R.F v)) := by
    have h1 := congrArg (fun t => M.add t (R.F (R.H v))) (R.bracket_HF v)
    rw [M.add_assoc, zm_neg_add, zm_add_zero, M.add_comm (M.smul (-2) (R.F v))] at h1
    exact h1
  have hsub : lam - 2 = lam + (-2) := by omega
  rw [hHF, hsub, M.add_smul, zm_neg_add_distrib, R.F_add, zm_add_map_neg M R.F R.F_add, R.F_smul]
  rw [M.add_assoc, ← M.add_assoc (M.smul (-2) (R.F v)),
      M.add_comm (M.smul (-2) (R.F v)) (M.neg (M.smul lam (R.F v))),
      M.add_assoc, M.add_neg, zm_add_zero]

private theorem weight_shift {V : Type} {M : ZModData V} (R : SL2Rep M)
    (lam : Int) (v : V) :
    (cartanShift R lam v = M.zero →
      cartanShift R (lam + 2) (R.E v) = M.zero ∧
      cartanShift R (lam - 2) (R.F v) = M.zero) ∧
    (cartanShift R lam (cartanShift R lam v) = M.zero →
      cartanShift R (lam + 2) (cartanShift R (lam + 2) (R.E v)) = M.zero ∧
      cartanShift R (lam - 2) (cartanShift R (lam - 2) (R.F v)) = M.zero) := by
  have hE0 : R.E M.zero = M.zero := zm_add_map_zero M R.E R.E_add
  have hF0 : R.F M.zero = M.zero := zm_add_map_zero M R.F R.F_add
  refine ⟨fun hv => ⟨?_, ?_⟩, fun hv2 => ⟨?_, ?_⟩⟩
  · rw [cartanShift_E, hv, hE0]
  · rw [cartanShift_F, hv, hF0]
  · rw [cartanShift_E, cartanShift_E, hv2, hE0]
  · rw [cartanShift_F, cartanShift_F, hv2, hF0]

end Part1

section Part2

private theorem thickVerma_jordan (lam : Int) (k : Nat) :
    cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (fun _ => 0, basisVec k) =
      (basisVec k, fun _ => 0) ∧
    (basisVec k, fun _ => 0) ≠ thickSeqMod.zero ∧
    cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (basisVec k, fun _ => 0) =
      thickSeqMod.zero := by
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · funext j
      show ((lam - 2 * Int.ofNat j) * 0 + basisVec k j) + -((lam - 2 * Int.ofNat k) * 0) = basisVec k j
      rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.neg_zero, Int.add_zero]
    · funext j
      show (lam - 2 * Int.ofNat j) * basisVec k j + -((lam - 2 * Int.ofNat k) * basisVec k j) = 0
      unfold basisVec
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, Int.mul_one, Int.add_right_neg]
      · rw [if_neg hjk, Int.mul_zero, Int.mul_zero, Int.neg_zero, Int.add_zero]
  · intro h0
    have hk := congrFun (congrArg Prod.fst h0) k
    unfold basisVec at hk
    dsimp only [thickSeqMod] at hk
    rw [if_pos rfl] at hk
    omega
  · apply Prod.ext
    · funext j
      show ((lam - 2 * Int.ofNat j) * basisVec k j + 0) + -((lam - 2 * Int.ofNat k) * basisVec k j) = 0
      unfold basisVec
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, Int.mul_one, Int.add_zero, Int.add_right_neg]
      · rw [if_neg hjk, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.neg_zero, Int.add_zero]
    · funext j
      show (lam - 2 * Int.ofNat j) * 0 + -((lam - 2 * Int.ofNat k) * 0) = 0
      rw [Int.mul_zero, Int.mul_zero, Int.neg_zero, Int.add_zero]

private theorem thickVerma_not_semisimple (lam : Int) :
    ¬ IsCartanSemisimple (thickVerma lam) := by
  intro hss
  have ⟨hj1, hne, hj2⟩ := thickVerma_jordan lam 0
  have h0 : cartanShift (thickVerma lam) (lam - 2 * Int.ofNat 0) (fun _ => 0, basisVec 0) =
      thickSeqMod.zero := by
    apply hss
    rw [hj1]
    exact hj2
  rw [hj1] at h0
  exact hne h0

private theorem thickVerma_not_split (lam : Int) :
    ¬ ∃ s : SL2Hom (stdVerma lam) (thickVerma lam),
      ∀ u, (thickProj lam).toFun (s.toFun u) = u := by
  rintro ⟨s, hsec⟩
  have hHstd : (stdVerma lam).H (basisVec 0) = natSeqMod.smul lam (basisVec 0) := by
    funext k
    unfold stdVerma natSeqMod basisVec
    dsimp only
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, Int.mul_one, Int.mul_one]
      show lam - 2 * 0 = lam
      omega
    · rw [if_neg hk, Int.mul_zero, Int.mul_zero]
  have hHs : (thickVerma lam).H (s.toFun (basisVec 0)) =
      thickSeqMod.smul lam (s.toFun (basisVec 0)) := by
    rw [← s.map_H, hHstd, s.map_smul]
  have hfst0 := congrFun (congrArg Prod.fst hHs) 0
  have hsnd0 : (s.toFun (basisVec 0)).2 0 = 1 := by
    have h2 := congrFun (hsec (basisVec 0)) 0
    unfold thickProj basisVec at h2
    dsimp only at h2
    rw [if_pos rfl] at h2
    exact h2
  change (lam - 2 * Int.ofNat 0) * (s.toFun (basisVec 0)).1 0 + (s.toFun (basisVec 0)).2 0 =
      lam * (s.toFun (basisVec 0)).1 0 at hfst0
  have hcoeff : lam - 2 * Int.ofNat 0 = lam := by show lam - 2 * 0 = lam; omega
  rw [hcoeff, hsnd0] at hfst0
  omega

end Part2

section Part3

private theorem nilsson_no_two_point_eig (p : Int → Int) (lam t₁ t₂ : Int)
    (hne : t₁ ≠ t₂) (h1 : p t₁ ≠ 0) (h2 : p t₂ ≠ 0) :
    nilssonRep.H p ≠ intFunMod.smul lam p := by
  intro heig
  have e1 : 2 * t₁ * p t₁ = lam * p t₁ := congrFun heig t₁
  have e2 : 2 * t₂ * p t₂ = lam * p t₂ := congrFun heig t₂
  have d1 : (2 * t₁ - lam) * p t₁ = 0 := by rw [Int.sub_mul, e1, Int.sub_self]
  have d2 : (2 * t₂ - lam) * p t₂ = 0 := by rw [Int.sub_mul, e2, Int.sub_self]
  have c1 : 2 * t₁ - lam = 0 := by
    rcases Int.mul_eq_zero.mp d1 with h | h
    · exact h
    · exact absurd h h1
  have c2 : 2 * t₂ - lam = 0 := by
    rcases Int.mul_eq_zero.mp d2 with h | h
    · exact h
    · exact absurd h h2
  omega

private theorem nilsson_const_not_eig (lam : Int) :
    nilssonRep.H (fun _ => 1) ≠ intFunMod.smul lam (fun _ => 1) :=
  nilsson_no_two_point_eig (fun _ => 1) lam 0 1 (by omega) (by omega) (by omega)

end Part3

section Part4

private theorem stdVerma_semisimple (lam : Int) : IsCartanSemisimple (stdVerma lam) := by
  intro μ v hv2
  funext k
  have hk := congrFun hv2 k
  change (lam - 2 * Int.ofNat k) * ((lam - 2 * Int.ofNat k) * v k + -(μ * v k)) +
      -(μ * ((lam - 2 * Int.ofNat k) * v k + -(μ * v k))) = 0 at hk
  rw [← Int.neg_mul μ ((lam - 2 * Int.ofNat k) * v k + -(μ * v k)), ← Int.add_mul] at hk
  show (lam - 2 * Int.ofNat k) * v k + -(μ * v k) = 0
  rcases Int.mul_eq_zero.mp hk with hc | hr
  · rw [← Int.neg_mul μ, ← Int.add_mul, hc, Int.zero_mul]
  · exact hr

end Part4

theorem main_proof : type_of% @OMA.S_mo_442916.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ R lam v
    exact weight_shift R lam v
  · intro lam
    exact ⟨thickVerma_jordan lam, thickVerma_not_semisimple lam, thickVerma_not_split lam⟩
  · exact ⟨nilsson_no_two_point_eig, nilsson_const_not_eig⟩
  · exact stdVerma_semisimple

end OMA.P_mo_442916

theorem OMA.solution : type_of% @OMA.S_mo_442916.main := OMA.P_mo_442916.main_proof
