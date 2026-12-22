import OMAStatements.S_mo_271788

open OMA.S_mo_271788

namespace OMA.P_mo_271788

theorem sum_add : ∀ (k : Nat) (g h : (Fin k → Bool) → Int),
    sumOverSubsets k (fun I => g I + h I) = sumOverSubsets k g + sumOverSubsets k h := by
  intro k
  induction k with
  | zero => intro g h; rfl
  | succ k ih =>
    intro g h
    simp only [sumOverSubsets]
    rw [ih, ih]
    omega

theorem sum_mul : ∀ (k : Nat) (c : Int) (g : (Fin k → Bool) → Int),
    sumOverSubsets k (fun I => c * g I) = c * sumOverSubsets k g := by
  intro k
  induction k with
  | zero => intro c g; rfl
  | succ k ih =>
    intro c g
    simp only [sumOverSubsets]
    rw [ih, ih, Int.mul_add]

theorem decomp (S : HigherSignatureSystem) (k : Nat) (M : S.Manifold)
    (f : S.RefMap (k + 1) M) (x : TorusCohom (k + 1)) :
    S.higherSig M f x =
      S.higherSig M (S.proj f) (evenPart x) +
      S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x) := by
  simp only [HigherSignatureSystem.higherSig, sumOverSubsets, evenPart, oddPart,
    S.basis_even_proj, S.basis_odd_cut]

theorem invariance (S : HigherSignatureSystem) : ∀ (k : Nat) (M M' : S.Manifold)
    (h : S.HomotopyEquiv M' M) (f : S.RefMap k M) (x : TorusCohom k),
    S.higherSig M' (S.comp h f) x = S.higherSig M f x := by
  intro k
  induction k with
  | zero =>
    intro M M' h f x
    simp only [HigherSignatureSystem.higherSig, sumOverSubsets, S.basis_zero_eq_signature,
      S.signature_homotopy_invariant h]
  | succ k ih =>
    intro M M' h f x
    rw [decomp, decomp, S.proj_naturality, ih]
    obtain ⟨hN, hc⟩ := S.codim1_splitting h f
    rw [hc, ih]

end OMA.P_mo_271788

theorem OMA.solution : type_of% @OMA.S_mo_271788.main := by
  refine ⟨OMA.P_mo_271788.decomp, ?_, OMA.P_mo_271788.invariance⟩
  intro S k M f x y c
  constructor
  · simp only [HigherSignatureSystem.higherSig, Int.add_mul]
    exact OMA.P_mo_271788.sum_add k _ _
  · simp only [HigherSignatureSystem.higherSig, Int.mul_assoc]
    exact OMA.P_mo_271788.sum_mul k c _
