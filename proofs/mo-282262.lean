import OMAStatements.S_mo_282262
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.S_mo_282262

theorem x240_finSum : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, finSum, x240_finSum]
    rfl

theorem x240_mm {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i k
  simp [matMul, Matrix.mul_apply, x240_finSum]

theorem x240_mv {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) :
    matVec A v = Matrix.of A *ᵥ v := by
  funext i
  simp [matVec, Matrix.mulVec, dotProduct, x240_finSum]

theorem x240_id (n : Nat) : Matrix.of (idMat n) = (1 : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  simp [idMat, Matrix.one_apply, Fin.ext_iff]

theorem x240_eqM {m n : Nat} {A B : Fin m → Fin n → Int} (h : ∀ i j, A i j = B i j) :
    Matrix.of A = Matrix.of B := by
  ext i j; simp [h]

theorem x240_chain {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂) (k : Nat) :
    Matrix.of (Φ.map k) * Matrix.of (C₁.d k) = Matrix.of (C₂.d k) * Matrix.of (Φ.map (k + 1)) := by
  rw [← x240_mm, ← x240_mm]
  exact x240_eqM (Φ.comm k)

theorem x240_sq {c : CritProfile} (C : MorseComplex c) (k : Nat) :
    Matrix.of (C.d k) * Matrix.of (C.d (k + 1)) = 0 := by
  rw [← x240_mm]
  ext i j
  simpa using C.d_sq_zero k i j

theorem x240_part1 {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂)
    (Ψ : ChainMap C₂ C₁) (hiso : IsChainIso Φ Ψ) :
      (∀ (k : Nat) (v : Fin (c k) → Int), IsCycle C₁ k v → IsCycle C₂ k (matVec (Φ.map k) v)) ∧
      (∀ (k : Nat) (v : Fin (c k) → Int), IsBoundary C₁ k v → IsBoundary C₂ k (matVec (Φ.map k) v)) ∧
      (∀ (k : Nat) (v w : Fin (c k) → Int),
        Homologous C₁ k v w → Homologous C₂ k (matVec (Φ.map k) v) (matVec (Φ.map k) w)) ∧
      (∀ (k : Nat) (v : Fin (c k) → Int) (i : Fin (c k)),
        matVec (Ψ.map k) (matVec (Φ.map k) v) i = v i) ∧
      (∀ (k : Nat) (w : Fin (c k) → Int) (i : Fin (c k)),
        matVec (Φ.map k) (matVec (Ψ.map k) w) i = w i) := by
  have hL : ∀ k, Matrix.of (Ψ.map k) * Matrix.of (Φ.map k) = 1 := by
    intro k; rw [← x240_mm, ← x240_id]; exact x240_eqM (hiso.1 k)
  have hR : ∀ k, Matrix.of (Φ.map k) * Matrix.of (Ψ.map k) = 1 := by
    intro k; rw [← x240_mm, ← x240_id]; exact x240_eqM (hiso.2 k)
  have hB : ∀ (k : Nat) (v : Fin (c k) → Int), IsBoundary C₁ k v →
      IsBoundary C₂ k (matVec (Φ.map k) v) := by
    rintro k v ⟨w, hw⟩
    refine ⟨matVec (Φ.map (k + 1)) w, fun i => ?_⟩
    have hv : v = Matrix.of (C₁.d k) *ᵥ w := by
      funext i; rw [← hw i, x240_mv]
    rw [x240_mv, x240_mv, x240_mv, hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, x240_chain]
  refine ⟨?_, hB, ?_, ?_, ?_⟩
  · rintro (_ | k) v hv
    · trivial
    · intro i
      have hv' : Matrix.of (C₁.d k) *ᵥ v = 0 := by
        funext i; rw [← x240_mv]; exact hv i
      show matVec (C₂.d k) (matVec (Φ.map (k + 1)) v) i = 0
      rw [x240_mv, x240_mv, Matrix.mulVec_mulVec, ← x240_chain, ← Matrix.mulVec_mulVec, hv']
      simp
  · intro k v w h
    have := hB k _ h
    unfold Homologous
    convert this using 2 with i
    simp only [x240_mv]
    show _ = (_ *ᵥ (v - w)) i
    rw [Matrix.mulVec_sub]
    rfl
  · intro k v i
    rw [x240_mv, x240_mv, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  · intro k v i
    rw [x240_mv, x240_mv, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

theorem x240_part2 {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c) :
      ∃ C' : MorseComplex c,
        (∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))), C'.d k i j = conjDiff C F k i j) ∧
        ∃ (Φ : ChainMap C C') (Ψ : ChainMap C' C), IsChainIso Φ Ψ := by
  have hL : ∀ k, Matrix.of (F.inv k) * Matrix.of (F.fwd k) = 1 := by
    intro k; rw [← x240_mm, ← x240_id]; exact x240_eqM (F.left_inv k)
  have hR : ∀ k, Matrix.of (F.fwd k) * Matrix.of (F.inv k) = 1 := by
    intro k; rw [← x240_mm, ← x240_id]; exact x240_eqM (F.right_inv k)
  have hc : ∀ k, Matrix.of (conjDiff C F k) =
      Matrix.of (F.fwd k) * Matrix.of (C.d k) * Matrix.of (F.inv (k + 1)) := by
    intro k; unfold conjDiff; rw [x240_mm, x240_mm]
  let C' : MorseComplex c :=
    { d := conjDiff C F
      d_sq_zero := by
        intro k i j
        have : Matrix.of (matMul (conjDiff C F k) (conjDiff C F (k + 1))) = 0 := by
          rw [x240_mm, hc, hc]
          calc _ = Matrix.of (F.fwd k) * Matrix.of (C.d k) *
                (Matrix.of (F.inv (k + 1)) * Matrix.of (F.fwd (k + 1))) *
                Matrix.of (C.d (k + 1)) * Matrix.of (F.inv (k + 1 + 1)) := by
                  simp only [Matrix.mul_assoc]
            _ = Matrix.of (F.fwd k) * (Matrix.of (C.d k) * Matrix.of (C.d (k + 1))) *
                Matrix.of (F.inv (k + 1 + 1)) := by
                  rw [hL]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = 0 := by rw [x240_sq]; simp
        have h2 := congrFun (congrFun this i) j
        simpa using h2 }
  have hd : ∀ k, Matrix.of (C'.d k) =
      Matrix.of (F.fwd k) * Matrix.of (C.d k) * Matrix.of (F.inv (k + 1)) := hc
  refine ⟨C', fun k i j => rfl, ?_⟩
  let Φ : ChainMap C C' :=
    { map := F.fwd
      comm := by
        intro k i j
        have : Matrix.of (matMul (F.fwd k) (C.d k)) =
            Matrix.of (matMul (C'.d k) (F.fwd (k + 1))) := by
          rw [x240_mm, x240_mm, hd, Matrix.mul_assoc, hL, Matrix.mul_one]
        exact congrFun (congrFun this i) j }
  let Ψ : ChainMap C' C :=
    { map := F.inv
      comm := by
        intro k i j
        have : Matrix.of (matMul (F.inv k) (C'.d k)) =
            Matrix.of (matMul (C.d k) (F.inv (k + 1))) := by
          rw [x240_mm, x240_mm, hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul]
        exact congrFun (congrFun this i) j }
  exact ⟨Φ, Ψ, F.left_inv, F.right_inv⟩

theorem x240_part3 (c : CritProfile) : IsLacunary c ↔
      ∀ (C₁ C₂ : MorseComplex c), SameDifferential C₁ C₂ := by
  constructor
  · intro h C₁ C₂ k i j
    rcases h k with h0 | h0
    · exact absurd i.isLt (by omega)
    · exact absurd j.isLt (by omega)
  · intro h
    by_contra hl
    unfold IsLacunary at hl
    push Not at hl
    obtain ⟨k, hk0, hk1⟩ := hl
    let Z : MorseComplex c :=
      { d := fun _ _ _ => 0
        d_sq_zero := by intro k i j; simp [matMul, x240_finSum] }
    let E : MorseComplex c :=
      { d := fun l i j => if l = k ∧ i.val = 0 ∧ j.val = 0 then 1 else 0
        d_sq_zero := by
          intro l i j
          rw [matMul, x240_finSum]
          apply Finset.sum_eq_zero
          intro x _
          by_cases hl : l = k
          · have : ¬ (l + 1 = k) := by omega
            simp [this]
          · simp [hl] }
    have := h E Z k ⟨0, Nat.pos_of_ne_zero hk0⟩ ⟨0, Nat.pos_of_ne_zero hk1⟩
    simp [E, Z] at this

theorem x240_part4 {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂)
    (h : ∀ (k : Nat) (i j : Fin (c k)), Φ.map k i j = idMat (c k) i j) :
    SameDifferential C₁ C₂ := by
  intro k i j
  have hI : ∀ k, Matrix.of (Φ.map k) = 1 := by
    intro k; rw [← x240_id]; exact x240_eqM (h k)
  have := x240_chain Φ k
  rw [hI, hI, Matrix.one_mul, Matrix.mul_one] at this
  exact congrFun (congrFun this i) j

theorem x240_part5 {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c)
    (hP : IsPerfect C) (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))) :
    conjDiff C F k i j = C.d k i j := by
  rw [hP k i j]
  have h0 : Matrix.of (C.d k) = 0 := by ext a b; simp [hP k a b]
  have : Matrix.of (conjDiff C F k) = 0 := by
    unfold conjDiff; rw [x240_mm, x240_mm, h0]; simp
  exact congrFun (congrFun this i) j

theorem x240_sol :
    (∀ {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂) (Ψ : ChainMap C₂ C₁),
      IsChainIso Φ Ψ →
      (∀ (k : Nat) (v : Fin (c k) → Int), IsCycle C₁ k v → IsCycle C₂ k (matVec (Φ.map k) v)) ∧
      (∀ (k : Nat) (v : Fin (c k) → Int), IsBoundary C₁ k v → IsBoundary C₂ k (matVec (Φ.map k) v)) ∧
      (∀ (k : Nat) (v w : Fin (c k) → Int),
        Homologous C₁ k v w → Homologous C₂ k (matVec (Φ.map k) v) (matVec (Φ.map k) w)) ∧
      (∀ (k : Nat) (v : Fin (c k) → Int) (i : Fin (c k)),
        matVec (Ψ.map k) (matVec (Φ.map k) v) i = v i) ∧
      (∀ (k : Nat) (w : Fin (c k) → Int) (i : Fin (c k)),
        matVec (Φ.map k) (matVec (Ψ.map k) w) i = w i)) ∧
    (∀ {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c),
      ∃ C' : MorseComplex c,
        (∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))), C'.d k i j = conjDiff C F k i j) ∧
        ∃ (Φ : ChainMap C C') (Ψ : ChainMap C' C), IsChainIso Φ Ψ) ∧
    (∀ c : CritProfile, IsLacunary c ↔
      ∀ (C₁ C₂ : MorseComplex c), SameDifferential C₁ C₂) ∧
    (∀ {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂),
      (∀ (k : Nat) (i j : Fin (c k)), Φ.map k i j = idMat (c k) i j) →
      SameDifferential C₁ C₂) ∧
    (∀ {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c),
      IsPerfect C →
      ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))),
        conjDiff C F k i j = C.d k i j) :=
  ⟨fun Φ Ψ h => x240_part1 Φ Ψ h, fun C F => x240_part2 C F, x240_part3,
    fun Φ h => x240_part4 Φ h, fun C F h => x240_part5 C F h⟩

end OMA.S_mo_282262

theorem OMA.solution : type_of% @OMA.S_mo_282262.main := OMA.S_mo_282262.x240_sol
