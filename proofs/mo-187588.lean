import OMAStatements.S_mo_187588
import Mathlib

namespace OMA.P_mo_187588

open Matrix Equiv

abbrev V : Type := Fin 2 ⊕ Fin 2 → ZMod 2

def A : Matrix (Fin 2 ⊕ Fin 2) (Fin 6) (ZMod 2) :=
  Matrix.of (Sum.elim ![![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 1]]
    ![![1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0]])

def B : Matrix (Fin 6) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  (Matrix.of (Sum.elim ![![1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0]]
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 1]]))ᵀ

def phi (σ : Perm (Fin 6)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  A.submatrix id σ * B

def dv (i j : Fin 6) : V := fun r => A r i + A r j

def om (x y : V) : ZMod 2 :=
  x (.inl 0) * y (.inr 0) + x (.inr 0) * y (.inl 0) + x (.inl 1) * y (.inr 1) +
    x (.inr 1) * y (.inl 1)

def pa : Fin 2 ⊕ Fin 2 → Fin 6 := Sum.elim ![0, 3] ![1, 4]
def pb : Fin 2 ⊕ Fin 2 → Fin 6 := Sum.elim ![1, 4] ![2, 5]

lemma ev_eq : ∀ k : Fin 2 ⊕ Fin 2, (Pi.single k 1 : V) = dv (pa k) (pb k) := by decide

lemma Bdv : ∀ i j : Fin 6, ∃ c : ZMod 2,
    B *ᵥ dv i j = fun s => (if s = i then 1 else 0) + (if s = j then 1 else 0) + c := by
  decide +kernel

lemma Asum : ∀ r, ∑ t, A r t = 0 := by decide

lemma om_dv : ∀ i j k l : Fin 6, om (dv i j) (dv k l) =
    (if i = k then 1 else 0) + (if i = l then 1 else 0) + (if j = k then 1 else 0) +
      (if j = l then 1 else 0) := by
  decide +kernel

lemma P3key : ∀ a b c d : ZMod 2, ∃ i j : Fin 6, dv i j (.inl 0) = a ∧ dv i j (.inl 1) = b ∧
    dv i j (.inr 0) = c ∧ dv i j (.inr 1) = d := by
  decide +kernel

def s3 (a b c : Fin 6) : Perm (Fin 6) :=
  swap 0 a * swap 1 (swap 0 a b) * swap 2 (swap 1 (swap 0 a b) (swap 0 a c))

def sA (i1 j1 i2 j2 : Fin 6) : Perm (Fin 6) :=
  s3 (if i1 = i2 ∨ i1 = j2 then j1 else i1) (if i1 = i2 ∨ i1 = j2 then i1 else j1)
    (if i2 = (if i1 = i2 ∨ i1 = j2 then i1 else j1) then j2 else i2)

lemma LA : ∀ i1 j1 i2 j2 : Fin 6, om (dv i1 j1) (dv i2 j2) = 1 →
    dv (sA i1 j1 i2 j2 0) (sA i1 j1 i2 j2 1) = dv i1 j1 ∧
      dv (sA i1 j1 i2 j2 1) (sA i1 j1 i2 j2 2) = dv i2 j2 := by
  decide +kernel

def t3 (d e f : Fin 6) : Perm (Fin 6) :=
  swap 3 d * swap 4 (swap 3 d e) * swap 5 (swap 4 (swap 3 d e) (swap 3 d f))

def sC (i3 j3 i4 j4 : Fin 6) : Perm (Fin 6) :=
  t3 (if i3 = i4 ∨ i3 = j4 then j3 else i3) (if i3 = i4 ∨ i3 = j4 then i3 else j3)
    (if i4 = (if i3 = i4 ∨ i3 = j4 then i3 else j3) then j4 else i4)

lemma LC : ∀ i3 j3 i4 j4 : Fin 6, om (dv 0 1) (dv i3 j3) = 0 → om (dv 1 2) (dv i3 j3) = 0 →
    om (dv 0 1) (dv i4 j4) = 0 → om (dv 1 2) (dv i4 j4) = 0 → om (dv i3 j3) (dv i4 j4) = 1 →
    sC i3 j3 i4 j4 0 = 0 ∧ sC i3 j3 i4 j4 1 = 1 ∧ sC i3 j3 i4 j4 2 = 2 ∧
      dv (sC i3 j3 i4 j4 3) (sC i3 j3 i4 j4 4) = dv i3 j3 ∧
      dv (sC i3 j3 i4 j4 4) (sC i3 j3 i4 j4 5) = dv i4 j4 := by
  decide +kernel

lemma Linj : ∀ i x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → dv x y = dv i (i + 1) →
    dv x z = dv i (i + 2) → x = i := by
  decide +kernel

lemma phi_dv (σ : Perm (Fin 6)) (i j : Fin 6) : phi σ *ᵥ dv i j = dv (σ i) (σ j) := by
  obtain ⟨c, hc⟩ := Bdv i j
  rw [phi, ← mulVec_mulVec, hc]
  funext r
  have h1 : ∑ s, A r (σ s) = 0 := by
    rw [Equiv.sum_comp σ (fun t => A r t)]; exact Asum r
  simp only [mulVec, dotProduct, submatrix_apply, id, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, dv]
  rw [← Finset.sum_mul, h1, zero_mul, add_zero]

lemma mat_ext {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)}
    (h : ∀ k, M *ᵥ dv (pa k) (pb k) = N *ᵥ dv (pa k) (pb k)) : M = N := by
  ext r k
  have := congrFun (h k) r
  rw [← ev_eq, mulVec_single_one, mulVec_single_one] at this
  exact this

lemma phi_mul (σ τ : Perm (Fin 6)) : phi (σ * τ) = phi σ * phi τ := by
  apply mat_ext; intro k
  rw [← mulVec_mulVec, phi_dv, phi_dv, phi_dv]; rfl

lemma phi_one : phi 1 = 1 := by
  apply mat_ext; intro k
  rw [phi_dv, one_mulVec]; rfl

lemma om_perm (σ : Perm (Fin 6)) (i j k l : Fin 6) :
    om (dv (σ i) (σ j)) (dv (σ k) (σ l)) = om (dv i j) (dv k l) := by
  simp only [om_dv, EmbeddingLike.apply_eq_iff_eq]

lemma om_J (x y : V) : om x y = x ⬝ᵥ (J (Fin 2) (ZMod 2) *ᵥ y) := by
  simp [om, dotProduct, mulVec, J, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks,
    ZMod.neg_eq_self_mod_two]
  ring

lemma om_inv (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))
    (hM : M ∈ symplecticGroup (Fin 2) (ZMod 2)) (x y : V) : om (M *ᵥ x) (M *ᵥ y) = om x y := by
  rw [SymplecticGroup.mem_iff'] at hM
  rw [om_J, om_J, mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    ← dotProduct_mulVec, ← Matrix.mul_assoc, hM]

lemma entry (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) (k l : Fin 2 ⊕ Fin 2) :
    (Mᵀ * J (Fin 2) (ZMod 2) * M) k l = om (M *ᵥ Pi.single k 1) (M *ᵥ Pi.single l 1) := by
  rw [om_J, mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    ← dotProduct_mulVec, ← Matrix.mul_assoc, single_dotProduct, one_mul, mulVec_single_one]
  rfl

lemma phi_mem (σ : Perm (Fin 6)) : phi σ ∈ symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  ext k l
  have h1 := entry 1 k l
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
  rw [entry, h1, ev_eq, ev_eq, phi_dv, phi_dv, om_perm, one_mulVec, one_mulVec]

lemma P3 : ∀ v : V, ∃ i j : Fin 6, v = dv i j := by
  intro v
  obtain ⟨i, j, h1, h2, h3, h4⟩ := P3key (v (.inl 0)) (v (.inl 1)) (v (.inr 0)) (v (.inr 1))
  refine ⟨i, j, funext fun r => ?_⟩
  rcases r with r | r <;> fin_cases r
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm

lemma phi_surj (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))
    (hM : M ∈ symplecticGroup (Fin 2) (ZMod 2)) : ∃ σ, phi σ = M := by
  obtain ⟨i1, j1, h1⟩ := P3 (M *ᵥ dv 0 1)
  obtain ⟨i2, j2, h2⟩ := P3 (M *ᵥ dv 1 2)
  have hA := LA i1 j1 i2 j2 (by rw [← h1, ← h2, om_inv M hM]; decide)
  set σ := sA i1 j1 i2 j2 with hσ
  set N := phi σ⁻¹ * M with hN
  have hN1 : N *ᵥ dv 0 1 = dv 0 1 := by
    rw [hN, ← mulVec_mulVec, h1, ← hA.1, phi_dv]; simp
  have hN2 : N *ᵥ dv 1 2 = dv 1 2 := by
    rw [hN, ← mulVec_mulVec, h2, ← hA.2, phi_dv]; simp
  have hNom : ∀ x y, om (N *ᵥ x) (N *ᵥ y) = om x y := fun x y => by
    rw [hN, ← mulVec_mulVec, ← mulVec_mulVec, om_inv _ (phi_mem _), om_inv M hM]
  obtain ⟨i3, j3, h3⟩ := P3 (N *ᵥ dv 3 4)
  obtain ⟨i4, j4, h4⟩ := P3 (N *ᵥ dv 4 5)
  have hC := LC i3 j3 i4 j4 (by rw [← hN1, ← h3, hNom]; decide)
    (by rw [← hN2, ← h3, hNom]; decide) (by rw [← hN1, ← h4, hNom]; decide)
    (by rw [← hN2, ← h4, hNom]; decide) (by rw [← h3, ← h4, hNom]; decide)
  obtain ⟨c0, c1, c2, c3, c4⟩ := hC
  have hNτ : N = phi (sC i3 j3 i4 j4) := by
    apply mat_ext; intro k
    rcases k with k | k <;> fin_cases k
    · show N *ᵥ dv 0 1 = phi _ *ᵥ dv 0 1
      rw [phi_dv, c0, c1, hN1]
    · show N *ᵥ dv 3 4 = phi _ *ᵥ dv 3 4
      rw [phi_dv, c3, h3]
    · show N *ᵥ dv 1 2 = phi _ *ᵥ dv 1 2
      rw [phi_dv, c1, c2, hN2]
    · show N *ᵥ dv 4 5 = phi _ *ᵥ dv 4 5
      rw [phi_dv, c4, h4]
  refine ⟨σ * sC i3 j3 i4 j4, ?_⟩
  rw [phi_mul, ← hNτ, hN, ← Matrix.mul_assoc, ← phi_mul, mul_inv_cancel, phi_one, Matrix.one_mul]

lemma ne01 : ∀ i : Fin 6, i ≠ i + 1 := by decide
lemma ne02 : ∀ i : Fin 6, i ≠ i + 2 := by decide
lemma ne12 : ∀ i : Fin 6, i + 1 ≠ i + 2 := by decide

lemma phi_inj (σ : Perm (Fin 6)) (h : phi σ = 1) : σ = 1 := by
  have hd : ∀ i j, dv (σ i) (σ j) = dv i j := fun i j => by rw [← phi_dv, h, one_mulVec]
  ext i
  have := Linj i (σ i) (σ (i + 1)) (σ (i + 2))
    (fun e => ne01 i (σ.injective e)) (fun e => ne02 i (σ.injective e))
    (fun e => ne12 i (σ.injective e))
    (hd _ _) (hd _ _)
  rw [this]; rfl

def phiHom : Perm (Fin 6) →* symplecticGroup (Fin 2) (ZMod 2) where
  toFun σ := ⟨phi σ, phi_mem σ⟩
  map_one' := Subtype.ext phi_one
  map_mul' σ τ := Subtype.ext (phi_mul σ τ)

lemma phiHom_bij : Function.Bijective phiHom := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro σ h
    exact phi_inj σ (congrArg Subtype.val h)
  · rintro ⟨M, hM⟩
    obtain ⟨σ, hσ⟩ := phi_surj M hM
    exact ⟨σ, Subtype.ext hσ⟩

end OMA.P_mo_187588

open OMA.P_mo_187588 in
theorem OMA.solution : type_of% @OMA.S_mo_187588.main :=
  ⟨(MulEquiv.ofBijective phiHom phiHom_bij).symm⟩
