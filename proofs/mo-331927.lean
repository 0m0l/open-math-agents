import OMAStatements.S_mo_331927
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_331927

theorem v_self_add {k : KField} (V : KVec k) (x : V.Carrier) (h : V.add x x = x) : x = V.zero := by
  have h1 : V.add (V.neg x) (V.add x x) = V.add (V.neg x) x := by rw [h]
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h1
  exact h1

theorem v_zero_smul {k : KField} (V : KVec k) (v : V.Carrier) : V.smul k.zero v = V.zero := by
  apply v_self_add
  rw [← V.add_smul, k.zero_add]

theorem v_smul_zero {k : KField} (V : KVec k) (r : k.Carrier) : V.smul r V.zero = V.zero := by
  apply v_self_add
  rw [← V.smul_add, V.zero_add]

theorem v_smul_inv {k : KField} (V : KVec k) (c : k.Carrier) (hc : c ≠ k.zero) (v : V.Carrier) :
    V.smul (k.inv c) (V.smul c v) = v := by
  rw [← V.mul_smul, k.mul_comm, k.mul_inv_cancel c hc, V.one_smul]

theorem v_inv_smul {k : KField} (V : KVec k) (c : k.Carrier) (hc : c ≠ k.zero) (v : V.Carrier) :
    V.smul c (V.smul (k.inv c) v) = v := by
  rw [← V.mul_smul, k.mul_inv_cancel c hc, V.one_smul]

theorem v_smul_comm {k : KField} (V : KVec k) (r s : k.Carrier) (v : V.Carrier) :
    V.smul r (V.smul s v) = V.smul s (V.smul r v) := by
  rw [← V.mul_smul, ← V.mul_smul, k.mul_comm]

def diagLin {k : KField} {r : Nat} (A : Fin r → KVec k) (c : Fin r → k.Carrier) :
    KLin (finDirectSum A) (finDirectSum A) where
  toFun x i := (A i).smul (c i) (x i)
  map_zero := funext fun i => v_smul_zero (A i) (c i)
  map_add u v := funext fun i => (A i).smul_add (c i) (u i) (v i)
  map_smul s v := funext fun i => v_smul_comm (A i) (c i) s (v i)

def diagIso {k : KField} {r : Nat} (A : Fin r → KVec k) (c : Fin r → k.Carrier)
    (hc : ∀ i, c i ≠ k.zero) : KLinIso (finDirectSum A) (finDirectSum A) where
  toLin := diagLin A c
  invLin := diagLin A (fun i => k.inv (c i))
  left_inv v := funext fun i => v_smul_inv (A i) (c i) (hc i) (v i)
  right_inv v := funext fun i => v_inv_smul (A i) (c i) (hc i) (v i)

theorem part_two {k : KField} {r : Nat} (A : Fin r → KVec k) (B : KVec k)
    (f' fT : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hnz : ∀ i, IsNonZeroLin (fT i)) (hs : ∀ i, IsScalarMulLin (c i) (f' i) (fT i)) :
    (∀ i, c i ≠ k.zero) ∧
      (∃ D : KLinIso (finDirectSum A) (finDirectSum A),
        (∀ x, sumMapFun fT x = sumMapFun f' (D.toLin.toFun x)) ∧
        (∀ x, sumMapFun f' x = sumMapFun fT (D.invLin.toFun x))) ∧
      (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b) := by
  have hc : ∀ i, c i ≠ k.zero := by
    intro i h
    obtain ⟨a, ha⟩ := hnz i
    apply ha
    rw [hs i a, h, v_zero_smul]
  have h1 : ∀ x, sumMapFun fT x = sumMapFun f' ((diagIso A c hc).toLin.toFun x) := by
    intro x
    unfold sumMapFun
    congr 1
    funext i
    rw [hs i, ← (f' i).map_smul]
    rfl
  have h2 : ∀ x, sumMapFun f' x = sumMapFun fT ((diagIso A c hc).invLin.toFun x) := by
    intro x
    unfold sumMapFun
    congr 1
    funext i
    rw [hs i]
    change _ = B.smul (c i) ((f' i).toFun ((A i).smul (k.inv (c i)) (x i)))
    rw [(f' i).map_smul]
    exact (v_inv_smul B (c i) (hc i) _).symm
  refine ⟨hc, ⟨diagIso A c hc, h1, h2⟩, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (h1 x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (h2 x).symm⟩

def compLin {k : KField} {U V W : KVec k} (g : KLin V W) (f : KLin U V) : KLin U W where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add u v := by rw [f.map_add, g.map_add]
  map_smul s v := by rw [f.map_smul, g.map_smul]

def idLin {k : KField} (V : KVec k) : KLin V V where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem univ_iso {k : KField} {X Y : Type} {B : KVec k} (F : X → B.Carrier) (G : Y → B.Carrier)
    (hFG : ∀ x, ∃ y, G y = F x) (hGF : ∀ y, ∃ x, F x = G y)
    (Q1 Q2 : KVec k) (C1 : UnivCoker F Q1) (C2 : UnivCoker G Q2) :
    ∃ u : KLinIso Q1 Q2,
      (∀ b, u.toLin.toFun (C1.proj.toFun b) = C2.proj.toFun b) ∧
      (∀ b, u.invLin.toFun (C2.proj.toFun b) = C1.proj.toFun b) := by
  have z2 : ∀ x, C2.proj.toFun (F x) = Q2.zero := by
    intro x; obtain ⟨y, hy⟩ := hFG x; rw [← hy]; exact C2.comp_zero y
  have z1 : ∀ y, C1.proj.toFun (G y) = Q1.zero := by
    intro y; obtain ⟨x, hx⟩ := hGF y; rw [← hx]; exact C1.comp_zero x
  let u := C1.desc Q2 C2.proj z2
  let v := C2.desc Q1 C1.proj z1
  have hu : ∀ b, u.toFun (C1.proj.toFun b) = C2.proj.toFun b := C1.desc_comp Q2 C2.proj z2
  have hv : ∀ b, v.toFun (C2.proj.toFun b) = C1.proj.toFun b := C2.desc_comp Q1 C1.proj z1
  refine ⟨⟨u, v, ?_, ?_⟩, hu, hv⟩
  · intro q
    have := C1.uniq Q1 (compLin v u) (idLin Q1) (fun b => by
      change v.toFun (u.toFun (C1.proj.toFun b)) = C1.proj.toFun b
      rw [hu, hv]) q
    exact this
  · intro q
    have := C2.uniq Q2 (compLin u v) (idLin Q2) (fun b => by
      change u.toFun (v.toFun (C2.proj.toFun b)) = C2.proj.toFun b
      rw [hv, hu]) q
    exact this

abbrev qF : KField where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

abbrev qV (V : Type) [AddCommGroup V] [Module ℚ V] : KVec qF where
  Carrier := V
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun (r : ℚ) v => r • v
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  one_smul := one_smul ℚ
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul

def qL {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) : KLin (qV V) (qV W) where
  toFun := f
  map_zero := f.map_zero
  map_add := f.map_add
  map_smul := f.map_smul

abbrev inl1 : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ
abbrev inr1 : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inr ℚ ℚ ℚ

theorem part_one (k : KField) (A A' B B' : KVec k)
    (phi : KLinIso A A') (psi : KLinIso B B') (f : KLin A B) (hf : IsNonZeroLin f) :
    ∃ a' : A'.Carrier, psi.toLin.toFun (f.toFun (phi.invLin.toFun a')) ≠ B'.zero := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨phi.toLin.toFun a, ?_⟩
  rw [phi.left_inv]
  intro h
  apply ha
  rw [← psi.left_inv (f.toFun a), h, psi.invLin.map_zero]

def posC : Fin 2 → ℚ := ![2, 3]

theorem witness_pos : ∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
        (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
        (bOverlap : B.Carrier),
        (∀ i, IsNonZeroLin (fT i)) ∧
        (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
        (∃ x, sumMapFun fT x ≠ sumMapFun f' x) ∧
        bOverlap ≠ B.zero ∧
        InImage (f' ⟨0, Nat.zero_lt_two⟩).toFun bOverlap ∧
        InImage (f' ⟨1, Nat.lt_succ_self 1⟩).toFun bOverlap ∧
        (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b) := by
  have hnz : ∀ i, IsNonZeroLin (qL ((posC i) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) := by
    intro i
    refine ⟨(1 : ℚ), ?_⟩
    fin_cases i <;> simp [qL, qV, posC]
  have hs : ∀ i, IsScalarMulLin (k := qF) (posC i) (qL (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
      (qL ((posC i) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) := by
    intro i a
    rfl
  refine ⟨qF, fun _ => qV ℚ, qV ℚ, fun _ => qL LinearMap.id,
    fun i => qL ((posC i) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)), posC, (1 : ℚ), hnz, hs, ?_, ?_, ⟨1, rfl⟩,
    ⟨1, rfl⟩, (part_two _ _ _ _ _ hnz hs).2.2⟩
  · refine ⟨fun _ => (1 : ℚ), ?_⟩
    simp [sumMapFun, finSum, qL, qV, posC]
    norm_num
  · simp [qV]

def negC : Fin 2 → ℚ := ![1, 0]

theorem witness_neg_one : ∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
        (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
        (bMiss : B.Carrier),
        (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
        c ⟨1, Nat.lt_succ_self 1⟩ = k.zero ∧
        InImage (sumMapFun f') bMiss ∧
        ¬ InImage (sumMapFun fT) bMiss := by
  refine ⟨qF, fun _ => qV ℚ, qV (ℚ × ℚ), ![qL inl1, qL inr1], ![qL inl1, qL 0], negC,
    ((0 : ℚ), (1 : ℚ)), ?_, rfl, ?_, ?_⟩
  · intro i a
    fin_cases i <;> simp [qL, qV, negC, inl1]
  · refine ⟨![(0 : ℚ), 1], ?_⟩
    simp [sumMapFun, finSum, qL, qV, inl1, inr1]
  · rintro ⟨x, hx⟩
    simp [sumMapFun, finSum, qL, qV, inl1, Prod.ext_iff] at hx

theorem witness_neg_two : ∃ (k : KField) (A B : KVec k) (f' fT : KLin A B) (bMiss : B.Carrier),
        (∀ a1 a2, f'.toFun a1 = f'.toFun a2 → a1 = a2) ∧
        (∀ a1 a2, fT.toFun a1 = fT.toFun a2 → a1 = a2) ∧
        IsNonZeroLin f' ∧
        IsNonZeroLin fT ∧
        (∀ c : k.Carrier, ¬ IsScalarMulLin c f' fT) ∧
        InImage fT.toFun bMiss ∧
        ¬ InImage f'.toFun bMiss := by
  refine ⟨qF, qV ℚ, qV (ℚ × ℚ), qL inl1, qL inr1, ((0 : ℚ), (1 : ℚ)), ?_, ?_, ⟨(1 : ℚ), ?_⟩,
    ⟨(1 : ℚ), ?_⟩, ?_, ⟨(1 : ℚ), rfl⟩, ?_⟩
  · intro a1 a2 h; simpa [qL, inl1, Prod.ext_iff] using h
  · intro a1 a2 h; simpa [qL, inr1, Prod.ext_iff] using h
  · simp [qL, qV, inl1]
  · simp [qL, qV, inr1]
  · intro c h
    have := h (1 : ℚ)
    simp [qL, qV, inl1, inr1, Prod.ext_iff] at this
  · rintro ⟨x, hx⟩
    simp [qL, inl1, Prod.ext_iff] at hx

theorem full_answer :
    (∀ (k : KField) (A A' B B' : KVec k)
        (phi : KLinIso A A') (psi : KLinIso B B') (f : KLin A B),
      IsNonZeroLin f →
      ∃ a' : A'.Carrier, psi.toLin.toFun (f.toFun (phi.invLin.toFun a')) ≠ B'.zero) ∧
    (∀ (k : KField) (r : Nat) (A : Fin r → KVec k) (B : KVec k)
        (f' fT : (i : Fin r) → KLin (A i) B)
        (c : Fin r → k.Carrier),
      (∀ i, IsNonZeroLin (fT i)) →
      (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) →
      (∀ i, c i ≠ k.zero) ∧
      (∃ D : KLinIso (finDirectSum A) (finDirectSum A),
        (∀ x, sumMapFun fT x = sumMapFun f' (D.toLin.toFun x)) ∧
        (∀ x, sumMapFun f' x = sumMapFun fT (D.invLin.toFun x))) ∧
      (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b)) ∧
    (∀ (k : KField) (r : Nat) (A : Fin r → KVec k) (B : KVec k)
        (f' fT : (i : Fin r) → KLin (A i) B)
        (c : Fin r → k.Carrier),
      (∀ i, IsNonZeroLin (fT i)) →
      (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) →
      Nonempty (Coker (sumMapFun fT) ≃ Coker (sumMapFun f')) ∧
      (∀ (Q1 Q2 : KVec k)
          (C1 : UnivCoker (sumMapFun fT) Q1)
          (C2 : UnivCoker (sumMapFun f') Q2),
        ∃ u : KLinIso Q1 Q2,
          (∀ b, u.toLin.toFun (C1.proj.toFun b) = C2.proj.toFun b) ∧
          (∀ b, u.invLin.toFun (C2.proj.toFun b) = C1.proj.toFun b))) ∧
    ((∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
        (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
        (bOverlap : B.Carrier),
        (∀ i, IsNonZeroLin (fT i)) ∧
        (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
        (∃ x, sumMapFun fT x ≠ sumMapFun f' x) ∧
        bOverlap ≠ B.zero ∧
        InImage (f' ⟨0, Nat.zero_lt_two⟩).toFun bOverlap ∧
        InImage (f' ⟨1, Nat.lt_succ_self 1⟩).toFun bOverlap ∧
        (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b)) ∧
     (∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
        (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
        (bMiss : B.Carrier),
        (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
        c ⟨1, Nat.lt_succ_self 1⟩ = k.zero ∧
        InImage (sumMapFun f') bMiss ∧
        ¬ InImage (sumMapFun fT) bMiss) ∧
     (∃ (k : KField) (A B : KVec k) (f' fT : KLin A B) (bMiss : B.Carrier),
        (∀ a1 a2, f'.toFun a1 = f'.toFun a2 → a1 = a2) ∧
        (∀ a1 a2, fT.toFun a1 = fT.toFun a2 → a1 = a2) ∧
        IsNonZeroLin f' ∧
        IsNonZeroLin fT ∧
        (∀ c : k.Carrier, ¬ IsScalarMulLin c f' fT) ∧
        InImage fT.toFun bMiss ∧
        ¬ InImage f'.toFun bMiss)) := by
  refine ⟨part_one, fun k r A B f' fT c hnz hs => part_two A B f' fT c hnz hs, ?_,
    witness_pos, witness_neg_one, witness_neg_two⟩
  intro k r A B f' fT c hnz hs
  obtain ⟨_, ⟨D, h1, h2⟩, him⟩ := part_two A B f' fT c hnz hs
  refine ⟨⟨Quot.congr (Equiv.refl _) (fun a b => him _)⟩, fun Q1 Q2 C1 C2 => ?_⟩
  exact univ_iso _ _ (fun x => ⟨D.toLin.toFun x, (h1 x).symm⟩)
    (fun y => ⟨D.invLin.toFun y, (h2 y).symm⟩) Q1 Q2 C1 C2

end OMA.S_mo_331927

theorem OMA.solution : type_of% @OMA.S_mo_331927.main := OMA.S_mo_331927.full_answer
