import OMAStatements.S_mo_152982
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_152982

namespace OMA.X152

variable {I J K : Type}

noncomputable def toF [DecidableEq I] (v : LinComb I) : I →₀ ℤ :=
  (v.map fun p => Finsupp.single p.2 p.1).sum

noncomputable def bnd {W : Type} [AddCommGroup W] (x : I →₀ ℤ) (F : I → W) : W :=
  Finsupp.linearCombination ℤ F x

section bndsec
variable {W W' : Type} [AddCommGroup W] [AddCommGroup W']

@[simp] theorem bnd_single (i : I) (c : ℤ) (F : I → W) : bnd (Finsupp.single i c) F = c • F i := by
  simp [bnd]

@[simp] theorem bnd_zero (F : I → W) : bnd 0 F = 0 := by simp [bnd]

@[simp] theorem bnd_add (x y : I →₀ ℤ) (F : I → W) : bnd (x + y) F = bnd x F + bnd y F := by
  simp [bnd]

@[simp] theorem bnd_sub (x y : I →₀ ℤ) (F : I → W) : bnd (x - y) F = bnd x F - bnd y F := by
  simp [bnd]

@[simp] theorem bnd_neg (x : I →₀ ℤ) (F : I → W) : bnd (-x) F = - bnd x F := by
  simp [bnd]

@[simp] theorem bnd_smul (c : ℤ) (x : I →₀ ℤ) (F : I → W) : bnd (c • x) F = c • bnd x F := by
  simp [bnd]

theorem bnd_fadd (x : I →₀ ℤ) (F G : I → W) : bnd x (fun i => F i + G i) = bnd x F + bnd x G := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single i c => simp [smul_add]

theorem bnd_fsub (x : I →₀ ℤ) (F G : I → W) : bnd x (fun i => F i - G i) = bnd x F - bnd x G := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single i c => simp [smul_sub]

theorem bnd_fsmul (x : I →₀ ℤ) (c : ℤ) (F : I → W) : bnd x (fun i => c • F i) = c • bnd x F := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, smul_add]
  | single i d => simp [smul_smul, mul_comm]

theorem bnd_fzero (x : I →₀ ℤ) : bnd x (fun _ => (0 : W)) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i d => simp

theorem bnd_map (x : I →₀ ℤ) (F : I → W) (L : W →ₗ[ℤ] W') : L (bnd x F) = bnd x (fun i => L (F i)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i d => simp

theorem bnd_assoc (x : I →₀ ℤ) (F : I → J →₀ ℤ) (G : J → W) :
    bnd (bnd x F) G = bnd x (fun i => bnd (F i) G) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i d => simp

theorem bnd_comm (x : I →₀ ℤ) (y : J →₀ ℤ) (F : I → J → W) :
    bnd x (fun i => bnd y (fun j => F i j)) = bnd y (fun j => bnd x (fun i => F i j)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [bnd_fzero]
  | add x z hx hz => simp [hx, hz, bnd_fadd]
  | single i d => simp [bnd_fsmul]

theorem bnd_congr (x : I →₀ ℤ) (F G : I → W) (h : ∀ i, F i = G i) : bnd x F = bnd x G := by
  rw [funext h]

theorem bnd_basis (x : I →₀ ℤ) : bnd x (fun i => Finsupp.single i (1 : ℤ)) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp [hx, hz]
  | single i d => simp

end bndsec

section
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

@[simp] theorem toF_nil : toF ([] : LinComb I) = 0 := by simp [toF]

@[simp] theorem toF_cons (p : ℤ × I) (v : LinComb I) :
    toF (p :: v) = Finsupp.single p.2 p.1 + toF v := by simp [toF]

@[simp] theorem toF_append (v w : LinComb I) : toF (v ++ w) = toF v + toF w := by
  simp [toF]

theorem coeffAt_eq (v : LinComb I) (i : I) : coeffAt v i = toF v i := by
  induction v with
  | nil => simp [coeffAt]
  | cons p v ih =>
    simp only [coeffAt, List.foldr_cons] at *
    rw [toF_cons, Finsupp.add_apply, Finsupp.single_apply, ← ih]
    split_ifs <;> simp

theorem linEq_iff (v w : LinComb I) : LinEq v w ↔ toF v = toF w := by
  constructor
  · intro h; ext i; rw [← coeffAt_eq, ← coeffAt_eq]; exact h i
  · intro h i; rw [coeffAt_eq, coeffAt_eq, h]

@[simp] theorem toF_basis (i : I) : toF (basis i) = Finsupp.single i 1 := by simp [basis]

@[simp] theorem toF_zeroComb : toF (zeroComb : LinComb I) = 0 := by simp [zeroComb]

@[simp] theorem toF_addComb (v w : LinComb I) : toF (addComb v w) = toF v + toF w := by
  simp [addComb]

@[simp] theorem toF_scaleComb (c : ℤ) (v : LinComb I) : toF (scaleComb c v) = c • toF v := by
  induction v with
  | nil => simp [scaleComb]
  | cons p v ih =>
    simp only [scaleComb, List.map_cons, toF_cons] at *
    rw [ih, smul_add, Finsupp.smul_single, smul_eq_mul]

@[simp] theorem toF_negComb (v : LinComb I) : toF (negComb v) = - toF v := by
  simp [negComb]

@[simp] theorem toF_subComb (v w : LinComb I) : toF (subComb v w) = toF v - toF w := by
  simp [subComb, sub_eq_add_neg]


@[simp] theorem toF_bindLin (v : LinComb I) (f : LinMap I J) :
    toF (bindLin v f) = bnd (toF v) (fun i => toF (f i)) := by
  induction v with
  | nil => simp [bindLin]
  | cons p v ih =>
    simp only [bindLin, List.flatMap_cons] at *
    rw [toF_append, ih, toF_cons, bnd_add, bnd_single, toF_scaleComb]

/-- the linear map attached to a `LinMap`. -/
noncomputable def L (f : LinMap I J) : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun i => toF (f i))

theorem L_apply (f : LinMap I J) (x : I →₀ ℤ) : L f x = bnd x (fun i => toF (f i)) := rfl

@[simp] theorem L_single (f : LinMap I J) (i : I) (c : ℤ) :
    L f (Finsupp.single i c) = c • toF (f i) := by simp [L]

theorem linMapEq_iff (f g : LinMap I J) : LinMapEq f g ↔ L f = L g := by
  constructor
  · intro h; apply Finsupp.lhom_ext; intro i c
    rw [L_single, L_single, ← (linEq_iff _ _).1 (h i)]
  · intro h i; rw [linEq_iff]
    have := LinearMap.congr_fun h (Finsupp.single i 1)
    simpa using this

theorem L_compLin (f : LinMap J K) (g : LinMap I J) : L (compLin f g) = L f ∘ₗ L g := by
  apply Finsupp.lhom_ext; intro i c
  simp [compLin, L_apply]

@[simp] theorem L_idLin : L (idLin : LinMap I I) = LinearMap.id := by
  apply Finsupp.lhom_ext; intro i c; simp [idLin]

@[simp] theorem L_zeroLin : L (zeroLin : LinMap I J) = 0 := by
  apply Finsupp.lhom_ext; intro i c; simp [zeroLin]

theorem L_subLin (f g : LinMap I J) : L (subLin f g) = L f - L g := by
  apply Finsupp.lhom_ext; intro i c; simp [subLin, smul_sub]

theorem L_addLin (f g : LinMap I J) : L (addLin f g) = L f + L g := by
  apply Finsupp.lhom_ext; intro i c; simp [addLin, smul_add]

end

section tens
variable [DecidableEq I]

theorem L_binOnRight_comp (m : LinMap (I × I) I) (g : LinMap (I × I) (I × I)) :
    L (binOnRight (compLin m g)) = L (binOnRight m) ∘ₗ L (onRight g) := by
  apply Finsupp.lhom_ext; intro t c
  simp [binOnRight, onRight, compLin, L_apply, bnd_assoc, bnd_map]

theorem L_binOnLeft_comp (m : LinMap (I × I) I) (g : LinMap (I × I) (I × I)) :
    L (binOnLeft (compLin m g)) = L (binOnLeft m) ∘ₗ L (onLeft g) := by
  apply Finsupp.lhom_ext; intro t c
  simp [binOnLeft, onLeft, compLin, L_apply, bnd_assoc, bnd_map]

theorem L_onLeft_comp (f g : LinMap (I × I) (I × I)) :
    L (onLeft (compLin f g)) = L (onLeft f) ∘ₗ L (onLeft g) := by
  apply Finsupp.lhom_ext; intro t c
  simp [onLeft, compLin, L_apply, bnd_assoc, bnd_map]

theorem L_onRight_sub (f g : LinMap (I × I) (I × I)) :
    L (onRight (subLin f g)) = L (onRight f) - L (onRight g) := by
  apply Finsupp.lhom_ext; intro t c
  simp [onRight, subLin, L_apply, bnd_sub, smul_sub]

theorem L_onLeft_sub (f g : LinMap (I × I) (I × I)) :
    L (onLeft (subLin f g)) = L (onLeft f) - L (onLeft g) := by
  apply Finsupp.lhom_ext; intro t c
  simp [onLeft, subLin, L_apply, bnd_sub, smul_sub]

@[simp] theorem L_onRight_id : L (onRight (idLin : LinMap (I × I) (I × I))) = LinearMap.id := by
  apply Finsupp.lhom_ext; intro t c
  simp [onRight, idLin]

@[simp] theorem L_onLeft_id : L (onLeft (idLin : LinMap (I × I) (I × I))) = LinearMap.id := by
  apply Finsupp.lhom_ext; intro t c
  simp [onLeft, idLin]

theorem part1 (A : BraidedAlg I) :
    LinMapEq (antisymDefect A) (compLin A.mul (subLin idLin (compLin A.psi A.psi))) ∧
      LinMapEq (jacobiDefect A)
        (compLin (mul3 A)
          (compLin (subLin idLin (psi1 A))
            (compLin (psi2 A) (subLin (compLin (psi1 A) (psi1 A)) idLin)))) := by
  have hassoc := (linMapEq_iff _ _).1 A.mul_assoc
  have hybe := (linMapEq_iff _ _).1 A.ybe
  have hnl := (linMapEq_iff _ _).1 A.nat_left
  have hnr := (linMapEq_iff _ _).1 A.nat_right
  simp only [L_compLin] at hassoc hybe hnl hnr
  constructor
  · rw [linMapEq_iff]
    simp only [antisymDefect, braidedBracket, L_compLin, L_subLin, L_addLin, L_idLin]
    rw [LinearMap.comp_assoc]
    congr 1
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_add, map_sub]
    abel
  · rw [linMapEq_iff]
    simp only [jacobiDefect, mul3, psi1, psi2, L_subLin, L_compLin, L_idLin]
    set m := L A.mul
    set P := L A.psi
    set mL := L (binOnLeft A.mul)
    set mR := L (binOnRight A.mul)
    set P1 := L (onLeft A.psi)
    set P2 := L (onRight A.psi)
    have hbr : L (braidedBracket A) = m ∘ₗ (LinearMap.id - P) := by
      simp [braidedBracket, L_compLin, L_subLin, m, P]
    have hbR : L (binOnRight (braidedBracket A)) = mR ∘ₗ (LinearMap.id - P2) := by
      simp [braidedBracket, L_binOnRight_comp, L_onRight_sub, mR, P2]
    have hbL : L (binOnLeft (braidedBracket A)) = mL ∘ₗ (LinearMap.id - P1) := by
      simp [braidedBracket, L_binOnLeft_comp, L_onLeft_sub, mL, P1]
    have ha : ∀ y, m (mL y) = m (mR y) := fun y => LinearMap.congr_fun hassoc y
    have hy : ∀ y, P1 (P2 (P1 y)) = P2 (P1 (P2 y)) := fun y => LinearMap.congr_fun hybe y
    have hl : ∀ y, P (mL y) = mR (P1 (P2 y)) := fun y => LinearMap.congr_fun hnl y
    have hr : ∀ y, P (mR y) = mL (P2 (P1 y)) := fun y => LinearMap.congr_fun hnr y
    rw [hbr, hbR, hbL]
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hl, hr, hy]
    simp only [ha]
    abel

theorem L_onLeft_congr (f g : LinMap (I × I) (I × I)) (h : LinMapEq f g) :
    L (onLeft f) = L (onLeft g) := by
  apply Finsupp.lhom_ext; intro t c
  have := (linEq_iff _ _).1 (h t.1)
  simp [onLeft, this]

theorem part2 (A : BraidedAlg I) (h : LinMapEq (compLin A.psi A.psi) idLin) :
    LinMapEq (antisymDefect A) zeroLin ∧ LinMapEq (jacobiDefect A) zeroLin := by
  obtain ⟨h1, h2⟩ := part1 A
  rw [linMapEq_iff] at h1 h2
  have hP := (linMapEq_iff _ _).1 h
  rw [L_compLin, L_idLin] at hP
  have hP1 : L (psi1 A) ∘ₗ L (psi1 A) = LinearMap.id := by
    rw [psi1, ← L_onLeft_comp, L_onLeft_congr _ _ h, L_onLeft_id]
  constructor
  · rw [linMapEq_iff, h1, L_compLin, L_subLin, L_compLin, hP, L_idLin, sub_self,
      LinearMap.comp_zero, L_zeroLin]
  · rw [linMapEq_iff, h2]
    simp only [L_compLin, L_subLin, L_idLin, L_zeroLin, hP1, sub_self, LinearMap.comp_zero]

end tens

def qAlg (q : ℤ) : BraidedAlg (List (Fin 3)) where
  mul t := basis (t.1 ++ t.2)
  psi t := [(q ^ (t.1.length * t.2.length), (t.2, t.1))]
  mul_assoc := by
    rw [linMapEq_iff]; apply Finsupp.lhom_ext; intro t c
    simp only [L_compLin, LinearMap.comp_apply, L_single, toF_bindLin, toF_cons, toF_nil, toF_basis, bnd_smul, bnd_single, Finsupp.smul_single, smul_eq_mul, add_zero, onLeft, onRight, binOnLeft, binOnRight, L_apply, mul_one, List.length_append, List.append_assoc]
  ybe := by
    rw [linMapEq_iff]; apply Finsupp.lhom_ext; intro t c
    simp only [L_compLin, LinearMap.comp_apply, L_single, toF_bindLin, toF_cons, toF_nil, toF_basis, bnd_smul, bnd_single, Finsupp.smul_single, smul_eq_mul, add_zero, onLeft, onRight, binOnLeft, binOnRight, L_apply, mul_one, List.length_append, List.append_assoc]
    ring_nf
  nat_left := by
    rw [linMapEq_iff]; apply Finsupp.lhom_ext; intro t c
    simp only [L_compLin, LinearMap.comp_apply, L_single, toF_bindLin, toF_cons, toF_nil, toF_basis, bnd_smul, bnd_single, Finsupp.smul_single, smul_eq_mul, add_zero, onLeft, onRight, binOnLeft, binOnRight, L_apply, mul_one, List.length_append, List.append_assoc]
    ring_nf
  nat_right := by
    rw [linMapEq_iff]; apply Finsupp.lhom_ext; intro t c
    simp only [L_compLin, LinearMap.comp_apply, L_single, toF_bindLin, toF_cons, toF_nil, toF_basis, bnd_smul, bnd_single, Finsupp.smul_single, smul_eq_mul, add_zero, onLeft, onRight, binOnLeft, binOnRight, L_apply, mul_one, List.length_append, List.append_assoc]
    ring_nf


end OMA.X152

namespace OMA.X152

theorem part3 (q : ℤ) (hq0 : q ≠ 0) (hq1 : q * q ≠ 1) :
    ∃ A : BraidedAlg (List (Fin 3)),
        (∀ u v : List (Fin 3), LinEq (A.mul (u, v)) (basis (u ++ v))) ∧
        (∀ u v : List (Fin 3), LinEq (A.psi (u, v)) (scaleComb (q ^ (u.length * v.length)) (basis (v, u)))) ∧
        ¬ LinMapEq (antisymDefect A) zeroLin ∧
        ¬ LinMapEq (jacobiDefect A) zeroLin := by
  refine ⟨qAlg q, fun u v i => rfl, fun u v => ?_, ?_, ?_⟩
  · rw [linEq_iff]; simp [qAlg, scaleComb, basis]
  · intro h
    have h2 := (part1 (qAlg q)).1
    rw [linMapEq_iff] at h h2
    rw [h2, L_zeroLin] at h
    have := congrArg (fun F => F [0, 0]) (LinearMap.congr_fun h (Finsupp.single ([0], [0]) 1))
    simp only [L_compLin, L_subLin, L_idLin, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      L_single, qAlg, toF_basis, toF_cons, toF_nil, map_sub, one_smul, add_zero, L_apply, bnd_single,
      Finsupp.smul_single, smul_eq_mul, toF_bindLin, compLin, LinearMap.zero_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    simp at this
    apply hq1; linarith
  · intro h
    have h2 := (part1 (qAlg q)).2
    rw [linMapEq_iff] at h h2
    rw [h2, L_zeroLin] at h
    have := congrArg (fun F => F [0, 2, 1]) (LinearMap.congr_fun h (Finsupp.single (([0], [1]), [2]) 1))
    simp only [L_compLin, L_subLin, L_idLin, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      L_single, qAlg, toF_basis, toF_cons, toF_nil, map_sub, one_smul, add_zero, L_apply, bnd_single,
      Finsupp.smul_single, smul_eq_mul, toF_bindLin, compLin, LinearMap.zero_apply, Finsupp.coe_zero,
      Pi.zero_apply, mul3, psi1, psi2, onLeft, onRight, binOnLeft, bnd_sub] at this
    simp at this
    have h3 : q * (q * q - 1) = 0 := by rw [← this]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hq0 h4
    · exact hq1 (by linarith)

end OMA.X152

namespace OMA.X152

section hopf
variable [DecidableEq I] (H : HopfAlg I)

noncomputable def e (i : I) : I →₀ ℤ := Finsupp.single i 1

noncomputable def Mb (i j : I) : I →₀ ℤ := toF (H.mul (i, j))

noncomputable def dl (i : I) : I × I →₀ ℤ := toF (H.comul i)

noncomputable def Sb (i : I) : I →₀ ℤ := toF (H.antipode i)

noncomputable def Ml : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun i => Finsupp.linearCombination ℤ (fun j => Mb H i j))

noncomputable def Sl : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) := Finsupp.linearCombination ℤ (Sb H)

noncomputable def Dl : (I →₀ ℤ) →ₗ[ℤ] (I × I →₀ ℤ) := Finsupp.linearCombination ℤ (dl H)

noncomputable def El : (I →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun i => H.counit i)

noncomputable def U : I →₀ ℤ := toF H.unit

theorem Ml_apply (x y : I →₀ ℤ) : Ml H x y = bnd x (fun i => bnd y (fun j => Mb H i j)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, bnd_add]
  | single i d => simp [Ml, bnd, Finsupp.linearCombination_single]

theorem Sl_apply (x : I →₀ ℤ) : Sl H x = bnd x (Sb H) := rfl
theorem Dl_apply (x : I →₀ ℤ) : Dl H x = bnd x (dl H) := rfl
theorem El_apply (x : I →₀ ℤ) : El H x = bnd x (fun i => H.counit i) := rfl

theorem Ml_e (i j : I) : Ml H (e i) (e j) = Mb H i j := by simp [Ml_apply, e]
@[simp] theorem Sl_e (i : I) : Sl H (e i) = Sb H i := by simp [Sl_apply, e]
@[simp] theorem Dl_e (i : I) : Dl H (e i) = dl H i := by simp [Dl_apply, e]
@[simp] theorem El_e (i : I) : El H (e i) = H.counit i := by simp [El_apply, e]

theorem single_eq_smul_e (i : I) (c : ℤ) : Finsupp.single i c = c • e i := by
  simp [e]

theorem Ml_assoc (x y z : I →₀ ℤ) : Ml H (Ml H x y) z = Ml H x (Ml H y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i c =>
    rw [single_eq_smul_e]; simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single j d =>
      rw [single_eq_smul_e]; simp only [map_smul, LinearMap.smul_apply]; congr 1
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
      | single k f =>
        rw [single_eq_smul_e]; simp only [map_smul]; congr 1
        have := (linEq_iff _ _).1 (H.mul_assoc ((i, j), k))
        simp only [compLin, binOnLeft, binOnRight, toF_bindLin, toF_basis, bnd_assoc, bnd_single,
          one_smul] at this
        rw [Ml_e, Ml_e, Ml_apply, Ml_apply]
        simp only [e, bnd_single, one_smul]
        exact this

theorem Ml_U_left (x : I →₀ ℤ) : Ml H (U H) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single i c =>
    rw [single_eq_smul_e, map_smul]; congr 1
    have := (linEq_iff _ _).1 (H.mul_unit_left i)
    simp only [toF_bindLin, toF_basis] at this
    rw [Ml_apply]; simp only [e, bnd_single, one_smul]; exact this

theorem Ml_U_right (x : I →₀ ℤ) : Ml H x (U H) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single i c =>
    rw [single_eq_smul_e, map_smul, LinearMap.smul_apply]; congr 1
    have := (linEq_iff _ _).1 (H.mul_unit_right i)
    simp only [toF_bindLin, toF_basis] at this
    rw [Ml_apply]; simp only [e, bnd_single, one_smul]; exact this

theorem coassoc_gen {W : Type} [AddCommGroup W] (a : I) (G : I → I → I → W) :
    bnd (dl H a) (fun p => bnd (dl H p.1) (fun q => G q.1 q.2 p.2)) =
      bnd (dl H a) (fun p => bnd (dl H p.2) (fun q => G p.1 q.1 q.2)) := by
  have := (linEq_iff _ _).1 (H.comul_coassoc a)
  simp only [toF_bindLin, toF_basis] at this
  have h2 := congrArg (fun x => bnd x (fun t => G t.1.1 t.1.2 t.2)) this
  simp only [bnd_assoc, bnd_single, one_smul] at h2
  exact h2

theorem counit_left_gen {W : Type} [AddCommGroup W] (a : I) (F : I → W) :
    bnd (dl H a) (fun p => H.counit p.1 • F p.2) = F a := by
  have := (linEq_iff _ _).1 (H.counit_left a)
  simp only [toF_bindLin, toF_basis, toF_scaleComb] at this
  have h2 := congrArg (fun x => bnd x F) this
  simp only [bnd_assoc, bnd_single, one_smul, bnd_smul] at h2
  exact h2

theorem counit_right_gen {W : Type} [AddCommGroup W] (a : I) (F : I → W) :
    bnd (dl H a) (fun p => H.counit p.2 • F p.1) = F a := by
  have := (linEq_iff _ _).1 (H.counit_right a)
  simp only [toF_bindLin, toF_basis, toF_scaleComb] at this
  have h2 := congrArg (fun x => bnd x F) this
  simp only [bnd_assoc, bnd_single, one_smul, bnd_smul] at h2
  exact h2

theorem toF_tensorPair {J : Type} [DecidableEq J] (v : LinComb I) (w : LinComb J) :
    toF (tensorPair v w) = bnd (toF v) (fun i => bnd (toF w) (fun j => Finsupp.single (i, j) (1 : ℤ))) := by
  induction v with
  | nil => simp [tensorPair]
  | cons p v ih =>
    simp only [tensorPair, List.flatMap_cons, toF_append] at *
    rw [ih, toF_cons, bnd_add, bnd_single]
    congr 1
    clear ih
    induction w with
    | nil => simp
    | cons r w ih2 =>
      simp only [List.map_cons, toF_cons, bnd_add, bnd_single, smul_add, ih2]
      congr 1
      simp [Finsupp.smul_single]

theorem comul_mul_gen {W : Type} [AddCommGroup W] (a b : I) (G : I → I → W) :
    bnd (Dl H (Mb H a b)) (fun r => G r.1 r.2) =
      bnd (dl H a) (fun p => bnd (dl H b) (fun q =>
        bnd (Mb H p.1 q.1) (fun r1 => bnd (Mb H p.2 q.2) (fun r2 => G r1 r2)))) := by
  have := (linEq_iff _ _).1 (H.comul_mul a b)
  simp only [toF_bindLin, toF_tensorPair] at this
  have h2 := congrArg (fun x => bnd x (fun r => G r.1 r.2)) this
  simp only [bnd_assoc, bnd_single, one_smul] at h2
  rw [Dl_apply, bnd_assoc]; exact h2

theorem antipode_left_gen (a : I) :
    bnd (dl H a) (fun p => Ml H (Sb H p.1) (e p.2)) = H.counit a • U H := by
  have := (linEq_iff _ _).1 (H.antipode_left a)
  simp only [toF_bindLin, toF_scaleComb] at this
  rw [U, ← this]; simp only [Ml_apply, e, bnd_single, one_smul]; rfl

theorem antipode_right_gen (a : I) :
    bnd (dl H a) (fun p => Ml H (e p.1) (Sb H p.2)) = H.counit a • U H := by
  have := (linEq_iff _ _).1 (H.antipode_right a)
  simp only [toF_bindLin, toF_scaleComb] at this
  rw [U, ← this]; simp only [Ml_apply, e, bnd_single, one_smul]; rfl

theorem El_Mb (a b : I) : El H (Mb H a b) = H.counit a * H.counit b := by
  rw [← H.counit_mul a b, El_apply, Mb]
  generalize H.mul (a, b) = v
  induction v with
  | nil => simp
  | cons p v ih => simp [ih, mul_comm]

theorem lin_expand {W : Type} [AddCommGroup W] (F : (I →₀ ℤ) →ₗ[ℤ] W) (x : I →₀ ℤ) :
    F x = bnd x (fun i => F (e i)) := by
  rw [← bnd_map]; congr 1; exact (bnd_basis x).symm

theorem Ml_bnd_left {J : Type} (x : J →₀ ℤ) (F : J → I →₀ ℤ) (y : I →₀ ℤ) :
    Ml H (bnd x F) y = bnd x (fun i => Ml H (F i) y) := by
  have := bnd_map x F ((Ml H).flip y)
  simpa only [LinearMap.flip_apply] using this

theorem Ml_bnd_right {J : Type} (x : J →₀ ℤ) (F : J → I →₀ ℤ) (y : I →₀ ℤ) :
    Ml H y (bnd x F) = bnd x (fun i => Ml H y (F i)) := bnd_map x F (Ml H y)

theorem Sl_bnd {J : Type} (x : J →₀ ℤ) (F : J → I →₀ ℤ) :
    Sl H (bnd x F) = bnd x (fun i => Sl H (F i)) := bnd_map x F (Sl H)

theorem bnd_smul_const {W : Type} [AddCommGroup W] (x : I →₀ ℤ) (f : I → ℤ) (w : W) :
    bnd x (fun i => f i • w) = (bnd x f) • w := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp [hx, hz, add_smul]
  | single i d => simp [smul_smul]

theorem AR0 {W : Type} [AddCommGroup W] (F : (I →₀ ℤ) →ₗ[ℤ] W) (c : I) :
    bnd (dl H c) (fun q => F (Ml H (e q.1) (Sb H q.2))) = H.counit c • F (U H) := by
  rw [← bnd_map, antipode_right_gen, map_smul]

theorem AR1 {W : Type} [AddCommGroup W] (F : (I →₀ ℤ) →ₗ[ℤ] W) (c : I) (Y : I →₀ ℤ) :
    bnd (dl H c) (fun q => F (Ml H (e q.1) (Ml H (Sb H q.2) Y))) = H.counit c • F Y := by
  have := AR0 H (F.comp ((Ml H).flip Y)) c
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, Ml_U_left, Ml_assoc] at this
  exact this

theorem AL0 {W : Type} [AddCommGroup W] (F : (I →₀ ℤ) →ₗ[ℤ] W) (c : I) :
    bnd (dl H c) (fun q => F (Ml H (Sb H q.1) (e q.2))) = H.counit c • F (U H) := by
  rw [← bnd_map, antipode_left_gen, map_smul]

theorem AL1 {W : Type} [AddCommGroup W] (F : (I →₀ ℤ) →ₗ[ℤ] W) (c : I) (Y : I →₀ ℤ) :
    bnd (dl H c) (fun q => F (Ml H (Sb H q.1) (Ml H (e q.2) Y))) = H.counit c • F Y := by
  have := AL0 H (F.comp ((Ml H).flip Y)) c
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, Ml_U_left, Ml_assoc] at this
  exact this

theorem antipode_Mb (a b : I) : Sl H (Mb H a b) = Ml H (Sb H b) (Sb H a) := by
  have r1 : bnd (dl H a) (fun p => bnd (dl H p.2) (fun p' => bnd (dl H b) (fun q => bnd (dl H q.2) (fun q' =>
      Ml H (Sl H (Mb H p.1 q.1)) (Ml H (e p'.1) (Ml H (e q'.1) (Ml H (Sb H q'.2) (Sb H p'.2)))))))) =
      Sl H (Mb H a b) := by
    calc _ = bnd (dl H a) (fun p => bnd (dl H p.2) (fun p' => bnd (dl H b) (fun q =>
          H.counit q.2 • Ml H (Sl H (Mb H p.1 q.1)) (Ml H (e p'.1) (Sb H p'.2))))) := by
          refine bnd_congr _ _ _ (fun p => bnd_congr _ _ _ (fun p' => bnd_congr _ _ _ (fun q => ?_)))
          have := AR1 H ((Ml H (Sl H (Mb H p.1 q.1))).comp (Ml H (e p'.1))) q.2 (Sb H p'.2)
          simpa only [LinearMap.comp_apply] using this
      _ = bnd (dl H a) (fun p => bnd (dl H p.2) (fun p' => Ml H (Sl H (Mb H p.1 b)) (Ml H (e p'.1) (Sb H p'.2)))) := by
          refine bnd_congr _ _ _ (fun p => bnd_congr _ _ _ (fun p' => ?_))
          exact counit_right_gen H b (fun q1 => Ml H (Sl H (Mb H p.1 q1)) (Ml H (e p'.1) (Sb H p'.2)))
      _ = bnd (dl H a) (fun p => H.counit p.2 • Sl H (Mb H p.1 b)) := by
          refine bnd_congr _ _ _ (fun p => ?_)
          have := AR0 H (Ml H (Sl H (Mb H p.1 b))) p.2
          rw [Ml_U_right] at this; exact this
      _ = Sl H (Mb H a b) := counit_right_gen H a (fun a1 => Sl H (Mb H a1 b))
  have r2 : bnd (dl H a) (fun p => bnd (dl H p.2) (fun p' => bnd (dl H b) (fun q => bnd (dl H q.2) (fun q' =>
      Ml H (Sl H (Mb H p.1 q.1)) (Ml H (e p'.1) (Ml H (e q'.1) (Ml H (Sb H q'.2) (Sb H p'.2)))))))) =
      Ml H (Sb H b) (Sb H a) := by
    rw [← coassoc_gen H a (fun a1 a2 a3 => bnd (dl H b) (fun q => bnd (dl H q.2) (fun q' =>
      Ml H (Sl H (Mb H a1 q.1)) (Ml H (e a2) (Ml H (e q'.1) (Ml H (Sb H q'.2) (Sb H a3)))))))]
    calc _ = bnd (dl H a) (fun p => bnd (dl H p.1) (fun p' => bnd (dl H b) (fun q => bnd (dl H q.1) (fun q' =>
          Ml H (Sl H (Mb H p'.1 q'.1)) (Ml H (e p'.2) (Ml H (e q'.2) (Ml H (Sb H q.2) (Sb H p.2)))))))) := by
          refine bnd_congr _ _ _ (fun p => bnd_congr _ _ _ (fun p' => ?_))
          exact (coassoc_gen H b (fun b1 b2 b3 =>
            Ml H (Sl H (Mb H p'.1 b1)) (Ml H (e p'.2) (Ml H (e b2) (Ml H (Sb H b3) (Sb H p.2)))))).symm
      _ = bnd (dl H a) (fun p => bnd (dl H b) (fun q => bnd (dl H p.1) (fun p' => bnd (dl H q.1) (fun q' =>
          Ml H (Sl H (Mb H p'.1 q'.1)) (Ml H (e p'.2) (Ml H (e q'.2) (Ml H (Sb H q.2) (Sb H p.2)))))))) := by
          refine bnd_congr _ _ _ (fun p => ?_)
          exact bnd_comm _ _ _
      _ = bnd (dl H a) (fun p => bnd (dl H b) (fun q =>
          H.counit p.1 • H.counit q.1 • Ml H (Sb H q.2) (Sb H p.2))) := by
          refine bnd_congr _ _ _ (fun p => bnd_congr _ _ _ (fun q => ?_))
          set R := Ml H (Sb H q.2) (Sb H p.2)
          have h1 := comul_mul_gen H p.1 q.1 (fun r1 r2 => Ml H (Sb H r1) (Ml H (e r2) R))
          have h3 : bnd (Dl H (Mb H p.1 q.1)) (fun r => Ml H (Sb H r.1) (Ml H (e r.2) R)) =
              (H.counit p.1 * H.counit q.1) • R := by
            rw [Dl_apply, bnd_assoc, ← El_Mb, El_apply, ← bnd_smul_const]
            refine bnd_congr _ _ _ (fun c => ?_)
            exact AL1 H LinearMap.id c R
          rw [h3] at h1
          rw [smul_smul, h1]
          refine bnd_congr _ _ _ (fun p' => bnd_congr _ _ _ (fun q' => ?_))
          rw [lin_expand (Sl H) (Mb H p'.1 q'.1)]
          have e1 : Ml H (e p'.2) (Ml H (e q'.2) R) = bnd (Mb H p'.2 q'.2) (fun r2 => Ml H (e r2) R) := by
            rw [← Ml_assoc, Ml_e]
            exact lin_expand ((Ml H).flip R) _
          rw [e1, Ml_bnd_left]
          refine bnd_congr _ _ _ (fun r1 => ?_)
          rw [Ml_bnd_right, Sl_e]
      _ = bnd (dl H a) (fun p => H.counit p.1 • Ml H (Sb H b) (Sb H p.2)) := by
          refine bnd_congr _ _ _ (fun p => ?_)
          rw [bnd_fsmul, counit_left_gen H b (fun b2 => Ml H (Sb H b2) (Sb H p.2))]
      _ = Ml H (Sb H b) (Sb H a) := counit_left_gen H a (fun a2 => Ml H (Sb H b) (Sb H a2))
  rw [← r1, r2]
theorem Sl_Ml (x y : I →₀ ℤ) : Sl H (Ml H x y) = Ml H (Sl H y) (Sl H x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i c =>
    rw [single_eq_smul_e]; simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single j d =>
      rw [single_eq_smul_e]; simp only [map_smul, LinearMap.smul_apply]; congr 1
      rw [Ml_e, antipode_Mb, Sl_e, Sl_e]

noncomputable def Adl (x : I →₀ ℤ) : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun p : I × I => Ml H (Ml H (e p.1) x) (Sb H p.2))) ∘ₗ Dl H

theorem Adl_apply (x h : I →₀ ℤ) :
    Adl H x h = bnd (Dl H h) (fun p => Ml H (Ml H (e p.1) x) (Sb H p.2)) := rfl

theorem Adl_bnd_right {J : Type} (y : J →₀ ℤ) (F : J → I →₀ ℤ) (h : I →₀ ℤ) :
    Adl H (bnd y F) h = bnd y (fun j => Adl H (F j) h) := by
  simp only [Adl_apply, Ml_bnd_right, Ml_bnd_left]
  exact bnd_comm _ _ _

theorem Adl_e_left (a : I) (x : I →₀ ℤ) :
    Adl H x (e a) = bnd (dl H a) (fun p => Ml H (Ml H (e p.1) x) (Sb H p.2)) := by
  rw [Adl_apply, Dl_e]

theorem Adl_add_x (y y' h : I →₀ ℤ) : Adl H (y + y') h = Adl H y h + Adl H y' h := by
  simp only [Adl_apply, map_add, LinearMap.add_apply, bnd_fadd]

theorem Adl_smul_x (c : ℤ) (y h : I →₀ ℤ) : Adl H (c • y) h = c • Adl H y h := by
  simp only [Adl_apply, map_smul, LinearMap.smul_apply, bnd_fsmul]

theorem Adl_zero_x (h : I →₀ ℤ) : Adl H 0 h = 0 := by
  simp only [Adl_apply, map_zero, LinearMap.zero_apply, bnd_fzero]

theorem ad_action (h k x : I →₀ ℤ) : Adl H (Adl H x k) h = Adl H x (Ml H h k) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h h' hh hh' => simp only [map_add, LinearMap.add_apply, hh, hh']
  | single a c =>
    rw [single_eq_smul_e]; simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction k using Finsupp.induction_linear with
    | zero => simp [Adl_zero_x]
    | add k k' hk hk' => rw [map_add, Adl_add_x, hk, hk', map_add, map_add]
    | single b d =>
      rw [single_eq_smul_e, map_smul, Adl_smul_x, map_smul, map_smul]; congr 1
      rw [Ml_e]
      calc Adl H (Adl H x (e b)) (e a)
          = bnd (dl H a) (fun p => bnd (dl H b) (fun q =>
              Ml H (Ml H (e p.1) (Ml H (Ml H (e q.1) x) (Sb H q.2))) (Sb H p.2))) := by
            rw [Adl_e_left, Adl_e_left]
            refine bnd_congr _ _ _ (fun p => ?_)
            rw [Ml_bnd_right, Ml_bnd_left]
        _ = bnd (dl H a) (fun p => bnd (dl H b) (fun q => bnd (Mb H p.1 q.1) (fun r1 =>
              bnd (Mb H p.2 q.2) (fun r2 => Ml H (Ml H (e r1) x) (Sb H r2))))) := by
            refine bnd_congr _ _ _ (fun p => bnd_congr _ _ _ (fun q => ?_))
            have h1 : bnd (Mb H p.1 q.1) (fun r1 => bnd (Mb H p.2 q.2) (fun r2 => Ml H (Ml H (e r1) x) (Sb H r2)))
                = Ml H (Ml H (Mb H p.1 q.1) x) (Sl H (Mb H p.2 q.2)) := by
              rw [Sl_apply]
              conv_rhs => rw [← bnd_basis (Mb H p.1 q.1)]
              rw [Ml_bnd_left, Ml_bnd_left]
              refine bnd_congr _ _ _ (fun r1 => ?_)
              rw [Ml_bnd_right]; rfl
            rw [h1, antipode_Mb, ← Ml_e]
            simp only [Ml_assoc]
        _ = Adl H x (Mb H a b) := by
            rw [Adl_apply]
            exact (comul_mul_gen H a b (fun r1 r2 => Ml H (Ml H (e r1) x) (Sb H r2))).symm

theorem ad_jacobi (h k x : I →₀ ℤ) :
    Adl H (Adl H x k) h = bnd (Dl H h) (fun p => Adl H (Adl H x (e p.2)) (Adl H k (e p.1))) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h h' hh hh' => simp only [map_add, LinearMap.add_apply, hh, hh', bnd_add]
  | single a c =>
    rw [single_eq_smul_e]; simp only [map_smul, LinearMap.smul_apply, bnd_smul]; congr 1
    rw [ad_action, Dl_e]
    calc Adl H x (Ml H (e a) k)
        = bnd (dl H a) (fun p => H.counit p.2 • Adl H x (Ml H (e p.1) k)) :=
          (counit_right_gen H a (fun a1 => Adl H x (Ml H (e a1) k))).symm
      _ = bnd (dl H a) (fun p => bnd (dl H p.2) (fun q =>
            Adl H x (Ml H (Ml H (Ml H (e p.1) k) (Sb H q.1)) (e q.2)))) := by
          refine bnd_congr _ _ _ (fun p => ?_)
          have := AL1 H ((Adl H x).comp (Ml H (Ml H (e p.1) k))) p.2 (U H)
          simp only [LinearMap.comp_apply, Ml_U_right] at this
          rw [← this]
          refine bnd_congr _ _ _ (fun q => ?_)
          simp only [Ml_assoc]
      _ = bnd (dl H a) (fun p => bnd (dl H p.1) (fun q =>
            Adl H x (Ml H (Ml H (Ml H (e q.1) k) (Sb H q.2)) (e p.2)))) :=
          (coassoc_gen H a (fun a1 a2 a3 => Adl H x (Ml H (Ml H (Ml H (e a1) k) (Sb H a2)) (e a3)))).symm
      _ = bnd (dl H a) (fun p => Adl H (Adl H x (e p.2)) (Adl H k (e p.1))) := by
          refine bnd_congr _ _ _ (fun p => ?_)
          rw [ad_action, Adl_e_left, Ml_bnd_left, bnd_map]

theorem bnd_Ml2 (y z : I →₀ ℤ) (F G : I → I →₀ ℤ) :
    bnd y (fun i => bnd z (fun j => Ml H (F i) (G j))) = Ml H (bnd y F) (bnd z G) := by
  rw [Ml_bnd_left]
  refine bnd_congr _ _ _ (fun i => ?_)
  rw [Ml_bnd_right]

theorem bnd_e (y : I →₀ ℤ) : bnd y e = y := bnd_basis y

noncomputable def tp (y z : I →₀ ℤ) : I × I →₀ ℤ :=
  bnd y (fun i => bnd z (fun j => Finsupp.single (i, j) (1 : ℤ)))

theorem bnd_tp {W : Type} [AddCommGroup W] (y z : I →₀ ℤ) (G : I × I → W) :
    bnd (tp y z) G = bnd y (fun i => bnd z (fun j => G (i, j))) := by
  simp only [tp, bnd_assoc, bnd_single, one_smul]

theorem antipode_left_vec (y : I →₀ ℤ) :
    bnd (Dl H y) (fun p => Ml H (Sb H p.1) (e p.2)) = El H y • U H := by
  rw [Dl_apply, bnd_assoc, El_apply, ← bnd_smul_const]
  exact bnd_congr _ _ _ (fun c => antipode_left_gen H c)

theorem Dl_U : Dl H (U H) = tp (U H) (U H) := by
  have := (linEq_iff _ _).1 H.comul_unit
  simp only [toF_bindLin, toF_tensorPair] at this
  exact this

theorem El_toF (v : LinComb I) : El H (toF v) = evalCounit H v := by
  induction v with
  | nil => simp [evalCounit]
  | cons p v ih =>
    simp only [evalCounit, List.foldr_cons] at *
    rw [toF_cons, map_add, ih, El_apply, bnd_single]; rfl

theorem El_U : El H (U H) = 1 := by
  rw [U, El_toF]; exact H.counit_unit

theorem Sl_U : Sl H (U H) = U H := by
  have := antipode_left_vec H (U H)
  rw [El_U, one_smul, Dl_U, bnd_tp, bnd_Ml2, ← Sl_apply, bnd_e, Ml_U_right] at this
  exact this

theorem skew_ad (g h x : I →₀ ℤ) (hD : Dl H h = tp h (U H) + tp g h) (hE : El H h = 0) :
    Adl H x h = Ml H h x - Ml H (Ml H (Ml H g x) (Sl H g)) h := by
  have hS : Sl H h = - Ml H (Sl H g) h := by
    have := antipode_left_vec H h
    rw [hE, zero_smul, hD, bnd_add, bnd_tp, bnd_tp, bnd_Ml2, bnd_Ml2, ← Sl_apply, ← Sl_apply,
      bnd_e, bnd_e, Ml_U_right] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [Adl_apply, hD, bnd_add, bnd_tp, bnd_tp]
  dsimp only
  rw [bnd_Ml2, bnd_Ml2, ← Sl_apply, ← Sl_apply, Sl_U, Ml_U_right]
  have hx : ∀ y : I →₀ ℤ, bnd y (fun i => Ml H (e i) x) = Ml H y x := by
    intro y; rw [← Ml_bnd_left, bnd_e]
  rw [hx, hx, hS, map_neg, sub_eq_add_neg]
  simp only [Ml_assoc]

theorem toF_mulComb (v w : LinComb I) : toF (mulComb H v w) = Ml H (toF v) (toF w) := by
  simp only [mulComb, toF_bindLin, Ml_apply]; rfl

theorem toF_hopfAdComb (h x : LinComb I) : toF (hopfAdComb H h x) = Adl H (toF x) (toF h) := by
  simp only [hopfAdComb, toF_bindLin, Adl_apply, Dl_apply, bnd_assoc]
  refine bnd_congr _ _ _ (fun a => ?_)
  have h1 : ∀ b, toF (hopfAd H (a, b)) =
      bnd (dl H a) (fun c => bnd (Sb H c.2) (fun s => bnd (Mb H c.1 b) (fun m => Mb H m s))) := by
    intro b; simp only [hopfAd, toF_bindLin]; rfl
  simp only [h1]
  rw [bnd_comm]
  refine bnd_congr _ _ _ (fun c => ?_)
  conv_rhs => rw [← bnd_e (toF x), Ml_bnd_right, Ml_bnd_left]
  refine bnd_congr _ _ _ (fun b => ?_)
  rw [Ml_e, Ml_apply]
  exact bnd_comm _ _ _

theorem part4 :
    (∀ h k x : LinComb I,
        LinEq (hopfAdComb H h (hopfAdComb H k x)) (hopfAdComb H (mulComb H h k) x)) ∧
      (∀ h k x : LinComb I,
        LinEq
          (hopfAdComb H h (hopfAdComb H k x))
          (bindLin (bindLin h H.comul) (fun p =>
            hopfAdComb H (hopfAdComb H (basis p.1) k) (hopfAdComb H (basis p.2) x)))) ∧
      (∀ g h : LinComb I, IsGroupLike H g → IsSkewPrimitive H g h →
        ∀ k x : LinComb I,
          LinEq (hopfAdComb H h x)
            (subComb (mulComb H h x)
              (mulComb H (mulComb H (mulComb H g x) (bindLin g H.antipode)) h)) ∧
          LinEq (hopfAdComb H h (hopfAdComb H k x))
            (addComb
              (hopfAdComb H (hopfAdComb H h k) x)
              (hopfAdComb H (mulComb H (mulComb H g k) (bindLin g H.antipode))
                (hopfAdComb H h x)))) := by
  refine ⟨fun h k x => ?_, fun h k x => ?_, fun g h _ hh k x => ?_⟩
  · rw [linEq_iff, toF_hopfAdComb, toF_hopfAdComb, toF_hopfAdComb, toF_mulComb]
    exact ad_action H _ _ _
  · rw [linEq_iff, toF_hopfAdComb, toF_hopfAdComb, toF_bindLin, toF_bindLin]
    simp only [toF_hopfAdComb, toF_basis]
    exact ad_jacobi H _ _ _
  · obtain ⟨hD, hE⟩ := hh
    rw [linEq_iff] at hD
    simp only [toF_bindLin, toF_addComb, toF_tensorPair] at hD
    rw [← El_toF] at hE
    have hD' : Dl H (toF h) = tp (toF h) (U H) + tp (toF g) (toF h) := hD
    have hSg : toF (bindLin g H.antipode) = Sl H (toF g) := by rw [toF_bindLin]; rfl
    constructor
    · rw [linEq_iff, toF_hopfAdComb, toF_subComb, toF_mulComb, toF_mulComb, toF_mulComb,
        toF_mulComb, hSg]
      exact skew_ad H _ _ _ hD' hE
    · rw [linEq_iff, toF_hopfAdComb, toF_hopfAdComb, toF_addComb, toF_hopfAdComb, toF_hopfAdComb,
        toF_hopfAdComb, toF_hopfAdComb, toF_mulComb, toF_mulComb, hSg, ad_action, ad_action,
        skew_ad H _ _ _ hD' hE, map_sub]
      abel

end hopf

theorem solution' : type_of% @OMA.S_mo_152982.main := by
  refine ⟨fun I _ A => part1 A, fun I _ A h => part2 A h, fun q h0 h1 => part3 q h0 h1,
    fun I _ H => part4 H⟩

end OMA.X152

theorem OMA.solution : type_of% @OMA.S_mo_152982.main := OMA.X152.solution'
