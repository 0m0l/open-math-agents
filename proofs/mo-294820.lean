import OMAStatements.S_mo_294820
import Mathlib

-- Problem: mo-294820
-- Upstream: https://mathoverflow.net/questions/294820
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_294820
open OMA.S_mo_294820

noncomputable abbrev fld {K : Type} (F : FieldData K) : Field K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  inv := fun a => if F.isZero a = true then F.zero else F.inv a
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_zero := fun a => (F.add_comm a F.zero).trans (F.zero_add a)
  neg_add_cancel := F.add_left_neg
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  one_mul := F.one_mul
  mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    change F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => by
    change F.mul F.zero a = F.zero
    have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
      rw [← F.left_distrib, F.zero_add]
    have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h
    rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    rw [F.mul_comm, h2]
  mul_zero := fun a => by
    change F.mul a F.zero = F.zero
    have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
      rw [← F.left_distrib, F.zero_add]
    have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h
    rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    exact h2
  exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
  mul_inv_cancel := fun a ha => by
    have h : ¬ F.isZero a = true := fun h => ha ((F.isZero_iff a).1 h)
    change F.mul a (if F.isZero a = true then F.zero else F.inv a) = F.one
    rw [if_neg h]
    exact F.mul_inv_cancel a ha
  inv_zero := by
    change (if F.isZero F.zero = true then F.zero else F.inv F.zero) = F.zero
    rw [if_pos ((F.isZero_iff _).2 rfl)]
  nsmul := @nsmulRec K ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec K ⟨F.zero⟩ ⟨F.add⟩)
  nnqsmul := _
  qsmul := _

theorem finSum_eq {K : Type} (F : FieldData K) {n : Nat} (f : Fin n → K) :
    finSum F f = (letI := fld F; ∑ i, f i) := by
  letI := fld F
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change F.add _ _ = _
    rw [ih]
    rfl

theorem p11 {K : Type} (F : FieldData K) {m n : Nat} (A : Mat K m n) (h : m < n) :
    ∃ x : Vec K n, x ≠ vecZero F n ∧ matVec F A x = vecZero F m := by
  letI := fld F
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of A)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨x, hx0, ?_⟩
  have hx' : Matrix.mulVec (Matrix.of A) x = 0 := hx
  funext i
  have := congrFun hx' i
  change finSum F _ = _
  rw [finSum_eq]
  exact this

theorem le_of {K : Type} [Field K] {n m : Nat} (e : (Fin n → K) → (Fin m → K) → K)
    (al : ∀ u1 u2 v, e (u1 + u2) v = e u1 v + e u2 v)
    (sl : ∀ (c : K) u v, e (c • u) v = c * e u v)
    (ar : ∀ u v1 v2, e u (v1 + v2) = e u v1 + e u v2)
    (sr : ∀ (c : K) u v, e u (c • v) = c * e u v)
    (nd : ∀ u, (∀ v, e u v = 0) → u = 0) : n ≤ m := by
  let f : (Fin n → K) →ₗ[K] Module.Dual K (Fin m → K) := LinearMap.mk₂ K e al sl ar sr
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact nd u (fun v => LinearMap.congr_fun hu v)
  have := LinearMap.finrank_le_finrank_of_injective hf
  rw [Subspace.dual_finrank_eq] at this
  simpa using this

theorem p12 {K : Type} {F : FieldData K} {n m : Nat} (P : NondegPairing F n m) : n = m := by
  letI := fld F
  exact le_antisymm
    (le_of P.eval P.add_left P.smul_left P.add_right P.smul_right P.nondeg_left)
    (le_of (fun v u => P.eval u v) (fun a b c => P.add_right c a b)
      (fun c u v => P.smul_right c v u) (fun a b c => P.add_left b c a)
      (fun c u v => P.smul_left c v u) P.nondeg_right)

theorem p13 {K : Type} {F : FieldData K} {n m : Nat} (P : NondegPairing F n m) (e : Vec K m)
    (he : e ≠ vecZero F m) (c : K) : ∃ u : Vec K n, dualTrace P e u = c := by
  letI := fld F
  by_cases h : ∀ u, P.eval u e = F.zero
  · exact absurd (P.nondeg_right e h) he
  · obtain ⟨u, hu⟩ := not_forall.1 h
    refine ⟨vecSmul F (c * (P.eval u e)⁻¹) u, ?_⟩
    change P.eval _ e = c
    rw [P.smul_left]
    exact inv_mul_cancel_right₀ (b := P.eval u e) hu c

theorem p14 {K : Type} {F : FieldData K} {n : Nat} (P : NondegPairing F n 1) (e : Vec K 1)
    (he : e ≠ vecZero F 1) (u : Vec K n) (hu : dualTrace P e u = F.zero) : u = vecZero F n := by
  letI := fld F
  have h0 : e 0 ≠ 0 := by
    intro h
    apply he
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  apply P.nondeg_left
  intro v
  have hv : v = vecSmul F (v 0 * (e 0)⁻¹) e := by
    funext i
    rw [Subsingleton.elim i 0]
    exact (inv_mul_cancel_right₀ h0 (v 0)).symm
  rw [hv, P.smul_right]
  change F.mul _ (dualTrace P e u) = _
  rw [hu]
  exact mul_zero (M₀ := K) _

theorem p22 {K : Type} (F : FieldData K) (r : Nat) :
    superTr F (matId F r) (matId F r) = F.zero := by
  letI := fld F
  exact add_neg_cancel (matTr F (matId F r))

def F2 : FieldData (ZMod 2) where
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a
  isZero := fun a => decide (a = 0)
  zero_ne_one := by decide
  isZero_iff := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

def P2 : NondegPairing F2 1 1 where
  eval := fun u v => u 0 * v 0
  add_left := fun u1 u2 v => add_mul (u1 0) (u2 0) (v 0)
  smul_left := fun c u v => mul_assoc c (u 0) (v 0)
  add_right := fun u v1 v2 => mul_add (u 0) (v1 0) (v2 0)
  smul_right := fun c u v => mul_left_comm (u 0) c (v 0)
  nondeg_left := fun u h => by
    funext i
    rw [Subsingleton.elim i 0]
    exact (mul_one (u 0)).symm.trans (h (fun _ => 1))
  nondeg_right := fun u h => by
    funext i
    rw [Subsingleton.elim i 0]
    exact (one_mul (u 0)).symm.trans (h (fun _ => 1))

theorem e2 : (fun _ => 1 : Vec (ZMod 2) 1) ≠ vecZero F2 1 := fun h =>
  F2.zero_ne_one (congrFun h 0).symm

theorem p32 {K : Type} {F : FieldData K} {d : Nat} (A : FinAlg F d)
    (h1 : ∀ x : Vec K d, x ≠ vecZero F d → ∃ y : Vec K d, A.mul y x = A.one)
    (h2 : ∀ x : Vec K d, ∃ lam : K,
      ¬ ∃ y : Vec K d, A.mul y (vecAdd F x (vecSmul F (F.neg lam) A.one)) = A.one) :
    (∀ x : Vec K d, ∃ lam : K, x = vecSmul F lam A.one) ∧ d = 1 := by
  letI := fld F
  have key : ∀ x : Vec K d, ∃ lam : K, x = vecSmul F lam A.one := by
    intro x
    obtain ⟨l, hl⟩ := h2 x
    refine ⟨l, ?_⟩
    have h := not_not.1 (fun h => hl (h1 _ h))
    funext i
    have hi : x i + (-l) * A.one i = 0 := congrFun h i
    change x i = l * A.one i
    linear_combination hi
  refine ⟨key, ?_⟩
  have hf : Module.finrank K (Fin d → K) = 1 :=
    finrank_eq_one (A.one : Fin d → K) A.one_ne_zero
      (fun w => (key w).imp fun c hc => hc.symm)
  simpa using hf

end OMA.P_mo_294820

open OMA.S_mo_294820 OMA.P_mo_294820

theorem OMA.solution : type_of% @OMA.S_mo_294820.main := by
  refine ⟨⟨fun F _ _ A h => p11 F A h, fun P => p12 P, fun P e he c => p13 P e he c,
    fun P e he => ⟨p14 P e he, p13 P e he⟩⟩, ⟨?_, fun F r => p22 F r,
    ⟨ZMod 2, F2, P2, fun _ => 1, p22 F2, p14 P2 _ e2, p13 P2 _ e2⟩⟩,
    ⟨?_, fun A h1 h2 => p32 A h1 h2⟩, ?_⟩
  · intro R M D MM φ f hf h x
    have h0 : φ.toFun MM.zero = D.zero := by
      rw [← MM.smul_zero_scalar x, φ.map_smul]
      exact D.zero_mul _
    have h3 := φ.map_smul f x
    rw [h x, h0] at h3
    exact (D.no_zero_div _ _ h3.symm).resolve_left hf
  · intro vF vQ h1 h2 h
    have h3 : vF.degH + vQ.degH = 1 := congrArg MukaiVec.degH h
    have := h1.2
    have := h2.2
    omega
  · intro K F H2 D hH hd
    obtain ⟨d0, d1, d2, serre, idE, hid, ob, hob, hrr, dimM, hle, hge⟩ := D
    dsimp only at *
    subst hd
    have hd2 : d2 = 1 := p12 serre
    have hker := p14 serre idE hid
    have hdim : (d1 : Int) = H2 + 2 := by
      simp only [mukaiPairing] at hrr
      rw [hd2] at hrr
      omega
    have hM : dimM = d1 := le_antisymm hle (hge hker)
    refine ⟨hd2, hker, p13 serre idE hid, hker ob hob, hdim, hM, ?_⟩
    intro g hg
    rw [hM, hdim, hg]
    ring
