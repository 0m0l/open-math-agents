import OMAStatements.S_mo_255536
import Mathlib
open Matrix Equiv
private noncomputable def pm (n : ℕ) : Perm (Fin n) →* unitaryGroup (Fin n) ℂ :=
  (Matrix.permMatrixHom (R := ℂ)).codRestrict _ fun p => by
    rw [Matrix.mem_unitaryGroup_iff]
    change (p⁻¹).permMatrix ℂ * ((p⁻¹).permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
private lemma pm_inj (n : ℕ) : Function.Injective (pm n) := by
  intro p q h
  have he : (p⁻¹).permMatrix ℂ = (q⁻¹).permMatrix ℂ := congrArg Subtype.val h
  suffices p⁻¹ = q⁻¹ by simpa using congrArg Inv.inv this
  ext i
  by_contra hn
  have hi := congrFun (congrFun he i) (p⁻¹ i)
  have hi' : (if p⁻¹ i = p⁻¹ i then (1 : ℂ) else 0) =
      (if q⁻¹ i = p⁻¹ i then (1 : ℂ) else 0) := by
    simpa [Perm.permMatrix] using hi
  simp at hi'
  exact hn (congrArg Fin.val hi'.symm)
theorem OMA.solution : type_of% @OMA.S_mo_255536.main := by
  intro n m hm h k hk hn
  classical
  let X := (ZMod k) ⊕ Fin (n-k)
  haveI : NeZero k := ⟨by omega⟩
  let e : X ≃ Fin n := Fintype.equivFinOfCardEq (by simp [X]; omega)
  let a : Perm X := Equiv.sumCongr (Equiv.addRight (1 : ZMod k)) (Equiv.refl _)
  let z : X := Sum.inl 0
  let w : X := Sum.inr ⟨0, by omega⟩
  let s := Equiv.swap z w
  let b := s * a * s⁻¹
  let f := (pm n).comp e.permCongrHom.toMonoidHom
  have hf : Function.Injective f := (pm_inj n).comp e.permCongrHom.injective
  have hc := (h f.range (Finite.of_surjective _ f.rangeRestrict_surjective) (f.rangeRestrict a) (f.rangeRestrict b)).eq
  have hab : a^m * b^m = b^m * a^m := by
    apply hf
    simp only [map_mul, map_pow]
    exact congrArg (fun x : f.range => x.val) hc
  have ha (j : ℕ) (x : ZMod k) : (a^j) (Sum.inl x) = Sum.inl (x+j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; change Sum.inl (x + ↑j + 1) = _; simp [add_assoc]
  have hw (j : ℕ) : (a^j) w = w := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; rfl
  by_contra hd
  have hz : (m : ZMod k) ≠ 0 := fun hh => hd ((ZMod.natCast_eq_zero_iff ..).mp hh)
  let t : X := Sum.inl (m : ZMod k)
  have ht : s t = t := Equiv.swap_apply_of_ne_of_ne
    (by
      intro heq
      apply hz
      exact Sum.inl.inj heq)
    (by simp [t,w])
  have hb : (b^m) w = t := by
    dsimp only [b]; rw [conj_pow]; simp only [Perm.mul_apply]; change s ((a^m) ((Equiv.swap z w)⁻¹ w)) = t
    simpa [Equiv.swap_inv, w,z,ha,t,s] using ht
  have he := congrArg (fun p : Perm X => p w) hab
  simp only [Perm.mul_apply, hw, hb] at he
  change (a^m) (Sum.inl (m : ZMod k)) = Sum.inl _ at he
  rw [ha] at he
  exact hz (by simpa using Sum.inl.inj he)
