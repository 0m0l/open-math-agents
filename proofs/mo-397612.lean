import OMAStatements.S_mo_397612
import Mathlib

-- Problem: mo-397612
-- Upstream: https://mathoverflow.net/questions/397612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_397612
open OMA.S_mo_397612
variable {k : Type} [Field k]

lemma coord {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (F : V ⊗[k] W ≃ₗ[k] k) :
    ∃ w : W, ∃ f : V ≃ₗ[k] k, ∀ x, f x = F (x ⊗ₜ[k] w) := by
  obtain ⟨v,w,h⟩ : ∃ v w, F (v ⊗ₜ[k] w) ≠ 0 := by
    by_contra! h
    have hz (t : V ⊗[k] W) : F t = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact h x y
      | add x y a b => simp [a,b]
    simpa using hz (F.symm 1)
  let g := F.toLinearMap.comp (TensorProduct.mk k V W v)
  let L := TensorProduct.lift (LinearMap.lsmul k V |>.comp g |>.flip)
  let f := F.toLinearMap.comp ((TensorProduct.mk k V W).flip w)
  have he (x : V) : f x = F (x ⊗ₜ[k] w) := rfl
  refine ⟨w, LinearEquiv.ofBijective f ⟨?_,?_⟩, he⟩
  · intro x y e
    have a := congrArg L (F.injective (show F (x ⊗ₜ[k] w) = F (y ⊗ₜ[k] w) from e))
    change F (v ⊗ₜ[k] w) • x = F (v ⊗ₜ[k] w) • y at a
    simpa [inv_smul_smul₀ h] using congrArg (fun z => (F (v ⊗ₜ[k] w))⁻¹ • z) a
  · intro a
    exact ⟨(a / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (show f v ≠ 0 from h)]⟩

lemma span1 {V : Type} [AddCommGroup V] [Module k V] (f : V ≃ₗ[k] k)
    {v : V} (hv : v ≠ 0) (x : V) : ∃ a : k, x = a • v := by
  refine ⟨f x / f v, f.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (by simpa using hv)]

lemma commute {V : Type} [AddCommGroup V] [Module k V] (f : V ≃ₗ[k] k)
    (a b : V ≃ₗ[k] V) (x : V) : a (b x) = b (a x) := by
  by_cases h : x = 0
  · simp [h]
  obtain ⟨r,hr⟩ := span1 f h (a x)
  obtain ⟨s,hs⟩ := span1 f h (b x)
  rw [hs, map_smul, hr, map_smul, hs, smul_comm]

variable {O : ℕ → Type} [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
  {A : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n} {u : O 1}
  {C : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n)}

lemma trivAct (op : IsSymmetricOperad O A u C) (f : ∀ n, O n ≃ₗ[k] k)
    (nz : ∀ m n i x y, x ≠ 0 → y ≠ 0 → C m n i x y ≠ 0) :
    ∀ n σ, A n σ = LinearEquiv.refl k (O n) := by
  obtain ⟨one,mul,_,_,_,ins,blk⟩ := op
  have swaps (n) {a b c d : Fin n} (h : a ≠ b) (g : c ≠ d) (x : O n) :
      A n (Equiv.swap a b) x = A n (Equiv.swap c d) x := by
    obtain ⟨s,hs⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap h g)
    rw [← hs, mul, mul, commute (f n) (A n s), ← mul n s s⁻¹, mul_inv_cancel, one]
    rfl
  have even (x : O 4) : A 4 (swapBlock 2 2) x = x := by
    have e : swapBlock 2 2 = Equiv.swap 0 2 * Equiv.swap 1 3 := by
      ext i
      fin_cases i <;> rfl
    rw [e, mul, swaps 4 (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide),
      ← mul, Equiv.swap_mul_self, one]
    rfl
  let v := (f 2).symm 1
  have hv : v ≠ 0 := by simp [v]
  have two (x : O 2) : A 2 (Equiv.swap 0 1) x = x := by
    have h := blk 2 2 x v v
    rw [even] at h
    change C 2 2 ⟨2,by decide⟩ (C 1 2 0 (A 2 (Equiv.swap 0 1) x) v) v =
      C 2 2 ⟨2,by decide⟩ (C 1 2 0 x v) v at h
    by_contra hn
    apply nz 2 2 ⟨2,by decide⟩ _ v (nz 1 2 0 _ v (sub_ne_zero.mpr hn) hv) hv
    simp only [map_sub, LinearMap.sub_apply, h, sub_self]
  intro n σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact one n
  | swap_mul σ a b hab ih =>
    have hn : 2 ≤ n := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    let l : Fin (m+2) := ⟨0,by omega⟩
    let r : Fin (m+2) := ⟨1,by omega⟩
    have lr : l ≠ r := by simp [l,r]
    have eq : insertPerm m 2 0 (Equiv.swap 0 1) = Equiv.swap l r := by
      ext j
      by_cases jl : j = l
      · subst j
        rw [Equiv.swap_apply_left]
        rfl
      by_cases jr : j = r
      · subst j
        rw [Equiv.swap_apply_right]
        rfl
      rw [Equiv.swap_apply_of_ne_of_ne jl jr]
      have h0 : j.val ≠ 0 := fun e => jl (Fin.ext e)
      have h1 : j.val ≠ 1 := fun e => jr (Fin.ext e)
      simp [insertPerm, show ¬ j.val ≤ 1 by omega]
    let w := (f (m+1)).symm 1
    have hw : w ≠ 0 := by simp [w]
    have t := ins m 2 0 (Equiv.swap 0 1) w v
    rw [two, eq] at t
    ext x
    rw [mul, ih, swaps _ hab lr]
    obtain ⟨s,hs⟩ := span1 (f _) (nz m 2 0 w v hw hv) x
    simp [hs,t]

omit [∀ n, AddCommGroup (O n)] in
lemma transport (e : ∀ n, O n) {a b} (h : a = b) : castArity h (e a) = e b := by
  subst b
  rfl

omit [∀ n, AddCommGroup (O n)] in
lemma castInj {a b} (h : a = b) : Function.Injective (castArity (O := O) h) := by
  subst b
  exact fun _ _ he => he

lemma basisOps (op : IsSymmetricOperad O A u C) (tr : ∀ n σ, A n σ = LinearEquiv.refl k (O n))
    (f : ∀ n, O n ≃ₗ[k] k) (hu : u ≠ 0)
    (nz : ∀ m n i x y, x ≠ 0 → y ≠ 0 → C m n i x y ≠ 0) :
    ∃ e : ∀ n, O n, e 1 = u ∧ (∀ n, e n ≠ 0) ∧
      ∀ m n i, C m n i (e (m+1)) (e n) = e (m+n) := by
  obtain ⟨_,_,lu,ru,assoc,_,blk⟩ := op
  let B := (f 2).symm 1
  let D := (f 0).symm 1
  have hb : B ≠ 0 := by simp [B]
  have hd : D ≠ 0 := by simp [D]
  obtain ⟨s,hs⟩ := span1 (f 1) (nz 1 0 0 B D hb hd) u
  let e : ∀ n, O n := Nat.rec (motive := O) (s • D)
    (fun n y => castArity (Nat.add_comm 1 n) (C 1 n 0 B y))
  have eu : e 1 = u := by
    change C 1 0 0 B (s • D) = u
    rw [map_smul, ← hs]
  have left (n) : C 1 n 0 B (e n) = e (1+n) := by
    have t : castArity (Nat.add_comm 1 n) (C 1 n 0 B (e n)) = e (n+1) := rfl
    rw [← transport e (Nat.add_comm 1 n)] at t
    exact castInj _ t
  have allB (n) (i : Fin 2) : C 1 n i B (e n) = e (1+n) := by
    fin_cases i
    · exact left n
    have t := blk n 1 B (e n) u
    rw [tr, tr] at t
    simp only [LinearEquiv.refl_apply, binaryComp, ru, left, transport] at t
    change e (n+1) = castArity (Nat.add_comm 1 n) (C 1 n 1 B (e n)) at t
    rw [← transport e (Nat.add_comm 1 n)] at t
    exact castInj _ t.symm
  refine ⟨e,eu,?_,?_⟩
  · intro n
    induction n with
    | zero =>
      intro z
      apply hu
      rw [← eu, ← left 0, z, map_zero]
    | succ n ih =>
      rw [Nat.add_comm n 1, ← left]
      exact nz _ _ _ _ _ hb ih
  · intro m
    induction m with
    | zero =>
      intro n i
      rw [show i = 0 by omega, show e (0+1) = u from eu, lu, transport]
    | succ m ih =>
      rw [Nat.add_comm m 1]
      intro n i
      obtain ⟨a,j,h⟩ : ∃ (a : Fin 2) (j : Fin (m+1)), i.val = a.val + j.val := by
        by_cases hi : i.val = 0
        · exact ⟨0,0,by simp [hi]⟩
        exact ⟨1,⟨i.val-1, by omega⟩,by simp; omega⟩
      have t := assoc 1 m n a j B (e (m+1)) (e n)
      rw [allB, ih, allB, transport] at t
      have hi : i = ⟨a.val+j.val, by omega⟩ := Fin.ext h
      rw [hi]
      exact t

lemma normalize {V : Type} [AddCommGroup V] [Module k V] (f : V ≃ₗ[k] k)
    (v : V) (hv : v ≠ 0) : ∃ g : V ≃ₗ[k] k, g v = 1 := by
  let L : k →ₗ[k] V := LinearMap.toSpanSingleton k V v
  have bi : Function.Bijective L := by
    constructor
    · intro a b h
      change a • v = b • v at h
      exact mul_right_cancel₀ (show f v ≠ 0 by simpa using hv)
        (by simpa using congrArg f h)
    · intro x
      obtain ⟨a,ha⟩ := span1 f hv x
      exact ⟨a,ha.symm⟩
  refine ⟨(LinearEquiv.ofBijective L bi).symm, ?_⟩
  apply (LinearEquiv.ofBijective L bi).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (one_smul k v).symm

end OMA.Aux_mo_397612

open OMA.S_mo_397612 OMA.Aux_mo_397612

theorem OMA.solution : type_of% @OMA.S_mo_397612.main := by
  refine ⟨?_,?_,?_⟩
  · intro k _ O _ _ A u C op inv
    obtain ⟨P,_,_,_,v,E,F,unit,_,comp⟩ := inv
    choose w f hf using fun n => coord (F n)
    have hu : u ≠ 0 := by
      intro h
      simp [h] at unit
    have nz : ∀ m n i x y, x ≠ 0 → y ≠ 0 → C m n i x y ≠ 0 := by
      intro m n i x y hx hy he
      have t := comp m n i x y (w (m+1)) (w n)
      rw [← hf, ← hf, he, TensorProduct.zero_tmul, map_zero] at t
      exact (mul_ne_zero (show f (m+1) x ≠ 0 by simpa using hx)
        (show f n y ≠ 0 by simpa using hy)) t.symm
    have tr := trivAct op f nz
    obtain ⟨e,eu,en,ec⟩ := basisOps op tr f hu nz
    choose g hg using fun n => normalize (f n) (e n) (en n)
    refine ⟨tr,g,eu ▸ hg 1,?_,?_⟩
    · intro n σ x
      rw [tr]
      rfl
    · intro m n i x y
      obtain ⟨a,rfl⟩ := span1 (f _) (en _) x
      obtain ⟨b,rfl⟩ := span1 (f _) (en _) y
      simp [LinearMap.smul_apply, ec, hg, mul_comm]
  · intro k _ d t n σ τ
    have sq : ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [suspDeg, mul_add]
    · simp [suspDeg]
    · simp [suspSign]
    · by_cases h : Even d <;> simp [suspSign,h]
    · by_cases h : Even d <;> by_cases g : Even t <;>
        simp [suspSign,Int.even_add,h,g,sq]
    · by_cases h : Even d <;> simp [suspSign,h,sq]
  · intro X f g e d hf hg law
    have he : e = d := by
      simpa only [(hg _).1, (hg _).2, (hf _).1, (hf _).2] using law d e e d
    subst d
    have eq : f = g := by
      funext a b
      simpa only [(hg _).1, (hg _).2, (hf _).1, (hf _).2] using law a e e b
    subst g
    refine ⟨rfl,rfl,?_,?_⟩
    · intro a b
      simpa only [(hf _).1, (hf _).2] using law e a b e
    · intro a b c
      simpa only [(hf _).1, (hf _).2] using law a b e c
