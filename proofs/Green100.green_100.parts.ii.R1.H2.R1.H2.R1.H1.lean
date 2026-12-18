import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1
import Mathlib

open scoped commutatorElement

private noncomputable def tr {X : Type*} (v : X → ZMod 2) : Equiv.Perm (X → ZMod 2) := Equiv.addLeft v

private noncomputable def sh {X Q : Type*} [Group Q] [MulAction Q X] : Q →* Equiv.Perm (X → ZMod 2) where
  toFun g := ⟨fun p i => p (g⁻¹ • i), fun p i => p (g • i), fun _ => by ext; simp, fun _ => by ext; simp⟩
  map_one' := by ext p i; change p ((1 : Q)⁻¹ • i) = p i; simp
  map_mul' g h := by ext p i; change p ((g * h)⁻¹ • i) = p (h⁻¹ • (g⁻¹ • i)); simp [mul_smul]

private noncomputable def dl {X : Type*} (x : X) : X → ZMod 2 := by classical exact fun i => if i = x then 1 else 0

private lemma sh_dl {X Q : Type*} [Group Q] [MulAction Q X] (g : Q) (x : X) :
    sh g * tr (dl x) * (sh g)⁻¹ = tr (dl (g • x)) := by
  classical
  ext p i; change dl x (g⁻¹ • i) + p (g • g⁻¹ • i) = dl (g • x) i + p i; simp [dl, inv_smul_eq_iff]

private noncomputable def tog {X : Type*} (r : (X → ZMod 2) → ZMod 2) : Equiv.Perm ((X → ZMod 2) × ZMod 2) where
  toFun z := (z.1, z.2 + r z.1)
  invFun z := (z.1, z.2 + r z.1)
  left_inv z := by simp [add_assoc, ZModModule.add_self]
  right_inv z := by simp [add_assoc, ZModModule.add_self]

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro Q _ X _ x h t hh ht
  let on1 : Equiv.Perm (X → ZMod 2) →* Equiv.Perm ((X → ZMod 2) × ZMod 2) :=
    { toFun := fun f => f.prodCongr (Equiv.refl _), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let c : Q →* Equiv.Perm (X → ZMod 2) := (MulAut.conj (tr (dl x))).toMonoidHom.comp (sh (X := X) (Q := Q))
  let a := on1.comp (sh (X := X) (Q := Q))
  let b := on1.comp c
  let j := tog (X := X) fun _ => 1
  let z := tog (X := X) fun c => c (t • x)
  have tri (v : X → ZMod 2) : (tr v)⁻¹ = tr v := by
    ext p i; change -v i + p i = v i + p i; rw [ZModModule.neg_eq_self]
  have trm (v q : X → ZMod 2) : tr v * tr q = tr (v + q) := by
    ext p i; change v i + (q i + p i) = (v i + q i) + p i; abel
  refine ⟨Equiv.Perm ((X → ZMod 2) × ZMod 2), inferInstance, a, b, j, z, fun q hq => ?_, ?_, ?_,
    fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · apply congrArg on1
    have h1 := sh_dl q x; rw [hq] at h1
    change sh q = tr (dl x) * sh q * (tr (dl x))⁻¹
    rw [eq_comm, mul_inv_eq_iff_eq_mul]; exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  · intro hj
    have hv := congrArg (fun g : Equiv.Perm ((X → ZMod 2) × ZMod 2) => (g (0, 0)).2) hj
    change (0 : ZMod 2) + 1 = 0 at hv; norm_num at hv
  · rw [pow_two]; apply Equiv.ext; intro p; change (p.1, p.2 + 1 + 1) = p; simp [add_assoc, ZModModule.add_self]
  · apply Equiv.ext; intro p; change (p.1, p.2 + p.1 (t • x) + 1) = (p.1, p.2 + 1 + p.1 (t • x)); congr 1; abel
  · let v : X → ZMod 2 := dl (h • t • x) + dl (t • x)
    have hv : v (t • x) = 1 := by classical simp [v, dl, Ne.symm ht]
    have hcomm : sh h * (c t * (sh t)⁻¹) * (sh h)⁻¹ * (c t * (sh t)⁻¹)⁻¹ = tr v := by
      have ha : c t * (sh t)⁻¹ = tr (dl x) * tr (dl (t • x)) := by
        change tr (dl x) * sh t * (tr (dl x))⁻¹ * (sh t)⁻¹ = _
        rw [tri, ← sh_dl t x]; group
      rw [ha, mul_inv_rev, tri, tri,
        show sh h * (tr (dl x) * tr (dl (t • x))) * (sh h)⁻¹ = tr (dl x) * tr (dl (h • t • x)) by
          rw [show sh h * (tr (dl x) * tr (dl (t • x))) * (sh h)⁻¹ =
            (sh h * tr (dl x) * (sh h)⁻¹) * (sh h * tr (dl (t • x)) * (sh h)⁻¹) by group,
            sh_dl, sh_dl, hh]]
      simp only [trm]; congr 1; ext i; simp only [v, Pi.add_apply]
      calc _ = (dl (h • t • x) i + dl (t • x) i) + (dl x i + dl x i) := by abel
        _ = _ := by rw [ZModModule.add_self, add_zero]
    have hw : ⁅a h, b t * (a t)⁻¹⁆ = on1 (tr v) := by
      have hc := congrArg on1 hcomm; simp only [map_mul, map_inv] at hc; exact hc
    dsimp only; rw [hw]; apply Equiv.ext; intro p
    change (v + p.1, p.2 + p.1 (t • x) + (v (t • x) + p.1 (t • x))) = (v + p.1, p.2 + 1)
    rw [hv]; congr 1
    calc _ = (p.2 + 1) + (p.1 (t • x) + p.1 (t • x)) := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero]
