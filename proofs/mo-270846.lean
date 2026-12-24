import OMAStatements.S_mo_270846
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

open OMA.S_mo_270846

namespace OMA.P_mo_270846

def consAddEquiv (n : ℕ) : ℤ × (Fin n → ℤ) ≃+ (Fin (n + 1) → ℤ) where
  toEquiv := Fin.consEquiv (fun _ => ℤ)
  map_add' := by
    rintro ⟨a, x⟩ ⟨b, y⟩
    change Fin.cons (α := fun _ => ℤ) (a + b) (x + y) =
      Fin.cons (α := fun _ => ℤ) a x + Fin.cons (α := fun _ => ℤ) b y
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

end OMA.P_mo_270846

open OMA.P_mo_270846

theorem OMA.solution : type_of% @OMA.S_mo_270846.main := by
  intro g hg H0 H1 H2 H3 K0 K1 _ _ _ _ _ _ i1 d1 i2 p2 hi1 hd1 hmul hi2 hp2 hp
  rintro ⟨e0⟩ ⟨e3⟩ ⟨ek0⟩ ⟨ek1⟩
  classical
  let n := 2 * g - 2
  have hn : (n : ℤ) = -((2 : ℤ) - 2 * (g : ℤ)) := by
    have hle : 2 ≤ 2 * g := by omega
    change ((2 * g - 2 : ℕ) : ℤ) = _
    rw [Nat.cast_sub hle]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hc : (2 : ℤ) - 2 * (g : ℤ) ≠ 0 := by omega
  have e1 : H1 ≃+ (Fin (2 * g) → ℤ) :=
    (AddEquiv.ofBijective i1 ⟨hi1, fun x => (hd1 x).mp <|
      (mul_eq_zero.mp ((hmul (d1 x)).mpr ⟨x, rfl⟩)).resolve_left hc⟩).symm
  have hcast (m : ℤ) : i2 m = 0 ↔ (m : ZMod n) = 0 := by
    rw [hi2, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by rw [hn]; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by rw [hn]; ring⟩
  let f : {f : ℤ →+ H2 // f n = 0} :=
    ⟨i2, (hcast n).mpr (ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mpr (dvd_refl _))⟩
  let j : ZMod n →+ H2 := ZMod.lift n f
  have hj (m : ℤ) : j (m : ZMod n) = i2 m := ZMod.lift_coe n f m
  have hinj : Function.Injective j := (ZMod.lift_injective (n := n) (f := f)).mpr fun m hm => (hcast m).mp hm
  have hpj (z : ZMod n) : p2 (j z) = 0 := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    exact (hp2 _).mpr ⟨m, (hj m).symm⟩
  let b := Pi.basisFun ℤ (Fin (2 * g))
  choose v hv using fun k => hp (b k)
  let sL : (Fin (2 * g) → ℤ) →ₗ[ℤ] H2 := b.constr ℤ v
  let s : (Fin (2 * g) → ℤ) →+ H2 := sL.toAddMonoidHom
  have hlin : p2.toIntLinearMap.comp sL = LinearMap.id := by
    apply b.ext
    intro k
    change p2 (sL (b k)) = b k
    rw [show sL (b k) = v k from b.constr_basis ℤ v k]
    exact hv k
  have hs (x : Fin (2 * g) → ℤ) : p2 (s x) = x :=
    DFunLike.congr_fun hlin x
  let t := s.coprod j
  have ht (x : Fin (2 * g) → ℤ) (z : ZMod n) : t (x, z) = s x + j z := rfl
  have e2 : H2 ≃+ (Fin (2 * g) → ℤ) × ZMod n := by
    refine (AddEquiv.ofBijective t ⟨?_, ?_⟩).symm
    · apply (injective_iff_map_eq_zero t).mpr
      rintro ⟨x, z⟩ hz
      rw [ht] at hz
      have hx : x = 0 := by
        simpa only [map_add, hs, hpj, add_zero, map_zero] using congrArg p2 hz
      subst x
      have hjz : j z = 0 := by simpa only [map_zero, zero_add] using hz
      exact Prod.ext rfl (hinj (hjz.trans j.map_zero.symm))
    · intro x
      obtain ⟨m, hm⟩ := (hp2 (x - s (p2 x))).mp (by rw [map_sub, hs, sub_self])
      refine ⟨(p2 x, (m : ZMod n)), ?_⟩
      rw [ht, hj, hm, add_sub_cancel]
  let e := consAddEquiv (2 * g)
  refine ⟨⟨e1⟩, ⟨e2⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact ek0.trans ((e0.prodCongr e2).trans
      (AddEquiv.prodAssoc.symm.trans (e.prodCongr (AddEquiv.refl _))))
  · exact ek1.trans ((e1.prodCongr e3).trans (AddEquiv.prodComm.trans e))
