import OMAStatements.S_mo_33793
import Mathlib
open OMA.S_mo_33793
 theorem OMA.solution : type_of% @OMA.S_mo_33793.main := by
  intro V R A _ _ _ _ _ _ _ π _ q hπ x y u v hR hA o ho hx hy s hs
  rintro ⟨g,hg⟩
  classical
  let d := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let t := (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).comp q
  letI : Algebra V (ZMod 4) := t.toAlgebra
  letI : Algebra V (ZMod 2) := (d.comp t).toAlgebra
  have ht : t π = 2 := by simp [t,hπ]; rfl
  have hot : o.comp (algebraMap V R) = d.comp t := by
    rw [ho]
    ext z
    change ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (q z) = d ((ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) (q z))
    generalize q z = k
    exact (by decide : ∀ k : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) k = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) k)) k
  let O : R →ₐ[V] ZMod 2 := ⟨o, DFunLike.congr_fun hot⟩
  let D : ZMod 4 →ₐ[V] ZMod 2 := ⟨d, fun _ => rfl⟩
  let a : Fin 3 → ZMod 4 := ![0,0,2]
  let b : Fin 3 → ZMod 4 := ![0,2,0]
  have hab : ∀ i, a i * b i = algebraMap V (ZMod 4) (π^2) := by
    change ∀ i, _ = t (π^2)
    rw [map_pow, ht]
    decide
  choose F hF using fun i => (hR.2 _ (a i) (b i) (hab i)).exists
  have hz : algebraMap V (ZMod 2) (π^2) = 0 := by
    rw [map_pow]
    change (d (t π)) ^ 2 = 0
    rw [ht]
    decide
  have red (i) : D.comp (F i) = O := (hR.2 _ 0 0 (by rw [hz,zero_mul])).unique
    (by simp only [AlgHom.comp_apply, (hF i).1, (hF i).2]; exact (by decide : ∀ k : Fin 3, d (a k) = 0 ∧ d (b k) = 0) i)
    ⟨hx,hy⟩
  have unit (i) : IsUnit (F i s) := by
    apply (by decide : ∀ z : ZMod 4, d z ≠ 0 → IsUnit z)
    change D.comp (F i) s ≠ 0
    rw [red]
    exact hs
  let L := Localization.Away s
  let H (i : Fin 3) : L →+* ZMod 4 := IsLocalization.Away.lift s (unit i)
  have Hf (i : Fin 3) (z : R) : H i (algebraMap R L z) = F i z := IsLocalization.Away.lift_eq _ _ _
  have HH (i j : Fin 3) : d.comp (H i) = d.comp (H j) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext z
    change d (H i (algebraMap R L z)) = d (H j (algebraMap R L z))
    rw [Hf,Hf]
    exact DFunLike.congr_fun ((red i).trans (red j).symm) z
  let G (i : Fin 3) : A →ₐ[V] ZMod 4 := ⟨(H i).comp g.toRingHom, by
    intro z
    change H i (g (algebraMap V A z)) = _
    rw [g.commutes, IsScalarTower.algebraMap_apply V R L, Hf, (F i).commutes]⟩
  have prodG (i) : G i u * G i v = 2 := by
    rw [← map_mul, hA.1, (G i).commutes]
    exact ht
  have coll : ∃ i j, i ≠ j ∧ G i u = G j u ∧ G i v = G j v := by
    have h := (by decide : ∀ p q r : ZMod 4 × ZMod 4, p.1*p.2=2 → q.1*q.2=2 → r.1*r.2=2 → d p.1=d q.1 → d p.1=d r.1 → p=q ∨ p=r ∨ q=r) (G 0 u,G 0 v) (G 1 u,G 1 v) (G 2 u,G 2 v) (prodG 0) (prodG 1) (prodG 2) (DFunLike.congr_fun (HH 0 1) (g u)) (DFunLike.congr_fun (HH 0 2) (g u))
    rcases h with h|h|h
    · exact ⟨0,1,by decide,Prod.mk.inj h⟩
    · exact ⟨0,2,by decide,Prod.mk.inj h⟩
    · exact ⟨1,2,by decide,Prod.mk.inj h⟩
  obtain ⟨i,j,hn,hu,hv⟩ := coll
  have eqG : G i = G j := (hA.2 _ _ _ (by rw [← map_mul,hA.1,(G j).commutes])).unique ⟨hu,hv⟩ ⟨rfl,rfl⟩
  letI : Algebra A L := g.toRingHom.toAlgebra
  letI : Algebra A (ZMod 4) := (G i).toRingHom.toAlgebra
  letI : Algebra.Etale A L := hg
  let I' : L →ₐ[A] ZMod 4 := ⟨H i, by intro z; rfl⟩
  let J' : L →ₐ[A] ZMod 4 := ⟨H j, by intro z; exact DFunLike.congr_fun eqG.symm z⟩
  have nil : IsNilpotent (RingHom.ker d) := by
    refine ⟨2, le_antisymm ?_ bot_le⟩
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    exact (by decide : ∀ a b : ZMod 4, d a = 0 → d b = 0 → a*b = 0) a b ha hb
  have ij : I' = J' := Algebra.FormallyUnramified.ext' d nil I' J' (by
    intro z
    exact DFunLike.congr_fun (HH i j) z)
  have exy (z : R) : F i z = F j z := by
    grind
  have ea : a i = a j := (hF i).1.symm.trans ((exy x).trans (hF j).1)
  have eb : b i = b j := (hF i).2.symm.trans ((exy y).trans (hF j).2)
  exact hn ((by decide : ∀ i j : Fin 3, a i = a j → b i = b j → i = j) i j ea eb)
