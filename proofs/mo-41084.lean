import OMAStatements.S_mo_41084
import Mathlib

open OMA.S_mo_41084

namespace OMA.P_mo_41084

theorem noEquiv {R A : Type} [CommRing R] [IsDomain R] [CommRing A]
    (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) :
    IsEmpty (R ≃+* A) := by
  constructor
  intro e
  have h : e.symm a * e.symm b = 0 := by
    rw [← map_mul, hab, map_zero]
  rcases mul_eq_zero.mp h with h | h
  · exact ha (e.symm.injective (h.trans (map_zero e.symm).symm))
  · exact hb (e.symm.injective (h.trans (map_zero e.symm).symm))

end OMA.P_mo_41084

open OMA.P_mo_41084

theorem OMA.solution : type_of% @OMA.S_mo_41084.main := by
  constructor
  · intro R _ _ r S _ _ hr
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have hji : j ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp [i, j] at this
    let a : ∀ l, S l := fun l => if l = i then 1 else 0
    let b : ∀ l, S l := fun l => if l = i then 0 else 1
    apply noEquiv a b
    · intro h
      have hi := congrFun h i
      exact (one_ne_zero : (1 : S i) ≠ 0) (by simpa [a] using hi)
    · intro h
      have hj := congrFun h j
      exact (one_ne_zero : (1 : S j) ≠ 0) (by simpa [b, hji] using hj)
    · funext l
      change a l * b l = 0
      by_cases h : l = i <;> simp [a, b, h]
  · intro k _ htwo
    let x : Polynomial k := Polynomial.X ^ 2 - 1
    let g : Fin 2 → Polynomial k := fun i =>
      if i = 0 then x else Polynomial.X * x
    let f := MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k) g
    let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {nodalPoly k}
    have hf : ∀ p : MvPolynomial (Fin 2) k, p ∈ I → f p = 0 := by
      intro p hp
      apply (RingHom.mem_ker (f := f)).mp
      refine (Ideal.span_le.mpr ?_ : I ≤ RingHom.ker f) hp
      intro y hy
      have hy' : y = nodalPoly k := Set.mem_singleton_iff.mp hy
      subst y
      change nodalPoly k ∈ RingHom.ker f
      rw [RingHom.mem_ker]
      simp [nodalPoly, f, g, x]
      ring
    let φ : NodalRing k →+* Polynomial k := Ideal.Quotient.lift I f hf
    let ep := Polynomial.evalRingHom (1 : k)
    let en := Polynomial.evalRingHom (-1 : k)
    let qp := RingHom.ker ep
    let qn := RingHom.ker en
    have hp : qp.IsPrime := RingHom.ker_isPrime ep
    have hn : qn.IsPrime := RingHom.ker_isPrime en
    refine ⟨φ, qp, qn, hp, hn, ?_, ?_, ?_⟩
    · intro h
      have hm : Polynomial.X - 1 ∈ qp := by simp [qp, ep]
      rw [h] at hm
      have he : (-1 : k) - 1 = 0 := by simpa [qn, en] using hm
      apply htwo
      calc
        (2 : k) = -((-1 : k) - 1) := by ring
        _ = 0 := by rw [he, neg_zero]
    · have h : ep.comp f = en.comp f := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [f, ep, en]
        · intro i
          by_cases hi : i = 0 <;> simp [f, g, x, ep, en, hi]
      have he : ep.comp φ = en.comp φ := by
        apply RingHom.ext
        intro z
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
        simpa [φ] using RingHom.congr_fun h p
      change (RingHom.ker ep).comap φ = (RingHom.ker en).comap φ
      rw [RingHom.comap_ker, RingHom.comap_ker, he]
    · apply noEquiv (1, 0) (0, 1)
      · intro h
        exact one_ne_zero (congrArg Prod.fst h)
      · intro h
        exact one_ne_zero (congrArg Prod.snd h)
      · simp
