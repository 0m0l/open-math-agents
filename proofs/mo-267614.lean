import OMAStatements.S_mo_267614
import Mathlib
open OMA.S_mo_267614
open scoped TensorProduct
private theorem fixedGeom {k : Type} [Field k] {d : ℕ} {G : Subgroup (MatrixGroup k d)} [IsDomain (regular G)] {B : Subgroup G} (hB : parabolic B) {A : Type} [CommRing A] [Algebra k A] (ρ : G →* (A ≃ₐ[k] A)) (hreg : ∀ (a : A) (l : A →ₗ[k] k), (fun g => l (ρ g a)) ∈ regular G) (a : A) (ha : ∀ b : B, ρ b.val a = a) (g : G) : ρ g a = a := by
  apply Module.eval_apply_injective (K := k)
  ext l
  change l (ρ g a) = l a
  let f : regular G := ⟨fun t => l (ρ t a) - l a, (regular G).sub_mem (hreg a l) ((regular G).algebraMap_mem (l a))⟩
  have hf (t : G) (b : B) : f.val (t * b.val) = f.val t := by
    change l (ρ (t * b.val) a) - l a = _
    rw [map_mul, AlgEquiv.mul_apply, ha b]
  let p : MvPolynomial (Fin 1) (regular G) := MvPolynomial.C f * MvPolynomial.X 0 - 1
  obtain ⟨Q,hQ⟩ := hB.2 1 {p} (by
    intro t b x
    simp [p, MvPolynomial.eval₂_sub, hf])
  have hQ' (x : k) : (∃ t : G, f.val t * x = 1) ↔ ∀ q ∈ Q, MvPolynomial.eval (fun _ => x) q = 0 := by
    simpa [p, MvPolynomial.eval₂_sub, sub_eq_zero] using hQ (fun _ => x)
  have hzero : ¬ ∀ q ∈ Q, MvPolynomial.eval (fun _ => (0:k)) q = 0 := by rw [← hQ']; simp
  push_neg at hzero
  obtain ⟨q,hq,hq0⟩ := hzero
  let P := MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) q
  have heval (x : k) : P.eval x = MvPolynomial.eval (fun _ => x) q := by
    change Polynomial.evalRingHom x _ = _
    rw [MvPolynomial.map_eval₂Hom]
    have hh : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id k := by ext c; simp
    aesop
  have hP : P ≠ 0 := by intro hh; apply hq0; rw [← heval, hh]; simp
  classical
  let s := insert 0 (P.roots.toFinset.image Inv.inv)
  have hs (t : G) : f.val t ∈ s := by
    by_cases ht : f.val t = 0
    · simp [s, ht]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(f.val t)⁻¹, ?_, inv_inv _⟩
    simpa [Polynomial.mem_roots hP, Polynomial.IsRoot, heval] using ((hQ' _).mp ⟨t,mul_inv_cancel₀ ht⟩ q hq)
  have hz : (∏ x ∈ s, (f - algebraMap k (regular G) x)) = 0 := by
    apply Subtype.ext
    funext t
    let e := (Pi.evalRingHom (fun _ : G => k) t).comp (regular G).val.toRingHom
    change e _ = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (hs t) (sub_self (f.val t))
  obtain ⟨x, hx, hfx⟩ := Finset.prod_eq_zero_iff.mp hz
  have hconst := sub_eq_zero.mp hfx
  have hc (t : G) : l (ρ t a) - l a = x := congrArg (fun u : regular G => u.val t) hconst
  have hx0 := hc 1
  simp at hx0
  exact sub_eq_zero.mp ((hc g).trans hx0.symm)

theorem OMA.solution : type_of% @OMA.S_mo_267614.main := by
  intro k _ A _ _ K V d G _ hdom B hB _ ρ hreg
  ext a
  constructor
  · intro h b
    exact h b.val
  · intro h g
    exact fixedGeom hB ρ hreg _ h g
