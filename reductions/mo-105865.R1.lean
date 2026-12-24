import OMAStatements.S_mo_105865

/-!
The obstruction in H2 is the multiplication-table form of the non-lifting
theorem in J. Jelisiejew, Pathologies on the Hilbert scheme of points,
Corollary 5.3 (arXiv:1812.08531), for p = 2 and exponent one.
The condition applies over arbitrary local bases, including the localization
of the universal ring. A failure to lift just over Z/4 would not suffice.
-/

namespace OMA.R_mo_105865_R1

open OMA.S_mo_105865 MvPolynomial

/-- If the image of two vanishes after every local factorization of a
field-valued point, then two has a nonzero annihilator. -/
def H1 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] (f : R →+* K),
    (∀ (A : Type) [CommRing A] [IsLocalRing A] (g : R →+* A) (h : A →+* K),
      h.comp g = f → (2:A) = 0) →
      ∃ r : R, r ≠ 0 ∧ 2*r = 0

/-- A finite dimensional commutative unital algebra over a finite field
of characteristic two whose multiplication table cannot be lifted to a
local base on which two survives. -/
def H2 : Prop :=
  ∃ (n : ℕ) (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 2)
    (u : Fin n → K) (c : Fin n → Fin n → Fin n → K),
    (∀ i j k, c i j k = c j i k) ∧
    (∀ i j k l, ∑ m, c i j m * c k m l = ∑ m, c i k m * c j m l) ∧
    (∀ i j, ∑ m, c i m j * u m = if i = j then 1 else 0) ∧
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (h : A →+* K)
      (v : Fin n → A) (d : Fin n → Fin n → Fin n → A),
      (∀ i, h (v i) = u i) → (∀ i j k, h (d i j k) = c i j k) →
      (∀ i j k, d i j k = d j i k) →
      (∀ i j k l, ∑ m, d i j m * d k m l = ∑ m, d i k m * d j m l) →
      (∀ i j, ∑ m, d i m j * v m = if i = j then 1 else 0) →
      (2:A) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_105865.main := by
  intro loc obs
  obtain ⟨n,K,fld,fin,ch,u,c,com,assoc,unit,block⟩ := obs
  let e : MvPolynomial (Var n) ℤ →+* K :=
    eval₂Hom (Int.castRingHom K) (Sum.elim u (fun t => c t.1 t.2.1 t.2.2))
  have ee (i : Fin n) : e (eta i) = u i := by simp [e,eta]
  have ea (i j k : Fin n) : e (alpha i j k) = c i j k := by simp [e,alpha]
  have ker : rel n ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro f hf
    change e f = 0
    rcases hf with ((⟨i,j,k,rfl⟩ | ⟨i,j,k,l,rfl⟩) | ⟨i,j,rfl⟩)
    · rw [map_sub,ea,ea,com,sub_self]
    · simp only [map_sub,map_sum,map_mul,ea,sub_eq_zero]
      exact assoc i j k l
    · simp only [map_sub,map_sum,map_mul,ea,ee,apply_ite e,map_one,map_zero,sub_eq_zero]
      exact unit i j
  let q := Ideal.Quotient.mk (rel n)
  let f := Ideal.Quotient.lift (rel n) e (fun _ hx => ker hx)
  refine ⟨n,loc _ K f ?_⟩
  intro A ring localA g h hg
  let F := g.comp q
  have zero {x} (hx : x ∈ rel n) : F x = 0 := by
    change g (Ideal.Quotient.mk (rel n) x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  have lifted (x) : h (F x) = e x := by
    change (h.comp g) (q x) = _
    rw [hg]
    exact Ideal.Quotient.lift_mk _ _ _
  apply block A h (fun i => F (eta i)) (fun i j k => F (alpha i j k))
  · intro i
    exact (lifted _).trans (ee i)
  · intro i j k
    exact (lifted _).trans (ea i j k)
  · intro i j k
    have z := zero (x := alpha i j k - alpha j i k)
      (Ideal.subset_span (Or.inl (Or.inl ⟨i,j,k,rfl⟩)))
    rwa [map_sub,sub_eq_zero] at z
  · intro i j k l
    have z := zero (x := ∑ m, alpha i j m * alpha k m l - ∑ m, alpha i k m * alpha j m l)
      (Ideal.subset_span (Or.inl (Or.inr ⟨i,j,k,l,rfl⟩)))
    simpa only [map_sub,map_sum,map_mul,sub_eq_zero] using z
  · intro i j
    have z := zero (x := ∑ m, alpha i m j * eta m - if i = j then 1 else 0)
      (Ideal.subset_span (Or.inr ⟨i,j,rfl⟩))
    simpa only [map_sub,map_sum,map_mul,apply_ite F,map_one,map_zero,sub_eq_zero] using z

end OMA.R_mo_105865_R1
