import OMAStatements.S_mo_131869
import Mathlib

open OMA.S_mo_131869
open MvPolynomial

namespace OMA.P_mo_131869

lemma mono {k : Type} [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (u : Fin m →₀ ℕ) (r : k) :
    toricPresentationHom k H (monomial u r) = AddMonoidAlgebra.single (hilbertMap H u) r := by
  exact AddMonoidAlgebra.mapDomain_single

lemma presentation {k : Type} [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) :
    RingHom.ker (toricPresentationHom k H) = toricIdeal k H := by
  classical
  apply le_antisymm
  · let r : dualConeSubmonoid P → Fin m →₀ ℕ := fun s =>
      if h : ∃ u, hilbertMap H u = s then Classical.choose h else 0
    have hr (u : Fin m →₀ ℕ) : hilbertMap H (r (hilbertMap H u)) = hilbertMap H u := by
      let h : ∃ v, hilbertMap H v = hilbertMap H u := ⟨u,rfl⟩
      have he : r (hilbertMap H u) = Classical.choose h := dif_pos h
      rw [he]
      exact Classical.choose_spec h
    let q := Ideal.Quotient.mk (toricIdeal k H)
    have hq (u : Fin m →₀ ℕ) : q (monomial (r (hilbertMap H u)) 1) = q (monomial u 1) := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      exact Ideal.subset_span ⟨_, _, hr u, rfl⟩
    have hh (p : MvPolynomial (Fin m) k) :
        q (AddMonoidAlgebra.mapDomain r (toricPresentationHom k H p)) = q p := by
      induction p using MvPolynomial.induction_on' with
      | monomial u a =>
        rw [mono, AddMonoidAlgebra.mapDomain_single]
        change q (monomial (r (hilbertMap H u)) a) = q (monomial u a)
        have hm (v : Fin m →₀ ℕ) : monomial v a = C a * monomial v 1 := by
          rw [C_mul_monomial, mul_one]
        rw [hm,hm,map_mul,map_mul,hq]
      | add p p' hp hp' => simp [AddMonoidAlgebra.mapDomain_add, hp, hp']
    intro p hp
    change toricPresentationHom k H p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [hp] using (hh p).symm
  · apply Ideal.span_le.mpr
    rintro p ⟨u,v,h,rfl⟩
    change toricPresentationHom k H (monomial u 1 - monomial v 1) = 0
    simp [mono,h]

lemma surj {k : Type} [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (h : IsGeneratingSet H) :
    Function.Surjective (toricPresentationHom k H) := by
  classical
  intro p
  rw [← AddMonoidAlgebra.sum_coeff_single p]
  unfold Finsupp.sum
  choose r hr using h
  refine ⟨∑ s ∈ p.coeff.support, monomial (r s) (p.coeff s), ?_⟩
  simp [map_sum, mono, hr]

lemma cone (s : dualConeSubmonoid conifoldPolytope) :
    0 ≤ s.val 2 ∧ 0 ≤ s.val 0 + s.val 2 ∧
    0 ≤ s.val 1 + s.val 2 ∧ 0 ≤ s.val 0 + s.val 1 + s.val 2 := by
  have h := s.property
  change ∀ v ∈ conifoldPolytope.verts, 0 ≤ dotProd s.val v at h
  have h0 := h (vec3 0 0 1) (by simp [conifoldPolytope])
  have h1 := h (vec3 1 0 1) (by simp [conifoldPolytope])
  have h2 := h (vec3 0 1 1) (by simp [conifoldPolytope])
  have h3 := h (vec3 1 1 1) (by simp [conifoldPolytope])
  simp [dotProd, Fin.sum_univ_succ, vec3] at h0 h1 h2 h3
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma coords (u : Fin 4 →₀ ℕ) :
    (hilbertMap conifoldHilbert u).val 0 = (u 0 : ℤ) - u 2 ∧
    (hilbertMap conifoldHilbert u).val 1 = (u 1 : ℤ) - u 3 ∧
    (hilbertMap conifoldHilbert u).val 2 = (u 2 : ℤ) + u 3 := by
  simp [hilbertMap, Fin.sum_univ_succ, conifoldHilbert, vec3, nsmul_eq_mul]
  <;> ring <;> trivial

lemma gen : IsGeneratingSet conifoldHilbert := by
  intro s
  obtain ⟨h0,h1,h2,h3⟩ := cone s
  let t := max 0 (-(s.val 1))
  let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    ![(s.val 0 + s.val 2 - t).toNat, (s.val 1 + t).toNat, (s.val 2 - t).toNat, t.toNat]
  refine ⟨u, ?_⟩
  obtain ⟨e0,e1,e2⟩ := coords u
  apply Subtype.ext
  funext i
  fin_cases i
  · change (hilbertMap conifoldHilbert u).val 0 = s.val 0
    rw [e0]
    simp [u,t]
    omega
  · change (hilbertMap conifoldHilbert u).val 1 = s.val 1
    rw [e1]
    simp [u,t]
    omega
  · change (hilbertMap conifoldHilbert u).val 2 = s.val 2
    rw [e2]
    simp [u,t]
    omega

lemma irr (i : Fin 4) : IsIrreducible (conifoldHilbert i) := by
  constructor
  · intro h
    have h0 := congrArg (fun s : dualConeSubmonoid conifoldPolytope => s.val 0) h
    have h1 := congrArg (fun s : dualConeSubmonoid conifoldPolytope => s.val 1) h
    fin_cases i <;> simp [conifoldHilbert, vec3] at h0 h1
  · intro a b h
    obtain ⟨a0,a1,a2,a3⟩ := cone a
    obtain ⟨b0,b1,b2,b3⟩ := cone b
    have h0 := congrArg (fun s : dualConeSubmonoid conifoldPolytope => s.val 0) h
    have h1 := congrArg (fun s : dualConeSubmonoid conifoldPolytope => s.val 1) h
    have h2 := congrArg (fun s : dualConeSubmonoid conifoldPolytope => s.val 2) h
    have hs (s : dualConeSubmonoid conifoldPolytope)
        (hz : s.val 0 + s.val 1 + 2 * s.val 2 = 0) : s = 0 := by
      obtain ⟨s0,s1,s2,s3⟩ := cone s
      apply Subtype.ext
      funext j
      fin_cases j
      · change s.val 0 = 0; omega
      · change s.val 1 = 0; omega
      · change s.val 2 = 0; omega
    have hn : a.val 0 + a.val 1 + 2 * a.val 2 +
        (b.val 0 + b.val 1 + 2 * b.val 2) = 1 := by
      fin_cases i <;> simp [conifoldHilbert, vec3] at h0 h1 h2 <;> omega
    by_cases ha : a.val 0 + a.val 1 + 2 * a.val 2 = 0
    · exact Or.inl (hs a ha)
    · exact Or.inr (hs b (by omega))


lemma relation (k : Type) [CommRing k] :
    toricIdeal k conifoldHilbert = Ideal.span ({X 0 * X 2 - X 1 * X 3} : Set (MvPolynomial (Fin 4) k)) := by
  classical
  let A : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let B : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
  let J := Ideal.span ({X 0 * X 2 - X 1 * X 3} : Set (MvPolynomial (Fin 4) k))
  let q := Ideal.Quotient.mk J
  have hab : q (monomial A 1) = q (monomial B 1) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    have hm : (X 0 * X 2 - X 1 * X 3 : MvPolynomial (Fin 4) k) ∈ J :=
      Ideal.subset_span (Set.mem_singleton _)
    simp only [X,monomial_mul,one_mul] at hm
    exact hm
  have aux (u v : Fin 4 →₀ ℕ) (h : hilbertMap conifoldHilbert u = hilbertMap conifoldHilbert v)
      (hle : v 0 ≤ u 0) : q (monomial u 1) = q (monomial v 1) := by
    obtain ⟨u0,u1,u2⟩ := coords u
    obtain ⟨v0,v1,v2⟩ := coords v
    rw [h,v0] at u0
    rw [h,v1] at u1
    rw [h,v2] at u2
    let n := u 0 - v 0
    let w : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => min (u i) (v i))
    have hu : u = w + n • A := by
      ext i; fin_cases i <;> simp [w,n,A,Finsupp.single_apply] <;> omega
    have hv : v = w + n • B := by
      ext i; fin_cases i <;> simp [w,n,B,Finsupp.single_apply] <;> omega
    have hm (a b : Fin 4 →₀ ℕ) : monomial (a + b) (1 : k) = monomial a 1 * monomial b 1 := by simp
    have hp (a : Fin 4 →₀ ℕ) : monomial (n • a) (1 : k) = monomial a 1 ^ n := by rw [monomial_pow,one_pow]
    rw [hu,hv,hm,hm,hp,hp]
    simp [hab]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨u,v,h,rfl⟩
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    exact (le_total (v 0) (u 0)).elim (aux u v h) (fun hh => (aux v u h.symm hh).symm)
  · apply Ideal.span_le.mpr
    rintro p hp
    have he : hilbertMap conifoldHilbert A = hilbertMap conifoldHilbert B := by
      obtain ⟨a0,a1,a2⟩ := coords A
      obtain ⟨b0,b1,b2⟩ := coords B
      apply Subtype.ext
      funext i
      fin_cases i
      · change (hilbertMap conifoldHilbert A).val 0 = (hilbertMap conifoldHilbert B).val 0
        rw [a0,b0]
        norm_num [A,B,Finsupp.single_apply]
      · change (hilbertMap conifoldHilbert A).val 1 = (hilbertMap conifoldHilbert B).val 1
        rw [a1,b1]; norm_num [A,B,Finsupp.single_apply]
      · change (hilbertMap conifoldHilbert A).val 2 = (hilbertMap conifoldHilbert B).val 2
        rw [a2,b2]; norm_num [A,B,Finsupp.single_apply]
    have hm : monomial A (1 : k) - monomial B 1 ∈ toricIdeal k conifoldHilbert :=
      Ideal.subset_span ⟨A,B,he,rfl⟩
    rw [Set.mem_singleton_iff] at hp
    subst p
    simp only [X,monomial_mul,one_mul]
    exact hm

end OMA.P_mo_131869

open OMA.P_mo_131869

theorem OMA.solution : type_of% @OMA.S_mo_131869.main := by
  refine ⟨?_, ⟨⟨gen, irr⟩, ?_⟩⟩
  · intro k _ d m P H
    refine ⟨?_, presentation H, fun h => ⟨surj H h, ?_⟩⟩
    · intro i
      rw [X,mono]
      congr 1
      simp [hilbertMap, Finsupp.single_apply, Finset.sum_ite_eq']
    · rw [← presentation H]
      exact ⟨RingHom.quotientKerEquivOfSurjective (surj H h)⟩
  · intro k _
    refine ⟨relation k, ?_⟩
    rw [← relation k, ← presentation conifoldHilbert]
    exact ⟨RingHom.quotientKerEquivOfSurjective (surj conifoldHilbert gen)⟩
