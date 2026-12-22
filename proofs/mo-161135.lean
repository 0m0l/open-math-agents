import OMAStatements.S_mo_161135
import Mathlib

/-!
Over the rational function field in characteristic two, the parameter is
not a square. Extend Frobenius on the observed names and output to a
permutation. The transformed radical must contain a linear polynomial,
but every transformed generator is divisible by its square.
-/

open OMA.S_mo_161135 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161135.main) := by
  classical
  intro H
  let K := RatFunc (ZMod 2)
  let t : K := RatFunc.X
  let F := frobenius K 2
  let e := Equiv.refl K
  let L : List (Code K 1) := [[(1, Finsupp.single 0 2), (-t, 0)]]
  let x : MvPolynomial (Fin 1) K := X 0
  let P := x ^ 2 - C t
  have hL : generated e L = Ideal.span {P} := by
    simp [generated, L, decode, e, P, x, X_pow_eq_monomial, sub_eq_add_neg]
  obtain ⟨A, loc, spec⟩ := H K 1
  obtain ⟨S, hS⟩ := loc e L
  let T := insert 1 (insert (-t) (S ∪ ((A e L).flatMap (fun p => p.map Prod.fst)).toFinset))
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair (fun a : ↥T => a.val)
    (fun a => F a.val) Subtype.val_injective (F.injective.comp Subtype.val_injective)
  have he (a : K) (ha : a ∈ T) : f a = F a := hf ⟨a, ha⟩
  have hs (a : K) (ha : a ∈ S) : f a = F a := he a (by simp [T, ha])
  have ha : Agree e f S := by
    constructor
    · intro a aS
      rw [hs a aS]
      simp [e, map_eq_zero_iff _ F.injective, map_eq_one_iff _ F.injective]
    · intro a aS b bS c cS
      rw [hs a aS, hs b bS, hs c cS, ← map_add F, ← map_mul F]
      exact ⟨F.injective.eq_iff.symm, F.injective.eq_iff.symm⟩
  have hmap (p : Code K 1) (hp : ∀ a ∈ p, a.1 ∈ T) :
      decode f p = MvPolynomial.map F (decode e p) := by
    unfold decode
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a h
    simp [Function.comp, e, he _ (hp a h), map_monomial]
  have hgen (B : List (Code K 1)) (hB : ∀ p ∈ B, ∀ a ∈ p, a.1 ∈ T) :
      generated f B = Ideal.map (MvPolynomial.map F) (generated e B) := by
    unfold generated
    rw [Ideal.map_span, Set.image_image]
    exact congrArg Ideal.span (Set.image_congr fun p hp => hmap p (hB p hp))
  have hl := hgen L (by
    intro p hp a ha'
    simp only [L, List.mem_singleton] at hp
    subst p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl <;> simp [T])
  have ho := hgen (A e L) (by
    intro p hp a ha'
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨a, ha', rfl⟩⟩)))
  rw [spec, hL] at ho
  rw [hS f ha, spec, hl, hL] at ho
  let E := MvPolynomial.eval₂Hom (Polynomial.C : K →+* Polynomial K)
    (fun _ : Fin 1 => Polynomial.X)
  have hp : Prime (E P) := by
    simp only [P, x, E, map_sub, map_pow, eval₂Hom_X', eval₂Hom_C]
    apply Irreducible.prime
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have bn : b ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hb
      exact RatFunc.X_ne_zero hb.symm
    have hd := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul bn bn, RatFunc.intDegree_X] at hd
    omega
  let Q := x - C t
  have hq : MvPolynomial.map F P = Q ^ 2 := by
    simp only [P, Q, x, map_sub, map_pow, map_X, map_C]
    change x ^ 2 - C (t ^ 2) = frobenius (MvPolynomial (Fin 1) K) 2 (x - C t)
    rw [map_pow, map_sub]
    rfl
  have hm : Q ∈ Ideal.map (MvPolynomial.map F) (Ideal.span {P}).radical := by
    rw [← ho, Ideal.map_span, Set.image_singleton, hq]
    exact ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩
  let J := Ideal.comap E (Ideal.span {E (Q ^ 2)})
  have hj : Ideal.map (MvPolynomial.map F) (Ideal.span {P}).radical ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    rintro a ⟨n, hn⟩
    have hd := map_dvd E (Ideal.mem_span_singleton.mp hn)
    rw [map_pow] at hd
    have hdiv := map_dvd (Polynomial.mapRingHom F) (hp.dvd_of_dvd_pow hd)
    have comm (b : MvPolynomial (Fin 1) K) :
        Polynomial.mapRingHom F (E b) = E (MvPolynomial.map F b) := by
      induction b using MvPolynomial.induction_on with
      | C a => simp [E]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, map_mul, map_mul, ha]; simp [E]
    rw [comm, comm, hq] at hdiv
    exact Ideal.mem_span_singleton.mpr hdiv
  have hd : E (Q ^ 2) ∣ E Q := Ideal.mem_span_singleton.mp (hj hm)
  simp only [Q, x, E, map_pow, map_sub, eval₂Hom_X', eval₂Hom_C] at hd
  have hh := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_sub_C_ne_zero t)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hh
  norm_num at hh
