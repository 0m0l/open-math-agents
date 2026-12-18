import OMAStatements.S_mo_160132

open OMA.S_mo_160132
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_160132.main := by
  classical
  let p : ℂ[X] := X ^ 3
  let A := AdjoinRoot p
  let t : A := AdjoinRoot.root p
  let K : Ideal A := Ideal.span {t ^ 2}
  let B := A ⧸ K
  let f : A →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ K
  have hs : Function.Surjective f := Ideal.Quotient.mkₐ_surjective ℂ K
  have hk : RingHom.ker f = K := Ideal.Quotient.mkₐ_ker ℂ K
  have ht : t ^ 3 = 0 := by
    change AdjoinRoot.root p ^ 3 = 0
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  have ht2 : t ^ 2 ≠ 0 := by
    change AdjoinRoot.root p ^ 2 ≠ 0
    rw [← AdjoinRoot.mk_X, ← map_pow]
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 3)
    · exact pow_ne_zero _ X_ne_zero
    · simp [p]
  have hK (n : Ideal A) (hn : n.IsMaximal) : K ≤ n ^ 2 := by
    have htn : t ∈ n := hn.isPrime.mem_of_pow_mem 3 (ht.symm ▸ n.zero_mem)
    change Ideal.span {t ^ 2} ≤ n ^ 2
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow htn 2
  letI : Module.Finite ℂ A := (monic_X_pow 3 (R := ℂ)).finite_adjoinRoot
  letI : Module.Finite ℂ B := Module.Finite.of_surjective f.toLinearMap hs
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, f,
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · refine Set.BijOn.mk ?_ (fun _ _ _ _ h => Ideal.comap_injective_of_surjective f hs h) ?_
    · intro m hm
      letI : m.IsMaximal := hm
      exact Ideal.comap_isMaximal_of_surjective f hs
    · intro n hn
      letI : n.IsMaximal := hn
      have hle : RingHom.ker f ≤ n := by
        rw [hk]
        exact (hK n hn).trans (Ideal.pow_le_self two_ne_zero)
      refine ⟨n.map f, Ideal.IsMaximal.map_of_surjective_of_ker_le hs hle, ?_⟩
      rw [Ideal.comap_map_of_surjective' f hs, sup_of_le_left hle]
  · intro m hm
    letI : m.IsMaximal := hm
    let n := Ideal.comap f m
    have hn : n.IsMaximal := Ideal.comap_isMaximal_of_surjective f hs
    have hnK : RingHom.ker f ≤ n ^ 2 := hk.symm ▸ hK n hn
    change Function.Bijective (Ideal.mapCotangent n m f le_rfl)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := n.toCotangent_surjective x
      rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hx
      rw [Ideal.toCotangent_eq_zero]
      have heq : Ideal.map f (n ^ 2) = m ^ 2 := by
        rw [Ideal.map_pow, Ideal.map_comap_of_surjective f hs]
      have hx' : (x : A) ∈ (Ideal.map f (n ^ 2)).comap f := by
        rw [heq]
        exact hx
      rwa [Ideal.comap_map_of_surjective' f hs, sup_of_le_left hnK] at hx'
    · intro x
      obtain ⟨x, rfl⟩ := m.toCotangent_surjective x
      obtain ⟨y, hy⟩ := hs (x : B)
      have hym : y ∈ n := by
        change f y ∈ m
        rw [hy]
        exact x.property
      refine ⟨n.toCotangent ⟨y, hym⟩, ?_⟩
      rw [Ideal.mapCotangent_toCotangent]
      exact congrArg m.toCotangent (Subtype.ext hy)
  · intro h
    apply ht2
    apply h.1
    rw [map_zero]
    exact RingHom.mem_ker.1 (hk.symm ▸ Ideal.mem_span_singleton_self (t ^ 2))
