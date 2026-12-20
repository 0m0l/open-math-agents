import OMAStatements.S_mo_427555

open scoped RestrictedProduct
open OMA.S_mo_427555

namespace OMA.P_mo_427555

private lemma cross_zero {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (a b : A) (x y : B) (h : b • x = 0) : (a • x) * (b • y) = 0 := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_mul_assoc, h, zero_mul, smul_zero]

private lemma no_free {A : Type*} [CommRing A] {e : A} (he : IsIdempotentElem e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) (n : ℕ) :
    IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A)) := by
  constructor
  intro φ
  let I := Ideal.span ({1 - e} : Set A)
  let J := Ideal.span ({e} : Set A)
  let z : SplitCover e := (1, 0, 0)
  have kill (x : A ⧸ J) : e • x = 0 := by
    change Ideal.Quotient.mk J e * x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e), zero_mul]
  have cyclic (u : Fin n → A) : ∃ a : A, a • φ z = e • u := by
    obtain ⟨⟨x, y, w⟩, rfl⟩ := φ.surjective u
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (e • x)
    refine ⟨a, ?_⟩
    rw [← map_smul, ← map_smul]
    apply congrArg φ
    change (Ideal.Quotient.mk I a * 1, a • (0 : A ⧸ J), a • (0 : A ⧸ J)) =
      (e • x, e • y, e • w)
    rw [mul_one, ha, smul_zero, kill, kill]
  have hs : Subsingleton (Fin n) := by
    constructor
    intro i j
    by_contra hij
    obtain ⟨a, ha⟩ := cyclic (Pi.single i 1)
    obtain ⟨b, hb⟩ := cyclic (Pi.single j 1)
    have hbi := congrFun hb i
    simp [Pi.single_apply, hij] at hbi
    have hz := cross_zero a b (φ z i) (φ z j) hbi
    change (a • φ z) i * (b • φ z) j = 0 at hz
    rw [ha, hb] at hz
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, he.eq] at hz
    exact h0 hz
  let t := φ.symm (fun _ => 1)
  have gen (x : SplitCover e) : ∃ a : A, a • t = x := by
    obtain ⟨a, ha⟩ : ∃ a : A, ∀ i, φ x i = a := by
      by_cases h : Nonempty (Fin n)
      · obtain ⟨i⟩ := h
        exact ⟨φ x i, fun j => congrArg (φ x) (hs.elim j i)⟩
      · exact ⟨0, fun i => (h ⟨i⟩).elim⟩
    refine ⟨a, φ.injective ?_⟩
    rw [map_smul, show φ t = _ from φ.apply_symm_apply _]
    funext i
    simp [ha]
  obtain ⟨a, ha⟩ := gen (0, 1, 0)
  obtain ⟨b, hb⟩ := gen (0, 0, 1)
  have hx : a • t.2.1 = (1 : A ⧸ J) := congrArg (fun x : SplitCover e => x.2.1) ha
  have hy : b • t.2.2 = (1 : A ⧸ J) := congrArg (fun x : SplitCover e => x.2.2) hb
  have hz : b • t.2.1 = (0 : A ⧸ J) := congrArg (fun x : SplitCover e => x.2.1) hb
  have h := cross_zero a b t.2.1 t.2.2 hz
  rw [hx, hy, one_mul] at h
  have hmem : (1 : A) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact h)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  apply h1
  calc
    e = e * 1 := (mul_one e).symm
    _ = e * (e * r) := congrArg (e * ·) hr
    _ = 1 := by rw [← mul_assoc, he.eq, ← hr]

variable {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i)

private noncomputable def setEquivIdempotent :
    Set ι ≃o {e : Πʳ i, [F i, O i] // IsIdempotentElem e} := by
  classical
  let f (s : Set ι) : Πʳ i, [F i, O i] :=
    ⟨fun i => if i ∈ s then 1 else 0, Filter.Eventually.of_forall fun i => by
      change (if i ∈ s then (1 : F i) else 0) ∈ O i
      split_ifs
      · exact one_mem (O i)
      · exact zero_mem (O i)⟩
  have hf (s : Set ι) (i : ι) : f s i = if i ∈ s then 1 else 0 := rfl
  have idem (s : Set ι) : IsIdempotentElem (f s) := by
    apply RestrictedProduct.ext
    intro i
    rw [RestrictedProduct.mul_apply, hf]
    split <;> simp
  refine
    { toFun := fun s => ⟨f s, idem s⟩
      invFun := fun e => {i : ι | e.val i = 1}
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro s
    ext i
    change f s i = 1 ↔ i ∈ s
    simp [hf]
  · intro e
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro i
    have hi : e.val i * e.val i = e.val i := congrArg (fun x : Πʳ j, [F j, O j] => x i) e.prop.eq
    change f {j | e.val j = 1} i = e.val i
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hi with h | h <;> simp [hf, h]
  · intro s t
    change f s * f t = f s ↔ s ⊆ t
    constructor
    · intro h i hi
      have hh := congrArg (fun x : Πʳ j, [F j, O j] => x i) h
      by_contra hn
      simp [RestrictedProduct.mul_apply, hf, hi, hn] at hh
    · intro h
      apply RestrictedProduct.ext
      intro i
      by_cases hi : i ∈ s
      · simp [RestrictedProduct.mul_apply, hf, hi, h hi]
      · simp [RestrictedProduct.mul_apply, hf, hi]

private lemma general_case :
    let A := Πʳ i, [F i, O i]
    Nonempty (Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
    (Nontrivial ι → ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
    (∀ v : ι,
      let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
      Function.Surjective ev ∧
      (RingHom.ker ev).IsMaximal ∧
      Nonempty (A ⧸ RingHom.ker ev ≃+* F v) ∧
      ∃ hp : (RingHom.ker ev).IsPrime,
        IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
    (Nontrivial ι →
      ∃ e : A, IsIdempotentElem e ∧
        ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A))) := by
  classical
  intro A
  let d (v : ι) : A := RestrictedProduct.single O v (1 : F v)
  have hd (v : ι) : d v v = 1 := RestrictedProduct.single_eq_same O v 1
  have idem (v : ι) : IsIdempotentElem (d v) := by
    change d v * RestrictedProduct.single O v (1 : F v) = d v
    rw [← RestrictedProduct.mul_single, hd, one_mul]
  let E : Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A) :=
    (setEquivIdempotent F S O).trans PrimeSpectrum.isIdempotentElemEquivClopens
  refine ⟨⟨E⟩, ?_, ?_, ?_⟩
  · intro hn hconn
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    rcases isClopen_iff.mp (E {i}).isClopen with h | h
    · have hle : E {i} ≤ E ∅ := by
        change (E {i} : Set (PrimeSpectrum A)) ⊆ (E ∅ : Set (PrimeSpectrum A))
        rw [h]
        exact Set.empty_subset _
      exact (E.le_iff_le.mp hle : ({i} : Set ι) ⊆ ∅) (Set.mem_singleton i)
    · have hle : E Set.univ ≤ E {i} := by
        change (E Set.univ : Set (PrimeSpectrum A)) ⊆ (E {i} : Set (PrimeSpectrum A))
        rw [h]
        exact Set.subset_univ _
      have hj : j ∈ ({i} : Set ι) := (E.le_iff_le.mp hle : Set.univ ⊆ {i}) (Set.mem_univ j)
      exact hij (Set.mem_singleton_iff.mp hj).symm
  · intro v
    let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
    have hsurj : Function.Surjective ev := fun x =>
      ⟨RestrictedProduct.single O v x, RestrictedProduct.single_eq_same O v x⟩
    have hmax : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
    have hp : (RingHom.ker ev).IsPrime := hmax.isPrime
    refine ⟨hsurj, hmax, ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩, hp, ?_⟩
    have hset : ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A)) =
        (PrimeSpectrum.basicOpen (d v) : Set (PrimeSpectrum A)) := by
      ext q
      simp only [Set.mem_singleton_iff, PrimeSpectrum.mem_basicOpen, SetLike.mem_coe]
      constructor
      · rintro rfl
        change d v v ≠ 0
        rw [hd]
        exact one_ne_zero
      · intro hqe
        have hle : RingHom.ker ev ≤ q.asIdeal := by
          intro x hx
          have hxv : x v = 0 := hx
          have hxe : x * d v = 0 := by
            unfold d
            rw [← RestrictedProduct.mul_single, hxv, zero_mul]
            simp
          have hmem : x * d v ∈ q.asIdeal := hxe.symm ▸ q.asIdeal.zero_mem
          exact (q.isPrime.mem_or_mem hmem).resolve_right hqe
        exact PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hle).symm
    rw [hset]
    exact (PrimeSpectrum.isIdempotentElemEquivClopens ⟨d v, idem v⟩).isClopen
  · intro hn
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    refine ⟨d i, idem i, no_free (idem i) ?_ ?_⟩
    · intro h
      have hh := hd i
      rw [h] at hh
      exact zero_ne_one hh
    · intro h
      have hh : d i j = 0 := RestrictedProduct.single_eq_of_ne' O (1 : F i) hij
      rw [h] at hh
      exact one_ne_zero hh

end OMA.P_mo_427555

theorem OMA.solution : type_of% @OMA.S_mo_427555.main := by
  constructor
  · intro ι F _ S _ _ O
    exact OMA.P_mo_427555.general_case F S O
  · intro R _ _ K _ _ _
    exact OMA.P_mo_427555.general_case
      (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletion K)
      (fun v => ValuationSubring (v.adicCompletion K))
      (fun v => v.adicCompletionIntegers K)
