import OMAStatements.S_mo_414766
import Mathlib

-- Problem: mo-414766
-- Upstream: https://mathoverflow.net/questions/414766
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux414766

open OMA.S_mo_414766 PrimeSpectrum

universe u v

lemma exists_of_forall_prime {R : Type*} [CommRing R] (I : Ideal R) (a : R)
    (h : ∀ P : PrimeSpectrum R, I ≤ P.asIdeal → a ∈ P.asIdeal) : ∃ k, a ^ k ∈ I := by
  have : a ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    exact h ⟨J, hJp⟩ hJ
  exact this

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)

lemma fwd_reflects (h : IsHomeomorph (comap f)) : ReflectsPowerRelations f := by
  rintro n a x ⟨k, b, hk⟩
  obtain ⟨m, hm⟩ := exists_of_forall_prime (Ideal.span (Set.range x)) a (by
    intro P hP
    obtain ⟨Q, rfl⟩ := h.bijective.2 P
    have hx : ∀ i, f (x i) ∈ Q.asIdeal := fun i => hP (Ideal.subset_span ⟨i, rfl⟩)
    have : f a ^ k ∈ Q.asIdeal := by
      rw [hk]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)
    exact Q.2.mem_of_pow_mem k this)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hm
  exact ⟨m, c, by rw [← hc]; simp [smul_eq_mul]⟩

lemma fwd_generates (h : IsHomeomorph (comap f)) : GeneratesPowerRelations f := by
  intro b
  have hco : IsCompact (comap f '' (basicOpen b : Set (PrimeSpectrum B))) ∧
      IsOpen (comap f '' (basicOpen b : Set (PrimeSpectrum B))) :=
    ⟨(isCompact_basicOpen b).image h.continuous, h.isOpenMap _ (basicOpen b).isOpen⟩
  obtain ⟨t, ht⟩ := isCompact_isOpen_iff.mp hco
  refine ⟨t.card, fun i => (t.equivFin.symm i : A), ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_of_forall_prime
      (Ideal.span (Set.range fun i => f (t.equivFin.symm i : A))) b (by
      intro P hP
      by_contra hb
      have hmem : comap f P ∈ comap f '' (basicOpen b : Set (PrimeSpectrum B)) := ⟨P, hb, rfl⟩
      rw [← ht] at hmem
      apply hmem
      rw [mem_zeroLocus]
      intro y hy
      have h5 := hP (Ideal.subset_span ⟨t.equivFin ⟨y, hy⟩, rfl⟩)
      simp only [Equiv.symm_apply_apply] at h5
      exact h5)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hk
    exact ⟨k, c, by rw [← hc]; simp [smul_eq_mul]⟩
  · intro i
    obtain ⟨k, hk⟩ := exists_of_forall_prime (Ideal.span {b}) (f (t.equivFin.symm i : A)) (by
      intro P hP
      by_contra hx
      have hb : b ∈ P.asIdeal := hP (Ideal.subset_span rfl)
      have hmem : comap f P ∈ (zeroLocus (t : Set A))ᶜ := by
        intro hz
        rw [mem_zeroLocus] at hz
        exact hx (hz (t.equivFin.symm i).2)
      rw [ht] at hmem
      obtain ⟨Q, hQ, hQP⟩ := hmem
      have := h.bijective.1 hQP
      subst this
      exact hQ hb)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hk
    exact ⟨k, d, hd.symm⟩

lemma bwd (h1 : ReflectsPowerRelations f) (h2 : GeneratesPowerRelations f) :
    IsHomeomorph (comap f) := by
  have hinj : Function.Injective (comap f) := by
    have key : ∀ P Q : PrimeSpectrum B, comap f P = comap f Q →
        ∀ b, b ∈ P.asIdeal → b ∈ Q.asIdeal := by
      intro P Q hPQ b hb
      obtain ⟨n, x, ⟨k, c, hk⟩, hx⟩ := h2 b
      have hxQ : ∀ i, f (x i) ∈ Q.asIdeal := by
        intro i
        obtain ⟨m, d, hd⟩ := hx i
        have h3 : f (x i) ∈ P.asIdeal :=
          P.2.mem_of_pow_mem m (by rw [hd]; exact Ideal.mul_mem_left _ _ hb)
        have h4 : x i ∈ (comap f P).asIdeal := h3
        rw [hPQ] at h4
        exact h4
      exact Q.2.mem_of_pow_mem k (by
        rw [hk]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxQ i))
    intro P Q hPQ
    ext b
    exact ⟨key P Q hPQ b, key Q P hPQ.symm b⟩
  have hsurj : Function.Surjective (comap f) := by
    intro p
    have : p ∈ Set.range (comap f) := by
      rw [mem_range_comap_iff]
      refine le_antisymm ?_ Ideal.le_comap_map
      intro a ha
      have ha' : f a ∈ Ideal.span (f '' (p.asIdeal : Set A)) := ha
      obtain ⟨T, hT, haT⟩ := Submodule.mem_span_finite_of_mem_span ha'
      choose g hg using fun t : T => hT t.2
      have hr : Set.range (fun i : Fin T.card => f (g (T.equivFin.symm i))) = (T : Set B) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          change f (g (T.equivFin.symm i)) ∈ (T : Set B)
          rw [(hg _).2]
          exact (T.equivFin.symm i).2
        · intro hy
          exact ⟨T.equivFin ⟨y, hy⟩, by simp [(hg _).2]⟩
      rw [← hr] at haT
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp haT
      obtain ⟨k, d, hd⟩ := h1 T.card a (fun i => g (T.equivFin.symm i))
        ⟨1, c, by rw [pow_one, ← hc]; simp [smul_eq_mul]⟩
      exact p.2.mem_of_pow_mem k (by
        rw [hd]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hg _).1)
    exact this
  refine ⟨continuous_comap f, ?_, hinj, hsurj⟩
  rw [isTopologicalBasis_basic_opens.isOpenMap_iff]
  rintro - ⟨b, rfl⟩
  obtain ⟨n, x, ⟨k, c, hk⟩, hx⟩ := h2 b
  have himg : comap f '' (basicOpen b : Set (PrimeSpectrum B)) =
      ⋃ i, (basicOpen (x i) : Set (PrimeSpectrum A)) := by
    ext p
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨P, hP, rfl⟩
      by_contra hcon
      apply (mem_basicOpen b P).mp hP
      apply P.2.mem_of_pow_mem k
      rw [hk]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
      by_contra hi
      exact hcon ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨P, rfl⟩ := hsurj p
      refine ⟨P, ?_, rfl⟩
      intro hb
      obtain ⟨m, d, hd⟩ := hx i
      exact hi (P.2.mem_of_pow_mem m (by rw [hd]; exact Ideal.mul_mem_left _ _ hb))
  rw [himg]
  exact isOpen_iUnion fun i => (basicOpen (x i)).isOpen

end OMA.Aux414766

open OMA.S_mo_414766 OMA.Aux414766 in
theorem OMA.solution : type_of% @OMA.S_mo_414766.main := by
  intro A B _ _ f
  exact ⟨fun h => ⟨fwd_reflects f h, fwd_generates f h⟩, fun h => bwd f h.1 h.2⟩
