import OMAStatements.S_mo_291502
import Mathlib

-- Problem: mo-291502
-- Upstream: https://mathoverflow.net/questions/291502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_291502
open PrimeSpectrum PowerSeries TensorProduct

abbrev K := ZMod 2

def seqRing : Subring (ℕ → K) where
  carrier := {f | ∃ N c, ∀ n : ℕ, N ≤ n → f n = c}
  zero_mem' := ⟨0, 0, fun _ _ => rfl⟩
  one_mem' := ⟨0, 1, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N,c,h⟩ ⟨M,d,k⟩
    exact ⟨max N M, c+d, fun n hn => congrArg₂ (· + ·)
      (h n (le_trans (le_max_left _ _) hn)) (k n (le_trans (le_max_right _ _) hn))⟩
  mul_mem' := by
    rintro f g ⟨N,c,h⟩ ⟨M,d,k⟩
    exact ⟨max N M, c*d, fun n hn => congrArg₂ (· * ·)
      (h n (le_trans (le_max_left _ _) hn)) (k n (le_trans (le_max_right _ _) hn))⟩
  neg_mem' := by
    rintro f ⟨N,c,h⟩
    exact ⟨N,-c, fun n hn => congrArg Neg.neg (h n hn)⟩

abbrev A := ↥seqRing

lemma principal (I : Ideal A) (h : I.FG) :
    ∃ e : A, IsIdempotentElem e ∧ I = A ∙ e := by
  apply (Ideal.isIdempotentElem_iff_of_fg I h).mp
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  have he : x * x = x := by
    apply Subtype.ext
    funext n
    exact (by decide : ∀ a : ZMod 2, a * a = a) (x.val n)
  exact he ▸ (show x * x ∈ I * I from Ideal.mul_mem_mul hx hx)

lemma coherent : OMA.S_mo_291502.IsCoherentRing A := by
  intro I h
  obtain ⟨e, he, rfl⟩ := principal I h
  let l := LinearMap.toSpanSingleton A (A ∙ e) ⟨e, Submodule.mem_span_singleton_self e⟩
  apply Module.finitePresentation_of_surjective l
  · rintro ⟨x,hx⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a, Subtype.ext ha⟩
  · have hk : l.ker = A ∙ (1 - e) := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      change l x = 0 ↔ ∃ a : A, a * (1 - e) = x
      constructor
      · intro hx
        have hxe : x * e = 0 := congrArg Subtype.val hx
        exact ⟨x, by rw [mul_sub, mul_one, hxe, sub_zero]⟩
      · rintro ⟨a, rfl⟩
        apply Subtype.ext
        change a * (1 - e) * e = 0
        rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
    rw [hk]
    exact Submodule.fg_span_singleton _

def delta (i : ℕ) : A :=
  ⟨fun n => if n = i then 1 else 0, i+1, 0, fun n hn => if_neg (by omega)⟩

def ev (i : ℕ) : A →+* K := (Pi.evalRingHom _ i).comp seqRing.subtype

noncomputable def series : PowerSeries A := PowerSeries.mk fun n => delta (2*n)

lemma kills (i : ℕ) : C (delta (2*i+1)) * series = 0 := by
  ext n : 1
  rw [coeff_C_mul, map_zero]
  unfold series
  rw [coeff_mk]
  apply Subtype.ext
  funext j
  change (if j = 2*i+1 then (1 : K) else 0) * (if j = 2*n then 1 else 0) = 0
  split_ifs <;> first | omega | simp

abbrev T := A ⊗[A] PowerSeries A

noncomputable def E := Algebra.TensorProduct.lid A (PowerSeries A)

lemma comm (a : A) : E (algebraMap A T a) = C a := E.commutes a

def pt (i : ℕ) : PrimeSpectrum A := ⟨RingHom.ker (ev i), RingHom.ker_isPrime _⟩

noncomputable def u : T := E.symm series

def imageSet : Set (PrimeSpectrum A) :=
  comap (algebraMap A T) '' (basicOpen u : Set (PrimeSpectrum T))

lemma even_mem (i : ℕ) : pt (2*i) ∈ imageSet := by
  let g := (PowerSeries.map (ev (2*i))).comp E.toRingHom
  refine ⟨⟨RingHom.ker g, RingHom.ker_isPrime _⟩, ?_, ?_⟩
  · change g u ≠ 0
    intro h
    change PowerSeries.map (ev (2*i)) (E (E.symm series)) = 0 at h
    rw [AlgEquiv.apply_symm_apply] at h
    have hh := congrArg (coeff i) h
    rw [coeff_map, map_zero, series, coeff_mk] at hh
    change (if 2*i = 2*i then (1 : K) else 0) = 0 at hh
    simp at hh
  · apply PrimeSpectrum.ext
    ext a
    change PowerSeries.map (ev (2*i)) (E (algebraMap A T a)) = 0 ↔ ev (2*i) a = 0
    rw [comm, map_C]
    simp

lemma odd_out (i : ℕ) : pt (2*i+1) ∉ imageSet := by
  rintro ⟨p,hp,he⟩
  change u ∉ p.asIdeal at hp
  have hz : algebraMap A T (delta (2*i+1)) * u = 0 := by
    apply E.injective
    rw [map_mul, comm, u, AlgEquiv.apply_symm_apply, map_zero, kills]
  have hm := (p.isPrime.mem_or_mem (hz.symm ▸ p.asIdeal.zero_mem :
    algebraMap A T (delta (2*i+1)) * u ∈ p.asIdeal)).resolve_right hp
  change delta (2*i+1) ∈ (comap (algebraMap A T) p).asIdeal at hm
  rw [he] at hm
  change (if 2*i+1 = 2*i+1 then (1 : K) else 0) = 0 at hm
  simp at hm

lemma notOpen : ¬ IsOpenMap (comap (algebraMap A T)) := by
  intro h
  have ho : IsOpen imageSet := h _ (basicOpen u).isOpen
  have hc : IsCompact imageSet := (isCompact_basicOpen u).image (continuous_comap _)
  obtain ⟨I,hI,hi⟩ := isCompact_isOpen_iff_ideal.mp ⟨hc,ho⟩
  obtain ⟨e,_,rfl⟩ := principal I hI
  have eq : (basicOpen e : Set (PrimeSpectrum A)) = imageSet := by
    rw [basicOpen_eq_zeroLocus_compl, ← zeroLocus_span]
    exact hi
  obtain ⟨N,c,hc'⟩ := e.property
  have ha := even_mem N
  have hb := odd_out N
  rw [← eq] at ha hb
  change e.val (2*N) ≠ 0 at ha
  change ¬ e.val (2*N+1) ≠ 0 at hb
  rw [hc' _ (by omega)] at ha
  rw [hc' _ (by omega)] at hb
  exact hb ha

end OMA.Aux_mo_291502

open OMA.Aux_mo_291502 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291502.main) := by
  intro h
  exact notOpen ((h A coherent).1 A)
