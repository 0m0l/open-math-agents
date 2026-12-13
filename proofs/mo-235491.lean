import OMAStatements.S_mo_235491
import Mathlib

namespace OMA.P235491

abbrev I : Ideal GaussianInt := Ideal.span {(⟨1, 2⟩ : GaussianInt)}

lemma mem (x c : GaussianInt) (h : c * ⟨1, 2⟩ = x) : x ∈ I :=
  Ideal.mem_span_singleton'.mpr ⟨c, h⟩

lemma red (x : GaussianInt) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I (((x.re + 2 * x.im) % 5 : ℤ) : GaussianInt) := by
  rw [Ideal.Quotient.eq]
  have h1 : x - ((x.re + 2 * x.im : ℤ) : GaussianInt) ∈ I :=
    mem _ ⟨0, x.im⟩ (by ext <;> simp <;> ring)
  have h2 : (((x.re + 2 * x.im : ℤ) : GaussianInt) - (((x.re + 2 * x.im) % 5 : ℤ) : GaussianInt))
      ∈ I := by
    apply mem _ ⟨(x.re + 2 * x.im) / 5, -2 * ((x.re + 2 * x.im) / 5)⟩
    ext <;> simp <;> omega
  have := I.add_mem h1 h2
  simpa using this

lemma one_not_mem : (1 : GaussianInt) ∉ I := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have := congrArg Zsqrtd.norm hc
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at this
  have h5 : Zsqrtd.norm (⟨1, 2⟩ : GaussianInt) = 5 := by simp [Zsqrtd.norm]
  rw [h5] at this
  omega

def uI : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩
def uNI : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩

end OMA.P235491

open OMA.P235491

theorem OMA.solution : type_of% @OMA.S_mo_235491.main := by
  intro u
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := I) (u : GaussianInt ⧸ I)
  have hr := red x
  set r := (x.re + 2 * x.im) % 5 with hrdef
  have h0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have h5 : r < 5 := Int.emod_lt_of_pos _ (by norm_num)
  suffices H : ∃ v : GaussianIntˣ, Ideal.Quotient.mk I (v : GaussianInt) = Ideal.Quotient.mk I (r : GaussianInt) by
    obtain ⟨v, hv⟩ := H
    exact ⟨v, Units.ext (by simp [hv, ← hr, hx])⟩
  interval_cases r
  · exfalso
    have hu : IsUnit (Ideal.Quotient.mk I (((0 : ℤ)) : GaussianInt)) := by
      rw [← hr, hx]; exact u.isUnit
    simp at hu
    have : Ideal.Quotient.mk I (1 : GaussianInt) = Ideal.Quotient.mk I 0 := by simp [hu.symm]
    rw [Ideal.Quotient.eq, sub_zero] at this
    exact one_not_mem this
  · exact ⟨1, by simp⟩
  · refine ⟨uI, ?_⟩
    rw [Ideal.Quotient.eq]
    exact mem _ ⟨0, 1⟩ (by ext <;> simp [uI])
  · refine ⟨uNI, ?_⟩
    rw [Ideal.Quotient.eq]
    exact mem _ ⟨-1, 1⟩ (by ext <;> simp [uNI])
  · refine ⟨-1, ?_⟩
    rw [Ideal.Quotient.eq]
    exact mem _ ⟨-1, 2⟩ (by ext <;> simp)
