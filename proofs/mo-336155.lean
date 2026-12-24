import OMAStatements.S_mo_336155
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Basic

open OMA.S_mo_336155

namespace OMA.P_mo_336155

private abbrev Sequences := ∀ p : Primes, ZMod p.1

private def zeroIdeal (U : Ultrafilter Primes) : Ideal Sequences where
  carrier := {f | {p | f p = 0} ∈ (U : Filter Primes)}
  zero_mem' := Filter.univ_mem' (fun _ => rfl)
  add_mem' := by
    intro f g hf hg
    exact Filter.mem_of_superset (Filter.inter_mem hf hg) (by
      rintro p ⟨hp, hq⟩
      change f p + g p = 0
      change f p = 0 at hp
      change g p = 0 at hq
      rw [hp, hq, add_zero])
  smul_mem' := by
    intro f g hg
    exact Filter.mem_of_superset hg (by
      intro p hp
      change f p * g p = 0
      change g p = 0 at hp
      rw [hp, mul_zero])

private theorem quotientField (U : Ultrafilter Primes) :
    IsField (Sequences ⧸ zeroIdeal U) := by
  let q := Ideal.Quotient.mk (zeroIdeal U)
  letI (p : Primes) : Fact p.1.Prime := ⟨p.2⟩
  refine ⟨⟨1, 0, ?_⟩, mul_comm, ?_⟩
  · intro h
    have hm : {p : Primes | (1 : ZMod p.1) = 0} ∈ (U : Filter Primes) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (show q 1 = 0 from h)
    obtain ⟨p, hp⟩ := Filter.nonempty_of_mem hm
    exact one_ne_zero hp
  · intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroIdeal U) x
    have hf : {p : Primes | f p = 0} ∉ (U : Filter Primes) :=
      fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    refine ⟨q (fun p => (f p)⁻¹), ?_⟩
    rw [← q.map_mul, ← q.map_one]
    apply Ideal.Quotient.eq.mpr
    exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hf) (by
      intro p hp
      change f p ≠ 0 at hp
      change f p * (f p)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hp, sub_self])

private lemma eq_iff (U : Ultrafilter Primes) (f g : Sequences) :
    Ideal.Quotient.mk (zeroIdeal U) f = Ideal.Quotient.mk (zeroIdeal U) g ↔
      {p : Primes | f p = g p} ∈ (U : Filter Primes) := by
  rw [Ideal.Quotient.eq]
  change {p : Primes | f p - g p = 0} ∈ (U : Filter Primes) ↔ _
  simp only [sub_eq_zero]

end OMA.P_mo_336155

open OMA.P_mo_336155

theorem OMA.solution : type_of% @OMA.S_mo_336155.main := by
  intro U
  let q := Ideal.Quotient.mk (zeroIdeal U)
  let proj : UltraFp U → Sequences ⧸ zeroIdeal U :=
    Quotient.lift q (fun f g h => (eq_iff U f g).mpr h)
  have hproj (f : Sequences) : proj (mkUltra U f) = q f := rfl
  have hinj : Function.Injective proj := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro f g h
    exact Quotient.sound ((eq_iff U f g).mp h)
  have hsurj : Function.Surjective proj := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroIdeal U) y
    exact ⟨mkUltra U f, rfl⟩
  let e := Equiv.ofBijective proj ⟨hinj, hsurj⟩
  letI : Field (Sequences ⧸ zeroIdeal U) := (quotientField U).toField
  letI K : Field (UltraFp U) := e.field
  refine ⟨K, ?_, ?_⟩
  · intro f g
    constructor
    · change e.symm (proj (mkUltra U f) + proj (mkUltra U g)) = mkUltra U _
      apply e.injective
      rw [e.apply_symm_apply, hproj, hproj]
      exact q.map_add f g |>.symm
    · change e.symm (proj (mkUltra U f) * proj (mkUltra U g)) = mkUltra U _
      apply e.injective
      rw [e.apply_symm_apply, hproj, hproj]
      exact q.map_mul f g |>.symm
  · rw [CharZero.charZero_iff_forall_prime_ne_zero]
    have cast_eq (p : Primes) :
        (p.1 : UltraFp U) = 0 ↔ ({p} : Set Primes) ∈ (U : Filter Primes) := by
      change e.symm (p.1 : Sequences ⧸ zeroIdeal U) = e.symm 0 ↔ _
      rw [e.symm.injective.eq_iff, ← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
      change {r : Primes | (p.1 : ZMod r.1) = 0} ∈ (U : Filter Primes) ↔ _
      have hset : {r : Primes | (p.1 : ZMod r.1) = 0} = {p} := by
        ext r
        change (p.1 : ZMod r.1) = 0 ↔ r = p
        rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq r.2 p.2]
        exact Subtype.ext_iff.symm
      rw [hset]
    exact ⟨fun h p => mt (cast_eq p).mpr (h p.1 p.2),
      fun h p hp => mt (cast_eq ⟨p, hp⟩).mp (h ⟨p, hp⟩)⟩
