import OMAStatements.S_mo_161925
import Mathlib

open OMA.S_mo_161925

private lemma mulBy_range_eq_ker (m : ℕ) :
    (mulBy m).range = (Int.castAddHom (ZMod m)).ker := by
  ext n
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, Int.coe_castAddHom, mulBy,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_161925.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro GF GX GY _ _ _ i p hex
    have hcomp : ∀ g : GF, p (i g) = 1 := fun g => by
      have : i g ∈ p.ker := hex ▸ ⟨g, rfl⟩
      exact this
    have hnorm : i.range.Normal := hex ▸ MonoidHom.normal_ker p
    refine ⟨hcomp, hnorm, fun hsurj => ?_⟩
    exact ⟨QuotientGroup.quotientKerEquivOfSurjective p hsurj⟩
  · intro GX GY _ _ p H _ hidx
    exact Subgroup.index_eq_one.mp hidx
  · intro m hm
    haveI : NeZero m := ⟨by omega⟩
    have hker := mulBy_range_eq_ker m
    have hsurj : Function.Surjective (Int.castAddHom (ZMod m)) := fun x =>
      ⟨(x.val : ℤ), (Int.cast_natCast (R := ZMod m) x.val).trans (ZMod.natCast_zmod_val x)⟩
    have heq : Nonempty ((ℤ ⧸ (mulBy m).range) ≃+ ZMod m) :=
      ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)⟩
    have hns : ¬ Function.Surjective (mulBy m) := by
      intro hs
      obtain ⟨k, hk⟩ := hs 1
      change (m : ℤ) * k = 1 at hk
      have hdvd : (m : ℤ) ∣ 1 := ⟨k, hk.symm⟩
      have := Int.le_of_dvd (by norm_num) hdvd
      omega
    have hne_top : (mulBy m).range ≠ ⊤ := fun ht => hns (AddMonoidHom.range_eq_top.mp ht)
    have hnsub : ¬ Subsingleton (ZMod m) := by
      intro hsub
      have h01 : (0 : ZMod m) = 1 := Subsingleton.elim 0 1
      have hdvd : (m : ℕ) ∣ 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using h01.symm
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    exact ⟨hne_top, heq, hns, hnsub⟩
  · intro m hm
    haveI : NeZero m := ⟨by omega⟩
    have hker := mulBy_range_eq_ker m
    have hsurj : Function.Surjective (Int.castAddHom (ZMod m)) := fun x =>
      ⟨(x.val : ℤ), (Int.cast_natCast (R := ZMod m) x.val).trans (ZMod.natCast_zmod_val x)⟩
    exact ⟨hker, hsurj,
      ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)⟩⟩
  · intro i p
    refine ⟨?_, fun _ => ⟨(), rfl⟩⟩
    ext x; simp
  · intro i p hp
    right; subst hp
    intro hs
    obtain ⟨k, hk⟩ := hs 1
    change (2 : ℤ) * k = 1 at hk
    omega
  · intro p hs
    obtain ⟨⟨⟩, h0⟩ := hs 0
    obtain ⟨⟨⟩, h1⟩ := hs 1
    have : (0 : ZMod 2) = 1 := h0.symm.trans h1
    revert this; decide
