import OMAStatements.S_mo_489543
import Mathlib

open OMA.S_mo_489543

theorem OMA.solution : type_of% @OMA.S_mo_489543.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P B _ _ πs ss hsec
    refine ⟨⟨{
      toFun := fun x => (⟨x - πs (ss x), by
        change ss (x - πs (ss x)) = 0
        rw [map_sub, hsec, sub_self]⟩, ss x)
      invFun := fun p => p.1.1 + πs p.2
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext
          change (x + y) - πs (ss (x + y)) = (x - πs (ss x)) + (y - πs (ss y))
          rw [map_add, map_add]; abel
        · exact map_add ss x y
      left_inv := fun x => by
        change (x - πs (ss x)) + πs (ss x) = x; abel
      right_inv := fun ⟨⟨k, hk⟩, b⟩ => by
        change ss k = 0 at hk
        apply Prod.ext
        · apply Subtype.ext
          change (k + πs b) - πs (ss (k + πs b)) = k
          rw [map_add, hk, zero_add, hsec]; abel
        · change ss (k + πs b) = b
          rw [map_add, hk, zero_add, hsec] }⟩, ?_⟩
    let φ : P →+ ss.ker :=
      { toFun := fun x => ⟨x - πs (ss x), by
          change ss (x - πs (ss x)) = 0
          rw [map_sub, hsec, sub_self]⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by
          change (x + y) - πs (ss (x + y)) = (x - πs (ss x)) + (y - πs (ss y))
          rw [map_add, map_add]; abel) }
    have hsurj : Function.Surjective φ := fun ⟨k, hk⟩ =>
      ⟨k, Subtype.ext (by
        change k - πs (ss k) = k
        rw [show ss k = 0 from hk, map_zero, sub_zero])⟩
    have hker : φ.ker = πs.range := by
      ext x
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
      constructor
      · intro hx
        have h0 : x - πs (ss x) = 0 := congrArg Subtype.val hx
        exact ⟨ss x, (sub_eq_zero.mp h0).symm⟩
      · rintro ⟨b, rfl⟩
        exact Subtype.ext (by change πs b - πs (ss (πs b)) = 0; rw [hsec, sub_self])
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩
  · intro P N _ _ c1 hsurj
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective c1 hsurj⟩
  · intro A _ f hdiv
    ext a
    change f a = 0
    have hdvd : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ f a := fun n hn => by
      obtain ⟨b, hb⟩ := hdiv a n hn
      refine ⟨f b, ?_⟩
      rw [← hb, map_nsmul, nsmul_eq_mul]
    by_contra hne
    have hpos : 1 ≤ (f a).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    have hgt := hdvd ((f a).natAbs + 1) (by omega)
    have hle : (f a).natAbs + 1 ≤ (f a).natAbs := by
      have hd := Int.natAbs_dvd_natAbs.mpr hgt
      rw [Int.natAbs_natCast] at hd
      exact Nat.le_of_dvd hpos hd
    omega
  · intro K V _ _ _ _
    exact ⟨⟨Module.evalEquiv K V⟩, by
      rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]⟩
