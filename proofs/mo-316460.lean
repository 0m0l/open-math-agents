import OMAStatements.S_mo_316460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316460.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Exact Kummer sequence finiteness and infiniteness criteria
    intro P H B _ _ _ n g h hker hex
    set N := (n • AddMonoidHom.id P).range
    have hN_eq : N = g.ker := by
      ext x; simp only [N, AddMonoidHom.mem_range, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        AddMonoidHom.mem_ker]
      exact (hker x).symm
    have hlift_inj : Function.Injective (QuotientAddGroup.lift N g (by rw [hN_eq])) := by
      intro q₁ q₂ heq
      obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective N q₁
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective N q₂
      have h0 : g (x₁ - x₂) = 0 := by
        have : g x₁ = g x₂ := heq
        rw [map_sub, this, sub_self]
      have hmem : x₁ - x₂ ∈ N := by rw [hN_eq]; exact h0
      exact sub_eq_zero.mp ((QuotientAddGroup.eq_zero_iff (x₁ - x₂)).mpr hmem)
    constructor
    · rintro ⟨hfinQ, hfinB⟩
      have hfinR : Finite g.range := by
        let e : P ⧸ N → g.range := fun q ↦ ⟨QuotientAddGroup.lift N g (by rw [hN_eq]) q, by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q; exact ⟨x, rfl⟩⟩
        have hsurj : Function.Surjective e := by
          rintro ⟨_, x, rfl⟩; exact ⟨QuotientAddGroup.mk' N x, rfl⟩
        exact Finite.of_surjective e hsurj
      have hker_eq : h.ker = g.range := by
        ext z; simp only [AddMonoidHom.mem_ker]; exact hex z
      have hfinK : Finite h.ker := by rw [hker_eq]; exact hfinR
      have hfinQ' : Finite (H ⧸ h.ker) :=
        Finite.of_injective (QuotientAddGroup.lift h.ker h (le_rfl)) (by
          intro q₁ q₂ heq
          obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk'_surjective h.ker q₁
          obtain ⟨z₂, rfl⟩ := QuotientAddGroup.mk'_surjective h.ker q₂
          have h0 : h (z₁ - z₂) = 0 := by
            have : h z₁ = h z₂ := heq; rw [map_sub, this, sub_self]
          exact sub_eq_zero.mp ((QuotientAddGroup.eq_zero_iff (z₁ - z₂)).mpr h0))
      have : Finite h.ker := hfinK
      have : Finite (H ⧸ h.ker) := hfinQ'
      exact Finite.of_equiv (h.ker × (H ⧸ h.ker)) (by
        let s : H ⧸ h.ker → H := fun q ↦ Classical.choose (QuotientAddGroup.mk'_surjective h.ker q)
        refine Equiv.ofBijective (fun p : h.ker × (H ⧸ h.ker) ↦ p.1.1 + s p.2) ⟨?_, ?_⟩
        · rintro ⟨⟨a₁, ha₁⟩, q₁⟩ ⟨⟨a₂, ha₂⟩, q₂⟩ heq
          dsimp only at heq
          have hq : q₁ = q₂ := by
            have := congrArg (QuotientAddGroup.mk' h.ker) heq
            simp only [map_add] at this
            have h1 : QuotientAddGroup.mk' h.ker a₁ = 0 := (QuotientAddGroup.eq_zero_iff a₁).mpr ha₁
            have h2 : QuotientAddGroup.mk' h.ker a₂ = 0 := (QuotientAddGroup.eq_zero_iff a₂).mpr ha₂
            rw [h1, h2, zero_add, zero_add] at this
            rw [Classical.choose_spec (QuotientAddGroup.mk'_surjective h.ker q₁),
                Classical.choose_spec (QuotientAddGroup.mk'_surjective h.ker q₂)] at this
            exact this
          subst hq
          exact Prod.ext (Subtype.ext (add_right_cancel heq)) rfl
        · intro z
          set q := QuotientAddGroup.mk' h.ker z
          have hs : QuotientAddGroup.mk' h.ker (s q) = q :=
            Classical.choose_spec (QuotientAddGroup.mk'_surjective h.ker q)
          have hmem : z - s q ∈ h.ker :=
            (QuotientAddGroup.eq_zero_iff (z - s q)).mp (by
              change QuotientAddGroup.mk' h.ker (z - s q) = 0
              rw [map_sub, hs, sub_self])
          exact ⟨(⟨z - s q, hmem⟩, q), sub_add_cancel z (s q)⟩)
    · intro hinfQ
      have : Infinite (P ⧸ N) := hinfQ
      exact Infinite.of_injective (QuotientAddGroup.lift N g (by rw [hN_eq])) hlift_inj
  · -- 2. Infinite additive summand k in char p forces P / (pm P) infinite
    intro k P _ p m _ _ _ ι π _ hret
    set N := ((p * m) • AddMonoidHom.id P).range
    refine Infinite.of_injective (fun t : k ↦ QuotientAddGroup.mk' N (ι t)) ?_
    intro t₁ t₂ heq
    have hmem : ι t₁ - ι t₂ ∈ N :=
      (QuotientAddGroup.eq_zero_iff (ι t₁ - ι t₂)).mp (by
        change QuotientAddGroup.mk' N (ι t₁ - ι t₂) = 0
        rw [map_sub, sub_eq_zero]; exact heq)
    obtain ⟨y, hy⟩ := hmem
    have hpi := congrArg π hy
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_nsmul, map_sub, hret] at hpi
    have h0 : (p * m) • π y = 0 := by
      rw [mul_comm, mul_smul, show p • π y = 0 by rw [nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul],
        smul_zero]
    rw [h0] at hpi
    exact sub_eq_zero.mp hpi.symm
  · -- 3. Divisible Pic and trivial Br imply H^2 = 0
    intro P H B _ _ _ n g h hdiv hex hgn hB
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    have hz : ∀ z : H, z = 0 := fun z ↦ by
      have hh0 : h z = 0 := Subsingleton.elim (h z) 0
      obtain ⟨x, rfl⟩ := (hex z).mp hh0
      obtain ⟨y, rfl⟩ := hdiv x
      exact hgn y
    rw [hz z₁, hz z₂]
  · -- 4. Coprime m acts bijectively on p-torsion G
    intro G _ p m hcop hpt
    have hbez := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at hbez
    let u := Nat.gcdA p m
    let v := Nat.gcdB p m
    have hinv : ∀ x : G, m • (v • x) = x ∧ v • (m • x) = x := fun x ↦ by
      have h1 : (p : ℤ) • x = 0 := by simpa [natCast_zsmul] using hpt x
      have hcalc : (v * (m : ℤ)) • x = x := by
        have hlin : (v * (m : ℤ)) • x = (1 - u * (p : ℤ)) • x := by
          congr 1; simp only [Nat.cast_one] at hbez; dsimp only [u, v]; linarith
        rw [hlin, sub_zsmul, one_zsmul, mul_zsmul, h1, zsmul_zero]; simp
      constructor
      · rw [← natCast_zsmul, ← mul_zsmul, mul_comm]; exact hcalc
      · rw [← natCast_zsmul, ← mul_zsmul]; exact hcalc
    exact ⟨fun x y hxy ↦ by
        have := congrArg (v • ·) hxy
        simpa [(hinv x).2, (hinv y).2] using this,
      fun y ↦ ⟨v • y, (hinv y).1⟩⟩
