import OMAStatements.S_mo_319539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319539.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q _ _ π n hdiv hinj hsurj
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have h' : n • a = n • b := congrArg Subtype.val h
      have : a - b = 0 := by
        apply hinj
        · rw [smul_sub, h', sub_self]
        · rw [map_sub, show π a = 0 from ha, show π b = 0 from hb, sub_self]
      exact Subtype.ext (sub_eq_zero.mp this)
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hdiv x
      have h1 : n • π y = 0 := by
        rw [← map_nsmul, hy]; exact hx
      obtain ⟨z, hz, hz'⟩ := hsurj _ h1
      refine ⟨⟨y - z, ?_⟩, ?_⟩
      · rw [AddMonoidHom.mem_ker, map_sub, hz', sub_self]
      · apply Subtype.ext
        show n • (y - z) = x
        rw [smul_sub, hz, sub_zero, hy]
  · intro k _ p n _
    have e : (Polynomial.X ^ n - 1 : Polynomial k).derivative.eval 1 = (n : k) := by
      simp [Polynomial.derivative_X_pow]
    rw [e]
    exact ⟨fun h => (CharP.cast_eq_zero_iff k p n).mpr h,
      fun h h0 => h ((CharP.cast_eq_zero_iff k p n).mp h0)⟩
  · intro G _ p hp
    constructor
    · intro n hc
      have hb : (p : ℤ) * p.gcdA n + (n : ℤ) * p.gcdB n = 1 := by
        rw [← Nat.gcd_eq_gcd_ab, hc]; rfl
      have key : ∀ x : G, p.gcdB n • (n • x) = x := by
        intro x
        have h0 : ((p : ℤ) * p.gcdA n) • x = 0 := by
          rw [mul_comm, mul_smul, natCast_zsmul, hp, smul_zero]
        calc p.gcdB n • (n • x) = ((n : ℤ) * p.gcdB n) • x := by
              rw [mul_comm, mul_smul, natCast_zsmul]
          _ = ((p : ℤ) * p.gcdA n + (n : ℤ) * p.gcdB n) • x := by
              rw [add_smul, h0, zero_add]
          _ = x := by rw [hb, one_smul]
      constructor
      · intro a b h
        have h' : n • a = n • b := h
        rw [← key a, ← key b, h']
      · intro x
        refine ⟨p.gcdB n • x, ?_⟩
        show n • (p.gcdB n • x) = x
        rw [smul_comm]; exact key x
    · rintro ⟨x, hx⟩ h
      apply hx
      apply h
      show p • x = p • (0 : G)
      rw [hp, smul_zero]
  · intro K _ n h
    constructor
    · intro x hx
      apply h.1
      show n • x = n • (0 : K)
      rw [hx, smul_zero]
    · have : (n • AddMonoidHom.id K).range = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy⟩ := h.2 x
        exact ⟨y, by simpa using hy⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [QuotientAddGroup.eq, this]
      trivial
