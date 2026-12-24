import OMAStatements.S_mo_323635
import Mathlib

-- Problem: mo-323635
-- Upstream: https://mathoverflow.net/questions/323635
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_323635

namespace OMA.Aux_mo_323635

lemma exactQuad (p q : ℤ) (n : ℕ) (u : ZMod n)
    (hu : u * ((p : ZMod n)^2 - 4 * q) = 1) (k : ℕ) :
    IsExactAt (hochschildQuad p q n) k := by
  intro x hx
  by_cases hk : k % 2 = 0
  · have hs : (k+1) % 2 ≠ 0 := by omega
    obtain ⟨a,b⟩ := x
    refine ⟨(u * (p * a - 2 * q * b), u * (2 * a - p * b)), ?_⟩
    simp only [hochschildQuad, hs, if_false, quadDerivMul, zmodSqAb, Prod.mk.injEq]
    constructor
    · linear_combination a * hu
    · linear_combination b * hu
  · have hs : (k+1) % 2 = 0 := by omega
    obtain ⟨a,b⟩ := x
    refine ⟨(0,0), ?_⟩
    simp only [hochschildQuad, hk, hs, if_false, if_true, quadDerivMul, zmodSqAb,
      Prod.mk.injEq] at hx ⊢
    constructor
    · linear_combination a * hu - u * p * hx.1 + 2 * u * q * hx.2
    · linear_combination b * hu - 2 * u * hx.1 + u * p * hx.2

lemma res (p q : ℤ) (k : ℕ) : IsExactAt (quadFreeRes p q) k := by
  cases k with
  | zero =>
    intro ⟨a,b,c,d⟩ h
    refine ⟨(b,0,d,0), ?_⟩
    simp [quadFreeRes, quadEnvMu, quadEnvMulU, quadRingAb] at h ⊢
    all_goals grind
  | succ k =>
    intro ⟨a,b,c,d⟩ h
    by_cases hk : k % 2 = 0
    · have hs : (k+1) % 2 ≠ 0 := by omega
      refine ⟨(b,d,0,0), ?_⟩
      simp [quadFreeRes, hk, hs, quadEnvMulU, quadEnvMulV, quadEnvAb] at h ⊢
      all_goals grind
    · have hs : (k+1) % 2 = 0 := by omega
      refine ⟨(b,0,d,0), ?_⟩
      simp [quadFreeRes, hk, hs, quadEnvMulU, quadEnvMulV, quadEnvAb] at h ⊢
      all_goals grind

lemma halfMap (n m : ℕ) (hm : 0 < m) (he : n = 2*m) :
    ∃ f : ZMod n → ZMod 2, ∀ t : ℤ, f (↑(m : ℤ) * (t : ZMod n)) = t := by
  classical
  let g : ℤ → ZMod n := fun t => ↑(m : ℤ) * (t : ZMod n)
  refine ⟨fun x => if h : ∃ t, g t = x then ↑h.choose else 0, fun t => ?_⟩
  have ht : ∃ s, g s = g t := ⟨t,rfl⟩
  change (if h : ∃ s, g s = g t then (↑h.choose : ZMod 2) else 0) = ↑t
  rw [dif_pos ht]
  have hz : (↑((m : ℤ) * (ht.choose - t)) : ZMod n) = 0 := by
    rw [Int.cast_mul, Int.cast_sub, mul_sub, sub_eq_zero]
    exact ht.choose_spec
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [show (n : ℤ) = ↑(2*m : ℕ) by exact_mod_cast he] at hr
  push_cast at hr
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨r, ?_⟩
  apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega)
  push_cast
  linear_combination hr

lemma liftHalf (n m : ℕ) (he : n = 2*m) (x : ZMod n) (hx : 2*x = 0) :
    ∃ t : ℤ, ↑(m : ℤ) * (t : ZMod n) = x := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  have hz : (↑(2*a) : ZMod n) = 0 := by push_cast; exact hx
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [show (n : ℤ) = ↑(2*m : ℕ) by exact_mod_cast he] at hr
  push_cast at hr
  refine ⟨r, ?_⟩
  rw [← Int.cast_mul]
  congr 1
  linarith

lemma twice (n : ℕ) (h : 2 ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod 2) x = 0 ↔ ∃ y : ZMod n, 2*y = x := by
  constructor
  · obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t,rfl⟩
    exact ⟨t, by push_cast; rfl⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

lemma ram (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (k : ℕ) :
    HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2) := by
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
  by_cases hk : k % 2 = 0
  · have hs : (k+1) % 2 ≠ 0 := by omega
    let f := ZMod.castHom hd (ZMod 2)
    refine ⟨fun x => (f x.1, f x.2), ?_, ?_, ?_⟩
    · intro x y _ _
      exact Prod.ext (map_add f _ _) (map_add f _ _)
    · intro ⟨a,b⟩
      obtain ⟨s,rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨t,rfl⟩ := ZMod.intCast_surjective b
      exact ⟨(s,t), by simp [hochschildQuad,hk], Prod.ext (map_intCast f s) (map_intCast f t)⟩
    · intro ⟨a,b⟩ _
      simp only [zmodSqAb, Prod.mk.injEq, f, twice n hd]
      simp [hochschildQuad, hs, quadDerivMul, zmodSqAb]
      intro _ _
      constructor <;> rintro ⟨s,rfl⟩ <;> exact ⟨-s, by ring⟩
  · have hs : (k+1) % 2 = 0 := by omega
    obtain ⟨m,hm⟩ := hd
    obtain ⟨f,hf⟩ := halfMap n m (by omega) hm
    have kill : (2 : ZMod n) * ↑(m : ℤ) = 0 := by
      push_cast
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2*m) n).mpr (by rw [← hm])
    have addf (x y : ZMod n) (hx : 2*x = 0) (hy : 2*y = 0) :
        f (x+y) = f x + f y := by
      obtain ⟨s,rfl⟩ := liftHalf n m hm x hx
      obtain ⟨t,rfl⟩ := liftHalf n m hm y hy
      rw [hf, hf, ← mul_add, ← Int.cast_add, hf, Int.cast_add]
    have zeroF (x : ZMod n) (hx : 2*x = 0) : f x = 0 ↔ 0 = x := by
      constructor
      · obtain ⟨s,rfl⟩ := liftHalf n m hm x hx
        rw [hf, ZMod.intCast_zmod_eq_zero_iff_dvd]
        rintro ⟨t,rfl⟩
        rw [Int.cast_mul, ← mul_assoc, mul_comm _ (↑((2 : ℕ) : ℤ) : ZMod n)]
        push_cast at kill ⊢
        rw [kill, zero_mul]
      · rintro rfl
        simpa using hf 0
    refine ⟨fun x => (f x.1, f x.2), ?_, ?_, ?_⟩
    · intro ⟨a,b⟩ ⟨c,d⟩ hx hy
      simp [hochschildQuad,hk,quadDerivMul,zmodSqAb] at hx hy
      exact Prod.ext (addf a c hx.2 hy.2) (addf b d hx.1 hy.1)
    · intro ⟨a,b⟩
      obtain ⟨s,rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨t,rfl⟩ := ZMod.intCast_surjective b
      refine ⟨(↑(m : ℤ) * (s : ZMod n), ↑(m : ℤ) * (t : ZMod n)), ?_,
        Prod.ext (hf s) (hf t)⟩
      push_cast at kill
      simp [hochschildQuad,hk,quadDerivMul,zmodSqAb,← mul_assoc,kill]
    · intro ⟨a,b⟩ hx
      simp [hochschildQuad,hk,quadDerivMul,zmodSqAb] at hx
      simp [hochschildQuad,hs,zmodSqAb,zeroF a hx.2,zeroF b hx.1]

end OMA.Aux_mo_323635

open OMA.Aux_mo_323635

theorem OMA.solution : type_of% @OMA.S_mo_323635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _
    constructor
    · exact ⟨⟨id, fun _ _ => rfl⟩, fun h => ⟨h,rfl⟩, fun z =>
        ⟨fun h => ⟨z,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩⟩
    · intro k x hx
      refine ⟨x, ?_⟩
      by_cases hk : k % 2 = 0
      · have hs : (k+1) % 2 ≠ 0 := by omega
        simp [hochschildZ, hs]
        rfl
      · have hs : (k+1) % 2 = 0 := by omega
        simp [hochschildZ, hk] at hx
        simp [hochschildZ, hs, hx]
  · intro p q
    refine ⟨?_, res p q⟩
    intro ⟨a,b⟩
    exact ⟨(a,b,0,0), by simp [quadEnvMu,quadRingAb]⟩
  · intro p q n _
    constructor
    · exact ⟨⟨id, fun _ _ => rfl⟩, fun h => ⟨h,rfl⟩, fun z =>
        ⟨fun h => ⟨z,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩⟩
    · intro hg
      obtain ⟨u,v,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
      apply exactQuad p q n u
      simpa using congrArg (Int.cast : ℤ → ZMod n) h
  · intro n hn
    refine ⟨?_, ram n hn⟩
    intro ho
    let a : ZMod n := ↑(n/2 + 1 : ℕ)
    have ha : 2*a = 1 := by
      have h : 2*(n/2+1) = n+1 := by omega
      simpa [a] using congrArg (Nat.cast : ℕ → ZMod n) h
    apply exactQuad 0 1 n (-(a^2))
    push_cast
    linear_combination (2*a+1)*ha
