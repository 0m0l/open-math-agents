import OMAStatements.S_mo_484138
import Mathlib.RingTheory.Ideal.Quotient.Defs

open OMA.S_mo_484138

namespace TruncationProof

variable {A : Type} [Ring A] {g : ℤ → AddSubgroup A} {d : A →+ A}
  {n : ℤ} {x : A}

lemma atZero : x ∈ truncLe0 A g d 0 ↔ x ∈ g 0 ∧ d x = 0 := by
  unfold truncLe0
  rw [if_neg (by decide), if_pos rfl]
  rfl

lemma positive (hn : 0 < n) (hx : x ∈ truncLe0 A g d n) : x = 0 := by
  simpa [truncLe0, hn.not_gt, hn.ne'] using hx

lemma incl (hx : x ∈ truncLe0 A g d n) : x ∈ g n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · simpa [truncLe0, h] using hx
  · exact (atZero.mp hx).1
  · rw [positive h hx]
    exact zero_mem _

lemma cycle (hn : n ≤ 0) (hx : x ∈ g n) (hd : d x = 0) :
    x ∈ truncLe0 A g d n := by
  rcases hn.eq_or_lt with rfl | h
  · exact atZero.mpr ⟨hx, hd⟩
  · simpa [truncLe0, h] using hx

end TruncationProof

open TruncationProof

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A inst g d dg ac
    obtain ⟨unit, mul, sq, shift, leib⟩ := dg
    have du : d 1 = 0 := by
      have h := leib 0 1 1 unit
      simpa using h.symm
    have tr : IsDGAlgebra A (truncLe0 A g d) d := by
      refine ⟨atZero.mpr ⟨unit, du⟩, ?_, sq, ?_,
        fun m a b ha => leib m a b (incl ha)⟩
      · intro m n a b ha hb
        by_cases hm : 0 < m
        · rw [positive hm ha, zero_mul]
          exact zero_mem _
        by_cases hn : 0 < n
        · rw [positive hn hb, mul_zero]
          exact zero_mem _
        have hab := mul m n a b (incl ha) (incl hb)
        by_cases h : m + n < 0
        · simpa [truncLe0, h] using hab
        have em : m = 0 := by omega
        have en : n = 0 := by omega
        subst m n
        apply cycle (by decide) hab
        rw [leib 0 a b (incl ha), (atZero.mp ha).2, (atZero.mp hb).2]
        simp
      · intro n x hx
        rcases lt_trichotomy n 0 with h | rfl | h
        · exact cycle (by omega) (shift n x (incl hx)) (sq x)
        · rw [(atZero.mp hx).2]
          exact zero_mem _
        · rw [positive h hx, map_zero]
          exact zero_mem _
    have liftB (n : ℤ) (x : A) (hx : x ∈ truncLe0 A g d n)
        (hb : ∃ y, y ∈ g (n - 1) ∧ d y = x) :
        ∃ y, y ∈ truncLe0 A g d (n - 1) ∧ d y = x := by
      by_cases h : 0 < n
      · exact ⟨0, zero_mem _, (map_zero d).trans (positive h hx).symm⟩
      obtain ⟨y, hy, e⟩ := hb
      exact ⟨y, by simpa [truncLe0, show n - 1 < 0 by omega] using hy, e⟩
    refine ⟨tr, ⟨fun _ _ hx => incl hx, fun _ => rfl⟩, ?_, ?_⟩
    · intro n
      refine ⟨fun x hx _ => liftB n x hx, ?_⟩
      intro x hx dx
      by_cases h : n ≤ 0
      · exact ⟨x, cycle h hx dx, dx, 0, zero_mem _, by simp⟩
      obtain ⟨y, hy, e⟩ := ac n (by omega) x hx dx
      exact ⟨0, zero_mem _, map_zero _, y, hy, by simp [e]⟩
    let Z : Subring A :=
      { truncLe0 A g d 0 with
        one_mem' := tr.1
        mul_mem' := fun {a b} ha hb => by
          simpa using tr.2.1 0 0 a b ha hb }
    have closed (a : Z) : (a : A) ∈ g 0 ∧ d (a : A) = 0 :=
      atZero.mp a.property
    let I : Ideal Z :=
      { carrier := {a | ∃ y : A, y ∈ g (-1) ∧ d y = (a : A)}
        zero_mem' := ⟨0, zero_mem _, map_zero d⟩
        add_mem' := by
          rintro a b ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
          exact ⟨y + z, add_mem hy hz, by rw [map_add, ey, ez]; rfl⟩
        smul_mem' := by
          rintro a b ⟨y, hy, ey⟩
          refine ⟨(a : A) * y, by simpa using mul 0 (-1) a y (closed a).1 hy, ?_⟩
          change d _ = (a : A) * (b : A)
          rw [leib 0 a y (closed a).1, (closed a).2, ey]
          simp }
    letI : I.IsTwoSided := by
      constructor
      rintro a b ⟨y, hy, ey⟩
      refine ⟨y * (b : A), by simpa using mul (-1) 0 y b hy (closed b).1, ?_⟩
      change d _ = (a : A) * (b : A)
      rw [leib (-1) y b hy, ey, (closed b).2]
      simp
    refine ⟨Z, Z ⧸ I, inferInstance, Ideal.Quotient.mk I, fun _ => Iff.rfl,
      ?_, fun _ h => Ideal.Quotient.eq_zero_iff_mem.mp h, Ideal.Quotient.mk_surjective, ?_⟩
    · intro x y hy
      let z : Z := ⟨d y, atZero.mpr ⟨by simpa using shift (-1) y hy, sq y⟩⟩
      have hz : z ∈ I := ⟨y, hy, rfl⟩
      exact ⟨z, rfl, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]⟩
    · intro n hn
      refine ⟨fun x hx dx => liftB n x hx (ac n hn x (incl hx) dx), ?_⟩
      intro x hx _
      have e : x = 0 := by simpa [concDeg0, hn] using hx
      exact ⟨0, zero_mem _, by simp [e]⟩
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ?_, ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp, by simp, ?_⟩
      intro m a b _
      simp
    · intro h
      obtain ⟨y, _, e⟩ := h 1 (by simp) rfl
      exact zero_ne_one e
    · intro H inst φ f iso
      have h := f.1 1 1 (by simp)
      have e : φ 1 = 0 := by simpa only [concDeg0, if_neg (show (1 : ℤ) ≠ 0 by decide),
        AddSubgroup.mem_bot] using h
      obtain ⟨y, _, ey⟩ := iso.1 1 (by simp) rfl ⟨0, zero_mem _, e.symm⟩
      exact zero_ne_one ey
  · intro R inst B C bAdd bMod cAdd cMod dB dC p σ sqB sqC comm sec contract
    obtain ⟨s, hs⟩ := contract
    constructor
    · intro n c hc
      exact ⟨s n c, by simpa [hc] using hs n c⟩
    · refine ⟨fun n => (dB n).comp ((σ n).comp (s n)) +
        (σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1))), ?_, ?_⟩
      · intro n c
        simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, comm, sec, hs]
      · intro n c
        simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, sqB, sqC,
          map_zero, zero_add, add_zero]
