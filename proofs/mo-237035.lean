import OMAStatements.S_mo_237035
import Mathlib

private lemma scaleRat {a : AddSubgroup ℚ} (t : a) (ht : (t : ℚ) ≠ 0) (g : AddMonoid.End a) (y : a) : (g y : ℚ) = ((g t : ℚ) / t) * y := by
  let q : ℚ := y / (t : ℚ)
  have hy : (y : ℚ) = q * t := by dsimp [q]; field_simp
  have he : (q.den : ℤ) • y = q.num • t := by
    apply Subtype.ext
    change (q.den : ℤ) • (y : ℚ) = q.num • (t : ℚ)
    simp only [zsmul_eq_mul, Int.cast_natCast]
    calc
      _ = (q * q.den) * t := by rw [hy]; ring
      _ = _ := by rw [Rat.mul_den_eq_num]
  have h := congrArg g he
  simp only [map_zsmul] at h
  have h' := congrArg (fun z : a => (z : ℚ)) h
  change (q.den : ℤ) • (g y : ℚ) = q.num • (g t : ℚ) at h'
  simp only [zsmul_eq_mul, Int.cast_natCast, ← Rat.mul_den_eq_num q] at h'
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hh : (g y : ℚ) = q * (g t : ℚ) := by apply mul_left_cancel₀ hd; linear_combination h'
  rw [hh, hy]; field_simp
  <;> ring

private lemma principalRat {R : Type*} [CommRing R] (f : R →+* ℚ) (hf : Function.Injective f) : IsPrincipalIdealRing R := by
  constructor
  intro I
  let J := I.comap (Int.castRingHom R)
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal J
  have hmem : (d : R) ∈ I := by
    change d ∈ J
    rw [hd]
    exact Ideal.subset_span (by simp)
  refine ⟨⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hmem)⟩⟩
  intro x hx
  let q := f x
  have he : x * (q.den : R) = (q.num : R) := by
    apply hf
    simpa [q] using Rat.mul_den_eq_num q
  have hn : q.num ∈ J := by
    change (q.num : R) ∈ I
    rw [← he, mul_comm]
    exact I.mul_mem_left _ hx
  rw [hd, Ideal.mem_span_singleton] at hn
  obtain ⟨k,hk⟩ := hn
  obtain ⟨u,v,h⟩ := q.isCoprime_num_den
  have hh : (u : R) * (q.num : R) + (v : R) * (q.den : R) = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using congrArg (fun n : ℤ => (n : R)) h
  rw [Ideal.mem_span_singleton]
  refine ⟨(k : R) * ((u : R)*x + v), ?_⟩
  calc
    x = x * ((u : R) * q.num + (v : R) * q.den) := by rw [hh, mul_one]
    _ = (q.num : R) * ((u : R)*x + v) := by linear_combination (v : R) * he
    _ = _ := by rw [hk, Int.cast_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by
  intro a ha
  obtain ⟨z,hz,h0⟩ := SetLike.exists_of_lt (lt_of_le_of_ne bot_le (Ne.symm ha))
  let t : a := ⟨z,hz⟩
  have ht : (t : ℚ) ≠ 0 := h0
  let C := Subring.center (AddMonoid.End a)
  let f : C →+* ℚ := {
    toFun := fun g => ((g.val t : a) : ℚ) / t
    map_zero' := by simp
    map_one' := by change (t : ℚ) / t = 1; exact div_self ht
    map_add' := by intro g h; change ((g.val t : ℚ) + (h.val t : ℚ)) / _ = _; ring
    map_mul' := by intro g h; change (g.val (h.val t) : ℚ) / _ = _; rw [scaleRat t ht g.val (h.val t)]; ring }
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    ext y
    change (g.val y : ℚ) = (h.val y : ℚ)
    rw [scaleRat t ht g.val, scaleRat t ht h.val]; exact congrArg (fun r : ℚ => r * y) he
  exact ⟨hf.isDomain f, principalRat f hf⟩
