import OMAReductions.R_oeis_a046932_R1_H2_R1

/-!
# The degree-three row of OEIS A046932

Let q be a positive power of two. In the degree-seven extension of the
q-element field, the nonzero elements satisfying y^(q^3) = y^q + y generate
the entire multiplicative group. This implies that the period of the
trinomial of degree q^2+q+1 is divisible by (q^7-1)/(q-1).
The two hypotheses concern only rows k ≥ 4, using subgroup generation for
large q and prime-power witnesses for small q.

Source: https://oeis.org/A046932
-- Credit: @jiyongparkphysics
-/

namespace OMA.R_oeis_a046932_R1_H2_R1_H2_R1

namespace A046932K3
open Polynomial
open scoped Polynomial

theorem exists_full_degree (F E : Type*) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] [CharP F 2] [CharP E 2] (q : ℕ) (hq : Fintype.card F = q)
    (hE : Fintype.card E = q^7) (hr : Module.finrank F E = 7) :
    ∃ y : E, y ≠ 0 ∧ y^(q^3) = y^q+y ∧ (minpoly F y).natDegree = 7 := by
  classical
  have hq1 : 1 < q := hq ▸ Fintype.one_lt_card
  have h42 : q^2 < q^4 := Nat.pow_lt_pow_right hq1 (by decide)
  have h41 : q < q^4 := by simpa using (Nat.pow_lt_pow_right hq1 (by decide : 1 < 4))
  have h40 : 1 < q^4 := hq1.trans h41
  have d42 : ((X^(q^4)+X^(q^2) : E[X])).natDegree = q^4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using h42)]
    simp
  have d421 : ((X^(q^4)+X^(q^2)+X^q : E[X])).natDegree = q^4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [d42] using h41)]
    exact d42
  let P : E[X] := X^(q^4)+X^(q^2)+X^q+X
  have hd : P.natDegree = q^4 := by
    dsimp only [P]
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [d421] using h40)]
    exact d421
  have hn : P ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  obtain ⟨z,hz⟩ := P.exists_eval_ne_zero_of_natDegree_lt_card hn (by
    rw [Cardinal.mk_fintype, hd, hE]
    exact_mod_cast (Nat.pow_lt_pow_right hq1 (by decide : 4 < 7)))
  let t (i : ℕ) := z^(q^i)
  let y := t 4 + t 2 + t 1 + t 0
  have hy : y ≠ 0 := by simpa [y,t,P] using hz
  have ha1 (a b : E) : (a+b)^q=a^q+b^q := by
    rw [←hq]
    exact (FiniteField.frobeniusAlgHom F E).map_add a b
  have ha (r : ℕ) (a b : E) : (a+b)^(q^r)=a^(q^r)+b^(q^r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, ha1]
  have ht (i r : ℕ) : (t i)^(q^r)=t (i+r) := by
    simp only [t,pow_add,pow_mul]
  have hp (r : ℕ) : y^(q^r) = t (4+r)+t (2+r)+t (1+r)+t (0+r) := by
    simp only [y,ha,ht]
  have h7 : t 7 = t 0 := by simp [t,←hE,FiniteField.pow_card]
  have hs (a : E) : a+a=0 := by
    have h2 : (2:E) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero E 2
    rw [← two_mul,h2,zero_mul]
  have hy3 : y^(q^3)=y^q+y := by
    have h1 : y^q = t 5 + t 3 + t 2 + t 1 := by simpa using hp 1
    rw [hp,h1]
    change t 7+t 5+t 4+t 3 = (t 5+t 3+t 2+t 1)+(t 4+t 2+t 1+t 0)
    rw [h7]
    linear_combination -hs (t 2)-hs (t 1)
  refine ⟨y,hy,hy3,?_⟩
  have dvd : (minpoly F y).natDegree ∣ 7 := by
    rw [←hr]
    exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral y)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp dvd with hdeg | hdeg
  · obtain ⟨c,hc⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
    have hcq (r : ℕ) : y^(q^r) = y := by
      rw [←hc,←map_pow,←hq,FiniteField.pow_card_pow]
    have h1 : y^q = y := by simpa using hcq 1
    rw [hcq 3,h1,hs] at hy3
    exact (hy hy3).elim
  · exact hdeg

end A046932K3

namespace A046932.FanoRow

variable {E : Type*} [Field E]


theorem root_add {φ : E →+* E} {u v : E} (hu : (φ (φ (φ u)) = φ u + u)) (hv : (φ (φ (φ v)) = φ v + v)) :
    (φ (φ (φ (u + v))) = φ (u + v) + (u + v)) := by
  simp only [map_add, hu, hv]
  ring

theorem root_fixed_mul {φ : E →+* E} {c u : E} (hc : φ c = c) (hu : (φ (φ (φ u)) = φ u + u)) :
    (φ (φ (φ (c * u))) = φ (c * u) + (c * u)) := by
  simp only [map_mul, hc, hu, mul_add]

theorem root_sq [CharP E 2] {φ : E →+* E} {u : E} (hu : (φ (φ (φ u)) = φ u + u)) : (φ (φ (φ (u ^ 2))) = φ (u ^ 2) + (u ^ 2)) := by
  simp only [map_pow, hu, CharTwo.add_sq]

private theorem remove_factor (H : Subgroup Eˣ) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hprod : Units.mk0 (u * v) (mul_ne_zero hu hv) ∈ H) (hunit : Units.mk0 u hu ∈ H) :
    Units.mk0 v hv ∈ H := by
  have he : Units.mk0 (u * v) (mul_ne_zero hu hv) = Units.mk0 u hu * Units.mk0 v hv :=
    Units.ext rfl
  exact (H.mul_mem_cancel_left hunit).mp (he ▸ hprod)

/-- A subgroup containing the nonzero roots contains all nonzero values of monic
quadratics at a nonzero root y, provided y+b is nonzero for their linear coefficient b.
For a degree-seven y both nonvanishing conditions follow immediately from its degree. -/
theorem monicQuadratic_mem [CharP E 2] {φ : E →+* E} (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ u)) = φ u + u) → Units.mk0 u hu ∈ H)
    {y b c : E} (hy : y ≠ 0) (hroot : (φ (φ (φ y)) = φ y + y)) (hb : φ b = b) (hc : φ c = c)
    (hl : y + b ≠ 0) (hq : y ^ 2 + b * y + c ≠ 0) :
    Units.mk0 (y ^ 2 + b * y + c) hq ∈ H := by
  have hlinRoot : (φ (φ (φ (y * (y + b)))) = φ (y * (y + b)) + (y * (y + b))) := by
    rw [show y * (y + b) = y ^ 2 + b * y by ring]
    exact root_add (root_sq hroot) (root_fixed_mul hb hroot)
  have hlin : Units.mk0 (y + b) hl ∈ H :=
    remove_factor H hy hl (contains _ _ hlinRoot) (contains _ _ hroot)
  have hchar : (2 : E) = 0 := CharTwo.two_eq_zero
  have hnum : y * ((y + b) * (y ^ 2 + b * y + c)) =
      (y ^ 2) ^ 2 + (b ^ 2 + c) * y ^ 2 + (b * c) * y := by
    calc
      _ = (y ^ 2) ^ 2 + (b ^ 2 + c) * y ^ 2 + (b * c) * y + 2 * (b * y ^ 3) := by ring
      _ = _ := by rw [hchar, zero_mul, add_zero]
  have hnumRoot : (φ (φ (φ (y * ((y + b) * (y ^ 2 + b * y + c))))) = φ (y * ((y + b) * (y ^ 2 + b * y + c))) + (y * ((y + b) * (y ^ 2 + b * y + c)))) := by
    rw [hnum]
    exact root_add (root_add (root_sq (root_sq hroot))
      (root_fixed_mul (by simp only [map_add, map_pow, hb, hc]) (root_sq hroot)))
      (root_fixed_mul (by simp only [map_mul, hb, hc]) hroot)
  exact remove_factor H hl hq
    (remove_factor H hy (mul_ne_zero hl hq) (contains _ _ hnumRoot) (contains _ _ hroot)) hlin

/-- Roots and fixed scalars together form a larger additive space whose nonzero
elements lie in the same multiplicative subgroup. -/
theorem translatedRoot_mem [CharP E 2] {φ : E →+* E} (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ u)) = φ u + u) → Units.mk0 u hu ∈ H)
    {y u c : E} (hy : y ≠ 0) (hyRoot : (φ (φ (φ y)) = φ y + y)) (huRoot : (φ (φ (φ u)) = φ u + u))
    (hc : φ c = c) (hs : u + c ≠ 0) : Units.mk0 (u + c) hs ∈ H := by
  by_cases hu : u = 0
  · subst u
    have hc0 : c ≠ 0 := by simpa only [zero_add] using hs
    simp only [zero_add]
    apply remove_factor H hy hc0 _ (contains _ _ hyRoot)
    apply contains
    rw [mul_comm]
    exact root_fixed_mul hc hyRoot
  · apply remove_factor H hu hs _ (contains _ _ huRoot)
    apply contains
    rw [show u * (u + c) = u ^ 2 + c * u by ring]
    exact root_add (root_sq huRoot) (root_fixed_mul hc huRoot)

/-- A characteristic-two cubic becomes a translated linearized polynomial after
multiplication by its indicated linear factor. -/
theorem monicCubic_mem [CharP E 2] {φ : E →+* E} (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ u)) = φ u + u) → Units.mk0 u hu ∈ H)
    {y a b c : E} (hy : y ≠ 0) (hr : (φ (φ (φ y)) = φ y + y))
    (ha : φ a = a) (hb : φ b = b) (hc : φ c = c)
    (hl : y + a ≠ 0) (hf : y ^ 3 + a * y ^ 2 + b * y + c ≠ 0) :
    Units.mk0 (y ^ 3 + a * y ^ 2 + b * y + c) hf ∈ H := by
  apply remove_factor H hl hf _ (translatedRoot_mem H contains hy hr hr ha hl)
  set v := y ^ 3 + a * y ^ 2 + b * y + c
  have eqn : (y + a) * v = ((y ^ 2) ^ 2 + (a ^ 2 + b) * y ^ 2 + (a * b + c) * y) + a * c := by
    calc
      _ = ((y ^ 2) ^ 2 + (a ^ 2 + b) * y ^ 2 + (a * b + c) * y) + a * c +
          2 * (a * y ^ 3) := by dsimp [v]; ring
      _ = _ := by rw [show (2 : E) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]
  have hn := mul_ne_zero hl hf
  change (y + a) * v ≠ 0 at hn
  rw [eqn] at hn
  have hval := translatedRoot_mem H contains hy hr
      (root_add (root_add (root_sq (root_sq hr))
        (root_fixed_mul (by simp only [map_add, map_pow, ha, hb]) (root_sq hr)))
        (root_fixed_mul (by simp only [map_add, map_mul, ha, hb, hc]) hr))
      (by simp only [map_mul, ha, hc]) hn
  have heunit : Units.mk0 ((y + a) * v) (mul_ne_zero hl hf) = Units.mk0 _ hn :=
    Units.ext eqn
  exact heunit.symm ▸ hval

/-- All nonzero cubic, quadratic, linear, and constant values belong to H.
The linear multiplier a*y+b cancels the cubic term in the product. -/
theorem poly3_mem [CharP E 2] {φ : E →+* E} (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ u)) = φ u + u) → Units.mk0 u hu ∈ H)
    {y a b c d : E} (hy : y ≠ 0) (hr : (φ (φ (φ y)) = φ y + y)) (hnot : φ y ≠ y)
    (ha : φ a = a) (hb : φ b = b) (hc : φ c = c) (hd : φ d = d)
    (hf : a * y ^ 3 + b * y ^ 2 + c * y + d ≠ 0) :
    Units.mk0 (a * y ^ 3 + b * y ^ 2 + c * y + d) hf ∈ H := by
  by_cases hl : a * y + b = 0
  · have ht : a * φ y + b = 0 := by
      simpa only [map_zero, map_add, map_mul, ha, hb] using congrArg φ hl
    have hab : a = 0 := by
      by_contra h
      exact hnot (mul_left_cancel₀ h (add_right_cancel (ht.trans hl.symm)))
    subst a
    simp only [zero_mul, zero_add] at hl
    subst b
    have hcd : c * y + d ≠ 0 := by simpa only [zero_mul, zero_add] using hf
    simpa only [zero_mul, zero_add] using
      translatedRoot_mem H contains hy hr (root_fixed_mul hc hr) hd hcd
  · have hlin := translatedRoot_mem H contains hy hr (root_fixed_mul ha hr) hb hl
    apply remove_factor H hl hf _ hlin
    let P := a * y ^ 3 + b * y ^ 2 + c * y + d
    have eqn : (a * y + b) * P = (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 +
        (a * d + b * c) * y) + b * d := by
      calc
        _ = (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 +
          (a * d + b * c) * y) + b * d + 2 * (a * b * y ^ 3) := by dsimp [P]; ring
        _ = _ := by rw [show (2 : E) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]
    have hn : (a * y + b) * P ≠ 0 := mul_ne_zero hl hf
    have hn' := hn
    rw [eqn] at hn'
    have hr' : (φ (φ (φ (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 + (a * d + b * c) * y))) = φ (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 + (a * d + b * c) * y) + (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 + (a * d + b * c) * y)) :=
      root_add (root_add
      (root_fixed_mul (by simp only [map_pow, ha]) (root_sq (root_sq hr)))
      (root_fixed_mul (by simp only [map_add, map_mul, map_pow, ha, hb, hc]) (root_sq hr)))
      (root_fixed_mul (by simp only [map_add, map_mul, ha, hb, hc, hd]) hr)
    have hval := translatedRoot_mem H contains hy hr hr' (by simp only [map_mul, hb, hd]) hn'
    have heunit : Units.mk0 ((a * y + b) * P) hn = Units.mk0 _ hn' := Units.ext eqn
    exact heunit.symm ▸ hval

end A046932.FanoRow

namespace A046932.HalfSpace

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- If a multiplicative subgroup contains all nonzero elements of a subspace of
strictly more than half the extension degree, it contains every unit. -/
theorem eq_top_of_twice_finrank_gt (W : Submodule F E) (H : Subgroup Eˣ)
    (hW : Module.finrank F E < 2 * Module.finrank F W)
    (hmem : ∀ z : Eˣ, (z : E) ∈ W → z ∈ H) : H = ⊤ := by
  apply top_unique
  intro t _
  let e : E ≃ₗ[F] E := (LinearEquiv.smulOfUnit (M := E) t).restrictScalars F
  let T : Submodule F E := W.map e.toLinearMap
  have hT : Module.finrank F T = Module.finrank F W := e.finrank_map_eq W
  have hnon : W ⊓ T ≠ ⊥ := by
    intro h
    have hd : Disjoint W T := disjoint_iff.mpr h
    have hle := Submodule.finrank_add_finrank_le_of_disjoint hd
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnon
  obtain ⟨w, hw, hwv⟩ := hv.2
  have hmul : (t : E) * w = v := hwv
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    simp [← hmul, h]
  have ha := hmem (Units.mk0 v hv0) hv.1
  have hb := hmem (Units.mk0 w hw0) hw
  have heq : t * Units.mk0 w hw0 = Units.mk0 v hv0 := Units.ext hmul
  rw [← heq] at ha
  simpa using H.mul_mem ha (H.inv_mem hb)


end A046932.HalfSpace

namespace A046932.FanoRow

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [CharP E 2]

/-- A nonfixed root of degree seven puts all units of a seven-dimensional
extension in the subgroup generated by the nonzero roots. -/
theorem eq_top_of_degree_seven (φ : E →+* E)
    (hfix : ∀ a : F, φ (algebraMap F E a) = algebraMap F E a)
    (hdim : Module.finrank F E = 7) (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ u)) = φ u + u) → Units.mk0 u hu ∈ H)
    (y : E) (hy : y ≠ 0) (hr : (φ (φ (φ y)) = φ y + y)) (hnot : φ y ≠ y)
    (hydeg : (minpoly F y).natDegree = 7) : H = ⊤ := by
  let b : Fin 4 → E := fun j => y ^ (j : ℕ)
  let W : Submodule F E := Submodule.span F (Set.range b)
  have hli : LinearIndependent F b := by
    let j : Fin 4 → Fin (minpoly F y).natDegree := fun i => ⟨i.val, by omega⟩
    exact (linearIndependent_pow (K := F) y).comp j (fun i k h =>
      Fin.ext (congrArg (fun x : Fin (minpoly F y).natDegree => x.val) h))
  have hfour : Module.finrank F W = 4 := by
    simpa [W] using finrank_span_eq_card hli
  apply A046932.HalfSpace.eq_top_of_twice_finrank_gt W H (by omega)
  intro z hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hz
  let d : Fin 4 → E := fun j => algebraMap F E (c j)
  have hs : d 3 * y^3 + d 2 * y^2 + d 1 * y + d 0 = (z : E) := by
    simp [b, Fin.sum_univ_succ, Algebra.smul_def] at hc
    dsimp [d]
    rw [← hc]
    ring
  have hnon : d 3 * y^3 + d 2 * y^2 + d 1 * y + d 0 ≠ 0 := hs ▸ z.ne_zero
  have hm := poly3_mem H contains hy hr hnot (hfix (c 3)) (hfix (c 2)) (hfix (c 1))
    (hfix (c 0)) hnon
  have heq : Units.mk0 _ hnon = z := Units.ext hs
  exact heq ▸ hm


end A046932.FanoRow

namespace A046932Period
open Polynomial
open scoped Polynomial

private theorem ann_iff (n i : ℕ) :
    (X^n+X+1 : (ZMod 2)[X]) ∣ X^i+1 ↔
    AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X]) ^ i = 1 := by
  rw [← AdjoinRoot.mk_eq_zero]
  simp only [map_add,map_pow,map_one,AdjoinRoot.mk_X]
  have hh : (1 : AdjoinRoot (X^n+X+1 : (ZMod 2)[X])) + 1 = 0 := by
    simpa only [map_add,map_one,map_zero] using
      congrArg (AdjoinRoot.mk (X^n+X+1 : (ZMod 2)[X])) (show (1 : (ZMod 2)[X]) + 1 = 0 by
        simpa only [map_add,map_one,map_zero] using
          congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (1 : ZMod 2) + 1 = 0 by decide))
  constructor
  · intro h; linear_combination h - hh
  · rintro h; rw [h]; exact hh

private theorem period_order (n : ℕ) :
    OMA.S_oeis_a046932.a n = orderOf (AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X])) := by
  classical
  let x := AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X])
  unfold OMA.S_oeis_a046932.a
  simp_rw [ann_iff]
  change sInf {m : ℕ | 0 < m ∧ x^m=1} = orderOf x
  by_cases hx : orderOf x = 0
  · have he : {m : ℕ | 0 < m ∧ x^m=1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact orderOf_eq_zero_iff'.mp hx m hm.1 hm.2
    rw [he,Nat.sInf_empty,hx]
  · have hmem : orderOf x ∈ {m : ℕ | 0 < m ∧ x^m=1} := ⟨Nat.pos_of_ne_zero hx,pow_orderOf_eq_one x⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hs := Nat.sInf_mem ⟨_,hmem⟩
    exact Nat.le_of_dvd hs.1 (orderOf_dvd_of_pow_eq_one hs.2)

theorem root_period {E : Type*} [Field E] [CharP E 2] (n : ℕ) (x : E)
    (hx : x^n + x + 1 = 0) : x^(OMA.S_oeis_a046932.a n) = 1 := by
  let := ZMod.algebra E 2
  have hh : (X^n+X+1 : (ZMod 2)[X]) ∣ X^(OMA.S_oeis_a046932.a n)+1 := by
    apply (ann_iff _ _).mpr
    rw [period_order]
    exact pow_orderOf_eq_one _
  obtain ⟨g,hg⟩ := hh
  have h := congrArg (Polynomial.aeval x) hg
  simp only [map_mul,map_add,map_one,map_pow,aeval_X,hx,zero_mul] at h
  have htwo : (1:E)+1=0 := by
    simpa only [map_add,map_one,map_zero] using congrArg (algebraMap (ZMod 2) E)
      (show (1 : ZMod 2)+1=0 by decide)
  linear_combination h - htwo

theorem a_three : OMA.S_oeis_a046932.a 3 = 7 := by
  rw [period_order]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · apply (ann_iff _ _).mp
    refine ⟨X^4+X^2+X+1, ?_⟩
    have ht (z : (ZMod 2)[X]) : z+z=0 := by
      have h : (2:(ZMod 2)[X])=0 := by
        simpa only [map_ofNat,map_zero] using congrArg (C : (ZMod 2) →+* (ZMod 2)[X]) (show (2:ZMod 2)=0 by decide)
      rw [← two_mul,h,zero_mul]
    linear_combination -(ht (X^5)) - (ht (X^4)) - (ht (X^3)) - (ht (X^2)) - (ht X)
  · intro p hp hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h | h
    · exact (hp.ne_one h).elim
    subst p
    intro hpw
    have hh := (ann_iff 3 (7/7)).mpr hpw
    have hne : (X^(7/7:ℕ)+1 : (ZMod 2)[X]) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
      norm_num [Polynomial.coeff_X_pow] at hc
    have hle := Polynomial.natDegree_le_of_dvd hh hne
    have hdeg : (X^3+X+1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    have hsmall : (X^(7/7:ℕ)+1 : (ZMod 2)[X]).natDegree ≤ 1 := by compute_degree!
    omega

theorem of_kernel_generates_general {E : Type*} [Field E] [Fintype E] [CharP E 2] (q k r : ℕ)
    (hq : 1 < q) (hcard : Fintype.card E = q^r)
    (gen : ∀ H : Subgroup Eˣ, (∀ (y : E) (hy : y ≠ 0),
      y^(q^k) = y^q+y → Units.mk0 y hy ∈ H) → H = ⊤) :
    (q^r-1)/(q-1) ∣ OMA.S_oeis_a046932.a ((q^k-1)/(q-1)) := by
  classical
  let N := (q^k-1)/(q-1)
  let e := OMA.S_oeis_a046932.a N
  let H := (powMonoidHom ((q-1)*e) : Eˣ →* Eˣ).ker
  have ht : H = ⊤ := by
    apply gen
    intro y hy hroot
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have hexp : (q-1)*N+1 = q^k := by
      dsimp [N]
      rw [Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q k)]
      exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
    have hp : (y^(q-1))^N = y^(q-1)+1 := by
      apply mul_right_cancel₀ hy
      simpa only [← pow_mul,add_mul,one_mul,← pow_succ,hexp,hq'] using hroot
    have htwo : (1:E)+(1:E)=0 := by
      rw [← Nat.cast_one (R:=E), ← Nat.cast_add]; exact CharP.cast_eq_zero E 2
    have hpoly : (y^(q-1))^N + y^(q-1)+1 = 0 := by
      rw [hp]; linear_combination (y^(q-1)+1)*htwo
    have hper := root_period N (y^(q-1)) hpoly
    change (Units.mk0 y hy)^((q-1)*e) = 1
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one,pow_mul] using hper
  obtain ⟨g,hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=Eˣ)).mp inferInstance
  have hgmem : g ∈ H := ht ▸ Subgroup.mem_top g
  have hpow : g^((q-1)*e)=1 := hgmem
  have h := orderOf_dvd_of_pow_eq_one hpow
  rw [hg,Nat.card_units,Nat.card_eq_fintype_card,hcard] at h
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < q-1 by omega)
  rwa [Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q r)]
theorem period_pos (n : ℕ) (hn : 2 ≤ n) : 0 < OMA.S_oeis_a046932.a n := by
  classical
  let h : (ZMod 2)[X] := X^n+X+1
  let x := AdjoinRoot.root h
  have hm : h.Monic := by
    change (X^n+X+1 : (ZMod 2)[X]).Monic
    rw [add_assoc]
    apply monic_X_pow_add
    rw [← C_1 (R := ZMod 2), degree_X_add_C]
    exact_mod_cast (show 1 < n by omega)
  let : Module.Finite (ZMod 2) (AdjoinRoot h) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot h) := Module.finite_of_finite (ZMod 2)
  have he : x^n + x + 1 = 0 := by
    have hself : AdjoinRoot.mk h h = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk h (X^n+X+1) = 0 at hself
    simpa only [map_add, map_pow, map_one, AdjoinRoot.mk_X] using hself
  have hu : IsUnit x := by
    apply IsUnit.of_mul_eq_one (-(x^(n-1)+1))
    rw [mul_neg, mul_add, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n), mul_one]
    linear_combination -he
  rw [period_order]
  exact hu.isOfFinOrder.orderOf_pos

end A046932Period

namespace A046932Period

/-- The entire k=3 row of the lower divisibility, including m=1. -/
theorem reverse_three (m : ℕ) (hm : 1 ≤ m) :
    (2^(OMA.S_oeis_a046932.a 3 * m)-1)/(2^m-1) ∣
      OMA.S_oeis_a046932.a ((2^(3*m)-1)/(2^m-1)) := by
  classical
  let q := 2^m
  have hq : 1 < q := one_lt_pow₀ (by decide) (by omega)
  have hm0 : m ≠ 0 := by omega
  let F := GaloisField 2 m
  let E := FiniteField.Extension F 2 7
  let : Fintype F := Fintype.ofFinite _
  let : Fintype E := Fintype.ofFinite _
  let : CharP E 2 := (Algebra.charP_iff F E 2).mp inferInstance
  have hf : Fintype.card F = q := (Fintype.card_eq_nat_card).trans (GaloisField.card 2 m hm0)
  have he : Fintype.card E = q^7 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension,← Fintype.card_eq_nat_card,hf]
  have hd : Module.finrank F E = 7 := FiniteField.finrank_extension F 2 7
  rw [a_three, Nat.mul_comm 7 m, pow_mul, Nat.mul_comm 3 m,pow_mul]
  change (q^7-1)/(q-1) ∣ OMA.S_oeis_a046932.a ((q^3-1)/(q-1))
  apply of_kernel_generates_general (E:=E) q 3 7 hq he
  obtain ⟨y,hy,hroot,hdeg⟩ := A046932K3.exists_full_degree F E q hf he hd
  let φ := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hp (z : E) : φ z = z^q := by change z^(Fintype.card F) = _; rw [hf]
  have hp3 (z : E) : φ (φ (φ z)) = z^(q^3) := by
    simp only [hp,←pow_mul]
    congr 1
    ring
  let : CharP E 2 := (Algebra.charP_iff F E 2).mp inferInstance
  have hfix (a : F) : φ (algebraMap F E a) = algebraMap F E a :=
    (FiniteField.frobeniusAlgHom F E).commutes a
  have root (z : E) : (φ (φ (φ z)) = φ z + z) ↔ z^(q^3) = z^q+z := by
    exact Iff.of_eq (by rw [hp3,hp])
  have hn : φ y ≠ y := by
    intro h
    have h' := (root y).mpr hroot
    change φ (φ (φ y)) = φ y + y at h'
    simp only [h] at h'
    exact hy (by linear_combination -h')
  intro H hH
  exact A046932.FanoRow.eq_top_of_degree_seven φ hfix hd H
    (fun z hz h => hH z hz ((root z).mp h)) y hy ((root y).mpr hroot) hn hdeg

end A046932Period

open Polynomial

/-- When the base field is large compared with the short period, the nonzero
roots of the linearized trinomial should generate the extension's unit group. -/
def H1 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → 2 ≤ m →
    let q := 2^m
    let r := OMA.S_oeis_a046932.a k
    (r-1)^2 < q^3 →
    ∀ H : Subgroup (GaloisField 2 (m*r))ˣ,
      (∀ (y : GaloisField 2 (m*r)) (hy : y ≠ 0),
        y^(q^k) = y^q+y → Units.mk0 y hy ∈ H) → H = ⊤

/-- At small base-field sizes each prime power in the putative period may
be witnessed by a different root of the long trinomial. -/
def H2 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → 2 ≤ m →
    let q := 2^m
    let r := OMA.S_oeis_a046932.a k
    q^3 ≤ (r-1)^2 →
    ∀ p j : ℕ, p.Prime → p^j ∣ (q^r-1)/(q-1) →
      ∃ x : AlgebraicClosure (ZMod 2),
        x^((q^k-1)/(q-1))+x+1 = 0 ∧ p^j ∣ orderOf x

theorem main : H1 → H2 → OMA.R_oeis_a046932_R1_H2_R1.H2 := by
  intro hlarge hsmall k m hk hm
  by_cases hthree : k = 3
  · subst k
    exact A046932Period.reverse_three m (by omega)
  have hk4 : 4 ≤ k := by omega
  let q := 2^m
  let r := OMA.S_oeis_a046932.a k
  have hq : 1 < q := one_lt_pow₀ (by decide) (by omega)
  rw [Nat.mul_comm (OMA.S_oeis_a046932.a k) m,pow_mul,Nat.mul_comm k m,pow_mul]
  change (q^r-1)/(q-1) ∣ OMA.S_oeis_a046932.a ((q^k-1)/(q-1))
  by_cases h : (r-1)^2 < q^3
  · let E := GaloisField 2 (m*r)
    let : Fintype E := Fintype.ofFinite _
    have hrpos : 0 < r := A046932Period.period_pos k (by omega)
    have hc : Fintype.card E = q^r := by
      rw [Fintype.card_eq_nat_card,GaloisField.card 2 (m*r) (Nat.mul_ne_zero (by omega) (by omega)),pow_mul]
    exact A046932Period.of_kernel_generates_general (E:=E) q k r hq hc (hlarge k m hk4 hm h)
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p j hp hd
    obtain ⟨x,hx,hord⟩ := hsmall k m hk4 hm (Nat.le_of_not_gt h) p j hp hd
    exact hord.trans (orderOf_dvd_of_pow_eq_one (A046932Period.root_period _ x hx))

end OMA.R_oeis_a046932_R1_H2_R1_H2_R1
