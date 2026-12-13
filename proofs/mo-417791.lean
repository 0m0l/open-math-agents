import OMAStatements.S_mo_417791

open OMA.S_mo_417791

namespace OMA.Mo417791

lemma precision (p : ℤ) (k : ℕ) (a b : ℤ) (hp : p ≠ 0) (ha : p ∣ a) (hb : p ∣ b) :
    a / p ≡ b / p [ZMOD p^k] ↔ a ≡ b [ZMOD p^(k+1)] := by
  rw [← Int.ModEq.mul_left_cancel_iff' hp, Int.mul_ediv_cancel' ha, Int.mul_ediv_cancel' hb,
    pow_succ']

lemma sum_congr {m : ℤ} {f g : ℕ → ℤ} (n : ℕ) (h : ∀ i, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ Finset.range n, f i) ≡ (∑ i ∈ Finset.range n, g i) [ZMOD m] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add (h n)

lemma improve (p k : ℕ) (a b : ℤ) (hab : a ≡ b [ZMOD (p : ℤ)^(k+1)]) :
    a^p ≡ b^p [ZMOD (p : ℤ)^(k+2)] := by
  have h : a ≡ b [ZMOD (p : ℤ)] := hab.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _))
  have hs : (∑ i ∈ Finset.range p, b^i * a^(p-1-i)) ≡
      (∑ i ∈ Finset.range p, a^i * a^(p-1-i)) [ZMOD (p : ℤ)] :=
    sum_congr p fun i => (h.symm.pow i).mul_right _
  rw [geom_sum₂_self] at hs
  rw [Int.modEq_iff_dvd, ← geom_sum₂_mul, pow_succ' _ (k+1)]
  exact mul_dvd_mul (hs.dvd_iff.mpr (dvd_mul_right _ _)) (Int.modEq_iff_dvd.mp hab)

lemma lift_pow (p k : ℕ) (a b : ℤ) (h : a ≡ b [ZMOD (p : ℤ)]) :
    a^(p^k) ≡ b^(p^k) [ZMOD (p : ℤ)^(k+1)] := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ p, pow_mul, pow_mul]
    exact improve p k _ _ ih

lemma morita_block : morita 169 ≡ 1 [ZMOD 169] := by decide +kernel

lemma morita_half : morita 85 ≡ 99 [ZMOD 169] := by decide +kernel

lemma morita_three : morita 43 ≡ 97 [ZMOD 169] := by decide +kernel

lemma powers_hi : powers 507 ≡ 481 [ZMOD 2197] := by decide +kernel


lemma morita_period (n : ℕ) : morita (n + 169) ≡ morita n [ZMOD 169] := by
  induction n with
  | zero => simpa [morita] using morita_block
  | succ n ih =>
    rw [show n.succ + 169 = (n + 169) + 1 by omega]
    unfold morita at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ _ n]
    apply ih.mul
    simp only [show (13 ∣ n + 169) = (13 ∣ n) by apply propext; omega]
    split
    · exact Int.ModEq.rfl
    · push_cast
      exact Int.add_modEq_right.neg

lemma morita_shift (n t : ℕ) : morita (n + 169*t) ≡ morita n [ZMOD 169] := by
  induction t with
  | zero => simp [Int.ModEq]
  | succ t ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact (morita_period _).trans ih

lemma morita_congr {m n : ℕ} (h : m ≡ n [MOD 169]) : morita m ≡ morita n [ZMOD 169] := by
  have hm := morita_shift (m % 169) (m / 169)
  have hn := morita_shift (n % 169) (n / 169)
  rw [Nat.mod_add_div] at hm hn
  rw [show m % 169 = n % 169 from h] at hm
  exact hm.trans hn.symm

lemma fermat (a : ℤ) : a^13 ≡ a [ZMOD 13] := by
  have ht : ∀ i ∈ Finset.range 13, (i : ℤ)^13 ≡ i [ZMOD 13] := by decide +kernel
  let i := (a % 13).toNat
  have hi : (i : ℤ) ≡ a [ZMOD 13] := by
    rw [show (i : ℤ) = a % 13 by unfold i; omega]
    exact Int.mod_modEq _ _
  have hr : i ∈ Finset.range 13 := Finset.mem_range.mpr (by unfold i; omega)
  exact (hi.symm.pow 13).trans ((ht _ hr).trans hi)

lemma teich (a : ℤ) : Lift a (a^169) := by
  constructor
  · rw [show 169 = 13 * 13 by decide, pow_mul]
    exact (fermat (a^13)).trans (fermat a)
  · rw [← pow_mul, mul_comm, pow_mul]
    exact lift_pow 13 2 _ _ (fermat a)

lemma rep {a b : ℤ} (h : Lift a b) : b ≡ a^169 [ZMOD 2197] := by
  have ht : b^169 ≡ b [ZMOD 2197] := by
    rw [show 169 = 13 * 13 by decide, pow_mul]
    exact (h.2.pow 13).trans h.2
  exact ht.symm.trans (lift_pow 13 2 _ _ h.1)

lemma jacobi_congr {w : ℤ → ℤ} (hw : ∀ a, Lift a (w a)) :
    jacobi w ≡ powers 507 [ZMOD 2197] := by
  unfold jacobi powers
  apply sum_congr
  intro i
  rw [show 507 = 169 * 3 by decide, pow_mul, mul_pow _ _ 169]
  exact ((rep (hw _)).mul (rep (hw _))).pow 3

lemma corrected (m h : ℕ) (hm : m ≡ 43 [MOD 169]) (hh : h ≡ 85 [MOD 169])
    (w : ℤ → ℤ) (hw : ∀ a, Lift a (w a)) :
    jacobi w ≡ powers 507 [ZMOD 2197] ∧ jacobi w ≡ 481 [ZMOD 2197] ∧
    13 ∣ jacobi w ∧ jacobi w / 13 ≡ 37 [ZMOD 169] ∧
    morita h ≡ 99 [ZMOD 169] ∧ (morita h)^2 ≡ -1 [ZMOD 169] ∧
    morita m ≡ 97 [ZMOD 169] ∧ (morita m)^2 ≡ 114 [ZMOD 169] ∧
    (morita m)^2 ≡ morita h * (jacobi w / 13) [ZMOD 169] := by
  have hj := jacobi_congr hw
  have hv := hj.trans powers_hi
  have hd : 13 ∣ jacobi w := (hv.of_dvd (by decide : (13 : ℤ) ∣ 2197)).dvd_iff.mpr (by decide)
  have hq : jacobi w / 13 ≡ 37 [ZMOD 169] :=
    (precision 13 2 _ 481 (by decide) hd (by decide)).mpr hv
  have hh' := (morita_congr hh).trans morita_half
  have hv3 := (morita_congr hm).trans morita_three
  have hm' : (morita m)^2 ≡ 114 [ZMOD 169] := (hv3.pow 2).trans (by decide)
  exact ⟨hj, hv, hd, hq, hh', (hh'.pow 2).trans (by decide), hv3, hm',
    hm'.trans ((hh'.mul hq).trans (by decide : (99 : ℤ) * 37 ≡ 114 [ZMOD 169])).symm⟩

section Gauss

variable {K L : Type*} [Field K] [Fintype K] [CommRing L]

/-- Two copies of K, scaled by 1 and by a nonsquare respectively. -/
def cover (d : K) : Bool × K → K := fun z => if z.1 then d*z.2^2 else z.2^2

omit [Fintype K] in
lemma cross {d x y : K} (hd : ¬ IsSquare d) (he : d*x^2 = y^2) (hx : x ≠ 0) : False := by
  apply hd
  refine ⟨y/x, ?_⟩
  rw [← sq, div_pow, ← he, mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]

lemma fibers [DecidableEq K] {d : K} (hd : ¬ IsSquare d) (z : K) :
    (Finset.univ.filter fun u => cover d u = z).card ≤ 2 := by
  have hn : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0, by simp⟩
  by_cases hz : z = 0
  · subst z
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := (true, (0 : K)))
      (b := (false, (0 : K))))
    rintro ⟨b,x⟩ h
    have he := (Finset.mem_filter.mp h).2
    cases b <;> simp [cover, hn] at he ⊢ <;> exact he
  by_cases hu : ∃ u, cover d u = z
  · obtain ⟨⟨b,x⟩, hx⟩ := hu
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := (b,x)) (b := (b,-x)))
    rintro ⟨c,y⟩ hy
    have h := (Finset.mem_filter.mp hy).2
    have e := h.trans hx.symm
    cases b <;> cases c <;> simp [cover] at h hx e ⊢
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp e
    · exact (cross hd e (fun hy0 => hz (by rw [← h, hy0]; simp))).elim
    · exact (cross hd e.symm (fun hx0 => hz (by rw [← hx, hx0]; simp))).elim
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp (e.resolve_right hn)
  · have he : (Finset.univ.filter fun u => cover d u = z) = ∅ := by
      ext x
      simp [show cover d x ≠ z from fun h => hu ⟨x,h⟩]
    simp [he]

lemma fibers_two [DecidableEq K] {d : K} (hd : ¬ IsSquare d) (z : K) :
    (Finset.univ.filter fun u => cover d u = z).card = 2 := by
  refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun z => (Finset.univ.filter fun u => cover d u = z).card)
    (g := fun _ => 2) (fun i _ => fibers hd i)).mp ?_ z (Finset.mem_univ _)
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Fintype.card_prod, mul_comm]

lemma split_sum {d : K} (hd : ¬ IsSquare d) (f : K → L) :
    (∑ y, f (d*y^2)) + (∑ y, f (y^2)) = 2 * ∑ z, f z := by
  classical
  calc
    _ = ∑ u : Bool × K, f (cover d u) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [cover]
    _ = ∑ z, ∑ u ∈ Finset.univ with cover d u = z, f (cover d u) :=
      (Finset.sum_fiberwise _ (cover d) _).symm
    _ = ∑ z, 2 * f z := by
      refine Fintype.sum_congr _ _ fun z => ?_
      rw [Finset.sum_congr (g := fun _ => f z) rfl (fun u hu => congrArg f
        (Finset.mem_filter.mp hu).2), Finset.sum_const, fibers_two hd, two_nsmul, two_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The change of variables used for the product of the two base-field sums. -/
def changeVars (h2 : (2 : K) ≠ 0) : K × K ≃ K × K where
  toFun u := (u.1 + u.2, u.1 - u.2)
  invFun v := ((v.1 + v.2)/2, (v.1 - v.2)/2)
  left_inv u := by
    ext <;> dsimp <;> field_simp <;> ring
  right_inv v := by
    ext <;> dsimp <;> field_simp <;> ring

lemma gauss_square (h2 : (2 : K) ≠ 0) (χ ψ : K → L)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) :
    (∑ x, χ x * ψ x)^2 = ∑ x, ∑ y, χ (x^2 - y^2) * ψ (2*x) := by
  let f : K × K → L := fun u => (χ u.1 * ψ u.1) * (χ u.2 * ψ u.2)
  calc
    _ = ∑ u : K × K, f u := by
      rw [sq, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [f, Finset.mul_sum]
    _ = ∑ u : K × K, f (changeVars h2 u) := ((changeVars h2).sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
      dsimp [f, changeVars]
      rw [sq_sub_sq, hm, show 2*x = (x+y)+(x-y) by ring, ha (x+y) (x-y)]
      ring

lemma hasse_davenport (h2 : (2 : K) ≠ 0) (d : K) (hd : ¬ IsSquare d) (χ ψ : K → L)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hz : (∑ x, χ x) = 0) :
    liftedGauss d χ ψ = -(∑ x, χ x * ψ x)^2 := by
  rw [eq_neg_iff_add_eq_zero, gauss_square h2 χ ψ hm ha, liftedGauss, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hs := split_sum hd (fun z => χ (x^2 - z) * ψ (2*x))
  have he : (∑ i, χ (x^2 - i)) = ∑ i, χ i := (Equiv.subLeft (x^2)).sum_comp χ
  rw [hs, ← Finset.sum_mul, he, hz, zero_mul, mul_zero]

end Gauss

section Jacobi

variable {K L : Type*} [Field K] [Fintype K] [Field L]

omit [Fintype K] in
def scaleEquiv (a : K) (ha : a ≠ 0) : K ≃ K where
  toFun x := a*x
  invFun x := x/a
  left_inv x := by dsimp; field_simp
  right_inv x := by dsimp; field_simp

lemma vanish (χ : K → L) (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (a : K) (ha : a ≠ 0) (hn : χ a ≠ 1) : ∑ x, χ x = 0 := by
  have he : χ a * ∑ x, χ x = ∑ x, χ x := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (scaleEquiv a ha) _ χ (fun x => (hm a x).symm)
  by_contra h
  exact hn ((mul_eq_right₀ h).mp he)

lemma convolution (χ : K → L) (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (h0 : χ 0 = 0) (hz : (∑ x, (χ x)^2) = 0) (t : K) :
    (∑ x, χ x * χ (t-x)) = (∑ x, χ x * χ (1-x)) * (χ t)^2 := by
  by_cases ht : t = 0
  · subst t
    rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero]
    calc
      _ = (∑ x, (χ x)^2) * χ (-1) := by
        rw [Finset.sum_mul]
        refine Fintype.sum_congr _ _ fun x => ?_
        rw [show 0-x = (-1)*x by ring, hm (-1) x]
        ring
      _ = 0 := by rw [hz, zero_mul]
  · rw [Finset.sum_mul]
    symm
    refine Fintype.sum_equiv (scaleEquiv t ht) _ _ fun x => ?_
    change χ x * χ (1-x) * χ t ^ 2 = χ (t*x) * χ (t-t*x)
    rw [show t-t*x = t*(1-x) by ring, hm t x, hm t (1-x)]
    ring

lemma both (h2 : (2 : K) ≠ 0) (d : K) (hd : ¬ IsSquare d) (χ ψ : K → L)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∃ a : K, a ≠ 0 ∧ (χ a)^2 ≠ 1) :
    liftedGauss d χ ψ = -(∑ x, χ x * ψ x)^2 ∧
    (∑ x, χ x * ψ x)^2 = (∑ x, χ x * χ (1-x)) * (∑ x, (χ x)^2 * ψ x) := by
  obtain ⟨a, ha₀, hχ⟩ := hn
  have hs : χ a ≠ 1 := fun he => hχ (by rw [he, one_pow])
  refine ⟨hasse_davenport h2 d hd χ ψ hm ha (vanish χ hm a ha₀ hs), ?_⟩
  have hz : (∑ x, (χ x)^2) = 0 :=
    vanish (fun x => (χ x)^2) (fun x y => by rw [hm, mul_pow]) a ha₀ hχ
  have h0 : χ 0 = 0 := by
    by_contra h
    exact hs ((mul_eq_right₀ h).mp ((hm a 0).symm.trans (by rw [mul_zero])))
  calc
    _ = ∑ x : K, ∑ t : K, χ x * χ (t-x) * ψ t := by
      rw [sq, Finset.sum_mul]
      refine Fintype.sum_congr _ _ fun x => ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
      change χ x * ψ x * (χ y * ψ y) = χ x * χ (x+y-x) * ψ (x+y)
      rw [ha, add_sub_cancel_left]
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun t => ?_
      rw [← Finset.sum_mul, convolution χ hm h0 hz t, mul_assoc]

end Jacobi

end OMA.Mo417791

open OMA.Mo417791

theorem OMA.solution : type_of% @OMA.S_mo_417791.main := by
  refine ⟨?_, precision, lift_pow, teich, by decide, ?_, corrected⟩
  · intro K L _ _ _ h₂
    exact both h₂
  · decide +kernel
