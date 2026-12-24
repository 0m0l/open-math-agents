import OMAStatements.S_schur_van_der_waerden_hybrid_numbers

-- Problem: schur-van-der-waerden-hybrid-numbers
-- Upstream: https://lefttosolve.com/p/schur-van-der-waerden-hybrid-numbers
-- Credit: @EugeneDraitsev

/- A torus construction. Work with D = 3m+1 coordinates and the open middle third.
A red integer hits that arc in all but at most m coordinates. Any three red integers
share one such coordinate, precluding a Schur triple.

For every step d up to B^m we can discard at most m coordinates so that the bounded
Fourier modes on the rest are separated at scale 1/B. Indeed, charge each short
resonance to the last coordinate in its support. Conditions charged to distinct
coordinates are triangular, so their costs multiply in a finite counting argument.
A second moment on each progression, also applied to the coordinate slices of the
frequency box, forces it to hit all the surviving arcs simultaneously in O_m(B)
steps. The exponent m is arbitrary. -/
namespace SchurHybrid
open Finset
open scoped ComplexConjugate
open OMA.S_schur_van_der_waerden_hybrid_numbers

abbrev Mode (D L : ℕ) := Fin D → Fin L
abbrev Rows (D L : ℕ) := Fin D → Mode D L × Mode D L
abbrev Point (D Q : ℕ) := Fin D → ZMod Q

variable {B Q D L m : ℕ}

def pivot (i : Fin D) (x y : Mode D L) : Prop :=
  x i ≠ y i ∧ ∀ j, i < j → x j = y j

def nearZero (B Q : ℕ) [NeZero Q] : Finset (ZMod Q) :=
  univ.filter fun z => z.val * B < Q ∨ (Q - z.val) * B < Q

lemma nearZero_bound [NeZero Q] (hb : 0 < B) (hq : B ≤ Q) :
    (nearZero B Q).card * B ≤ 4 * Q := by
  have bound : (nearZero B Q).card ≤ ((range (Q / B + 1)) ∪ Icc (Q - Q / B) Q).card := by
    refine card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective Q).injOn
    intro z hz
    obtain h|h := (mem_filter.mp hz).2
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hb).mpr h.le)))
    · have h' := (Nat.le_div_iff_mul_le hb).mpr h.le
      exact mem_union_right _ (mem_Icc.mpr ⟨by omega, (ZMod.val_lt z).le⟩)
  have he := bound.trans (card_union_le _ _)
  rw [card_range, Nat.card_Icc] at he
  have hh : (nearZero B Q).card ≤ 2 * (Q / B + 1) := by omega
  refine (Nat.mul_le_mul_right B hh).trans ?_
  nlinarith [Nat.div_mul_le_self Q B]

def form (d : ℕ) (x y : Mode D L) (v : Point D Q) : ZMod Q :=
  ∑ j, (d : ZMod Q) * ((x j).val - ((y j).val : ZMod Q)) * v j

def triangular (d : ℕ) (I : Finset (Fin D)) (g : Rows D L)
    (v : Point D Q) : Point D Q :=
  fun i => if i ∈ I then form d (g i).1 (g i).2 v else v i

lemma triangular_injective [Fact Q.Prime] {d : ℕ} (hd : 0 < d) (hd' : d < Q) (hl : L ≤ Q)
    {I : Finset (Fin D)} {g : Rows D L} (hg : ∀ i ∈ I, pivot i (g i).1 (g i).2) :
    Function.Injective (triangular (Q := Q) d I g) := by
  intro v w he
  by_contra hn
  let s := univ.filter fun i => v i ≠ w i
  have ns : s.Nonempty := by
    by_contra! h
    exact hn (funext fun i => by
      by_contra hi
      have : i ∈ s := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [h] at this)
  let i := s.min' ns
  have hi : v i ≠ w i := (mem_filter.mp (s.min'_mem ns)).2
  have eq := congrFun he i
  by_cases hI : i ∈ I
  · let x := (g i).1
    let y := (g i).2
    obtain ⟨hdiff, hz⟩ := hg i hI
    have hc : ((x i).val : ZMod Q) ≠ ((y i).val : ZMod Q) := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((x i).isLt.trans_le hl),
        Nat.mod_eq_of_lt ((y i).isLt.trans_le hl)] at hh
      exact hdiff (Fin.ext hh)
    have hdn : (d : ZMod Q) ≠ 0 :=
      fun h => (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d Q).mp h)).not_gt hd'
    have hzero : (∑ j, (d : ZMod Q) * ((x j).val - ((y j).val : ZMod Q)) *
        (v j - w j)) = 0 := by
      simp only [triangular, if_pos hI, form] at eq
      simp only [mul_sub, sum_sub_distrib, x, y] at *
      exact sub_eq_zero.mpr eq
    rw [sum_eq_single i] at hzero
    · exact (mul_ne_zero (mul_ne_zero hdn (sub_ne_zero.mpr hc)) (sub_ne_zero.mpr hi)) hzero
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj|hj
      · have hv : v j = w j := by
          by_contra hv
          exact (s.min'_le j (mem_filter.mpr ⟨mem_univ _, hv⟩)).not_gt hj
        rw [hv, sub_self, mul_zero]
      · have heq : x j = y j := hz j hj
        rw [heq, sub_self, mul_zero, zero_mul]
    · simp
  · exact hi (by simpa only [triangular, if_neg hI] using eq)

/-- For prescribed distinct pivots and prescribed modes, each small-divisor
condition saves a factor B/4 in the count of points. -/
lemma family_bound [Fact Q.Prime] (hb : 0 < B) (hq : B ≤ Q) {d : ℕ} (hd : 0 < d)
    (hd' : d < Q) (hl : L ≤ Q) {I : Finset (Fin D)} {g : Rows D L}
    (hg : ∀ i ∈ I, pivot i (g i).1 (g i).2) :
    (univ.filter fun v : Point D Q =>
      ∀ i ∈ I, form d (g i).1 (g i).2 v ∈ nearZero B Q).card * B ^ I.card ≤
        4 ^ I.card * Q ^ D := by
  let choices (i : Fin D) : Finset (ZMod Q) := if i ∈ I then nearZero B Q else univ
  have hc : (univ.filter fun v : Point D Q =>
      ∀ i ∈ I, form d (g i).1 (g i).2 v ∈ nearZero B Q).card ≤
      (Fintype.piFinset choices).card := by
    refine card_le_card_of_injOn (triangular d I g) ?_ (triangular_injective hd hd' hl hg).injOn
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ I
    · simpa only [triangular, choices, if_pos hi] using (mem_filter.mp hv).2 i hi
    · simp [choices, hi]
  have cp : (Fintype.piFinset choices).card = (nearZero B Q).card ^ I.card * Q ^ (D - I.card) := by
    rw [Fintype.card_piFinset]
    have cc : ∀ i, (choices i).card = if i ∈ I then (nearZero B Q).card else Q := by
      intro i
      by_cases hi : i ∈ I <;> simp [choices, hi, ZMod.card]
    simp only [cc]
    rw [prod_ite (fun _ => (nearZero B Q).card) (fun _ => Q),
      filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, prod_const, prod_const,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [cp] at hc
  have hD : I.card ≤ D := by simpa using card_le_univ I
  calc
    _ ≤ (nearZero B Q).card ^ I.card * Q ^ (D - I.card) * B ^ I.card :=
      Nat.mul_le_mul_right _ hc
    _ = ((nearZero B Q).card * B) ^ I.card * Q ^ (D - I.card) := by rw [mul_pow]; ring
    _ ≤ (4 * Q) ^ I.card * Q ^ (D - I.card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (nearZero_bound hb hq) _)
    _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hD]

abbrev Record (D L : ℕ) := Finset (Fin D) × Rows D L

def cost (D L m : ℕ) := Fintype.card (Record D L) * 4 ^ (m+1)

def bad [NeZero Q] (L B d : ℕ) (v : Point D Q) (i : Fin D) : Prop :=
  ∃ x y : Mode D L, pivot i x y ∧ form d x y v ∈ nearZero B Q

/-- Only steps, and not starting points, enter this union bound. -/
lemma select_point [Fact Q.Prime] (hb : 0 < B) (hq : B ≤ Q) (hdq : B ^ m < Q)
    (hl : L ≤ Q) (hcost : cost D L m < B) :
    ∃ v : Point D Q, ∀ d ∈ Icc 1 (B ^ m), ∃ I : Finset (Fin D), I.card ≤ m ∧
      ∀ i, i ∉ I → ¬ bad L B d v i := by
  classical
  let certs := (univ : Finset (Record D L)).filter fun c =>
    c.1.card = m+1 ∧ ∀ i ∈ c.1, pivot i (c.2 i).1 (c.2 i).2
  let pairs := Icc 1 (B ^ m) ×ˢ certs
  let family (p : ℕ × Record D L) := univ.filter fun v : Point D Q =>
    ∀ i ∈ p.2.1, form p.1 (p.2.2 i).1 (p.2.2 i).2 v ∈ nearZero B Q
  have hp : pairs.card ≤ B ^ m * Fintype.card (Record D L) := by
    unfold pairs
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (card_le_univ _)
  have hc : (pairs.biUnion family).card * B ^ (m+1) <
      (univ : Finset (Point D Q)).card * B ^ (m+1) := by
    have hu : (univ : Finset (Point D Q)).card = Q ^ D := by
      simp only [Point, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [hu]
    calc
      _ ≤ (∑ p ∈ pairs, (family p).card) * B ^ (m+1) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ pairs, (family p).card * B ^ (m+1) := sum_mul ..
      _ ≤ ∑ _p ∈ pairs, 4 ^ (m+1) * Q ^ D := by
        apply sum_le_sum
        rintro ⟨d,I,g⟩ h
        obtain ⟨hd,hc⟩ := mem_product.mp h
        obtain ⟨h1,h2⟩ := mem_Icc.mp hd
        obtain ⟨hi,hg⟩ := (mem_filter.mp hc).2
        have hbound := family_bound hb hq h1 (h2.trans_lt hdq) hl hg
        rw [hi] at hbound
        exact hbound
      _ = pairs.card * (4 ^ (m+1) * Q ^ D) := by simp
      _ ≤ B ^ m * Fintype.card (Record D L) * (4 ^ (m+1) * Q ^ D) :=
        Nat.mul_le_mul_right _ hp
      _ = cost D L m * (Q ^ D * B ^ m) := by unfold cost; ring
      _ < B * (Q ^ D * B ^ m) :=
        Nat.mul_lt_mul_of_pos_right hcost (by have := hb.trans_le hq; positivity)
      _ = _ := by rw [pow_succ]; ring
  obtain ⟨v, _, hgood⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_mul_lt_mul_right hc (Nat.zero_le _))
  refine ⟨v, fun d hd => ?_⟩
  let s := univ.filter (bad L B d v)
  refine ⟨s, ?_, fun i hi hb' => hi (mem_filter.mpr ⟨mem_univ _, hb'⟩)⟩
  by_contra! h
  obtain ⟨I, hs, hI⟩ := exists_subset_card_eq h
  have hh : ∀ i ∈ I, ∃ p : Mode D L × Mode D L, pivot i p.1 p.2 ∧
      form d p.1 p.2 v ∈ nearZero B Q := by
    intro i hi
    obtain ⟨x,y,hxy⟩ := (mem_filter.mp (hs hi)).2
    exact ⟨(x,y), hxy⟩
  have hne : Nonempty (Mode D L × Mode D L) := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
    exact (hh i hi).nonempty
  choose! g hg using hh
  exact hgood (mem_biUnion.mpr ⟨(d,I,g),
    mem_product.mpr ⟨hd, mem_filter.mpr ⟨mem_univ _, hI, fun i hi => (hg i hi).1⟩⟩,
    mem_filter.mpr ⟨mem_univ _, fun i hi => (hg i hi).2⟩⟩)

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate
noncomputable def wave (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

lemma wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  unfold wave
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, Complex.ofReal_neg, neg_mul]

lemma wave_nat (n : ℕ) (x : ℝ) : wave (n * x) = wave x ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma wave_int (a : ℤ) : wave a = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

lemma wave_period (x : ℝ) (a : ℤ) : wave (x + a) = wave x := by
  rw [wave_add, wave_int, mul_one]

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma wave_large {x d : ℝ} (hd : 0 ≤ d) (hl : d ≤ x) (hu : x ≤ 1 - d) :
    4 * d ≤ ‖wave x - 1‖ := by
  unfold wave
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  suffices hh : 2 * d ≤ Real.sin (Real.pi * x) by
    exact le_trans (by linarith : 4 * d ≤ 2 * Real.sin (Real.pi * x)) (le_abs_self _)
  have hp := Real.pi_pos
  have aux : ∀ y : ℝ, d ≤ y → y ≤ 1 / 2 → 2 * d ≤ Real.sin (Real.pi * y) := by
    intro y hy ht
    have hl' : 0 ≤ y := hd.trans hy
    refine le_trans ?_ (Real.mul_le_sin (x := Real.pi * y)
      (by positivity) (by nlinarith))
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith
  by_cases h : x ≤ 1/2
  · exact aux x hl h
  · rw [← Real.sin_pi_sub, show Real.pi - Real.pi * x = Real.pi * (1 - x) by ring]
    exact aux _ (by linarith) (by linarith)

noncomputable def kernel (L : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range L, wave (i * x)

lemma kernel_mul (L : ℕ) (x : ℝ) :
    kernel L x * (wave x - 1) = wave (L * x) - 1 := by
  simp only [kernel, wave_nat, geom_sum_mul]

variable {B Q D L m : ℕ}

lemma kernel_gap (t : ℕ) {x b : ℝ} (hb : 0 < b) (h : 2 ≤ ‖wave x - 1‖ * b) :
    ‖kernel t x‖ ≤ b := by
  have he : ‖kernel t x‖ * ‖wave x - 1‖ ≤ 2 := by
    rw [← norm_mul, kernel_mul]
    exact (norm_sub_le _ _).trans (by rw [wave_norm, norm_one]; norm_num)
  exact le_of_mul_le_mul_right (he.trans (by rwa [mul_comm b]))
    (pos_of_mul_pos_left (by linarith : 0 < ‖wave x - 1‖ * b) hb.le)

def middle (x : ℝ) : Prop := 1/3 < Int.fract x ∧ Int.fract x < 2/3

lemma kernel_miss (L : ℕ) {x : ℝ} (h : ¬ middle x) :
    ‖kernel L (x + 1/2)‖ ≤ 3 := by
  have hf := Int.fract_add_floor x
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  obtain ⟨y,hy,hy',hw⟩ : ∃ y : ℝ, 1/6 ≤ y ∧ y ≤ 1 - 1/6 ∧ wave (x+1/2) = wave y := by
    by_cases hl : 1/3 < Int.fract x
    · have hh : 2/3 ≤ Int.fract x := le_of_not_gt fun hu => h ⟨hl,hu⟩
      refine ⟨Int.fract x - 1/2, by linarith, by linarith, ?_⟩
      rw [← wave_period (Int.fract x - 1/2) (⌊x⌋+1)]
      push_cast
      congr 1
      linarith
    · refine ⟨Int.fract x + 1/2, by linarith, by linarith, ?_⟩
      rw [← wave_period (Int.fract x + 1/2) ⌊x⌋]
      congr 1
      linarith
  apply kernel_gap L (by norm_num)
  rw [hw]
  linarith [wave_large (by norm_num) hy hy']

/-- Coordinates in the circle are rational with prime denominator Q. -/
noncomputable def angles (v : Point D Q) (j : Fin D) : ℝ :=
  ((v j).val : ℝ) / Q

noncomputable def phase (θ : Fin D → ℝ) (x : Mode D L) (n : ℕ) : ℝ :=
  ∑ j, ((x j).val : ℝ) * (n * θ j + 1/2)

noncomputable def slope (θ : Fin D → ℝ) (d : ℕ) (x y : Mode D L) : ℝ :=
  ∑ j, (d : ℝ) * ((x j).val - ((y j).val : ℝ)) * θ j

lemma wave_slope [NeZero Q] (v : Point D Q) (d : ℕ) (x y : Mode D L) :
    wave (slope (angles v) d x y) = wave ((form d x y v).val / (Q : ℝ)) := by
  let z : ℤ := ∑ j, (d : ℤ) * ((x j).val - ((y j).val : ℤ)) * (v j).val
  have ha : slope (angles v) d x y = (z : ℝ) / Q := by
    unfold slope angles z
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  have hb : ((form d x y v).val : ZMod Q) = (z : ZMod Q) := by
    unfold z
    push_cast
    simp only [ZMod.natCast_zmod_val, form]
  have hc : (((form d x y v).val : ℤ) : ZMod Q) = (z : ZMod Q) := by exact_mod_cast hb
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  have hkr : (z : ℝ) - (form d x y v).val = (Q : ℝ) * k := by exact_mod_cast hk
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [ha, ← wave_period ((form d x y v).val / (Q : ℝ)) k]
  congr 1
  field_simp
  linarith

lemma kernel_separated [NeZero Q] (v : Point D Q) (d : ℕ) (x y : Mode D L)
    (hb : 0 < B) (h : form d x y v ∉ nearZero B Q) (t : ℕ) :
    ‖kernel t (slope (angles v) d x y)‖ ≤ B := by
  have hB : 0 < (B : ℝ) := by positivity
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  let z := form d x y v
  have hn : Q ≤ z.val * B ∧ Q ≤ (Q - z.val) * B := by
    simpa [nearZero, z] using h
  have hz : (Q : ℝ) ≤ z.val * (B : ℝ) := by exact_mod_cast hn.1
  have hz' : (Q : ℝ) ≤ (Q - (z.val : ℝ)) * B := by
    rw [← Nat.cast_sub (ZMod.val_lt z).le]
    exact_mod_cast hn.2
  have hl : 1 / (B : ℝ) ≤ (z.val : ℝ) / Q := by
    rw [div_le_div_iff₀ hB hQ, one_mul]
    exact hz
  have hu : (z.val : ℝ) / Q ≤ 1 - 1 / (B : ℝ) := by
    field_simp
    linarith
  apply kernel_gap t hB
  rw [wave_slope]
  have hw := (div_le_iff₀ hB).mp (show 4 / (B : ℝ) ≤ ‖wave ((z.val : ℝ) / Q) - 1‖ by
    simpa only [mul_one_div] using wave_large (by positivity) hl hu)
  exact le_trans (by norm_num) hw

lemma cross_sum (θ : Fin D → ℝ) (x y : Mode D L) (a d t : ℕ) :
    (∑ i ∈ range t, wave (phase θ x (a+i*d)) * conj (wave (phase θ y (a+i*d)))) =
    wave (phase θ x a - phase θ y a) * kernel t (slope θ d x y) := by
  rw [kernel, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← wave_neg, ← wave_add, ← wave_add]
  congr 1
  unfold phase slope
  rw [← sub_eq_add_neg, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

variable {B Q D L m : ℕ}

def box (L : ℕ) [NeZero L] (I : Finset (Fin D)) : Finset (Mode D L) :=
  univ.filter fun x => ∀ j ∈ I, x j = 0

lemma separated [NeZero L] [NeZero Q] {d : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) {x y : Mode D L}
    (hx : x ∈ box L I) (hy : y ∈ box L I) (hxy : x ≠ y) :
    form d x y v ∉ nearZero B Q := by
  let s := univ.filter fun i => x i ≠ y i
  have hn : s.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp hxy
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let i := s.max' hn
  have hne : x i ≠ y i := (mem_filter.mp (s.max'_mem hn)).2
  have hni : i ∉ I := fun h =>
    hne (((mem_filter.mp hx).2 i h).trans ((mem_filter.mp hy).2 i h).symm)
  have hp : pivot i x y := by
    refine ⟨hne, fun j hj => ?_⟩
    by_contra he
    exact (s.le_max' j (mem_filter.mpr ⟨mem_univ _, he⟩)).not_gt hj
  exact fun h => hi i hni ⟨x, y, hp, h⟩

noncomputable def amplitude (θ : Fin D → ℝ) (X : Finset (Mode D L)) (n : ℕ) : ℂ :=
  ∑ x ∈ X, wave (phase θ x n)

noncomputable def energy (θ : Fin D → ℝ) (X : Finset (Mode D L)) (a d t : ℕ) : ℝ :=
  ∑ i ∈ range t, ‖amplitude θ X (a + i*d)‖ ^ 2

lemma expand_energy (θ : Fin D → ℝ) (X : Finset (Mode D L)) (a d t : ℕ) :
    (energy θ X a d t : ℂ) =
    ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ range t,
      wave (phase θ x (a+i*d)) * conj (wave (phase θ y (a+i*d))) := by
  unfold energy
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, amplitude, map_sum,
    sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- Approximate orthogonality also holds on each frequency slice. -/
lemma energy_error [NeZero L] [NeZero Q] {d : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) (hb : 0 < B) {X : Finset (Mode D L)}
    (hx : X ⊆ box L I) (a t : ℕ) :
    |energy (angles v) X a d t - X.card * (t : ℝ)| ≤ X.card * (X.card * (B : ℝ)) := by
  let θ := angles v
  let f (x y : Mode D L) := ∑ i ∈ range t,
    wave (phase θ x (a+i*d)) * conj (wave (phase θ y (a+i*d)))
  have he (x : Mode D L) : f x x = t := by
    unfold f
    simp only [Complex.mul_conj, ← Complex.sq_norm, wave_norm, one_pow, Complex.ofReal_one,
      sum_const, card_range, nsmul_eq_mul, mul_one]
  have hdiag : (X.card : ℂ) * t = ∑ x ∈ X, ∑ y ∈ X, if x = y then (t : ℂ) else 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x h
    rw [sum_ite_eq_of_mem X x _ h]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast, expand_energy, hdiag, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hxx => ?_
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hyy => ?_
  change ‖f x y - (if x = y then (t : ℂ) else 0)‖ ≤ (B : ℝ)
  by_cases h : x = y
  · subst y
    simp [he]
  · rw [if_neg h, sub_zero]
    unfold f
    rw [cross_sum, norm_mul, wave_norm, one_mul]
    exact kernel_separated v d x y hb (separated hi (hx hxx) (hx hyy) h) t

lemma energy_bounds [NeZero L] [NeZero Q] {d t : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) (hb : 0 < B) {X : Finset (Mode D L)}
    (hx : X ⊆ box L I) (a : ℕ) (ht : 2 * L ^ D * B ≤ t) :
    (X.card : ℝ) * t ≤ 2 * energy (angles v) X a d t ∧
    energy (angles v) X a d t ≤ 2 * (X.card : ℝ) * t := by
  have hc : X.card ≤ L ^ D := by
    simpa only [Mode, Fintype.card_fun, Fintype.card_fin] using card_le_univ X
  have he : 2 * X.card * B ≤ t := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc)).trans ht
  have hr : 2 * (X.card : ℝ) * (B : ℝ) ≤ t := by exact_mod_cast he
  have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X.card)
  obtain ⟨lo,up⟩ := abs_le.mp (energy_error hi hb hx a t)
  constructor <;> nlinarith

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

variable {B Q D L m : ℕ}

lemma slice_sum [NeZero L] {A : Type} [AddCommMonoid A]
    {I : Finset (Fin D)} {j : Fin D} (hj : j ∉ I) (f : Mode D L → A) :
    ∑ x ∈ box L I, f x = ∑ x ∈ box L (insert j I), ∑ r : Fin L, f (Function.update x j r) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x j 0, x j))
    (fun p _ => Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, mem_univ _⟩
    by_cases h : i = j
    · simp [h]
    · change Function.update x j 0 i = 0
      rw [Function.update_of_ne h]
      exact (mem_filter.mp hx).2 i ((mem_insert.mp hi).resolve_left h)
  · rintro ⟨x,r⟩ hx
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    have hij : i ≠ j := by rintro rfl; exact hj hi
    rw [Function.update_of_ne hij]
    exact (mem_filter.mp (mem_product.mp hx).1).2 i (mem_insert_of_mem hi)
  · intro x _
    simp [Function.update_idem]
  · rintro ⟨x,r⟩ hx
    have h : x j = 0 := (mem_filter.mp (mem_product.mp hx).1).2 j (mem_insert_self _ _)
    change (Function.update (Function.update x j r) j 0, Function.update x j r j) = (x,r)
    rw [Function.update_self, Function.update_idem, ← h, Function.update_eq_self]
  · intro x _
    simp [Function.update_idem]

lemma slice_card (L : ℕ) [NeZero L] {I : Finset (Fin D)} {j : Fin D} (hj : j ∉ I) :
    (box L I).card = (box L (insert j I)).card * L := by
  simpa using slice_sum hj (fun _ : Mode D L => (1 : ℕ))

lemma phase_update [NeZero L] (θ : Fin D → ℝ) {x : Mode D L} {j : Fin D} (hx : x j = 0)
    (r : Fin L) (n : ℕ) :
    phase θ (Function.update x j r) n =
      phase θ x n + r.val * (n * θ j + 1/2) := by
  have he : r.val * (n * θ j + 1/2) =
      ∑ i : Fin D, if j = i then (r.val : ℝ) * (n * θ j + 1/2) else 0 := by simp
  unfold phase
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i; simp [hx]
  · rw [Function.update_of_ne h, if_neg (Ne.symm h), add_zero]

lemma amplitude_slice [NeZero L] (θ : Fin D → ℝ) {I : Finset (Fin D)} {j : Fin D}
    (hj : j ∉ I) (n : ℕ) :
    amplitude θ (box L I) n =
      amplitude θ (box L (insert j I)) n * kernel L (n * θ j + 1/2) := by
  unfold amplitude
  rw [slice_sum hj, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have h : x j = 0 := (mem_filter.mp hx).2 j (mem_insert_self _ _)
  rw [kernel, ← Fin.sum_univ_eq_sum_range (fun i => wave (i * (n * θ j + 1/2))), mul_sum]
  exact sum_congr rfl fun r _ => by rw [phase_update θ h, wave_add]

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

variable {B Q D L m : ℕ}

def red (θ : Fin D → ℝ) (m n : ℕ) : Prop :=
  ∃ I : Finset (Fin D), I.card ≤ m ∧ ∀ j, j ∉ I → middle (n * θ j)

/-- Missing the arc on some surviving coordinate forces the full square to be
controlled by the sum of squares on slices of codimension one. -/
lemma miss_one (θ : Fin D → ℝ) (L : ℕ) [NeZero L] {I : Finset (Fin D)} (hI : I.card ≤ m)
    {n : ℕ} (h : ¬ red θ m n) :
    ‖amplitude θ (box L I) n‖ ^ 2 ≤
      ∑ j ∈ Iᶜ, 9 * ‖amplitude θ (box L (insert j I)) n‖ ^ 2 := by
  obtain ⟨j,hj,hmiss⟩ : ∃ j, j ∉ I ∧ ¬ middle (n * θ j) := by
    by_contra! hgood
    exact h ⟨I,hI,hgood⟩
  refine le_trans ?_ (single_le_sum (f := fun j => 9 * ‖amplitude θ (box L (insert j I)) n‖ ^ 2)
    (fun _ _ => by positivity) (mem_compl.mpr hj))
  rw [amplitude_slice θ hj, norm_mul, mul_pow, mul_comm (9:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := kernel_miss L hmiss
  nlinarith [norm_nonneg (kernel L (n * θ j + 1/2))]

lemma miss_energy (θ : Fin D → ℝ) (L : ℕ) [NeZero L] {I : Finset (Fin D)} (hI : I.card ≤ m)
    {a d t : ℕ} (h : ∀ i < t, ¬ red θ m (a+i*d)) :
    energy θ (box L I) a d t ≤
      ∑ j ∈ Iᶜ, 9 * energy θ (box L (insert j I)) a d t := by
  unfold energy
  simp only [mul_sum]
  rw [sum_comm (s := Iᶜ)]
  exact sum_le_sum fun i hi => miss_one θ L hI (h i (mem_range.mp hi))

lemma hit [NeZero L] [NeZero Q] {d t : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) (hI : I.card ≤ m)
    (hb : 0 < B) (hl : 36 * D < L) (a : ℕ) (ht : 2 * L ^ D * B ≤ t) :
    ∃ i < t, red (angles v) m (a+i*d) := by
  by_contra! h
  let θ := angles v
  have hc : 0 < (box L I).card := card_pos.mpr
    ⟨fun _ => 0, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  have ht' : 0 < t := by
    have := Nat.pos_of_ne_zero (NeZero.ne L)
    exact lt_of_lt_of_le (by positivity) ht
  have he := (energy_bounds hi hb (Subset.rfl : box L I ⊆ box L I) a ht).1
  have hs : ∀ j ∈ Iᶜ, (L : ℝ) * (9 * energy θ (box L (insert j I)) a d t) ≤
      18 * ((box L I).card : ℝ) * t := by
    intro j hj
    have hsub : box L (insert j I) ⊆ box L I := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, fun i hi =>
        (mem_filter.mp hx).2 i (mem_insert_of_mem hi)⟩
    have hu := (energy_bounds hi hb hsub a ht).2
    rw [slice_card L (mem_compl.mp hj), Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 9))
      (Nat.cast_nonneg L)).trans_eq (by ring)
  have hbound : (L : ℝ) * energy θ (box L I) a d t ≤
      D * (18 * ((box L I).card : ℝ) * t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (miss_energy θ L hI h) (Nat.cast_nonneg L)) ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum hs) ?_
    rw [sum_const, nsmul_eq_mul]
    have hd : (Iᶜ : Finset (Fin D)).card ≤ D := by simpa using card_le_univ Iᶜ
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have hl' : 36 * (D : ℝ) < L := by exact_mod_cast hl
  have hp : (0 : ℝ) < ((box L I).card : ℝ) * t := by positivity
  have h₁ := mul_lt_mul_of_pos_right hl' hp
  have h₂ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) L)
  unfold θ at hbound
  linarith only [h₁,h₂,hbound]

end SchurHybrid

namespace SchurHybrid
open Finset
open OMA.S_schur_van_der_waerden_hybrid_numbers

variable {B Q D L m : ℕ}

lemma middle_free {x y : ℝ} (hx : middle x) (hy : middle y) (hz : middle (x+y)) : False := by
  unfold middle at hx hy hz
  have ha := Int.fract_add_floor x
  have hb := Int.fract_add_floor y
  have hc := Int.fract_add_floor (x+y)
  have he : (0 : ℝ) < (⌊x+y⌋ : ℝ) - ⌊x⌋ - ⌊y⌋ ∧
      (⌊x+y⌋ : ℝ) - ⌊x⌋ - ⌊y⌋ < 1 := by constructor <;> linarith
  have hi : 0 < ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ ∧ ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ < 1 := by exact_mod_cast he
  omega

lemma sum_free {θ : Fin D → ℝ} (hd : 3*m < D) {x y : ℕ}
    (hx : red θ m x) (hy : red θ m y) (hz : red θ m (x+y)) : False := by
  obtain ⟨I,hI,hi⟩ := hx
  obtain ⟨J,hJ,hj⟩ := hy
  obtain ⟨K,hK,hk⟩ := hz
  have hu : (I ∪ J ∪ K).card < (univ : Finset (Fin D)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le I J
    have := card_union_le (I ∪ J) K
    omega
  obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, not_or] at h
  have he := hk i h.2
  rw [Nat.cast_add, add_mul] at he
  exact middle_free (hi i h.1.1) (hj i h.1.2) he

/-- For fixed m and all sufficiently large B, no initial segment through B^m
forces the pattern at length 2 L^D B. -/
lemma avoids {t N : ℕ} (hD : 3*m < D) (hL : 36*D < L)
    (hb : 0 < B) (hcost : cost D L m < B) (ht : 2 * L ^ D * B ≤ t)
    (ht' : 2 ≤ t) (hn : N ≤ B ^ m) : ¬ Forces t N := by
  classical
  have : NeZero L := ⟨by omega⟩
  obtain ⟨Q,hq,hprime⟩ := Nat.exists_infinite_primes (B + B^m + L + 1)
  have : Fact Q.Prime := ⟨hprime⟩
  obtain ⟨v,hv⟩ := select_point (Q := Q) hb (by omega) (by omega) (by omega) hcost
  intro hf
  let R := (Icc 1 N).filter (red (angles v) m)
  rcases hf R (filter_subset _ _) with h|h
  · obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := h
    exact sum_free hD (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  · obtain ⟨a,d,hd,ha⟩ := h
    have h1 := (mem_Icc.mp (mem_sdiff.mp (ha 1 (by omega))).1).2
    rw [one_mul] at h1
    obtain ⟨I,hI,hi⟩ := hv d (mem_Icc.mpr ⟨hd,by omega⟩)
    obtain ⟨i,hit',hr⟩ := hit hi hI hb hL a ht
    obtain ⟨hn',hnr⟩ := mem_sdiff.mp (ha i hit')
    exact hnr (mem_filter.mpr ⟨hn',hr⟩)

lemma no_bound :
    ¬ (∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ t : ℕ, 2 ≤ t →
      ∃ N : ℕ, 0 < N ∧ Forces t N ∧ (N : ℝ) ≤ C * (t : ℝ) ^ k) := by
  rintro ⟨C,k,hC,_,hf⟩
  obtain ⟨r,hr⟩ := exists_nat_gt k
  let m := r+1
  let D := 3*m+1
  let L := 36*D+1
  let A := 2 * L ^ D
  obtain ⟨b,hb⟩ := exists_nat_gt (C * (A : ℝ) ^ r)
  let B := b + cost D L m + 1
  have hb' : cost D L m < B := by unfold B; omega
  have hB : 0 < B := by omega
  have hL : 0 < L := Nat.succ_pos _
  let t := A * B
  have ht : 2 ≤ t := by
    unfold t A
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨N,_,hforces,hN⟩ := hf t ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hBig : C * (A : ℝ) ^ r ≤ B :=
    hb.le.trans (by exact_mod_cast (show b ≤ B by unfold B; omega))
  have hnr : (N : ℝ) ≤ ((B ^ m : ℕ) : ℝ) := by
    calc
      _ ≤ C * (t : ℝ) ^ k := hN
      _ ≤ C * (t : ℝ) ^ (r : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht' hr.le) hC.le
      _ = C * (A : ℝ) ^ r * (B : ℝ) ^ r := by
        rw [Real.rpow_natCast]
        unfold t
        rw [Nat.cast_mul, mul_pow, mul_assoc]
      _ ≤ B * (B : ℝ) ^ r := mul_le_mul_of_nonneg_right hBig (by positivity)
      _ = _ := by rw [Nat.cast_pow, show m = r+1 from rfl, pow_succ, mul_comm]
  have hn : N ≤ B ^ m := by exact_mod_cast hnr
  exact avoids (by unfold D; omega) (by unfold L; omega) hB hb' le_rfl ht hn hforces

end SchurHybrid

theorem OMA.disproof : ¬ (type_of% @OMA.S_schur_van_der_waerden_hybrid_numbers.main) :=
  SchurHybrid.no_bound
