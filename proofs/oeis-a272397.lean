import OMAStatements.S_oeis_a272397
import Mathlib



open Finset PowerSeries


namespace KR9

abbrev K := LaurentSeries ℚ

/-- the variable `q` -/
noncomputable def q : K := HahnSeries.single 1 1

lemma q_pow (k : ℕ) : q ^ k = HahnSeries.single (k : ℤ) 1 := by
  simp [q, HahnSeries.single_pow]

lemma q_ne_zero : q ≠ 0 := by
  simp [q]

lemma q_pow_ne_zero (k : ℕ) : q ^ k ≠ 0 := pow_ne_zero _ q_ne_zero

lemma coeff_q_pow (k : ℕ) (i : ℤ) : (q ^ k).coeff i = if i = k then 1 else 0 := by
  rw [q_pow, HahnSeries.coeff_single]; split_ifs <;> simp_all

lemma q_pow_sub_ne {a b : ℕ} (h : a ≠ b) : q ^ a - q ^ b ≠ 0 := by
  intro h0
  have := congrArg (fun x : K => x.coeff (a : ℤ)) h0
  simp only [HahnSeries.coeff_sub, coeff_q_pow, HahnSeries.coeff_zero] at this
  have hb : ((a : ℤ) = (b : ℤ)) = False := by simp [h]
  simp [hb] at this

lemma one_sub_q_pow_ne {d : ℕ} (h : d ≠ 0) : (1 : K) - q ^ d ≠ 0 := by
  have := q_pow_sub_ne (a := 0) (b := d) (Ne.symm h)
  simpa using this

/-! ## The order predicate -/

/-- `x ∈ q^L ℚ[[q]]` -/
noncomputable def Small (L : ℤ) (x : K) : Prop := (L : WithTop ℤ) ≤ x.orderTop

lemma small_zero (L : ℤ) : Small L 0 := by simp [Small]

lemma small_add {L : ℤ} {x y : K} (hx : Small L x) (hy : Small L y) : Small L (x + y) :=
  le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_add

lemma small_neg {L : ℤ} {x : K} (hx : Small L x) : Small L (-x) := by
  unfold Small; rwa [HahnSeries.orderTop_neg]

lemma small_sub {L : ℤ} {x y : K} (hx : Small L x) (hy : Small L y) : Small L (x - y) := by
  rw [sub_eq_add_neg]; exact small_add hx (small_neg hy)

lemma small_mono {L L' : ℤ} {x : K} (h : L' ≤ L) (hx : Small L x) : Small L' x :=
  le_trans (by exact_mod_cast h) hx

lemma small_mul {a b : ℤ} {x y : K} (hx : Small a x) (hy : Small b y) : Small (a + b) (x * y) := by
  unfold Small at *
  rw [HahnSeries.orderTop_mul]
  have := add_le_add hx hy
  simpa using this

lemma small_sum {L : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Small L (f i)) :
    Small L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact small_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma small_one : Small 0 (1 : K) := by
  simp [Small]

lemma small_q_pow (k : ℕ) : Small k (q ^ k) := by
  unfold Small; rw [q_pow, HahnSeries.orderTop_single one_ne_zero]

lemma small_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Small 0 (f i)) :
    Small 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using small_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma small_coeff {L : ℤ} {x : K} (hx : Small L x) {i : ℤ} (hi : i < L) : x.coeff i = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) hx)

lemma small_of_coeff {L : ℤ} {x : K} (h : ∀ i < L, x.coeff i = 0) : Small L x := by
  unfold Small
  by_cases hx : x = 0
  · simp [hx]
  · have : L ≤ x.order := by
      by_contra hc
      exact hx (HahnSeries.coeff_order_eq_zero.1 (h _ (not_le.1 hc)))
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx]
    exact_mod_cast this

lemma small_iff {L : ℤ} {x : K} : Small L x ↔ ∀ i < L, x.coeff i = 0 :=
  ⟨fun h _ hi => small_coeff h hi, small_of_coeff⟩

/-- every Laurent series is bounded below -/
lemma exists_small (x : K) : ∃ v : ℤ, Small v x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx, small_zero]⟩
  · refine ⟨x.order, ?_⟩
    unfold Small
    rw [HahnSeries.orderTop_of_ne_zero hx, HahnSeries.order_eq_orderTop_of_ne_zero hx,
      HahnSeries.orderTop_of_ne_zero hx]

lemma exists_small_finset {ι : Type*} (s : Finset ι) (f : ι → K) :
    ∃ v : ℤ, ∀ i ∈ s, Small v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ := exists_small (f a)
    refine ⟨min v w, fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact small_mono (min_le_right _ _) hw
    · exact small_mono (min_le_left _ _) (hv i hi)

lemma small_inv {L : ℤ} {u : K} (hL : 1 ≤ L) (hu : Small L (u - 1)) :
    Small 0 u⁻¹ ∧ Small L (u⁻¹ - 1) := by
  have h0 : Small 0 u := by
    have := small_add (small_mono (by omega) hu) small_one
    simpa using this
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu
    have := small_coeff hu (i := 0) (by omega)
    simp at this
  -- orderTop u = 0
  have hc : u.coeff 0 = 1 := by
    have := small_coeff hu (i := 0) (by omega)
    simp [sub_eq_zero] at this
    simpa using this
  have hord : u.orderTop = 0 := by
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc]; norm_num)
    · simpa [Small] using h0
  have hinv : Small 0 u⁻¹ := by
    unfold Small
    have hm := HahnSeries.orderTop_mul u u⁻¹
    rw [mul_inv_cancel₀ hu0, HahnSeries.orderTop_one, hord, zero_add] at hm
    rw [← hm]; rfl
  refine ⟨hinv, ?_⟩
  have : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by field_simp; ring
  rw [this]
  simpa using small_mul (small_neg hu) hinv

/-! ## congruence modulo `q^L` -/

lemma small_mul_left {L : ℤ} {x y : K} (hx : Small 0 x) (hy : Small L y) : Small L (x * y) := by
  simpa using small_mul hx hy

lemma small_mul_right {L : ℤ} {x y : K} (hx : Small L x) (hy : Small 0 y) : Small L (x * y) := by
  simpa using small_mul hx hy

/-- if `x ≡ x'` and `y ≡ y'` modulo `q^L` (all power series) then `x y ≡ x' y'` -/
lemma small_mul_congr {L : ℤ} {x x' y y' : K} (hx : Small 0 x) (hy' : Small 0 y')
    (h1 : Small L (x - x')) (h2 : Small L (y - y')) : Small L (x * y - x' * y') := by
  have : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [this]
  exact small_add (small_mul_left hx h2) (small_mul_right h1 hy')



/-! ## Truncated equality of power series -/

noncomputable def EqUpTo (m : ℕ) (f g : ℚ⟦X⟧) : Prop := ∀ k ≤ m, coeff k f = coeff k g

lemma EqUpTo.refl (m : ℕ) (f : ℚ⟦X⟧) : EqUpTo m f f := fun _ _ => rfl

lemma EqUpTo.symm {m : ℕ} {f g : ℚ⟦X⟧} (h : EqUpTo m f g) : EqUpTo m g f :=
  fun k hk => (h k hk).symm

lemma EqUpTo.trans {m : ℕ} {f g h : ℚ⟦X⟧} (h1 : EqUpTo m f g) (h2 : EqUpTo m g h) :
    EqUpTo m f h := fun k hk => (h1 k hk).trans (h2 k hk)

lemma EqUpTo.mono {m m' : ℕ} {f g : ℚ⟦X⟧} (h : EqUpTo m f g) (hm : m' ≤ m) : EqUpTo m' f g :=
  fun k hk => h k (le_trans hk hm)

lemma EqUpTo.mul {m : ℕ} {f f' g g' : ℚ⟦X⟧} (h1 : EqUpTo m f f') (h2 : EqUpTo m g g') :
    EqUpTo m (f * g) (f' * g') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = k := by simpa using hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

lemma EqUpTo.prod {m : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, EqUpTo m (f i) (g i)) : EqUpTo m (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EqUpTo.refl _ _
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma eqUpTo_one_sub_X_pow {m d : ℕ} (hd : m < d) : EqUpTo m (1 - X ^ d) 1 := by
  intro k hk
  simp only [map_sub, coeff_X_pow, coeff_one]
  have : k ≠ d := by omega
  simp [this]

lemma eqUpTo_prod_one_sub {m : ℕ} {ι : Type*} (s : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ s, m < d i) :
    EqUpTo m (∏ i ∈ s, (1 - X ^ d i)) 1 := by
  have := EqUpTo.prod s (fun i => (1 : ℚ⟦X⟧) - X ^ d i) (fun _ => 1)
    (fun i hi => eqUpTo_one_sub_X_pow (hd i hi))
  simpa using this

/-! ## Infinite products `∏_{j ≥ 0} (1 - X^{d j})` -/

noncomputable def fprod (d : ℕ → ℕ) (J : ℕ) : ℚ⟦X⟧ := ∏ j ∈ range J, (1 - X ^ d j)

noncomputable def pinf (d : ℕ → ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => coeff m (fprod d (m + 1))

/-- admissible exponent sequences -/
noncomputable def Adm (d : ℕ → ℕ) : Prop := ∀ j, j + 1 ≤ d j ∧ d j ≤ d (j + 1)

lemma Adm.ge {d : ℕ → ℕ} (hd : Adm d) (j : ℕ) : j + 1 ≤ d j := (hd j).1

lemma Adm.mono {d : ℕ → ℕ} (hd : Adm d) {i j : ℕ} (h : i ≤ j) : d i ≤ d j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact le_trans (ih (by omega)) (hd j).2
    · have : i = j + 1 := by omega
      subst this; exact le_rfl

lemma Adm.shift {d : ℕ → ℕ} (hd : Adm d) (J : ℕ) : Adm (fun j => d (j + J)) := by
  intro j
  refine ⟨?_, ?_⟩
  · show j + 1 ≤ d (j + J)
    have := hd.ge (j + J); omega
  · show d (j + J) ≤ d (j + 1 + J)
    have := (hd (j + J)).2; simpa [Nat.add_right_comm] using this

lemma fprod_eqUpTo {d : ℕ → ℕ} (hd : Adm d) {m J J' : ℕ} (hJ : m + 1 ≤ J) (hJ' : J ≤ J') :
    EqUpTo m (fprod d J') (fprod d J) := by
  unfold fprod
  rw [← Finset.prod_range_mul_prod_Ico _ hJ']
  have h2 : EqUpTo m (∏ j ∈ Ico J J', (1 - X ^ d j)) 1 :=
    eqUpTo_prod_one_sub _ _ (fun j hj => by
      have := hd.ge j; have := (Finset.mem_Ico.1 hj).1; omega)
  simpa using (EqUpTo.refl m (∏ j ∈ range J, (1 - X ^ d j))).mul h2

lemma pinf_eqUpTo {d : ℕ → ℕ} (hd : Adm d) {m J : ℕ} (hJ : m + 1 ≤ J) :
    EqUpTo m (pinf d) (fprod d J) := by
  intro k hk
  rw [pinf, coeff_mk]
  exact ((fprod_eqUpTo hd (m := k) (J := k + 1) (J' := J) le_rfl (by omega)) k le_rfl).symm

lemma eq_of_eqUpTo {f g : ℚ⟦X⟧} (h : ∀ m, EqUpTo m f g) : f = g :=
  PowerSeries.ext fun m => h m m le_rfl

lemma pinf_step {d : ℕ → ℕ} (hd : Adm d) :
    pinf d = (1 - X ^ d 0) * pinf (fun j => d (j + 1)) := by
  apply eq_of_eqUpTo
  intro m
  have h1 := pinf_eqUpTo hd (m := m) (J := m + 2) (by omega)
  have h2 := pinf_eqUpTo (hd.shift 1) (m := m) (J := m + 1) le_rfl
  refine h1.trans ?_
  have : fprod d (m + 2) = (1 - X ^ d 0) * fprod (fun j => d (j + 1)) (m + 1) := by
    unfold fprod; rw [Finset.prod_range_succ' _ (m + 1)]; ring
  rw [this]
  exact (EqUpTo.refl _ _).mul h2.symm

lemma pinf_tail {d : ℕ → ℕ} (hd : Adm d) (J : ℕ) :
    pinf d = fprod d J * pinf (fun j => d (j + J)) := by
  induction J with
  | zero => simp [fprod]
  | succ J ih =>
    rw [ih, pinf_step (hd.shift J)]
    unfold fprod; rw [Finset.prod_range_succ]
    simp only [zero_add]
    have : (fun j => d (j + 1 + J)) = fun j => d (j + (J + 1)) := by
      funext j; congr 1; omega
    rw [this]; ring

lemma pinf_eqUpTo_one {d : ℕ → ℕ} (hd : Adm d) {m : ℕ} (hm : m < d 0) :
    EqUpTo m (pinf d) 1 := by
  refine (pinf_eqUpTo hd (m := m) (J := m + 1) le_rfl).trans ?_
  exact eqUpTo_prod_one_sub _ _ (fun j _ => lt_of_lt_of_le hm (hd.mono (Nat.zero_le j)))

lemma constantCoeff_pinf {d : ℕ → ℕ} (hd : Adm d) : constantCoeff (pinf d) = 1 := by
  have := pinf_eqUpTo_one hd (m := 0) (by have := hd.ge 0; omega) 0 le_rfl
  rw [← coeff_zero_eq_constantCoeff_apply]; simpa using this

/-- arithmetic progressions `b, b+s, b+2s, ...` -/
lemma adm_ap {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) : Adm (fun j => b + s * j) := by
  intro j
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

end KR9

/-! ## Transfer to Laurent series -/

namespace KR9
open Finset PowerSeries

noncomputable def ofPS : ℚ⟦X⟧ →+* K := HahnSeries.ofPowerSeries ℤ ℚ

lemma coeff_ofPS_neg (f : ℚ⟦X⟧) {i : ℤ} (hi : i < 0) : (ofPS f).coeff i = 0 := by
  unfold ofPS
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  simp only [Set.mem_range, not_exists]
  intro n h
  simp at h
  omega

lemma coeff_ofPS_nat (f : ℚ⟦X⟧) (n : ℕ) : (ofPS f).coeff (n : ℤ) = coeff n f :=
  HahnSeries.ofPowerSeries_apply_coeff f n

lemma ofPS_X : ofPS X = q := by
  unfold ofPS q; rw [HahnSeries.ofPowerSeries_X]

lemma small_ofPS (f : ℚ⟦X⟧) : Small 0 (ofPS f) :=
  small_of_coeff fun i hi => coeff_ofPS_neg f hi

/-- `ofPS f ≡ ofPS g (mod q^(m+1))` from `EqUpTo m f g` -/
lemma small_ofPS_sub {m : ℕ} {f g : ℚ⟦X⟧} (h : EqUpTo m f g) :
    Small (m + 1) (ofPS f - ofPS g) := by
  apply small_of_coeff
  intro i hi
  rcases lt_or_ge i 0 with h0 | h0
  · rw [HahnSeries.coeff_sub, coeff_ofPS_neg _ h0, coeff_ofPS_neg _ h0, sub_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [HahnSeries.coeff_sub, coeff_ofPS_nat, coeff_ofPS_nat, h n (by omega), sub_self]

lemma eq_of_small_all {x : K} (h : ∀ L : ℕ, Small L x) : x = 0 := by
  ext i
  rcases lt_or_ge i 0 with h0 | h0
  · exact small_coeff (h 0) (by omega)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact small_coeff (h (n + 1)) (by omega)

/-- `(q^b ; q^s)_∞` -/
noncomputable def P (b s : ℕ) : K := ofPS (pinf (fun j => b + s * j))

lemma P_step {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) : P b s = (1 - q ^ b) * P (b + s) s := by
  unfold P
  rw [pinf_step (adm_ap hb hs)]
  simp only [map_mul, map_sub, map_one, map_pow, ofPS_X, mul_zero, add_zero]
  congr 3
  funext j; ring

lemma P_tail {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) (J : ℕ) :
    P b s = (∏ j ∈ range J, (1 - q ^ (b + s * j))) * P (b + s * J) s := by
  unfold P
  rw [pinf_tail (adm_ap hb hs) J]
  simp only [map_mul, fprod, map_prod, map_sub, map_one, map_pow, ofPS_X]
  congr 3
  funext j; ring

lemma P_small {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) : Small b (P b s - 1) := by
  have h := pinf_eqUpTo_one (adm_ap hb hs) (m := b - 1) (by simp; omega)
  have := small_ofPS_sub h
  rw [map_one] at this
  have hb' : ((b - 1 : ℕ) : ℤ) + 1 = b := by omega
  rw [hb'] at this
  exact this

lemma P_ps (b s : ℕ) : Small 0 (P b s) := small_ofPS _

lemma P_ne_zero {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) : P b s ≠ 0 := by
  intro h
  have := small_coeff (P_small hb hs) (i := 0) (by omega)
  rw [h] at this; simp at this

end KR9

namespace KR9
open Finset
section DDgen


variable {F : Type*} [Field F]

/-- Lagrange weight of node `k` on the index interval `[i,j]` -/
noncomputable def lw (z : ℕ → F) (i j k : ℕ) : F := (∏ l ∈ (Icc i j).erase k, (z k - z l))⁻¹

/-- divided difference of the values `f` on the nodes `z` over `[i,j]` -/
noncomputable def ddi (z : ℕ → F) (f : ℕ → F) (i j : ℕ) : F := ∑ k ∈ Icc i j, f k * lw z i j k

noncomputable def Inj (z : ℕ → F) (n : ℕ) : Prop := ∀ k ≤ n, ∀ l ≤ n, k ≠ l → z k - z l ≠ 0

lemma ddi_self (z : ℕ → F) (f : ℕ → F) (i : ℕ) : ddi z f i i = f i := by
  simp [ddi, lw]

/-- removing the left end point -/
lemma lw_left {z : ℕ → F} {n i j k : ℕ} (hz : Inj z n) (hj : j ≤ n) (hik : i < k) (hkj : k ≤ j) :
    (z k - z i) * lw z i j k = lw z (i + 1) j k := by
  unfold lw
  have : (Icc i j).erase k = insert i ((Icc (i + 1) j).erase k) := by
    ext x; simp only [mem_erase, mem_Icc, mem_insert]; omega
  rw [this, prod_insert (by simp), mul_inv, ← mul_assoc, mul_inv_cancel₀ (hz k (by omega) i (by omega) (by omega)), one_mul]

/-- removing the right end point -/
lemma lw_right {z : ℕ → F} {n i j k : ℕ} (hz : Inj z n) (hj : j ≤ n) (hik : i ≤ k) (hkj : k < j) :
    (z k - z j) * lw z i j k = lw z i (j - 1) k := by
  unfold lw
  have : (Icc i j).erase k = insert j ((Icc i (j - 1)).erase k) := by
    ext x; simp only [mem_erase, mem_Icc, mem_insert]; omega
  rw [this, prod_insert (by simp; omega), mul_inv, ← mul_assoc, mul_inv_cancel₀ (hz k (by omega) j hj (by omega)), one_mul]

lemma sum_Icc_split_left (f : ℕ → F) {i j : ℕ} (h : i ≤ j) :
    ∑ k ∈ Icc i j, f k = f i + ∑ k ∈ Icc (i + 1) j, f k := by
  have : Icc i j = insert i (Icc (i + 1) j) := by ext x; simp; omega
  rw [this, sum_insert (by simp)]

lemma sum_Icc_split_right (f : ℕ → F) {i j : ℕ} (h : i < j) :
    ∑ k ∈ Icc i j, f k = f j + ∑ k ∈ Icc i (j - 1), f k := by
  have : Icc i j = insert j (Icc i (j - 1)) := by ext x; simp; omega
  rw [this, sum_insert (by simp; omega)]

/-- divided difference of a constant vanishes -/
lemma ddi_one {z : ℕ → F} {n : ℕ} (hz : Inj z n) :
    ∀ d i j, j = i + d → 1 ≤ d → j ≤ n → ∑ k ∈ Icc i j, lw z i j k = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i j hij hd hjn
  have hne : z j - z i ≠ 0 := hz j hjn i (by omega) (by omega)
  have key : (z j - z i) * ∑ k ∈ Icc i j, lw z i j k =
      ∑ k ∈ Icc (i + 1) j, lw z (i + 1) j k - ∑ k ∈ Icc i (j - 1), lw z i (j - 1) k := by
    rw [mul_sum]
    have e1 : ∀ k ∈ Icc i j, (z j - z i) * lw z i j k =
        (z k - z i) * lw z i j k - (z k - z j) * lw z i j k := fun k _ => by ring
    rw [sum_congr rfl e1, sum_sub_distrib]
    congr 1
    · rw [sum_Icc_split_left _ (by omega : i ≤ j), sub_self, zero_mul, zero_add]
      exact sum_congr rfl fun k hk => by
        rw [mem_Icc] at hk; exact lw_left hz hjn (by omega) hk.2
    · rw [sum_Icc_split_right _ (by omega : i < j), sub_self, zero_mul, zero_add]
      exact sum_congr rfl fun k hk => by
        rw [mem_Icc] at hk; exact lw_right hz hjn hk.1 (by omega)
  have rhs0 : ∑ k ∈ Icc (i + 1) j, lw z (i + 1) j k - ∑ k ∈ Icc i (j - 1), lw z i (j - 1) k = 0 := by
    rcases Nat.lt_or_ge d 2 with h2 | h2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hj : j = i + 1 := hij
      subst hj
      simp [lw]
    · rw [ih (d - 1) (by omega) (i + 1) j (by omega) (by omega) hjn,
          ih (d - 1) (by omega) i (j - 1) (by omega) (by omega) (by omega), sub_zero]
  rw [rhs0] at key
  exact (mul_eq_zero.1 key).resolve_left hne

/-- linear Leibniz rule -/
lemma ddi_linear {z : ℕ → F} {n : ℕ} (hz : Inj z n) (f : ℕ → F) (α β : F) {i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) :
    ddi z (fun k => (α - β * z k) * f k) i j = (α - β * z i) * ddi z f i j - β * ddi z f (i + 1) j := by
  unfold ddi
  rw [mul_sum]
  have e1 : ∀ k ∈ Icc i j, (α - β * z k) * f k * lw z i j k =
      (α - β * z i) * (f k * lw z i j k) - β * (f k * ((z k - z i) * lw z i j k)) :=
    fun k _ => by ring
  rw [sum_congr rfl e1, sum_sub_distrib, ← mul_sum]
  congr 1
  rw [sum_Icc_split_left _ (by omega : i ≤ j), sub_self, zero_mul, mul_zero, mul_zero, zero_add,
    mul_sum]
  exact sum_congr rfl fun k hk => by
    rw [mem_Icc] at hk; rw [lw_left hz hjn (by omega) hk.2]

end DDgen
end KR9

namespace KR9
open Finset

/-! ## The estimate (Xia, Lemma 2.2) -/

lemma small_prod_one_sub {ι : Type*} (s : Finset ι) (e : ι → ℕ) (E : ℕ) (he : ∀ i ∈ s, E ≤ e i) :
    Small E (∏ i ∈ s, (1 - q ^ e i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero (E : ℤ)
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := ih fun i hi => he i (mem_insert_of_mem hi)
    have h2 : Small (E + 0) (q ^ e a * ∏ i ∈ s, (1 - q ^ e i)) := by
      refine small_mul (small_mono (by exact_mod_cast he a (mem_insert_self _ _)) (small_q_pow _)) ?_
      simpa using small_add (small_mono (by positivity) h1) small_one
    have : (1 - q ^ e a) * ∏ i ∈ s, (1 - q ^ e i) - 1 =
        (∏ i ∈ s, (1 - q ^ e i) - 1) - q ^ e a * ∏ i ∈ s, (1 - q ^ e i) := by ring
    rw [this]; simpa using small_sub h1 h2

/-- `(q^9;q^9)_m` -/
noncomputable def Q9 (m : ℕ) : K := ∏ i ∈ range m, (1 - q ^ (9 * (i + 1)))

/-- complete homogeneous symmetric polynomial `h_m(1, q^9, ..., q^{9(J-1)})` -/
noncomputable def hb : ℕ → ℕ → K
  | 0, m => if m = 0 then 1 else 0
  | J + 1, 0 => 1
  | J + 1, m + 1 => hb J (m + 1) + q ^ (9 * J) * hb (J + 1) m

lemma hb_ps : ∀ J m, Small 0 (hb J m)
  | 0, m => by unfold hb; split_ifs; exacts [small_one, small_zero 0]
  | J + 1, 0 => by unfold hb; exact small_one
  | J + 1, m + 1 => by
    unfold hb
    exact small_add (hb_ps J (m + 1))
      (by simpa using small_mul (small_mono (by positivity) (small_q_pow _)) (hb_ps (J + 1) m))

lemma hb_zero (J : ℕ) : hb J 0 = 1 := by cases J <;> simp [hb]

lemma Q9_mul_hb : ∀ J m, Q9 m * hb J m = ∏ i ∈ range m, (1 - q ^ (9 * (J + i)))
  | 0, 0 => by simp [Q9, hb]
  | 0, m + 1 => by simp [hb, prod_range_succ']
  | J + 1, 0 => by simp [Q9, hb]
  | J + 1, m + 1 => by
    have h1 := Q9_mul_hb J (m + 1)
    have h2 := Q9_mul_hb (J + 1) m
    have hrec : hb (J + 1) (m + 1) = hb J (m + 1) + q ^ (9 * J) * hb (J + 1) m := by rw [hb]
    have hQ : Q9 (m + 1) = Q9 m * (1 - q ^ (9 * (m + 1))) := by simp [Q9, prod_range_succ]
    set R := ∏ i ∈ range m, (1 - q ^ (9 * (J + 1 + i))) with hR
    have e1 : ∏ i ∈ range (m + 1), (1 - q ^ (9 * (J + i))) = (1 - q ^ (9 * J)) * R := by
      have hi : ∀ i, 9 * (J + (i + 1)) = 9 * (J + 1 + i) := fun i => by ring
      rw [prod_range_succ', hR]
      simp only [hi, add_zero]
      ring
    have e2 : ∏ i ∈ range (m + 1), (1 - q ^ (9 * (J + 1 + i))) = R * (1 - q ^ (9 * (J + 1 + m))) := by
      rw [prod_range_succ]
    have e3 : q ^ (9 * (J + 1 + m)) = q ^ (9 * J) * q ^ (9 * (m + 1)) := by
      rw [← pow_add]; congr 1; ring
    rw [hrec, mul_add, h1, e1, e2, e3, hQ]
    have : Q9 m * (1 - q ^ (9 * (m + 1))) * (q ^ (9 * J) * hb (J + 1) m) =
        q ^ (9 * J) * (1 - q ^ (9 * (m + 1))) * (Q9 m * hb (J + 1) m) := by ring
    rw [this, h2]
    ring

lemma Q9_small (m : ℕ) : Small 9 (Q9 m - 1) := by
  unfold Q9
  have := small_prod_one_sub (range m) (fun i => 9 * (i + 1)) 9 (fun i _ => by omega)
  simpa using this

lemma Q9_inv (m : ℕ) : Small 0 (Q9 m)⁻¹ ∧ Small 9 ((Q9 m)⁻¹ - 1) := small_inv (by norm_num) (Q9_small m)

lemma Q9_ne_zero (m : ℕ) : Q9 m ≠ 0 := by
  intro h; have := small_coeff (Q9_small m) (i := 0) (by norm_num)
  rw [h] at this; simp at this

lemma hb_approx (J m : ℕ) : Small (9 * J) (hb J m - (Q9 m)⁻¹) := by
  have h := Q9_mul_hb J m
  have hs := small_prod_one_sub (range m) (fun i => 9 * (J + i)) (9 * J) (fun i _ => by omega)
  have : hb J m - (Q9 m)⁻¹ = (∏ i ∈ range m, (1 - q ^ (9 * (J + i))) - 1) * (Q9 m)⁻¹ := by
    rw [← h]; field_simp [Q9_ne_zero m]
  rw [this]
  simpa using small_mul hs (Q9_inv m).1

section est
variable (a b : ℕ → ℕ) (n L c : ℕ)

noncomputable def zz (k : ℕ) : K := q ^ a k + q ^ b k

noncomputable def FJ (J k : ℕ) : K := (∏ j ∈ range J, ((1 - q ^ (a k + 9 * j)) * (1 - q ^ (b k + 9 * j))))⁻¹

variable {a b n L c}

lemma ell_eq (hc : ∀ k ≤ n, a k + b k = c) (J : ℕ) {k : ℕ} (hk : k ≤ n) :
    (1 - q ^ (a k + 9 * J)) * (1 - q ^ (b k + 9 * J)) =
      (1 + q ^ (c + 18 * J)) - q ^ (9 * J) * zz a b k := by
  unfold zz
  have : q ^ (c + 18 * J) = q ^ (a k + 9 * J) * q ^ (b k + 9 * J) := by
    rw [← pow_add, ← hc k hk]; ring_nf
  rw [this]; ring_nf

lemma ell_small (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (J : ℕ) {k : ℕ} (hk : k ≤ n) :
    Small L ((1 - q ^ (a k + 9 * J)) * (1 - q ^ (b k + 9 * J)) - 1) := by
  have := small_prod_one_sub ({0, 1} : Finset ℕ) (fun i => if i = 0 then a k + 9 * J else b k + 9 * J)
    L (fun i _ => by have := hL k hk; split_ifs <;> omega)
  simpa [prod_pair] using this

lemma ell_ne (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (hL1 : 1 ≤ L) (J : ℕ) {k : ℕ} (hk : k ≤ n) :
    (1 - q ^ (a k + 9 * J)) * (1 - q ^ (b k + 9 * J)) ≠ 0 := by
  intro h
  have := small_coeff (ell_small hL J hk) (i := 0) (by omega)
  rw [h] at this; simp at this

lemma FJ_succ' (J k : ℕ) :
    FJ a b (J + 1) k = FJ a b J k * ((1 - q ^ (a k + 9 * J)) * (1 - q ^ (b k + 9 * J)))⁻¹ := by
  unfold FJ; rw [prod_range_succ, mul_inv]

lemma FJ_succ (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (hL1 : 1 ≤ L) (J : ℕ) {k : ℕ} (hk : k ≤ n) :
    FJ a b J k = ((1 - q ^ (a k + 9 * J)) * (1 - q ^ (b k + 9 * J))) * FJ a b (J + 1) k := by
  rw [FJ_succ', mul_comm (FJ a b J k), ← mul_assoc, mul_inv_cancel₀ (ell_ne hL hL1 J hk), one_mul]

lemma small_prod_sub_one {ι : Type*} (s : Finset ι) (f : ι → K) {L : ℤ} (hL : 0 ≤ L)
    (h : ∀ i ∈ s, Small L (f i - 1)) : Small L (∏ i ∈ s, f i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero L
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := ih fun i hi => h i (mem_insert_of_mem hi)
    have h0 : Small 0 (∏ i ∈ s, f i) := by
      simpa using small_add (small_mono hL h1) small_one
    have : f a * ∏ i ∈ s, f i - 1 = (f a - 1) * ∏ i ∈ s, f i + (∏ i ∈ s, f i - 1) := by ring
    rw [this]
    exact small_add (small_mul_right (h a (mem_insert_self _ _)) h0) h1

lemma FJ_small (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (hL1 : 1 ≤ L) (J : ℕ) {k : ℕ} (hk : k ≤ n) :
    Small 0 (FJ a b J k) := by
  unfold FJ
  have hs := small_prod_sub_one (range J)
    (fun j => (1 - q ^ (a k + 9 * j)) * (1 - q ^ (b k + 9 * j))) (L := L) (by positivity)
    (fun j _ => ell_small hL j hk)
  exact (small_inv (by exact_mod_cast hL1) hs).1

/-- the main induction -/
lemma est_J (hz : Inj (zz a b) n) (hc : ∀ k ≤ n, a k + b k = c)
    (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (hL1 : 1 ≤ L) :
    ∀ J d i, i + d ≤ n →
      Small 0 (ddi (zz a b) (FJ a b J) i (i + d)) ∧
      Small L (ddi (zz a b) (FJ a b J) i (i + d) - hb J d) := by
  intro J
  induction J with
  | zero =>
    intro d i hid
    have hF : FJ a b 0 = fun _ => 1 := by funext k; simp [FJ]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [add_zero, ddi_self, hF, hb_zero, sub_self]
      exact ⟨small_one, small_zero _⟩
    · have h0 : ddi (zz a b) (FJ a b 0) i (i + d) = 0 := by
        rw [hF]; unfold ddi; simp only [one_mul]
        exact ddi_one hz d i (i + d) rfl hd hid
      have hb0 : hb 0 d = 0 := by simp [hb]; omega
      rw [h0, hb0, sub_zero]; exact ⟨small_zero _, small_zero _⟩
  | succ J ih =>
    intro d
    induction d with
    | zero =>
      intro i hi
      simp only [add_zero, ddi_self]
      have hF := FJ_succ hL hL1 J (k := i) (by omega)
      have hinv := small_inv (by exact_mod_cast hL1) (ell_small hL J (k := i) (by omega))
      have hFJ : FJ a b (J + 1) i = FJ a b J i * ((1 - q ^ (a i + 9 * J)) * (1 - q ^ (b i + 9 * J)))⁻¹ := by
        rw [hF, mul_comm, ← mul_assoc, inv_mul_cancel₀ (ell_ne hL hL1 J (by omega)), one_mul]
      refine ⟨FJ_small hL hL1 _ (by omega), ?_⟩
      have h1 := (ih 0 i (by omega)).2
      rw [add_zero, ddi_self, hb_zero] at h1
      rw [hb_zero, hFJ]
      have : FJ a b J i * ((1 - q ^ (a i + 9 * J)) * (1 - q ^ (b i + 9 * J)))⁻¹ - 1 =
          (FJ a b J i - 1) * ((1 - q ^ (a i + 9 * J)) * (1 - q ^ (b i + 9 * J)))⁻¹ +
          (((1 - q ^ (a i + 9 * J)) * (1 - q ^ (b i + 9 * J)))⁻¹ - 1) := by ring
      rw [this]
      exact small_add (small_mul_right h1 hinv.1) hinv.2
    | succ d ihd =>
      intro i hid
      -- relation from the linear Leibniz rule
      set ℓ : K := (1 - q ^ (a i + 9 * J)) * (1 - q ^ (b i + 9 * J)) with hℓ
      have hrel : ddi (zz a b) (FJ a b J) i (i + (d + 1)) =
          ℓ * ddi (zz a b) (FJ a b (J + 1)) i (i + (d + 1)) -
            q ^ (9 * J) * ddi (zz a b) (FJ a b (J + 1)) (i + 1) (i + (d + 1)) := by
        have e : FJ a b J = fun k => if k ≤ n then
            ((1 + q ^ (c + 18 * J)) - q ^ (9 * J) * zz a b k) * FJ a b (J + 1) k else FJ a b J k := by
          funext k; split_ifs with hk
          · rw [← ell_eq hc J hk]; exact FJ_succ hL hL1 J hk
          · rfl
        have e2 : ddi (zz a b) (FJ a b J) i (i + (d + 1)) = ddi (zz a b)
            (fun k => ((1 + q ^ (c + 18 * J)) - q ^ (9 * J) * zz a b k) * FJ a b (J + 1) k) i (i + (d + 1)) := by
          unfold ddi
          refine sum_congr rfl fun k hk => ?_
          rw [mem_Icc] at hk
          rw [FJ_succ hL hL1 J (k := k) (by omega), ell_eq hc J (k := k) (by omega)]
        rw [e2, ddi_linear hz _ _ _ (by omega) hid, ← ell_eq hc J (k := i) (by omega)]
      have hℓne : ℓ ≠ 0 := ell_ne hL hL1 J (by omega)
      have hinv := small_inv (by exact_mod_cast hL1) (ell_small hL J (k := i) (by omega))
      have hsolve : ddi (zz a b) (FJ a b (J + 1)) i (i + (d + 1)) =
          (ddi (zz a b) (FJ a b J) i (i + (d + 1)) +
            q ^ (9 * J) * ddi (zz a b) (FJ a b (J + 1)) (i + 1) (i + (d + 1))) * ℓ⁻¹ := by
        rw [hrel]; field_simp; ring
      have hA := ih (d + 1) i hid
      have hB := ihd (i + 1) (by omega)
      have hidx : i + 1 + d = i + (d + 1) := by ring
      rw [hidx] at hB
      have hq : Small 0 (q ^ (9 * J)) := small_mono (by positivity) (small_q_pow _)
      have hS0 : Small 0 (ddi (zz a b) (FJ a b J) i (i + (d + 1)) +
            q ^ (9 * J) * ddi (zz a b) (FJ a b (J + 1)) (i + 1) (i + (d + 1))) :=
        small_add hA.1 (small_mul_left hq hB.1)
      rw [hsolve]
      refine ⟨small_mul_right hS0 hinv.1, ?_⟩
      have hbrec : hb (J + 1) (d + 1) = hb J (d + 1) + q ^ (9 * J) * hb (J + 1) d := by rw [hb]
      rw [hbrec]
      have : (ddi (zz a b) (FJ a b J) i (i + (d + 1)) +
            q ^ (9 * J) * ddi (zz a b) (FJ a b (J + 1)) (i + 1) (i + (d + 1))) * ℓ⁻¹ -
            (hb J (d + 1) + q ^ (9 * J) * hb (J + 1) d) =
          ((ddi (zz a b) (FJ a b J) i (i + (d + 1)) - hb J (d + 1)) +
            q ^ (9 * J) * (ddi (zz a b) (FJ a b (J + 1)) (i + 1) (i + (d + 1)) - hb (J + 1) d)) * ℓ⁻¹ +
          (hb J (d + 1) + q ^ (9 * J) * hb (J + 1) d) * (ℓ⁻¹ - 1) := by ring
      rw [this]
      refine small_add (small_mul_right (small_add hA.2 (small_mul_left hq hB.2)) hinv.1) ?_
      exact small_mul_left (small_add (hb_ps _ _) (small_mul_left hq (hb_ps _ _))) hinv.2

end est

end KR9

namespace KR9
open Finset

section est2
variable {a b : ℕ → ℕ} {n L c : ℕ}

lemma tail_approx (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (hL1 : 1 ≤ L) (J : ℕ) {k : ℕ} (hk : k ≤ n) :
    Small (L + 9 * J) ((P (a k) 9 * P (b k) 9)⁻¹ - FJ a b J k) := by
  have ha1 : 1 ≤ a k := le_trans hL1 (hL k hk).1
  have hb1 : 1 ≤ b k := le_trans hL1 (hL k hk).2
  have hPa := P_tail ha1 (by norm_num : 1 ≤ 9) J
  have hPb := P_tail hb1 (by norm_num : 1 ≤ 9) J
  set u := P (a k + 9 * J) 9 * P (b k + 9 * J) 9 with hu
  have hsa := P_small (b := a k + 9 * J) (by omega) (by norm_num : 1 ≤ 9)
  have hsb := P_small (b := b k + 9 * J) (by omega) (by norm_num : 1 ≤ 9)
  have hu1 : Small (L + 9 * J) (u - 1) := by
    have e : u - 1 = (P (a k + 9 * J) 9 - 1) * P (b k + 9 * J) 9 + (P (b k + 9 * J) 9 - 1) := by
      rw [hu]; ring
    rw [e]
    refine small_add (small_mul_right (small_mono ?_ hsa) (P_ps _ _)) (small_mono ?_ hsb)
    · have := (hL k hk).1; push_cast; omega
    · have := (hL k hk).2; push_cast; omega
  have hinv := small_inv (by push_cast; omega) hu1
  have hF : (P (a k) 9 * P (b k) 9)⁻¹ = FJ a b J k * u⁻¹ := by
    rw [hPa, hPb, FJ, hu, prod_mul_distrib]
    rw [show ((∏ j ∈ range J, (1 - q ^ (a k + 9 * j))) * P (a k + 9 * J) 9 *
        ((∏ j ∈ range J, (1 - q ^ (b k + 9 * j))) * P (b k + 9 * J) 9)) =
        ((∏ j ∈ range J, (1 - q ^ (a k + 9 * j))) * ∏ j ∈ range J, (1 - q ^ (b k + 9 * j))) *
        (P (a k + 9 * J) 9 * P (b k + 9 * J) 9) by ring]
    rw [mul_inv]
  rw [hF]
  have : FJ a b J k * u⁻¹ - FJ a b J k = FJ a b J k * (u⁻¹ - 1) := by ring
  rw [this]
  simpa using small_mul (FJ_small hL hL1 J hk) hinv.2

/-- **Estimate** (Xia, Lemma 2.2, coefficientwise form) -/
theorem est_inf (hz : Inj (zz a b) n) (hc : ∀ k ≤ n, a k + b k = c)
    (hL : ∀ k ≤ n, L ≤ a k ∧ L ≤ b k) (hL1 : 1 ≤ L) :
    Small 0 (∑ k ∈ Icc 0 n, (P (a k) 9 * P (b k) 9)⁻¹ * lw (zz a b) 0 n k) ∧
    Small L (∑ k ∈ Icc 0 n, (P (a k) 9 * P (b k) 9)⁻¹ * lw (zz a b) 0 n k - (Q9 n)⁻¹) := by
  obtain ⟨v, hv⟩ := exists_small_finset (Icc 0 n) (fun k => lw (zz a b) 0 n k)
  set J : ℕ := Int.toNat ((L : ℤ) - v) + L with hJ
  have hJ1 : (L : ℤ) - v ≤ 9 * J := by
    have := Int.self_le_toNat ((L : ℤ) - v); push_cast [hJ]; omega
  have hJ2 : (L : ℤ) ≤ 9 * J := by push_cast [hJ]; omega
  set D := ∑ k ∈ Icc 0 n, (P (a k) 9 * P (b k) 9)⁻¹ * lw (zz a b) 0 n k
  have hDJ : Small (L + 9 * J + v) (D - ddi (zz a b) (FJ a b J) 0 n) := by
    unfold ddi
    rw [← sum_sub_distrib]
    refine small_sum _ _ fun k hk => ?_
    rw [← sub_mul]
    have hk' : k ≤ n := (mem_Icc.1 hk).2
    exact small_mul (tail_approx hL hL1 J hk') (hv k hk)
  have hE := est_J hz hc hL hL1 J n 0 (by omega)
  rw [zero_add] at hE
  have h1 : Small 0 (D - ddi (zz a b) (FJ a b J) 0 n) := small_mono (by push_cast; omega) hDJ
  refine ⟨by simpa using small_add h1 hE.1, ?_⟩
  have e : D - (Q9 n)⁻¹ = (D - ddi (zz a b) (FJ a b J) 0 n) +
      (ddi (zz a b) (FJ a b J) 0 n - hb J n) + (hb J n - (Q9 n)⁻¹) := by ring
  rw [e]
  refine small_add (small_add (small_mono (by push_cast; omega) hDJ) hE.2) ?_
  exact small_mono (by exact_mod_cast hJ2) (hb_approx J n)

end est2

end KR9

namespace KR9
open Finset

/-! ## Arithmetic progressions of exponents -/

noncomputable def ap (s len : ℕ) : Finset ℕ := (range (s + 3 * len)).filter (fun e => s ≤ e ∧ e % 3 = s % 3)

lemma mem_ap {s len e : ℕ} : e ∈ ap s len ↔ s ≤ e ∧ e < s + 3 * len ∧ e % 3 = s % 3 := by
  simp only [ap, mem_filter, mem_range]; tauto

lemma ap_eq_image (s len : ℕ) : ap s len = (range len).image (fun k => s + 3 * k) := by
  ext e; simp only [mem_ap, mem_image, mem_range]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(e - s) / 3, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega

lemma ap_card (s len : ℕ) : (ap s len).card = len := by
  rw [ap_eq_image, card_image_of_injective _ (fun a b h => by simp at h; omega), card_range]

lemma Icc_zero_eq_range (n : ℕ) : Icc 0 n = range (n + 1) := by
  ext; simp only [mem_Icc, mem_range]; omega

/-! ## Evaluated products -/

/-- `Φ_N(e) = 1/((q^e;q^9)_∞ (q^{9N-e};q^9)_∞)` -/
noncomputable def Phi (N e : ℕ) : K := (P e 9 * P (9 * N - e) 9)⁻¹

/-- the node `z_N(e) = q^e + q^{9N-e}` -/
noncomputable def zN (N e : ℕ) : K := q ^ e + q ^ (9 * N - e)

/-- Lagrange divided difference of `Φ_{9,9N}` at the nodes `z_N(a0 + 3k)`, `0 ≤ k ≤ nn` -/
noncomputable def DD (N a0 nn : ℕ) : K :=
  ∑ k ∈ Icc 0 nn, Phi N (a0 + 3 * k) * lw (fun k => zN N (a0 + 3 * k)) 0 nn k

lemma Phi_step {N e : ℕ} (h1 : 1 ≤ e) (h : e < 9 * N) :
    Phi (N + 1) e = Phi N e * (1 - q ^ (9 * N - e)) := by
  unfold Phi
  have hs := P_step (b := 9 * N - e) (s := 9) (by omega) (by norm_num)
  have e1 : 9 * N - e + 9 = 9 * (N + 1) - e := by omega
  rw [e1] at hs
  rw [hs]
  have h0 : (1 : K) - q ^ (9 * N - e) ≠ 0 := one_sub_q_pow_ne (by omega)
  have hP1 := P_ne_zero (b := e) (s := 9) h1 (by norm_num)
  have hP2 := P_ne_zero (b := 9 * (N + 1) - e) (s := 9) (by omega) (by norm_num)
  field_simp

/-- `Ψ(q^e) = 1/(q^e, q^{9-e}; q^9)_∞`, normalised via `Φ_N` -/
noncomputable def psiN (N e : ℕ) : K := Phi N e * q ^ (e * (N - 1)) / ∏ i ∈ Ico 1 N, (q ^ e - q ^ (9 * i))

noncomputable def Psi (e : ℕ) : K := psiN e e

lemma prod_Ico_ne {e N : ℕ} (he : e % 9 ≠ 0) : ∏ i ∈ Ico 1 N, (q ^ e - q ^ (9 * i)) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => q_pow_sub_ne (by omega)

lemma psiN_succ {N e : ℕ} (h1 : 1 ≤ e) (h : e < 9 * N) (he : e % 9 ≠ 0) :
    psiN (N + 1) e = psiN N e := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold psiN
  rw [Phi_step h1 h, prod_Ico_succ_top (by omega : 1 ≤ M + 1)]
  simp only [Nat.add_sub_cancel]
  have h0 := prod_Ico_ne (N := M + 1) he
  have h3 : q ^ e - q ^ (9 * (M + 1)) ≠ 0 := q_pow_sub_ne (by omega)
  rw [div_eq_div_iff (mul_ne_zero h0 h3) h0]
  have e2 : q ^ (9 * (M + 1)) = q ^ (9 * (M + 1) - e) * q ^ e := by rw [← pow_add]; congr 1; omega
  have e3 : q ^ (e * (M + 1)) = q ^ (e * M) * q ^ e := by rw [← pow_add, Nat.mul_succ]
  rw [e2, e3]
  ring

lemma psiN_eq {e : ℕ} (h1 : 1 ≤ e) (he : e % 9 ≠ 0) :
    ∀ N M, e < 9 * N → N ≤ M → psiN M e = psiN N e := by
  intro N M hN hNM
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih => rw [psiN_succ h1 (by omega) he, ih]

lemma Phi_Psi {N e : ℕ} (h1 : 1 ≤ e) (h : e < 9 * N) (he : e % 9 ≠ 0) :
    Phi N e * q ^ (e * (N - 1)) = Psi e * ∏ i ∈ Ico 1 N, (q ^ e - q ^ (9 * i)) := by
  have key : psiN N e = Psi e := by
    unfold Psi
    rcases le_total N e with hNe | hNe
    · exact (psiN_eq h1 he N e h hNe).symm
    · exact psiN_eq h1 he e N (by omega) hNe
  rw [← key]; unfold psiN
  field_simp [prod_Ico_ne (N := N) he]

lemma Psi_shift {e : ℕ} (h1 : 1 ≤ e) (he : e % 9 ≠ 0) : Psi (e + 9) = -q ^ e * Psi e := by
  -- use N = e + 2
  set N := e + 2 with hN
  have hA := Phi_Psi (N := N) (e := e) h1 (by omega) he
  have hB := Phi_Psi (N := N) (e := e + 9) (by omega) (by omega) (by omega)
  -- Phi N (e+9) * (1 - q^(9N-e-9)) = Phi N e * (1 - q^e)
  have hPe := P_step (b := e) (s := 9) h1 (by norm_num)
  have hPf := P_step (b := 9 * N - (e + 9)) (s := 9) (by omega) (by norm_num)
  have ef : 9 * N - (e + 9) + 9 = 9 * N - e := by omega
  rw [ef] at hPf
  have hPhi : Phi N (e + 9) * (1 - q ^ (9 * N - (e + 9))) = Phi N e * (1 - q ^ e) := by
    unfold Phi
    rw [hPe, hPf]
    have := P_ne_zero (b := e + 9) (s := 9) (by omega) (by norm_num)
    have := P_ne_zero (b := 9 * N - e) (s := 9) (by omega) (by norm_num)
    have := one_sub_q_pow_ne (d := e) (by omega)
    have := one_sub_q_pow_ne (d := 9 * N - (e + 9)) (by omega)
    field_simp
  -- products
  have hprod : ∏ i ∈ Ico 1 N, (q ^ (e + 9) - q ^ (9 * i)) =
      q ^ (9 * (N - 1)) * ((q ^ e - 1) * ∏ i ∈ Ico 1 (N - 1), (q ^ e - q ^ (9 * i))) := by
    have : ∀ i ∈ Ico 1 N, q ^ (e + 9) - q ^ (9 * i) = q ^ 9 * (q ^ e - q ^ (9 * (i - 1))) := by
      intro i hi
      rw [mem_Ico] at hi
      rw [mul_sub, ← pow_add, ← pow_add]
      congr 2 <;> omega
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, Nat.card_Ico, ← pow_mul]
    congr 1
    have hsplit : Ico 1 N = insert 1 (Ico 2 N) := by ext; simp; omega
    rw [hsplit, prod_insert (by simp)]
    simp only [Nat.sub_self, mul_zero, pow_zero]
    congr 1
    refine prod_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; omega
    · intro a ha b hb h; simp at ha hb h; omega
    · intro i hi; simp at hi ⊢; exact ⟨i + 1, by omega, by omega⟩
    · intro i hi; rfl
  have hsplitN : ∏ i ∈ Ico 1 N, (q ^ e - q ^ (9 * i)) =
      (∏ i ∈ Ico 1 (N - 1), (q ^ e - q ^ (9 * i))) * (q ^ e - q ^ (9 * (N - 1))) := by
    rw [show N = N - 1 + 1 by omega, prod_Ico_succ_top (by omega)]; simp
  have hq9 : q ^ (9 * (N - 1)) = q ^ (9 * N - (e + 9)) * q ^ e := by
    rw [← pow_add]; congr 1; omega
  have hexp : (e + 9) * (N - 1) = e * (N - 1) + 9 * (N - 1) := by ring
  rw [hexp, pow_add, hprod] at hB
  rw [hsplitN] at hA
  set PP := ∏ i ∈ Ico 1 (N - 1), (q ^ e - q ^ (9 * i)) with hPPdef
  set Z := q ^ (9 * (N - 1)) with hZ
  set W := q ^ (9 * N - (e + 9)) with hW
  set u := q ^ e with hu
  set Q := q ^ (e * (N - 1)) with hQ
  have h0 : PP ≠ 0 := prod_Ico_ne (N := N - 1) he
  have hx1 : u - 1 ≠ 0 := by
    have := q_pow_sub_ne (a := e) (b := 0) (by omega); simpa using this
  have hx2 : (1 : K) - W ≠ 0 := one_sub_q_pow_ne (by omega)
  have hZne : Z ≠ 0 := q_pow_ne_zero _
  have hF : Z * (u - 1) * PP * (1 - W) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero hZne hx1) h0) hx2
  apply mul_right_cancel₀ hF
  linear_combination (-(1 - W)) * hB + (Q * Z) * hPhi + (Z * (1 - u)) * hA + (Z * (u - 1) * Psi e * PP) * hq9

end KR9

namespace KR9
open Finset

/-! ## Residue sums (finite, evaluated at class-1 points) -/

noncomputable def RS (P1 P2 : Finset ℕ) (A : ℕ → K) : K :=
  ∑ e ∈ P1, Psi e * A e /
    (q ^ e * (∏ f ∈ P1.erase e, (q ^ e - q ^ f)) * ∏ f ∈ P2, (q ^ e - q ^ f))

lemma RS_congr {P1 P2 : Finset ℕ} {A B : ℕ → K} (h : ∀ e ∈ P1, A e = B e) :
    RS P1 P2 A = RS P1 P2 B := by
  unfold RS; exact sum_congr rfl fun e he => by rw [h e he]

lemma RS_add (P1 P2 : Finset ℕ) (A B : ℕ → K) :
    RS P1 P2 (fun e => A e + B e) = RS P1 P2 A + RS P1 P2 B := by
  unfold RS; rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring

lemma RS_smul (P1 P2 : Finset ℕ) (c : K) (A : ℕ → K) :
    RS P1 P2 (fun e => c * A e) = c * RS P1 P2 A := by
  unfold RS; rw [mul_sum]; exact sum_congr rfl fun e _ => by ring

lemma prod_sub_ne {e : ℕ} {S : Finset ℕ} (h : e ∉ S) : ∏ f ∈ S, (q ^ e - q ^ f) ≠ 0 :=
  prod_ne_zero_iff.2 fun f hf => q_pow_sub_ne (fun h' => h (h' ▸ hf))

lemma piece_sum {W1 W2 P1 P2 : Finset ℕ} {A F : ℕ → K} (h1 : P1 ⊆ W1) (h2 : P2 ⊆ W2)
    (hd : ∀ e ∈ W1, e ∉ W2)
    (hF : ∀ e ∈ W1, F e = A e * (∏ f ∈ W1 \ P1, (q ^ e - q ^ f)) *
      ∏ f ∈ W2 \ P2, (q ^ e - q ^ f)) :
    RS W1 W2 F = RS P1 P2 A := by
  unfold RS
  rw [← sum_sdiff h1]
  have h0 : ∑ e ∈ W1 \ P1, Psi e * F e / (q ^ e * (∏ f ∈ W1.erase e, (q ^ e - q ^ f)) *
      ∏ f ∈ W2, (q ^ e - q ^ f)) = 0 := by
    apply sum_eq_zero
    intro e he
    rw [hF e (sdiff_subset he), prod_eq_zero he (sub_self _)]
    simp
  rw [h0, zero_add]
  apply sum_congr rfl
  intro e he
  have heW : e ∈ W1 := h1 he
  rw [hF e heW]
  have hs1 : W1.erase e = (P1.erase e) ∪ (W1 \ P1) := by
    ext f; simp only [mem_erase, mem_union, mem_sdiff]; constructor
    · rintro ⟨hfe, hf⟩
      by_cases hfp : f ∈ P1
      · exact Or.inl ⟨hfe, hfp⟩
      · exact Or.inr ⟨hf, hfp⟩
    · rintro (⟨hfe, hf⟩ | ⟨hf, hfp⟩)
      · exact ⟨hfe, h1 hf⟩
      · exact ⟨fun h => hfp (h ▸ he), hf⟩
  have hdisj : Disjoint (P1.erase e) (W1 \ P1) := by
    rw [disjoint_left]; intro f hf hf'; exact (mem_sdiff.1 hf').2 (mem_of_mem_erase hf)
  rw [hs1, prod_union hdisj, ← prod_sdiff h2]
  have hX : ∏ f ∈ W1 \ P1, (q ^ e - q ^ f) ≠ 0 := prod_sub_ne (fun h => (mem_sdiff.1 h).2 he)
  have hY : ∏ f ∈ W2 \ P2, (q ^ e - q ^ f) ≠ 0 :=
    prod_sub_ne (fun h => hd e heW (mem_sdiff.1 h).1)
  have hB : ∏ f ∈ P1.erase e, (q ^ e - q ^ f) ≠ 0 := prod_sub_ne (fun h => (mem_erase.1 h).1 rfl)
  have hC : ∏ f ∈ P2, (q ^ e - q ^ f) ≠ 0 := prod_sub_ne (fun h => hd e heW (h2 h))
  have hq := q_pow_ne_zero e
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hq (mul_ne_zero hB hX)) (mul_ne_zero hY hC))
    (mul_ne_zero (mul_ne_zero hq hB) hC)]
  ring

/-! ## The kernel residue = Lagrange summand -/

noncomputable def Pi9 (M : ℕ) (t : K) : K := ∏ i ∈ range M, (t - q ^ (9 * (i + 1)))

lemma Pi9_eq_Ico (M : ℕ) (t : K) : Pi9 M t = ∏ i ∈ Ico 1 (M + 1), (t - q ^ (9 * i)) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]; unfold Pi9
  exact prod_congr rfl fun i _ => by rw [add_comm 1 i]

lemma Pi9_succ (M : ℕ) (t : K) : Pi9 (M + 1) t = Pi9 M t * (t - q ^ (9 * (M + 1))) := by
  unfold Pi9; rw [prod_range_succ]

lemma Pi9_shift (M : ℕ) (t : K) : Pi9 (M + 1) (q ^ 9 * t) = q ^ (9 * (M + 1)) * (t - 1) * Pi9 M t := by
  unfold Pi9
  rw [prod_range_succ']
  have : ∀ i ∈ range M, q ^ 9 * t - q ^ (9 * (i + 1 + 1)) = q ^ 9 * (t - q ^ (9 * (i + 1))) := by
    intro i _; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
  ring

lemma Pi9_ne {M e : ℕ} (he : e % 9 ≠ 0) : Pi9 M (q ^ e) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => q_pow_sub_ne (by omega)

/-- numerator of the kernel for `N = M + 1` and `nn = M + d` -/
noncomputable def AG (M d : ℕ) (t : K) : K := t ^ d * Pi9 M t * (t ^ 2 - q ^ (9 * (M + 1)))

lemma ap_refl (M d a0 : ℕ) (htop : a0 + 3 * (M + d) < 9 * (M + 1)) :
    ap (9 * (M + 1) - a0 - 3 * (M + d)) (M + d + 1) =
      (range (M + d + 1)).image (fun l => 9 * (M + 1) - (a0 + 3 * l)) := by
  ext f; simp only [mem_ap, mem_image, mem_range]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(9 * (M + 1) - a0 - f) / 3, by omega, by omega⟩
  · rintro ⟨l, hl, rfl⟩; omega

lemma z_diff {N e f : ℕ} (he : e ≤ 9 * N) (hf : f ≤ 9 * N) :
    q ^ e * (zN N e - zN N f) = (q ^ e - q ^ f) * (q ^ e - q ^ (9 * N - f)) := by
  have h1 : q ^ e * q ^ (9 * N - e) = q ^ (9 * N) := by rw [← pow_add]; congr 1; omega
  have h2 : q ^ f * q ^ (9 * N - f) = q ^ (9 * N) := by rw [← pow_add]; congr 1; omega
  unfold zN; linear_combination h1 - h2

lemma Psi_eq_psiN {N e : ℕ} (h1 : 1 ≤ e) (he : e % 9 ≠ 0) (h : e < 9 * N) :
    Psi e = psiN N e := by
  unfold Psi
  rcases le_total N e with hNe | hNe
  · exact psiN_eq h1 he N e h hNe
  · exact (psiN_eq h1 he e N (by omega) hNe).symm

lemma lag_res (M d a0 : ℕ) (ha : 1 ≤ a0) (h3 : a0 % 3 = 1)
    (htop : a0 + 3 * (M + d) < 9 * (M + 1)) :
    RS (ap a0 (M + d + 1)) (ap (9 * (M + 1) - a0 - 3 * (M + d)) (M + d + 1))
      (fun e => AG M d (q ^ e)) = DD (M + 1) a0 (M + d) := by
  have hinj : Function.Injective (fun k : ℕ => a0 + 3 * k) := fun a b h => by
    simp only at h; omega
  rw [RS, ap_eq_image, ap_refl M d a0 htop, sum_image (fun a _ b _ h => hinj h), DD,
    Icc_zero_eq_range]
  apply sum_congr rfl
  intro k hk
  have hk' : k < M + d + 1 := mem_range.1 hk
  rw [← image_erase hinj, prod_image (fun a _ b _ h => hinj h),
    prod_image (by intro a ha b hb h; simp only [coe_range, Set.mem_Iio] at ha hb h; omega)]
  unfold lw
  rw [Icc_zero_eq_range]
  simp only []
  -- the main identity
  have hC := (mul_prod_erase (range (M + d + 1))
    (fun l => q ^ (a0 + 3 * k) - q ^ (9 * (M + 1) - (a0 + 3 * l))) hk).symm
  rw [hC]
  have hcard : ((range (M + d + 1)).erase k).card = M + d := by
    rw [card_erase_of_mem hk, card_range]; simp
  have hZ : q ^ ((a0 + 3 * k) * (M + d)) *
      ∏ l ∈ (range (M + d + 1)).erase k, (zN (M + 1) (a0 + 3 * k) - zN (M + 1) (a0 + 3 * l)) =
      (∏ l ∈ (range (M + d + 1)).erase k, (q ^ (a0 + 3 * k) - q ^ (a0 + 3 * l))) *
      ∏ l ∈ (range (M + d + 1)).erase k,
        (q ^ (a0 + 3 * k) - q ^ (9 * (M + 1) - (a0 + 3 * l))) := by
    have hpow : q ^ ((a0 + 3 * k) * (M + d)) =
        ∏ _l ∈ (range (M + d + 1)).erase k, q ^ (a0 + 3 * k) := by
      rw [prod_const, hcard, pow_mul]
    rw [← prod_mul_distrib, hpow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro l hl
    have hl' : l < M + d + 1 := mem_range.1 (mem_of_mem_erase hl)
    exact z_diff (by omega) (by omega)
  have hPsi := Phi_Psi (N := M + 1) (e := a0 + 3 * k) (by omega) (by omega) (by omega)
  rw [← Pi9_eq_Ico, Nat.add_sub_cancel] at hPsi
  have hsq : q ^ (a0 + 3 * k) * q ^ (9 * (M + 1) - (a0 + 3 * k)) = q ^ (9 * (M + 1)) := by
    rw [← pow_add]; congr 1; omega
  set e := a0 + 3 * k with he
  set B := ∏ l ∈ (range (M + d + 1)).erase k, (q ^ e - q ^ (a0 + 3 * l)) with hBdef
  set C' := ∏ l ∈ (range (M + d + 1)).erase k, (q ^ e - q ^ (9 * (M + 1) - (a0 + 3 * l)))
    with hCdef
  set Z := ∏ l ∈ (range (M + d + 1)).erase k, (zN (M + 1) e - zN (M + 1) (a0 + 3 * l)) with hZdef
  set r := q ^ (9 * (M + 1) - e) with hr
  have hq := q_pow_ne_zero e
  have hB : B ≠ 0 := prod_ne_zero_iff.2 fun l hl => q_pow_sub_ne (by
    have := (mem_erase.1 hl).1; omega)
  have hC' : C' ≠ 0 := prod_ne_zero_iff.2 fun l hl => q_pow_sub_ne (by
    have := mem_range.1 (mem_of_mem_erase hl); omega)
  have hr0 : q ^ e - r ≠ 0 := q_pow_sub_ne (by omega)
  have hZ0 : Z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hZ; exact mul_ne_zero hB hC' hZ.symm
  have hden : q ^ e * B * ((q ^ e - r) * C') ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq hB) (mul_ne_zero hr0 hC')
  unfold AG
  rw [eq_mul_inv_iff_mul_eq₀ hZ0, div_mul_eq_mul_div, div_eq_iff hden]
  linear_combination (Psi e * (q ^ e) ^ d * Pi9 M (q ^ e) * Z) * hsq +
    (q ^ e * (q ^ e - r)) * (Phi (M + 1) e * hZ - (q ^ e) ^ d * Z * hPsi)

/-! ## Telescoping of the boundary terms -/

lemma ap_shift9 (s len : ℕ) : ap (s + 9) len = (ap s len).image (· + 9) := by
  ext f; simp only [mem_ap, mem_image]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨f - 9, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨g, ⟨h1, h2, h3⟩, rfl⟩; omega

lemma prod_shift9 (S : Finset ℕ) (e : ℕ) :
    ∏ f ∈ S.image (· + 9), (q ^ (e + 9) - q ^ f) = q ^ (9 * S.card) * ∏ f ∈ S, (q ^ e - q ^ f) := by
  rw [prod_image (by intro a _ b _ h; simpa using h)]
  have : ∀ f ∈ S, q ^ (e + 9) - q ^ (f + 9) = q ^ 9 * (q ^ e - q ^ f) := by intro f _; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, pow_mul]

lemma prod_shift9_erase (S : Finset ℕ) {e : ℕ} (he : e ∈ S) :
    ∏ f ∈ (S.image (· + 9)).erase (e + 9), (q ^ (e + 9) - q ^ f) =
      q ^ (9 * (S.card - 1)) * ∏ f ∈ S.erase e, (q ^ e - q ^ f) := by
  have hinj : Function.Injective (fun x : ℕ => x + 9) := fun a b h => by simpa using h
  have : (S.image (· + 9)).erase (e + 9) = (S.erase e).image (· + 9) :=
    (image_erase hinj S e).symm
  rw [this, prod_shift9, card_erase_of_mem he]

lemma tele (s1 s2 len1 len2 : ℕ) (h1 : 1 ≤ s1) (h3 : s1 % 3 = 1) (h2 : s2 % 3 = 2)
    (AH AHs : ℕ → K)
    (hrel : ∀ e ∈ ap s1 len1, q ^ e * AH (e + 9) = AHs e * q ^ (9 * (len1 + len2))) :
    RS (ap (s1 + 9) len1) (ap (s2 + 9) len2) AH + RS (ap s1 len1) (ap s2 len2) AHs = 0 := by
  unfold RS
  have hinj : Function.Injective (fun x : ℕ => x + 9) := fun a b h => by simpa using h
  rw [ap_shift9 s1, ap_shift9 s2, sum_image (fun a _ b _ h => hinj h), ← sum_add_distrib]
  apply sum_eq_zero
  intro e he
  have he' := mem_ap.1 he
  rw [prod_shift9_erase _ he, prod_shift9, Psi_shift (by omega) (by omega), ap_card, ap_card]
  obtain ⟨L, rfl⟩ : ∃ L, len1 = L + 1 := ⟨len1 - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set B := ∏ f ∈ (ap s1 (L + 1)).erase e, (q ^ e - q ^ f)
  set C := ∏ f ∈ ap s2 len2, (q ^ e - q ^ f)
  have hB : B ≠ 0 := prod_sub_ne (fun h => (mem_erase.1 h).1 rfl)
  have hC : C ≠ 0 := prod_sub_ne (fun h => by have := (mem_ap.1 h); omega)
  have hq := q_pow_ne_zero e
  rw [div_add_div _ _ (by simp [hB, hC, q_ne_zero]) (by simp [hB, hC, q_ne_zero]),
    div_eq_zero_iff]
  left
  linear_combination (-(Psi e) * B * C * q ^ e) * hrel e he

end KR9

namespace KR9
open Finset

lemma prod3' {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : ℕ → K) :
    ∏ f ∈ ({a, b, c} : Finset ℕ), g f = g a * (g b * g c) := by
  rw [prod_insert (by simp [hab, hac]), prod_pair hbc]

lemma prod4' {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (g : ℕ → K) :
    ∏ f ∈ ({a, b, c, d} : Finset ℕ), g f = g a * (g b * (g c * g d)) := by
  rw [prod_insert (by simp [hab, hac, had]), prod3' hbc hbd hcd]

lemma RS_lin4 (P1 P2 : Finset ℕ) (c1 c2 c3 c4 : K) (A B C D : ℕ → K) :
    RS P1 P2 (fun e => c1 * A e + c2 * B e + c3 * C e + c4 * D e) =
      c1 * RS P1 P2 A + c2 * RS P1 P2 B + c3 * RS P1 P2 C + c4 * RS P1 P2 D := by
  unfold RS; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring

lemma r1s1a (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * n + 7)) * ((q ^ e - q ^ (6 * n + 10)) * ((q ^ e - q ^ (6 * n + 13)))) := by
  have hs : ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 0 + 1) = ({6 * n + 7, 6 * n + 10, 6 * n + 13} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 6 * n + 7) (b := 6 * n + 10) (c := 6 * n + 13) (by omega) (by omega) (by omega)]

lemma r1s1b (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 0)) (n + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 2)) * ((q ^ e - q ^ (6 * n + 8)) * ((q ^ e - q ^ (6 * n + 11)))) := by
  have hs : ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 0)) (n + 0 + 1) = ({3 * n + 2, 6 * n + 8, 6 * n + 11} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * n + 2) (b := 6 * n + 8) (c := 6 * n + 11) (by omega) (by omega) (by omega)]

lemma r1s2a (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * n + 10)) * (q ^ e - q ^ (6 * n + 13)) := by
  have hs : ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 1 + 1) = ({6 * n + 10, 6 * n + 13} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_pair (show 6 * n + 10 ≠ 6 * n + 13 by omega)]

lemma r1s2b (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 1)) (n + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * n + 8)) * (q ^ e - q ^ (6 * n + 11)) := by
  have hs : ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 1)) (n + 1 + 1) = ({6 * n + 8, 6 * n + 11} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_pair (show 6 * n + 8 ≠ 6 * n + 11 by omega)]

lemma r1s3a (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 7) (n + 1 + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 4)) * (q ^ e - q ^ (6 * n + 13)) := by
  have hs : ap (3 * n + 4) (n + 4) \ ap (3 * n + 7) (n + 1 + 0 + 1) = ({3 * n + 4, 6 * n + 13} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_pair (show 3 * n + 4 ≠ 6 * n + 13 by omega)]

lemma r1s3b (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 0)) (n + 1 + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 2)) * (q ^ e - q ^ (3 * n + 5)) := by
  have hs : ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 0)) (n + 1 + 0 + 1) = ({3 * n + 2, 3 * n + 5} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_pair (show 3 * n + 2 ≠ 3 * n + 5 by omega)]

lemma r1s4a (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 7) (n + 1 + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 4)) := by
  have hs : ap (3 * n + 4) (n + 4) \ ap (3 * n + 7) (n + 1 + 1 + 1) = ({3 * n + 4} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_singleton _ _]

lemma r1s4b (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 1)) (n + 1 + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 2)) := by
  have hs : ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 1)) (n + 1 + 1 + 1) = ({3 * n + 2} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_singleton _ _]

lemma r1s5a (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4 + 9) (n + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 4)) * ((q ^ e - q ^ (3 * n + 7)) * ((q ^ e - q ^ (3 * n + 10)))) := by
  have hs : ap (3 * n + 4) (n + 4) \ ap (3 * n + 4 + 9) (n + 1) = ({3 * n + 4, 3 * n + 7, 3 * n + 10} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * n + 4) (b := 3 * n + 7) (c := 3 * n + 10) (by omega) (by omega) (by omega)]

lemma r1s5b (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (3 * n + 2 + 9) (n + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * n + 2)) * ((q ^ e - q ^ (3 * n + 5)) * ((q ^ e - q ^ (3 * n + 8)))) := by
  have hs : ap (3 * n + 2) (n + 4) \ ap (3 * n + 2 + 9) (n + 1) = ({3 * n + 2, 3 * n + 5, 3 * n + 8} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * n + 2) (b := 3 * n + 5) (c := 3 * n + 8) (by omega) (by omega) (by omega)]

lemma r1s6a (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * n + 7)) * ((q ^ e - q ^ (6 * n + 10)) * ((q ^ e - q ^ (6 * n + 13)))) := by
  have hs : ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 1) = ({6 * n + 7, 6 * n + 10, 6 * n + 13} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 6 * n + 7) (b := 6 * n + 10) (c := 6 * n + 13) (by omega) (by omega) (by omega)]

lemma r1s6b (n e : ℕ) :
    ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (3 * n + 2) (n + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * n + 5)) * ((q ^ e - q ^ (6 * n + 8)) * ((q ^ e - q ^ (6 * n + 11)))) := by
  have hs : ap (3 * n + 2) (n + 4) \ ap (3 * n + 2) (n + 1) = ({6 * n + 5, 6 * n + 8, 6 * n + 11} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 6 * n + 5) (b := 6 * n + 8) (c := 6 * n + 11) (by omega) (by omega) (by omega)]

noncomputable def r1AH (n e : ℕ) : K := q ^ (9 * n + 9) * (q ^ e - q ^ (9 * n + 9)) * Pi9 n (q ^ e)
noncomputable def r1AHs (n e : ℕ) : K := q ^ e * (q ^ e - 1) * Pi9 n (q ^ e)

noncomputable def r1F1 (n e : ℕ) : K := AG n 0 (q ^ e) *
  (∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 0 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 0)) (n + 0 + 1), (q ^ e - q ^ f)

noncomputable def r1F2 (n e : ℕ) : K := AG n 1 (q ^ e) *
  (∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 1 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 1)) (n + 1 + 1), (q ^ e - q ^ f)

noncomputable def r1F3 (n e : ℕ) : K := AG (n + 1) 0 (q ^ e) *
  (∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 7) (n + 1 + 0 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 0)) (n + 1 + 0 + 1), (q ^ e - q ^ f)

noncomputable def r1F4 (n e : ℕ) : K := AG (n + 1) 1 (q ^ e) *
  (∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 7) (n + 1 + 1 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 1)) (n + 1 + 1 + 1), (q ^ e - q ^ f)

noncomputable def r1F5 (n e : ℕ) : K := r1AH n e *
  (∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4 + 9) (n + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (3 * n + 2 + 9) (n + 1), (q ^ e - q ^ f)

noncomputable def r1F6 (n e : ℕ) : K := r1AHs n e *
  (∏ f ∈ ap (3 * n + 4) (n + 4) \ ap (3 * n + 4) (n + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * n + 2) (n + 4) \ ap (3 * n + 2) (n + 1), (q ^ e - q ^ f)

noncomputable def r1c1 (n : ℕ) : K := 1

noncomputable def r1c2 (n : ℕ) : K := -((1 - q ^ (3 * n + 3)) * (1 - q ^ (3 * n + 2)))

noncomputable def r1c3 (n : ℕ) : K := -(q ^ (3 * n + 3) * (1 + q ^ (3 * n + 3)) * (1 - q ^ (3 * n + 3)))

noncomputable def r1c4 (n : ℕ) : K := -(q ^ (6 * n + 8) * (1 - q ^ (3 * n + 3)) * (1 - q ^ (3 * n + 6)) * (1 - q ^ (3 * n + 5)))

lemma r1_hrel (n e : ℕ) : q ^ e * r1AH n (e + 9) = r1AHs n e * q ^ (9 * ((n + 1) + (n + 1))) := by
  unfold r1AH r1AHs
  have h := Pi9_shift n (q ^ e)
  rw [Pi9_succ] at h
  rw [show q ^ (e + 9) = q ^ 9 * q ^ e by ring]
  linear_combination (q ^ e * q ^ (9 * n + 9)) * h

lemma r1_pt (n e : ℕ) :
    r1c1 n * r1F1 n e + r1c2 n * r1F2 n e + r1c3 n * r1F3 n e + r1c4 n * r1F4 n e = r1F5 n e + r1F6 n e := by
  unfold r1F1 r1F2 r1F3 r1F4 r1F5 r1F6
  simp only [r1s1a, r1s1b, r1s2a, r1s2b, r1s3a, r1s3b, r1s4a, r1s4b, r1s5a, r1s5b, r1s6a, r1s6b]
  unfold AG r1AH r1AHs r1c1 r1c2 r1c3 r1c4
  simp only [Pi9_succ]
  ring

lemma r1_DD (n : ℕ) :
    r1c1 n * DD (n + 1) (3 * n + 4) (n + 0) + r1c2 n * DD (n + 1) (3 * n + 4) (n + 1) + r1c3 n * DD (n + 1 + 1) (3 * n + 7) (n + 1 + 0) + r1c4 n * DD (n + 1 + 1) (3 * n + 7) (n + 1 + 1) = 0 := by
  have hd : ∀ e ∈ ap (3 * n + 4) (n + 4), e ∉ ap (3 * n + 2) (n + 4) := by
    intro e he he'; rw [mem_ap] at he he'; omega
  have e1 : RS (ap (3 * n + 4) (n + 4)) (ap (3 * n + 2) (n + 4)) (r1F1 n) = DD (n + 1) (3 * n + 4) (n + 0) :=
    (piece_sum (P1 := ap (3 * n + 4) (n + 0 + 1)) (P2 := ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 0)) (n + 0 + 1))
      (A := fun e => AG n 0 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (n) 0 (3 * n + 4) (by omega) (by omega) (by omega))
  have e2 : RS (ap (3 * n + 4) (n + 4)) (ap (3 * n + 2) (n + 4)) (r1F2 n) = DD (n + 1) (3 * n + 4) (n + 1) :=
    (piece_sum (P1 := ap (3 * n + 4) (n + 1 + 1)) (P2 := ap (9 * (n + 1) - (3 * n + 4) - 3 * (n + 1)) (n + 1 + 1))
      (A := fun e => AG n 1 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (n) 1 (3 * n + 4) (by omega) (by omega) (by omega))
  have e3 : RS (ap (3 * n + 4) (n + 4)) (ap (3 * n + 2) (n + 4)) (r1F3 n) = DD (n + 1 + 1) (3 * n + 7) (n + 1 + 0) :=
    (piece_sum (P1 := ap (3 * n + 7) (n + 1 + 0 + 1)) (P2 := ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 0)) (n + 1 + 0 + 1))
      (A := fun e => AG (n + 1) 0 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (n + 1) 0 (3 * n + 7) (by omega) (by omega) (by omega))
  have e4 : RS (ap (3 * n + 4) (n + 4)) (ap (3 * n + 2) (n + 4)) (r1F4 n) = DD (n + 1 + 1) (3 * n + 7) (n + 1 + 1) :=
    (piece_sum (P1 := ap (3 * n + 7) (n + 1 + 1 + 1)) (P2 := ap (9 * (n + 1 + 1) - (3 * n + 7) - 3 * (n + 1 + 1)) (n + 1 + 1 + 1))
      (A := fun e => AG (n + 1) 1 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (n + 1) 1 (3 * n + 7) (by omega) (by omega) (by omega))
  have e5 : RS (ap (3 * n + 4) (n + 4)) (ap (3 * n + 2) (n + 4)) (r1F5 n) = RS (ap (3 * n + 4 + 9) (n + 1)) (ap (3 * n + 2 + 9) (n + 1)) (r1AH n) :=
    piece_sum (A := r1AH n) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)
  have e6 : RS (ap (3 * n + 4) (n + 4)) (ap (3 * n + 2) (n + 4)) (r1F6 n) = RS (ap (3 * n + 4) (n + 1)) (ap (3 * n + 2) (n + 1)) (r1AHs n) :=
    piece_sum (A := r1AHs n) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)
  have e7 := tele (3 * n + 4) (3 * n + 2) (n + 1) (n + 1) (by omega) (by omega) (by omega) (r1AH n) (r1AHs n)
    (fun e _ => r1_hrel n e)
  have key := RS_congr (P1 := ap (3 * n + 4) (n + 4)) (P2 := ap (3 * n + 2) (n + 4)) (fun e _ => r1_pt n e)
  rw [RS_lin4, RS_add, e1, e2, e3, e4, e5, e6, e7] at key
  exact key

end KR9

namespace KR9
open Finset

lemma r2s1a (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 4) (m + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * m + 10)) * ((q ^ e - q ^ (6 * m + 13)) * ((q ^ e - q ^ (6 * m + 16)))) := by
  have hs : ap (3 * m + 4) (m + 5) \ ap (3 * m + 4) (m + 1 + 1) = ({6 * m + 10, 6 * m + 13, 6 * m + 16} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 6 * m + 10) (b := 6 * m + 13) (c := 6 * m + 16) (by omega) (by omega) (by omega)]

lemma r2s1b (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1) - (3 * m + 4) - 3 * (m + 1)) (m + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * m + 8)) * ((q ^ e - q ^ (6 * m + 11)) * ((q ^ e - q ^ (6 * m + 14)) * ((q ^ e - q ^ (6 * m + 17))))) := by
  have hs : ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1) - (3 * m + 4) - 3 * (m + 1)) (m + 1 + 1) = ({6 * m + 8, 6 * m + 11, 6 * m + 14, 6 * m + 17} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod4' (a := 6 * m + 8) (b := 6 * m + 11) (c := 6 * m + 14) (d := 6 * m + 17) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

lemma r2s2a (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 7) (m + 1 + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 4)) * ((q ^ e - q ^ (6 * m + 13)) * ((q ^ e - q ^ (6 * m + 16)))) := by
  have hs : ap (3 * m + 4) (m + 5) \ ap (3 * m + 7) (m + 1 + 0 + 1) = ({3 * m + 4, 6 * m + 13, 6 * m + 16} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * m + 4) (b := 6 * m + 13) (c := 6 * m + 16) (by omega) (by omega) (by omega)]

lemma r2s2b (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 0)) (m + 1 + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 2)) * ((q ^ e - q ^ (3 * m + 5)) * ((q ^ e - q ^ (6 * m + 14)) * ((q ^ e - q ^ (6 * m + 17))))) := by
  have hs : ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 0)) (m + 1 + 0 + 1) = ({3 * m + 2, 3 * m + 5, 6 * m + 14, 6 * m + 17} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod4' (a := 3 * m + 2) (b := 3 * m + 5) (c := 6 * m + 14) (d := 6 * m + 17) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

lemma r2s3a (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 7) (m + 1 + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 4)) * (q ^ e - q ^ (6 * m + 16)) := by
  have hs : ap (3 * m + 4) (m + 5) \ ap (3 * m + 7) (m + 1 + 1 + 1) = ({3 * m + 4, 6 * m + 16} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_pair (show 3 * m + 4 ≠ 6 * m + 16 by omega)]

lemma r2s3b (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 1)) (m + 1 + 1 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 2)) * ((q ^ e - q ^ (6 * m + 14)) * ((q ^ e - q ^ (6 * m + 17)))) := by
  have hs : ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 1)) (m + 1 + 1 + 1) = ({3 * m + 2, 6 * m + 14, 6 * m + 17} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * m + 2) (b := 6 * m + 14) (c := 6 * m + 17) (by omega) (by omega) (by omega)]

lemma r2s4a (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 10) (m + 1 + 1 + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 4)) * (q ^ e - q ^ (3 * m + 7)) := by
  have hs : ap (3 * m + 4) (m + 5) \ ap (3 * m + 10) (m + 1 + 1 + 0 + 1) = ({3 * m + 4, 3 * m + 7} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod_pair (show 3 * m + 4 ≠ 3 * m + 7 by omega)]

lemma r2s4b (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1 + 1) - (3 * m + 10) - 3 * (m + 1 + 1 + 0)) (m + 1 + 1 + 0 + 1), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 2)) * ((q ^ e - q ^ (3 * m + 5)) * ((q ^ e - q ^ (3 * m + 8)))) := by
  have hs : ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1 + 1) - (3 * m + 10) - 3 * (m + 1 + 1 + 0)) (m + 1 + 1 + 0 + 1) = ({3 * m + 2, 3 * m + 5, 3 * m + 8} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * m + 2) (b := 3 * m + 5) (c := 3 * m + 8) (by omega) (by omega) (by omega)]

lemma r2s5a (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 4 + 9) (m + 2), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 4)) * ((q ^ e - q ^ (3 * m + 7)) * ((q ^ e - q ^ (3 * m + 10)))) := by
  have hs : ap (3 * m + 4) (m + 5) \ ap (3 * m + 4 + 9) (m + 2) = ({3 * m + 4, 3 * m + 7, 3 * m + 10} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * m + 4) (b := 3 * m + 7) (c := 3 * m + 10) (by omega) (by omega) (by omega)]

lemma r2s5b (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (3 * m + 2 + 9) (m + 3), (q ^ e - q ^ f) =
      (q ^ e - q ^ (3 * m + 2)) * ((q ^ e - q ^ (3 * m + 5)) * ((q ^ e - q ^ (3 * m + 8)))) := by
  have hs : ap (3 * m + 2) (m + 6) \ ap (3 * m + 2 + 9) (m + 3) = ({3 * m + 2, 3 * m + 5, 3 * m + 8} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 3 * m + 2) (b := 3 * m + 5) (c := 3 * m + 8) (by omega) (by omega) (by omega)]

lemma r2s6a (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 4) (m + 2), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * m + 10)) * ((q ^ e - q ^ (6 * m + 13)) * ((q ^ e - q ^ (6 * m + 16)))) := by
  have hs : ap (3 * m + 4) (m + 5) \ ap (3 * m + 4) (m + 2) = ({6 * m + 10, 6 * m + 13, 6 * m + 16} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 6 * m + 10) (b := 6 * m + 13) (c := 6 * m + 16) (by omega) (by omega) (by omega)]

lemma r2s6b (m e : ℕ) :
    ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (3 * m + 2) (m + 3), (q ^ e - q ^ f) =
      (q ^ e - q ^ (6 * m + 11)) * ((q ^ e - q ^ (6 * m + 14)) * ((q ^ e - q ^ (6 * m + 17)))) := by
  have hs : ap (3 * m + 2) (m + 6) \ ap (3 * m + 2) (m + 3) = ({6 * m + 11, 6 * m + 14, 6 * m + 17} : Finset ℕ) := by
    ext f; simp only [mem_sdiff, mem_ap, mem_insert, mem_singleton]; omega
  rw [hs, prod3' (a := 6 * m + 11) (b := 6 * m + 14) (c := 6 * m + 17) (by omega) (by omega) (by omega)]

noncomputable def r2X (m : ℕ) : K := q ^ (3 * m + 3)
noncomputable def r2Pp (m : ℕ) (t : K) : K := -(q ^ 8 * r2X m ^ 4 * (1 + q ^ 2)) * t ^ 2 +
  q ^ 18 * r2X m ^ 5 * (1 + r2X m) * (1 + q * r2X m) * t - q ^ 27 * r2X m ^ 8 * (1 + q ^ 2)
noncomputable def r2Om (m : ℕ) (t : K) : K := -(q ^ (3 * m + 2) * (1 + q ^ 2)) * t ^ 2 +
  r2X m ^ 2 * (1 + r2X m) * (1 + q * r2X m) * t - r2X m ^ 5 * (1 + q ^ 2)
noncomputable def r2AH (m e : ℕ) : K := r2Pp m (q ^ e) * Pi9 (m + 1) (q ^ e)
noncomputable def r2AHs (m e : ℕ) : K := q ^ e * r2Om m (q ^ e) * (q ^ e - 1) * Pi9 m (q ^ e)

noncomputable def r2F1 (m e : ℕ) : K := AG m 1 (q ^ e) *
  (∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 4) (m + 1 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1) - (3 * m + 4) - 3 * (m + 1)) (m + 1 + 1), (q ^ e - q ^ f)

noncomputable def r2F2 (m e : ℕ) : K := AG (m + 1) 0 (q ^ e) *
  (∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 7) (m + 1 + 0 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 0)) (m + 1 + 0 + 1), (q ^ e - q ^ f)

noncomputable def r2F3 (m e : ℕ) : K := AG (m + 1) 1 (q ^ e) *
  (∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 7) (m + 1 + 1 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 1)) (m + 1 + 1 + 1), (q ^ e - q ^ f)

noncomputable def r2F4 (m e : ℕ) : K := AG (m + 1 + 1) 0 (q ^ e) *
  (∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 10) (m + 1 + 1 + 0 + 1), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (9 * (m + 1 + 1 + 1) - (3 * m + 10) - 3 * (m + 1 + 1 + 0)) (m + 1 + 1 + 0 + 1), (q ^ e - q ^ f)

noncomputable def r2F5 (m e : ℕ) : K := r2AH m e *
  (∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 4 + 9) (m + 2), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (3 * m + 2 + 9) (m + 3), (q ^ e - q ^ f)

noncomputable def r2F6 (m e : ℕ) : K := r2AHs m e *
  (∏ f ∈ ap (3 * m + 4) (m + 5) \ ap (3 * m + 4) (m + 2), (q ^ e - q ^ f)) *
  ∏ f ∈ ap (3 * m + 2) (m + 6) \ ap (3 * m + 2) (m + 3), (q ^ e - q ^ f)

noncomputable def r2c1 (m : ℕ) : K := 1 - q ^ (3 * m + 2)

noncomputable def r2c2 (m : ℕ) : K := -(1 + q ^ (3 * m + 4))

noncomputable def r2c3 (m : ℕ) : K := -(q ^ (3 * m + 5) * (1 + q ^ (3 * m + 4)) * (1 - q ^ (3 * m + 6)) * (1 - q ^ (3 * m + 5)))

noncomputable def r2c4 (m : ℕ) : K := q ^ (9 * m + 16) * (1 - q ^ (3 * m + 6))

lemma r2_hrel (m e : ℕ) : q ^ e * r2AH m (e + 9) = r2AHs m e * q ^ (9 * ((m + 2) + (m + 3))) := by
  unfold r2AH r2AHs
  rw [show q ^ (e + 9) = q ^ 9 * q ^ e by ring, Pi9_shift]
  unfold r2Pp r2Om r2X
  ring

lemma r2_pt (m e : ℕ) :
    r2c1 m * r2F1 m e + r2c2 m * r2F2 m e + r2c3 m * r2F3 m e + r2c4 m * r2F4 m e = r2F5 m e + r2F6 m e := by
  unfold r2F1 r2F2 r2F3 r2F4 r2F5 r2F6
  simp only [r2s1a, r2s1b, r2s2a, r2s2b, r2s3a, r2s3b, r2s4a, r2s4b, r2s5a, r2s5b, r2s6a, r2s6b]
  unfold AG r2AH r2AHs r2c1 r2c2 r2c3 r2c4 r2Pp r2Om r2X
  simp only [Pi9_succ]
  ring

lemma r2_DD (m : ℕ) :
    r2c1 m * DD (m + 1) (3 * m + 4) (m + 1) + r2c2 m * DD (m + 1 + 1) (3 * m + 7) (m + 1 + 0) + r2c3 m * DD (m + 1 + 1) (3 * m + 7) (m + 1 + 1) + r2c4 m * DD (m + 1 + 1 + 1) (3 * m + 10) (m + 1 + 1 + 0) = 0 := by
  have hd : ∀ e ∈ ap (3 * m + 4) (m + 5), e ∉ ap (3 * m + 2) (m + 6) := by
    intro e he he'; rw [mem_ap] at he he'; omega
  have e1 : RS (ap (3 * m + 4) (m + 5)) (ap (3 * m + 2) (m + 6)) (r2F1 m) = DD (m + 1) (3 * m + 4) (m + 1) :=
    (piece_sum (P1 := ap (3 * m + 4) (m + 1 + 1)) (P2 := ap (9 * (m + 1) - (3 * m + 4) - 3 * (m + 1)) (m + 1 + 1))
      (A := fun e => AG m 1 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (m) 1 (3 * m + 4) (by omega) (by omega) (by omega))
  have e2 : RS (ap (3 * m + 4) (m + 5)) (ap (3 * m + 2) (m + 6)) (r2F2 m) = DD (m + 1 + 1) (3 * m + 7) (m + 1 + 0) :=
    (piece_sum (P1 := ap (3 * m + 7) (m + 1 + 0 + 1)) (P2 := ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 0)) (m + 1 + 0 + 1))
      (A := fun e => AG (m + 1) 0 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (m + 1) 0 (3 * m + 7) (by omega) (by omega) (by omega))
  have e3 : RS (ap (3 * m + 4) (m + 5)) (ap (3 * m + 2) (m + 6)) (r2F3 m) = DD (m + 1 + 1) (3 * m + 7) (m + 1 + 1) :=
    (piece_sum (P1 := ap (3 * m + 7) (m + 1 + 1 + 1)) (P2 := ap (9 * (m + 1 + 1) - (3 * m + 7) - 3 * (m + 1 + 1)) (m + 1 + 1 + 1))
      (A := fun e => AG (m + 1) 1 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (m + 1) 1 (3 * m + 7) (by omega) (by omega) (by omega))
  have e4 : RS (ap (3 * m + 4) (m + 5)) (ap (3 * m + 2) (m + 6)) (r2F4 m) = DD (m + 1 + 1 + 1) (3 * m + 10) (m + 1 + 1 + 0) :=
    (piece_sum (P1 := ap (3 * m + 10) (m + 1 + 1 + 0 + 1)) (P2 := ap (9 * (m + 1 + 1 + 1) - (3 * m + 10) - 3 * (m + 1 + 1 + 0)) (m + 1 + 1 + 0 + 1))
      (A := fun e => AG (m + 1 + 1) 0 (q ^ e)) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)).trans
      (lag_res (m + 1 + 1) 0 (3 * m + 10) (by omega) (by omega) (by omega))
  have e5 : RS (ap (3 * m + 4) (m + 5)) (ap (3 * m + 2) (m + 6)) (r2F5 m) = RS (ap (3 * m + 4 + 9) (m + 2)) (ap (3 * m + 2 + 9) (m + 3)) (r2AH m) :=
    piece_sum (A := r2AH m) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)
  have e6 : RS (ap (3 * m + 4) (m + 5)) (ap (3 * m + 2) (m + 6)) (r2F6 m) = RS (ap (3 * m + 4) (m + 2)) (ap (3 * m + 2) (m + 3)) (r2AHs m) :=
    piece_sum (A := r2AHs m) (by intro f hf; rw [mem_ap] at hf ⊢; omega)
      (by intro f hf; rw [mem_ap] at hf ⊢; omega) hd (fun e _ => rfl)
  have e7 := tele (3 * m + 4) (3 * m + 2) (m + 2) (m + 3) (by omega) (by omega) (by omega) (r2AH m) (r2AHs m)
    (fun e _ => r2_hrel m e)
  have key := RS_congr (P1 := ap (3 * m + 4) (m + 5)) (P2 := ap (3 * m + 2) (m + 6)) (fun e _ => r2_pt m e)
  rw [RS_lin4, RS_add, e1, e2, e3, e4, e5, e6, e7] at key
  exact key

end KR9

namespace KR9
open Finset

/-! ## The product-side sequences `A, B, C` (Xia's `A_n, B_n, C_n`) -/

noncomputable def DC (n : ℕ) : K := DD (n + 1) (3 * n + 4) n
noncomputable def DA (n : ℕ) : K := DD n (3 * n + 1) n

lemma r1_DD' (n : ℕ) : r1c1 n * DC n + r1c2 n * DA (n + 1) + r1c3 n * DC (n + 1) +
    r1c4 n * DA (n + 1 + 1) = 0 :=
  r1_DD n

lemma r2_DD' (m : ℕ) : r2c1 m * DA (m + 1) + r2c2 m * DC (m + 1) + r2c3 m * DA (m + 1 + 1) +
    r2c4 m * DC (m + 1 + 1) = 0 :=
  r2_DD m

noncomputable def E9 : K := P 9 9 * (P 3 3)⁻¹
noncomputable def Q3 (n : ℕ) : K := ∏ i ∈ range n, (1 - q ^ (3 * (i + 1)))

lemma Q3_succ (n : ℕ) : Q3 (n + 1) = Q3 n * (1 - q ^ (3 * (n + 1))) := by
  unfold Q3; rw [prod_range_succ]

noncomputable def Cs (n : ℕ) : K := E9 * Q3 n * DC n
noncomputable def As1 (n : ℕ) : K := E9 * Q3 n * (1 - q ^ (3 * n - 1)) * DA n
noncomputable def Bs (n : ℕ) : K := Cs n + q ^ (3 * n + 2) * As1 (n + 1)
noncomputable def As : ℕ → K
  | 0 => (1 + q) * Bs 0 - q ^ 7 * Cs 1
  | n + 1 => As1 (n + 1)

lemma relB (n : ℕ) : Bs n = Cs n + q ^ (3 * n + 2) * As (n + 1) := by
  simp only [As]; rfl

lemma relA (n : ℕ) : As n = (1 + q ^ (3 * n + 1)) * Bs n - q ^ (9 * n + 7) * Cs (n + 1) := by
  cases n with
  | zero => simp [As]
  | succ m =>
    have h := r2_DD' m
    unfold r2c1 r2c2 r2c3 r2c4 at h
    simp only [As]
    unfold Bs Cs As1
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega, show 3 * (m + 1 + 1) - 1 = 3 * m + 5 by omega,
      Q3_succ (m + 1)]
    linear_combination (E9 * Q3 (m + 1)) * h

lemma relC (n : ℕ) :
    Cs n = As (n + 1) + q ^ (3 * n + 3) * Bs (n + 1) + q ^ (6 * n + 6) * Cs (n + 1) := by
  have h := r1_DD' n
  unfold r1c1 r1c2 r1c3 r1c4 at h
  simp only [As]
  unfold Bs Cs As1
  rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega, show 3 * (n + 1 + 1) - 1 = 3 * n + 5 by omega,
    Q3_succ (n + 1), Q3_succ n]
  linear_combination (E9 * Q3 n) * h

/-! ## Estimates -/

lemma small_one_mul {L : ℤ} {x y : K} (hx : Small L (x - 1)) (hy : Small L (y - 1))
    (hy0 : Small 0 y) : Small L (x * y - 1) := by
  have : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [this]; exact small_add (small_mul_right hx hy0) hy

lemma small_one_sub_q_pow (k : ℕ) : Small 0 (1 - q ^ k) :=
  small_sub small_one (small_mono (by omega) (small_q_pow k))

lemma small_E9 : Small 0 E9 :=
  small_mul_left (P_ps 9 9) (small_inv (L := 3) (by norm_num)
    (P_small (b := 3) (s := 3) (by norm_num) (by norm_num))).1

lemma small_Q3 (n : ℕ) : Small 0 (Q3 n) := by
  have := small_prod (range n) (fun i => 1 - q ^ (3 * (i + 1))) (fun i _ => small_one_sub_q_pow _)
  simpa [Q3] using this

lemma Q3_ne_zero (n : ℕ) : Q3 n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => one_sub_q_pow_ne (by omega)

lemma ratio (n : ℕ) : E9 * Q3 n * (Q9 n)⁻¹ = P (9 + 9 * n) 9 * (P (3 + 3 * n) 3)⁻¹ := by
  have h9 := P_tail (b := 9) (s := 9) (by norm_num) (by norm_num) n
  have h3 := P_tail (b := 3) (s := 3) (by norm_num) (by norm_num) n
  have e9 : ∏ j ∈ range n, (1 - q ^ (9 + 9 * j)) = Q9 n :=
    prod_congr rfl fun j _ => by rw [show 9 + 9 * j = 9 * (j + 1) by ring]
  have e3 : ∏ j ∈ range n, (1 - q ^ (3 + 3 * j)) = Q3 n :=
    prod_congr rfl fun j _ => by rw [show 3 + 3 * j = 3 * (j + 1) by ring]
  rw [e9] at h9; rw [e3] at h3
  unfold E9
  rw [h9, h3]
  have hQ9 := Q9_ne_zero n
  have hQ3 := Q3_ne_zero n
  have hP3 := P_ne_zero (b := 3 + 3 * n) (s := 3) (by omega) (by norm_num)
  field_simp

lemma ratio_small (n : ℕ) : Small ((3 * n + 3 : ℕ) : ℤ) (E9 * Q3 n * (Q9 n)⁻¹ - 1) := by
  rw [ratio]
  have h9 := P_small (b := 9 + 9 * n) (s := 9) (by omega) (by norm_num)
  have h3 := small_inv (L := ((3 + 3 * n : ℕ) : ℤ)) (by omega)
    (P_small (b := 3 + 3 * n) (s := 3) (by omega) (by norm_num))
  exact small_one_mul (small_mono (by omega) h9) (small_mono (by omega) h3.2) h3.1

lemma zN_inj {N a0 nn : ℕ} (h3 : a0 % 3 = 1) (htop : a0 + 3 * nn ≤ 9 * N) :
    Inj (fun k => zN N (a0 + 3 * k)) nn := by
  intro k hk l hl hkl h0
  simp only at h0
  have := z_diff (N := N) (e := a0 + 3 * k) (f := a0 + 3 * l) (by omega) (by omega)
  rw [h0, mul_zero] at this
  exact mul_ne_zero (q_pow_sub_ne (by omega)) (q_pow_sub_ne (by omega)) this.symm

lemma DC_est (n : ℕ) :
    Small 0 (DC n) ∧ Small ((3 * n + 4 : ℕ) : ℤ) (DC n - (Q9 n)⁻¹) :=
  est_inf (a := fun k => 3 * n + 4 + 3 * k) (b := fun k => 9 * (n + 1) - (3 * n + 4 + 3 * k))
    (n := n) (c := 9 * (n + 1)) (L := 3 * n + 4) (zN_inj (by omega) (by omega))
    (fun k hk => by omega) (fun k hk => by omega) (by omega)

lemma DA_est (m : ℕ) :
    Small 0 (DA (m + 1)) ∧ Small ((3 * m + 2 : ℕ) : ℤ) (DA (m + 1) - (Q9 (m + 1))⁻¹) :=
  est_inf (a := fun k => 3 * (m + 1) + 1 + 3 * k)
    (b := fun k => 9 * (m + 1) - (3 * (m + 1) + 1 + 3 * k))
    (n := m + 1) (c := 9 * (m + 1)) (L := 3 * m + 2) (zN_inj (by omega) (by omega))
    (fun k hk => by omega) (fun k hk => by omega) (by omega)

lemma Cs_est (n : ℕ) : Small ((3 * n + 3 : ℕ) : ℤ) (Cs n - 1) := by
  have h : Cs n - 1 = (E9 * Q3 n) * (DC n - (Q9 n)⁻¹) + (E9 * Q3 n * (Q9 n)⁻¹ - 1) := by
    unfold Cs; ring
  rw [h]
  exact small_add (small_mul_left (small_mul_left small_E9 (small_Q3 n))
    (small_mono (by omega) (DC_est n).2)) (ratio_small n)

lemma As1_est (m : ℕ) : Small ((3 * m + 2 : ℕ) : ℤ) (As1 (m + 1) - 1) := by
  have h : As1 (m + 1) = (1 - q ^ (3 * m + 2)) * (E9 * Q3 (m + 1) * DA (m + 1)) := by
    unfold As1; rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring
  have h2 : E9 * Q3 (m + 1) * DA (m + 1) - 1 = (E9 * Q3 (m + 1)) * (DA (m + 1) - (Q9 (m + 1))⁻¹) +
      (E9 * Q3 (m + 1) * (Q9 (m + 1))⁻¹ - 1) := by ring
  have hy : Small ((3 * m + 2 : ℕ) : ℤ) (E9 * Q3 (m + 1) * DA (m + 1) - 1) := by
    rw [h2]
    exact small_add (small_mul_left (small_mul_left small_E9 (small_Q3 _)) (DA_est m).2)
      (small_mono (by omega) (ratio_small (m + 1)))
  have hy0 : Small 0 (E9 * Q3 (m + 1) * DA (m + 1)) :=
    small_mul_left (small_mul_left small_E9 (small_Q3 _)) (DA_est m).1
  have hx : Small ((3 * m + 2 : ℕ) : ℤ) ((1 - q ^ (3 * m + 2)) - 1) := by
    rw [show (1 : K) - q ^ (3 * m + 2) - 1 = -q ^ (3 * m + 2) by ring]
    exact small_neg (small_q_pow _)
  rw [h]; exact small_one_mul hx hy hy0

lemma As1_small (m : ℕ) : Small 0 (As1 (m + 1)) := by
  have := small_add (small_mono (by omega) (As1_est m)) small_one
  simpa using this

lemma Bs_est (n : ℕ) : Small ((3 * n + 2 : ℕ) : ℤ) (Bs n - 1) := by
  have h : Bs n - 1 = (Cs n - 1) + q ^ (3 * n + 2) * As1 (n + 1) := by unfold Bs; ring
  rw [h]
  have := small_mul (small_q_pow (3 * n + 2)) (As1_small n)
  rw [add_zero] at this
  exact small_add (small_mono (by omega) (Cs_est n)) this

end KR9

open scoped PowerSeries.WithPiTopology

namespace KR9
open Finset PowerSeries Filter

/-! ## Product side: `A_0 = 1/(q,q^3,q^6,q^8;q^9)_∞ = ∑ a(n) q^n` -/

lemma hasProd_pinf {d : ℕ → ℕ} (hd : Adm d) :
    HasProd (fun j => (1 - X ^ d j : ℚ⟦X⟧)) (pinf d) := by
  unfold HasProd
  rw [SummationFilter.unconditional_filter, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro m
  refine Tendsto.congr' ?_ tendsto_const_nhds
  rw [EventuallyEq, eventually_atTop]
  refine ⟨range (m + 1), fun s hs => ?_⟩
  have h2 : EqUpTo m (∏ j ∈ s \ range (m + 1), (1 - X ^ d j)) 1 :=
    eqUpTo_prod_one_sub _ _ (fun j hj => by
      have := (mem_sdiff.1 hj).2; rw [mem_range] at this; have := hd.ge j; omega)
  have h1 : EqUpTo m (∏ j ∈ s, (1 - X ^ d j)) (fprod d (m + 1)) := by
    rw [← prod_sdiff hs]
    have := EqUpTo.mul h2 (EqUpTo.refl m (∏ j ∈ range (m + 1), (1 - X ^ d j)))
    rw [one_mul] at this
    exact this
  exact ((pinf_eqUpTo hd (m := m) (J := m + 1) le_rfl).trans h1.symm) m le_rfl

lemma hasProd_class (r : ℕ) (hr : 1 ≤ r) (hr9 : r < 9) :
    HasProd (fun i : ℕ => if (i + 1) % 9 = r then (1 - X ^ (i + 1) : ℚ⟦X⟧) else 1)
      (pinf (fun j => r + 9 * j)) := by
  have hg : Function.Injective (fun j : ℕ => r - 1 + 9 * j) := fun a b h => by
    simp only at h; omega
  rw [← hg.hasProd_iff]
  · convert hasProd_pinf (adm_ap (b := r) (s := 9) hr (by norm_num)) using 1
    funext j
    simp only [Function.comp_apply]
    rw [if_pos (by omega), show r - 1 + 9 * j + 1 = r + 9 * j by omega]
  · intro x hx
    rw [if_neg]
    intro h
    exact hx ⟨x / 9, by simp only; omega⟩

lemma geom_X (k : ℕ) : (∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((k + 1) * j)) * (1 - X ^ (k + 1)) = 1 := by
  simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

lemma gen_a :
    (PowerSeries.mk fun n => (OMA.S_oeis_a272397.a n : ℚ)) *
      (pinf (fun j => 1 + 9 * j) * pinf (fun j => 3 + 9 * j) * pinf (fun j => 6 + 9 * j) *
        pinf (fun j => 8 + 9 * j)) = 1 := by
  have hA := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ
    (fun i => i % 9 = 1 ∨ i % 9 = 3 ∨ i % 9 = 6 ∨ i % 9 = 8)
  have h1 := hasProd_class 1 (by norm_num) (by norm_num)
  have h3 := hasProd_class 3 (by norm_num) (by norm_num)
  have h6 := hasProd_class 6 (by norm_num) (by norm_num)
  have h8 := hasProd_class 8 (by norm_num) (by norm_num)
  have hT := hA.mul (((h1.mul h3).mul h6).mul h8)
  have hone : (fun i : ℕ => (if (i + 1) % 9 = 1 ∨ (i + 1) % 9 = 3 ∨ (i + 1) % 9 = 6 ∨
      (i + 1) % 9 = 8 then ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * j) else 1) *
      ((if (i + 1) % 9 = 1 then (1 - X ^ (i + 1) : ℚ⟦X⟧) else 1) *
        (if (i + 1) % 9 = 3 then (1 - X ^ (i + 1) : ℚ⟦X⟧) else 1) *
        (if (i + 1) % 9 = 6 then (1 - X ^ (i + 1) : ℚ⟦X⟧) else 1) *
        (if (i + 1) % 9 = 8 then (1 - X ^ (i + 1) : ℚ⟦X⟧) else 1))) = fun _ => 1 := by
    funext i
    split_ifs <;> first
      | omega
      | (simp only [one_mul, mul_one]; exact geom_X i)
      | simp
  rw [hone] at hT
  exact hT.unique hasProd_one

lemma P_gen_a : (P 1 9 * P 3 9 * P 6 9 * P 8 9)⁻¹ =
    ofPS (PowerSeries.mk fun n => (OMA.S_oeis_a272397.a n : ℚ)) := by
  have h := congrArg ofPS gen_a
  rw [map_mul, map_one, map_mul, map_mul, map_mul] at h
  unfold P
  exact (eq_inv_of_mul_eq_one_left h).symm

/-! ## Splitting `(q^3;q^3)_∞` -/

lemma prod_split3 (J : ℕ) : ∏ j ∈ range (3 * J), (1 - q ^ (3 + 3 * j)) =
    ∏ j ∈ range J, ((1 - q ^ (3 + 9 * j)) * (1 - q ^ (6 + 9 * j)) * (1 - q ^ (9 + 9 * j))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 3 * (J + 1) = 3 * J + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      prod_range_succ, ih, prod_range_succ]
    ring

lemma small_prod_one_sub' (s : Finset ℕ) (d : ℕ → ℕ) : Small 0 (∏ j ∈ s, (1 - q ^ d j)) :=
  small_prod s _ (fun j _ => small_one_sub_q_pow _)

lemma P33_split : P 3 3 = P 3 9 * P 6 9 * P 9 9 := by
  rw [← sub_eq_zero]
  apply eq_of_small_all
  intro L
  have t33 := P_tail (b := 3) (s := 3) (by norm_num) (by norm_num) (3 * L)
  have t39 := P_tail (b := 3) (s := 9) (by norm_num) (by norm_num) L
  have t69 := P_tail (b := 6) (s := 9) (by norm_num) (by norm_num) L
  have t99 := P_tail (b := 9) (s := 9) (by norm_num) (by norm_num) L
  rw [t33, t39, t69, t99, prod_split3, prod_mul_distrib, prod_mul_distrib]
  set F1 := ∏ j ∈ range L, (1 - q ^ (3 + 9 * j))
  set F2 := ∏ j ∈ range L, (1 - q ^ (6 + 9 * j))
  set F3 := ∏ j ∈ range L, (1 - q ^ (9 + 9 * j))
  have hF : Small 0 (F1 * F2 * F3) :=
    small_mul_left (small_mul_left (small_prod_one_sub' _ _) (small_prod_one_sub' _ _))
      (small_prod_one_sub' _ _)
  have hx := P_small (b := 3 + 3 * (3 * L)) (s := 3) (by omega) (by norm_num)
  have hy := P_small (b := 3 + 9 * L) (s := 9) (by omega) (by norm_num)
  have hz := P_small (b := 6 + 9 * L) (s := 9) (by omega) (by norm_num)
  have hw := P_small (b := 9 + 9 * L) (s := 9) (by omega) (by norm_num)
  have hyz := small_one_mul (L := L) (small_mono (by omega) hy) (small_mono (by omega) hz) (P_ps _ _)
  have hyzw := small_one_mul (L := L) hyz (small_mono (by omega) hw) (P_ps _ _)
  have hdiff : Small L (P (3 + 3 * (3 * L)) 3 -
      P (3 + 9 * L) 9 * P (6 + 9 * L) 9 * P (9 + 9 * L) 9) := by
    have := small_sub (small_mono (L := ((3 + 3 * (3 * L) : ℕ) : ℤ)) (by omega) hx) hyzw
    rw [show P (3 + 3 * (3 * L)) 3 - 1 - (P (3 + 9 * L) 9 * P (6 + 9 * L) 9 * P (9 + 9 * L) 9 - 1)
      = P (3 + 3 * (3 * L)) 3 - P (3 + 9 * L) 9 * P (6 + 9 * L) 9 * P (9 + 9 * L) 9 by ring]
      at this
    exact this
  have := small_mul_left hF hdiff
  rw [show F1 * F2 * F3 * P (3 + 3 * (3 * L)) 3 - F1 * P (3 + 9 * L) 9 * (F2 * P (6 + 9 * L) 9) *
    (F3 * P (9 + 9 * L) 9) = F1 * F2 * F3 * (P (3 + 3 * (3 * L)) 3 -
      P (3 + 9 * L) 9 * P (6 + 9 * L) 9 * P (9 + 9 * L) 9) by ring]
  exact this

/-! ## Explicit value of `A_0` -/

lemma DD_1_4_0 : DD 1 4 0 = (P 4 9 * P 5 9)⁻¹ := by
  have e0 : Icc 0 0 = ({0} : Finset ℕ) := by decide
  unfold DD lw Phi
  rw [e0, sum_singleton, erase_singleton, prod_empty, inv_one, mul_one]

lemma DD_1_4_1 : DD 1 4 1 = (P 4 9 * P 5 9)⁻¹ * ((q ^ 4 + q ^ 5) - (q ^ 7 + q ^ 2))⁻¹ +
    (P 7 9 * P 2 9)⁻¹ * ((q ^ 7 + q ^ 2) - (q ^ 4 + q ^ 5))⁻¹ := by
  have e1 : Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
  have e10 : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
  have e11 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  unfold DD lw Phi zN
  rw [e1, sum_pair (by norm_num), e10, e11, prod_singleton, prod_singleton]

lemma DD_2_7_1 : DD 2 7 1 = (P 7 9 * P 11 9)⁻¹ * ((q ^ 7 + q ^ 11) - (q ^ 10 + q ^ 8))⁻¹ +
    (P 10 9 * P 8 9)⁻¹ * ((q ^ 10 + q ^ 8) - (q ^ 7 + q ^ 11))⁻¹ := by
  have e1 : Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
  have e10 : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
  have e11 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  unfold DD lw Phi zN
  rw [e1, sum_pair (by norm_num), e10, e11, prod_singleton, prod_singleton]

lemma As0_eq : As 0 = (P 1 9 * P 3 9 * P 6 9 * P 8 9)⁻¹ := by
  simp only [As]
  unfold Bs Cs As1 DC DA
  have hQ0 : Q3 0 = 1 := by simp [Q3]
  have hQ1 : Q3 1 = 1 - q ^ 3 := by simp [Q3]
  rw [hQ0, hQ1]
  show (1 + q) * (E9 * 1 * DD 1 4 0 + q ^ 2 * (E9 * (1 - q ^ 3) * (1 - q ^ 2) * DD 1 4 1)) -
      q ^ 7 * (E9 * (1 - q ^ 3) * DD 2 7 1) = _
  rw [DD_1_4_0, DD_1_4_1, DD_2_7_1]
  unfold E9
  rw [P33_split]
  have hz1 : (q ^ 4 + q ^ 5) - (q ^ 7 + q ^ 2) = -(q ^ 2 * (1 - q ^ 2) * (1 - q ^ 3)) := by ring
  have hz2 : (q ^ 7 + q ^ 2) - (q ^ 4 + q ^ 5) = q ^ 2 * (1 - q ^ 2) * (1 - q ^ 3) := by ring
  have hw1 : (q ^ 7 + q ^ 11) - (q ^ 10 + q ^ 8) = q ^ 7 * (1 - q) * (1 - q ^ 3) := by ring
  have hw2 : (q ^ 10 + q ^ 8) - (q ^ 7 + q ^ 11) = -(q ^ 7 * (1 - q) * (1 - q ^ 3)) := by ring
  rw [hz1, hz2, hw1, hw2]
  rw [P_step (b := 2) (s := 9) (by norm_num) (by norm_num),
    P_step (b := 1) (s := 9) (by norm_num) (by norm_num)]
  have hq := q_ne_zero
  have h1 : (1 : K) - q ≠ 0 := by simpa using one_sub_q_pow_ne (d := 1) one_ne_zero
  have h2 : (1 : K) - q ^ 2 ≠ 0 := one_sub_q_pow_ne (by norm_num)
  have h3 : (1 : K) - q ^ 3 ≠ 0 := one_sub_q_pow_ne (by norm_num)
  have p4 := P_ne_zero (b := 4) (s := 9) (by norm_num) (by norm_num)
  have p5 := P_ne_zero (b := 5) (s := 9) (by norm_num) (by norm_num)
  have p7 := P_ne_zero (b := 7) (s := 9) (by norm_num) (by norm_num)
  have p8 := P_ne_zero (b := 8) (s := 9) (by norm_num) (by norm_num)
  have p10 := P_ne_zero (b := 10) (s := 9) (by norm_num) (by norm_num)
  have p11 := P_ne_zero (b := 11) (s := 9) (by norm_num) (by norm_num)
  have p3 := P_ne_zero (b := 3) (s := 9) (by norm_num) (by norm_num)
  have p6 := P_ne_zero (b := 6) (s := 9) (by norm_num) (by norm_num)
  have p9 := P_ne_zero (b := 9) (s := 9) (by norm_num) (by norm_num)
  simp only [show 1 + 9 = 10 by norm_num, show 2 + 9 = 11 by norm_num, pow_one]
  field_simp
  ring

lemma As0_gen : As 0 = ofPS (PowerSeries.mk fun n => (OMA.S_oeis_a272397.a n : ℚ)) := by
  rw [As0_eq, P_gen_a]

end KR9

namespace KR9
section SumSide
open Classical
open Finset

/-! ## Sum side: increasing lists with parts `≥ m` -/

noncomputable def ILf : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, n => if n = 0 then {[]} else ∅
  | f + 1, m, n => if n = 0 then {[]} else
      (Icc m n).biUnion (fun a => (ILf f a (n - a)).image (List.cons a))

noncomputable def Inc (m n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, m ≤ x) ∧ l.sum = n

lemma mem_ILf (f : ℕ) : ∀ (m n : ℕ) (l : List ℕ), 1 ≤ m →
    (l ∈ ILf f m n ↔ Inc m n l ∧ l.length ≤ f) := by
  induction f with
  | zero =>
    intro m n l hm
    unfold ILf
    split_ifs with hn
    · subst hn
      rw [mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨List.Pairwise.nil, by simp, rfl⟩, le_rfl⟩
      · rintro ⟨_, hlen⟩; exact List.length_eq_zero_iff.1 (by omega)
    · simp only [notMem_empty, false_iff]
      rintro ⟨⟨_, _, hs⟩, hlen⟩
      have := List.length_eq_zero_iff.1 (by omega : l.length = 0)
      subst this; simp at hs; omega
  | succ f ih =>
    intro m n l hm
    unfold ILf
    split_ifs with hn
    · subst hn
      rw [mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨List.Pairwise.nil, by simp, rfl⟩, by simp⟩
      · rintro ⟨⟨_, hx, hs⟩, _⟩
        cases l with
        | nil => rfl
        | cons a l => have := hx a (by simp); simp at hs; omega
    · simp only [mem_biUnion, mem_Icc, mem_image]
      constructor
      · rintro ⟨a, ⟨ha1, ha2⟩, l', hl', rfl⟩
        rw [ih a (n - a) l' (by omega)] at hl'
        obtain ⟨⟨hp, hx, hs⟩, hlen⟩ := hl'
        refine ⟨⟨List.pairwise_cons.2 ⟨fun b hb => hx b hb, hp⟩, ?_, ?_⟩, ?_⟩
        · intro x hx'
          rcases List.mem_cons.1 hx' with rfl | hx'
          · exact ha1
          · exact le_trans ha1 (hx x hx')
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
      · rintro ⟨⟨hp, hx, hs⟩, hlen⟩
        cases l with
        | nil => simp at hs; omega
        | cons a l' =>
          have ha := hx a (by simp)
          simp only [List.sum_cons] at hs
          simp only [List.length_cons] at hlen
          obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
          refine ⟨a, ⟨ha, by omega⟩, l', ?_, rfl⟩
          rw [ih a (n - a) l' (by omega)]
          exact ⟨⟨hp2, hp1, by omega⟩, by omega⟩

lemma len_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := len_le_sum l (fun x hx => h x (List.mem_cons_of_mem a hx))
    have h2 := h a (by simp)
    simp only [List.length_cons, List.sum_cons]; omega

noncomputable def IL (m n : ℕ) : Finset (List ℕ) := ILf n m n

lemma mem_IL {m n : ℕ} {l : List ℕ} (hm : 1 ≤ m) : l ∈ IL m n ↔ Inc m n l := by
  unfold IL; rw [mem_ILf n m n l hm]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    have := len_le_sum l (fun x hx => le_trans hm (h.2.1 x hx))
    rw [h.2.2] at this; exact this

noncomputable def T (P : List ℕ → Prop) (m N : ℕ) : ℕ := ((IL m N).filter P).card

lemma T_split (P : List ℕ → Prop) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    T P m N = T P (m + 1) N + if m ≤ N then T (fun l => P (m :: l)) m (N - m) else 0 := by
  unfold T
  split_ifs with h
  · have hU : (IL m N).filter P = (IL (m + 1) N).filter P ∪
        ((IL m (N - m)).filter (fun l => P (m :: l))).image (List.cons m) := by
      ext l
      simp only [mem_filter, mem_union, mem_image, mem_IL hm, mem_IL (by omega : 1 ≤ m + 1), Inc]
      constructor
      · rintro ⟨⟨hp, hx, hs⟩, hP⟩
        cases l with
        | nil => exact Or.inl ⟨⟨hp, by simp, hs⟩, hP⟩
        | cons a l' =>
          obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
          have ha := hx a (by simp)
          by_cases hae : a = m
          · subst hae
            refine Or.inr ⟨l', ⟨⟨hp2, hp1, ?_⟩, hP⟩, rfl⟩
            simp only [List.sum_cons] at hs; omega
          · refine Or.inl ⟨⟨hp, ?_, hs⟩, hP⟩
            intro x hx'
            rcases List.mem_cons.1 hx' with rfl | hx'
            · omega
            · have := hp1 x hx'; omega
      · rintro (⟨⟨hp, hx, hs⟩, hP⟩ | ⟨l', ⟨⟨hp, hx, hs⟩, hP⟩, rfl⟩)
        · exact ⟨⟨hp, fun x hx' => by have := hx x hx'; omega, hs⟩, hP⟩
        · refine ⟨⟨List.pairwise_cons.2 ⟨hx, hp⟩, ?_, ?_⟩, hP⟩
          · intro x hx'
            rcases List.mem_cons.1 hx' with rfl | hx'
            · exact le_rfl
            · exact hx x hx'
          · simp only [List.sum_cons]; omega
    rw [hU, card_union_of_disjoint, card_image_of_injective _ List.cons_injective]
    rw [disjoint_left]
    intro l h1 h2
    simp only [mem_image, mem_filter] at h1 h2
    obtain ⟨l', _, rfl⟩ := h2
    have := ((mem_IL (by omega)).1 h1.1).2.1 m (by simp)
    omega
  · have hU : (IL m N).filter P = (IL (m + 1) N).filter P := by
      ext l
      simp only [mem_filter, mem_IL hm, mem_IL (by omega : 1 ≤ m + 1), Inc]
      constructor
      · rintro ⟨⟨hp, hx, hs⟩, hP⟩
        refine ⟨⟨hp, ?_, hs⟩, hP⟩
        intro x hx'
        have h1 := hx x hx'
        have h2 : x ≤ l.sum := List.le_sum_of_mem hx'
        omega
      · rintro ⟨⟨hp, hx, hs⟩, hP⟩
        exact ⟨⟨hp, fun x hx' => by have := hx x hx'; omega, hs⟩, hP⟩
    rw [hU, add_zero]

/-! ## Generating functions of restricted lists -/

noncomputable def G (P : List ℕ → Prop) (m : ℕ) : K :=
  ofPS (PowerSeries.mk fun n => (T P m n : ℚ))

lemma ofPS_mk_split {f g h : ℕ → ℚ} {k : ℕ} (hf : ∀ n, f n = g n + if k ≤ n then h (n - k) else 0) :
    ofPS (PowerSeries.mk f) = ofPS (PowerSeries.mk g) + q ^ k * ofPS (PowerSeries.mk h) := by
  have : PowerSeries.mk f = PowerSeries.mk g + PowerSeries.X ^ k * PowerSeries.mk h := by
    ext n
    rw [map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_mk, hf n]
    split_ifs <;> simp
  rw [this, map_add, map_mul, map_pow, ofPS_X]

lemma G_split (P : List ℕ → Prop) {m : ℕ} (hm : 1 ≤ m) :
    G P m = G P (m + 1) + q ^ m * G (fun l => P (m :: l)) m := by
  unfold G
  apply ofPS_mk_split
  intro n
  rw [T_split P hm n]
  push_cast
  split_ifs <;> simp

lemma G_congr {P Q : List ℕ → Prop} {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (∀ x ∈ l, m ≤ x) → (P l ↔ Q l)) :
    G P m = G Q m := by
  unfold G T
  have : (fun n => (((IL m n).filter P).card : ℚ)) = fun n => (((IL m n).filter Q).card : ℚ) := by
    funext n
    rw [filter_congr (fun l hl => h l ((mem_IL hm).1 hl).1 ((mem_IL hm).1 hl).2.1)]
  rw [this]

lemma G_zero {P : List ℕ → Prop} (m : ℕ) (h : ∀ l, ¬ P l) : G P m = 0 := by
  unfold G T
  have : (fun n => (((IL m n).filter P).card : ℚ)) = fun _ => 0 := by
    funext n; rw [filter_false_of_mem (fun l _ => h l)]; simp
  rw [this]
  have h0 : PowerSeries.mk (fun _ : ℕ => (0 : ℚ)) = 0 := by ext; simp
  rw [h0, map_zero]

lemma G_skip {P : List ℕ → Prop} {m : ℕ} (hm : 1 ≤ m) (h : ∀ l, ¬ P (m :: l)) :
    G P m = G P (m + 1) := by
  rw [G_split P hm, G_zero m h, mul_zero, add_zero]

/-! ## The validity predicate on increasing lists -/

noncomputable def V : List ℕ → Prop
  | a :: b :: l => (b - a ≤ 1 → 3 ∣ a + b) ∧ (∀ c ∈ l.head?, 3 ≤ c - a) ∧ V (b :: l)
  | _ => True

lemma V_cons2 (a b : ℕ) (l : List ℕ) :
    V (a :: b :: l) ↔ (b - a ≤ 1 → 3 ∣ a + b) ∧ (∀ c ∈ l.head?, 3 ≤ c - a) ∧ V (b :: l) := by
  rw [V]

lemma V_nil : V [] := by simp [V]

lemma V_single (a : ℕ) : V [a] := by simp [V]

lemma V_pair_false {a b : ℕ} {l : List ℕ} (h1 : b - a ≤ 1) (h3 : ¬ 3 ∣ a + b) :
    ¬ V (a :: b :: l) := fun h => h3 (((V_cons2 a b l).1 h).1 h1)

lemma V_dist_false {a b c : ℕ} {l : List ℕ} (h : c - a < 3) : ¬ V (a :: b :: c :: l) := fun hv => by
  have := ((V_cons2 a b (c :: l)).1 hv).2.1 c (by simp)
  omega

lemma V_pair_of {b c : ℕ} {l : List ℕ} (h : V (b :: c :: l)) : c - b ≤ 1 → 3 ∣ b + c :=
  ((V_cons2 _ _ _).1 h).1

lemma V_cons_iff3 {a : ℕ} {l : List ℕ} (hx : ∀ x ∈ l, a + 3 ≤ x) : V (a :: l) ↔ V l := by
  rcases l with _ | ⟨b, l⟩
  · simp [V]
  · rw [V_cons2]
    have hb := hx b (by simp)
    constructor
    · exact fun h => h.2.2
    · intro h
      refine ⟨fun h' => by omega, fun c hc => ?_, h⟩
      have := hx c (List.mem_cons_of_mem b (List.mem_of_mem_head? hc))
      omega

lemma V_cons_iff2 {a : ℕ} {l : List ℕ} (hp : l.Pairwise (· ≤ ·)) (hx : ∀ x ∈ l, a + 2 ≤ x)
    (hbad : ¬ 3 ∣ 2 * a + 4) : V (a :: l) ↔ V l := by
  rcases l with _ | ⟨b, l⟩
  · simp [V]
  · rw [V_cons2]
    have hb := hx b (by simp)
    constructor
    · exact fun h => h.2.2
    · intro h
      refine ⟨fun h' => by omega, fun c hc => ?_, h⟩
      have hcl : c ∈ l := List.mem_of_mem_head? hc
      have hbc : b ≤ c := (List.pairwise_cons.1 hp).1 c hcl
      by_contra hlt
      rcases l with _ | ⟨d, l'⟩
      · simp at hc
      · have hcd : d = c := by simp at hc; omega
        have hb2 : b = a + 2 := by omega
        have hd2 : d = a + 2 := by omega
        have h3 := V_pair_of h (by omega)
        rw [hb2, hd2, show a + 2 + (a + 2) = 2 * a + 4 by ring] at h3
        exact hbad h3

/-! ## The recurrences of the sum side -/

lemma S1gen (a : ℕ) (ha : a % 3 = 2) : G V a = G V (a + 1) + q ^ a * G V (a + 2) := by
  have e1 : G V a = G V (a + 1) + q ^ a * G (fun l => V (a :: l)) a := G_split V (by omega)
  have e2 : G (fun l => V (a :: l)) a = G (fun l => V (a :: l)) (a + 1) :=
    G_skip (by omega) (fun l => V_pair_false (by omega) (by omega))
  have e3 : G (fun l => V (a :: l)) (a + 1) = G (fun l => V (a :: l)) (a + 2) :=
    G_skip (by omega) (fun l => V_pair_false (by omega) (by omega))
  have e4 : G (fun l => V (a :: l)) (a + 2) = G V (a + 2) :=
    G_congr (by omega) (fun l hp hx => V_cons_iff2 hp hx (by omega))
  rw [e1, e2, e3, e4]

lemma S3gen (a : ℕ) (ha : a % 3 = 0) (ha1 : 1 ≤ a) :
    G V a = G V (a + 1) + q ^ a * G V (a + 2) + q ^ (2 * a) * G V (a + 3) := by
  have e0 : G V a = G V (a + 1) + q ^ a * G (fun l => V (a :: l)) a := G_split V ha1
  have e1 : G (fun l => V (a :: l)) a = G (fun l => V (a :: l)) (a + 1) +
      q ^ a * G (fun l => V (a :: a :: l)) a := G_split _ ha1
  have e2 : G (fun l => V (a :: l)) (a + 1) = G (fun l => V (a :: l)) (a + 2) :=
    G_skip (by omega) (fun l => V_pair_false (by omega) (by omega))
  have e3 : G (fun l => V (a :: l)) (a + 2) = G V (a + 2) :=
    G_congr (by omega) (fun l hp hx => V_cons_iff2 hp hx (by omega))
  have e4 : G (fun l => V (a :: a :: l)) a = G (fun l => V (a :: a :: l)) (a + 1) :=
    G_skip ha1 (fun l => V_dist_false (by omega))
  have e5 : G (fun l => V (a :: a :: l)) (a + 1) = G (fun l => V (a :: a :: l)) (a + 2) :=
    G_skip (by omega) (fun l => V_dist_false (by omega))
  have e6 : G (fun l => V (a :: a :: l)) (a + 2) = G (fun l => V (a :: a :: l)) (a + 3) :=
    G_skip (by omega) (fun l => V_dist_false (by omega))
  have e7 : G (fun l => V (a :: a :: l)) (a + 3) = G V (a + 3) := by
    apply G_congr (by omega)
    intro l hp hx
    rw [V_cons2, V_cons_iff3 hx]
    constructor
    · exact fun h => h.2.2
    · intro h
      exact ⟨fun _ => by omega, fun c hc => by
        have := hx c (List.mem_of_mem_head? hc); omega, h⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  ring

lemma S2gen (a : ℕ) (ha : a % 3 = 1) :
    G V a + q ^ (3 * a + 4) * G V (a + 5) = (1 + q ^ a) * G V (a + 1) := by
  have e0 : G V a = G V (a + 1) + q ^ a * G (fun l => V (a :: l)) a := G_split V (by omega)
  have e1 : G (fun l => V (a :: l)) a = G (fun l => V (a :: l)) (a + 1) :=
    G_skip (by omega) (fun l => V_pair_false (by omega) (by omega))
  have e2 : G (fun l => V (a :: l)) (a + 1) = G (fun l => V (a :: l)) (a + 2) +
      q ^ (a + 1) * G (fun l => V (a :: (a + 1) :: l)) (a + 1) := G_split _ (by omega)
  have e3 : G V (a + 1) = G V (a + 2) + q ^ (a + 1) * G (fun l => V ((a + 1) :: l)) (a + 1) :=
    G_split V (by omega)
  have e4 : G (fun l => V (a :: (a + 1) :: l)) (a + 1) = G (fun l => V ((a + 1) :: l)) (a + 1) := by
    apply G_congr (by omega)
    intro l hp hx
    rw [V_cons2]
    constructor
    · exact fun h => h.2.2
    · intro h
      refine ⟨fun _ => by omega, fun c hc => ?_, h⟩
      rcases l with _ | ⟨d, l'⟩
      · simp at hc
      · have hcd : d = c := by simp at hc; omega
        have hd := hx d (by simp)
        have := V_pair_of h
        omega
  have e5 : G (fun l => V (a :: l)) (a + 2) = G (fun l => V (a :: l)) (a + 3) +
      q ^ (a + 2) * G (fun l => V (a :: (a + 2) :: l)) (a + 2) := G_split _ (by omega)
  have e6 : G V (a + 2) = G V (a + 3) + q ^ (a + 2) * G (fun l => V ((a + 2) :: l)) (a + 2) :=
    G_split V (by omega)
  have e7 : G (fun l => V (a :: l)) (a + 3) = G V (a + 3) :=
    G_congr (by omega) (fun l _ hx => V_cons_iff3 hx)
  have e8 : G (fun l => V (a :: (a + 2) :: l)) (a + 2) =
      G (fun l => V (a :: (a + 2) :: l)) (a + 3) :=
    G_skip (by omega) (fun l => V_dist_false (by omega))
  have e9 : G (fun l => V (a :: (a + 2) :: l)) (a + 3) = G (fun l => V ((a + 2) :: l)) (a + 3) := by
    apply G_congr (by omega)
    intro l hp hx
    rw [V_cons2]
    constructor
    · exact fun h => h.2.2
    · intro h
      exact ⟨fun _ => by omega, fun c hc => by
        have := hx c (List.mem_of_mem_head? hc); omega, h⟩
  have e10 : G (fun l => V ((a + 2) :: l)) (a + 2) = G (fun l => V ((a + 2) :: l)) (a + 3) +
      q ^ (a + 2) * G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 2) := G_split _ (by omega)
  have e11 : G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 2) =
      G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 3) :=
    G_skip (by omega) (fun l => V_dist_false (by omega))
  have e12 : G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 3) =
      G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 4) :=
    G_skip (by omega) (fun l => V_dist_false (by omega))
  have e13 : G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 4) =
      G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 5) :=
    G_skip (by omega) (fun l => V_dist_false (by omega))
  have e14 : G (fun l => V ((a + 2) :: (a + 2) :: l)) (a + 5) = G V (a + 5) := by
    apply G_congr (by omega)
    intro l hp hx
    rw [V_cons2, V_cons_iff3 (a := a + 2) (fun x hxl => by have := hx x hxl; omega)]
    constructor
    · exact fun h => h.2.2
    · intro h
      exact ⟨fun _ => by omega, fun c hc => by
        have := hx c (List.mem_of_mem_head? hc); omega, h⟩
  rw [e11, e12, e13, e14] at e10
  rw [e8, e9] at e5
  rw [e7] at e5
  rw [e4] at e2
  rw [e0, e1, e2, e5]
  linear_combination (-q ^ a) * e3 + (-q ^ a) * e6 + (-q ^ (2 * a + 2)) * e10

/-! ## Estimates for the sum side -/

lemma IL_zero (m : ℕ) : IL m 0 = {[]} := by
  unfold IL ILf; simp

lemma T_V_zero (m : ℕ) : T V m 0 = 1 := by
  unfold T; rw [IL_zero, filter_singleton, if_pos V_nil, card_singleton]

lemma T_lt {P : List ℕ → Prop} {m n : ℕ} (hm : 1 ≤ m) (h0 : 0 < n) (hn : n < m) : T P m n = 0 := by
  unfold T
  rw [card_eq_zero, filter_eq_empty_iff]
  intro l hl _
  obtain ⟨_, hx, hs⟩ := (mem_IL hm).1 hl
  cases l with
  | nil => simp at hs; omega
  | cons a l =>
    have := hx a (by simp)
    have := List.le_sum_of_mem (List.mem_cons_self (a := a) (l := l))
    omega

lemma G_small (m : ℕ) (hm : 1 ≤ m) : Small (m : ℤ) (G V m - 1) := by
  have h : EqUpTo (m - 1) (PowerSeries.mk fun n => (T V m n : ℚ)) 1 := by
    intro k hk
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hk0
    · subst hk0; rw [T_V_zero]; simp
    · rw [T_lt hm (by omega) (by omega)]; simp
  have := small_ofPS_sub h
  rw [map_one] at this
  unfold G
  have e : ((m - 1 + 1 : ℕ) : ℤ) = m := by omega
  rw [← e]
  exact this

/-! ## Translation of the statement's sum side -/

noncomputable def SCI (l : List ℕ) : Prop :=
  (∀ i, i + 2 < l.length → 3 ≤ l.getD (i + 2) 0 - l.getD i 0) ∧
    (∀ i, i + 1 < l.length → l.getD (i + 1) 0 - l.getD i 0 ≤ 1 → 3 ∣ l.getD i 0 + l.getD (i + 1) 0)

lemma SCI_cons2 (a b : ℕ) (l : List ℕ) : SCI (a :: b :: l) ↔
    (b - a ≤ 1 → 3 ∣ a + b) ∧ (∀ c ∈ l.head?, 3 ≤ c - a) ∧ SCI (b :: l) := by
  unfold SCI
  simp only [List.length_cons]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => by simpa using h2 0 (by omega) (by simpa using h), fun c hc => ?_, ?_, ?_⟩
    · rcases l with _ | ⟨d, l⟩
      · simp at hc
      · simp at hc
        subst hc
        simpa using h1 0 (by simp)
    · intro i hi
      have := h1 (i + 1) (by omega)
      simpa [List.getD_cons_succ] using this
    · intro i hi hle
      have := h2 (i + 1) (by omega)
      simp only [List.getD_cons_succ] at this
      exact this hle
  · rintro ⟨hp, hd, h1, h2⟩
    constructor
    · intro i hi
      cases i with
      | zero =>
        rcases l with _ | ⟨d, l⟩
        · simp at hi
        · simpa using hd d (by simp)
      | succ i =>
        simp only [List.getD_cons_succ]
        exact h1 i (by omega)
    · intro i hi hle
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, zero_add] at hle ⊢
        exact hp hle
      | succ i =>
        simp only [List.getD_cons_succ] at hle ⊢
        exact h2 i (by omega) hle

lemma SCI_iff_V : ∀ l : List ℕ, SCI l ↔ V l
  | [] => by simp [SCI, V]
  | [a] => by simp [SCI, V]
  | a :: b :: l => by rw [SCI_cons2, V_cons2, SCI_iff_V (b :: l)]

lemma getD_rev (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse]

lemma SumCond_rev (l : List ℕ) : OMA.S_oeis_a272397.SumCond l.reverse ↔ SCI l := by
  unfold OMA.S_oeis_a272397.SumCond SCI
  rw [List.length_reverse]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi hle => ?_⟩
    · have := h1 (l.length - 3 - i) (by omega)
      rw [getD_rev l (by omega), getD_rev l (by omega),
        show l.length - 1 - (l.length - 3 - i) = i + 2 by omega,
        show l.length - 1 - (l.length - 3 - i + 2) = i by omega] at this
      exact this
    · have := h2 (l.length - 2 - i) (by omega)
      rw [getD_rev l (by omega), getD_rev l (by omega),
        show l.length - 1 - (l.length - 2 - i) = i + 1 by omega,
        show l.length - 1 - (l.length - 2 - i + 1) = i by omega] at this
      rw [add_comm]; exact this hle
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi hle => ?_⟩
    · rw [getD_rev l (by omega), getD_rev l (by omega)]
      have := h1 (l.length - 3 - i) (by omega)
      rw [show l.length - 3 - i + 2 = l.length - 1 - i by omega] at this
      rw [show l.length - 1 - (i + 2) = l.length - 3 - i by omega]
      exact this
    · rw [getD_rev l (by omega), getD_rev l (by omega)] at hle ⊢
      have := h2 (l.length - 2 - i) (by omega)
      rw [show l.length - 2 - i + 1 = l.length - 1 - i by omega] at this
      rw [show l.length - 1 - (i + 1) = l.length - 2 - i by omega] at hle ⊢
      rw [add_comm]; exact this hle

lemma sumSide_eq (n : ℕ) : OMA.S_oeis_a272397.sumSide n = T V 1 n := by
  unfold OMA.S_oeis_a272397.sumSide T
  have hset : {l : List ℕ | l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧
      OMA.S_oeis_a272397.SumCond l} = List.reverse '' (↑((IL 1 n).filter V) : Set (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_IL (le_refl 1), Inc]
    constructor
    · rintro ⟨hp, hpos, hs, hc⟩
      refine ⟨l.reverse, ⟨⟨List.pairwise_reverse.2 hp, fun x hx => hpos x (List.mem_reverse.1 hx),
        by rw [List.sum_reverse, hs]⟩, ?_⟩, List.reverse_reverse l⟩
      rw [← SCI_iff_V, ← SumCond_rev, List.reverse_reverse]
      exact hc
    · rintro ⟨l', ⟨⟨hp, hx, hs⟩, hV⟩, rfl⟩
      refine ⟨List.pairwise_reverse.2 hp, fun x hx' => hx x (List.mem_reverse.1 hx'),
        by rw [List.sum_reverse, hs], ?_⟩
      rw [SumCond_rev, SCI_iff_V]
      exact hV
  rw [hset, Set.ncard_image_of_injective _ List.reverse_injective, Set.ncard_coe_finset]

end SumSide
end KR9

namespace KR9

/-! ## Assembly: uniqueness (Xia Lemma 2.4 style) -/

noncomputable def Us (n : ℕ) : K := G V (3 * n + 1)
noncomputable def Vs (n : ℕ) : K := G V (3 * n + 2)
noncomputable def Ws (n : ℕ) : K := G V (3 * n + 3)

lemma sumB (n : ℕ) : Vs n = Ws n + q ^ (3 * n + 2) * Us (n + 1) := by
  unfold Vs Ws Us
  have h := S1gen (3 * n + 2) (by omega)
  rw [show 3 * n + 2 + 1 = 3 * n + 3 by ring, show 3 * n + 2 + 2 = 3 * (n + 1) + 1 by ring] at h
  exact h

lemma sumA (n : ℕ) : Us n = (1 + q ^ (3 * n + 1)) * Vs n - q ^ (9 * n + 7) * Ws (n + 1) := by
  unfold Us Vs Ws
  have h := S2gen (3 * n + 1) (by omega)
  rw [show 3 * (3 * n + 1) + 4 = 9 * n + 7 by ring, show 3 * n + 1 + 5 = 3 * (n + 1) + 3 by ring,
    show 3 * n + 1 + 1 = 3 * n + 2 by ring] at h
  linear_combination h

lemma sumC (n : ℕ) :
    Ws n = Us (n + 1) + q ^ (3 * n + 3) * Vs (n + 1) + q ^ (6 * n + 6) * Ws (n + 1) := by
  unfold Us Vs Ws
  have h := S3gen (3 * n + 3) (by omega) (by omega)
  rw [show 3 * n + 3 + 1 = 3 * (n + 1) + 1 by ring, show 3 * n + 3 + 2 = 3 * (n + 1) + 2 by ring,
    show 3 * n + 3 + 3 = 3 * (n + 1) + 3 by ring, show 2 * (3 * n + 3) = 6 * n + 6 by ring] at h
  exact h

noncomputable def dA (n : ℕ) : K := Us n - As n
noncomputable def dB (n : ℕ) : K := Vs n - Bs n
noncomputable def dC (n : ℕ) : K := Ws n - Cs n

lemma small_q_pow0 (k : ℕ) : Small 0 (q ^ k) := small_mono (by omega) (small_q_pow k)

lemma down {L : ℤ} {n : ℕ} (hA : Small L (dA (n + 1))) (hB : Small L (dB (n + 1)))
    (hC : Small L (dC (n + 1))) : Small L (dA n) ∧ Small L (dB n) ∧ Small L (dC n) := by
  have eC : dC n = dA (n + 1) + q ^ (3 * n + 3) * dB (n + 1) + q ^ (6 * n + 6) * dC (n + 1) := by
    unfold dA dB dC; rw [sumC n, relC n]; ring
  have eB : dB n = dC n + q ^ (3 * n + 2) * dA (n + 1) := by
    unfold dA dB dC; rw [sumB n, relB n]; ring
  have eA : dA n = (1 + q ^ (3 * n + 1)) * dB n - q ^ (9 * n + 7) * dC (n + 1) := by
    unfold dA dB dC; rw [sumA n, relA n]; ring
  have hC' : Small L (dC n) := by
    rw [eC]
    exact small_add (small_add hA (small_mul_left (small_q_pow0 _) hB))
      (small_mul_left (small_q_pow0 _) hC)
  have hB' : Small L (dB n) := by
    rw [eB]
    exact small_add hC' (small_mul_left (small_q_pow0 _) hA)
  have hA' : Small L (dA n) := by
    rw [eA]
    exact small_sub (small_mul_left (small_add small_one (small_q_pow0 _)) hB')
      (small_mul_left (small_q_pow0 _) hC)
  exact ⟨hA', hB', hC'⟩

lemma down_iter (L : ℤ) : ∀ k N : ℕ, (Small L (dA (N + k)) ∧ Small L (dB (N + k)) ∧
    Small L (dC (N + k))) → (Small L (dA N) ∧ Small L (dB N) ∧ Small L (dC N))
  | 0, N, h => h
  | k + 1, N, h => by
    have h' := down_iter L k (N + 1) (by rw [show N + 1 + k = N + (k + 1) by ring]; exact h)
    exact down h'.1 h'.2.1 h'.2.2

lemma top_level (M : ℕ) : Small ((3 * M + 2 : ℕ) : ℤ) (dA (M + 1)) ∧
    Small ((3 * M + 2 : ℕ) : ℤ) (dB (M + 1)) ∧ Small ((3 * M + 2 : ℕ) : ℤ) (dC (M + 1)) := by
  have hU := G_small (3 * (M + 1) + 1) (by omega)
  have hV := G_small (3 * (M + 1) + 2) (by omega)
  have hW := G_small (3 * (M + 1) + 3) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have e : dA (M + 1) = (G V (3 * (M + 1) + 1) - 1) - (As1 (M + 1) - 1) := by
      unfold dA Us; simp only [As]; ring
    rw [e]
    exact small_sub (small_mono (by omega) hU) (As1_est M)
  · have e : dB (M + 1) = (G V (3 * (M + 1) + 2) - 1) - (Bs (M + 1) - 1) := by
      unfold dB Vs; ring
    rw [e]
    exact small_sub (small_mono (by omega) hV) (small_mono (by omega) (Bs_est (M + 1)))
  · have e : dC (M + 1) = (G V (3 * (M + 1) + 3) - 1) - (Cs (M + 1) - 1) := by
      unfold dC Ws; ring
    rw [e]
    exact small_sub (small_mono (by omega) hW) (small_mono (by omega) (Cs_est (M + 1)))

lemma dA_zero : dA 0 = 0 := by
  apply eq_of_small_all
  intro L
  have t := top_level L
  have h := down_iter (L : ℤ) (L + 1) 0
    (by
      rw [zero_add]
      exact ⟨small_mono (by omega) t.1, small_mono (by omega) t.2.1, small_mono (by omega) t.2.2⟩)
  exact h.1

theorem main_proof : ∀ n : ℕ, OMA.S_oeis_a272397.sumSide n = OMA.S_oeis_a272397.a n := by
  intro n
  rw [sumSide_eq]
  have h1 : G V 1 = ofPS (PowerSeries.mk fun n => (OMA.S_oeis_a272397.a n : ℚ)) := by
    rw [← As0_gen]
    have h := dA_zero
    unfold dA Us at h
    rw [sub_eq_zero] at h
    exact h
  unfold G at h1
  have h2 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ) h1
  have h3 := congrArg (PowerSeries.coeff n) h2
  simp only [PowerSeries.coeff_mk] at h3
  exact_mod_cast h3

end KR9

theorem OMA.solution : type_of% @OMA.S_oeis_a272397.main := KR9.main_proof
