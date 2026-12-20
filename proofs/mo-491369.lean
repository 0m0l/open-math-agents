import OMAStatements.S_mo_491369
import Mathlib


namespace Calc491
open Real Finset Filter Topology OMA.S_mo_491369

noncomputable def w : ℕ → ℕ → ℝ
  | 0, i => 1 / (i + 1 : ℝ)
  | k+1, i => w k i * ((2*(k:ℝ)+2)*(2*k+3) /
      ((i+2*(k:ℝ)+2)*(i+2*(k:ℝ)+3)))

lemma wb (k i : ℕ) : 0 ≤ w k i ∧ w k i ≤ 1 := by
  induction k with
  | zero =>
    rw [w]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩
  | succ k ih =>
    rw [w]
    have := ih.1
    refine ⟨by positivity, mul_le_one₀ ih.2 (by positivity) ?_⟩
    apply (div_le_one (by positivity)).2
    gcongr <;> simp

lemma w0 (k : ℕ) : w k 0 = 1 := by
  induction k with
  | zero => norm_num [w]
  | succ k ih => rw [w, ih]; push_cast; field_simp; ring

set_option maxHeartbeats 800000 in
lemma ws (k i : ℕ) : w k (i+1) = w k i * ((i:ℝ)+1)/(i+2*(k:ℝ)+2) := by
  induction k with
  | zero => simp only [w]; push_cast; field_simp; ring
  | succ k ih =>
    rw [w, w, ih]
    push_cast
    ring_nf
    field_simp
    <;> ring

noncomputable def f (k i : ℕ) := w k i * ((k:ℝ)+1)^2 / (i+(k:ℝ)+1)^2
noncomputable def g (k i : ℕ) := w k i * ((k:ℝ)+1) / (2*(i+2*(k:ℝ)+2))
def za (k : ℕ) := (k+1)^3
def zb (k : ℕ) := 2*(2*k+3)*(k+2)^2

set_option maxHeartbeats 1200000 in
lemma wz (k i : ℕ) :
    f k (i+1) + (za k:ℝ) / zb k * f (k+1) i = g k i - g k (i+1) := by
  unfold f za zb g
  rw [ws, w]
  push_cast
  ring_nf
  field_simp
  <;> ring

lemma fs (k : ℕ) : Summable (f k) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
  have t := (summable_nat_add_iff 1).2 h
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    (t.mul_left (((k:ℝ)+1)^2))
  · have := (wb k i).1
    unfold f
    positivity
  · unfold f
    push_cast
    rw [← mul_div_assoc, mul_one]
    have := (wb k i).1
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · simpa using mul_le_mul_of_nonneg_right (wb k i).2 (sq_nonneg ((k:ℝ)+1))
    · gcongr; simp

noncomputable def z (k : ℕ) := (∑' i, f k i) * 4 / 5

lemma zr (k : ℕ) : z k = 1 - (za k:ℝ) / zb k * z (k+1) := by
  have tg : Tendsto (g k) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => ?_) (fun i => ?_)
      (show Tendsto (fun i : ℕ => ((k:ℝ)+1)*(1/(i+1:ℝ))) atTop (𝓝 0) by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((k:ℝ)+1))
    · unfold g
      have := (wb k i).1
      positivity
    · unfold g
      rw [← mul_div_assoc, mul_one]
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · simpa using mul_le_mul_of_nonneg_right (wb k i).2 (show 0 ≤ (k:ℝ)+1 by positivity)
      · linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) k]
  have h := ((summable_nat_add_iff 1).2 (fs k)).hasSum.add
    ((fs (k+1)).hasSum.mul_left ((za k:ℝ)/zb k))
  have e := h.tendsto_sum_nat
  simp only [wz, sum_range_sub'] at e
  have a := tendsto_nhds_unique e (tendsto_const_nhds.sub tg)
  have v : g k 0 = 1/4 := by unfold g; rw [w0]; push_cast; field_simp; ring
  have u : f k 0 = 1 := by unfold f; rw [w0]; push_cast; field_simp; ring
  unfold z
  rw [(fs k).tsum_eq_zero_add, u]
  rw [v] at a
  linarith

lemma zn (k : ℕ) : 0 ≤ z k ∧ z k ≤ 1 := by
  have h (j : ℕ) : 0 ≤ z j := by
    unfold z
    have t : 0 ≤ ∑' i, f j i := tsum_nonneg fun i => by
      unfold f
      have := (wb j i).1
      positivity
    positivity
  refine ⟨h k, ?_⟩
  rw [zr]
  exact sub_le_self _ (mul_nonneg (by positivity) (h _))

def D : ℕ := 10^510
def Z : ℕ := 1202056903159594285399738161511449990764986292340498881792271555341838205786313090186455873609335258146199157795260719418491995998673283213776396837207900161453941782949360066719191575522242494243961563909664103291159095780965514651279918405105715255988015437109781102039827532566787603522336984941661811057014715778639499737523785277937030956025701853182790003076547107563048843320869711573742380793445031607625317714535444411831178182249718526357091824489987962035083357561720226033937858703281312678079900541
def L : ℕ := 1144729885849400174143427351353058711647294812915311571513623071472137769884826079783623270275489707702009812228697989159048205527923456587279081078810286825276393914266345902902484773358869937789203119630824756794011916028217227379888126563178049823697313310695003600064405487263880223270096433504959511815066237252468343391269896579751404777038577995399825842566022848501481362179159252505670763868602807634568897505123343607814399141442642959671289778113652645234504105900716081857082498118818318689767284582
def X : ℕ := 1050079078059237471232658707308765222188720611759805116963830071222649503119376100244566041073186029938894272658098045305314038010102158155521064488162531491319370765414132327404718032167837513614895879577010378416122293412503181571130560267548330558734418854061255716830419181188929796769062423290568828194884189280316411207459530049126662774710822751034087016746757721565063603734007298760823439643289253303497386734597388751056806417090560643836141072812379666761679209997078500829504604883408084418739
def E : ℕ := 10^504
def P : ℕ := 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647093844609550582231725359408128481117450284102701938521105559644622948954930381964428810975665933446128475648233786783165271201909145648566923460348610454326648213393607260249141273724587006606315588174881520920962829254091715364367892590360011330530548820466521384146951941511609433057270365759591953092186117381932611793105118548074462379962749567351885752724891227938183011949129833673362

def alt (a b : ℕ → ℕ) (u : Bool) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (u.toNat,1)
  | k, n+1 =>
    let t := alt a b (!u) (k+1) n
    (b k * t.2 - a k * t.1, b k * t.2)

def aa (k : ℕ) := 2*k+1
def ab (m k : ℕ) := m^2*(2*k+3)

def ex (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 =>
    let t := ex a b k
    (t.1 * (b*(k+1)) + a^(k+1), t.2 * (b*(k+1)))


noncomputable def val (t : ℕ × ℕ) : ℝ := (t.1:ℝ) / t.2

lemma alt_bound (a b : ℕ → ℕ) (s : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ha : ∀ i, a i ≤ b i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hr : ∀ i, s i = 1 - (a i:ℝ)/b i * s (i+1))
    (u : Bool) (k n : ℕ) :
    let t := alt a b u k n
    0 < t.2 ∧ t.1 ≤ t.2 ∧ (if u then s k ≤ val t else val t ≤ s k) := by
  induction n generalizing k u with
  | zero => cases u <;> simp [alt, val, (hs k).1, (hs k).2]
  | succ n ih =>
    let t := alt a b (!u) (k+1) n
    obtain ⟨hp, hl, h⟩ := ih (!u) (k+1)
    change 0 < t.2 at hp
    change t.1 ≤ t.2 at hl
    have e : val (alt a b u k (n+1)) = 1 - (a k:ℝ)/b k * val t := by
      change ((↑(b k * t.2 - a k * t.1) : ℝ) / ↑(b k * t.2)) = _
      rw [Nat.cast_sub (Nat.mul_le_mul (ha k) hl)]
      unfold val
      push_cast
      have := hb k
      field_simp
      <;> ring
    refine ⟨Nat.mul_pos (hb k) hp, Nat.sub_le _ _, ?_⟩
    rw [e, hr k]
    cases u <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] at h ⊢ <;> apply sub_le_sub_left <;>
      exact mul_le_mul_of_nonneg_left h (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zeta_bound :
    (Z:ℝ) / D ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) ∧
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) ≤ ((Z:ℝ)+1) / D := by
  have h := alt_bound za zb z (fun k => by unfold zb; positivity)
    (fun k => by unfold za zb; nlinarith [Nat.zero_le (k^2), Nat.zero_le (k^3)]) zn zr
  have e : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) = z 0 * 5 / 4 := by
    have eq (n : ℕ) : f 0 n = 1 / ((n:ℝ)+1)^3 := by
      simp only [f, w]
      push_cast
      field_simp
      ring
    unfold z
    simp_rw [eq]
    ring
  rw [e]
  have dp : (0:ℝ) < D := by unfold D; positivity
  constructor
  · obtain ⟨hp, _, hl⟩ := h false 0 880
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show val _ ≤ z 0 from hl) (by norm_num : (0:ℝ) ≤ 5))
      (by norm_num : (0:ℝ) ≤ 4))
    unfold val
    have ht : 4 * Z * (alt za zb false 0 880).2 ≤ D * 5 * (alt za zb false 0 880).1 :=
      by decide +kernel
    have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
    push_cast at ht'
    field_simp
    linarith
  · obtain ⟨hp, _, hu⟩ := h true 0 880
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show z 0 ≤ val _ from hu) (by norm_num : (0:ℝ) ≤ 5))
      (by norm_num : (0:ℝ) ≤ 4)) ?_
    unfold val
    have ht : D * 5 * (alt za zb true 0 880).1 ≤ 4 * (Z+1) * (alt za zb true 0 880).2 :=
      by decide +kernel
    have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
    push_cast at ht'
    field_simp
    linarith

noncomputable def term (x : ℝ) (k i : ℕ) :=
  (-1:ℝ)^i * x^(2*i) * (2*k+1:ℝ) / (2*((i:ℝ)+k)+1)

set_option maxHeartbeats 800000 in
lemma atan_aux (m : ℕ) (hm : 2 ≤ m) (u : Bool) (n : ℕ) :
    let t := alt aa (ab m) u 0 n
    0 < t.2 ∧ (if u then arctan (m:ℝ)⁻¹ ≤ val t / m else val t / m ≤ arctan (m:ℝ)⁻¹) := by
  let x := (m:ℝ)⁻¹
  have pm : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have pm' : 0 < (m:ℝ) := by linarith
  have px : 0 ≤ x := by unfold x; positivity
  have hx : x ≤ 1/2 := by unfold x; rw [← one_div (m:ℝ)] <;> gcongr
  have tb (k i : ℕ) : ‖term x k i‖ ≤ (1/2:ℝ)^i := by
    unfold term
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (pow_nonneg px _), abs_of_pos (by positivity),
      abs_of_pos (by positivity), pow_mul]
    apply (div_le_iff₀ (by positivity)).2
    gcongr
    · nlinarith
    · linarith [Nat.cast_nonneg (α := ℝ) i]
  have sg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have st (k : ℕ) := Summable.of_norm_bounded sg (tb k)
  let s := fun k => ∑' i, term x k i
  have hi (k : ℕ) : s k ≤ 2 := by
    calc
      _ ≤ ∑' i : ℕ, (1/2:ℝ)^i := (st k).tsum_le_tsum
        (fun i => (le_abs_self _).trans (tb k i)) sg
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hr (k : ℕ) : s k = 1 - (aa k:ℝ) / ab m k * s (k+1) := by
    unfold s
    rw [(st k).tsum_eq_zero_add, sub_eq_add_neg, ← tsum_mul_left, ← tsum_neg]
    congr 1
    · simp [term]; positivity
    apply tsum_congr
    intro i
    unfold term x aa ab
    push_cast
    rw [pow_succ, Nat.mul_succ, pow_add]
    field_simp
    <;> ring
  have b (k : ℕ) : 2 * aa k ≤ ab m k := by
    unfold aa ab
    have := Nat.mul_le_mul_right (2*k+3) (show 2 ≤ m^2 by nlinarith)
    omega
  have p (k : ℕ) : 0 < ab m k := by have := b k; unfold aa at this; omega
  have hn (k : ℕ) : 0 ≤ s k := by
    rw [hr]
    apply sub_nonneg.mpr
    refine le_trans (mul_le_mul_of_nonneg_left (hi _) (by positivity)) ?_
    have := p k
    rw [div_mul_eq_mul_div, div_le_one (by positivity), mul_comm]
    exact_mod_cast b k
  have e : s 0 / m = arctan (m:ℝ)⁻¹ := by
    have t := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg px]; linarith)
    change _ = arctan x
    rw [← t.tsum_eq]
    unfold s
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    unfold term
    push_cast
    rw [pow_succ]
    unfold x
    ring
  obtain ⟨hp, _, ht⟩ := alt_bound aa (ab m) s p (fun k => by have := b k; omega)
    (fun k => ⟨hn k, by rw [hr]; exact sub_le_self _ (mul_nonneg (by positivity) (hn _))⟩)
    hr u 0 n
  refine ⟨hp, ?_⟩
  rw [← e]
  split <;> split at ht <;> first | contradiction | exact div_le_div_of_nonneg_right ht pm'.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pi_bound : (P:ℝ) / D ≤ π ∧ π ≤ ((P:ℝ)+1) / D := by
  have dp : (0:ℝ) < D := by unfold D; positivity
  have mach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  constructor
  · let a := alt aa (ab 5) false 0 380
    let b := alt aa (ab 239) true 0 120
    obtain ⟨pa, ha⟩ := atan_aux 5 (by decide) false 380
    obtain ⟨pb, hb⟩ := atan_aux 239 (by decide) true 120
    change 0 < a.2 at pa
    change 0 < b.2 at pb
    change val a / ↑(5:ℕ) ≤ arctan (↑(5:ℕ):ℝ)⁻¹ at ha
    change arctan (↑(239:ℕ):ℝ)⁻¹ ≤ val b / ↑(239:ℕ) at hb
    push_cast at ha hb
    have hc : P * 5 * a.2 * 239 * b.2 + 4 * b.1 * 5 * a.2 * D ≤ 16 * a.1 * 239 * b.2 * D := by
      unfold a b
      decide +kernel
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hc'
    have h : (P:ℝ) / D ≤ 16 * (val a / 5) - 4 * (val b / 239) := by
      unfold val
      field_simp
      linarith only [hc']
    linarith only [h, mach, ha, hb]
  · let a := alt aa (ab 5) true 0 380
    let b := alt aa (ab 239) false 0 120
    obtain ⟨pa, ha⟩ := atan_aux 5 (by decide) true 380
    obtain ⟨pb, hb⟩ := atan_aux 239 (by decide) false 120
    change 0 < a.2 at pa
    change 0 < b.2 at pb
    change arctan (↑(5:ℕ):ℝ)⁻¹ ≤ val a / ↑(5:ℕ) at ha
    change val b / ↑(239:ℕ) ≤ arctan (↑(239:ℕ):ℝ)⁻¹ at hb
    push_cast at ha hb
    have hc : 16 * a.1 * 239 * b.2 * D ≤ (P+1) * 5 * a.2 * 239 * b.2 + 4 * b.1 * 5 * a.2 * D := by
      unfold a b
      decide +kernel
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hc'
    have h : 16 * (val a / 5) - 4 * (val b / 239) ≤ ((P:ℝ)+1) / D := by
      unfold val
      field_simp
      linarith only [hc']
    linarith only [h, mach, ha, hb]

lemma ex_val (a b k : ℕ) (hb : 0 < b) :
    ((ex a b k).2:ℝ) = (b:ℝ)^k * k.factorial ∧
    val (ex a b k) = ∑ i ∈ range (k+1), ((a:ℝ)/b)^i / i.factorial := by
  induction k with
  | zero => simp [ex, val]
  | succ k ih =>
    have t : 0 < ((ex a b k).2:ℝ) := by rw [ih.1]; positivity
    rw [sum_range_succ, ← ih.2]
    unfold val
    rw [ex]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, ih.1]
    constructor
    · ring
    · rw [div_pow, pow_succ (b:ℝ)]
      field_simp
      <;> ring

lemma dp : (0:ℝ) < D := by unfold D; positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exp_close (a : ℕ) (ha : a ≤ 2*D) :
    0 < ((ex a (2*D) 269).2:ℝ) ∧
    |exp ((a:ℝ)/(2*D)) - val (ex a (2*D) 269)| ≤ 1 / D := by
  have hd := dp
  have h := ex_val a (2*D) 269 (by unfold D; positivity)
  have he : |(a:ℝ)/(2*D)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact_mod_cast ha
  have p := exp_bound he (n := 270) (by decide)
  have hf : (2:ℝ)*D ≤ (Nat.factorial 270:ℝ) := by
    exact_mod_cast (show 2*D ≤ Nat.factorial 270 by decide +kernel)
  push_cast at h p
  refine ⟨by rw [h.1]; positivity, ?_⟩
  rw [h.2]
  refine p.trans ?_
  have h1 := pow_le_one₀ (n := 270) (abs_nonneg _) he
  apply le_trans (mul_le_of_le_one_left (by positivity) h1)
  field_simp
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_bound : (L:ℝ)/D ≤ log π ∧ log π ≤ ((L:ℝ)+20)/D := by
  have hd := dp
  constructor
  · rw [le_log_iff_exp_le pi_pos]
    apply le_trans _ pi_bound.1
    let t := ex L (2*D) 269
    obtain ⟨hp, ht⟩ := exp_close L (by decide +kernel)
    change 0 < (t.2:ℝ) at hp
    have hc : (t.1 * D + t.2)^2 ≤ P * t.2^2 * D := by unfold t; decide +kernel
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hc'
    rw [show (L:ℝ)/D = L/(2*(D:ℝ)) + L/(2*(D:ℝ)) by ring, exp_add, ← sq]
    apply le_trans (pow_le_pow_left₀ (exp_pos _).le
      (sub_le_iff_le_add'.mp (le_of_abs_le ht)) 2)
    change (val t + 1 / D)^2 ≤ _
    unfold val
    field_simp
    linarith only [hc']
  · rw [log_le_iff_le_exp pi_pos]
    apply le_trans pi_bound.2
    let t := ex (L+20) (2*D) 269
    obtain ⟨hp, ht⟩ := exp_close (L+20) (by decide +kernel)
    change 0 < (t.2:ℝ) at hp
    have hc : (P+1) * t.2^2 * D + 2 * (t.1*D) * t.2 ≤
        (t.1*D)^2 + t.2^2 := by unfold t; decide +kernel
    have hp' : t.2 ≤ t.1*D := by unfold t; decide +kernel
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    have hp'' := Nat.cast_le (α := ℝ) |>.mpr hp'
    push_cast at hc' ht hp''
    rw [show ((L:ℝ)+20)/D = (L+20)/(2*(D:ℝ)) + (L+20)/(2*(D:ℝ)) by ring, exp_add, ← sq]
    have he : val t - 1/D ≤ exp (((L:ℝ)+20)/(2*D)) := by
      exact sub_le_comm.mp (le_of_abs_le (by rw [abs_sub_comm]; exact ht))
    apply le_trans _ (pow_le_pow_left₀ _ he 2)
    · unfold val
      field_simp
      linarith only [hc']
    · unfold val
      field_simp
      linarith only [hp'']

def U : ℕ := 3781840562143750273238225192981914445890485096243688867013133038944259187251433188390636626449014529129749415715667507913976084523038258101944232432923340054285082249099414750346793103272669022864976576819715593547760691308443549346253297437
def V : ℕ := 108044450398917697677233835983748008912073924647672489815549796409345079482933539886051138446153158664298951135856322049598704821211475918819079599760128161833754078344608412538567397161079247820626361476259398596740411824702983766054084057011
def R : ℕ := 5567681567504771392891523706678280897562531282867648091981549515217726901293447678259775890792844047579084783467450125259006293920361420749452102763904172619673924533032034635887751022930301660933494584526554896170366816172336809990715926619
def S : ℕ := 1192984775017014634882119429740425060384018215418718807436410409126960568199774124778478466877619949354724616613499164574831223719756086114195929060285234793330910719886221592476965805116698022866507259180902631662021798072068476944979543459864

def good (a b c d j : ℕ) : Bool :=
  decide (0 < b ∧ 0 < d ∧ j*b < a ∧ c ≤ (j+1)*d)

def verify (l r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a,b,c,d,p,q =>
    let j := a/b
    good a b c d j && decide (j ≠ 113307 ∧ 0 < q ∧ p = j*q) &&
      good d (c-j*d) b (a-j*b) l &&
      good (a-j*b) (b-l*(a-j*b)) (c-j*d) (d-l*(c-j*d)) r
  | k+1, a,b,c,d,p,q =>
    let j := a/b
    good a b c d j && decide (j ≠ 113307 ∧ 0 < q ∧ j*q < p) &&
      verify l r k d (c-j*d) b (a-j*b) q (p-j*q)

def Inside (x : ℝ) (a b c d : ℕ) : Prop :=
  (a:ℝ) < x*b ∧ x*d < c

lemma step {x : ℝ} {a b c d j : ℕ} (h : Inside x a b c d)
    (t : good a b c d j = true) :
    ⌊x⌋ = (j:ℤ) ∧ Int.fract x ≠ 0 ∧
    Inside (Int.fract x)⁻¹ d (c-j*d) b (a-j*b) := by
  unfold good at t
  rw [decide_eq_true_eq] at t
  obtain ⟨hb, hd, ha, hc⟩ := t
  obtain ⟨h1,h2⟩ := h
  have hj : (j:ℝ) < x := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg b)
    exact lt_trans (by exact_mod_cast ha) h1
  have hh : ⌊x⌋ = (j:ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    refine ⟨hj.le, lt_of_mul_lt_mul_right (h2.trans_le ?_) (Nat.cast_nonneg d)⟩
    exact_mod_cast hc
  have hf : 0 < Int.fract x := by rw [Int.fract, hh, Int.cast_natCast]; linarith
  refine ⟨hh, hf.ne', ?_⟩
  have hjd : j*d < c := by
    exact_mod_cast lt_trans (mul_lt_mul_of_pos_right hj (show 0 < (d:ℝ) by positivity)) h2
  unfold Inside
  rw [Nat.cast_sub hjd.le, Nat.cast_sub ha.le, lt_inv_mul_iff₀ hf, inv_mul_lt_iff₀ hf,
    Int.fract, hh]
  push_cast
  constructor <;> linarith

noncomputable def dig (x : ℝ) (n : ℕ) : Option ℤ :=
  (GenContFract.IntFractPair.stream x n).map (·.b)

lemma dz (x : ℝ) : dig x 0 = some ⌊x⌋ := rfl
lemma ds {x : ℝ} (h : Int.fract x ≠ 0) (n : ℕ) :
    dig x (n+1) = dig (Int.fract x)⁻¹ n := by
  unfold dig
  rw [GenContFract.IntFractPair.stream_succ h]

lemma verified (l r k a b c d p q : ℕ) (x : ℝ)
    (hx : Inside x a b c d) (h : verify l r k a b c d p q = true) :
    (dig x (k+1) = some (l:ℤ) ∧ ∀ j ≤ k, dig x j ≠ some 113307) ∧
    dig x (k+2) = some (r:ℤ) ∧ Real.convergent x k = (p:ℚ)/q := by
  induction k generalizing a b c d p q x with
  | zero =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, hn, hq, hp⟩, h1⟩, h2⟩ := h
    obtain ⟨e0,f0,t0⟩ := step hx h0
    obtain ⟨e1,f1,t1⟩ := step t0 h1
    have e2 := (step t1 h2).1
    refine ⟨⟨by rw [ds f0, dz, e1], ?_⟩, by rw [ds f0, ds f1, dz, e2], ?_⟩
    · intro j hj
      rw [Nat.eq_zero_of_le_zero hj, dz, e0]
      exact fun he => hn (by exact_mod_cast Option.some.inj he)
    · rw [Real.convergent_zero, e0, hp]
      rw [Int.cast_natCast, Nat.cast_mul]
      field_simp
  | succ k ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, hn, hq, hp⟩, h1⟩ := h
    obtain ⟨e0,f0,t0⟩ := step hx h0
    obtain ⟨⟨e1, hne⟩, e2, eq⟩ := ih _ _ _ _ _ _ _ t0 h1
    refine ⟨⟨by rw [ds f0, e1], ?_⟩, by rw [ds f0, e2], ?_⟩
    · rintro (_|j) hj
      · rw [dz, e0]
        exact fun he => hn (by exact_mod_cast Option.some.inj he)
      · rw [ds f0]
        exact hne _ (Nat.le_of_succ_le_succ hj)
    · rw [Real.convergent_succ, e0, eq, inv_div, Nat.cast_sub hp.le]
      rw [Int.cast_natCast, Nat.cast_mul]
      field_simp
      <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ep : (0:ℝ) < E := by unfold E; positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma arg_bounds (m : ℕ) (hm : 0 < m) :
    Inside (argument m) X (E*m^2) (X+1) (E*m^2) := by
  let y := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
  have hd := dp
  have he := ep
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by decide +kernel)
  have hp := lt_of_lt_of_le (div_pos hl hd) log_bound.1
  have h1 : (X:ℝ)*(L+20) < Z* (E:ℝ) := by
    exact_mod_cast (show X*(L+20) < Z*E by decide +kernel)
  have h2 : ((Z:ℝ)+1)*E < (X+1)*(L:ℝ) := by
    exact_mod_cast (show (Z+1)*E < (X+1)*L by decide +kernel)
  have a : (X:ℝ)*log π < y * E := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left log_bound.2 (Nat.cast_nonneg X))
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right zeta_bound.1 he.le)
    field_simp
    linarith
  have b : y * E < ((X:ℝ)+1)*log π := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right zeta_bound.2 he.le)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left log_bound.1
      (add_nonneg (Nat.cast_nonneg X) zero_le_one))
    field_simp
    linarith
  unfold Inside argument
  push_cast
  change (X:ℝ) < y / log π / (m:ℝ)^2 * (E*m^2:ℝ) ∧
    y / log π / (m:ℝ)^2 * (E*m^2:ℝ) < (X:ℝ)+1
  constructor <;> field_simp <;> linarith

def Result (m k l r p q : ℕ) : Prop :=
  (digit m (k+1) = some (l:ℤ) ∧ ∀ j ≤ k, digit m j ≠ some 113307) ∧
  digit m (k+2) = some (r:ℤ) ∧
  (OMA.S_mo_491369.convergent m k).num = (p:ℤ) ∧
  (OMA.S_mo_491369.convergent m k).den = q

lemma result (m k l r p q : ℕ) (h : 0 < m ∧ 0 < q ∧ Nat.Coprime p q ∧
    verify l r k X (E*m^2) (X+1) (E*m^2) p q = true) :
    Result m k l r p q := by
  obtain ⟨hm,hq,hc,hv⟩ := h
  obtain ⟨h1,h2,h3⟩ := verified _ _ _ _ _ _ _ _ _ _ (arg_bounds m hm) hv
  refine ⟨h1,h2,?_⟩
  unfold OMA.S_mo_491369.convergent
  rw [h3]
  have hq' : 0 < (q:ℤ) := by positivity
  have hc' : (p:ℤ).natAbs.Coprime (q:ℤ).natAbs := by simpa
  have a := Rat.num_div_eq_of_coprime hq' hc'
  have b := Rat.den_div_eq_of_coprime hq' hc'
  rw [Int.cast_natCast, Int.cast_natCast] at a b
  exact ⟨a, Int.ofNat_inj.mp b⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row0 : Result 1 485 113307 6 (30*U) V :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row1 : Result 2 459 113307 1 (15*U) (2*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row2 : Result 3 479 113307 1 (10*U) (3*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row3 : Result 5 491 113307 1 (6*U) (5*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row4 : Result 6 469 113307 3 (5*U) (6*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row5 : Result 10 477 113307 15 (3*U) (10*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row6 : Result 15 471 113307 4 (2*U) (15*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row7 : Result 30 469 113307 1 U (30*V) :=
  result _ _ _ _ _ _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row8 : Result 15 470 1 113307 R S :=
  result _ _ _ _ _ _ (by decide +kernel)

lemma qual (x X E U V : ℝ) (hV : 0 < V) (hE : 0 < E) (h1 : X < x*(E*36))
    (h2 : x*(E*36) < X+1)
    (n1 : 1999*113307*V*(30*E*U) ≤ 2000*E + 1999*113307*V*V*X)
    (n2 : 2000*E + 2001*113307*V*V*(X+1) ≤ 2001*113307*V*(30*E*U)) :
    |1/(113307*(6*V)^2*|x - 5*U/(6*V)|) - (1 + 3/113307)| ≤
      max 1 (max |1/(113307*(6*V)^2*|x - 5*U/(6*V)|)| |1 + 3/113307|) / 1000 := by
  set C := 1/(113307*(6*V)^2*|x - 5*U/(6*V)|) with hCdef
  obtain ⟨w, hw⟩ : ∃ w, w = x*(E*36) := ⟨_, rfl⟩
  have hx : x = w/(E*36) := by rw [hw]; field_simp
  rw [← hw] at h1 h2
  have a1 : V*w < V*(X+1) := mul_lt_mul_of_pos_left h2 hV
  have a2 : V*(V*(X+1)) < V*(30*E*U) := by nlinarith
  have a3 : V*(X+1) < 30*E*U := lt_of_mul_lt_mul_left a2 hV.le
  have hy : 0 < 30*E*U - V*w := by linarith
  have he : x - 5*U/(6*V) = -((30*E*U - V*w)/(36*E*V)) := by
    rw [hx]; field_simp; ring
  have hC : C = E/(113307*V*(30*E*U - V*w)) := by
    rw [hCdef, he, abs_neg, abs_of_pos (by positivity)]
    field_simp; ring
  have b1 : V*X < V*w := mul_lt_mul_of_pos_left h1 hV
  have b2 : V*(V*X) < V*(V*w) := mul_lt_mul_of_pos_left b1 hV
  have b3 : V*(V*w) < V*(V*(X+1)) := mul_lt_mul_of_pos_left a1 hV
  have l1 : 1999/2000 ≤ C := by
    rw [hC, le_div_iff₀ (by positivity)]; nlinarith
  have l2 : C ≤ 2001/2000 := by
    rw [hC, div_le_iff₀ (by positivity)]; nlinarith
  have k : |C - (1 + 3/113307)| ≤ 1/1000 := by
    rw [abs_le]; constructor <;> linarith
  refine k.trans ?_
  apply div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

lemma assemble
    (r0 : Result 1 485 113307 6 (30*U) V)
    (r1 : Result 2 459 113307 1 (15*U) (2*V))
    (r2 : Result 3 479 113307 1 (10*U) (3*V))
    (r3 : Result 5 491 113307 1 (6*U) (5*V))
    (r4 : Result 6 469 113307 3 (5*U) (6*V))
    (r5 : Result 10 477 113307 15 (3*U) (10*V))
    (r6 : Result 15 471 113307 4 (2*U) (15*V))
    (r7 : Result 30 469 113307 1 U (30*V))
    (r8 : Result 15 470 1 113307 R S)
    (hb : Inside (argument 6) X (E*6^2) (X+1) (E*6^2)) :
    type_of% @OMA.S_mo_491369.main := by
  obtain ⟨⟨a0, b0⟩, -, n0, d0⟩ := r0
  obtain ⟨⟨a1, b1⟩, -, n1, d1⟩ := r1
  obtain ⟨⟨a2, b2⟩, -, n2, d2⟩ := r2
  obtain ⟨⟨a3, b3⟩, -, n3, d3⟩ := r3
  obtain ⟨⟨a4, b4⟩, c4, n4, d4⟩ := r4
  obtain ⟨⟨a5, b5⟩, -, n5, d5⟩ := r5
  obtain ⟨⟨a6, b6⟩, -, n6, d6⟩ := r6
  obtain ⟨⟨a7, b7⟩, -, n7, d7⟩ := r7
  obtain ⟨-, -, n8, d8⟩ := r8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k h
    simp only [indexTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | exact ⟨by exact_mod_cast a0, b0⟩ | exact ⟨by exact_mod_cast a1, b1⟩
      | exact ⟨by exact_mod_cast a2, b2⟩ | exact ⟨by exact_mod_cast a3, b3⟩
      | exact ⟨by exact_mod_cast a4, b4⟩ | exact ⟨by exact_mod_cast a5, b5⟩
      | exact ⟨by exact_mod_cast a6, b6⟩ | exact ⟨by exact_mod_cast a7, b7⟩
  · rw [n0, n1]; push_cast; ring
  · rw [d0, d1]
  · rw [d0, d1, d4]; push_cast; ring
  · simp only [OMA.S_mo_491369.residual, argument]
    rw [n0, d0, n2, d2, n5, d5, n7, d7]
    push_cast
    ring
  · refine ⟨3, by exact_mod_cast c4, ?_⟩
    unfold Inside at hb
    rw [Rat.cast_def, n4, d4]
    push_cast at hb ⊢
    have hV : (0:ℝ) < V := by unfold V; positivity
    have hE : (0:ℝ) < E := by unfold E; positivity
    have q1 : 1999*113307*V*(30*E*U) ≤ 2000*E + 1999*113307*V*V*X := by
      decide +kernel
    have q2 : 2000*E + 2001*113307*V*V*(X+1) ≤ 2001*113307*V*(30*E*U) := by
      decide +kernel
    exact qual (argument 6) X E U V hV hE (by linarith) (by linarith)
      (by exact_mod_cast q1) (by exact_mod_cast q2)
  · have q : (15*V*R : ℤ) - 2*U*S = -1 := by decide +kernel
    rw [d6, n8, n6, d8]
    push_cast
    linarith

end Calc491

theorem OMA.solution : type_of% @OMA.S_mo_491369.main := by
  exact Calc491.assemble Calc491.row0 Calc491.row1 Calc491.row2 Calc491.row3
    Calc491.row4 Calc491.row5 Calc491.row6 Calc491.row7 Calc491.row8
    (Calc491.arg_bounds 6 (by norm_num))
